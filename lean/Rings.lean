import Std
namespace Rings
set_option maxHeartbeats 2400000
variable {k : Nat}
local notation "I" => Fin (4*k+5)
local notation "V" => Bool × I
structure Wiring (n : Nat) where
  xy : Fin (4*n+5) → Fin (4*n+5)
  yx : Fin (4*n+5) → Fin (4*n+5)
  inv : ∀ i, yx (xy i) = i ∧ xy (yx i) = i

def nextI (i : I) : I := if h : i.val < 4*k+4 then ⟨i.val+1,by omega⟩ else 0
def count (P : I → Bool) := (List.finRange (4*k+5)).countP P

theorem two_marks {P : I → Bool} {i j : I} (hi : P i = true) (hj : P j = true)
    (hne : i ≠ j) : 2 ≤ count P := by
  have a : i ∈ (List.finRange (4*k+5)).filter P := List.mem_filter.mpr ⟨List.mem_finRange i,hi⟩
  have b : j ∈ (List.finRange (4*k+5)).filter P := List.mem_filter.mpr ⟨List.mem_finRange j,hj⟩
  unfold count
  rw [List.countP_eq_length_filter]
  generalize (List.finRange (4*k+5)).filter P = l at *
  match l with
  | [] => simp at a
  | [x] => simp at a b; exact False.elim (hne (a.trans b.symm))
  | _ :: _ :: xs => simp

def changes (s : I → Bool) := count (fun i => s i != s (nextI i))
def Flat (s : I → Bool) := ∀ i, s i = s 0

theorem propagate {s : I → Bool} (a : Bool)
    (step : ∀ i, s i = a → s (nextI i) = a) {i : I} (hi : s i = a) :
    ∀ j, s j = a := by
  have forward (n : Nat) (hn : n < 4*k+5) (lo : i.val ≤ n) : s ⟨n,hn⟩ = a := by
    induction n with
    | zero => have e : (⟨0,hn⟩ : I) = i := Fin.ext (by dsimp; omega)
              rw [e,hi]
    | succ n ih =>
      by_cases e : i.val = n+1
      · have : (⟨n+1,hn⟩ : I) = i := Fin.ext e.symm
        rw [this,hi]
      · simpa [nextI,show n < 4*k+4 by omega] using step _ (ih (by omega) (by omega))
  have base : s 0 = a := by
    simpa [nextI] using step _ (forward (4*k+4) (by omega) (by omega))
  rintro ⟨n,hn⟩
  induction n with
  | zero => exact base
  | succ n ih =>
    simpa [nextI,show n < 4*k+4 by omega] using step _ (ih (by omega))

theorem ring_cost (s : I → Bool) (hn : ¬ Flat s) : 2 ≤ changes s := by
  have edge (a : Bool) (h : ∃ i, s i = a) : ∃ i, s i = a ∧ s (nextI i) ≠ a := by
    apply Classical.byContradiction
    intro he
    have step : ∀ i, s i = a → s (nextI i) = a := by
      intro i hi
      exact Classical.byContradiction fun h' => he ⟨i,hi,h'⟩
    obtain ⟨i,hi⟩ := h
    have all_a := propagate a step hi
    exact hn fun j => (all_a j).trans (all_a 0).symm
  have ex : ∃ v, s v ≠ s 0 := by
    apply Classical.byContradiction
    intro he
    exact hn fun i => Classical.byContradiction fun hi => he ⟨i,hi⟩
  obtain ⟨v,hv⟩ := ex
  obtain ⟨i,hi,hi'⟩ := edge (s v) ⟨v,rfl⟩
  obtain ⟨j,hj,hj'⟩ := edge (s 0) ⟨0,rfl⟩
  apply two_marks (i:=i) (j:=j)
  · simpa [hi, ne_comm] using hi'
  · simpa [hj, ne_comm] using hj'
  · intro e; exact hv (hi.symm.trans ((congrArg s e).trans hj))

def xSide (s : V → Bool) : I → Bool := fun i => s (false,i)
def ySide (s : V → Bool) : I → Bool := fun i => s (true,i)
def splitM (W : Wiring k) (s : V → Bool) (i : I) := xSide s i != ySide s (W.xy i)
def cutSize (W : Wiring k) (s : V → Bool) : Nat :=
  changes (xSide s) + changes (ySide s) + count (splitM W s)

/-- Every cut with fewer than four edges has a shore of size at most one.
    This is stronger than excluding cuts of that size with cycles on both sides. -/
def SmallCuts (W : Wiring k) : Prop :=
  ∀ s, cutSize W s < 4 → ∃ t : Bool, ∀ u v, s u ≠ t → s v ≠ t → u = v

theorem small_cuts (W : Wiring k) : SmallCuts W := by
  intro s hc
  unfold cutSize at hc
  have costs := ring_cost (xSide s)
  have costt := ring_cost (ySide s)
  have unique (h : 2 ≤ changes (xSide s) ∨ 2 ≤ changes (ySide s)) :
      ∀ i j, splitM W s i = true → splitM W s j = true → i = j := by
    intro i j hi hj
    exact Classical.byContradiction fun hne => by
      have := two_marks hi hj hne
      omega
  by_cases hx : Flat (xSide s)
  · refine ⟨xSide s 0, ?_⟩
    have inj (i j : I) (hi : ySide s i ≠ xSide s 0) (hj : ySide s j ≠ xSide s 0) : i = j := by
      by_cases hy : Flat (ySide s)
      · have hall : ∀ u, splitM W s u = true := by
          intro u
          rw [hy i] at hi
          simp [splitM,hx u,hy (W.xy u),Ne.symm hi]
        have e : count (splitM W s) = (4*k+5) := by
          unfold count
          rw [List.countP_eq_length.mpr (fun u _ => hall u),List.length_finRange]
        omega
      have eq := unique (Or.inr (costt hy)) (W.yx i) (W.yx j)
        (by simp [splitM,hx (W.yx i),(W.inv i).2,Ne.symm hi])
        (by simp [splitM,hx (W.yx j),(W.inv j).2,Ne.symm hj])
      exact (W.inv i).2.symm.trans ((congrArg W.xy eq).trans (W.inv j).2)
    rintro ⟨a,i⟩ ⟨b,j⟩ hi hj
    cases a
    · exact False.elim (hi (hx i))
    cases b
    · exact False.elim (hj (hx j))
    exact congrArg (fun z => (true,z)) (inj i j hi hj)
  · have hy : Flat (ySide s) := by
      apply Classical.byContradiction
      intro hh
      have := costs hx
      have := costt hh
      omega
    refine ⟨ySide s 0, ?_⟩
    rintro ⟨a,i⟩ ⟨b,j⟩ hi hj
    cases a
    case true => exact False.elim (hi (hy i))
    cases b
    case true => exact False.elim (hj (hy j))
    change xSide s i ≠ ySide s 0 at hi
    change xSide s j ≠ ySide s 0 at hj
    have eq := unique (Or.inl (costs hx)) i j
      (by simp [splitM,hy (W.xy i),hi]) (by simp [splitM,hy (W.xy j),hj])

    exact congrArg (fun z => (false,z)) eq

def f (x : Nat) := if x = 0 then 0 else
  if x%4 = 1 then x+2 else if x%4 = 2 then x-1 else if x%4 = 3 then x+1 else x-2
def b (x : Nat) := if x = 0 then 0 else
  if x%4 = 1 then x+1 else if x%4 = 2 then x+2 else if x%4 = 3 then x-2 else x-1
def wires (k : Nat) : Wiring k where
  xy i := ⟨f i, by unfold f; (repeat' first | split) <;> omega⟩
  yx i := ⟨b i, by unfold b; (repeat' first | split) <;> omega⟩
  inv i := by
    constructor <;> apply Fin.ext <;> simp only [f,b] <;> (repeat' first | split) <;> omega

theorem noSquare (i : I) :
    let w := wires k
    w.xy (nextI i) ≠ nextI (w.xy i) ∧ nextI (w.xy (nextI i)) ≠ w.xy i := by
  have nx (x : I) : ((nextI x).val = x.val+1 ∧ x.val < 4*k+4) ∨
      ((nextI x).val = 0 ∧ x.val = 4*k+4) := by
    unfold nextI; split <;> simp <;> omega
  have H := nx i
  have J := nx ((wires k).xy i)
  have L := nx ((wires k).xy (nextI i))
  generalize nextI i = j at *
  simp only [wires] at J L
  intro w
  constructor <;> intro T <;> replace T := congrArg Fin.val T <;>
    simp only [w,wires] at T <;> unfold f at * <;>
    (repeat' split at *) <;> omega
#print axioms small_cuts
#print axioms noSquare

