import Std

/-! A finite counterexample to Problem 7.1 of the 33rd Workshop on Cycles
    and Colourings. The oriented graph consists of two cycles of length
    33 and a perfect matching. The main result is Snarks.counterexample.
    No certificates are read at compile time. -/
namespace Snarks

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

abbrev I := Fin 33
abbrev V := Bool × I
abbrev A := Fin 4
abbrev Colour := Fin 3
abbrev E := Fin 3 × I
abbrev State := Colour × Colour

/-- K uses bitwise exclusive or. C uses addition modulo four. -/
inductive Group where | K | C deriving DecidableEq, Repr
open Group

instance (P : Group → Prop) [d : ∀ g, Decidable (P g)] : Decidable (∀ g, P g) :=
  decidable_of_iff (P K ∧ P C) ⟨fun h g => by cases g <;> simp [h], fun h => ⟨h K, h C⟩⟩

instance {α β : Type} (P : α × β → Prop) [Decidable (∀ x y, P (x,y))] :
    Decidable (∀ v, P v) :=
  decidable_of_iff (∀ x y, P (x,y)) ⟨fun h ⟨x,y⟩ => h x y, fun h x y => h (x,y)⟩

def add (g : Group) (a b : A) : A := if g = K then Fin.xor a b else a + b
def sub (g : Group) (a b : A) : A := if g = K then Fin.xor a b else a - b
def nz (c : Colour) : A := ⟨c.val+1, by omega⟩

theorem group_laws : ∀ g : Group, ∀ x y z : A,
    add g x 0 = x ∧ add g x y = add g y x ∧
    add g x (add g y z) = add g (add g x y) z ∧
    add g (sub g x y) y = x ∧ sub g (add g x y) y = x ∧
    sub g x y = add g x (sub g 0 y) := by decide +kernel

theorem nz_range : ∀ a : A, a ≠ 0 ↔ ∃ c : Colour, nz c = a := by decide +kernel

/-- Every X and Y edge is named by its tail. A matching edge is named
    by its X endpoint and oriented from X to Y. -/
def X (i : I) : E := (0, i)
def Y (i : I) : E := (1, i)
def M (i : I) : E := (2, i)
def prev (i : I) : I := i - 1
def nextI (i : I) : I := i + 1

structure Wiring where
  xy : I → I
  yx : I → I
  inv : ∀ i, yx (xy i) = i ∧ xy (yx i) = i

/-- In each copy the X order is 4,3,8,5 and the Y order is 2,7,9,6.
    Position zero is U or V. The four matching edges are 49,32,86,57. -/
def wiring : Wiring where
  xy i := if i = 0 then 0 else
    match i.val % 4 with
    | 1 => i+2
    | 2 => i-1
    | 3 => i+1
    | _ => i-2
  yx i := if i = 0 then 0 else
    match i.val % 4 with
    | 1 => i+1
    | 2 => i+2
    | 3 => i-2
    | _ => i-1
  inv := by decide +kernel

def headEnd (W : Wiring) (e : E) : V :=
  if e.1 = 2 then (true,W.xy e.2) else (e.1 == 1,nextI e.2)
def tailEnd (e : E) : V := (e.1 == 1,e.2)
def side (W : Wiring) (v : V) : V :=
  if v.1 then (false,W.yx v.2) else (true,W.xy v.2)
def back (v : V) : V := (v.1,prev v.2)
def ahead (v : V) : V := (v.1,nextI v.2)

def incident (W : Wiring) (v : V) : E × E × E :=
  if v.1 then (Y (prev v.2), Y v.2, M (W.yx v.2))
  else (X (prev v.2), X v.2, M v.2)

def distinct {T : Type} (x y z : T) : Prop := x ≠ y ∧ y ≠ z ∧ x ≠ z
instance {T : Type} [DecidableEq T] (x y z : T) : Decidable (distinct x y z) :=
  inferInstanceAs (Decidable (x ≠ y ∧ y ≠ z ∧ x ≠ z))

/-- The vertex and its nine non-backtracking walks of length one or two
    have distinct endpoints. In particular there is no triangle or square. -/
def ball (W : Wiring) (v : V) : List V :=
  [v, back v, ahead v, side W v, back (back v), side W (back v),
   ahead (ahead v), side W (ahead v), back (side W v), ahead (side W v)]
def LargeGirth (W : Wiring) : Prop := ∀ v : V, (ball W v).Nodup

theorem girth : LargeGirth wiring := by unfold LargeGirth; decide +kernel

def properAt (W : Wiring) (f : E → Colour) (v : V) : Prop :=
  let (a,b,c) := incident W v
  distinct (f a) (f b) (f c)

def Colourable (W : Wiring) : Prop := ∃ f : E → Colour, ∀ v, properAt W f v

/-- Entry minus exit at each vertex, for arbitrary edge labels. -/
def divergence (W : Wiring) (g : Group) (z : E → A) (v : V) : A :=
  if v.1 then sub g (add g (z (Y (prev v.2))) (z (M (W.yx v.2)))) (z (Y v.2))
  else sub g (sub g (z (X (prev v.2))) (z (X v.2))) (z (M v.2))

def Admissible (W : Wiring) (g : Group) (b : V → A) : Prop :=
  ∃ z : E → A, (∀ e, z e ≠ 0) ∧ ∀ v, divergence W g z v = b v

/-- Internally encode the three possible nonzero edge labels by 0,1,2. -/
def boundary (W : Wiring) (g : Group) (f : E → Colour) (v : V) : A :=
  divergence W g (fun e => nz (f e)) v

def vertices : List V :=
  (List.finRange 33).map (fun i => (false,i)) ++ (List.finRange 33).map (fun i => (true,i))
def total (g : Group) (b : V → A) : A := vertices.foldl (fun s v => add g s (b v)) 0

def p (g : Group) (i : Nat) : A :=
  if i%2 = 0 then 2 else if g = C ∨ i%4 = 3 then 3 else 1
def q (g : Group) (i : Nat) : A :=
  if g = K then (if i%4 = 0 ∨ i%4 = 3 then 1 else 3)
  else if i%2 = 0 then 1 else 3

def demand (g : Group) (v : V) : A :=
  if !v.1 || v.2 == 0 then 0 else
    match v.2.val % 4 with
    | 1 => p g ((v.2.val-1)/4)
    | 0 => q g ((v.2.val-1)/4)
    | _ => 0

theorem balanced : ∀ g, total g (demand g) = 0 := by decide +kernel
theorem support : (∀ v, demand K v = 0 ↔ demand C v = 0) ∧
    (∀ g, demand g (true,1) ≠ 0 ∧ vertices.countP (fun v => demand g v != 0) = 16) := by
  decide +kernel

/-! ## The local obstruction -/

set_option synthInstance.maxSize 4096
/- The only free data needed for this check are the five X labels and
   the adjusted input w = y - p. The matching labels are successive
   differences. The order in which Y encounters them is b,d,a,c. -/
theorem local_check : ∀ (g : Group) (i j k l m : Colour) (w : A),
    let a := sub g (nz i) (nz j)
    let b := sub g (nz j) (nz k)
    let c := sub g (nz k) (nz l)
    let d := sub g (nz l) (nz m)
    let y1 := add g w b
    let y2 := add g y1 d
    let y3 := add g y2 a
    let z := add g y3 c
    a ≠ 0 → b ≠ 0 → c ≠ 0 → d ≠ 0 →
    y1 ≠ 0 → y2 ≠ 0 → y3 ≠ 0 →
    add g (nz m) z = add g (nz i) w ∧
    (add g (nz i) w = 0 → m = i) ∧ (w ≠ 0 → z ≠ 0 → m = i) := by
  decide +kernel

theorem solveX : ∀ (g : Group) (x y b : A),
    sub g (sub g x y) b = 0 → b = sub g x y := by decide +kernel

theorem solveY : ∀ (g : Group) (x y a p : A),
    sub g (add g x a) y = p → y = add g (sub g x p) a ∧ add g y p = add g x a := by
  decide +kernel

theorem nz_ne : ∀ c, nz c ≠ 0 := by decide +kernel
theorem subZero : ∀ (g : Group) (x : A), sub g x 0 = x := by decide +kernel
theorem rearrange : ∀ (g : Group) (x y x' y' p q : A),
    add g x' (add g y' q) = add g x (sub g y p) →
    add g x' y' = sub g (sub g (add g x y) p) q := by decide +kernel
theorem cancelSum : ∀ (g : Group) (x y p : A),
    add g x y = p → add g x (sub g y p) = 0 := by decide +kernel

def cutSum (g : Group) (s : State) := add g (nz s.1) (nz s.2)
def Step (g : Group) (p q : A) (s t : State) : Prop :=
  cutSum g t = sub g (sub g (cutSum g s) p) q ∧ (cutSum g s = p → t.1 = s.1) ∧ (p = 0 → q = 0 → t.1 = s.1)

theorem fragment (g : Group) (p q : A) (i j k l m y u v r z a b c d : Colour)
    (h1 : sub g (sub g (nz i) (nz j)) (nz a) = 0)
    (h2 : sub g (sub g (nz j) (nz k)) (nz b) = 0)
    (h3 : sub g (sub g (nz k) (nz l)) (nz c) = 0)
    (h4 : sub g (sub g (nz l) (nz m)) (nz d) = 0)
    (h5 : sub g (add g (nz y) (nz b)) (nz u) = p)
    (h6 : sub g (add g (nz u) (nz d)) (nz v) = 0)
    (h7 : sub g (add g (nz v) (nz a)) (nz r) = 0)
    (h8 : sub g (add g (nz r) (nz c)) (nz z) = q) :
    Step g p q (i,y) (m,z) := by
  have ha := solveX _ _ _ _ h1
  have hb := solveX _ _ _ _ h2
  have hc := solveX _ _ _ _ h3
  have hd := solveX _ _ _ _ h4
  have hu := (solveY _ _ _ _ _ h5).1
  have hv := (solveY _ _ _ _ _ h6).1
  have hr := (solveY _ _ _ _ _ h7).1
  have hz := (solveY _ _ _ _ _ h8).2
  rw [subZero] at hv hr
  have fact := local_check g i j k l m (sub g (nz y) p)
  dsimp only at fact
  rw [← ha, ← hb, ← hc, ← hd, ← hu, ← hv, ← hr, ← hz] at fact
  obtain ⟨eq, keep, uncharged⟩ := fact (nz_ne a) (nz_ne b) (nz_ne c) (nz_ne d)
    (nz_ne u) (nz_ne v) (nz_ne r)
  refine ⟨rearrange _ _ _ _ _ _ _ eq, fun h => keep (cancelSum g (nz i) (nz y) p h), ?_⟩
  intro hp hq
  rw [hp, hq, subZero, (group_laws g (nz z) 0 0).1] at uncharged
  exact uncharged (nz_ne y) (nz_ne z)

/-- Three distinct nonzero sums cannot all use the same X label. -/
theorem collision : ∀ (g : Group) (x y z : State),
    y.1 = x.1 → z.1 = y.1 →
    distinct (cutSum g x) (cutSum g y) (cutSum g z) →
    cutSum g x ≠ 0 → cutSum g y ≠ 0 → cutSum g z ≠ 0 → False := by
  decide +kernel

theorem jump : ∀ (g : Group) (p t : A), sub g (sub g p p) (sub g 0 t) = t := by
  decide +kernel

/-- Lemma 4 of the paper, with no restriction to the two displayed witnesses. -/
theorem lemma4 {g : Group} {p t u : A} {x y z : State}
    (hp : p ≠ 0) (ht : t ≠ 0) (hu : u ≠ 0) (hd : distinct p t u)
    (a : Step g p (sub g 0 t) x y) (b : Step g t (sub g 0 u) y z) :
    cutSum g x ≠ p := by
  intro h
  have h' := a.1
  rw [h, jump] at h'
  have h'' := b.1
  rw [h', jump] at h''
  have fail := collision g x y z (a.2.1 h) (b.2.1 h')
  rw [h,h',h''] at fail
  exact fail hd hp ht hu

def PairRule (g : Group) (u s r : A) : Prop :=
  s ≠ 2 ∧ r = sub g s (sub g 2 u)

theorem two_steps {g : Group} {t u : A} {x y z : State}
    (ht : t ≠ 0) (hu : u ≠ 0) (hd : distinct (2 : A) t u)
    (a : Step g 2 (sub g 0 t) x y) (b : Step g t (sub g 0 u) y z) :
    PairRule g u (cutSum g x) (cutSum g z) := by
  refine ⟨lemma4 (by decide) ht hu hd a b, ?_⟩
  rw [b.1, a.1]
  have h : ∀ (k : Group) (i j s : A),
      sub k (sub k (sub k (sub k s 2) (sub k 0 i)) i) (sub k 0 j) =
      sub k s (sub k 2 j) := by decide +kernel
  exact h g t u _

def outValue (g : Group) : A := if g = K then 3 else 1

instance (g : Group) (u s r : A) : Decidable (PairRule g u s r) := by
  unfold PairRule
  infer_instance

theorem four_pairs : ∀ (g : Group) (s t u v w : A),
    PairRule g (outValue g) s t → PairRule g 1 t u →
    PairRule g (outValue g) u v → PairRule g 1 v w → False := by
  decide +kernel

/-! ## From vertex equations to eight fragments -/

def pos (i : Fin 8) (j : Nat) : I := ⟨(4*i.val+j)%33, Nat.mod_lt _ (by decide)⟩
def atCut (f : E → Colour) (i : I) : State := (f (X i), f (Y i))

theorem ports : ∀ i, prev (pos i 1) = pos i 0 ∧
    wiring.yx (pos i 1) = pos i 2 ∧
    prev (pos i 2) = pos i 1 ∧
    wiring.yx (pos i 2) = pos i 4 ∧
    prev (pos i 3) = pos i 2 ∧
    wiring.yx (pos i 3) = pos i 1 ∧
    prev (pos i 4) = pos i 3 ∧
    wiring.yx (pos i 4) = pos i 3 := by
  decide +kernel

def Profile (B : V → A) (P Q : Fin 8 → A) : Prop :=
  ∀ i, B (false,pos i 1) = 0 ∧
    B (false,pos i 2) = 0 ∧
    B (false,pos i 3) = 0 ∧
    B (false,pos i 4) = 0 ∧
    B (true,pos i 1) = P i ∧
    B (true,pos i 2) = 0 ∧
    B (true,pos i 3) = 0 ∧
    B (true,pos i 4) = Q i

theorem rows {B : V → A} {P Q : Fin 8 → A} {g : Group} {f : E → Colour}
    (hb : Profile B P Q) (hf : ∀ v, boundary wiring g f v = B v) (i : Fin 8) :
    Step g (P i) (Q i) (atCut f (pos i 0)) (atCut f (pos i 4)) := by
  obtain ⟨h1,m1,h2,m2,h3,m3,h4,m4⟩ := ports i
  obtain ⟨bx1,bx2,bx3,bx4,by1,by2,by3,by4⟩ := hb i
  apply fragment g (P i) (Q i)
    (f (X (pos i 0))) (f (X (pos i 1))) (f (X (pos i 2))) (f (X (pos i 3))) (f (X (pos i 4)))
    (f (Y (pos i 0))) (f (Y (pos i 1))) (f (Y (pos i 2))) (f (Y (pos i 3))) (f (Y (pos i 4)))
    (f (M (pos i 1))) (f (M (pos i 2))) (f (M (pos i 3))) (f (M (pos i 4)))
  · have row := hf (false,pos i 1)
    change sub g (sub g (nz (f (X (prev (pos i 1))))) (nz (f (X (pos i 1))))) (nz (f (M (pos i 1)))) = _ at row
    rw [h1] at row
    exact row.trans bx1
  · have row := hf (false,pos i 2)
    change sub g (sub g (nz (f (X (prev (pos i 2))))) (nz (f (X (pos i 2))))) (nz (f (M (pos i 2)))) = _ at row
    rw [h2] at row
    exact row.trans bx2
  · have row := hf (false,pos i 3)
    change sub g (sub g (nz (f (X (prev (pos i 3))))) (nz (f (X (pos i 3))))) (nz (f (M (pos i 3)))) = _ at row
    rw [h3] at row
    exact row.trans bx3
  · have row := hf (false,pos i 4)
    change sub g (sub g (nz (f (X (prev (pos i 4))))) (nz (f (X (pos i 4))))) (nz (f (M (pos i 4)))) = _ at row
    rw [h4] at row
    exact row.trans bx4
  · have row := hf (true,pos i 1)
    change sub g (add g (nz (f (Y (prev (pos i 1))))) (nz (f (M (wiring.yx (pos i 1)))))) (nz (f (Y (pos i 1)))) = _ at row
    rw [h1, m1] at row
    exact row.trans by1
  · have row := hf (true,pos i 2)
    change sub g (add g (nz (f (Y (prev (pos i 2))))) (nz (f (M (wiring.yx (pos i 2)))))) (nz (f (Y (pos i 2)))) = _ at row
    rw [h2, m2] at row
    exact row.trans by2
  · have row := hf (true,pos i 3)
    change sub g (add g (nz (f (Y (prev (pos i 3))))) (nz (f (M (wiring.yx (pos i 3)))))) (nz (f (Y (pos i 3)))) = _ at row
    rw [h3, m3] at row
    exact row.trans by3
  · have row := hf (true,pos i 4)
    change sub g (add g (nz (f (Y (prev (pos i 4))))) (nz (f (M (wiring.yx (pos i 4)))))) (nz (f (Y (pos i 4)))) = _ at row
    rw [h4, m4] at row
    exact row.trans by4

theorem profile : ∀ g, Profile (demand g) (fun i => p g i.val) (fun i => q g i.val) := by
  unfold Profile
  decide +kernel

theorem impossible : ∀ g, ¬ Admissible wiring g (demand g) := by
  intro g
  rintro ⟨z,hn,hz⟩
  have hex (e : E) : ∃ c : Colour, nz c = z e := (nz_range _).mp (hn e)
  let f : E → Colour := fun e => Classical.choose (hex e)
  have heq : (fun e => nz (f e)) = z := funext (fun e => Classical.choose_spec (hex e))
  have hf : ∀ v, boundary wiring g f v = demand g v := by
    unfold boundary
    rw [heq]
    exact hz
  have h := rows (profile g) hf
  cases g
  · have pair0 : PairRule K 3 (cutSum K (atCut f 0)) (cutSum K (atCut f 8)) :=
      two_steps (t := 1) (y := atCut f 4) (by decide) (by decide) (by decide) (h 0) (h 1)
    have pair1 : PairRule K 1 (cutSum K (atCut f 8)) (cutSum K (atCut f 16)) :=
      two_steps (t := 3) (y := atCut f 12) (by decide) (by decide) (by decide) (h 2) (h 3)
    have pair2 : PairRule K 3 (cutSum K (atCut f 16)) (cutSum K (atCut f 24)) :=
      two_steps (t := 1) (y := atCut f 20) (by decide) (by decide) (by decide) (h 4) (h 5)
    have pair3 : PairRule K 1 (cutSum K (atCut f 24)) (cutSum K (atCut f 32)) :=
      two_steps (t := 3) (y := atCut f 28) (by decide) (by decide) (by decide) (h 6) (h 7)
    exact four_pairs K _ _ _ _ _ pair0 pair1 pair2 pair3
  · have pair0 : PairRule C 1 (cutSum C (atCut f 0)) (cutSum C (atCut f 8)) :=
      two_steps (t := 3) (y := atCut f 4) (by decide) (by decide) (by decide) (h 0) (h 1)
    have pair1 : PairRule C 1 (cutSum C (atCut f 8)) (cutSum C (atCut f 16)) :=
      two_steps (t := 3) (y := atCut f 12) (by decide) (by decide) (by decide) (h 2) (h 3)
    have pair2 : PairRule C 1 (cutSum C (atCut f 16)) (cutSum C (atCut f 24)) :=
      two_steps (t := 3) (y := atCut f 20) (by decide) (by decide) (by decide) (h 4) (h 5)
    have pair3 : PairRule C 1 (cutSum C (atCut f 24)) (cutSum C (atCut f 32)) :=
      two_steps (t := 3) (y := atCut f 28) (by decide) (by decide) (by decide) (h 6) (h 7)
    exact four_pairs C _ _ _ _ _ pair0 pair1 pair2 pair3

/-- A proper colouring would give boundary zero over the Klein group. -/
theorem colours_zero (W : Wiring) (f : E → Colour) (v : V)
    (h : properAt W f v) : boundary W K f v = 0 := by
  have laws : ∀ a b c, distinct a b c →
      sub K (sub K (nz a) (nz b)) (nz c) = 0 ∧ sub K (add K (nz a) (nz c)) (nz b) = 0 :=
    by decide +kernel
  rcases v with ⟨l,i⟩
  cases l
  · exact (laws (f (X (prev i))) (f (X i)) (f (M i)) h).1
  · exact (laws (f (Y (prev i))) (f (Y i)) (f (M (W.yx i))) h).2

theorem not_colourable : ¬ Colourable wiring := by
  rintro ⟨f,hf⟩
  have hz : Profile (fun _ => 0) (fun _ => 0) (fun _ => 0) := by
    intro i
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have same (i : Fin 8) : f (X (pos i 4)) = f (X (pos i 0)) :=
    (rows hz (fun v => colours_zero wiring f v (hf v)) i).2.2 rfl rfl
  have closed : f (X 32) = f (X 0) := by
    calc
      f (X 32) = f (X 28) := same 7
      _ = f (X 24) := same 6
      _ = f (X 20) := same 5
      _ = f (X 16) := same 4
      _ = f (X 12) := same 3
      _ = f (X 8) := same 2
      _ = f (X 4) := same 1
      _ = f (X 0) := same 0
  have atU : distinct (f (X 32)) (f (X 0)) (f (M 0)) := hf (false,0)
  exact atU.1 closed

/-! ## Small cuts -/

/-! On a ring a nonconstant two-colouring has at least two transitions.
    If only one ring changes colour, the perfect matching charges at least
    one crossing for every vertex of that ring in the minority shore. -/
def count (P : I → Bool) := (List.finRange 33).countP P

theorem two_marks {P : I → Bool} {i j : I} (hi : P i = true) (hj : P j = true)
    (hne : i ≠ j) : 2 ≤ count P := by
  have a : i ∈ (List.finRange 33).filter P := List.mem_filter.mpr ⟨List.mem_finRange i,hi⟩
  have b : j ∈ (List.finRange 33).filter P := List.mem_filter.mpr ⟨List.mem_finRange j,hj⟩
  unfold count
  rw [List.countP_eq_length_filter]
  generalize (List.finRange 33).filter P = l at *
  match l with
  | [] => simp at a
  | [x] => simp at a b; exact False.elim (hne (a.trans b.symm))
  | _ :: _ :: xs => simp

def changes (s : I → Bool) := count (fun i => s i != s (nextI i))
def Flat (s : I → Bool) := ∀ i, s i = s 0

theorem propagate {s : I → Bool} (a : Bool)
    (step : ∀ i, s i = a → s (nextI i) = a) {i : I} (hi : s i = a) :
    ∀ j, s j = a := by
  have move (n : Nat) : s ⟨(i.val+n)%33, Nat.mod_lt _ (by decide)⟩ = a := by
    induction n with
    | zero =>
      have e : (⟨(i.val+0)%33, Nat.mod_lt _ (by decide)⟩ : I) = i := by
        apply Fin.ext
        exact Nat.mod_eq_of_lt i.isLt
      rw [e]; exact hi
    | succ n n_ih =>
      have e : (⟨(i.val+n.succ)%33, Nat.mod_lt _ (by decide)⟩ : I) =
          nextI ⟨(i.val+n)%33, Nat.mod_lt _ (by decide)⟩ := by
        apply Fin.ext
        simp only [nextI, Fin.add_def, Fin.val_one]
        omega
      rw [e]
      exact step _ n_ih
  intro j
  have e : (⟨(i.val+(j.val+33-i.val))%33, Nat.mod_lt _ (by decide)⟩ : I) = j := by
    apply Fin.ext
    dsimp
    omega
  specialize move (j.val+33-i.val)
  rw [e] at move
  exact move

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
def splitM (W : Wiring) (s : V → Bool) (i : I) := xSide s i != ySide s (W.xy i)
def cutSize (W : Wiring) (s : V → Bool) : Nat :=
  changes (xSide s) + changes (ySide s) + count (splitM W s)

/-- Every cut with fewer than four edges has a shore of size at most one.
    This is stronger than excluding cuts of that size with cycles on both sides. -/
def SmallCuts (W : Wiring) : Prop :=
  ∀ s, cutSize W s < 4 → ∃ t : Bool, ∀ u v, s u ≠ t → s v ≠ t → u = v

theorem small_cuts (W : Wiring) : SmallCuts W := by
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
        have e : count (splitM W s) = 33 := by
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

/-! ## Deletion certificates -/

/-- Row d gives the positions on a Hamilton cycle with vertex d removed.
    Columns 0..32 are X and columns 33..65 are Y. The removed position
    is coded by 65. All rows are checked below, independently of how
    these numbers were found. -/
def table : List (List Nat) :=
  [[65, 3, 2, 7, 6, 11, 10, 15, 14, 19, 18, 23, 22, 27, 26, 31, 30, 35, 34, 39, 38, 43, 42, 47, 46, 51, 50, 55, 54, 59, 58, 63, 62,
    0, 1, 5, 4, 8, 9, 13, 12, 16, 17, 21, 20, 24, 25, 29, 28, 32, 33, 37, 36, 40, 41, 45, 44, 48, 49, 53, 52, 56, 57, 61, 60, 64],
   [0, 65, 3, 4, 8, 9, 10, 15, 16, 17, 18, 23, 24, 25, 26, 31, 32, 33, 34, 39, 40, 41, 42, 47, 48, 49, 50, 55, 56, 57, 58, 63, 64,
    1, 2, 7, 6, 5, 11, 12, 13, 14, 19, 20, 21, 22, 27, 28, 29, 30, 35, 36, 37, 38, 43, 44, 45, 46, 51, 52, 53, 54, 59, 60, 61, 62],
   [0, 1, 65, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64,
    5, 4, 3, 2, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6],
   [0, 1, 2, 65, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64,
    4, 3, 35, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5],
   [0, 64, 60, 59, 65, 55, 56, 51, 52, 47, 48, 43, 44, 39, 40, 35, 36, 31, 32, 27, 28, 23, 24, 19, 20, 15, 16, 11, 12, 7, 8, 3, 4,
    1, 61, 62, 63, 58, 57, 53, 54, 50, 49, 45, 46, 42, 41, 37, 38, 34, 33, 29, 30, 26, 25, 21, 22, 18, 17, 13, 14, 10, 9, 5, 6, 2],
   [0, 4, 3, 8, 7, 65, 11, 12, 16, 17, 18, 23, 24, 25, 26, 31, 32, 33, 34, 39, 40, 41, 42, 47, 48, 49, 50, 55, 56, 57, 58, 63, 64,
    1, 2, 6, 5, 9, 10, 15, 14, 13, 19, 20, 21, 22, 27, 28, 29, 30, 35, 36, 37, 38, 43, 44, 45, 46, 51, 52, 53, 54, 59, 60, 61, 62],
   [0, 1, 2, 3, 4, 5, 65, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64,
    13, 12, 11, 10, 9, 8, 7, 6, 38, 37, 36, 35, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14],
   [0, 1, 2, 3, 4, 5, 6, 65, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64,
    12, 11, 10, 9, 8, 7, 39, 38, 37, 36, 35, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13],
   [0, 64, 63, 58, 57, 56, 52, 51, 65, 47, 48, 43, 44, 39, 40, 35, 36, 31, 32, 27, 28, 23, 24, 19, 20, 15, 16, 11, 12, 7, 8, 3, 4,
    1, 62, 61, 60, 59, 53, 54, 55, 50, 49, 45, 46, 42, 41, 37, 38, 34, 33, 29, 30, 26, 25, 21, 22, 18, 17, 13, 14, 10, 9, 5, 6, 2],
   [0, 4, 3, 8, 7, 12, 11, 16, 15, 65, 19, 20, 24, 25, 26, 31, 32, 33, 34, 39, 40, 41, 42, 47, 48, 49, 50, 55, 56, 57, 58, 63, 64,
    1, 2, 6, 5, 9, 10, 14, 13, 17, 18, 23, 22, 21, 27, 28, 29, 30, 35, 36, 37, 38, 43, 44, 45, 46, 51, 52, 53, 54, 59, 60, 61, 62],
   [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 65, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64,
    21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22],
   [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 65, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64,
    20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21],
   [0, 64, 63, 58, 57, 56, 55, 50, 49, 48, 44, 43, 65, 39, 40, 35, 36, 31, 32, 27, 28, 23, 24, 19, 20, 15, 16, 11, 12, 7, 8, 3, 4,
    1, 62, 61, 60, 59, 54, 53, 52, 51, 45, 46, 47, 42, 41, 37, 38, 34, 33, 29, 30, 26, 25, 21, 22, 18, 17, 13, 14, 10, 9, 5, 6, 2],
   [0, 4, 3, 8, 7, 12, 11, 16, 15, 20, 19, 24, 23, 65, 27, 28, 32, 33, 34, 39, 40, 41, 42, 47, 48, 49, 50, 55, 56, 57, 58, 63, 64,
    1, 2, 6, 5, 9, 10, 14, 13, 17, 18, 22, 21, 25, 26, 31, 30, 29, 35, 36, 37, 38, 43, 44, 45, 46, 51, 52, 53, 54, 59, 60, 61, 62],
   [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 65, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64,
    29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33, 32, 31, 30],
   [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 65, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64,
    28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33, 32, 31, 30, 29],
   [0, 64, 63, 58, 57, 56, 55, 50, 49, 48, 47, 42, 41, 40, 36, 35, 65, 31, 32, 27, 28, 23, 24, 19, 20, 15, 16, 11, 12, 7, 8, 3, 4,
    1, 62, 61, 60, 59, 54, 53, 52, 51, 46, 45, 44, 43, 37, 38, 39, 34, 33, 29, 30, 26, 25, 21, 22, 18, 17, 13, 14, 10, 9, 5, 6, 2],
   [0, 4, 3, 8, 7, 12, 11, 16, 15, 20, 19, 24, 23, 28, 27, 32, 31, 65, 35, 36, 40, 41, 42, 47, 48, 49, 50, 55, 56, 57, 58, 63, 64,
    1, 2, 6, 5, 9, 10, 14, 13, 17, 18, 22, 21, 25, 26, 30, 29, 33, 34, 39, 38, 37, 43, 44, 45, 46, 51, 52, 53, 54, 59, 60, 61, 62],
   [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 65, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64,
    37, 36, 35, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38],
   [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 65, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64,
    36, 35, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37],
   [0, 64, 63, 58, 57, 56, 55, 50, 49, 48, 47, 42, 41, 40, 39, 34, 33, 32, 28, 27, 65, 23, 24, 19, 20, 15, 16, 11, 12, 7, 8, 3, 4,
    1, 62, 61, 60, 59, 54, 53, 52, 51, 46, 45, 44, 43, 38, 37, 36, 35, 29, 30, 31, 26, 25, 21, 22, 18, 17, 13, 14, 10, 9, 5, 6, 2],
   [0, 4, 3, 8, 7, 12, 11, 16, 15, 20, 19, 24, 23, 28, 27, 32, 31, 36, 35, 40, 39, 65, 43, 44, 48, 49, 50, 55, 56, 57, 58, 63, 64,
    1, 2, 6, 5, 9, 10, 14, 13, 17, 18, 22, 21, 25, 26, 30, 29, 33, 34, 38, 37, 41, 42, 47, 46, 45, 51, 52, 53, 54, 59, 60, 61, 62],
   [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 65, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64,
    45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 54, 53, 52, 51, 50, 49, 48, 47, 46],
   [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 65, 56, 57, 58, 59, 60, 61, 62, 63, 64,
    44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45],
   [0, 64, 63, 58, 57, 56, 55, 50, 49, 48, 47, 42, 41, 40, 39, 34, 33, 32, 31, 26, 25, 24, 20, 19, 65, 15, 16, 11, 12, 7, 8, 3, 4,
    1, 62, 61, 60, 59, 54, 53, 52, 51, 46, 45, 44, 43, 38, 37, 36, 35, 30, 29, 28, 27, 21, 22, 23, 18, 17, 13, 14, 10, 9, 5, 6, 2],
   [0, 4, 3, 8, 7, 12, 11, 16, 15, 20, 19, 24, 23, 28, 27, 32, 31, 36, 35, 40, 39, 44, 43, 48, 47, 65, 51, 52, 56, 57, 58, 63, 64,
    1, 2, 6, 5, 9, 10, 14, 13, 17, 18, 22, 21, 25, 26, 30, 29, 33, 34, 38, 37, 41, 42, 46, 45, 49, 50, 55, 54, 53, 59, 60, 61, 62],
   [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 65, 59, 60, 61, 62, 63, 64,
    53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33, 32, 31, 30, 29, 28, 27, 26, 58, 57, 56, 55, 54],
   [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 65, 60, 61, 62, 63, 64,
    52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33, 32, 31, 30, 29, 28, 27, 59, 58, 57, 56, 55, 54, 53],
   [0, 64, 63, 58, 57, 56, 55, 50, 49, 48, 47, 42, 41, 40, 39, 34, 33, 32, 31, 26, 25, 24, 23, 18, 17, 16, 12, 11, 65, 7, 8, 3, 4,
    1, 62, 61, 60, 59, 54, 53, 52, 51, 46, 45, 44, 43, 38, 37, 36, 35, 30, 29, 28, 27, 22, 21, 20, 19, 13, 14, 15, 10, 9, 5, 6, 2],
   [0, 4, 3, 8, 7, 12, 11, 16, 15, 20, 19, 24, 23, 28, 27, 32, 31, 36, 35, 40, 39, 44, 43, 48, 47, 52, 51, 56, 55, 65, 59, 60, 64,
    1, 2, 6, 5, 9, 10, 14, 13, 17, 18, 22, 21, 25, 26, 30, 29, 33, 34, 38, 37, 41, 42, 46, 45, 49, 50, 54, 53, 57, 58, 63, 62, 61],
   [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 65, 63, 64,
    61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33, 32, 31, 30, 62],
   [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 65, 64,
    60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33, 32, 31, 63, 62, 61],
   [0, 64, 63, 58, 57, 56, 55, 50, 49, 48, 47, 42, 41, 40, 39, 34, 33, 32, 31, 26, 25, 24, 23, 18, 17, 16, 15, 10, 9, 8, 4, 3, 65,
    1, 62, 61, 60, 59, 54, 53, 52, 51, 46, 45, 44, 43, 38, 37, 36, 35, 30, 29, 28, 27, 22, 21, 20, 19, 14, 13, 12, 11, 5, 6, 7, 2],
   [0, 1, 2, 7, 8, 9, 10, 15, 16, 17, 18, 23, 24, 25, 26, 31, 32, 33, 34, 39, 40, 41, 42, 47, 48, 49, 50, 55, 56, 57, 58, 63, 64,
    65, 3, 4, 5, 6, 11, 12, 13, 14, 19, 20, 21, 22, 27, 28, 29, 30, 35, 36, 37, 38, 43, 44, 45, 46, 51, 52, 53, 54, 59, 60, 61, 62],
   [0, 64, 63, 62, 61, 55, 56, 51, 52, 47, 48, 43, 44, 39, 40, 35, 36, 31, 32, 27, 28, 23, 24, 19, 20, 15, 16, 11, 12, 7, 8, 3, 4,
    1, 65, 60, 59, 58, 57, 53, 54, 50, 49, 45, 46, 42, 41, 37, 38, 34, 33, 29, 30, 26, 25, 21, 22, 18, 17, 13, 14, 10, 9, 5, 6, 2],
   [0, 4, 3, 7, 8, 9, 10, 15, 16, 17, 18, 23, 24, 25, 26, 31, 32, 33, 34, 39, 40, 41, 42, 47, 48, 49, 50, 55, 56, 57, 58, 63, 64,
    1, 2, 65, 5, 6, 11, 12, 13, 14, 19, 20, 21, 22, 27, 28, 29, 30, 35, 36, 37, 38, 43, 44, 45, 46, 51, 52, 53, 54, 59, 60, 61, 62],
   [0, 64, 63, 59, 60, 55, 56, 51, 52, 47, 48, 43, 44, 39, 40, 35, 36, 31, 32, 27, 28, 23, 24, 19, 20, 15, 16, 11, 12, 7, 8, 3, 4,
    1, 62, 61, 65, 58, 57, 53, 54, 50, 49, 45, 46, 42, 41, 37, 38, 34, 33, 29, 30, 26, 25, 21, 22, 18, 17, 13, 14, 10, 9, 5, 6, 2],
   [0, 5, 6, 7, 8, 9, 10, 15, 16, 17, 18, 23, 24, 25, 26, 31, 32, 33, 34, 39, 40, 41, 42, 47, 48, 49, 50, 55, 56, 57, 58, 63, 64,
    1, 2, 3, 4, 65, 11, 12, 13, 14, 19, 20, 21, 22, 27, 28, 29, 30, 35, 36, 37, 38, 43, 44, 45, 46, 51, 52, 53, 54, 59, 60, 61, 62],
   [0, 64, 63, 58, 57, 56, 55, 54, 53, 47, 48, 43, 44, 39, 40, 35, 36, 31, 32, 27, 28, 23, 24, 19, 20, 15, 16, 11, 12, 7, 8, 3, 4,
    1, 62, 61, 60, 59, 65, 52, 51, 50, 49, 45, 46, 42, 41, 37, 38, 34, 33, 29, 30, 26, 25, 21, 22, 18, 17, 13, 14, 10, 9, 5, 6, 2],
   [0, 4, 3, 8, 7, 12, 11, 15, 16, 17, 18, 23, 24, 25, 26, 31, 32, 33, 34, 39, 40, 41, 42, 47, 48, 49, 50, 55, 56, 57, 58, 63, 64,
    1, 2, 6, 5, 9, 10, 65, 13, 14, 19, 20, 21, 22, 27, 28, 29, 30, 35, 36, 37, 38, 43, 44, 45, 46, 51, 52, 53, 54, 59, 60, 61, 62],
   [0, 64, 63, 58, 57, 56, 55, 51, 52, 47, 48, 43, 44, 39, 40, 35, 36, 31, 32, 27, 28, 23, 24, 19, 20, 15, 16, 11, 12, 7, 8, 3, 4,
    1, 62, 61, 60, 59, 54, 53, 65, 50, 49, 45, 46, 42, 41, 37, 38, 34, 33, 29, 30, 26, 25, 21, 22, 18, 17, 13, 14, 10, 9, 5, 6, 2],
   [0, 4, 3, 8, 7, 13, 14, 15, 16, 17, 18, 23, 24, 25, 26, 31, 32, 33, 34, 39, 40, 41, 42, 47, 48, 49, 50, 55, 56, 57, 58, 63, 64,
    1, 2, 6, 5, 9, 10, 11, 12, 65, 19, 20, 21, 22, 27, 28, 29, 30, 35, 36, 37, 38, 43, 44, 45, 46, 51, 52, 53, 54, 59, 60, 61, 62],
   [0, 64, 63, 58, 57, 56, 55, 50, 49, 48, 47, 46, 45, 39, 40, 35, 36, 31, 32, 27, 28, 23, 24, 19, 20, 15, 16, 11, 12, 7, 8, 3, 4,
    1, 62, 61, 60, 59, 54, 53, 52, 51, 65, 44, 43, 42, 41, 37, 38, 34, 33, 29, 30, 26, 25, 21, 22, 18, 17, 13, 14, 10, 9, 5, 6, 2],
   [0, 4, 3, 8, 7, 12, 11, 16, 15, 20, 19, 23, 24, 25, 26, 31, 32, 33, 34, 39, 40, 41, 42, 47, 48, 49, 50, 55, 56, 57, 58, 63, 64,
    1, 2, 6, 5, 9, 10, 14, 13, 17, 18, 65, 21, 22, 27, 28, 29, 30, 35, 36, 37, 38, 43, 44, 45, 46, 51, 52, 53, 54, 59, 60, 61, 62],
   [0, 64, 63, 58, 57, 56, 55, 50, 49, 48, 47, 43, 44, 39, 40, 35, 36, 31, 32, 27, 28, 23, 24, 19, 20, 15, 16, 11, 12, 7, 8, 3, 4,
    1, 62, 61, 60, 59, 54, 53, 52, 51, 46, 45, 65, 42, 41, 37, 38, 34, 33, 29, 30, 26, 25, 21, 22, 18, 17, 13, 14, 10, 9, 5, 6, 2],
   [0, 4, 3, 8, 7, 12, 11, 16, 15, 21, 22, 23, 24, 25, 26, 31, 32, 33, 34, 39, 40, 41, 42, 47, 48, 49, 50, 55, 56, 57, 58, 63, 64,
    1, 2, 6, 5, 9, 10, 14, 13, 17, 18, 19, 20, 65, 27, 28, 29, 30, 35, 36, 37, 38, 43, 44, 45, 46, 51, 52, 53, 54, 59, 60, 61, 62],
   [0, 64, 63, 58, 57, 56, 55, 50, 49, 48, 47, 42, 41, 40, 39, 38, 37, 31, 32, 27, 28, 23, 24, 19, 20, 15, 16, 11, 12, 7, 8, 3, 4,
    1, 62, 61, 60, 59, 54, 53, 52, 51, 46, 45, 44, 43, 65, 36, 35, 34, 33, 29, 30, 26, 25, 21, 22, 18, 17, 13, 14, 10, 9, 5, 6, 2],
   [0, 4, 3, 8, 7, 12, 11, 16, 15, 20, 19, 24, 23, 28, 27, 31, 32, 33, 34, 39, 40, 41, 42, 47, 48, 49, 50, 55, 56, 57, 58, 63, 64,
    1, 2, 6, 5, 9, 10, 14, 13, 17, 18, 22, 21, 25, 26, 65, 29, 30, 35, 36, 37, 38, 43, 44, 45, 46, 51, 52, 53, 54, 59, 60, 61, 62],
   [0, 64, 63, 58, 57, 56, 55, 50, 49, 48, 47, 42, 41, 40, 39, 35, 36, 31, 32, 27, 28, 23, 24, 19, 20, 15, 16, 11, 12, 7, 8, 3, 4,
    1, 62, 61, 60, 59, 54, 53, 52, 51, 46, 45, 44, 43, 38, 37, 65, 34, 33, 29, 30, 26, 25, 21, 22, 18, 17, 13, 14, 10, 9, 5, 6, 2],
   [0, 4, 3, 8, 7, 12, 11, 16, 15, 20, 19, 24, 23, 29, 30, 31, 32, 33, 34, 39, 40, 41, 42, 47, 48, 49, 50, 55, 56, 57, 58, 63, 64,
    1, 2, 6, 5, 9, 10, 14, 13, 17, 18, 22, 21, 25, 26, 27, 28, 65, 35, 36, 37, 38, 43, 44, 45, 46, 51, 52, 53, 54, 59, 60, 61, 62],
   [0, 64, 63, 58, 57, 56, 55, 50, 49, 48, 47, 42, 41, 40, 39, 34, 33, 32, 31, 30, 29, 23, 24, 19, 20, 15, 16, 11, 12, 7, 8, 3, 4,
    1, 62, 61, 60, 59, 54, 53, 52, 51, 46, 45, 44, 43, 38, 37, 36, 35, 65, 28, 27, 26, 25, 21, 22, 18, 17, 13, 14, 10, 9, 5, 6, 2],
   [0, 4, 3, 8, 7, 12, 11, 16, 15, 20, 19, 24, 23, 28, 27, 32, 31, 36, 35, 39, 40, 41, 42, 47, 48, 49, 50, 55, 56, 57, 58, 63, 64,
    1, 2, 6, 5, 9, 10, 14, 13, 17, 18, 22, 21, 25, 26, 30, 29, 33, 34, 65, 37, 38, 43, 44, 45, 46, 51, 52, 53, 54, 59, 60, 61, 62],
   [0, 64, 63, 58, 57, 56, 55, 50, 49, 48, 47, 42, 41, 40, 39, 34, 33, 32, 31, 27, 28, 23, 24, 19, 20, 15, 16, 11, 12, 7, 8, 3, 4,
    1, 62, 61, 60, 59, 54, 53, 52, 51, 46, 45, 44, 43, 38, 37, 36, 35, 30, 29, 65, 26, 25, 21, 22, 18, 17, 13, 14, 10, 9, 5, 6, 2],
   [0, 4, 3, 8, 7, 12, 11, 16, 15, 20, 19, 24, 23, 28, 27, 32, 31, 37, 38, 39, 40, 41, 42, 47, 48, 49, 50, 55, 56, 57, 58, 63, 64,
    1, 2, 6, 5, 9, 10, 14, 13, 17, 18, 22, 21, 25, 26, 30, 29, 33, 34, 35, 36, 65, 43, 44, 45, 46, 51, 52, 53, 54, 59, 60, 61, 62],
   [0, 64, 63, 58, 57, 56, 55, 50, 49, 48, 47, 42, 41, 40, 39, 34, 33, 32, 31, 26, 25, 24, 23, 22, 21, 15, 16, 11, 12, 7, 8, 3, 4,
    1, 62, 61, 60, 59, 54, 53, 52, 51, 46, 45, 44, 43, 38, 37, 36, 35, 30, 29, 28, 27, 65, 20, 19, 18, 17, 13, 14, 10, 9, 5, 6, 2],
   [0, 4, 3, 8, 7, 12, 11, 16, 15, 20, 19, 24, 23, 28, 27, 32, 31, 36, 35, 40, 39, 44, 43, 47, 48, 49, 50, 55, 56, 57, 58, 63, 64,
    1, 2, 6, 5, 9, 10, 14, 13, 17, 18, 22, 21, 25, 26, 30, 29, 33, 34, 38, 37, 41, 42, 65, 45, 46, 51, 52, 53, 54, 59, 60, 61, 62],
   [0, 64, 63, 58, 57, 56, 55, 50, 49, 48, 47, 42, 41, 40, 39, 34, 33, 32, 31, 26, 25, 24, 23, 19, 20, 15, 16, 11, 12, 7, 8, 3, 4,
    1, 62, 61, 60, 59, 54, 53, 52, 51, 46, 45, 44, 43, 38, 37, 36, 35, 30, 29, 28, 27, 22, 21, 65, 18, 17, 13, 14, 10, 9, 5, 6, 2],
   [0, 4, 3, 8, 7, 12, 11, 16, 15, 20, 19, 24, 23, 28, 27, 32, 31, 36, 35, 40, 39, 45, 46, 47, 48, 49, 50, 55, 56, 57, 58, 63, 64,
    1, 2, 6, 5, 9, 10, 14, 13, 17, 18, 22, 21, 25, 26, 30, 29, 33, 34, 38, 37, 41, 42, 43, 44, 65, 51, 52, 53, 54, 59, 60, 61, 62],
   [0, 64, 63, 58, 57, 56, 55, 50, 49, 48, 47, 42, 41, 40, 39, 34, 33, 32, 31, 26, 25, 24, 23, 18, 17, 16, 15, 14, 13, 7, 8, 3, 4,
    1, 62, 61, 60, 59, 54, 53, 52, 51, 46, 45, 44, 43, 38, 37, 36, 35, 30, 29, 28, 27, 22, 21, 20, 19, 65, 12, 11, 10, 9, 5, 6, 2],
   [0, 4, 3, 8, 7, 12, 11, 16, 15, 20, 19, 24, 23, 28, 27, 32, 31, 36, 35, 40, 39, 44, 43, 48, 47, 52, 51, 55, 56, 57, 58, 63, 64,
    1, 2, 6, 5, 9, 10, 14, 13, 17, 18, 22, 21, 25, 26, 30, 29, 33, 34, 38, 37, 41, 42, 46, 45, 49, 50, 65, 53, 54, 59, 60, 61, 62],
   [0, 64, 63, 58, 57, 56, 55, 50, 49, 48, 47, 42, 41, 40, 39, 34, 33, 32, 31, 26, 25, 24, 23, 18, 17, 16, 15, 11, 12, 7, 8, 3, 4,
    1, 62, 61, 60, 59, 54, 53, 52, 51, 46, 45, 44, 43, 38, 37, 36, 35, 30, 29, 28, 27, 22, 21, 20, 19, 14, 13, 65, 10, 9, 5, 6, 2],
   [0, 4, 3, 8, 7, 12, 11, 16, 15, 20, 19, 24, 23, 28, 27, 32, 31, 36, 35, 40, 39, 44, 43, 48, 47, 53, 54, 55, 56, 57, 58, 63, 64,
    1, 2, 6, 5, 9, 10, 14, 13, 17, 18, 22, 21, 25, 26, 30, 29, 33, 34, 38, 37, 41, 42, 46, 45, 49, 50, 51, 52, 65, 59, 60, 61, 62],
   [0, 64, 63, 58, 57, 56, 55, 50, 49, 48, 47, 42, 41, 40, 39, 34, 33, 32, 31, 26, 25, 24, 23, 18, 17, 16, 15, 10, 9, 8, 7, 6, 5,
    1, 62, 61, 60, 59, 54, 53, 52, 51, 46, 45, 44, 43, 38, 37, 36, 35, 30, 29, 28, 27, 22, 21, 20, 19, 14, 13, 12, 11, 65, 4, 3, 2],
   [0, 4, 3, 8, 7, 12, 11, 16, 15, 20, 19, 24, 23, 28, 27, 32, 31, 36, 35, 40, 39, 44, 43, 48, 47, 52, 51, 56, 55, 60, 59, 63, 64,
    1, 2, 6, 5, 9, 10, 14, 13, 17, 18, 22, 21, 25, 26, 30, 29, 33, 34, 38, 37, 41, 42, 46, 45, 49, 50, 54, 53, 57, 58, 65, 61, 62],
   [0, 64, 63, 58, 57, 56, 55, 50, 49, 48, 47, 42, 41, 40, 39, 34, 33, 32, 31, 26, 25, 24, 23, 18, 17, 16, 15, 10, 9, 8, 7, 3, 4,
    1, 62, 61, 60, 59, 54, 53, 52, 51, 46, 45, 44, 43, 38, 37, 36, 35, 30, 29, 28, 27, 22, 21, 20, 19, 14, 13, 12, 11, 6, 5, 65, 2],
   [0, 4, 3, 8, 7, 12, 11, 16, 15, 20, 19, 24, 23, 28, 27, 32, 31, 36, 35, 40, 39, 44, 43, 48, 47, 52, 51, 56, 55, 61, 62, 63, 64,
    1, 2, 6, 5, 9, 10, 14, 13, 17, 18, 22, 21, 25, 26, 30, 29, 33, 34, 38, 37, 41, 42, 46, 45, 49, 50, 54, 53, 57, 58, 59, 60, 65]]

def code (v : V) : Nat := if v.1 then 33 + v.2.val else v.2.val

def ranks (d : V) : List Nat := table.getD (code d) []
def rank (d v : V) : Nat := (ranks d).getD (code v) 66
def bef (n i : Nat) := if i = 0 then n-1 else i-1
def aft (n i : Nat) := if i = n-1 then 0 else i+1

/-- Label a cycle edge by the index of its starting point in the tour,
    irrespective of the reference orientation. Other edges get n. -/
def tag (W : Wiring) (n : Nat) (r : V → Nat) (e : E) : Nat :=
  let i := r (tailEnd e)
  let j := r (headEnd W e)
  if aft n i = j then i else if aft n j = i then j else n

def Fits (n i a b c : Nat) : Prop :=
  (a = bef n i ∧ b = i ∧ c = n) ∨ (a = bef n i ∧ c = i ∧ b = n) ∨
  (b = bef n i ∧ a = i ∧ c = n) ∨ (b = bef n i ∧ c = i ∧ a = n) ∨
  (c = bef n i ∧ a = i ∧ b = n) ∨ (c = bef n i ∧ b = i ∧ a = n)

instance (n i a b c : Nat) : Decidable (Fits n i a b c) := by unfold Fits; infer_instance

def validAt (W : Wiring) (d v : V) : Prop :=
  let t := incident W v
  let i := rank d v
  i < 65 ∧ (ranks d).idxOf i = code v ∧
  Fits 65 i (tag W 65 (rank d) t.1) (tag W 65 (rank d) t.2.1) (tag W 65 (rank d) t.2.2)

instance (W : Wiring) (d v : V) : Decidable (validAt W d v) := by
  unfold validAt; dsimp only; infer_instance

def Valid (d : V) : Prop := rank d d = 65 ∧ ∀ v, v ≠ d → validAt wiring d v
instance (d : V) : Decidable (Valid d) := by unfold Valid; infer_instance

/-- Break the odd tour at r. Reverse the alternating colours before r,
    and give the edges outside the tour the third colour. -/
def paint (n r j : Nat) : Colour :=
  if j = n then 2 else ⟨(j + (if j < r then 1 else 0)) % 2, by omega⟩

theorem alternate (r i : Nat) (hr : r < 65) (hi : i < 65) (hne : i ≠ r) :
    distinct (paint 65 r (bef 65 i)) (paint 65 r i) (paint 65 r 65) := by
  have check : ∀ a b : Fin 65, b.val ≠ a.val →
      distinct (paint 65 a.val (bef 65 b.val)) (paint 65 a.val b.val) (paint 65 a.val 65) := by decide +kernel
  exact check ⟨r,hr⟩ ⟨i,hi⟩ hne

theorem permute {n i : Nat} {f : Nat → Colour} {a b c : Nat}
    (pat : Fits n i a b c) (h : distinct (f (bef n i)) (f i) (f n)) :
    distinct (f a) (f b) (f c) := by
  unfold distinct at *
  unfold Fits at pat
  grind

theorem code_inj : ∀ u v, code u = code v → u = v := by decide +kernel


/-- We colour even the stubs at a retained vertex. No condition is
    imposed at either deleted vertex. -/
def StubColouring (W : Wiring) : Prop :=
  ∀ d w : V, d ≠ w → ∃ f : E → Colour, ∀ v, v ≠ d → v ≠ w → properAt W f v

theorem deletion_colours (ok : ∀ d, Valid d) : StubColouring wiring := by
  intro d w hdw
  refine ⟨fun e => paint 65 (rank d w) (tag wiring 65 (rank d) e), ?_⟩
  intro v hv hvw
  obtain ⟨hi,ei,pat⟩ := (ok d).2 v hv
  obtain ⟨hr,er,_⟩ := (ok d).2 w (Ne.symm hdw)
  have hn : rank d v ≠ rank d w := by
    intro he
    rw [he] at ei
    exact hvw (code_inj v w (ei.symm.trans er))
  unfold properAt
  change distinct (paint 65 (rank d w) (tag wiring 65 (rank d) (incident wiring v).1))
    (paint 65 (rank d w) (tag wiring 65 (rank d) (incident wiring v).2.1))
    (paint 65 (rank d w) (tag wiring 65 (rank d) (incident wiring v).2.2))
  exact permute (f := paint 65 (rank d w)) pat (alternate _ _ hr hi hn)

set_option maxHeartbeats 32000000 in
theorem all_tours : ∀ d, Valid d := by decide +kernel

/-- A cyclic ordering of the retained vertices. Their ranks are distinct
    in 0..n-1. At every vertex the two edges to the previous and next ranks
    occur, in either orientation, and the third edge is outside the tour. -/
def HasTour (W : Wiring) (n : Nat) (keep : V → Prop) : Prop :=
  ∃ r : V → Nat, (∀ v, keep v ↔ r v < n) ∧
    (∀ v w, keep v → keep w → r v = r w → v = w) ∧
    ∀ v, keep v → let t := incident W v
                  Fits n (r v) (tag W n r t.1) (tag W n r t.2.1) (tag W n r t.2.2)

def Hypohamiltonian (W : Wiring) : Prop :=
  ¬ HasTour W 66 (fun _ => True) ∧ ∀ d, HasTour W 65 (fun v => v ≠ d)

theorem deletion_tours (d : V) : HasTour wiring 65 (fun v => v ≠ d) := by
  refine ⟨rank d, ?_, ?_, ?_⟩
  · intro v
    refine ⟨fun h => ((all_tours d).2 v h).1, ?_⟩
    intro hv he
    rw [he, (all_tours d).1] at hv
    omega
  · intro v w hv hw he
    have vi := ((all_tours d).2 v hv).2.1
    have wi := ((all_tours d).2 w hw).2.1
    rw [he] at vi
    exact code_inj v w (vi.symm.trans wi)
  · exact fun v hv => ((all_tours d).2 v hv).2.2

theorem hypohamiltonian : Hypohamiltonian wiring := by
  refine ⟨?_, deletion_tours⟩
  rintro ⟨r,hr,_,h⟩
  apply not_colourable
  refine ⟨fun e => paint 66 0 (tag wiring 66 r e), ?_⟩
  intro v
  have even : ∀ i : Fin 66,
      distinct (paint 66 0 (bef 66 i.val)) (paint 66 0 i.val) (paint 66 0 66) := by
    decide +kernel
  exact permute (f := paint 66 0) (h v trivial) (even ⟨r v,(hr v).mp trivial⟩)

/-! ## Graph properties and conclusion -/

/-- The incidence list is exact for each vertex, with three distinct
    neighbours and no loops. -/
def touches (W : Wiring) (v : V) (e : E) : Prop :=
  tailEnd e = v ∨ headEnd W e = v
instance (W : Wiring) (v : V) (e : E) : Decidable (touches W v e) := by
  unfold touches; infer_instance

def joins (W : Wiring) (v u : V) (e : E) : Prop :=
  (tailEnd e = v ∧ headEnd W e = u) ∨ (tailEnd e = u ∧ headEnd W e = v)
instance (W : Wiring) (v u : V) (e : E) : Decidable (joins W v u e) := by
  unfold joins; infer_instance

def Cubic (W : Wiring) : Prop :=
  ∀ v, let t := incident W v
       distinct t.1 t.2.1 t.2.2 ∧ distinct (back v) (ahead v) (side W v) ∧
       joins W v (back v) t.1 ∧ joins W v (ahead v) t.2.1 ∧ joins W v (side W v) t.2.2 ∧
       (∀ e, touches W v e ↔ e = t.1 ∨ e = t.2.1 ∨ e = t.2.2)

theorem cubic : Cubic wiring := by
  unfold Cubic
  decide +kernel

/-- Connectivity in cut form. -/
def Connected (W : Wiring) : Prop :=
  ∀ s, cutSize W s = 0 → ∀ u v, s u = s v

theorem connected (W : Wiring) : Connected W := by
  intro s hc
  unfold cutSize at hc
  have hx : Flat (xSide s) := by
    apply Classical.byContradiction
    intro hn
    have := ring_cost (xSide s) hn
    omega
  have hy : Flat (ySide s) := by
    apply Classical.byContradiction
    intro hn
    have := ring_cost (ySide s) hn
    omega
  have hm : count (splitM W s) = 0 := by omega
  have he := List.countP_eq_zero.mp hm 0 (List.mem_finRange 0)
  simp [splitM,hy (W.xy 0)] at he
  have same (u : V) : s u = ySide s 0 := by
    rcases u with ⟨b,i⟩
    cases b
    · exact (hx i).trans he
    · exact hy i
  exact fun u v => (same u).trans (same v).symm

/-- An induced edge survives exactly when it avoids both deleted vertices. -/
def survives (W : Wiring) (d w : V) (e : E) : Prop :=
  ¬ touches W d e ∧ ¬ touches W w e

def Bicritical (W : Wiring) : Prop :=
  ∀ d w : V, d ≠ w → ∃ f : E → Colour,
    ∀ v e e', touches W v e → touches W v e' → e ≠ e' →
    survives W d w e → survives W d w e' → f e ≠ f e'

theorem induces {W : Wiring} (h : Cubic W) (col : StubColouring W) : Bicritical W := by
  intro d w hdw
  obtain ⟨f,hf⟩ := col d w hdw
  refine ⟨f, ?_⟩
  intro v e e' h₁ h₂ he hv _
  have hd : v ≠ d := by intro a; subst v; exact hv.1 h₁
  have hw : v ≠ w := by intro a; subst v; exact hv.2 h₁
  have good := hf v hd hw
  change distinct (f (incident W v).1) (f (incident W v).2.1) (f (incident W v).2.2) at good
  have loc := (h v).2.2.2.2.2
  have t := (loc e).mp h₁
  have t' := (loc e').mp h₂
  unfold distinct at good
  grind

/-- In a simple cubic graph, any cut with both shores of size at least
    two and fewer than four edges would have cycles on both shores. -/
def Snark (W : Wiring) : Prop :=
  Connected W ∧ Cubic W ∧ LargeGirth W ∧ SmallCuts W ∧ ¬ Colourable W

def Almost (W : Wiring) (g : Group) : Prop :=
  ∀ b : V → A, total g b = 0 → (∃ v, b v ≠ 0) → Admissible W g b

theorem witnesses :
    (∀ g, total g (demand g) = 0 ∧
      vertices.countP (fun v => demand g v != 0) = 16 ∧ ¬ Admissible wiring g (demand g)) ∧
    (∀ v, demand K v = 0 ↔ demand C v = 0) :=
  ⟨fun g => ⟨balanced g,(support.2 g).2,impossible g⟩,support.1⟩

theorem graph_size :
    vertices.length = 66 ∧ vertices.Nodup ∧ (∀ v, v ∈ vertices) ∧
    let es := (List.finRange 33).map X ++ (List.finRange 33).map Y ++ (List.finRange 33).map M
    es.length = 99 ∧ es.Nodup ∧ (∀ e, e ∈ es) := by decide +kernel

/-- A single graph refutes both parts of Problem 7.1. -/
theorem counterexample : Snark wiring ∧ Bicritical wiring ∧ Hypohamiltonian wiring ∧
    ¬ Almost wiring K ∧ ¬ Almost wiring C := by
  have fail (g : Group) : ¬ Almost wiring g :=
    fun h => impossible g (h (demand g) (balanced g) ⟨(true,1), (support.2 g).1⟩)
  exact ⟨⟨connected wiring, cubic, girth, small_cuts wiring, not_colourable⟩,
    induces cubic (deletion_colours all_tours), hypohamiltonian, fail K, fail C⟩

#print axioms graph_size
#print axioms lemma4
#print axioms witnesses
#print axioms counterexample

end Snarks
