import Critical
namespace Tours
set_option maxHeartbeats 3000000
abbrev Bag := Nat → Nat → Nat
def plus (x y : Bag) : Bag := fun i j => x i j + y i j
local infixl:65 " ⊞ " => plus
instance : Std.Associative plus := ⟨by intros; funext i j; simp [plus,Nat.add_assoc]⟩
instance : Std.Commutative plus := ⟨by intros; funext i j; simp [plus,Nat.add_comm]⟩
def noneB : Bag := fun _ _ => 0
@[simp] theorem rightEmpty (a : Bag) : a ⊞ noneB = a := by funext i j; rfl
@[simp] theorem leftEmpty (a : Bag) : noneB ⊞ a = a := by funext i j; simp [noneB,plus]
def atB (i : Nat) (l : List Nat) : Bag := fun j v => if j = i then l.count v else 0
def whole := [2,3,4,5,6,7,8,9]
def spanB (i : Nat) : Nat → Bag
| 0 => noneB
| n+1 => spanB i n ⊞ atB (i+n) whole
abbrev Port := Nat × Bool
def adj (u v : Nat) : Bool :=
  [(4,3),(3,8),(8,5),(2,7),(7,9),(9,6),(4,9),(3,2),(8,6),(5,7)].contains (u,v) ||
  [(4,3),(3,8),(8,5),(2,7),(7,9),(9,6),(4,9),(3,2),(8,6),(5,7)].contains (v,u)
def valid (a b : Nat) (l : List Nat) :=
  l.head? == some a && l.getLast? == some b && (l.zip l.tail).all (fun p => adj p.1 p.2)
def side (i v : Nat) : Port := (if v == 4 || v == 2 then i else i+1, v == 2 || v == 6)
-- Each port denotes the midpoint of a joining edge.
inductive Route (k : Nat) : Port → Port → Bag → Prop
| skip (a) : Route k a a noneB
| link {a b c u v} : Route k a b u → Route k b c v → Route k a c (u ⊞ v)
| rev {a b u} : Route k a b u → Route k b a u
| localPath {i a b l} : i < k → valid a b l →
    Route k (side i a) (side i b) (atB i l)
| endX : Route k (k,false) (0,false) (atB k [0])
| endY : Route k (k,true) (0,true) (atB k [1])
| turn (r : Bool) : Route k (k,r) (0,!r) (atB k [0,1])

variable {k i n a b : Nat}
def Rails (k i n : Nat) (M : Bag) :=
  ∃ x y, Route k (i,false) (n,false) x ∧ Route k (i,true) (n,true) y ∧ x ⊞ y = M
theorem compose {j u v} (h : Rails k i j u) (l : Rails k j n v) :
    Rails k i n (u ⊞ v) := by
  obtain ⟨x,y,p,q,rfl⟩ := h
  obtain ⟨z,w,r,s,rfl⟩ := l
  exact ⟨_,_,p.link r,q.link s,by ac_rfl⟩
theorem sortEq {l r : List Nat} (h : (l++r).all (fun v => l.count v == r.count v)) :
    atB i l = atB i r := by
  funext j v
  by_cases hv : v ∈ l++r
  · have E := List.all_eq_true.mp h v hv
    simp [atB,beq_iff_eq.mp E]
  · simp only [List.mem_append,not_or] at hv
    simp [atB,List.count_eq_zero_of_not_mem hv.1,List.count_eq_zero_of_not_mem hv.2]
theorem appendEq (i) (l r : List Nat) : atB i l ⊞ atB i r = atB i (l++r) := by
  funext j v
  simp [atB,plus,List.count_append]
  split <;> simp
theorem rails (h : i+n ≤ k) : Rails k i (i+n) (spanB i n) := by
  induction n with
  | zero => exact ⟨_,_,.skip _,.skip _,rfl⟩
  | succ n ih =>
    apply compose (ih (by omega))
    exact ⟨_,_,.localPath (i:=i+n) (a:=4) (b:=5) (l:=[4,3,8,5]) (by omega) (by decide +kernel),
      .localPath (i:=i+n) (a:=2) (b:=6) (l:=[2,7,9,6]) (by omega) (by decide +kernel),
      by rw [appendEq]; apply sortEq; decide +kernel⟩
theorem through (h : i+n ≤ k) (t : Bool) : Route k (i,t) (i+n,t) (spanB i n) := by
  induction n with
  | zero => exact .skip _
  | succ n ih =>
    apply Route.link (ih (by omega))
    cases t
    · rw [← sortEq (i:=i+n) (l:=[4,3,2,7,9,6,8,5]) (r:=whole) (by decide +kernel)]
      exact .localPath (i:=i+n) (a:=4) (b:=5) (by omega) (by decide +kernel)
    · rw [← sortEq (i:=i+n) (l:=[2,3,4,9,7,5,8,6]) (r:=whole) (by decide +kernel)]
      exact .localPath (i:=i+n) (a:=2) (b:=6) (by omega) (by decide +kernel)

def circuit (k : Nat) (M : Bag) := ∃ p, Route k p p M

theorem single (h : a+1+b = k) {s l u v}
    (A : side a u = (a,s)) (B : side a v = (a+1,!s)) (H : valid u v l) :
    circuit k (spanB 0 a ⊞ atB a l ⊞ spanB (a+1) b ⊞ atB k [0,1]) := by
  have P := through (k:=k) (i:=0) (n:=a) (by omega) s
  rw [Nat.zero_add] at P
  have Q := through (k:=k) (i:=a+1) (n:=b) (by omega) (!s)
  rw [h] at Q
  have L := Route.localPath (k:=k) (i:=a) (by omega) H
  rw [A,B] at L
  have T := Route.turn (k:=k) (!s)
  rw [Bool.not_not] at T
  exact ⟨_,((P.link L).link Q).link T⟩

theorem double (h : a+1+b = k) {l r}
    (L : valid 4 2 l) (R : valid 5 6 r) :
    circuit k (spanB 0 a ⊞ atB a (l++r) ⊞ spanB (a+1) b ⊞ atB k [0,1]) := by
  have cap : Rails k k 0 (atB k [0,1]) :=
    ⟨_,_,.endX,.endY,appendEq k [0] [1]⟩
  have P := rails (k:=k) (i:=0) (n:=a) (by omega)
  rw [Nat.zero_add] at P
  have Q := rails (k:=k) (i:=a+1) (n:=b) (by omega)
  rw [h] at Q
  obtain ⟨x,y,X,Y,H⟩ := compose (compose Q cap) P
  have U : Route k (a,false) (a,true) (atB a l) := .localPath (i:=a) (by omega) L
  have V : Route k (a+1,false) (a+1,true) (atB a r) := .localPath (i:=a) (by omega) R
  have T := ((X.link U).link Y.rev).link V.rev
  refine ⟨(a+1,false),?_⟩
  rw [← appendEq]
  refine Eq.mpr (congrArg (Route k (a+1,false) (a+1,false)) ?_) T
  calc
    _ = (spanB (a+1) b ⊞ atB k [0,1] ⊞ spanB 0 a) ⊞ (atB a l ⊞ atB a r) := by ac_rfl
    _ = _ := by rw [← H]; ac_rfl

theorem deleted (h : a+1+b = k) (v : Nat) (lo : 2 ≤ v) (hi : v ≤ 9) :
    circuit k (spanB 0 a ⊞ atB a (whole.erase v) ⊞ spanB (a+1) b ⊞ atB k [0,1]) := by
  have E : v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 ∨ v = 7 ∨ v = 8 ∨ v = 9 := by omega
  rcases E with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rw [← sortEq (i:=a) (l:=[4,3,8,5,7,9,6]) (r:=whole.erase 2) (by decide)]
    exact single h (s:=false) (u:=4) (v:=6) rfl rfl (by decide)
  · rw [← sortEq (i:=a) (l:=[4,9,7,2]++[5,8,6]) (r:=whole.erase 3) (by decide)]
    exact double h (l:=[4,9,7,2]) (r:=[5,8,6]) (by decide) (by decide)
  · rw [← sortEq (i:=a) (l:=[2,3,8,6,9,7,5]) (r:=whole.erase 4) (by decide)]
    exact single h (s:=true) (u:=2) (v:=5) rfl rfl (by decide)
  · rw [← sortEq (i:=a) (l:=[4,9,7,2,3,8,6]) (r:=whole.erase 5) (by decide)]
    exact single h (s:=false) (u:=4) (v:=6) rfl rfl (by decide)
  · rw [← sortEq (i:=a) (l:=[2,7,9,4,3,8,5]) (r:=whole.erase 6) (by decide)]
    exact single h (s:=true) (u:=2) (v:=5) rfl rfl (by decide)
  · rw [← sortEq (i:=a) (l:=[2,3,4,9,6,8,5]) (r:=whole.erase 7) (by decide)]
    exact single h (s:=true) (u:=2) (v:=5) rfl rfl (by decide)
  · rw [← sortEq (i:=a) (l:=[4,3,2]++[5,7,9,6]) (r:=whole.erase 8) (by decide)]
    exact double h (l:=[4,3,2]) (r:=[5,7,9,6]) (by decide) (by decide)
  · rw [← sortEq (i:=a) (l:=[4,3,2,7,5,8,6]) (r:=whole.erase 9) (by decide)]
    exact single h (s:=false) (u:=4) (v:=6) rfl rfl (by decide)
theorem endDeleted (k : Nat) (x : Bool) :
    circuit k (spanB 0 k ⊞ atB k [if x then 1 else 0]) := by
  have T := through (k:=k) (i:=0) (n:=k) (by omega) x
  rw [Nat.zero_add] at T
  cases x
  · exact ⟨_,T.link .endX⟩
  · exact ⟨_,T.link .endY⟩
#print axioms deleted
#print axioms endDeleted

