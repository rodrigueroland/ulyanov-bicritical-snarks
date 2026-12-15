import Tours
import Geometry
namespace Snarks.Chain

-- Number the edges of a hypothetical spanning cycle from 0 to N-1.
-- Use N for unused edges. Even local compatibility is impossible.
abbrev Tags := Nat × Nat
def fit (n a b c : Nat) := ∃ i, i < n ∧ Fits n i a b c
inductive Ranked (n : Nat) : Nat → Tags → Tags → Prop
| stop (s) : Ranked n 0 s s
| next {x y z : Tags} {j k l u v r a b c d t : Nat} :
  fit n x.1 j a → fit n j k b → fit n k l c → fit n l y.1 d →
  fit n x.2 u b → fit n u v d → fit n v r a → fit n r y.2 c →
  Ranked n t y z → Ranked n (t+1) x z

def alt (n i : Nat) : Colour := if i = n then 2 else if i%2 = 0 then 0 else 1
def pair (n : Nat) (x : Tags) : State := (alt n x.1, alt n x.2)
theorem convertFit {k a b c v} (h : fit (8*k+2) a b c) :
    col [] v (alt (8*k+2) a) (alt (8*k+2) b) (alt (8*k+2) c) = true := by
  obtain ⟨i,hi,H⟩ := h
  have E := permute (f:=alt (8*k+2)) H (by
    unfold distinct alt bef
    split <;> (repeat' split) <;> first | omega | decide)
  simpa [col,distinct, and_assoc,and_comm,and_left_comm] using E

theorem fromRanks {k t x z} (H : Ranked (8*k+2) t x z) :
    Painted (clean t) (pair (8*k+2) x) (pair (8*k+2) z) := by
  induction H with
  | stop => exact .stop _
  | @next x y z j m l u v r a b c d t A B C D E F G H _ ih =>
    let f := alt (8*k+2)
    apply Painted.next (w:=[f j,f m,f l,f u,f v,f r,f a,f b,f c,f d]) _ ih
    simp only [tile,pair,f,Bool.and_eq_true]
    exact ⟨⟨⟨⟨⟨⟨⟨convertFit A,convertFit B⟩,convertFit C⟩,convertFit D⟩,convertFit E⟩,
      convertFit F⟩,convertFit G⟩,convertFit H⟩

theorem noHamilton (k : Nat) :
    ¬ ∃ x z e, Ranked (8*k+2) k x z ∧ fit (8*k+2) z.1 x.1 e ∧ fit (8*k+2) z.2 x.2 e := by
  rintro ⟨x,z,e,H,A,B⟩
  apply noColour k
  exact ⟨_,_,alt (8*k+2) e,fromRanks H,Bool.and_eq_true_iff.mpr ⟨convertFit A,convertFit B⟩⟩
#print axioms noHamilton
#print axioms Snarks.counterexample
#print axioms witnessesAll
#print axioms bicritical
#print axioms Tours.deleted
#print axioms Tours.endDeleted
#print axioms Rings.noSquare
#print axioms Rings.small_cuts
#print axioms corollary5
#print axioms limitZero

#print axioms Rings.five
#print axioms Rings.otherFive
#print axioms Rings.connected
#print axioms lemma2
#print axioms noFlow
#print axioms Snarks.lemma4

