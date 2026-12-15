import Rings
namespace Rings
variable {k : Nat}
local notation "I" => Fin (4*k+5)
def back (i : I) : I := ⟨if i.val = 0 then 4*k+4 else i.val-1, by split <;> omega⟩
theorem succCase (x : I) : ((nextI x).val = x.val+1 ∧ x.val < 4*k+4) ∨
      ((nextI x).val = 0 ∧ x.val = 4*k+4) := by
    unfold nextI; split <;> simp <;> omega
@[simp] theorem np (i : I) : nextI (back i) = i := by
  have H := succCase (back i)
  apply Fin.ext
  unfold back at *
  split at H <;> simp_all <;> omega
@[simp] theorem pn (i : I) : back (nextI i) = i := by
  have H := succCase i
  apply Fin.ext
  simp only [back]
  split <;> omega
theorem five (i : I) : [back (back i),back i,i,nextI i,nextI (nextI i)].Nodup := by
  have A := succCase (back (back i))
  have B := succCase (back i)
  simp only [np] at A B
  have C := succCase i
  have D := succCase (nextI i)
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,List.nodup_nil,and_true,not_or]
  repeat' apply And.intro
  all_goals first | exact not_false | (intro h; have := congrArg Fin.val h; omega)

def mate (s : Bool) (x : I) := if s then (wires k).yx x else (wires k).xy x
@[simp] theorem flip (s : Bool) (x : I) : mate (!s) (mate s x) = x := by
  cases s
  · exact ((wires k).inv x).1
  · exact ((wires k).inv x).2

theorem avoids (s : Bool) (x : I) :
    mate s (nextI x) ≠ nextI (mate s x) ∧ nextI (mate s (nextI x)) ≠ mate s x := by
  cases s
  · exact noSquare x
  · let w := wires k
    change w.yx (nextI x) ≠ nextI (w.yx x) ∧ nextI (w.yx (nextI x)) ≠ w.yx x
    constructor
    · intro e
      apply (noSquare (w.yx x)).1
      change w.xy _ = nextI (w.xy _)
      rw [← e,(w.inv x).2,(w.inv _).2]
    · intro e
      apply (noSquare (w.yx (nextI x))).2
      change nextI (w.xy _) = w.xy _
      rw [e,(w.inv x).2,(w.inv _).2]

theorem otherFive (s : Bool) (i : I) :
    [mate s (back i),mate s i,mate s (nextI i),back (mate s i),nextI (mate s i)].Nodup := by
  have a := avoids s i
  have b := avoids s (back i)
  rw [np] at b
  have inj (x y : I) (h : mate s x = mate s y) : x = y := by
    simpa using congrArg (mate (!s)) h
  have p := five i
  have q := five (mate s i)
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,List.nodup_nil] at *
  have M (x : I) (h : x = back (mate s i)) : nextI x = mate s i := by rw [h,np]
  grind

theorem connected (c : Bool → I → Bool)
    (r : ∀ s i, c s (nextI i) = c s i)
    (m : ∀ i, c false i = c true ((wires k).xy i)) :
    ∀ s i, c s i = c false 0 := by
  have flat (s : Bool) (i : I) : c s i = c s 0 :=
    propagate (s:=c s) _ (fun j h => (r s j).trans h) (i:=0) rfl i
  intro s i
  cases s
  · exact flat _ _
  · exact (flat true i).trans ((flat true _).symm.trans (m 0).symm)
#print axioms five
#print axioms otherFive
#print axioms connected

