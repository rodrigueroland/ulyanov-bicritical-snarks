import Probability
namespace Snarks.Chain
open Group
theorem lemma2 {g x y} (H : Realizes g (zero,zero) x y) : y = x := by
  have E := (down (p := 0) (q := 0) H).2.2 rfl rfl
  have B := balance H
  exact (show ∀ g x y, y.1 = x.1 →
    cutSum g y = sub g (cutSum g x) (weight g (zero,zero)) → y = x
      from by decide +kernel) g x y E B

theorem neutral {g x y n} (H : Walk g (List.replicate n (zero,zero)) x y) : y = x := by
  induction n generalizing x with
  | zero => cases H; rfl
  | succ n ih =>
    rw [List.replicate_succ] at H
    cases H with | step a h => exact (ih h).trans (lemma2 a)

theorem noFlow (g : Group) (n : Nat) :
    ¬ closes g (List.replicate n (zero,zero)) 0 0 := by
  rintro ⟨x,y,e,h,u,_⟩
  rw [neutral h] at u
  exact (show ∀ g a e, sub g (sub g (nz a) (nz a)) (nz e) ≠ 0 from by decide +kernel)
    g x.1 e u

def mark (d : Cell) :=
  [d.1.1,d.1.2.1,d.1.2.2.1,d.1.2.2.2,d.2.1,d.2.2.1,d.2.2.2.1,d.2.2.2.2].map (· != 0)

def marks := [false,false,false,false,true,false,false,true]
theorem witnessesAll (g : Group) (n : Nat) :
    let ds := input g ++ List.replicate n (zero,zero)
    ds.length = 8+n ∧ ds.map mark = List.replicate 8 marks ++ List.replicate n (mark (zero,zero)) ∧
    completions g ds 0 0 ∧ ¬ closes g ds 0 0 := by
  obtain ⟨L,B,H⟩ := family g n
  refine ⟨L,?_,?_,?_⟩
  · rw [List.map_append,List.map_replicate]
    exact congrArg (· ++ _) ((show ∀ g, (input g).map mark = List.replicate 8 marks from by decide +kernel) g)
  · unfold completions
    rw [B]
    cases g <;> rfl
  · rintro ⟨x,z,_,w,_⟩
    exact H x z w
#print axioms lemma2
#print axioms noFlow
#print axioms witnessesAll

