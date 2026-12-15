import Blocks
namespace Snarks.Chain
open Count Classical
noncomputable section
set_option maxHeartbeats 2000000
def D : Nat := 4^16
def R : Nat := 4^8
def cap (m r : Nat) := (R * (D-3))^m * R^r
theorem triple (g : Group) (n N : Nat) (ih : ∀ s, words (possible g s) n ≤ N)
    (s : A) : words (possible g s) (n+3) ≤ R * (D-3) * N := by
  let F := fun r : Seven => fun w : Trial => words (fun ds =>
    possible g s (make r w.1 :: w.2.1 :: w.2.2 :: ds)) n
  have H := mono (fun r => S (F r)) (fun _ => (4^17-12)*N) (fun r => shrink g s r n N ih)
  rw [const, ← Nat.mul_assoc,show size (α := Seven) = 4^7 by simp only [Seven,Row,prodSize,four]] at H
  exact H

theorem fixedStart (g : Group) (m r : Nat) (s : A) :
    words (possible g s) (3*m+r) ≤ cap m r := by
  induction m generalizing s with
  | zero =>
    simp only [Nat.mul_zero,Nat.zero_add,cap,Nat.pow_zero,Nat.one_mul]
    have H := wordMono r (possible g s) (fun _ => 1) (by intro ds; unfold possible; split <;> decide)
    rw [wordConst,Nat.mul_one] at H
    exact H
  | succ m ih =>
    rw [show 3*(m+1)+r = 3*m+r+3 by omega]
    have H := triple g _ _ ih s
    unfold cap at *
    rw [@Nat.pow_succ' (R*(D-3)) m,Nat.mul_assoc]
    exact H

def completions (g : Group) (ds : List Cell) (u v : A) :=
  add g (charge g ds) (add g u v) = 0

def closes (g : Group) (ds : List Cell) (u v : A) : Prop :=
  ∃ x z e, Walk g ds x z ∧
    sub g (sub g (nz z.1) (nz x.1)) (nz e) = u ∧
    sub g (add g (nz z.2) (nz e)) (nz x.2) = v

def accepted (g : Group) (ds : List Cell) :=
  S fun u : A => S fun v : A => if completions g ds u v ∧ closes g ds u v then 1 else 0

theorem single (g : Group) (ds : List Cell) (u : A) :
    (S fun v => if completions g ds u v then 1 else 0) = 1 := by
  let v := sub g (sub g 0 (charge g ds)) u
  have E : ∀ g a b c, add g a (add g b c) = 0 ↔ c = sub g (sub g 0 a) b := by decide +kernel
  exact point v 1 _ (by simp [completions,E,v]) (by intro y hy; simp [completions,E,show y ≠ sub g (sub g 0 (charge g ds)) u from hy])

theorem totalCount (g : Group) (n : Nat) :
    words (fun ds => S fun u => S fun v => if completions g ds u v then 1 else 0) n = R^n * 4 := by
  simp only [single,const,wordConst,four]
  rfl

theorem wordPlus (n) (f h : List Cell → Nat) :
    words (fun ds => f ds + h ds) n = words f n + words h n := by
  induction n generalizing f h with
  | zero => rfl
  | succ n ih => simp only [words,ih,plus]

theorem wordFour (n) (f : List Cell → Nat) :
    words (fun ds => 4 * f ds) n = 4 * words f n := by
  simp only [show ∀ x : Nat, 4*x = x+x+x+x from by intro x; omega,wordPlus]

theorem unionBound (g : Group) (ds : List Cell) :
    accepted g ds ≤ 4 * (possible g 0 ds + possible g 1 ds + possible g 2 ds + possible g 3 ds) := by
  by_cases H : ∃ x z, Walk g ds x z
  · have E : accepted g ds ≤ 4 := by
      have B := mono (fun u : A => S fun v : A =>
        if completions g ds u v ∧ closes g ds u v then 1 else 0)
        (fun _ => 1) (by
          intro u
          apply Nat.le_trans _ (Nat.le_of_eq (single g ds u))
          apply mono
          intro v
          by_cases h : completions g ds u v <;> simp [h] <;> split <;> decide)
      rw [const,four] at B
      exact B
    obtain ⟨x,z,h⟩ := H
    have Q : possible g (cutSum g x) ds = 1 :=
      by unfold possible; apply ite_eq_left; exact ⟨x,z,rfl,h⟩
    have C : ∀ a : A, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by decide
    rcases C (cutSum g x) with e|e|e|e <;> rw [e] at Q <;> omega
  · have bad (u v) : ¬ closes g ds u v := by
      rintro ⟨x,z,_,w,_⟩
      exact H ⟨x,z,w⟩
    simp [accepted,bad,const]

theorem countBound (g : Group) (m r : Nat) :
    words (accepted g) (3*m+r) ≤ 16 * cap m r := by
  have H := wordMono (3*m+r) _ _ (unionBound g)
  simp only [wordFour,wordPlus] at H
  have a := fixedStart g m r 0
  have b := fixedStart g m r 1
  have c := fixedStart g m r 2
  have d := fixedStart g m r 3
  omega

def allCount (g : Group) (n : Nat) :=
  words (fun ds => S fun u => S fun v => if completions g ds u v then 1 else 0) n

theorem corollary5 (g : Group) (k : Nat) :
    words (accepted g) k * D^(k/3) ≤ 4 * (D-3)^(k/3) * allCount g k := by
  let m := k/3
  let r := k%3
  have E : 3*m+r = k := by omega
  have H := countBound g m r
  rw [E] at H
  apply Nat.le_trans (Nat.mul_le_mul_right (D^m) H)
  unfold allCount cap
  rw [totalCount,← E,show (3*m+r)/3 = m by omega]
  change 16 * ((R*(D-3))^m * R^r) * D^m ≤ 4 * (D-3)^m * (R^(3*m+r) * 4)
  rw [Nat.mul_pow,Nat.pow_add, Nat.pow_mul,show R^3 = R * D by decide,Nat.mul_pow]
  apply Nat.le_of_eq
  rw [show (16:Nat) = 4*4 by decide]
  ac_rfl
#print axioms corollary5

theorem decay (m : Nat) : (m+1) * (D-3)^m ≤ D * D^m := by
  induction m with
  | zero => decide
  | succ m ih =>
    have H := Nat.mul_le_mul_right (D-3) ih
    have B := Nat.pow_le_pow_left (Nat.sub_le D 3) m
    rw [Nat.pow_succ,Nat.pow_succ,Nat.add_mul,← Nat.mul_assoc (m+1)]
    have aux (a b c d t : Nat) (hab : a*t ≤ b*t) (hc : c ≤ d)
        (ht : t+1 ≤ D) (hb : d*t ≤ b) : a*t + 1*(c*t) ≤ b*D := by
      have h := Nat.mul_le_mul_left b ht
      rw [Nat.mul_add,Nat.mul_one] at h
      rw [Nat.one_mul]
      exact Nat.le_trans (Nat.add_le_add hab (Nat.le_trans (Nat.mul_le_mul_right t hc) hb)) h
    rw [← Nat.mul_assoc D]
    exact aux _ _ _ _ _ H B (by decide) (by
      rw [Nat.mul_comm D]
      exact Nat.mul_le_mul_left _ (Nat.sub_le _ _))

theorem limitZero (g : Group) (L k : Nat) (hk : 3*(4*L*D) ≤ k) :
    L * words (accepted g) k ≤ allCount g k := by
  let m := k/3
  have B : 4*L*D ≤ m+1 := by omega
  have C := Nat.le_trans (Nat.mul_le_mul_right ((D-3)^m) B) (decay m)
  rw [Nat.mul_comm (4*L) D, Nat.mul_assoc] at C
  have dp : 0 < D := by decide
  have e := Nat.le_of_mul_le_mul_left C dp
  have H := Nat.mul_le_mul_left L (corollary5 g k)
  rw [← Nat.mul_assoc,← Nat.mul_assoc L,← Nat.mul_assoc L,Nat.mul_comm L 4] at H
  exact Nat.le_of_mul_le_mul_right (Nat.le_trans H (by
    rw [Nat.mul_comm (allCount g k)]
    exact Nat.mul_le_mul_right _ e)) (Nat.pow_pos dp)
#print axioms limitZero
#print axioms shrink
#print axioms sealedBase

