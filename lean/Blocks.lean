import Ulyanov
namespace Snarks.Chain
open Group
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
abbrev Row := A × A × A × A
abbrev Cell := Row × Row
def zero : Row := (0,0,0,0)
def Yb (p q : A) : Cell := (zero,p,0,0,q)
def block (g : Group) (i : Nat) := Yb (p g i) (q g i)
def input (g : Group) := (List.range 8).map (block g)
def sumRow (g : Group) (r : Row) :=
  add g (add g r.1 r.2.1) (add g r.2.2.1 r.2.2.2)
def weight (g : Group) (d : Cell) := add g (sumRow g d.1) (sumRow g d.2)
def charge (g : Group) (ds : List Cell) := ds.foldr (fun d s => add g (weight g d) s) 0

-- The two rows run from left to right. Matching edges point downwards.
def Realizes (g : Group) (d : Cell) (x z : State) : Prop :=
  ∃ j k l u v r a b c e : Colour,
    (sub g (sub g (nz x.1) (nz j)) (nz a),
     sub g (sub g (nz j) (nz k)) (nz b),
     sub g (sub g (nz k) (nz l)) (nz c),
     sub g (sub g (nz l) (nz z.1)) (nz e)) = d.1 ∧
    (sub g (add g (nz x.2) (nz b)) (nz u),
     sub g (add g (nz u) (nz e)) (nz v),
     sub g (add g (nz v) (nz a)) (nz r),
     sub g (add g (nz r) (nz c)) (nz z.2)) = d.2

inductive Walk (g : Group) : List Cell → State → State → Prop
| stop (x) : Walk g [] x x
| step {x y z d ds} : Realizes g d x y → Walk g ds y z → Walk g (d :: ds) x z

theorem down {g x z p q} (h : Realizes g (Yb p q) x z) : Step g p q x z := by
  obtain ⟨j,k,l,u,v,r,a,b,c,e,hx,hy⟩ := h
  simp only [Yb,zero,Prod.mk.injEq] at hx hy
  exact fragment g p q _ j k l _ _ u v r _ a b c e hx.1 hx.2.1 hx.2.2.1 hx.2.2.2
    hy.1 hy.2.1 hy.2.2.1 hy.2.2.2

theorem obstruction (g : Group) (tail : List Cell) (x z : State) :
    ¬ Walk g (input g ++ tail) x z := by
  intro h
  change Walk g (block g 0 :: block g 1 :: block g 2 :: block g 3 :: block g 4 :: block g 5 :: block g 6 :: block g 7 :: tail) x z at h
  cases h with | step a0 h =>
    cases h with | step a1 h =>
      cases h with | step a2 h =>
        cases h with | step a3 h =>
          cases h with | step a4 h =>
            cases h with | step a5 h =>
              cases h with | step a6 h =>
                cases h with | step a7 h =>
                  cases g
                  · exact four_pairs K _ _ _ _ _
                      (two_steps (t := 1) (by decide) (by decide) (by decide) (down a0) (down a1))
                      (two_steps (t := 3) (by decide) (by decide) (by decide) (down a2) (down a3))
                      (two_steps (t := 1) (by decide) (by decide) (by decide) (down a4) (down a5))
                      (two_steps (t := 3) (by decide) (by decide) (by decide) (down a6) (down a7))
                  · exact four_pairs C _ _ _ _ _
                      (two_steps (t := 3) (by decide) (by decide) (by decide) (down a0) (down a1))
                      (two_steps (t := 3) (by decide) (by decide) (by decide) (down a2) (down a3))
                      (two_steps (t := 3) (by decide) (by decide) (by decide) (down a4) (down a5))
                      (two_steps (t := 3) (by decide) (by decide) (by decide) (down a6) (down a7))

theorem zeros (g : Group) (n : Nat) :
    charge g (List.replicate n (zero,zero)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ]
    change add g _ (charge g _) = 0
    rw [ih]
    cases g <;> rfl

theorem family (g : Group) (n : Nat) :
    let ds := input g ++ List.replicate n (zero,zero)
    ds.length = 8+n ∧ charge g ds = 0 ∧ ∀ x z, ¬ Walk g ds x z := by
  refine ⟨by simp [input], ?_, obstruction g _⟩
  unfold charge
  rw [List.foldr_append, show List.foldr _ _ (List.replicate n (zero,zero)) = _ from zeros g n]
  cases g <;> decide +kernel
#print axioms family

theorem shuffle : ∀ (g : Group) (a b c d : A),
    add g (add g a b) (add g c d) = add g (add g a c) (add g b d) ∧
    add g (add g a b) (add g c d) = add g (add g b d) (add g a c) ∧
    add g (sub g a b) (sub g c d) = sub g (add g a c) (add g b d) := by decide +kernel
theorem telesc : ∀ (g : Group) (a b c : A),
    add g (sub g a b) (sub g b c) = sub g a c ∧
    sub g a (sub g a b) = b ∧ sub g (add g a c) (add g b c) = sub g a b ∧
    sub g (add g a b) c = add g (sub g a c) b := by decide +kernel

theorem balance {g d x z} (h : Realizes g d x z) :
    cutSum g z = sub g (cutSum g x) (weight g d) := by
  obtain ⟨j,k,l,u,v,r,a,b,c,e,hx,hy⟩ := h
  unfold weight sumRow cutSum
  rw [← hx, ← hy]
  simp only
  rw [(telesc g _ (nz b) _).2.2.2,(telesc g _ (nz e) _).2.2.2,(telesc g _ (nz a) _).2.2.2,(telesc g _ (nz c) _).2.2.2]
  rw [(shuffle g _ (nz a) _ (nz b)).2.2, (shuffle g _ (nz c) _ (nz e)).2.2,
      (shuffle g _ _ _ _).2.2,
      (shuffle g (sub g _ _) (nz b) _ (nz e)).1, (shuffle g _ (nz a) _ (nz c)).1,
      (shuffle g _ (add g (nz b) (nz e)) _ _).1] 
  simp only [(telesc g _ _ _).1]
  rw [(shuffle g (nz a) (nz b) (nz c) (nz e)).2.1]
  generalize add g (add g (nz b) (nz e)) (add g (nz a) (nz c)) = t
  exact (show ∀ (g : Group) (a b c d t : A),
    add g c d = sub g (add g a b) (add g (sub g (sub g a c) t) (add g (sub g b d) t))
      from by decide +kernel) g _ _ _ _ t

def Xb (p q : A) : Cell := ((p,0,0,q),zero)
theorem top {g x z p t} (h : Realizes g (Xb p (sub g 0 t)) x z)
    (hx : cutSum g x = p) : cutSum g z = t ∧ z.2 = x.2 := by
  have hz := balance h
  rw [hx] at hz
  have calcZ : ∀ g p t, sub g p (weight g (Xb p (sub g 0 t))) = t := by decide +kernel
  rw [calcZ] at hz
  refine ⟨hz, ?_⟩
  obtain ⟨j,k,l,u,v,r,a,b,c,e,H,J⟩ := h
  simp only [Xb,zero,Prod.mk.injEq] at H J
  have neg : ∀ g i, sub g 0 (nz i) ≠ 0 := by decide +kernel
  obtain ⟨i,hi⟩ := (nz_range _).mp (neg g x.2)
  obtain ⟨m,hm⟩ := (nz_range _).mp (neg g z.2)
  have f := fragment g 0 0 i j k l m x.2 u v r z.2 a b c e
    (by rw [hi]; exact (show ∀ g i y j a, sub g (sub g i j) a = add g i y →
      sub g (sub g (sub g 0 y) j) a = 0 from by decide +kernel) g _ _ _ _ (H.1.trans hx.symm))
    H.2.1 H.2.2.1
    (by rw [hm]; rw [← hz] at H; exact (show ∀ g l m y e, sub g (sub g l m) e = sub g 0 (add g m y) →
      sub g (sub g l (sub g 0 y)) e = 0 from by decide +kernel) g _ _ _ _ H.2.2.2)
    J.1 J.2.1 J.2.2.1 J.2.2.2
  have eq : m = i := f.2.2 rfl rfl
  subst m
  exact (show ∀ g y z, sub g 0 (nz z) = sub g 0 (nz y) → z = y from by decide +kernel)
    g _ _ (hm.symm.trans hi)

def pat (g : Group) (i : Fin 12) : A × Cell × Cell :=
  let (p,t,u) : A × A × A := match i.val % 6 with
  | 0 => (1,2,3) | 1 => (1,3,2) | 2 => (2,1,3)
  | 3 => (2,3,1) | 4 => (3,1,2) | _ => (3,2,1)
  let f := if i.val < 6 then Yb else Xb
  (p,f p (sub g 0 t),f t (sub g 0 u))

theorem exclude {g x y z d e} (a : Realizes g d x y) (b : Realizes g e y z)
    (i : Fin 12) : (cutSum g x,d,e) ≠ pat g i := by
  intro eq
  have bad (p t u : A) (hp : p ≠ 0) (ht : t ≠ 0) (hu : u ≠ 0) (hd : distinct p t u)
      (hs : cutSum g x = p)
      (he : (d = Yb p (sub g 0 t) ∧ e = Yb t (sub g 0 u)) ∨
            (d = Xb p (sub g 0 t) ∧ e = Xb t (sub g 0 u))) : False := by
    rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact lemma4 hp ht hu hd (down a) (down b) hs
    · obtain ⟨hy,h1⟩ := top a hs
      obtain ⟨hz,h2⟩ := top b hy
      have fail := collision g x.swap y.swap z.swap h1 h2
      have sw (s : State) : cutSum g s.swap = cutSum g s := (group_laws g _ _ 0).2.1
      rw [sw,sw,sw,hs,hy,hz] at fail
      exact fail hd hp ht hu
  have cases12 : ∀ j : Fin 12, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 := by decide
  rcases cases12 i with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have E := Prod.mk.inj eq
    exact bad 1 2 3 (by decide) (by decide) (by decide) (by unfold distinct; decide) E.1 (Or.inl (Prod.mk.inj E.2))
  · have E := Prod.mk.inj eq
    exact bad 1 3 2 (by decide) (by decide) (by decide) (by unfold distinct; decide) E.1 (Or.inl (Prod.mk.inj E.2))
  · have E := Prod.mk.inj eq
    exact bad 2 1 3 (by decide) (by decide) (by decide) (by unfold distinct; decide) E.1 (Or.inl (Prod.mk.inj E.2))
  · have E := Prod.mk.inj eq
    exact bad 2 3 1 (by decide) (by decide) (by decide) (by unfold distinct; decide) E.1 (Or.inl (Prod.mk.inj E.2))
  · have E := Prod.mk.inj eq
    exact bad 3 1 2 (by decide) (by decide) (by decide) (by unfold distinct; decide) E.1 (Or.inl (Prod.mk.inj E.2))
  · have E := Prod.mk.inj eq
    exact bad 3 2 1 (by decide) (by decide) (by decide) (by unfold distinct; decide) E.1 (Or.inl (Prod.mk.inj E.2))
  · have E := Prod.mk.inj eq
    exact bad 1 2 3 (by decide) (by decide) (by decide) (by unfold distinct; decide) E.1 (Or.inr (Prod.mk.inj E.2))
  · have E := Prod.mk.inj eq
    exact bad 1 3 2 (by decide) (by decide) (by decide) (by unfold distinct; decide) E.1 (Or.inr (Prod.mk.inj E.2))
  · have E := Prod.mk.inj eq
    exact bad 2 1 3 (by decide) (by decide) (by decide) (by unfold distinct; decide) E.1 (Or.inr (Prod.mk.inj E.2))
  · have E := Prod.mk.inj eq
    exact bad 2 3 1 (by decide) (by decide) (by decide) (by unfold distinct; decide) E.1 (Or.inr (Prod.mk.inj E.2))
  · have E := Prod.mk.inj eq
    exact bad 3 1 2 (by decide) (by decide) (by decide) (by unfold distinct; decide) E.1 (Or.inr (Prod.mk.inj E.2))
  · have E := Prod.mk.inj eq
    exact bad 3 2 1 (by decide) (by decide) (by decide) (by unfold distinct; decide) E.1 (Or.inr (Prod.mk.inj E.2))

-- Finite counting by iterated sums. No array of size 4^24 is allocated.
class Count (α : Type) where
  S : (α → Nat) → Nat
  size : Nat
  const : ∀ n, S (fun _ => n) = size * n
  plus : ∀ f h, S (fun x => f x + h x) = S f + S h
  mono : ∀ f h, (∀ x, f x ≤ h x) → S f ≤ S h
  point : ∀ (x : α) (n : Nat) (f : α → Nat),
    f x = n → (∀ y, y ≠ x → f y = 0) → S f = n
open Count
@[instance_reducible] private def base : Count A where
  S f := f 0 + f 1 + f 2 + f 3
  size := 4
  const := by intros; dsimp; omega
  plus := by intros; dsimp; omega
  mono := by
    intro f h H
    have := H 0
    have := H 1
    have := H 2
    have := H 3
    omega
  point := by
    intro x n f hx H
    have s : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := (by decide : ∀ a : A, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3) x
    rcases s with rfl|rfl|rfl|rfl <;> simp [hx,H]

opaque sealedBase : { c : Count A // c.size = 4 } := ⟨base,rfl⟩
instance : Count A := sealedBase.val
theorem four : size (α := A) = 4 := sealedBase.property
instance {α β} [Count α] [Count β] : Count (α × β) where
  S f := S fun a => S fun b => f (a,b)
  size := size (α := α) * size (α := β)
  const := by intro n; simp only [const,Nat.mul_assoc]
  plus := by intro f h; simp only [plus]
  mono := by intro f h H; exact mono _ _ fun a => mono _ _ fun b => H (a,b)
  point := by
    rintro ⟨a,b⟩ n f hx H
    apply point a n
    · exact point b n _ hx (fun y hy => H _ (by simp [hy]))
    · intro y hy
      simp only [show ∀ z, f (y,z) = 0 from fun z => H _ (by simp [hy]),const,Nat.mul_zero]

theorem remove {α : Type} [Count α] [DecidableEq α] (f : α → Nat) (N : Nat)
    (bound : ∀ a, f a ≤ N) {m : Nat} (v : Fin m → α)
    (inj : ∀ i j, v i = v j → i = j) (dead : ∀ i, f (v i) = 0) :
    S f + m * N ≤ size (α := α) * N := by
  induction m generalizing f with
  | zero =>
    rw [Nat.zero_mul,Nat.add_zero,← const (α := α)]
    exact mono _ _ bound
  | succ m ih =>
    let h := fun x => if x = v 0 then N else 0
    have H : S h = N := point (v 0) N h (by simp [h]) (by intro y hy; simp [h,hy])
    have T := ih (fun x => f x + h x) (by
      intro x
      by_cases e : x = v 0
      · simp [e,dead,h]
      · simp [h,e,bound]) (fun i => v i.succ)
      (by intros i j hij; exact Fin.succ_inj.mp (inj _ _ hij))
      (by
        intro i
        have ne : v i.succ ≠ v 0 := fun e => Fin.succ_ne_zero i (inj _ _ e)
        simp [h,ne,dead])
    rw [plus,H] at T
    rw [Nat.succ_mul]
    omega

theorem prodSize {α β} [Count α] [Count β] : size (α := α × β) = size (α := α) * size (α := β) := rfl
abbrev Seven := Row × A × A × A
abbrev Trial := A × Cell × Cell
def make (r : Seven) (a : A) : Cell := (r.1,r.2.1,r.2.2.1,r.2.2.2,a)
def need (g : Group) (s : A) (r : Seven) (i : Fin 12) : Trial :=
  (sub g (sub g s (pat g i).1) (weight g (make r 0)),(pat g i).2)

theorem restore (g : Group) (s : A) (r : Seven) (i : Fin 12) :
    (sub g s (weight g (make r (need g s r i).1)), (need g s r i).2) = pat g i := by
  have shift : ∀ g a b c, add g a (add g b c) = add g (add g a b) c := by decide +kernel
  have W (a : A) : weight g (make r a) = add g (weight g (make r 0)) a := by
    simp only [weight,make,sumRow,shift,(group_laws g _ 0 0).1]
  rw [W]
  exact Prod.ext ((show ∀ g s p w, sub g s (add g w (sub g (sub g s p) w)) = p
    from by decide +kernel) g s (pat g i).1 _) rfl

set_option synthInstance.maxSize 4096
theorem unique : ∀ g i j, pat g i = pat g j → i = j := by decide +kernel
noncomputable section
open Classical
def possible (g : Group) (s : A) (ds : List Cell) : Nat :=
  if ∃ x z, cutSum g x = s ∧ Walk g ds x z then 1 else 0
def words (f : List Cell → Nat) : Nat → Nat
 | 0 => f []
 | n+1 => S fun d : Cell => words (fun ds => f (d::ds)) n

theorem wordMono (n) (f h : List Cell → Nat) (H : ∀ ds, f ds ≤ h ds) :
    words f n ≤ words h n := by
  induction n generalizing f h with
  | zero => exact H []
  | succ n ih => exact mono _ _ fun d => ih _ _ fun ds => H (d::ds)

theorem wordConst (n c) : words (fun _ => c) n = (4^8)^n * c := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
    rw [words]; simp only [ih,const]
    rw [show (4^8)^(n+1) = 4^8 * (4^8)^n from Nat.pow_succ',Nat.mul_assoc]
    simp only [Cell,Row,prodSize,four]



theorem shrink (g : Group) (s : A) (r : Seven) (n N : Nat)
    (ih : ∀ t, words (possible g t) n ≤ N) :
    let F := fun w : Trial => words (fun ds =>
      possible g s (make r w.1 :: w.2.1 :: w.2.2 :: ds)) n
    S F ≤ (4^17 - 12) * N := by
  intro F
  have B (w : Trial) : F w ≤ N := by
    let t := sub g (sub g (sub g s (weight g (make r w.1))) (weight g w.2.1)) (weight g w.2.2)
    apply Nat.le_trans _ (ih t)
    apply wordMono
    intro ds
    unfold possible
    split
    · next H =>
        obtain ⟨x,z,hx,H⟩ := H
        cases H with | step a H =>
          cases H with | step b H =>
            cases H with | step c H =>
              rw [ite_eq_left (show ∃ y z, cutSum g y = t ∧ Walk g ds y z from
                ⟨_,_,by rw [balance c,balance b,balance a,hx],H⟩)]
              exact Nat.le_refl _
    · exact Nat.zero_le _
  have D (i : Fin 12) : F (need g s r i) = 0 := by
    have Z (ds) : possible g s (make r (need g s r i).1 :: (need g s r i).2.1 ::
        (need g s r i).2.2 :: ds) = 0 := by
      apply ite_eq_right
      rintro ⟨x,z,hx,H⟩
      cases H with | step a H =>
        cases H with | step b H =>
          cases H with | step c H =>
            apply exclude b c i
            rw [balance a,hx]
            exact restore g s r i
    unfold F
    simp only [Z,wordConst,Nat.mul_zero]
  have Q := remove F N B (need g s r) (by
    intro i j h
    apply unique g
    rw [← restore g s r i, h,restore]) D
  rw [show size (α := Trial) = 4^17 by simp only [Trial,Cell,Row,prodSize,four]] at Q
  omega

