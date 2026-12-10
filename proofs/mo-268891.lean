import OMAStatements.S_mo_268891
import Mathlib

open OMA.S_mo_268891
namespace OMA.P_mo_268891

instance grp (D : DioperadPreLie) : AddCommGroup D.A := by
  letI : Zero D.A := ⟨D.zero⟩
  letI : Add D.A := ⟨D.add⟩
  letI : Neg D.A := ⟨D.neg⟩
  exact {
    add := D.add
    zero := D.zero
    neg := D.neg
    add_assoc := D.add_assoc
    add_comm := D.add_comm
    zero_add := D.zero_add
    add_zero := fun x => by change D.add x D.zero = x; rw [D.add_comm, D.zero_add]
    neg_add_cancel := fun x => by change D.add (D.neg x) x = D.zero; rw [D.add_comm, D.add_neg]
    nsmul := nsmulRec
    zsmul := zsmulRec }

variable (D : DioperadPreLie)
theorem asAdd (x y : D.A) : D.add x y = x + y := rfl
theorem asNeg (x : D.A) : D.neg x = -x := rfl
theorem asZero : D.zero = (0 : D.A) := rfl
theorem caL (x y z : D.A) : D.comp (x+y) z = D.comp x z + D.comp y z := D.comp_add_left x y z
theorem caR (x y z : D.A) : D.comp x (y+z) = D.comp x y + D.comp x z := D.comp_add_right x y z
theorem c0L (x : D.A) : D.comp 0 x = 0 := by
  have h := caL D 0 0 x
  rw [zero_add] at h
  linear_combination (norm := abel) -h
theorem c0R (x : D.A) : D.comp x 0 = 0 := by
  have h := caR D x 0 0
  rw [zero_add] at h
  linear_combination (norm := abel) -h
theorem cnL (x y : D.A) : D.comp (-x) y = -(D.comp x y) := by
  have h := caL D x (-x) y
  rw [add_neg_cancel, c0L] at h
  linear_combination (norm := abel) -h
theorem cnR (x y : D.A) : D.comp x (-y) = -(D.comp x y) := by
  have h := caR D x y (-y)
  rw [add_neg_cancel, c0R] at h
  linear_combination (norm := abel) -h

theorem anti (p q : Nat) (x y : D.A) :
    dioBracket D p q x y = D.neg (signAct D.neg (p*q) (dioBracket D q p y x)) := by
  unfold dioBracket signAct
  rw [Nat.mul_comm q p]
  split <;> simp_all only [asAdd, asNeg, if_pos, if_neg] <;> abel

theorem jac (p q r : Nat) (x y z : D.A)
    (hx : D.isHom p x) (hy : D.isHom q y) (hz : D.isHom r z) :
    dioBracket D p (q+r) x (dioBracket D q r y z) =
    D.add (dioBracket D (p+q) r (dioBracket D p q x y) z)
      (signAct D.neg (p*q) (dioBracket D q (p+r) y (dioBracket D p r x z))) := by
  have h1 := D.preLie q r x y z hy hz
  have h2 := D.preLie p r y x z hx hz
  have h3 := D.preLie p q z x y hx hy
  have hp : p%2=0 ∨ p%2=1 := by omega
  have hq : q%2=0 ∨ q%2=1 := by omega
  have hr : r%2=0 ∨ r%2=1 := by omega
  rcases hp with hp|hp <;> rcases hq with hq|hq <;> rcases hr with hr|hr <;>
    simp [dioBracket, signAct, Nat.add_mod, Nat.mul_mod, hp, hq, hr, asAdd, asNeg,
      caL, caR, cnL, cnR] at h1 h2 h3 ⊢
  all_goals
    first | (linear_combination (norm := abel) -h1+h2-h3; done)
          | (linear_combination (norm := abel) -h1+h2+h3; done)
          | (linear_combination (norm := abel) -h1-h2-h3; done)
          | (linear_combination (norm := abel) -h1-h2+h3; done)

theorem bh (p q : Nat) (x y : D.A) (hx : D.isHom p x) (hy : D.isHom q y) :
    D.isHom (p+q) (dioBracket D p q x y) := by
  unfold dioBracket signAct
  apply D.hom_add _ _ _ (D.comp_hom _ _ _ _ hx hy)
  apply D.hom_neg
  have h := D.comp_hom q p y x hy hx
  rw [Nat.add_comm q p] at h
  split
  · exact h
  · exact D.hom_neg _ _ h

theorem b0L (p q : Nat) (x : D.A) : dioBracket D p q D.zero x = D.zero := by
  unfold dioBracket signAct
  split <;> simp [asAdd, asNeg, asZero, c0L, c0R]
theorem b0R (p q : Nat) (x : D.A) : dioBracket D p q x D.zero = D.zero := by
  unfold dioBracket signAct
  split <;> simp [asAdd, asNeg, asZero, c0L, c0R]
theorem bnR (p q : Nat) (x y : D.A) :
    dioBracket D p q x (D.neg y) = D.neg (dioBracket D p q x y) := by
  unfold dioBracket signAct
  split <;> simp_all only [if_pos, if_neg, asAdd, asNeg, cnL, cnR] <;> abel
theorem baL (p q : Nat) (x y z : D.A) :
    dioBracket D p q (D.add x y) z = D.add (dioBracket D p q x z) (dioBracket D p q y z) := by
  unfold dioBracket signAct
  split <;> simp_all only [if_pos, if_neg, asAdd, asNeg, caL, caR] <;> abel

theorem square (a : D.A) (ha : D.isHom 1 a) (h : D.comp a a = D.zero)
    (p : Nat) (x : D.A) (hx : D.isHom p x) :
    mcDiff D a (1+p) (mcDiff D a p x) = D.zero := by
  have hj := jac D 1 1 p a a x ha ha hx
  have hz : dioBracket D 1 1 a a = D.zero := by
    simp [dioBracket, signAct, h, asAdd, asNeg, asZero]
  rw [hz, b0L] at hj
  simp [signAct, asAdd, asNeg, asZero] at hj
  apply D.two_torsion_free
  change dioBracket D 1 (1+p) a (dioBracket D 1 p a x) +
    dioBracket D 1 (1+p) a (dioBracket D 1 p a x) = 0
  linear_combination (norm := abel) hj

theorem bic (mu delta : D.A) (hm : D.isBiHom 2 1 mu) (hd : D.isBiHom 1 2 delta)
    (hmm : D.comp mu mu = D.zero) (hdd : D.comp delta delta = D.zero)
    (hc : dioBracket D 1 1 mu delta = D.zero) :
    D.comp (D.add mu delta) (D.add mu delta) = D.zero ∧
    (∀ p x, D.isHom p x →
      mcDiff D (D.add mu delta) p x = D.add (mcDiff D mu p x) (mcDiff D delta p x) ∧
      D.add (mcDiff D mu (1+p) (mcDiff D delta p x))
        (mcDiff D delta (1+p) (mcDiff D mu p x)) = D.zero) ∧
    (∀ p q x y, D.isHom p x → D.isHom q y →
      IsMcCocycle D (D.add mu delta) p x → IsMcCocycle D (D.add mu delta) q y →
      IsMcCocycle D (D.add mu delta) (p+q) (dioBracket D p q x y)) ∧
    (∀ p q x y, D.isHom p x → D.isHom q y →
      IsMcCocycle D (D.add mu delta) p x → IsMcCoboundary D (D.add mu delta) q y →
      IsMcCoboundary D (D.add mu delta) (p+q) (dioBracket D p q x y)) := by
  have hm' : D.isHom 1 mu := D.bihom_to_hom 2 1 mu hm
  have hd' : D.isHom 1 delta := D.bihom_to_hom 1 2 delta hd
  have ha := D.hom_add 1 mu delta hm' hd'
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [dioBracket, signAct, asAdd, asNeg, asZero] at hc
    change D.comp (mu+delta) (mu+delta) = 0
    rw [caL, caR, caR, hmm, hdd, asZero, zero_add, add_zero, hc]
  · intro p x hx
    refine ⟨baL D 1 p mu delta x, ?_⟩
    have h := jac D 1 1 p mu delta x hm' hd' hx
    rw [hc, b0L] at h
    simp [signAct, asAdd, asNeg, asZero] at h
    unfold mcDiff
    simp only [asAdd, asZero]
    linear_combination (norm := abel) h
  · intro p q x y hx hy hxx hyy
    unfold IsMcCocycle mcDiff at *
    rw [jac D 1 p q _ x y ha hx hy, hxx, hyy, b0L, b0R]
    simp [signAct, asAdd, asNeg, asZero]
  · intro p q x y hx hy hxx hyy
    obtain ⟨u,hu,hq,hu'⟩ := hyy
    have hh : p+q-1 = p+(q-1) := by omega
    have hq' : 1+(q-1)=q := by omega
    unfold IsMcCocycle mcDiff at hxx
    unfold mcDiff at hu'
    have h := jac D 1 p (q-1) _ x u ha hx hu
    rw [hxx, b0L, D.zero_add, hq', hu'] at h
    simp only [Nat.one_mul] at h
    by_cases hp : p%2=0
    · refine ⟨dioBracket D p (q-1) x u, ?_, by omega, ?_⟩
      · rw [hh]
        exact bh D p (q-1) x u hx hu
      · simpa [mcDiff, hh, signAct, hp] using h
    · refine ⟨D.neg (dioBracket D p (q-1) x u), ?_, by omega, ?_⟩
      · rw [hh]
        exact D.hom_neg _ _ (bh D p (q-1) x u hx hu)
      · unfold mcDiff
        rw [hh, bnR, h]
        simp [signAct, hp, asNeg]

def witness : DioperadPreLie where
  A := Matrix (Fin 2) (Fin 2) ℤ
  zero := 0
  add := (· + ·)
  neg := Neg.neg
  comp := (· * ·)
  isHom := fun _ _ => True
  isBiHom := fun _ _ _ => True
  add_assoc := add_assoc
  add_comm := add_comm
  zero_add := zero_add
  add_neg := add_neg_cancel
  two_torsion_free := by
    intro x h
    ext i j
    have hh := congrFun (congrFun h i) j
    change x i j + x i j = 0 at hh
    change x i j = 0
    omega
  hom_zero := by intros; trivial
  hom_add := by intros; trivial
  hom_neg := by intros; trivial
  bihom_to_hom := by intros; trivial
  comp_add_left := add_mul
  comp_add_right := mul_add
  comp_hom := by intros; trivial
  comp_bihom := by intros; trivial
  preLie := by
    intros
    simp [mul_assoc, signAct]

end OMA.P_mo_268891
open OMA.P_mo_268891

theorem OMA.solution : type_of% @OMA.S_mo_268891.main := by
  refine ⟨anti, jac, ?_, bic, ?_⟩
  · intro D a ha h
    exact ⟨square D a ha h, fun p q x y hx hy => by
      simpa [mcDiff] using jac D 1 p q a x y ha hx hy⟩
  · refine ⟨witness, !![0,1;0,0], !![0,1;0,0], !![0,0;1,0], !![1,0;0,0], ?_⟩
    simp only [witness, dioBracket, mcDiff, signAct]
    decide +kernel
