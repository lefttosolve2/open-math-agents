import OMAStatements.S_mo_510737

open scoped BigOperators
open OMA.S_mo_510737

namespace OMA.S_mo_510737

variable {n : ℕ} [NeZero n]

-- adapted from `exp_eq_stdAddChar` in Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R3.H2.R1.H2.R1.H2.lean
private lemma stdChar_natCast (k : ℕ) :
    ZMod.stdAddChar (k : ZMod n) = Complex.exp (2 * Real.pi * Complex.I * k / n) := by
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_natCast]

private lemma root_phase (ω : ℂ) (hω : ω ^ n = 1) :
    ∃ c : ZMod n, ∀ a j : ZMod n,
      ZMod.stdAddChar (j * (c * a)) = ω ^ (j.val * a.val) := by
  obtain ⟨k, _, hk⟩ := (Complex.isPrimitiveRoot_exp n (NeZero.ne n)).eq_pow_of_pow_eq_one hω
  refine ⟨(k : ZMod n), fun a j => ?_⟩
  have hchar : ZMod.stdAddChar (k : ZMod n) = ω := by
    rw [stdChar_natCast, ← hk, ← Complex.exp_nat_mul]
    congr 1
    ring
  have hmul : j * ((k : ZMod n) * a) = (j.val * a.val) • (k : ZMod n) := by
    rw [nsmul_eq_mul, Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    ring
  rw [hmul, AddChar.map_nsmul_eq_pow, hchar]

private lemma transform_sum (u : ZMod n → ℂ) (r : ZMod n) :
    transform u r = ∑ b, ZMod.stdAddChar (b * r) * u b := by
  simp only [transform, ZMod.dft_apply, mul_neg, neg_neg, smul_eq_mul]

private lemma transform_twisted (c a l : ZMod n) (X Y : Matrix (ZMod n) (ZMod n) ℂ) :
    transform (twisted c X Y a) l =
      ∑ i, transform (X i) (c * a + l) * transform (Y (a - i)) l := by
  simp only [transform_sum, twisted, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  refine Fintype.sum_equiv (Equiv.subRight j) _ _ fun b => ?_
  change ZMod.stdAddChar (b * l) * (ZMod.stdAddChar (j * (c * a)) * X i j * Y (a - i) (b - j)) =
    (ZMod.stdAddChar (j * (c * a + l)) * X i j) *
      (ZMod.stdAddChar ((b - j) * l) * Y (a - i) (b - j))
  have hphase : b * l + j * (c * a) = j * (c * a + l) + (b - j) * l := by
    ring
  calc
    _ = ZMod.stdAddChar (b * l + j * (c * a)) * (X i j * Y (a - i) (b - j)) := by
      rw [AddChar.map_add_eq_mul]
      ring
    _ = _ := by
      rw [hphase, AddChar.map_add_eq_mul]
      ring

private noncomputable def rowTransform : (ZMod n → ℂ) ≃ (ZMod n → ℂ) :=
  ZMod.dft.toEquiv.trans (Equiv.arrowCongr (Equiv.neg _) (Equiv.refl ℂ))

private lemma left_bijective : Function.Bijective (leftTransform (n := n)) := by
  let reindex : Matrix (ZMod n) (ZMod n) ℂ ≃ Matrix (ZMod n) (ZMod n) ℂ :=
    { toFun := fun A r s => A (r - s) r
      invFun := fun A a r => A r (r - a)
      left_inv := by intro A; funext a r; simp
      right_inv := by intro A; funext r s; simp }
  exact ((Equiv.piCongrRight (fun _ : ZMod n => rowTransform (n := n))).trans reindex).bijective

private lemma right_bijective : Function.Bijective (rightTransform (n := n)) := by
  let reindex : Matrix (ZMod n) (ZMod n) ℂ ≃ Matrix (ZMod n) (ZMod n) ℂ :=
    { toFun := fun A r s => A (r - s) s
      invFun := fun A a s => A (a + s) s
      left_inv := by intro A; funext a s; simp
      right_inv := by intro A; funext r s; simp }
  exact ((Equiv.piCongrRight (fun _ : ZMod n => rowTransform (n := n))).trans reindex).bijective

private lemma matrix_product (X Y : Matrix (ZMod n) (ZMod n) ℂ) :
    rightTransform (twisted 1 X Y) = leftTransform X * rightTransform Y := by
  ext r s
  rw [rightTransform, transform_twisted, Matrix.mul_apply, one_mul, sub_add_cancel]
  refine Fintype.sum_equiv (Equiv.subLeft r) _ _ fun i => ?_
  change transform (X i) r * transform (Y (r - s - i)) s =
    transform (X (r - (r - i))) r * transform (Y (r - i - s)) s
  rw [sub_sub_cancel, sub_right_comm r s i]

end OMA.S_mo_510737

theorem OMA.solution : type_of% @OMA.S_mo_510737.main := by
  intro n hn
  exact ⟨root_phase, transform_twisted, left_bijective, right_bijective, matrix_product⟩
