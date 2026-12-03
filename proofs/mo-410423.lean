import OMAStatements.S_mo_410423
import Mathlib

namespace OMA.X_mo_410423
open OMA.S_mo_410423
open scoped Matrix.Norms.Frobenius

theorem frob_sq {n : ℕ} (M : Square n) : ‖M‖ ^ 2 = ∑ i, ∑ j, ‖M i j‖ ^ 2 := by
  change ‖WithLp.toLp 2 fun i => WithLp.toLp 2 fun j => M i j‖ ^ 2 = _
  rw [PiLp.norm_sq_eq_of_L2]
  simp [PiLp.norm_sq_eq_of_L2]

noncomputable def coords (n : ℕ) : Square n →ₗ[ℝ] Coordinates n where
  toFun M := WithLp.toLp 2 (fun p => if p.1 then (M p.2.1 p.2.2).re else (M p.2.1 p.2.2).im)
  map_add' M N := by
    ext p
    simp only [PiLp.toLp_apply, PiLp.add_apply, Matrix.add_apply]
    split_ifs <;> simp
  map_smul' r M := by
    ext p
    simp only [PiLp.toLp_apply, PiLp.smul_apply, Matrix.smul_apply, RingHom.id_apply]
    split_ifs <;> simp

theorem coords_norm_sq {n : ℕ} (M : Square n) : ‖coords n M‖ ^ 2 = ‖M‖ ^ 2 := by
  rw [frob_sq, EuclideanSpace.real_norm_sq_eq]
  simp only [coords, LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply]
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [if_true, Bool.false_eq_true, if_false]
  rw [← Finset.sum_add_distrib, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

theorem finrank_herm (n : ℕ) : Module.finrank ℝ (HermitianSpace n) = n ^ 2 := by
  set S := selfAdjoint.submodule ℝ (Square n)
  set T := skewAdjoint.submodule ℝ (Square n)
  let φ : Square n →ₗ[ℝ] Square n :=
    { toFun := fun X => Complex.I • X
      map_add' := fun X Y => smul_add _ _ _
      map_smul' := fun r X => smul_comm _ _ _ }
  have hφ : Function.Injective φ := by
    intro X Y h
    have := congrArg (fun Z => (-Complex.I) • Z) h
    simpa [φ, smul_smul] using this
  have h1 : S.map φ ≤ T := by
    rintro _ ⟨X, hX, rfl⟩
    change star (Complex.I • X) = -(Complex.I • X)
    have hX' : star X = X := hX
    rw [star_smul, hX', Complex.star_def, Complex.conj_I, neg_smul]
  have h2 : T.map φ ≤ S := by
    rintro _ ⟨X, hX, rfl⟩
    change star (Complex.I • X) = Complex.I • X
    have hX' : star X = -X := hX
    rw [star_smul, hX', Complex.star_def, Complex.conj_I, neg_smul, smul_neg, neg_neg]
  have eS : Module.finrank ℝ (S.map φ) = Module.finrank ℝ S :=
    (Submodule.equivMapOfInjective φ hφ S).finrank_eq.symm
  have eT : Module.finrank ℝ (T.map φ) = Module.finrank ℝ T :=
    (Submodule.equivMapOfInjective φ hφ T).finrank_eq.symm
  have hST : Module.finrank ℝ S = Module.finrank ℝ T :=
    le_antisymm (eS ▸ Submodule.finrank_mono h1) (eT ▸ Submodule.finrank_mono h2)
  have hinf : S ⊓ T = ⊥ := by
    rw [eq_bot_iff]
    rintro X ⟨hS, hT⟩
    have a : star X = X := hS
    have b : star X = -X := hT
    have : X = -X := a.symm.trans b
    have h2X : (2 : ℝ) • X = 0 := by rw [two_smul]; nth_rewrite 2 [this]; exact add_neg_cancel X
    exact (smul_eq_zero.mp h2X).resolve_left two_ne_zero
  have hsup : S ⊔ T = ⊤ := by
    rw [eq_top_iff]
    intro X _
    have hX : X = (2⁻¹ : ℝ) • (X + star X) + (2⁻¹ : ℝ) • (X - star X) := by
      rw [← smul_add, show X + star X + (X - star X) = (2:ℝ) • X by rw [two_smul]; abel,
        smul_smul]
      norm_num
    rw [hX]
    refine Submodule.add_mem_sup (S.smul_mem _ ?_) (T.smul_mem _ ?_)
    · change star (X + star X) = X + star X
      rw [star_add, star_star, add_comm]
    · change star (X - star X) = -(X - star X)
      rw [star_sub, star_star, neg_sub]
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq S T
  rw [hsup, hinf, finrank_bot, add_zero, finrank_top] at hdim
  have htot : Module.finrank ℝ (Square n) = 2 * n ^ 2 := by
    rw [← Module.finrank_mul_finrank ℝ ℂ (Square n), Complex.finrank_real_complex,
      Module.finrank_matrix]
    simp [sq]
  change Module.finrank ℝ S = n ^ 2
  omega

end OMA.X_mo_410423

open OMA.S_mo_410423 OMA.X_mo_410423 in
open scoped Matrix.Norms.Frobenius in
theorem OMA.solution : type_of% @OMA.S_mo_410423.main := by
  intro n A B α β hα hβ
  refine ⟨finrank_herm n, ?_⟩
  let comm : Square n →ₗ[ℝ] Square n :=
    { toFun := fun X => X * (B : Square n) - (B : Square n) * X
      map_add' := fun X Y => by simp only [add_mul, mul_add]; abel
      map_smul' := fun r X => by simp [smul_sub, Matrix.smul_mul, Matrix.mul_smul] }
  let L : HermitianSpace n →ₗ[ℝ] Residual n :=
    (WithLp.linearEquiv 2 ℝ (Coordinates n × Coordinates n)).symm.toLinearMap ∘ₗ
      LinearMap.prod (Real.sqrt α • (coords n ∘ₗ (selfAdjoint.submodule ℝ (Square n)).subtype))
        (Real.sqrt β • (coords n ∘ₗ comm ∘ₗ (selfAdjoint.submodule ℝ (Square n)).subtype))
  refine ⟨L, WithLp.toLp 2 (Real.sqrt α • coords n (A : Square n), 0), fun X => ?_⟩
  have hLX : L X - WithLp.toLp 2 (Real.sqrt α • coords n (A : Square n), 0) =
      WithLp.toLp 2 (Real.sqrt α • coords n ((X : Square n) - A),
        Real.sqrt β • coords n ((X : Square n) * B - B * X)) := by
    change WithLp.toLp 2 (Real.sqrt α • coords n (X : Square n),
      Real.sqrt β • coords n ((X : Square n) * B - B * X)) - _ = _
    rw [← WithLp.toLp_sub]
    congr 1
    simp only [Prod.mk_sub_mk, sub_zero, map_sub, smul_sub]
  rw [hLX, WithLp.prod_norm_sq_eq_of_L2]
  change ‖Real.sqrt α • coords n ((X : Square n) - A)‖ ^ 2 +
    ‖Real.sqrt β • coords n ((X : Square n) * B - B * X)‖ ^ 2 = _
  simp only [norm_smul, mul_pow, coords_norm_sq, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt hα.le, Real.sq_sqrt hβ.le]
