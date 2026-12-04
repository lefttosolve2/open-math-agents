import OMAStatements.S_mo_501946

-- Problem: Is there a 'determinant' of a two-variable function when treated as a linear map?
-- Upstream: formal-conjectures statements/mo-501946.lean:0 (declaration OMA.S_mo_501946.main)
-- Credit: @shenxicao (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
Pad both expansions to the common left family `c = (u, u')` on `Fin m ⊕ Fin n`, with right
families `d = (v, 0)` and `d' = (0, v')`; then `Σ_s c_s(y) d_s(x) = Σ_s c_s(y) d'_s(x)`.
With `D_st = ∫ d_s c_t`, `D'_st = ∫ d'_s c_t` and `E = D - D'`, linearity of the integral and
the kernel identity give `F E = 0` for every matrix `F_rs = ∫ f_r c_s`, so `D E = D' E = 0`,
`E² = 0`, `1 + D = (1 + D')(1 + E)` and `det(1 + E) = 1` (nilpotent; `charpolyRev` is a unit).
Block triangularity gives `det(1 + D) = kernelDet μ u v`, `det(1 + D') = kernelDet μ u' v'`.
-/

namespace OMA.MO501946
open MeasureTheory OMA.S_mo_501946

lemma det_one_add_of_sq_zero {ι : Type*} [Fintype ι] [DecidableEq ι] (E : Matrix ι ι ℝ)
    (h : E * E = 0) : (1 + E).det = 1 := by
  have hnil : IsNilpotent E := ⟨2, by rw [sq, h]⟩
  have hu := Matrix.isUnit_charpolyRev_of_isNilpotent hnil
  rw [Polynomial.isUnit_iff] at hu
  obtain ⟨r, -, hr⟩ := hu
  have h0 := Matrix.eval_charpolyRev (M := E)
  rw [← hr, Polynomial.eval_C] at h0
  have hc : E.charpolyRev = 1 := by rw [← hr, h0, Polynomial.C_1]
  have hev : Polynomial.eval (-1) E.charpolyRev = (1 + E).det := by
    rw [Matrix.charpolyRev, ← Polynomial.coe_evalRingHom, RingHom.map_det]
    congr 1
    ext i j
    simp [Matrix.one_apply]
    split_ifs <;> simp
  rw [← hev, hc, Polynomial.eval_one]

section
variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [IsFiniteMeasure μ]

lemma cint (f : C(X, ℝ)) : Integrable (fun x => f x) μ :=
  (BoundedContinuousFunction.mkOfCompact f).integrable μ

lemma key {ι : Type*} [Fintype ι] (c d d' : ι → C(X, ℝ))
    (hK : ∀ x y, ∑ s, c s y * d s x = ∑ s, c s y * d' s x) (f g : C(X, ℝ)) :
    ∑ s, (∫ y, f y * c s y ∂μ) * ((∫ x, d s x * g x ∂μ) - ∫ x, d' s x * g x ∂μ) = 0 := by
  set K : ι → ℝ := fun s => (∫ x, d s x * g x ∂μ) - ∫ x, d' s x * g x ∂μ with hKdef
  have hin : ∀ y, ∑ s, c s y * K s = 0 := by
    intro y
    have e1 : ∀ s, c s y * K s = ∫ x, c s y * ((d s x - d' s x) * g x) ∂μ := by
      intro s
      rw [integral_const_mul, hKdef]
      dsimp only
      have i1 : Integrable (fun x => d s x * g x) μ := cint μ (d s * g)
      have i2 : Integrable (fun x => d' s x * g x) μ := cint μ (d' s * g)
      rw [← integral_sub i1 i2]
      congr 1
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      simp only [ContinuousMap.mul_apply]
      ring
    rw [Finset.sum_congr rfl fun s _ => e1 s, ← integral_finsetSum]
    · have h0 : ∀ x, ∑ s, c s y * ((d s x - d' s x) * g x) = 0 := by
        intro x
        have e : ∑ s, c s y * ((d s x - d' s x) * g x) =
            (∑ s, c s y * d s x - ∑ s, c s y * d' s x) * g x := by
          rw [← Finset.sum_sub_distrib, Finset.sum_mul]
          refine Finset.sum_congr rfl fun s _ => ?_
          ring
        rw [e, hK x y, sub_self, zero_mul]
      simp_rw [h0]
      simp
    · intro s _
      have := (cint μ ((d s - d' s) * g)).const_mul (c s y)
      simpa using this
  have e2 : ∀ s, (∫ y, f y * c s y ∂μ) * K s = ∫ y, f y * c s y * K s ∂μ := by
    intro s; rw [integral_mul_const]
  rw [Finset.sum_congr rfl fun s _ => e2 s, ← integral_finsetSum]
  · have h0 : ∀ y, ∑ s, f y * c s y * K s = 0 := by
      intro y
      have e : ∑ s, f y * c s y * K s = f y * ∑ s, c s y * K s := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun s _ => by ring
      rw [e, hin y, mul_zero]
    simp_rw [h0]
    simp
  · intro s _
    exact (cint μ (f * c s)).mul_const (K s)

end

theorem solution_main' : type_of% @OMA.S_mo_501946.main := by
  intro X _ _ _ _ μ _ m n u v u' v' hK
  classical
  let c : Fin m ⊕ Fin n → C(X, ℝ) := Sum.elim u u'
  let d : Fin m ⊕ Fin n → C(X, ℝ) := Sum.elim v 0
  let d' : Fin m ⊕ Fin n → C(X, ℝ) := Sum.elim 0 v'
  have hK' : ∀ x y, ∑ s, c s y * d s x = ∑ s, c s y * d' s x := by
    intro x y
    simp [c, d, d', Fintype.sum_sum_type, hK x y]
  let D : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ := Matrix.of fun s t => ∫ x, d s x * c t x ∂μ
  let D' : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ :=
    Matrix.of fun s t => ∫ x, d' s x * c t x ∂μ
  have hE : ∀ (F : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ) (f : Fin m ⊕ Fin n → C(X, ℝ)),
      (∀ r s, F r s = ∫ y, f r y * c s y ∂μ) → F * (D - D') = 0 := by
    intro F f hF
    ext r t
    simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.zero_apply, hF, D, D', Matrix.of_apply]
    exact key μ c d d' hK' (f r) (c t)
  have hDE : D * (D - D') = 0 := hE D d (fun r s => rfl)
  have hD'E : D' * (D - D') = 0 := hE D' d' (fun r s => rfl)
  have hEE : (D - D') * (D - D') = 0 := by rw [Matrix.sub_mul, hDE, hD'E, sub_zero]
  have hfac : 1 + D = (1 + D') * (1 + (D - D')) := by
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, Matrix.one_mul, hD'E]
    abel
  have hdet1 : (1 + (D - D')).det = 1 := det_one_add_of_sq_zero _ hEE
  have hL : (1 + D).det = kernelDet μ u v := by
    have e : 1 + D = Matrix.fromBlocks (1 + Matrix.of fun i j => ∫ x, v i x * u j x ∂μ)
        (Matrix.of fun i j => ∫ x, v i x * u' j x ∂μ) 0 1 := by
      ext (i|i) (j|j) <;> simp [D, d, c, Matrix.one_apply, Matrix.fromBlocks]
    rw [e, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]
    rfl
  have hR : (1 + D').det = kernelDet μ u' v' := by
    have e : 1 + D' = Matrix.fromBlocks 1 0 (Matrix.of fun i j => ∫ x, v' i x * u j x ∂μ)
        (1 + Matrix.of fun i j => ∫ x, v' i x * u' j x ∂μ) := by
      ext (i|i) (j|j) <;> simp [D', d', c, Matrix.one_apply, Matrix.fromBlocks]
    rw [e, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul]
    rfl
  rw [← hL, ← hR, hfac, Matrix.det_mul, hdet1, mul_one]

end OMA.MO501946

theorem OMA.solution : type_of% @OMA.S_mo_501946.main := OMA.MO501946.solution_main'
