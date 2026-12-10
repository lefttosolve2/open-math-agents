import OMAStatements.S_mo_344683
import Mathlib

-- Problem: mo-344683
-- Upstream: https://mathoverflow.net/questions/344683
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_344683

open OMA.S_mo_344683
open scoped ComplexConjugate NNReal

universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

local instance (M : VonNeumannAlgebra H) : IsClosed (M.toStarSubalgebra : Set (H →L[ℂ] H)) := by
  rw [VonNeumannAlgebra.coe_toStarSubalgebra, ← M.centralizer_centralizer]
  exact Set.isClosed_centralizer _

private theorem cfc_in (M : VonNeumannAlgebra H) {a : H →L[ℂ] H} (ha : a ∈ M)
    (f : ℝ → ℝ) : cfc f a ∈ M := by
  exact cfc_mem (s := M.toStarSubalgebra) f ha

private theorem sqrt_in (M : VonNeumannAlgebra H) {a : H →L[ℂ] H} (ha : a ∈ M) :
    CFC.sqrt a ∈ M := by
  have hmem : a ∈ M.commutant.commutant := by simpa
  rw [← M.commutant_commutant, VonNeumannAlgebra.mem_commutant_iff]
  intro y hy
  have h : Commute a y := ((VonNeumannAlgebra.mem_commutant_iff.mp hmem y hy) : y * a = a * y).symm
  exact (h.cfcₙ_nnreal NNReal.sqrt).eq.symm

private theorem abs_in (M : VonNeumannAlgebra H) {a : H →L[ℂ] H} (ha : a ∈ M) :
    CFC.abs a ∈ M := sqrt_in M (mul_mem (star_mem ha) ha)

private theorem approx_polar (M : VonNeumannAlgebra H) {x : H →L[ℂ] H} (hx : x ∈ M)
    (e : ℝ) (he : 0 < e) :
    ∃ v : H →L[ℂ] H, v ∈ M ∧ ‖v‖ ≤ 1 ∧
      ‖x - v * CFC.abs x‖ ≤ e ∧ ‖CFC.abs x - star v * x‖ ≤ e := by
  let a := CFC.abs x
  have ha : 0 ≤ a := CFC.abs_nonneg x
  have haM : a ∈ M := abs_in M hx
  let g : ℝ → ℝ := fun t => (t + e)⁻¹
  have hg : ContinuousOn g (spectrum ℝ a) := by
    apply ContinuousOn.inv₀ (continuousOn_id.add continuousOn_const)
    intro t ht
    have ht' := spectrum_nonneg_of_nonneg ha ht
    dsimp
    positivity
  let b := cfc g a
  have hb : star b = b := IsSelfAdjoint.cfc.star_eq
  have hba : Commute b a := by
    exact Commute.cfc_real (Commute.refl a) g
  have hab : a * a = star x * x := CFC.abs_mul_abs x
  let v := x * b
  have hvM : v ∈ M := mul_mem hx (cfc_in M haM g)
  have hvsq : star v * v = (a * b) * (a * b) := by
    dsimp [v]
    rw [star_mul, hb, mul_assoc b (star x), ← mul_assoc (star x) x, ← hab]
    calc b * (a * a * b) = (b * a) * (a * b) := by noncomm_ring
         _ = _ := by rw [hba.eq]
  have habnorm : ‖a * b‖ ≤ 1 := by
    change ‖a * cfc g a‖ ≤ 1
    have hh := cfc_mul id g a continuousOn_id hg
    rw [cfc_id ℝ a ha.isSelfAdjoint] at hh
    rw [← hh]
    apply (norm_cfc_le_iff _ _ zero_le_one (continuousOn_id.mul hg) ha.isSelfAdjoint).2
    intro t ht
    have ht' : 0 ≤ t := spectrum_nonneg_of_nonneg ha ht
    have hte : 0 < t + e := by positivity
    change ‖t * (t + e)⁻¹‖ ≤ 1
    rw [← div_eq_mul_inv, Real.norm_eq_abs, abs_of_nonneg (div_nonneg ht' hte.le)]
    exact (div_le_one hte).2 (by linarith)
  have hvnorm : ‖v‖ ≤ 1 := by
    have h := CStarRing.norm_star_mul_self (x := v)
    rw [hvsq] at h
    have h' := norm_mul_le (a * b) (a * b)
    nlinarith [norm_nonneg v, norm_nonneg (a * b)]
  have hb_inv : b * (a + e • (1 : H →L[ℂ] H)) = 1 := by
    have hconst : cfc (fun _ : ℝ => e) a = e • (1 : H →L[ℂ] H) := by
      rw [cfc_const e a ha.isSelfAdjoint, Algebra.algebraMap_eq_smul_one]
    change cfc g a * (a + e • (1 : H →L[ℂ] H)) = 1
    have hh := cfc_add a id (fun _ : ℝ => e) continuousOn_id continuousOn_const
    rw [cfc_id ℝ a ha.isSelfAdjoint, hconst] at hh
    rw [← hh, ← cfc_mul g (fun t : ℝ => id t + e) a hg (continuousOn_id.add continuousOn_const)]
    have h1 : cfc (fun _ : ℝ => (1 : ℝ)) a = 1 := by
      rw [cfc_const (1 : ℝ) a ha.isSelfAdjoint, map_one]
    rw [← h1]
    apply cfc_congr
    intro t ht
    have ht' : 0 ≤ t := spectrum_nonneg_of_nonneg ha ht
    exact inv_mul_cancel₀ (by positivity : t + e ≠ 0)
  have hvfactor : v * a + e • v = x := by
    calc
      v * a + e • v = x * (b * (a + e • (1 : H →L[ℂ] H))) := by
        dsimp [v]
        rw [mul_add, mul_add, mul_smul_comm, mul_smul_comm, mul_one, mul_assoc]
      _ = x := by rw [hb_inv, mul_one]
  have hstarvx : star v * x = b * (a * a) := by
    dsimp [v]
    rw [star_mul, hb, mul_assoc, hab]
  have herror : a - star v * x = e • (b * a) := by
    rw [hstarvx]
    have h : b * (a + e • (1 : H →L[ℂ] H)) * a = a := by rw [hb_inv, one_mul]
    rw [mul_add, mul_smul_comm, mul_one, add_mul, smul_mul_assoc, mul_assoc] at h
    exact sub_eq_iff_eq_add.mpr (by rw [add_comm]; exact h.symm)
  refine ⟨v, hvM, hvnorm, ?_, ?_⟩
  · rw [sub_eq_iff_eq_add.mpr (show x = e • v + v * a by rw [add_comm, hvfactor]), norm_smul, Real.norm_eq_abs, abs_of_pos he]
    exact mul_le_of_le_one_right he.le hvnorm
  · change ‖a - star v * x‖ ≤ e
    rw [herror, hba.eq, norm_smul, Real.norm_eq_abs, abs_of_pos he]
    exact mul_le_of_le_one_right he.le habnorm

omit [CompleteSpace H] in
private theorem vf_add (Ω : H) (x y : H →L[ℂ] H) :
    vectorFunctional Ω (x + y) = vectorFunctional Ω x + vectorFunctional Ω y := by
  simp [vectorFunctional]

omit [CompleteSpace H] in
private theorem vf_sub (Ω : H) (x y : H →L[ℂ] H) :
    vectorFunctional Ω (x - y) = vectorFunctional Ω x - vectorFunctional Ω y := by
  simp [vectorFunctional]

private theorem vf_star (Ω : H) (x : H →L[ℂ] H) :
    vectorFunctional Ω (star x) = conj (vectorFunctional Ω x) := by
  rw [vectorFunctional, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right, vectorFunctional, inner_conj_symm]

omit [CompleteSpace H] in
private theorem vf_bound (Ω : H) (hΩ : ‖Ω‖ = 1) (x : H →L[ℂ] H) :
    ‖vectorFunctional Ω x‖ ≤ ‖x‖ := by
  calc
    _ ≤ ‖Ω‖ * ‖x Ω‖ := norm_inner_le_norm _ _
    _ ≤ ‖Ω‖ * (‖x‖ * ‖Ω‖) := mul_le_mul_of_nonneg_left (x.le_opNorm Ω) (norm_nonneg Ω)
    _ = _ := by rw [hΩ, one_mul, mul_one]

private theorem vf_nonneg_sq (Ω : H) {a : H →L[ℂ] H} (ha : 0 ≤ a) :
    (vectorFunctional Ω a).re = ‖CFC.sqrt a Ω‖ ^ 2 := by
  have hb := (CFC.sqrt_nonneg a).isSelfAdjoint.star_eq
  calc
    _ = (vectorFunctional Ω (star (CFC.sqrt a) * CFC.sqrt a)).re := by
      rw [hb, CFC.sqrt_mul_sqrt_self a ha]
    _ = _ := by
      simp only [vectorFunctional, mul_apply_eq_comp,
        ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
      exact inner_self_eq_norm_sq (𝕜 := ℂ) (CFC.sqrt a Ω)

private theorem tr_sandwich (M : VonNeumannAlgebra H) (s : TracialStandardForm M)
    {a z : H →L[ℂ] H} (ha : a ∈ M) (hp : 0 ≤ a) (hz : z ∈ M) :
    ‖vectorFunctional s.Ω (z * a)‖ ≤ ‖z‖ * (vectorFunctional s.Ω a).re := by
  let b := CFC.sqrt a
  have hb : b ∈ M := sqrt_in M ha
  have hbsa : star b = b := (CFC.sqrt_nonneg a).isSelfAdjoint.star_eq
  have hbb : b * b = a := CFC.sqrt_mul_sqrt_self a hp
  have htr : vectorFunctional s.Ω (z * a) = vectorFunctional s.Ω (b * (z * b)) := by
    rw [← hbb, ← mul_assoc]
    exact s.tracial (z * b) (mul_mem hz hb) b hb
  rw [htr, vf_nonneg_sq s.Ω hp]
  change ‖inner ℂ s.Ω (b (z (b s.Ω)))‖ ≤ ‖z‖ * ‖b s.Ω‖ ^ 2
  have hi : inner ℂ s.Ω (b (z (b s.Ω))) = inner ℂ (b s.Ω) (z (b s.Ω)) := by
    have hadj : b.adjoint = b := by rwa [← ContinuousLinearMap.star_eq_adjoint]
    calc
      _ = inner ℂ s.Ω (b.adjoint (z (b s.Ω))) := by rw [hadj]
      _ = _ := ContinuousLinearMap.adjoint_inner_right b _ _
  rw [hi]
  calc
    _ ≤ ‖b s.Ω‖ * ‖z (b s.Ω)‖ := norm_inner_le_norm _ _
    _ ≤ ‖b s.Ω‖ * (‖z‖ * ‖b s.Ω‖) :=
      mul_le_mul_of_nonneg_left (z.le_opNorm _) (norm_nonneg _)
    _ = _ := by ring

private theorem tr_bound (M : VonNeumannAlgebra H) (s : TracialStandardForm M)
    {x y : H →L[ℂ] H} (hx : x ∈ M) (hy : y ∈ M) :
    ‖vectorFunctional s.Ω (y * x)‖ ≤ ‖y‖ * (vectorFunctional s.Ω (CFC.abs x)).re := by
  have hnonneg : 0 ≤ (vectorFunctional s.Ω (CFC.abs x)).re := by
    rw [vf_nonneg_sq s.Ω (CFC.abs_nonneg x)]
    positivity
  apply le_of_forall_pos_le_add
  intro e he
  let d := e / (‖y‖ + 1)
  have hd : 0 < d := by dsimp [d]; positivity
  obtain ⟨v, hv, hvnorm, hvapp, _⟩ := approx_polar M hx d hd
  have hdiff : ‖vectorFunctional s.Ω (y * x) - vectorFunctional s.Ω (y * v * CFC.abs x)‖ ≤ e := by
    rw [← vf_sub, mul_assoc, ← mul_sub]
    calc
      _ ≤ ‖y * (x - v * CFC.abs x)‖ := vf_bound _ s.unit_vector _
      _ ≤ ‖y‖ * ‖x - v * CFC.abs x‖ := norm_mul_le _ _
      _ ≤ ‖y‖ * d := mul_le_mul_of_nonneg_left hvapp (norm_nonneg _)
      _ ≤ e := by
        dsimp [d]
        rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < ‖y‖ + 1)]
        nlinarith
  have hvy : ‖y * v‖ ≤ ‖y‖ := (norm_mul_le _ _).trans
    (mul_le_of_le_one_right (norm_nonneg _) hvnorm)
  have hmain := (tr_sandwich M s (abs_in M hx) (CFC.abs_nonneg x) (mul_mem hy hv)).trans
    (mul_le_mul_of_nonneg_right hvy hnonneg)
  calc
    ‖vectorFunctional s.Ω (y * x)‖ ≤
        ‖vectorFunctional s.Ω (y * x) - vectorFunctional s.Ω (y * v * CFC.abs x)‖ +
          ‖vectorFunctional s.Ω (y * v * CFC.abs x)‖ := by
      simpa using norm_add_le
        (vectorFunctional s.Ω (y * x) - vectorFunctional s.Ω (y * v * CFC.abs x))
        (vectorFunctional s.Ω (y * v * CFC.abs x))
    _ ≤ _ := by linarith

private theorem tr_approx (M : VonNeumannAlgebra H) (s : TracialStandardForm M)
    {x : H →L[ℂ] H} (hx : x ∈ M) (e : ℝ) (he : 0 < e) :
    ∃ y : H →L[ℂ] H, y ∈ M ∧ ‖y‖ ≤ 1 ∧
      (vectorFunctional s.Ω (CFC.abs x)).re ≤ (vectorFunctional s.Ω (y * x)).re + e := by
  obtain ⟨v, hv, hvnorm, _, hvapp⟩ := approx_polar M hx e he
  refine ⟨star v, star_mem hv, by simpa using hvnorm, ?_⟩
  have h := (vf_bound s.Ω s.unit_vector (CFC.abs x - star v * x)).trans hvapp
  have h' := (Complex.re_le_norm _).trans h
  rw [vf_sub, Complex.sub_re] at h'
  linarith

private theorem tr_triangle (M : VonNeumannAlgebra H) (s : TracialStandardForm M)
    {x y : H →L[ℂ] H} (hx : x ∈ M) (hy : y ∈ M) :
    (vectorFunctional s.Ω (CFC.abs (x + y))).re ≤
      (vectorFunctional s.Ω (CFC.abs x)).re + (vectorFunctional s.Ω (CFC.abs y)).re := by
  apply le_of_forall_pos_le_add
  intro e he
  obtain ⟨z, hz, hzn, hza⟩ := tr_approx M s (add_mem hx hy) e he
  rw [mul_add, vf_add, Complex.add_re] at hza
  have h1 := (Complex.re_le_norm _).trans (tr_bound M s hx hz)
  have h2 := (Complex.re_le_norm _).trans (tr_bound M s hy hz)
  have hp1 : 0 ≤ (vectorFunctional s.Ω (CFC.abs x)).re := by
    rw [vf_nonneg_sq s.Ω (CFC.abs_nonneg x)]
    positivity
  have hp2 : 0 ≤ (vectorFunctional s.Ω (CFC.abs y)).re := by
    rw [vf_nonneg_sq s.Ω (CFC.abs_nonneg y)]
    positivity
  have h1' := mul_le_of_le_one_left hp1 hzn
  have h2' := mul_le_of_le_one_left hp2 hzn
  linarith

private theorem tr_star_le (M : VonNeumannAlgebra H) (s : TracialStandardForm M)
    {x : H →L[ℂ] H} (hx : x ∈ M) :
    (vectorFunctional s.Ω (CFC.abs (star x))).re ≤ (vectorFunctional s.Ω (CFC.abs x)).re := by
  apply le_of_forall_pos_le_add
  intro e he
  obtain ⟨z, hz, hzn, hza⟩ := tr_approx M s (star_mem hx) e he
  have heq : (vectorFunctional s.Ω (z * star x)).re =
      (vectorFunctional s.Ω (star z * x)).re := by
    have h : z * star x = star (x * star z) := by simp
    rw [h, vf_star, Complex.conj_re, s.tracial x hx (star z) (star_mem hz)]
  rw [heq] at hza
  have h1 := (Complex.re_le_norm _).trans (tr_bound M s hx (star_mem hz))
  rw [norm_star] at h1
  have hp : 0 ≤ (vectorFunctional s.Ω (CFC.abs x)).re := by
    rw [vf_nonneg_sq s.Ω (CFC.abs_nonneg x)]
    positivity
  have h2 := mul_le_of_le_one_left hp hzn
  linarith

private theorem tr_star (M : VonNeumannAlgebra H) (s : TracialStandardForm M)
    {x : H →L[ℂ] H} (hx : x ∈ M) :
    (vectorFunctional s.Ω (CFC.abs (star x))).re = (vectorFunctional s.Ω (CFC.abs x)).re := by
  apply le_antisymm (tr_star_le M s hx)
  simpa using tr_star_le M s (star_mem hx)


omit [CompleteSpace H] in
private theorem conj_apply (J : H ≃ₗᵢ⋆[ℂ] H) (x : H →L[ℂ] H) (z : H) :
    conjugate J x z = J (x (J z)) := rfl

omit [CompleteSpace H] in
private theorem conj_invo (J : H ≃ₗᵢ⋆[ℂ] H) (hJ : Function.Involutive J) :
    Function.Involutive (conjugate J) := by
  intro x
  ext z
  simp only [conj_apply]
  rw [hJ _, hJ _]

omit [CompleteSpace H] in
private theorem conj_add (J : H ≃ₗᵢ⋆[ℂ] H) (x y : H →L[ℂ] H) :
    conjugate J (x + y) = conjugate J x + conjugate J y := by
  ext z
  simp only [conj_apply, add_apply, map_add]

omit [CompleteSpace H] in
private theorem conj_smul (J : H ≃ₗᵢ⋆[ℂ] H) (c : ℂ) (x : H →L[ℂ] H) :
    conjugate J (c • x) = conj c • conjugate J x := by
  ext z
  simp only [conj_apply, smul_apply, map_smulₛₗ]

omit [CompleteSpace H] in
private theorem conj_mul (J : H ≃ₗᵢ⋆[ℂ] H) (hJ : Function.Involutive J)
    (x y : H →L[ℂ] H) :
    conjugate J (x * y) = conjugate J x * conjugate J y := by
  ext z
  simp only [conj_apply, mul_apply_eq_comp]
  rw [hJ _]

omit [CompleteSpace H] in
private theorem re_inner_J (J : H ≃ₗᵢ⋆[ℂ] H) (x y : H) :
    (inner ℂ (J x) (J y)).re = (inner ℂ x y).re := by
  change RCLike.re (inner ℂ (J x) (J y)) = RCLike.re (inner ℂ x y)
  rw [re_inner_eq_norm_add_mul_self_sub_norm_sub_mul_self_div_four,
    re_inner_eq_norm_add_mul_self_sub_norm_sub_mul_self_div_four]
  simp only [← map_add, ← map_sub, J.norm_map]

private theorem conj_star (J : H ≃ₗᵢ⋆[ℂ] H) (hJ : Function.Involutive J)
    (x : H →L[ℂ] H) :
    conjugate J (star x) = star (conjugate J x) := by
  ext z
  have heq : ∀ w : H, (inner ℂ w (conjugate J (star x) z)).re =
      (inner ℂ w (star (conjugate J x) z)).re := by
    intro w
    rw [ContinuousLinearMap.star_eq_adjoint (conjugate J x), ContinuousLinearMap.adjoint_inner_right]
    simp only [conj_apply]
    calc
      _ = (inner ℂ (J w) (star x (J z))).re := by
        rw [← re_inner_J J w (J (star x (J z))), hJ]
      _ = (inner ℂ (x (J w)) (J z)).re := by
        rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
      _ = _ := by rw [← re_inner_J J (x (J w)) (J z), hJ]
  let a := conjugate J (star x) z
  let b := star (conjugate J x) z
  have h := heq (a - b)
  have hn : (inner ℂ (a - b) (a - b)).re = 0 := by
    rw [inner_sub_right, Complex.sub_re]
    exact sub_eq_zero.mpr h
  change RCLike.re (inner ℂ (a - b) (a - b)) = 0 at hn
  rw [inner_self_eq_norm_sq] at hn
  have h0 : ‖a - b‖ = 0 := by nlinarith
  exact sub_eq_zero.mp (norm_eq_zero.mp h0)

private theorem conj_nonneg (J : H ≃ₗᵢ⋆[ℂ] H) (hJ : Function.Involutive J)
    {x : H →L[ℂ] H} (hx : 0 ≤ x) :
    0 ≤ conjugate J x := by
  have hh : star (CFC.sqrt x) * CFC.sqrt x = x := by
    rw [(CFC.sqrt_nonneg x).isSelfAdjoint.star_eq, CFC.sqrt_mul_sqrt_self x hx]
  rw [← hh, conj_mul J hJ, conj_star J hJ]
  exact star_mul_self_nonneg _

private theorem conj_abs (J : H ≃ₗᵢ⋆[ℂ] H) (hJ : Function.Involutive J)
    (x : H →L[ℂ] H) :
    CFC.abs (conjugate J x) = conjugate J (CFC.abs x) := by
  rw [CFC.abs, ← conj_star J hJ, ← conj_mul J hJ]
  apply (CFC.sqrt_eq_iff _ _ (conj_nonneg J hJ (star_mul_self_nonneg x))
    (conj_nonneg J hJ (CFC.abs_nonneg x))).2
  rw [← conj_mul J hJ, CFC.abs_mul_abs]

private noncomputable def commToM (M : VonNeumannAlgebra H) (s : TracialStandardForm M) :
    M.commutant.toStarSubalgebra ≃ₗ[ℂ] M.toStarSubalgebra where
  toFun x := ⟨conjugate s.J (star (x : H →L[ℂ] H)),
    (s.conjugates_commutant _).mp (star_mem x.property)⟩
  invFun x := ⟨conjugate s.J (star (x : H →L[ℂ] H)), by
    apply (s.conjugates_commutant _).mpr
    rw [conj_invo s.J s.involution]
    exact star_mem x.property⟩
  left_inv x := by
    apply Subtype.ext
    change conjugate s.J (star (conjugate s.J (star (x : H →L[ℂ] H)))) = _
    rw [← conj_star s.J s.involution, star_star, conj_invo s.J s.involution]
  right_inv x := by
    apply Subtype.ext
    change conjugate s.J (star (conjugate s.J (star (x : H →L[ℂ] H)))) = _
    rw [← conj_star s.J s.involution, star_star, conj_invo s.J s.involution]
  map_add' x y := by
    apply Subtype.ext
    change conjugate s.J (star ((x : H →L[ℂ] H) + (y : H →L[ℂ] H))) = _
    rw [star_add, conj_add]
    rfl
  map_smul' c x := by
    apply Subtype.ext
    change conjugate s.J (star (c • (x : H →L[ℂ] H))) = _
    rw [star_smul, conj_smul]
    simp only [Complex.star_def, Complex.conj_conj]
    rfl


private def TraceCarrier (D : Type u) : Type u := D

private def carrierEquiv (D : Type u) : TraceCarrier D ≃ D := Equiv.refl D

private instance (D : Type u) [AddCommGroup D] : AddCommGroup (TraceCarrier D) :=
  (carrierEquiv D).addCommGroup

private instance (D : Type u) [AddCommGroup D] [Module ℂ D] : Module ℂ (TraceCarrier D) :=
  (carrierEquiv D).module ℂ

private def carrierLinearEquiv (D : Type u) [AddCommGroup D] [Module ℂ D] :
    TraceCarrier D ≃ₗ[ℂ] D := (carrierEquiv D).linearEquiv ℂ

private theorem dense_comp_surj {A B C : Type u} [TopologicalSpace C] {f : B → C} {g : A → B}
    (hf : DenseRange f) (hg : Function.Surjective g) : DenseRange (f ∘ g) := by
  intro z
  rw [Set.range_comp, hg.range_eq, Set.image_univ]
  exact hf z

end OMA.Aux_mo_344683

open OMA.S_mo_344683 OMA.Aux_mo_344683

theorem OMA.solution : type_of% @OMA.S_mo_344683.main := by
  intro H _ _ _ M hM s mass hmass
  dsimp only
  let p : M.toStarSubalgebra → ℝ := fun x =>
    traceNorm (fun x => (mass : ℂ) * vectorFunctional s.Ω x) x
  have hp (x : M.toStarSubalgebra) :
      p x = mass * (vectorFunctional s.Ω (CFC.abs (x : H →L[ℂ] H))).re := by
    simp [p, traceNorm, Complex.mul_re]
  have hpnn (x : M.toStarSubalgebra) : 0 ≤ p x := by
    rw [hp, vf_nonneg_sq s.Ω (CFC.abs_nonneg _)]
    positivity
  have hpsmul (c : ℂ) (x : M.toStarSubalgebra) : p (c • x) = ‖c‖ * p x := by
    rw [hp, hp]
    change mass * (vectorFunctional s.Ω (CFC.abs (c • (x : H →L[ℂ] H)))).re = _
    rw [CFC.abs_smul]
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
    simp only [vectorFunctional, smul_apply, inner_smul_right]
    change mass * ((‖c‖ : ℂ) * inner ℂ s.Ω (CFC.abs (x : H →L[ℂ] H) s.Ω)).re = _
    rw [Complex.re_ofReal_mul]
    ring
  have hptr (x y : M.toStarSubalgebra) : p (x + y) ≤ p x + p y := by
    rw [hp, hp, hp, ← mul_add]
    apply mul_le_mul_of_nonneg_left _ hmass.le
    exact tr_triangle M s x.property y.property
  have hpzero (x : M.toStarSubalgebra) : p x = 0 ↔ x = 0 := by
    constructor
    · intro hx
      rw [hp, vf_nonneg_sq s.Ω (CFC.abs_nonneg _)] at hx
      have hz : CFC.sqrt (CFC.abs (x : H →L[ℂ] H)) s.Ω = 0 := by
        apply norm_eq_zero.mp
        have h := (mul_eq_zero.mp hx).resolve_left hmass.ne'
        nlinarith
      let b : M.toStarSubalgebra :=
        ⟨CFC.sqrt (CFC.abs (x : H →L[ℂ] H)), sqrt_in M (abs_in M x.property)⟩
      have hb : b = 0 := s.separating (by simpa [b] using hz)
      have hb' : CFC.sqrt (CFC.abs (x : H →L[ℂ] H)) = 0 :=
        congrArg (fun q : M.toStarSubalgebra => (q : H →L[ℂ] H)) hb
      have ha := CFC.sqrt_mul_sqrt_self (CFC.abs (x : H →L[ℂ] H)) (CFC.abs_nonneg _)
      rw [hb', zero_mul] at ha
      apply Subtype.ext
      exact CFC.abs_eq_zero_iff.mp ha.symm
    · rintro rfl
      simp [hp, vectorFunctional]
  let L := commToM M s
  have hL (x : M.commutant.toStarSubalgebra) :
      p (L x) = traceNorm (fun y => (mass : ℂ) * vectorFunctional s.Ω (conjugate s.J (star y)))
        (x : H →L[ℂ] H) := by
    rw [hp]
    change mass * (vectorFunctional s.Ω (CFC.abs (conjugate s.J (star (x : H →L[ℂ] H))))).re = _
    have hx : conjugate s.J (x : H →L[ℂ] H) ∈ M :=
      (s.conjugates_commutant _).mp x.property
    rw [conj_star s.J s.involution, tr_star M s hx, conj_abs s.J s.involution,
      traceNorm, (CFC.abs_nonneg (x : H →L[ℂ] H)).isSelfAdjoint.star_eq]
    simp [Complex.mul_re]
  let : Norm (TraceCarrier ↥M.toStarSubalgebra) := ⟨fun x => p x⟩
  have core : NormedSpace.Core ℂ (TraceCarrier ↥M.toStarSubalgebra) :=
    { norm_nonneg := hpnn
      norm_smul := hpsmul
      norm_triangle := hptr
      norm_eq_zero_iff := hpzero }
  let : NormedAddCommGroup (TraceCarrier ↥M.toStarSubalgebra) := NormedAddCommGroup.ofCore core
  let : NormedSpace ℂ (TraceCarrier ↥M.toStarSubalgebra) := NormedSpace.ofCore core
  let E := UniformSpace.Completion (TraceCarrier ↥M.toStarSubalgebra)
  let i : TraceCarrier ↥M.toStarSubalgebra →ₗᵢ[ℂ] E := UniformSpace.Completion.toComplₗᵢ
  let j := (carrierLinearEquiv ↥M.toStarSubalgebra).symm
  have hi : DenseRange i := UniformSpace.Completion.denseRange_coe
  refine ⟨E, inferInstance, inferInstance, inferInstance, E, inferInstance, inferInstance,
    inferInstance, ?_, ?_, ⟨LinearIsometryEquiv.refl ℂ E⟩⟩
  · refine ⟨i.toLinearMap.comp j.toLinearMap, i.injective.comp j.injective, ?_, ?_⟩
    · exact dense_comp_surj hi j.surjective
    · intro x
      exact i.norm_map (j x)
  · let k := L.trans j
    refine ⟨i.toLinearMap.comp k.toLinearMap, i.injective.comp k.injective, ?_, ?_⟩
    · exact dense_comp_surj (f := i) (g := k) hi k.surjective
    · intro x
      exact (i.norm_map (k x)).trans (hL x)
