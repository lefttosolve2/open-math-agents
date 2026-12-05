import OMAStatements.S_arxiv_2409_07565

open Filter
open scoped Topology

namespace OMA.S_arxiv_2409_07565

private theorem quartic_trace {R : Type*} [Ring R] [Algebra ℝ R]
    (tr : R →ₗ[ℝ] ℝ) (cyclic : ∀ U V : R, tr (U * V) = tr (V * U))
    (A B : R) :
    tr ((A + B)^4 + (A - B)^4) =
      2 * tr (A^4 + B^4) + 4 * tr (A*B*A*B) + 8 * tr (A^2*B^2) := by
  have h₁ : tr (A * B^2 * A) = tr (A^2 * B^2) := by
    rw [cyclic (A * B^2) A]; congr 1; noncomm_ring
  have h₂ : tr (B * A^2 * B) = tr (A^2 * B^2) := by
    rw [cyclic (B * A^2) B, ← mul_assoc, ← pow_two, cyclic (B^2) (A^2)]
  have h₃ : tr (B^2 * A^2) = tr (A^2 * B^2) := cyclic _ _
  have h₄ : tr (B * A * B * A) = tr (A*B*A*B) := by
    rw [cyclic (B*A*B) A]; congr 1; noncomm_ring
  have h₅ : tr (A^2 * B^2 + A * B^2 * A + B * A^2 * B + B^2 * A^2) =
      4 * tr (A^2 * B^2) := by simp only [map_add, h₁, h₂, h₃]; ring
  have expand : (A + B)^4 + (A - B)^4 =
      2 • ((A^4+B^4) + (A*B*A*B+B*A*B*A) +
      (A^2*B^2 + A*B^2*A + B*A^2*B + B^2*A^2)) := by noncomm_ring
  rw [expand, map_nsmul]
  rw [map_add, h₅, map_add]
  simp only [map_add, h₄, nsmul_eq_mul, Nat.cast_ofNat]
  ring

private theorem action_identity {R : Type} [Ring R] [Algebra ℝ R]
    (tr : R →ₗ[ℝ] ℝ) (cyclic : ∀ U V : R, tr (U * V) = tr (V * U))
    (g : ℝ) (A B : R) : doubleAction tr g A B =
      singleAction tr (2 * g) ((Real.sqrt 2)⁻¹ • (A + B)) +
      singleAction tr (2 * g) ((Real.sqrt 2)⁻¹ • (A - B)) := by
  have hq : tr ((A+B)^2) + tr ((A-B)^2) = 2 * tr (A^2 + B^2) := by
    rw [← map_add, ← Nat.cast_ofNat (R := ℝ) (n := 2), ← nsmul_eq_mul, ← map_nsmul]
    congr 1; noncomm_ring
  have hr : tr ((A+B)^4) + tr ((A-B)^4) =
      2 * tr (A^4+B^4) + 4 * tr (A*B*A*B) + 8 * tr (A^2*B^2) := by
    rw [← map_add]; exact quartic_trace tr cyclic A B
  have hroot : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2 : (Real.sqrt 2)⁻¹ ^ 2 = (1/2 : ℝ) := by rw [inv_pow, hroot]; norm_num
  have h4 : (Real.sqrt 2)⁻¹ ^ 4 = (1/4 : ℝ) := by
    calc
      _ = ((Real.sqrt 2)⁻¹ ^ 2)^2 := by ring
      _ = _ := by rw [h2]; norm_num
  simp only [doubleAction, singleAction, smul_pow, map_smul, smul_eq_mul, h2, h4]
  linarith [congrArg (g * ·) hr]

private theorem moment_identity {g : ℝ} (hg : critical < g) (h0 : g ≠ 0) :
    freeEnergyDerivative g = (secondMoment g - 1) / (2 * g) := by
  let s := Real.sqrt (1 + 24 * g)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s^2 = 1 + 24 * g := Real.sq_sqrt (by unfold critical at hg; linarith)
  have hp : 1 + s ≠ 0 := by linarith
  change -4 * (1 + 3 * s) / (1+s)^3 = ((4 * (2/(1+s)) - (2/(1+s))^2)/3 - 1) / (2*g)
  field_simp
  linear_combination (-1 - 3*s) * hs2.symm

private theorem root_tendsto : Tendsto (fun h : ℝ => Real.sqrt (24*h)) (𝓝[>] 0) (𝓝 0) := by
  have h : ContinuousAt (fun h : ℝ => Real.sqrt (24*h)) 0 := by fun_prop
  have ht := (h.continuousWithinAt (s := Set.Ioi 0)).tendsto
  simpa only [mul_zero, Real.sqrt_zero] using ht

private theorem on_right (h : ℝ) : 1 + 24 * (critical + h) = 24 * h := by
  unfold critical
  ring

private theorem root_mul_on_right (h : ℝ) :
    Real.sqrt (24 * h) = Real.sqrt 24 * Real.sqrt h := Real.sqrt_mul (by norm_num) _

private theorem scaled_on_right {h : ℝ} (hh : 0 < h) :
    (freeEnergyDerivative (critical + h) + 4) / Real.sqrt h =
       (96 * Real.sqrt h) * (3 + Real.sqrt (24*h)) / (1 + Real.sqrt (24*h))^3 := by
  let s := Real.sqrt (24*h)
  let r := Real.sqrt h
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hr : 0 < r := Real.sqrt_pos.2 hh
  have hs2 : s^2 = 24*h := Real.sq_sqrt (by positivity)
  have hr2 : r^2 = h := Real.sq_sqrt hh.le
  have hp : 1+s ≠ 0 := by linarith
  rw [freeEnergyDerivative, on_right]
  change (-4*(1+3*s)/(1+s)^3+4)/r = (96*r)*(3+s)/(1+s)^3
  field_simp
  linear_combination (12 + 4*s)*hs2 - (288 + 96*s)*hr2

private theorem remainder_on_right {h : ℝ} (hh : 0 < h) :
    (freeEnergyDerivative (critical + h) + 4 - 288*h) / (h * Real.sqrt h) =
      -96 * Real.sqrt 24 * (8 + 9 * Real.sqrt (24*h) + 3 * (Real.sqrt (24*h))^2) /
        (1 + Real.sqrt (24*h))^3 := by
  let s := Real.sqrt (24*h)
  let r := Real.sqrt h
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hr : 0 < r := Real.sqrt_pos.2 hh
  have hs2 : s^2 = 24*h := Real.sq_sqrt (by positivity)
  have heq : s = Real.sqrt 24 * r := root_mul_on_right h
  have hp : 1+s ≠ 0 := by linarith
  rw [freeEnergyDerivative, on_right]
  change (-4*(1+3*s)/(1+s)^3+4-288*h)/(h*r) =
    -96*Real.sqrt 24*(8+9*s+3*s^2)/(1+s)^3
  field_simp
  linear_combination (12+4*s)*hs2 - 96*h*(8+9*s+3*s^2)*heq

private theorem root_limit : Tendsto (fun h : ℝ =>
    (freeEnergyDerivative (critical + h) + 4) / Real.sqrt h) (𝓝[>] 0) (𝓝 0) := by
  have hr : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hc : ContinuousWithinAt Real.sqrt (Set.Ioi (0 : ℝ)) 0 :=
      Real.continuous_sqrt.continuousWithinAt
    simpa only [Real.sqrt_zero] using hc.tendsto
  have h := ((tendsto_const_nhds (x := (96 : ℝ)).mul hr).mul
      (tendsto_const_nhds (x := (3 : ℝ)).add root_tendsto)).div
      ((tendsto_const_nhds (x := (1 : ℝ)).add root_tendsto).pow 3) (by norm_num)
  norm_num only [mul_zero, add_zero, one_pow, div_one] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact (scaled_on_right hx).symm

private theorem remainder_limit : Tendsto (fun h : ℝ =>
    (freeEnergyDerivative (critical + h) + 4 - 288*h) / (h * Real.sqrt h))
    (𝓝[>] 0) (𝓝 (-768 * Real.sqrt 24)) := by
  have h := (tendsto_const_nhds (x := (-96 * Real.sqrt 24)).mul
    ((tendsto_const_nhds (x := (8 : ℝ)).add
      (tendsto_const_nhds (x := (9 : ℝ)).mul root_tendsto)).add
      (tendsto_const_nhds (x := (3 : ℝ)).mul (root_tendsto.pow 2)))).div
    ((tendsto_const_nhds (x := (1 : ℝ)).add root_tendsto).pow 3) (by norm_num)
  norm_num only [mul_zero, add_zero, zero_pow, OfNat.ofNat_ne_zero, one_pow, div_one] at h
  have hv : (-96 * Real.sqrt 24 * 8 : ℝ) = -768 * Real.sqrt 24 := by ring
  rw [hv] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact (remainder_on_right hx).symm

private theorem square_root_coefficient (c d : ℝ) (h : Tendsto
    (fun h : ℝ => (freeEnergyDerivative (critical + h) - c) / Real.sqrt h)
    (𝓝[>] 0) (𝓝 d)) : c = -4 ∧ d = 0 := by
  have hr : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hc : ContinuousWithinAt Real.sqrt (Set.Ioi (0 : ℝ)) 0 :=
      Real.continuous_sqrt.continuousWithinAt
    simpa only [Real.sqrt_zero] using hc.tendsto
  have hzero : Tendsto (fun _ : ℝ => -4-c) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hb := (h.sub root_limit).mul hr
    simp only [mul_zero] at hb
    apply hb.congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hh : 0 < Real.sqrt x := Real.sqrt_pos.2 hx
    change ((_ - c) / Real.sqrt x - (_ + 4) / Real.sqrt x) * Real.sqrt x = -4-c
    field_simp
    ring
  have he : (0 : ℝ) = -4-c := tendsto_nhds_unique hzero tendsto_const_nhds
  have hc : c = -4 := by linarith
  subst c
  simp only [sub_neg_eq_add] at h
  exact ⟨rfl, tendsto_nhds_unique h root_limit⟩

end OMA.S_arxiv_2409_07565

open OMA.S_arxiv_2409_07565 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2409_07565.main := by
  exact ⟨action_identity, fun _ => moment_identity, square_root_coefficient,
    root_limit, remainder_limit⟩
