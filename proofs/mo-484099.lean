import OMAStatements.S_mo_484099

-- Problem: Order of E[max_i |x_i + z_i| - max_i |z_i|]
-- Upstream: formal-conjectures statements/mo-484099.lean (declaration OMA.S_mo_484099.main)
-- Credit: @sdphadke (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
--
-- Proof idea (easy regime only: 2 * E‖z‖ ≤ ‖x‖):
-- Upper bound is the triangle inequality, integrated over a probability measure.
-- Lower bound is Jensen for the convex norm with E z = 0, done without Jensen:
-- ‖x‖ = ‖∫ (x+z)‖ ≤ ∫ ‖x+z‖, using ∫ z = 0 coordinate-wise
-- (each coordinate is a standard normal, mean 0) and ∫ (x+z) = x.
-- Then F = ∫‖x+z‖ - ∫‖z‖ ≥ ‖x‖ - E‖z‖ ≥ ‖x‖/2 by the hypothesis.

open MeasureTheory ProbabilityTheory OMA.S_mo_484099

instance gauss_isProbabilityMeasure (n : ℕ) :
    IsProbabilityMeasure (OMA.S_mo_484099.gauss n) where
  measure_univ := by
    unfold OMA.S_mo_484099.gauss
    simp

lemma integrable_coord (n : ℕ) (i : Fin n) :
    Integrable (fun z : Fin n → ℝ => ‖z i‖) (OMA.S_mo_484099.gauss n) := by
  have h0 : Integrable id (gaussianReal 0 1) :=
    (memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable (le_refl 1)
  exact (integrable_eval h0).norm

lemma norm_le_sum_norm (n : ℕ) (z : Fin n → ℝ) :
    ‖z‖ ≤ ∑ i, ‖z i‖ := by
  rw [Pi.norm_def]
  have h2 : (Finset.univ.sup fun b => ‖z b‖₊) ≤ ∑ i, ‖z i‖₊ := by
    apply Finset.sup_le
    intro b _
    exact Finset.single_le_sum (f := fun i => ‖z i‖₊) (fun i _ => zero_le)
      (Finset.mem_univ b)
  have h3 : (↑(Finset.univ.sup fun b => ‖z b‖₊) : ℝ) ≤ ↑(∑ i, ‖z i‖₊) :=
    NNReal.coe_le_coe.mpr h2
  rw [NNReal.coe_sum] at h3
  simpa using h3

lemma integrable_norm_gauss (n : ℕ) :
    Integrable (fun z : Fin n → ℝ => ‖z‖) (OMA.S_mo_484099.gauss n) := by
  refine Integrable.mono'
    (integrable_finsetSum Finset.univ (fun i _ => integrable_coord n i))
    continuous_norm.aestronglyMeasurable ?_
  filter_upwards with z
  simpa using norm_le_sum_norm n z

lemma integrable_norm_add_gauss (n : ℕ) (x : Fin n → ℝ) :
    Integrable (fun z : Fin n → ℝ => ‖x + z‖) (OMA.S_mo_484099.gauss n) := by
  refine Integrable.mono' ((integrable_const ‖x‖).add (integrable_norm_gauss n))
    ((continuous_const.add continuous_id).norm).aestronglyMeasurable ?_
  filter_upwards with z
  simpa using norm_add_le x z

lemma integrable_id_gauss (n : ℕ) :
    Integrable id (OMA.S_mo_484099.gauss n) := by
  rw [integrable_pi_iff]
  intro i
  exact integrable_eval
    ((memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable (le_refl 1))

lemma integral_id_gauss (n : ℕ) : ∫ z, z ∂(OMA.S_mo_484099.gauss n) = 0 := by
  funext i
  have h := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).integral_comp_comm
    (integrable_id_gauss n)
  have h2 : (∫ z, z ∂(OMA.S_mo_484099.gauss n)) i
      = ∫ z, z i ∂(OMA.S_mo_484099.gauss n) := h.symm
  rw [h2]
  show ∫ z, z i ∂(OMA.S_mo_484099.gauss n) = 0
  unfold OMA.S_mo_484099.gauss
  rw [integral_eval, integral_id_gaussianReal]

theorem OMA.solution : type_of% @OMA.S_mo_484099.main := by
  intro n x hx
  have hnorm := integrable_norm_gauss n
  have hnormx := integrable_norm_add_gauss n x
  have hid := integrable_id_gauss n
  have hF : OMA.S_mo_484099.F n x
      = (∫ z, ‖x + z‖ ∂(OMA.S_mo_484099.gauss n))
        - ∫ z, ‖z‖ ∂(OMA.S_mo_484099.gauss n) := by
    unfold OMA.S_mo_484099.F
    exact integral_sub hnormx hnorm
  have hmean : ∫ z, (x + z) ∂(OMA.S_mo_484099.gauss n) = x := by
    have h1 : ∫ z, (x + z) ∂(OMA.S_mo_484099.gauss n)
        = ∫ z, x ∂(OMA.S_mo_484099.gauss n)
          + ∫ z, z ∂(OMA.S_mo_484099.gauss n) :=
      integral_add (integrable_const x) hid
    rw [h1, integral_id_gauss n, add_zero]
    simp [integral_const]
  have hlow : ‖x‖ ≤ ∫ z, ‖x + z‖ ∂(OMA.S_mo_484099.gauss n) := by
    calc ‖x‖ = ‖∫ z, (x + z) ∂(OMA.S_mo_484099.gauss n)‖ := by rw [hmean]
    _ ≤ ∫ z, ‖x + z‖ ∂(OMA.S_mo_484099.gauss n) :=
        norm_integral_le_integral_norm _
  constructor
  · rw [hF]
    linarith
  · rw [hF]
    have hub : (∫ z, ‖x + z‖ ∂(OMA.S_mo_484099.gauss n))
        ≤ ‖x‖ + ∫ z, ‖z‖ ∂(OMA.S_mo_484099.gauss n) := by
      have h2 : (∫ z, ‖x + z‖ ∂(OMA.S_mo_484099.gauss n))
          ≤ ∫ z, (‖x‖ + ‖z‖) ∂(OMA.S_mo_484099.gauss n) := by
        apply integral_mono_ae hnormx ((integrable_const ‖x‖).add hnorm)
        filter_upwards with z
        exact norm_add_le x z
      have h3 : (∫ z, (‖x‖ + ‖z‖) ∂(OMA.S_mo_484099.gauss n))
          = ‖x‖ + ∫ z, ‖z‖ ∂(OMA.S_mo_484099.gauss n) := by
        rw [integral_add (integrable_const ‖x‖) hnorm]
        simp [integral_const]
      rw [h3] at h2
      exact h2
    linarith
