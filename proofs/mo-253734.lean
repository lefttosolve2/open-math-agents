import OMAStatements.S_mo_253734

-- Problem: mo-253734
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_253734.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace MO253734

open OMA.S_mo_253734

noncomputable def phi (t : ℝ) (x : E 1) : ℝ :=
  (1 + 8 * t) * (1 - (x 0)^2)^2

theorem phi_smooth : ContDiff ℝ 2 (fun p : ℝ × E 1 => phi p.1 p.2) := by
  have hc : ContDiff ℝ 2 (fun p : ℝ × E 1 => p.2 0) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 => ℝ) 0).contDiff.comp contDiff_snd
  unfold phi
  fun_prop

theorem phi_time (t : ℝ) (x : E 1) :
    deriv (fun τ => phi τ x) t = 8 * (1 - (x 0)^2)^2 := by
  have h := (((hasDerivAt_id t).const_mul 8).const_add 1).mul_const ((1 - (x 0)^2)^2)
  simpa [phi] using h.deriv

theorem phi_laplacian (t : ℝ) (x : E 1) :
    laplacian (phi t) x = (1 + 8*t) * (12*(x 0)^2 - 4) := by
  let z : ℝ := x 0
  let a : ℝ := 1 + 8*t
  have path : (fun r : ℝ => phi t (x + r • EuclideanSpace.single 0 (1 : ℝ))) =
      (fun r => a * (1 - (z + r)^2)^2) := by
    funext r
    simp [phi, a, z, PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single]
  have first : deriv (fun r : ℝ => a * (1 - (z + r)^2)^2) =
      (fun r => a * (4*(z+r)^3 - 4*(z+r))) := by
    funext r
    have h := (((((hasDerivAt_id r).const_add z).pow 2).const_sub 1).pow 2).const_mul a
    convert h.deriv using 1 <;> dsimp <;> ring
  have h₁ := (hasDerivAt_id (0 : ℝ)).const_add z
  have h₂ := ((((h₁.pow 3).const_mul 4).sub (h₁.const_mul 4))).const_mul a
  unfold laplacian
  rw [Fin.sum_univ_one, path, iteratedDeriv_succ, iteratedDeriv_one, first]
  convert h₂.deriv using 1 <;> dsimp [z, a] <;> ring

theorem phi_nonneg_op (t : ℝ) (x : E 1) (ht : 0 ≤ t) (ht' : t ≤ 1/8) :
    0 ≤ deriv (fun τ => phi τ x) t + laplacian (phi t) x := by
  rw [phi_time, phi_laplacian]
  have h : 0 ≤ 4 - 32*t := by linarith
  calc
    0 ≤ (1+8*t)*4*(x 0)^2*(1+(x 0)^2) + (4-32*t)*(1-(x 0)^2)^2 := by positivity
    _ = _ := by ring

end MO253734

open OMA.S_mo_253734 Set MeasureTheory Metric

namespace MO253734

abbrev domain := ball (0 : E 1) 1

lemma mem_domain (x : E 1) : x ∈ domain ↔ (x 0)^2 < 1 := by
  simp [domain, EuclideanSpace.ball_zero_eq 1 zero_le_one]

lemma domain_regular : IsRegularDomain domain := by
  let L := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0
  refine ⟨isBounded_ball, fun x => (L x)^2 - 1, (L.contDiff.pow 2).sub contDiff_const, ?_, ?_⟩
  · ext x
    rw [mem_domain]
    exact (sub_lt_zero.symm)
  · intro x hx hz
    have hd := ((L.hasFDerivAt (x := x)).pow 2).sub (hasFDerivAt_const (1 : ℝ) x)
    have hz' := hd.fderiv.symm.trans hz
    have hv := congrArg (fun A : E 1 →L[ℝ] ℝ => A x) hz'
    simp [nsmul_eq_mul] at hv
    change (L x)^2 - 1 = 0 at hx
    nlinarith

lemma boundary_sq (x : E 1) (hx : x ∈ frontier domain) : (x 0)^2 = 1 := by
  simpa [domain, frontier_ball _ one_ne_zero, EuclideanSpace.sphere_zero_eq 1 zero_le_one,
    Fin.sum_univ_one] using hx

lemma one_memLp : MemLp (fun _ : E 1 => (1 : ℝ)) 2 (volume.restrict domain) := by
  have : IsFiniteMeasure (volume.restrict domain) :=
    (isFiniteMeasure_restrict).2 measure_ball_lt_top.ne
  exact memLp_const 1

lemma initial_pos : 0 < ∫ x in domain, (1 - (x 0)^2)^2 := by
  let L := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0
  have hc : Continuous (fun x : E 1 => (1 - (x 0)^2)^2) :=
    (continuous_const.sub (L.continuous.pow 2)).pow 2
  have hi : IntegrableOn (fun x : E 1 => (1 - (x 0)^2)^2) domain :=
    (hc.continuousOn.integrableOn_compact (isCompact_closedBall (0 : E 1) 1)).mono_set
      ball_subset_closedBall
  apply (setIntegral_pos_iff_support_of_nonneg_ae (Filter.Eventually.of_forall fun _ => sq_nonneg _) hi).2
  apply lt_of_lt_of_le (measure_ball_pos volume (0 : E 1) zero_lt_one) (measure_mono ?_)
  intro x hx
  exact ⟨pow_ne_zero 2 (sub_pos.mpr ((mem_domain x).mp hx)).ne', hx⟩

end MO253734

namespace MO253734

lemma test_ok : IsTest domain (1/8) phi := by
  refine ⟨phi_smooth, ?_⟩
  intro t ht x hx
  simp [phi, boundary_sq x hx]

lemma incompatible (h y : ℝ → E 1 → ℝ)
    (hs : IsSolution domain ∅ (1/8) (fun _ => 1) h y)
    (hy : ∀ᵐ p ∂volume.restrict (Ioo (0 : ℝ) (1/8) ×ˢ domain), 0 ≤ y p.1 p.2)
    (hf : ∀ᵐ x ∂volume.restrict domain, y (1/8) x = 0) : False := by
  have he := hs.2.2 phi test_ok (1/8) ⟨by norm_num, le_rfl⟩
  have hend : (∫ x in domain, y (1/8) x * phi (1/8) x) = 0 := by
    calc
      _ = ∫ _x in domain, (0 : ℝ) := by
        apply integral_congr_ae
        filter_upwards [hf] with x hx
        simp only [hx, zero_mul]
      _ = 0 := by simp
  have hr : 0 ≤ ∫ p in Ioo (0 : ℝ) (1/8) ×ˢ domain,
      y p.1 p.2 * (deriv (fun τ => phi τ p.2) p.1 + laplacian (phi p.1) p.2) := by
    apply integral_nonneg_of_ae
    filter_upwards [hy, ae_restrict_mem (μ := volume)
      (measurableSet_Ioo.prod (isOpen_ball (x := (0 : E 1)) (ε := 1)).measurableSet)] with p hp hm
    exact mul_nonneg hp (phi_nonneg_op _ _ hm.1.1.le hm.1.2.le)
  rw [hend] at he
  simp only [Set.prod_empty, setIntegral_empty, add_zero, zero_sub, one_mul] at he
  have hi : 0 < ∫ x in domain, phi 0 x := by simpa [phi] using initial_pos
  linarith

end MO253734

open MO253734 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_253734.main) := by
  intro claim
  obtain ⟨h, y, _, hs, hy, hf⟩ :=
    claim 1 domain ∅ (1/8) (fun _ => 1) le_rfl domain_regular isOpen_empty
      (empty_subset _) (by norm_num) one_memLp (Filter.Eventually.of_forall fun _ => zero_le_one)
  exact incompatible h y hs hy hf
