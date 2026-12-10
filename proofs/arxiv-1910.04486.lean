import OMAStatements.S_arxiv_1910_04486
import Mathlib

/-! Proof for arxiv-1910.04486: with t = (θ-1)/(cθ), cθδ₀ = t^(θ-1) and (θ-1)δ₀ = t^θ; the derivative is negative on the interior; the zero comes from the intermediate value theorem. -/

open OMA.S_arxiv_1910_04486 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1910_04486.main := by
  intro c θ a hc hθ ha haδ
  have hθ1 : 0 < θ - 1 := by linarith
  have hθ0 : 0 < θ := by linarith
  set t : ℝ := (θ - 1) / (c * θ) with ht
  have htpos : 0 < t := by positivity
  set P : ℝ := θ / (θ - 1) with hP
  have hP1 : P - 1 = 1 / (θ - 1) := by rw [hP]; field_simp; ring
  have hPpos : 0 < P := by positivity
  have hδ : delta0 c θ = 1 / (c * θ) * t ^ (θ - 1) := rfl
  have hδpos : 0 < delta0 c θ := by rw [hδ]; positivity
  have hcθδ : c * θ * delta0 c θ = t ^ (θ - 1) := by
    rw [hδ]; field_simp
  have hpow1 : (t ^ (θ - 1)) ^ P = t ^ θ := by
    rw [← Real.rpow_mul htpos.le]; congr 1; rw [hP]; field_simp
  have hpow2 : (t ^ (θ - 1)) ^ (P - 1) = t := by
    rw [← Real.rpow_mul htpos.le, hP1]
    rw [show (θ - 1) * (1 / (θ - 1)) = 1 by field_simp, Real.rpow_one]
  have hθδ : (θ - 1) * delta0 c θ = t ^ θ := by
    rw [hδ]
    have : t ^ θ = t ^ (1 + (θ - 1)) := by congr 1; ring
    rw [this, Real.rpow_add htpos, Real.rpow_one, ht]
    field_simp
  have hcPt : c * P * t = 1 := by rw [hP, ht]; field_simp
  set Y := θ * delta0 c θ - a with hY
  have hYpos : 0 < Y := by
    have : delta0 c θ < θ * delta0 c θ := by nlinarith
    linarith
  have hgY : g c θ a Y = a - delta0 c θ := by
    simp only [g]
    rw [show c * Y + c * a = c * θ * delta0 c θ by rw [hY]; ring, hcθδ, hpow1, ← hθδ, hY]
    ring
  have hg0 : 0 < g c θ a 0 := by
    simp only [g, mul_zero, zero_add, sub_zero]
    exact Real.rpow_pos_of_pos (by positivity) _
  have hcont : Continuous (g c θ a) := by
    unfold g
    exact ((continuous_const.mul continuous_id).add continuous_const).rpow_const
      (fun _ => Or.inr hPpos.le) |>.sub continuous_id
  have hderiv : ∀ y, 0 < c * y + c * a →
      HasDerivAt (g c θ a) (c * P * (c * y + c * a) ^ (P - 1) - 1) y := by
    intro y hy
    have h1 : HasDerivAt (fun y => c * y + c * a) c y := by
      simpa using ((hasDerivAt_id y).const_mul c).add_const (c * a)
    have h2 := h1.rpow_const (p := P) (Or.inl hy.ne')
    exact h2.sub (hasDerivAt_id y)
  have hanti : StrictAntiOn (g c θ a) (Set.Icc 0 Y) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc 0 Y) hcont.continuousOn
    intro y hy
    rw [interior_Icc] at hy
    obtain ⟨hy0, hyY⟩ := hy
    have hpos : 0 < c * y + c * a := by positivity
    rw [(hderiv y hpos).deriv]
    have hlt : c * y + c * a < t ^ (θ - 1) := by
      rw [← hcθδ]
      have : y + a < θ * delta0 c θ := by rw [hY] at hyY; linarith
      nlinarith
    have hlt2 : (c * y + c * a) ^ (P - 1) < t := by
      rw [← hpow2]
      exact Real.rpow_lt_rpow hpos.le hlt (by rw [hP1]; positivity)
    have hcP : 0 < c * P := by positivity
    nlinarith
  refine ⟨hg0, hYpos, hgY, hanti, ?_⟩
  have hmem : (0 : ℝ) ∈ Set.Icc (g c θ a Y) (g c θ a 0) := ⟨by rw [hgY]; linarith, hg0.le⟩
  obtain ⟨y₀, hy₀, hgy₀⟩ := intermediate_value_Icc' hYpos.le hcont.continuousOn hmem
  have hy₀ne : y₀ ≠ 0 := by rintro rfl; linarith
  refine ⟨y₀, ⟨⟨lt_of_le_of_ne hy₀.1 (Ne.symm hy₀ne), hy₀.2⟩, hgy₀⟩, ?_⟩
  rintro z ⟨hz, hgz⟩
  exact hanti.injOn ⟨hz.1.le, hz.2⟩ hy₀ (hgz.trans hgy₀.symm)
