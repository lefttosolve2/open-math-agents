import OMAStatements.S_mo_273470
import Mathlib

/-!
Proof for mo-273470. The vector-valued Schwarz lemma (`Complex.norm_dslope_le_div_of_mapsTo_ball`)
gives `‖χ t‖ ≤ ‖t‖` for every holomorphic disc `χ` in the ball with `χ 0 = 0`; with the disc
`z ↦ z • (p / ‖p‖)` this pins the extremal time to `s = ‖p‖`. A geodesic `φ` factors as
`φ z = z • dslope φ 0 z` (`sub_smul_dslope`), and Schwarz bounds `‖dslope φ 0 z‖ ≤ 1`; conversely
every such `z • ψ z` is a geodesic. If `u = p / ‖p‖` is not complex extreme, with `v ≠ 0` and
`‖u + ζ v‖ ≤ 1` for `‖ζ‖ ≤ 1`, the choices `ψ = u` and `ψ z = u + ((z - ‖p‖) / 2) • v` give two
different geodesics.
-/

open Metric Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private lemma schw {χ : ℂ → E} (h : OMA.S_mo_273470.IsHolDisc χ) (h0 : χ 0 = 0) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) : ‖χ z‖ ≤ ‖z‖ := by
  have hm : MapsTo χ (ball (0 : ℂ) 1) (closedBall (χ 0) 1) := by
    intro w hw
    rw [h0, mem_closedBall, dist_zero_right]
    exact (h.2 w hw).le
  have hb := Complex.norm_dslope_le_div_of_mapsTo_ball h.1 hm hz
  have e := sub_smul_dslope χ 0 z
  rw [h0, sub_zero, sub_zero] at e
  rw [← e, norm_smul]
  have : ‖z‖ * ‖dslope χ 0 z‖ ≤ ‖z‖ * 1 := by
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    simpa using hb
  linarith

private lemma back (p : E) (hp0 : p ≠ 0) (hp1 : ‖p‖ < 1) (φ ψ : ℂ → E)
    (hψd : DifferentiableOn ℂ ψ (ball (0 : ℂ) 1)) (hψb : ∀ z ∈ ball (0 : ℂ) 1, ‖ψ z‖ ≤ 1)
    (hψp : ψ (‖p‖ : ℂ) = (‖p‖ : ℂ)⁻¹ • p) (hφ : ∀ z ∈ ball (0 : ℂ) 1, φ z = z • ψ z) :
    OMA.S_mo_273470.IsComplexGeodesic p φ ‖p‖ := by
  have hpn : (‖p‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hp0
  have hmem : (‖p‖ : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_norm]; exact hp1
  have h0mem : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  refine ⟨⟨?_, ?_⟩, norm_nonneg _, hp1, ?_, ?_, ?_⟩
  · exact (differentiableOn_id.smul hψd).congr (fun z hz => hφ z hz)
  · intro z hz
    rw [hφ z hz, norm_smul]
    have h1 := hψb z hz
    have h2 : ‖z‖ < 1 := by simpa using hz
    nlinarith [norm_nonneg z, norm_nonneg (ψ z)]
  · rw [hφ 0 h0mem, zero_smul]
  · rw [hφ _ hmem, hψp, smul_smul, mul_inv_cancel₀ hpn, one_smul]
  · intro χ t hχ ht h0 hχt
    have := schw hχ h0 (show t ∈ ball (0 : ℂ) 1 by simpa using ht)
    rw [hχt] at this
    exact this

theorem OMA.solution : type_of% @OMA.S_mo_273470.main := by
  intro E _ _ _ p hp0 hp1
  have hpn : (‖p‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hp0
  have hpos : 0 < ‖p‖ := norm_pos_iff.2 hp0
  have hmem : (‖p‖ : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_norm]; exact hp1
  have hu : ‖(‖p‖ : ℂ)⁻¹ • p‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_norm,
      inv_mul_cancel₀ hpos.ne']
  refine ⟨fun φ s => ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨⟨hd, hb⟩, hs0, hs1, h0, hsp, hmin⟩
    have hsmem : (s : ℂ) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs0]
      exact hs1
    have hle1 : ‖p‖ ≤ s := by
      have := schw ⟨hd, hb⟩ h0 hsmem
      rw [hsp, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs0] at this
      exact this
    have hle2 : s ≤ ‖p‖ := by
      have := hmin (fun z => z • ((‖p‖ : ℂ)⁻¹ • p)) (‖p‖ : ℂ) ⟨?_, ?_⟩ ?_ ?_ ?_
      · simpa using this
      · fun_prop
      · intro z hz
        rw [norm_smul, hu, mul_one]
        simpa using hz
      · simpa using hp1
      · simp
      · rw [smul_smul, mul_inv_cancel₀ hpn, one_smul]
    have hs : s = ‖p‖ := le_antisymm hle2 hle1
    subst hs
    refine ⟨rfl, dslope φ 0, ?_, ?_, ?_, ?_⟩
    · exact (Complex.differentiableOn_dslope (ball_mem_nhds 0 one_pos)).2 hd
    · intro z hz
      have hm : MapsTo φ (ball (0 : ℂ) 1) (closedBall (φ 0) 1) := by
        intro w hw
        rw [h0, mem_closedBall, dist_zero_right]
        exact (hb w hw).le
      simpa using Complex.norm_dslope_le_div_of_mapsTo_ball hd hm hz
    · rw [dslope_of_ne _ hpn, slope_def_module, hsp, h0, sub_zero, sub_zero]
    · intro z _
      have e := sub_smul_dslope φ 0 z
      rw [h0, sub_zero, sub_zero] at e
      exact e.symm
  · rintro ⟨rfl, ψ, hψd, hψb, hψp, hφ⟩
    exact back p hp0 hp1 φ ψ hψd hψb hψp hφ
  · intro hne
    set u := (‖p‖ : ℂ)⁻¹ • p with hudef
    have hv : ∃ v : E, (∀ ζ : ℂ, ‖ζ‖ ≤ 1 → ‖u + ζ • v‖ ≤ 1) ∧ v ≠ 0 := by
      unfold OMA.S_mo_273470.IsComplexExtreme at hne
      push Not at hne
      exact hne hu.le
    obtain ⟨v, hv, hv0⟩ := hv
    refine ⟨fun z => z • u, fun z => z • (u + ((z - (‖p‖ : ℂ)) / 2) • v), ?_, ?_, ?_⟩
    · exact back p hp0 hp1 _ (fun _ => u) (differentiableOn_const _)
        (fun z _ => by rw [hu]) rfl (fun z _ => rfl)
    · refine back p hp0 hp1 _ (fun z => u + ((z - (‖p‖ : ℂ)) / 2) • v) (by fun_prop) ?_ ?_
        (fun z _ => rfl)
      · intro z hz
        apply hv
        have h1 : ‖z‖ < 1 := by simpa using hz
        rw [norm_div, Complex.norm_ofNat]
        have : ‖z - (‖p‖ : ℂ)‖ ≤ ‖z‖ + ‖p‖ := by
          have := norm_sub_le z (‖p‖ : ℂ)
          rw [Complex.norm_real, Real.norm_eq_abs, abs_norm] at this
          exact this
        linarith
      · simp [hudef]
    · refine ⟨-1 / 2, by norm_num, ?_⟩
      intro h
      have h2 : (-1 / 2 : ℂ) • (((-1 / 2 - (‖p‖ : ℂ)) / 2) • v) = 0 := by
        have := congrArg (fun w => w - (-1 / 2 : ℂ) • u) h
        simp only [sub_self, smul_add, add_sub_cancel_left] at this
        exact this.symm
      rw [smul_smul] at h2
      rcases smul_eq_zero.1 h2 with h3 | h3
      · have hre := congrArg Complex.re h3
        simp at hre
        nlinarith [norm_nonneg p]
      · exact hv0 h3
