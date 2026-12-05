import OMAStatements.S_mo_338328
import Mathlib

/-!
# Proof of MathOverflow 338328

We take `a = 5 / 4` and `f = g` to be the Dirichlet indicator function of `ℚ` on `ℝ`.
Since `a ∈ ℚ`, for every `x ∈ (0, 1 / 2)` the three arguments `a * x`, `a * x / (1 - x)`,
and `a * x / (1 + x)` are all rational if and only if `x` is rational, so `f` solves the
functional equation identically, while oscillating between `0` and `1` near `0⁺`.
-/

namespace OMA.P_mo_338328

open Filter Set OMA.S_mo_338328
open scoped Topology

section
open Classical

private noncomputable def dirichlet (x : ℝ) : ℝ :=
  if x ∈ Set.range ((↑) : ℚ → ℝ) then 1 else 0

end

private lemma dirichlet_rat (q : ℚ) : dirichlet (q : ℝ) = 1 := by
  unfold dirichlet
  exact if_pos ⟨q, rfl⟩

private lemma dirichlet_irr {x : ℝ} (hx : x ∉ Set.range ((↑) : ℚ → ℝ)) : dirichlet x = 0 := by
  unfold dirichlet
  exact if_neg hx

private lemma main_proof : ∃ (a : ℝ) (g f : ℝ → ℝ), 1 < a ∧ a < 3/2 ∧ Solves a g f ∧
    ¬ ∃ L : ℝ, Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 L) := by
  refine ⟨5 / 4, dirichlet, dirichlet, by norm_num, by norm_num, ?_, ?_⟩
  · refine ⟨fun _ _ => rfl, fun x hx => ?_⟩
    rcases hx with ⟨hx0, hx12⟩
    by_cases hrat : x ∈ Set.range ((↑) : ℚ → ℝ)
    · rcases hrat with ⟨q, rfl⟩
      have h1 : (5 / 4 : ℝ) * (q : ℝ) = (((5 / 4 : ℚ) * q : ℚ) : ℝ) := by
        push_cast
        ring
      have h2 : (5 / 4 : ℝ) * (q : ℝ) / (1 - (q : ℝ)) =
          (((5 / 4 : ℚ) * q / (1 - q) : ℚ) : ℝ) := by
        push_cast
        ring
      have h3 : (5 / 4 : ℝ) * (q : ℝ) / (1 + (q : ℝ)) =
          (((5 / 4 : ℚ) * q / (1 + q) : ℚ) : ℝ) := by
        push_cast
        ring
      rw [h3, h2, h1, dirichlet_rat, dirichlet_rat, dirichlet_rat, dirichlet_rat]
      ring
    · have h1 : (5 / 4 : ℝ) * x ∉ Set.range ((↑) : ℚ → ℝ) := by
        rintro ⟨q, hq⟩
        apply hrat
        refine ⟨(4 / 5 : ℚ) * q, ?_⟩
        push_cast
        linarith
      have h2 : (5 / 4 : ℝ) * x / (1 - x) ∉ Set.range ((↑) : ℚ → ℝ) := by
        rintro ⟨q, hq⟩
        have h1mx : 0 < 1 - x := by linarith
        have hpos : 0 < (5 / 4 : ℝ) * x / (1 - x) := div_pos (by linarith) h1mx
        have hqpos : (0 : ℝ) < q := by linarith
        have hadd_pos : (0 : ℝ) < ((5 / 4 + q : ℚ) : ℝ) := by
          push_cast
          linarith
        have hmul : (q : ℝ) * (1 - x) = (5 / 4 : ℝ) * x :=
          (eq_div_iff h1mx.ne').1 hq
        apply hrat
        refine ⟨q / (5 / 4 + q), ?_⟩
        push_cast at hadd_pos ⊢
        rw [div_eq_iff hadd_pos.ne']
        linarith
      have h3 : (5 / 4 : ℝ) * x / (1 + x) ∉ Set.range ((↑) : ℚ → ℝ) := by
        rintro ⟨q, hq⟩
        have h1px : 0 < 1 + x := by linarith
        have hlt : (5 / 4 : ℝ) * x / (1 + x) < 5 / 4 := by
          rw [div_lt_iff₀ h1px]
          linarith
        have hsub_pos : (0 : ℝ) < ((5 / 4 - q : ℚ) : ℝ) := by
          push_cast
          linarith
        have hmul : (q : ℝ) * (1 + x) = (5 / 4 : ℝ) * x :=
          (eq_div_iff h1px.ne').1 hq
        apply hrat
        refine ⟨q / (5 / 4 - q), ?_⟩
        push_cast at hsub_pos ⊢
        rw [div_eq_iff hsub_pos.ne']
        linarith
      rw [dirichlet_irr hrat, dirichlet_irr h1, dirichlet_irr h2, dirichlet_irr h3]
      ring
  · rintro ⟨L, hL⟩
    have h_ev : ∀ᶠ x in 𝓝[>] (0 : ℝ), dist (dirichlet x) L < 1 / 2 :=
      hL (Metric.ball_mem_nhds L (by norm_num))
    rcases mem_nhdsWithin.1 h_ev with ⟨U, hU_open, h0U, hU_sub⟩
    rcases Metric.mem_nhds_iff.1 (hU_open.mem_nhds h0U) with ⟨δ, hδ, hball⟩
    have hpt : ∀ x : ℝ, 0 < x → x < δ → |dirichlet x - L| < 1 / 2 := by
      intro x hx0 hxδ
      have hmemU : x ∈ U := hball (by simpa [Real.dist_eq, abs_of_pos hx0] using hxδ)
      have hdist : dist (dirichlet x) L < 1 / 2 := hU_sub ⟨hmemU, hx0⟩
      rwa [Real.dist_eq] at hdist
    rcases exists_rat_btwn hδ with ⟨q, hq0, hqδ⟩
    rcases exists_irrational_btwn hδ with ⟨y, hy_irr, hy0, hyδ⟩
    have h1 := hpt (q : ℝ) hq0 hqδ
    have h2 := hpt y hy0 hyδ
    rw [dirichlet_rat] at h1
    rw [dirichlet_irr hy_irr] at h2
    rw [abs_lt] at h1 h2
    linarith

end OMA.P_mo_338328

/-- Affirmative proof of `OMA.S_mo_338328.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_338328.main := OMA.P_mo_338328.main_proof
