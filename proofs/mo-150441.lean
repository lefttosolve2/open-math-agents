import OMAStatements.S_mo_150441
import Mathlib
open MeasureTheory OMA.S_mo_150441

theorem OMA.solution : type_of% @OMA.S_mo_150441.main := by
  intro X G _ _ _ _ _ μ h _ p
  let _ := lpTopology μ p
  let _ := borel (Lp ℝ p μ)
  have : BorelSpace (Lp ℝ p μ) := ⟨rfl⟩
  have : T1Space (Lp ℝ p μ) := by
    refine ⟨fun a => isOpen_compl_iff.1 (.basic _ fun f hf => ?_)⟩
    have hfa : f - a ≠ 0 := sub_ne_zero.2 hf
    by_cases hp : p = 0
    · obtain ⟨ε, hε, hm⟩ : ∃ ε : ℝ, 0 < ε ∧ 0 < μ {x | ε ≤ ‖(f - a) x‖} := by
        by_contra! H
        refine hfa (Lp.ext ?_)
        have : ∀ᵐ x ∂μ, ∀ n : ℕ, ‖(f - a) x‖ < 1 / (n + 1) := ae_all_iff.2 fun n => by
          simpa [ae_iff] using H _ (by positivity)
        filter_upwards [this, Lp.coeFn_zero ℝ p μ] with x hx h0
        rw [h0]
        by_contra hn
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (norm_pos_iff.2 hn)
        exact (hx n).asymm hn
      exact ⟨ε, hε, _, hm, fun u hu (e : u = a) => by subst e; simp [basicNh, hp] at hu⟩
    · exact ⟨‖f - a‖, lt_of_le_of_ne ENNReal.toReal_nonneg fun e => hfa ((Lp.norm_eq_zero_iff (pos_iff_ne_zero.2 hp)).1 e.symm), 1, one_pos, fun u hu (e : u = a) => by subst e; simp [basicNh, hp] at hu⟩
  refine ⟨Measure.dirac 0, inferInstance, fun g => by rw [Measure.map_dirac]; rfl, fun A hA _ => ?_⟩
  by_cases h₀ : (0 : Lp ℝ p μ) ∈ A <;> simp [Measure.dirac_apply', hA, hA.compl, h₀]
