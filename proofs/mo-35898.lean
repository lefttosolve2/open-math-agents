import OMAStatements.S_mo_35898
import Mathlib

open MeasureTheory
open scoped ENNReal

lemma mo35898_det (k : ℕ) (hk : 0 < k) (c : ℕ → Fin k → ℂ) (y : ℕ → ℂ) (e : ℕ → ℝ)
    (he0 : ∀ n, 0 ≤ e n) (hce : ∀ n, ∑ j, ‖c n j‖ ≤ 1 + e n)
    (hrec : ∀ n, y (n + k) + ∑ j, c n j * y (n + j) = 0) (S : ℝ)
    (hS : ∀ n, ∑ i ∈ Finset.range n, e i ≤ S) : ∃ B : ℝ, ∀ n, ‖y n‖ ≤ B := by
  have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  let M : ℕ → ℝ := fun n => Finset.univ.sup' hne (fun j : Fin k => ‖y (n + j)‖)
  have hMle : ∀ n (j : Fin k), ‖y (n + j)‖ ≤ M n := fun n j =>
    Finset.le_sup' (fun j : Fin k => ‖y (n + j)‖) (Finset.mem_univ j)
  have hM0 : ∀ n, 0 ≤ M n := fun n => (norm_nonneg _).trans (hMle n ⟨0, hk⟩)
  have hstep : ∀ n, M (n + 1) ≤ (1 + e n) * M n := by
    intro n
    apply Finset.sup'_le
    intro j _
    by_cases hj : j.val + 1 < k
    · have hh := hMle n ⟨j.val + 1, hj⟩
      rw [show n + 1 + (j : ℕ) = n + (j.val + 1) by omega]
      exact hh.trans (le_mul_of_one_le_left (hM0 n) (by linarith [he0 n]))
    · rw [show n + 1 + (j : ℕ) = n + k by omega,
          show y (n + k) = -∑ i, c n i * y (n + i) by linear_combination hrec n, norm_neg]
      refine (norm_sum_le _ _).trans ?_
      simp only [norm_mul]
      refine (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hMle n i) (norm_nonneg _)).trans ?_
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (hce n) (hM0 n)
  have hind : ∀ n, M n ≤ M 0 * Real.exp (∑ i ∈ Finset.range n, e i) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, Real.exp_add]
      refine (hstep n).trans ((mul_le_mul ?_ ih (hM0 n) (Real.exp_pos (e n)).le).trans (le_of_eq ?_))
      · linarith [Real.add_one_le_exp (e n)]
      · ring
  refine ⟨M 0 * Real.exp S, fun n => ?_⟩
  have hn : ‖y n‖ ≤ M n := by simpa using hMle n ⟨0, hk⟩
  exact hn.trans ((hind n).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (hS n)) (hM0 0)))

theorem OMA.solution : type_of% @OMA.S_mo_35898.main := by
  intro Ω _ μ _ k hk c y hmeas hrec hsum
  have hmf : ∀ n, Measurable (fun ω =>
      ENNReal.ofReal (OMA.S_mo_35898.coefficientExcess (c ω n))) := by
    intro n
    exact ENNReal.measurable_ofReal.comp
      (measurable_const.max ((Finset.measurable_sum _ fun j _ => (hmeas n j).norm).sub_const 1))
  have hint : ∫⁻ ω, ∑' n, ENNReal.ofReal (OMA.S_mo_35898.coefficientExcess (c ω n)) ∂μ < ∞ := by
    rw [lintegral_tsum (fun n => (hmf n).aemeasurable)]
    exact hsum
  have hfin := ae_lt_top (Measurable.tsum hmf) hint.ne
  filter_upwards [hrec, hfin] with ω h1 h2
  set e : ℕ → ℝ := fun n => OMA.S_mo_35898.coefficientExcess (c ω n)
  have he0 : ∀ n, 0 ≤ e n := fun n => le_max_left _ _
  refine mo35898_det k hk (c ω) (y ω) e he0 ?_ h1
    (∑' n, ENNReal.ofReal (e n)).toReal ?_
  · intro n
    have := le_max_right 0 ((∑ j, ‖c ω n j‖) - 1)
    simp only [e, OMA.S_mo_35898.coefficientExcess]
    linarith
  · intro n
    have h3 : ∑ i ∈ Finset.range n, e i = (∑ i ∈ Finset.range n, ENNReal.ofReal (e i)).toReal := by
      rw [ENNReal.toReal_sum (fun i _ => ENNReal.ofReal_ne_top)]
      exact Finset.sum_congr rfl (fun i _ => (ENNReal.toReal_ofReal (he0 i)).symm)
    rw [h3]
    exact ENNReal.toReal_mono h2.ne (ENNReal.sum_le_tsum _)
