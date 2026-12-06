import OMAReductions.R_wpc_entropy_influence_conjecture_R1_H2_R1
import Mathlib

/-! A level `S` with `|S| = 0` or `|S| = n` is the only set of its size, so its ratio is
`f̂(S)² / f̂(S)²` (`1` or `0 / 0 = 0`) and its term vanishes. Hence the full spectral sum equals the
sum over `1 ≤ |S| < n` (empty when `n < 2`), and `logb 2 = log / log 2` turns the bound `K · I(f)`
into `(K / log 2) · I(f)`, with `I(f) ≥ 0`. -/

namespace EntR1H2R1H1

open OMA.S_wpc_entropy_influence_conjecture Finset

theorem term_zero {n : ℕ} (f : (Fin n → Bool) → Bool) (S : Finset (Fin n))
    (h : ¬ (1 ≤ S.card ∧ S.card < n)) :
    fourier f S ^ 2 * Real.log ((∑ T ∈ Finset.univ.filter
      (fun T : Finset (Fin n) => T.card = S.card), fourier f T ^ 2) / fourier f S ^ 2) = 0 := by
  have hle : S.card ≤ n := by simpa using S.card_le_univ
  have hS : Finset.univ.filter (fun T : Finset (Fin n) => T.card = S.card) = {S} := by
    ext T
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    rcases (show S.card = 0 ∨ S.card = n by omega) with h0 | hn
    · obtain rfl := Finset.card_eq_zero.mp h0
      simp
    · have hSu : S = univ := by
        rw [← Finset.card_eq_iff_eq_univ, Fintype.card_fin]
        exact hn
      subst hSu
      rw [Finset.card_univ (α := Fin n)]
      exact Finset.card_eq_iff_eq_univ (s := T)
  rw [hS, Finset.sum_singleton]
  by_cases hx : fourier f S ^ 2 = 0
  · simp [hx]
  · simp [div_self hx]

end EntR1H2R1H1

open EntR1H2R1H1 OMA.S_wpc_entropy_influence_conjecture Finset in
theorem OMA.solution : OMA.R_wpc_entropy_influence_conjecture_R1_H2_R1.H1 := by
  rintro ⟨K, hK⟩
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨K / Real.log 2, fun n f => ?_⟩
  have hI : 0 ≤ totalInfluence f := Finset.sum_nonneg (fun S _ => by positivity)
  have hfilt : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => 1 ≤ S.card ∧ S.card < n),
      fourier f S ^ 2 * Real.log ((∑ T ∈ Finset.univ.filter
        (fun T : Finset (Fin n) => T.card = S.card), fourier f T ^ 2) / fourier f S ^ 2) =
      ∑ S : Finset (Fin n), fourier f S ^ 2 * Real.log ((∑ T ∈ Finset.univ.filter
        (fun T : Finset (Fin n) => T.card = S.card), fourier f T ^ 2) / fourier f S ^ 2) := by
    apply Finset.sum_filter_of_ne
    intro S _ hne
    by_contra hc
    exact hne (term_zero f S hc)
  have e : ∑ S : Finset (Fin n), fourier f S ^ 2 * Real.logb 2 ((∑ T ∈ Finset.univ.filter
        (fun T : Finset (Fin n) => T.card = S.card), fourier f T ^ 2) / fourier f S ^ 2) =
      (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => 1 ≤ S.card ∧ S.card < n),
        fourier f S ^ 2 * Real.log ((∑ T ∈ Finset.univ.filter
          (fun T : Finset (Fin n) => T.card = S.card), fourier f T ^ 2) / fourier f S ^ 2)) /
        Real.log 2 := by
    rw [hfilt, Finset.sum_div]
    refine Finset.sum_congr rfl (fun S _ => ?_)
    rw [Real.logb, mul_div_assoc]
  rw [e, div_le_iff₀ hl2]
  by_cases hn : 2 ≤ n
  · have h1 := hK n hn f
    have h2 : (K : ℝ) * totalInfluence f = K / Real.log 2 * totalInfluence f * Real.log 2 := by
      field_simp
    linarith
  · have hempty : Finset.univ.filter (fun S : Finset (Fin n) => 1 ≤ S.card ∧ S.card < n) = ∅ := by
      ext S
      simp only [mem_filter, mem_univ, true_and, Finset.notMem_empty, iff_false, not_and, not_lt]
      intro h1
      omega
    rw [hempty, Finset.sum_empty]
    have : 0 ≤ K / Real.log 2 * totalInfluence f * Real.log 2 :=
      mul_nonneg (mul_nonneg (div_nonneg (Nat.cast_nonneg K) hl2.le) hI) hl2.le
    linarith
