import OMAReductions.R_wpc_entropy_influence_conjecture_R1_H2_R1

/-!
# Extreme levels and the change of logarithm base

We show that the natural-log bound over the non-extremal Fourier levels, with an integer
constant `K`, implies the base-2 bound over all levels with a real constant.
The levels `|S| = 0` and `|S| = n` contain a single set, so their term is
`a · log (a / a) = 0` (also when `a = 0`); for `n ≤ 1` every level is extreme, so the whole
sum vanishes and the bound follows from `I(f) ≥ 0`. Finally `logb 2 = log / log 2`, so the
constant `C = K / log 2` works.
-/

namespace WpcEIR1H2R1H1

open OMA.S_wpc_entropy_influence_conjecture

lemma term_zero {n : ℕ} (f : (Fin n → Bool) → Bool) (S : Finset (Fin n))
    (h : S.card = 0 ∨ S.card = n) :
    fourier f S ^ 2 *
      Real.log ((∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => T.card = S.card),
        fourier f T ^ 2) / fourier f S ^ 2) = 0 := by
  have hfil : Finset.univ.filter (fun T : Finset (Fin n) => T.card = S.card) = {S} := by
    ext T
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    rcases h with h | h
    · rw [h, Finset.card_eq_zero]
      rw [Finset.card_eq_zero] at h
      rw [h]
    · rw [h]
      have hS : S = Finset.univ := by
        rw [← Finset.card_eq_iff_eq_univ, Fintype.card_fin]; exact h
      rw [hS, ← Finset.card_eq_iff_eq_univ, Fintype.card_fin]
  rw [hfil, Finset.sum_singleton]
  by_cases ha : fourier f S ^ 2 = 0
  · rw [ha, zero_mul]
  · rw [div_self ha, Real.log_one, mul_zero]

lemma sum_eq {n : ℕ} (f : (Fin n → Bool) → Bool) :
    ∑ S : Finset (Fin n), fourier f S ^ 2 *
      Real.log ((∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => T.card = S.card),
        fourier f T ^ 2) / fourier f S ^ 2)
    = ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => 1 ≤ S.card ∧ S.card < n),
      fourier f S ^ 2 *
        Real.log ((∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => T.card = S.card),
          fourier f T ^ 2) / fourier f S ^ 2) := by
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun S _ => ?_
  split_ifs with h
  · rfl
  · have hle : S.card ≤ n := by
      have := S.card_le_univ
      rwa [Fintype.card_fin] at this
    exact term_zero f S (by omega)

lemma ti_nonneg {n : ℕ} (f : (Fin n → Bool) → Bool) : 0 ≤ totalInfluence f := by
  unfold totalInfluence
  positivity

end WpcEIR1H2R1H1

open OMA.S_wpc_entropy_influence_conjecture in
theorem OMA.solution : OMA.R_wpc_entropy_influence_conjecture_R1_H2_R1.H1 := by
  rintro ⟨K, hK⟩
  refine ⟨(K : ℝ) / Real.log 2, fun n f => ?_⟩
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hrw : ∑ S : Finset (Fin n), fourier f S ^ 2 *
      Real.logb 2 ((∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => T.card = S.card),
        fourier f T ^ 2) / fourier f S ^ 2)
      = (∑ S : Finset (Fin n), fourier f S ^ 2 *
      Real.log ((∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => T.card = S.card),
        fourier f T ^ 2) / fourier f S ^ 2)) / Real.log 2 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Real.logb, mul_div_assoc']
  rw [hrw, WpcEIR1H2R1H1.sum_eq, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hlog]
  by_cases hn : 2 ≤ n
  · exact hK n hn f
  · rw [Finset.sum_eq_zero]
    · have := WpcEIR1H2R1H1.ti_nonneg f
      positivity
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
      omega
