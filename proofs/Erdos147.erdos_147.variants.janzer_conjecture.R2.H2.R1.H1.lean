import OMAReductions.R_Erdos147_erdos_147_variants_janzer_conjecture_R2_H2_R1

/-!
Proof of `Erdos147.erdos_147.variants.janzer_conjecture.R2.H2.R1.H1`.

1. **Odd-regular handshaking parity**: summing degrees over `Fin q` via
   `SimpleGraph.sum_degrees_eq_twice_card_edges` gives `(2 * t + 1) * q = 2 * H.edgeFinset.card`,
   and since `2 * t + 1` is odd, `q` must be even.
2. **Unit-fraction exponent dominance**: choosing `m = max 1 ⌈ε⁻¹⌉₊` gives `1 / m ≤ ε`, so for
   every `n ≥ 1`, `Real.rpow_le_rpow_of_exponent_le` yields
   `n ^ (2 - 2 / (2 * t + 1) + 1 / m) ≤ n ^ (2 - 2 / (2 * t + 1) + ε)`, giving `=O[atTop]` with
   constant `1`.
-/

namespace OMA.P_Erdos147_erdos_147_variants_janzer_conjecture_R2_H2_R1_H1

open Filter Asymptotics
open scoped Classical

private lemma odd_regular_handshaking (t q : ℕ) (H : SimpleGraph (Fin q))
    (hreg : H.IsRegularOfDegree (2 * t + 1)) :
    Even q ∧ (2 * t + 1) * q = 2 * H.edgeFinset.card := by
  have hsum := H.sum_degrees_eq_twice_card_edges
  have hdeg : (∑ v : Fin q, H.degree v) = (2 * t + 1) * q := by
    calc (∑ v : Fin q, H.degree v)
        = ∑ _v : Fin q, (2 * t + 1) := Finset.sum_congr rfl (fun v _ => hreg v)
      _ = q * (2 * t + 1) := by simp
      _ = (2 * t + 1) * q := mul_comm _ _
  have heq : (2 * t + 1) * q = 2 * H.edgeFinset.card := hdeg.symm.trans hsum
  refine ⟨?_, heq⟩
  rw [even_iff_two_dvd]
  have hdvd : 2 ∣ (2 * t + 1) * q := ⟨H.edgeFinset.card, heq⟩
  have hcop : Nat.Coprime 2 (2 * t + 1) := by
    rw [Nat.coprime_comm]
    exact Nat.Coprime.symm (by simp [Nat.coprime_two_right])
  exact hcop.dvd_of_dvd_mul_left hdvd

private lemma unit_fraction_dominance (t : ℕ) (ε : ℝ) (_ht : 2 ≤ t) (hε : 0 < ε) :
    ∃ m : ℕ, 1 ≤ m ∧ (1 : ℝ) / (m : ℝ) ≤ ε ∧
      (fun n : ℕ => (n : ℝ) ^ (2 - 2 / ((2 * t + 1 : ℕ) : ℝ) + 1 / (m : ℝ))) =O[atTop]
        (fun n : ℕ => (n : ℝ) ^ (2 - 2 / ((2 * t + 1 : ℕ) : ℝ) + ε)) := by
  obtain ⟨m, hm⟩ := exists_nat_gt ε⁻¹
  have hm_pos : 0 < m := by
    have : (0 : ℝ) < m := lt_trans (inv_pos.mpr hε) hm
    exact_mod_cast this
  have hle : (1 : ℝ) / (m : ℝ) ≤ ε := by
    rw [one_div, inv_le_comm₀ (by exact_mod_cast hm_pos) hε]
    exact hm.le
  refine ⟨m, hm_pos, hle, ?_⟩
  refine IsBigO.of_bound 1 ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h1 : 0 ≤ (n : ℝ) ^ (2 - 2 / ((2 * t + 1 : ℕ) : ℝ) + 1 / (m : ℝ)) :=
    Real.rpow_nonneg (by linarith) _
  have h2 : 0 ≤ (n : ℝ) ^ (2 - 2 / ((2 * t + 1 : ℕ) : ℝ) + ε) :=
    Real.rpow_nonneg (by linarith) _
  rw [Real.norm_of_nonneg h1, Real.norm_of_nonneg h2, one_mul]
  exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)

end OMA.P_Erdos147_erdos_147_variants_janzer_conjecture_R2_H2_R1_H1

theorem OMA.solution : OMA.R_Erdos147_erdos_147_variants_janzer_conjecture_R2_H2_R1.H1 :=
  ⟨OMA.P_Erdos147_erdos_147_variants_janzer_conjecture_R2_H2_R1_H1.odd_regular_handshaking,
   OMA.P_Erdos147_erdos_147_variants_janzer_conjecture_R2_H2_R1_H1.unit_fraction_dominance⟩
