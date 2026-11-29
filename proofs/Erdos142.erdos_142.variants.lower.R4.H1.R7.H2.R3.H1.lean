import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R7_H2_R3
import Mathlib

-- Step Erdos142.erdos_142.variants.lower.R4.H1.R7.H2.R3.H1: hypothesis H1 of reduction Erdos142.erdos_142.variants.lower.R4.H1.R7.H2.R3
-- Credit: @perturbedmuffin
-- Dyadic interpolation: monotonicity of r k in N, the sandwich N < 2^j <= 2N with j = Nat.log 2 N + 1,
-- log N <= j, and the factor 2 absorbed by (log N)^(eps/2) for large N.

namespace DyadicInterp

open Filter

/-- The empty set contains no nontrivial progression. -/
theorem empty_free (k : ℕ) : ((∅ : Finset ℕ) : Set ℕ).IsAPOfLengthFree k := by
  intro t ht hap
  have ht' : t = ∅ := by simpa using ht
  subst ht'
  by_contra hk
  exact Set.not_isAPOfLength_empty (zero_lt_one.trans (not_le.mp hk)) hap

/-- Every admissible cardinality for the interval from 1 to N is at most N. -/
theorem bdd (k N : ℕ) : BddAbove {n | ∃ S : Finset ℕ, ∃ _ : S ⊆ Finset.Icc 1 N,
    ∃ _ : (S : Set ℕ).IsAPOfLengthFree k, S.card = n} := by
  refine ⟨N, ?_⟩
  rintro n ⟨S, hS, -, rfl⟩
  simpa using Finset.card_le_card hS

theorem card_le_r {k N : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 N)
    (hf : (S : Set ℕ).IsAPOfLengthFree k) : S.card ≤ Erdos142.r k N := by
  unfold Erdos142.r Set.IsAPOfLengthFree.maxCard
  exact le_csSup (bdd k N) ⟨S, hS, hf, rfl⟩

theorem r_le_of_forall {k N B : ℕ}
    (h : ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 N → (S : Set ℕ).IsAPOfLengthFree k → S.card ≤ B) :
    Erdos142.r k N ≤ B := by
  unfold Erdos142.r Set.IsAPOfLengthFree.maxCard
  refine csSup_le ⟨0, ∅, Finset.empty_subset _, empty_free k, rfl⟩ ?_
  rintro n ⟨S, hS, hf, rfl⟩
  exact h S hS hf

theorem r_mono (k : ℕ) {N M : ℕ} (h : N ≤ M) : Erdos142.r k N ≤ Erdos142.r k M :=
  r_le_of_forall fun _ hS hf => card_le_r (hS.trans (Finset.Icc_subset_Icc_right h)) hf

/-- Dyadic interpolation: a bound on the dyadic grid with a constant gives the bound on all intervals,
the constant being absorbed by half of the extra power of the logarithm. -/
theorem interp (k : ℕ) (ε C : ℝ) (hε : 0 < ε) (hC : 0 < C)
    (hev : ∀ᶠ j : ℕ in atTop,
      (Erdos142.r k (2 ^ j) : ℝ) ≤ C * (2 : ℝ) ^ j / (j : ℝ) ^ (1 + ε)) :
    ∀ᶠ N : ℕ in atTop,
      (Erdos142.r k N : ℝ) ≤ (N : ℝ) / Real.log (N : ℝ) ^ (1 + ε / 2) := by
  obtain ⟨j0, hj0⟩ := eventually_atTop.mp hev
  have hlarge : ∀ᶠ N : ℕ in atTop, 2 * C ≤ Real.log (N : ℝ) ^ (ε / 2) :=
    ((tendsto_rpow_atTop (half_pos hε)).comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).eventually_ge_atTop (2 * C)
  filter_upwards [eventually_ge_atTop (2 ^ j0), eventually_ge_atTop 3, hlarge] with N hN1 hN3 hNl
  have hNpos : 0 < N := by omega
  obtain ⟨j, hjge, hlt, hle⟩ : ∃ j : ℕ, j0 ≤ j ∧ N < 2 ^ j ∧ 2 ^ j ≤ 2 * N := by
    refine ⟨Nat.log 2 N + 1, ?_, Nat.lt_pow_succ_log_self (by norm_num) N, ?_⟩
    · have h := Nat.le_log_of_pow_le (by norm_num : 1 < 2) hN1
      omega
    · have h := Nat.pow_log_le_self 2 hNpos.ne'
      rw [pow_succ]
      linarith
  have h1 := hj0 j hjge
  have hmono : (Erdos142.r k N : ℝ) ≤ (Erdos142.r k (2 ^ j) : ℝ) := by
    exact_mod_cast r_mono k hlt.le
  have hNr : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN3
  have hxpos : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
  have hjnn : (0 : ℝ) ≤ (j : ℝ) := by positivity
  have hxj : Real.log (N : ℝ) ≤ (j : ℝ) := by
    have h2 : (N : ℝ) < (2 : ℝ) ^ j := by exact_mod_cast hlt
    have h3 := Real.log_lt_log (by linarith) h2
    rw [Real.log_pow] at h3
    have hlog2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    nlinarith [mul_le_mul_of_nonneg_left hlog2 hjnn]
  have hjpos : (0 : ℝ) < (j : ℝ) := lt_of_lt_of_le hxpos hxj
  have hpow : Real.log (N : ℝ) ^ (1 + ε) ≤ (j : ℝ) ^ (1 + ε) :=
    Real.rpow_le_rpow hxpos.le hxj (by linarith)
  have hsplit : Real.log (N : ℝ) ^ (1 + ε)
      = Real.log (N : ℝ) ^ (1 + ε / 2) * Real.log (N : ℝ) ^ (ε / 2) := by
    rw [← Real.rpow_add hxpos]
    congr 1
    ring
  have hA : 0 < Real.log (N : ℝ) ^ (1 + ε / 2) := Real.rpow_pos_of_pos hxpos _
  have hX : 0 < Real.log (N : ℝ) ^ (1 + ε) := Real.rpow_pos_of_pos hxpos _
  have hJ : 0 < (j : ℝ) ^ (1 + ε) := Real.rpow_pos_of_pos hjpos _
  have h2j : (2 : ℝ) ^ j ≤ 2 * (N : ℝ) := by exact_mod_cast hle
  have hr0 : (0 : ℝ) ≤ (Erdos142.r k N : ℝ) := by positivity
  have h1' : (Erdos142.r k (2 ^ j) : ℝ) * (j : ℝ) ^ (1 + ε) ≤ C * (2 : ℝ) ^ j :=
    (le_div_iff₀ hJ).mp h1
  have e1 : (Erdos142.r k N : ℝ) * Real.log (N : ℝ) ^ (1 + ε) ≤ C * (2 * (N : ℝ)) := by
    calc (Erdos142.r k N : ℝ) * Real.log (N : ℝ) ^ (1 + ε)
        ≤ (Erdos142.r k (2 ^ j) : ℝ) * (j : ℝ) ^ (1 + ε) :=
          mul_le_mul hmono hpow hX.le (by positivity)
      _ ≤ C * (2 : ℝ) ^ j := h1'
      _ ≤ C * (2 * (N : ℝ)) := mul_le_mul_of_nonneg_left h2j hC.le
  rw [hsplit] at e1
  rw [le_div_iff₀ hA]
  by_contra hcon
  have hcon' := mul_lt_mul_of_pos_left (not_le.mp hcon) hC
  nlinarith [mul_nonneg (mul_nonneg hr0 hA.le) (sub_nonneg.mpr hNl)]

end DyadicInterp

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R7_H2_R3.H1 := by
  intro k ε hε hev
  refine DyadicInterp.interp k ε 1 hε one_pos ?_
  filter_upwards [hev] with j hj
  rw [one_mul]
  exact hj
