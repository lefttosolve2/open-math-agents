import OMAReductions.R_CollatzConjecture_collatz_conjecture_R4_H3_R1_H2_R1
import Mathlib

/-!
Dyadic shell upper and lower harmonic estimates on `[1, 2 ^ K)`.
-/

open scoped Classical

private lemma ico_pow2_disjoint (K : ℕ) :
    Disjoint (Finset.Ico (1 : ℕ) (2 ^ K)) (Finset.Ico (2 ^ K) (2 ^ (K + 1))) := by
  rw [Finset.disjoint_left]
  intro n h1 h2
  have := (Finset.mem_Ico.mp h1).2
  have := (Finset.mem_Ico.mp h2).1
  omega

private lemma ico_pow2_union (K : ℕ) :
    Finset.Ico (1 : ℕ) (2 ^ K) ∪ Finset.Ico (2 ^ K) (2 ^ (K + 1)) =
      Finset.Ico (1 : ℕ) (2 ^ (K + 1)) := by
  ext n
  simp only [Finset.mem_union, Finset.mem_Ico]
  have h1 : 1 ≤ 2 ^ K := Nat.one_le_two_pow
  have h2 : 2 ^ K ≤ 2 ^ (K + 1) := by rw [pow_succ]; omega
  omega

private lemma shell_upper (K : ℕ) :
    ∑ n ∈ Finset.Ico (2 ^ K : ℕ) (2 ^ (K + 1)), (1 : ℚ) / (n : ℚ) ≤ 1 := by
  have hpos : (0 : ℚ) < ((2 ^ K : ℕ) : ℚ) := by positivity
  calc
    ∑ n ∈ Finset.Ico (2 ^ K : ℕ) (2 ^ (K + 1)), (1 : ℚ) / (n : ℚ)
        ≤ ∑ _n ∈ Finset.Ico (2 ^ K : ℕ) (2 ^ (K + 1)), (1 : ℚ) / ((2 ^ K : ℕ) : ℚ) := by
          apply Finset.sum_le_sum
          intro n hn
          exact div_le_div_of_nonneg_left zero_le_one hpos
            (Nat.cast_le.mpr (Finset.mem_Ico.mp hn).1)
    _ = ((2 ^ (K + 1) - 2 ^ K : ℕ) : ℚ) / ((2 ^ K : ℕ) : ℚ) := by
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one_div]
    _ = 1 := by
          have hsub : 2 ^ (K + 1) - 2 ^ K = 2 ^ K := by rw [pow_succ]; omega
          rw [hsub, div_self hpos.ne']

private lemma shell_lower (S : ℕ → Prop) (K : ℕ) :
    (((Finset.Ico (2 ^ K) (2 ^ (K + 1))).filter (fun m => Odd m ∧ S m)).card : ℚ) /
        (2 ^ K : ℚ) ≤
      (2 : ℚ) * ∑ n ∈ (Finset.Ico (2 ^ K) (2 ^ (K + 1))).filter S, (1 : ℚ) / (n : ℚ) := by
  have hpow_pos : (0 : ℚ) < (2 ^ K : ℚ) := by positivity
  have hsub :
      (Finset.Ico (2 ^ K) (2 ^ (K + 1))).filter (fun m => Odd m ∧ S m) ⊆
        (Finset.Ico (2 ^ K) (2 ^ (K + 1))).filter S := by
    intro m hm
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hm).1, (Finset.mem_filter.mp hm).2.2⟩
  calc
    (((Finset.Ico (2 ^ K) (2 ^ (K + 1))).filter (fun m => Odd m ∧ S m)).card : ℚ) /
        (2 ^ K : ℚ)
        = ∑ _m ∈ (Finset.Ico (2 ^ K) (2 ^ (K + 1))).filter (fun m => Odd m ∧ S m),
            (1 : ℚ) / (2 ^ K : ℚ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
    _ ≤ ∑ m ∈ (Finset.Ico (2 ^ K) (2 ^ (K + 1))).filter (fun m => Odd m ∧ S m),
            (2 : ℚ) * ((1 : ℚ) / (m : ℚ)) := by
          apply Finset.sum_le_sum
          intro m hm
          have hmIco := Finset.mem_Ico.mp (Finset.mem_filter.mp hm).1
          have hm_pos : (0 : ℚ) < (m : ℚ) := by
            have : 1 ≤ 2 ^ K := Nat.one_le_two_pow
            exact_mod_cast (show 0 < m by omega)
          have hm_lt : (m : ℚ) ≤ 2 * (2 ^ K : ℚ) := by
            have hlt : m ≤ 2 * 2 ^ K := by
              have := hmIco.2
              rw [pow_succ] at this
              omega
            exact_mod_cast hlt
          rw [mul_one_div, div_le_div_iff₀ hpow_pos hm_pos]
          linarith
    _ = (2 : ℚ) * ∑ m ∈ (Finset.Ico (2 ^ K) (2 ^ (K + 1))).filter (fun m => Odd m ∧ S m),
            (1 : ℚ) / (m : ℚ) := by
          rw [Finset.mul_sum]
    _ ≤ (2 : ℚ) * ∑ n ∈ (Finset.Ico (2 ^ K) (2 ^ (K + 1))).filter S, (1 : ℚ) / (n : ℚ) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)

theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R4_H3_R1_H2_R1.H1 := by
  intro S K
  induction K with
  | zero =>
    simp
  | succ K ih =>
    constructor
    · rw [← ico_pow2_union K, Finset.sum_union (ico_pow2_disjoint K)]
      have h1 := ih.1
      have h2 := shell_upper K
      push_cast
      linarith
    · rw [Finset.sum_range_succ]
      rw [← ico_pow2_union K, Finset.filter_union,
        Finset.sum_union (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
          (ico_pow2_disjoint K)),
        mul_add]
      have h1 := ih.2
      have h2 := shell_lower S K
      linarith
