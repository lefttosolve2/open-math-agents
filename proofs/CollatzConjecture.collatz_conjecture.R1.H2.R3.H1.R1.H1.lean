-- Credit: @Bytes007
import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H2_R3_H1_R1
import Mathlib

/-!
Proof of step H1 of reduction CollatzConjecture.collatz_conjecture.R1.H2.R3.H1.R1:
for `2 ≤ K ≤ 10000` and `3^K < 2^N`, `2^N ≤ 2^100 K^20 (2^N - 3^K)`.
The kernel walks `K = 0, …, 10000` keeping `N` minimal (`3^K < 2^N ≤ 2·3^K`) and checks the
gap there; a larger `N` only enlarges the gap (`mono`).
-/

namespace OMA.P_Collatz_R1_H2_R3_H1_R1_H1

/-- Walk `K = 0, 1, 2, …` keeping `N` the least exponent with `3^K < 2^N`, and test the gap. -/
def go : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | f + 1, K, N =>
    (decide (K < 2) || decide (2 ^ N ≤ 2 ^ 100 * K ^ 20 * (2 ^ N - 3 ^ K))) &&
      go f (K + 1) (if 3 ^ (K + 1) < 2 ^ (N + 1) then N + 1 else N + 2)

lemma inv_step {K N : ℕ} (h1 : 3 ^ K < 2 ^ N) (h2 : 2 ^ N ≤ 2 * 3 ^ K) :
    3 ^ (K + 1) < 2 ^ (if 3 ^ (K + 1) < 2 ^ (N + 1) then N + 1 else N + 2) ∧
      2 ^ (if 3 ^ (K + 1) < 2 ^ (N + 1) then N + 1 else N + 2) ≤ 2 * 3 ^ (K + 1) := by
  split_ifs with h
  · refine ⟨h, ?_⟩
    rw [pow_succ, pow_succ]; omega
  · rw [pow_succ, pow_succ] at h ⊢
    rw [pow_succ]
    omega

lemma go_sound : ∀ f K N, 3 ^ K < 2 ^ N → 2 ^ N ≤ 2 * 3 ^ K → go f K N = true →
    ∀ K', K ≤ K' → K' < K + f → ∃ N', 3 ^ K' < 2 ^ N' ∧ 2 ^ N' ≤ 2 * 3 ^ K' ∧
      (K' < 2 ∨ 2 ^ N' ≤ 2 ^ 100 * K' ^ 20 * (2 ^ N' - 3 ^ K'))
  | 0, K, N, _, _, _, K', h1, h2 => by omega
  | f + 1, K, N, hi1, hi2, hg, K', hK1, hK2 => by
    simp only [go, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hg
    obtain ⟨hnow, hrest⟩ := hg
    rcases Nat.eq_or_lt_of_le hK1 with heq | hlt
    · subst heq
      exact ⟨N, hi1, hi2, hnow⟩
    · obtain ⟨j1, j2⟩ := inv_step hi1 hi2
      exact go_sound f (K + 1) _ j1 j2 hrest K' (by omega) (by omega)

set_option maxRecDepth 100000 in
lemma go_ok : go 10001 0 1 = true := by decide +kernel

lemma mono {a b C D : ℕ} (hD : 1 ≤ D) (_hba : b < a) (h : a ≤ C * (a - b)) :
    a * D ≤ C * (a * D - b) := by
  have h1 : (a - b) * D ≤ a * D - b := by
    rw [Nat.sub_mul]
    exact Nat.sub_le_sub_left (Nat.le_mul_of_pos_right b hD) _
  calc a * D ≤ C * (a - b) * D := Nat.mul_le_mul_right D h
    _ = C * ((a - b) * D) := by ring
    _ ≤ C * (a * D - b) := Nat.mul_le_mul_left C h1

end OMA.P_Collatz_R1_H2_R3_H1_R1_H1

theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R3_H1_R1.H1 := by
  intro K N hK hK0 hlt
  obtain ⟨N', h1, h2, h3⟩ := OMA.P_Collatz_R1_H2_R3_H1_R1_H1.go_sound 10001 0 1 (by norm_num)
    (by norm_num) OMA.P_Collatz_R1_H2_R3_H1_R1_H1.go_ok K (Nat.zero_le _) (by omega)
  have h3' : 2 ^ N' ≤ 2 ^ 100 * K ^ 20 * (2 ^ N' - 3 ^ K) := by
    rcases h3 with h | h
    · omega
    · exact h
  have hNN : N' ≤ N := by
    by_contra hc
    have : 2 ^ (N + 1) ≤ 2 ^ N' := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [pow_succ] at this
    omega
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hNN
  rw [pow_add]
  exact OMA.P_Collatz_R1_H2_R3_H1_R1_H1.mono (Nat.one_le_two_pow) h1 h3'

