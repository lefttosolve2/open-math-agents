import OMAStatements.S_arxiv_2501_00250
import Mathlib

open OMA.S_arxiv_2501_00250

lemma OMA.sumid250100250 (N : ℕ) : ∑ i ∈ Finset.range N, (i : ℚ) = (N : ℚ) * (N - 1) / 2 := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

lemma OMA.sumsq250100250 (N : ℕ) :
    ∑ i ∈ Finset.range N, (i : ℚ) ^ 2 = (N : ℚ) * (N - 1) * (2 * N - 1) / 6 := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2501_00250.main := by
  intro k a
  simp only
  intro _
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = 2 * k + 1 := ⟨_, rfl⟩
  rw [← hn]
  obtain ⟨P, hP⟩ : ∃ P : ℤ, P = ∑ i ∈ Finset.range n, (i : ℤ) * (a * (i : ℤ) / (n : ℤ)) := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℤ, Q = ∑ i ∈ Finset.range n, (a * (i : ℤ) / (n : ℤ)) := ⟨_, rfl⟩
  refine ⟨a * (2 * k) * (4 * k + 1) - 6 * P - 3 * a * (2 * k + 1) * k + 3 * (2 * k + 1) * Q, ?_, ?_⟩
  · have hn0 : (n : ℚ) ≠ 0 := by rw [hn]; push_cast; positivity
    have hr : ∀ i : ℕ, ((((a * (i : ℤ)) % (n : ℤ) : ℤ) : ℚ)) =
        (a : ℚ) * i - n * (((a * (i : ℤ) / (n : ℤ)) : ℤ) : ℚ) := by
      intro i
      rw [Int.emod_def]
      push_cast
      ring
    have hterm : ∀ i ∈ Finset.range n, 6 * (n : ℚ) * (((i : ℚ) / n - 1 / 2) *
        ((((a * (i : ℤ)) % (n : ℤ) : ℤ) : ℚ) / n - 1 / 2)) =
        6 * a * (i : ℚ) ^ 2 / n - 6 * ((i : ℚ) * (((a * (i : ℤ) / (n : ℤ)) : ℤ) : ℚ)) - 3 * i
          - 3 * a * i + 3 * n * (((a * (i : ℤ) / (n : ℤ)) : ℤ) : ℚ) + 3 * n / 2 := by
      intro i _
      rw [hr]
      field_simp
      ring
    have key : 6 * (n : ℚ) * dedekind a n = 6 * (n : ℚ) * (∑ i ∈ Finset.range n,
        (((i : ℚ) / n - 1 / 2) * ((((a * (i : ℤ)) % (n : ℤ) : ℤ) : ℚ) / n - 1 / 2))) - 6 * n * (1 / 4) := by
      unfold dedekind
      ring
    rw [key, Finset.mul_sum, Finset.sum_congr rfl hterm]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_div,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [OMA.sumid250100250, OMA.sumsq250100250, hP, hQ]
    push_cast
    rw [hn] at hn0 ⊢
    push_cast at hn0 ⊢
    field_simp
    ring
  · push_cast
    have h6 : (6 : ZMod 3) = 0 := by decide
    have h3 : (3 : ZMod 3) = 0 := by decide
    rw [h6, h3]
    have hk : (k : ZMod 3) = ((k % 3 : ℕ) : ZMod 3) := (ZMod.natCast_mod k 3).symm
    have hdiv : 3 ∣ n ↔ k % 3 = 1 := by rw [hn]; omega
    rw [hk, if_congr hdiv rfl rfl]
    have hr : k % 3 < 3 := Nat.mod_lt _ (by norm_num)
    interval_cases (k % 3) <;> simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one] <;>
      ring_nf <;> reduce_mod_char <;> simp
