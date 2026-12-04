import OMAStatements.S_oeis_a279048
import Mathlib

/-!
Take `k = n`, so that `n < 2 ^ k`. Every natural number is a sum of distinct powers of two, each
at most the number itself (strong induction, removing the largest power of two). For
`0 < m ≤ 2 ^ k * n` write `m = q * n + r` with `r < n` and `q ≤ 2 ^ k`, and expand `q` and `r` in
binary: `m` is the sum of the numbers `2 ^ i * n` (binary digits of `q`) and `2 ^ j` (binary digits
of `r`). They all divide `2 ^ k * n`, and the two families are disjoint because
`2 ^ j ≤ r < n ≤ 2 ^ i * n`.
-/

theorem OMA.solution : type_of% @OMA.S_oeis_a279048.main := by
  intro n hn
  have hpow : ∀ a : ℕ, a < 2 ^ a := by
    intro a
    induction a with
    | zero => norm_num
    | succ a ih =>
      rw [pow_succ]
      omega
  have hbin : ∀ m : ℕ, ∃ B : Finset ℕ, (∑ i ∈ B, 2 ^ i = m) ∧ ∀ i ∈ B, 2 ^ i ≤ m := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      rcases Nat.eq_zero_or_pos m with h0 | hpos
      · exact ⟨∅, by rw [h0, Finset.sum_empty], fun i hi => absurd hi (by simp)⟩
      · have h1 : 2 ^ Nat.log 2 m ≤ m := Nat.pow_log_le_self 2 hpos.ne'
        have h2 : m < 2 ^ (Nat.log 2 m + 1) := Nat.lt_pow_succ_log_self (by norm_num) m
        have h3 : 0 < 2 ^ Nat.log 2 m := pow_pos (by norm_num) _
        obtain ⟨B, hB, hBle⟩ := ih (m - 2 ^ Nat.log 2 m) (by omega)
        have hnot : Nat.log 2 m ∉ B := by
          intro hmem
          have h4 := hBle _ hmem
          rw [pow_succ] at h2
          omega
        refine ⟨insert (Nat.log 2 m) B, ?_, ?_⟩
        · rw [Finset.sum_insert hnot, hB]
          omega
        · intro i hi
          rcases Finset.mem_insert.mp hi with rfl | hi'
          · exact h1
          · exact (hBle i hi').trans (Nat.sub_le _ _)
  refine ⟨n, ?_⟩
  intro m hm0 hmN
  have hlt : n < 2 ^ n := hpow n
  obtain ⟨Bq, hBq, hBqle⟩ := hbin (m / n)
  obtain ⟨Br, hBr, hBrle⟩ := hbin (m % n)
  have hr : m % n < n := Nat.mod_lt _ hn
  have hq : m / n ≤ 2 ^ n := Nat.div_le_of_le_mul (by rw [mul_comm]; exact hmN)
  have hdm : n * (m / n) + m % n = m := Nat.div_add_mod m n
  have hle : ∀ i : ℕ, 2 ^ i ≤ 2 ^ n → 2 ^ i ∣ 2 ^ n := fun i h =>
    pow_dvd_pow 2 ((Nat.pow_le_pow_iff_right (by norm_num)).mp h)
  refine ⟨Bq.image (fun i => 2 ^ i * n) ∪ Br.image (fun j => 2 ^ j), ?_, ?_⟩
  · intro d hd
    rcases Finset.mem_union.mp hd with h | h
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
      exact Nat.mul_dvd_mul_right (hle i ((hBqle i hi).trans hq)) n
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h
      have h5 := hBrle j hj
      exact (hle j (by omega)).mul_right n
  · have hdisj : Disjoint (Bq.image (fun i => 2 ^ i * n)) (Br.image (fun j => 2 ^ j)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx1
      obtain ⟨j, hj, hji⟩ := Finset.mem_image.mp hx2
      have hji' : 2 ^ j = 2 ^ i * n := hji
      have h1 := hBrle j hj
      have h2 : n ≤ 2 ^ i * n := Nat.le_mul_of_pos_left n (pow_pos (by norm_num) i)
      omega
    rw [Finset.sum_union hdisj, Finset.sum_image, Finset.sum_image, ← Finset.sum_mul, hBq, hBr]
    · rw [mul_comm]
      exact hdm
    · intro a _ b _ hab
      exact Nat.pow_right_injective (le_refl 2) hab
    · intro a _ b _ hab
      exact Nat.pow_right_injective (le_refl 2) (Nat.eq_of_mul_eq_mul_right hn hab)
