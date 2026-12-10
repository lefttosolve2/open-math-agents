import OMAReductions.R_oeis_a085574_R1

/-! Kernel-checked finite decimal palindrome exclusions. -/

namespace A085574Finite

open OMA.S_oeis_a085574

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem block0 : ∀ n ∈ Finset.Icc 109 608,
    ¬ IsPalindrome (n * (n + 1) * (n + 2)) ∧
    ¬ IsPalindrome (n * (n + 1) * (n + 2) + 1) := by
  unfold IsPalindrome
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem block1 : ∀ n ∈ Finset.Icc 609 1108,
    ¬ IsPalindrome (n * (n + 1) * (n + 2)) ∧
    ¬ IsPalindrome (n * (n + 1) * (n + 2) + 1) := by
  unfold IsPalindrome
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem block2 : ∀ n ∈ Finset.Icc 1109 1608,
    ¬ IsPalindrome (n * (n + 1) * (n + 2)) ∧
    ¬ IsPalindrome (n * (n + 1) * (n + 2) + 1) := by
  unfold IsPalindrome
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem block3 : ∀ n ∈ Finset.Icc 1609 2108,
    ¬ IsPalindrome (n * (n + 1) * (n + 2)) ∧
    ¬ IsPalindrome (n * (n + 1) * (n + 2) + 1) := by
  unfold IsPalindrome
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem block4 : ∀ n ∈ Finset.Icc 2109 2608,
    ¬ IsPalindrome (n * (n + 1) * (n + 2)) ∧
    ¬ IsPalindrome (n * (n + 1) * (n + 2) + 1) := by
  unfold IsPalindrome
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem block5 : ∀ n ∈ Finset.Icc 2609 3108,
    ¬ IsPalindrome (n * (n + 1) * (n + 2)) ∧
    ¬ IsPalindrome (n * (n + 1) * (n + 2) + 1) := by
  unfold IsPalindrome
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem block6 : ∀ n ∈ Finset.Icc 3109 3608,
    ¬ IsPalindrome (n * (n + 1) * (n + 2)) ∧
    ¬ IsPalindrome (n * (n + 1) * (n + 2) + 1) := by
  unfold IsPalindrome
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem block7 : ∀ n ∈ Finset.Icc 3609 4108,
    ¬ IsPalindrome (n * (n + 1) * (n + 2)) ∧
    ¬ IsPalindrome (n * (n + 1) * (n + 2) + 1) := by
  unfold IsPalindrome
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem block8 : ∀ n ∈ Finset.Icc 4109 4608,
    ¬ IsPalindrome (n * (n + 1) * (n + 2)) ∧
    ¬ IsPalindrome (n * (n + 1) * (n + 2) + 1) := by
  unfold IsPalindrome
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem block9 : ∀ n ∈ Finset.Icc 4609 5000,
    ¬ IsPalindrome (n * (n + 1) * (n + 2)) ∧
    ¬ IsPalindrome (n * (n + 1) * (n + 2) + 1) := by
  unfold IsPalindrome
  decide

theorem exclusions (n : ℕ) (hn : 108 < n) (hn' : n ≤ 5000) :
    ¬ IsPalindrome (n * (n + 1) * (n + 2)) ∧
    ¬ IsPalindrome (n * (n + 1) * (n + 2) + 1) := by
  by_cases h0 : n ≤ 608
  · exact block0 n (Finset.mem_Icc.mpr ⟨by omega, h0⟩)
  by_cases h1 : n ≤ 1108
  · exact block1 n (Finset.mem_Icc.mpr ⟨by omega, h1⟩)
  by_cases h2 : n ≤ 1608
  · exact block2 n (Finset.mem_Icc.mpr ⟨by omega, h2⟩)
  by_cases h3 : n ≤ 2108
  · exact block3 n (Finset.mem_Icc.mpr ⟨by omega, h3⟩)
  by_cases h4 : n ≤ 2608
  · exact block4 n (Finset.mem_Icc.mpr ⟨by omega, h4⟩)
  by_cases h5 : n ≤ 3108
  · exact block5 n (Finset.mem_Icc.mpr ⟨by omega, h5⟩)
  by_cases h6 : n ≤ 3608
  · exact block6 n (Finset.mem_Icc.mpr ⟨by omega, h6⟩)
  by_cases h7 : n ≤ 4108
  · exact block7 n (Finset.mem_Icc.mpr ⟨by omega, h7⟩)
  by_cases h8 : n ≤ 4608
  · exact block8 n (Finset.mem_Icc.mpr ⟨by omega, h8⟩)
  exact block9 n (Finset.mem_Icc.mpr ⟨by omega, hn'⟩)

lemma minimum_gt_one {n : ℕ} (hn : n ≤ 5000)
    (h0 : ¬ IsPalindrome (n * (n + 1) * (n + 2)))
    (h1 : ¬ IsPalindrome (n * (n + 1) * (n + 2) + 1)) : 1 < a n := by
  have hb : n * (n + 1) * (n + 2) ≤ 999999999999 := by
    calc
      n * (n + 1) * (n + 2) ≤ 5000 * 5001 * 5002 :=
        Nat.mul_le_mul (Nat.mul_le_mul hn (by omega)) (by omega)
      _ ≤ 999999999999 := by norm_num
  have hne : {k : ℕ | IsPalindrome (n * (n + 1) * (n + 2) + k)}.Nonempty := by
    refine ⟨999999999999 - n * (n + 1) * (n + 2), ?_⟩
    have he : n * (n + 1) * (n + 2) +
        (999999999999 - n * (n + 1) * (n + 2)) = 999999999999 := by omega
    change IsPalindrome (n * (n + 1) * (n + 2) +
      (999999999999 - n * (n + 1) * (n + 2)))
    rw [he]
    unfold IsPalindrome
    decide
  have hmin : IsPalindrome (n * (n + 1) * (n + 2) + a n) := csInf_mem hne
  by_contra h
  have ha : a n = 0 ∨ a n = 1 := by omega
  rcases ha with ha | ha
  · exact h0 (by simpa [ha] using hmin)
  · exact h1 (by simpa [ha] using hmin)

end A085574Finite

theorem OMA.solution : OMA.R_oeis_a085574_R1.H1 := by
  intro n hn hn'
  have h := A085574Finite.exclusions n hn hn'
  exact A085574Finite.minimum_gt_one hn' h.1 h.2
