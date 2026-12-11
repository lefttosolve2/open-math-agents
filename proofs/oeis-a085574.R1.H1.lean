import OMAReductions.R_oeis_a085574_R1

/-! Kernel-checked finite decimal palindrome exclusions. -/

namespace A085574Finite

open OMA.S_oeis_a085574

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block : ∀ n ∈ Finset.Icc 109 5000,
    ¬ IsPalindrome (n * (n + 1) * (n + 2)) ∧
    ¬ IsPalindrome (n * (n + 1) * (n + 2) + 1) := by
  unfold IsPalindrome
  decide

theorem exclusions (n : ℕ) (hn : 108 < n) (hn' : n ≤ 5000) :
    ¬ IsPalindrome (n * (n + 1) * (n + 2)) ∧
    ¬ IsPalindrome (n * (n + 1) * (n + 2) + 1) :=
  block n (Finset.mem_Icc.mpr ⟨by omega, hn'⟩)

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
