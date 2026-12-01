import OMAStatements.S_arxiv_2307_00440
import Mathlib

-- Lemmas 2, 3 and Corollary 1 of arXiv:2307.00440. Induction on n: the Ptolemy relation at the
-- crossing with the dissection arc (n, N - n) gives the recurrences for the four stack arcs,
-- s_n + d_n = (1 + sqrt 2)^n follows by induction, and the Ptolemy relation at the crossing of a
-- tower arc with the arc (1, N - 1) gives its weight s_n + d_n.

namespace OMA.Proof_arxiv_2307_00440

open OMA.S_arxiv_2307_00440

theorem sd_sum (n : ℕ) : (sd n).1 + (sd n).2 = (1 + Real.sqrt 2) ^ n := by
  induction n with
  | zero => simp [sd]
  | succ n ih =>
    rw [pow_succ, ← ih]
    simp only [sd]
    ring

theorem stack (N m : ℕ) (f : ℕ → ℕ → ℝ) (hN : 2 * m + 3 ≤ N) (hf : IsFrieze N f)
    (h1 : ∀ i, 1 ≤ i → i ≤ m + 1 → f i (N - i) = 1)
    (h2 : ∀ i, 1 ≤ i → i ≤ m → f i (N - 1 - i) = Real.sqrt 2 ∧ f (i + 1) (N - i) = Real.sqrt 2) :
    ∀ n, n ≤ m →
      f 1 (1 + n) = (sd n).1 ∧ f 1 (N - 1 - n) = (sd n).2 ∧
      f (N - 1) (N - 1 - n) = (sd n).1 ∧ f (N - 1) (1 + n) = (sd n).2 := by
  obtain ⟨z, b, bl, sym, pt⟩ := hf
  intro n
  induction n with
  | zero =>
    intro _
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact (z 1 1 (by omega) (by omega)).2 rfl
    · exact h1 1 le_rfl (by omega)
    · exact (z (N - 1) (N - 1) (by omega) (by omega)).2 rfl
    · rw [sym (N - 1) 1 (by omega) (by omega)]; exact h1 1 le_rfl (by omega)
  | succ n ih =>
    intro hn
    obtain ⟨a1, a2, a3, a4⟩ := ih (by omega)
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · have e1 : N - 1 - (0 + 1) + 1 = N - 1 := by omega
      have e2 : N - 1 - (0 + 1) = N - 2 := by omega
      refine ⟨?_, ?_, ?_, ?_⟩
      · simpa [sd] using b 1 (by omega)
      · simpa [sd] using (h2 1 le_rfl (by omega)).1
      · rw [sym (N - 1) _ (by omega) (by omega)]
        have := b (N - 1 - (0 + 1)) (by omega)
        rw [e1] at this
        simpa [sd] using this
      · rw [sym (N - 1) _ (by omega) (by omega)]
        simpa [sd] using (h2 1 le_rfl (by omega)).2
    · -- n' = n + 1 ≥ 2
      have arc : f (n + 1) (N - (n + 1)) = 1 := h1 (n + 1) (by omega) (by omega)
      obtain ⟨q1, q2⟩ := h2 (n + 1) (by omega) (by omega)
      have e0 : N - (n + 1) = N - 1 - n := by omega
      have e3 : N - 1 - (n + 1) + 1 = N - 1 - n := by omega
      have bn : f (n + 1) (n + 1 + 1) = 1 := b (n + 1) (by omega)
      have bn' : f (N - 1 - (n + 1)) (N - 1 - n) = 1 := by
        have := b (N - 1 - (n + 1)) (by omega)
        rwa [e3] at this
      have s1 : f (n + 1 + 1) (n + 1) = 1 := by
        rw [sym _ _ (by omega) (by omega)]; exact bn
      have s2 : f (N - 1 - (n + 1)) (n + 1) = Real.sqrt 2 := by
        rw [sym _ _ (by omega) (by omega)]; exact q1
      have s3 : f (n + 1) (N - 1) = (sd n).2 := by
        rw [sym _ _ (by omega) (by omega), ← a4, add_comm]
      have s4 : f (N - 1 - n) (N - 1) = (sd n).1 := by
        rw [sym _ _ (by omega) (by omega)]; exact a3
      have s5 : f (N - 1 - n) (N - 1 - (n + 1)) = 1 := by
        rw [sym _ _ (by omega) (by omega)]; exact bn'
      have s6 : f (N - 1 - n) (n + 1 + 1) = Real.sqrt 2 := by
        rw [sym _ _ (by omega) (by omega), ← e0]; exact q2
      rw [e0] at arc q2
      rw [add_comm 1 n] at a1 a4
      have A := pt 1 (n + 1) (n + 1 + 1) (N - 1 - n) (by omega) (by omega) (by omega) (by omega)
      have B := pt 1 (n + 1) (N - 1 - (n + 1)) (N - 1 - n) (by omega) (by omega) (by omega)
        (by omega)
      have C := pt (n + 1) (N - 1 - (n + 1)) (N - 1 - n) (N - 1) (by omega) (by omega) (by omega)
        (by omega)
      have D := pt (n + 1) (n + 1 + 1) (N - 1 - n) (N - 1) (by omega) (by omega) (by omega)
        (by omega)
      rw [arc, a2, s1, a1, q2] at A
      rw [arc, a2, s2, a1, bn'] at B
      rw [arc, s3, s5, q1, s4] at C
      rw [arc, s3, s6, bn, s4] at D
      have e5 : 1 + (n + 1) = n + 1 + 1 := by omega
      rw [e5]
      simp only [sd]
      refine ⟨?_, ?_, ?_, ?_⟩
      · linarith
      · linarith
      · rw [sym _ _ (by omega) (by omega)]; linarith
      · rw [sym _ _ (by omega) (by omega)]; linarith

end OMA.Proof_arxiv_2307_00440

open OMA.S_arxiv_2307_00440 OMA.Proof_arxiv_2307_00440 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2307_00440.main := by
  intro N m f hN hf h1 h2 n hn
  obtain ⟨a1, a2, a3, a4⟩ := stack N m f hN hf h1 h2 n hn
  have hs := sd_sum n
  refine ⟨a1, a2, a3, a4, hs, ?_, ?_⟩
  all_goals
    obtain ⟨z, b, bl, sym, pt⟩ := hf
    have arc : f 1 (N - 1) = 1 := h1 1 le_rfl (by omega)
    have r0 : f 0 (N - 1) = 1 := by rw [sym _ _ (by omega) (by omega)]; exact bl
    have r1 : f 0 1 = 1 := b 0 (by omega)
    rcases Nat.eq_zero_or_pos n with rfl | hpos
  · simpa using r1
  · have A := pt 0 1 (1 + n) (N - 1) (by omega) (by omega) (by omega) (by omega)
    rw [arc, r0, r1, sym (1 + n) 1 (by omega) (by omega), a1,
      sym (1 + n) (N - 1) (by omega) (by omega), a4] at A
    rw [← hs]; linarith
  · simpa using r0
  · have A := pt 0 1 (N - 1 - n) (N - 1) (by omega) (by omega) (by omega) (by omega)
    rw [arc, r0, r1, sym (N - 1 - n) 1 (by omega) (by omega), a2,
      sym (N - 1 - n) (N - 1) (by omega) (by omega), a3] at A
    rw [← hs]; linarith
