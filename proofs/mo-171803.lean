-- Upstream: statements/mo-171803.lean (declaration OMA.S_mo_171803.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_171803
import Mathlib

open OMA.S_mo_171803

theorem OMA.solution : type_of% @OMA.S_mo_171803.main := by
  have L : ∀ (y : Point) (k : Fin 3) (bb : Bool), cone k bb y →
      0 < height k bb y ∧ height k bb y < 1 ∧ |y k| = height k bb y ∧
      (∀ j, j ≠ k → |y j| < height k bb y) := by
    intro y k bb hc
    obtain ⟨h0, h1, h2⟩ := hc
    refine ⟨h0, h1, ?_, ?_⟩
    · cases bb
      · simp only [height] at h0 ⊢
        simp at h0 ⊢
        exact h0.le
      · simp only [height] at h0 ⊢
        simp at h0 ⊢
        exact h0.le
    · intro j hj
      have hmem : j ∈ Finset.univ.erase k := Finset.mem_erase.2 ⟨hj, Finset.mem_univ _⟩
      have hle : (y j)^2 ≤ ∑ l ∈ Finset.univ.erase k, (y l)^2 :=
        Finset.single_le_sum (f := fun l => (y l)^2) (fun l _ => sq_nonneg _) hmem
      exact abs_lt_of_sq_lt_sq (by linarith) h0.le
  refine ⟨?_, ?_⟩
  · rintro ⟨e, k, b⟩ ⟨e', k', b'⟩ hcd x ⟨hc, hd⟩
    obtain ⟨c0, c1, c2, c3⟩ := L _ k b hc
    obtain ⟨d0, d1, d2, d3⟩ := L _ k' b' hd
    by_cases he : e = e'
    · subst he
      by_cases hk : k = k'
      · subst hk
        have hb : b ≠ b' := fun h => hcd (by rw [h])
        cases b <;> cases b' <;> simp [height] at hb c0 d0 <;> linarith
      · have h1 := c3 k' (Ne.symm hk)
        have h2 := d3 k hk
        linarith
    · obtain ⟨j, hj⟩ : ∃ j, e j ≠ e' j := by
        by_contra hcon; push Not at hcon; exact he (funext hcon)
      have a1 : |x j - 2*(e j : ℝ)| < 1 := by
        by_cases hjk : j = k
        · subst hjk; exact lt_of_eq_of_lt c2 c1
        · exact (c3 j hjk).trans c1
      have a2 : |x j - 2*(e' j : ℝ)| < 1 := by
        by_cases hjk : j = k'
        · subst hjk; exact lt_of_eq_of_lt d2 d1
        · exact (d3 j hjk).trans d1
      rw [abs_lt] at a1 a2
      rcases lt_or_gt_of_ne hj with h | h
      · have : (e j : ℝ) + 1 ≤ e' j := by exact_mod_cast h
        linarith [a1.1, a1.2, a2.1, a2.2]
      · have : (e' j : ℝ) + 1 ≤ e j := by exact_mod_cast h
        linarith [a1.1, a1.2, a2.1, a2.2]
  · simp [intervalIntegral.integral_const_mul, integral_pow]
    ring
