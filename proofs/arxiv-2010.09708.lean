import OMAStatements.S_arxiv_2010_09708
import Mathlib

namespace OMA.S_arxiv_2010_09708

private lemma main_proof : ∀ (n : ℕ) [NeZero n] (q : ℂ), IsPrimitiveRoot q n →
    ∀ (A : Finset (ZMod n)) (m : ZMod n), m ≠ 0 →
    (∀ a : ZMod n, a + m ∈ A ↔ a ∈ A) → ∑ a ∈ A, q ^ a.val = 0 := by
  intro n _ q hq A m hm hinv
  have hqn : q ^ n = 1 := hq.pow_eq_one
  have hpow_add : ∀ a : ZMod n, q ^ m.val * q ^ a.val = q ^ (a + m).val := by
    intro a
    rw [← pow_add, ZMod.val_add, add_comm m.val a.val]
    have hdiv := Nat.div_add_mod (a.val + m.val) n
    calc q ^ (a.val + m.val)
        = q ^ (n * ((a.val + m.val) / n) + (a.val + m.val) % n) := by rw [hdiv]
      _ = (q ^ n) ^ ((a.val + m.val) / n) * q ^ ((a.val + m.val) % n) := by
          rw [pow_add, pow_mul]
      _ = q ^ ((a.val + m.val) % n) := by rw [hqn, one_pow, one_mul]
  have hS : q ^ m.val * (∑ a ∈ A, q ^ a.val) = ∑ a ∈ A, q ^ a.val := by
    rw [Finset.mul_sum]
    simp_rw [hpow_add]
    refine Finset.sum_bij (fun a _ => a + m) ?_ ?_ ?_ ?_
    · intro a ha; exact (hinv a).mpr ha
    · intro a1 _ a2 _ heq; exact add_right_cancel heq
    · intro b hb
      refine ⟨b - m, ?_, sub_add_cancel b m⟩
      exact (hinv (b - m)).mp (by simpa [sub_add_cancel] using hb)
    · intro _ _; rfl
  have hfac : (q ^ m.val - 1) * (∑ a ∈ A, q ^ a.val) = 0 := by
    linear_combination hS
  have hm_pos : 0 < m.val := by
    by_contra h0
    have hv : m.val = 0 := by omega
    apply hm
    exact (ZMod.val_eq_zero m).mp hv
  have hm_lt : m.val < n := ZMod.val_lt m
  have hne : q ^ m.val - 1 ≠ 0 := sub_ne_zero.mpr (hq.pow_ne_one_of_pos_of_lt hm_pos.ne' hm_lt)
  exact (mul_eq_zero.mp hfac).resolve_left hne

end OMA.S_arxiv_2010_09708

theorem OMA.solution : type_of% @OMA.S_arxiv_2010_09708.main := OMA.S_arxiv_2010_09708.main_proof
