import OMAStatements.S_arxiv_2010_09708
import Mathlib

-- Credit: @Oceanswave

/-!
# Proof of `arxiv-2010.09708`: Vanishing root sum for periodic subsets

Let `S = ∑ a ∈ A, q ^ a.val`. Multiplying by `q ^ m.val` shifts each exponent by `m.val`
modulo `n` (since `q ^ n = 1`), yielding `q ^ m.val * S = ∑ a ∈ A, q ^ (a + m).val`.
Translation by `m` permutes the periodic subset `A`, so `q ^ m.val * S = S`, i.e.,
`(q ^ m.val - 1) * S = 0`. Since `m ≠ 0`, we have `0 < m.val < n`, and primitivity of `q`
gives `q ^ m.val ≠ 1`, forcing `S = 0`.
-/

namespace OMA.S_arxiv_2010_09708.ProofAux

private lemma pow_val_add {n : ℕ} [NeZero n] {q : ℂ} (hq : IsPrimitiveRoot q n)
    (a m : ZMod n) : q ^ (a + m).val = q ^ m.val * q ^ a.val := by
  have hpow : q ^ ((a.val + m.val) % n) = q ^ (a.val + m.val) := by
    calc q ^ ((a.val + m.val) % n)
        = (q ^ n) ^ ((a.val + m.val) / n) * q ^ ((a.val + m.val) % n) := by
          rw [hq.pow_eq_one, one_pow, one_mul]
      _ = q ^ (n * ((a.val + m.val) / n) + (a.val + m.val) % n) := by
          rw [← pow_mul, ← pow_add]
      _ = q ^ (a.val + m.val) := by
          rw [Nat.div_add_mod]
  rw [ZMod.val_add, hpow, add_comm a.val m.val, pow_add]

private lemma main_proof : ∀ (n : ℕ) [NeZero n] (q : ℂ), IsPrimitiveRoot q n →
    ∀ (A : Finset (ZMod n)) (m : ZMod n), m ≠ 0 →
    (∀ a : ZMod n, a + m ∈ A ↔ a ∈ A) → ∑ a ∈ A, q ^ a.val = 0 := by
  intro n _ q hq A m hm hinv
  have hshift : q ^ m.val * ∑ a ∈ A, q ^ a.val = ∑ a ∈ A, q ^ a.val := by
    rw [Finset.mul_sum]
    have hterm : ∑ a ∈ A, q ^ m.val * q ^ a.val = ∑ a ∈ A, q ^ (a + m).val :=
      Finset.sum_congr rfl fun a _ => (pow_val_add hq a m).symm
    rw [hterm]
    refine Finset.sum_bij (fun a _ => a + m) ?_ ?_ ?_ ?_
    · intro a ha
      exact (hinv a).2 ha
    · intro a₁ _ a₂ _ h
      exact add_right_cancel h
    · intro b hb
      refine ⟨b - m, ?_, sub_add_cancel b m⟩
      exact (hinv (b - m)).1 (by rw [sub_add_cancel]; exact hb)
    · intro a _
      rfl
  have hmul : (q ^ m.val - 1) * ∑ a ∈ A, q ^ a.val = 0 := by
    rw [sub_mul, one_mul, hshift, sub_self]
  have hm_ne : m.val ≠ 0 := mt (ZMod.val_eq_zero m).1 hm
  have hq_ne : q ^ m.val ≠ 1 := hq.pow_ne_one_of_pos_of_lt hm_ne (ZMod.val_lt m)
  have hsub_ne : q ^ m.val - 1 ≠ 0 := sub_ne_zero.2 hq_ne
  exact (mul_eq_zero.1 hmul).resolve_left hsub_ne

end OMA.S_arxiv_2010_09708.ProofAux

theorem OMA.solution : type_of% @OMA.S_arxiv_2010_09708.main :=
  OMA.S_arxiv_2010_09708.ProofAux.main_proof
