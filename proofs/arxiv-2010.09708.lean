import OMAStatements.S_arxiv_2010_09708
import Mathlib

/-!
# Proof of arXiv:2010.09708: Vanishing root sum for periodic subsets

For a primitive `n`-th root of unity `q` and a subset `A ⊆ ZMod n` invariant under
translation by `m ≠ 0`, reindexing `S = ∑ a ∈ A, q ^ a.val` along `a ↦ a + m` yields
`S = S * q ^ m.val`, so `S * (1 - q ^ m.val) = 0`. Since `0 < m.val < n`, primitivity
gives `q ^ m.val ≠ 1`, forcing `S = 0`.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2010_09708.main := by
  intro n _ q hq A m hm hA
  have hpow_mod : ∀ k : ℕ, q ^ (k % n) = q ^ k := fun k => by
    conv_rhs => rw [← Nat.div_add_mod k n, pow_add, pow_mul, hq.pow_eq_one, one_pow, one_mul]
  let S : ℂ := ∑ a ∈ A, q ^ a.val
  have hshift : S = ∑ a ∈ A, q ^ (a + m).val := by
    dsimp [S]
    refine (Finset.sum_equiv (Equiv.addRight m) (fun a => (hA a).symm) ?_).symm
    intro _ _
    rfl
  have hmul : S = S * q ^ m.val := by
    calc
      S = ∑ a ∈ A, q ^ (a + m).val := hshift
      _ = ∑ a ∈ A, q ^ ((a.val + m.val) % n) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [ZMod.val_add]
      _ = ∑ a ∈ A, q ^ (a.val + m.val) := by
        refine Finset.sum_congr rfl fun a _ => hpow_mod (a.val + m.val)
      _ = ∑ a ∈ A, q ^ a.val * q ^ m.val := by
        refine Finset.sum_congr rfl fun a _ => pow_add q a.val m.val
      _ = S * q ^ m.val := by rw [← Finset.sum_mul]
  have hprod : S * (1 - q ^ m.val) = 0 := by linear_combination hmul
  have hm_pos : 0 < m.val := ZMod.val_pos.mpr hm
  have hm_lt : m.val < n := ZMod.val_lt m
  have hne : q ^ m.val ≠ 1 := hq.pow_ne_one_of_pos_of_lt hm_pos.ne' hm_lt
  exact (mul_eq_zero.mp hprod).resolve_right (sub_ne_zero.mpr hne.symm)
