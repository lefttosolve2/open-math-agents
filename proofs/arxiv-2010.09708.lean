import OMAStatements.S_arxiv_2010_09708
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2010_09708.main := by
  intro n _ q hq A m hm hA
  have hmod : ∀ k : ℕ, q ^ (k % n) = q ^ k := by
    intro k
    conv_rhs => rw [← Nat.div_add_mod k n, pow_add, pow_mul, hq.pow_eq_one, one_pow, one_mul]
  have hshift : ∀ a : ZMod n, q ^ (a + m).val = q ^ a.val * q ^ m.val := by
    intro a
    rw [ZMod.val_add, hmod, pow_add]
  have hS : ∑ a ∈ A, q ^ (a + m).val = ∑ a ∈ A, q ^ a.val := by
    apply Finset.sum_nbij' (fun a => a + m) (fun a => a - m)
    · intro a ha
      simpa using (hA a).2 ha
    · intro a ha
      have := (hA (a - m)).1 (by simpa using ha)
      simpa using this
    · intro a _
      simp
    · intro a _
      simp
    · intro a _
      rfl
  simp_rw [hshift, ← Finset.sum_mul] at hS
  have hne : q ^ m.val ≠ 1 := by
    intro h
    rw [hq.pow_eq_one_iff_dvd] at h
    have hlt := ZMod.val_lt m
    have hpos : 0 < m.val := Nat.pos_of_ne_zero ((ZMod.val_ne_zero m).2 hm)
    exact absurd (Nat.le_of_dvd hpos h) (by omega)
  have : (∑ a ∈ A, q ^ a.val) * (q ^ m.val - 1) = 0 := by
    rw [mul_sub, mul_one, hS, sub_self]
  rcases mul_eq_zero.1 this with h | h
  · exact h
  · exact absurd (sub_eq_zero.1 h) hne
