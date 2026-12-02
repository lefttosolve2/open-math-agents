import OMAStatements.S_mo_292341
import Mathlib

open OMA.S_mo_292341 in
theorem OMA.solution : type_of% @OMA.S_mo_292341.main := by
  intro p _
  have key : ∀ (A : Type) [AddCommGroup A] (f : (ℚ_[p] ⧸ (PadicInt.subring p).toAddSubgroup) →+ A)
      (q : ℚ_[p]) (n : ℕ), 0 < n → ∃ b : A, f (QuotientAddGroup.mk q) = n • b := by
    intro A _ f q n hn
    refine ⟨f (QuotientAddGroup.mk (q / n)), ?_⟩
    rw [← map_nsmul, ← QuotientAddGroup.mk_nsmul]
    congr 2
    rw [nsmul_eq_mul]
    have : (n : ℚ_[p]) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp
  refine ⟨?_, ⟨ℤ, inferInstance, inferInstance, ?_⟩⟩
  · intro A _ _ f
    ext q
    show f (QuotientAddGroup.mk q) = 0
    obtain ⟨b, hb⟩ := key A f q (Nat.card A) Nat.card_pos
    rw [hb, card_nsmul_eq_zero']
  · intro f
    ext q
    show f (QuotientAddGroup.mk q) = 0
    · obtain ⟨b, hb⟩ := key ℤ f q ((f (QuotientAddGroup.mk q)).natAbs + 1) (by omega)
      set a := f (QuotientAddGroup.mk q)
      rw [nsmul_eq_mul] at hb
      push_cast at hb
      by_contra ha
      have hb0 : b ≠ 0 := by rintro rfl; simp at hb; exact ha hb
      have h1 : |a| = (|a| + 1) * |b| := by
        conv_lhs => rw [hb]
        rw [abs_mul, abs_of_nonneg (by positivity : (0:ℤ) ≤ |a| + 1)]
      have : 1 ≤ |b| := Int.one_le_abs hb0
      nlinarith [abs_nonneg a]

