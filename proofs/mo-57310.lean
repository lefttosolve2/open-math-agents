import OMAStatements.S_mo_57310
open OMA.S_mo_57310
namespace OMAAux_S_mo_57310
-- qualify: a
-- qualify: b
theorem main_aux : OMA.S_mo_57310.a^2 = 1 ∧ OMA.S_mo_57310.b^4 = 1 ∧ (OMA.S_mo_57310.a*OMA.S_mo_57310.b)^4 = 1 ∧
    ∀ n : ℕ, ((OMA.S_mo_57310.a*OMA.S_mo_57310.b^2)^n) (0,0) = (-(n:ℤ),-(n:ℤ))  := by
  have s : ∀ p : ℤ × ℤ, (OMA.S_mo_57310.a * OMA.S_mo_57310.b ^ 2) p = (p.1 - 1, p.2 - 1) := by
    intro p
    rw [pow_two, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
    show (-(1 - p.1), -(1 - p.2)) = (p.1 - 1, p.2 - 1)
    rw [neg_sub, neg_sub]
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine Equiv.ext fun p => ?_
    rw [pow_two, Equiv.Perm.mul_apply, Equiv.Perm.one_apply]
    show (- -p.1, - -p.2) = p
    rw [neg_neg, neg_neg]
  · refine Equiv.ext fun p => ?_
    rw [Equiv.Perm.one_apply, pow_succ, pow_succ, pow_two]
    simp only [Equiv.Perm.mul_apply]
    show (1 - (1 - p.1), 1 - (1 - p.2)) = p
    rw [sub_sub_cancel, sub_sub_cancel]
  · have t : ∀ p : ℤ × ℤ, (OMA.S_mo_57310.a * OMA.S_mo_57310.b) p = (p.2 - 1, -p.1) := by
      intro p
      show (-(1 - p.2), -p.1) = (p.2 - 1, -p.1)
      rw [neg_sub]
    refine Equiv.ext fun p => ?_
    rw [Equiv.Perm.one_apply, pow_succ, pow_succ, pow_two]
    simp only [Equiv.Perm.mul_apply (f := OMA.S_mo_57310.a * OMA.S_mo_57310.b * (OMA.S_mo_57310.a * OMA.S_mo_57310.b) * (OMA.S_mo_57310.a * OMA.S_mo_57310.b))]
    rw [t]
    simp only [Equiv.Perm.mul_apply (f := OMA.S_mo_57310.a * OMA.S_mo_57310.b * (OMA.S_mo_57310.a * OMA.S_mo_57310.b))]
    rw [t]
    simp only [Equiv.Perm.mul_apply (f := OMA.S_mo_57310.a * OMA.S_mo_57310.b)]
    rw [t, t]
    exact Prod.ext (by dsimp only; ring) (by dsimp only; ring)
  · intro n
    have : ∀ m : ℕ, ((OMA.S_mo_57310.a * OMA.S_mo_57310.b ^ 2) ^ m) (0, 0) = (-(m : ℤ), -(m : ℤ)) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, ih, s]
        push_cast
        exact Prod.ext (by dsimp only; ring) (by dsimp only; ring)
    exact this n
end OMAAux_S_mo_57310

theorem OMA.solution : type_of% @OMA.S_mo_57310.main := by exact @OMAAux_S_mo_57310.main_aux
