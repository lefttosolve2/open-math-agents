import OMAStatements.S_mo_403515
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_403515.main := by
  refine ⟨?_, ?_⟩
  · intro G A _ a
    refine ⟨⟨fun F => ⟨fun x => F (Quotient.mk _ x), ?_⟩,
      fun f => Quotient.lift f.1 ?_, ?_, ?_⟩, ?_⟩
    · intro n x
      refine congrArg F (Quotient.sound ?_)
      refine QuotientGroup.rightRel_apply.2 (Subgroup.mem_zpowers_iff.2 ⟨-n, ?_⟩)
      group
    · intro x y h
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 (QuotientGroup.rightRel_apply.1 h)
      have hy : y = a ^ k * x := by rw [hk]; group
      rw [hy, f.2 k x]
    · intro F
      funext q
      exact Quotient.inductionOn q (fun x => rfl)
    · intro f
      exact Subtype.ext (funext fun x => rfl)
    · intro F x
      rfl
  · intro ω hω f
    constructor
    · intro h t
      have h1 := h 1 ⟨Real.exp t, Real.exp_pos t⟩
      have e1 : (⟨Real.exp (t + Real.log ω), Real.exp_pos _⟩ : {x : ℝ // 0 < x}) =
          ⟨ω ^ (1 : ℤ) * Real.exp t, mul_pos (zpow_pos hω 1) (Real.exp_pos t)⟩ := by
        apply Subtype.ext
        show Real.exp (t + Real.log ω) = ω ^ (1 : ℤ) * Real.exp t
        rw [Real.exp_add, Real.exp_log hω, zpow_one, mul_comm]
      show f ⟨Real.exp (t + Real.log ω), Real.exp_pos _⟩ = f ⟨Real.exp t, Real.exp_pos t⟩
      rw [e1]
      exact h1
    · intro h n x
      have hp := h.int_mul n (Real.log x.1)
      have e1 : (⟨ω ^ n * x.1, mul_pos (zpow_pos hω n) x.2⟩ : {x : ℝ // 0 < x}) =
          ⟨Real.exp (Real.log x.1 + n * Real.log ω), Real.exp_pos _⟩ := by
        apply Subtype.ext
        show ω ^ n * x.1 = Real.exp (Real.log x.1 + n * Real.log ω)
        rw [Real.exp_add, Real.exp_log x.2, mul_comm (n : ℝ), Real.exp_mul, Real.exp_log hω,
          Real.rpow_intCast, mul_comm]
      have e2 : x = ⟨Real.exp (Real.log x.1), Real.exp_pos _⟩ :=
        Subtype.ext (Real.exp_log x.2).symm
      rw [e1]
      refine Eq.trans hp ?_
      exact congrArg f e2.symm
