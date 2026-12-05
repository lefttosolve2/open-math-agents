import OMAStatements.S_mo_403515
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_403515.main := by
  constructor
  · intro G A _ a
    let eval : (Quotient (QuotientGroup.rightRel (Subgroup.zpowers a)) → A) →
        {f : G → A // ∀ (n : ℤ) (x : G), f (a ^ n * x) = f x} :=
      fun F => ⟨fun x => F (Quotient.mk _ x), fun n x => (congrArg F (Quotient.sound (by
        apply QuotientGroup.rightRel_apply.mpr
        rw [mul_assoc, mul_inv_cancel, mul_one]
        exact ⟨n, rfl⟩))).symm⟩
    let descend : {f : G → A // ∀ (n : ℤ) (x : G), f (a ^ n * x) = f x} →
        (Quotient (QuotientGroup.rightRel (Subgroup.zpowers a)) → A) :=
      fun f => Quotient.lift f.1 (fun x y h => by
        obtain ⟨n, hn⟩ := QuotientGroup.rightRel_apply.mp h
        symm
        calc
          f.1 y = f.1 ((y * x⁻¹) * x) := by rw [mul_assoc, inv_mul_cancel, mul_one]
          _ = f.1 x := by rw [← hn]; exact f.2 n x)
    refine ⟨⟨eval, descend, ?_, ?_⟩, fun _ _ => rfl⟩
    · intro F
      funext q
      exact Quotient.inductionOn q (fun _ => rfl)
    · intro f
      apply Subtype.ext
      rfl
  · intro ω hω f
    constructor
    · intro h t
      convert h 1 ⟨Real.exp t, Real.exp_pos t⟩ using 1
      apply congrArg f
      apply Subtype.ext
      change Real.exp (t + Real.log ω) = ω ^ (1 : ℤ) * Real.exp t
      rw [Real.exp_add, Real.exp_log hω, zpow_one, mul_comm]
    · intro h n x
      have hh := (h.zsmul n) (Real.log x.1)
      have hExp : Real.exp (n • Real.log ω) = ω ^ n := by
        rw [zsmul_eq_mul, ← Real.log_zpow, Real.exp_log (zpow_pos hω n)]
      convert hh using 1
      · apply congrArg f
        apply Subtype.ext
        change ω ^ n * x.1 = Real.exp (Real.log x.1 + n • Real.log ω)
        rw [Real.exp_add, Real.exp_log x.2, hExp, mul_comm]
      · apply congrArg f
        exact Subtype.ext (Real.exp_log x.2).symm
