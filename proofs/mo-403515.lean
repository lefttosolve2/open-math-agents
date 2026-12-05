import OMAStatements.S_mo_403515
import Mathlib

/-!
(1) Functions on the orbit space of `zpowers a` (right cosets) are exactly the functions on
`G` invariant under left multiplication by powers of `a`: compose with the quotient map,
and conversely lift an invariant function through the quotient.
(2) In the logarithmic coordinate `x = exp t`, multiplication by `ω ^ n` becomes translation
by `n * log ω`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_403515.main := by
  refine ⟨fun G A _ a => ?_, fun ω hω f => ?_⟩
  · refine ⟨{ toFun := fun F => ⟨fun x => F (Quotient.mk _ x), fun n x => congrArg F
                (Quotient.sound (QuotientGroup.rightRel_apply.mpr (by
                  rw [mul_inv_rev, mul_inv_cancel_left]
                  exact Subgroup.mem_zpowers_iff.mpr ⟨-n, zpow_neg a n⟩)))⟩
              invFun := fun f => Quotient.lift f.1 (fun x y h => by
                obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (QuotientGroup.rightRel_apply.mp h)
                rw [show y = a ^ k * x by rw [hk, inv_mul_cancel_right]]
                exact (f.2 k x).symm)
              left_inv := fun F => funext fun q => Quotient.inductionOn q fun _ => rfl
              right_inv := fun f => Subtype.ext rfl }, fun _ _ => rfl⟩
  · constructor
    · intro h t
      have e : Real.exp (t + Real.log ω) = ω ^ (1 : ℤ) * Real.exp t := by
        rw [Real.exp_add, Real.exp_log hω, zpow_one, mul_comm]
      have h2 : (⟨Real.exp (t + Real.log ω), Real.exp_pos _⟩ : {x : ℝ // 0 < x}) =
          ⟨ω ^ (1 : ℤ) * Real.exp t, mul_pos (zpow_pos hω 1) (Real.exp_pos t)⟩ := Subtype.ext e
      exact (congrArg f h2).trans (h 1 ⟨Real.exp t, Real.exp_pos t⟩)
    · intro h n x
      have h4 := (h.int_mul n) (Real.log x.1)
      have e : Real.exp (Real.log x.1 + n * Real.log ω) = ω ^ n * x.1 := by
        rw [Real.exp_add, Real.exp_log x.2, mul_comm (n : ℝ), ← Real.rpow_def_of_pos hω,
          Real.rpow_intCast, mul_comm]
      have h2 : (⟨ω ^ n * x.1, mul_pos (zpow_pos hω n) x.2⟩ : {x : ℝ // 0 < x}) =
          ⟨Real.exp (Real.log x.1 + n * Real.log ω), Real.exp_pos _⟩ := Subtype.ext e.symm
      have h3 : (⟨Real.exp (Real.log x.1), Real.exp_pos _⟩ : {x : ℝ // 0 < x}) = x :=
        Subtype.ext (Real.exp_log x.2)
      exact (congrArg f h2).trans (h4.trans (congrArg f h3))
