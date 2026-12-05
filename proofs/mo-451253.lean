import OMAStatements.S_mo_451253
import Mathlib
open OMA.S_mo_451253
open scoped BigOperators
theorem OMA.solution : type_of% @OMA.S_mo_451253.main := by
 intro n m p r hn hr ψ hψ a b K H q hK hD U hU x₀ hx₀ hnz hli
 have hdep : ¬ LinearIndependent ℝ q := by
  intro h
  have hh := h.fintype_card_le_finrank
  simp at hh
  omega
 rw [Fintype.linearIndependent_iff] at hdep
 push_neg at hdep
 obtain ⟨c, hc, i, hi⟩ := hdep
 refine ⟨c, ?_, ?_⟩
 · by_contra! hall
   apply hi
   apply (Fintype.linearIndependent_iff.mp hli) c _ i
   funext x
   have he := Real.exp_injective (hall x.1 x.2)
   simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib, sub_eq_zero] using he
 · intro x hx
   have hψ' (j : Fin m) : DifferentiableAt ℝ (ψ j) x := (hψ j 1).differentiable (by norm_num) |>.differentiableAt
   have hg (i : Fin p) : DifferentiableAt ℝ (factor ψ (b i)) x := by
    unfold factor
    fun_prop
   have hd (i : Fin p) := ((hg i).hasFDerivAt.log (hnz i x hx)).const_mul (c i)
   have hs := (HasFDerivAt.sum (u := Finset.univ) (fun i _ => hd i)).exp
   simp only [Finset.sum_apply] at hs
   unfold integral
   rw [hs.fderiv]
   simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, ContinuousLinearMap.sum_apply]
   suffices hh : (∑ i, c i * ((factor ψ (b i) x)⁻¹ * (fderiv ℝ (factor ψ (b i)) x (field ψ a x)))) = 0 by simp [hh]
   calc
    _ = ∑ i, c i * K i x := by
      apply Finset.sum_congr rfl
      intro j _
      rw [hD]
      field_simp [hnz j x hx]
    _ = ∑ j, (∑ i, c i * q i j) * H j x := by
      simp_rw [hK, Finset.mul_sum, ← mul_assoc]
      rw [Finset.sum_comm]
      simp_rw [Finset.sum_mul]
    _ = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      have hh := congrFun hc j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hh
      rw [hh, zero_mul]
