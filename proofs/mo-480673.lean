import OMAStatements.S_mo_480673
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open Complex MeasureTheory Finset
open scoped ComplexConjugate

namespace OMA.X_mo_480673

private noncomputable def freq (k : ℤ) (x : ℝ) : ℂ :=
  Complex.exp (2*(Real.pi:ℂ)*I*(k:ℂ)*(x:ℂ))

private theorem cont_freq (k : ℤ) : Continuous (freq k) := by
  unfold freq
  fun_prop

private theorem int_freq (k : ℤ) :
    (∫ x in (0:ℝ)..1, freq k x) = if k=0 then 1 else 0 := by
  by_cases h : k=0
  · simp [freq,h]
  · rw [if_neg h]
    unfold freq
    have hpi : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hk : (k:ℂ) ≠ 0 := by exact_mod_cast h
    have hc : (2*(Real.pi:ℂ)*I*(k:ℂ)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hpi) I_ne_zero) hk
    rw [integral_exp_mul_complex hc]
    have hp : Complex.exp (2*(Real.pi:ℂ)*I*(k:ℂ)) = 1 := by
      simpa only [mul_comm (k:ℂ)] using Complex.exp_int_mul_two_pi_mul_I k
    simp [hp]

private noncomputable def term (i : ℕ) (x : ℝ) : ℂ :=
  Complex.exp (2*(Real.pi:ℂ)*I*(((2:ℝ)^i*x:ℝ):ℂ))

private theorem pair_term (i j : ℕ) (x : ℝ) :
    conj (term i x) * term j x = freq ((2:ℤ)^j-(2:ℤ)^i) x := by
  unfold term freq
  rw [← exp_conj,← exp_add]
  congr 1
  simp only [map_mul,map_ofNat,conj_ofReal,conj_I]
  push_cast
  ring

private theorem int_pair (i j : ℕ) :
    (∫ x in (0:ℝ)..1, freq ((2:ℤ)^j-(2:ℤ)^i) x) = if i=j then 1 else 0 := by
  rw [int_freq]
  have hp : (2:ℤ)^j = (2:ℤ)^i ↔ i=j :=
    ⟨fun h => ((pow_right_strictMono₀ (by norm_num : (1:ℤ)<2)).injective h).symm,
      fun h => by rw [h]⟩
  simp only [sub_eq_zero,hp]

end OMA.X_mo_480673

open OMA.X_mo_480673

theorem OMA.solution : type_of% @OMA.S_mo_480673.main := by
  intro N
  let S := range (N+1)
  change (∫ x in (0:ℝ)..1, ‖∑ i ∈ S, term i x‖^2) = (N:ℝ)+1
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal]
  have hExpand (x : ℝ) : (↑(‖∑ i ∈ S, term i x‖^2) : ℂ) =
      ∑ i ∈ S, ∑ j ∈ S, freq ((2:ℤ)^j-(2:ℤ)^i) x := by
    rw [← normSq_eq_norm_sq,normSq_eq_conj_mul_self,map_sum,sum_mul]
    simp_rw [mul_sum,pair_term]
  simp_rw [hExpand]
  have hcont (i : ℕ) : Continuous (fun x : ℝ =>
      ∑ j ∈ S, freq ((2:ℤ)^j-(2:ℤ)^i) x) :=
    continuous_finsetSum _ (fun _ _ => cont_freq _)
  rw [intervalIntegral.integral_finsetSum (fun i _ => (hcont i).intervalIntegrable _ _)]
  simp_rw [intervalIntegral.integral_finsetSum (fun _ _ => (cont_freq _).intervalIntegrable _ _),
    int_pair]
  have hsum (i : ℕ) (hi : i ∈ S) : (∑ j ∈ S, if i=j then (1:ℂ) else 0) = 1 := by
    simp [eq_comm,hi]
  rw [Finset.sum_congr rfl hsum]
  simp [S]
