import OMAStatements.S_mo_134600
import Mathlib

open OMA.S_mo_134600 in
theorem OMA.solution : type_of% @OMA.S_mo_134600.main := by
  intro xi s hs0 hs1 hwd hwd1 hw hw1 D N hD
  set f : ℂ → ℂ := fun z => if xi then z * (z - 1) / 2 else 1 with hf
  have hwdef : ∀ z, weight xi z = f z * Complex.Gammaℝ z := fun z => rfl
  have hLdef : ∀ z, completed xi z = f z * completedRiemannZeta z := fun z => rfl
  have hsym : ∀ z, completed xi (1 - z) = completed xi z := by
    intro z
    rw [hLdef, hLdef, completedRiemannZeta_one_sub]
    congr 1
    simp only [hf]
    split_ifs <;> ring
  -- local identity completed = weight * zeta
  have hloc : ∀ t : ℂ, t ≠ 0 → DifferentiableAt ℂ (weight xi) t → weight xi t ≠ 0 →
      completed xi =ᶠ[nhds t] (fun z => weight xi z * riemannZeta z) := by
    intro t ht hd hwt
    have h1 : ∀ᶠ z in nhds t, weight xi z ≠ 0 :=
      hd.continuousAt.eventually_ne hwt
    have h2 : ∀ᶠ z in nhds t, z ≠ 0 := isOpen_ne.mem_nhds ht
    filter_upwards [h1, h2] with z hz1 hz2
    have hG : Complex.Gammaℝ z ≠ 0 := by
      intro h; apply hz1; rw [hwdef, h, mul_zero]
    rw [hLdef, hwdef, riemannZeta_def_of_ne_zero hz2]
    field_simp
  have hs1' : (1 - s) ≠ 0 := sub_ne_zero.mpr (Ne.symm hs1)
  have hs0' : (1 - s) ≠ 1 := by intro h; apply hs0; linear_combination -h
  have hz1 : DifferentiableAt ℂ riemannZeta s := differentiableAt_riemannZeta hs1
  have hz2 : DifferentiableAt ℂ riemannZeta (1 - s) := differentiableAt_riemannZeta hs0'
  have e1 := hloc s hs0 hwd hw
  have e2 := hloc (1 - s) hs1' hwd1 hw1
  have hv1 : completed xi s = weight xi s * riemannZeta s := e1.eq_of_nhds
  have hv2 : completed xi (1 - s) = weight xi (1 - s) * riemannZeta (1 - s) := e2.eq_of_nhds
  have hd1 : deriv (completed xi) s =
      deriv (weight xi) s * riemannZeta s + weight xi s * deriv riemannZeta s := by
    rw [e1.deriv_eq]; exact (hwd.hasDerivAt.mul hz1.hasDerivAt).deriv
  have hd2 : deriv (completed xi) (1 - s) =
      deriv (weight xi) (1 - s) * riemannZeta (1 - s) +
        weight xi (1 - s) * deriv riemannZeta (1 - s) := by
    rw [e2.deriv_eq]; exact (hwd1.hasDerivAt.mul hz2.hasDerivAt).deriv
  have hdsym : deriv (completed xi) s = - deriv (completed xi) (1 - s) := by
    have : completed xi = fun z => completed xi (1 - z) := funext fun z => (hsym z).symm
    conv_lhs => rw [this]
    rw [deriv_comp_const_sub]
  set L := completed xi s with hL
  have hzs : riemannZeta s = L / weight xi s := by
    rw [hv1]; field_simp
  have hzs' : riemannZeta (1 - s) = L / weight xi (1 - s) := by
    rw [← hsym s] at hL
    rw [hL, hv2]; field_simp
  have key : L * D + N = 0 := by
    have := hdsym
    rw [hd1, hd2, hzs, hzs'] at this
    simp only [D, N]
    linear_combination this
  constructor
  · field_simp
    linear_combination key
  · constructor
    · intro h0
      rw [h0] at key
      linear_combination key
    · intro h0
      rw [h0] at key
      have : L * D = 0 := by linear_combination key
      exact (mul_eq_zero.mp this).resolve_right hD
