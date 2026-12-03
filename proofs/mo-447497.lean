import OMAStatements.S_mo_447497
import Mathlib

namespace OMA.X_mo_447497

open OMA.S_mo_447497 Complex
open scoped Real

lemma f0_ne {n : ℕ} {f : ℕ → ℂ → ℂ} (hf : IsEndomorphism n f) (z : ℂ) (hz : z ≠ 0) :
    f 0 z ≠ 0 := by
  intro h0
  have := hf.2.2.2.1 z z⁻¹ hz (inv_ne_zero hz)
  rw [mul_inv_cancel₀ hz, hf.2.1, h0, zero_mul] at this
  exact one_ne_zero this

lemma additive_zero (h : ℂ → ℂ) (hd : ∀ z, z ≠ 0 → DifferentiableAt ℂ h z)
    (hadd : ∀ z w, z ≠ 0 → w ≠ 0 → h (z * w) = h z + h w) : ∀ z, z ≠ 0 → h z = 0 := by
  have h1 : h 1 = 0 := by
    have := hadd 1 1 one_ne_zero one_ne_zero
    rw [mul_one] at this
    linear_combination -this
  let φ : ℂ → ℂ := fun t => h (exp t)
  have hφd : Differentiable ℂ φ := fun t =>
    (hd _ (exp_ne_zero t)).comp t (differentiableAt_exp)
  have hφadd : ∀ s t, φ (s + t) = φ s + φ t := fun s t => by
    simp only [φ, exp_add]
    exact hadd _ _ (exp_ne_zero _) (exp_ne_zero _)
  set c := deriv φ 0 with hc
  have hder : ∀ t, deriv φ t = c := by
    intro t
    have heq : φ = fun u => φ t + φ (u - t) := by
      funext u
      rw [← hφadd]
      congr 1
      ring
    have h2 : deriv (fun u => φ t + φ (u - t)) t = deriv φ 0 := by
      rw [deriv_const_add, deriv_comp_sub_const, sub_self]
    calc deriv φ t = deriv (fun u => φ t + φ (u - t)) t := by rw [← heq]
      _ = c := h2
  let ψ : ℂ → ℂ := fun u => φ u - c * u
  have hψd : Differentiable ℂ ψ := hφd.sub (by fun_prop)
  have hψ' : ∀ u, deriv ψ u = 0 := by
    intro u
    have : deriv ψ u = deriv φ u - c := by
      have hd2 := ((hφd u).hasDerivAt.sub ((hasDerivAt_id' u).const_mul c)).deriv
      rw [mul_one] at hd2
      exact hd2
    rw [this, hder, sub_self]
  have hlin : ∀ u, φ u = c * u := by
    intro u
    have := is_const_of_deriv_eq_zero hψd hψ' u 0
    simp only [ψ, φ, exp_zero, h1, mul_zero, sub_zero] at this
    linear_combination this
  have hc0 : c = 0 := by
    have := hlin (2 * π * I)
    simp only [φ, exp_two_pi_mul_I, h1] at this
    have hne : (2 * π * I : ℂ) ≠ 0 := two_pi_I_ne_zero
    exact (mul_eq_zero.1 this.symm).resolve_right hne
  intro z hz
  have := hlin (log z)
  simp only [φ, exp_log hz, hc0, zero_mul] at this
  exact this

end OMA.X_mo_447497

open OMA.S_mo_447497 OMA.X_mo_447497 in
theorem OMA.solution : type_of% @OMA.S_mo_447497.main := by
  intro n f g hf hg h0 k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro hk
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · exact h0
  · let d : ℂ → ℂ := fun z => f k z - g k z
    have hsum : ∀ z w : ℂ, z ≠ 0 → w ≠ 0 →
        ∑ j ∈ Finset.Ioo 0 k, f j z * f (k - j) w = ∑ j ∈ Finset.Ioo 0 k, g j z * g (k - j) w := by
      intro z w hz hw
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_Ioo] at hj
      rw [ih j hj.2 (by omega) z hz, ih (k - j) (by omega) (by omega) w hw]
    have hdmul : ∀ z w : ℂ, z ≠ 0 → w ≠ 0 → d (z * w) = f 0 z * d w + d z * f 0 w := by
      intro z w hz hw
      have e1 := hf.2.2.2.2 k hkpos hk z w hz hw
      have e2 := hg.2.2.2.2 k hkpos hk z w hz hw
      simp only [d]
      rw [e1, e2, hsum z w hz hw, ← h0 z hz, ← h0 w hw]
      ring
    let hh : ℂ → ℂ := fun z => d z / f 0 z
    have hdiff : ∀ z, z ≠ 0 → DifferentiableAt ℂ hh z := by
      intro z hz
      have a1 := (hf.1 k hk z hz).differentiableAt
      have a2 := (hg.1 k hk z hz).differentiableAt
      have a0 := (hf.1 0 (Nat.zero_le _) z hz).differentiableAt
      exact (a1.sub a2).div a0 (f0_ne hf z hz)
    have hadd : ∀ z w, z ≠ 0 → w ≠ 0 → hh (z * w) = hh z + hh w := by
      intro z w hz hw
      have nz := f0_ne hf z hz
      have nw := f0_ne hf w hw
      simp only [hh]
      rw [hdmul z w hz hw, hf.2.2.2.1 z w hz hw]
      field_simp
      ring
    intro z hz
    have hz0 := additive_zero hh hdiff hadd z hz
    simp only [hh, div_eq_zero_iff] at hz0
    rcases hz0 with h | h
    · exact sub_eq_zero.1 h
    · exact absurd h (f0_ne hf z hz)
