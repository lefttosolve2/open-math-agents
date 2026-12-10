import OMAStatements.S_mo_198233
import Mathlib

-- Problem: mo-198233
-- Upstream: https://mathoverflow.net/questions/198233
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux_mo_198233
open Polynomial IsLocalRing

theorem key {A : Type} [CommRing A] [IsLocalRing A]
    (hsep : ∀ x : A, (∀ n : ℕ, x ∈ maximalIdeal A ^ n) → x = 0) (g : A[X]) (r : A)
    (u : PowerSeries A) (hr : r ∈ maximalIdeal A)
    (h : coeToPowerSeries.ringHom g = coeToPowerSeries.ringHom (R := A) (X - C r) * u) :
    g.eval r = 0 := by
  set c := g.eval r with hcdef
  set q := g /ₘ (X - C r) with hq
  have hdiv : g = C c + (X - C r) * q := by
    rw [hcdef, ← modByMonic_X_sub_C_eq_C_eval, hq]
    exact (modByMonic_add_div g (X - C r)).symm
  set w : PowerSeries A := u - coeToPowerSeries.ringHom q with hwdef
  have hw : (PowerSeries.X - PowerSeries.C r) * w = PowerSeries.C c := by
    have h' := h
    rw [hdiv] at h'
    simp only [map_add, map_mul, map_sub, coeToPowerSeries.ringHom_apply, coe_X, coe_C] at h'
    rw [hwdef]
    simp only [coeToPowerSeries.ringHom_apply]
    linear_combination -h'
  have hc0 := congrArg (PowerSeries.coeff 0) hw
  simp only [sub_mul, map_sub, PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_C, if_true] at hc0
  have hck : ∀ k : ℕ, PowerSeries.coeff k w = r * PowerSeries.coeff (k + 1) w := by
    intro k
    have := congrArg (PowerSeries.coeff (k + 1)) hw
    simp only [sub_mul, map_sub, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_C, Nat.add_one_ne_zero, if_false] at this
    linear_combination this
  have hpow : ∀ k : ℕ, PowerSeries.coeff 0 w = r ^ k * PowerSeries.coeff k w := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [ih, hck k]; ring
  have hw0 : PowerSeries.coeff 0 w = 0 := by
    apply hsep
    intro n
    rw [hpow n]
    exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hr n)
  rw [hw0] at hc0
  linear_combination -hc0

end OMA.Aux_mo_198233

theorem OMA.solution : type_of% @OMA.S_mo_198233.main := by
  open OMA.S_mo_198233 OMA.Aux_mo_198233 Polynomial IsLocalRing in
  refine ⟨?_, ?_, ?_⟩
  · intro A _ _ _ f g hg
    exact ⟨f.exists_isWeierstrassDivision hg, PowerSeries.exists_isWeierstrassFactorization hg⟩
  · intro A _ _ hsep hfac
    refine ⟨fun f _ a₀ h₁ h₂ => ?_⟩
    set g := f.comp (X + C a₀) with hg
    have hg0 : g.coeff 0 ∈ maximalIdeal A := by
      rw [coeff_zero_eq_eval_zero, hg, eval_comp]
      simpa using h₁
    have hg1 : IsUnit (g.coeff 1) := by
      have e : g.coeff 1 = (derivative g).eval 0 := by
        rw [← coeff_zero_eq_eval_zero, coeff_derivative]
        simp
      rw [e, hg, derivative_comp]
      simpa using h₂
    obtain ⟨r, u, hr, hu⟩ := hfac g hg0 hg1
    have hroot := key hsep g r u hr hu
    refine ⟨r + a₀, ?_, by simpa using hr⟩
    rw [hg, eval_comp] at hroot
    simpa [IsRoot] using hroot
  · have hp : (Ideal.span ({(5 : ℤ)} : Set ℤ)).IsPrime :=
      (Ideal.span_singleton_prime (by norm_num)).mpr (Int.prime_iff_natAbs_prime.mpr (by norm_num))
    refine ⟨hp, ?_⟩
    set P := Ideal.span ({(5 : ℤ)} : Set ℤ) with hPdef
    set A := Localization.AtPrime P
    have h5 : (5 : A) ∈ maximalIdeal A := by
      rw [← Localization.AtPrime.map_eq_maximalIdeal]
      have : (5 : A) = algebraMap ℤ A 5 := (map_ofNat _ 5).symm
      rw [this]
      exact Ideal.mem_map_of_mem _ (Ideal.mem_span_singleton_self 5)
    have h4 : IsUnit (4 : A) := by
      have : (4 : A) = algebraMap ℤ A 4 := (map_ofNat _ 4).symm
      rw [this]
      refine IsLocalization.map_units A (⟨4, ?_⟩ : P.primeCompl)
      show (4 : ℤ) ∉ P
      rw [hPdef, Ideal.mem_span_singleton]
      decide
    refine ⟨by simpa using h5, by simpa using h4, ?_⟩
    rintro ⟨r, u, hr, hu⟩
    have hsep : ∀ x : A, (∀ n : ℕ, x ∈ maximalIdeal A ^ n) → x = 0 := by
      intro x hx
      have hne : maximalIdeal A ≠ ⊤ := Ideal.IsMaximal.ne_top inferInstance
      have := Ideal.iInf_pow_eq_bot_of_isLocalRing (maximalIdeal A) hne
      rw [← Ideal.mem_bot, ← this, Ideal.mem_iInf]
      exact hx
    have hroot := key hsep _ r u hr hu
    simp only [eval_add, eval_pow, eval_X, eval_mul, eval_C] at hroot
    obtain ⟨⟨a, s⟩, hrs⟩ := IsLocalization.mk'_surjective P.primeCompl r
    dsimp only at hrs
    subst hrs
    have hle : P.primeCompl ≤ nonZeroDivisors ℤ := by
      intro x hx
      apply mem_nonZeroDivisors_of_ne_zero
      rintro rfl
      exact hx P.zero_mem
    have hs : (s : ℤ) ≠ 0 := by
      intro h0
      exact s.2 (by rw [h0]; exact P.zero_mem)
    have hspec := IsLocalization.mk'_spec A a s
    have e : algebraMap ℤ A (a ^ 2 + 4 * a * s + 5 * s ^ 2) = 0 := by
      have : algebraMap ℤ A (a ^ 2 + 4 * a * s + 5 * s ^ 2) =
          (algebraMap ℤ A s) ^ 2 *
            ((IsLocalization.mk' A a s) ^ 2 + 4 * IsLocalization.mk' A a s + 5) := by
        simp only [map_add, map_mul, map_pow, map_ofNat]
        rw [← hspec]
        ring
      rw [this, hroot, mul_zero]
    rw [IsLocalization.to_map_eq_zero_iff A hle] at e
    nlinarith [sq_nonneg (a + 2 * (s : ℤ)), sq_pos_of_ne_zero hs]
