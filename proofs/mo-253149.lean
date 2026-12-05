import OMAStatements.S_mo_253149
import Mathlib
open LaurentPolynomial
private lemma mono (f : LaurentPolynomial ℂ) (hf : IsUnit f) : ∃ a : ℂ, ∃ n : ℤ, f = C a * T n := by
  obtain ⟨u, rfl⟩ := hf
  obtain ⟨m,p,hp⟩ := exists_T_pow (u.val)
  obtain ⟨n,q,hq⟩ := exists_T_pow (↑u⁻¹ : LaurentPolynomial ℂ)
  have h : p*q = Polynomial.X^(m+n) := by
    apply Polynomial.toLaurent_injective
    simp only [map_mul, hp, hq, map_pow, Polynomial.toLaurent_X, T_pow, mul_one, Nat.cast_add, T_add]
    have hu := u.val_inv
    linear_combination (T (m:ℤ) * T (n:ℤ)) * hu
  have hd : p ∣ Polynomial.X^(m+n) := ⟨q,h.symm⟩
  obtain ⟨k, hk, hass⟩ := (dvd_prime_pow (Polynomial.prime_X (R := ℂ)) _).mp hd
  obtain ⟨v, hv⟩ := hass.symm
  obtain ⟨a, ha⟩ := Polynomial.isUnit_iff.mp v.isUnit
  refine ⟨a, (k:ℤ)-m, ?_⟩
  apply mul_right_cancel₀ (isUnit_T (R := ℂ) (m:ℤ)).ne_zero
  rw [← hp, ← hv, ← ha.2, map_mul, map_pow, Polynomial.toLaurent_X, T_pow, mul_one, Polynomial.toLaurent_C, mul_assoc, ← T_add, sub_add_cancel, mul_comm]

theorem OMA.solution : type_of% @OMA.S_mo_253149.main := by
  constructor
  · refine ⟨T 1, isUnit_T _, fun c h => ?_⟩
    have := congrArg (fun f : LaurentPolynomial ℂ => f.coeff 1) h
    simpa [T_apply,C_apply] using this
  · intro f hf ⟨c,hc,h⟩
    obtain ⟨a,n,rfl⟩ := mono f hf
    have ha : a ≠ 0 := by rintro rfl; simp at hf
    rw [map_mul, invert_C, invert_T, ← mul_assoc, ← map_mul, ← single_eq_C_mul_T, ← single_eq_C_mul_T] at h
    have hh := congrArg (fun f : LaurentPolynomial ℂ => f.coeff (-n)) h
    by_cases hn : n = -n
    · have : n = 0 := by omega
      exact ⟨a,ha,by simp [this]⟩
    · change (Finsupp.single (-n) a : ℤ →₀ ℂ) (-n) = (Finsupp.single n (c*a) : ℤ →₀ ℂ) (-n) at hh
      simp [Finsupp.single_apply,hn] at hh
      contradiction
