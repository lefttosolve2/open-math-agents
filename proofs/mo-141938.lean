import OMAStatements.S_mo_141938

open OMA.S_mo_141938

namespace OMA.P_mo_141938
open Polynomial

theorem compH (K : Type*) [Field K] (i j : ℕ) : (delta K i).comp (hasseDeriv j) =
    ((i+j).choose j : K) • delta K (i+j) := by
  apply LinearMap.ext
  intro f
  simp only [LinearMap.comp_apply, delta, lcoeff_apply, hasseDeriv_coeff, LinearMap.smul_apply,
    smul_eq_mul]

theorem compH0 (K : Type*) [Field K] (i : ℕ) :
    (delta K 0).comp (hasseDeriv i) = delta K i := by
  rw [compH]
  simp

end OMA.P_mo_141938

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_141938.main := by
  intro K _ p hp _
  refine ⟨?_, OMA.P_mo_141938.compH K, ?_, ?_, ?_⟩
  · intro N u
    simp only [OMA.P_mo_141938.compH0]
    constructor
    · intro h
      refine ⟨fun i => u (X ^ i), ?_⟩
      apply Polynomial.lhom_ext'
      intro n
      apply LinearMap.ext
      intro c
      simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply, delta,
        lcoeff_apply, coeff_monomial, smul_eq_mul]
      by_cases hn : n < N + 1
      · rw [Finset.sum_eq_single n]
        · simp only [if_true]
          rw [← C_mul_X_pow_eq_monomial, ← smul_eq_C_mul, LinearMap.map_smul, smul_eq_mul,
            mul_comm]
        · intro b _ hb
          simp [Ne.symm hb]
        · intro hn'
          exact absurd (Finset.mem_range.mpr hn) hn'
      · rw [Finset.sum_eq_zero]
        · apply h
          rw [← C_mul_X_pow_eq_monomial]
          exact Dvd.dvd.mul_left (pow_dvd_pow X (by omega)) _
        · intro b hb
          have : n ≠ b := by
            intro e; subst e; exact hn (Finset.mem_range.mp hb)
          simp [this]
    · rintro ⟨a, rfl⟩ f ⟨g, rfl⟩
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, delta, lcoeff_apply,
        coeff_X_pow_mul', smul_eq_mul]
      apply Finset.sum_eq_zero
      intro i hi
      have : ¬ N + 1 ≤ i := by have := Finset.mem_range.mp hi; omega
      simp [this]
  · apply LinearMap.ext
    intro f
    simp only [LinearMap.comp_apply, delta, lcoeff_apply, coeff_derivative,
      LinearMap.zero_apply]
    have h1 : p - 1 + 1 = p := Nat.sub_add_cancel hp.out.one_lt.le
    have h2 : ((p - 1 : ℕ) : K) + 1 = 0 := by
      rw [← Nat.cast_succ, Nat.succ_eq_add_one, h1, CharP.cast_eq_zero]
    rw [h2, mul_zero]
  · exact OMA.P_mo_141938.compH0 K p
  · intro h
    have := LinearMap.congr_fun h (X ^ p)
    simp [delta] at this
