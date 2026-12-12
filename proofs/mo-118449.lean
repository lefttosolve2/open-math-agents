import OMAStatements.S_mo_118449
import Mathlib

/-!
The custom integer power agrees with the group power, so the tame symbol identities are
computations in a commutative group. The conic splits iff alpha is a square by comparing
coefficients; 2 q^2 = p^2 is excluded by the irrationality of the square root of two; the
remaining parts are ring identities and a short invariance argument.
-/

open OMA.S_mo_118449 in
theorem OMA.solution : type_of% @OMA.S_mo_118449.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro U Kstar _ _ ρ eps hρ _
    have hn : ∀ (g : Kstar) (n : ℕ), npowG g n = g ^ n := by
      intro g n
      induction n with
      | zero => exact (pow_zero g).symm
      | succ n ih =>
        show npowG g n * g = g ^ (n + 1)
        rw [ih, pow_succ]
    have hz : ∀ (g : Kstar) (n : ℤ), zpowG g n = g ^ n := by
      intro g n
      cases n with
      | ofNat n =>
        show npowG g n = g ^ (Int.ofNat n)
        rw [hn]
        exact (zpow_natCast g n).symm
      | negSucc n =>
        show (npowG g (n + 1))⁻¹ = g ^ (Int.negSucc n)
        rw [hn, zpow_negSucc]
    have hT : ∀ u : U, tameSymbol ρ eps (u, 0) (1, 1) = ρ u := by
      intro u
      simp [tameSymbol, hz]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro ⟨u1, m1⟩ ⟨u2, m2⟩ ⟨w, n⟩
      simp only [tameSymbol, hz]
      rw [hρ, add_mul, neg_add, zpow_add, zpow_add, mul_zpow]
      simp only [mul_left_comm, mul_assoc]
    · rintro ⟨u, m⟩ ⟨w1, n1⟩ ⟨w2, n2⟩
      simp only [tameSymbol, hz]
      rw [hρ, mul_add, zpow_add, zpow_add, mul_zpow]
      simp only [mul_left_comm, mul_assoc]
    · rintro ⟨u, m⟩ ⟨w, n⟩
      simp only [sameModSq, tameSymbol, hz]
      refine ⟨ρ u ^ n * ρ w ^ (-m), ?_⟩
      have hP : ρ u ^ (-n) * ρ u ^ n = 1 := by rw [← zpow_add, neg_add_cancel, zpow_zero]
      have hQ : ρ w ^ m * ρ w ^ (-m) = 1 := by rw [← zpow_add, add_neg_cancel, zpow_zero]
      have e : eps ^ (n * m) * ρ w ^ m * ρ u ^ (-n)
            * (ρ u ^ n * ρ w ^ (-m) * (ρ u ^ n * ρ w ^ (-m)))
          = eps ^ (n * m) * (ρ u ^ (-n) * ρ u ^ n) * ρ u ^ n
            * ((ρ w ^ m * ρ w ^ (-m)) * ρ w ^ (-m)) := by ac_rfl
      rw [e, hP, hQ, mul_one, one_mul, mul_comm n m]
    · intro u w
      simp [tameSymbol, hz]
    · rintro ⟨u, m⟩
      simp only [tameSymbol, hz]
      rw [mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, mul_one]
    · rintro ⟨u, m⟩ ⟨w, n⟩ ⟨v, k⟩
      simp only [sameModSq, tameSymbol, hz]
      refine ⟨eps ^ (k * n) * ρ v ^ n * ρ w ^ (-k), ?_⟩
      have e1 : (m + 2 * k) * n = m * n + (k * n + k * n) := by ring
      have e2 : -(m + 2 * k) = -m + (-k + -k) := by ring
      rw [hρ, hρ, mul_zpow, mul_zpow, e1, e2, zpow_add, zpow_add, zpow_add, zpow_add]
      simp only [mul_comm, mul_left_comm, mul_assoc]
    · intro u
      refine ⟨hT u, ?_⟩
      rw [hT u]
      show (∃ r : Kstar, ρ u = 1 * (r * r)) ↔ ∃ r : Kstar, r * r = ρ u
      constructor
      · rintro ⟨r, hr⟩
        exact ⟨r, by rw [hr, one_mul]⟩
      · rintro ⟨r, hr⟩
        exact ⟨r, by rw [one_mul, hr]⟩
    · intro u m
      simp only [sameModSq, tameSymbol, hz]
      refine ⟨ρ u ^ m, ?_⟩
      rw [zero_mul, neg_zero, zpow_zero, zpow_zero, one_mul, one_mul, mul_one, two_mul, zpow_add]
  · intro κ _ h2 α hα
    constructor
    · rintro ⟨a1, b1, a2, b2, _, hf⟩
      have h10 := hf 1 0
      have h01 := hf 0 1
      have h11 := hf 1 1
      refine ⟨a2 * b1, ?_⟩
      linear_combination (a2 * b1) * (h11 - h10 - h01) - (b1 * b2) * h10 - h01
    · rintro ⟨r, hr⟩
      refine ⟨1, -r, 1, r, ?_, ?_⟩
      · intro h
        have h3 : (2 : κ) * r = 0 := by linear_combination h
        rcases mul_eq_zero.mp h3 with h' | h'
        · exact h2 h'
        · apply hα
          rw [← hr, h', mul_zero]
      · intro x y
        rw [← hr]
        ring
  · intro p q hq h
    have hq' : (q : ℚ) ≠ 0 := by exact_mod_cast hq
    have hpq : (p : ℚ) * p = 2 * (q * q) := by exact_mod_cast h.symm
    have hxq : |(p : ℚ) / q| ^ 2 = 2 := by
      rw [sq_abs, div_pow, div_eq_iff (pow_ne_zero 2 hq')]
      linear_combination hpq
    have hsq : ((|(p : ℚ) / q| : ℚ) : ℝ) ^ 2 = 2 := by exact_mod_cast hxq
    have h0 : (0 : ℝ) ≤ ((|(p : ℚ) / q| : ℚ) : ℝ) := by exact_mod_cast abs_nonneg ((p : ℚ) / q)
    have hx : √2 = ((|(p : ℚ) / q| : ℚ) : ℝ) := by
      rw [← Real.sqrt_sq h0, hsq]
    exact irrational_sqrt_two ⟨|(p : ℚ) / q|, hx.symm⟩
  · intro R _ ϖ r
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro u y z
      ring
    · intro hnzd u y z
      constructor
      · intro h
        have h3 : ϖ * (u * (ϖ * u + 2 * r * y) - z * z) = 0 := by linear_combination h
        exact sub_eq_zero.mp (hnzd _ h3)
      · intro h
        linear_combination ϖ * h
    · simp only [mat3Det]
      ring
    · intro α m x y z p
      constructor
      · have e : p * p * (z * z) = p * z * (p * z) := by ring
        rw [e]
      · simp only [mat3Det]
        ring
  · refine ⟨?_, ?_, ?_⟩
    · intro E τ γ _ _ ⟨e, k, hk⟩ ⟨S, hS1, hS2⟩
      have hit : ∀ j : ℕ, S (iter γ j e) ↔ S e := by
        intro j
        induction j with
        | zero => exact Iff.rfl
        | succ j ih =>
          show S (γ (iter γ j e)) ↔ S e
          exact (hS2 _).trans ih
      have h1 := hit k
      rw [hk] at h1
      have h3 := hS1 e
      by_cases hs : S e
      · exact (h3.mp hs) (h1.mpr hs)
      · exact hs (h3.mpr (fun h => hs (h1.mp h)))
    · rintro ⟨S, hS1, hS2⟩
      have a : S true ↔ ¬ S false := hS1 true
      have b : S false ↔ S true := hS2 true
      by_cases hs : S true
      · exact (a.mp hs) (b.mpr hs)
      · exact hs (a.mpr (fun h => hs (b.mp h)))
    · refine ⟨fun b => b = true, fun b => ?_, fun b => Iff.rfl⟩
      cases b <;> simp
