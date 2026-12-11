-- Upstream: statements/mo-118449.lean (declaration OMA.S_mo_118449.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_118449
import Mathlib

open OMA.S_mo_118449

theorem OMA.solution : type_of% @OMA.S_mo_118449.main := by
  have hn : ∀ {G : Type} [Group G] (g : G) (n : ℕ), npowG g n = g ^ n := by
    intro G _ g n
    induction n with
    | zero => rw [npowG, pow_zero]
    | succ n ih => rw [npowG, ih, pow_succ]
  have hz : ∀ {G : Type} [Group G] (g : G) (n : ℤ), zpowG g n = g ^ n := by
    intro G _ g n
    cases n with
    | ofNat n => simp [zpowG, hn]
    | negSucc n => simp [zpowG, hn, zpow_negSucc]
  have key : ∀ {K : Type} [CommGroup K] (x y : K), x = y ↔ Additive.ofMul x = Additive.ofMul y :=
    fun x y => Additive.ofMul.injective.eq_iff.symm
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro U K _ _ ρ eps hρ heps
    have h1 : ρ 1 = 1 := by
      have := hρ 1 1
      rw [mul_one] at this
      exact left_eq_mul.mp this
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro a₁ a₂ b
      rw [key]
      simp only [tameSymbol, hz, hρ, ofMul_mul, ofMul_zpow]
      module
    · intro a b₁ b₂
      rw [key]
      simp only [tameSymbol, hz, hρ, ofMul_mul, ofMul_zpow]
      module
    · intro a b
      refine ⟨ρ a.1 ^ b.2 * ρ b.1 ^ (-a.2), ?_⟩
      rw [key]
      simp only [tameSymbol, hz, ofMul_mul, ofMul_zpow]
      module
    · intro u w
      simp [tameSymbol, hz]
    · intro a
      rw [key]
      simp only [tameSymbol, hz, ofMul_mul, ofMul_zpow]
      module
    · intro a b c
      refine ⟨eps ^ (c.2 * b.2) * ρ c.1 ^ b.2 * ρ b.1 ^ (-c.2), ?_⟩
      rw [key]
      simp only [tameSymbol, hz, hρ, ofMul_mul, ofMul_zpow]
      module
    · intro u
      have e : tameSymbol ρ eps (u, 0) (1, 1) = ρ u := by simp [tameSymbol, hz, h1]
      refine ⟨e, ?_⟩
      rw [e]
      constructor
      · rintro ⟨r, hr⟩
        exact ⟨r, by rw [hr, one_mul]⟩
      · rintro ⟨r, hr⟩
        exact ⟨r, by rw [hr, one_mul]⟩
    · intro u m
      refine ⟨ρ u ^ m, ?_⟩
      rw [key]
      simp only [tameSymbol, hz, h1, ofMul_mul, ofMul_zpow, ofMul_one]
      module
  · intro κ _ h2 α hα
    constructor
    · rintro ⟨a₁, b₁, a₂, b₂, -, h⟩
      refine ⟨a₁ * b₂, ?_⟩
      have E1 : a₁ * a₂ = 1 := by linear_combination h 1 0
      have E2 : b₁ * b₂ = -α := by linear_combination h 0 1
      have E3 : a₁ * b₂ + a₂ * b₁ = 0 := by linear_combination h 1 1 - E1 - E2
      linear_combination (a₁ * b₂) * E3 - (b₁ * b₂) * E1 - E2
    · rintro ⟨r, hr⟩
      have hr0 : r ≠ 0 := by rintro rfl; exact hα (by rw [← hr, mul_zero])
      refine ⟨1, -r, 1, r, ?_, ?_⟩
      · have : (1 : κ) * r - 1 * -r = 2 * r := by ring
        rw [this]
        exact mul_ne_zero h2 hr0
      · intro x y
        rw [← hr]
        ring
  · intro p q hq h
    have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq
    have h' : (2 : ℝ) * (q * q) = p * p := by exact_mod_cast h
    have hs : √2 = |(p : ℝ) / q| := by
      rw [← Real.sqrt_sq_eq_abs]
      congr 1
      rw [div_pow, eq_div_iff (pow_ne_zero 2 hq')]
      linear_combination h'
    exact irrational_sqrt_two ⟨|(p : ℚ) / q|, by push_cast; exact hs.symm⟩
  · intro R _ ϖ r
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro u y z
      ring
    · intro hc u y z
      constructor
      · intro h
        have := hc (u * (ϖ * u + 2 * r * y) - z * z) (by linear_combination h)
        linear_combination this
      · intro h
        linear_combination ϖ * h
    · simp [mat3Det]
    · intro α m x y z p
      refine ⟨?_, by simp [mat3Det]⟩
      constructor <;> intro h <;> linear_combination h
  · refine ⟨?_, ?_, ?_⟩
    · rintro E τ γ - - ⟨e, k, hk⟩ ⟨S, hS1, hS2⟩
      have hi : ∀ j, S (iter γ j e) ↔ S e := by
        intro j
        induction j with
        | zero => rfl
        | succ j ih => rw [iter, hS2, ih]
      have := hi k
      rw [hk] at this
      have h3 := hS1 e
      rw [this] at h3
      tauto
    · rintro ⟨S, hS1, hS2⟩
      have a := hS1 true
      have b := hS2 true
      simp only [Bool.not_true] at a b
      rw [b] at a
      tauto
    · refine ⟨fun b => b = true, ?_, fun b => Iff.rfl⟩
      intro b
      cases b <;> simp
