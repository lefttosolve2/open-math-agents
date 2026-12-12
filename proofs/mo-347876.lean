import OMAStatements.S_mo_347876
import Mathlib
open OMA.S_mo_347876 Finset

theorem OMA.S_mo_347876.lexLe_pair (v : ℕ × ℕ) (i j : ℕ) :
    lexLe v (i, j) ↔ v.1 < i ∨ (v.1 = i ∧ v.2 ≤ j) := Iff.rfl

theorem OMA.S_mo_347876.flag_iff {d : ℕ} (f : HomogPoly d) (v : ℕ × ℕ) :
    IsFlagVal f v ↔ f.coeff v.1 v.2 ≠ 0 ∧ ∀ i j : ℕ, f.coeff i j ≠ 0 → lexLe v (i, j) := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h3, fun i j hij => ?_⟩
    rw [OMA.S_mo_347876.lexLe_pair]
    by_contra hc
    rcases lt_or_ge i v.1 with hi | hi
    · exact hij (h1 i j hi)
    · have hi' : v.1 = i := by omega
      rw [← hi'] at hij
      exact hij (h2 j (by omega))
  · rintro ⟨h3, h⟩
    refine ⟨fun i j hi => ?_, fun j hj => ?_, h3⟩
    · by_contra hc
      have := h i j hc
      rw [OMA.S_mo_347876.lexLe_pair] at this; omega
    · by_contra hc
      have := h _ j hc
      rw [OMA.S_mo_347876.lexLe_pair] at this; omega

theorem OMA.S_mo_347876.uniq {d : ℕ} (f : HomogPoly d) (v w : ℕ × ℕ)
    (hv : IsFlagVal f v) (hw : IsFlagVal f w) : w = v := by
  rw [OMA.S_mo_347876.flag_iff] at hv hw
  have a := hv.2 _ _ hw.1
  have b := hw.2 _ _ hv.1
  rw [OMA.S_mo_347876.lexLe_pair] at a b
  exact Prod.ext (by omega) (by omega)

theorem OMA.S_mo_347876.sumRange_eq : ∀ (n : ℕ) (g : ℕ → ℤ), sumRange n g = ∑ k ∈ range (n + 1), g k
  | 0, g => by simp [sumRange]
  | n + 1, g => by rw [sumRange, sum_range_succ, OMA.S_mo_347876.sumRange_eq n g]

theorem OMA.S_mo_347876.mul_coeff {d₁ d₂ : ℕ} (f : HomogPoly d₁) (g : HomogPoly d₂) (i j : ℕ) :
    (polyMul f g).coeff i j =
      ∑ p ∈ range (i + 1), ∑ q ∈ range (j + 1), f.coeff p q * g.coeff (i - p) (j - q) := by
  simp only [polyMul, OMA.S_mo_347876.sumRange_eq]

theorem OMA.S_mo_347876.monom_flag (d a b : ℕ) (h : a + b ≤ d) : IsFlagVal (polyMonom d a b) (a, b) := by
  refine ⟨fun i j (hi : i < a) => if_neg (by omega), fun j (hj : j < b) => if_neg (by omega), ?_⟩
  show (if a = a ∧ b = b ∧ a + b ≤ d then (1 : ℤ) else 0) ≠ 0
  rw [if_pos ⟨rfl, rfl, h⟩]; norm_num

/-- The flag valuation is the lex-minimal monomial with nonzero coefficient (Nat.find),
Leibniz on the convolution gives additivity, the semigroup is the lattice triangle via
monomials, the Z+X, Z+Y basis is solved coordinatewise, and the elliptic part is arithmetic. -/
theorem OMA.solution : type_of% @OMA.S_mo_347876.main := by
  refine ⟨⟨?_, fun d => OMA.S_mo_347876.flag_iff, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro d f ⟨i0, j0, h0⟩
    classical
    have ex1 : ∃ i, ∃ j, f.coeff i j ≠ 0 := ⟨i0, j0, h0⟩
    have ex2 : ∃ j, f.coeff (Nat.find ex1) j ≠ 0 := Nat.find_spec ex1
    have hab : f.coeff (Nat.find ex1) (Nat.find ex2) ≠ 0 := Nat.find_spec ex2
    have hv : IsFlagVal f (Nat.find ex1, Nat.find ex2) := by
      refine ⟨fun i j hi => ?_, fun j hj => ?_, hab⟩
      · by_contra hc; exact Nat.find_min ex1 hi ⟨j, hc⟩
      · by_contra hc; exact Nat.find_min ex2 hj hc
    refine ⟨_, hv, ?_, fun w hw => OMA.S_mo_347876.uniq f _ _ hv hw⟩
    have : ¬ d < Nat.find ex1 + Nat.find ex2 := fun h => hab (f.support _ _ h)
    show Nat.find ex1 + Nat.find ex2 ≤ d
    omega
  · intro d1 d2 f g v1 v2 ⟨f1, f2, f3⟩ ⟨g1, g2, g3⟩
    refine ⟨fun i j (hi : i < v1.1 + v2.1) => ?_, fun j (hj : j < v1.2 + v2.2) => ?_, ?_⟩
    · rw [OMA.S_mo_347876.mul_coeff]
      refine sum_eq_zero (fun p hp => sum_eq_zero (fun q hq => ?_))
      simp only [mem_range] at hp hq
      rcases lt_or_ge p v1.1 with h | h
      · rw [f1 p q h, zero_mul]
      · rw [g1 (i - p) (j - q) (by omega), mul_zero]
    · show (polyMul f g).coeff (v1.1 + v2.1) j = 0
      rw [OMA.S_mo_347876.mul_coeff]
      refine sum_eq_zero (fun p hp => sum_eq_zero (fun q hq => ?_))
      simp only [mem_range] at hp hq
      rcases lt_trichotomy p v1.1 with h | h | h
      · rw [f1 p q h, zero_mul]
      · rcases lt_or_ge q v1.2 with h' | h'
        · rw [h, f2 q h', zero_mul]
        · rw [show v1.1 + v2.1 - p = v2.1 by omega, g2 (j - q) (by omega), mul_zero]
      · rw [g1 _ _ (by omega), mul_zero]
    · show (polyMul f g).coeff (v1.1 + v2.1) (v1.2 + v2.2) ≠ 0
      rw [OMA.S_mo_347876.mul_coeff, sum_eq_single v1.1, sum_eq_single v1.2]
      · rw [show v1.1 + v2.1 - v1.1 = v2.1 by omega, show v1.2 + v2.2 - v1.2 = v2.2 by omega]
        exact mul_ne_zero f3 g3
      · intro q hq hne
        simp only [mem_range] at hq
        rcases lt_or_ge q v1.2 with h | h
        · rw [f2 q h, zero_mul]
        · rw [show v1.1 + v2.1 - v1.1 = v2.1 by omega, g2 _ (by omega), mul_zero]
      · intro h; exact absurd (mem_range.mpr (by omega)) h
      · intro p hp hne
        simp only [mem_range] at hp
        refine sum_eq_zero (fun q hq => ?_)
        rcases lt_or_ge p v1.1 with h | h
        · rw [f1 p q h, zero_mul]
        · rw [g1 _ _ (by omega), mul_zero]
      · intro h; exact absurd (mem_range.mpr (by omega)) h
  · intro d f g v1 v2 v3 hf hg hs
    have hf' := (OMA.S_mo_347876.flag_iff f v1).1 hf
    have hg' := (OMA.S_mo_347876.flag_iff g v2).1 hg
    have hs' := (OMA.S_mo_347876.flag_iff _ v3).1 hs
    refine ⟨?_, fun hlt => ?_⟩
    · have hc : f.coeff v3.1 v3.2 + g.coeff v3.1 v3.2 ≠ 0 := hs'.1
      by_cases h : f.coeff v3.1 v3.2 = 0
      · right
        have : g.coeff v3.1 v3.2 ≠ 0 := by intro h'; apply hc; simp [h, h']
        exact hg'.2 _ _ this
      · left; exact hf'.2 _ _ h
    · unfold lexLt at hlt
      have g0 : g.coeff v1.1 v1.2 = 0 := by
        by_contra hc
        have := hg'.2 _ _ hc
        rw [OMA.S_mo_347876.lexLe_pair] at this; omega
      have hv1 : IsFlagVal (polyAdd f g) v1 := by
        rw [OMA.S_mo_347876.flag_iff]
        refine ⟨?_, fun i j hij => ?_⟩
        · show f.coeff v1.1 v1.2 + g.coeff v1.1 v1.2 ≠ 0
          rw [g0, add_zero]; exact hf'.1
        · rw [OMA.S_mo_347876.lexLe_pair]
          by_cases h : f.coeff i j = 0
          · have hij' : f.coeff i j + g.coeff i j ≠ 0 := hij
            have : g.coeff i j ≠ 0 := by intro h'; apply hij'; simp [h, h']
            have := hg'.2 _ _ this
            rw [OMA.S_mo_347876.lexLe_pair] at this; omega
          · have := hf'.2 _ _ h
            rw [OMA.S_mo_347876.lexLe_pair] at this; exact this
      exact OMA.S_mo_347876.uniq _ _ _ hv1 hs
  · intro d a b
    constructor
    · rintro ⟨f, -, -, h3⟩
      by_contra hc
      exact h3 (f.support a b (by omega))
    · intro h; exact ⟨polyMonom d a b, OMA.S_mo_347876.monom_flag d a b h⟩
  · exact fun d a b h => ⟨d - a - b, a, b, by omega, rfl, rfl⟩
  · intro k p q hk
    constructor
    · rintro ⟨m, hm, f, -, -, h3⟩
      have h1 : ¬ m * k < m * p + m * q := fun h => h3 (f.support _ _ h)
      have h2 : m * (p + q) ≤ m * k := by rw [mul_add]; omega
      exact Nat.le_of_mul_le_mul_left h2 hm
    · intro h
      exact ⟨1, one_pos, polyMonom (1 * k) (1 * p) (1 * q),
        OMA.S_mo_347876.monom_flag _ _ _ (by omega)⟩
  · intro d
    induction d with
    | zero => simp [simplexCount]
    | succ n ih => rw [simplexCount, mul_add, ih]; ring
  · refine ⟨fun i j (hi : i < 2) => ?_, fun j (hj : j < 1) => ?_, ?_⟩
    · simp only [moExamplePoly, polyAdd, polySmul, polyMonom]
      split_ifs <;> omega
    · simp only [moExamplePoly, polyAdd, polySmul, polyMonom]
      split_ifs <;> omega
    · simp [moExamplePoly, polyAdd, polySmul, polyMonom]
  · intro f
    refine ⟨f.coeff 0 0 - f.coeff 1 0 - f.coeff 0 1, f.coeff 1 0, f.coeff 0 1, fun i j => ?_,
      fun b0 b1 b2 hb => ?_⟩
    · simp only [polyAdd, polySmul, badBasis0, badBasis1, badBasis2, polyMonom]
      by_cases h : 1 < i + j
      · rw [f.support i j h]; split_ifs <;> omega
      · have : (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 0) ∨ (i = 0 ∧ j = 1) := by omega
        rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp <;> ring
    · have e1 := hb 1 0
      have e2 := hb 0 1
      have e0 := hb 0 0
      simp [polyAdd, polySmul, badBasis0, badBasis1, badBasis2, polyMonom] at e0 e1 e2
      refine ⟨by linarith, by linarith, by linarith⟩
  · exact ⟨fun i j (h : i < 0) => absurd h (Nat.not_lt_zero _),
      fun j (h : j < 0) => absurd h (Nat.not_lt_zero _), by simp [badBasis0, polyMonom]⟩
  · exact ⟨fun i j (h : i < 0) => absurd h (Nat.not_lt_zero _),
      fun j (h : j < 0) => absurd h (Nat.not_lt_zero _), by simp [badBasis1, polyAdd, polyMonom]⟩
  · exact ⟨fun i j (h : i < 0) => absurd h (Nat.not_lt_zero _),
      fun j (h : j < 0) => absurd h (Nat.not_lt_zero _), by simp [badBasis2, polyAdd, polyMonom]⟩
  · refine ⟨fun k1 k2 v1 v2 h1 h2 => ?_, fun v => ?_, fun q p hq => ?_⟩
    · simp only [ellipticValSet, imp_iff_not_or] at h1 h2 ⊢; omega
    · simp only [ellipticValSet, imp_iff_not_or]
      constructor <;> intro h <;> omega
    · constructor
      · rintro ⟨m, hm, h1, -⟩
        exact Nat.le_of_mul_le_mul_left h1 hm
      · intro h
        refine ⟨2, by norm_num, ?_⟩
        simp only [ellipticValSet, imp_iff_not_or]; omega
