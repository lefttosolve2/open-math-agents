import OMAStatements.S_mo_202621
import Mathlib

/-!
# First Syzygies of `(x^2, xy)` and `(x^2, y^2)` in `ℚ[x, y]`

We compute the first syzygy modules of the monomial ideal pairs `(x^2, xy)` and `(x^2, y^2)`
in `ℚ[x, y]` and show their minimal syzygy degrees differ (`1` vs `>= 2`), even though `x^2`,
`xy`, and `y^2` all generate principal ideals with identical graded free resolutions.
-/

open MvPolynomial
open OMA.S_mo_202621

private lemma x_eq_monomial : x = monomial (Finsupp.single 0 1) (1 : ℚ) := by
  simp [x, X]

private lemma y_eq_monomial : y = monomial (Finsupp.single 1 1) (1 : ℚ) := by
  simp [y, X]

private lemma x_ne_zero : x ≠ (0 : R) := by
  intro h
  have hc := congrArg (coeff (Finsupp.single 0 1)) h
  rw [x_eq_monomial, coeff_monomial, coeff_zero] at hc
  simp at hc

private lemma y_ne_zero : y ≠ (0 : R) := by
  intro h
  have hc := congrArg (coeff (Finsupp.single 1 1)) h
  rw [y_eq_monomial, coeff_monomial, coeff_zero] at hc
  simp at hc

private lemma coeff_mul_monomial_add (p : R) (m d : Fin 2 →₀ ℕ) :
    coeff (m + d) (p * monomial d (1 : ℚ)) = coeff m p := by
  rw [coeff_mul]
  rw [Finset.sum_eq_single (m, d)]
  · rw [coeff_monomial, if_pos rfl, mul_one]
  · rintro ⟨a, b⟩ hab hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
    by_cases hbd : d = b
    · subst hbd
      have ham : a = m := add_right_cancel hab
      subst ham
      exact False.elim (hne rfl)
    · rw [coeff_monomial, if_neg hbd, mul_zero]
  · intro hmd
    exfalso
    apply hmd
    rw [Finset.HasAntidiagonal.mem_antidiagonal]

private lemma coeff_mul_monomial_eq_zero_of_not_le (p : R) (m d : Fin 2 →₀ ℕ) (h : ¬ d ≤ m) :
    coeff m (p * monomial d (1 : ℚ)) = 0 := by
  rw [coeff_mul]
  refine Finset.sum_eq_zero (fun ab hab => ?_)
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
  by_cases hbd : d = ab.2
  · exfalso
    apply h
    rw [hbd, ← hab]
    exact le_add_self
  · rw [coeff_monomial, if_neg hbd, mul_zero]

private lemma syzygy_support_le (k : ℕ) (p q : R)
    (h : p * x ^ k + q * y ^ k = 0) :
    ∀ m ∈ p.support, k • Finsupp.single (1 : Fin 2) 1 ≤ m := by
  let d₀ : Fin 2 →₀ ℕ := k • Finsupp.single 0 1
  let d₁ : Fin 2 →₀ ℕ := k • Finsupp.single 1 1
  have hxk : x ^ k = monomial d₀ (1 : ℚ) := by
    rw [x_eq_monomial, monomial_pow, one_pow]
  have hyk : y ^ k = monomial d₁ (1 : ℚ) := by
    rw [y_eq_monomial, monomial_pow, one_pow]
  intro m hm
  by_contra hnot_le
  have hnot : ¬ d₁ ≤ m + d₀ := by
    intro hle
    apply hnot_le
    intro i
    fin_cases i
    · simp
    · have h1 := hle 1
      simpa [d₁, d₀] using h1
  have hcoeff0 : coeff (m + d₀) (p * x ^ k + q * y ^ k) = 0 := by
    rw [h, coeff_zero]
  rw [coeff_add, hxk, hyk, coeff_mul_monomial_add,
    coeff_mul_monomial_eq_zero_of_not_le q (m + d₀) d₁ hnot, add_zero] at hcoeff0
  exact mem_support_iff.mp hm hcoeff0

private lemma div_y_pow_of_syzygy (k : ℕ) (p q : R)
    (h : p * x ^ k + q * y ^ k = 0) :
    ∃ r : R, p = r * y ^ k := by
  let d₁ : Fin 2 →₀ ℕ := k • Finsupp.single 1 1
  have hyk : y ^ k = monomial d₁ (1 : ℚ) := by
    rw [y_eq_monomial, monomial_pow, one_pow]
  have hsupp := syzygy_support_le k p q h
  refine ⟨∑ m ∈ p.support, monomial (m - d₁) (p.coeff m), ?_⟩
  rw [hyk, Finset.sum_mul]
  have hterm : ∀ m ∈ p.support,
      monomial (m - d₁) (p.coeff m) * monomial d₁ (1 : ℚ) = monomial m (p.coeff m) := by
    intro m hm
    rw [monomial_mul, mul_one, tsub_add_cancel_of_le (hsupp m hm)]
  rw [Finset.sum_congr rfl hterm]
  exact p.as_sum

/-- Minimal syzygies of `(x^2, xy)` have degree `1`, whereas nontrivial syzygies of `(x^2, y^2)`
have degree at least `2`. -/
theorem OMA.solution : type_of% @OMA.S_mo_202621.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p q
    constructor
    · intro h
      have hfactor : x * (p * x + q * y) = 0 := by
        linear_combination h
      rcases mul_eq_zero.mp hfactor with hx0 | h1
      · exact False.elim (x_ne_zero hx0)
      · have h1' : p * x ^ 1 + q * y ^ 1 = 0 := by simpa using h1
        obtain ⟨r, rfl⟩ := div_y_pow_of_syzygy 1 p q h1'
        have hfactor2 : y * (r * x + q) = 0 := by
          linear_combination h1
        rcases mul_eq_zero.mp hfactor2 with hy0 | h2
        · exact False.elim (y_ne_zero hy0)
        · refine ⟨r, by simp, ?_⟩
          linear_combination h2
    · rintro ⟨r, rfl, rfl⟩
      ring
  · intro p q
    constructor
    · intro h
      obtain ⟨r, rfl⟩ := div_y_pow_of_syzygy 2 p q h
      have hfactor : y ^ 2 * (r * x ^ 2 + q) = 0 := by
        linear_combination h
      rcases mul_eq_zero.mp hfactor with hy2 | h2
      · exact False.elim (pow_ne_zero 2 y_ne_zero hy2)
      · refine ⟨r, rfl, ?_⟩
        linear_combination h2
    · rintro ⟨r, rfl, rfl⟩
      ring
  · refine ⟨y, -x, y_ne_zero, ?_, ?_, by ring⟩
    · exact totalDegree_X 1
    · rw [totalDegree_neg]
      exact totalDegree_X 0
  · intro p q hp h
    obtain ⟨m, hm⟩ := support_nonempty.mpr hp
    have hle := syzygy_support_le 2 p q h m hm 1
    have h2 : 2 ≤ m 1 := by simpa using hle
    have hsum_le : m.sum (fun _ e => e) ≤ p.totalDegree := by
      exact Finset.le_sup (f := fun s : Fin 2 →₀ ℕ => s.sum fun _ e => e) hm
    have hsum_eq : m.sum (fun _ e => e) = m 0 + m 1 := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
    omega
