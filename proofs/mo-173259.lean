import OMAStatements.S_mo_173259
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
The two specializations give distinct values of y for every rational
x different from one. Their difference recovers the linear coefficient,
and equality at infinitely many x recovers the integer polynomials.

For the counterexample, choose k large compared to the degree and
coefficient bounds of D. The square-chain polynomial already has large
coefficients wherever the shifted perturbation may change one.
-/

namespace OMA.S_mo_173259

open Polynomial

private theorem rational_eval_injective {a b : Polynomial ℤ}
    (h : ∀ x : ℚ, x ≠ 1 →
      a.eval₂ (Int.castRingHom ℚ) x = b.eval₂ (Int.castRingHom ℚ) x) : a = b := by
  apply Polynomial.map_injective (f := Int.castRingHom ℚ) Int.cast_injective
  apply Polynomial.eq_of_infinite_eval_eq
  have hinf : ({1}ᶜ : Set ℚ).Infinite := (Set.finite_singleton (1 : ℚ)).infinite_compl
  apply hinf.mono
  intro x hx
  change x ≠ 1 at hx
  simpa only [Set.mem_ofPred_eq, Polynomial.eval_map] using h x hx

private theorem uniqueness (P Q : Bivariate) (hP : LinearY P) (hQ : LinearY Q)
    (h : ∀ x : ℚ, x ≠ 1 →
      specializeX P x (1 + 1 / (x - 1)) = specializeX Q x (1 + 1 / (x - 1)) ∧
      specializeX P x (1 + 2 / (x - 1)) = specializeX Q x (1 + 2 / (x - 1))) : P = Q := by
  obtain ⟨a, b, rfl⟩ := hP
  obtain ⟨c, d, rfl⟩ := hQ
  have hcoeff (x : ℚ) (hx : x ≠ 1) :
      a.eval₂ (Int.castRingHom ℚ) x = c.eval₂ (Int.castRingHom ℚ) x ∧
      b.eval₂ (Int.castRingHom ℚ) x = d.eval₂ (Int.castRingHom ℚ) x := by
    let e := Polynomial.eval₂RingHom (Int.castRingHom ℚ) x
    obtain ⟨h1, h2⟩ := h x hx
    simp only [specializeX, eval₂_add, eval₂_mul, eval₂_C, eval₂_X] at h1 h2
    change e a + e b * (1 + 1 / (x - 1)) = e c + e d * (1 + 1 / (x - 1)) at h1
    change e a + e b * (1 + 2 / (x - 1)) = e c + e d * (1 + 2 / (x - 1)) at h2
    have hne : (1 + 2 / (x - 1)) - (1 + 1 / (x - 1)) ≠ 0 := by
      intro hz
      field_simp [sub_ne_zero.mpr hx] at hz
      linarith
    have hz : (e b - e d) * ((1 + 2 / (x - 1)) - (1 + 1 / (x - 1))) = 0 := by
      linear_combination h2 - h1
    have hbd : e b = e d := sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hne)
    rw [hbd, add_left_inj] at h1
    exact ⟨h1, hbd⟩
  rw [rational_eval_injective (fun x hx => (hcoeff x hx).1),
    rational_eval_injective (fun x hx => (hcoeff x hx).2)]

private noncomputable def basePoly : Polynomial ℤ := X + X ^ 2 + X ^ 3

private theorem base_nonneg (i : ℕ) : 0 ≤ basePoly.coeff i := by
  simp only [basePoly, coeff_add, coeff_X_pow, coeff_X]
  split_ifs <;> omega

private theorem coeff_mul_nonneg (p q : Polynomial ℤ)
    (hp : ∀ i, 0 ≤ p.coeff i) (hq : ∀ i, 0 ≤ q.coeff i) (i : ℕ) :
    0 ≤ (p * q).coeff i := by
  rw [coeff_mul]
  exact Finset.sum_nonneg fun a _ => mul_nonneg (hp a.1) (hq a.2)

private theorem coeff_base_pow_nonneg (n : ℕ) : ∀ i, 0 ≤ (basePoly ^ n).coeff i := by
  induction n with
  | zero =>
    intro i
    rw [pow_zero, coeff_one]
    split_ifs <;> omega
  | succ n ih =>
    rw [pow_succ]
    exact coeff_mul_nonneg _ _ ih base_nonneg

private theorem coeff_mul_lower (p q : Polynomial ℤ)
    (hp : ∀ i, 0 ≤ p.coeff i) (hq : ∀ i, 0 ≤ q.coeff i) (i j : ℕ) :
    p.coeff i * q.coeff j ≤ (p * q).coeff (i + j) := by
  rw [coeff_mul]
  exact Finset.single_le_sum
    (fun a _ => mul_nonneg (hp a.1) (hq a.2))
    (Finset.mem_antidiagonal.mpr rfl : (i, j) ∈ Finset.antidiagonal (i + j))

private theorem coeff_base_between (n i : ℕ) (hi0 : n ≤ i) (hi1 : i ≤ 2 * n) :
    1 ≤ (basePoly ^ n).coeff i := by
  induction n generalizing i with
  | zero =>
    have : i = 0 := by omega
    subst i
    simp
  | succ n ih =>
    by_cases h : i ≤ 2 * n + 1
    · have hC : basePoly.coeff 1 = 1 := by norm_num [basePoly, coeff_X_pow, coeff_X]
      have hm := coeff_mul_lower (basePoly ^ n) basePoly (coeff_base_pow_nonneg n)
        base_nonneg (i - 1) 1
      rw [hC, mul_one, ← pow_succ, show i - 1 + 1 = i by omega] at hm
      exact (ih _ (by omega) (by omega)).trans hm
    · have hC : basePoly.coeff 2 = 1 := by norm_num [basePoly, coeff_X_pow, coeff_X]
      have hm := coeff_mul_lower (basePoly ^ n) basePoly (coeff_base_pow_nonneg n)
        base_nonneg (i - 2) 2
      rw [hC, mul_one, ← pow_succ, show i - 2 + 2 = i by omega] at hm
      exact (ih _ (by omega) (by omega)).trans hm

private theorem choose_lower (a j : ℕ) : a ≤ (a + j).choose (j + 1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show a + (j + 1) = (a + j) + 1 by omega, Nat.choose_succ_succ']
    omega

private theorem chain_coeff (k i j : ℕ) :
    xyCoeff (squareChain k) i j =
      (if k - 1 ≤ i then (basePoly ^ (k - j)).coeff (i - (k - 1)) else 0) *
        (k.choose j : ℤ) := by
  rw [xyCoeff, squareChain, coeff_C_mul, coeff_X_add_C_pow, ← mul_assoc,
    coeff_mul_natCast, coeff_X_pow_mul']
  rfl

private theorem chain_nonneg (k i j : ℕ) : 0 ≤ xyCoeff (squareChain k) i j := by
  rw [chain_coeff]
  apply mul_nonneg _ (by positivity)
  split_ifs
  · exact coeff_base_pow_nonneg _ _
  · exact le_rfl

private theorem shifted_coeff (D : Bivariate) (k i j : ℕ) :
    xyCoeff (C ((X : Polynomial ℤ) ^ (2 * k - 1)) * (X * D)) i j =
      if 2 * k - 1 ≤ i ∧ 1 ≤ j then xyCoeff D (i - (2 * k - 1)) (j - 1) else 0 := by
  rw [xyCoeff, coeff_C_mul, coeff_X_pow_mul']
  cases j with
  | zero => simp [coeff_mul]
  | succ j => simp [xyCoeff]

private theorem square_large (k i j : ℕ) (h : i + 2 * j + 2 ≤ k) :
    (k - j : ℕ) ≤ xyCoeff (squareChain k) (2 * k - 1 + i) (j + 1) := by
  rw [chain_coeff, if_pos (by omega)]
  have hd : 2 * k - 1 + i - (k - 1) = k + i := by omega
  rw [hd]
  have ht := coeff_base_between (k - (j + 1)) (k + i) (by omega) (by omega)
  have hc : (k - j : ℕ) ≤ k.choose (j + 1) := by
    simpa only [Nat.sub_add_cancel (show j ≤ k by omega)] using choose_lower (k - j) j
  have hc' : (↑(k - j) : ℤ) ≤ (k.choose (j + 1) : ℤ) := by exact_mod_cast hc
  exact hc'.trans (by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right ht (by positivity : (0 : ℤ) ≤ ↑(k.choose (j + 1))))

private theorem finite_bounds (D : Bivariate) :
    ∃ a b M : ℕ, ∀ i j, xyCoeff D i j ≠ 0 →
      i ≤ a ∧ j ≤ b ∧ (xyCoeff D i j).natAbs ≤ M := by
  classical
  let a := D.support.sup fun j => (D.coeff j).natDegree
  let b := D.natDegree
  let M := D.support.sup fun j => (D.coeff j).support.sup fun i => (xyCoeff D i j).natAbs
  refine ⟨a, b, M, fun i j h => ?_⟩
  have hinner : (D.coeff j).coeff i ≠ 0 := h
  have houter : D.coeff j ≠ 0 := by
    intro hj
    exact hinner (by simp [hj])
  have hj := Polynomial.mem_support_iff.mpr houter
  have hi := Polynomial.mem_support_iff.mpr hinner
  exact ⟨(le_natDegree_of_ne_zero hinner).trans (Finset.le_sup (f := fun j => (D.coeff j).natDegree) hj),
    le_natDegree_of_ne_zero houter,
    (Finset.le_sup (f := fun i => (xyCoeff D i j).natAbs) hi).trans
      (Finset.le_sup (f := fun j => (D.coeff j).support.sup fun i => (xyCoeff D i j).natAbs) hj)⟩

private theorem nonuniqueness (D : Bivariate) (hD : D ≠ 0) :
    ∃ bound : ℕ, ∀ k ≥ bound,
      ∃ Q : Bivariate, Q ≠ squareChain k ∧
        (∀ i j, 0 ≤ xyCoeff Q i j) ∧
        (∀ i j, xyCoeff Q i j = 0 ↔ xyCoeff (squareChain k) i j = 0) ∧
        Q - squareChain k = C ((X : Polynomial ℤ) ^ (2 * k - 1)) * (X * D) := by
  obtain ⟨a, b, M, hbound⟩ := finite_bounds D
  refine ⟨M + a + 2 * b + 2, fun k hk => ?_⟩
  let V := C ((X : Polynomial ℤ) ^ (2 * k - 1)) * (X * D)
  have hV : V ≠ 0 := mul_ne_zero (by simp) (mul_ne_zero X_ne_zero hD)
  have bounds (i j : ℕ) :
      xyCoeff (squareChain k + V) i j = xyCoeff (squareChain k) i j ∨
        (0 < xyCoeff (squareChain k + V) i j ∧ 0 < xyCoeff (squareChain k) i j) := by
    have hadd : xyCoeff (squareChain k + V) i j =
        xyCoeff (squareChain k) i j + xyCoeff V i j := by simp [xyCoeff]
    by_cases hz : xyCoeff V i j = 0
    · left
      simp [hadd, hz]
    right
    have hv := shifted_coeff D k i j
    change xyCoeff V i j = _ at hv
    split_ifs at hv with hs
    · obtain ⟨hi, hj⟩ := hs
      let i₀ := i - (2 * k - 1)
      let j₀ := j - 1
      have hx : xyCoeff V i j = xyCoeff D i₀ j₀ := hv
      have hd : xyCoeff D i₀ j₀ ≠ 0 := hx ▸ hz
      obtain ⟨ha, hb, hM⟩ := hbound i₀ j₀ hd
      have hl := square_large k i₀ j₀ (by omega)
      have h_i : 2 * k - 1 + i₀ = i := by dsimp [i₀]; omega
      have h_j : j₀ + 1 = j := by dsimp [j₀]; omega
      rw [h_i, h_j] at hl
      have hkM : M < k - j₀ := by omega
      rw [hadd, hx]
      omega
    · exact (hz hv).elim
  refine ⟨squareChain k + V, ?_, ?_, ?_, add_sub_cancel_left ..⟩
  · intro he
    exact hV (add_left_cancel (he.trans (add_zero _).symm))
  · intro i j
    rcases bounds i j with h | h
    · rw [h]
      exact chain_nonneg _ _ _
    · exact h.1.le
  · intro i j
    rcases bounds i j with h | h
    · rw [h]
    · simp [h.1.ne', h.2.ne']

end OMA.S_mo_173259

theorem OMA.solution : type_of% @OMA.S_mo_173259.main :=
  ⟨OMA.S_mo_173259.uniqueness, OMA.S_mo_173259.nonuniqueness⟩
