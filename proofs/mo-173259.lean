import OMAStatements.S_mo_173259
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Proof of mo-173259: Nonunique Tutte interpolation from two hyperbolas and algebraic points

Part 1 proves uniqueness among polynomials linear in y by subtracting the two hyperbola
evaluations at every rational x ≠ 1, reducing both coefficient differences to integer
polynomials with infinitely many rational roots.

Part 2 proves that for any nonzero bivariate integer polynomial D and sufficiently large k,
adding x^(2k-1) y D to the square-chain Tutte polynomial preserves nonnegativity and exact
support of all coefficients, using the binomial expansion of (y + x + x^2 + x^3)^k and a
lower bound on the coefficients of (x + x^2 + x^3)^m on [m, 3m].
-/

namespace OMA.P_mo_173259

open Polynomial OMA.S_mo_173259

private lemma poly_eq_zero_of_eval₂_rat (p : Polynomial ℤ)
    (hp : ∀ x : ℚ, x ≠ 1 → p.eval₂ (Int.castRingHom ℚ) x = 0) : p = 0 := by
  by_contra hp0
  set q : Polynomial ℚ := p.map (Int.castRingHom ℚ)
  have hq0 : q ≠ 0 := by
    intro hq
    apply hp0
    ext n
    have h := congr_arg (fun r : Polynomial ℚ => r.coeff n) hq
    simp only [q, coeff_map, coeff_zero, eq_intCast, Int.cast_eq_zero] at h
    exact h
  let S : Finset ℚ := (Finset.range (q.natDegree + 1)).image (fun n : ℕ => (n : ℚ) + 2)
  have hS_sub : S.val ⊆ q.roots := by
    intro x hx
    rw [mem_roots hq0]
    simp only [S, Finset.mem_val, Finset.mem_image, Finset.mem_range] at hx
    rcases hx with ⟨n, _, rfl⟩
    have hne : ((n : ℚ) + 2) ≠ 1 := by
      have : (0 : ℚ) ≤ n := Nat.cast_nonneg n
      linarith
    rw [IsRoot, eval_map]
    exact hp _ hne
  have hle : S.card ≤ q.roots.card :=
    Multiset.card_le_card ((Multiset.le_iff_subset S.nodup).2 hS_sub)
  have hcardS : S.card = q.natDegree + 1 := by
    rw [Finset.card_image_of_injective]
    · exact Finset.card_range _
    · intro a b hab
      exact Nat.cast_injective (add_right_cancel hab)
  have hroots := Polynomial.card_roots' q
  omega

private lemma specializeX_linear (p₀ p₁ : Polynomial ℤ) (x y : ℚ) :
    specializeX (C p₀ + C p₁ * X) x y =
      p₀.eval₂ (Int.castRingHom ℚ) x + p₁.eval₂ (Int.castRingHom ℚ) x * y := by
  rw [specializeX, eval₂_add, eval₂_mul, eval₂_C, eval₂_C, eval₂_X]
  rfl

private lemma linearY_unique (P Q : Bivariate) (hP : LinearY P) (hQ : LinearY Q)
    (heq : ∀ x : ℚ, x ≠ 1 →
      specializeX P x (1 + 1 / (x - 1)) = specializeX Q x (1 + 1 / (x - 1)) ∧
      specializeX P x (1 + 2 / (x - 1)) = specializeX Q x (1 + 2 / (x - 1))) :
    P = Q := by
  rcases hP with ⟨p₀, p₁, rfl⟩
  rcases hQ with ⟨q₀, q₁, rfl⟩
  have hp1 : p₁ - q₁ = 0 := by
    apply poly_eq_zero_of_eval₂_rat
    intro x hx
    obtain ⟨h1, h2⟩ := heq x hx
    rw [specializeX_linear, specializeX_linear] at h1 h2
    have hdiff : (p₀.eval₂ (Int.castRingHom ℚ) x +
          p₁.eval₂ (Int.castRingHom ℚ) x * (1 + 2 / (x - 1))) -
        (p₀.eval₂ (Int.castRingHom ℚ) x +
          p₁.eval₂ (Int.castRingHom ℚ) x * (1 + 1 / (x - 1))) =
        (q₀.eval₂ (Int.castRingHom ℚ) x +
          q₁.eval₂ (Int.castRingHom ℚ) x * (1 + 2 / (x - 1))) -
        (q₀.eval₂ (Int.castRingHom ℚ) x +
          q₁.eval₂ (Int.castRingHom ℚ) x * (1 + 1 / (x - 1))) := by
      rw [h1, h2]
    have hring : (p₁.eval₂ (Int.castRingHom ℚ) x - q₁.eval₂ (Int.castRingHom ℚ) x) *
        (1 / (x - 1)) =
        ((p₀.eval₂ (Int.castRingHom ℚ) x +
            p₁.eval₂ (Int.castRingHom ℚ) x * (1 + 2 / (x - 1))) -
          (p₀.eval₂ (Int.castRingHom ℚ) x +
            p₁.eval₂ (Int.castRingHom ℚ) x * (1 + 1 / (x - 1)))) -
        ((q₀.eval₂ (Int.castRingHom ℚ) x +
            q₁.eval₂ (Int.castRingHom ℚ) x * (1 + 2 / (x - 1))) -
          (q₀.eval₂ (Int.castRingHom ℚ) x +
            q₁.eval₂ (Int.castRingHom ℚ) x * (1 + 1 / (x - 1)))) := by
      ring
    have hsub : (p₁.eval₂ (Int.castRingHom ℚ) x - q₁.eval₂ (Int.castRingHom ℚ) x) *
        (1 / (x - 1)) = 0 := by
      rw [hring, hdiff, sub_self]
    have hne : (1 : ℚ) / (x - 1) ≠ 0 := one_div_ne_zero (sub_ne_zero.mpr hx)
    rw [eval₂_sub]
    exact (mul_eq_zero.mp hsub).resolve_right hne
  have h1eq : p₁ = q₁ := sub_eq_zero.mp hp1
  subst h1eq
  have hp0 : p₀ - q₀ = 0 := by
    apply poly_eq_zero_of_eval₂_rat
    intro x hx
    have h1 := (heq x hx).1
    rw [specializeX_linear, specializeX_linear] at h1
    rw [eval₂_sub]
    linarith
  have h0eq : p₀ = q₀ := sub_eq_zero.mp hp0
  subst h0eq
  rfl

private noncomputable def basePoly : Polynomial ℤ :=
  (X : Polynomial ℤ) + X ^ 2 + X ^ 3

private lemma basePoly_pow_succ_coeff (m r : ℕ) :
    (basePoly ^ (m + 1)).coeff r =
      (basePoly ^ m * X).coeff r + (basePoly ^ m * X ^ 2).coeff r +
        (basePoly ^ m * X ^ 3).coeff r := by
  rw [pow_succ, basePoly, mul_add, mul_add, coeff_add, coeff_add]

private lemma basePoly_pow_coeff_nonneg (m : ℕ) :
    ∀ r : ℕ, 0 ≤ (basePoly ^ m).coeff r := by
  induction m with
  | zero =>
    intro r
    rw [pow_zero, coeff_one]
    split_ifs <;> omega
  | succ m ih =>
    intro r
    rw [basePoly_pow_succ_coeff]
    have h1 : 0 ≤ (basePoly ^ m * X).coeff r := by
      rw [← pow_one (X : Polynomial ℤ), coeff_mul_X_pow']
      split_ifs
      · exact ih _
      · exact le_rfl
    have h2 : 0 ≤ (basePoly ^ m * X ^ 2).coeff r := by
      rw [coeff_mul_X_pow']
      split_ifs
      · exact ih _
      · exact le_rfl
    have h3 : 0 ≤ (basePoly ^ m * X ^ 3).coeff r := by
      rw [coeff_mul_X_pow']
      split_ifs
      · exact ih _
      · exact le_rfl
    omega

private lemma basePoly_pow_coeff_pos (m : ℕ) :
    ∀ r : ℕ, m ≤ r → r ≤ 3 * m → 1 ≤ (basePoly ^ m).coeff r := by
  induction m with
  | zero =>
    intro r h1 h2
    have hr : r = 0 := by omega
    subst hr
    simp
  | succ m ih =>
    intro r h1 h2
    rw [basePoly_pow_succ_coeff]
    have hn1 : 0 ≤ (basePoly ^ m * X).coeff r := by
      rw [← pow_one (X : Polynomial ℤ), coeff_mul_X_pow']
      split_ifs
      · exact basePoly_pow_coeff_nonneg m _
      · exact le_rfl
    have hn2 : 0 ≤ (basePoly ^ m * X ^ 2).coeff r := by
      rw [coeff_mul_X_pow']
      split_ifs
      · exact basePoly_pow_coeff_nonneg m _
      · exact le_rfl
    have hn3 : 0 ≤ (basePoly ^ m * X ^ 3).coeff r := by
      rw [coeff_mul_X_pow']
      split_ifs
      · exact basePoly_pow_coeff_nonneg m _
      · exact le_rfl
    by_cases hc1 : r ≤ 3 * m + 1
    · have hp1 : 1 ≤ (basePoly ^ m * X).coeff r := by
        rw [← pow_one (X : Polynomial ℤ), coeff_mul_X_pow', if_pos (by omega)]
        exact ih (r - 1) (by omega) (by omega)
      omega
    · by_cases hc2 : r = 3 * m + 2
      · have hp2 : 1 ≤ (basePoly ^ m * X ^ 2).coeff r := by
          rw [coeff_mul_X_pow', if_pos (by omega)]
          exact ih (r - 2) (by omega) (by omega)
        omega
      · have hp3 : 1 ≤ (basePoly ^ m * X ^ 3).coeff r := by
          rw [coeff_mul_X_pow', if_pos (by omega)]
          exact ih (r - 3) (by omega) (by omega)
        omega

private lemma choose_ge_self {k j : ℕ} (hj1 : 1 ≤ j) (hjk : j < k) :
    k ≤ k.choose j := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hjeq : j = k
    · rw [hjeq, ← Nat.choose_symm (by omega : k ≤ k + 1)]
      simp
    · have hjlt : j < k := by omega
      have hpos : 1 ≤ k.choose (j - 1) := Nat.choose_pos (by omega)
      have hih : k ≤ k.choose j := ih hjlt
      have hrec : (k + 1).choose j = k.choose (j - 1) + k.choose j := by
        cases j with
        | zero => omega
        | succ j' => exact Nat.choose_succ_succ k j'
      omega

private lemma squareChain_coeff (k j : ℕ) :
    (squareChain k).coeff j =
      if j ≤ k then
        (X : Polynomial ℤ) ^ (k - 1) * (C (k.choose j : ℤ) * basePoly ^ (k - j))
      else 0 := by
  unfold squareChain
  change (C ((X : Polynomial ℤ) ^ (k - 1)) * (X + C basePoly) ^ k).coeff j = _
  rw [coeff_C_mul, add_pow, finsetSum_coeff]
  have hterm : ∀ m ∈ Finset.range (k + 1),
      (X ^ m * C basePoly ^ (k - m) * (k.choose m : Bivariate)).coeff j =
        if m = j then C (k.choose m : ℤ) * basePoly ^ (k - m) else 0 := by
    intro m _
    have hmul : X ^ m * C basePoly ^ (k - m) * (k.choose m : Bivariate) =
        C (C (k.choose m : ℤ) * basePoly ^ (k - m)) * X ^ m := by
      rw [← map_pow, ← map_natCast C, ← map_natCast C]
      simp only [map_mul]
      ring
    rw [hmul, coeff_C_mul_X_pow]
    by_cases hm : m = j
    · subst hm
      simp
    · simp [Ne.symm hm, hm]
  rw [Finset.sum_congr rfl hterm]
  by_cases hj : j ≤ k
  · rw [if_pos hj, Finset.sum_ite_eq' (Finset.range (k + 1)) j,
      if_pos (Finset.mem_range.mpr (by omega))]
  · rw [if_neg hj, Finset.sum_ite_eq' (Finset.range (k + 1)) j,
      if_neg (by simp [Finset.mem_range]; omega), mul_zero]

private lemma xyCoeff_squareChain (k i j : ℕ) :
    xyCoeff (squareChain k) i j =
      if j ≤ k ∧ k - 1 ≤ i then
        (k.choose j : ℤ) * (basePoly ^ (k - j)).coeff (i - (k - 1))
      else 0 := by
  unfold xyCoeff
  rw [squareChain_coeff]
  by_cases hj : j ≤ k
  · rw [if_pos hj, coeff_X_pow_mul']
    by_cases hi : k - 1 ≤ i
    · rw [if_pos hi, if_pos ⟨hj, hi⟩, coeff_C_mul]
    · rw [if_neg hi, if_neg (by tauto)]
  · rw [if_neg hj, coeff_zero, if_neg (by tauto)]

private lemma xyCoeff_squareChain_nonneg (k i j : ℕ) :
    0 ≤ xyCoeff (squareChain k) i j := by
  rw [xyCoeff_squareChain]
  split_ifs
  · exact mul_nonneg (Nat.cast_nonneg _) (basePoly_pow_coeff_nonneg _ _)
  · exact le_rfl

private lemma xyCoeff_perturb (D : Bivariate) (k i j : ℕ) :
    xyCoeff (C ((X : Polynomial ℤ) ^ (2 * k - 1)) * (X * D)) i j =
      if 1 ≤ j ∧ 2 * k - 1 ≤ i then
        xyCoeff D (i - (2 * k - 1)) (j - 1)
      else 0 := by
  unfold xyCoeff
  rw [coeff_C_mul]
  cases j with
  | zero =>
    simp
  | succ b =>
    rw [coeff_X_mul, coeff_X_pow_mul']
    by_cases hi : 2 * k - 1 ≤ i
    · simp [hi]
    · simp [hi]

private lemma perturb_exists (D : Bivariate) (hD : D ≠ 0) :
    ∃ bound : ℕ, ∀ k ≥ bound,
      ∃ Q : Bivariate, Q ≠ squareChain k ∧
        (∀ i j, 0 ≤ xyCoeff Q i j) ∧
        (∀ i j, xyCoeff Q i j = 0 ↔ xyCoeff (squareChain k) i j = 0) ∧
        Q - squareChain k = C ((X : Polynomial ℤ) ^ (2 * k - 1)) * (X * D) := by
  let dY : ℕ := D.natDegree
  let dX : ℕ := (Finset.range (dY + 1)).sup (fun b => (D.coeff b).natDegree)
  let M : ℕ := (Finset.range (dY + 1)).sup
    (fun b => (Finset.range (dX + 1)).sup (fun a => (xyCoeff D a b).natAbs))
  refine ⟨max (dX + 3 * dY + 10) (M + dY + 2), ?_⟩
  intro k hk
  let E : Bivariate := C ((X : Polynomial ℤ) ^ (2 * k - 1)) * (X * D)
  have hdom : ∀ i j, xyCoeff E i j ≠ 0 →
      (k : ℤ) ≤ xyCoeff (squareChain k) i j ∧ -(M : ℤ) ≤ xyCoeff E i j := by
    intro i j hEij
    have hEij' := hEij
    rw [xyCoeff_perturb] at hEij'
    have hcond : 1 ≤ j ∧ 2 * k - 1 ≤ i := by
      by_contra hc
      rw [if_neg hc] at hEij'
      exact hEij' rfl
    rw [if_pos hcond] at hEij'
    set a := i - (2 * k - 1)
    set b := j - 1
    have hDb : D.coeff b ≠ 0 := by
      intro hb
      apply hEij'
      simp [xyCoeff, hb]
    have hb_le : b ≤ dY := le_natDegree_of_ne_zero hDb
    have ha_le : a ≤ dX := by
      have h1 : a ≤ (D.coeff b).natDegree := le_natDegree_of_ne_zero hEij'
      have h2 : (D.coeff b).natDegree ≤ dX :=
        Finset.le_sup (f := fun b' => (D.coeff b').natDegree)
          (Finset.mem_range.mpr (by omega))
      omega
    have hM_le : (xyCoeff D a b).natAbs ≤ M := by
      have h1 : (xyCoeff D a b).natAbs ≤
          (Finset.range (dX + 1)).sup (fun a' => (xyCoeff D a' b).natAbs) :=
        Finset.le_sup (f := fun a' => (xyCoeff D a' b).natAbs)
          (Finset.mem_range.mpr (by omega))
      have h2 : (Finset.range (dX + 1)).sup (fun a' => (xyCoeff D a' b).natAbs) ≤ M :=
        Finset.le_sup (f := fun b' =>
          (Finset.range (dX + 1)).sup (fun a' => (xyCoeff D a' b').natAbs))
          (Finset.mem_range.mpr (by omega))
      omega
    have hjk : j < k := by omega
    have hsc_ge : (k : ℤ) ≤ xyCoeff (squareChain k) i j := by
      rw [xyCoeff_squareChain, if_pos ⟨by omega, by omega⟩]
      have hch : (k : ℤ) ≤ (k.choose j : ℤ) := by
        exact_mod_cast choose_ge_self hcond.1 hjk
      have hbp : 1 ≤ (basePoly ^ (k - j)).coeff (i - (k - 1)) :=
        basePoly_pow_coeff_pos (k - j) (i - (k - 1)) (by omega) (by omega)
      have hmul : (k : ℤ) * 1 ≤ (k.choose j : ℤ) * (basePoly ^ (k - j)).coeff (i - (k - 1)) :=
        mul_le_mul hch hbp (by omega) (by omega)
      linarith
    have hE_eq : xyCoeff E i j = xyCoeff D a b := by
      rw [xyCoeff_perturb, if_pos hcond]
    rw [hE_eq]
    exact ⟨hsc_ge, by omega⟩
  refine ⟨squareChain k + E, ?_, ?_, ?_, add_sub_cancel_left (squareChain k) E⟩
  · intro heq
    have hE0 : E = 0 := add_left_cancel (heq.trans (add_zero (squareChain k)).symm)
    have hCne : (C ((X : Polynomial ℤ) ^ (2 * k - 1)) : Bivariate) ≠ 0 := by
      rw [ne_eq, C_eq_zero]
      exact pow_ne_zero _ X_ne_zero
    have hXne : (X : Bivariate) ≠ 0 := X_ne_zero
    exact mul_ne_zero hCne (mul_ne_zero hXne hD) hE0
  · intro i j
    have hadd : xyCoeff (squareChain k + E) i j =
        xyCoeff (squareChain k) i j + xyCoeff E i j := by
      simp [xyCoeff]
    rw [hadd]
    by_cases hEij : xyCoeff E i j = 0
    · rw [hEij, add_zero]
      exact xyCoeff_squareChain_nonneg k i j
    · obtain ⟨hsc_ge, habs⟩ := hdom i j hEij
      omega
  · intro i j
    have hadd : xyCoeff (squareChain k + E) i j =
        xyCoeff (squareChain k) i j + xyCoeff E i j := by
      simp [xyCoeff]
    rw [hadd]
    by_cases hEij : xyCoeff E i j = 0
    · rw [hEij, add_zero]
    · obtain ⟨hsc_ge, habs⟩ := hdom i j hEij
      constructor <;> intro h <;> omega

end OMA.P_mo_173259

theorem OMA.solution : type_of% @OMA.S_mo_173259.main :=
  ⟨OMA.P_mo_173259.linearY_unique, OMA.P_mo_173259.perturb_exists⟩
