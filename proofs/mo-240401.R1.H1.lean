import OMAReductions.R_mo_240401_R1

/- Credit: @bigdegenenergy. -/

open OMA.S_mo_240401
open scoped BigOperators

private lemma linear_coeffs (d : ℕ) :
    (((1 : Polynomial ℤ) - Polynomial.X) ^ d).coeff 0 = 1 ∧
    (((1 : Polynomial ℤ) - Polynomial.X) ^ d).coeff 1 = -(d : ℤ) := by
  induction d with
  | zero => simp [Polynomial.coeff_one]
  | succ d ih =>
      constructor
      · rw [pow_succ, Polynomial.mul_coeff_zero, ih.1]
        simp
      · rw [pow_succ, Polynomial.mul_coeff_one, ih.1, ih.2]
        simp [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_one]

private lemma head_entries {n m : ℕ} {X : Complex m} (hp : PureComplex X n) :
    gEntry (hPolynomial X (n + 1)) 0 = 1 ∧
    gEntry (hPolynomial X (n + 1)) 1 = (m : ℤ) - (n + 2 : ℕ) := by
  classical
  let f (j : ℕ) := (Finset.univ.filter fun s : Finset (Fin m) => X s ∧ s.card = j).card
  have hf0 : f 0 = 1 := by
    have hs : (Finset.univ.filter fun s : Finset (Fin m) => X s ∧ s.card = 0) = {∅} := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.card_eq_zero,
        Finset.mem_singleton]
      refine ⟨And.right, ?_⟩
      rintro rfl
      exact ⟨hp.1, rfl⟩
    dsimp only [f]
    rw [hs, Finset.card_singleton]
  have hf1 : f 1 = m := by
    have hs : (Finset.univ.filter fun s : Finset (Fin m) => X s ∧ s.card = 1) =
        Finset.univ.image (fun v : Fin m => ({v} : Finset (Fin m))) := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨_, hc⟩
        obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hc
        exact ⟨v, rfl⟩
      · rintro ⟨v, rfl⟩
        exact ⟨hp.2.1 v, Finset.card_singleton _⟩
    dsimp only [f]
    rw [hs, Finset.card_image_of_injective _ Finset.singleton_injective]
    simp
  let P (j : ℕ) := Polynomial.C (f j : ℤ) * Polynomial.X ^ j *
    ((1 : Polynomial ℤ) - Polynomial.X) ^ (n + 1 - j)
  have hc (i j : ℕ) : (P j).coeff i =
      if j ≤ i then (f j : ℤ) *
        (((1 : Polynomial ℤ) - Polynomial.X) ^ (n + 1 - j)).coeff (i - j) else 0 := by
    dsimp only [P]
    rw [mul_right_comm, Polynomial.coeff_mul_X_pow']
    simp only [Polynomial.coeff_C_mul]
  have hsum (i : ℕ) (hi : i ≤ 1) :
      (hPolynomial X (n + 1)).coeff i = (P 0).coeff i + (P 1).coeff i := by
    change (∑ j ∈ Finset.range (n + 1 + 1), P j).coeff i = _
    rw [Polynomial.finsetSum_coeff, Finset.sum_range_succ', Finset.sum_range_succ']
    have hz : (∑ j ∈ Finset.range n, (P (j + 1 + 1)).coeff i) = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      rw [hc, if_neg (by omega)]
    rw [hz]
    simp [add_comm]
  have h0 : (hPolynomial X (n + 1)).coeff 0 = 1 := by
    rw [hsum 0 (by omega), hc, hc, hf0]
    simp [(linear_coeffs (n + 1)).1]
  have h1 : (hPolynomial X (n + 1)).coeff 1 = (m : ℤ) - (n + 1 : ℕ) := by
    rw [hsum 1 (by omega), hc, hc, hf0, hf1]
    simp [(linear_coeffs (n + 1)).2, (linear_coeffs n).1]
    ring
  refine ⟨h0, ?_⟩
  change (hPolynomial X (n + 1)).coeff 1 - (hPolynomial X (n + 1)).coeff 0 = _
  rw [h1, h0]
  push_cast
  ring

private lemma deg_eq_zero {q : ℕ} (a : Fin q → ℕ) : degree a = 0 ↔ a = 0 := by
  rw [degree, Finset.sum_eq_zero_iff_of_nonneg (fun v _ => Nat.zero_le (a v))]
  simp [funext_iff]

private lemma deg_eq_one {q : ℕ} (a : Fin q → ℕ) :
    degree a = 1 ↔ ∃ v, Pi.single v 1 = a := by
  classical
  constructor
  · intro h
    have hp : 0 < ∑ v, a v := by change 0 < degree a; omega
    obtain ⟨v, hv, hpos⟩ := Finset.sum_pos_iff.mp hp
    have hadd := Finset.add_sum_erase Finset.univ a hv
    change a v + (∑ w ∈ Finset.univ.erase v, a w) = degree a at hadd
    have hv1 : a v = 1 := by omega
    have hrest : (∑ w ∈ Finset.univ.erase v, a w) = 0 := by omega
    have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun w _ => Nat.zero_le (a w))).1 hrest
    refine ⟨v, funext fun w => ?_⟩
    by_cases h : w = v
    · subst w
      simp [hv1]
    · rw [Pi.single_eq_of_ne h, hz w (by simp [h])]
  · rintro ⟨v, rfl⟩
    exact Fintype.sum_pi_single' v 1

/-- The constant monomial and the coordinate variables give the required layers. -/
theorem OMA.solution : OMA.R_mo_240401_R1.H1 := by
  classical
  intro n m X hp hm
  let q := m - (n + 2)
  let k := min 1 ((n + 1) / 2)
  let U : Finset (Fin q → ℕ) := Finset.univ.image (fun v : Fin q => Pi.single v 1)
  let L : Finset (Fin q → ℕ) := (insert 0 U).filter (fun a => degree a ≤ k)
  have hU (a : Fin q → ℕ) : a ∈ U ↔ degree a = 1 := by
    simp only [U, Finset.mem_image, Finset.mem_univ, true_and, deg_eq_one]
  have hk : k ≤ 1 := min_le_left _ _
  have hL (a : Fin q → ℕ) : a ∈ L ↔ degree a ≤ k := by
    simp only [L, Finset.mem_filter, Finset.mem_insert, hU, ← deg_eq_zero a]
    omega
  have hcardU : U.card = q := by
    have hinj : Function.Injective (fun v : Fin q => Pi.single (M := fun _ => ℕ) v 1) := by
      intro v w he
      by_contra hne
      have he' := congrFun he v
      simp [Pi.single_eq_of_ne hne] at he'
    dsimp only [U]
    rw [Finset.card_image_of_injective _ hinj]
    simp
  have hg := head_entries hp
  refine ⟨L, hL, ?_⟩
  intro i hi
  change i ≤ k at hi
  have hcase : i = 0 ∨ i = 1 := by omega
  rcases hcase with rfl | rfl
  · have he : (L.filter fun a => degree a = 0) = {0} := by
      ext a
      simp only [Finset.mem_filter, hL, Finset.mem_singleton, ← deg_eq_zero a]
      omega
    rw [he, Finset.card_singleton, hg.1]
    rfl
  · have he : (L.filter fun a => degree a = 1) = U := by
      ext a
      simp only [Finset.mem_filter, hL, hU]
      omega
    rw [he, hcardU, hg.2]
    exact Int.ofNat_sub hm
