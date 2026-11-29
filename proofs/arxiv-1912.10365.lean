import OMAStatements.S_arxiv_1912_10365

open OMA.S_arxiv_1912_10365 Polynomial
open scoped BigOperators

private abbrev F₂ := ZMod 2

private noncomputable def place : Polynomial F₂ := X ^ 2 + X + 1

private theorem place_monic : place.Monic := by
  unfold place
  apply Monic.add_of_left
  · apply Monic.add_of_left
    · exact monic_X_pow 2
    · simp
  · rw [degree_add_eq_left_of_degree_lt (by simp)]
    simp

private theorem place_degree : place.natDegree = 2 := by
  unfold place
  have h : (X : Polynomial F₂).degree < (X ^ 2 : Polynomial F₂).degree := by simp
  rw [natDegree_add_eq_left_of_degree_lt]
  · rw [natDegree_add_eq_left_of_degree_lt h]
    simp
  · rw [degree_add_eq_left_of_degree_lt h]
    simp

private theorem place_prime : Irreducible place := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [place_degree]
    decide
  · intro a
    have ha : a = 0 ∨ a = 1 := by
      fin_cases a
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases ha with rfl | rfl <;>
      simp [Polynomial.IsRoot, place, show (1 + 1 : F₂) = 0 by decide]

private theorem sum_functions (d : ℕ) (g : (Fin (d + 1) → F₂) → Polynomial F₂) :
    (∑ c, g c) =
      (∑ c : Fin d → F₂, g (Fin.cons 0 c)) + ∑ c : Fin d → F₂, g (Fin.cons 1 c) := by
  let e := Fin.consEquiv (fun _ : Fin (d + 1) => F₂)
  calc
    (∑ c, g c) = ∑ a : F₂ × (Fin d → F₂), g (e a) :=
      (Fintype.sum_equiv e _ _ (fun _ => rfl)).symm
    _ = _ := by
      rw [Fintype.sum_prod_type]
      exact Fin.sum_univ_two (fun a : Fin 2 => ∑ c : Fin d → F₂, g (Fin.cons a c))

private theorem ordinary_zero : ordinaryPowerSum F₂ 1 0 = 1 := by
  simp [ordinaryPowerSum, Finset.univ_unique]

private theorem ordinary_one : ordinaryPowerSum F₂ 1 1 = 1 := by
  simp [ordinaryPowerSum, sum_functions, Finset.univ_unique]
  have h : (2 : Polynomial F₂) = 0 := by exact CharP.cast_eq_zero (Polynomial F₂) 2
  linear_combination X * h

private theorem ordinary_two : ordinaryPowerSum F₂ 1 2 = 0 := by
  simp [ordinaryPowerSum, sum_functions, Finset.univ_unique, Fin.sum_univ_succ,
    ← C_mul_X_pow_eq_monomial]
  have h : (2 : Polynomial F₂) = 0 := by exact CharP.cast_eq_zero (Polynomial F₂) 2
  linear_combination (2 * X^2 + X + 1) * h

private theorem ordinary_three : ordinaryPowerSum F₂ 1 3 = 0 := by
  simp [ordinaryPowerSum, sum_functions, Finset.univ_unique, Fin.sum_univ_succ,
    ← C_mul_X_pow_eq_monomial]
  have h : (2 : Polynomial F₂) = 0 := by exact CharP.cast_eq_zero (Polynomial F₂) 2
  simp only [show (2 : Fin 3) = Fin.succ (Fin.succ 0) from rfl, Fin.cons_succ,
    Fin.cons_zero, map_zero, map_one, zero_mul, one_mul, add_zero]
  linear_combination (4 * X^3 + 2 * X^2 + 2 * X + 2) * h

private theorem zero_value : integerValue place [1, 1, 1] = 0 := by
  have h : (2 : Polynomial F₂) = 0 := by exact CharP.cast_eq_zero (Polynomial F₂) 2
  simp [integerValue, place_degree, nestedSum, Finset.sum_range_succ, powerSum,
    ordinary_zero, ordinary_one, ordinary_two, ordinary_three]
  linear_combination (place^2 - place) * h

private def exponent : AdicExponent 2 (2 ^ 1) place.natDegree where
  rep := fun _ => 1
  reduced := by
    intro n
    have hp : 0 < 2 ^ n := by positivity
    simp [modulus, place_degree]
    omega
  compatible := by
    intro n
    have hp : 0 < 2 ^ n := by positivity
    apply Nat.mod_eq_of_lt
    simp [modulus, place_degree]
    omega

private theorem exponent_unique (m : ℕ) (hm : isNegativeInteger exponent m) : m = 1 := by
  have h := hm.2 m
  change 1 = m % modulus 2 (2 ^ 1) place.natDegree m at h
  have hmPow : m < 2 ^ m := m.lt_two_pow_self
  have hlt : m < modulus 2 (2 ^ 1) place.natDegree m := by
    simp [modulus, place_degree]
    omega
  rwa [Nat.mod_eq_of_lt hlt, eq_comm] at h

private theorem above_imp (b k : ℕ) (h : aboveDigitBound 2 1 1 b k) :
    1 + k < b := by
  obtain ⟨j, hj, h⟩ := h
  have hj' : j = 0 := by omega
  subst j
  have hd : (Nat.digits 2 1).sum = 1 := by decide
  simpa [hd] using h

private theorem not_trivial :
    ¬ trivialZero (fun _ : Fin 3 => exponent) := by
  intro h
  rcases h with ⟨i, m, hm, hb⟩ | ⟨i, j, m, n, _, hm, _, hh, hb, _⟩
  · have he := exponent_unique m hm
    subst m
    have hi := above_imp _ _ hb
    rw [place_degree] at hi
    omega
  · have he := exponent_unique m hm
    subst m
    have hi := above_imp _ _ hb
    rw [place_degree] at hh
    omega

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1912_10365.main) := by
  intro hypothesis
  have h := hypothesis F₂ 2 1 (by decide) (by decide) (by decide) place
    place_monic place_prime 3 (by decide) (fun _ => exponent)
  have hz : vanishes place (fun _ : Fin 3 => exponent) := by
    intro k
    refine ⟨0, fun n _ => ?_⟩
    change place ^ k ∣ integerValue place (List.ofFn fun _ : Fin 3 => 1)
    rw [show List.ofFn (fun _ : Fin 3 => (1 : ℕ)) = [1, 1, 1] from rfl, zero_value]
    exact dvd_zero _
  rcases h.mp hz with ⟨_, ht⟩ | ⟨h3, _⟩
  · exact not_trivial ht
  · omega
