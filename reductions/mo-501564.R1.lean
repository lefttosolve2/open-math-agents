import OMAStatements.S_mo_501564

-- Reduction mo-501564.R1 of Polynomial identification of natural numbers.
-- Credit: @para1lel

namespace OMA.R_mo_501564_R1

open MvPolynomial

/-- A binary rational polynomial nonnegative on the integer lattice whose image contains
every sufficiently large natural number. Exact integral range, as in MO 9731, suffices. -/
def H1 : Prop :=
  ∃ (p : MvPolynomial (Fin 2) ℚ) (N : ℕ),
    (∀ x y : ℤ, 0 ≤ eval ![(x : ℚ), (y : ℚ)] p) ∧
    ∀ n : ℕ, N ≤ n → ∃ x y : ℤ, eval ![(x : ℚ), (y : ℚ)] p = (n : ℚ)

/-- A common nonzero denominator clears all coefficients of a binary rational polynomial. -/
def H2 : Prop :=
  ∀ p : MvPolynomial (Fin 2) ℚ, ∃ (d : ℤ) (g : MvPolynomial (Fin 2) ℤ), d ≠ 0 ∧
    map (Int.castRingHom ℚ) g = C (d : ℚ) * p

/-- Clear denominators monomial by monomial and multiply the two denominators at each sum. -/
theorem clearDenominators : H2 := by
  intro p
  induction p using MvPolynomial.induction_on' with
  | monomial s q =>
      have hden : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_ne_zero
      have hnum : (q.num : ℚ) = (q.den : ℚ) * q := by
        rw [mul_comm, ← div_eq_iff hden]
        exact q.num_div_den
      refine ⟨q.den, monomial s q.num, ?_, ?_⟩
      · exact_mod_cast q.den_ne_zero
      · rw [map_monomial, C_mul_monomial]
        simp only [Int.coe_castRingHom, Int.cast_natCast, hnum]
  | add p q hp hq =>
      obtain ⟨d, g, hd, hg⟩ := hp
      obtain ⟨e, h, he, hh⟩ := hq
      refine ⟨d * e, C e * g + C d * h, mul_ne_zero hd he, ?_⟩
      simp only [map_add, map_mul, map_C, Int.coe_castRingHom, hg, hh, Int.cast_mul]
      ring

theorem main : H1 → H2 → type_of% @OMA.S_mo_501564.main := by
  classical
  rintro ⟨p, N, hnonneg, hlarge⟩ hclear
  obtain ⟨d, g, hd, hg⟩ := hclear p
  let tail : MvPolynomial (Fin 3) ℤ := rename Fin.castSucc g - C d * X 2
  let initial : MvPolynomial (Fin 3) ℤ := ∏ j ∈ Finset.range N, (X 2 - C (j : ℤ))
  refine ⟨tail * initial, ?_⟩
  have hdQ : (d : ℚ) ≠ 0 := by exact_mod_cast hd
  have hval (x y : ℤ) :
      (↑(eval ![x, y] g) : ℚ) = (d : ℚ) * eval ![(x : ℚ), (y : ℚ)] p := by
    have hc : (Int.castRingHom ℚ) ∘ ![x, y] = ![(x : ℚ), (y : ℚ)] := by
      funext i
      fin_cases i <;> rfl
    change (Int.castRingHom ℚ) (eval ![x, y] g) = _
    rw [eval₂_comp, ← eval_map, hg, hc]
    simp
  have hzero (x y n : ℤ) :
      eval ![x, y, n] tail = 0 ↔
        eval ![(x : ℚ), (y : ℚ)] p = (n : ℚ) := by
    have hc : ![x, y, n] ∘ (Fin.castSucc : Fin 2 → Fin 3) = ![x, y] := by
      funext i
      fin_cases i <;> rfl
    dsimp only [tail]
    rw [map_sub, eval_rename, hc, map_mul, eval_C, eval_X]
    change eval ![x, y] g - d * n = 0 ↔ _
    rw [sub_eq_zero]
    constructor
    · intro hz
      have h : (↑(eval ![x, y] g) : ℚ) = (d : ℚ) * (n : ℚ) := by exact_mod_cast hz
      rw [hval] at h
      exact mul_left_cancel₀ hdQ h
    · intro h
      have hz := hval x y
      rw [h] at hz
      exact_mod_cast hz
  have hinitial (x y n : ℤ) :
      eval ![x, y, n] initial = 0 ↔ ∃ j ∈ Finset.range N, n = (j : ℤ) := by
    dsimp only [initial]
    rw [map_prod, Finset.prod_eq_zero_iff]
    simp [sub_eq_zero]
  intro n
  constructor
  · intro hn
    by_cases hN : N ≤ n.toNat
    · obtain ⟨x, y, hxy⟩ := hlarge n.toNat hN
      have hcast : (n.toNat : ℚ) = (n : ℚ) := by
        exact_mod_cast Int.toNat_of_nonneg hn
      rw [hcast] at hxy
      exact ⟨x, y, by rw [map_mul, (hzero x y n).mpr hxy, zero_mul]⟩
    · refine ⟨0, 0, ?_⟩
      have h := (hinitial 0 0 n).mpr
        ⟨n.toNat, Finset.mem_range.mpr (Nat.lt_of_not_ge hN), (Int.toNat_of_nonneg hn).symm⟩
      rw [map_mul, h, mul_zero]
  · rintro ⟨x, y, hxy⟩
    rw [map_mul, mul_eq_zero] at hxy
    rcases hxy with htail | hsmall
    · have h := hnonneg x y
      rw [(hzero x y n).mp htail] at h
      exact_mod_cast h
    · obtain ⟨j, _, rfl⟩ := (hinitial x y n).mp hsmall
      exact Int.natCast_nonneg j

end OMA.R_mo_501564_R1
