import OMAStatements.S_oeis_a386915

namespace OMA.A386915Aux
open Polynomial

theorem const_unit {f g : ℤ[X]} (hg : g.natDegree = 0) (hd : g ∣ f)
    (hu : ∀ d : ℤ, (∀ n, d ∣ f.coeff n) → IsUnit d) : IsUnit g := by
  rw [eq_C_of_natDegree_eq_zero hg] at hd ⊢
  exact Polynomial.isUnit_C.2 (hu _ ((Polynomial.C_dvd_iff_dvd_coeff _ _).1 hd))

theorem irr2 (a b c : ℤ) (ha : 0 < a) (hd : b ^ 2 < 4 * a * c)
    (hu : ∀ d : ℤ, (∀ n, d ∣ (C a * X ^ 2 + C b * X + C c).coeff n) → IsUnit d) :
    Irreducible (C a * X ^ 2 + C b * X + C c) := by
  set f := C a * X ^ 2 + C b * X + C c with hf
  have hdeg : f.natDegree = 2 := natDegree_quadratic ha.ne'
  refine ⟨fun h => by have := natDegree_eq_zero_of_isUnit h; omega, ?_⟩
  intro g h hgh
  have hg0 : g ≠ 0 := by rintro rfl; simp at hgh; rw [hgh] at hdeg; simp at hdeg
  have hh0 : h ≠ 0 := by rintro rfl; simp at hgh; rw [hgh] at hdeg; simp at hdeg
  have hsum : g.natDegree + h.natDegree = 2 := by rw [← natDegree_mul hg0 hh0, ← hgh, hdeg]
  by_cases e1 : g.natDegree = 0
  · exact Or.inl (const_unit e1 ⟨h, hgh⟩ hu)
  by_cases e2 : h.natDegree = 0
  · exact Or.inr (const_unit e2 ⟨g, by rw [hgh, mul_comm]⟩ hu)
  exfalso
  have eg := eq_X_add_C_of_natDegree_le_one (p := g) (by omega)
  have eh := eq_X_add_C_of_natDegree_le_one (p := h) (by omega)
  set u := g.coeff 1
  set v := g.coeff 0
  set s := h.coeff 1
  set t := h.coeff 0
  have e : f = C (u * s) * X ^ 2 + C (u * t + v * s) * X + C (v * t) := by
    rw [hgh, eg, eh]; simp only [C_mul, C_add]; ring
  have c2 := congrArg (fun p => coeff p 2) e
  have c1 := congrArg (fun p => coeff p 1) e
  have c0 := congrArg (fun p => coeff p 0) e
  simp only [hf, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at c2 c1 c0
  norm_num at c2 c1 c0
  rw [c2, c1, c0] at hd
  nlinarith [sq_nonneg (u * t - v * s)]

theorem irr1 (a b : ℤ) (ha : 0 < a)
    (hu : ∀ d : ℤ, (∀ n, d ∣ (C a * X + C b).coeff n) → IsUnit d) :
    Irreducible (C a * X + C b) := by
  set f := C a * X + C b with hf
  have hdeg : f.natDegree = 1 := natDegree_linear ha.ne'
  refine ⟨fun h => by have := natDegree_eq_zero_of_isUnit h; omega, ?_⟩
  intro g h hgh
  have hg0 : g ≠ 0 := by rintro rfl; simp at hgh; rw [hgh] at hdeg; simp at hdeg
  have hh0 : h ≠ 0 := by rintro rfl; simp at hgh; rw [hgh] at hdeg; simp at hdeg
  have hsum : g.natDegree + h.natDegree = 1 := by rw [← natDegree_mul hg0 hh0, ← hgh, hdeg]
  by_cases e1 : g.natDegree = 0
  · exact Or.inl (const_unit e1 ⟨h, hgh⟩ hu)
  · exact Or.inr (const_unit (by omega) ⟨g, by rw [hgh, mul_comm]⟩ hu)

theorem unit_of_dvd (d : ℤ) (a b : ℤ) (ha : d ∣ a) (hb : d ∣ b) (h : IsCoprime a b) : IsUnit d :=
  h.isUnit_of_dvd' ha hb


theorem unit2 (a b c : ℤ) (h : IsCoprime a c) :
    ∀ d : ℤ, (∀ n, d ∣ (C a * X ^ 2 + C b * X + C c).coeff n) → IsUnit d := by
  intro d hd
  have h0 := hd 0
  have h2 := hd 2
  simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at h0 h2
  norm_num at h0 h2
  exact h.isUnit_of_dvd' h2 h0

theorem unit1 (a b : ℤ) (h : IsCoprime a b) :
    ∀ d : ℤ, (∀ n, d ∣ (C a * X + C b).coeff n) → IsUnit d := by
  intro d hd
  have h0 := hd 0
  have h1 := hd 1
  simp only [coeff_add, coeff_C_mul, coeff_X, coeff_C] at h0 h1
  norm_num at h0 h1
  exact h.isUnit_of_dvd' h1 h0

theorem len3 (p q r : ℕ) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) :
    (p * (q * r)).primeFactorsList.length = 3 := by
  have h1 := Nat.perm_primeFactorsList_mul hp.ne_zero (mul_ne_zero hq.ne_zero hr.ne_zero)
  have h2 := Nat.perm_primeFactorsList_mul hq.ne_zero hr.ne_zero
  rw [h1.length_eq, List.length_append, h2.length_eq, List.length_append,
    Nat.primeFactorsList_prime hp, Nat.primeFactorsList_prime hq, Nat.primeFactorsList_prime hr]
  rfl

theorem notdvd (q N : ℕ) (hq : q.Prime) (h : ¬ q ∣ N) : ¬ (q : ℤ) ∣ (N : ℤ) := by
  rwa [Int.natCast_dvd_natCast]

end OMA.A386915Aux

open OMA.S_oeis_a386915 OMA.A386915Aux Polynomial in
theorem OMA.solution : type_of% @OMA.S_oeis_a386915.main := by
  intro H
  have part1 : Set.Infinite {p : ℕ | p.Prime ∧ (4 * p ^ 2 + 6 * p + 3).Prime} := by
    let f : Fin 2 → ℤ[X] := ![X, C 4 * X ^ 2 + C 6 * X + C 3]
    have hirr : ∀ i, Irreducible (f i) ∧ 0 < (f i).leadingCoeff := by
      intro i; fin_cases i
      · exact ⟨irreducible_X, by simp [f]⟩
      · refine ⟨irr2 4 6 3 (by norm_num) (by norm_num) (unit2 4 6 3 (by norm_num [Int.isCoprime_iff_gcd_eq_one])), ?_⟩
        show 0 < (C (4:ℤ) * X ^ 2 + C 6 * X + C 3).leadingCoeff
        rw [leadingCoeff_quadratic (by norm_num)]; norm_num
    have hadm : ∀ p : ℕ, p.Prime → ∃ m : ℤ, ¬ (p : ℤ) ∣ ∏ i, (f i).eval m := by
      intro q hq
      by_cases h13 : q = 13
      · subst h13; refine ⟨2, ?_⟩
        simp [f, Fin.prod_univ_two] <;> norm_num
      · refine ⟨1, ?_⟩
        have e : ∏ i, (f i).eval (1 : ℤ) = ((13 : ℕ) : ℤ) := by
          simp [f, Fin.prod_univ_two] <;> norm_num
        rw [e]
        exact notdvd q 13 hq (fun hd => h13 ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).1 hd))
    refine (H 2 f hirr hadm).mono ?_
    intro m hm
    have h0 := (hm 0).2
    have h1 := (hm 1).2
    have e0 : (f 0).eval (m : ℤ) = ((m : ℕ) : ℤ) := by simp [f]
    have e1 : (f 1).eval (m : ℤ) = ((4 * m ^ 2 + 6 * m + 3 : ℕ) : ℤ) := by simp [f]
    rw [e0, Int.natAbs_natCast] at h0
    rw [e1, Int.natAbs_natCast] at h1
    exact ⟨h0, h1⟩
  have part2 : Set.Infinite {j : ℕ | (14 * j + 3).Prime ∧ (28 * j ^ 2 + 18 * j + 3).Prime ∧
      (7 * j + 2).Prime ∧ (196 * j ^ 2 + 154 * j + 31).Prime} := by
    let f : Fin 4 → ℤ[X] := ![C 14 * X + C 3, C 28 * X ^ 2 + C 18 * X + C 3, C 7 * X + C 2,
      C 196 * X ^ 2 + C 154 * X + C 31]
    have hirr : ∀ i, Irreducible (f i) ∧ 0 < (f i).leadingCoeff := by
      intro i; fin_cases i
      · refine ⟨irr1 14 3 (by norm_num) (unit1 14 3 (by norm_num [Int.isCoprime_iff_gcd_eq_one])), ?_⟩
        show 0 < (C (14:ℤ) * X + C 3).leadingCoeff
        rw [leadingCoeff_linear (by norm_num)]; norm_num
      · refine ⟨irr2 28 18 3 (by norm_num) (by norm_num) (unit2 28 18 3 (by norm_num [Int.isCoprime_iff_gcd_eq_one])), ?_⟩
        show 0 < (C (28:ℤ) * X ^ 2 + C 18 * X + C 3).leadingCoeff
        rw [leadingCoeff_quadratic (by norm_num)]; norm_num
      · refine ⟨irr1 7 2 (by norm_num) (unit1 7 2 (by norm_num [Int.isCoprime_iff_gcd_eq_one])), ?_⟩
        show 0 < (C (7:ℤ) * X + C 2).leadingCoeff
        rw [leadingCoeff_linear (by norm_num)]; norm_num
      · refine ⟨irr2 196 154 31 (by norm_num) (by norm_num) (unit2 196 154 31 (by norm_num [Int.isCoprime_iff_gcd_eq_one])), ?_⟩
        show 0 < (C (196:ℤ) * X ^ 2 + C 154 * X + C 31).leadingCoeff
        rw [leadingCoeff_quadratic (by norm_num)]; norm_num
    have hadm : ∀ p : ℕ, p.Prime → ∃ m : ℤ, ¬ (p : ℤ) ∣ ∏ i, (f i).eval m := by
      intro q hq
      by_cases h3 : q = 3
      · subst h3; refine ⟨2, ?_⟩
        simp [f, Fin.prod_univ_four] <;> norm_num
      by_cases h2 : q = 2
      · subst h2; refine ⟨1, ?_⟩
        simp [f, Fin.prod_univ_four] <;> norm_num
      by_cases h31 : q = 31
      · subst h31; refine ⟨1, ?_⟩
        simp [f, Fin.prod_univ_four] <;> norm_num
      refine ⟨0, ?_⟩
      have e : ∏ i, (f i).eval (0 : ℤ) = ((2 * (3 * (3 * 31)) : ℕ) : ℤ) := by
        simp [f, Fin.prod_univ_four] <;> norm_num
      rw [e]
      refine notdvd q _ hq (fun hd => ?_)
      have pe : ∀ r : ℕ, r.Prime → q ∣ r → q = r := fun r hr h => (Nat.prime_dvd_prime_iff_eq hq hr).1 h
      rcases (Nat.Prime.dvd_mul hq).1 hd with h | h
      · exact h2 (pe 2 (by norm_num) h)
      rcases (Nat.Prime.dvd_mul hq).1 h with h | h
      · exact h3 (pe 3 (by norm_num) h)
      rcases (Nat.Prime.dvd_mul hq).1 h with h | h
      · exact h3 (pe 3 (by norm_num) h)
      · exact h31 (pe 31 (by norm_num) h)
    refine (H 4 f hirr hadm).mono ?_
    intro m hm
    have h0 := (hm 0).2
    have h1 := (hm 1).2
    have h2 := (hm 2).2
    have h3 := (hm 3).2
    have e0 : (f 0).eval (m : ℤ) = ((14 * m + 3 : ℕ) : ℤ) := by simp [f]
    have e1 : (f 1).eval (m : ℤ) = ((28 * m ^ 2 + 18 * m + 3 : ℕ) : ℤ) := by simp [f]
    have e2 : (f 2).eval (m : ℤ) = ((7 * m + 2 : ℕ) : ℤ) := by simp [f]
    have e3 : (f 3).eval (m : ℤ) = ((196 * m ^ 2 + 154 * m + 31 : ℕ) : ℤ) := by simp [f]
    rw [e0, Int.natAbs_natCast] at h0
    rw [e1, Int.natAbs_natCast] at h1
    rw [e2, Int.natAbs_natCast] at h2
    rw [e3, Int.natAbs_natCast] at h3
    exact ⟨h0, h1, h2, h3⟩
  refine ⟨part1, part2, ?_⟩
  refine Set.infinite_of_injOn_mapsTo (f := fun j => 14 * j + 4) (fun a _ b _ h => by simp at h; omega) ?_ part2
  rintro j ⟨p0, p1, p2, p3⟩
  refine ⟨?_, ?_⟩
  · show ((14 * j + 4) ^ 3 - 1).primeFactorsList.length = 3
    have e : (14 * j + 4) ^ 3 - 1 = (14 * j + 3) * (7 * (28 * j ^ 2 + 18 * j + 3)) := by
      have : (14 * j + 4) ^ 3 = (14 * j + 3) * (7 * (28 * j ^ 2 + 18 * j + 3)) + 1 := by ring
      omega
    rw [e]; exact len3 _ _ _ p0 (by norm_num) p1
  · show ((14 * j + 4 + 1) ^ 3 - 1).primeFactorsList.length = 3
    have e : (14 * j + 4 + 1) ^ 3 - 1 = 2 * ((7 * j + 2) * (196 * j ^ 2 + 154 * j + 31)) := by
      have : (14 * j + 4 + 1) ^ 3 = 2 * ((7 * j + 2) * (196 * j ^ 2 + 154 * j + 31)) + 1 := by ring
      omega
    rw [e]; exact len3 _ _ _ (by norm_num) p2 p3

-- The statement statements/oeis-a386915.lean is now merged upstream; this proof was re-checked against it (tools/check.sh: accepted).
