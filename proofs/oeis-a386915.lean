import OMAStatements.S_oeis_a386915
import Mathlib

namespace OMA.A386915Proof

open OMA.S_oeis_a386915 Polynomial

theorem quad_irr (a b c : ℤ) (ha : 0 < a) (hprim : ∀ r : ℤ, r ∣ a → r ∣ c → IsUnit r)
    (hdisc : b ^ 2 < 4 * a * c) : Irreducible (C a * X ^ 2 + C b * X + C c) := by
  have hp : (C a * X ^ 2 + C b * X + C c).IsPrimitive := by
    intro r hr
    rw [C_dvd_iff_dvd_coeff] at hr
    have h2 := hr 2
    have h0 := hr 0
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at h2 h0
    norm_num at h2 h0
    exact hprim r h2 h0
  rw [IsPrimitive.Int.irreducible_iff_irreducible_map_cast hp]
  have hm : (C a * X ^ 2 + C b * X + C c).map (Int.castRingHom ℚ) =
      C (a : ℚ) * X ^ 2 + C (b : ℚ) * X + C (c : ℚ) := by
    simp [Polynomial.map_add, Polynomial.map_mul]
  rw [hm]
  have ha' : (a : ℚ) ≠ 0 := by exact_mod_cast ha.ne'
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [natDegree_quadratic ha']; decide
  · intro x hx
    simp only [IsRoot, eval_add, eval_mul, eval_C, eval_pow, eval_X] at hx
    have hd : (b : ℚ) ^ 2 < 4 * a * c := by exact_mod_cast hdisc
    have ha2 : (0 : ℚ) < a := by exact_mod_cast ha
    nlinarith [sq_nonneg (2 * (a : ℚ) * x + b)]

theorem lin_irr (a b : ℤ) (ha : a ≠ 0) (u v : ℤ) (h : u * a + v * b = 1) :
    Irreducible (C a * X + C b) :=
  irreducible_C_mul_X_add_C ha (IsCoprime.isRelPrime ⟨u, v, h⟩)

theorem omega3 {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) :
    (p * q * r).primeFactorsList.length = 3 := by
  rw [← ArithmeticFunction.cardFactors_apply,
    ArithmeticFunction.cardFactors_mul (mul_ne_zero hp.ne_zero hq.ne_zero) hr.ne_zero,
    ArithmeticFunction.cardFactors_mul hp.ne_zero hq.ne_zero,
    ArithmeticFunction.cardFactors_apply_prime hp, ArithmeticFunction.cardFactors_apply_prime hq,
    ArithmeticFunction.cardFactors_apply_prime hr]

theorem natAbs_prime {e : ℤ} {n : ℕ} (he : e = (n : ℤ)) (h : e.natAbs.Prime) : n.Prime := by
  rw [he, Int.natAbs_natCast] at h
  exact h

theorem part1 (H : GenBunyakovsky) :
    Set.Infinite {p : ℕ | p.Prime ∧ (4 * p ^ 2 + 6 * p + 3).Prime} := by
  have h := H 2 ![X, C 4 * X ^ 2 + C 6 * X + C 3] (by
      intro i
      fin_cases i
      · exact ⟨irreducible_X, by simp⟩
      · refine ⟨quad_irr 4 6 3 (by norm_num) ?_ (by norm_num), ?_⟩
        · intro r h4 h3
          have : r ∣ 4 - 3 := dvd_sub h4 h3
          exact isUnit_of_dvd_one (by simpa using this)
        · show 0 < (C (4 : ℤ) * X ^ 2 + C 6 * X + C 3).leadingCoeff
          rw [leadingCoeff_quadratic (by norm_num)]; norm_num) (by
      intro p hp
      by_contra hc
      push_neg at hc
      have h1 := hc 1
      have h2 := hc 2
      simp [Fin.prod_univ_two] at h1 h2
      norm_num at h1 h2
      have := Int.dvd_gcd h1 h2
      norm_num at this
      have := hp.two_le
      omega)
  refine h.mono ?_
  intro m hm
  have h0 := (hm 0).2
  have h1 := (hm 1).2
  simp at h0 h1
  exact ⟨h0, natAbs_prime (by push_cast; ring) h1⟩

theorem part2 (H : GenBunyakovsky) :
    Set.Infinite {j : ℕ | (14 * j + 3).Prime ∧ (28 * j ^ 2 + 18 * j + 3).Prime ∧
      (7 * j + 2).Prime ∧ (196 * j ^ 2 + 154 * j + 31).Prime} := by
  have h := H 4 ![C 14 * X + C 3, C 28 * X ^ 2 + C 18 * X + C 3, C 7 * X + C 2,
      C 196 * X ^ 2 + C 154 * X + C 31] (by
      intro i
      fin_cases i
      · refine ⟨lin_irr 14 3 (by norm_num) (-1) 5 (by norm_num), ?_⟩
        show 0 < (C (14 : ℤ) * X + C 3).leadingCoeff
        rw [leadingCoeff_linear (by norm_num)]; norm_num
      · refine ⟨quad_irr 28 18 3 (by norm_num) ?_ (by norm_num), ?_⟩
        · intro r h28 h3
          have : r ∣ 28 - 9 * 3 := dvd_sub h28 (dvd_mul_of_dvd_right h3 9)
          exact isUnit_of_dvd_one (by simpa using this)
        · show 0 < (C (28 : ℤ) * X ^ 2 + C 18 * X + C 3).leadingCoeff
          rw [leadingCoeff_quadratic (by norm_num)]; norm_num
      · refine ⟨lin_irr 7 2 (by norm_num) 1 (-3) (by norm_num), ?_⟩
        show 0 < (C (7 : ℤ) * X + C 2).leadingCoeff
        rw [leadingCoeff_linear (by norm_num)]; norm_num
      · refine ⟨quad_irr 196 154 31 (by norm_num) ?_ (by norm_num), ?_⟩
        · intro r h196 h31
          have : r ∣ 31 * 19 - 196 * 3 :=
            dvd_sub (dvd_mul_of_dvd_left h31 19) (dvd_mul_of_dvd_left h196 3)
          exact isUnit_of_dvd_one (by simpa using this)
        · show 0 < (C (196 : ℤ) * X ^ 2 + C 154 * X + C 31).leadingCoeff
          rw [leadingCoeff_quadratic (by norm_num)]; norm_num) (by
      intro p hp
      by_contra hc
      push_neg at hc
      have h0 := hc 0
      have h1 := hc 1
      have h2 := hc 2
      simp [Fin.prod_univ_four] at h0 h1 h2
      norm_num at h0 h1 h2
      have h2n : p ∣ 84108208 := by exact_mod_cast h2
      have h1n : p ∣ 2856357 := by exact_mod_cast h1
      have h0n : p ∣ 558 := by exact_mod_cast h0
      have := Nat.dvd_gcd (Nat.dvd_gcd h0n h1n) h2n
      norm_num at this
      have := hp.two_le
      omega)
  refine h.mono ?_
  intro m hm
  have h0 := (hm 0).2
  have h1 := (hm 1).2
  have h2 := (hm 2).2
  have h3 := (hm 3).2
  simp at h0 h1 h2 h3
  exact ⟨natAbs_prime (by push_cast; ring) h0, natAbs_prime (by push_cast; ring) h1,
    natAbs_prime (by push_cast; ring) h2, natAbs_prime (by push_cast; ring) h3⟩

theorem part3 (H : GenBunyakovsky) : Set.Infinite {k : ℕ | InSeq k ∧ InSeq (k + 1)} := by
  have h := (part2 H).image (f := fun j => 14 * j + 4) (fun a _ b _ hab => by simp at hab; omega)
  refine h.mono ?_
  rintro k ⟨j, ⟨p1, p2, p3, p4⟩, rfl⟩
  constructor
  · unfold InSeq
    have e : (14 * j + 4) ^ 3 - 1 = (14 * j + 3) * 7 * (28 * j ^ 2 + 18 * j + 3) :=
      Nat.sub_eq_of_eq_add (by ring)
    rw [e]
    exact omega3 p1 (by norm_num) p2
  · unfold InSeq
    have e : (14 * j + 4 + 1) ^ 3 - 1 = 2 * (7 * j + 2) * (196 * j ^ 2 + 154 * j + 31) :=
      Nat.sub_eq_of_eq_add (by ring)
    rw [e]
    exact omega3 Nat.prime_two p3 p4

end OMA.A386915Proof

open OMA.A386915Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a386915.main :=
  fun H => ⟨part1 H, part2 H, part3 H⟩
