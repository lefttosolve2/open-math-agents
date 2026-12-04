import OMAStatements.S_mo_112662
import Mathlib

open MvPolynomial

private theorem ne0 {p : MvPolynomial (Fin 2) ℤ} (h : eval ![2, 1] p ≠ 0) : p ≠ 0 :=
  fun e => h (by rw [e, map_zero])

private theorem sqf : Squarefree ((C 2 * X 0 * X 1) * (X 0 ^ 2 - X 1 ^ 2) * (X 0 ^ 2 + X 1 ^ 2) :
    MvPolynomial (Fin 2) ℤ) := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hx0 : Prime (X 0 : MvPolynomial (Fin 2) ℤ) :=
    (MulEquiv.prime_iff (finSuccEquiv ℤ 1).toMulEquiv).mp
      (show Prime (finSuccEquiv ℤ 1 (X 0)) by
        rw [finSuccEquiv_X_zero]; exact Polynomial.prime_X)
  have hx1 : Prime (X 1 : MvPolynomial (Fin 2) ℤ) :=
    (MulEquiv.prime_iff (renameEquiv ℤ (Equiv.swap (0 : Fin 2) 1)).toMulEquiv).mp
      (show Prime (renameEquiv ℤ (Equiv.swap (0 : Fin 2) 1) (X 1)) by simpa using hx0)
  have h2 : Prime (2 : MvPolynomial (Fin 2) ℤ) := by
    rw [← map_ofNat (C : ℤ →+* MvPolynomial (Fin 2) ℤ) 2, MvPolynomial.prime_C_iff]
    exact Int.prime_two
  rw [squarefree_iff_irreducible_sq_not_dvd_of_ne_zero (ne0 (by norm_num))]
  rintro p hp ⟨s, hs⟩
  have hp' : Prime p := UniqueFactorizationMonoid.irreducible_iff_prime.mp hp
  have hd : p ∣ pderiv 0 ((C 2 * X 0 * X 1) * (X 0 ^ 2 - X 1 ^ 2) * (X 0 ^ 2 + X 1 ^ 2) :
      MvPolynomial (Fin 2) ℤ) :=
    ⟨2 * pderiv 0 p * s + p * pderiv 0 s, by rw [hs]; simp only [pderiv_mul]; ring⟩
  have h8 : p ∣ (2 ^ 3 * X 0 ^ 5 * X 1 : MvPolynomial (Fin 2) ℤ) := by
    have e : X 0 * pderiv 0 ((C 2 * X 0 * X 1) * (X 0 ^ 2 - X 1 ^ 2) * (X 0 ^ 2 + X 1 ^ 2) :
          MvPolynomial (Fin 2) ℤ)
        - (C 2 * X 0 * X 1) * (X 0 ^ 2 - X 1 ^ 2) * (X 0 ^ 2 + X 1 ^ 2)
        = 2 ^ 3 * X 0 ^ 5 * X 1 := by
      simp only [sq, map_sub, map_add, pderiv_mul, pderiv_C, pderiv_X_self, pderiv_X_of_ne h10]
      simp only [map_ofNat]
      ring
    rw [← e]
    exact dvd_sub (hd.mul_left _) ⟨p * s, by rw [hs]; ring⟩
  have key : ∀ q : MvPolynomial (Fin 2) ℤ, Prime q → p ∣ q →
      q * q ∣ (C 2 * X 0 * X 1) * (X 0 ^ 2 - X 1 ^ 2) * (X 0 ^ 2 + X 1 ^ 2) := by
    intro q hq h
    have h' := (hp.associated_of_dvd hq.irreducible h).symm.dvd
    exact (mul_dvd_mul h' h').trans ⟨s, hs⟩
  rcases hp'.dvd_or_dvd h8 with h | h
  · rcases hp'.dvd_or_dvd h with h | h
    · obtain ⟨t, ht⟩ := key 2 h2 (hp'.dvd_of_dvd_pow h)
      have e := congrArg (fun f => eval ![(2 : ℤ), 1] (pderiv 0 f)) ht
      rw [show (2 : MvPolynomial (Fin 2) ℤ) * 2 = C 4 by rw [map_ofNat]; norm_num] at e
      simp only [sq, map_sub, map_add, pderiv_mul, pderiv_C, pderiv_X_self,
        pderiv_X_of_ne h10] at e
      norm_num at e <;> omega
    · have := map_dvd (eval ![(3 : ℤ), 1]) (key _ hx0 (hp'.dvd_of_dvd_pow h))
      norm_num at this <;> omega
  · have := map_dvd (eval ![(1 : ℤ), 3]) (key _ hx1 h)
    norm_num at this <;> omega

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_112662.main) := by
  intro h
  have h1 := squarefree_mul_iff.mp sqf
  have h2 := (squarefree_mul_iff.mp h1.2.1).1
  have hx : ∀ i : Fin 2, IsHomogeneous (X i ^ 2 : MvPolynomial (Fin 2) ℤ) 2 :=
    fun i => (isHomogeneous_X _ _).pow 2
  have hr : IsHomogeneous ((C 2 * X 0 * X 1) * (X 0 ^ 2 - X 1 ^ 2) * (X 0 ^ 2 + X 1 ^ 2) :
      MvPolynomial (Fin 2) ℤ) (0 + 1 + 1 + 2 + 2) :=
    ((((isHomogeneous_C _ _).mul (isHomogeneous_X _ _)).mul (isHomogeneous_X _ _)).mul
      ((hx 0).sub (hx 1))).mul ((hx 0).add (hx 1))
  have hc : IsHomogeneous ((X 0 ^ 2 + X 1 ^ 2) ^ 2 : MvPolynomial (Fin 2) ℤ) (2 * 2) :=
    ((hx 0).add (hx 1)).pow 2
  refine h ⟨(C 2 * X 0 * X 1) ^ 2, (X 0 ^ 2 - X 1 ^ 2) ^ 2, (X 0 ^ 2 + X 1 ^ 2) ^ 2,
    ne0 ?_, ne0 ?_, h2.pow, h1.1.of_mul_left_left.pow, h1.1.of_mul_left_right.pow,
    ?_, ?_, _, sqf, ?_, ?_⟩
  · norm_num
  · norm_num
  · simp only [map_ofNat]
    ring
  · exact ⟨C 2 ^ 2 * X 0 * X 1 * (X 0 ^ 2 - X 1 ^ 2), by ring⟩
  · intro p hp
    rw [show ∀ u v w : MvPolynomial (Fin 2) ℤ, u ^ 2 * v ^ 2 * w ^ 2 = (u * v * w) ^ 2 by
      intros; ring]
    exact (hp.dvd_pow_iff_dvd two_ne_zero).symm
  · have e1 := hc.totalDegree (ne0 (by norm_num))
    have e2 := hr.totalDegree (ne0 (by norm_num))
    omega
