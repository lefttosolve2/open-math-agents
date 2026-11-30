import OMAStatements.S_mo_159681
import Mathlib

namespace OMA.B159681

open MvPolynomial

theorem not_dvd : ¬ (X 1 : MvPolynomial (Fin 2) ℤ) ∣ X 0 := by
  intro h
  have := map_dvd (MvPolynomial.eval (fun i : Fin 2 => if i = 0 then (1 : ℤ) else 0)) h
  simp at this

theorem irr : Irreducible (X 0 ^ 4 + X 1 ^ 3 * X 2 : MvPolynomial (Fin 3) ℤ) := by
  rw [← MulEquiv.irreducible_iff (MvPolynomial.finSuccEquiv ℤ 2)]
  have h1 : finSuccEquiv ℤ 2 (X 1) = Polynomial.C (X 0) := finSuccEquiv_X_succ (j := 0)
  have h2 : finSuccEquiv ℤ 2 (X 2) = Polynomial.C (X 1) := finSuccEquiv_X_succ (j := 1)
  have e : finSuccEquiv ℤ 2 (X 0 ^ 4 + X 1 ^ 3 * X 2) =
      Polynomial.X ^ 4 + Polynomial.C (X 0 ^ 3 * X 1) := by
    rw [map_add, map_pow, map_mul, map_pow, finSuccEquiv_X_zero, h1, h2, map_mul, map_pow]
  rw [e]
  have hX : Prime (X 1 : MvPolynomial (Fin 2) ℤ) := X_prime
  have hmem : (X 0 ^ 3 * X 1 : MvPolynomial (Fin 2) ℤ) ∈ Ideal.span {X 1} :=
    Ideal.mem_span_singleton.2 (dvd_mul_left _ _)
  refine Polynomial.IsEisensteinAt.irreducible (𝓟 := Ideal.span {X 1}) ⟨?_, ?_, ?_⟩
    ((Ideal.span_singleton_prime hX.ne_zero).2 hX)
    (Polynomial.monic_X_pow_add_C _ (by norm_num)).isPrimitive
    (by rw [Polynomial.natDegree_X_pow_add_C]; norm_num)
  · rw [(Polynomial.monic_X_pow_add_C _ (by norm_num)).leadingCoeff, Ideal.mem_span_singleton]
    intro h
    exact hX.not_isUnit (isUnit_of_dvd_one h)
  · intro n hn
    rw [Polynomial.natDegree_X_pow_add_C] at hn
    simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C]
    split_ifs <;> first | omega | simp [hmem]
  · simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C, if_pos rfl]
    simp only [show (0 : ℕ) ≠ 4 by norm_num, if_false, zero_add]
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    intro h
    rw [pow_two] at h
    have h3 : (X 1 : MvPolynomial (Fin 2) ℤ) ∣ X 0 ^ 3 :=
      (mul_dvd_mul_iff_right hX.ne_zero).1 h
    exact not_dvd (hX.dvd_of_dvd_pow h3)

theorem hom : (X 0 ^ 4 + X 1 ^ 3 * X 2 : MvPolynomial (Fin 3) ℤ).IsHomogeneous 4 := by
  have h0 : IsHomogeneous (X 0 ^ 4 : MvPolynomial (Fin 3) ℤ) 4 := by
    simpa using (isHomogeneous_X ℤ (0 : Fin 3)).pow 4
  have h1 : IsHomogeneous (X 1 ^ 3 : MvPolynomial (Fin 3) ℤ) 3 := by
    simpa using (isHomogeneous_X ℤ (1 : Fin 3)).pow 3
  exact h0.add (h1.mul (isHomogeneous_X ℤ (2 : Fin 3)))

theorem count (p : ℕ) (hp : 0 < p) :
    p ^ 7 ≤ OMA.S_mo_159681.rho (X 0 ^ 4 + X 1 ^ 3 * X 2) (p ^ 3) := by
  unfold OMA.S_mo_159681.rho
  have hlt : ∀ a : Fin (p ^ 2), p * a.val < p ^ 3 := by
    intro a
    have := a.2
    calc p * a.val < p * p ^ 2 := Nat.mul_lt_mul_of_pos_left this hp
      _ = p ^ 3 := by ring
  let φ : Fin (p ^ 2) × Fin (p ^ 2) × Fin (p ^ 3) →
      {v : Fin 3 → Fin (p ^ 3) // ((p ^ 3 : ℕ) : ℤ) ∣
        MvPolynomial.eval (fun i => ((v i).val : ℤ)) (X 0 ^ 4 + X 1 ^ 3 * X 2)} :=
    fun t => ⟨![⟨p * t.1.val, hlt t.1⟩, ⟨p * t.2.1.val, hlt t.2.1⟩, t.2.2], by
      simp only [map_add, map_pow, map_mul, MvPolynomial.eval_X]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      push_cast
      exact Dvd.intro ((p : ℤ) * (t.1.val : ℤ) ^ 4 + (t.2.1.val : ℤ) ^ 3 * (t.2.2.val : ℤ))
        (by ring)⟩
  have hinj : Function.Injective φ := by
    rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h
    have h0 := congrArg (fun v => ((v.1 0).val)) h
    have h1 := congrArg (fun v => ((v.1 1).val)) h
    have h2 := congrArg (fun v => ((v.1 2).val)) h
    simp only [φ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] at h0 h1 h2
    have ha : a.val = a'.val := Nat.eq_of_mul_eq_mul_left hp h0
    have hb : b.val = b'.val := Nat.eq_of_mul_eq_mul_left hp h1
    rw [Fin.ext ha, Fin.ext hb, Fin.ext h2]
  have hc : Nat.card (Fin (p ^ 2) × Fin (p ^ 2) × Fin (p ^ 3)) = p ^ 2 * (p ^ 2 * p ^ 3) := by
    simp [Nat.card_prod]
  calc p ^ 7 = p ^ 2 * (p ^ 2 * p ^ 3) := by ring
    _ = Nat.card (Fin (p ^ 2) × Fin (p ^ 2) × Fin (p ^ 3)) := hc.symm
    _ ≤ _ := Nat.card_le_card_of_injective φ hinj

end OMA.B159681

open MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_159681.main := by
  intro H
  obtain ⟨C, hC, hb⟩ := H (X 0 ^ 4 + X 1 ^ 3 * X 2) 4 OMA.B159681.irr OMA.B159681.hom
    (by norm_num)
  obtain ⟨n, hn⟩ := exists_nat_gt C
  obtain ⟨p, hpn, hp⟩ := Nat.exists_infinite_primes n
  have h1 := hb p 3 hp le_rfl
  have h2 := OMA.B159681.count p hp.pos
  have h3 : ((p : ℝ)) ^ 7 ≤ C * (p : ℝ) ^ 6 := by
    have : ((p ^ 7 : ℕ) : ℝ) ≤ (OMA.S_mo_159681.rho (X 0 ^ 4 + X 1 ^ 3 * X 2) (p ^ 3) : ℝ) := by
      exact_mod_cast h2
    push_cast at this
    norm_num at h1
    linarith
  have hp6 : (0 : ℝ) < (p : ℝ) ^ 6 := by
    have : (0 : ℝ) < p := by exact_mod_cast hp.pos
    positivity
  have hpC : (p : ℝ) ≤ C := by
    have : (p : ℝ) * (p : ℝ) ^ 6 ≤ C * (p : ℝ) ^ 6 := by
      calc (p : ℝ) * (p : ℝ) ^ 6 = (p : ℝ) ^ 7 := by ring
        _ ≤ _ := h3
    exact le_of_mul_le_mul_right this hp6
  have : (n : ℝ) ≤ p := by exact_mod_cast hpn
  linarith
