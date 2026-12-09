import OMAStatements.S_mo_78210

-- Crux: For every commutative local ring R, every unit u of R, all k n : ℕ,
-- and every a : R, if 1 ≤ k, n ≤ k + k, a ∈ (maximalIdeal R)^k, and
-- (u : R) - 1 = 2 * a, then there exists a unit v of R with (v : R) - 1 ∈ (maximalIdeal R)^k and
-- (↑(v^2) : R) - (u : R) ∈ (maximalIdeal R)^n.

open IsLocalRing OMA.S_mo_78210

private theorem square_lift {R : Type} [CommRing R] [IsLocalRing R]
    (u : Rˣ) (k n : ℕ) (a : R) (hk : 1 ≤ k) (hn : n ≤ k + k)
    (ha : a ∈ maximalIdeal R ^ k) (hu : (u : R) - 1 = 2 * a) :
    ∃ v : Rˣ, (v : R) - 1 ∈ maximalIdeal R ^ k ∧ (↑(v ^ 2) : R) - (u : R) ∈ maximalIdeal R ^ n := by
  have haI : a ∈ maximalIdeal R := by
    simpa only [pow_one] using Ideal.pow_le_pow_right hk ha
  have hv : IsUnit (1 + a) := by
    rcases IsLocalRing.isUnit_or_isUnit_of_add_one (a := 1 + a) (b := -a) (by ring) with h | h
    · exact h
    · exact ((mem_maximalIdeal _).mp ((maximalIdeal R).neg_mem haI) h).elim
  refine ⟨hv.unit, ?_, ?_⟩
  · simpa [hv.unit_spec] using ha
  rw [Units.val_pow_eq_pow_val, hv.unit_spec]
  have heq : (1 + a) ^ 2 - (u : R) = a * a := by
    linear_combination -hu
  rw [heq]
  apply Ideal.pow_le_pow_right hn
  rw [pow_add]
  exact Ideal.mul_mem_mul ha ha

private theorem character_of_approx_square {R : Type} [CommRing R] [IsLocalRing R]
    (χ : Rˣ →* ℂˣ) (n : ℕ) (hχ : IsCondExp χ n) (u v : Rˣ)
    (h : (↑(v ^ 2) : R) - (u : R) ∈ maximalIdeal R ^ n)
    (hv : (χ ^ 2) v = 1) : χ u = 1 := by
  let w := v ^ 2
  have hw : χ w = 1 := by
    simpa only [w, map_pow, MonoidHom.pow_apply] using hv
  have hm : (↑(u * w⁻¹) : R) - 1 ∈ maximalIdeal R ^ n := by
    rw [Units.val_mul, ← w.mul_inv, ← sub_mul]
    exact (maximalIdeal R ^ n).mul_mem_right _ ((maximalIdeal R ^ n).neg_mem_iff.mp (by
      convert h using 1
      ring))
  have he := hχ.1 (u * w⁻¹) hm
  simpa [hw] using he

private theorem two_unit_of_odd_prime {R : Type} [CommRing R] [IsLocalRing R]
    (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (h : (p : R) ∈ maximalIdeal R) :
    IsUnit (2 : R) := by
  by_contra h2
  have h2I : (2 : R) ∈ maximalIdeal R := (mem_maximalIdeal _).mpr h2
  obtain ⟨a, ha⟩ := hp.odd_of_ne_two hp2
  have hpR : (p : R) = 2 * (a : R) + 1 := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using
      congrArg (fun q : ℕ => (q : R)) ha
  have h1 := (maximalIdeal R).sub_mem h ((maximalIdeal R).mul_mem_right (a : R) h2I)
  rw [hpR, add_sub_cancel_left] at h1
  exact (mem_maximalIdeal (1 : R)).mp h1 isUnit_one

private theorem padic_two_mem : (2 : ℤ_[2]) ∈ maximalIdeal ℤ_[2] := by
  rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton]
  exact dvd_rfl

private theorem padic_two_factor (k : ℕ) (x : ℤ_[2])
    (hx : x ∈ maximalIdeal ℤ_[2] ^ (k + 1)) :
    ∃ a : ℤ_[2], a ∈ maximalIdeal ℤ_[2] ^ k ∧ x = 2 * a := by
  rw [PadicInt.maximalIdeal_eq_span_p, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hx
  obtain ⟨b, hb⟩ := hx
  refine ⟨(2 : ℤ_[2]) ^ k * b, ?_, ?_⟩
  · rw [PadicInt.maximalIdeal_eq_span_p, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    exact ⟨b, rfl⟩
  · rw [hb, pow_succ]
    ring

private theorem padic_square_succ (u : ℤ_[2]ˣ) (k : ℕ) (hk : 1 ≤ k)
    (hu : (u : ℤ_[2]) - 1 ∈ maximalIdeal ℤ_[2] ^ k) :
    (↑(u ^ 2) : ℤ_[2]) - 1 ∈ maximalIdeal ℤ_[2] ^ (k + 1) := by
  have hlin : 2 * ((u : ℤ_[2]) - 1) ∈ maximalIdeal ℤ_[2] ^ (k + 1) := by
    rw [pow_succ, mul_comm]
    exact Ideal.mul_mem_mul padic_two_mem hu
  have hsq : ((u : ℤ_[2]) - 1) * ((u : ℤ_[2]) - 1) ∈ maximalIdeal ℤ_[2] ^ (k + 1) := by
    apply Ideal.pow_le_pow_right (show k + 1 ≤ k + k by omega)
    rw [pow_add]
    exact Ideal.mul_mem_mul hu hu
  convert (maximalIdeal ℤ_[2] ^ (k + 1)).add_mem hlin hsq using 1
  rw [Units.val_pow_eq_pow_val]
  ring

private theorem zmod_two_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  have hx := ZMod.val_lt x
  by_cases h : x.val = 0
  · exact Or.inl (ZMod.val_injective 2 (by simpa using h))
  · exact Or.inr (ZMod.val_injective 2 (by rw [ZMod.val_one]; omega))

private theorem padic_square_three (u : ℤ_[2]ˣ) :
    (↑(u ^ 2) : ℤ_[2]) - 1 ∈ maximalIdeal ℤ_[2] ^ 3 := by
  have hu : (u : ℤ_[2]) - 1 ∈ maximalIdeal ℤ_[2] ^ 1 := by
    rw [pow_one, ← PadicInt.ker_toZMod, RingHom.mem_ker, map_sub, map_one, sub_eq_zero]
    rcases zmod_two_cases (PadicInt.toZMod (u : ℤ_[2])) with h | h
    · exact ((u.map PadicInt.toZMod.toMonoidHom).ne_zero h).elim
    · exact h
  obtain ⟨a, _, ha⟩ := padic_two_factor 0 _ hu
  have hparity : a ^ 2 + a ∈ maximalIdeal ℤ_[2] := by
    rw [← PadicInt.ker_toZMod, RingHom.mem_ker, map_add, map_pow]
    rcases zmod_two_cases (PadicInt.toZMod a) with h | h
    · simp [h]
    · rw [h]
      decide
  have hprod := Ideal.mul_mem_mul (Ideal.pow_mem_pow padic_two_mem 2) hparity
  have heq : (↑(u ^ 2) : ℤ_[2]) - 1 = (2 : ℤ_[2]) ^ 2 * (a ^ 2 + a) := by
    rw [Units.val_pow_eq_pow_val]
    have h : (u : ℤ_[2]) = 1 + 2 * a := by linear_combination ha
    rw [h]
    ring
  rw [heq]
  change _ ∈ maximalIdeal ℤ_[2] ^ (2 + 1)
  rw [pow_succ]
  exact hprod

theorem OMA.solution : type_of% @OMA.S_mo_78210.main := by
  constructor
  · intro R _ _ _ χ n m hn hm
    have hmn : m ≤ n := by
      apply hm.2
      intro u hu
      rw [MonoidHom.pow_apply, hn.1 u hu, one_pow]
    refine ⟨hmn, ?_⟩
    intro p hp hp2 hpI hn2
    apply le_antisymm hmn
    by_contra hnm
    have hms : m ≤ n - 1 := by omega
    have hns : n ≤ n - 1 := hn.2 (by
      intro u hu
      let t := (two_unit_of_odd_prime p hp hp2 hpI).unit
      let a := ((u : R) - 1) * ((t⁻¹ : Rˣ) : R)
      have ha : a ∈ maximalIdeal R ^ (n - 1) :=
        (maximalIdeal R ^ (n - 1)).mul_mem_right _ hu
      have ht : (t : R) = 2 := (two_unit_of_odd_prime p hp hp2 hpI).unit_spec
      have h2a : (u : R) - 1 = 2 * a := by
        dsimp only [a]
        rw [← ht, mul_left_comm, t.mul_inv, mul_one]
      obtain ⟨v, hvsub, hv⟩ := square_lift u (n - 1) n a (by omega) (by omega) ha h2a
      apply character_of_approx_square χ n hn u v hv
      apply hm.1
      exact Ideal.pow_le_pow_right hms hvsub)
    omega
  · intro χ n m hn hm
    constructor
    · intro hn3
      have hm0 : m ≤ 0 := hm.2 (by
        intro u _
        rw [MonoidHom.pow_apply, ← map_pow]
        exact hn.1 _ (Ideal.pow_le_pow_right hn3 (padic_square_three u)))
      omega
    · intro hn4
      have hmle : m ≤ n - 1 := hm.2 (by
        intro u hu
        rw [MonoidHom.pow_apply, ← map_pow]
        have he : n - 1 + 1 = n := by omega
        exact hn.1 _ (he ▸ padic_square_succ u (n - 1) (by omega) hu))
      have hmge : n - 1 ≤ m := by
        by_contra hnm
        have hms : m ≤ n - 2 := by omega
        have hns : n ≤ n - 1 := hn.2 (by
          intro u hu
          have he : n - 2 + 1 = n - 1 := by omega
          obtain ⟨a, ha, h2a⟩ := padic_two_factor (n - 2) _ (he.symm ▸ hu)
          obtain ⟨v, hvsub, hv⟩ := square_lift u (n - 2) n a (by omega) (by omega) ha h2a
          apply character_of_approx_square χ n hn u v hv
          apply hm.1
          exact Ideal.pow_le_pow_right hms hvsub)
        omega
      omega
