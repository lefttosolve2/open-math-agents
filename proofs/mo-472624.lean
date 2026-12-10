import OMAStatements.S_mo_472624

open OMA.S_mo_472624 Polynomial

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_472624.main) := by
  rintro ⟨e⟩
  let x : intValued := ⟨X, fun n => ⟨n, by simp⟩⟩
  let b : intValued := ⟨C (1 / 2 : ℚ) * (X * (X - 1)), by
    intro n
    have h : (2 : ℤ) ∣ n * (n - 1) := by
      convert Int.two_dvd_mul_add_one (n - 1) using 1 <;> ring
    obtain ⟨k, hk⟩ := h
    refine ⟨k, ?_⟩
    have hq : (n : ℚ) * ((n : ℚ) - 1) = 2 * (k : ℚ) := by exact_mod_cast hk
    simp [hq]⟩
  have hx : x * (x - 1) = 2 * b := by
    apply Subtype.ext
    change X * (X - 1) = (2 : ℚ[X]) * (C (1 / 2 : ℚ) * (X * (X - 1)))
    have hc : C (1 / 2 : ℚ) * (2 : ℚ[X]) = 1 := by
      rw [← map_ofNat C, ← C_mul]
      norm_num
    rw [← mul_assoc, mul_comm (2 : ℚ[X]) (C (1 / 2 : ℚ)), hc, one_mul]
  let f : ℤ[X] →+* (ZMod 2)[X] := Polynomial.mapRingHom (Int.castRingHom (ZMod 2))
  have h2 : (2 : (ZMod 2)[X]) = 0 := by
    rw [← map_ofNat (C : ZMod 2 →+* (ZMod 2)[X]), show (2 : ZMod 2) = 0 by decide, map_zero]
  have e2 : e (2 : intValued) = 2 := map_ofNat e 2
  have hmul : f (e x) * (f (e x) - 1) = 0 := by
    have hh := congrArg (fun t : intValued => f (e t)) hx
    simpa only [map_mul, map_sub, map_one, map_ofNat, h2, zero_mul] using hh
  have lift_zero : ∀ p : ℤ[X], f p = 0 → (2 : ℤ[X]) ∣ p := by
    intro p hp
    rw [← map_ofNat (C : ℤ →+* ℤ[X]), C_dvd_iff_dvd_coeff]
    intro i
    have hh := congrArg (fun q : (ZMod 2)[X] => q.coeff i) hp
    change (p.map (Int.castRingHom (ZMod 2))).coeff i = _ at hh
    rw [coeff_map, coeff_zero] at hh
    change ((p.coeff i : ℤ) : ZMod 2) = 0 at hh
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hh
  have no_x : ∀ t : intValued, x ≠ 2 * t := by
    intro t ht
    obtain ⟨k, hk⟩ := t.property 1
    have hh := congrArg (fun z : intValued => z.val.eval 1) ht
    change (X : ℚ[X]).eval 1 = ((2 : ℚ[X]) * t.val).eval 1 at hh
    simp only [eval_X, eval_mul, eval_ofNat] at hh
    norm_num at hk
    rw [hk] at hh
    have h : (1 : ℤ) = 2 * k := by
      apply (Int.cast_injective (α := ℚ))
      push_cast
      exact hh
    omega
  have no_x_sub : ∀ t : intValued, x - 1 ≠ 2 * t := by
    intro t ht
    obtain ⟨k, hk⟩ := t.property 0
    have hh := congrArg (fun z : intValued => z.val.eval 0) ht
    change (X - 1 : ℚ[X]).eval 0 = ((2 : ℚ[X]) * t.val).eval 0 at hh
    simp only [eval_X, eval_sub, eval_one, eval_mul, eval_ofNat, zero_sub] at hh
    norm_num at hk
    rw [hk] at hh
    have h : (-1 : ℤ) = 2 * k := by
      apply (Int.cast_injective (α := ℚ))
      push_cast
      exact hh
    omega
  rcases mul_eq_zero.mp hmul with h | h
  · obtain ⟨q, hq⟩ := lift_zero (e x) h
    apply no_x (e.symm q)
    apply e.injective
    simpa [e2] using hq
  · have hz : f (e (x - 1)) = 0 := by simpa using h
    obtain ⟨q, hq⟩ := lift_zero (e (x - 1)) hz
    apply no_x_sub (e.symm q)
    apply e.injective
    simpa [e2] using hq
