import OMAStatements.S_mo_496439

open NumberField

theorem OMA.solution : type_of% @OMA.S_mo_496439.main := by
  intro K _ _ hK p hp q hq_prime hq_over hlt hdvd
  let pId : Ideal ℤ := Ideal.span {(p : ℤ)}
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hpId : pId.IsPrime := (Ideal.span_singleton_prime hp_int.ne_zero).mpr hp_int
  haveI : pId.IsPrime := hpId
  letI : Fintype (pId.primesOver (𝓞 K)) :=
    (Algebra.QuasiFinite.finite_primesOver (R := ℤ) (S := 𝓞 K) pId).fintype
  have hsum : ∑ q' : pId.primesOver (𝓞 K), q'.val.ramificationIdx ℤ * q'.val.inertiaDeg ℤ =
      Module.finrank ℤ (𝓞 K) := Ideal.sum_ramification_inertia_eq_finrank pId (𝓞 K)
  have hrank : Module.finrank ℤ (𝓞 K) = 4 := by
    rw [NumberField.RingOfIntegers.rank, hK]
  let q' : pId.primesOver (𝓞 K) := Ideal.primesOver.mk pId q
  have hterm : q.ramificationIdx ℤ * q.inertiaDeg ℤ ≤
      ∑ q'' : pId.primesOver (𝓞 K), q''.val.ramificationIdx ℤ * q''.val.inertiaDeg ℤ :=
    Finset.single_le_sum (f := fun q'' : pId.primesOver (𝓞 K) =>
      q''.val.ramificationIdx ℤ * q''.val.inertiaDeg ℤ)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ q')
  have hinertia : 0 < q.inertiaDeg ℤ := Ideal.inertiaDeg_pos q ℤ
  have he_le : q.ramificationIdx ℤ ≤ 4 := by
    have h1 : q.ramificationIdx ℤ ≤ q.ramificationIdx ℤ * q.inertiaDeg ℤ :=
      Nat.le_mul_of_pos_right _ hinertia
    omega
  have hp_le : p ≤ 4 := le_trans (Nat.le_of_dvd (by omega) hdvd) he_le
  have hp2 : 2 ≤ p := hp.two_le
  rcases (by omega : p = 2 ∨ p = 3 ∨ p = 4) with rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exfalso; exact (by decide : ¬ Nat.Prime 4) hp
