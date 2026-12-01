import OMAStatements.S_mo_496439

open OMA.S_mo_496439 NumberField

theorem OMA.solution : type_of% @OMA.S_mo_496439.main := by
  intro K _ _ hK p hp q hq hlo h1 hdvd
  set P : Ideal ℤ := Ideal.span {(p : ℤ)} with hP
  have hPprime : P.IsPrime :=
    (Ideal.span_singleton_prime (by exact_mod_cast hp.ne_zero)).2 (Nat.prime_iff_prime_int.1 hp)
  have hP0 : P ≠ ⊥ := by
    rw [hP, Ne, Ideal.span_singleton_eq_bot]; exact_mod_cast hp.ne_zero
  have : P.IsMaximal := hPprime.isMaximal hP0
  have hsum := Ideal.sum_ramification_inertia_eq_finrank P (𝓞 K)
  rw [RingOfIntegers.rank, hK] at hsum
  have hmem : q ∈ P.primesOver (𝓞 K) := ⟨hq, hlo⟩
  have hle : q.ramificationIdx ℤ * q.inertiaDeg ℤ ≤ 4 := by
    rw [← hsum]
    exact Finset.single_le_sum
      (f := fun x : P.primesOver (𝓞 K) => x.1.ramificationIdx ℤ * x.1.inertiaDeg ℤ)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ ⟨q, hmem⟩)
  have hf : 0 < q.inertiaDeg ℤ := Ideal.inertiaDeg_pos q ℤ
  have he : q.ramificationIdx ℤ ≤ 4 := le_trans (Nat.le_mul_of_pos_right _ hf) hle
  have hp4 : p ≤ 4 := (Nat.le_of_dvd (by omega) hdvd).trans he
  have hp2 := hp.two_le
  interval_cases p
  · left; rfl
  · right; rfl
  · exact absurd hp (by norm_num)
