import OMAStatements.S_mo_496439

namespace OMA.Mo496439

lemma small_prime {p : ℕ} (hp : p.Prime) (h : p ≤ 4) : p = 2 ∨ p = 3 := by
  interval_cases p <;> first | (left; rfl) | (right; rfl) | (exfalso; norm_num at hp)

end OMA.Mo496439

open NumberField OMA.Mo496439 in
theorem OMA.solution : type_of% @OMA.S_mo_496439.main := by
  intro K _ _ hK p hp q hq hlies he hdvd
  have hne : Ideal.span {(p : ℤ)} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]; exact_mod_cast hp.ne_zero
  have hP : (Ideal.span {(p : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (by exact_mod_cast hp.ne_zero)).mpr
      (Nat.prime_iff_prime_int.mp hp)
  have hM : (Ideal.span {(p : ℤ)}).IsMaximal := hP.isMaximal hne
  have hsum := Ideal.sum_ramification_inertia_eq_finrank (Ideal.span {(p : ℤ)}) (𝓞 K)
  rw [NumberField.RingOfIntegers.rank, hK] at hsum
  have hmem : q ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 K) := ⟨hq, hlies⟩
  have hle : q.ramificationIdx ℤ * q.inertiaDeg ℤ ≤ 4 := by
    rw [← hsum]
    exact Finset.single_le_sum (f := fun r : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K) =>
      r.1.ramificationIdx ℤ * r.1.inertiaDeg ℤ) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ ⟨q, hmem⟩)
  have hf : 0 < q.inertiaDeg ℤ := Ideal.inertiaDeg_pos q ℤ
  have he4 : q.ramificationIdx ℤ ≤ 4 :=
    (Nat.le_mul_of_pos_right _ hf).trans hle
  exact small_prime hp ((Nat.le_of_dvd (by omega) hdvd).trans he4)
