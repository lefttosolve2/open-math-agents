import OMAStatements.S_mo_496439
import Mathlib

open NumberField

theorem OMA.solution : type_of% @OMA.S_mo_496439.main := by
  intro K _ _ hK p hp q hq hlo he hdvd
  haveI : (Ideal.span {(p : ℤ)}).IsMaximal :=
    (Ideal.span_singleton_prime (by exact_mod_cast hp.ne_zero)).mpr
      (Nat.prime_iff_prime_int.mp hp) |>.isMaximal (by simp [hp.ne_zero])
  have hsum := Ideal.sum_ramification_inertia_eq_finrank (Ideal.span {(p : ℤ)}) (𝓞 K)
  rw [NumberField.RingOfIntegers.rank, hK] at hsum
  have hmem : q ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 K) := ⟨hq, hlo⟩
  have hle : q.ramificationIdx ℤ * q.inertiaDeg ℤ ≤ 4 := by
    rw [← hsum]
    exact Finset.single_le_sum (f := fun r : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K) =>
      r.1.ramificationIdx ℤ * r.1.inertiaDeg ℤ) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ ⟨q, hmem⟩)
  have hf : 0 < q.inertiaDeg ℤ := Ideal.inertiaDeg_pos q ℤ
  have he4 : q.ramificationIdx ℤ ≤ 4 := le_trans (Nat.le_mul_of_pos_right _ hf) hle
  have hp4 : p ≤ 4 := le_trans (Nat.le_of_dvd (by omega) hdvd) he4
  interval_cases p <;> simp_all <;> norm_num at hp
