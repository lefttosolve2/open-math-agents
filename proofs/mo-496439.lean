import OMAStatements.S_mo_496439
import Mathlib

open NumberField

theorem OMA.solution : type_of% @OMA.S_mo_496439.main := by
  intro K _ _ hK p hp q hq hlo h1 hdvd
  set P : Ideal ℤ := Ideal.span {(p : ℤ)} with hPdef
  have hP : P.IsPrime :=
    (Ideal.span_singleton_prime (by exact_mod_cast hp.ne_zero)).mpr (Nat.prime_iff_prime_int.mp hp)
  letI : Fintype (P.primesOver (𝓞 K)) := (Algebra.QuasiFinite.finite_primesOver P).fintype
  have hsum := Ideal.sum_ramification_inertia_eq_finrank P (𝓞 K)
  rw [NumberField.RingOfIntegers.rank, hK] at hsum
  let Q : P.primesOver (𝓞 K) := ⟨q, hq, hlo⟩
  have hle : Q.1.ramificationIdx ℤ * Q.1.inertiaDeg ℤ ≤ 4 := by
    rw [← hsum]
    exact Finset.single_le_sum (f := fun q : P.primesOver (𝓞 K) =>
      q.1.ramificationIdx ℤ * q.1.inertiaDeg ℤ) (fun _ _ => Nat.zero_le _) (Finset.mem_univ Q)
  have hf : 0 < q.inertiaDeg ℤ := Ideal.inertiaDeg_pos q ℤ
  have he : q.ramificationIdx ℤ ≤ 4 := by
    have : q.ramificationIdx ℤ * q.inertiaDeg ℤ ≤ 4 := hle
    nlinarith
  have aux : ∀ e p : ℕ, 1 < e → e ≤ 4 → p.Prime → p ∣ e → p = 2 ∨ p = 3 := by
    intro e p h1 h2 h3 h4
    have h5 := h3.two_le
    have := Nat.le_of_dvd (by omega) h4
    interval_cases e <;> interval_cases p <;> first | omega | norm_num at h3
  exact aux _ p h1 he hp hdvd
