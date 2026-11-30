import OMAStatements.S_mo_429742
import Mathlib

open OMA.S_mo_429742

theorem OMA.prod429742 {X : Type} [CommGroup X] (n : ℕ) (a : Fin (n + 1) → X) (x : X) :
    a 0 * (List.ofFn fun i : Fin n => x * a i.succ).prod = a 0 * (x ^ n * ∏ i : Fin n, a i.succ) := by
  rw [List.prod_ofFn, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem OMA.solution : type_of% @OMA.S_mo_429742.main := by
  intro X _ _
  have he : 0 < Monoid.exponent X := Nat.pos_of_ne_zero Monoid.exponent_ne_zero_of_finite
  constructor
  · rintro f ⟨n, hn, a, ha⟩
    set e := Monoid.exponent X with he_def
    set m := (n - 1) % e + 1 with hm
    have hnm : n = e * ((n - 1) / e) + m := by
      have := Nat.div_add_mod (n - 1) e
      omega
    have hrep : IsRep f m := by
      refine ⟨Fin.cons (a 0 * ∏ i : Fin n, a i.succ) (fun _ => 1), fun x => ?_⟩
      rw [OMA.prod429742, ha x, OMA.prod429742]
      simp only [Fin.cons_zero, Fin.cons_succ, Finset.prod_const_one, mul_one]
      have hx : x ^ n = x ^ m := by
        rw [hnm, pow_add, pow_mul, he_def, Monoid.pow_exponent_eq_one, one_pow, one_mul]
      rw [hx]
      rw [mul_comm (x ^ m), mul_assoc]
    have hle : deg f ≤ m := Nat.sInf_le ⟨by omega, hrep⟩
    have hme : m ≤ e := by
      have := Nat.mod_lt (n - 1) he
      omega
    omega
  · apply le_antisymm
    · apply Nat.sInf_le
      refine ⟨he, fun _ => 1, fun x => ?_⟩
      rw [OMA.prod429742 (Monoid.exponent X) (fun _ => 1) x]
      simp [Monoid.pow_exponent_eq_one]
    · apply le_csInf
      · exact ⟨Monoid.exponent X, he, fun _ => 1, fun x => by
          rw [OMA.prod429742 (Monoid.exponent X) (fun _ => 1) x]
          simp [Monoid.pow_exponent_eq_one]⟩
      · rintro n ⟨hn, a, ha⟩
        have h1 := ha 1
        rw [OMA.prod429742, one_pow, one_mul] at h1
        have hall : ∀ x : X, x ^ n = 1 := by
          intro x
          have h2 := ha x
          rw [OMA.prod429742] at h2
          have h3 : a 0 * (x ^ n * ∏ i : Fin n, a i.succ) = a 0 * (1 * ∏ i : Fin n, a i.succ) := by
            rw [← h2, one_mul, ← h1]
          have h4 := mul_left_cancel h3
          exact mul_right_cancel h4
        exact Nat.le_of_dvd (by omega) (Monoid.exponent_dvd_of_forall_pow_eq_one hall)
