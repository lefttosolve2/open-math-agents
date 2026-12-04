import OMAStatements.S_mo_470969
import Mathlib

open OMA.S_mo_470969

theorem OMA.S_mo_470969.count_eq_one (p : ℕ) [Fact p.Prime] (h3 : p % 4 = 3) :
    count p = 1 := by
  have hsq : ¬ IsSquare (-1 : ZMod p) := by rw [ZMod.exists_sq_eq_neg_one_iff]; omega
  unfold count
  rw [Finset.card_eq_one]
  refine ⟨(0, 0, 0), ?_⟩
  ext ⟨x, y, z⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Prod.mk.injEq]
  constructor
  · rintro ⟨h1, h2, h3'⟩
    have hy : y = 0 := by
      by_contra hy
      apply hsq
      refine ⟨x / y, ?_⟩
      field_simp
      first | linear_combination h1 | linear_combination -h1 | linear_combination -(1 : ZMod p) * h1
    subst hy
    simp at h1 h3'
    exact ⟨h1, rfl, h3'⟩
  · rintro ⟨rfl, rfl, rfl⟩; simp

theorem OMA.solution : type_of% @OMA.S_mo_470969.main := by
  intro P
  by_contra hcon
  push_neg at hcon
  have hinf : {p : ℕ | p.Prime ∧ (p : ZMod 4) = 3}.Infinite :=
    Nat.infinite_setOfPred_prime_and_eq_mod (q := 4) (by decide)
  have hP : P = 1 := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine Set.Infinite.mono ?_ (Set.Infinite.image (f := fun n : ℕ => (n : ℚ))
      (fun a _ b _ h => Nat.cast_injective h) hinf)
    rintro _ ⟨p, ⟨hp, hp3⟩, rfl⟩
    simp only [Set.mem_setOf_eq, Polynomial.eval_one]
    rw [hcon p hp]
    haveI := Fact.mk hp
    have h' : p % 4 = (3 : ZMod 4).val := by rw [← hp3, ZMod.val_natCast]
    have h4 : p % 4 = 3 := h'
    have := count_eq_one p h4
    simp only [this, Nat.cast_one]
  have h5 := hcon 5 (by norm_num)
  rw [hP, Polynomial.eval_one] at h5
  have : @count 5 ⟨by norm_num⟩ = 9 := by decide +kernel
  rw [this] at h5
  norm_num at h5
