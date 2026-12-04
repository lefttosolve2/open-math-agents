import OMAStatements.S_mo_470969

namespace OMA.P_mo_470969

open OMA.S_mo_470969

private lemma count_eq_one_of_mod_four_eq_three (p : ℕ) [hp : Fact p.Prime]
    (hmod : p % 4 = 3) : count p = 1 := by
  have hnsq : ¬ IsSquare (-1 : ZMod p) := by
    rw [ZMod.exists_sq_eq_neg_one_iff]
    omega
  have hsq_zero : ∀ a b : ZMod p, a ^ 2 + b ^ 2 = 0 → a = 0 ∧ b = 0 := by
    intro a b hab
    by_cases hb : b = 0
    · subst hb
      simp at hab
      exact ⟨hab, rfl⟩
    · exfalso
      apply hnsq
      refine ⟨a * b⁻¹, ?_⟩
      have h1 : a ^ 2 = -(b ^ 2) := eq_neg_of_add_eq_zero_left hab
      have h2 : (a * b⁻¹) * (a * b⁻¹) = a ^ 2 * (b ^ 2)⁻¹ := by ring
      rw [h2, h1, neg_mul, mul_inv_cancel₀ (pow_ne_zero 2 hb)]
  unfold count
  have hfilt : (Finset.univ.filter fun v : ZMod p × ZMod p × ZMod p =>
      v.1 ^ 2 + v.2.1 ^ 2 = 0 ∧ v.2.1 * (v.1 + v.2.2) = 0 ∧ v.2.1 ^ 2 + v.2.2 ^ 2 = 0) =
      {(0, 0, 0)} := by
    ext ⟨x, y, z⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨h1, _, h3⟩
      have hxy := hsq_zero x y h1
      have hyz := hsq_zero y z h3
      exact ⟨hxy.1, hxy.2, hyz.2⟩
    · rintro ⟨rfl, rfl, rfl⟩
      simp
  rw [hfilt, Finset.card_singleton]

private lemma count_five_ne_one : @count 5 ⟨by decide⟩ ≠ 1 := by
  have hmem0 : ((0 : ZMod 5), (0 : ZMod 5), (0 : ZMod 5)) ∈
      (Finset.univ.filter fun v : ZMod 5 × ZMod 5 × ZMod 5 =>
        v.1 ^ 2 + v.2.1 ^ 2 = 0 ∧ v.2.1 * (v.1 + v.2.2) = 0 ∧ v.2.1 ^ 2 + v.2.2 ^ 2 = 0) := by
    decide
  have hmem1 : ((2 : ZMod 5), (1 : ZMod 5), (3 : ZMod 5)) ∈
      (Finset.univ.filter fun v : ZMod 5 × ZMod 5 × ZMod 5 =>
        v.1 ^ 2 + v.2.1 ^ 2 = 0 ∧ v.2.1 * (v.1 + v.2.2) = 0 ∧ v.2.1 ^ 2 + v.2.2 ^ 2 = 0) := by
    decide
  have hne : ((0 : ZMod 5), (0 : ZMod 5), (0 : ZMod 5)) ≠ ((2 : ZMod 5), (1 : ZMod 5), (3 : ZMod 5)) := by
    decide
  have hgt : 1 < @count 5 ⟨by decide⟩ := Finset.one_lt_card.mpr ⟨_, hmem0, _, hmem1, hne⟩
  omega

theorem solution : type_of% @OMA.S_mo_470969.main := by
  intro P
  by_contra hall
  push Not at hall
  have hP_eq_one : P = Polynomial.C 1 := by
    by_contra hne
    have hsub_ne : P - Polynomial.C 1 ≠ 0 := sub_ne_zero.mpr hne
    -- Infinitely many primes p ≡ 3 (mod 4) are roots of P - C 1
    let S : Finset ℚ := (P - Polynomial.C 1).roots.toFinset
    let N : ℕ := (S.sup fun q : ℚ => q.num.natAbs) + 1
    obtain ⟨p, hpgt, hp_prime, hp_mod⟩ :=
      Nat.forall_exists_prime_gt_and_eq_mod (a := (3 : ZMod 4)) (by decide) N
    have hp4 : p % 4 = 3 := by
      have h1 : (p : ZMod 4).val = (3 : ZMod 4).val := congrArg ZMod.val hp_mod
      have h3 : (3 : ZMod 4).val = 3 := rfl
      simpa [ZMod.val_natCast, h3] using h1
    have hcnt : @count p ⟨hp_prime⟩ = 1 := @count_eq_one_of_mod_four_eq_three p ⟨hp_prime⟩ hp4
    have heval : P.eval (p : ℚ) = 1 := by
      rw [hall p hp_prime, hcnt]
      norm_num
    have hroot : (p : ℚ) ∈ (P - Polynomial.C 1).roots := by
      rw [Polynomial.mem_roots hsub_ne]
      simp [heval]
    have hmemS : (p : ℚ) ∈ S := Multiset.mem_toFinset.mpr hroot
    have hle : ((p : ℚ).num.natAbs) ≤ S.sup (fun q : ℚ => q.num.natAbs) :=
      Finset.le_sup (f := fun q : ℚ => q.num.natAbs) hmemS
    simp only [Rat.num_natCast, Int.natAbs_natCast] at hle
    omega
  have h5 := hall 5 (by decide)
  rw [hP_eq_one, Polynomial.eval_C] at h5
  have h5_nat : @count 5 ⟨by decide⟩ = 1 := by exact_mod_cast h5.symm
  exact count_five_ne_one h5_nat

end OMA.P_mo_470969

theorem OMA.solution : type_of% @OMA.S_mo_470969.main :=
  OMA.P_mo_470969.solution
