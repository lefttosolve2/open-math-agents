import OMAReductions.R_oeis_a357506_R1_H1_R1

/-!
A weight-four harmonic identity for @adammcarter's Apéry reduction.
Formalization by @manolosake. The polynomial Q below is a discrete
antiderivative of negative inversion on the prime field. Reflecting Q
gives its odd part and in particular the vanishing of its cubic coefficient.
Reflection of the indices accounts for the other two harmonic sums.
-/

open Finset Polynomial OMA.R_oeis_a357506_R1_H1_R1

namespace HarmonicFour

variable {p : ℕ} [Fact p.Prime]

private noncomputable def F (p k : ℕ) : (ZMod p)[X] :=
  ∏ j ∈ Ico 1 k, (1 + C ((j : ZMod p)⁻¹) * X)

private noncomputable def Q (p : ℕ) : (ZMod p)[X] :=
  ∑ k ∈ Ico 1 p, C (((k : ZMod p)⁻¹) ^ 2) * F p k * X

private lemma nz {i : ℕ} (hi : i ∈ Ico 1 p) : (i : ZMod p) ≠ 0 := by
  obtain ⟨a,b⟩ := mem_Ico.mp hi
  exact mt (ZMod.natCast_eq_zero_iff _ _).mp (Nat.not_dvd_of_pos_of_lt a b)

private lemma moment (n : ℕ) (hn : 0 < n) (hnp : n < p - 1) :
    ∑ i ∈ Ico 1 p, ((i : ZMod p)⁻¹) ^ n = 0 := by
  calc
    _ = ∑ u : (ZMod p)ˣ, ((u : ZMod p)⁻¹) ^ n := by
      refine sum_bij' (fun i hi => Units.mk0 (i : ZMod p) (nz hi))
        (fun u _ => (u : ZMod p).val) (fun _ _ => mem_univ _) ?_ ?_ ?_ (fun _ _ => rfl)
      · exact fun u _ => mem_Ico.mpr ⟨Nat.one_le_iff_ne_zero.mpr
          ((ZMod.val_ne_zero _).mpr u.ne_zero), ZMod.val_lt _⟩
      · exact fun i hi => ZMod.val_cast_of_lt (mem_Ico.mp hi).2
      · exact fun u _ => Units.ext (ZMod.natCast_zmod_val _)
    _ = ∑ u : (ZMod p)ˣ, (u : ZMod p) ^ n :=
      Fintype.sum_equiv (Equiv.inv (ZMod p)ˣ) (fun u => ((u : ZMod p)⁻¹) ^ n)
        (fun u => (u : ZMod p) ^ n) (fun u => congrArg (fun a : ZMod p => a ^ n)
          (Units.val_inv_eq_inv_val u).symm)
    _ = 0 := by
      rw [FiniteField.sum_pow_units, ZMod.card, if_neg (Nat.not_dvd_of_pos_of_lt hn hnp)]

private lemma stepF (x : ZMod p) (k : ℕ) (hk : 1 ≤ k) :
    (F p (k + 1)).eval x = (F p k).eval x * (1 + (k : ZMod p)⁻¹ * x) := by
  simp only [F, prod_Ico_succ_top hk, eval_mul, eval_add, eval_one, eval_C, eval_X]

private lemma shift (x : ZMod p) {k : ℕ} (hk : k ∈ Ico 1 p) :
    (x + 1) * (F p k).eval (x + 1) = (x + k) * (F p k).eval x := by
  obtain ⟨lo, hi⟩ := mem_Ico.mp hk
  clear hk
  induction k, lo using Nat.le_induction with
  | base => simp [F]
  | succ k hk ih =>
    rw [stepF _ _ hk, stepF _ _ hk, ← mul_assoc, ih (by omega)]
    have u := mul_inv_cancel₀ (nz (mem_Ico.mpr ⟨hk, show k < p by omega⟩))
    push_cast
    linear_combination (F p k).eval x * u

private lemma difference (h7 : 7 ≤ p) (x : ZMod p) :
    (Q p).eval (x + 1) - (Q p).eval x = -x⁻¹ := by
  have main : (Q p).eval (x + 1) - (Q p).eval x =
      ∑ k ∈ Ico 1 p, (k : ZMod p)⁻¹ * (F p k).eval x := by
    simp only [Q, eval_finsetSum, eval_mul, eval_X, eval_C, ← sum_sub_distrib]
    refine sum_congr rfl fun k hk => ?_
    have u := mul_inv_cancel₀ (nz hk)
    linear_combination ((k : ZMod p)⁻¹) ^ 2 * shift x hk +
      (k : ZMod p)⁻¹ * (F p k).eval x * u
  rw [main]
  by_cases h : x = 0
  · subst x
    simpa [F, eval_prod] using moment (p := p) 1 (by decide) (by omega)
  have fp : (F p p).eval x = 0 := by
    rw [F, eval_prod]
    apply prod_eq_zero (mem_Ico.mpr ⟨Nat.one_le_iff_ne_zero.mpr
      ((ZMod.val_ne_zero (-x)).mpr (neg_ne_zero.mpr h)), ZMod.val_lt _⟩)
    rw [eval_add, eval_one, eval_mul, eval_C, eval_X, ZMod.natCast_zmod_val,
      inv_neg, neg_mul, inv_mul_cancel₀ h, add_neg_cancel]
  apply mul_left_cancel₀ h
  rw [mul_sum, mul_neg, mul_inv_cancel₀ h]
  calc
    _ = ∑ k ∈ Ico 1 p, ((F p (k + 1)).eval x - (F p k).eval x) := by
      refine sum_congr rfl fun k hk => ?_
      rw [stepF x k (mem_Ico.mp hk).1]
      ring
    _ = _ := by
      rw [sum_Ico_sub (fun k => (F p k).eval x) (by omega : 1 ≤ p), fp]
      simp [F]

private lemma reflected (h7 : 7 ≤ p) (x : ZMod p) :
    (Q p).eval (-x) = (Q p).eval (x + 1) := by
  have h (n : ℕ) : (Q p).eval (-(n : ZMod p)) = (Q p).eval ((n : ZMod p) + 1) := by
    induction n with
    | zero =>
      have d := difference (p := p) h7 0
      simp at d
      simpa using (sub_eq_zero.mp d).symm
    | succ n ih =>
      push_cast
      have a := difference h7 (-((n : ZMod p) + 1))
      rw [show -((n : ZMod p) + 1) + 1 = -(n : ZMod p) by ring, inv_neg, neg_neg, ih] at a
      linear_combination -a - difference h7 ((n : ZMod p) + 1)
  simpa only [ZMod.natCast_zmod_val] using h x.val

private lemma degQ (h7 : 7 ≤ p) : (Q p).natDegree ≤ p - 1 := by
  apply natDegree_sum_le_of_forall_le
  intro k hk
  obtain ⟨lo,hi⟩ := mem_Ico.mp hk
  have b : (F p k).natDegree ≤ k - 1 := by
    apply (natDegree_prod_le _ _).trans
    calc
      _ ≤ ∑ _i ∈ Ico 1 k, 1 := by
        apply sum_le_sum
        intro i _
        apply natDegree_add_le_of_degree_le
        · simp
        · exact (natDegree_C_mul_le _ X).trans natDegree_X.le
      _ = _ := by simp
  apply natDegree_mul_le.trans
  have e := natDegree_C_mul_le ((((k : ZMod p)⁻¹) ^ 2)) (F p k)
  rw [natDegree_X]
  omega

private lemma negCubic (P : (ZMod p)[X]) : (P.comp (-X)).coeff 3 = -P.coeff 3 := by
  induction P using Polynomial.induction_on' with
  | add f g hf hg => rw [add_comp, coeff_add, hf, hg, coeff_add, neg_add]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, pow_comp, X_comp,
      neg_eq_neg_one_mul (X : (ZMod p)[X]), mul_pow, ← mul_assoc, ← map_one (C : ZMod p →+* (ZMod p)[X]),
      ← map_neg, ← map_pow, ← map_mul, C_mul_X_pow_eq_monomial, C_mul_X_pow_eq_monomial]
    by_cases h : n = 3 <;> simp [coeff_monomial, h]
    ring

private lemma cubic (h7 : 7 ≤ p) : 2 * (Q p).coeff 3 = 0 := by
  have e : (Q p).comp (-X) = Q p - X ^ (p - 2) := by
    apply Polynomial.eq_of_natDegree_lt_card_of_eval_eq _ _ (Function.injective_id (α := ZMod p))
    · intro x
      simp only [id, eval_comp, eval_neg, eval_X, eval_sub, eval_pow]
      rw [reflected h7 x]
      have h : x ^ (p - 2) = x⁻¹ := by
        by_cases hx : x = 0
        · simp [hx, zero_pow (by omega : p - 2 ≠ 0)]
        apply mul_right_cancel₀ hx
        rw [← pow_succ, show p - 2 + 1 = p - 1 by omega, ZMod.pow_card_sub_one_eq_one hx,
          inv_mul_cancel₀ hx]
      rw [h]
      linear_combination difference h7 x
    · rw [ZMod.card]
      have d := degQ (p := p) h7
      apply max_lt
      · apply lt_of_le_of_lt natDegree_comp_le
        rw [natDegree_neg, natDegree_X, mul_one]
        omega
      · apply lt_of_le_of_lt (natDegree_sub_le _ _)
        rw [natDegree_X_pow]
        omega
  have a := congrArg (fun T : (ZMod p)[X] => T.coeff 3) e
  simp only [negCubic, coeff_sub, coeff_X_pow, if_neg (show 3 ≠ p - 2 by omega)] at a
  linear_combination -a

private noncomputable def A (p i : ℕ) : ZMod p := (i : ZMod p)⁻¹

private noncomputable def H (p i : ℕ) : ZMod p := ∑ j ∈ Ico 1 i, A p j

private noncomputable def B (p i : ℕ) : ZMod p := ∑ j ∈ Ico 1 i, A p j ^ 2

private lemma mirror {i : ℕ} (hi : i ≤ p) : A p (p - i) = -A p i := by
  simp only [A, Nat.cast_sub hi, ZMod.natCast_self, zero_sub, inv_neg]

private lemma tailSum (k : ℕ) (hk : k ∈ Ico 1 p) (f : ℕ → ZMod p) :
    ∑ i ∈ Ico (p - k) p, f i = ∑ i ∈ Ico 1 (k + 1), f (p - i) := by
  rw [mem_Ico] at hk
  symm
  apply sum_nbij' (p - ·) (p - ·)
  all_goals intro i hi
  all_goals simp only [mem_Ico] at *
  all_goals first | rfl | omega

private lemma prefixes (h7 : 7 ≤ p) (k : ℕ) (hk : k ∈ Ico 1 p) :
    H p (p - k) = H p k + A p k ∧ B p (p - k) = -(B p k + A p k ^ 2) := by
  obtain ⟨lo,hi⟩ := mem_Ico.mp hk
  have u := sum_Ico_consecutive (A p) (by omega : 1 ≤ p - k) (by omega : p - k ≤ p)
  have v := sum_Ico_consecutive (fun j => A p j ^ 2)
    (by omega : 1 ≤ p - k) (by omega : p - k ≤ p)
  have z : ∑ i ∈ Ico 1 p, A p i = 0 := by
    simpa only [pow_one, A] using moment (p := p) 1 (by decide) (by omega)
  have z2 : ∑ i ∈ Ico 1 p, A p i ^ 2 = 0 := moment 2 (by decide) (by omega)
  have t : ∀ i ∈ Ico 1 (k + 1), A p (p - i) = -A p i :=
    fun i h => mirror (by have := mem_Ico.mp h; omega)
  rw [z, tailSum _ hk, sum_congr rfl t, sum_neg_distrib, sum_Ico_succ_top lo] at u
  rw [z2, tailSum _ hk, sum_congr rfl (show ∀ i ∈ Ico 1 (k + 1),
      A p (p - i) ^ 2 = A p i ^ 2 from fun i h => by rw [t i h, neg_sq]),
    sum_Ico_succ_top lo] at v
  constructor
  · exact sub_eq_zero.mp (by rw [sub_eq_add_neg]; exact u)
  · exact eq_neg_of_add_eq_zero_left v

private lemma doubles (h7 : 7 ≤ p) :
    2 * (∑ k ∈ Ico 1 p, (A p k * H p k + B p k) * A p k ^ 2) = 0 := by
  let f := fun k => (A p k * H p k + B p k) * A p k ^ 2
  have e : (∑ k ∈ Ico 1 p, f k) = ∑ k ∈ Ico 1 p, (-f k - 2 * A p k ^ 4) := by
    have r : (∑ k ∈ Ico 1 p, f k) = ∑ k ∈ Ico 1 p, f (p - k) := by
      simpa only [Nat.sub_sub_self (show 1 ≤ p by omega), Nat.sub_add_cancel (show 1 ≤ p by omega)]
        using tailSum (p - 1) (mem_Ico.mpr ⟨by omega, by omega⟩) f
    rw [r]
    refine sum_congr rfl fun k hk => ?_
    obtain ⟨a,b⟩ := prefixes h7 k hk
    dsimp only [f]
    rw [a, b, mirror (mem_Ico.mp hk).2.le]
    ring
  have z : ∑ i ∈ Ico 1 p, A p i ^ 4 = 0 := moment 4 (by decide) (by omega)
  rw [sum_sub_distrib, sum_neg_distrib, ← mul_sum, z, mul_zero, sub_zero] at e
  change 2 * (∑ k ∈ Ico 1 p, f k) = 0
  linear_combination e

private lemma triples (h7 : 7 ≤ p) :
    ∑ k ∈ Ico 1 p, (H p k ^ 2 - B p k) * A p k ^ 2 = 0 := by
  rw [← cubic (p := p) h7, Q, finsetSum_coeff, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [coeff_mul_X, coeff_C_mul]
  have e : 2 * (F p k).coeff 2 = H p k ^ 2 - B p k := (coeffs_prod (Ico 1 k) (A p)).2.2
  rw [← e]
  unfold A
  ring

private lemma finish (h7 : 7 ≤ p) :
    ∑ k ∈ Ico 1 p, (H p k ^ 2 - 2 * A p k * H p k - 3 * B p k) * A p k ^ 2 = 0 := by
  calc
    _ = (∑ k ∈ Ico 1 p, (H p k ^ 2 - B p k) * A p k ^ 2) -
        2 * (∑ k ∈ Ico 1 p, (A p k * H p k + B p k) * A p k ^ 2) := by
      rw [mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun k _ => by ring
    _ = 0 := by rw [triples h7, doubles h7, sub_zero]

end HarmonicFour

theorem OMA.solution : OMA.R_oeis_a357506_R1_H1_R1.H3 := by
  intro p hp h7
  let _ : Fact p.Prime := ⟨hp⟩
  exact HarmonicFour.finish h7
