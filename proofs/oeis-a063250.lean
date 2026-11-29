import OMAStatements.S_oeis_a063250

namespace OMA.A063250Proof

open OMA.S_oeis_a063250

private lemma sumRange_zero (f : Nat → Int) : sumRange f 0 = 0 := rfl

private lemma sumRange_succ (f : Nat → Int) (B : Nat) :
    sumRange f (B + 1) = sumRange f B + f B := by
  unfold sumRange
  rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]

private lemma sumRange_succ' (f : Nat → Int) (B : Nat) :
    sumRange f (B + 1) = f 0 + sumRange (fun i => f (i + 1)) B := by
  unfold sumRange
  rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.sum_cons]
  rfl

private lemma sumRange_eq_zero {f : Nat → Int} {B : Nat} (h : ∀ i < B, f i = 0) :
    sumRange f B = 0 := by
  induction B with
  | zero => rfl
  | succ B ih =>
    rw [sumRange_succ, ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h B (Nat.lt_succ_self B)]
    omega

private lemma sumRange_congr {f g : Nat → Int} {B : Nat} (h : ∀ i < B, f i = g i) :
    sumRange f B = sumRange g B := by
  induction B with
  | zero => rfl
  | succ B ih =>
    rw [sumRange_succ, sumRange_succ, ih (fun i hi => h i (Nat.lt_succ_of_lt hi)),
      h B (Nat.lt_succ_self B)]

private lemma sumRange_truncate {f : Nat → Int} {B₁ B₂ : Nat} (h : B₁ ≤ B₂)
    (hz : ∀ i, B₁ ≤ i → i < B₂ → f i = 0) :
    sumRange f B₂ = sumRange f B₁ := by
  induction h with
  | refl => rfl
  | step hle ih =>
    rename_i m
    rw [sumRange_succ, ih (fun i hi1 hi2 => hz i hi1 (Nat.lt_succ_of_lt hi2)),
      hz m hle (Nat.lt_succ_self m)]
    omega

private lemma sumRange_eq_single {f : Nat → Int} {B k₀ : Nat} (hk₀ : k₀ < B)
    (h : ∀ k < B, k ≠ k₀ → f k = 0) :
    sumRange f B = f k₀ := by
  induction B with
  | zero => omega
  | succ B ih =>
    rw [sumRange_succ]
    by_cases hEq : k₀ = B
    · subst hEq
      rw [sumRange_eq_zero (fun k hk => h k (Nat.lt_succ_of_lt hk) (Nat.ne_of_lt hk))]
      omega
    · have hlt : k₀ < B := by omega
      rw [ih hlt (fun k hk hne => h k (Nat.lt_succ_of_lt hk) hne),
        h B (Nat.lt_succ_self B) (Ne.symm hEq)]
      omega

private lemma log2_two_pow : ∀ m : Nat, Nat.log2 (2 ^ m) = m
  | 0 => by decide
  | m + 1 => by
    rw [Nat.pow_succ, Nat.log2_def]
    have hge : 2 ≤ 2 ^ m * 2 := by
      have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      omega
    rw [if_pos hge, Nat.mul_div_cancel _ (by omega : 0 < 2), log2_two_pow m]

private lemma mersenne_iff_exists_pow (n : Nat) :
    mersenne n ↔ ∃ m : Nat, n + 1 = 2 ^ m := by
  unfold mersenne
  constructor
  · intro h; exact ⟨Nat.log2 (n + 1), h⟩
  · rintro ⟨m, hm⟩
    rw [hm, log2_two_pow m]

private lemma mersenne_zero : mersenne 0 := by
  unfold mersenne; decide

private lemma mersenne_div_two {n : Nat} (h : mersenne n) : mersenne (n / 2) := by
  rw [mersenne_iff_exists_pow] at h ⊢
  rcases h with ⟨m, hm⟩
  cases m with
  | zero =>
    have hn : n = 0 := by omega
    subst hn; exact ⟨0, by decide⟩
  | succ m =>
    refine ⟨m, ?_⟩
    rw [Nat.pow_succ] at hm
    omega

private lemma coeffGeom_div_two (n m : Nat) :
    coeffGeom n (2 * m) = coeffGeom (n / 2) m := by
  unfold coeffGeom
  by_cases h : 2 * m ≤ n
  · rw [if_pos h, if_pos (by omega)]
  · rw [if_neg h, if_neg (by omega)]

private lemma inner_term_zero (n k : Nat) :
    coeffGeom n (2 ^ 0 * (2 ^ (k + 1) - 1)) - coeffGeom n (2 ^ 0 * 2 ^ (k + 1)) =
      if n + 1 = 2 ^ (k + 1) then 1 else 0 := by
  simp only [Nat.pow_zero, Nat.one_mul, coeffGeom]
  have hpos : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
  by_cases hEq : n + 1 = 2 ^ (k + 1)
  · rw [if_pos (by omega), if_neg (by omega), if_pos hEq]; omega
  · rw [if_neg hEq]
    by_cases hle : 2 ^ (k + 1) ≤ n
    · rw [if_pos (by omega), if_pos hle]; omega
    · rw [if_neg (by omega), if_neg hle]; omega

private lemma outer_term_zero (n B : Nat) (hB : n < B) :
    coeffGeom n (2 ^ 0) -
      sumRange (fun k => coeffGeom n (2 ^ 0 * (2 ^ (k + 1) - 1)) -
        coeffGeom n (2 ^ 0 * 2 ^ (k + 1))) B =
    if mersenne n then 0 else 1 := by
  have hcongr : sumRange (fun k => coeffGeom n (2 ^ 0 * (2 ^ (k + 1) - 1)) -
        coeffGeom n (2 ^ 0 * 2 ^ (k + 1))) B =
      sumRange (fun k => if n + 1 = 2 ^ (k + 1) then (1 : Int) else 0) B :=
    sumRange_congr fun k _ => inner_term_zero n k
  rw [hcongr]
  by_cases hn0 : n = 0
  · subst hn0
    have hsum0 : sumRange (fun k => if 0 + 1 = 2 ^ (k + 1) then (1 : Int) else 0) B = 0 := by
      refine sumRange_eq_zero fun k _ => ?_
      have hge : 2 ≤ 2 ^ (k + 1) := by
        rw [Nat.pow_succ]
        have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
        omega
      rw [if_neg (by omega)]
    rw [hsum0, if_pos mersenne_zero]
    simp [coeffGeom]
  · have hc1 : coeffGeom n (2 ^ 0) = 1 := by
      unfold coeffGeom; rw [if_pos (by omega)]
    rw [hc1]
    by_cases hm : mersenne n
    · rw [if_pos hm]
      obtain ⟨m, hmeq⟩ := (mersenne_iff_exists_pow n).mp hm
      cases m with
      | zero => omega
      | succ k₀ =>
        have hk₀lt : k₀ < B := by
          have hlt : k₀ + 1 < 2 ^ (k₀ + 1) := Nat.lt_two_pow_self
          omega
        have hsum1 : sumRange (fun k => if n + 1 = 2 ^ (k + 1) then (1 : Int) else 0) B = 1 := by
          rw [sumRange_eq_single hk₀lt]
          · rw [if_pos hmeq]
          · intro k _ hne
            rw [if_neg]
            intro heq
            have hpow : 2 ^ (k₀ + 1) = 2 ^ (k + 1) := hmeq.symm.trans heq
            have hkinj : k₀ + 1 = k + 1 := by
              have h1 := congrArg Nat.log2 hpow
              rw [log2_two_pow, log2_two_pow] at h1
              exact h1
            omega
        rw [hsum1]; omega
    · rw [if_neg hm]
      have hsum0 : sumRange (fun k => if n + 1 = 2 ^ (k + 1) then (1 : Int) else 0) B = 0 := by
        refine sumRange_eq_zero fun k _ => ?_
        rw [if_neg]
        intro heq
        exact hm ((mersenne_iff_exists_pow n).mpr ⟨k + 1, heq⟩)
      rw [hsum0]; omega

private def term (n B j : Nat) : Int :=
  coeffGeom n (2 ^ j) -
    sumRange (fun k => coeffGeom n (2 ^ j * (2 ^ (k + 1) - 1)) -
      coeffGeom n (2 ^ j * 2 ^ (k + 1))) B

private lemma term_eq_zero_of_lt (n B j : Nat) (h : n < 2 ^ j) : term n B j = 0 := by
  unfold term
  have hc0 : coeffGeom n (2 ^ j) = 0 := by unfold coeffGeom; rw [if_neg (by omega)]
  rw [hc0]
  have hs0 : sumRange (fun k => coeffGeom n (2 ^ j * (2 ^ (k + 1) - 1)) -
      coeffGeom n (2 ^ j * 2 ^ (k + 1))) B = 0 := by
    refine sumRange_eq_zero fun k _ => ?_
    have hge1 : 1 ≤ 2 ^ (k + 1) - 1 := by
      have : 2 ≤ 2 ^ (k + 1) := by
        rw [Nat.pow_succ]; have : 1 ≤ 2 ^ k := Nat.one_le_two_pow; omega
      omega
    have h1 : 2 ^ j ≤ 2 ^ j * (2 ^ (k + 1) - 1) := Nat.le_mul_of_pos_right _ hge1
    have h2 : 2 ^ j ≤ 2 ^ j * 2 ^ (k + 1) := Nat.le_mul_of_pos_right _ (Nat.one_le_two_pow)
    unfold coeffGeom
    rw [if_neg (by omega), if_neg (by omega)]
    omega
  rw [hs0]; omega

private lemma term_B_indep (n j B₁ B₂ : Nat) (h1 : n < B₁) (h2 : B₁ ≤ B₂) :
    term n B₂ j = term n B₁ j := by
  unfold term
  congr 1
  refine sumRange_truncate h2 fun k hk1 _ => ?_
  have hge : 2 ^ (k + 1) - 1 > n := by
    have hlt : k + 1 < 2 ^ (k + 1) := Nat.lt_two_pow_self
    omega
  have h1' : 2 ^ (k + 1) - 1 ≤ 2 ^ j * (2 ^ (k + 1) - 1) := Nat.le_mul_of_pos_left _ Nat.one_le_two_pow
  have h2' : 2 ^ (k + 1) ≤ 2 ^ j * 2 ^ (k + 1) := Nat.le_mul_of_pos_left _ Nat.one_le_two_pow
  unfold coeffGeom
  rw [if_neg (by omega), if_neg (by omega)]
  omega

private lemma term_succ (n B j : Nat) :
    term n B (j + 1) = term (n / 2) B j := by
  unfold term
  have hpow : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [Nat.pow_succ, Nat.mul_comm]
  rw [hpow, coeffGeom_div_two]
  congr 1
  refine sumRange_congr fun k _ => ?_
  rw [Nat.mul_assoc, Nat.mul_assoc, coeffGeom_div_two, coeffGeom_div_two]

private lemma term_eq_zero_of_mersenne : ∀ j n : Nat, mersenne n → term n (n + 1) j = 0
  | 0, n, hm => by
    unfold term
    rw [outer_term_zero n (n + 1) (Nat.lt_succ_self n), if_pos hm]
  | j + 1, n, hm => by
    rw [term_succ, term_B_indep (n / 2) j (n / 2 + 1) (n + 1) (Nat.lt_succ_self _) (by omega)]
    exact term_eq_zero_of_mersenne j (n / 2) (mersenne_div_two hm)

private lemma sum_eq_a : ∀ n : Nat, (a n : Int) = sumRange (term n (n + 1)) (n + 1) := by
  intro n
  refine Nat.strongRecOn (motive := fun n => (a n : Int) = sumRange (term n (n + 1)) (n + 1)) n fun n ih => ?_
  by_cases hm : mersenne n
  · have ha0 : a n = 0 := by rw [a, dif_pos hm]
    rw [ha0]
    symm
    exact sumRange_eq_zero fun j _ => term_eq_zero_of_mersenne j n hm
  · have hn0 : n ≠ 0 := fun h0 => hm (h0 ▸ mersenne_zero)
    have ha1 : a n = 1 + a (n / 2) := by rw [a, dif_neg hm]
    rw [ha1, sumRange_succ']
    have h0 : term n (n + 1) 0 = 1 := by
      unfold term
      rw [outer_term_zero n (n + 1) (Nat.lt_succ_self n), if_neg hm]
    rw [h0]
    have hshift : sumRange (fun j => term n (n + 1) (j + 1)) n =
        sumRange (term (n / 2) (n / 2 + 1)) (n / 2 + 1) := by
      have hcongr : sumRange (fun j => term n (n + 1) (j + 1)) n =
          sumRange (term (n / 2) (n / 2 + 1)) n := by
        refine sumRange_congr fun j _ => ?_
        rw [term_succ, term_B_indep (n / 2) j (n / 2 + 1) (n + 1) (Nat.lt_succ_self _) (by omega)]
      rw [hcongr]
      have hle : n / 2 + 1 ≤ n := by omega
      refine sumRange_truncate hle fun j hj1 _ => ?_
      apply term_eq_zero_of_lt
      have hlt : j < 2 ^ j := Nat.lt_two_pow_self
      omega
    rw [hshift, ← ih (n / 2) (by omega)]
    omega

theorem main_proof : ∀ n : Nat,
    (a n : Int) =
      sumRange (fun j => coeffGeom n (2 ^ j) -
        sumRange (fun k => coeffGeom n (2 ^ j * (2 ^ (k + 1) - 1)) -
            coeffGeom n (2 ^ j * 2 ^ (k + 1))) (n + 1)) (n + 1) :=
  sum_eq_a

end OMA.A063250Proof

open OMA.A063250Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a063250.main := main_proof
