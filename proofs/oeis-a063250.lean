import OMAStatements.S_oeis_a063250

namespace OMA.P_oeis_a063250

open OMA.S_oeis_a063250

private lemma sumRange_zero (f : Nat → Int) : sumRange f 0 = 0 := rfl

private lemma sumRange_succ (f : Nat → Int) (B : Nat) :
    sumRange f (B + 1) = sumRange f B + f B := by
  simp [sumRange, List.range_succ, List.map_append, List.sum_append]

private lemma sumRange_succ_front (f : Nat → Int) (B : Nat) :
    sumRange f (B + 1) = f 0 + sumRange (fun i => f (i + 1)) B := by
  induction B with
  | zero => simp [sumRange]
  | succ B ih =>
    rw [sumRange_succ, ih, sumRange_succ]
    omega

private lemma sumRange_eq_zero (f : Nat → Int) (B : Nat) (h : ∀ i, i < B → f i = 0) :
    sumRange f B = 0 := by
  induction B with
  | zero => rfl
  | succ B ih =>
    rw [sumRange_succ, ih (fun i hi => h i (by omega)), h B (by omega)]
    omega

private lemma sumRange_congr (f g : Nat → Int) (B : Nat) (h : ∀ i, i < B → f i = g i) :
    sumRange f B = sumRange g B := by
  induction B with
  | zero => rfl
  | succ B ih =>
    rw [sumRange_succ, sumRange_succ, ih (fun i hi => h i (by omega)), h B (by omega)]

private lemma sumRange_extend (f : Nat → Int) (A B : Nat) (hAB : A ≤ B)
    (h0 : ∀ i, A ≤ i → f i = 0) : sumRange f B = sumRange f A := by
  induction B with
  | zero =>
    have hA : A = 0 := by omega
    subst hA; rfl
  | succ B ih =>
    by_cases hle : A ≤ B
    · rw [sumRange_succ, ih hle, h0 B hle]
      omega
    · have hA : A = B + 1 := by omega
      subst hA; rfl

private lemma sumRange_single (f : Nat → Int) (B k₀ : Nat) (hk : k₀ < B)
    (h0 : ∀ i, i < B → i ≠ k₀ → f i = 0) : sumRange f B = f k₀ := by
  induction B with
  | zero => omega
  | succ B ih =>
    rw [sumRange_succ]
    by_cases hEq : k₀ = B
    · subst hEq
      rw [sumRange_eq_zero f k₀ (fun i hi => h0 i (by omega) (by omega))]
      omega
    · rw [ih (by omega) (fun i hi hne => h0 i (by omega) hne), h0 B (by omega) (Ne.symm hEq)]
      omega

private lemma two_pow_pos (k : Nat) : 0 < 2 ^ k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_succ]
    omega

private lemma lt_two_pow (k : Nat) : k < 2 ^ k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_succ]
    omega

private lemma two_pow_inj {a b : Nat} (h : 2 ^ a = 2 ^ b) : a = b := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => rfl
    | succ b =>
      have hp := two_pow_pos b
      rw [Nat.pow_zero, Nat.pow_succ] at h
      omega
  | succ a ih =>
    cases b with
    | zero =>
      have hp := two_pow_pos a
      rw [Nat.pow_zero, Nat.pow_succ] at h
      omega
    | succ b =>
      rw [Nat.pow_succ, Nat.pow_succ] at h
      have hab : 2 ^ a = 2 ^ b := by omega
      exact congrArg Nat.succ (ih hab)

private lemma log2_two_pow (m : Nat) : Nat.log2 (2 ^ m) = m := by
  induction m with
  | zero => decide
  | succ m ih =>
    have hp := two_pow_pos m
    have hge : 2 ≤ 2 ^ (m + 1) := by rw [Nat.pow_succ]; omega
    rw [Nat.log2_def]
    simp only [hge, ↓reduceIte]
    have hdiv : 2 ^ (m + 1) / 2 = 2 ^ m := by rw [Nat.pow_succ]; omega
    rw [hdiv, ih]

private def innerTerm (n j k : Nat) : Int :=
  coeffGeom n (2 ^ j * (2 ^ (k + 1) - 1)) - coeffGeom n (2 ^ j * 2 ^ (k + 1))

private def outerTerm (n j : Nat) : Int :=
  coeffGeom n (2 ^ j) - sumRange (innerTerm n j) (n + 1)

private lemma innerTerm_eq (n j k : Nat) :
    innerTerm n j k = if n / 2 ^ j + 1 = 2 ^ (k + 1) then 1 else 0 := by
  unfold innerTerm coeffGeom
  have hj : 0 < 2 ^ j := two_pow_pos j
  have hk : 2 ≤ 2 ^ (k + 1) := by
    have := two_pow_pos k
    rw [Nat.pow_succ]
    omega
  have h1 : 2 ^ j * (2 ^ (k + 1) - 1) ≤ n ↔ 2 ^ (k + 1) - 1 ≤ n / 2 ^ j := by
    rw [Nat.le_div_iff_mul_le hj, Nat.mul_comm]
  have h2 : 2 ^ j * 2 ^ (k + 1) ≤ n ↔ 2 ^ (k + 1) ≤ n / 2 ^ j := by
    rw [Nat.le_div_iff_mul_le hj, Nat.mul_comm]
  by_cases ha : 2 ^ j * (2 ^ (k + 1) - 1) ≤ n <;>
    by_cases hb : 2 ^ j * 2 ^ (k + 1) ≤ n <;>
    simp only [ha, hb, ↓reduceIte]
  · have ha' := h1.mp ha
    have hb' := h2.mp hb
    have hne : ¬ (n / 2 ^ j + 1 = 2 ^ (k + 1)) := by omega
    simp [hne]
  · have ha' := h1.mp ha
    have hb' : ¬ (2 ^ (k + 1) ≤ n / 2 ^ j) := fun h => hb (h2.mpr h)
    have heq : n / 2 ^ j + 1 = 2 ^ (k + 1) := by omega
    simp [heq]
  · have ha' : ¬ (2 ^ (k + 1) - 1 ≤ n / 2 ^ j) := fun h => ha (h1.mpr h)
    have hb' := h2.mp hb
    omega
  · have ha' : ¬ (2 ^ (k + 1) - 1 ≤ n / 2 ^ j) := fun h => ha (h1.mpr h)
    have hne : ¬ (n / 2 ^ j + 1 = 2 ^ (k + 1)) := by omega
    simp [hne]

private lemma innerTerm_eq_zero_of_ge (n j k : Nat) (hk : n ≤ k) :
    innerTerm n j k = 0 := by
  rw [innerTerm_eq]
  have hlt : k + 1 < 2 ^ (k + 1) := lt_two_pow (k + 1)
  have hdiv : n / 2 ^ j ≤ n := Nat.div_le_self n (2 ^ j)
  have hne : ¬ (n / 2 ^ j + 1 = 2 ^ (k + 1)) := by omega
  simp [hne]

private lemma outerTerm_zero (n : Nat) :
    outerTerm n 0 = if mersenne n then 0 else 1 := by
  cases n with
  | zero =>
    have hm : mersenne 0 := by decide
    simp only [hm, ↓reduceIte, outerTerm, coeffGeom]
    have h0 : sumRange (innerTerm 0 0) 1 = 0 := by
      apply sumRange_eq_zero
      intro k _
      exact innerTerm_eq_zero_of_ge 0 0 k (by omega)
    rw [h0]
    decide
  | succ n =>
    unfold outerTerm
    have hc : coeffGeom (n + 1) (2 ^ 0) = 1 := by
      simp [coeffGeom]
    rw [hc]
    by_cases hm : mersenne (n + 1)
    · simp only [hm, ↓reduceIte]
      have hlog_pos : 0 < Nat.log2 (n + 2) := by
        rw [Nat.log2_def]
        have hge : 2 ≤ n + 2 := by omega
        simp only [hge, ↓reduceIte]
        omega
      let k₀ := Nat.log2 (n + 2) - 1
      have hk₀_eq : k₀ + 1 = Nat.log2 (n + 2) := by omega
      have hpow : (n + 1) / 2 ^ 0 + 1 = 2 ^ (k₀ + 1) := by
        have hm' : n + 1 + 1 = 2 ^ Nat.log2 (n + 1 + 1) := hm
        rw [Nat.pow_zero, Nat.div_one, hk₀_eq]
        exact hm'
      have hk₀_lt : k₀ < n + 2 := by
        have hlt := lt_two_pow (k₀ + 1)
        rw [Nat.pow_zero, Nat.div_one] at hpow
        omega
      have hsum : sumRange (innerTerm (n + 1) 0) (n + 2) = innerTerm (n + 1) 0 k₀ := by
        apply sumRange_single _ _ k₀ hk₀_lt
        intro i _ hne
        rw [innerTerm_eq]
        have hne' : ¬ ((n + 1) / 2 ^ 0 + 1 = 2 ^ (i + 1)) := by
          intro h
          rw [hpow] at h
          have := two_pow_inj h
          omega
        simp only [hne', ↓reduceIte]
      rw [hsum, innerTerm_eq, hpow]
      simp
    · simp only [hm, ↓reduceIte]
      have hsum : sumRange (innerTerm (n + 1) 0) (n + 2) = 0 := by
        apply sumRange_eq_zero
        intro k _
        rw [innerTerm_eq]
        have hne : ¬ ((n + 1) / 2 ^ 0 + 1 = 2 ^ (k + 1)) := by
          intro h
          rw [Nat.pow_zero, Nat.div_one] at h
          apply hm
          unfold mersenne
          rw [h, log2_two_pow]
        simp only [hne, ↓reduceIte]
      rw [hsum]
      omega

private lemma outerTerm_succ (n j : Nat) :
    outerTerm n (j + 1) = outerTerm (n / 2) j := by
  unfold outerTerm
  have hc : coeffGeom n (2 ^ (j + 1)) = coeffGeom (n / 2) (2 ^ j) := by
    unfold coeffGeom
    have hiff : 2 ^ (j + 1) ≤ n ↔ 2 ^ j ≤ n / 2 := by
      rw [Nat.le_div_iff_mul_le (by omega : 0 < 2), Nat.pow_succ]
    by_cases h : 2 ^ j ≤ n / 2
    · simp [h, hiff.mpr h]
    · have h' : ¬ (2 ^ (j + 1) ≤ n) := fun hx => h (hiff.mp hx)
      simp [h, h']
  rw [hc]
  have hinner : ∀ k, innerTerm n (j + 1) k = innerTerm (n / 2) j k := by
    intro k
    rw [innerTerm_eq, innerTerm_eq]
    have hdiv : n / 2 ^ (j + 1) = (n / 2) / 2 ^ j := by
      rw [Nat.div_div_eq_div_mul, Nat.mul_comm, ← Nat.pow_succ]
    rw [hdiv]
  have hcongr : sumRange (innerTerm n (j + 1)) (n + 1) =
      sumRange (innerTerm (n / 2) j) (n + 1) :=
    sumRange_congr _ _ _ (fun k _ => hinner k)
  rw [hcongr]
  have hext : sumRange (innerTerm (n / 2) j) (n + 1) =
      sumRange (innerTerm (n / 2) j) (n / 2 + 1) :=
    sumRange_extend _ _ _ (by omega) (fun k hk => innerTerm_eq_zero_of_ge (n / 2) j k (by omega))
  rw [hext]

private lemma outerTerm_eq_zero_of_ge (n j : Nat) (hj : n < j) :
    outerTerm n j = 0 := by
  unfold outerTerm
  have hlt : n < 2 ^ j := Nat.lt_trans hj (lt_two_pow j)
  have hc : coeffGeom n (2 ^ j) = 0 := by
    unfold coeffGeom
    have hnot : ¬ (2 ^ j ≤ n) := by omega
    simp [hnot]
  rw [hc]
  have hsum : sumRange (innerTerm n j) (n + 1) = 0 := by
    apply sumRange_eq_zero
    intro k _
    rw [innerTerm_eq]
    have hdiv : n / 2 ^ j = 0 := Nat.div_eq_of_lt hlt
    have hk : 2 ≤ 2 ^ (k + 1) := by
      have := two_pow_pos k
      rw [Nat.pow_succ]
      omega
    have hne : ¬ (n / 2 ^ j + 1 = 2 ^ (k + 1)) := by omega
    simp [hne]
  rw [hsum]
  omega

private lemma mersenne_div_two {n : Nat} (hn : 0 < n) (hm : mersenne n) :
    mersenne (n / 2) := by
  unfold mersenne at hm ⊢
  have hlog_pos : 0 < Nat.log2 (n + 1) := by
    rw [Nat.log2_def]
    have hge : 2 ≤ n + 1 := by omega
    simp only [hge, ↓reduceIte]
    omega
  let m := Nat.log2 (n + 1) - 1
  have hm_eq : m + 1 = Nat.log2 (n + 1) := by omega
  have hpow : n + 1 = 2 ^ (m + 1) := by rw [hm_eq]; exact hm
  have hdiv : n / 2 + 1 = 2 ^ m := by
    have hp := two_pow_pos m
    rw [Nat.pow_succ] at hpow
    omega
  rw [hdiv, log2_two_pow]

private lemma main_aux (n : Nat) :
    (a n : Int) = sumRange (outerTerm n) (n + 1) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero =>
      have ha0 : a 0 = 0 := by
        unfold a
        have hm : mersenne 0 := by decide
        simp [hm]
      rw [ha0, sumRange_succ, sumRange_zero, outerTerm_zero]
      have hm : mersenne 0 := by decide
      simp [hm]
    | succ n =>
      rw [sumRange_succ_front, outerTerm_zero]
      have hcongr : sumRange (fun j => outerTerm (n + 1) (j + 1)) (n + 1) =
          sumRange (outerTerm ((n + 1) / 2)) (n + 1) :=
        sumRange_congr _ _ _ (fun j _ => outerTerm_succ (n + 1) j)
      rw [hcongr]
      have hext : sumRange (outerTerm ((n + 1) / 2)) (n + 1) =
          sumRange (outerTerm ((n + 1) / 2)) ((n + 1) / 2 + 1) :=
        sumRange_extend _ _ _ (by omega)
          (fun j hj => outerTerm_eq_zero_of_ge ((n + 1) / 2) j (by omega))
      rw [hext]
      have hlt : (n + 1) / 2 < n + 1 := by omega
      rw [← ih ((n + 1) / 2) hlt]
      by_cases hm : mersenne (n + 1)
      · have ha1 : a (n + 1) = 0 := by
          unfold a
          simp [hm]
        have hm2 : mersenne ((n + 1) / 2) := mersenne_div_two (by omega) hm
        have ha2 : a ((n + 1) / 2) = 0 := by
          unfold a
          simp [hm2]
        simp [hm, ha1, ha2]
      · have ha1 : a (n + 1) = 1 + a ((n + 1) / 2) := by
          conv => lhs; unfold a
          simp [hm]
        rw [ha1]
        simp only [hm, ↓reduceIte]
        omega

end OMA.P_oeis_a063250

theorem OMA.solution : type_of% @OMA.S_oeis_a063250.main := by
  intro n
  exact OMA.P_oeis_a063250.main_aux n
