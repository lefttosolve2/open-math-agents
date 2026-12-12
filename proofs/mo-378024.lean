import OMAStatements.S_mo_378024

open OMA.S_mo_378024

namespace OMA.P_mo_378024

/-! ## Helper lemmas for `natProd`, `natFact`, `binom`, and rational division -/

private lemma natProd_congr (n : ℕ) (f g : ℕ → ℕ) (h : ∀ i < n, f i = g i) :
    natProd n f = natProd n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [natProd]
    rw [ih (fun i hi => h i (by omega)), h m (by omega)]

private lemma natProd_pos (n : ℕ) (f : ℕ → ℕ) (h : ∀ i < n, 0 < f i) :
    0 < natProd n f := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ m ih =>
    simp only [natProd]
    exact Nat.mul_pos (ih (fun i hi => h i (by omega))) (h m (by omega))

private lemma natProd_mul (n : ℕ) (f g : ℕ → ℕ) :
    natProd n (fun i => f i * g i) = natProd n f * natProd n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [natProd, ih]
    ring

private lemma natProd_swap (a b : ℕ) (f : ℕ → ℕ → ℕ) :
    natProd a (fun i => natProd b (fun j => f i j)) =
      natProd b (fun j => natProd a (fun i => f i j)) := by
  induction a with
  | zero =>
    simp only [natProd]
    symm
    induction b with
    | zero => rfl
    | succ k ihk => simp only [natProd, ihk, mul_one]
  | succ m ih =>
    simp only [natProd, ih, ← natProd_mul]

private lemma natProd_succ_zero (n : ℕ) (f : ℕ → ℕ) :
    natProd (n + 1) f = f 0 * natProd n (fun i => f (i + 1)) := by
  induction n with
  | zero => simp [natProd]
  | succ m ih =>
    change natProd (m + 1) f * f (m + 1) = f 0 * (natProd m (fun i => f (i + 1)) * f (m + 1))
    rw [ih]
    ring

private lemma natProd_shift_id (n : ℕ) :
    natProd n (fun i => i + 1) = natFact n := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [natProd, natFact, ih]
    ring

private lemma natProd_shift_add (a n : ℕ) :
    natFact a * natProd n (fun i => a + i + 1) = natFact (a + n) := by
  induction n with
  | zero => simp [natProd]
  | succ m ih =>
    simp only [natProd]
    have heq : a + (m + 1) = (a + m) + 1 := by omega
    rw [heq, natFact, ← ih]
    ring

private lemma natFact_pos (n : ℕ) : 0 < natFact n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ m ih =>
    simp only [natFact]
    exact Nat.mul_pos (by omega) ih

private lemma hookProd_pos (r s : ℕ) : 0 < hookProd r s :=
  natProd_pos r _ (fun _ _ => natProd_pos s _ (fun _ _ => by omega))

private lemma binom_zero_right (n : ℕ) : binom n 0 = 1 := by
  cases n <;> rfl

private lemma binom_one (n : ℕ) : binom n 1 = n := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [binom, ih]
    omega

private lemma binom_eq_zero_of_lt {n k : ℕ} (h : n < k) : binom n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ _ => rfl
  | succ m ih =>
    cases k with
    | zero => omega
    | succ k' =>
      simp only [binom]
      rw [ih (k := k') (by omega), ih (k := k' + 1) (by omega)]

private lemma binom_self (n : ℕ) : binom n n = 1 := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [binom, ih, binom_eq_zero_of_lt (by omega : m < m + 1), add_zero]

private lemma binom_mul_fact {n k : ℕ} (h : k ≤ n) :
    binom n k * (natFact k * natFact (n - k)) = natFact n := by
  induction n generalizing k with
  | zero =>
    have hk : k = 0 := by omega
    subst hk; rfl
  | succ m ih =>
    cases k with
    | zero =>
      simp only [binom_zero_right, natFact, Nat.sub_zero, one_mul]
    | succ k' =>
      by_cases hlt : k' = m
      · subst hlt
        simp only [binom_self, Nat.sub_self, natFact, one_mul, mul_one]
      · simp only [binom]
        have h1 : binom m k' * (natFact k' * natFact (m - k')) = natFact m := ih (by omega)
        have h2 : binom m (k' + 1) * (natFact (k' + 1) * natFact (m - (k' + 1))) = natFact m := ih (by omega)
        have hsub1 : m + 1 - (k' + 1) = m - k' := by omega
        have hsub2 : m - k' = (m - (k' + 1)) + 1 := by omega
        rw [hsub1]
        calc
          (binom m k' + binom m (k' + 1)) * (natFact (k' + 1) * natFact (m - k'))
            = (k' + 1) * (binom m k' * (natFact k' * natFact (m - k'))) +
                (m - k') * (binom m (k' + 1) * (natFact (k' + 1) * natFact (m - (k' + 1)))) := by
              have hf1 : natFact (k' + 1) = (k' + 1) * natFact k' := rfl
              have hf2 : natFact (m - k') = (m - k') * natFact (m - (k' + 1)) := by
                conv_lhs => rw [hsub2]
                rw [natFact]
                have : m - (k' + 1) + 1 = m - k' := by omega
                rw [this]
              rw [add_mul]
              congr 1
              · rw [hf1]; ring
              · rw [hf2]; ring
          _ = (k' + 1) * natFact m + (m - k') * natFact m := by rw [h1, h2]
          _ = ((k' + 1) + (m - k')) * natFact m := by ring
          _ = (m + 1) * natFact m := by
              have : (k' + 1) + (m - k') = m + 1 := by omega
              rw [this]
          _ = natFact (m + 1) := rfl

private lemma binom_symm {n k : ℕ} (h : k ≤ n) : binom n (n - k) = binom n k := by
  have h1 := binom_mul_fact h
  have h2 := binom_mul_fact (n := n) (k := n - k) (by omega)
  have hsub : n - (n - k) = k := by omega
  rw [hsub, mul_comm (natFact (n - k)) (natFact k)] at h2
  have hpos : 0 < natFact k * natFact (n - k) := Nat.mul_pos (natFact_pos k) (natFact_pos (n - k))
  exact Nat.eq_of_mul_eq_mul_right hpos (h2.trans h1.symm)

private lemma binom_succ_succ_mul (n k : ℕ) :
    (k + 1) * binom (n + 1) (k + 1) = (n + 1) * binom n k := by
  by_cases h : k ≤ n
  · have h1 := binom_mul_fact (n := n + 1) (k := k + 1) (by omega)
    have h2 := binom_mul_fact h
    have hsub : n + 1 - (k + 1) = n - k := by omega
    rw [hsub] at h1
    have hpos : 0 < natFact k * natFact (n - k) := Nat.mul_pos (natFact_pos k) (natFact_pos (n - k))
    apply Nat.eq_of_mul_eq_mul_right hpos
    calc
      (k + 1) * binom (n + 1) (k + 1) * (natFact k * natFact (n - k))
        = binom (n + 1) (k + 1) * (natFact (k + 1) * natFact (n - k)) := by
          rw [natFact]; ring
      _ = natFact (n + 1) := h1
      _ = (n + 1) * natFact n := rfl
      _ = (n + 1) * (binom n k * (natFact k * natFact (n - k))) := by rw [h2]
      _ = (n + 1) * binom n k * (natFact k * natFact (n - k)) := by ring
  · rw [binom_eq_zero_of_lt (by omega), binom_eq_zero_of_lt (by omega)]; ring

private lemma binom_mono_left {a b k : ℕ} (h : a ≤ b) : binom a k ≤ binom b k := by
  induction b generalizing a k with
  | zero =>
    have ha : a = 0 := by omega
    subst ha; exact Nat.le_refl _
  | succ m ih =>
    by_cases hEq : a = m + 1
    · subst hEq; exact Nat.le_refl _
    · have hle : a ≤ m := by omega
      cases k with
      | zero => simp [binom_zero_right]
      | succ k' =>
        simp only [binom]
        have := ih hle (k := k' + 1)
        omega

private lemma binom_ge_succ {r s : ℕ} (hs : 1 ≤ s) : r + 1 ≤ binom (r + s) r := by
  have h1 : binom (r + 1) r ≤ binom (r + s) r := binom_mono_left (by omega)
  have h2 : binom (r + 1) r = r + 1 := by
    rw [← binom_symm (by omega : r ≤ r + 1)]
    have : r + 1 - r = 1 := by omega
    rw [this, binom_one]
  omega

private lemma rat_div_eq_of_nat {a b c : ℕ} (hb : 0 < b) (h : a = c * b) :
    (a : ℚ) / (b : ℚ) = (c : ℚ) := by
  have hb0 : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [div_eq_iff hb0, ← Nat.cast_mul, h]

private lemma rat_nat_nonneg (n : ℕ) : (0 : ℚ) ≤ (n : ℚ) := by
  induction n with
  | zero => exact le_refl 0
  | succ m ih =>
    rw [Nat.cast_succ]
    exact add_nonneg ih zero_le_one

private lemma rat_nat_pos {n : ℕ} (hn : 0 < n) : (0 : ℚ) < (n : ℚ) := by
  cases n with
  | zero => omega
  | succ m =>
    rw [Nat.cast_succ]
    exact add_pos_of_nonneg_of_pos (rat_nat_nonneg m) zero_lt_one

private lemma rat_div_le_of_nat {a b c : ℕ} (hb : 0 < b) (h : a ≤ c * b) :
    (a : ℚ) / (b : ℚ) ≤ (c : ℚ) := by
  have hb0 : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set d := c * b - a
  have hsum : c * b = a + d := by omega
  have hceq : (c : ℚ) = (a : ℚ) / (b : ℚ) + (d : ℚ) * (b : ℚ)⁻¹ := by
    have hc1 : (c : ℚ) = ((a + d : ℕ) : ℚ) * (b : ℚ)⁻¹ := by
      rw [← hsum, Nat.cast_mul, mul_assoc, mul_inv_cancel₀ hb0, mul_one]
    rw [hc1, Nat.cast_add, add_mul, div_eq_mul_inv]
  rw [hceq]
  have hnonneg : (0 : ℚ) ≤ (d : ℚ) * (b : ℚ)⁻¹ :=
    Rat.mul_nonneg (rat_nat_nonneg d) (le_of_lt (Rat.inv_pos.mpr (rat_nat_pos hb)))
  exact le_add_of_nonneg_right hnonneg

private lemma rat_div_lt_of_nat {a b c : ℕ} (hb : 0 < b) (h : a < c * b) :
    (a : ℚ) / (b : ℚ) < (c : ℚ) := by
  have hb0 : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set d := c * b - a
  have hdpos : 0 < d := by omega
  have hsum : c * b = a + d := by omega
  have hceq : (c : ℚ) = (a : ℚ) / (b : ℚ) + (d : ℚ) * (b : ℚ)⁻¹ := by
    have hc1 : (c : ℚ) = ((a + d : ℕ) : ℚ) * (b : ℚ)⁻¹ := by
      rw [← hsum, Nat.cast_mul, mul_assoc, mul_inv_cancel₀ hb0, mul_one]
    rw [hc1, Nat.cast_add, add_mul, div_eq_mul_inv]
  rw [hceq]
  have hpos : (0 : ℚ) < (d : ℚ) * (b : ℚ)⁻¹ :=
    Rat.mul_pos (rat_nat_pos hdpos) (Rat.inv_pos.mpr (rat_nat_pos hb))
  exact lt_add_of_pos_right _ hpos

/-! ## Part 1: Exact Weyl / Hodge dimension formula and primal-dual symmetry -/

private lemma hookProd_symm (r s : ℕ) : hookProd r s = hookProd s r := by
  unfold hookProd
  rw [natProd_swap]
  apply natProd_congr
  intro j _
  apply natProd_congr
  intro i _
  omega

private lemma weylNum_symm (r s d : ℕ) : weylNum r s d = weylNum s r d := by
  unfold weylNum
  rw [natProd_swap]
  apply natProd_congr
  intro j _
  apply natProd_congr
  intro i _
  omega

private lemma weylNum_step (r s d : ℕ) :
    weylNum r s (d + 1) * natProd r (fun i => d + i + 1) =
      weylNum r s d * natProd r (fun i => d + s + i + 1) := by
  unfold weylNum
  rw [← natProd_mul, ← natProd_mul]
  apply natProd_congr
  intro i _
  have hrow :
      natProd s (fun j => d + 1 + i + j + 1) * (d + i + 1) =
        natProd s (fun j => d + i + j + 1) * (d + s + i + 1) := by
    have hL :
        (d + i + 1) * natProd s (fun j => d + 1 + i + j + 1) =
          natProd (s + 1) (fun j => d + i + j + 1) := by
      rw [natProd_succ_zero]
      congr 1
      apply natProd_congr
      intro j _
      omega
    have hR :
        natProd (s + 1) (fun j => d + i + j + 1) =
          natProd s (fun j => d + i + j + 1) * (d + s + i + 1) := by
      simp only [natProd]
      congr 1
      omega
    rw [mul_comm, hL, hR]
  exact hrow

private lemma weylNum_one_eq (r s : ℕ) :
    weylNum r s 1 = binom (r + s) r * hookProd r s := by
  have hstep := weylNum_step r s 0
  have hw0 : weylNum r s 0 = hookProd r s := by
    unfold weylNum hookProd
    apply natProd_congr
    intro i _
    apply natProd_congr
    intro j _
    omega
  rw [hw0] at hstep
  have hL : natProd r (fun i => 0 + i + 1) = natFact r := by
    rw [← natProd_shift_id]
    apply natProd_congr; intro i _; omega
  have hR : natProd r (fun i => 0 + s + i + 1) = natProd r (fun i => s + i + 1) := by
    apply natProd_congr; intro i _; omega
  rw [hL, hR] at hstep
  have hbf := binom_mul_fact (n := r + s) (k := r) (by omega)
  have hsub : r + s - r = s := by omega
  rw [hsub] at hbf
  have hshift := natProd_shift_add s r
  have hsr : s + r = r + s := by omega
  rw [hsr] at hshift
  apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (natFact_pos r) (natFact_pos s))
  calc
    weylNum r s 1 * (natFact r * natFact s)
      = (weylNum r s 1 * natFact r) * natFact s := by ring
    _ = (hookProd r s * natProd r (fun i => s + i + 1)) * natFact s := by rw [hstep]
    _ = hookProd r s * (natFact s * natProd r (fun i => s + i + 1)) := by ring
    _ = hookProd r s * natFact (r + s) := by rw [hshift]
    _ = hookProd r s * (binom (r + s) r * (natFact r * natFact s)) := by rw [← hbf]
    _ = binom (r + s) r * hookProd r s * (natFact r * natFact s) := by ring

private lemma weylNum_one_row (s d : ℕ) :
    weylNum 1 s d = binom (s + d) d * hookProd 1 s := by
  unfold weylNum hookProd
  simp only [natProd, one_mul]
  have h1 : natProd s (fun j => 0 + j + 1) = natFact s := by
    rw [← natProd_shift_id]; apply natProd_congr; intro j _; omega
  have h2 : natProd s (fun j => d + 0 + j + 1) = natProd s (fun j => d + j + 1) := by
    apply natProd_congr; intro j _; omega
  rw [h1, h2]
  have hbf := binom_mul_fact (n := s + d) (k := d) (by omega)
  have hsub : s + d - d = s := by omega
  rw [hsub] at hbf
  have hshift := natProd_shift_add d s
  have hds : d + s = s + d := by omega
  rw [hds] at hshift
  apply Nat.eq_of_mul_eq_mul_left (natFact_pos d)
  rw [hshift, ← hbf]
  ring

private lemma part1_weyl_dimension :
    (∀ r s d, grassmannH0 r s d = grassmannH0 s r d) ∧
    (∀ r s, grassmannH0 r s 0 = 1) ∧
    (∀ r s, grassmannH0 r s 1 = (binom (r + s) r : ℚ)) ∧
    (∀ s d, grassmannH0 1 s d = (binom (s + d) d : ℚ)) ∧
    (∀ r d, grassmannH0 r 1 d = (binom (r + d) d : ℚ)) ∧
    grassmannH0 2 2 2 = 20 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r s d
    unfold grassmannH0
    rw [weylNum_symm, hookProd_symm]
  · intro r s
    unfold grassmannH0
    have hw0 : weylNum r s 0 = hookProd r s := by
      unfold weylNum hookProd
      apply natProd_congr; intro i _; apply natProd_congr; intro j _; omega
    rw [hw0]
    exact div_self (Nat.cast_ne_zero.mpr (by have := hookProd_pos r s; omega))
  · intro r s
    unfold grassmannH0
    exact rat_div_eq_of_nat (hookProd_pos r s) (weylNum_one_eq r s)
  · intro s d
    unfold grassmannH0
    exact rat_div_eq_of_nat (hookProd_pos 1 s) (weylNum_one_row s d)
  · intro r d
    unfold grassmannH0
    rw [weylNum_symm, hookProd_symm]
    exact rat_div_eq_of_nat (hookProd_pos 1 r) (weylNum_one_row r d)
  · unfold grassmannH0
    have h1 : weylNum 2 2 2 = 240 := by decide
    have h2 : hookProd 2 2 = 12 := by decide
    rw [h1, h2]
    norm_num

/-! ## Part 2: Plücker ambient-dimension upper bound and `d = 1` coincidence -/

private lemma plucker_ratio_step (r s d : ℕ) (hr : 1 ≤ r) (hs : 1 ≤ s) :
    (d + 1) * natProd r (fun i => d + s + i + 1) ≤
      (binom (r + s) r + d) * natProd r (fun i => d + i + 1) := by
  induction r with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      simp only [natProd, one_mul]
      have hb : binom (1 + s) 1 = s + 1 := by rw [binom_one]; omega
      rw [hb]
      have : (d + 1) * (d + s + 0 + 1) = (s + 1 + d) * (d + 0 + 1) := by ring
      omega
    | succ m' =>
      set r' := m' + 1
      have hih := ih (by omega)
      simp only [natProd]
      have hmul1 :
          (d + 1) * (natProd r' (fun i => d + s + i + 1) * (d + s + r' + 1)) ≤
            ((binom (r' + s) r' + d) * (d + s + r' + 1)) * natProd r' (fun i => d + i + 1) := by
        have := Nat.mul_le_mul_right (d + s + r' + 1) hih
        have hL : (d + 1) * natProd r' (fun i => d + s + i + 1) * (d + s + r' + 1) =
            (d + 1) * (natProd r' (fun i => d + s + i + 1) * (d + s + r' + 1)) := by ring
        have hR : (binom (r' + s) r' + d) * natProd r' (fun i => d + i + 1) * (d + s + r' + 1) =
            ((binom (r' + s) r' + d) * (d + s + r' + 1)) * natProd r' (fun i => d + i + 1) := by ring
        rw [hL, hR] at this
        exact this
      have hkey :
          (binom (r' + s) r' + d) * (d + s + r' + 1) ≤
            (binom (r' + 1 + s) (r' + 1) + d) * (d + r' + 1) := by
        have hbin : (r' + 1) * binom (r' + 1 + s) (r' + 1) = (r' + s + 1) * binom (r' + s) r' := by
          have heq : r' + 1 + s = (r' + s) + 1 := by omega
          rw [heq]
          exact binom_succ_succ_mul (r' + s) r'
        have hge : r' + 1 ≤ binom (r' + s) r' := binom_ge_succ hs
        apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < r' + 1)
        have hLHS :
            (r' + 1) * ((binom (r' + s) r' + d) * (d + s + r' + 1)) +
              s * d * (binom (r' + s) r' - (r' + 1)) =
            (r' + 1) * ((binom (r' + 1 + s) (r' + 1) + d) * (d + r' + 1)) := by
          have hsub : binom (r' + s) r' = (r' + 1) + (binom (r' + s) r' - (r' + 1)) := by omega
          have h1 :
              (r' + 1) * ((binom (r' + 1 + s) (r' + 1) + d) * (d + r' + 1)) =
              ((r' + 1) * binom (r' + 1 + s) (r' + 1)) * (d + r' + 1) +
                (r' + 1) * d * (d + r' + 1) := by ring
          rw [h1, hbin]
          have h2 :
              (r' + s + 1) * binom (r' + s) r' * (d + r' + 1) + (r' + 1) * d * (d + r' + 1) =
              (r' + 1) * ((binom (r' + s) r' + d) * (d + s + r' + 1)) +
                s * d * binom (r' + s) r' - s * d * (r' + 1) := by
            have hge2 : s * d * (r' + 1) ≤ s * d * binom (r' + s) r' :=
              Nat.mul_le_mul_left (s * d) hge
            have hpoly :
                (r' + s + 1) * binom (r' + s) r' * (d + r' + 1) + (r' + 1) * d * (d + r' + 1) +
                  s * d * (r' + 1) =
                (r' + 1) * ((binom (r' + s) r' + d) * (d + s + r' + 1)) +
                  s * d * binom (r' + s) r' := by ring
            omega
          rw [h2]
          have hge2 : s * d * (r' + 1) ≤ s * d * binom (r' + s) r' :=
            Nat.mul_le_mul_left (s * d) hge
          have hmulsub : s * d * (binom (r' + s) r' - (r' + 1)) =
              s * d * binom (r' + s) r' - s * d * (r' + 1) := Nat.mul_sub_left_distrib _ _ _
          omega
        omega
      have hmul2 := Nat.mul_le_mul_right (natProd r' (fun i => d + i + 1)) hkey
      have hR : (binom (r' + 1 + s) (r' + 1) + d) * (d + r' + 1) * natProd r' (fun i => d + i + 1) =
          (binom (r' + 1 + s) (r' + 1) + d) * (natProd r' (fun i => d + i + 1) * (d + r' + 1)) := by
        ring
      rw [hR] at hmul2
      exact Nat.le_trans hmul1 hmul2

private lemma weylNum_le_sharp_plucker (r s d : ℕ) (hr : 1 ≤ r) (hs : 1 ≤ s) :
    weylNum r s d ≤ binom (binom (r + s) r + d - 1) d * hookProd r s := by
  induction d with
  | zero =>
    have hw0 : weylNum r s 0 = hookProd r s := by
      unfold weylNum hookProd
      apply natProd_congr; intro i _; apply natProd_congr; intro j _; omega
    rw [hw0, binom_zero_right, one_mul]
  | succ m ih =>
    set N := binom (r + s) r
    have hN1 : 1 ≤ N := by
      have := binom_ge_succ (r := r) (s := s) hs
      omega
    have hstep := weylNum_step r s m
    have hratio := plucker_ratio_step r s m hr hs
    have hpos_den : 0 < (m + 1) * natProd r (fun i => m + i + 1) :=
      Nat.mul_pos (by omega) (natProd_pos r _ (fun _ _ => by omega))
    apply Nat.le_of_mul_le_mul_left _ hpos_den
    have hL : (m + 1) * natProd r (fun i => m + i + 1) * weylNum r s (m + 1) =
        weylNum r s m * ((m + 1) * natProd r (fun i => m + s + i + 1)) := by
      calc
        (m + 1) * natProd r (fun i => m + i + 1) * weylNum r s (m + 1)
          = (m + 1) * (weylNum r s (m + 1) * natProd r (fun i => m + i + 1)) := by ring
        _ = (m + 1) * (weylNum r s m * natProd r (fun i => m + s + i + 1)) := by rw [hstep]
        _ = weylNum r s m * ((m + 1) * natProd r (fun i => m + s + i + 1)) := by ring
    rw [hL]
    have h1 : weylNum r s m * ((m + 1) * natProd r (fun i => m + s + i + 1)) ≤
        (binom (N + m - 1) m * hookProd r s) * ((N + m) * natProd r (fun i => m + i + 1)) :=
      Nat.mul_le_mul ih hratio
    have hbin : (m + 1) * binom (N + (m + 1) - 1) (m + 1) = (N + m) * binom (N + m - 1) m := by
      have heq1 : N + (m + 1) - 1 = (N + m - 1) + 1 := by omega
      have heq2 : (N + m - 1) + 1 = N + m := by omega
      rw [heq1, binom_succ_succ_mul, heq2]
    have hR :
        (binom (N + m - 1) m * hookProd r s) * ((N + m) * natProd r (fun i => m + i + 1)) =
        (m + 1) * natProd r (fun i => m + i + 1) * (binom (N + (m + 1) - 1) (m + 1) * hookProd r s) := by
      calc
        (binom (N + m - 1) m * hookProd r s) * ((N + m) * natProd r (fun i => m + i + 1))
          = ((N + m) * binom (N + m - 1) m) * (natProd r (fun i => m + i + 1) * hookProd r s) := by ring
        _ = ((m + 1) * binom (N + (m + 1) - 1) (m + 1)) * (natProd r (fun i => m + i + 1) * hookProd r s) := by
            rw [← hbin]
        _ = (m + 1) * natProd r (fun i => m + i + 1) * (binom (N + (m + 1) - 1) (m + 1) * hookProd r s) := by ring
    rw [← hR]
    exact h1

private lemma part2_plucker_bound :
    (∀ r s d, 1 ≤ r → 1 ≤ s → grassmannH0 r s d ≤ (binom (binom (r + s) r + d - 1) d : ℚ)) ∧
    (∀ n k d, k < n → grassmannH0 (k + 1) (n - k) d ≤ (pluckerLambda n k d + 1 : ℚ)) ∧
    (∀ n k, k < n →
      cataneseLambda n k 1 = binom (n + 1) (k + 1) - 1 ∧
      cataneseLambda n k 1 = sharpPluckerLambda n k 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro r s d hr hs
    unfold grassmannH0
    exact rat_div_le_of_nat (hookProd_pos r s) (weylNum_le_sharp_plucker r s d hr hs)
  · intro n k d hk
    unfold grassmannH0 pluckerLambda
    have h1 := weylNum_le_sharp_plucker (k + 1) (n - k) d (by omega) (by omega)
    have hsum : k + 1 + (n - k) = n + 1 := by omega
    rw [hsum] at h1
    have hsym : binom (n + 1) (k + 1) = binom (n + 1) (n - k) := by
      have : n + 1 - (k + 1) = n - k := by omega
      rw [← this]
      exact (binom_symm (by omega)).symm
    rw [hsym] at h1
    have hmono : binom (binom (n + 1) (n - k) + d - 1) d ≤ binom (binom (n + 1) (n - k) + d) d :=
      binom_mono_left (by omega)
    have hpos_b : 1 ≤ binom (binom (n + 1) (n - k) + d) d := by
      have : d ≤ binom (n + 1) (n - k) + d := by omega
      have hbf := binom_mul_fact this
      have hfp := natFact_pos (binom (n + 1) (n - k) + d)
      by_contra h0
      have hz : binom (binom (n + 1) (n - k) + d) d = 0 := by omega
      rw [hz, zero_mul] at hbf
      omega
    have h2 : weylNum (k + 1) (n - k) d ≤ (binom (binom (n + 1) (n - k) + d) d - 1 + 1) * hookProd (k + 1) (n - k) := by
      have heq : binom (binom (n + 1) (n - k) + d) d - 1 + 1 = binom (binom (n + 1) (n - k) + d) d := by omega
      rw [heq]
      exact Nat.le_trans h1 (Nat.mul_le_mul_right _ hmono)
    simpa [Nat.cast_add, Nat.cast_one] using rat_div_le_of_nat (hookProd_pos (k + 1) (n - k)) h2
  · intro n k hk
    unfold cataneseLambda sharpPluckerLambda
    rw [binom_one]
    have hsym : binom (n + 1) (n - k) = binom (n + 1) (k + 1) := by
      have : n + 1 - (k + 1) = n - k := by omega
      rw [← this]
      exact binom_symm (by omega)
    rw [hsym]
    have hsub : binom (n + 1) (k + 1) + 1 - 1 = binom (n + 1) (k + 1) := by omega
    rw [hsub, binom_one]
    exact ⟨rfl, rfl⟩

/-! ## Part 3: Exact Schubert degree of Grassmannians -/

private lemma hookProd_two (s : ℕ) : hookProd 2 s = natFact s * natFact (s + 1) := by
  unfold hookProd
  simp only [natProd, one_mul]
  have h1 : natProd s (fun j => 0 + j + 1) = natFact s := by
    rw [← natProd_shift_id]; apply natProd_congr; intro j _; omega
  have h2 : natProd s (fun j => 1 + j + 1) = natFact (s + 1) := by
    have := natProd_shift_add 1 s
    have h1f : natFact 1 = 1 := rfl
    rw [h1f, one_mul] at this
    have heq : 1 + s = s + 1 := by omega
    rw [heq] at this
    exact this
  rw [h1, h2]

private lemma part3_schubert_degree :
    (∀ r s, grassmannDeg r s = grassmannDeg s r) ∧
    (∀ s, grassmannDeg 1 s = 1) ∧
    (∀ r, grassmannDeg r 1 = 1) ∧
    (∀ s, grassmannDeg 2 s * (s + 1 : ℚ) = (binom (2 * s) s : ℚ)) ∧
    (grassmannDeg 2 2 = 2 ∧ grassmannDeg 2 3 = 5 ∧ grassmannDeg 2 4 = 14) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro r s
    unfold grassmannDeg
    rw [mul_comm r s, hookProd_symm]
  · intro s
    unfold grassmannDeg hookProd
    simp only [one_mul, natProd]
    have h1 : natProd s (fun j => 0 + j + 1) = natFact s := by
      rw [← natProd_shift_id]; apply natProd_congr; intro j _; omega
    rw [h1]
    exact div_self (Nat.cast_ne_zero.mpr (by have := natFact_pos s; omega))
  · intro r
    unfold grassmannDeg
    rw [mul_comm r 1, hookProd_symm]
    unfold hookProd
    simp only [one_mul, natProd]
    have h1 : natProd r (fun j => 0 + j + 1) = natFact r := by
      rw [← natProd_shift_id]; apply natProd_congr; intro j _; omega
    rw [h1]
    exact div_self (Nat.cast_ne_zero.mpr (by have := natFact_pos r; omega))
  · intro s
    unfold grassmannDeg
    have hhb : 0 < hookProd 2 s := hookProd_pos 2 s
    have hb0 : (hookProd 2 s : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [div_mul_eq_mul_div, div_eq_iff hb0]
    have hnat : natFact (2 * s) * (s + 1) = binom (2 * s) s * hookProd 2 s := by
      rw [hookProd_two]
      have hbf := binom_mul_fact (n := 2 * s) (k := s) (by omega)
      have hsub : 2 * s - s = s := by omega
      rw [hsub] at hbf
      calc
        natFact (2 * s) * (s + 1)
          = (binom (2 * s) s * (natFact s * natFact s)) * (s + 1) := by rw [← hbf]
        _ = binom (2 * s) s * (natFact s * ((s + 1) * natFact s)) := by ring
        _ = binom (2 * s) s * (natFact s * natFact (s + 1)) := rfl
    have hcast : ((natFact (2 * s) * (s + 1) : ℕ) : ℚ) = ((binom (2 * s) s * hookProd 2 s : ℕ) : ℚ) :=
      congrArg (fun x : ℕ => (x : ℚ)) hnat
    simpa [Nat.cast_mul, Nat.cast_add, Nat.cast_one] using hcast
  · refine ⟨?_, ?_, ?_⟩
    · unfold grassmannDeg
      have h1 : natFact (2 * 2) = 24 := by decide
      have h2 : hookProd 2 2 = 12 := by decide
      rw [h1, h2]; norm_num
    · unfold grassmannDeg
      have h1 : natFact (2 * 3) = 720 := by decide
      have h2 : hookProd 2 3 = 144 := by decide
      rw [h1, h2]; norm_num
    · unfold grassmannDeg
      have h1 : natFact (2 * 4) = 40320 := by decide
      have h2 : hookProd 2 4 = 2880 := by decide
      rw [h1, h2]; norm_num

/-! ## Part 4: Singly-exponential bound for lines and factorial bound for all Grassmannians -/

private lemma binom_le_two_pow (n k : ℕ) : binom n k ≤ 2 ^ n := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp [binom_zero_right]
    | succ _ => simp [binom]
  | succ m ih =>
    cases k with
    | zero =>
      rw [binom_zero_right]
      exact Nat.one_le_pow _ 2 (by omega)
    | succ k' =>
      simp only [binom]
      have h1 := ih k'
      have h2 := ih (k' + 1)
      rw [pow_succ]
      omega

private lemma natFact_le_pow (n : ℕ) : natFact n ≤ n ^ n := by
  have hgen : ∀ k ≤ n, natFact k ≤ n ^ k := by
    intro k
    induction k with
    | zero => intro _; simp [natFact]
    | succ m ih =>
      intro hm
      simp only [natFact, pow_succ]
      have h1 : m + 1 ≤ n := hm
      have h2 : natFact m ≤ n ^ m := ih (by omega)
      calc
        (m + 1) * natFact m ≤ n * n ^ m := Nat.mul_le_mul h1 h2
        _ = n ^ m * n := by ring
  exact hgen n (Nat.le_refl n)

private lemma part4_degree_bounds :
    (∀ s, grassmannDeg 2 s ≤ (4 ^ s : ℚ)) ∧
    (∀ r s, grassmannDeg r s ≤ (natFact (r * s) : ℚ)) ∧
    (∀ r s, (natFact (r * s) : ℚ) ≤ ((r * s) ^ (r * s) : ℚ)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro s
    unfold grassmannDeg
    have hnat : natFact (2 * s) ≤ 4 ^ s * hookProd 2 s := by
      have hbf := binom_mul_fact (n := 2 * s) (k := s) (by omega)
      have hsub : 2 * s - s = s := by omega
      rw [hsub] at hbf
      have h2pow : binom (2 * s) s ≤ 4 ^ s := by
        have h := binom_le_two_pow (2 * s) s
        have h4 : 2 ^ (2 * s) = 4 ^ s := by
          rw [pow_mul]
          norm_num
        rw [h4] at h
        exact h
      rw [hookProd_two, ← hbf]
      have hfact_le : natFact s ≤ natFact (s + 1) := by
        rw [natFact]
        exact Nat.le_mul_of_pos_left _ (by omega)
      have h1 : binom (2 * s) s * (natFact s * natFact s) ≤ 4 ^ s * (natFact s * natFact s) :=
        Nat.mul_le_mul_right _ h2pow
      have h2 : 4 ^ s * (natFact s * natFact s) ≤ 4 ^ s * (natFact s * natFact (s + 1)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hfact_le)
      exact Nat.le_trans h1 h2
    simpa [Nat.cast_pow] using rat_div_le_of_nat (hookProd_pos 2 s) hnat
  · intro r s
    unfold grassmannDeg
    have hpos := hookProd_pos r s
    have hle : natFact (r * s) ≤ natFact (r * s) * hookProd r s :=
      Nat.le_mul_of_pos_right _ hpos
    exact rat_div_le_of_nat hpos hle
  · intro r s
    exact_mod_cast natFact_le_pow (r * s)

/-! ## Part 5: Doubly-exponential explosion of Catanese's bound vs. Grassmannian degree -/

private lemma central_binom_ge_two_pow : ∀ m, 1 ≤ m → 2 ^ m ≤ binom (2 * m) m := by
  intro m
  induction m with
  | zero => intro h; omega
  | succ k ih =>
    intro _
    cases k with
    | zero => decide
    | succ k' =>
      set m' := k' + 1
      have hih := ih (by omega)
      have h1 : (m' + 1) * binom (2 * m' + 2) (m' + 1) = (2 * m' + 2) * binom (2 * m' + 1) m' :=
        binom_succ_succ_mul (2 * m' + 1) m'
      have h2 : binom (2 * m' + 1) m' = binom (2 * m') m' + binom (2 * m') (m' - 1) := by
        have hm' : m' = (m' - 1) + 1 := by omega
        conv_lhs => rw [hm']
        rw [binom]
        have : m' - 1 + 1 = m' := by omega
        rw [this]
        ring
      have hge : 2 * (m' + 1) * binom (2 * m') m' ≤ (m' + 1) * binom (2 * (m' + 1)) (m' + 1) := by
        have heq : 2 * (m' + 1) = 2 * m' + 2 := by omega
        conv_rhs => rw [heq, h1, h2]
        have : (2 * m' + 2) * (binom (2 * m') m' + binom (2 * m') (m' - 1)) =
            2 * (m' + 1) * binom (2 * m') m' + (2 * m' + 2) * binom (2 * m') (m' - 1) := by ring
        omega
      have hstep : 2 * binom (2 * m') m' ≤ binom (2 * (m' + 1)) (m' + 1) := by
        apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < m' + 1)
        have : (m' + 1) * (2 * binom (2 * m') m') = 2 * (m' + 1) * binom (2 * m') m' := by ring
        rw [this]
        exact hge
      rw [pow_succ]
      omega

private lemma sq_le_two_pow {m : ℕ} (hm : 5 ≤ m) : m * m ≤ 2 ^ m := by
  induction m with
  | zero => omega
  | succ k ih =>
    by_cases hk : k < 5
    · have hk5 : k + 1 = 5 := by omega
      rw [hk5]; decide
    · have hih := ih (by omega)
      have hlin : 2 * k + 1 ≤ k * k := by
        have hmul : k * k = (k - 5) * (k - 5) + 10 * (k - 5) + 25 := by
          have : k = (k - 5) + 5 := by omega
          conv_lhs => rw [this]
          ring
        omega
      have hsq : (k + 1) * (k + 1) = k * k + (2 * k + 1) := by ring
      rw [hsq, pow_succ]
      omega

private lemma cube_lt_two_pow_sub_one {m : ℕ} (hm : 10 ≤ m) : m * m * m < 2 ^ m - 1 := by
  induction m with
  | zero => omega
  | succ k ih =>
    by_cases hk : k < 10
    · have hk10 : k + 1 = 10 := by omega
      rw [hk10]; decide
    · have hih := ih (by omega)
      have h3 : (k + 1) * (k + 1) * (k + 1) ≤ 2 * (k * k * k) := by
        have h1 : k = (k - 10) + 10 := by omega
        set t := k - 10
        have hpoly :
            2 * ((t + 10) * (t + 10) * (t + 10)) =
            ((t + 10) + 1) * ((t + 10) + 1) * ((t + 10) + 1) +
              (t * t * t + 27 * t * t + 237 * t + 669) := by ring
        rw [h1]
        omega
      rw [pow_succ]
      omega

private lemma part5_asymptotic_separation :
    (∀ m, 1 ≤ m → 2 ^ m ≤ binom (2 * m) m) ∧
    (∀ m, 1 ≤ m → 3 ^ (2 ^ m - 1) ≤ 3 ^ cataneseLambda (2 * m - 1) (m - 1) 1) ∧
    (∀ m, 10 ≤ m → grassmannDeg m m < (3 ^ cataneseLambda (2 * m - 1) (m - 1) 1 : ℚ)) := by
  refine ⟨central_binom_ge_two_pow, ?_, ?_⟩
  · intro m hm
    unfold cataneseLambda
    have h1 : 2 * m - 1 + 1 = 2 * m := by omega
    have h2 : m - 1 + 1 = m := by omega
    rw [h1, h2, binom_one]
    have hbin := central_binom_ge_two_pow m hm
    exact Nat.pow_le_pow_right (by omega) (by omega)
  · intro m hm
    unfold grassmannDeg
    have hpos := hookProd_pos m m
    have hcat : 3 ^ (2 ^ m - 1) ≤ 3 ^ cataneseLambda (2 * m - 1) (m - 1) 1 := by
      unfold cataneseLambda
      have h1 : 2 * m - 1 + 1 = 2 * m := by omega
      have h2 : m - 1 + 1 = m := by omega
      rw [h1, h2, binom_one]
      have hbin := central_binom_ge_two_pow m (by omega)
      exact Nat.pow_le_pow_right (by omega) (by omega)
    have hfact_lt : natFact (m * m) < 3 ^ (2 ^ m - 1) := by
      have h1 : natFact (m * m) ≤ (m * m) ^ (m * m) := natFact_le_pow (m * m)
      have hsq : m * m ≤ 2 ^ m := sq_le_two_pow (by omega)
      have h2 : (m * m) ^ (m * m) ≤ (2 ^ m) ^ (m * m) := Nat.pow_le_pow_left hsq (m * m)
      have h3 : (2 ^ m) ^ (m * m) = 2 ^ (m * m * m) := by
        rw [← pow_mul]
        congr 1
        ring
      have hcube : m * m * m < 2 ^ m - 1 := cube_lt_two_pow_sub_one hm
      have h4 : 2 ^ (m * m * m) < 2 ^ (2 ^ m - 1) :=
        Nat.pow_lt_pow_right (by omega) hcube
      have h5 : 2 ^ (2 ^ m - 1) ≤ 3 ^ (2 ^ m - 1) :=
        Nat.pow_le_pow_left (by omega) (2 ^ m - 1)
      omega
    have hlt : natFact (m * m) < 3 ^ cataneseLambda (2 * m - 1) (m - 1) 1 * hookProd m m := by
      have hle := Nat.le_mul_of_pos_right (3 ^ cataneseLambda (2 * m - 1) (m - 1) 1) hpos
      omega
    have := rat_div_lt_of_nat hpos hlt
    simpa [Nat.cast_pow] using this

end OMA.P_mo_378024

theorem OMA.solution : type_of% @OMA.S_mo_378024.main :=
  ⟨OMA.P_mo_378024.part1_weyl_dimension,
   OMA.P_mo_378024.part2_plucker_bound,
   OMA.P_mo_378024.part3_schubert_degree,
   OMA.P_mo_378024.part4_degree_bounds,
   OMA.P_mo_378024.part5_asymptotic_separation⟩
