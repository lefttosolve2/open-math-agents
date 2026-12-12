import OMAStatements.S_mo_462980

open OMA.S_mo_462980

namespace OMA.P_mo_462980

/-! ## Helper lemmas for `natSum` and `binom` -/

private lemma natSum_congr (n : ℕ) (f g : ℕ → ℕ) (h : ∀ i < n, f i = g i) :
    natSum n f = natSum n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [natSum]
    rw [ih (fun i hi => h i (by omega)), h m (by omega)]

private lemma natSum_le (n : ℕ) (f g : ℕ → ℕ) (h : ∀ i < n, f i ≤ g i) :
    natSum n f ≤ natSum n g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ m ih =>
    simp only [natSum]
    exact Nat.add_le_add (ih (fun i hi => h i (by omega))) (h m (by omega))

private lemma natSum_zero (n : ℕ) (f : ℕ → ℕ) (h : ∀ i < n, f i = 0) :
    natSum n f = 0 := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [natSum]
    rw [ih (fun i hi => h i (by omega)), h m (by omega)]

private lemma natSum_add (n : ℕ) (f g : ℕ → ℕ) :
    natSum n (fun i => f i + g i) = natSum n f + natSum n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [natSum, ih]
    ring

private lemma natSum_mul_left (n c : ℕ) (f : ℕ → ℕ) :
    natSum n (fun i => c * f i) = c * natSum n f := by
  induction n with
  | zero => simp [natSum]
  | succ m ih =>
    simp only [natSum, ih]
    ring

private lemma natSum_succ_zero (n : ℕ) (f : ℕ → ℕ) :
    natSum (n + 1) f = f 0 + natSum n (fun i => f (i + 1)) := by
  induction n with
  | zero => simp [natSum]
  | succ m ih =>
    change natSum (m + 1) f + f (m + 1) = f 0 + (natSum m (fun i => f (i + 1)) + f (m + 1))
    rw [ih]
    ring

private lemma natSum_reverse (n : ℕ) (f : ℕ → ℕ) :
    natSum n (fun i => f (n - 1 - i)) = natSum n f := by
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [natSum_succ_zero]
    simp only [Nat.add_sub_cancel, Nat.sub_zero]
    have hcongr : natSum m (fun i => f (m - (i + 1))) = natSum m (fun i => f (m - 1 - i)) :=
      natSum_congr m _ _ (fun i _ => by congr 1; omega)
    rw [hcongr, ih, natSum]
    ring

private lemma natSum_even_of_symm :
    ∀ (n : ℕ) (f : ℕ → ℕ),
      (∀ i < n, f (n - 1 - i) = f i) →
      (n % 2 = 1 → 2 ∣ f (n / 2)) →
      2 ∣ natSum n f := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro f hsym hmid
    match n with
    | 0 => exact ⟨0, rfl⟩
    | 1 =>
      simp only [natSum, zero_add]
      exact hmid rfl
    | m + 2 =>
      rw [natSum_succ_zero, natSum]
      have h0 : f (m + 1) = f 0 := by
        have := hsym 0 (by omega)
        simpa using this
      rw [h0]
      have hsub : 2 ∣ natSum m (fun i => f (i + 1)) := by
        apply ih m (by omega) (fun i => f (i + 1))
        · intro i hi
          have h1 := hsym (i + 1) (by omega)
          have heq : m + 2 - 1 - (i + 1) = m - 1 - i + 1 := by omega
          rw [← heq]
          exact h1
        · intro hodd
          have hodd2 : (m + 2) % 2 = 1 := by omega
          have hdiv := hmid hodd2
          have heq : (m + 2) / 2 = m / 2 + 1 := by omega
          rw [heq] at hdiv
          exact hdiv
      rcases hsub with ⟨q, hq⟩
      refine ⟨f 0 + q, ?_⟩
      rw [hq]
      ring

private lemma natSum_swap (a b : ℕ) (f : ℕ → ℕ → ℕ) :
    natSum a (fun i => natSum b (fun j => f i j)) =
      natSum b (fun j => natSum a (fun i => f i j)) := by
  induction a with
  | zero =>
    simp only [natSum]
    symm
    exact natSum_zero b _ (fun _ _ => rfl)
  | succ m ih =>
    simp only [natSum, ih, ← natSum_add]

private lemma binom_self (n : ℕ) : binom n n = 1 := by
  induction n with
  | zero => rfl
  | succ m ih =>
    have h0 : binom m (m + 1) = 0 := by
      clear ih
      induction m with
      | zero => rfl
      | succ r ihr =>
        simp only [binom]
        have : binom r (r + 2) = 0 := by
          clear ihr
          generalize h : r + 2 = k
          have hk : r < k := by omega
          clear h
          induction r generalizing k with
          | zero => cases k with | zero => omega | succ _ => rfl
          | succ s ihs =>
            cases k with
            | zero => omega
            | succ k' =>
              simp only [binom]
              rw [ihs k' (by omega), ihs (k' + 1) (by omega)]
        rw [ihr, this]
    simp only [binom, ih, h0, add_zero]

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

private lemma binom_one (n : ℕ) : binom n 1 = n := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [binom, ih]
    omega

private lemma binom_two_succ (n : ℕ) : binom (n + 1) 2 = binom n 2 + n := by
  change binom n 1 + binom n 2 = binom n 2 + n
  rw [binom_one]
  ring

private lemma binom_symm {n k : ℕ} (h : k ≤ n) : binom n (n - k) = binom n k := by
  induction n generalizing k with
  | zero =>
    have hk : k = 0 := by omega
    subst hk; rfl
  | succ m ih =>
    cases k with
    | zero =>
      simp only [Nat.sub_zero, binom, binom_self]
    | succ k' =>
      by_cases hlt : k' = m
      · subst hlt
        simp only [Nat.sub_self, binom, binom_self, binom_eq_zero_of_lt (by omega : k' < k' + 1), add_zero]
      · have hle : k' ≤ m := by omega
        have hsub : m + 1 - (k' + 1) = (m - (k' + 1)) + 1 := by omega
        rw [hsub]
        simp only [binom]
        have h1 : m - (k' + 1) = m - k' - 1 := by omega
        have h2 : binom m (m - (k' + 1)) = binom m (k' + 1) := ih (by omega)
        have h3 : binom m (m - (k' + 1) + 1) = binom m k' := by
          have : m - (k' + 1) + 1 = m - k' := by omega
          rw [this]
          exact ih hle
        rw [h2, h3]
        ring

private lemma binom_central_even {k : ℕ} (hk : 1 ≤ k) : 2 ∣ binom (2 * k) k := by
  cases k with
  | zero => omega
  | succ k' =>
    have h2k : 2 * (k' + 1) = (2 * k' + 1) + 1 := by omega
    rw [h2k, binom]
    have hsym : binom (2 * k' + 1) (k' + 1) = binom (2 * k' + 1) k' := by
      have heq : (2 * k' + 1) - k' = k' + 1 := by omega
      rw [← heq]
      exact binom_symm (by omega)
    rw [hsym]
    exact ⟨binom (2 * k' + 1) k', by ring⟩

private lemma natSum_binom_pow (n a b : ℕ) :
    natSum (n + 1) (fun j => binom n j * a ^ j * b ^ (n - j)) = (a + b) ^ n := by
  induction n with
  | zero => simp [natSum, binom]
  | succ m ih =>
    rw [natSum_succ_zero]
    have htail :
        natSum (m + 1) (fun j => binom (m + 1) (j + 1) * a ^ (j + 1) * b ^ (m + 1 - (j + 1))) =
        natSum (m + 1) (fun j => binom m j * a ^ (j + 1) * b ^ (m - j)) +
        natSum (m + 1) (fun j => binom m (j + 1) * a ^ (j + 1) * b ^ (m - j)) := by
      rw [← natSum_add]
      apply natSum_congr
      intro j _
      have hsub : m + 1 - (j + 1) = m - j := by omega
      rw [hsub, binom]
      ring
    rw [htail]
    have h1 :
        natSum (m + 1) (fun j => binom m j * a ^ (j + 1) * b ^ (m - j)) = a * (a + b) ^ m := by
      rw [← ih, ← natSum_mul_left]
      apply natSum_congr
      intro j _
      rw [pow_succ]
      ring
    have h2 :
        binom (m + 1) 0 * a ^ 0 * b ^ (m + 1 - 0) +
          natSum (m + 1) (fun j => binom m (j + 1) * a ^ (j + 1) * b ^ (m - j)) =
        b * (a + b) ^ m := by
      have hlast :
          natSum (m + 1) (fun j => binom m (j + 1) * a ^ (j + 1) * b ^ (m - j)) =
          natSum m (fun j => binom m (j + 1) * a ^ (j + 1) * b ^ (m - j)) := by
        rw [natSum, binom_eq_zero_of_lt (by omega)]
        simp
      rw [hlast, ← ih, ← natSum_mul_left, natSum_succ_zero]
      have hfirst : binom (m + 1) 0 * a ^ 0 * b ^ (m + 1 - 0) = b * (binom m 0 * a ^ 0 * b ^ (m - 0)) := by
        simp only [binom, pow_zero, Nat.sub_zero, pow_succ]
        ring
      rw [hfirst]
      congr 1
      apply natSum_congr
      intro j hj
      have hsub : m - j = (m - (j + 1)) + 1 := by omega
      rw [hsub, pow_succ]
      ring
    rw [pow_succ]
    calc
      binom (m + 1) 0 * a ^ 0 * b ^ (m + 1 - 0) +
          (natSum (m + 1) (fun j => binom m j * a ^ (j + 1) * b ^ (m - j)) +
            natSum (m + 1) (fun j => binom m (j + 1) * a ^ (j + 1) * b ^ (m - j)))
        = (binom (m + 1) 0 * a ^ 0 * b ^ (m + 1 - 0) +
            natSum (m + 1) (fun j => binom m (j + 1) * a ^ (j + 1) * b ^ (m - j))) +
          natSum (m + 1) (fun j => binom m j * a ^ (j + 1) * b ^ (m - j)) := by ring
      _ = b * (a + b) ^ m + a * (a + b) ^ m := by rw [h1, h2]
      _ = (a + b) ^ m * (a + b) := by ring

private lemma natSum_binom (n : ℕ) : natSum (n + 1) (fun j => binom n j) = 2 ^ n := by
  have h := natSum_binom_pow n 1 1
  have hcongr : natSum (n + 1) (fun j => binom n j * 1 ^ j * 1 ^ (n - j)) =
      natSum (n + 1) (fun j => binom n j) :=
    natSum_congr (n + 1) _ _ (fun j _ => by simp)
  rw [hcongr] at h
  exact h

private lemma binom_pos {n k : ℕ} (h : k ≤ n) : 1 ≤ binom n k := by
  induction n generalizing k with
  | zero =>
    have hk : k = 0 := by omega
    subst hk; exact Nat.le_refl 1
  | succ m ih =>
    cases k with
    | zero => exact Nat.le_refl 1
    | succ k' =>
      simp only [binom]
      have := ih (k := k') (by omega)
      omega

private lemma binom_le_pow (n k : ℕ) : binom n k ≤ n ^ k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp [binom]
    | succ k' => simp [binom]
  | succ m ih =>
    cases k with
    | zero => simp [binom]
    | succ k' =>
      simp only [binom]
      have h1 : binom m k' ≤ m ^ k' := ih k'
      have h2 : binom m (k' + 1) ≤ m ^ (k' + 1) := ih (k' + 1)
      have h3 : m ^ k' ≤ (m + 1) ^ k' := Nat.pow_le_pow_left (by omega) k'
      have h4 : m ^ k' + m ^ (k' + 1) = m ^ k' * (m + 1) := by rw [pow_succ]; ring
      have h5 : m ^ k' * (m + 1) ≤ (m + 1) ^ k' * (m + 1) := Nat.mul_le_mul_right (m + 1) h3
      rw [pow_succ]
      omega

/-! ## Unfolding lemmas for `keelMemo` and `keelPoly` -/

private lemma keelMemo_eq_keelPoly {N k : ℕ} (h : k ≤ N) (m : ℕ) :
    keelMemo N k m = keelPoly k m := by
  induction N with
  | zero =>
    have hk : k = 0 := by omega
    subst hk; rfl
  | succ M ih =>
    by_cases hEq : k = M + 1
    · subst hEq; rfl
    · simp only [keelMemo, hEq, ↓reduceIte]
      exact ih (by omega)

private lemma keelPoly_le_three {n : ℕ} (hn : n ≤ 3) (m : ℕ) :
    keelPoly n m = if m = 0 then 1 else 0 := by
  match n with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl

private lemma keelPoly_succ_zero {n : ℕ} (hn : 3 ≤ n) :
    keelPoly (n + 1) 0 = keelPoly n 0 := by
  unfold keelPoly
  simp only [keelMemo, ↓reduceIte, keelStep]
  have hnot : ¬ n < 3 := by omega
  simp only [hnot, ↓reduceIte]

private lemma keelPoly_zero {n : ℕ} (hn : 3 ≤ n) : keelPoly n 0 = 1 := by
  induction n with
  | zero => omega
  | succ m ih =>
    by_cases hm : m < 3
    · have : m + 1 = 3 := by omega
      rw [this]; rfl
    · rw [keelPoly_succ_zero (by omega)]
      exact ih (by omega)

private lemma keelConvWith_memo {n m : ℕ} :
    keelConvWith (keelMemo n) n m = keelConv n m := by
  unfold keelConv keelConvWith
  apply natSum_congr
  intro idx hidx
  dsimp only
  congr 1
  apply natSum_congr
  intro r _
  rw [keelMemo_eq_keelPoly (by omega), keelMemo_eq_keelPoly (by omega)]

private lemma keelPoly_succ_succ {n : ℕ} (hn : 3 ≤ n) (m : ℕ) :
    keelPoly (n + 1) (m + 1) = keelPoly n (m + 1) + keelPoly n m + keelConv n m / 2 := by
  unfold keelPoly
  simp only [keelMemo, ↓reduceIte, keelStep]
  have hnot : ¬ n < 3 := by omega
  simp only [hnot, ↓reduceIte]
  rw [keelMemo_eq_keelPoly (Nat.le_refl n), keelMemo_eq_keelPoly (Nat.le_refl n),
    keelConvWith_memo]

/-! ## Part 1: Exactness of Keel's recursion, low-`n` values, and closed-form `b_2` -/

private lemma keelConv_even {n : ℕ} (hn : 3 ≤ n) (m : ℕ) : 2 ∣ keelConv n m := by
  unfold keelConv keelConvWith
  apply natSum_even_of_symm
  · intro idx hidx
    dsimp only
    have hidx' : n - 3 - 1 - idx + 2 = n - (idx + 2) := by omega
    rw [hidx', binom_symm (by omega)]
    congr 1
    rw [← natSum_reverse (m + 1)]
    apply natSum_congr
    intro r hr
    have hr1 : m + 1 - 1 - r = m - r := by omega
    have hr2 : m - (m - r) = r := by omega
    have hj1 : n - (n - (idx + 2)) + 1 = idx + 2 + 1 := by omega
    rw [hr1, hr2, hj1]
    ring
  · intro hodd
    have hn_even : n % 2 = 0 := by omega
    have hk : 1 ≤ n / 2 := by omega
    have hmid : (n - 3) / 2 + 2 = n / 2 := by omega
    have h2k : n = 2 * (n / 2) := by omega
    rw [hmid]
    have hdiv : 2 ∣ binom (2 * (n / 2)) (n / 2) := binom_central_even hk
    rw [← h2k] at hdiv
    exact Nat.dvd_mul_right_of_dvd hdiv _

private lemma keelConv_zero_closed {n : ℕ} (hn : 3 ≤ n) :
    keelConv n 0 + 2 * n + 2 = 2 ^ n := by
  unfold keelConv keelConvWith
  have h1 :
      natSum (n - 3) (fun idx =>
        binom n (idx + 2) * natSum 1 (fun r => keelPoly (idx + 2 + 1) r * keelPoly (n - (idx + 2) + 1) (0 - r))) =
      natSum (n - 3) (fun idx => binom n (idx + 2)) := by
    apply natSum_congr
    intro idx hidx
    simp only [natSum, zero_add, Nat.sub_zero]
    rw [keelPoly_zero (by omega), keelPoly_zero (by omega)]
    ring
  rw [h1]
  have hfull := natSum_binom n
  -- Split `natSum (n + 1)` into j = 0, j = 1, j = 2..n-2, j = n-1, j = n
  have hsplit :
      natSum (n + 1) (fun j => binom n j) =
        binom n 0 + binom n 1 + natSum (n - 3) (fun idx => binom n (idx + 2)) +
          binom n (n - 1) + binom n n := by
    have hn1 : n + 1 = (n - 1) + 2 := by omega
    rw [hn1, natSum, natSum]
    have heq1 : n - 1 + 1 = n := by omega
    rw [heq1]
    have hn2 : n - 1 = (n - 3) + 2 := by omega
    rw [hn2, natSum_succ_zero, natSum_succ_zero]
    ring
  rw [hsplit] at hfull
  have hb0 : binom n 0 = 1 := by cases n <;> rfl
  have hb1 : binom n 1 = n := binom_one n
  have hbn1 : binom n (n - 1) = n := by
    have := binom_symm (n := n) (k := 1) (by omega)
    rw [this, binom_one]
  have hbn : binom n n = 1 := binom_self n
  rw [hb0, hb1, hbn1, hbn] at hfull
  omega

private lemma keelPoly_one_closed {n : ℕ} (hn : 3 ≤ n) :
    keelPoly n 1 + binom n 2 + 1 = 2 ^ (n - 1) := by
  induction n with
  | zero => omega
  | succ m ih =>
    by_cases hm : m < 3
    · have hm3 : m + 1 = 3 := by omega
      rw [hm3]
      decide
    · have hm3 : 3 ≤ m := by omega
      rw [keelPoly_succ_succ hm3 0, keelPoly_zero hm3]
      have hih := ih hm3
      have hconv := keelConv_zero_closed hm3
      have heven := keelConv_even hm3 0
      rcases heven with ⟨q, hq⟩
      have hdiv : keelConv m 0 / 2 = q := by rw [hq]; omega
      rw [hdiv]
      rw [hq] at hconv
      have hpow : 2 ^ m = 2 * 2 ^ (m - 1) := by
        have : m = (m - 1) + 1 := by omega
        conv_lhs => rw [this]
        rw [pow_succ]
        ring
      rw [binom_two_succ]
      simp only [Nat.add_sub_cancel, zero_add]
      omega

private lemma part1_keel_exact :
    (∀ n m, 3 ≤ n → 2 ∣ keelConv n m) ∧
    (∀ n, 3 ≤ n → bettiM0 0 n = 1) ∧
    (bettiM0 2 4 = 1 ∧ bettiM0 2 5 = 5 ∧ bettiM0 4 5 = 1 ∧
      bettiM0 2 6 = 16 ∧ bettiM0 4 6 = 16 ∧ bettiM0 6 6 = 1) ∧
    (∀ n, 3 ≤ n → bettiM0 2 n = 2 ^ (n - 1) - binom n 2 - 1) := by
  refine ⟨fun n m hn => keelConv_even hn m, fun n hn => ?_, ?_, fun n hn => ?_⟩
  · simp only [bettiM0, Nat.zero_mod, ↓reduceIte, Nat.zero_div]
    exact keelPoly_zero hn
  · exact ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
  · simp only [bettiM0, Nat.mod_self, ↓reduceIte, Nat.div_self (by omega : 0 < 2)]
    have h := keelPoly_one_closed hn
    omega

/-! ## Part 2: Complete genus-0 characterization of `Z(0)` and `P(0)` -/

private lemma keelPoly_mono_diag {n : ℕ} (hn : 3 ≤ n) (m : ℕ) :
    keelPoly n m ≤ keelPoly (n + 1) (m + 1) := by
  rw [keelPoly_succ_succ hn m]
  omega

private lemma keelPoly_lower_from_b2 :
    ∀ (m n : ℕ), 1 ≤ m → m + 2 ≤ n → keelPoly (n - (m - 1)) 1 ≤ keelPoly n m := by
  intro m
  induction m with
  | zero => intro _ h; omega
  | succ r ih =>
    intro n _ hn
    cases r with
    | zero =>
      simp only [Nat.sub_self, Nat.sub_zero]
      exact Nat.le_refl _
    | succ s =>
      have hn1 : 3 ≤ n - 1 := by omega
      have hstep : keelPoly (n - 1) (s + 1) ≤ keelPoly n (s + 2) := by
        have heq : n = (n - 1) + 1 := by omega
        conv_rhs => rw [heq]
        exact keelPoly_mono_diag hn1 (s + 1)
      have hih := ih (n - 1) (by omega) (by omega)
      have hsub : n - 1 - (s + 1 - 1) = n - (s + 2 - 1) := by omega
      rw [hsub] at hih
      exact Nat.le_trans hih hstep

private lemma sq_le_two_pow {K : ℕ} (hK : 5 ≤ K) : K * K ≤ 2 ^ K := by
  induction K with
  | zero => omega
  | succ m ih =>
    by_cases hm : m < 5
    · have hm5 : m + 1 = 5 := by omega
      rw [hm5]; decide
    · have hih := ih (by omega)
      have hlin : 2 * m + 1 ≤ m * m := by
        have h5 : 5 ≤ m := by omega
        have : (m - 5) * (m - 5) + 8 * (m - 5) + 14 ≥ 0 := Nat.zero_le _
        have hmul : m * m = (m - 5) * (m - 5) + 10 * (m - 5) + 25 := by
          have : m = (m - 5) + 5 := by omega
          conv_lhs => rw [this]
          ring
        omega
      have hsq : (m + 1) * (m + 1) = m * m + (2 * m + 1) := by ring
      rw [hsq, pow_succ]
      omega

private lemma binom_two_add_one_le_two_pow {n : ℕ} (hn : 6 ≤ n) :
    binom n 2 + 1 ≤ 2 ^ (n - 2) := by
  induction n with
  | zero => omega
  | succ m ih =>
    by_cases hm : m < 6
    · have hm6 : m + 1 = 6 := by omega
      rw [hm6]; decide
    · have hm6 : 6 ≤ m := by omega
      have hih := ih hm6
      rw [binom_two_succ]
      have hpow : 2 ^ (m + 1 - 2) = 2 * 2 ^ (m - 2) := by
        have : m + 1 - 2 = (m - 2) + 1 := by omega
        rw [this, pow_succ]; ring
      have hml : m ≤ 2 ^ (m - 2) := by
        have h1 : ∀ t, t + 4 ≤ 2 ^ (t + 2) := by
          intro t
          induction t with
          | zero => decide
          | succ u ihu =>
            have : u + 1 + 2 = (u + 2) + 1 := by omega
            rw [this, pow_succ]
            omega
        have := h1 (m - 4)
        have heq1 : m - 4 + 4 = m := by omega
        have heq2 : m - 4 + 2 = m - 2 := by omega
        rw [heq1, heq2] at this
        exact this
      rw [hpow]
      omega

private lemma exists_b2_gt_poly (C d : ℕ) :
    ∃ n, 6 ≤ n ∧ C * n ^ d < 2 ^ (n - 1) - binom n 2 - 1 := by
  set K := max (C + 1) (2 * d + 5)
  have hK5 : 5 ≤ K := Nat.le_trans (by omega) (Nat.le_max_right _ _)
  have hKC : C + 1 ≤ K := Nat.le_max_left _ _
  have hKd : 2 * d + 5 ≤ K := Nat.le_max_right _ _
  have hsq : K * K ≤ 2 ^ K := sq_le_two_pow hK5
  have hKmul : K * (d + 1) + 2 ≤ K * K := by
    have h1 : d + 2 ≤ K := by omega
    have h2 : K * (d + 2) ≤ K * K := Nat.mul_le_mul_left K h1
    have h3 : K * (d + 1) + 2 ≤ K * (d + 2) := by
      have : K * (d + 2) = K * (d + 1) + K := by ring
      omega
    exact Nat.le_trans h3 h2
  have hKpow : K * (d + 1) ≤ 2 ^ K - 2 := by omega
  set n := 2 ^ K
  have hn6 : 6 ≤ n := by
    have : 25 ≤ K * K := Nat.mul_le_mul hK5 hK5
    omega
  refine ⟨n, hn6, ?_⟩
  have hC_lt : C < 2 ^ K := by
    have : K ≤ K * K := Nat.le_mul_self K
    omega
  have h1 : C * n ^ d < 2 ^ K * (2 ^ K) ^ d := by
    exact Nat.mul_lt_mul_of_pos_right hC_lt (Nat.pow_pos (by omega : 0 < n))
  have h2 : 2 ^ K * (2 ^ K) ^ d = 2 ^ (K * (d + 1)) := by
    rw [← pow_mul, ← pow_add]
    congr 1
    ring
  have h3 : 2 ^ (K * (d + 1)) ≤ 2 ^ (n - 2) := Nat.pow_le_pow_right (by omega) hKpow
  have h4 : 2 ^ (n - 2) ≤ 2 ^ (n - 1) - binom n 2 - 1 := by
    have hb := binom_two_add_one_le_two_pow hn6
    have hpow : 2 ^ (n - 1) = 2 * 2 ^ (n - 2) := by
      have : n - 1 = (n - 2) + 1 := by omega
      rw [this, pow_succ]; ring
    omega
  exact Nat.lt_of_lt_of_le (by rw [← h2]; exact h1) (Nat.le_trans h3 h4)

private lemma not_poly_bounded_even {m : ℕ} (hm : 1 ≤ m) :
    ¬ IsPolyBounded (bettiM0 (2 * m)) := by
  rintro ⟨C, d, hbound⟩
  obtain ⟨n0, hn0, hlt⟩ := exists_b2_gt_poly (C * (m + 1) ^ d) d
  set n := n0 + (m - 1)
  have hn3 : 3 ≤ n := by omega
  have hle_b : bettiM0 (2 * m) n ≤ C * n ^ d := hbound n hn3
  have hn_le : n ≤ (m + 1) * n0 := by
    have : m - 1 ≤ m * n0 := Nat.le_trans (by omega) (Nat.le_mul_of_pos_right m (by omega))
    have : (m + 1) * n0 = n0 + m * n0 := by ring
    omega
  have hpow_le : C * n ^ d ≤ C * (m + 1) ^ d * n0 ^ d := by
    have hp : n ^ d ≤ ((m + 1) * n0) ^ d := Nat.pow_le_pow_left hn_le d
    rw [mul_pow] at hp
    have := Nat.mul_le_mul_left C hp
    simpa [mul_assoc] using this
  have hlow : bettiM0 2 n0 ≤ bettiM0 (2 * m) n := by
    have h1 := keelPoly_lower_from_b2 m n hm (by omega)
    have hsub : n - (m - 1) = n0 := by omega
    rw [hsub] at h1
    have heven2 : (2 * m) % 2 = 0 := by omega
    have hdiv2 : (2 * m) / 2 = m := by omega
    simp only [bettiM0, Nat.mod_self, ↓reduceIte, Nat.div_self (by omega : 0 < 2), heven2, hdiv2]
    exact h1
  have hb2 : bettiM0 2 n0 = 2 ^ (n0 - 1) - binom n0 2 - 1 := by
    simp only [bettiM0, Nat.mod_self, ↓reduceIte, Nat.div_self (by omega : 0 < 2)]
    have h := keelPoly_one_closed (by omega : 3 ≤ n0)
    omega
  rw [hb2] at hlow
  omega

private lemma part2_Z0_P0_and_lower_bound :
    (∀ j, IsZeroSeq (bettiM0 j) ↔ j % 2 = 1) ∧
    (∀ j, IsPolyBounded (bettiM0 j) ↔ j = 0 ∨ j % 2 = 1) ∧
    (∀ m n, 1 ≤ m → m + 2 ≤ n → bettiM0 2 (n - (m - 1)) ≤ bettiM0 (2 * m) n) := by
  refine ⟨?_, ?_, ?_⟩
  · intro j
    constructor
    · intro hzero
      by_cases hodd : j % 2 = 1
      · exact hodd
      · have heven : j % 2 = 0 := by omega
        cases hm : j / 2 with
        | zero =>
          have hj0 : j = 0 := by omega
          have h0 := hzero 3 (Nat.le_refl 3)
          rw [hj0] at h0
          have : bettiM0 0 3 = 1 := rfl
          omega
        | succ r =>
          exfalso
          have hj : j = 2 * (r + 1) := by omega
          apply not_poly_bounded_even (m := r + 1) (by omega)
          refine ⟨0, 0, fun n hn => ?_⟩
          rw [← hj, hzero n hn]
          simp
    · intro hodd n _
      simp only [bettiM0]
      have hne : ¬ j % 2 = 0 := by omega
      simp [hne]
  · intro j
    constructor
    · intro hpoly
      by_cases h0 : j = 0
      · exact Or.inl h0
      · by_cases hodd : j % 2 = 1
        · exact Or.inr hodd
        · exfalso
          set m := j / 2
          have hm : 1 ≤ m := by omega
          have hj : j = 2 * m := by omega
          rw [hj] at hpoly
          exact not_poly_bounded_even hm hpoly
    · rintro (rfl | hodd)
      · refine ⟨1, 0, fun n hn => ?_⟩
        simp only [bettiM0, Nat.zero_mod, ↓reduceIte, Nat.zero_div, pow_zero, mul_one]
        rw [keelPoly_zero hn]
      · refine ⟨0, 0, fun n _ => ?_⟩
        have hne : ¬ j % 2 = 0 := by omega
        simp [bettiM0, hne]
  · intro m n hm hn
    have h1 := keelPoly_lower_from_b2 m n hm hn
    have heven : (2 * m) % 2 = 0 := by omega
    have hdiv : (2 * m) / 2 = m := by omega
    simp only [bettiM0, Nat.mod_self, ↓reduceIte, Nat.div_self (by omega : 0 < 2), heven, hdiv]
    exact h1

/-! ## Part 3: Top-degree vanishing and Poincaré duality for `M_{0,n}` -/

private lemma conv_palindromic (a b : ℕ) (p q : ℕ → ℕ)
    (hp0 : ∀ r, a < r → p r = 0)
    (hq0 : ∀ r, b < r → q r = 0)
    (hps : ∀ r, r ≤ a → p r = p (a - r))
    (hqs : ∀ r, r ≤ b → q r = q (b - r))
    (s : ℕ) (hs : s ≤ a + b) :
    natSum (s + 1) (fun r => p r * q (s - r)) =
      natSum (a + b - s + 1) (fun r => p r * q (a + b - s - r)) := by
  have hext : ∀ t, natSum (t + 1) (fun r => p r * q (t - r)) =
      natSum (a + 1) (fun r => if r ≤ t then p r * q (t - r) else 0) := by
    intro t
    by_cases hta : t ≤ a
    · have hsplit :
          natSum (a + 1) (fun r => if r ≤ t then p r * q (t - r) else 0) =
          natSum (t + 1) (fun r => if r ≤ t then p r * q (t - r) else 0) := by
        have hd : a + 1 = (t + 1) + (a - t) := by omega
        rw [hd]
        generalize h : a - t = k
        clear h hd hta
        induction k with
        | zero => rfl
        | succ d ihd =>
          rw [← Nat.add_assoc, natSum]
          have hgt : ¬ t + 1 + d ≤ t := by omega
          simp only [hgt, ↓reduceIte, add_zero]
          exact ihd
      rw [hsplit]
      apply natSum_congr
      intro r hr
      have : r ≤ t := by omega
      simp [this]
    · have hsplit :
          natSum (t + 1) (fun r => p r * q (t - r)) =
          natSum (a + 1) (fun r => p r * q (t - r)) := by
        have hd : t + 1 = (a + 1) + (t - a) := by omega
        rw [hd]
        generalize h : t - a = k
        clear h hd hta
        induction k with
        | zero => rfl
        | succ d ihd =>
          rw [← Nat.add_assoc, natSum, hp0 (a + 1 + d) (by omega), zero_mul, add_zero]
          exact ihd
      rw [hsplit]
      apply natSum_congr
      intro r hr
      have : r ≤ t := by omega
      simp [this]
  rw [hext s, hext (a + b - s), ← natSum_reverse (a + 1)]
  apply natSum_congr
  intro r hr
  have hr_le : r ≤ a := by omega
  have hrev : a + 1 - 1 - r = a - r := by omega
  rw [hrev]
  by_cases h1 : a - r ≤ s
  · by_cases h2 : s - (a - r) ≤ b
    · have h3 : r ≤ a + b - s := by omega
      simp only [h1, h3, ↓reduceIte]
      rw [← hps r hr_le]
      have hqeq : q (s - (a - r)) = q (a + b - s - r) := by
        have hsub : b - (s - (a - r)) = a + b - s - r := by omega
        rw [← hsub]
        exact hqs (s - (a - r)) h2
      rw [hqeq]
    · have h3 : ¬ r ≤ a + b - s := by omega
      simp only [h1, h3, ↓reduceIte]
      rw [hq0 (s - (a - r)) (by omega), mul_zero]
  · by_cases h3 : r ≤ a + b - s
    · simp only [h1, h3, ↓reduceIte]
      rw [hq0 (a + b - s - r) (by omega), mul_zero]
    · simp only [h1, h3, ↓reduceIte]

private lemma part3_poincare_duality_aux :
    ∀ n, 3 ≤ n →
      (∀ m, n - 3 < m → keelPoly n m = 0) ∧
      (∀ m, m ≤ n - 3 → keelPoly n m = keelPoly n (n - 3 - m)) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    match n with
    | 0 => omega
    | 1 => omega
    | 2 => omega
    | 3 =>
      constructor
      · intro m hm
        have hne : m ≠ 0 := by omega
        simp [keelPoly_le_three (Nat.le_refl 3), hne]
      · intro m hm
        have hm0 : m = 0 := by omega
        subst hm0; rfl
    | k + 4 =>
      have hk3 : 3 ≤ k + 3 := by omega
      have ⟨hvan_k, hpal_k⟩ := ih (k + 3) (by omega) hk3
      have hconv_van : ∀ s, k ≤ s → keelConv (k + 3) s = 0 := by
        intro s hs
        unfold keelConv keelConvWith
        apply natSum_zero
        intro idx hidx
        dsimp only
        have hsum0 :
            natSum (s + 1) (fun r => keelPoly (idx + 2 + 1) r * keelPoly (k + 3 - (idx + 2) + 1) (s - r)) = 0 := by
          apply natSum_zero
          intro r hr
          have ⟨hv1, _⟩ := ih (idx + 2 + 1) (by omega) (by omega)
          have ⟨hv2, _⟩ := ih (k + 3 - (idx + 2) + 1) (by omega) (by omega)
          by_cases h1 : idx + 2 + 1 - 3 < r
          · rw [hv1 r h1, zero_mul]
          · rw [hv2 (s - r) (by omega), mul_zero]
        rw [hsum0, mul_zero]
      have hconv_pal : ∀ s, s ≤ k - 1 → keelConv (k + 3) s = keelConv (k + 3) (k - 1 - s) := by
        intro s hs
        unfold keelConv keelConvWith
        apply natSum_congr
        intro idx hidx
        dsimp only
        congr 1
        have ⟨hv1, hp1⟩ := ih (idx + 2 + 1) (by omega) (by omega)
        have ⟨hv2, hp2⟩ := ih (k + 3 - (idx + 2) + 1) (by omega) (by omega)
        have hab : (idx + 2 + 1 - 3) + (k + 3 - (idx + 2) + 1 - 3) = k - 1 := by omega
        have hcp := conv_palindromic (idx + 2 + 1 - 3) (k + 3 - (idx + 2) + 1 - 3)
          (keelPoly (idx + 2 + 1)) (keelPoly (k + 3 - (idx + 2) + 1))
          hv1 hv2 hp1 hp2 s (by omega)
        rw [hab] at hcp
        exact hcp
      constructor
      · intro m hm
        cases m with
        | zero => omega
        | succ m' =>
          rw [keelPoly_succ_succ hk3 m']
          rw [hvan_k (m' + 1) (by omega), hvan_k m' (by omega), hconv_van m' (by omega)]
      · intro m hm
        have hsub_top : k + 4 - 3 = k + 1 := by omega
        rw [hsub_top] at hm ⊢
        cases m with
        | zero =>
          simp only [Nat.sub_zero]
          rw [keelPoly_zero (by omega), keelPoly_succ_succ hk3 k]
          rw [hvan_k (k + 1) (by omega), hconv_van k (Nat.le_refl k)]
          have hlast : keelPoly (k + 3) k = 1 := by
            have := hpal_k 0 (by omega)
            rw [keelPoly_zero hk3] at this
            simpa using this.symm
          rw [hlast]
        | succ m' =>
          by_cases htop : m' = k
          · rw [htop]
            simp only [Nat.sub_self]
            rw [keelPoly_zero (by omega), keelPoly_succ_succ hk3 k]
            rw [hvan_k (k + 1) (by omega), hconv_van k (Nat.le_refl k)]
            have hlast : keelPoly (k + 3) k = 1 := by
              have := hpal_k 0 (by omega)
              rw [keelPoly_zero hk3] at this
              simpa using this.symm
            rw [hlast]
          · have hlt : m' < k := by omega
            have hcomp : k + 1 - (m' + 1) = (k - 1 - m') + 1 := by omega
            rw [hcomp, keelPoly_succ_succ hk3 m', keelPoly_succ_succ hk3 (k - 1 - m')]
            have hp1 : keelPoly (k + 3) (m' + 1) = keelPoly (k + 3) (k - 1 - m') := by
              have := hpal_k (m' + 1) (by omega)
              have heq : k + 3 - 3 - (m' + 1) = k - 1 - m' := by omega
              rw [heq] at this
              exact this
            have hp2 : keelPoly (k + 3) m' = keelPoly (k + 3) (k - 1 - m' + 1) := by
              have := hpal_k m' (by omega)
              have heq : k + 3 - 3 - m' = k - 1 - m' + 1 := by omega
              rw [heq] at this
              exact this
            have hc := hconv_pal m' (by omega)
            rw [hp1, hp2, hc]
            ring

private lemma part3_poincare_duality :
    (∀ n m, 3 ≤ n → n - 3 < m → keelPoly n m = 0) ∧
    (∀ n m, 3 ≤ n → m ≤ n - 3 → keelPoly n m = keelPoly n (n - 3 - m)) :=
  ⟨fun n m hn hm => (part3_poincare_duality_aux n hn).1 m hm,
   fun n m hn hm => (part3_poincare_duality_aux n hn).2 m hm⟩

/-! ## Part 4: Tosteson-type exponential upper bound in genus 0 -/

private lemma keelPoly_exp_bound :
    ∀ m, ∃ C, ∀ n, 3 ≤ n → keelPoly n m ≤ C * (m + 1) ^ n := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    match m with
    | 0 =>
      refine ⟨1, fun n hn => ?_⟩
      rw [keelPoly_zero hn]
      simp
    | m' + 1 =>
      -- Build a uniform constant M bounding all r ≤ m'
      have hunif : ∃ M, ∀ r ≤ m', ∀ n, 3 ≤ n → keelPoly n r ≤ M * (r + 1) ^ n := by
        clear * - ih
        have hstep : ∀ k ≤ m', ∃ M, ∀ r ≤ k, ∀ n, 3 ≤ n → keelPoly n r ≤ M * (r + 1) ^ n := by
          intro k
          induction k with
          | zero =>
            intro _
            obtain ⟨C0, hC0⟩ := ih 0 (by omega)
            refine ⟨C0, fun r hr n hn => ?_⟩
            have hr0 : r = 0 := by omega
            subst hr0
            exact hC0 n hn
          | succ s ihs =>
            intro hs
            obtain ⟨M1, hM1⟩ := ihs (by omega)
            obtain ⟨C2, hC2⟩ := ih (s + 1) (by omega)
            refine ⟨max M1 C2, fun r hr n hn => ?_⟩
            by_cases hle : r ≤ s
            · exact Nat.le_trans (hM1 r hle n hn)
                (Nat.mul_le_mul_right _ (Nat.le_max_left M1 C2))
            · have hrEq : r = s + 1 := by omega
              subst hrEq
              exact Nat.le_trans (hC2 n hn)
                (Nat.mul_le_mul_right _ (Nat.le_max_right M1 C2))
        exact hstep m' (Nat.le_refl m')
      obtain ⟨M, hM⟩ := hunif
      set K := M + (m' + 1) * (M * M * (m' + 1) * (m' + 1))
      have hinc : ∀ n, 3 ≤ n →
          keelPoly (n + 1) (m' + 1) ≤ keelPoly n (m' + 1) + K * (m' + 2) ^ n := by
        intro n hn
        rw [keelPoly_succ_succ hn m']
        have hterm1 : keelPoly n m' ≤ M * (m' + 2) ^ n := by
          exact Nat.le_trans (hM m' (Nat.le_refl m') n hn)
            (Nat.mul_le_mul_left M (Nat.pow_le_pow_left (by omega) n))
        have hconv_le : keelConv n m' ≤
            (m' + 1) * (M * M * (m' + 1) * (m' + 1)) * (m' + 2) ^ n := by
          unfold keelConv keelConvWith
          have hswap :
              natSum (n - 3) (fun idx =>
                binom n (idx + 2) * natSum (m' + 1) (fun r =>
                  keelPoly (idx + 2 + 1) r * keelPoly (n - (idx + 2) + 1) (m' - r))) =
              natSum (m' + 1) (fun r =>
                natSum (n - 3) (fun idx =>
                  binom n (idx + 2) * (keelPoly (idx + 2 + 1) r * keelPoly (n - (idx + 2) + 1) (m' - r)))) := by
            have h1 :
                natSum (n - 3) (fun idx =>
                  binom n (idx + 2) * natSum (m' + 1) (fun r =>
                    keelPoly (idx + 2 + 1) r * keelPoly (n - (idx + 2) + 1) (m' - r))) =
                natSum (n - 3) (fun idx =>
                  natSum (m' + 1) (fun r =>
                    binom n (idx + 2) * (keelPoly (idx + 2 + 1) r * keelPoly (n - (idx + 2) + 1) (m' - r)))) :=
              natSum_congr (n - 3) _ _ (fun idx _ => (natSum_mul_left (m' + 1) _ _).symm)
            rw [h1, natSum_swap]
          rw [hswap]
          have hper_r : ∀ r < m' + 1,
              natSum (n - 3) (fun idx =>
                binom n (idx + 2) * (keelPoly (idx + 2 + 1) r * keelPoly (n - (idx + 2) + 1) (m' - r))) ≤
              M * M * (m' + 1) * (m' + 1) * (m' + 2) ^ n := by
            intro r hr
            set a := r + 1
            set b := (m' - r) + 1
            have hab : a + b = m' + 2 := by omega
            have h1 :
                natSum (n - 3) (fun idx =>
                  binom n (idx + 2) * (keelPoly (idx + 2 + 1) r * keelPoly (n - (idx + 2) + 1) (m' - r))) ≤
                natSum (n - 3) (fun idx =>
                  M * M * a * b * (binom n (idx + 2) * a ^ (idx + 2) * b ^ (n - (idx + 2)))) := by
              apply natSum_le
              intro idx hidx
              have hb1 := hM r (by omega) (idx + 2 + 1) (by omega)
              have hb2 := hM (m' - r) (by omega) (n - (idx + 2) + 1) (by omega)
              have hprod : keelPoly (idx + 2 + 1) r * keelPoly (n - (idx + 2) + 1) (m' - r) ≤
                  (M * a ^ (idx + 2 + 1)) * (M * b ^ (n - (idx + 2) + 1)) :=
                Nat.mul_le_mul hb1 hb2
              have hmul := Nat.mul_le_mul_left (binom n (idx + 2)) hprod
              have heq : binom n (idx + 2) * ((M * a ^ (idx + 2 + 1)) * (M * b ^ (n - (idx + 2) + 1))) =
                  M * M * a * b * (binom n (idx + 2) * a ^ (idx + 2) * b ^ (n - (idx + 2))) := by
                rw [pow_succ a (idx + 2), pow_succ b (n - (idx + 2))]
                ring
              rw [heq] at hmul
              exact hmul
            rw [natSum_mul_left] at h1
            have hsub_sum :
                natSum (n - 3) (fun idx => binom n (idx + 2) * a ^ (idx + 2) * b ^ (n - (idx + 2))) ≤
                natSum (n + 1) (fun j => binom n j * a ^ j * b ^ (n - j)) := by
              have hn1 : n + 1 = (n - 1) + 2 := by omega
              rw [hn1, natSum, natSum]
              have hn2 : n - 1 = (n - 3) + 2 := by omega
              rw [hn2, natSum_succ_zero, natSum_succ_zero]
              have hcon :
                  natSum (n - 3) (fun i => binom n (i + 1 + 1) * a ^ (i + 1 + 1) * b ^ (n - (i + 1 + 1))) =
                  natSum (n - 3) (fun idx => binom n (idx + 2) * a ^ (idx + 2) * b ^ (n - (idx + 2))) :=
                natSum_congr (n - 3) _ _ (fun i _ => by rfl)
              rw [hcon]
              omega
            rw [natSum_binom_pow, hab] at hsub_sum
            have h2 := Nat.le_trans h1 (Nat.mul_le_mul_left (M * M * a * b) hsub_sum)
            have hab_le : M * M * a * b ≤ M * M * (m' + 1) * (m' + 1) := by
              have ha : a ≤ m' + 1 := by omega
              have hb : b ≤ m' + 1 := by omega
              exact Nat.mul_le_mul (Nat.mul_le_mul_left (M * M) ha) hb
            exact Nat.le_trans h2 (Nat.mul_le_mul_right ((m' + 2) ^ n) hab_le)
          have hsum_le := natSum_le (m' + 1) _ (fun _ => M * M * (m' + 1) * (m' + 1) * (m' + 2) ^ n) hper_r
          have hconst : ∀ c k, natSum k (fun _ => c) = k * c := by
            intro c k
            induction k with
            | zero => simp [natSum]
            | succ t iht => simp only [natSum, iht]; ring
          rw [hconst] at hsum_le
          simpa [mul_assoc] using hsum_le
        have hdiv_le : keelConv n m' / 2 ≤ keelConv n m' := Nat.div_le_self _ 2
        have hKeq : K * (m' + 2) ^ n =
            M * (m' + 2) ^ n + (m' + 1) * (M * M * (m' + 1) * (m' + 1)) * (m' + 2) ^ n := by
          simp only [K]; ring
        omega
      refine ⟨K, fun n hn => ?_⟩
      induction n with
      | zero => omega
      | succ k ihk =>
        by_cases hk : k < 3
        · have hk3 : k + 1 = 3 := by omega
          rw [hk3, keelPoly_le_three (Nat.le_refl 3)]
          simp
        · have hk3 : 3 ≤ k := by omega
          have h1 := hinc k hk3
          have h2 := ihk hk3
          have h3 : K * (m' + 2) ^ k + K * (m' + 2) ^ k ≤ K * (m' + 2) ^ (k + 1) := by
            rw [pow_succ]
            have h2le : 2 ≤ m' + 2 := by omega
            have hmul := Nat.mul_le_mul_left (K * (m' + 2) ^ k) h2le
            have : K * (m' + 2) ^ k * 2 = K * (m' + 2) ^ k + K * (m' + 2) ^ k := by ring
            have : K * (m' + 2) ^ k * (m' + 2) = K * ((m' + 2) ^ k * (m' + 2)) := by ring
            omega
          change keelPoly (k + 1) (m' + 1) ≤ K * (m' + 2) ^ (k + 1)
          change keelPoly k (m' + 1) ≤ K * (m' + 2) ^ k at h2
          omega

private lemma part4_exp_upper_bound :
    (∀ m, ∃ C, ∀ n, 3 ≤ n → keelPoly n m ≤ C * (m + 1) ^ n) ∧
    (∀ j, IsExpBounded (bettiM0 j)) := by
  refine ⟨keelPoly_exp_bound, fun j => ?_⟩
  by_cases heven : j % 2 = 0
  · obtain ⟨C, hC⟩ := keelPoly_exp_bound (j / 2)
    refine ⟨C, j / 2 + 1, by omega, fun n hn => ?_⟩
    simp only [bettiM0, heven, ↓reduceIte]
    exact hC n hn
  · refine ⟨0, 1, Nat.le_refl 1, fun n _ => ?_⟩
    simp [bettiM0, heven]

/-! ## Part 5: Higher-genus Arbarello-Cornalba `b_2` and binomial polynomial growth -/

private lemma part5_higher_genus_and_binomial :
    (∀ g n, 3 ≤ g → 1 ≤ n → arbarelloCornalbaB2 g n = 2 + n + boundaryDivisorCount g n) ∧
    (∀ g, ¬ IsPolyBounded (arbarelloCornalbaB2 g)) ∧
    (∀ c k, 1 ≤ c → 1 ≤ k →
      ¬ IsZeroSeq (fun n => c * binom n k) ∧ IsPolyBounded (fun n => c * binom n k)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro g n hg hn
    match g with
    | 0 => omega
    | 1 => omega
    | 2 => omega
    | r + 3 =>
      simp only [arbarelloCornalbaB2, boundaryDivisorCount]
      have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
        have : n = (n - 1) + 1 := by omega
        conv_lhs => rw [this]
        rw [pow_succ]; ring
      have hn_le : n + 1 ≤ 2 ^ n := by
        clear * -
        induction n with
        | zero => simp
        | succ m ihm =>
          rw [pow_succ]
          omega
      by_cases hev : (r + 3) % 2 = 0
      · simp only [hev, ↓reduceIte]
        have hdiv : 2 * ((r + 3 - 1) / 2) = r + 1 := by omega
        have hmul : (r + 3 - 1) / 2 * 2 ^ n = (r + 1) * 2 ^ (n - 1) := by
          rw [hpow]
          calc
            (r + 3 - 1) / 2 * (2 * 2 ^ (n - 1)) = (2 * ((r + 3 - 1) / 2)) * 2 ^ (n - 1) := by ring
            _ = (r + 1) * 2 ^ (n - 1) := by rw [hdiv]
        rw [hmul]
        have hsum : 2 * 2 ^ (n - 1) + (r + 1) * 2 ^ (n - 1) + 2 ^ (n - 1) =
            (r + 3 + 1) * 2 ^ (n - 1) := by ring
        omega
      · simp only [hev, ↓reduceIte, add_zero]
        have hdiv : 2 * ((r + 3 - 1) / 2) = r + 2 := by omega
        have hmul : (r + 3 - 1) / 2 * 2 ^ n = (r + 2) * 2 ^ (n - 1) := by
          rw [hpow]
          calc
            (r + 3 - 1) / 2 * (2 * 2 ^ (n - 1)) = (2 * ((r + 3 - 1) / 2)) * 2 ^ (n - 1) := by ring
            _ = (r + 2) * 2 ^ (n - 1) := by rw [hdiv]
        rw [hmul]
        have hsum : 2 * 2 ^ (n - 1) + (r + 2) * 2 ^ (n - 1) =
            (r + 3 + 1) * 2 ^ (n - 1) := by ring
        omega
  · intro g hpoly
    apply not_poly_bounded_even (m := 1) (Nat.le_refl 1)
    rcases hpoly with ⟨C, d, hbound⟩
    refine ⟨C, d, fun n hn => ?_⟩
    have hle : bettiM0 2 n ≤ arbarelloCornalbaB2 g n := by
      have hb2 : bettiM0 2 n = 2 ^ (n - 1) - binom n 2 - 1 := by
        simp only [bettiM0, Nat.mod_self, ↓reduceIte, Nat.div_self (by omega : 0 < 2)]
        have h := keelPoly_one_closed hn
        omega
      rw [hb2]
      match g with
      | 0 => exact Nat.le_refl _
      | 1 =>
        simp only [arbarelloCornalbaB2]
        have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
          have : n = (n - 1) + 1 := by omega
          conv_lhs => rw [this]
          rw [pow_succ]; ring
        have hle_n : n ≤ 2 ^ (n - 1) := by
          have h1 : ∀ t, t + 3 ≤ 2 ^ (t + 2) := by
            intro t
            induction t with
            | zero => decide
            | succ u ihu =>
              have : u + 1 + 2 = (u + 2) + 1 := by omega
              rw [this, pow_succ]; omega
          have := h1 (n - 3)
          have heq1 : n - 3 + 3 = n := by omega
          have heq2 : n - 3 + 2 = n - 1 := by omega
          rw [heq1, heq2] at this
          exact this
        omega
      | 2 =>
        simp only [arbarelloCornalbaB2]
        omega
      | r + 3 =>
        simp only [arbarelloCornalbaB2]
        have : 2 ^ (n - 1) ≤ (r + 3 + 1) * 2 ^ (n - 1) := Nat.le_mul_of_pos_left _ (by omega)
        omega
    exact Nat.le_trans hle (hbound n hn)
  · intro c k hc hk
    constructor
    · intro hzero
      have h0 := hzero (max 3 k) (Nat.le_max_left 3 k)
      dsimp only at h0
      have hb := binom_pos (n := max 3 k) (k := k) (Nat.le_max_right 3 k)
      have hpos : 1 ≤ c * binom (max 3 k) k := Nat.mul_le_mul hc hb
      omega
    · refine ⟨c, k, fun n _ => ?_⟩
      exact Nat.mul_le_mul_left c (binom_le_pow n k)

end OMA.P_mo_462980

theorem OMA.solution : type_of% @OMA.S_mo_462980.main :=
  ⟨OMA.P_mo_462980.part1_keel_exact,
   OMA.P_mo_462980.part2_Z0_P0_and_lower_bound,
   OMA.P_mo_462980.part3_poincare_duality,
   OMA.P_mo_462980.part4_exp_upper_bound,
   OMA.P_mo_462980.part5_higher_genus_and_binomial⟩
