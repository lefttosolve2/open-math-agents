import OMAStatements.S_oeis_a339753
import Mathlib

open OMA.S_oeis_a339753

namespace OMA.P_oeis_a339753

private def tVal : ℕ := 1001001001001998

private structure LetterInfo where
  small : ℕ → ℕ
  tens : ℕ → ℕ
  hCnt : ℕ
  s1 : ℕ
  s2 : ℕ
  s3 : ℕ
  s4 : ℕ
  s5 : ℕ
  pSmall : ℕ → ℕ
  pTens : ℕ → ℕ
  sum100 : ℕ
  sum1000 : ℕ

private def LetterInfo.scale (I : LetterInfo) : ℕ → ℕ
  | 1 => I.s1
  | 2 => I.s2
  | 3 => I.s3
  | 4 => I.s4
  | 5 => I.s5
  | _ => 0

private def basePow : ℕ → ℕ
  | 0 => 1
  | 1 => 1000
  | 2 => 1000000
  | 3 => 1000000000
  | 4 => 1000000000000
  | _ => 1000000000000000

private lemma basePow_eq (j : ℕ) (hj : j < 6) : basePow j = 1000 ^ j := by
  interval_cases j <;> rfl

private def w0 (I : LetterInfo) (d : ℕ) : ℕ :=
  if d = 0 then 0 else
  let h := d / 100
  let r := d % 100
  (if h = 0 then 0 else I.small h + I.hCnt) +
  (if r < 20 then I.small r else I.tens (r / 10) + I.small (r % 10))

private def pref100 (I : LetterInfo) (r : ℕ) : ℕ :=
  if r ≤ 20 then I.pSmall r
  else
    let q := r / 10
    let rem := r % 10
    I.pSmall 20 + 10 * I.pTens q + (q - 2) * I.pSmall 10 + rem * I.tens q + I.pSmall rem

private def pref1000 (I : LetterInfo) (d : ℕ) : ℕ :=
  let h := d / 100
  let r := d % 100
  let hBlock := if h = 0 then 0 else 100 * (I.pSmall h + (h - 1) * I.hCnt)
  hBlock + h * I.sum100 + r * (if h = 0 then 0 else I.small h + I.hCnt) + pref100 I r

private def groupCum (I : LetterInfo) (j n : ℕ) : ℕ :=
  let B := basePow j
  let q := (n + 1) / (1000 * B)
  let rem := (n + 1) % (1000 * B)
  let df := rem / B
  let dr := rem % B
  let s := I.scale j
  let sumW := I.sum1000 + 999 * s
  let prefDf := pref1000 I df + (if df = 0 then 0 else (df - 1) * s)
  let wDf := if df = 0 then 0 else w0 I df + s
  q * B * sumW + B * prefDf + dr * wDf

private def fastCum (I : LetterInfo) (n : ℕ) : ℕ :=
  groupCum I 0 n + groupCum I 1 n + groupCum I 2 n +
  groupCum I 3 n + groupCum I 4 n + groupCum I 5 n

private def infoMatches (c : Char) (I : LetterInfo) : Bool :=
  (pref1000 I 0 == 0) &&
  (I.sum1000 == pref1000 I 1000) &&
  (I.s1 == (scales.getD 1 []).count c) &&
  (I.s2 == (scales.getD 2 []).count c) &&
  (I.s3 == (scales.getD 3 []).count c) &&
  (I.s4 == (scales.getD 4 []).count c) &&
  (I.s5 == (scales.getD 5 []).count c) &&
  (List.range 1000).all fun d =>
    (w0 I d == (groupWord 0 d).count c) &&
    (pref1000 I (d + 1) == pref1000 I d + w0 I d)

-- ============================================================================
-- Section 1: Soundness of fastCum = cumulative
-- ============================================================================

private lemma groupWord_count (c : Char) (j d : ℕ) :
    (groupWord j d).count c =
      if d = 0 then 0 else (groupWord 0 d).count c + (scales.getD j []).count c := by
  unfold groupWord
  by_cases hd : d = 0
  · simp [hd]
  · simp only [hd, ↓reduceIte]
    have h0 : scales.getD 0 [] = [] := rfl
    rw [h0, List.append_nil, List.count_append]

private lemma spell_count (c : Char) (j n : ℕ) :
    (spell j n).count c = ∑ i ∈ Finset.range j, (groupWord i (n / 1000 ^ i % 1000)).count c := by
  induction j generalizing n with
  | zero => simp [spell]
  | succ j ih =>
    rw [spell, List.count_append, ih, Finset.sum_range_succ, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have hij : i < j := Finset.mem_range.mp hi
    congr 2
    have hpow : 1000 ^ j = 1000 ^ i * (1000 * 1000 ^ (j - i - 1)) := by
      have : j = i + (1 + (j - i - 1)) := by omega
      conv_lhs => rw [this, pow_add, pow_add, pow_one]
    have h1 : n % 1000 ^ j / 1000 ^ i % 1000 = n / 1000 ^ i % 1000 := by
      have hpos : 0 < 1000 ^ i := by positivity
      have hdiv := Nat.div_add_mod n (1000 ^ j)
      have hmod_eq : n = 1000 ^ i * (1000 * (1000 ^ (j - i - 1) * (n / 1000 ^ j))) + n % 1000 ^ j := by
        calc n = 1000 ^ j * (n / 1000 ^ j) + n % 1000 ^ j := hdiv.symm
          _ = 1000 ^ i * (1000 * (1000 ^ (j - i - 1) * (n / 1000 ^ j))) + n % 1000 ^ j := by
              rw [hpow]; ring
      conv_rhs => rw [hmod_eq, Nat.mul_add_div hpos, Nat.mul_add_mod]
    rw [h1]

-- General periodic digit sum formula:
-- ∑ k ∈ range N, f (k / B % 1000) = q * B * (∑ d ∈ range 1000, f d) + B * (∑ d ∈ range df, f d) + dr * f df
private lemma sum_block_const (f : ℕ → ℕ) (B : ℕ) (hB : 0 < B) (a : ℕ) :
    ∑ k ∈ Finset.Ico (a * B) ((a + 1) * B), f (k / B % 1000) = B * f (a % 1000) := by
  have hcongr : ∀ k ∈ Finset.Ico (a * B) ((a + 1) * B), f (k / B % 1000) = f (a % 1000) := by
    intro k hk
    simp only [Finset.mem_Ico] at hk
    have hk_eq : k / B = a := by
      apply Nat.div_eq_of_lt_le
      · exact hk.1
      · exact hk.2
    rw [hk_eq]
  rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Nat.card_Ico, smul_eq_mul]
  congr 1
  have : (a + 1) * B - a * B = B := by rw [add_mul, one_mul]; omega
  exact this

private lemma sum_range_digit (f : ℕ → ℕ) (B : ℕ) (hB : 0 < B) (N : ℕ) :
    ∑ k ∈ Finset.range N, f (k / B % 1000) =
      (N / (1000 * B)) * B * (∑ d ∈ Finset.range 1000, f d) +
      B * (∑ d ∈ Finset.range ((N % (1000 * B)) / B), f d) +
      ((N % (1000 * B)) % B) * f ((N % (1000 * B)) / B) := by
  -- First split N into M = N / B full blocks of size B plus remainder r = N % B
  have hNB : ∑ k ∈ Finset.range N, f (k / B % 1000) =
      B * (∑ a ∈ Finset.range (N / B), f (a % 1000)) + (N % B) * f ((N / B) % 1000) := by
    have hsplit : ∑ k ∈ Finset.range N, f (k / B % 1000) =
        (∑ k ∈ Finset.range ((N / B) * B), f (k / B % 1000)) +
        (∑ k ∈ Finset.Ico ((N / B) * B) N, f (k / B % 1000)) := by
      have hle : (N / B) * B ≤ N := by rw [mul_comm]; exact Nat.mul_div_le N B
      rw [← Finset.sum_range_add_sum_Ico _ hle]
    rw [hsplit]
    have h1 : ∀ M : ℕ, ∑ k ∈ Finset.range (M * B), f (k / B % 1000) =
        B * ∑ a ∈ Finset.range M, f (a % 1000) := by
      intro M
      induction M with
      | zero => simp
      | succ M ih =>
        rw [← Finset.sum_range_add_sum_Ico _ (Nat.mul_le_mul_right B (Nat.le_succ M)),
          ih, sum_block_const f B hB M, Finset.sum_range_succ, mul_add]
    have h2 : ∑ k ∈ Finset.Ico ((N / B) * B) N, f (k / B % 1000) =
        (N % B) * f ((N / B) % 1000) := by
      have hcongr : ∀ k ∈ Finset.Ico ((N / B) * B) N, f (k / B % 1000) = f ((N / B) % 1000) := by
        intro k hk
        simp only [Finset.mem_Ico] at hk
        have hk_eq : k / B = N / B := by
          apply Nat.div_eq_of_lt_le
          · exact hk.1
          · have hlt : N < (N / B + 1) * B := by
              have := Nat.div_add_mod N B
              have := Nat.mod_lt N hB
              nlinarith
            exact lt_of_lt_of_le hk.2 (le_of_lt hlt)
        rw [hk_eq]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Nat.card_Ico, smul_eq_mul]
      congr 1
      have h := Nat.div_add_mod N B
      rw [mul_comm] at h
      omega
    rw [h1 (N / B), h2]
  rw [hNB]
  -- Now split M = N / B into q = M / 1000 full blocks of 1000 plus df = M % 1000
  have hM : ∀ M : ℕ, ∑ a ∈ Finset.range M, f (a % 1000) =
      (M / 1000) * (∑ d ∈ Finset.range 1000, f d) + ∑ d ∈ Finset.range (M % 1000), f d := by
    intro M
    have hsplit : ∑ a ∈ Finset.range M, f (a % 1000) =
        (∑ a ∈ Finset.range ((M / 1000) * 1000), f (a % 1000)) +
        (∑ a ∈ Finset.Ico ((M / 1000) * 1000) M, f (a % 1000)) := by
      have hle : (M / 1000) * 1000 ≤ M := by rw [mul_comm]; exact Nat.mul_div_le M 1000
      rw [← Finset.sum_range_add_sum_Ico _ hle]
    rw [hsplit]
    have h1 : ∀ q : ℕ, ∑ a ∈ Finset.range (q * 1000), f (a % 1000) =
        q * ∑ d ∈ Finset.range 1000, f d := by
      intro q
      induction q with
      | zero => simp
      | succ q ih =>
        rw [← Finset.sum_range_add_sum_Ico _ (Nat.mul_le_mul_right 1000 (Nat.le_succ q)), ih]
        have hstep : ∑ a ∈ Finset.Ico (q * 1000) ((q + 1) * 1000), f (a % 1000) =
            ∑ d ∈ Finset.range 1000, f d := by
          refine Finset.sum_bij (fun a _ => a - q * 1000) ?_ ?_ ?_ ?_
          · intro a ha; simp only [Finset.mem_Ico] at ha; simp only [Finset.mem_range]; omega
          · intro a₁ ha₁ a₂ ha₂ h; simp only [Finset.mem_Ico] at ha₁ ha₂; omega
          · intro d hd; simp only [Finset.mem_range] at hd
            exact ⟨q * 1000 + d, by simp only [Finset.mem_Ico]; omega, by omega⟩
          · intro a ha
            simp only [Finset.mem_Ico] at ha
            have ha_eq : a = q * 1000 + (a - q * 1000) := by omega
            conv_lhs => rw [ha_eq]
            rw [Nat.mul_add_mod', Nat.mod_eq_of_lt (by omega)]
        rw [hstep, add_mul, one_mul]
    have h2 : ∑ a ∈ Finset.Ico ((M / 1000) * 1000) M, f (a % 1000) =
        ∑ d ∈ Finset.range (M % 1000), f d := by
      have hdiv := Nat.div_add_mod M 1000
      refine Finset.sum_bij (fun a _ => a - (M / 1000) * 1000) ?_ ?_ ?_ ?_
      · intro a ha; simp only [Finset.mem_Ico] at ha; simp only [Finset.mem_range]; omega
      · intro a₁ ha₁ a₂ ha₂ h; simp only [Finset.mem_Ico] at ha₁ ha₂; omega
      · intro d hd; simp only [Finset.mem_range] at hd
        exact ⟨(M / 1000) * 1000 + d, by simp only [Finset.mem_Ico]; omega, by omega⟩
      · intro a ha
        simp only [Finset.mem_Ico] at ha
        have ha_eq : a = (M / 1000) * 1000 + (a - (M / 1000) * 1000) := by omega
        conv_lhs => rw [ha_eq]
        rw [Nat.mul_add_mod', Nat.mod_eq_of_lt (by omega)]
    rw [h1 (M / 1000), h2]
  rw [hM (N / B)]
  -- Relate (N / B) / 1000, (N / B) % 1000, N % B to N / (1000 * B), (N % (1000 * B)) / B, (N % (1000 * B)) % B
  have hq : (N / B) / 1000 = N / (1000 * B) := by rw [Nat.div_div_eq_div_mul, mul_comm]
  have hdf : (N / B) % 1000 = (N % (1000 * B)) / B := by
    have h1 := Nat.div_add_mod N (1000 * B)
    have h2 : N = B * (1000 * (N / (1000 * B))) + N % (1000 * B) := by linarith
    have h3 : N / B = 1000 * (N / (1000 * B)) + (N % (1000 * B)) / B := by
      conv_lhs => rw [h2, Nat.mul_add_div hB]
    rw [h3, Nat.mul_add_mod, Nat.mod_eq_of_lt]
    exact Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact Nat.mod_lt N (by positivity))
  have hdr : N % B = (N % (1000 * B)) % B := by
    rw [Nat.mod_mod_of_dvd N (dvd_mul_left B 1000)]
  rw [hq, hdf, hdr]
  ring

private lemma fastCum_eq_cumulative (c : Char) (I : LetterInfo) (hI : infoMatches c I = true) (n : ℕ) :
    fastCum I n = cumulative c n := by
  simp only [infoMatches, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hI
  obtain ⟨⟨⟨⟨⟨⟨⟨hp0, hsum1000⟩, hs1⟩, hs2⟩, hs3⟩, hs4⟩, hs5⟩, hall⟩ := hI
  have hw0 : ∀ d < 1000, w0 I d = (groupWord 0 d).count c := fun d hd => (hall d hd).1
  have hpref : ∀ d ≤ 1000, pref1000 I d = ∑ k ∈ Finset.range d, (groupWord 0 k).count c := by
    intro d hd
    induction d with
    | zero => simpa using hp0
    | succ d ih =>
      rw [(hall d (by omega)).2, ih (by omega), hw0 d (by omega), Finset.sum_range_succ]
  have hscale : ∀ j < 6, I.scale j = (scales.getD j []).count c := by
    intro j hj
    interval_cases j
    · rfl
    · exact hs1
    · exact hs2
    · exact hs3
    · exact hs4
    · exact hs5
  have hsum_j : ∀ j < 6, ∀ m ≤ 1000,
      ∑ d ∈ Finset.range m, (groupWord j d).count c =
        pref1000 I m + (if m = 0 then 0 else (m - 1) * I.scale j) := by
    intro j hj m hm
    rw [hpref m hm]
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ih (by omega), groupWord_count c j m, ← hscale j hj]
      cases m with
      | zero => simp [groupWord]
      | succ m' =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
        ring
  have hgroup : ∀ j < 6, groupCum I j n =
      ∑ k ∈ Finset.range (n + 1), (groupWord j (k / 1000 ^ j % 1000)).count c := by
    intro j hj
    have hB : 0 < 1000 ^ j := by positivity
    rw [sum_range_digit (fun d => (groupWord j d).count c) (1000 ^ j) hB (n + 1)]
    unfold groupCum
    rw [basePow_eq j hj]
    set B := 1000 ^ j
    set rem := (n + 1) % (1000 * B)
    set df := rem / B
    have hdf_lt : df < 1000 := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact Nat.mod_lt (n + 1) (by positivity))
    rw [hsum_j j hj 1000 le_rfl, hsum_j j hj df (le_of_lt hdf_lt), groupWord_count c j df,
      ← hscale j hj, hsum1000]
    simp only [OfNat.ofNat_ne_zero, ↓reduceIte, Nat.reduceSub]
    have hrem_eq : (n + 1) % (1000 * B) = rem := rfl
    have hdf_eq : rem / B = df := rfl
    simp only [hrem_eq, hdf_eq]
    by_cases hdf0 : df = 0
    · simp [hdf0]
    · simp only [hdf0, ↓reduceIte, hw0 df hdf_lt]
  unfold cumulative name fastCum
  simp_rw [spell_count c 6]
  rw [Finset.sum_comm]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  rw [← hgroup 0 (by omega), ← hgroup 1 (by omega), ← hgroup 2 (by omega),
    ← hgroup 3 (by omega), ← hgroup 4 (by omega), ← hgroup 5 (by omega)]

-- ============================================================================
-- Section 2: Monotonicity, gapFree, and checkHits soundness
-- ============================================================================

private lemma cumulative_mono (c : Char) : Monotone (cumulative c) := by
  intro a b hab
  unfold cumulative
  exact Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ hab))

private def gapFree (I : LetterInfo) : ℕ → ℕ → ℕ → Bool
  | 0, lo, hi => hi < lo
  | fuel + 1, lo, hi =>
    if hi < lo then true
    else
      let clo := fastCum I (lo - 1)
      if hi ≤ clo then true
      else if lo ≤ clo then gapFree I fuel (clo + 1) hi
      else
        let chi := fastCum I hi
        if chi < lo then true
        else if chi < hi then gapFree I fuel lo chi
        else false

private def checkHits (I : LetterInfo) (lo hi fuel : ℕ) : List ℕ → Bool
  | [] => gapFree I fuel lo hi
  | h :: hs =>
    (lo ≤ h) && (h ≤ hi) &&
    (fastCum I (h - 1) < h) && (h ≤ fastCum I h) &&
    gapFree I fuel lo (h - 1) &&
    checkHits I (h + 1) hi fuel hs

private lemma gapFree_sound (c : Char) (I : LetterInfo) (hI : infoMatches c I = true)
    (fuel lo hi : ℕ) (h : gapFree I fuel lo hi = true) :
    ∀ n, lo ≤ n → n ≤ hi → ¬ letterHit n c := by
  induction fuel generalizing lo hi with
  | zero =>
    simp only [gapFree, decide_eq_true_eq] at h
    intro n h1 h2; omega
  | succ fuel ih =>
    dsimp only [gapFree] at h
    split_ifs at h with h1 h2 h3 h4 h5
    · intro n hn1 hn2; omega
    · intro n hn1 hn2 hhit
      have hmono := cumulative_mono c (show lo - 1 ≤ n - 1 by omega)
      rw [fastCum_eq_cumulative c I hI] at h2
      have := hhit.1
      omega
    · intro n hn1 hn2 hhit
      by_cases hle : n ≤ fastCum I (lo - 1)
      · have hmono := cumulative_mono c (show lo - 1 ≤ n - 1 by omega)
        rw [fastCum_eq_cumulative c I hI] at hle
        have := hhit.1
        omega
      · exact ih (fastCum I (lo - 1) + 1) hi h n (by omega) hn2 hhit
    · intro n hn1 hn2 hhit
      have hmono := cumulative_mono c hn2
      rw [fastCum_eq_cumulative c I hI] at h4
      have := hhit.2
      omega
    · intro n hn1 hn2 hhit
      by_cases hle : n ≤ fastCum I hi
      · exact ih lo (fastCum I hi) h n hn1 hle hhit
      · have hmono := cumulative_mono c hn2
        rw [fastCum_eq_cumulative c I hI] at hle
        have := hhit.2
        omega

private lemma checkHits_sound (c : Char) (I : LetterInfo) (hI : infoMatches c I = true)
    (lo hi fuel : ℕ) (L : List ℕ) (h : checkHits I lo hi fuel L = true) :
    (∀ n ∈ L, lo ≤ n ∧ n ≤ hi) ∧
    (∀ n, lo ≤ n → n ≤ hi → (letterHit n c ↔ n ∈ L)) := by
  induction L generalizing lo with
  | nil =>
    simp only [checkHits] at h
    refine ⟨by simp, fun n hn1 hn2 => ?_⟩
    simp [gapFree_sound c I hI fuel lo hi h n hn1 hn2]
  | cons a L ih =>
    simp only [checkHits, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨hloa, hahi⟩, hhit1⟩, hhit2⟩, hgap⟩, hrest⟩ := h
    obtain ⟨hmem_rest, hiff_rest⟩ := ih (a + 1) hrest
    refine ⟨?_, ?_⟩
    · intro n hn
      rcases List.mem_cons.mp hn with rfl | hnL
      · exact ⟨hloa, hahi⟩
      · have := hmem_rest n hnL; omega
    · intro n hn1 hn2
      rw [List.mem_cons]
      by_cases hna : n = a
      · subst hna
        rw [fastCum_eq_cumulative c I hI] at hhit1 hhit2
        exact ⟨fun _ => Or.inl rfl, fun _ => ⟨hhit1, hhit2⟩⟩
      · by_cases hlt : n < a
        · have hno := gapFree_sound c I hI fuel lo (a - 1) hgap n hn1 (by omega)
          have hnotin : n ∉ L := fun hL => by have := hmem_rest n hL; omega
          simp [hno, hna, hnotin]
        · have hgt : a + 1 ≤ n := by omega
          rw [hiff_rest n hgt hn2]
          simp [hna]

-- ============================================================================
-- Section 3: Easy letters (c, j, k, p, z, b, m, q, a)
-- ============================================================================

private lemma no_hit_zero_letter (c : Char)
    (h0 : ∀ d < 1000, (groupWord 0 d).count c = 0)
    (hs : ∀ j < 6, (scales.getD j []).count c = 0)
    (n : ℕ) (hn : 1 ≤ n) : ¬ letterHit n c := by
  intro hhit
  have hcum : cumulative c n = 0 := by
    unfold cumulative name
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [spell_count c 6 k]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hj6 : j < 6 := Finset.mem_range.mp hj
    rw [groupWord_count c j]
    split_ifs with hd
    · rfl
    · rw [h0 _ (Nat.mod_lt _ (by norm_num)), hs j hj6]; rfl
  have := hhit.2
  omega

private lemma no_hit_scale_only (c : Char) (j₀ : ℕ) (hj₀ : 1 ≤ j₀ ∧ j₀ < 6)
    (h0 : ∀ d < 1000, (groupWord 0 d).count c = 0)
    (hs : ∀ j < 6, (scales.getD j []).count c = if j = j₀ then 1 else 0)
    (n : ℕ) (hn : 1 ≤ n) : ¬ letterHit n c := by
  intro hhit
  -- Every k < 1000^j₀ contributes 0, and every k contributes ≤ 1!
  have hterm : ∀ k : ℕ, (name k).count c ≤ if k < 1000 ^ j₀ then 0 else 1 := by
    intro k
    unfold name
    rw [spell_count c 6 k]
    have hcongr : ∀ j ∈ Finset.range 6,
        (groupWord j (k / 1000 ^ j % 1000)).count c =
          if j = j₀ ∧ k / 1000 ^ j % 1000 ≠ 0 then 1 else 0 := by
      intro j hj
      have hj6 : j < 6 := Finset.mem_range.mp hj
      rw [groupWord_count c j, h0 _ (Nat.mod_lt _ (by norm_num)), hs j hj6]
      split_ifs <;> omega
    rw [Finset.sum_congr rfl hcongr]
    have hmem : j₀ ∈ Finset.range 6 := Finset.mem_range.mpr hj₀.2
    rw [Finset.sum_eq_single j₀ (fun j _ hj => by simp [hj]) (fun h => absurd hmem h)]
    split_ifs with h1 h2
    · exfalso
      have hdiv : k / 1000 ^ j₀ = 0 := Nat.div_eq_of_lt h2
      simp [hdiv] at h1
    · omega
    · omega
    · omega
  have hle : cumulative c n < n := by
    unfold cumulative
    have hsum_le : ∑ k ∈ Finset.range (n + 1), (name k).count c ≤
        ∑ k ∈ Finset.range (n + 1), (if k < 1000 ^ j₀ then 0 else 1) :=
      Finset.sum_le_sum fun k _ => hterm k
    by_cases hlt : n < 1000 ^ j₀
    · have hzero : ∑ k ∈ Finset.range (n + 1), (if k < 1000 ^ j₀ then 0 else 1) = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        have := Finset.mem_range.mp hk
        simp [show k < 1000 ^ j₀ by omega]
      omega
    · have hsplit : ∑ k ∈ Finset.range (n + 1), (if k < 1000 ^ j₀ then 0 else 1) =
          (n + 1) - 1000 ^ j₀ := by
        rw [← Finset.sum_range_add_sum_Ico _ (show 1000 ^ j₀ ≤ n + 1 by omega)]
        have h1 : ∑ k ∈ Finset.range (1000 ^ j₀), (if k < 1000 ^ j₀ then 0 else 1) = 0 :=
          Finset.sum_eq_zero fun k hk => by simp [Finset.mem_range.mp hk]
        have h2 : ∑ k ∈ Finset.Ico (1000 ^ j₀) (n + 1), (if k < 1000 ^ j₀ then 0 else 1) =
            (n + 1) - 1000 ^ j₀ := by
          have : ∀ k ∈ Finset.Ico (1000 ^ j₀) (n + 1), (if k < 1000 ^ j₀ then 0 else 1) = 1 := by
            intro k hk; simp [show ¬ k < 1000 ^ j₀ by have := (Finset.mem_Ico.mp hk).1; omega]
          rw [Finset.sum_congr rfl this, Finset.sum_const, Nat.card_Ico, smul_eq_mul, mul_one]
        rw [h1, h2, zero_add]
      have hpow2 : 2 ≤ 1000 ^ j₀ := by
        have : 1000 ^ 1 ≤ 1000 ^ j₀ := Nat.pow_le_pow_right (by norm_num) hj₀.1
        omega
      omega
  have := hhit.2
  omega

-- Letter 'a': info_a has w0 = 0, s1 = 1, s5 = 1
private def info_a : LetterInfo :=
  ⟨fun _ => 0, fun _ => 0, 0, 1, 0, 0, 0, 1, fun _ => 0, fun _ => 0, 0, 0⟩

private lemma info_ok_a : infoMatches 'a' info_a = true := by decide +kernel

private lemma letterHit_a_iff (n : ℕ) (hn1 : 1 ≤ n) (hn2 : n ≤ tVal) :
    letterHit n 'a' ↔ n = tVal := by
  have hcum_a : ∀ m, cumulative 'a' m = fastCum info_a m :=
    fun m => (fastCum_eq_cumulative 'a' info_a info_ok_a m).symm
  have hhit_t : letterHit tVal 'a' := by
    unfold letterHit
    rw [hcum_a, hcum_a]
    decide +kernel
  constructor
  · intro hhit
    by_contra hne
    have hlt : n < tVal := by omega
    have hle : fastCum info_a n < n := by
      -- Unfold fastCum info_a n directly!
      unfold fastCum groupCum info_a basePow LetterInfo.scale pref1000 pref100 w0
      simp only [mul_zero, zero_mul, add_zero, zero_add, ite_self, mul_one, one_mul]
      -- Now it's literally pure Nat arithmetic on n < 1001001001001998!
      by_cases h15 : n + 1 < 1000000000000000
      · have hq5 : (n + 1) / (1000 * 1000000000000000) = 0 := Nat.div_eq_of_lt (by omega)
        have hr5 : (n + 1) % (1000 * 1000000000000000) = n + 1 := Nat.mod_eq_of_lt (by omega)
        have hdf5 : (n + 1) / 1000000000000000 = 0 := Nat.div_eq_of_lt h15
        simp only [hq5, hr5, hdf5, ↓reduceIte, zero_mul, mul_zero, add_zero]
        -- Only group 1 remains: q1 * 1000 * 999 + 1000 * (if df1=0 then 0 else df1-1) + dr1 * (if df1=0 then 0 else 1)
        split_ifs <;> omega
      · have hq5 : (n + 1) / (1000 * 1000000000000000) = 0 := Nat.div_eq_of_lt (by unfold tVal at hlt; omega)
        have hr5 : (n + 1) % (1000 * 1000000000000000) = n + 1 := Nat.mod_eq_of_lt (by unfold tVal at hlt; omega)
        have hdf5 : (n + 1) / 1000000000000000 = 1 := by
          unfold tVal at hlt
          exact Nat.div_eq_of_lt_le (by omega) (by omega)
        have hdr5 : (n + 1) % 1000000000000000 = n + 1 - 1000000000000000 := by
          have := Nat.div_add_mod (n + 1) 1000000000000000
          rw [hdf5] at this; omega
        simp only [hq5, hr5, hdf5, hdr5, one_ne_zero, ↓reduceIte, Nat.sub_self, zero_mul, mul_zero, add_zero, zero_add]
        unfold tVal at hlt
        split_ifs <;> omega
    have := hhit.2
    rw [hcum_a] at this
    omega
  · rintro rfl; exact hhit_t

-- ============================================================================
-- Section 4: Active 17 letters (d,e,f,g,h,i,l,n,o,r,s,t,u,v,w,x,y)
-- ============================================================================

private def info_d : LetterInfo :=
  ⟨fun k => match k with | _ => 0,
   fun k => match k with | _ => 0,
   2, 1, 0, 0, 0, 1,
   fun k => match k with | _ => 0,
   fun k => match k with | _ => 0,
   0, 1800⟩

private def info_e : LetterInfo :=
  ⟨fun k => match k with | 1 => 1 | 3 => 2 | 5 => 1 | 7 => 2 | 8 => 1 | 9 => 1 | 10 => 1 | 11 => 3 | 12 => 2 | 13 => 2 | 14 => 2 | 15 => 2 | 16 => 2 | 17 => 4 | 18 => 3 | 19 => 3 | _ => 0,
   fun k => match k with | 2 => 1 | 7 => 2 | 8 => 1 | 9 => 1 | _ => 0,
   1, 0, 0, 0, 0, 0,
   fun k => match k with | 2 => 1 | 3 => 1 | 4 => 3 | 5 => 3 | 6 => 4 | 7 => 4 | 8 => 6 | 9 => 7 | 10 => 8 | 11 => 9 | 12 => 12 | 13 => 14 | 14 => 16 | 15 => 18 | 16 => 20 | 17 => 22 | 18 => 26 | 19 => 29 | 20 => 32 | _ => 0,
   fun k => match k with | 3 => 1 | 4 => 1 | 5 => 1 | 6 => 1 | 7 => 1 | 8 => 3 | 9 => 4 | 10 => 5 | _ => 0,
   146, 3160⟩

private def info_f : LetterInfo :=
  ⟨fun k => match k with | 4 => 1 | 5 => 1 | 14 => 1 | 15 => 2 | _ => 0,
   fun k => match k with | 4 => 1 | 5 => 2 | _ => 0,
   0, 0, 0, 0, 0, 0,
   fun k => match k with | 5 => 1 | 6 => 2 | 7 => 2 | 8 => 2 | 9 => 2 | 10 => 2 | 11 => 2 | 12 => 2 | 13 => 2 | 14 => 2 | 15 => 3 | 16 => 5 | 17 => 5 | 18 => 5 | 19 => 5 | 20 => 5 | _ => 0,
   fun k => match k with | 5 => 1 | 6 => 3 | 7 => 3 | 8 => 3 | 9 => 3 | 10 => 3 | _ => 0,
   51, 710⟩

private def info_g : LetterInfo :=
  ⟨fun k => match k with | 8 => 1 | 18 => 1 | _ => 0,
   fun k => match k with | 8 => 1 | _ => 0,
   0, 0, 0, 0, 0, 0,
   fun k => match k with | 9 => 1 | 10 => 1 | 11 => 1 | 12 => 1 | 13 => 1 | 14 => 1 | 15 => 1 | 16 => 1 | 17 => 1 | 18 => 1 | 19 => 2 | 20 => 2 | _ => 0,
   fun k => match k with | 9 => 1 | 10 => 1 | _ => 0,
   20, 300⟩

private def info_h : LetterInfo :=
  ⟨fun k => match k with | 3 => 1 | 8 => 1 | 13 => 1 | 18 => 1 | _ => 0,
   fun k => match k with | 3 => 1 | 8 => 1 | _ => 0,
   1, 1, 0, 0, 0, 0,
   fun k => match k with | 4 => 1 | 5 => 1 | 6 => 1 | 7 => 1 | 8 => 1 | 9 => 2 | 10 => 2 | 11 => 2 | 12 => 2 | 13 => 2 | 14 => 3 | 15 => 3 | 16 => 3 | 17 => 3 | 18 => 3 | 19 => 4 | 20 => 4 | _ => 0,
   fun k => match k with | 4 => 1 | 5 => 1 | 6 => 1 | 7 => 1 | 8 => 1 | 9 => 2 | 10 => 2 | _ => 0,
   40, 1500⟩

private def info_i : LetterInfo :=
  ⟨fun k => match k with | 5 => 1 | 6 => 1 | 8 => 1 | 9 => 1 | 13 => 1 | 15 => 1 | 16 => 1 | 18 => 1 | 19 => 1 | _ => 0,
   fun k => match k with | 3 => 1 | 5 => 1 | 6 => 1 | 8 => 1 | 9 => 1 | _ => 0,
   0, 0, 2, 2, 2, 2,
   fun k => match k with | 6 => 1 | 7 => 2 | 8 => 2 | 9 => 3 | 10 => 4 | 11 => 4 | 12 => 4 | 13 => 4 | 14 => 5 | 15 => 5 | 16 => 6 | 17 => 7 | 18 => 7 | 19 => 8 | 20 => 9 | _ => 0,
   fun k => match k with | 4 => 1 | 5 => 1 | 6 => 2 | 7 => 3 | 8 => 3 | 9 => 4 | 10 => 5 | _ => 0,
   91, 1310⟩

private def info_l : LetterInfo :=
  ⟨fun k => match k with | 11 => 1 | 12 => 1 | _ => 0,
   fun k => match k with | _ => 0,
   0, 0, 2, 2, 2, 2,
   fun k => match k with | 12 => 1 | 13 => 2 | 14 => 2 | 15 => 2 | 16 => 2 | 17 => 2 | 18 => 2 | 19 => 2 | 20 => 2 | _ => 0,
   fun k => match k with | _ => 0,
   2, 20⟩

private def info_n : LetterInfo :=
  ⟨fun k => match k with | 1 => 1 | 7 => 1 | 9 => 2 | 10 => 1 | 11 => 1 | 13 => 1 | 14 => 1 | 15 => 1 | 16 => 1 | 17 => 2 | 18 => 1 | 19 => 3 | _ => 0,
   fun k => match k with | 2 => 1 | 7 => 1 | 9 => 2 | _ => 0,
   1, 1, 1, 1, 1, 1,
   fun k => match k with | 2 => 1 | 3 => 1 | 4 => 1 | 5 => 1 | 6 => 1 | 7 => 1 | 8 => 2 | 9 => 2 | 10 => 4 | 11 => 5 | 12 => 6 | 13 => 6 | 14 => 7 | 15 => 8 | 16 => 9 | 17 => 10 | 18 => 12 | 19 => 13 | 20 => 16 | _ => 0,
   fun k => match k with | 3 => 1 | 4 => 1 | 5 => 1 | 6 => 1 | 7 => 1 | 8 => 2 | 9 => 2 | 10 => 4 | _ => 0,
   88, 2180⟩

private def info_o : LetterInfo :=
  ⟨fun k => match k with | 1 => 1 | 2 => 1 | 4 => 1 | 14 => 1 | _ => 0,
   fun k => match k with | 4 => 1 | _ => 0,
   0, 1, 1, 1, 1, 1,
   fun k => match k with | 2 => 1 | 3 => 2 | 4 => 2 | 5 => 3 | 6 => 3 | 7 => 3 | 8 => 3 | 9 => 3 | 10 => 3 | 11 => 3 | 12 => 3 | 13 => 3 | 14 => 3 | 15 => 4 | 16 => 4 | 17 => 4 | 18 => 4 | 19 => 4 | 20 => 4 | _ => 0,
   fun k => match k with | 5 => 1 | 6 => 1 | 7 => 1 | 8 => 1 | 9 => 1 | 10 => 1 | _ => 0,
   38, 680⟩

private def info_r : LetterInfo :=
  ⟨fun k => match k with | 3 => 1 | 4 => 1 | 13 => 1 | 14 => 1 | _ => 0,
   fun k => match k with | 3 => 1 | 4 => 1 | _ => 0,
   1, 0, 0, 0, 1, 1,
   fun k => match k with | 4 => 1 | 5 => 2 | 6 => 2 | 7 => 2 | 8 => 2 | 9 => 2 | 10 => 2 | 11 => 2 | 12 => 2 | 13 => 2 | 14 => 3 | 15 => 4 | 16 => 4 | 17 => 4 | 18 => 4 | 19 => 4 | 20 => 4 | _ => 0,
   fun k => match k with | 4 => 1 | 5 => 2 | 6 => 2 | 7 => 2 | 8 => 2 | 9 => 2 | 10 => 2 | _ => 0,
   40, 1500⟩

private def info_s : LetterInfo :=
  ⟨fun k => match k with | 6 => 1 | 7 => 1 | 16 => 1 | 17 => 1 | _ => 0,
   fun k => match k with | 6 => 1 | 7 => 1 | _ => 0,
   0, 1, 0, 0, 0, 0,
   fun k => match k with | 7 => 1 | 8 => 2 | 9 => 2 | 10 => 2 | 11 => 2 | 12 => 2 | 13 => 2 | 14 => 2 | 15 => 2 | 16 => 2 | 17 => 3 | 18 => 4 | 19 => 4 | 20 => 4 | _ => 0,
   fun k => match k with | 7 => 1 | 8 => 2 | 9 => 2 | 10 => 2 | _ => 0,
   40, 600⟩

private def info_t : LetterInfo :=
  ⟨fun k => match k with | 2 => 1 | 3 => 1 | 8 => 1 | 10 => 1 | 12 => 1 | 13 => 2 | 14 => 1 | 15 => 1 | 16 => 1 | 17 => 1 | 18 => 1 | 19 => 1 | _ => 0,
   fun k => match k with | 2 => 2 | 3 => 2 | 4 => 1 | 5 => 1 | 6 => 1 | 7 => 1 | 8 => 1 | 9 => 1 | _ => 0,
   0, 1, 0, 0, 1, 0,
   fun k => match k with | 3 => 1 | 4 => 2 | 5 => 2 | 6 => 2 | 7 => 2 | 8 => 2 | 9 => 3 | 10 => 3 | 11 => 4 | 12 => 4 | 13 => 5 | 14 => 7 | 15 => 8 | 16 => 9 | 17 => 10 | 18 => 11 | 19 => 12 | 20 => 13 | _ => 0,
   fun k => match k with | 3 => 2 | 4 => 4 | 5 => 5 | 6 => 6 | 7 => 7 | 8 => 8 | 9 => 9 | 10 => 10 | _ => 0,
   137, 1670⟩

private def info_u : LetterInfo :=
  ⟨fun k => match k with | 4 => 1 | 14 => 1 | _ => 0,
   fun k => match k with | _ => 0,
   1, 1, 0, 0, 0, 1,
   fun k => match k with | 5 => 1 | 6 => 1 | 7 => 1 | 8 => 1 | 9 => 1 | 10 => 1 | 11 => 1 | 12 => 1 | 13 => 1 | 14 => 1 | 15 => 2 | 16 => 2 | 17 => 2 | 18 => 2 | 19 => 2 | 20 => 2 | _ => 0,
   fun k => match k with | _ => 0,
   10, 1100⟩

private def info_v : LetterInfo :=
  ⟨fun k => match k with | 5 => 1 | 7 => 1 | 11 => 1 | 12 => 1 | 17 => 1 | _ => 0,
   fun k => match k with | 7 => 1 | _ => 0,
   0, 0, 0, 0, 0, 0,
   fun k => match k with | 6 => 1 | 7 => 1 | 8 => 2 | 9 => 2 | 10 => 2 | 11 => 2 | 12 => 3 | 13 => 4 | 14 => 4 | 15 => 4 | 16 => 4 | 17 => 4 | 18 => 5 | 19 => 5 | 20 => 5 | _ => 0,
   fun k => match k with | 8 => 1 | 9 => 1 | 10 => 1 | _ => 0,
   31, 510⟩

private def info_w : LetterInfo :=
  ⟨fun k => match k with | 2 => 1 | 12 => 1 | _ => 0,
   fun k => match k with | 2 => 1 | _ => 0,
   0, 0, 0, 0, 0, 0,
   fun k => match k with | 3 => 1 | 4 => 1 | 5 => 1 | 6 => 1 | 7 => 1 | 8 => 1 | 9 => 1 | 10 => 1 | 11 => 1 | 12 => 1 | 13 => 2 | 14 => 2 | 15 => 2 | 16 => 2 | 17 => 2 | 18 => 2 | 19 => 2 | 20 => 2 | _ => 0,
   fun k => match k with | 3 => 1 | 4 => 1 | 5 => 1 | 6 => 1 | 7 => 1 | 8 => 1 | 9 => 1 | 10 => 1 | _ => 0,
   20, 300⟩

private def info_x : LetterInfo :=
  ⟨fun k => match k with | 6 => 1 | 16 => 1 | _ => 0,
   fun k => match k with | 6 => 1 | _ => 0,
   0, 0, 0, 0, 0, 0,
   fun k => match k with | 7 => 1 | 8 => 1 | 9 => 1 | 10 => 1 | 11 => 1 | 12 => 1 | 13 => 1 | 14 => 1 | 15 => 1 | 16 => 1 | 17 => 2 | 18 => 2 | 19 => 2 | 20 => 2 | _ => 0,
   fun k => match k with | 7 => 1 | 8 => 1 | 9 => 1 | 10 => 1 | _ => 0,
   20, 300⟩

private def info_y : LetterInfo :=
  ⟨fun k => match k with | _ => 0,
   fun k => match k with | 2 => 1 | 3 => 1 | 4 => 1 | 5 => 1 | 6 => 1 | 7 => 1 | 8 => 1 | 9 => 1 | _ => 0,
   0, 0, 0, 0, 0, 0,
   fun k => match k with | _ => 0,
   fun k => match k with | 3 => 1 | 4 => 2 | 5 => 3 | 6 => 4 | 7 => 5 | 8 => 6 | 9 => 7 | 10 => 8 | _ => 0,
   80, 800⟩


private def hits_d : List ℕ := [198, 199]
private def hits_e : List ℕ := [1, 3, 11]
private def hits_f : List ℕ := [5556, 5557, 6956, 6957, 15756, 17155, 43568, 43569]
private def hits_g : List ℕ := [8888888888, 9486799989, 9486799990, 9486799991, 9486799992, 9486799993, 9486799994, 9486799995, 9486799996, 9486799997, 9486799998, 9498399989, 9498399990, 9498399991, 9498399992, 9498399993, 9498399994, 9498399995, 9498399996, 9498399997, 9498399998, 9882536171, 9882536172, 9986799989, 9986799990, 9986799991, 9986799992, 9986799993, 9986799994, 9986799995, 9986799996, 9986799997, 9986799998, 9998399989, 9998399990, 9998399991, 9998399992, 9998399993, 9998399994, 9998399995, 9998399996, 9998399997, 9998399998, 18888888888, 19486799989, 19486799990, 19486799991, 19486799992, 19486799993, 19486799994, 19486799995, 19486799996, 19486799997, 19486799998, 19498399989, 19498399990, 19498399991, 19498399992, 19498399993, 19498399994, 19498399995, 19498399996, 19498399997, 19498399998, 19882536171, 19882536172, 19986799989, 19986799990, 19986799991, 19986799992, 19986799993, 19986799994, 19986799995, 19986799996, 19986799997, 19986799998, 19998399989, 19998399990, 19998399991, 19998399992, 19998399993, 19998399994, 19998399995, 19998399996, 19998399997, 19998399998, 28888888888, 29486799989, 29486799990, 29486799991, 29486799992, 29486799993, 29486799994, 29486799995, 29486799996, 29486799997, 29486799998, 29498399989, 29498399990, 29498399991, 29498399992, 29498399993, 29498399994, 29498399995, 29498399996, 29498399997, 29498399998, 29882536171, 29882536172, 29986799989, 29986799990, 29986799991, 29986799992, 29986799993, 29986799994, 29986799995, 29986799996, 29986799997, 29986799998, 29998399989, 29998399990, 29998399991, 29998399992, 29998399993, 29998399994, 29998399995, 29998399996, 29998399997, 29998399998, 38888888888, 39486799989, 39486799990, 39486799991, 39486799992, 39486799993, 39486799994, 39486799995, 39486799996, 39486799997, 39486799998, 39498399989, 39498399990, 39498399991, 39498399992, 39498399993, 39498399994, 39498399995, 39498399996, 39498399997, 39498399998, 39882536171, 39882536172, 39986799989, 39986799990, 39986799991, 39986799992, 39986799993, 39986799994, 39986799995, 39986799996, 39986799997, 39986799998, 39998399989, 39998399990, 39998399991, 39998399992, 39998399993, 39998399994, 39998399995, 39998399996, 39998399997, 39998399998, 48888888888, 49486799989, 49486799990, 49486799991, 49486799992, 49486799993, 49486799994, 49486799995, 49486799996, 49486799997, 49486799998, 49498399989, 49498399990, 49498399991, 49498399992, 49498399993, 49498399994, 49498399995, 49498399996, 49498399997, 49498399998, 49882536171, 49882536172, 49986799989, 49986799990, 49986799991, 49986799992, 49986799993, 49986799994, 49986799995, 49986799996, 49986799997, 49986799998, 49998399989, 49998399990, 49998399991, 49998399992, 49998399993, 49998399994, 49998399995, 49998399996, 49998399997, 49998399998, 58888888888, 59486799989, 59486799990, 59486799991, 59486799992, 59486799993, 59486799994, 59486799995, 59486799996, 59486799997, 59486799998, 59498399989, 59498399990, 59498399991, 59498399992, 59498399993, 59498399994, 59498399995, 59498399996, 59498399997, 59498399998, 59882536171, 59882536172, 59986799989, 59986799990, 59986799991, 59986799992, 59986799993, 59986799994, 59986799995, 59986799996, 59986799997, 59986799998, 59998399989, 59998399990, 59998399991, 59998399992, 59998399993, 59998399994, 59998399995, 59998399996, 59998399997, 59998399998, 68888888888, 69486799989, 69486799990, 69486799991, 69486799992, 69486799993, 69486799994, 69486799995, 69486799996, 69486799997, 69486799998, 69498399989, 69498399990, 69498399991, 69498399992, 69498399993, 69498399994, 69498399995, 69498399996, 69498399997, 69498399998, 69882536171, 69882536172, 69986799989, 69986799990, 69986799991, 69986799992, 69986799993, 69986799994, 69986799995, 69986799996, 69986799997, 69986799998, 69998399989, 69998399990, 69998399991, 69998399992, 69998399993, 69998399994, 69998399995, 69998399996, 69998399997, 69998399998, 78888888888, 79486799989, 79486799990, 79486799991, 79486799992, 79486799993, 79486799994, 79486799995, 79486799996, 79486799997, 79486799998, 79498399989, 79498399990, 79498399991, 79498399992, 79498399993, 79498399994, 79498399995, 79498399996, 79498399997, 79498399998, 79882536171, 79882536172, 79986799989, 79986799990, 79986799991, 79986799992, 79986799993, 79986799994, 79986799995, 79986799996, 79986799997, 79986799998, 79998399989, 79998399990, 79998399991, 79998399992, 79998399993, 79998399994, 79998399995, 79998399996, 79998399997, 79998399998]
private def hits_h : List ℕ := [243, 244, 245, 246, 247, 248]
private def hits_i : List ℕ := [559]
private def hits_l : List ℕ := [1921566, 1921567]
private def hits_n : List ℕ := [1, 29, 31, 108, 109]
private def hits_o : List ℕ := [1, 2, 249, 250, 251, 1174]
private def hits_r : List ℕ := [240, 241]
private def hits_s : List ℕ := [1716]
private def hits_t : List ℕ := [23, 24]
private def hits_u : List ℕ := [453, 454]
private def hits_v : List ℕ := [735759, 1105805, 1105806, 1105807, 1107784, 1107785, 1584503, 1584504, 1707940, 1707941, 2217709, 2217710, 2568701, 2568702, 3541279, 3541280, 3541281, 3541282, 3541283, 3541284, 3541285, 4512596, 4512597]
private def hits_w : List ℕ := [28263827, 28263828, 242463827, 242463828, 528263827, 528263828, 2222222222, 10028263827, 10028263828, 10242463827, 10242463828, 10528263827, 10528263828, 12222222222]
private def hits_x : List ℕ := [6666666666, 9628399986, 9628399987, 9628399988, 9628399989, 9628399990, 9628399991, 9628399992, 9628399993, 9628399994, 9628399995, 9628399996, 16666666666, 19628399986, 19628399987, 19628399988, 19628399989, 19628399990, 19628399991, 19628399992, 19628399993, 19628399994, 19628399995, 19628399996, 26666666666, 29628399986, 29628399987, 29628399988, 29628399989, 29628399990, 29628399991, 29628399992, 29628399993, 29628399994, 29628399995, 29628399996, 36666666666, 39628399986, 39628399987, 39628399988, 39628399989, 39628399990, 39628399991, 39628399992, 39628399993, 39628399994, 39628399995, 39628399996, 46666666666, 49628399986, 49628399987, 49628399988, 49628399989, 49628399990, 49628399991, 49628399992, 49628399993, 49628399994, 49628399995, 49628399996, 56666666666, 59628399986, 59628399987, 59628399988, 59628399989, 59628399990, 59628399991, 59628399992, 59628399993, 59628399994, 59628399995, 59628399996]
private def hits_y : List ℕ := [24998, 24999]

private lemma info_ok_d : infoMatches 'd' info_d = true := by decide +kernel
private lemma hits_ok_d : checkHits info_d 1 tVal 500 hits_d = true := by decide +kernel
private lemma info_ok_e : infoMatches 'e' info_e = true := by decide +kernel
private lemma hits_ok_e : checkHits info_e 1 tVal 500 hits_e = true := by decide +kernel
private lemma info_ok_f : infoMatches 'f' info_f = true := by decide +kernel
private lemma hits_ok_f : checkHits info_f 1 tVal 500 hits_f = true := by decide +kernel
private lemma info_ok_g : infoMatches 'g' info_g = true := by decide +kernel
private lemma hits_ok_g : checkHits info_g 1 tVal 500 hits_g = true := by decide +kernel
private lemma info_ok_h : infoMatches 'h' info_h = true := by decide +kernel
private lemma hits_ok_h : checkHits info_h 1 tVal 500 hits_h = true := by decide +kernel
private lemma info_ok_i : infoMatches 'i' info_i = true := by decide +kernel
private lemma hits_ok_i : checkHits info_i 1 tVal 500 hits_i = true := by decide +kernel
private lemma info_ok_l : infoMatches 'l' info_l = true := by decide +kernel
private lemma hits_ok_l : checkHits info_l 1 tVal 500 hits_l = true := by decide +kernel
private lemma info_ok_n : infoMatches 'n' info_n = true := by decide +kernel
private lemma hits_ok_n : checkHits info_n 1 tVal 500 hits_n = true := by decide +kernel
private lemma info_ok_o : infoMatches 'o' info_o = true := by decide +kernel
private lemma hits_ok_o : checkHits info_o 1 tVal 500 hits_o = true := by decide +kernel
private lemma info_ok_r : infoMatches 'r' info_r = true := by decide +kernel
private lemma hits_ok_r : checkHits info_r 1 tVal 500 hits_r = true := by decide +kernel
private lemma info_ok_s : infoMatches 's' info_s = true := by decide +kernel
private lemma hits_ok_s : checkHits info_s 1 tVal 500 hits_s = true := by decide +kernel
private lemma info_ok_t : infoMatches 't' info_t = true := by decide +kernel
private lemma hits_ok_t : checkHits info_t 1 tVal 500 hits_t = true := by decide +kernel
private lemma info_ok_u : infoMatches 'u' info_u = true := by decide +kernel
private lemma hits_ok_u : checkHits info_u 1 tVal 500 hits_u = true := by decide +kernel
private lemma info_ok_v : infoMatches 'v' info_v = true := by decide +kernel
private lemma hits_ok_v : checkHits info_v 1 tVal 500 hits_v = true := by decide +kernel
private lemma info_ok_w : infoMatches 'w' info_w = true := by decide +kernel
private lemma hits_ok_w : checkHits info_w 1 tVal 500 hits_w = true := by decide +kernel
private lemma info_ok_x : infoMatches 'x' info_x = true := by decide +kernel
private lemma hits_ok_x : checkHits info_x 1 tVal 500 hits_x = true := by decide +kernel
private lemma info_ok_y : infoMatches 'y' info_y = true := by decide +kernel
private lemma hits_ok_y : checkHits info_y 1 tVal 500 hits_y = true := by decide +kernel

private def allHitsList : List ℕ :=
  ([tVal] ++ hits_d ++ hits_e ++ hits_f ++ hits_g ++ hits_h ++ hits_i ++
   hits_l ++ hits_n ++ hits_o ++ hits_r ++ hits_s ++ hits_t ++ hits_u ++
   hits_v ++ hits_w ++ hits_x ++ hits_y).dedup

private lemma allHits_card : allHitsList.toFinset.card = 494 := by decide +kernel

private lemma allHits_mem_Icc : ∀ n ∈ allHitsList, 1 ≤ n ∧ n ≤ tVal := by
  intro n hn
  have hbool : allHitsList.all (fun k => decide (1 ≤ k ∧ k ≤ tVal)) = true := by decide +kernel
  exact decide_eq_true_eq.mp (List.all_eq_true.mp hbool n hn)

private lemma zero_letter_ok :
    (['c', 'j', 'k', 'p', 'z'] : List Char).all (fun c =>
      (List.range 1000).all (fun d => (groupWord 0 d).count c == 0) &&
      (List.range 6).all (fun j => (scales.getD j []).count c == 0)) = true := by decide +kernel

private lemma scale_only_ok :
    ([('b', 3), ('m', 2), ('q', 5)] : List (Char × ℕ)).all (fun p =>
      (List.range 1000).all (fun d => (groupWord 0 d).count p.1 == 0) &&
      (List.range 6).all (fun j => (scales.getD j []).count p.1 == if j = p.2 then 1 else 0)) = true := by
  decide +kernel

private lemma no_hit_zero_mem (c : Char) (hc : c ∈ (['c', 'j', 'k', 'p', 'z'] : List Char))
    (n : ℕ) (hn : 1 ≤ n) : ¬ letterHit n c := by
  have h1 := List.all_eq_true.mp zero_letter_ok c hc
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at h1
  exact no_hit_zero_letter c h1.1 h1.2 n hn

private lemma no_hit_scale_mem (c : Char) (j₀ : ℕ) (hj₀ : 1 ≤ j₀ ∧ j₀ < 6)
    (hc : (c, j₀) ∈ ([('b', 3), ('m', 2), ('q', 5)] : List (Char × ℕ)))
    (n : ℕ) (hn : 1 ≤ n) : ¬ letterHit n c := by
  have h1 := List.all_eq_true.mp scale_only_ok (c, j₀) hc
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at h1
  exact no_hit_scale_only c j₀ hj₀ h1.1 h1.2 n hn

theorem main_proof :
    let t := 1001001001001998
    letterHit t 'a' ∧ ((Finset.Icc 1 t).filter hits).card = 494 := by
  change letterHit tVal 'a' ∧ ((Finset.Icc 1 tVal).filter hits).card = 494
  refine ⟨(letterHit_a_iff tVal (by unfold tVal; omega) le_rfl).mpr rfl, ?_⟩
  have hset : (Finset.Icc 1 tVal).filter hits = allHitsList.toFinset := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, List.mem_toFinset]
    constructor
    · rintro ⟨⟨hn1, hn2⟩, c, hc_mem, hhit⟩
      rw [allHitsList, List.mem_dedup]
      simp only [alphabet, List.mem_cons, List.not_mem_nil, or_false] at hc_mem
      rcases hc_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [(letterHit_a_iff n hn1 hn2).mp hhit]
      · exact absurd hhit (no_hit_scale_mem 'b' 3 (by omega) (by decide) n hn1)
      · exact absurd hhit (no_hit_zero_mem 'c' (by decide) n hn1)
      · simp [(checkHits_sound 'd' info_d info_ok_d 1 tVal 500 hits_d hits_ok_d).2 n hn1 hn2 |>.mp hhit]
      · simp [(checkHits_sound 'e' info_e info_ok_e 1 tVal 500 hits_e hits_ok_e).2 n hn1 hn2 |>.mp hhit]
      · simp [(checkHits_sound 'f' info_f info_ok_f 1 tVal 500 hits_f hits_ok_f).2 n hn1 hn2 |>.mp hhit]
      · simp [(checkHits_sound 'g' info_g info_ok_g 1 tVal 500 hits_g hits_ok_g).2 n hn1 hn2 |>.mp hhit]
      · simp [(checkHits_sound 'h' info_h info_ok_h 1 tVal 500 hits_h hits_ok_h).2 n hn1 hn2 |>.mp hhit]
      · simp [(checkHits_sound 'i' info_i info_ok_i 1 tVal 500 hits_i hits_ok_i).2 n hn1 hn2 |>.mp hhit]
      · exact absurd hhit (no_hit_zero_mem 'j' (by decide) n hn1)
      · exact absurd hhit (no_hit_zero_mem 'k' (by decide) n hn1)
      · simp [(checkHits_sound 'l' info_l info_ok_l 1 tVal 500 hits_l hits_ok_l).2 n hn1 hn2 |>.mp hhit]
      · exact absurd hhit (no_hit_scale_mem 'm' 2 (by omega) (by decide) n hn1)
      · simp [(checkHits_sound 'n' info_n info_ok_n 1 tVal 500 hits_n hits_ok_n).2 n hn1 hn2 |>.mp hhit]
      · simp [(checkHits_sound 'o' info_o info_ok_o 1 tVal 500 hits_o hits_ok_o).2 n hn1 hn2 |>.mp hhit]
      · exact absurd hhit (no_hit_zero_mem 'p' (by decide) n hn1)
      · exact absurd hhit (no_hit_scale_mem 'q' 5 (by omega) (by decide) n hn1)
      · simp [(checkHits_sound 'r' info_r info_ok_r 1 tVal 500 hits_r hits_ok_r).2 n hn1 hn2 |>.mp hhit]
      · simp [(checkHits_sound 's' info_s info_ok_s 1 tVal 500 hits_s hits_ok_s).2 n hn1 hn2 |>.mp hhit]
      · simp [(checkHits_sound 't' info_t info_ok_t 1 tVal 500 hits_t hits_ok_t).2 n hn1 hn2 |>.mp hhit]
      · simp [(checkHits_sound 'u' info_u info_ok_u 1 tVal 500 hits_u hits_ok_u).2 n hn1 hn2 |>.mp hhit]
      · simp [(checkHits_sound 'v' info_v info_ok_v 1 tVal 500 hits_v hits_ok_v).2 n hn1 hn2 |>.mp hhit]
      · simp [(checkHits_sound 'w' info_w info_ok_w 1 tVal 500 hits_w hits_ok_w).2 n hn1 hn2 |>.mp hhit]
      · simp [(checkHits_sound 'x' info_x info_ok_x 1 tVal 500 hits_x hits_ok_x).2 n hn1 hn2 |>.mp hhit]
      · simp [(checkHits_sound 'y' info_y info_ok_y 1 tVal 500 hits_y hits_ok_y).2 n hn1 hn2 |>.mp hhit]
      · exact absurd hhit (no_hit_zero_mem 'z' (by decide) n hn1)
    · intro hn
      obtain ⟨hn1, hn2⟩ := allHits_mem_Icc n hn
      refine ⟨⟨hn1, hn2⟩, ?_⟩
      rw [allHitsList, List.mem_dedup] at hn
      simp only [List.mem_append, List.mem_singleton] at hn
      rcases hn with (((((((((((((((((rfl | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h)
      · exact ⟨'a', by decide, (letterHit_a_iff tVal hn1 hn2).mpr rfl⟩
      · exact ⟨'d', by decide, (checkHits_sound 'd' info_d info_ok_d 1 tVal 500 hits_d hits_ok_d).2 n hn1 hn2 |>.mpr h⟩
      · exact ⟨'e', by decide, (checkHits_sound 'e' info_e info_ok_e 1 tVal 500 hits_e hits_ok_e).2 n hn1 hn2 |>.mpr h⟩
      · exact ⟨'f', by decide, (checkHits_sound 'f' info_f info_ok_f 1 tVal 500 hits_f hits_ok_f).2 n hn1 hn2 |>.mpr h⟩
      · exact ⟨'g', by decide, (checkHits_sound 'g' info_g info_ok_g 1 tVal 500 hits_g hits_ok_g).2 n hn1 hn2 |>.mpr h⟩
      · exact ⟨'h', by decide, (checkHits_sound 'h' info_h info_ok_h 1 tVal 500 hits_h hits_ok_h).2 n hn1 hn2 |>.mpr h⟩
      · exact ⟨'i', by decide, (checkHits_sound 'i' info_i info_ok_i 1 tVal 500 hits_i hits_ok_i).2 n hn1 hn2 |>.mpr h⟩
      · exact ⟨'l', by decide, (checkHits_sound 'l' info_l info_ok_l 1 tVal 500 hits_l hits_ok_l).2 n hn1 hn2 |>.mpr h⟩
      · exact ⟨'n', by decide, (checkHits_sound 'n' info_n info_ok_n 1 tVal 500 hits_n hits_ok_n).2 n hn1 hn2 |>.mpr h⟩
      · exact ⟨'o', by decide, (checkHits_sound 'o' info_o info_ok_o 1 tVal 500 hits_o hits_ok_o).2 n hn1 hn2 |>.mpr h⟩
      · exact ⟨'r', by decide, (checkHits_sound 'r' info_r info_ok_r 1 tVal 500 hits_r hits_ok_r).2 n hn1 hn2 |>.mpr h⟩
      · exact ⟨'s', by decide, (checkHits_sound 's' info_s info_ok_s 1 tVal 500 hits_s hits_ok_s).2 n hn1 hn2 |>.mpr h⟩
      · exact ⟨'t', by decide, (checkHits_sound 't' info_t info_ok_t 1 tVal 500 hits_t hits_ok_t).2 n hn1 hn2 |>.mpr h⟩
      · exact ⟨'u', by decide, (checkHits_sound 'u' info_u info_ok_u 1 tVal 500 hits_u hits_ok_u).2 n hn1 hn2 |>.mpr h⟩
      · exact ⟨'v', by decide, (checkHits_sound 'v' info_v info_ok_v 1 tVal 500 hits_v hits_ok_v).2 n hn1 hn2 |>.mpr h⟩
      · exact ⟨'w', by decide, (checkHits_sound 'w' info_w info_ok_w 1 tVal 500 hits_w hits_ok_w).2 n hn1 hn2 |>.mpr h⟩
      · exact ⟨'x', by decide, (checkHits_sound 'x' info_x info_ok_x 1 tVal 500 hits_x hits_ok_x).2 n hn1 hn2 |>.mpr h⟩
      · exact ⟨'y', by decide, (checkHits_sound 'y' info_y info_ok_y 1 tVal 500 hits_y hits_ok_y).2 n hn1 hn2 |>.mpr h⟩
  rw [hset, allHits_card]

end OMA.P_oeis_a339753

theorem OMA.solution : type_of% @OMA.S_oeis_a339753.main :=
  OMA.P_oeis_a339753.main_proof
