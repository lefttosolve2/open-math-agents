import OMAStatements.S_oeis_a339753
import Mathlib

/-!
# Proof of OEIS A339753 (494th term)

Proves `OMA.S_oeis_a339753.main`: `t = 1001001001001998` contains the
`t`-th occurrence of `'a'`, and exactly 494 distinct positive integers in
`[1, t]` contain the `n`-th occurrence of some English lowercase letter.

Attribution:
- Mathematical problem and 494th term: Claudio Meller and Hans Havermann (OEIS A339753).
- Lean statement formalization: `@darylmartis` (`statements/oeis-a339753.lean`).
- Proof method: exact O(1) base-1000 closed-form decomposition of `cumulative`
  for every letter `c`, combined with a certified partition of `[1, t]` into
  494 verified hit witnesses and monotone / constant-digit Lipschitz exclusion
  intervals verified inside the Lean kernel.
-/

namespace OMA.A339753Proof

open OMA.S_oeis_a339753

def targetT : ℕ := 1001001001001998

def pow1000 : ℕ → ℕ
  | 0 => 1
  | 1 => 1000
  | 2 => 1000000
  | 3 => 1000000000
  | 4 => 1000000000000
  | 5 => 1000000000000000
  | k => 1000 ^ k

lemma pow1000_eq (p : ℕ) : pow1000 p = 1000 ^ p := by
  match p with
  | 0 | 1 | 2 | 3 | 4 | 5 => rfl
  | p + 6 => rfl

structure CharSpec where
  sCnt : ℕ → ℕ
  tCnt : ℕ → ℕ
  hCnt : ℕ
  scCnt : ℕ → ℕ
  uSum : ℕ → ℕ
  u20Sum : ℕ → ℕ
  tSum : ℕ → ℕ
  mS10 : ℕ
  mS20 : ℕ
  mT : ℕ

def CharSpec.baseCnt (sp : CharSpec) (d : ℕ) : ℕ :=
  if d = 0 then 0 else
    (if d / 100 = 0 then 0 else sp.sCnt (d / 100) + sp.hCnt) +
    (if d % 100 < 20 then sp.sCnt (d % 100) else sp.tCnt (d % 100 / 10) + sp.sCnt (d % 100 % 10))

def CharSpec.gcnt (sp : CharSpec) (pos d : ℕ) : ℕ :=
  if d = 0 then 0 else sp.baseCnt d + sp.scCnt pos

def CharSpec.gMax (sp : CharSpec) (pos : ℕ) : ℕ :=
  sp.mS10 + sp.hCnt + max sp.mS20 (sp.mT + sp.mS10) + sp.scCnt pos

def CharSpec.pref100 (sp : CharSpec) (r : ℕ) : ℕ :=
  if r ≤ 20 then sp.u20Sum r
  else
    sp.u20Sum 20 + (r / 10 - 2) * sp.uSum 10 + 10 * sp.tSum (r / 10) +
      (r % 10) * sp.tCnt (r / 10) + sp.uSum (r % 10)

def CharSpec.basePref (sp : CharSpec) (q : ℕ) : ℕ :=
  (q / 100) * sp.pref100 100 + 100 * sp.uSum (q / 100) + 100 * (q / 100 - 1) * sp.hCnt +
    sp.pref100 (q % 100) + (if q / 100 = 0 then 0 else (q % 100) * (sp.sCnt (q / 100) + sp.hCnt))

def CharSpec.gpref (sp : CharSpec) (pos q : ℕ) : ℕ :=
  sp.basePref q + (q - 1) * sp.scCnt pos

def CharSpec.countPosUpto (sp : CharSpec) (pos N : ℕ) : ℕ :=
  let B := pow1000 pos
  let fc := N / (1000 * B)
  let rem := N % (1000 * B)
  let q := rem / B
  let r := rem % B
  fc * B * sp.gpref pos 1000 + B * sp.gpref pos q + r * sp.gcnt pos q

def CharSpec.cumFast (sp : CharSpec) (n : ℕ) : ℕ :=
  let N := n + 1
  sp.countPosUpto 0 N + sp.countPosUpto 1 N + sp.countPosUpto 2 N +
  sp.countPosUpto 3 N + sp.countPosUpto 4 N + sp.countPosUpto 5 N

def CharSpec.validBool (c : Char) (sp : CharSpec) : Bool :=
  (List.range 20).all (fun i => sp.sCnt i == (small.getD i []).count c) &&
  (List.range 10).all (fun i => sp.tCnt i == (tens.getD i []).count c) &&
  (sp.hCnt == ['h', 'u', 'n', 'd', 'r', 'e', 'd'].count c) &&
  (List.range 6).all (fun p => sp.scCnt p == (scales.getD p []).count c) &&
  (sp.uSum 0 == 0) &&
  (List.range 10).all (fun k => sp.uSum (k + 1) == sp.uSum k + sp.sCnt k) &&
  (sp.u20Sum 0 == 0) &&
  (List.range 20).all (fun k => sp.u20Sum (k + 1) == sp.u20Sum k + sp.sCnt k) &&
  (sp.tSum 2 == 0) &&
  (List.range 8).all (fun k => sp.tSum (k + 3) == sp.tSum (k + 2) + sp.tCnt (k + 2)) &&
  (List.range 10).all (fun i => sp.sCnt i ≤ sp.mS10) &&
  (List.range 20).all (fun i => sp.sCnt i ≤ sp.mS20) &&
  (List.range 10).all (fun i => sp.tCnt i ≤ sp.mT)

structure CharSpec.Valid (c : Char) (sp : CharSpec) : Prop where
  hs : ∀ i < 20, sp.sCnt i = (small.getD i []).count c
  ht : ∀ i < 10, sp.tCnt i = (tens.getD i []).count c
  hh : sp.hCnt = ['h', 'u', 'n', 'd', 'r', 'e', 'd'].count c
  hsc : ∀ p < 6, sp.scCnt p = (scales.getD p []).count c
  hu0 : sp.uSum 0 = 0
  hu : ∀ k < 10, sp.uSum (k + 1) = sp.uSum k + sp.sCnt k
  hu20_0 : sp.u20Sum 0 = 0
  hu20 : ∀ k < 20, sp.u20Sum (k + 1) = sp.u20Sum k + sp.sCnt k
  ht2 : sp.tSum 2 = 0
  htS : ∀ k, 2 ≤ k → k < 10 → sp.tSum (k + 1) = sp.tSum k + sp.tCnt k
  hm10 : ∀ i < 10, sp.sCnt i ≤ sp.mS10
  hm20 : ∀ i < 20, sp.sCnt i ≤ sp.mS20
  hmT : ∀ i < 10, sp.tCnt i ≤ sp.mT

lemma CharSpec.valid_of_bool {c : Char} {sp : CharSpec} (h : sp.validBool c = true) :
    sp.Valid c := by
  simp only [CharSpec.validBool, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    beq_iff_eq, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hs, ht⟩, hh⟩, hsc⟩, hu0⟩, hu⟩, hu20_0⟩, hu20⟩, ht2⟩, htS⟩, hm10⟩, hm20⟩, hmT⟩
  refine ⟨hs, ht, hh, hsc, hu0, hu, hu20_0, hu20, ht2, ?_, hm10, hm20, hmT⟩
  intro k hk1 hk2
  have := htS (k - 2) (by omega)
  have heq : k - 2 + 2 = k := by omega
  have heq3 : k - 2 + 3 = k + 1 := by omega
  rw [heq3, heq] at this
  exact this

lemma small_getElem!_eq (i : ℕ) : small[i]! = small.getD i [] := by
  simp [List.getElem!_eq_getElem?_getD, List.getD_eq_getElem?_getD]
  rfl

lemma tens_getElem!_eq (i : ℕ) : tens[i]! = tens.getD i [] := by
  simp [List.getElem!_eq_getElem?_getD, List.getD_eq_getElem?_getD]
  rfl

lemma CharSpec.Valid.gcnt_eq {c : Char} {sp : CharSpec} (hv : sp.Valid c)
    {pos d : ℕ} (hp : pos < 6) (hd : d < 1000) :
    sp.gcnt pos d = (groupWord pos d).count c := by
  unfold CharSpec.gcnt CharSpec.baseCnt groupWord
  by_cases h0 : d = 0
  · simp [h0]
  · rw [if_neg h0, if_neg h0, if_neg h0]
    dsimp only
    simp only [List.count_append]
    have h1 : (if d / 100 = 0 then 0 else sp.sCnt (d / 100) + sp.hCnt) =
        (if d / 100 = 0 then [] else small[d / 100]! ++ ['h', 'u', 'n', 'd', 'r', 'e', 'd']).count c := by
      split_ifs
      · simp
      · simp only [List.count_append, small_getElem!_eq (d / 100)]
        rw [hv.hs (d / 100) (by omega), hv.hh]
    have h2 : (if d % 100 < 20 then sp.sCnt (d % 100) else sp.tCnt (d % 100 / 10) + sp.sCnt (d % 100 % 10)) =
        (if d % 100 < 20 then small[d % 100]! else tens[d % 100 / 10]! ++ small[d % 100 % 10]!).count c := by
      split_ifs with hr
      · rw [small_getElem!_eq (d % 100), hv.hs (d % 100) (by omega)]
      · simp only [List.count_append, tens_getElem!_eq (d % 100 / 10),
          small_getElem!_eq (d % 100 % 10)]
        rw [hv.ht (d % 100 / 10) (by omega), hv.hs (d % 100 % 10) (by omega)]
    rw [h1, h2, hv.hsc pos hp]

lemma CharSpec.Valid.gcnt_le_gMax {c : Char} {sp : CharSpec} (hv : sp.Valid c)
    (pos d : ℕ) (hd : d < 1000) : sp.gcnt pos d ≤ sp.gMax pos := by
  unfold CharSpec.gcnt CharSpec.baseCnt CharSpec.gMax
  by_cases h0 : d = 0
  · simp [h0]
  · rw [if_neg h0, if_neg h0]
    have hh : (if d / 100 = 0 then 0 else sp.sCnt (d / 100) + sp.hCnt) ≤ sp.mS10 + sp.hCnt := by
      split_ifs
      · omega
      · have := hv.hm10 (d / 100) (by omega); omega
    have ht : (if d % 100 < 20 then sp.sCnt (d % 100) else sp.tCnt (d % 100 / 10) + sp.sCnt (d % 100 % 10)) ≤
        max sp.mS20 (sp.mT + sp.mS10) := by
      split_ifs with hr
      · have := hv.hm20 (d % 100) hr; omega
      · have := hv.hmT (d % 100 / 10) (by omega)
        have := hv.hm10 (d % 100 % 10) (by omega)
        omega
    omega

lemma CharSpec.Valid.sCnt_zero {c : Char} {sp : CharSpec} (hv : sp.Valid c) : sp.sCnt 0 = 0 := by
  rw [hv.hs 0 (by omega)]; rfl

lemma CharSpec.Valid.pref100_succ {c : Char} {sp : CharSpec} (hv : sp.Valid c)
    {r : ℕ} (hr : r < 100) :
    sp.pref100 (r + 1) = sp.pref100 r + sp.baseCnt r := by
  have hs0 : sp.sCnt 0 = 0 := hv.sCnt_zero
  by_cases h0 : r = 0
  · subst h0
    simp [CharSpec.pref100, CharSpec.baseCnt, hv.hu20 0 (by omega), hv.hu20_0, hs0]
  · by_cases h19 : r < 20
    · have hbase : sp.baseCnt r = sp.sCnt r := by
        unfold CharSpec.baseCnt
        rw [if_neg h0, show r / 100 = 0 by omega, if_pos rfl, show r % 100 = r by omega, if_pos h19]
        omega
      rw [hbase]
      unfold CharSpec.pref100
      rw [if_pos (by omega), if_pos (by omega), hv.hu20 r h19]
    · have hbase : sp.baseCnt r = sp.tCnt (r / 10) + sp.sCnt (r % 10) := by
        unfold CharSpec.baseCnt
        rw [if_neg h0, show r / 100 = 0 by omega, if_pos rfl, show r % 100 = r by omega, if_neg h19]
        omega
      rw [hbase]
      by_cases h20 : r = 20
      · subst h20
        unfold CharSpec.pref100
        simp [hv.ht2, hv.hu 0 (by omega), hv.hu0, hs0]
      · unfold CharSpec.pref100
        rw [if_neg (by omega), if_neg (by omega)]
        by_cases hmod : r % 10 = 9
        · have hd1 : (r + 1) / 10 = r / 10 + 1 := by omega
          have hm1 : (r + 1) % 10 = 0 := by omega
          rw [hd1, hm1, hv.hu0]
          have ha2 : 2 ≤ r / 10 := by omega
          have ha10 : r / 10 < 10 := by omega
          have hts := hv.htS (r / 10) ha2 ha10
          have hus := hv.hu 9 (by omega)
          rw [hmod]
          have hsub : r / 10 + 1 - 2 = (r / 10 - 2) + 1 := by omega
          rw [hsub, hts, hus]
          ring
        · have hd1 : (r + 1) / 10 = r / 10 := by omega
          have hm1 : (r + 1) % 10 = r % 10 + 1 := by omega
          rw [hd1, hm1, hv.hu (r % 10) (by omega)]
          ring

lemma CharSpec.Valid.basePref_succ {c : Char} {sp : CharSpec} (hv : sp.Valid c)
    {q : ℕ} (hq : q < 1000) :
    sp.basePref (q + 1) = sp.basePref q + sp.baseCnt q := by
  have hs0 : sp.sCnt 0 = 0 := hv.sCnt_zero
  by_cases h0 : q = 0
  · subst h0
    simp [CharSpec.basePref, CharSpec.baseCnt, CharSpec.pref100, hv.hu20 0 (by omega),
      hv.hu20_0, hv.hu0, hs0]
  · have hpref0 : sp.pref100 0 = 0 := by simp [CharSpec.pref100, hv.hu20_0]
    have hbase : sp.baseCnt q =
        (if q / 100 = 0 then 0 else sp.sCnt (q / 100) + sp.hCnt) + sp.baseCnt (q % 100) := by
      unfold CharSpec.baseCnt
      rw [if_neg h0]
      by_cases hr0 : q % 100 = 0
      · rw [if_pos hr0, hr0]
        simp [hs0]
      · rw [if_neg hr0]
        have hd : q % 100 / 100 = 0 := by omega
        have hm : q % 100 % 100 = q % 100 := by omega
        rw [hd, if_pos rfl, hm]
        omega
    rw [hbase]
    unfold CharSpec.basePref
    by_cases hmod : q % 100 = 99
    · have hd1 : (q + 1) / 100 = q / 100 + 1 := by omega
      have hm1 : (q + 1) % 100 = 0 := by omega
      rw [hd1, hm1, hpref0]
      have hps : sp.pref100 100 = sp.pref100 99 + sp.baseCnt 99 := by
        simpa using hv.pref100_succ (r := 99) (by omega)
      have hus := hv.hu (q / 100) (by omega)
      rw [hmod]
      by_cases hh0 : q / 100 = 0
      · rw [hh0] at hus ⊢
        simp [hus, hv.hu0, hs0, hps]
      · have hsub : q / 100 + 1 - 1 = (q / 100 - 1) + 1 := by omega
        simp only [hh0, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, zero_mul, add_zero]
        rw [hsub, hus, hps]
        ring
    · have hd1 : (q + 1) / 100 = q / 100 := by omega
      have hm1 : (q + 1) % 100 = q % 100 + 1 := by omega
      rw [hd1, hm1, hv.pref100_succ (r := q % 100) (by omega)]
      split_ifs <;> ring

lemma CharSpec.Valid.gpref_zero {c : Char} {sp : CharSpec} (hv : sp.Valid c) (pos : ℕ) :
    sp.gpref pos 0 = 0 := by
  simp [CharSpec.gpref, CharSpec.basePref, CharSpec.pref100, hv.hu0, hv.hu20_0]

lemma CharSpec.Valid.gpref_succ {c : Char} {sp : CharSpec} (hv : sp.Valid c)
    (pos : ℕ) {q : ℕ} (hq : q < 1000) :
    sp.gpref pos (q + 1) = sp.gpref pos q + sp.gcnt pos q := by
  unfold CharSpec.gpref CharSpec.gcnt
  rw [hv.basePref_succ hq]
  by_cases h0 : q = 0
  · subst h0; simp [CharSpec.baseCnt]
  · rw [if_neg h0]
    have : q + 1 - 1 = (q - 1) + 1 := by omega
    rw [this]; ring

lemma CharSpec.Valid.countPosUpto_zero {c : Char} {sp : CharSpec} (hv : sp.Valid c) (pos : ℕ) :
    sp.countPosUpto pos 0 = 0 := by
  simp [CharSpec.countPosUpto, hv.gpref_zero pos]

lemma CharSpec.Valid.countPosUpto_succ {c : Char} {sp : CharSpec} (hv : sp.Valid c)
    (pos N : ℕ) :
    sp.countPosUpto pos (N + 1) =
      sp.countPosUpto pos N + sp.gcnt pos (N / 1000 ^ pos % 1000) := by
  unfold CharSpec.countPosUpto
  set B := pow1000 pos
  have hBeq : B = 1000 ^ pos := pow1000_eq pos
  have hBpos : 0 < B := by rw [hBeq]; positivity
  set fc := N / (1000 * B)
  set rem := N % (1000 * B)
  set q := rem / B
  set r := rem % B
  have hrem_lt : rem < 1000 * B := Nat.mod_lt N (by positivity)
  have hq_lt : q < 1000 := by
    rw [Nat.div_lt_iff_lt_mul hBpos]; simpa [Nat.mul_comm] using hrem_lt
  have hr_lt : r < B := Nat.mod_lt rem hBpos
  have h1 : N = (1000 * B) * fc + rem := (Nat.div_add_mod N (1000 * B)).symm
  have h2 : rem = B * q + r := (Nat.div_add_mod rem B).symm
  have hN_eq : N = fc * (1000 * B) + q * B + r := by nlinarith
  have hdig : N / 1000 ^ pos % 1000 = q := by
    rw [← hBeq]
    have hdiv : N / B = fc * 1000 + q := by
      have : N = B * (fc * 1000 + q) + r := by linarith
      rw [this, Nat.mul_add_div hBpos, Nat.div_eq_of_lt hr_lt, add_zero]
    rw [hdiv, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hq_lt]
  rw [hdig]
  by_cases hr : r + 1 < B
  · have hrem1 : (N + 1) % (1000 * B) = rem + 1 := by
      have : N + 1 = (1000 * B) * fc + (rem + 1) := by nlinarith
      rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (by nlinarith)]
    have hfc1 : (N + 1) / (1000 * B) = fc := by
      have : N + 1 = (1000 * B) * fc + (rem + 1) := by nlinarith
      rw [this, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt (by nlinarith), add_zero]
    have hq1 : (rem + 1) / B = q := by
      have : rem + 1 = B * q + (r + 1) := by nlinarith
      rw [this, Nat.mul_add_div hBpos, Nat.div_eq_of_lt hr, add_zero]
    have hr1 : (rem + 1) % B = r + 1 := by
      have : rem + 1 = B * q + (r + 1) := by nlinarith
      rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
    dsimp only
    rw [hfc1, hrem1, hq1, hr1]
    ring
  · have hreq : r + 1 = B := by omega
    by_cases hq : q + 1 < 1000
    · have hrem_eq : rem + 1 = B * (q + 1) := by
        calc rem + 1 = B * q + (r + 1) := by omega
        _ = B * q + B := by rw [hreq]
        _ = B * (q + 1) := by ring
      have hrem_lt2 : rem + 1 < 1000 * B := by
        rw [hrem_eq]
        have : B * (q + 1) ≤ B * 999 := Nat.mul_le_mul_left B (by omega)
        nlinarith
      have hrem1 : (N + 1) % (1000 * B) = rem + 1 := by
        have : N + 1 = (1000 * B) * fc + (rem + 1) := by omega
        rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_lt2]
      have hfc1 : (N + 1) / (1000 * B) = fc := by
        have : N + 1 = (1000 * B) * fc + (rem + 1) := by omega
        rw [this, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hrem_lt2, add_zero]
      have hq1 : (rem + 1) / B = q + 1 := by
        rw [hrem_eq, Nat.mul_div_right _ hBpos]
      have hr1 : (rem + 1) % B = 0 := by
        rw [hrem_eq, Nat.mul_mod_right]
      dsimp only
      rw [hfc1, hrem1, hq1, hr1, hv.gpref_succ pos hq_lt]
      calc fc * B * sp.gpref pos 1000 + B * (sp.gpref pos q + sp.gcnt pos q) + 0 * sp.gcnt pos (q + 1)
          = fc * B * sp.gpref pos 1000 + B * sp.gpref pos q + B * sp.gcnt pos q := by ring
        _ = fc * B * sp.gpref pos 1000 + B * sp.gpref pos q + (r + 1) * sp.gcnt pos q := by rw [← hreq]
        _ = fc * B * sp.gpref pos 1000 + B * sp.gpref pos q + r * sp.gcnt pos q + sp.gcnt pos q := by ring
    · have hqeq : q = 999 := by omega
      have hN1 : N + 1 = (1000 * B) * (fc + 1) := by
        calc N + 1 = (1000 * B) * fc + (B * q + (r + 1)) := by omega
        _ = (1000 * B) * fc + (B * 999 + B) := by rw [hqeq, hreq]
        _ = (1000 * B) * (fc + 1) := by ring
      have hfc1 : (N + 1) / (1000 * B) = fc + 1 := by
        rw [hN1, Nat.mul_div_right _ (by positivity)]
      have hrem1 : (N + 1) % (1000 * B) = 0 := by
        rw [hN1, Nat.mul_mod_right]
      dsimp only
      rw [hfc1, hrem1, Nat.zero_div, Nat.zero_mod, hv.gpref_zero pos]
      have hgp : sp.gpref pos 1000 = sp.gpref pos 999 + sp.gcnt pos 999 :=
        hv.gpref_succ pos (q := 999) (by omega)
      change (fc + 1) * B * sp.gpref pos 1000 + B * 0 + 0 * sp.gcnt pos 0 =
        fc * B * sp.gpref pos 1000 + B * sp.gpref pos q + r * sp.gcnt pos q + sp.gcnt pos q
      rw [hqeq]
      calc (fc + 1) * B * sp.gpref pos 1000 + B * 0 + 0 * sp.gcnt pos 0
          = fc * B * sp.gpref pos 1000 + B * sp.gpref pos 1000 := by ring
        _ = fc * B * sp.gpref pos 1000 + B * (sp.gpref pos 999 + sp.gcnt pos 999) := by rw [hgp]
        _ = fc * B * sp.gpref pos 1000 + B * sp.gpref pos 999 + B * sp.gcnt pos 999 := by ring
        _ = fc * B * sp.gpref pos 1000 + B * sp.gpref pos 999 + (r + 1) * sp.gcnt pos 999 := by rw [← hreq]
        _ = fc * B * sp.gpref pos 1000 + B * sp.gpref pos 999 + r * sp.gcnt pos 999 + sp.gcnt pos 999 := by ring

lemma CharSpec.Valid.countPosUpto_eq_sum {c : Char} {sp : CharSpec} (hv : sp.Valid c)
    {pos : ℕ} (hp : pos < 6) (N : ℕ) :
    sp.countPosUpto pos N =
      ∑ k ∈ Finset.range N, (groupWord pos (k / 1000 ^ pos % 1000)).count c := by
  induction N with
  | zero => simp [hv.countPosUpto_zero]
  | succ N ih =>
    rw [hv.countPosUpto_succ pos N, Finset.sum_range_succ, ih]
    rw [hv.gcnt_eq hp (Nat.mod_lt _ (by omega))]

lemma name_count_eq (c : Char) (k : ℕ) :
    (name k).count c =
      (groupWord 0 (k / 1000 ^ 0 % 1000)).count c +
      (groupWord 1 (k / 1000 ^ 1 % 1000)).count c +
      (groupWord 2 (k / 1000 ^ 2 % 1000)).count c +
      (groupWord 3 (k / 1000 ^ 3 % 1000)).count c +
      (groupWord 4 (k / 1000 ^ 4 % 1000)).count c +
      (groupWord 5 (k / 1000 ^ 5 % 1000)).count c := by
  have hd4 : k % 1000 ^ 5 % 1000 ^ 4 = k % 1000 ^ 4 :=
    Nat.mod_mod_of_dvd k (by use 1000; norm_num)
  have hd3 : k % 1000 ^ 4 % 1000 ^ 3 = k % 1000 ^ 3 :=
    Nat.mod_mod_of_dvd k (by use 1000; norm_num)
  have hd2 : k % 1000 ^ 3 % 1000 ^ 2 = k % 1000 ^ 2 :=
    Nat.mod_mod_of_dvd k (by use 1000; norm_num)
  have hd1 : k % 1000 ^ 2 % 1000 ^ 1 = k % 1000 ^ 1 :=
    Nat.mod_mod_of_dvd k (by use 1000; norm_num)
  have hmod : ∀ j, (k % 1000 ^ (j + 1)) / 1000 ^ j % 1000 = k / 1000 ^ j % 1000 := by
    intro j
    have h1 : k % 1000 ^ (j + 1) = k % (1000 ^ j * 1000) := by rw [pow_succ]
    rw [h1, Nat.mod_mul_right_div_self, Nat.mod_mod]
  unfold name
  simp only [spell, List.count_append, List.count_nil, add_zero]
  rw [hd4, hd3, hd2, hd1, hmod 4, hmod 3, hmod 2, hmod 1, hmod 0]
  ring

lemma CharSpec.Valid.cumFast_eq {c : Char} {sp : CharSpec} (hv : sp.Valid c) (n : ℕ) :
    sp.cumFast n = cumulative c n := by
  unfold CharSpec.cumFast cumulative
  dsimp only
  rw [hv.countPosUpto_eq_sum (by omega), hv.countPosUpto_eq_sum (by omega),
      hv.countPosUpto_eq_sum (by omega), hv.countPosUpto_eq_sum (by omega),
      hv.countPosUpto_eq_sum (by omega), hv.countPosUpto_eq_sum (by omega)]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [name_count_eq]

lemma cumulative_mono (c : Char) {a b : ℕ} (h : a ≤ b) :
    cumulative c a ≤ cumulative c b := by
  unfold cumulative
  exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))

lemma cumulative_diff_bounds (c : Char) {lo hi smin smax : ℕ}
    (hbd : ∀ k, lo ≤ k → k ≤ hi → smin ≤ (name k).count c ∧ (name k).count c ≤ smax) :
    (∀ k, lo ≤ k → k ≤ hi →
      cumulative c lo + smin * (k - lo) ≤ cumulative c k ∧
      cumulative c k ≤ cumulative c lo + smax * (k - lo)) ∧
    (∀ k, lo ≤ k → k ≤ hi →
      cumulative c k + smin * (hi - k) ≤ cumulative c hi ∧
      cumulative c hi ≤ cumulative c k + smax * (hi - k)) ∧
    (1 ≤ lo → ∀ k, lo ≤ k → k ≤ hi →
      cumulative c (lo - 1) + smin * (k - lo) ≤ cumulative c (k - 1) ∧
      cumulative c (k - 1) ≤ cumulative c (lo - 1) + smax * (k - lo)) ∧
    (1 ≤ lo → ∀ k, lo ≤ k → k ≤ hi →
      cumulative c (k - 1) + smin * (hi - k) ≤ cumulative c (hi - 1) ∧
      cumulative c (hi - 1) ≤ cumulative c (k - 1) + smax * (hi - k)) := by
  have step : ∀ a b, lo ≤ a + 1 → b ≤ hi → a ≤ b →
      cumulative c a + smin * (b - a) ≤ cumulative c b ∧
      cumulative c b ≤ cumulative c a + smax * (b - a) := by
    intro a b ha hb hab
    induction b with
    | zero =>
      have : a = 0 := by omega
      subst this; simp
    | succ b ih =>
      by_cases hle : a ≤ b
      · obtain ⟨hl, hu⟩ := ih (by omega) hle
        have hstep : cumulative c (b + 1) = cumulative c b + (name (b + 1)).count c := by
          unfold cumulative; rw [Finset.sum_range_succ]
        obtain ⟨h1, h2⟩ := hbd (b + 1) (by omega) hb
        have hsub : b + 1 - a = (b - a) + 1 := by omega
        rw [hstep, hsub]
        constructor <;> nlinarith
      · have : a = b + 1 := by omega
        subst this; simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k hk1 hk2; exact step lo k (by omega) hk2 hk1
  · intro k hk1 hk2; exact step k hi (by omega) (le_refl hi) hk2
  · intro hlo k hk1 hk2
    have := step (lo - 1) (k - 1) (by omega) (by omega) (by omega)
    have hsub : k - 1 - (lo - 1) = k - lo := by omega
    rwa [hsub] at this
  · intro hlo k hk1 hk2
    have := step (k - 1) (hi - 1) (by omega) (by omega) (by omega)
    have hsub : hi - 1 - (k - 1) = hi - k := by omega
    rwa [hsub] at this

def CharSpec.posBounds (sp : CharSpec) (pos lo hi : ℕ) : ℕ × ℕ :=
  let B := pow1000 pos
  if lo / B == hi / B then
    let g := sp.gcnt pos (lo / B % 1000)
    (g, g)
  else
    (0, sp.gMax pos)

def CharSpec.noHitOk (sp : CharSpec) (lo hi : ℕ) : Bool :=
  let cHi := sp.cumFast hi
  let cLo1 := sp.cumFast (lo - 1)
  if cHi < lo then true
  else if hi ≤ cLo1 then true
  else
    let p0 := sp.posBounds 0 lo hi
    let p1 := sp.posBounds 1 lo hi
    let p2 := sp.posBounds 2 lo hi
    let p3 := sp.posBounds 3 lo hi
    let p4 := sp.posBounds 4 lo hi
    let p5 := sp.posBounds 5 lo hi
    let smin := p0.1 + p1.1 + p2.1 + p3.1 + p4.1 + p5.1
    let smax := p0.2 + p1.2 + p2.2 + p3.2 + p4.2 + p5.2
    let w := hi - lo
    let cLo := sp.cumFast lo
    if cLo < lo && cLo + smax * w < hi then true
    else if cHi < hi && cHi < lo + smin * w then true
    else if lo ≤ cLo1 && hi ≤ cLo1 + smin * w then true
    else
      let cHi1 := sp.cumFast (hi - 1)
      hi ≤ cHi1 && lo + smax * w ≤ cHi1

lemma CharSpec.Valid.posBounds_sound {c : Char} {sp : CharSpec} (hv : sp.Valid c)
    {pos lo hi k : ℕ} (hp : pos < 6) (hk1 : lo ≤ k) (hk2 : k ≤ hi) :
    (sp.posBounds pos lo hi).1 ≤ (groupWord pos (k / 1000 ^ pos % 1000)).count c ∧
    (groupWord pos (k / 1000 ^ pos % 1000)).count c ≤ (sp.posBounds pos lo hi).2 := by
  unfold CharSpec.posBounds
  dsimp only
  rw [pow1000_eq pos]
  split_ifs with heq
  · simp only [beq_iff_eq] at heq
    have hd1 : lo / 1000 ^ pos ≤ k / 1000 ^ pos := Nat.div_le_div_right hk1
    have hd2 : k / 1000 ^ pos ≤ hi / 1000 ^ pos := Nat.div_le_div_right hk2
    have hkeq : k / 1000 ^ pos = lo / 1000 ^ pos := by omega
    rw [hkeq, ← hv.gcnt_eq hp (Nat.mod_lt _ (by omega))]
    exact ⟨le_rfl, le_rfl⟩
  · rw [← hv.gcnt_eq hp (Nat.mod_lt _ (by omega))]
    exact ⟨Nat.zero_le _, hv.gcnt_le_gMax pos _ (Nat.mod_lt _ (by omega))⟩

lemma CharSpec.Valid.noHitOk_sound {c : Char} {sp : CharSpec} (hv : sp.Valid c)
    {lo hi : ℕ} (hlo : 1 ≤ lo) (hok : sp.noHitOk lo hi = true) :
    ∀ k, lo ≤ k → k ≤ hi → ¬ letterHit k c := by
  intro k hk1 hk2 hhit
  unfold letterHit at hhit
  unfold CharSpec.noHitOk at hok
  dsimp only at hok
  rw [hv.cumFast_eq, hv.cumFast_eq, hv.cumFast_eq, hv.cumFast_eq] at hok
  by_cases h1 : cumulative c hi < lo
  · have := cumulative_mono c hk2; omega
  rw [if_neg h1] at hok
  by_cases h2 : hi ≤ cumulative c (lo - 1)
  · have := cumulative_mono c (show lo - 1 ≤ k - 1 by omega); omega
  rw [if_neg h2] at hok
  set smin := (sp.posBounds 0 lo hi).1 + (sp.posBounds 1 lo hi).1 + (sp.posBounds 2 lo hi).1 +
    (sp.posBounds 3 lo hi).1 + (sp.posBounds 4 lo hi).1 + (sp.posBounds 5 lo hi).1
  set smax := (sp.posBounds 0 lo hi).2 + (sp.posBounds 1 lo hi).2 + (sp.posBounds 2 lo hi).2 +
    (sp.posBounds 3 lo hi).2 + (sp.posBounds 4 lo hi).2 + (sp.posBounds 5 lo hi).2
  have hbd : ∀ m, lo ≤ m → m ≤ hi → smin ≤ (name m).count c ∧ (name m).count c ≤ smax := by
    intro m hm1 hm2
    rw [name_count_eq]
    have b0 := hv.posBounds_sound (pos := 0) (by omega) hm1 hm2
    have b1 := hv.posBounds_sound (pos := 1) (by omega) hm1 hm2
    have b2 := hv.posBounds_sound (pos := 2) (by omega) hm1 hm2
    have b3 := hv.posBounds_sound (pos := 3) (by omega) hm1 hm2
    have b4 := hv.posBounds_sound (pos := 4) (by omega) hm1 hm2
    have b5 := hv.posBounds_sound (pos := 5) (by omega) hm1 hm2
    dsimp only [smin, smax]
    constructor <;> omega
  obtain ⟨hB1, hB2, hB3, hB4⟩ := cumulative_diff_bounds c hbd
  set d1 := k - lo
  set d2 := hi - k
  have hd_sum : hi - lo = d1 + d2 := by omega
  have hk_eq : k = lo + d1 := by omega
  have hhi_eq : hi = lo + d1 + d2 := by omega
  by_cases hc1 : (decide (cumulative c lo < lo) && decide (cumulative c lo + smax * (hi - lo) < hi)) = true
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc1
    have hku := (hB1 k hk1 hk2).2
    rw [hd_sum] at hc1
    by_cases hlt : d1 + d2 = 0
    · have : k = lo := by omega
      subst this; omega
    · have hmul : (d1 + d2) * cumulative c k < (d1 + d2) * k := by nlinarith
      have : cumulative c k < k := Nat.lt_of_mul_lt_mul_left hmul
      omega
  rw [if_neg hc1] at hok
  by_cases hc2 : (decide (cumulative c hi < hi) && decide (cumulative c hi < lo + smin * (hi - lo))) = true
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc2
    have hkl := (hB2 k hk1 hk2).1
    rw [hd_sum] at hc2
    by_cases hlt : d1 + d2 = 0
    · have : k = hi := by omega
      subst this; omega
    · have hmul : (d1 + d2) * cumulative c k < (d1 + d2) * k := by nlinarith
      have : cumulative c k < k := Nat.lt_of_mul_lt_mul_left hmul
      omega
  rw [if_neg hc2] at hok
  by_cases hc3 : (decide (lo ≤ cumulative c (lo - 1)) && decide (hi ≤ cumulative c (lo - 1) + smin * (hi - lo))) = true
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc3
    have hkl := (hB3 hlo k hk1 hk2).1
    rw [hd_sum] at hc3
    by_cases hlt : d1 + d2 = 0
    · have : k = lo := by omega
      subst this; omega
    · have hpos : 0 < d1 + d2 := by omega
      have hmul : (d1 + d2) * k ≤ (d1 + d2) * cumulative c (k - 1) := by nlinarith
      have : k ≤ cumulative c (k - 1) := Nat.le_of_mul_le_mul_left hmul hpos
      omega
  rw [if_neg hc3] at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  have hku := (hB4 hlo k hk1 hk2).2
  rw [hd_sum] at hok
  by_cases hlt : d1 + d2 = 0
  · have : k = hi := by omega
    subst this; omega
  · have hpos : 0 < d1 + d2 := by omega
    have hmul : (d1 + d2) * k ≤ (d1 + d2) * cumulative c (k - 1) := by nlinarith
    have : k ≤ cumulative c (k - 1) := Nat.le_of_mul_le_mul_left hmul hpos
    omega

def checkCert (sp : CharSpec) (lo hi : ℕ) (hits : List ℕ) : List ℕ → Bool
  | [] => hits.isEmpty && decide (hi < lo)
  | 0 :: rest =>
    match hits with
    | [] => false
    | h :: hs =>
      if h == lo && decide (lo ≤ hi) then checkCert sp (lo + 1) hi hs rest else false
  | (len + 1) :: rest =>
    let endPt := lo + len
    if decide (endPt ≤ hi) && sp.noHitOk lo endPt then
      checkCert sp (endPt + 1) hi hits rest
    else false

lemma checkCert_sound {c : Char} {sp : CharSpec} (hv : sp.Valid c)
    {lo hi : ℕ} {hits steps : List ℕ}
    (hlo : 1 ≤ lo) (hcert : checkCert sp lo hi hits steps = true) :
    ∀ n, lo ≤ n → n ≤ hi → letterHit n c → n ∈ hits := by
  induction steps generalizing lo hits with
  | nil =>
    simp only [checkCert, Bool.and_eq_true, decide_eq_true_eq] at hcert
    intro n hn1 hn2 _; omega
  | cons st rest ih =>
    cases st with
    | zero =>
      cases hits with
      | nil => simp [checkCert] at hcert
      | cons h hs =>
        simp only [checkCert, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcert
        split_ifs at hcert with hc
        intro n hn1 hn2 hhit
        by_cases hne : n = lo
        · subst hne; rw [← hc.1]; exact List.mem_cons_self
        · exact List.mem_cons_of_mem h (ih (by omega) hcert n (by omega) hn2 hhit)
    | succ len =>
      simp only [checkCert, Bool.and_eq_true, decide_eq_true_eq] at hcert
      split_ifs at hcert with hc
      intro n hn1 hn2 hhit
      by_cases hle : n ≤ lo + len
      · exact False.elim (hv.noHitOk_sound hlo hc.2 n hn1 hle hhit)
      · exact ih (by omega) hcert n (by omega) hn2 hhit

def isSubseq : List ℕ → List ℕ → Bool
  | [], _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys =>
    if x == y then isSubseq xs ys else isSubseq (x :: xs) ys

lemma isSubseq_sound {xs ys : List ℕ} (h : isSubseq xs ys = true) :
    ∀ x ∈ xs, x ∈ ys := by
  induction ys generalizing xs with
  | nil =>
    cases xs with
    | nil => intro x hx; exact hx
    | cons _ _ => simp [isSubseq] at h
  | cons y ys ih =>
    cases xs with
    | nil => intro x hx; cases hx
    | cons x xs =>
      simp only [isSubseq, beq_iff_eq] at h
      split_ifs at h with hxy
      · intro z hz
        cases hz with
        | head => rw [hxy]; exact List.mem_cons_self
        | tail _ hmem => exact List.mem_cons_of_mem y (ih h z hmem)
      · intro z hz
        exact List.mem_cons_of_mem y (ih h z hz)

def checkStrictlySorted : List ℕ → Bool
  | [] => true
  | [_] => true
  | x :: y :: rest => if x < y then checkStrictlySorted (y :: rest) else false

lemma checkStrictlySorted_pairwise {l : List ℕ} (h : checkStrictlySorted l = true) :
    l.Pairwise (· < ·) := by
  match l with
  | [] => exact List.Pairwise.nil
  | [_] => exact List.pairwise_singleton _ _
  | x :: y :: rest =>
    simp only [checkStrictlySorted] at h
    split_ifs at h with hxy
    have ih := checkStrictlySorted_pairwise h
    refine List.pairwise_cons.mpr ⟨?_, ih⟩
    intro z hz
    cases hz with
    | head => exact hxy
    | tail _ hmem => exact lt_trans hxy (List.rel_of_pairwise_cons ih hmem)

def spec_a : CharSpec where
  sCnt := fun _ => 0
  tCnt := fun _ => 0
  hCnt := 0
  scCnt := fun
  | 1 => 1
  | 5 => 1
  | _ => 0
  uSum := fun _ => 0
  u20Sum := fun _ => 0
  tSum := fun _ => 0
  mS10 := 0
  mS20 := 0
  mT := 0

lemma valid_a : spec_a.Valid 'a' := CharSpec.valid_of_bool (by decide)

def spec_b : CharSpec where
  sCnt := fun _ => 0
  tCnt := fun _ => 0
  hCnt := 0
  scCnt := fun
  | 3 => 1
  | _ => 0
  uSum := fun _ => 0
  u20Sum := fun _ => 0
  tSum := fun _ => 0
  mS10 := 0
  mS20 := 0
  mT := 0

lemma valid_b : spec_b.Valid 'b' := CharSpec.valid_of_bool (by decide)

def spec_c : CharSpec where
  sCnt := fun _ => 0
  tCnt := fun _ => 0
  hCnt := 0
  scCnt := fun _ => 0
  uSum := fun _ => 0
  u20Sum := fun _ => 0
  tSum := fun _ => 0
  mS10 := 0
  mS20 := 0
  mT := 0

lemma valid_c : spec_c.Valid 'c' := CharSpec.valid_of_bool (by decide)

def spec_d : CharSpec where
  sCnt := fun _ => 0
  tCnt := fun _ => 0
  hCnt := 2
  scCnt := fun
  | 1 => 1
  | 5 => 1
  | _ => 0
  uSum := fun _ => 0
  u20Sum := fun _ => 0
  tSum := fun _ => 0
  mS10 := 0
  mS20 := 0
  mT := 0

lemma valid_d : spec_d.Valid 'd' := CharSpec.valid_of_bool (by decide)

def spec_e : CharSpec where
  sCnt := fun
  | 1 => 1
  | 3 => 2
  | 5 => 1
  | 7 => 2
  | 8 => 1
  | 9 => 1
  | 10 => 1
  | 11 => 3
  | 12 => 2
  | 13 => 2
  | 14 => 2
  | 15 => 2
  | 16 => 2
  | 17 => 4
  | 18 => 3
  | 19 => 3
  | _ => 0
  tCnt := fun
  | 2 => 1
  | 7 => 2
  | 8 => 1
  | 9 => 1
  | _ => 0
  hCnt := 1
  scCnt := fun _ => 0
  uSum := fun
  | 2 => 1
  | 3 => 1
  | 4 => 3
  | 5 => 3
  | 6 => 4
  | 7 => 4
  | 8 => 6
  | 9 => 7
  | 10 => 8
  | _ => 0
  u20Sum := fun
  | 2 => 1
  | 3 => 1
  | 4 => 3
  | 5 => 3
  | 6 => 4
  | 7 => 4
  | 8 => 6
  | 9 => 7
  | 10 => 8
  | 11 => 9
  | 12 => 12
  | 13 => 14
  | 14 => 16
  | 15 => 18
  | 16 => 20
  | 17 => 22
  | 18 => 26
  | 19 => 29
  | 20 => 32
  | _ => 0
  tSum := fun
  | 3 => 1
  | 4 => 1
  | 5 => 1
  | 6 => 1
  | 7 => 1
  | 8 => 3
  | 9 => 4
  | 10 => 5
  | _ => 0
  mS10 := 2
  mS20 := 4
  mT := 2

lemma valid_e : spec_e.Valid 'e' := CharSpec.valid_of_bool (by decide)

def spec_f : CharSpec where
  sCnt := fun
  | 4 => 1
  | 5 => 1
  | 14 => 1
  | 15 => 2
  | _ => 0
  tCnt := fun
  | 4 => 1
  | 5 => 2
  | _ => 0
  hCnt := 0
  scCnt := fun _ => 0
  uSum := fun
  | 5 => 1
  | 6 => 2
  | 7 => 2
  | 8 => 2
  | 9 => 2
  | 10 => 2
  | _ => 0
  u20Sum := fun
  | 5 => 1
  | 6 => 2
  | 7 => 2
  | 8 => 2
  | 9 => 2
  | 10 => 2
  | 11 => 2
  | 12 => 2
  | 13 => 2
  | 14 => 2
  | 15 => 3
  | 16 => 5
  | 17 => 5
  | 18 => 5
  | 19 => 5
  | 20 => 5
  | _ => 0
  tSum := fun
  | 5 => 1
  | 6 => 3
  | 7 => 3
  | 8 => 3
  | 9 => 3
  | 10 => 3
  | _ => 0
  mS10 := 1
  mS20 := 2
  mT := 2

lemma valid_f : spec_f.Valid 'f' := CharSpec.valid_of_bool (by decide)

def spec_g : CharSpec where
  sCnt := fun
  | 8 => 1
  | 18 => 1
  | _ => 0
  tCnt := fun
  | 8 => 1
  | _ => 0
  hCnt := 0
  scCnt := fun _ => 0
  uSum := fun
  | 9 => 1
  | 10 => 1
  | _ => 0
  u20Sum := fun
  | 9 => 1
  | 10 => 1
  | 11 => 1
  | 12 => 1
  | 13 => 1
  | 14 => 1
  | 15 => 1
  | 16 => 1
  | 17 => 1
  | 18 => 1
  | 19 => 2
  | 20 => 2
  | _ => 0
  tSum := fun
  | 9 => 1
  | 10 => 1
  | _ => 0
  mS10 := 1
  mS20 := 1
  mT := 1

lemma valid_g : spec_g.Valid 'g' := CharSpec.valid_of_bool (by decide)

def spec_h : CharSpec where
  sCnt := fun
  | 3 => 1
  | 8 => 1
  | 13 => 1
  | 18 => 1
  | _ => 0
  tCnt := fun
  | 3 => 1
  | 8 => 1
  | _ => 0
  hCnt := 1
  scCnt := fun
  | 1 => 1
  | _ => 0
  uSum := fun
  | 4 => 1
  | 5 => 1
  | 6 => 1
  | 7 => 1
  | 8 => 1
  | 9 => 2
  | 10 => 2
  | _ => 0
  u20Sum := fun
  | 4 => 1
  | 5 => 1
  | 6 => 1
  | 7 => 1
  | 8 => 1
  | 9 => 2
  | 10 => 2
  | 11 => 2
  | 12 => 2
  | 13 => 2
  | 14 => 3
  | 15 => 3
  | 16 => 3
  | 17 => 3
  | 18 => 3
  | 19 => 4
  | 20 => 4
  | _ => 0
  tSum := fun
  | 4 => 1
  | 5 => 1
  | 6 => 1
  | 7 => 1
  | 8 => 1
  | 9 => 2
  | 10 => 2
  | _ => 0
  mS10 := 1
  mS20 := 1
  mT := 1

lemma valid_h : spec_h.Valid 'h' := CharSpec.valid_of_bool (by decide)

def spec_i : CharSpec where
  sCnt := fun
  | 5 => 1
  | 6 => 1
  | 8 => 1
  | 9 => 1
  | 13 => 1
  | 15 => 1
  | 16 => 1
  | 18 => 1
  | 19 => 1
  | _ => 0
  tCnt := fun
  | 3 => 1
  | 5 => 1
  | 6 => 1
  | 8 => 1
  | 9 => 1
  | _ => 0
  hCnt := 0
  scCnt := fun
  | 2 => 2
  | 3 => 2
  | 4 => 2
  | 5 => 2
  | _ => 0
  uSum := fun
  | 6 => 1
  | 7 => 2
  | 8 => 2
  | 9 => 3
  | 10 => 4
  | _ => 0
  u20Sum := fun
  | 6 => 1
  | 7 => 2
  | 8 => 2
  | 9 => 3
  | 10 => 4
  | 11 => 4
  | 12 => 4
  | 13 => 4
  | 14 => 5
  | 15 => 5
  | 16 => 6
  | 17 => 7
  | 18 => 7
  | 19 => 8
  | 20 => 9
  | _ => 0
  tSum := fun
  | 4 => 1
  | 5 => 1
  | 6 => 2
  | 7 => 3
  | 8 => 3
  | 9 => 4
  | 10 => 5
  | _ => 0
  mS10 := 1
  mS20 := 1
  mT := 1

lemma valid_i : spec_i.Valid 'i' := CharSpec.valid_of_bool (by decide)

def spec_j : CharSpec where
  sCnt := fun _ => 0
  tCnt := fun _ => 0
  hCnt := 0
  scCnt := fun _ => 0
  uSum := fun _ => 0
  u20Sum := fun _ => 0
  tSum := fun _ => 0
  mS10 := 0
  mS20 := 0
  mT := 0

lemma valid_j : spec_j.Valid 'j' := CharSpec.valid_of_bool (by decide)

def spec_k : CharSpec where
  sCnt := fun _ => 0
  tCnt := fun _ => 0
  hCnt := 0
  scCnt := fun _ => 0
  uSum := fun _ => 0
  u20Sum := fun _ => 0
  tSum := fun _ => 0
  mS10 := 0
  mS20 := 0
  mT := 0

lemma valid_k : spec_k.Valid 'k' := CharSpec.valid_of_bool (by decide)

def spec_l : CharSpec where
  sCnt := fun
  | 11 => 1
  | 12 => 1
  | _ => 0
  tCnt := fun _ => 0
  hCnt := 0
  scCnt := fun
  | 2 => 2
  | 3 => 2
  | 4 => 2
  | 5 => 2
  | _ => 0
  uSum := fun _ => 0
  u20Sum := fun
  | 12 => 1
  | 13 => 2
  | 14 => 2
  | 15 => 2
  | 16 => 2
  | 17 => 2
  | 18 => 2
  | 19 => 2
  | 20 => 2
  | _ => 0
  tSum := fun _ => 0
  mS10 := 0
  mS20 := 1
  mT := 0

lemma valid_l : spec_l.Valid 'l' := CharSpec.valid_of_bool (by decide)

def spec_m : CharSpec where
  sCnt := fun _ => 0
  tCnt := fun _ => 0
  hCnt := 0
  scCnt := fun
  | 2 => 1
  | _ => 0
  uSum := fun _ => 0
  u20Sum := fun _ => 0
  tSum := fun _ => 0
  mS10 := 0
  mS20 := 0
  mT := 0

lemma valid_m : spec_m.Valid 'm' := CharSpec.valid_of_bool (by decide)

def spec_n : CharSpec where
  sCnt := fun
  | 1 => 1
  | 7 => 1
  | 9 => 2
  | 10 => 1
  | 11 => 1
  | 13 => 1
  | 14 => 1
  | 15 => 1
  | 16 => 1
  | 17 => 2
  | 18 => 1
  | 19 => 3
  | _ => 0
  tCnt := fun
  | 2 => 1
  | 7 => 1
  | 9 => 2
  | _ => 0
  hCnt := 1
  scCnt := fun
  | 1 => 1
  | 2 => 1
  | 3 => 1
  | 4 => 1
  | 5 => 1
  | _ => 0
  uSum := fun
  | 2 => 1
  | 3 => 1
  | 4 => 1
  | 5 => 1
  | 6 => 1
  | 7 => 1
  | 8 => 2
  | 9 => 2
  | 10 => 4
  | _ => 0
  u20Sum := fun
  | 2 => 1
  | 3 => 1
  | 4 => 1
  | 5 => 1
  | 6 => 1
  | 7 => 1
  | 8 => 2
  | 9 => 2
  | 10 => 4
  | 11 => 5
  | 12 => 6
  | 13 => 6
  | 14 => 7
  | 15 => 8
  | 16 => 9
  | 17 => 10
  | 18 => 12
  | 19 => 13
  | 20 => 16
  | _ => 0
  tSum := fun
  | 3 => 1
  | 4 => 1
  | 5 => 1
  | 6 => 1
  | 7 => 1
  | 8 => 2
  | 9 => 2
  | 10 => 4
  | _ => 0
  mS10 := 2
  mS20 := 3
  mT := 2

lemma valid_n : spec_n.Valid 'n' := CharSpec.valid_of_bool (by decide)

def spec_o : CharSpec where
  sCnt := fun
  | 1 => 1
  | 2 => 1
  | 4 => 1
  | 14 => 1
  | _ => 0
  tCnt := fun
  | 4 => 1
  | _ => 0
  hCnt := 0
  scCnt := fun
  | 1 => 1
  | 2 => 1
  | 3 => 1
  | 4 => 1
  | 5 => 1
  | _ => 0
  uSum := fun
  | 2 => 1
  | 3 => 2
  | 4 => 2
  | 5 => 3
  | 6 => 3
  | 7 => 3
  | 8 => 3
  | 9 => 3
  | 10 => 3
  | _ => 0
  u20Sum := fun
  | 2 => 1
  | 3 => 2
  | 4 => 2
  | 5 => 3
  | 6 => 3
  | 7 => 3
  | 8 => 3
  | 9 => 3
  | 10 => 3
  | 11 => 3
  | 12 => 3
  | 13 => 3
  | 14 => 3
  | 15 => 4
  | 16 => 4
  | 17 => 4
  | 18 => 4
  | 19 => 4
  | 20 => 4
  | _ => 0
  tSum := fun
  | 5 => 1
  | 6 => 1
  | 7 => 1
  | 8 => 1
  | 9 => 1
  | 10 => 1
  | _ => 0
  mS10 := 1
  mS20 := 1
  mT := 1

lemma valid_o : spec_o.Valid 'o' := CharSpec.valid_of_bool (by decide)

def spec_p : CharSpec where
  sCnt := fun _ => 0
  tCnt := fun _ => 0
  hCnt := 0
  scCnt := fun _ => 0
  uSum := fun _ => 0
  u20Sum := fun _ => 0
  tSum := fun _ => 0
  mS10 := 0
  mS20 := 0
  mT := 0

lemma valid_p : spec_p.Valid 'p' := CharSpec.valid_of_bool (by decide)

def spec_q : CharSpec where
  sCnt := fun _ => 0
  tCnt := fun _ => 0
  hCnt := 0
  scCnt := fun
  | 5 => 1
  | _ => 0
  uSum := fun _ => 0
  u20Sum := fun _ => 0
  tSum := fun _ => 0
  mS10 := 0
  mS20 := 0
  mT := 0

lemma valid_q : spec_q.Valid 'q' := CharSpec.valid_of_bool (by decide)

def spec_r : CharSpec where
  sCnt := fun
  | 3 => 1
  | 4 => 1
  | 13 => 1
  | 14 => 1
  | _ => 0
  tCnt := fun
  | 3 => 1
  | 4 => 1
  | _ => 0
  hCnt := 1
  scCnt := fun
  | 4 => 1
  | 5 => 1
  | _ => 0
  uSum := fun
  | 4 => 1
  | 5 => 2
  | 6 => 2
  | 7 => 2
  | 8 => 2
  | 9 => 2
  | 10 => 2
  | _ => 0
  u20Sum := fun
  | 4 => 1
  | 5 => 2
  | 6 => 2
  | 7 => 2
  | 8 => 2
  | 9 => 2
  | 10 => 2
  | 11 => 2
  | 12 => 2
  | 13 => 2
  | 14 => 3
  | 15 => 4
  | 16 => 4
  | 17 => 4
  | 18 => 4
  | 19 => 4
  | 20 => 4
  | _ => 0
  tSum := fun
  | 4 => 1
  | 5 => 2
  | 6 => 2
  | 7 => 2
  | 8 => 2
  | 9 => 2
  | 10 => 2
  | _ => 0
  mS10 := 1
  mS20 := 1
  mT := 1

lemma valid_r : spec_r.Valid 'r' := CharSpec.valid_of_bool (by decide)

def spec_s : CharSpec where
  sCnt := fun
  | 6 => 1
  | 7 => 1
  | 16 => 1
  | 17 => 1
  | _ => 0
  tCnt := fun
  | 6 => 1
  | 7 => 1
  | _ => 0
  hCnt := 0
  scCnt := fun
  | 1 => 1
  | _ => 0
  uSum := fun
  | 7 => 1
  | 8 => 2
  | 9 => 2
  | 10 => 2
  | _ => 0
  u20Sum := fun
  | 7 => 1
  | 8 => 2
  | 9 => 2
  | 10 => 2
  | 11 => 2
  | 12 => 2
  | 13 => 2
  | 14 => 2
  | 15 => 2
  | 16 => 2
  | 17 => 3
  | 18 => 4
  | 19 => 4
  | 20 => 4
  | _ => 0
  tSum := fun
  | 7 => 1
  | 8 => 2
  | 9 => 2
  | 10 => 2
  | _ => 0
  mS10 := 1
  mS20 := 1
  mT := 1

lemma valid_s : spec_s.Valid 's' := CharSpec.valid_of_bool (by decide)

def spec_t : CharSpec where
  sCnt := fun
  | 2 => 1
  | 3 => 1
  | 8 => 1
  | 10 => 1
  | 12 => 1
  | 13 => 2
  | 14 => 1
  | 15 => 1
  | 16 => 1
  | 17 => 1
  | 18 => 1
  | 19 => 1
  | _ => 0
  tCnt := fun
  | 2 => 2
  | 3 => 2
  | 4 => 1
  | 5 => 1
  | 6 => 1
  | 7 => 1
  | 8 => 1
  | 9 => 1
  | _ => 0
  hCnt := 0
  scCnt := fun
  | 1 => 1
  | 4 => 1
  | _ => 0
  uSum := fun
  | 3 => 1
  | 4 => 2
  | 5 => 2
  | 6 => 2
  | 7 => 2
  | 8 => 2
  | 9 => 3
  | 10 => 3
  | _ => 0
  u20Sum := fun
  | 3 => 1
  | 4 => 2
  | 5 => 2
  | 6 => 2
  | 7 => 2
  | 8 => 2
  | 9 => 3
  | 10 => 3
  | 11 => 4
  | 12 => 4
  | 13 => 5
  | 14 => 7
  | 15 => 8
  | 16 => 9
  | 17 => 10
  | 18 => 11
  | 19 => 12
  | 20 => 13
  | _ => 0
  tSum := fun
  | 3 => 2
  | 4 => 4
  | 5 => 5
  | 6 => 6
  | 7 => 7
  | 8 => 8
  | 9 => 9
  | 10 => 10
  | _ => 0
  mS10 := 1
  mS20 := 2
  mT := 2

lemma valid_t : spec_t.Valid 't' := CharSpec.valid_of_bool (by decide)

def spec_u : CharSpec where
  sCnt := fun
  | 4 => 1
  | 14 => 1
  | _ => 0
  tCnt := fun _ => 0
  hCnt := 1
  scCnt := fun
  | 1 => 1
  | 5 => 1
  | _ => 0
  uSum := fun
  | 5 => 1
  | 6 => 1
  | 7 => 1
  | 8 => 1
  | 9 => 1
  | 10 => 1
  | _ => 0
  u20Sum := fun
  | 5 => 1
  | 6 => 1
  | 7 => 1
  | 8 => 1
  | 9 => 1
  | 10 => 1
  | 11 => 1
  | 12 => 1
  | 13 => 1
  | 14 => 1
  | 15 => 2
  | 16 => 2
  | 17 => 2
  | 18 => 2
  | 19 => 2
  | 20 => 2
  | _ => 0
  tSum := fun _ => 0
  mS10 := 1
  mS20 := 1
  mT := 0

lemma valid_u : spec_u.Valid 'u' := CharSpec.valid_of_bool (by decide)

def spec_v : CharSpec where
  sCnt := fun
  | 5 => 1
  | 7 => 1
  | 11 => 1
  | 12 => 1
  | 17 => 1
  | _ => 0
  tCnt := fun
  | 7 => 1
  | _ => 0
  hCnt := 0
  scCnt := fun _ => 0
  uSum := fun
  | 6 => 1
  | 7 => 1
  | 8 => 2
  | 9 => 2
  | 10 => 2
  | _ => 0
  u20Sum := fun
  | 6 => 1
  | 7 => 1
  | 8 => 2
  | 9 => 2
  | 10 => 2
  | 11 => 2
  | 12 => 3
  | 13 => 4
  | 14 => 4
  | 15 => 4
  | 16 => 4
  | 17 => 4
  | 18 => 5
  | 19 => 5
  | 20 => 5
  | _ => 0
  tSum := fun
  | 8 => 1
  | 9 => 1
  | 10 => 1
  | _ => 0
  mS10 := 1
  mS20 := 1
  mT := 1

lemma valid_v : spec_v.Valid 'v' := CharSpec.valid_of_bool (by decide)

def spec_w : CharSpec where
  sCnt := fun
  | 2 => 1
  | 12 => 1
  | _ => 0
  tCnt := fun
  | 2 => 1
  | _ => 0
  hCnt := 0
  scCnt := fun _ => 0
  uSum := fun
  | 3 => 1
  | 4 => 1
  | 5 => 1
  | 6 => 1
  | 7 => 1
  | 8 => 1
  | 9 => 1
  | 10 => 1
  | _ => 0
  u20Sum := fun
  | 3 => 1
  | 4 => 1
  | 5 => 1
  | 6 => 1
  | 7 => 1
  | 8 => 1
  | 9 => 1
  | 10 => 1
  | 11 => 1
  | 12 => 1
  | 13 => 2
  | 14 => 2
  | 15 => 2
  | 16 => 2
  | 17 => 2
  | 18 => 2
  | 19 => 2
  | 20 => 2
  | _ => 0
  tSum := fun
  | 3 => 1
  | 4 => 1
  | 5 => 1
  | 6 => 1
  | 7 => 1
  | 8 => 1
  | 9 => 1
  | 10 => 1
  | _ => 0
  mS10 := 1
  mS20 := 1
  mT := 1

lemma valid_w : spec_w.Valid 'w' := CharSpec.valid_of_bool (by decide)

def spec_x : CharSpec where
  sCnt := fun
  | 6 => 1
  | 16 => 1
  | _ => 0
  tCnt := fun
  | 6 => 1
  | _ => 0
  hCnt := 0
  scCnt := fun _ => 0
  uSum := fun
  | 7 => 1
  | 8 => 1
  | 9 => 1
  | 10 => 1
  | _ => 0
  u20Sum := fun
  | 7 => 1
  | 8 => 1
  | 9 => 1
  | 10 => 1
  | 11 => 1
  | 12 => 1
  | 13 => 1
  | 14 => 1
  | 15 => 1
  | 16 => 1
  | 17 => 2
  | 18 => 2
  | 19 => 2
  | 20 => 2
  | _ => 0
  tSum := fun
  | 7 => 1
  | 8 => 1
  | 9 => 1
  | 10 => 1
  | _ => 0
  mS10 := 1
  mS20 := 1
  mT := 1

lemma valid_x : spec_x.Valid 'x' := CharSpec.valid_of_bool (by decide)

def spec_y : CharSpec where
  sCnt := fun _ => 0
  tCnt := fun
  | 2 => 1
  | 3 => 1
  | 4 => 1
  | 5 => 1
  | 6 => 1
  | 7 => 1
  | 8 => 1
  | 9 => 1
  | _ => 0
  hCnt := 0
  scCnt := fun _ => 0
  uSum := fun _ => 0
  u20Sum := fun _ => 0
  tSum := fun
  | 3 => 1
  | 4 => 2
  | 5 => 3
  | 6 => 4
  | 7 => 5
  | 8 => 6
  | 9 => 7
  | 10 => 8
  | _ => 0
  mS10 := 0
  mS20 := 0
  mT := 1

lemma valid_y : spec_y.Valid 'y' := CharSpec.valid_of_bool (by decide)

def spec_z : CharSpec where
  sCnt := fun _ => 0
  tCnt := fun _ => 0
  hCnt := 0
  scCnt := fun _ => 0
  uSum := fun _ => 0
  u20Sum := fun _ => 0
  tSum := fun _ => 0
  mS10 := 0
  mS20 := 0
  mT := 0

lemma valid_z : spec_z.Valid 'z' := CharSpec.valid_of_bool (by decide)

def specOfChar : Char → CharSpec
  | 'a' => spec_a
  | 'b' => spec_b
  | 'c' => spec_c
  | 'd' => spec_d
  | 'e' => spec_e
  | 'f' => spec_f
  | 'g' => spec_g
  | 'h' => spec_h
  | 'i' => spec_i
  | 'j' => spec_j
  | 'k' => spec_k
  | 'l' => spec_l
  | 'm' => spec_m
  | 'n' => spec_n
  | 'o' => spec_o
  | 'p' => spec_p
  | 'q' => spec_q
  | 'r' => spec_r
  | 's' => spec_s
  | 't' => spec_t
  | 'u' => spec_u
  | 'v' => spec_v
  | 'w' => spec_w
  | 'x' => spec_x
  | 'y' => spec_y
  | 'z' => spec_z
  | _ => spec_a

lemma specOfChar_valid {c : Char} (hc : c ∈ alphabet) : (specOfChar c).Valid c := by
  simp only [alphabet, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact valid_a
  · exact valid_b
  · exact valid_c
  · exact valid_d
  · exact valid_e
  · exact valid_f
  · exact valid_g
  · exact valid_h
  · exact valid_i
  · exact valid_j
  · exact valid_k
  · exact valid_l
  · exact valid_m
  · exact valid_n
  · exact valid_o
  · exact valid_p
  · exact valid_q
  · exact valid_r
  · exact valid_s
  · exact valid_t
  · exact valid_u
  · exact valid_v
  · exact valid_w
  · exact valid_x
  · exact valid_y
  · exact valid_z

set_option maxRecDepth 20000 in
def hitWitnesses : List (ℕ × Char) :=
[
  (1, 'e'), (2, 'o'), (3, 'e'), (11, 'e'), (23, 't'),
  (24, 't'), (29, 'n'), (31, 'n'), (108, 'n'), (109, 'n'),
  (198, 'd'), (199, 'd'), (240, 'r'), (241, 'r'), (243, 'h'),
  (244, 'h'), (245, 'h'), (246, 'h'), (247, 'h'), (248, 'h'),
  (249, 'o'), (250, 'o'), (251, 'o'), (453, 'u'), (454, 'u'),
  (559, 'i'), (1174, 'o'), (1716, 's'), (5556, 'f'), (5557, 'f'),
  (6956, 'f'), (6957, 'f'), (15756, 'f'), (17155, 'f'), (24998, 'y'),
  (24999, 'y'), (43568, 'f'), (43569, 'f'), (735759, 'v'), (1105805, 'v'),
  (1105806, 'v'), (1105807, 'v'), (1107784, 'v'), (1107785, 'v'), (1584503, 'v'),
  (1584504, 'v'), (1707940, 'v'), (1707941, 'v'), (1921566, 'l'), (1921567, 'l'),
  (2217709, 'v'), (2217710, 'v'), (2568701, 'v'), (2568702, 'v'), (3541279, 'v'),
  (3541280, 'v'), (3541281, 'v'), (3541282, 'v'), (3541283, 'v'), (3541284, 'v'),
  (3541285, 'v'), (4512596, 'v'), (4512597, 'v'), (28263827, 'w'), (28263828, 'w'),
  (242463827, 'w'), (242463828, 'w'), (528263827, 'w'), (528263828, 'w'), (2222222222, 'w'),
  (6666666666, 'x'), (8888888888, 'g'), (9486799989, 'g'), (9486799990, 'g'), (9486799991, 'g'),
  (9486799992, 'g'), (9486799993, 'g'), (9486799994, 'g'), (9486799995, 'g'), (9486799996, 'g'),
  (9486799997, 'g'), (9486799998, 'g'), (9498399989, 'g'), (9498399990, 'g'), (9498399991, 'g'),
  (9498399992, 'g'), (9498399993, 'g'), (9498399994, 'g'), (9498399995, 'g'), (9498399996, 'g'),
  (9498399997, 'g'), (9498399998, 'g'), (9628399986, 'x'), (9628399987, 'x'), (9628399988, 'x'),
  (9628399989, 'x'), (9628399990, 'x'), (9628399991, 'x'), (9628399992, 'x'), (9628399993, 'x'),
  (9628399994, 'x'), (9628399995, 'x'), (9628399996, 'x'), (9882536171, 'g'), (9882536172, 'g'),
  (9986799989, 'g'), (9986799990, 'g'), (9986799991, 'g'), (9986799992, 'g'), (9986799993, 'g'),
  (9986799994, 'g'), (9986799995, 'g'), (9986799996, 'g'), (9986799997, 'g'), (9986799998, 'g'),
  (9998399989, 'g'), (9998399990, 'g'), (9998399991, 'g'), (9998399992, 'g'), (9998399993, 'g'),
  (9998399994, 'g'), (9998399995, 'g'), (9998399996, 'g'), (9998399997, 'g'), (9998399998, 'g'),
  (10028263827, 'w'), (10028263828, 'w'), (10242463827, 'w'), (10242463828, 'w'), (10528263827, 'w'),
  (10528263828, 'w'), (12222222222, 'w'), (16666666666, 'x'), (18888888888, 'g'), (19486799989, 'g'),
  (19486799990, 'g'), (19486799991, 'g'), (19486799992, 'g'), (19486799993, 'g'), (19486799994, 'g'),
  (19486799995, 'g'), (19486799996, 'g'), (19486799997, 'g'), (19486799998, 'g'), (19498399989, 'g'),
  (19498399990, 'g'), (19498399991, 'g'), (19498399992, 'g'), (19498399993, 'g'), (19498399994, 'g'),
  (19498399995, 'g'), (19498399996, 'g'), (19498399997, 'g'), (19498399998, 'g'), (19628399986, 'x'),
  (19628399987, 'x'), (19628399988, 'x'), (19628399989, 'x'), (19628399990, 'x'), (19628399991, 'x'),
  (19628399992, 'x'), (19628399993, 'x'), (19628399994, 'x'), (19628399995, 'x'), (19628399996, 'x'),
  (19882536171, 'g'), (19882536172, 'g'), (19986799989, 'g'), (19986799990, 'g'), (19986799991, 'g'),
  (19986799992, 'g'), (19986799993, 'g'), (19986799994, 'g'), (19986799995, 'g'), (19986799996, 'g'),
  (19986799997, 'g'), (19986799998, 'g'), (19998399989, 'g'), (19998399990, 'g'), (19998399991, 'g'),
  (19998399992, 'g'), (19998399993, 'g'), (19998399994, 'g'), (19998399995, 'g'), (19998399996, 'g'),
  (19998399997, 'g'), (19998399998, 'g'), (26666666666, 'x'), (28888888888, 'g'), (29486799989, 'g'),
  (29486799990, 'g'), (29486799991, 'g'), (29486799992, 'g'), (29486799993, 'g'), (29486799994, 'g'),
  (29486799995, 'g'), (29486799996, 'g'), (29486799997, 'g'), (29486799998, 'g'), (29498399989, 'g'),
  (29498399990, 'g'), (29498399991, 'g'), (29498399992, 'g'), (29498399993, 'g'), (29498399994, 'g'),
  (29498399995, 'g'), (29498399996, 'g'), (29498399997, 'g'), (29498399998, 'g'), (29628399986, 'x'),
  (29628399987, 'x'), (29628399988, 'x'), (29628399989, 'x'), (29628399990, 'x'), (29628399991, 'x'),
  (29628399992, 'x'), (29628399993, 'x'), (29628399994, 'x'), (29628399995, 'x'), (29628399996, 'x'),
  (29882536171, 'g'), (29882536172, 'g'), (29986799989, 'g'), (29986799990, 'g'), (29986799991, 'g'),
  (29986799992, 'g'), (29986799993, 'g'), (29986799994, 'g'), (29986799995, 'g'), (29986799996, 'g'),
  (29986799997, 'g'), (29986799998, 'g'), (29998399989, 'g'), (29998399990, 'g'), (29998399991, 'g'),
  (29998399992, 'g'), (29998399993, 'g'), (29998399994, 'g'), (29998399995, 'g'), (29998399996, 'g'),
  (29998399997, 'g'), (29998399998, 'g'), (36666666666, 'x'), (38888888888, 'g'), (39486799989, 'g'),
  (39486799990, 'g'), (39486799991, 'g'), (39486799992, 'g'), (39486799993, 'g'), (39486799994, 'g'),
  (39486799995, 'g'), (39486799996, 'g'), (39486799997, 'g'), (39486799998, 'g'), (39498399989, 'g'),
  (39498399990, 'g'), (39498399991, 'g'), (39498399992, 'g'), (39498399993, 'g'), (39498399994, 'g'),
  (39498399995, 'g'), (39498399996, 'g'), (39498399997, 'g'), (39498399998, 'g'), (39628399986, 'x'),
  (39628399987, 'x'), (39628399988, 'x'), (39628399989, 'x'), (39628399990, 'x'), (39628399991, 'x'),
  (39628399992, 'x'), (39628399993, 'x'), (39628399994, 'x'), (39628399995, 'x'), (39628399996, 'x'),
  (39882536171, 'g'), (39882536172, 'g'), (39986799989, 'g'), (39986799990, 'g'), (39986799991, 'g'),
  (39986799992, 'g'), (39986799993, 'g'), (39986799994, 'g'), (39986799995, 'g'), (39986799996, 'g'),
  (39986799997, 'g'), (39986799998, 'g'), (39998399989, 'g'), (39998399990, 'g'), (39998399991, 'g'),
  (39998399992, 'g'), (39998399993, 'g'), (39998399994, 'g'), (39998399995, 'g'), (39998399996, 'g'),
  (39998399997, 'g'), (39998399998, 'g'), (46666666666, 'x'), (48888888888, 'g'), (49486799989, 'g'),
  (49486799990, 'g'), (49486799991, 'g'), (49486799992, 'g'), (49486799993, 'g'), (49486799994, 'g'),
  (49486799995, 'g'), (49486799996, 'g'), (49486799997, 'g'), (49486799998, 'g'), (49498399989, 'g'),
  (49498399990, 'g'), (49498399991, 'g'), (49498399992, 'g'), (49498399993, 'g'), (49498399994, 'g'),
  (49498399995, 'g'), (49498399996, 'g'), (49498399997, 'g'), (49498399998, 'g'), (49628399986, 'x'),
  (49628399987, 'x'), (49628399988, 'x'), (49628399989, 'x'), (49628399990, 'x'), (49628399991, 'x'),
  (49628399992, 'x'), (49628399993, 'x'), (49628399994, 'x'), (49628399995, 'x'), (49628399996, 'x'),
  (49882536171, 'g'), (49882536172, 'g'), (49986799989, 'g'), (49986799990, 'g'), (49986799991, 'g'),
  (49986799992, 'g'), (49986799993, 'g'), (49986799994, 'g'), (49986799995, 'g'), (49986799996, 'g'),
  (49986799997, 'g'), (49986799998, 'g'), (49998399989, 'g'), (49998399990, 'g'), (49998399991, 'g'),
  (49998399992, 'g'), (49998399993, 'g'), (49998399994, 'g'), (49998399995, 'g'), (49998399996, 'g'),
  (49998399997, 'g'), (49998399998, 'g'), (56666666666, 'x'), (58888888888, 'g'), (59486799989, 'g'),
  (59486799990, 'g'), (59486799991, 'g'), (59486799992, 'g'), (59486799993, 'g'), (59486799994, 'g'),
  (59486799995, 'g'), (59486799996, 'g'), (59486799997, 'g'), (59486799998, 'g'), (59498399989, 'g'),
  (59498399990, 'g'), (59498399991, 'g'), (59498399992, 'g'), (59498399993, 'g'), (59498399994, 'g'),
  (59498399995, 'g'), (59498399996, 'g'), (59498399997, 'g'), (59498399998, 'g'), (59628399986, 'x'),
  (59628399987, 'x'), (59628399988, 'x'), (59628399989, 'x'), (59628399990, 'x'), (59628399991, 'x'),
  (59628399992, 'x'), (59628399993, 'x'), (59628399994, 'x'), (59628399995, 'x'), (59628399996, 'x'),
  (59882536171, 'g'), (59882536172, 'g'), (59986799989, 'g'), (59986799990, 'g'), (59986799991, 'g'),
  (59986799992, 'g'), (59986799993, 'g'), (59986799994, 'g'), (59986799995, 'g'), (59986799996, 'g'),
  (59986799997, 'g'), (59986799998, 'g'), (59998399989, 'g'), (59998399990, 'g'), (59998399991, 'g'),
  (59998399992, 'g'), (59998399993, 'g'), (59998399994, 'g'), (59998399995, 'g'), (59998399996, 'g'),
  (59998399997, 'g'), (59998399998, 'g'), (68888888888, 'g'), (69486799989, 'g'), (69486799990, 'g'),
  (69486799991, 'g'), (69486799992, 'g'), (69486799993, 'g'), (69486799994, 'g'), (69486799995, 'g'),
  (69486799996, 'g'), (69486799997, 'g'), (69486799998, 'g'), (69498399989, 'g'), (69498399990, 'g'),
  (69498399991, 'g'), (69498399992, 'g'), (69498399993, 'g'), (69498399994, 'g'), (69498399995, 'g'),
  (69498399996, 'g'), (69498399997, 'g'), (69498399998, 'g'), (69882536171, 'g'), (69882536172, 'g'),
  (69986799989, 'g'), (69986799990, 'g'), (69986799991, 'g'), (69986799992, 'g'), (69986799993, 'g'),
  (69986799994, 'g'), (69986799995, 'g'), (69986799996, 'g'), (69986799997, 'g'), (69986799998, 'g'),
  (69998399989, 'g'), (69998399990, 'g'), (69998399991, 'g'), (69998399992, 'g'), (69998399993, 'g'),
  (69998399994, 'g'), (69998399995, 'g'), (69998399996, 'g'), (69998399997, 'g'), (69998399998, 'g'),
  (78888888888, 'g'), (79486799989, 'g'), (79486799990, 'g'), (79486799991, 'g'), (79486799992, 'g'),
  (79486799993, 'g'), (79486799994, 'g'), (79486799995, 'g'), (79486799996, 'g'), (79486799997, 'g'),
  (79486799998, 'g'), (79498399989, 'g'), (79498399990, 'g'), (79498399991, 'g'), (79498399992, 'g'),
  (79498399993, 'g'), (79498399994, 'g'), (79498399995, 'g'), (79498399996, 'g'), (79498399997, 'g'),
  (79498399998, 'g'), (79882536171, 'g'), (79882536172, 'g'), (79986799989, 'g'), (79986799990, 'g'),
  (79986799991, 'g'), (79986799992, 'g'), (79986799993, 'g'), (79986799994, 'g'), (79986799995, 'g'),
  (79986799996, 'g'), (79986799997, 'g'), (79986799998, 'g'), (79998399989, 'g'), (79998399990, 'g'),
  (79998399991, 'g'), (79998399992, 'g'), (79998399993, 'g'), (79998399994, 'g'), (79998399995, 'g'),
  (79998399996, 'g'), (79998399997, 'g'), (79998399998, 'g'), (1001001001001998, 'a')
]

def hitList : List ℕ := hitWitnesses.map Prod.fst

def checkWitness (p : ℕ × Char) : Bool :=
  let n := p.1
  let c := p.2
  decide (1 ≤ n) && decide (n ≤ targetT) && decide (c ∈ alphabet) &&
  let sp := specOfChar c
  decide (sp.cumFast (n - 1) < n) && decide (n ≤ sp.cumFast n)

set_option maxRecDepth 20000 in
lemma hitWitnesses_ok : hitWitnesses.all checkWitness = true := rfl

set_option maxRecDepth 20000 in
lemma hitList_sorted : checkStrictlySorted hitList = true := rfl

set_option maxRecDepth 20000 in
lemma hitList_length : hitList.length = 494 := rfl

lemma hitList_nodup : hitList.Nodup :=
  (checkStrictlySorted_pairwise hitList_sorted).imp ne_of_lt

lemma hitList_subset : ∀ n ∈ hitList, n ∈ (Finset.Icc 1 targetT).filter hits := by
  intro n hn
  simp only [hitList, List.mem_map] at hn
  obtain ⟨⟨m, c⟩, hmem, rfl⟩ := hn
  have hok : checkWitness (m, c) = true := List.all_eq_true.mp hitWitnesses_ok (m, c) hmem
  simp only [checkWitness, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hok
  obtain ⟨h1, h2, hc, h3, h4⟩ := hok
  have hv := specOfChar_valid hc
  rw [hv.cumFast_eq] at h3 h4
  simp only [Finset.mem_filter, Finset.mem_Icc]
  exact ⟨⟨h1, h2⟩, c, hc, h3, h4⟩

def hits_a : List ℕ := [
  1001001001001998
]

def cert_a : List ℕ := [
  999999999999999, 1001001001998, 0
]

set_option maxRecDepth 20000 in
lemma cert_a_ok : checkCert spec_a 1 1001001001001998 hits_a cert_a = true := rfl

set_option maxRecDepth 20000 in
lemma hits_a_sub : isSubseq hits_a hitList = true := rfl

lemma letter_complete_a : ∀ n, 1 ≤ n → n ≤ targetT → letterHit n 'a' → n ∈ hitList := by
  intro n h1 h2 hh
  exact isSubseq_sound hits_a_sub n (checkCert_sound valid_a (by omega) cert_a_ok n h1 h2 hh)

def hits_b : List ℕ := []

def cert_b : List ℕ := [
  1001001001001998
]

set_option maxRecDepth 20000 in
lemma cert_b_ok : checkCert spec_b 1 1001001001001998 hits_b cert_b = true := rfl

set_option maxRecDepth 20000 in
lemma hits_b_sub : isSubseq hits_b hitList = true := rfl

lemma letter_complete_b : ∀ n, 1 ≤ n → n ≤ targetT → letterHit n 'b' → n ∈ hitList := by
  intro n h1 h2 hh
  exact isSubseq_sound hits_b_sub n (checkCert_sound valid_b (by omega) cert_b_ok n h1 h2 hh)

def hits_c : List ℕ := []

def cert_c : List ℕ := [
  1001001001001998
]

set_option maxRecDepth 20000 in
lemma cert_c_ok : checkCert spec_c 1 1001001001001998 hits_c cert_c = true := rfl

set_option maxRecDepth 20000 in
lemma hits_c_sub : isSubseq hits_c hitList = true := rfl

lemma letter_complete_c : ∀ n, 1 ≤ n → n ≤ targetT → letterHit n 'c' → n ∈ hitList := by
  intro n h1 h2 hh
  exact isSubseq_sound hits_c_sub n (checkCert_sound valid_c (by omega) cert_c_ok n h1 h2 hh)

def hits_d : List ℕ := [
  198, 199
]

def cert_d : List ℕ := [
  99, 98, 0, 0, 800, 1000, 2601, 7203, 20209, 56601, 678415, 2713659, 12422553, 57216165, 521935313,
  3131611877, 20065539177, 128412400439, 926002723297, 7621082703055, 62565904897785, 568739365316197, 360996440755453
]

set_option maxRecDepth 20000 in
lemma cert_d_ok : checkCert spec_d 1 1001001001001998 hits_d cert_d = true := rfl

set_option maxRecDepth 20000 in
lemma hits_d_sub : isSubseq hits_d hitList = true := rfl

lemma letter_complete_d : ∀ n, 1 ≤ n → n ≤ targetT → letterHit n 'd' → n ∈ hitList := by
  intro n h1 h2 hh
  exact isSubseq_sound hits_d_sub n (checkCert_sound valid_d (by omega) cert_d_ok n h1 h2 hh)

def hits_e : List ℕ := [
  1, 3, 11
]

def cert_e : List ℕ := [
  0, 1, 0, 1, 2, 1, 1, 1, 1, 0, 1, 2, 4, 11, 21,
  16, 12, 29, 61, 197, 649, 2179, 8144, 34345, 160174, 946310, 6118013, 43008337, 333277518, 3144709259,
  31839759180, 353147974562, 4423047105327, 58943722482273, 818492329470623, 118753385944740
]

set_option maxRecDepth 20000 in
lemma cert_e_ok : checkCert spec_e 1 1001001001001998 hits_e cert_e = true := rfl

set_option maxRecDepth 20000 in
lemma hits_e_sub : isSubseq hits_e hitList = true := rfl

lemma letter_complete_e : ∀ n, 1 ≤ n → n ≤ targetT → letterHit n 'e' → n ∈ hitList := by
  intro n h1 h2 hh
  exact isSubseq_sound hits_e_sub n (checkCert_sound valid_e (by omega) cert_e_ok n h1 h2 hh)

def hits_f : List ℕ := [
  5556, 5557, 6956, 6957, 15756, 17155, 43568, 43569
]

def cert_f : List ℕ := [
  3, 11, 29, 20, 79, 115, 184, 112, 130, 267, 478, 606, 790, 1131, 651,
  436, 513, 0, 0, 442, 261, 145, 67, 110, 163, 89, 42, 39, 9, 1,
  1, 7, 10, 7, 3, 1, 1, 0, 0, 1, 2, 2, 1, 1, 9,
  41, 50, 99, 194, 167, 160, 330, 468, 676, 975, 1340, 1958, 1422, 601, 301,
  0, 243, 361, 196, 253, 161, 94, 50, 10, 3, 1, 5, 9, 7, 3,
  1, 1, 0, 1, 2, 4, 2, 1, 1, 7, 31, 50, 99, 98, 69,
  36, 27, 50, 91, 150, 289, 359, 532, 679, 919, 1402, 1957, 1153, 835, 655,
  927, 1377, 1936, 2670, 1881, 1904, 2554, 1568, 949, 579, 568, 0, 0, 430, 1000,
  1951, 4343, 8656, 25521, 23671, 21311, 20132, 29574, 45734, 43408, 68843, 63901, 89436, 201943, 353840,
  424516, 604015, 864858, 1235934, 1903452, 4543771, 6530131, 12175241, 19244507, 40041075, 86290541, 170383010, 313543952, 823398135, 1665712507,
  3522080391, 9612398184, 23347548246, 53847602825, 154619219118, 401428488162, 1260502407377, 3529318695663, 11388078557625, 35989923356756, 123851225118520, 423146554179583, 401185873406640
]

set_option maxRecDepth 20000 in
lemma cert_f_ok : checkCert spec_f 1 1001001001001998 hits_f cert_f = true := rfl

set_option maxRecDepth 20000 in
lemma hits_f_sub : isSubseq hits_f hitList = true := rfl

lemma letter_complete_f : ∀ n, 1 ≤ n → n ≤ targetT → letterHit n 'f' → n ∈ hitList := by
  intro n h1 h2 hh
  exact isSubseq_sound hits_f_sub n (checkCert_sound valid_f (by omega) cert_f_ok n h1 h2 hh)

def hits_g_0 : List ℕ := [
  8888888888, 9486799989, 9486799990, 9486799991, 9486799992, 9486799993, 9486799994, 9486799995, 9486799996, 9486799997, 9486799998, 9498399989, 9498399990, 9498399991, 9498399992,
  9498399993, 9498399994, 9498399995, 9498399996, 9498399997, 9498399998
]

set_option maxRecDepth 20000 in
def cert_g_0 : List ℕ := [
  7, 70, 310, 1090, 3420, 8090, 20490, 47674, 97476, 193550, 385210, 561425, 929535, 1586538, 2647355,
  2697959, 4597298, 5991367, 8880275, 12449478, 17742528, 22976332, 21227420, 30444272, 44096393, 48397238, 60276285, 80864737, 101093779, 119464856,
  151897926, 119132423, 97520035, 123926277, 148707480, 184275390, 235088000, 215661781, 221038082, 279957944, 343175118, 303782434, 377451859, 439664205, 459106184,
  540440086, 584111304, 605930255, 763086377, 821190257, 622728693, 663334320, 0, 111111111, 100000001, 80000000, 56000001, 48599999, 38700001, 32649999,
  22620000, 16078001, 21070401, 14638481, 10815173, 7506549, 5131127, 3403844, 2091431, 2246493, 1318900, 828081, 450491, 320688, 158166,
  82463, 43770, 17147, 7134, 2465, 2167, 2888, 3728, 5819, 2173, 629, 790, 701, 140, 65,
  75, 9, 10, 1000, 1000, 1000, 1000, 1201, 1541, 1945, 3223, 4582, 5900, 8680, 12308,
  16969, 24066, 37697, 36510, 14523, 5780, 2683, 2421, 3204, 4144, 4991, 1499, 467, 666, 701,
  140, 65, 75, 9, 10, 1, 7, 70, 310, 1090, 3420, 8090, 20490, 47674, 97476,
  193550, 385210, 561425, 929535, 1050512, 701140, 999998, 1799990, 2999990, 3871592, 3044282, 1895613, 1193520, 734255, 460760,
  799989, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 200001, 1000000, 1000000, 2400001,
  2400000, 1400001, 899999, 550000, 270000, 238000, 114401, 56279, 32530, 13131, 4923, 2482, 2445, 3240, 4184,
  4806, 1461, 472, 645, 701, 140, 65, 75, 9, 10, 1, 7, 70, 310, 1090,
  3420, 8090, 20490, 47674, 97476, 193550, 185210, 148355, 294246, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 600001, 400001, 200000, 100000, 50000, 20000, 8000, 2401, 2081, 2692, 3528,
  5244, 3238, 949, 866, 701, 140, 65, 75, 9, 10, 1000, 1000, 1000, 1000, 1201,
  1541, 1945, 3223, 4582, 5900, 8680, 12308, 16969, 24066, 37697, 36510, 14523, 5780, 2683, 2421,
  3204, 4144, 4991, 1499, 467, 666, 701, 140, 65, 75, 9, 10, 1, 7, 70,
  310, 1090, 3420, 8090, 20490, 47674, 97476, 193550, 385210, 561425, 929535, 1586538, 2647355, 2697959, 4597298,
  5991367, 8880275, 12449478, 17742528, 22976332, 21227420, 30444272, 44096393, 48397238, 60276285, 41447902, 24033825, 14352953, 8373793, 4580969
]

set_option maxRecDepth 20000 in
lemma cert_g_0_ok : checkCert spec_g 1 9879048527 hits_g_0 cert_g_0 = true := rfl

set_option maxRecDepth 20000 in
lemma hits_g_0_sub : isSubseq hits_g_0 hitList = true := rfl

def hits_g_1 : List ℕ := [
  9882536171, 9882536172, 9986799989, 9986799990, 9986799991, 9986799992, 9986799993, 9986799994, 9986799995, 9986799996, 9986799997, 9986799998, 9998399989, 9998399990, 9998399991,
  9998399992, 9998399993, 9998399994, 9998399995, 9998399996, 9998399997, 9998399998, 18888888888
]

set_option maxRecDepth 20000 in
def cert_g_1 : List ℕ := [
  2133451, 818021, 536171, 0, 0, 463827, 1000000, 2400001, 6200002, 14500001, 17149997, 12270000, 8338000, 6022402, 4632484,
  2741976, 1921430, 1903567, 1152067, 680656, 442129, 216630, 107023, 52467, 31364, 12444, 4685, 2438, 2447, 3242,
  4186, 4786, 1459, 472, 645, 701, 140, 65, 75, 9, 10, 1000, 1000, 1000, 1000,
  1201, 1541, 1945, 3223, 4582, 5900, 8680, 12308, 16969, 24066, 37697, 36510, 14523, 5780, 2683,
  2421, 3204, 4144, 4991, 1499, 467, 666, 701, 140, 65, 75, 9, 10, 1, 7,
  70, 310, 1090, 3420, 8090, 20490, 47674, 97476, 193550, 385210, 561425, 929535, 1050512, 701140, 999998,
  1799990, 2999990, 3871592, 3044282, 1895613, 1193520, 734255, 460760, 799989, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 200001, 1000000, 1000000, 2400001, 2400000, 1400001, 899999, 550000, 270000, 238000, 114401,
  56279, 32530, 13131, 4923, 2482, 2445, 3240, 4184, 4806, 1461, 472, 645, 701, 140, 65,
  75, 9, 10, 1, 7, 70, 310, 1090, 3420, 8090, 20490, 47674, 97476, 193550, 185210,
  148355, 294246, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 600001, 400001, 200000,
  100000, 50000, 20000, 8000, 2401, 2081, 2692, 3528, 5244, 3238, 949, 866, 701, 140, 65,
  75, 9, 10, 1000, 1000, 1000, 1000, 1201, 1541, 1945, 3223, 4582, 5900, 8680, 12308,
  16969, 24066, 37697, 36510, 14523, 5780, 2683, 2421, 3204, 4144, 4991, 1499, 467, 666, 701,
  140, 65, 75, 9, 10, 1, 7, 70, 310, 1090, 3420, 8090, 20490, 47674, 97476,
  193550, 385210, 561425, 929535, 1586538, 2647355, 2697959, 4597298, 5991367, 8880275, 12449478, 17742528, 22976332, 21227420, 30444272,
  44096393, 48397238, 60276285, 80864737, 101093779, 119464856, 151897926, 119132423, 97520035, 123926277, 148707480, 184275390, 235088000, 215661781, 221038082,
  279957944, 343175118, 303782434, 377451859, 439664205, 459106184, 540440086, 584111304, 605930255, 763086377, 821190257, 622728693, 663334320, 0, 111111111,
  100000001, 80000000, 56000001, 48599999, 38700001, 32649999, 22620000, 16078001, 21070401, 14638481, 10815173, 7506549, 5131127, 3403844, 2091431,
  2246493, 1318900, 828081, 450491, 320688, 158166, 82463, 43770, 17147, 7134, 2465, 2167, 2888, 3728, 5819
]

set_option maxRecDepth 20000 in
lemma cert_g_1_ok : checkCert spec_g 9879048528 19464795407 hits_g_1 cert_g_1 = true := rfl

set_option maxRecDepth 20000 in
lemma hits_g_1_sub : isSubseq hits_g_1 hitList = true := rfl

def hits_g_2 : List ℕ := [
  19486799989, 19486799990, 19486799991, 19486799992, 19486799993, 19486799994, 19486799995, 19486799996, 19486799997, 19486799998, 19498399989, 19498399990, 19498399991, 19498399992, 19498399993,
  19498399994, 19498399995, 19498399996, 19498399997, 19498399998, 19882536171, 19882536172
]

set_option maxRecDepth 20000 in
def cert_g_2 : List ℕ := [
  2173, 629, 790, 701, 140, 65, 75, 9, 10, 1000, 1000, 1000, 1000, 1201, 1541,
  1945, 3223, 4582, 5900, 8680, 12308, 16969, 24066, 37697, 36510, 14523, 5780, 2683, 2421, 3204,
  4144, 4991, 1499, 467, 666, 701, 140, 65, 75, 9, 10, 1, 7, 70, 310,
  1090, 3420, 8090, 20490, 47674, 97476, 193550, 385210, 561425, 929535, 1050512, 701140, 999998, 1799990, 2999990,
  3871592, 3044282, 1895613, 1193520, 734255, 460760, 799989, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 200001, 1000000, 1000000, 2400001, 2400000, 1400001, 899999, 550000, 270000, 238000, 114401, 56279, 32530,
  13131, 4923, 2482, 2445, 3240, 4184, 4806, 1461, 472, 645, 701, 140, 65, 75, 9,
  10, 1, 7, 70, 310, 1090, 3420, 8090, 20490, 47674, 97476, 193550, 185210, 148355, 294246,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 600001, 400001, 200000, 100000, 50000,
  20000, 8000, 2401, 2081, 2692, 3528, 5244, 3238, 949, 866, 701, 140, 65, 75, 9,
  10, 1000, 1000, 1000, 1000, 1201, 1541, 1945, 3223, 4582, 5900, 8680, 12308, 16969, 24066,
  37697, 36510, 14523, 5780, 2683, 2421, 3204, 4144, 4991, 1499, 467, 666, 701, 140, 65,
  75, 9, 10, 1, 7, 70, 310, 1090, 3420, 8090, 20490, 47674, 97476, 193550, 385210,
  561425, 929535, 1586538, 2647355, 2697959, 4597298, 5991367, 8880275, 12449478, 17742528, 22976332, 21227420, 30444272, 44096393, 48397238,
  60276285, 41447902, 24033825, 14352953, 8373793, 4580969, 2133451, 818021, 536171, 0, 0, 463827, 1000000, 2400001, 6200002,
  14500001, 17149997, 12270000, 8338000, 6022402, 4632484, 2741976, 1921430, 1903567, 1152067, 680656, 442129, 216630, 107023, 52467,
  31364, 12444, 4685, 2438, 2447, 3242, 4186, 4786, 1459, 472, 645, 701, 140, 65, 75,
  9, 10, 1000, 1000, 1000, 1000, 1201, 1541, 1945, 3223, 4582, 5900, 8680, 12308, 16969,
  24066, 37697, 36510, 14523, 5780, 2683, 2421, 3204, 4144, 4991, 1499, 467, 666, 701, 140,
  65, 75, 9, 10, 1, 7, 70, 310, 1090, 3420, 8090, 20490, 47674, 97476, 193550
]

set_option maxRecDepth 20000 in
lemma cert_g_2_ok : checkCert spec_g 19464795408 19965372177 hits_g_2 cert_g_2 = true := rfl

set_option maxRecDepth 20000 in
lemma hits_g_2_sub : isSubseq hits_g_2 hitList = true := rfl

def hits_g_3 : List ℕ := [
  19986799989, 19986799990, 19986799991, 19986799992, 19986799993, 19986799994, 19986799995, 19986799996, 19986799997, 19986799998, 19998399989, 19998399990, 19998399991, 19998399992, 19998399993,
  19998399994, 19998399995, 19998399996, 19998399997, 19998399998, 28888888888, 29486799989, 29486799990, 29486799991, 29486799992, 29486799993, 29486799994, 29486799995, 29486799996, 29486799997,
  29486799998
]

set_option maxRecDepth 20000 in
def cert_g_3 : List ℕ := [
  385210, 561425, 929535, 1050512, 701140, 999998, 1799990, 2999990, 3871592, 3044282, 1895613, 1193520, 734255, 460760, 799989,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 200001, 1000000, 1000000, 2400001, 2400000,
  1400001, 899999, 550000, 270000, 238000, 114401, 56279, 32530, 13131, 4923, 2482, 2445, 3240, 4184, 4806,
  1461, 472, 645, 701, 140, 65, 75, 9, 10, 1, 7, 70, 310, 1090, 3420,
  8090, 20490, 47674, 97476, 193550, 185210, 148355, 294246, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 600001, 400001, 200000, 100000, 50000, 20000, 8000, 2401, 2081, 2692, 3528, 5244,
  3238, 949, 866, 701, 140, 65, 75, 9, 10, 1000, 1000, 1000, 1000, 1201, 1541,
  1945, 3223, 4582, 5900, 8680, 12308, 16969, 24066, 37697, 36510, 14523, 5780, 2683, 2421, 3204,
  4144, 4991, 1499, 467, 666, 701, 140, 65, 75, 9, 10, 1, 7, 70, 310,
  1090, 3420, 8090, 20490, 47674, 97476, 193550, 385210, 561425, 929535, 1586538, 2647355, 2697959, 4597298, 5991367,
  8880275, 12449478, 17742528, 22976332, 21227420, 30444272, 44096393, 48397238, 60276285, 80864737, 101093779, 119464856, 151897926, 119132423, 97520035,
  123926277, 148707480, 184275390, 235088000, 215661781, 221038082, 279957944, 343175118, 303782434, 377451859, 439664205, 459106184, 540440086, 584111304, 605930255,
  763086377, 821190257, 622728693, 663334320, 0, 111111111, 100000001, 80000000, 56000001, 48599999, 38700001, 32649999, 22620000, 16078001, 21070401,
  14638481, 10815173, 7506549, 5131127, 3403844, 2091431, 2246493, 1318900, 828081, 450491, 320688, 158166, 82463, 43770, 17147,
  7134, 2465, 2167, 2888, 3728, 5819, 2173, 629, 790, 701, 140, 65, 75, 9, 10,
  1000, 1000, 1000, 1000, 1201, 1541, 1945, 3223, 4582, 5900, 8680, 12308, 16969, 24066, 37697,
  36510, 14523, 5780, 2683, 2421, 3204, 4144, 4991, 1499, 467, 666, 701, 140, 65, 75,
  9, 10, 1, 7, 70, 310, 1090, 3420, 8090, 20490, 47674, 97476, 193550, 385210, 561425,
  929535, 1050512, 701140, 999998, 1799990, 2999990, 3871592, 3044282, 1895613, 1193520, 734255, 460760, 799989, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 200001, 1000000, 1000000, 2400001, 2400000, 1400001, 899999
]

set_option maxRecDepth 20000 in
lemma cert_g_3_ok : checkCert spec_g 19965372178 29496100000 hits_g_3 cert_g_3 = true := rfl

set_option maxRecDepth 20000 in
lemma hits_g_3_sub : isSubseq hits_g_3 hitList = true := rfl

def hits_g_4 : List ℕ := [
  29498399989, 29498399990, 29498399991, 29498399992, 29498399993, 29498399994, 29498399995, 29498399996, 29498399997, 29498399998, 29882536171, 29882536172, 29986799989, 29986799990, 29986799991,
  29986799992, 29986799993, 29986799994, 29986799995, 29986799996, 29986799997, 29986799998, 29998399989, 29998399990, 29998399991, 29998399992, 29998399993, 29998399994, 29998399995, 29998399996,
  29998399997, 29998399998
]

set_option maxRecDepth 20000 in
def cert_g_4 : List ℕ := [
  550000, 270000, 238000, 114401, 56279, 32530, 13131, 4923, 2482, 2445, 3240, 4184, 4806, 1461, 472,
  645, 701, 140, 65, 75, 9, 10, 1, 7, 70, 310, 1090, 3420, 8090, 20490,
  47674, 97476, 193550, 185210, 148355, 294246, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 600001, 400001, 200000, 100000, 50000, 20000, 8000, 2401, 2081, 2692, 3528, 5244, 3238, 949,
  866, 701, 140, 65, 75, 9, 10, 1000, 1000, 1000, 1000, 1201, 1541, 1945, 3223,
  4582, 5900, 8680, 12308, 16969, 24066, 37697, 36510, 14523, 5780, 2683, 2421, 3204, 4144, 4991,
  1499, 467, 666, 701, 140, 65, 75, 9, 10, 1, 7, 70, 310, 1090, 3420,
  8090, 20490, 47674, 97476, 193550, 385210, 561425, 929535, 1586538, 2647355, 2697959, 4597298, 5991367, 8880275, 12449478,
  17742528, 22976332, 21227420, 30444272, 44096393, 48397238, 60276285, 41447902, 24033825, 14352953, 8373793, 4580969, 2133451, 818021, 536171,
  0, 0, 463827, 1000000, 2400001, 6200002, 14500001, 17149997, 12270000, 8338000, 6022402, 4632484, 2741976, 1921430, 1903567,
  1152067, 680656, 442129, 216630, 107023, 52467, 31364, 12444, 4685, 2438, 2447, 3242, 4186, 4786, 1459,
  472, 645, 701, 140, 65, 75, 9, 10, 1000, 1000, 1000, 1000, 1201, 1541, 1945,
  3223, 4582, 5900, 8680, 12308, 16969, 24066, 37697, 36510, 14523, 5780, 2683, 2421, 3204, 4144,
  4991, 1499, 467, 666, 701, 140, 65, 75, 9, 10, 1, 7, 70, 310, 1090,
  3420, 8090, 20490, 47674, 97476, 193550, 385210, 561425, 929535, 1050512, 701140, 999998, 1799990, 2999990, 3871592,
  3044282, 1895613, 1193520, 734255, 460760, 799989, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 200001, 1000000, 1000000, 2400001, 2400000, 1400001, 899999, 550000, 270000, 238000, 114401, 56279, 32530, 13131,
  4923, 2482, 2445, 3240, 4184, 4806, 1461, 472, 645, 701, 140, 65, 75, 9, 10,
  1, 7, 70, 310, 1090, 3420, 8090, 20490, 47674, 97476, 193550, 185210, 148355, 294246, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 600001, 400001, 200000, 100000, 50000, 20000
]

set_option maxRecDepth 20000 in
lemma cert_g_4_ok : checkCert spec_g 29496100001 29999770000 hits_g_4 cert_g_4 = true := rfl

set_option maxRecDepth 20000 in
lemma hits_g_4_sub : isSubseq hits_g_4 hitList = true := rfl

def hits_g_5 : List ℕ := [
  38888888888, 39486799989, 39486799990, 39486799991, 39486799992, 39486799993, 39486799994, 39486799995, 39486799996, 39486799997, 39486799998, 39498399989, 39498399990, 39498399991, 39498399992,
  39498399993, 39498399994, 39498399995, 39498399996, 39498399997, 39498399998
]

set_option maxRecDepth 20000 in
def cert_g_5 : List ℕ := [
  8000, 2401, 2081, 2692, 3528, 5244, 3238, 949, 866, 701, 140, 65, 75, 9, 10,
  1000, 1000, 1000, 1000, 1201, 1541, 1945, 3223, 4582, 5900, 8680, 12308, 16969, 24066, 37697,
  36510, 14523, 5780, 2683, 2421, 3204, 4144, 4991, 1499, 467, 666, 701, 140, 65, 75,
  9, 10, 1, 7, 70, 310, 1090, 3420, 8090, 20490, 47674, 97476, 193550, 385210, 561425,
  929535, 1586538, 2647355, 2697959, 4597298, 5991367, 8880275, 12449478, 17742528, 22976332, 21227420, 30444272, 44096393, 48397238, 60276285,
  80864737, 101093779, 119464856, 151897926, 119132423, 97520035, 123926277, 148707480, 184275390, 235088000, 215661781, 221038082, 279957944, 343175118, 303782434,
  377451859, 439664205, 459106184, 540440086, 584111304, 605930255, 763086377, 821190257, 622728693, 663334320, 0, 111111111, 100000001, 80000000, 56000001,
  48599999, 38700001, 32649999, 22620000, 16078001, 21070401, 14638481, 10815173, 7506549, 5131127, 3403844, 2091431, 2246493, 1318900, 828081,
  450491, 320688, 158166, 82463, 43770, 17147, 7134, 2465, 2167, 2888, 3728, 5819, 2173, 629, 790,
  701, 140, 65, 75, 9, 10, 1000, 1000, 1000, 1000, 1201, 1541, 1945, 3223, 4582,
  5900, 8680, 12308, 16969, 24066, 37697, 36510, 14523, 5780, 2683, 2421, 3204, 4144, 4991, 1499,
  467, 666, 701, 140, 65, 75, 9, 10, 1, 7, 70, 310, 1090, 3420, 8090,
  20490, 47674, 97476, 193550, 385210, 561425, 929535, 1050512, 701140, 999998, 1799990, 2999990, 3871592, 3044282, 1895613,
  1193520, 734255, 460760, 799989, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 200001,
  1000000, 1000000, 2400001, 2400000, 1400001, 899999, 550000, 270000, 238000, 114401, 56279, 32530, 13131, 4923, 2482,
  2445, 3240, 4184, 4806, 1461, 472, 645, 701, 140, 65, 75, 9, 10, 1, 7,
  70, 310, 1090, 3420, 8090, 20490, 47674, 97476, 193550, 185210, 148355, 294246, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 600001, 400001, 200000, 100000, 50000, 20000, 8000, 2401,
  2081, 2692, 3528, 5244, 3238, 949, 866, 701, 140, 65, 75, 9, 10, 1000, 1000,
  1000, 1000, 1201, 1541, 1945, 3223, 4582, 5900, 8680, 12308, 16969, 24066, 37697, 36510, 14523
]

set_option maxRecDepth 20000 in
lemma cert_g_5_ok : checkCert spec_g 29999770001 39499973144 hits_g_5 cert_g_5 = true := rfl

set_option maxRecDepth 20000 in
lemma hits_g_5_sub : isSubseq hits_g_5 hitList = true := rfl

def hits_g_6 : List ℕ := [
  39882536171, 39882536172, 39986799989, 39986799990, 39986799991, 39986799992, 39986799993, 39986799994, 39986799995, 39986799996, 39986799997, 39986799998, 39998399989, 39998399990, 39998399991,
  39998399992, 39998399993, 39998399994, 39998399995, 39998399996, 39998399997, 39998399998
]

set_option maxRecDepth 20000 in
def cert_g_6 : List ℕ := [
  5780, 2683, 2421, 3204, 4144, 4991, 1499, 467, 666, 701, 140, 65, 75, 9, 10,
  1, 7, 70, 310, 1090, 3420, 8090, 20490, 47674, 97476, 193550, 385210, 561425, 929535, 1586538,
  2647355, 2697959, 4597298, 5991367, 8880275, 12449478, 17742528, 22976332, 21227420, 30444272, 44096393, 48397238, 60276285, 41447902, 24033825,
  14352953, 8373793, 4580969, 2133451, 818021, 536171, 0, 0, 463827, 1000000, 2400001, 6200002, 14500001, 17149997, 12270000,
  8338000, 6022402, 4632484, 2741976, 1921430, 1903567, 1152067, 680656, 442129, 216630, 107023, 52467, 31364, 12444, 4685,
  2438, 2447, 3242, 4186, 4786, 1459, 472, 645, 701, 140, 65, 75, 9, 10, 1000,
  1000, 1000, 1000, 1201, 1541, 1945, 3223, 4582, 5900, 8680, 12308, 16969, 24066, 37697, 36510,
  14523, 5780, 2683, 2421, 3204, 4144, 4991, 1499, 467, 666, 701, 140, 65, 75, 9,
  10, 1, 7, 70, 310, 1090, 3420, 8090, 20490, 47674, 97476, 193550, 385210, 561425, 929535,
  1050512, 701140, 999998, 1799990, 2999990, 3871592, 3044282, 1895613, 1193520, 734255, 460760, 799989, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 200001, 1000000, 1000000, 2400001, 2400000, 1400001, 899999, 550000,
  270000, 238000, 114401, 56279, 32530, 13131, 4923, 2482, 2445, 3240, 4184, 4806, 1461, 472, 645,
  701, 140, 65, 75, 9, 10, 1, 7, 70, 310, 1090, 3420, 8090, 20490, 47674,
  97476, 193550, 185210, 148355, 294246, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  600001, 400001, 200000, 100000, 50000, 20000, 8000, 2401, 2081, 2692, 3528, 5244, 3238, 949, 866,
  701, 140, 65, 75, 9, 10, 1000, 1000, 1000, 1000, 1201, 1541, 1945, 3223, 4582,
  5900, 8680, 12308, 16969, 24066, 37697, 36510, 14523, 5780, 2683, 2421, 3204, 4144, 4991, 1499,
  467, 666, 701, 140, 65, 75, 9, 10, 1, 7, 70, 310, 1090, 3420, 8090,
  20490, 47674, 97476, 193550, 385210, 561425, 929535, 1586538, 2647355, 2697959, 4597298, 5991367, 8880275, 12449478, 17742528,
  22976332, 21227420, 30444272, 44096393, 48397238, 60276285, 80864737, 101093779, 119464856, 151897926, 119132423, 97520035, 123926277, 148707480, 184275390
]

set_option maxRecDepth 20000 in
lemma cert_g_6_ok : checkCert spec_g 39499973145 41413141988 hits_g_6 cert_g_6 = true := rfl

set_option maxRecDepth 20000 in
lemma hits_g_6_sub : isSubseq hits_g_6 hitList = true := rfl

def hits_g_7 : List ℕ := [
  48888888888, 49486799989, 49486799990, 49486799991, 49486799992, 49486799993, 49486799994, 49486799995, 49486799996, 49486799997, 49486799998, 49498399989, 49498399990, 49498399991, 49498399992,
  49498399993, 49498399994, 49498399995, 49498399996, 49498399997, 49498399998, 49882536171, 49882536172
]

set_option maxRecDepth 20000 in
def cert_g_7 : List ℕ := [
  235088000, 215661781, 221038082, 279957944, 343175118, 303782434, 377451859, 439664205, 459106184, 540440086, 584111304, 605930255, 763086377, 821190257, 622728693,
  663334320, 0, 111111111, 100000001, 80000000, 56000001, 48599999, 38700001, 32649999, 22620000, 16078001, 21070401, 14638481, 10815173, 7506549,
  5131127, 3403844, 2091431, 2246493, 1318900, 828081, 450491, 320688, 158166, 82463, 43770, 17147, 7134, 2465, 2167,
  2888, 3728, 5819, 2173, 629, 790, 701, 140, 65, 75, 9, 10, 1000, 1000, 1000,
  1000, 1201, 1541, 1945, 3223, 4582, 5900, 8680, 12308, 16969, 24066, 37697, 36510, 14523, 5780,
  2683, 2421, 3204, 4144, 4991, 1499, 467, 666, 701, 140, 65, 75, 9, 10, 1,
  7, 70, 310, 1090, 3420, 8090, 20490, 47674, 97476, 193550, 385210, 561425, 929535, 1050512, 701140,
  999998, 1799990, 2999990, 3871592, 3044282, 1895613, 1193520, 734255, 460760, 799989, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 200001, 1000000, 1000000, 2400001, 2400000, 1400001, 899999, 550000, 270000, 238000,
  114401, 56279, 32530, 13131, 4923, 2482, 2445, 3240, 4184, 4806, 1461, 472, 645, 701, 140,
  65, 75, 9, 10, 1, 7, 70, 310, 1090, 3420, 8090, 20490, 47674, 97476, 193550,
  185210, 148355, 294246, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 600001, 400001,
  200000, 100000, 50000, 20000, 8000, 2401, 2081, 2692, 3528, 5244, 3238, 949, 866, 701, 140,
  65, 75, 9, 10, 1000, 1000, 1000, 1000, 1201, 1541, 1945, 3223, 4582, 5900, 8680,
  12308, 16969, 24066, 37697, 36510, 14523, 5780, 2683, 2421, 3204, 4144, 4991, 1499, 467, 666,
  701, 140, 65, 75, 9, 10, 1, 7, 70, 310, 1090, 3420, 8090, 20490, 47674,
  97476, 193550, 385210, 561425, 929535, 1586538, 2647355, 2697959, 4597298, 5991367, 8880275, 12449478, 17742528, 22976332, 21227420,
  30444272, 44096393, 48397238, 60276285, 41447902, 24033825, 14352953, 8373793, 4580969, 2133451, 818021, 536171, 0, 0, 463827,
  1000000, 2400001, 6200002, 14500001, 17149997, 12270000, 8338000, 6022402, 4632484, 2741976, 1921430, 1903567, 1152067, 680656, 442129,
  216630, 107023, 52467, 31364, 12444, 4685, 2438, 2447, 3242, 4186, 4786, 1459, 472, 645, 701
]

set_option maxRecDepth 20000 in
lemma cert_g_7_ok : checkCert spec_g 41413141989 49964799700 hits_g_7 cert_g_7 = true := rfl

set_option maxRecDepth 20000 in
lemma hits_g_7_sub : isSubseq hits_g_7 hitList = true := rfl

def hits_g_8 : List ℕ := [
  49986799989, 49986799990, 49986799991, 49986799992, 49986799993, 49986799994, 49986799995, 49986799996, 49986799997, 49986799998, 49998399989, 49998399990, 49998399991, 49998399992, 49998399993,
  49998399994, 49998399995, 49998399996, 49998399997, 49998399998, 58888888888
]

set_option maxRecDepth 20000 in
def cert_g_8 : List ℕ := [
  140, 65, 75, 9, 10, 1000, 1000, 1000, 1000, 1201, 1541, 1945, 3223, 4582, 5900,
  8680, 12308, 16969, 24066, 37697, 36510, 14523, 5780, 2683, 2421, 3204, 4144, 4991, 1499, 467,
  666, 701, 140, 65, 75, 9, 10, 1, 7, 70, 310, 1090, 3420, 8090, 20490,
  47674, 97476, 193550, 385210, 561425, 929535, 1050512, 701140, 999998, 1799990, 2999990, 3871592, 3044282, 1895613, 1193520,
  734255, 460760, 799989, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 200001, 1000000,
  1000000, 2400001, 2400000, 1400001, 899999, 550000, 270000, 238000, 114401, 56279, 32530, 13131, 4923, 2482, 2445,
  3240, 4184, 4806, 1461, 472, 645, 701, 140, 65, 75, 9, 10, 1, 7, 70,
  310, 1090, 3420, 8090, 20490, 47674, 97476, 193550, 185210, 148355, 294246, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 600001, 400001, 200000, 100000, 50000, 20000, 8000, 2401, 2081,
  2692, 3528, 5244, 3238, 949, 866, 701, 140, 65, 75, 9, 10, 1000, 1000, 1000,
  1000, 1201, 1541, 1945, 3223, 4582, 5900, 8680, 12308, 16969, 24066, 37697, 36510, 14523, 5780,
  2683, 2421, 3204, 4144, 4991, 1499, 467, 666, 701, 140, 65, 75, 9, 10, 1,
  7, 70, 310, 1090, 3420, 8090, 20490, 47674, 97476, 193550, 385210, 561425, 929535, 1586538, 2647355,
  2697959, 4597298, 5991367, 8880275, 12449478, 17742528, 22976332, 21227420, 30444272, 44096393, 48397238, 60276285, 80864737, 101093779, 119464856,
  151897926, 119132423, 97520035, 123926277, 148707480, 184275390, 235088000, 215661781, 221038082, 279957944, 343175118, 303782434, 377451859, 439664205, 459106184,
  540440086, 584111304, 605930255, 763086377, 821190257, 622728693, 663334320, 0, 111111111, 100000001, 80000000, 56000001, 48599999, 38700001, 32649999,
  22620000, 16078001, 21070401, 14638481, 10815173, 7506549, 5131127, 3403844, 2091431, 2246493, 1318900, 828081, 450491, 320688, 158166,
  82463, 43770, 17147, 7134, 2465, 2167, 2888, 3728, 5819, 2173, 629, 790, 701, 140, 65,
  75, 9, 10, 1000, 1000, 1000, 1000, 1201, 1541, 1945, 3223, 4582, 5900, 8680, 12308,
  16969, 24066, 37697, 36510, 14523, 5780, 2683, 2421, 3204, 4144, 4991, 1499, 467, 666, 701
]

set_option maxRecDepth 20000 in
lemma cert_g_8_ok : checkCert spec_g 49964799701 59464999700 hits_g_8 cert_g_8 = true := rfl

set_option maxRecDepth 20000 in
lemma hits_g_8_sub : isSubseq hits_g_8 hitList = true := rfl

def hits_g_9 : List ℕ := [
  59486799989, 59486799990, 59486799991, 59486799992, 59486799993, 59486799994, 59486799995, 59486799996, 59486799997, 59486799998, 59498399989, 59498399990, 59498399991, 59498399992, 59498399993,
  59498399994, 59498399995, 59498399996, 59498399997, 59498399998, 59882536171, 59882536172, 59986799989, 59986799990, 59986799991, 59986799992, 59986799993, 59986799994, 59986799995, 59986799996,
  59986799997, 59986799998
]

set_option maxRecDepth 20000 in
def cert_g_9 : List ℕ := [
  140, 65, 75, 9, 10, 1, 7, 70, 310, 1090, 3420, 8090, 20490, 47674, 97476,
  193550, 385210, 561425, 929535, 1050512, 701140, 999998, 1799990, 2999990, 3871592, 3044282, 1895613, 1193520, 734255, 460760,
  799989, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 200001, 1000000, 1000000, 2400001,
  2400000, 1400001, 899999, 550000, 270000, 238000, 114401, 56279, 32530, 13131, 4923, 2482, 2445, 3240, 4184,
  4806, 1461, 472, 645, 701, 140, 65, 75, 9, 10, 1, 7, 70, 310, 1090,
  3420, 8090, 20490, 47674, 97476, 193550, 185210, 148355, 294246, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 600001, 400001, 200000, 100000, 50000, 20000, 8000, 2401, 2081, 2692, 3528,
  5244, 3238, 949, 866, 701, 140, 65, 75, 9, 10, 1000, 1000, 1000, 1000, 1201,
  1541, 1945, 3223, 4582, 5900, 8680, 12308, 16969, 24066, 37697, 36510, 14523, 5780, 2683, 2421,
  3204, 4144, 4991, 1499, 467, 666, 701, 140, 65, 75, 9, 10, 1, 7, 70,
  310, 1090, 3420, 8090, 20490, 47674, 97476, 193550, 385210, 561425, 929535, 1586538, 2647355, 2697959, 4597298,
  5991367, 8880275, 12449478, 17742528, 22976332, 21227420, 30444272, 44096393, 48397238, 60276285, 41447902, 24033825, 14352953, 8373793, 4580969,
  2133451, 818021, 536171, 0, 0, 463827, 1000000, 2400001, 6200002, 14500001, 17149997, 12270000, 8338000, 6022402, 4632484,
  2741976, 1921430, 1903567, 1152067, 680656, 442129, 216630, 107023, 52467, 31364, 12444, 4685, 2438, 2447, 3242,
  4186, 4786, 1459, 472, 645, 701, 140, 65, 75, 9, 10, 1000, 1000, 1000, 1000,
  1201, 1541, 1945, 3223, 4582, 5900, 8680, 12308, 16969, 24066, 37697, 36510, 14523, 5780, 2683,
  2421, 3204, 4144, 4991, 1499, 467, 666, 701, 140, 65, 75, 9, 10, 1, 7,
  70, 310, 1090, 3420, 8090, 20490, 47674, 97476, 193550, 385210, 561425, 929535, 1050512, 701140, 999998,
  1799990, 2999990, 3871592, 3044282, 1895613, 1193520, 734255, 460760, 799989, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 200001, 1000000, 1000000, 2400001, 2400000, 1400001, 899999, 550000, 270000, 238000, 114401
]

set_option maxRecDepth 20000 in
lemma cert_g_9_ok : checkCert spec_g 59464999701 59997272401 hits_g_9 cert_g_9 = true := rfl

set_option maxRecDepth 20000 in
lemma hits_g_9_sub : isSubseq hits_g_9 hitList = true := rfl

def hits_g_10 : List ℕ := [
  59998399989, 59998399990, 59998399991, 59998399992, 59998399993, 59998399994, 59998399995, 59998399996, 59998399997, 59998399998, 68888888888, 69486799989, 69486799990, 69486799991, 69486799992,
  69486799993, 69486799994, 69486799995, 69486799996, 69486799997, 69486799998
]

set_option maxRecDepth 20000 in
def cert_g_10 : List ℕ := [
  56279, 32530, 13131, 4923, 2482, 2445, 3240, 4184, 4806, 1461, 472, 645, 701, 140, 65,
  75, 9, 10, 1, 7, 70, 310, 1090, 3420, 8090, 20490, 47674, 97476, 193550, 185210,
  148355, 294246, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 600001, 400001, 200000,
  100000, 50000, 20000, 8000, 2401, 2081, 2692, 3528, 5244, 3238, 949, 866, 701, 140, 65,
  75, 9, 10, 1000, 1000, 1000, 1000, 1201, 1541, 1945, 3223, 4582, 5900, 8680, 12308,
  16969, 24066, 37697, 36510, 14523, 5780, 2683, 2421, 3204, 4144, 4991, 1499, 467, 666, 701,
  140, 65, 75, 9, 10, 1, 7, 70, 310, 1090, 3420, 8090, 20490, 47674, 97476,
  193550, 385210, 561425, 929535, 1586538, 2647355, 2697959, 4597298, 5991367, 8880275, 12449478, 17742528, 22976332, 21227420, 30444272,
  44096393, 48397238, 60276285, 80864737, 101093779, 119464856, 151897926, 119132423, 97520035, 123926277, 148707480, 184275390, 235088000, 215661781, 221038082,
  279957944, 343175118, 303782434, 377451859, 439664205, 459106184, 540440086, 584111304, 605930255, 763086377, 821190257, 622728693, 663334320, 0, 111111111,
  100000001, 80000000, 56000001, 48599999, 38700001, 32649999, 22620000, 16078001, 21070401, 14638481, 10815173, 7506549, 5131127, 3403844, 2091431,
  2246493, 1318900, 828081, 450491, 320688, 158166, 82463, 43770, 17147, 7134, 2465, 2167, 2888, 3728, 5819,
  2173, 629, 790, 701, 140, 65, 75, 9, 10, 1000, 1000, 1000, 1000, 1201, 1541,
  1945, 3223, 4582, 5900, 8680, 12308, 16969, 24066, 37697, 36510, 14523, 5780, 2683, 2421, 3204,
  4144, 4991, 1499, 467, 666, 701, 140, 65, 75, 9, 10, 1, 7, 70, 310,
  1090, 3420, 8090, 20490, 47674, 97476, 193550, 385210, 561425, 929535, 1050512, 701140, 999998, 1799990, 2999990,
  3871592, 3044282, 1895613, 1193520, 734255, 460760, 799989, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 200001, 1000000, 1000000, 2400001, 2400000, 1400001, 899999, 550000, 270000, 238000, 114401, 56279, 32530,
  13131, 4923, 2482, 2445, 3240, 4184, 4806, 1461, 472, 645, 701, 140, 65, 75, 9,
  10, 1, 7, 70, 310, 1090, 3420, 8090, 20490, 47674, 97476, 193550, 185210, 148355, 294246
]

set_option maxRecDepth 20000 in
lemma cert_g_10_ok : checkCert spec_g 59997272402 69498399988 hits_g_10 cert_g_10 = true := rfl

set_option maxRecDepth 20000 in
lemma hits_g_10_sub : isSubseq hits_g_10 hitList = true := rfl

def hits_g_11 : List ℕ := [
  69498399989, 69498399990, 69498399991, 69498399992, 69498399993, 69498399994, 69498399995, 69498399996, 69498399997, 69498399998, 69882536171, 69882536172, 69986799989, 69986799990, 69986799991,
  69986799992, 69986799993, 69986799994, 69986799995, 69986799996, 69986799997, 69986799998, 69998399989, 69998399990, 69998399991, 69998399992, 69998399993, 69998399994, 69998399995, 69998399996,
  69998399997, 69998399998
]

set_option maxRecDepth 20000 in
def cert_g_11 : List ℕ := [
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 600001, 400001, 200000, 100000, 50000,
  20000, 8000, 2401, 2081, 2692, 3528, 5244, 3238, 949, 866, 701, 140, 65, 75, 9,
  10, 1000, 1000, 1000, 1000, 1201, 1541, 1945, 3223, 4582, 5900, 8680, 12308, 16969, 24066,
  37697, 36510, 14523, 5780, 2683, 2421, 3204, 4144, 4991, 1499, 467, 666, 701, 140, 65,
  75, 9, 10, 1, 7, 70, 310, 1090, 3420, 8090, 20490, 47674, 97476, 193550, 385210,
  561425, 929535, 1586538, 2647355, 2697959, 4597298, 5991367, 8880275, 12449478, 17742528, 22976332, 21227420, 30444272, 44096393, 48397238,
  60276285, 41447902, 24033825, 14352953, 8373793, 4580969, 2133451, 818021, 536171, 0, 0, 463827, 1000000, 2400001, 6200002,
  14500001, 17149997, 12270000, 8338000, 6022402, 4632484, 2741976, 1921430, 1903567, 1152067, 680656, 442129, 216630, 107023, 52467,
  31364, 12444, 4685, 2438, 2447, 3242, 4186, 4786, 1459, 472, 645, 701, 140, 65, 75,
  9, 10, 1000, 1000, 1000, 1000, 1201, 1541, 1945, 3223, 4582, 5900, 8680, 12308, 16969,
  24066, 37697, 36510, 14523, 5780, 2683, 2421, 3204, 4144, 4991, 1499, 467, 666, 701, 140,
  65, 75, 9, 10, 1, 7, 70, 310, 1090, 3420, 8090, 20490, 47674, 97476, 193550,
  385210, 561425, 929535, 1050512, 701140, 999998, 1799990, 2999990, 3871592, 3044282, 1895613, 1193520, 734255, 460760, 799989,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 200001, 1000000, 1000000, 2400001, 2400000,
  1400001, 899999, 550000, 270000, 238000, 114401, 56279, 32530, 13131, 4923, 2482, 2445, 3240, 4184, 4806,
  1461, 472, 645, 701, 140, 65, 75, 9, 10, 1, 7, 70, 310, 1090, 3420,
  8090, 20490, 47674, 97476, 193550, 185210, 148355, 294246, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 600001, 400001, 200000, 100000, 50000, 20000, 8000, 2401, 2081, 2692, 3528, 5244,
  3238, 949, 866, 701, 140, 65, 75, 9, 10, 1000, 1000, 1000, 1000, 1201, 1541,
  1945, 3223, 4582, 5900, 8680, 12308, 16969, 24066, 37697, 36510, 14523, 5780, 2683, 2421, 3204
]

set_option maxRecDepth 20000 in
lemma cert_g_11_ok : checkCert spec_g 69498399989 69999987232 hits_g_11 cert_g_11 = true := rfl

set_option maxRecDepth 20000 in
lemma hits_g_11_sub : isSubseq hits_g_11 hitList = true := rfl

def hits_g_12 : List ℕ := [
  78888888888, 79486799989, 79486799990, 79486799991, 79486799992, 79486799993, 79486799994, 79486799995, 79486799996, 79486799997, 79486799998, 79498399989, 79498399990, 79498399991, 79498399992,
  79498399993, 79498399994, 79498399995, 79498399996, 79498399997, 79498399998
]

set_option maxRecDepth 20000 in
def cert_g_12 : List ℕ := [
  4144, 4991, 1499, 467, 666, 701, 140, 65, 75, 9, 10, 1, 7, 70, 310,
  1090, 3420, 8090, 20490, 47674, 97476, 193550, 385210, 561425, 929535, 1586538, 2647355, 2697959, 4597298, 5991367,
  8880275, 12449478, 17742528, 22976332, 21227420, 30444272, 44096393, 48397238, 60276285, 80864737, 101093779, 119464856, 151897926, 119132423, 97520035,
  123926277, 148707480, 184275390, 235088000, 215661781, 221038082, 279957944, 343175118, 303782434, 377451859, 439664205, 459106184, 540440086, 584111304, 605930255,
  763086377, 821190257, 622728693, 663334320, 0, 111111111, 100000001, 80000000, 56000001, 48599999, 38700001, 32649999, 22620000, 16078001, 21070401,
  14638481, 10815173, 7506549, 5131127, 3403844, 2091431, 2246493, 1318900, 828081, 450491, 320688, 158166, 82463, 43770, 17147,
  7134, 2465, 2167, 2888, 3728, 5819, 2173, 629, 790, 701, 140, 65, 75, 9, 10,
  1000, 1000, 1000, 1000, 1201, 1541, 1945, 3223, 4582, 5900, 8680, 12308, 16969, 24066, 37697,
  36510, 14523, 5780, 2683, 2421, 3204, 4144, 4991, 1499, 467, 666, 701, 140, 65, 75,
  9, 10, 1, 7, 70, 310, 1090, 3420, 8090, 20490, 47674, 97476, 193550, 385210, 561425,
  929535, 1050512, 701140, 999998, 1799990, 2999990, 3871592, 3044282, 1895613, 1193520, 734255, 460760, 799989, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 200001, 1000000, 1000000, 2400001, 2400000, 1400001, 899999,
  550000, 270000, 238000, 114401, 56279, 32530, 13131, 4923, 2482, 2445, 3240, 4184, 4806, 1461, 472,
  645, 701, 140, 65, 75, 9, 10, 1, 7, 70, 310, 1090, 3420, 8090, 20490,
  47674, 97476, 193550, 185210, 148355, 294246, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 600001, 400001, 200000, 100000, 50000, 20000, 8000, 2401, 2081, 2692, 3528, 5244, 3238, 949,
  866, 701, 140, 65, 75, 9, 10, 1000, 1000, 1000, 1000, 1201, 1541, 1945, 3223,
  4582, 5900, 8680, 12308, 16969, 24066, 37697, 36510, 14523, 5780, 2683, 2421, 3204, 4144, 4991,
  1499, 467, 666, 701, 140, 65, 75, 9, 10, 1, 7, 70, 310, 1090, 3420,
  8090, 20490, 47674, 97476, 193550, 385210, 561425, 929535, 1586538, 2647355, 2697959, 4597298, 5991367, 8880275, 12449478
]

set_option maxRecDepth 20000 in
lemma cert_g_12_ok : checkCert spec_g 69999987233 79541098617 hits_g_12 cert_g_12 = true := rfl

set_option maxRecDepth 20000 in
lemma hits_g_12_sub : isSubseq hits_g_12 hitList = true := rfl

def hits_g_13 : List ℕ := [
  79882536171, 79882536172, 79986799989, 79986799990, 79986799991, 79986799992, 79986799993, 79986799994, 79986799995, 79986799996, 79986799997, 79986799998, 79998399989, 79998399990, 79998399991,
  79998399992, 79998399993, 79998399994, 79998399995, 79998399996, 79998399997, 79998399998
]

set_option maxRecDepth 20000 in
def cert_g_13 : List ℕ := [
  17742528, 22976332, 21227420, 30444272, 44096393, 48397238, 60276285, 41447902, 24033825, 14352953, 8373793, 4580969, 2133451, 818021, 536171,
  0, 0, 463827, 1000000, 2400001, 6200002, 14500001, 17149997, 12270000, 8338000, 6022402, 4632484, 2741976, 1921430, 1903567,
  1152067, 680656, 442129, 216630, 107023, 52467, 31364, 12444, 4685, 2438, 2447, 3242, 4186, 4786, 1459,
  472, 645, 701, 140, 65, 75, 9, 10, 1000, 1000, 1000, 1000, 1201, 1541, 1945,
  3223, 4582, 5900, 8680, 12308, 16969, 24066, 37697, 36510, 14523, 5780, 2683, 2421, 3204, 4144,
  4991, 1499, 467, 666, 701, 140, 65, 75, 9, 10, 1, 7, 70, 310, 1090,
  3420, 8090, 20490, 47674, 97476, 193550, 385210, 561425, 929535, 1050512, 701140, 999998, 1799990, 2999990, 3871592,
  3044282, 1895613, 1193520, 734255, 460760, 799989, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 200001, 1000000, 1000000, 2400001, 2400000, 1400001, 899999, 550000, 270000, 238000, 114401, 56279, 32530, 13131,
  4923, 2482, 2445, 3240, 4184, 4806, 1461, 472, 645, 701, 140, 65, 75, 9, 10,
  1, 7, 70, 310, 1090, 3420, 8090, 20490, 47674, 97476, 193550, 185210, 148355, 294246, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 600001, 400001, 200000, 100000, 50000, 20000,
  8000, 2401, 2081, 2692, 3528, 5244, 3238, 949, 866, 701, 140, 65, 75, 9, 10,
  1000, 1000, 1000, 1000, 1201, 1541, 1945, 3223, 4582, 5900, 8680, 12308, 16969, 24066, 37697,
  36510, 14523, 5780, 2683, 2421, 3204, 4144, 4991, 1499, 467, 666, 701, 140, 65, 75,
  9, 10, 1000000000, 1000000000, 1800000001, 3340000002, 6408000001, 9584800001, 9669800001, 9641500001, 9706349994, 9764770000, 9814888000, 9750944401, 9796620681,
  9835855829, 10989061594, 19778905595, 19798343922, 19756016003, 19808621803, 19846152464, 29882681767, 29897642547, 29889571321, 30602259783, 39820803642, 39858095119, 49887253288, 49911364247,
  59868150601, 59857020721, 69879755635, 70351111651, 130636766122, 191242851944, 209656614530, 232062478942, 259520968473, 353530608123, 419205282546, 459264243065, 609414516907, 669430657080, 834202760812,
  1020064444886, 1220091063205, 1440074100896, 2688448846717, 3256809467430, 3923956204660, 5437933339992, 6819327315140, 9199359300699, 12019490878753, 15419494368867, 19459595587677, 32533186402491, 45859240793536, 59049388497113,
  86849412049122, 123239464970065, 169859539237673, 240849568572491, 155637591471427
]

set_option maxRecDepth 20000 in
lemma cert_g_13_ok : checkCert spec_g 79541098618 1001001001001998 hits_g_13 cert_g_13 = true := rfl

set_option maxRecDepth 20000 in
lemma hits_g_13_sub : isSubseq hits_g_13 hitList = true := rfl

lemma letter_complete_g : ∀ n, 1 ≤ n → n ≤ targetT → letterHit n 'g' → n ∈ hitList := by
  intro n h1 h2 hh

  by_cases h_0 : n ≤ 9879048527

  · exact isSubseq_sound hits_g_0_sub n (checkCert_sound valid_g (by omega) cert_g_0_ok n (by omega) h_0 hh)

  by_cases h_1 : n ≤ 19464795407

  · exact isSubseq_sound hits_g_1_sub n (checkCert_sound valid_g (by omega) cert_g_1_ok n (by omega) h_1 hh)

  by_cases h_2 : n ≤ 19965372177

  · exact isSubseq_sound hits_g_2_sub n (checkCert_sound valid_g (by omega) cert_g_2_ok n (by omega) h_2 hh)

  by_cases h_3 : n ≤ 29496100000

  · exact isSubseq_sound hits_g_3_sub n (checkCert_sound valid_g (by omega) cert_g_3_ok n (by omega) h_3 hh)

  by_cases h_4 : n ≤ 29999770000

  · exact isSubseq_sound hits_g_4_sub n (checkCert_sound valid_g (by omega) cert_g_4_ok n (by omega) h_4 hh)

  by_cases h_5 : n ≤ 39499973144

  · exact isSubseq_sound hits_g_5_sub n (checkCert_sound valid_g (by omega) cert_g_5_ok n (by omega) h_5 hh)

  by_cases h_6 : n ≤ 41413141988

  · exact isSubseq_sound hits_g_6_sub n (checkCert_sound valid_g (by omega) cert_g_6_ok n (by omega) h_6 hh)

  by_cases h_7 : n ≤ 49964799700

  · exact isSubseq_sound hits_g_7_sub n (checkCert_sound valid_g (by omega) cert_g_7_ok n (by omega) h_7 hh)

  by_cases h_8 : n ≤ 59464999700

  · exact isSubseq_sound hits_g_8_sub n (checkCert_sound valid_g (by omega) cert_g_8_ok n (by omega) h_8 hh)

  by_cases h_9 : n ≤ 59997272401

  · exact isSubseq_sound hits_g_9_sub n (checkCert_sound valid_g (by omega) cert_g_9_ok n (by omega) h_9 hh)

  by_cases h_10 : n ≤ 69498399988

  · exact isSubseq_sound hits_g_10_sub n (checkCert_sound valid_g (by omega) cert_g_10_ok n (by omega) h_10 hh)

  by_cases h_11 : n ≤ 69999987232

  · exact isSubseq_sound hits_g_11_sub n (checkCert_sound valid_g (by omega) cert_g_11_ok n (by omega) h_11 hh)

  by_cases h_12 : n ≤ 79541098617

  · exact isSubseq_sound hits_g_12_sub n (checkCert_sound valid_g (by omega) cert_g_12_ok n (by omega) h_12 hh)

  exact isSubseq_sound hits_g_13_sub n (checkCert_sound valid_g (by omega) cert_g_13_ok n (by omega) h2 hh)

def hits_h : List ℕ := [
  243, 244, 245, 246, 247, 248
]

def cert_h : List ℕ := [
  2, 10, 22, 52, 47, 35, 21, 18, 15, 10, 4, 2, 1, 1, 1,
  1, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 2, 2, 2,
  3, 3, 4, 5, 6, 8, 18, 29, 70, 162, 224, 319, 889, 2001, 6001,
  16001, 43001, 126502, 466714, 1916425, 7669195, 32607559, 146491857, 734458782, 4159030168, 23772213012, 135642385356, 867521629096, 6151048161775, 43968743156905,
  326743732422541, 623105458197108
]

set_option maxRecDepth 20000 in
lemma cert_h_ok : checkCert spec_h 1 1001001001001998 hits_h cert_h = true := rfl

set_option maxRecDepth 20000 in
lemma hits_h_sub : isSubseq hits_h hitList = true := rfl

lemma letter_complete_h : ∀ n, 1 ≤ n → n ≤ targetT → letterHit n 'h' → n ∈ hitList := by
  intro n h1 h2 hh
  exact isSubseq_sound hits_h_sub n (checkCert_sound valid_h (by omega) cert_h_ok n h1 h2 hh)

def hits_i : List ℕ := [
  559
]

def cert_i : List ℕ := [
  4, 8, 16, 17, 14, 15, 13, 10, 18, 22, 23, 24, 23, 31, 29,
  28, 41, 43, 52, 52, 35, 19, 12, 6, 2, 1, 0, 1, 2, 8,
  15, 26, 51, 95, 121, 191, 300, 273, 384, 605, 682, 895, 1217, 1925, 4125,
  7359, 13562, 25280, 58455, 133067, 289371, 684505, 2326265, 10663511, 54357583, 302202818, 1672082098, 12121746455, 101055523269, 892366164180,
  8303573270348, 96488116348561, 895201725093836
]

set_option maxRecDepth 20000 in
lemma cert_i_ok : checkCert spec_i 1 1001001001001998 hits_i cert_i = true := rfl

set_option maxRecDepth 20000 in
lemma hits_i_sub : isSubseq hits_i hitList = true := rfl

lemma letter_complete_i : ∀ n, 1 ≤ n → n ≤ targetT → letterHit n 'i' → n ∈ hitList := by
  intro n h1 h2 hh
  exact isSubseq_sound hits_i_sub n (checkCert_sound valid_i (by omega) cert_i_ok n h1 h2 hh)

def hits_j : List ℕ := []

def cert_j : List ℕ := [
  1001001001001998
]

set_option maxRecDepth 20000 in
lemma cert_j_ok : checkCert spec_j 1 1001001001001998 hits_j cert_j = true := rfl

set_option maxRecDepth 20000 in
lemma hits_j_sub : isSubseq hits_j hitList = true := rfl

lemma letter_complete_j : ∀ n, 1 ≤ n → n ≤ targetT → letterHit n 'j' → n ∈ hitList := by
  intro n h1 h2 hh
  exact isSubseq_sound hits_j_sub n (checkCert_sound valid_j (by omega) cert_j_ok n h1 h2 hh)

def hits_k : List ℕ := []

def cert_k : List ℕ := [
  1001001001001998
]

set_option maxRecDepth 20000 in
lemma cert_k_ok : checkCert spec_k 1 1001001001001998 hits_k cert_k = true := rfl

set_option maxRecDepth 20000 in
lemma hits_k_sub : isSubseq hits_k hitList = true := rfl

lemma letter_complete_k : ∀ n, 1 ≤ n → n ≤ targetT → letterHit n 'k' → n ∈ hitList := by
  intro n h1 h2 hh
  exact isSubseq_sound hits_k_sub n (checkCert_sound valid_k (by omega) cert_k_ok n h1 h2 hh)

def hits_l : List ℕ := [
  1921566, 1921567
]

def cert_l : List ℕ := [
  999, 10763, 276348, 832735, 800720, 0, 0, 78432, 1000000, 1120001, 2286402, 4662532, 9581251, 21477191, 43813926,
  89380130, 184335864, 380044444, 783289778, 2657894390, 10783893446, 45762929654, 185706235208, 757595191538, 3094378845492, 18801746225862, 116240979203688, 708279852390202, 153580015201000
]

set_option maxRecDepth 20000 in
lemma cert_l_ok : checkCert spec_l 1 1001001001001998 hits_l cert_l = true := rfl

set_option maxRecDepth 20000 in
lemma hits_l_sub : isSubseq hits_l hitList = true := rfl

lemma letter_complete_l : ∀ n, 1 ≤ n → n ≤ targetT → letterHit n 'l' → n ∈ hitList := by
  intro n h1 h2 hh
  exact isSubseq_sound hits_l_sub n (checkCert_sound valid_l (by omega) cert_l_ok n h1 h2 hh)

def hits_m : List ℕ := []

def cert_m : List ℕ := [
  1001001001001998
]

set_option maxRecDepth 20000 in
lemma cert_m_ok : checkCert spec_m 1 1001001001001998 hits_m cert_m = true := rfl

set_option maxRecDepth 20000 in
lemma hits_m_sub : isSubseq hits_m hitList = true := rfl

lemma letter_complete_m : ∀ n, 1 ≤ n → n ≤ targetT → letterHit n 'm' → n ∈ hitList := by
  intro n h1 h2 hh
  exact isSubseq_sound hits_m_sub n (checkCert_sound valid_m (by omega) cert_m_ok n h1 h2 hh)

def hits_n : List ℕ := [
  1, 29, 31, 108, 109
]

def cert_n : List ℕ := [
  0, 5, 6, 5, 3, 2, 2, 2, 1, 1, 0, 1, 0, 5, 12,
  22, 21, 9, 4, 2, 1, 0, 0, 3, 8, 27, 73, 194, 361, 746,
  2684, 9104, 34229, 138011, 723429, 3801464, 25035403, 187461862, 1566570843, 14849215478, 150457177209, 1690753158845, 21457483290126, 292400466511078, 685285207870712
]

set_option maxRecDepth 20000 in
lemma cert_n_ok : checkCert spec_n 1 1001001001001998 hits_n cert_n = true := rfl

set_option maxRecDepth 20000 in
lemma hits_n_sub : isSubseq hits_n hitList = true := rfl

lemma letter_complete_n : ∀ n, 1 ≤ n → n ≤ targetT → letterHit n 'n' → n ∈ hitList := by
  intro n h1 h2 hh
  exact isSubseq_sound hits_n_sub n (checkCert_sound valid_n (by omega) cert_n_ok n h1 h2 hh)

def hits_o : List ℕ := [
  1, 2, 249, 250, 251, 1174
]

def cert_o : List ℕ := [
  0, 0, 1, 10, 28, 60, 43, 29, 23, 19, 15, 10, 5, 2, 1,
  0, 0, 0, 1, 2, 3, 3, 3, 5, 6, 9, 11, 15, 8, 1,
  2, 3, 10, 12, 28, 43, 28, 19, 15, 12, 10, 39, 101, 251, 196,
  86, 0, 825, 1361, 3381, 6660, 11196, 22447, 51024, 103670, 314735, 844338, 2665032, 10511309, 36964583,
  144143465, 632279381, 2563094008, 14775440536, 76375719696, 418437741582, 2563420572767, 18566985389234, 127484235863551, 851873379256043
]

set_option maxRecDepth 20000 in
lemma cert_o_ok : checkCert spec_o 1 1001001001001998 hits_o cert_o = true := rfl

set_option maxRecDepth 20000 in
lemma hits_o_sub : isSubseq hits_o hitList = true := rfl

lemma letter_complete_o : ∀ n, 1 ≤ n → n ≤ targetT → letterHit n 'o' → n ∈ hitList := by
  intro n h1 h2 hh
  exact isSubseq_sound hits_o_sub n (checkCert_sound valid_o (by omega) cert_o_ok n h1 h2 hh)

def hits_p : List ℕ := []

def cert_p : List ℕ := [
  1001001001001998
]

set_option maxRecDepth 20000 in
lemma cert_p_ok : checkCert spec_p 1 1001001001001998 hits_p cert_p = true := rfl

set_option maxRecDepth 20000 in
lemma hits_p_sub : isSubseq hits_p hitList = true := rfl

lemma letter_complete_p : ∀ n, 1 ≤ n → n ≤ targetT → letterHit n 'p' → n ∈ hitList := by
  intro n h1 h2 hh
  exact isSubseq_sound hits_p_sub n (checkCert_sound valid_p (by omega) cert_p_ok n h1 h2 hh)

def hits_q : List ℕ := []

def cert_q : List ℕ := [
  1001001001001998
]

set_option maxRecDepth 20000 in
lemma cert_q_ok : checkCert spec_q 1 1001001001001998 hits_q cert_q = true := rfl

set_option maxRecDepth 20000 in
lemma hits_q_sub : isSubseq hits_q hitList = true := rfl

lemma letter_complete_q : ∀ n, 1 ≤ n → n ≤ targetT → letterHit n 'q' → n ∈ hitList := by
  intro n h1 h2 hh
  exact isSubseq_sound hits_q_sub n (checkCert_sound valid_q (by omega) cert_q_ok n h1 h2 hh)

def hits_r : List ℕ := [
  240, 241
]

def cert_r : List ℕ := [
  2, 10, 21, 30, 55, 30, 24, 20, 17, 14, 9, 4, 2, 1, 0,
  0, 1, 2, 6, 11, 13, 17, 19, 34, 91, 211, 368, 490, 803, 1031,
  1916, 4513, 6915, 12377, 20473, 54343, 96709, 280924, 999821, 2999217, 10477969, 33888337, 126564010, 502200042, 2408869273,
  10797476511, 51492797135, 262763049222, 1530656836757, 10175403236936, 73165179278093, 548076530823421, 367725091023746
]

set_option maxRecDepth 20000 in
lemma cert_r_ok : checkCert spec_r 1 1001001001001998 hits_r cert_r = true := rfl

set_option maxRecDepth 20000 in
lemma hits_r_sub : isSubseq hits_r hitList = true := rfl

lemma letter_complete_r : ∀ n, 1 ≤ n → n ≤ targetT → letterHit n 'r' → n ∈ hitList := by
  intro n h1 h2 hh
  exact isSubseq_sound hits_r_sub n (checkCert_sound valid_r (by omega) cert_r_ok n h1 h2 hh)

def hits_s : List ℕ := [
  1716
]

def cert_s : List ℕ := [
  5, 21, 45, 104, 287, 302, 355, 596, 0, 283, 1000, 1000, 1401, 2161, 4977,
  8409, 15571, 27324, 53172, 112218, 222487, 440005, 1092010, 2384222, 5157686, 13309292, 31403967, 74976361, 200881096, 521765092,
  1551398222, 4241443741, 12504367205, 38409716883, 114983805907, 376829044372, 1198242134041, 4181072242235, 14231656551526, 52320721179403, 200270474905955, 728249462351058
]

set_option maxRecDepth 20000 in
lemma cert_s_ok : checkCert spec_s 1 1001001001001998 hits_s cert_s = true := rfl

set_option maxRecDepth 20000 in
lemma hits_s_sub : isSubseq hits_s hitList = true := rfl

lemma letter_complete_s : ∀ n, 1 ≤ n → n ≤ targetT → letterHit n 's' → n ∈ hitList := by
  intro n h1 h2 hh
  exact isSubseq_sound hits_s_sub n (checkCert_sound valid_s (by omega) cert_s_ok n h1 h2 hh)

def hits_t : List ℕ := [
  23, 24
]

def cert_t : List ℕ := [
  1, 1, 5, 6, 6, 2, 1, 0, 0, 1, 2, 4, 9, 20, 26,
  34, 32, 61, 82, 207, 384, 617, 1558, 5160, 14896, 57913, 246340, 1113885, 4883137, 23133992,
  133343115, 769156056, 4684736824, 30135829443, 228566804511, 1753623573024, 14494725882112, 135346965951747, 849141366266782
]

set_option maxRecDepth 20000 in
lemma cert_t_ok : checkCert spec_t 1 1001001001001998 hits_t cert_t = true := rfl

set_option maxRecDepth 20000 in
lemma hits_t_sub : isSubseq hits_t hitList = true := rfl

lemma letter_complete_t : ∀ n, 1 ≤ n → n ≤ targetT → letterHit n 't' → n ∈ hitList := by
  intro n h1 h2 hh
  exact isSubseq_sound hits_t_sub n (checkCert_sound valid_t (by omega) cert_t_ok n h1 h2 hh)

def hits_u : List ℕ := [
  453, 454
]

def cert_u : List ℕ := [
  3, 30, 87, 79, 72, 65, 59, 30, 15, 7, 3, 1, 1, 0, 0,
  2, 4, 9, 20, 40, 54, 59, 65, 72, 79, 87, 96, 958, 1201, 2422,
  6186, 12991, 29081, 63270, 156918, 501546, 1705793, 5437274, 18413233, 60803023, 200509309, 849173314, 3650679440, 16581696705, 72396949490,
  318334790809, 1724622755427, 9299774771604, 51246003920321, 281740077398465, 656578421222177
]

set_option maxRecDepth 20000 in
lemma cert_u_ok : checkCert spec_u 1 1001001001001998 hits_u cert_u = true := rfl

set_option maxRecDepth 20000 in
lemma hits_u_sub : isSubseq hits_u hitList = true := rfl

lemma letter_complete_u : ∀ n, 1 ≤ n → n ≤ targetT → letterHit n 'u' → n ∈ hitList := by
  intro n h1 h2 hh
  exact isSubseq_sound hits_u_sub n (checkCert_sound valid_u (by omega) cert_u_ok n h1 h2 hh)

def hits_v_0 : List ℕ := [
  735759, 1105805, 1105806, 1105807, 1107784, 1107785, 1584503, 1584504, 1707940, 1707941, 2217709, 2217710
]

set_option maxRecDepth 20000 in
def cert_v_0 : List ℕ := [
  4, 12, 54, 166, 330, 611, 1324, 2363, 2361, 3181, 2424, 4293, 6639, 9032, 12786,
  18230, 13813, 17511, 22223, 30549, 30842, 40436, 53785, 64106, 74894, 89385, 51896, 24953, 14013, 8333,
  11094, 15111, 20803, 25696, 25335, 15070, 9289, 4910, 3180, 2125, 1411, 739, 446, 0, 240,
  1000, 1000, 2381, 3521, 5410, 10087, 17215, 35665, 53209, 37304, 36667, 27569, 19178, 23718, 17151,
  12791, 9487, 6742, 4495, 3285, 1724, 1436, 1178, 1534, 818, 934, 1366, 2182, 3308, 6885,
  5422, 4538, 2513, 2805, 1661, 899, 478, 198, 159, 101, 31, 5, 2, 3, 12,
  12, 56, 172, 277, 443, 778, 0, 0, 0, 192, 61, 13, 6, 8, 2,
  5, 17, 63, 200, 312, 400, 697, 0, 0, 214, 81, 27, 6, 2, 1,
  8, 40, 111, 257, 284, 741, 1287, 949, 714, 492, 743, 1554, 2180, 3115, 4987,
  6999, 9924, 13457, 16221, 12537, 16825, 23128, 31701, 30629, 40791, 48915, 62001, 66793, 38548, 22247,
  9566, 3387, 1708, 1148, 896, 1000, 503, 0, 0, 495, 1000, 1861, 3693, 5631, 9714,
  9641, 7825, 4982, 4547, 2414, 2148, 2061, 1060, 589, 300, 93, 89, 70, 43, 51,
  60, 14, 11, 2, 1, 5, 20, 53, 193, 399, 855, 942, 633, 1024, 976,
  1045, 2067, 3938, 3825, 6656, 6328, 3796, 1916, 990, 646, 793, 536, 1021, 2001, 2223,
  2144, 4092, 5400, 4886, 3023, 1487, 714, 413, 0, 0, 58, 1000, 1000, 1101, 1743,
  4422, 7013, 11329, 19747, 33510, 68342, 60134, 53773, 39246, 36847, 27034, 22812, 22482, 17353, 11950,
  9100, 6559, 3298, 3612, 3336, 5110, 9750, 7074, 4593, 3318, 1725, 1845, 1967, 1012, 863,
  1121, 1546, 774, 343, 295, 108, 33, 8, 2, 5, 22, 55, 173, 221, 322,
  681, 0, 0, 289, 181, 58, 13, 2, 1, 2, 10, 10, 35, 123, 141,
  189, 492, 921, 1696, 3220, 2768, 5243, 6443, 8677, 13150, 13108, 10618, 13284, 18172, 25900
]

set_option maxRecDepth 20000 in
lemma cert_v_0_ok : checkCert spec_v 1 2342456 hits_v_0 cert_v_0 = true := rfl

set_option maxRecDepth 20000 in
lemma hits_v_0_sub : isSubseq hits_v_0 hitList = true := rfl

def hits_v_1 : List ℕ := [
  2568701, 2568702, 3541279, 3541280, 3541281, 3541282, 3541283, 3541284, 3541285, 4512596, 4512597
]

set_option maxRecDepth 20000 in
def cert_v_1 : List ℕ := [
  31333, 33997, 47749, 48154, 27218, 16048, 9346, 5474, 3496, 1773, 955, 701, 0, 0, 297,
  1000, 1000, 2211, 5506, 15836, 27160, 26332, 19445, 13324, 19439, 14074, 25240, 43127, 83136, 77606,
  65627, 57541, 41343, 40060, 29475, 27904, 21672, 16784, 11546, 8173, 5799, 4937, 6833, 11219, 7676,
  5981, 4056, 3052, 3552, 1795, 1857, 981, 505, 355, 106, 31, 17, 5, 1, 6,
  30, 92, 111, 158, 255, 599, 1140, 950, 1107, 916, 1087, 2105, 4144, 4398, 6554,
  9656, 12337, 8815, 8549, 11413, 15010, 21034, 29722, 26870, 21956, 12740, 7127, 4360, 2127, 1160,
  810, 538, 805, 279, 0, 0, 0, 0, 0, 0, 0, 714, 1000, 1000, 1441,
  2525, 5430, 8154, 14327, 30476, 49812, 36440, 35602, 55344, 103548, 101402, 83536, 61729, 52462, 47702,
  34387, 25461, 27073, 20809, 14550, 10415, 7327, 8721, 12452, 8487, 6208, 5224, 4616, 3330, 1739,
  865, 1029, 929, 989, 945, 457, 336, 110, 34, 7, 2, 3, 12, 29, 40,
  33, 25, 15, 22, 66, 71, 51, 175, 533, 1018, 1999, 1983, 1904, 3564, 5029,
  7866, 10658, 9031, 4646, 6380, 9518, 8336, 4308, 2746, 1258, 523, 322, 0, 0, 402,
  1000, 1141, 1691, 2616, 4826, 7322, 13092, 21756, 37794, 69874, 54775, 75757, 133692, 108146, 953518,
  1120001, 1237201, 2090133, 2115071, 3757152, 4261359, 5378284, 6481153, 7557151, 9800631, 12035020, 14266718, 23601958, 32954966, 40616209,
  52679239, 72475593, 98881228, 131192605, 200972486, 367964943, 562296922, 842180366, 1226970283, 1957488164, 3664024033, 6880928575, 12553558904, 22284607965, 38046290725,
  76207344398, 131877563923, 249676668537, 501746554381, 1076743493969, 2182732085419, 4418272890750, 11054270144404, 25598350303573, 56498853554855, 136977977629710, 319433443494672, 442711733488370
]

set_option maxRecDepth 20000 in
lemma cert_v_1_ok : checkCert spec_v 2342457 1001001001001998 hits_v_1 cert_v_1 = true := rfl

set_option maxRecDepth 20000 in
lemma hits_v_1_sub : isSubseq hits_v_1 hitList = true := rfl

lemma letter_complete_v : ∀ n, 1 ≤ n → n ≤ targetT → letterHit n 'v' → n ∈ hitList := by
  intro n h1 h2 hh

  by_cases h_0 : n ≤ 2342456

  · exact isSubseq_sound hits_v_0_sub n (checkCert_sound valid_v (by omega) cert_v_0_ok n (by omega) h_0 hh)

  exact isSubseq_sound hits_v_1_sub n (checkCert_sound valid_v (by omega) cert_v_1_ok n (by omega) h2 hh)

def hits_w_0 : List ℕ := [
  28263827, 28263828, 242463827, 242463828, 528263827, 528263828, 2222222222
]

set_option maxRecDepth 20000 in
def cert_w_0 : List ℕ := [
  1, 10, 16, 96, 142, 556, 1360, 1730, 5616, 11660, 8134, 18290, 45143, 89370, 69478,
  51144, 102976, 207124, 410127, 609284, 618721, 749021, 263828, 459860, 709134, 1223290, 2057416, 3496078, 4061621, 5508124,
  2805521, 1737805, 1093219, 724017, 860087, 263827, 0, 0, 736171, 1000000, 1000001, 600000, 400000, 999999, 800001,
  500000, 350000, 180000, 92000, 38602, 23619, 10045, 4058, 1244, 349, 65, 17, 1, 1, 10,
  16, 96, 142, 556, 1360, 1730, 5616, 11660, 8134, 18290, 45143, 89370, 69478, 51144, 102976,
  207124, 410127, 609284, 1021957, 1656327, 2761404, 3058004, 5090887, 6808277, 9617918, 14445254, 20688636, 22448739, 24419141, 34250280,
  30164064, 13879616, 6151620, 3832290, 2363599, 1502443, 933244, 481589, 256280, 0, 0, 536171, 1000000, 1400001, 2300001,
  3650001, 5880002, 10352007, 17592614, 30090430, 35936517, 34500519, 24748620, 16879530, 19472097, 16298775, 11749209, 8079844, 5772038, 3548647,
  2381128, 2190619, 1289420, 742603, 477803, 340789, 166743, 86040, 40801, 20263, 8056, 3406, 1084, 315, 63,
  15, 1, 1, 10, 16, 96, 142, 556, 1360, 1730, 5616, 11660, 8134, 18290, 45143,
  89370, 69478, 51144, 102976, 207124, 410127, 609284, 618721, 749021, 263828, 459860, 709134, 1223290, 2057416, 3496078,
  4061621, 5508124, 2805521, 1737805, 1093219, 724017, 860087, 263827, 0, 0, 736171, 1000000, 1000001, 600000, 400000,
  999999, 800001, 500000, 350000, 180000, 92000, 38602, 23619, 10045, 4058, 1244, 349, 65, 17, 1,
  1, 10, 16, 96, 142, 556, 1360, 1730, 5616, 11660, 8134, 18290, 45143, 89370, 69478,
  51144, 102976, 207124, 410127, 609284, 1021957, 1656327, 2761404, 3058004, 5090887, 6808277, 9617918, 14445254, 20688636, 22448739,
  24419141, 34250280, 42029637, 53291567, 62058364, 82991614, 101908366, 125070305, 96779714, 63016640, 75042136, 93280697, 118873479, 141436901, 183870817,
  143413961, 156258942, 0, 777777777, 700000001, 660000000, 632000000, 502200001, 502300001, 401449999, 420829999, 334512000, 274746602, 319825622, 255872049,
  199538659, 163015428, 230546177, 181288477, 146740503, 117936703, 97700886, 77848815, 73080585, 133923309, 118282763, 97587040, 77516342, 54534636, 48741021,
  35224941, 33127376, 22918060, 16745401, 20990685, 14590219, 10792061, 7496616, 5448899, 3328703, 2642219, 1939659, 1135254, 701631, 350533,
  280104, 141999, 66621, 37022, 15103, 5524, 2656, 778, 257, 56, 6, 1, 10, 16, 96
]

set_option maxRecDepth 20000 in
lemma cert_w_0_ok : checkCert spec_w 1 10000000123 hits_w_0 cert_w_0 = true := rfl

set_option maxRecDepth 20000 in
lemma hits_w_0_sub : isSubseq hits_w_0 hitList = true := rfl

def hits_w_1 : List ℕ := [
  10028263827, 10028263828, 10242463827, 10242463828, 10528263827, 10528263828, 12222222222
]

set_option maxRecDepth 20000 in
def cert_w_1 : List ℕ := [
  142, 556, 1360, 1730, 5616, 11660, 8134, 18290, 45143, 89370, 69478, 51144, 102976, 207124, 410127,
  609284, 618721, 749021, 263828, 459860, 709134, 1223290, 2057416, 3496078, 4061621, 5508124, 2805521, 1737805, 1093219, 724017,
  860087, 263827, 0, 0, 736171, 1000000, 1000001, 600000, 400000, 999999, 800001, 500000, 350000, 180000, 92000,
  38602, 23619, 10045, 4058, 1244, 349, 65, 17, 1, 1, 10, 16, 96, 142, 556,
  1360, 1730, 5616, 11660, 8134, 18290, 45143, 89370, 69478, 51144, 102976, 207124, 410127, 609284, 1021957,
  1656327, 2761404, 3058004, 5090887, 6808277, 9617918, 14445254, 20688636, 22448739, 24419141, 34250280, 30164064, 13879616, 6151620, 3832290,
  2363599, 1502443, 933244, 481589, 256280, 0, 0, 536171, 1000000, 1400001, 2300001, 3650001, 5880002, 10352007, 17592614,
  30090430, 35936517, 34500519, 24748620, 16879530, 19472097, 16298775, 11749209, 8079844, 5772038, 3548647, 2381128, 2190619, 1289420, 742603,
  477803, 340789, 166743, 86040, 40801, 20263, 8056, 3406, 1084, 315, 63, 15, 1, 1, 10,
  16, 96, 142, 556, 1360, 1730, 5616, 11660, 8134, 18290, 45143, 89370, 69478, 51144, 102976,
  207124, 410127, 609284, 618721, 749021, 263828, 459860, 709134, 1223290, 2057416, 3496078, 4061621, 5508124, 2805521, 1737805,
  1093219, 724017, 860087, 263827, 0, 0, 736171, 1000000, 1000001, 600000, 400000, 999999, 800001, 500000, 350000,
  180000, 92000, 38602, 23619, 10045, 4058, 1244, 349, 65, 17, 1, 1, 10, 16, 96,
  142, 556, 1360, 1730, 5616, 11660, 8134, 18290, 45143, 89370, 69478, 51144, 102976, 207124, 410127,
  609284, 1021957, 1656327, 2761404, 3058004, 5090887, 6808277, 9617918, 14445254, 20688636, 22448739, 24419141, 34250280, 42029637, 53291567,
  62058364, 82991614, 101908366, 125070305, 96779714, 63016640, 75042136, 93280697, 118873479, 141436901, 183870817, 143413961, 156258942, 0, 777777777,
  700000001, 660000000, 632000000, 502200001, 502300001, 401449999, 420829999, 334512000, 274746602, 319825622, 255872049, 199538659, 163015428, 230546177, 181288477,
  146740503, 117936703, 97700886, 77848815, 73080585, 133923309, 118282763, 97587040, 77516342, 54534636, 48741021, 35224941, 33127376, 22918060, 16745401,
  20990685, 14590219, 10792061, 7496616, 5448899, 3328703, 2642219, 1939659, 1135254, 701631, 350533, 280104, 141999, 66621, 37022,
  15103, 5524, 2656, 778, 257, 56, 6, 999999999, 1000000000, 1800000001, 4440000001, 8438000003, 10366799997, 10297099999, 10337250000
]

set_option maxRecDepth 20000 in
lemma cert_w_1_ok : checkCert spec_w 10000000124 67679150000 hits_w_1 cert_w_1 = true := rfl

set_option maxRecDepth 20000 in
lemma hits_w_1_sub : isSubseq hits_w_1 hitList = true := rfl

def hits_w_2 : List ℕ := []

set_option maxRecDepth 20000 in
def cert_w_2 : List ℕ := [
  10266330000, 10216862000, 10171476602, 10240489019, 10188345703, 10151632069, 19030630075, 20217041229, 20171226343, 20240710874, 28762348183, 67675768817, 130496204283, 150497706541, 160398638555,
  180419223861, 197161078392, 214589935363, 340188101472, 370151749879, 951085350739, 1600000000001, 1960000000000, 2360000000000, 2790000000001, 3369999999999, 5010000000000, 6100000000001, 14410000000001, 22159999999999,
  29340000000001, 37510000000002, 58570000000002, 76619999999995, 174780000000001, 281959999999999, 279461001001997
]

set_option maxRecDepth 20000 in
lemma cert_w_2_ok : checkCert spec_w 67679150001 1001001001001998 hits_w_2 cert_w_2 = true := rfl

set_option maxRecDepth 20000 in
lemma hits_w_2_sub : isSubseq hits_w_2 hitList = true := rfl

lemma letter_complete_w : ∀ n, 1 ≤ n → n ≤ targetT → letterHit n 'w' → n ∈ hitList := by
  intro n h1 h2 hh

  by_cases h_0 : n ≤ 10000000123

  · exact isSubseq_sound hits_w_0_sub n (checkCert_sound valid_w (by omega) cert_w_0_ok n (by omega) h_0 hh)

  by_cases h_1 : n ≤ 67679150000

  · exact isSubseq_sound hits_w_1_sub n (checkCert_sound valid_w (by omega) cert_w_1_ok n (by omega) h_1 hh)

  exact isSubseq_sound hits_w_2_sub n (checkCert_sound valid_w (by omega) cert_w_2_ok n (by omega) h2 hh)

def hits_x_0 : List ℕ := [
  6666666666, 9628399986, 9628399987, 9628399988, 9628399989, 9628399990, 9628399991, 9628399992, 9628399993, 9628399994, 9628399995, 9628399996, 16666666666
]

set_option maxRecDepth 20000 in
def cert_x_0 : List ℕ := [
  5, 50, 212, 593, 1945, 3953, 9957, 25852, 39293, 84167, 174133, 288458, 434979, 671878, 1132588,
  1878157, 1952150, 2898102, 4795174, 6271694, 8871277, 13090479, 17792654, 12028013, 16643572, 24485278, 34078980, 35055069, 50113663, 56857943,
  75105944, 96939973, 112892445, 81389035, 41533639, 56736363, 66285138, 80369863, 100690954, 129435061, 155847717, 194698517, 178134261, 168134707, 211885773,
  259883139, 312016700, 276065478, 351892693, 395795138, 415260877, 514779137, 513653945, 579098457, 488038787, 520422656, 0, 333333333, 300000001, 240000000,
  188000000, 251800000, 206100000, 163650000, 125120000, 107138001, 85295399, 134354382, 139365576, 107685608, 85544728, 69367440, 58587189, 43203463, 37892773,
  26746747, 28920362, 20516837, 14256995, 9522100, 6767222, 5078640, 3041527, 2816510, 2488401, 3923981, 7293179, 7164047, 5316322, 4173184,
  2531522, 1526760, 906784, 904320, 1200001, 700000, 450000, 220000, 118000, 145401, 79579, 41918, 16582, 16918, 7082,
  2118, 1622, 522, 202, 40, 14, 2, 5, 50, 212, 593, 1945, 3953, 9957, 25852,
  39293, 84167, 174133, 288458, 434979, 671878, 1132588, 1878157, 1952150, 2898102, 4795174, 6271694, 8871277, 13090479, 17792654,
  12028013, 16643572, 16585590, 9778843, 5449120, 3434743, 1957429, 769739, 935200, 399986, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 600003, 1000000, 1000001, 1600001, 2500003, 4050001, 7470001, 12548016, 21485426,
  46374435, 52183495, 46293000, 31746900, 23069080, 25837708, 17673415, 12480917, 8754681, 5967119, 4579042, 2704945, 2639253, 2573185, 4062147,
  7496858, 6956224, 5171913, 4089587, 2445813, 1517767, 867351, 861716, 1200001, 700000, 450000, 220000, 118000, 145401, 79579,
  41918, 16582, 16918, 7082, 2118, 1622, 522, 202, 40, 14, 2, 5, 50, 212, 593,
  1945, 3953, 9957, 25852, 39293, 84167, 174133, 288458, 434979, 671878, 1132588, 1878157, 1952150, 2898102, 4795174,
  6271694, 8871277, 13090479, 17792654, 12028013, 16643572, 24485278, 34078980, 35055069, 50113663, 56857943, 75105944, 96939973, 112892445, 81389035,
  41533639, 56736363, 66285138, 80369863, 100690954, 129435061, 155847717, 194698517, 178134261, 168134707, 211885773, 259883139, 312016700, 276065478, 351892693,
  395795138, 415260877, 514779137, 513653945, 579098457, 488038787, 520422656, 0, 333333333, 300000001, 240000000, 188000000, 251800000, 206100000, 163650000,
  125120000, 107138001, 85295399, 134354382, 139365576, 107685608, 85544728, 69367440, 58587189, 43203463, 37892773, 26746747, 28920362, 20516837, 14256995,
  9522100, 6767222, 5078640, 3041527, 2816510, 2488401, 3923981, 7293179, 7164047, 5316322, 4173184, 2531522, 1526760, 906784, 904320
]

set_option maxRecDepth 20000 in
lemma cert_x_0_ok : checkCert spec_x 1 19496999999 hits_x_0 cert_x_0 = true := rfl

set_option maxRecDepth 20000 in
lemma hits_x_0_sub : isSubseq hits_x_0 hitList = true := rfl

def hits_x_1 : List ℕ := [
  19628399986, 19628399987, 19628399988, 19628399989, 19628399990, 19628399991, 19628399992, 19628399993, 19628399994, 19628399995, 19628399996, 26666666666, 29628399986, 29628399987, 29628399988,
  29628399989, 29628399990, 29628399991, 29628399992, 29628399993, 29628399994, 29628399995, 29628399996
]

set_option maxRecDepth 20000 in
def cert_x_1 : List ℕ := [
  1200001, 700000, 450000, 220000, 118000, 145401, 79579, 41918, 16582, 16918, 7082, 2118, 1622, 522, 202,
  40, 14, 2, 5, 50, 212, 593, 1945, 3953, 9957, 25852, 39293, 84167, 174133, 288458,
  434979, 671878, 1132588, 1878157, 1952150, 2898102, 4795174, 6271694, 8871277, 13090479, 17792654, 12028013, 16643572, 16585590, 9778843,
  5449120, 3434743, 1957429, 769739, 935200, 399986, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 600003, 1000000, 1000001, 1600001, 2500003, 4050001, 7470001, 12548016, 21485426, 46374435, 52183495, 46293000, 31746900,
  23069080, 25837708, 17673415, 12480917, 8754681, 5967119, 4579042, 2704945, 2639253, 2573185, 4062147, 7496858, 6956224, 5171913, 4089587,
  2445813, 1517767, 867351, 861716, 1200001, 700000, 450000, 220000, 118000, 145401, 79579, 41918, 16582, 16918, 7082,
  2118, 1622, 522, 202, 40, 14, 2, 5, 50, 212, 593, 1945, 3953, 9957, 25852,
  39293, 84167, 174133, 288458, 434979, 671878, 1132588, 1878157, 1952150, 2898102, 4795174, 6271694, 8871277, 13090479, 17792654,
  12028013, 16643572, 24485278, 34078980, 35055069, 50113663, 56857943, 75105944, 96939973, 112892445, 81389035, 41533639, 56736363, 66285138, 80369863,
  100690954, 129435061, 155847717, 194698517, 178134261, 168134707, 211885773, 259883139, 312016700, 276065478, 351892693, 395795138, 415260877, 514779137, 513653945,
  579098457, 488038787, 520422656, 0, 333333333, 300000001, 240000000, 188000000, 251800000, 206100000, 163650000, 125120000, 107138001, 85295399, 134354382,
  139365576, 107685608, 85544728, 69367440, 58587189, 43203463, 37892773, 26746747, 28920362, 20516837, 14256995, 9522100, 6767222, 5078640, 3041527,
  2816510, 2488401, 3923981, 7293179, 7164047, 5316322, 4173184, 2531522, 1526760, 906784, 904320, 1200001, 700000, 450000, 220000,
  118000, 145401, 79579, 41918, 16582, 16918, 7082, 2118, 1622, 522, 202, 40, 14, 2, 5,
  50, 212, 593, 1945, 3953, 9957, 25852, 39293, 84167, 174133, 288458, 434979, 671878, 1132588, 1878157,
  1952150, 2898102, 4795174, 6271694, 8871277, 13090479, 17792654, 12028013, 16643572, 16585590, 9778843, 5449120, 3434743, 1957429, 769739,
  935200, 399986, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 600003, 1000000,
  1000001, 1600001, 2500003, 4050001, 7470001, 12548016, 21485426, 46374435, 52183495, 46293000, 31746900, 23069080, 25837708, 17673415, 12480917,
  8754681, 5967119, 4579042, 2704945, 2639253, 2573185, 4062147, 7496858, 6956224, 5171913, 4089587, 2445813, 1517767, 867351, 861716
]

set_option maxRecDepth 20000 in
lemma cert_x_1_ok : checkCert spec_x 19497000000 29996999999 hits_x_1 cert_x_1 = true := rfl

set_option maxRecDepth 20000 in
lemma hits_x_1_sub : isSubseq hits_x_1 hitList = true := rfl

def hits_x_2 : List ℕ := [
  36666666666, 39628399986, 39628399987, 39628399988, 39628399989, 39628399990, 39628399991, 39628399992, 39628399993, 39628399994, 39628399995, 39628399996, 46666666666
]

set_option maxRecDepth 20000 in
def cert_x_2 : List ℕ := [
  1200001, 700000, 450000, 220000, 118000, 145401, 79579, 41918, 16582, 16918, 7082, 2118, 1622, 522, 202,
  40, 14, 2, 5, 50, 212, 593, 1945, 3953, 9957, 25852, 39293, 84167, 174133, 288458,
  434979, 671878, 1132588, 1878157, 1952150, 2898102, 4795174, 6271694, 8871277, 13090479, 17792654, 12028013, 16643572, 24485278, 34078980,
  35055069, 50113663, 56857943, 75105944, 96939973, 112892445, 81389035, 41533639, 56736363, 66285138, 80369863, 100690954, 129435061, 155847717, 194698517,
  178134261, 168134707, 211885773, 259883139, 312016700, 276065478, 351892693, 395795138, 415260877, 514779137, 513653945, 579098457, 488038787, 520422656, 0,
  333333333, 300000001, 240000000, 188000000, 251800000, 206100000, 163650000, 125120000, 107138001, 85295399, 134354382, 139365576, 107685608, 85544728, 69367440,
  58587189, 43203463, 37892773, 26746747, 28920362, 20516837, 14256995, 9522100, 6767222, 5078640, 3041527, 2816510, 2488401, 3923981, 7293179,
  7164047, 5316322, 4173184, 2531522, 1526760, 906784, 904320, 1200001, 700000, 450000, 220000, 118000, 145401, 79579, 41918,
  16582, 16918, 7082, 2118, 1622, 522, 202, 40, 14, 2, 5, 50, 212, 593, 1945,
  3953, 9957, 25852, 39293, 84167, 174133, 288458, 434979, 671878, 1132588, 1878157, 1952150, 2898102, 4795174, 6271694,
  8871277, 13090479, 17792654, 12028013, 16643572, 16585590, 9778843, 5449120, 3434743, 1957429, 769739, 935200, 399986, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 600003, 1000000, 1000001, 1600001, 2500003, 4050001,
  7470001, 12548016, 21485426, 46374435, 52183495, 46293000, 31746900, 23069080, 25837708, 17673415, 12480917, 8754681, 5967119, 4579042, 2704945,
  2639253, 2573185, 4062147, 7496858, 6956224, 5171913, 4089587, 2445813, 1517767, 867351, 861716, 1200001, 700000, 450000, 220000,
  118000, 145401, 79579, 41918, 16582, 16918, 7082, 2118, 1622, 522, 202, 40, 14, 2, 5,
  50, 212, 593, 1945, 3953, 9957, 25852, 39293, 84167, 174133, 288458, 434979, 671878, 1132588, 1878157,
  1952150, 2898102, 4795174, 6271694, 8871277, 13090479, 17792654, 12028013, 16643572, 24485278, 34078980, 35055069, 50113663, 56857943, 75105944,
  96939973, 112892445, 81389035, 41533639, 56736363, 66285138, 80369863, 100690954, 129435061, 155847717, 194698517, 178134261, 168134707, 211885773, 259883139,
  312016700, 276065478, 351892693, 395795138, 415260877, 514779137, 513653945, 579098457, 488038787, 520422656, 0, 333333333, 300000001, 240000000, 188000000,
  251800000, 206100000, 163650000, 125120000, 107138001, 85295399, 134354382, 139365576, 107685608, 85544728, 69367440, 58587189, 43203463, 37892773, 26746747
]

set_option maxRecDepth 20000 in
lemma cert_x_2_ok : checkCert spec_x 29997000000 49369851306 hits_x_2 cert_x_2 = true := rfl

set_option maxRecDepth 20000 in
lemma hits_x_2_sub : isSubseq hits_x_2 hitList = true := rfl

def hits_x_3 : List ℕ := [
  49628399986, 49628399987, 49628399988, 49628399989, 49628399990, 49628399991, 49628399992, 49628399993, 49628399994, 49628399995, 49628399996, 56666666666, 59628399986, 59628399987, 59628399988,
  59628399989, 59628399990, 59628399991, 59628399992, 59628399993, 59628399994, 59628399995, 59628399996
]

set_option maxRecDepth 20000 in
def cert_x_3 : List ℕ := [
  28920362, 20516837, 14256995, 9522100, 6767222, 5078640, 3041527, 2816510, 2488401, 3923981, 7293179, 7164047, 5316322, 4173184, 2531522,
  1526760, 906784, 904320, 1200001, 700000, 450000, 220000, 118000, 145401, 79579, 41918, 16582, 16918, 7082, 2118,
  1622, 522, 202, 40, 14, 2, 5, 50, 212, 593, 1945, 3953, 9957, 25852, 39293,
  84167, 174133, 288458, 434979, 671878, 1132588, 1878157, 1952150, 2898102, 4795174, 6271694, 8871277, 13090479, 17792654, 12028013,
  16643572, 16585590, 9778843, 5449120, 3434743, 1957429, 769739, 935200, 399986, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 600003, 1000000, 1000001, 1600001, 2500003, 4050001, 7470001, 12548016, 21485426, 46374435,
  52183495, 46293000, 31746900, 23069080, 25837708, 17673415, 12480917, 8754681, 5967119, 4579042, 2704945, 2639253, 2573185, 4062147, 7496858,
  6956224, 5171913, 4089587, 2445813, 1517767, 867351, 861716, 1200001, 700000, 450000, 220000, 118000, 145401, 79579, 41918,
  16582, 16918, 7082, 2118, 1622, 522, 202, 40, 14, 2, 5, 50, 212, 593, 1945,
  3953, 9957, 25852, 39293, 84167, 174133, 288458, 434979, 671878, 1132588, 1878157, 1952150, 2898102, 4795174, 6271694,
  8871277, 13090479, 17792654, 12028013, 16643572, 24485278, 34078980, 35055069, 50113663, 56857943, 75105944, 96939973, 112892445, 81389035, 41533639,
  56736363, 66285138, 80369863, 100690954, 129435061, 155847717, 194698517, 178134261, 168134707, 211885773, 259883139, 312016700, 276065478, 351892693, 395795138,
  415260877, 514779137, 513653945, 579098457, 488038787, 520422656, 0, 333333333, 300000001, 240000000, 188000000, 251800000, 206100000, 163650000, 125120000,
  107138001, 85295399, 134354382, 139365576, 107685608, 85544728, 69367440, 58587189, 43203463, 37892773, 26746747, 28920362, 20516837, 14256995, 9522100,
  6767222, 5078640, 3041527, 2816510, 2488401, 3923981, 7293179, 7164047, 5316322, 4173184, 2531522, 1526760, 906784, 904320, 1200001,
  700000, 450000, 220000, 118000, 145401, 79579, 41918, 16582, 16918, 7082, 2118, 1622, 522, 202, 40,
  14, 2, 5, 50, 212, 593, 1945, 3953, 9957, 25852, 39293, 84167, 174133, 288458, 434979,
  671878, 1132588, 1878157, 1952150, 2898102, 4795174, 6271694, 8871277, 13090479, 17792654, 12028013, 16643572, 16585590, 9778843, 5449120,
  3434743, 1957429, 769739, 935200, 399986, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 600003, 1000000, 1000001, 1600001, 2500003, 4050001, 7470001, 12548016, 21485426, 46374435, 52183495, 46293000, 31746900, 23069080
]

set_option maxRecDepth 20000 in
lemma cert_x_3_ok : checkCert spec_x 49369851307 59880320358 hits_x_3 cert_x_3 = true := rfl

set_option maxRecDepth 20000 in
lemma hits_x_3_sub : isSubseq hits_x_3 hitList = true := rfl

def hits_x_4 : List ℕ := []

set_option maxRecDepth 20000 in
def cert_x_4 : List ℕ := [
  25837708, 17673415, 12480917, 8754681, 5967119, 4579042, 2704945, 2639253, 2573185, 4062147, 7496858, 6956224, 5171913, 4089587, 2445813,
  1517767, 867351, 861716, 1200001, 700000, 450000, 220000, 118000, 145401, 79579, 41918, 16582, 16918, 7082, 2118,
  1622, 522, 202, 40, 14, 2, 999999999, 1000000000, 1800000001, 3440000001, 7488000001, 9551799998, 9546100000, 9631650000, 9602920000,
  9682238001, 9746945399, 9703120981, 9761914897, 9803145759, 11600713505, 19622520962, 19705567801, 19750589773, 19709084040, 19765754323, 29816165585, 29851681277, 29786042357, 31191526050,
  39682961531, 39747774403, 49803689970, 49842245937, 59803470706, 91246532205, 169748471590, 189709911106, 209766927268, 229817165584, 249851943313, 379786514939, 409825045750, 451053063502, 599746700987,
  671792949801, 829644870458, 1009611938187, 1332727781334, 2439447415759, 2989455066464, 3589538879906, 4723766300382, 6220206948767, 8440165169547, 10180126087915, 13238580953403, 17830283264383, 33410228933954, 43050186283711,
  55657996666998, 82819445193627, 117399461101221, 162839518451563, 231429567316079, 197287259529038
]

set_option maxRecDepth 20000 in
lemma cert_x_4_ok : checkCert spec_x 59880320359 1001001001001998 hits_x_4 cert_x_4 = true := rfl

set_option maxRecDepth 20000 in
lemma hits_x_4_sub : isSubseq hits_x_4 hitList = true := rfl

lemma letter_complete_x : ∀ n, 1 ≤ n → n ≤ targetT → letterHit n 'x' → n ∈ hitList := by
  intro n h1 h2 hh

  by_cases h_0 : n ≤ 19496999999

  · exact isSubseq_sound hits_x_0_sub n (checkCert_sound valid_x (by omega) cert_x_0_ok n (by omega) h_0 hh)

  by_cases h_1 : n ≤ 29996999999

  · exact isSubseq_sound hits_x_1_sub n (checkCert_sound valid_x (by omega) cert_x_1_ok n (by omega) h_1 hh)

  by_cases h_2 : n ≤ 49369851306

  · exact isSubseq_sound hits_x_2_sub n (checkCert_sound valid_x (by omega) cert_x_2_ok n (by omega) h_2 hh)

  by_cases h_3 : n ≤ 59880320358

  · exact isSubseq_sound hits_x_3_sub n (checkCert_sound valid_x (by omega) cert_x_3_ok n (by omega) h_3 hh)

  exact isSubseq_sound hits_x_4_sub n (checkCert_sound valid_x (by omega) cert_x_4_ok n (by omega) h2 hh)

def hits_y : List ℕ := [
  24998, 24999
]

def cert_y : List ℕ := [
  999, 1000, 1000, 1000, 1000, 1259, 1579, 1959, 2459, 3079, 3839, 3839, 1599, 386, 0,
  0, 1000, 4001, 20001, 58321, 133281, 359721, 398675, 1000000, 1200001, 1920000, 3056001, 4900801, 7841441, 33664165,
  118321601, 391602671, 783205342, 1876329604, 4498454915, 10795993765, 40720164295, 151829881902, 577595471413, 1732786414238, 5531471082026, 17706995907523, 75927375191395, 303709500765579, 595604207633321
]

set_option maxRecDepth 20000 in
lemma cert_y_ok : checkCert spec_y 1 1001001001001998 hits_y cert_y = true := rfl

set_option maxRecDepth 20000 in
lemma hits_y_sub : isSubseq hits_y hitList = true := rfl

lemma letter_complete_y : ∀ n, 1 ≤ n → n ≤ targetT → letterHit n 'y' → n ∈ hitList := by
  intro n h1 h2 hh
  exact isSubseq_sound hits_y_sub n (checkCert_sound valid_y (by omega) cert_y_ok n h1 h2 hh)

def hits_z : List ℕ := []

def cert_z : List ℕ := [
  1001001001001998
]

set_option maxRecDepth 20000 in
lemma cert_z_ok : checkCert spec_z 1 1001001001001998 hits_z cert_z = true := rfl

set_option maxRecDepth 20000 in
lemma hits_z_sub : isSubseq hits_z hitList = true := rfl

lemma letter_complete_z : ∀ n, 1 ≤ n → n ≤ targetT → letterHit n 'z' → n ∈ hitList := by
  intro n h1 h2 hh
  exact isSubseq_sound hits_z_sub n (checkCert_sound valid_z (by omega) cert_z_ok n h1 h2 hh)


lemma hits_subset_hitList : ∀ n ∈ (Finset.Icc 1 targetT).filter hits, n ∈ hitList := by
  intro n hn
  simp only [Finset.mem_filter, Finset.mem_Icc] at hn
  obtain ⟨⟨h1, h2⟩, c, hc, hhit⟩ := hn
  simp only [alphabet, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact letter_complete_a n h1 h2 hhit
  · exact letter_complete_b n h1 h2 hhit
  · exact letter_complete_c n h1 h2 hhit
  · exact letter_complete_d n h1 h2 hhit
  · exact letter_complete_e n h1 h2 hhit
  · exact letter_complete_f n h1 h2 hhit
  · exact letter_complete_g n h1 h2 hhit
  · exact letter_complete_h n h1 h2 hhit
  · exact letter_complete_i n h1 h2 hhit
  · exact letter_complete_j n h1 h2 hhit
  · exact letter_complete_k n h1 h2 hhit
  · exact letter_complete_l n h1 h2 hhit
  · exact letter_complete_m n h1 h2 hhit
  · exact letter_complete_n n h1 h2 hhit
  · exact letter_complete_o n h1 h2 hhit
  · exact letter_complete_p n h1 h2 hhit
  · exact letter_complete_q n h1 h2 hhit
  · exact letter_complete_r n h1 h2 hhit
  · exact letter_complete_s n h1 h2 hhit
  · exact letter_complete_t n h1 h2 hhit
  · exact letter_complete_u n h1 h2 hhit
  · exact letter_complete_v n h1 h2 hhit
  · exact letter_complete_w n h1 h2 hhit
  · exact letter_complete_x n h1 h2 hhit
  · exact letter_complete_y n h1 h2 hhit
  · exact letter_complete_z n h1 h2 hhit

lemma target_a_hit : letterHit targetT 'a' := by
  unfold letterHit
  rw [← valid_a.cumFast_eq, ← valid_a.cumFast_eq]
  decide

lemma total_card : ((Finset.Icc 1 targetT).filter hits).card = 494 := by
  have heq : (Finset.Icc 1 targetT).filter hits = hitList.toFinset := by
    ext n
    simp only [List.mem_toFinset]
    exact ⟨hits_subset_hitList n, hitList_subset n⟩
  rw [heq, List.toFinset_card_of_nodup hitList_nodup, hitList_length]

end OMA.A339753Proof

open OMA.A339753Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a339753.main :=
  ⟨target_a_hit, total_card⟩
