import OMAStatements.S_oeis_a338942
import Mathlib

/-!
Proof of Jason Yuen's conjecture for OEIS A338942: from the 222nd term on (OEIS offset 1),
a(n) = 100 a(n-16).

The sequence is computed exactly: the first 221 terms are checked by a kernel-evaluated replay of
the greedy rule, and from there the terms are c(k) = 100^(k/16+1) * bv(k mod 16), with each step's
minimality proved by a digit argument. The statement's `Contains` is shown equivalent to a digit
infix (`contains_iff`), every term has a valid successor (`exists_succ`), the greedy sequence
satisfies `IsSequence` (existence), and any sequence satisfying `IsSequence` equals it
(uniqueness), so the recurrence holds for all of them.
-/

namespace OMA.A338942Aux

open OMA.S_oeis_a338942

/-- `x` is present in `y`: the decimal digits of `x` form a block of consecutive digits of `y`. -/
def PresentIn (x y : ℕ) : Prop := Nat.digits 10 x <:+: Nat.digits 10 y

/-- The first `n` terms of the greedy sequence, in order (OEIS offset 1). -/
noncomputable def terms : ℕ → List ℕ
  | 0 => []
  | 1 => [1]
  | n + 2 =>
    let prev := terms (n + 1)
    prev ++ [sInf {m : ℕ | 0 < m ∧ m ∉ prev ∧ PresentIn (prev.getLastD 0) (3 * m)}]

/-- The `n`-th term, OEIS offset 1. -/
noncomputable def a (n : ℕ) : ℕ := (terms n).getLastD 0

theorem digits_div_pow (t : ℕ) : ∀ y : ℕ, Nat.digits 10 (y / 10 ^ t) = (Nat.digits 10 y).drop t := by
  induction t with
  | zero => intro y; simp
  | succ t ih =>
    intro y
    rcases Nat.eq_zero_or_pos y with rfl | hy
    · simp
    · rw [pow_succ', ← Nat.div_div_eq_div_mul, ih, Nat.digits_def' (by norm_num : 1 < 10) hy]
      rfl

theorem presentIn_iff {p y : ℕ} :
    PresentIn p y ↔ ∃ t, y / 10 ^ t % 10 ^ (Nat.digits 10 p).length = p := by
  constructor
  · rintro ⟨A, B, h⟩
    refine ⟨A.length, ?_⟩
    have h1 : Nat.digits 10 (y / 10 ^ A.length) = Nat.digits 10 p ++ B := by
      rw [digits_div_pow, ← h]; simp
    have h2 : y / 10 ^ A.length = p + 10 ^ (Nat.digits 10 p).length * Nat.ofDigits 10 B := by
      calc y / 10 ^ A.length = Nat.ofDigits 10 (Nat.digits 10 (y / 10 ^ A.length)) :=
            (Nat.ofDigits_digits 10 _).symm
        _ = Nat.ofDigits 10 (Nat.digits 10 p ++ B) := by rw [h1]
        _ = p + 10 ^ (Nat.digits 10 p).length * Nat.ofDigits 10 B := by
            rw [Nat.ofDigits_append, Nat.ofDigits_digits]
    rw [h2, Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt (Nat.lt_base_pow_length_digits (by norm_num))
  · rintro ⟨t, ht⟩
    have h0 : p + 10 ^ (Nat.digits 10 p).length * (y / 10 ^ t / 10 ^ (Nat.digits 10 p).length)
        = y / 10 ^ t := by
      have := Nat.mod_add_div (y / 10 ^ t) (10 ^ (Nat.digits 10 p).length)
      rw [ht] at this
      exact this
    have h1 : Nat.digits 10 (y / 10 ^ t) = Nat.digits 10 p ++
        Nat.digits 10 (y / 10 ^ t / 10 ^ (Nat.digits 10 p).length) := by
      rw [Nat.digits_append_digits (by norm_num), h0]
    rw [digits_div_pow] at h1
    refine ⟨(Nat.digits 10 y).take t,
      Nat.digits 10 (y / 10 ^ t / 10 ^ (Nat.digits 10 p).length), ?_⟩
    rw [List.append_assoc, ← h1, List.take_append_drop]

theorem len_eq {p L : ℕ} (h1 : 10 ^ L ≤ p) (h2 : p < 10 ^ (L + 1)) :
    (Nat.digits 10 p).length = L + 1 := by
  have hp : p ≠ 0 := by
    have : 0 < 10 ^ L := by positivity
    omega
  rw [Nat.length_digits 10 p (by norm_num) hp, Nat.log_eq_of_pow_le_of_lt_pow h1 h2]

def pres3 (M p y : ℕ) : Bool :=
  Nat.beq (Nat.mod y M) p || Nat.beq (Nat.mod (Nat.div y 10) M) p ||
  Nat.beq (Nat.mod (Nat.div y 100) M) p || Nat.beq (Nat.mod (Nat.div y 1000) M) p ||
  Nat.beq (Nat.mod (Nat.div y 10000) M) p

theorem nbeq {x y : ℕ} : (Nat.beq x y = true) ↔ x = y :=
  ⟨Nat.eq_of_beq_eq_true, fun h => h ▸ Nat.beq_refl x⟩

theorem pres3_iff {M p y : ℕ} : pres3 M p y = true ↔
    ((((y % M = p ∨ y / 10 % M = p) ∨ y / 100 % M = p) ∨ y / 1000 % M = p) ∨
      y / 10000 % M = p) := by
  show (Nat.beq (y % M) p || Nat.beq (y / 10 % M) p || Nat.beq (y / 100 % M) p ||
    Nat.beq (y / 1000 % M) p || Nat.beq (y / 10000 % M) p) = true ↔ _
  simp only [Bool.or_eq_true, nbeq]

theorem pres3_true {M p y : ℕ} (h : pres3 M p y = true) : ∃ t, y / 10 ^ t % M = p := by
  rw [pres3_iff] at h
  rcases h with (((h | h) | h) | h) | h
  · exact ⟨0, by simpa using h⟩
  · exact ⟨1, by simpa using h⟩
  · exact ⟨2, by simpa using h⟩
  · exact ⟨3, by simpa using h⟩
  · exact ⟨4, by simpa using h⟩

theorem pres3_of {M p y : ℕ} (hp : 0 < p) (hy : y < 100000) (h : ∃ t, y / 10 ^ t % M = p) :
    pres3 M p y = true := by
  obtain ⟨t, ht⟩ := h
  have ht5 : t < 5 := by
    by_contra hge
    have h1 : (10 : ℕ) ^ 5 ≤ 10 ^ t := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h0 : (10 : ℕ) ^ 5 = 100000 := by norm_num
    have h2 : y / 10 ^ t = 0 := Nat.div_eq_of_lt (by omega)
    rw [h2, Nat.zero_mod] at ht
    omega
  rw [pres3_iff]
  interval_cases t
  · left; left; left; left; simpa using ht
  · left; left; left; right; simpa using ht
  · left; left; right; simpa using ht
  · left; right; simpa using ht
  · right; simpa using ht

def pw (p : ℕ) : ℕ :=
  if p < 10 then 10 else if p < 100 then 100 else if p < 1000 then 1000
  else if p < 10000 then 10000 else 0

theorem pw_eq {p : ℕ} (hp : 0 < p) (h : pw p ≠ 0) : pw p = 10 ^ (Nat.digits 10 p).length := by
  unfold pw at h ⊢
  split_ifs at h ⊢ with h1 h2 h3 h4
  · rw [len_eq (L := 0) (by rw [pow_zero]; exact hp) (by simpa using h1)]; norm_num
  · rw [len_eq (L := 1) (by simpa using h1) (by simpa using h2)]; norm_num
  · rw [len_eq (L := 2) (by simpa using h2) (by simpa using h3)]; norm_num
  · rw [len_eq (L := 3) (by simpa using h3) (by simpa using h4)]; norm_num
  · exact absurd rfl h

def minLoop (M p : ℕ) (used : List ℕ) (k : ℕ) : Bool :=
  Nat.rec true (fun m ih =>
    (!(pres3 M p (Nat.mul 3 (Nat.succ m))) || used.contains (m + 1)) && ih) k

theorem minLoop_succ (M p : ℕ) (used : List ℕ) (k : ℕ) : minLoop M p used (k + 1) =
    ((!(pres3 M p (3 * (k + 1))) || used.contains (k + 1)) && minLoop M p used k) := rfl

theorem minLoop_sound {M p : ℕ} {used : List ℕ} : ∀ k, minLoop M p used k = true →
    ∀ m, 0 < m → m ≤ k → pres3 M p (3 * m) = true → m ∈ used := by
  intro k
  induction k with
  | zero => intro _ m h1 h2 _; omega
  | succ k ih =>
    intro h m h1 h2 h3
    rw [minLoop_succ] at h
    simp only [Bool.and_eq_true, Bool.or_eq_true] at h
    rcases Nat.lt_or_ge m (k + 1) with hlt | hge
    · exact ih h.2 m h1 (by omega) h3
    · have hm : m = k + 1 := by omega
      subst hm
      rcases h.1 with h4 | h4
      · rw [h3] at h4; simp at h4
      · simpa using h4

def stepOK (used : List ℕ) (p v : ℕ) : Bool :=
  decide (0 < p) && decide (pw p ≠ 0) && decide (0 < v) && decide (3 * v < 100000) &&
    !(used.contains v) && pres3 (pw p) p (3 * v) && minLoop (pw p) p used (v - 1)

theorem step {n : ℕ} {prev : List ℕ} {p v : ℕ} (h : terms (n + 1) = prev)
    (hl : prev.getLastD 0 = p) (hv : 0 < v) (hnm : v ∉ prev) (hpres : PresentIn p (3 * v))
    (hmin : ∀ m, 0 < m → m < v → PresentIn p (3 * m) → m ∈ prev) :
    terms (n + 2) = prev ++ [v] := by
  have e : terms (n + 2) = terms (n + 1) ++ [sInf {m : ℕ | 0 < m ∧ m ∉ terms (n + 1) ∧
      PresentIn ((terms (n + 1)).getLastD 0) (3 * m)}] := rfl
  rw [e, h, hl]
  have hs : sInf {m : ℕ | 0 < m ∧ m ∉ prev ∧ PresentIn p (3 * m)} = v := by
    apply le_antisymm
    · exact Nat.sInf_le ⟨hv, hnm, hpres⟩
    · have hne : Set.Nonempty {m : ℕ | 0 < m ∧ m ∉ prev ∧ PresentIn p (3 * m)} :=
        ⟨v, hv, hnm, hpres⟩
      apply le_csInf hne
      rintro m ⟨h1, h2, h3⟩
      by_contra hlt
      exact h2 (hmin m h1 (by omega) h3)
  rw [hs]

theorem stepOK_sound {n : ℕ} {used : List ℕ} {p v : ℕ} (h : terms (n + 1) = used)
    (hl : used.getLastD 0 = p) (hs : stepOK used p v = true) :
    terms (n + 2) = used ++ [v] := by
  simp only [stepOK, Bool.and_eq_true, decide_eq_true_eq] at hs
  obtain ⟨⟨⟨⟨⟨⟨hp, hpw⟩, hv⟩, hv6⟩, hnm⟩, hpr⟩, hmin⟩ := hs
  have hM := pw_eq hp hpw
  apply step h hl hv
  · simpa using hnm
  · apply presentIn_iff.2
    rw [← hM]
    exact pres3_true hpr
  · intro m hm0 hmv hm
    apply minLoop_sound (v - 1) hmin m hm0 (by omega)
    apply pres3_of hp (by omega)
    rw [hM]
    exact presentIn_iff.1 hm

def checkFrom (used : List ℕ) (p : ℕ) : List ℕ → Bool
  | [] => true
  | v :: rest => stepOK used p v && checkFrom (used ++ [v]) v rest

theorem checkFrom_sound : ∀ (rest used : List ℕ) (p n N : ℕ), terms (n + 1) = used →
    used.getLastD 0 = p → checkFrom used p rest = true → n + 1 + rest.length = N →
    terms N = used ++ rest := by
  intro rest
  induction rest with
  | nil =>
    intro used p n N h _ _ hN
    simp at hN
    subst hN
    simpa using h
  | cons v rest ih =>
    intro used p n N h hl hc hN
    simp only [checkFrom, Bool.and_eq_true] at hc
    have h2 := stepOK_sound h hl hc.1
    have := ih (used ++ [v]) v (n + 1) N h2 (by simp) hc.2 (by simp at hN ⊢; omega)
    simpa using this

def T0 : List ℕ :=
  [1, 4, 8, 6, 2, 7, 9, 3, 10, 34, 78, 26, 42, 14, 38, 46, 82, 94, 98, 66,
   22, 74, 58, 86, 62, 54, 18, 60, 20, 40, 80, 160, 534, 178, 594, 198, 660, 220, 734, 578,
   526, 842, 614, 538, 846, 282, 940, 980, 1660, 5534, 5178, 1726, 5754, 1918, 6394, 8798, 6266, 5422, 8474, 6158,
   5386, 8462, 6154, 8718, 2906, 4302, 1434, 478, 826, 942, 314, 438, 146, 382, 794, 598, 866, 622, 874, 958,
   986, 662, 554, 518, 506, 502, 834, 278, 426, 142, 474, 158, 386, 462, 154, 514, 838, 946, 982, 994,
   998, 666, 222, 740, 580, 860, 620, 540, 180, 600, 200, 400, 800, 1600, 5334, 1778, 3926, 4642, 8214, 2738,
   4246, 8082, 2694, 898, 966, 322, 774, 258, 861, 287, 429, 143, 381, 127, 424, 808, 936, 312, 104, 347,
   449, 483, 161, 387, 129, 43, 81, 27, 90, 30, 100, 334, 778, 926, 642, 214, 714, 238, 746, 582,
   194, 398, 466, 822, 274, 758, 586, 862, 954, 318, 106, 354, 118, 394, 798, 266, 422, 1407, 469, 823,
   941, 647, 549, 183, 61, 87, 29, 97, 99, 33, 11, 37, 79, 93, 31, 77, 59, 53, 51, 17,
   39, 13, 44, 48, 16, 55, 85, 95, 65, 155, 385, 795, 265, 755, 585, 195, 650, 550, 850, 950,
   1650]

theorem T0_len : 0 + 1 + T0.tail.length = 221 := by decide +kernel

theorem T0_eq : [1] ++ T0.tail = T0 := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem terms221 : terms 221 = T0 := by
  have h := checkFrom_sound T0.tail [1] 1 0 221 rfl rfl (by decide +kernel) T0_len
  rw [T0_eq] at h
  exact h

def bl : List ℕ := [55, 85, 95, 65, 155, 385, 795, 265, 755, 585, 195, 650, 550, 850, 950, 1650]

def bv (i : ℕ) : ℕ := bl.getD i 0

def c (k : ℕ) : ℕ := 100 ^ (k / 16 + 1) * bv (k % 16)

def pp (i : ℕ) : ℕ := if i = 0 then 1650 else bv (i - 1)

def qq (i : ℕ) : ℕ := if i = 0 then 5500 else bv i

def ll (i : ℕ) : ℕ := if pp i < 100 then 1 else if pp i < 1000 then 2 else 3

def ee (k : ℕ) : ℕ := if k % 16 = 0 then k / 16 else k / 16 + 1

def pv (k : ℕ) : ℕ := if k = 0 then 1650 else c (k - 1)

def cov (i : ℕ) : ℕ :=
  if i = 0 then 550 else if i = 4 then 55 else if i = 11 then 65 else if i = 15 then 650 else 0

theorem F1 : ∀ i < 16, 10 ^ ll i ≤ pp i ∧ pp i < 10 ^ (ll i + 1) ∧ 3 * qq i ≤ 10 * pp i ∧
    55 ≤ bv i ∧ bv i ≤ 1650 ∧ 0 < qq i := by decide +kernel

theorem F2 : ∀ i < 16, ∃ t, t < 2 ∧ ∃ w, w < 10 ∧
    3 * qq i = 10 ^ t * (pp i + 10 ^ (ll i + 1) * w) := by decide +kernel

def allLt (f : ℕ → Bool) (k : ℕ) : Bool := Nat.rec true (fun m ih => f m && ih) k

theorem allLt_succ (f : ℕ → Bool) (k : ℕ) : allLt f (k + 1) = (f k && allLt f k) := rfl

theorem allLt_sound {f : ℕ → Bool} : ∀ k, allLt f k = true → ∀ m < k, f m = true := by
  intro k
  induction k with
  | zero => intro _ m hm; omega
  | succ k ih =>
    intro h m hm
    rw [allLt_succ, Bool.and_eq_true] at h
    rcases Nat.lt_or_ge m k with hlt | hge
    · exact ih h.2 m hlt
    · have hmk : m = k := by omega
      rw [hmk]; exact h.1

theorem F3a : ∀ i < 16, allLt (fun r => decide (3 * r % 10 ^ (ll i + 1) ≠ pp i ∨
    (r = cov i ∧ (i = 0 ∨ i = 4 ∨ i = 11 ∨ i = 15)))) (qq i) = true := by decide +kernel

theorem F3 : ∀ i < 16, ∀ r < qq i, (3 * r % 10 ^ (ll i + 1) ≠ pp i ∨
    (r = cov i ∧ (i = 0 ∨ i = 4 ∨ i = 11 ∨ i = 15))) :=
  fun i hi r hr => of_decide_eq_true (allLt_sound _ (F3a i hi) r hr)

theorem F4 : ∀ i < 16, ∀ j < 16, bv i = bv j → i = j := by decide +kernel

theorem F5 : ∀ i < 16, 100 * bv i ∉ T0 := by decide +kernel

theorem F6 : ∀ x ∈ T0, x ≤ 8798 := by decide +kernel

theorem F7 : T0.getLastD 0 = 1650 := by decide +kernel

theorem F8 : ∀ i < 16, (T0.take (206 + i)).getLastD 0 = bv i := by decide +kernel

theorem F9 : 550 ∈ T0 := by decide +kernel

theorem c_def (k : ℕ) : c k = 100 ^ (k / 16 + 1) * bv (k % 16) := rfl

theorem pv_pos {k : ℕ} (h : k ≠ 0) : pv k = c (k - 1) := by simp [pv, h]

theorem pv_c (k : ℕ) : pv k = 100 ^ ee k * pp (k % 16) ∧ c k = 100 ^ ee k * qq (k % 16) := by
  by_cases h0 : k % 16 = 0
  · have he : ee k = k / 16 := by simp [ee, h0]
    have hq : qq (k % 16) = 5500 := by simp [qq, h0]
    have hp : pp (k % 16) = 1650 := by simp [pp, h0]
    rw [he, hq, hp]
    constructor
    · by_cases hk : k = 0
      · subst hk; simp [pv]
      · have h1 : (k - 1) / 16 + 1 = k / 16 := by omega
        have h2 : (k - 1) % 16 = 15 := by omega
        have h3 : bv 15 = 1650 := by decide
        rw [pv_pos hk, c_def, h1, h2, h3]
    · have h3 : bv 0 = 55 := by decide
      rw [c_def, h0, h3, pow_succ]; ring
  · have he : ee k = k / 16 + 1 := by simp [ee, h0]
    have hq : qq (k % 16) = bv (k % 16) := by simp [qq, h0]
    have hp : pp (k % 16) = bv (k % 16 - 1) := by simp [pp, h0]
    have hk : k ≠ 0 := by rintro rfl; simp at h0
    have h1 : (k - 1) / 16 = k / 16 := by omega
    have h2 : (k - 1) % 16 = k % 16 - 1 := by omega
    rw [he, hq, hp]
    exact ⟨by rw [pv_pos hk, c_def, h1, h2], rfl⟩

theorem c_lt {x y : ℕ} (h : x / 16 < y / 16) : c x < c y := by
  have ha := (F1 _ (Nat.mod_lt x (by norm_num : 0 < 16))).2.2.2.2.1
  have hb := (F1 _ (Nat.mod_lt y (by norm_num : 0 < 16))).2.2.2.1
  have hpos : 0 < 100 ^ (x / 16 + 1) := by positivity
  calc c x = 100 ^ (x / 16 + 1) * bv (x % 16) := rfl
    _ ≤ 100 ^ (x / 16 + 1) * 1650 := Nat.mul_le_mul_left _ ha
    _ < 100 ^ (x / 16 + 1) * 5500 := by linarith
    _ = 100 ^ (x / 16 + 2) * 55 := by ring
    _ ≤ 100 ^ (y / 16 + 1) * 55 :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by omega))
    _ ≤ 100 ^ (y / 16 + 1) * bv (y % 16) := Nat.mul_le_mul_left _ hb
    _ = c y := rfl

theorem c_ne {j k : ℕ} (hlt : j < k) : c j ≠ c k := by
  by_cases h : j / 16 = k / 16
  · intro heq
    rw [c_def, c_def, h] at heq
    have h2 := Nat.eq_of_mul_eq_mul_left (by positivity) heq
    have h3 := F4 _ (Nat.mod_lt j (by norm_num)) _ (Nat.mod_lt k (by norm_num)) h2
    omega
  · exact (c_lt (by omega)).ne

theorem c_notin_T0 (k : ℕ) : c k ∉ T0 := by
  intro hmem
  have h6 := F6 _ hmem
  have hi : k % 16 < 16 := Nat.mod_lt _ (by norm_num)
  by_cases h : k / 16 = 0
  · apply F5 _ hi
    rw [c_def, h] at hmem
    simpa using hmem
  · have hb := (F1 _ hi).2.2.2.1
    have h1 : 100 ^ 2 ≤ 100 ^ (k / 16 + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : 100 ^ 2 * 55 ≤ c k := Nat.mul_le_mul h1 hb
    omega

theorem last_eq (k : ℕ) : (T0 ++ (List.range k).map c).getLastD 0 = pv k := by
  cases k with
  | zero => simpa [pv] using F7
  | succ k =>
    rw [List.range_succ, List.map_append, ← List.append_assoc]
    simp [pv]

theorem hundred_pow (e : ℕ) : 100 ^ e = 10 ^ (2 * e) := by rw [pow_mul]; norm_num

theorem pow_split (e l : ℕ) : 10 ^ (2 * e + l + 1) = 100 ^ e * 10 ^ (l + 1) := by
  rw [show 2 * e + l + 1 = 2 * e + (l + 1) by ring, pow_add, ← hundred_pow]

theorem len_scaled {e p l : ℕ} (h1 : 10 ^ l ≤ p) (h2 : p < 10 ^ (l + 1)) :
    (Nat.digits 10 (100 ^ e * p)).length = 2 * e + l + 1 := by
  apply len_eq
  · rw [pow_add, ← hundred_pow]; exact Nat.mul_le_mul_left _ h1
  · rw [pow_split]; exact mul_lt_mul_of_pos_left h2 (by positivity)

theorem tail_pres {e p q l t w : ℕ} (h1 : 10 ^ l ≤ p) (h2 : p < 10 ^ (l + 1))
    (h : 3 * q = 10 ^ t * (p + 10 ^ (l + 1) * w)) :
    PresentIn (100 ^ e * p) (3 * (100 ^ e * q)) := by
  apply presentIn_iff.2
  refine ⟨t, ?_⟩
  rw [len_scaled h1 h2]
  have h3 : 3 * (100 ^ e * q) = 10 ^ t * (100 ^ e * p + 10 ^ (2 * e + l + 1) * w) := by
    rw [pow_split]
    calc 3 * (100 ^ e * q) = 100 ^ e * (3 * q) := by ring
      _ = 10 ^ t * (100 ^ e * p + 100 ^ e * 10 ^ (l + 1) * w) := by rw [h]; ring
  rw [h3, Nat.mul_div_cancel_left _ (by positivity), Nat.add_mul_mod_self_left]
  apply Nat.mod_eq_of_lt
  rw [pow_split]
  exact mul_lt_mul_of_pos_left h2 (by positivity)

theorem tail_min {e p q l m : ℕ} (h1 : 10 ^ l ≤ p) (h2 : p < 10 ^ (l + 1))
    (hq : 3 * q ≤ 10 * p) (hm : m < 100 ^ e * q) (hpr : PresentIn (100 ^ e * p) (3 * m)) :
    ∃ r, m = 100 ^ e * r ∧ r < q ∧ 3 * r % 10 ^ (l + 1) = p := by
  obtain ⟨t, ht⟩ := presentIn_iff.1 hpr
  rw [len_scaled h1 h2] at ht
  have hH : 0 < 100 ^ e := by positivity
  have hge := Nat.mod_le (3 * m / 10 ^ t) (10 ^ (2 * e + l + 1))
  rw [ht] at hge
  have h3 : 10 ^ t * (100 ^ e * p) ≤ 3 * m :=
    le_trans (Nat.mul_le_mul_left _ hge) (Nat.mul_div_le _ _)
  have ht0 : t = 0 := by
    by_contra hne
    have h10 : 10 ≤ 10 ^ t := by
      calc 10 = 10 ^ 1 := by norm_num
        _ ≤ 10 ^ t := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h4 : 10 * (100 ^ e * p) ≤ 10 ^ t * (100 ^ e * p) := Nat.mul_le_mul_right _ h10
    have h5 : 100 ^ e * (3 * q) ≤ 100 ^ e * (10 * p) := Nat.mul_le_mul_left _ hq
    have h6 : 3 * m < 3 * (100 ^ e * q) := by omega
    linarith
  subst ht0
  rw [pow_zero, Nat.div_one, pow_split] at ht
  have hd : 100 ^ e ∣ 3 * m :=
    (Nat.dvd_mod_iff (Dvd.intro _ rfl)).1 (by rw [ht]; exact Dvd.intro _ rfl)
  have hd2 : 100 ^ e ∣ m :=
    Nat.Coprime.dvd_of_dvd_mul_left (Nat.Coprime.pow_left e (by norm_num)) hd
  obtain ⟨r, rfl⟩ := hd2
  refine ⟨r, rfl, Nat.lt_of_mul_lt_mul_left hm, ?_⟩
  rw [show 3 * (100 ^ e * r) = 100 ^ e * (3 * r) by ring, Nat.mul_mod_mul_left] at ht
  exact Nat.eq_of_mul_eq_mul_left hH ht

theorem mem_c {k j e x : ℕ} (hlt : j < k) (h1 : j / 16 + 1 = e) (h2 : bv (j % 16) = x) :
    100 ^ e * x ∈ T0 ++ (List.range k).map c := by
  apply List.mem_append_right
  exact List.mem_map.2 ⟨j, List.mem_range.2 hlt, by rw [c_def, h1, h2]⟩

theorem cover (k : ℕ) (h : k % 16 = 0 ∨ k % 16 = 4 ∨ k % 16 = 11 ∨ k % 16 = 15) :
    100 ^ ee k * cov (k % 16) ∈ T0 ++ (List.range k).map c := by
  rcases h with h | h | h | h
  · have he : ee k = k / 16 := by simp [ee, h]
    have hcv : cov (k % 16) = 550 := by simp [cov, h]
    rw [he, hcv]
    by_cases hk : k = 0
    · subst hk
      apply List.mem_append_left
      simpa using F9
    · exact mem_c (j := k - 4) (by omega) (by omega)
        (by rw [show (k - 4) % 16 = 12 by omega]; decide)
  · have he : ee k = k / 16 + 1 := by simp [ee, h]
    have hcv : cov (k % 16) = 55 := by simp [cov, h]
    rw [he, hcv]
    exact mem_c (j := k - 4) (by omega) (by omega)
      (by rw [show (k - 4) % 16 = 0 by omega]; decide)
  · have he : ee k = k / 16 + 1 := by simp [ee, h]
    have hcv : cov (k % 16) = 65 := by simp [cov, h]
    rw [he, hcv]
    exact mem_c (j := k - 8) (by omega) (by omega)
      (by rw [show (k - 8) % 16 = 3 by omega]; decide)
  · have he : ee k = k / 16 + 1 := by simp [ee, h]
    have hcv : cov (k % 16) = 650 := by simp [cov, h]
    rw [he, hcv]
    exact mem_c (j := k - 4) (by omega) (by omega)
      (by rw [show (k - 4) % 16 = 11 by omega]; decide)

theorem terms_tail : ∀ k, terms (k + 221) = T0 ++ (List.range k).map c := by
  intro k
  induction k with
  | zero => simpa using terms221
  | succ k ih =>
    have hi : k % 16 < 16 := Nat.mod_lt _ (by norm_num)
    obtain ⟨hl1, hl2, hq3, _, _, hq0⟩ := F1 _ hi
    obtain ⟨hpv, hc⟩ := pv_c k
    have hs : terms ((k + 220) + 2) = (T0 ++ (List.range k).map c) ++ [c k] := by
      apply step (n := k + 220) (p := pv k) ih (last_eq k)
      · rw [hc]; exact Nat.mul_pos (by positivity) hq0
      · intro hmem
        rcases List.mem_append.1 hmem with h | h
        · exact c_notin_T0 k h
        · obtain ⟨j, hj, he⟩ := List.mem_map.1 h
          exact c_ne (List.mem_range.1 hj) he
      · rw [hpv, hc]
        obtain ⟨t, _, w, _, h⟩ := F2 _ hi
        exact tail_pres hl1 hl2 h
      · intro m hm0 hmlt hpr
        rw [hpv] at hpr
        rw [hc] at hmlt
        obtain ⟨r, rfl, hr, hr3⟩ := tail_min hl1 hl2 hq3 hmlt hpr
        rcases F3 _ hi r hr with hbad | ⟨hrc, hcase⟩
        · exact absurd hr3 hbad
        rw [hrc]
        exact cover k hcase
    rw [List.range_succ, List.map_append, ← List.append_assoc]
    exact hs

theorem a_tail (k : ℕ) : a (k + 222) = c k := by
  have h := terms_tail (k + 1)
  have e : k + 222 = k + 1 + 221 := by omega
  unfold a
  rw [e, h, last_eq (k + 1)]
  simp [pv]

theorem terms_succ_ex (n : ℕ) : ∃ x, terms (n + 1) = terms n ++ [x] := by
  cases n with
  | zero => exact ⟨1, rfl⟩
  | succ n => exact ⟨_, rfl⟩

theorem terms_length (n : ℕ) : (terms n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨x, hx⟩ := terms_succ_ex n
    rw [hx]
    simp [ih]

theorem terms_take (n d : ℕ) : terms n = (terms (n + d)).take n := by
  induction d with
  | zero => exact (List.take_of_length_le (le_of_eq (terms_length n))).symm
  | succ d ih =>
    obtain ⟨x, hx⟩ := terms_succ_ex (n + d)
    rw [← Nat.add_assoc, hx, List.take_append_of_le_length (by rw [terms_length]; omega)]
    exact ih

theorem a_init (i : ℕ) (hi : i < 16) : a (206 + i) = bv i := by
  have h := terms_take (206 + i) (15 - i)
  rw [show 206 + i + (15 - i) = 221 by omega, terms221] at h
  unfold a
  rw [h]
  exact F8 i hi


theorem main' : ∀ n : ℕ, 222 ≤ n → a n = 100 * a (n - 16) := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 222 := ⟨n - 222, by omega⟩
  rw [a_tail]
  by_cases hk : k < 16
  · rw [show k + 222 - 16 = 206 + k by omega, a_init k hk, c_def, Nat.div_eq_of_lt hk,
      Nat.mod_eq_of_lt hk]
    norm_num
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 16 := ⟨k - 16, by omega⟩
    rw [show j + 16 + 222 - 16 = j + 222 by omega, a_tail, c_def, c_def,
      Nat.add_div_right _ (by norm_num), Nat.add_mod_right, pow_succ]
    ring

-- ---- Bridge to the statement's definitions ------------------------------------------------------

theorem contains_iff {x y : ℕ} : Contains x y ↔ 0 < x ∧ PresentIn x y := by
  unfold Contains
  constructor
  · rintro ⟨d, p, s, r, h1, h2, hr, rfl⟩
    have hx : 0 < x := lt_of_lt_of_le (by positivity) h1
    refine ⟨hx, presentIn_iff.2 ⟨s, ?_⟩⟩
    rw [len_eq h1 h2]
    have hd : ((p * 10 ^ (d + 1) + x) * 10 ^ s + r) / 10 ^ s = p * 10 ^ (d + 1) + x := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hr, zero_add]
    rw [hd, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h2]
  · rintro ⟨hx, hp⟩
    obtain ⟨t, ht⟩ := presentIn_iff.1 hp
    set L := (Nat.digits 10 x).length with hL
    have hL1 : 1 ≤ L := by
      rw [hL, Nat.length_digits 10 x (by norm_num) hx.ne']
      omega
    have hlo : 10 ^ L ≤ 10 * x := by
      rw [hL]; exact Nat.base_pow_length_digits_le 10 x (by norm_num) hx.ne'
    have hhi : x < 10 ^ L := by
      rw [hL]; exact Nat.lt_base_pow_length_digits (by norm_num)
    have hsplit : 10 ^ L = 10 * 10 ^ (L - 1) := by
      rw [← pow_succ', show L - 1 + 1 = L by omega]
    have h1 : y / 10 ^ t / 10 ^ L * 10 ^ L + x = y / 10 ^ t := by
      rw [← ht]; exact Nat.div_add_mod' _ _
    refine ⟨L - 1, y / 10 ^ t / 10 ^ L, t, y % 10 ^ t, ?_, ?_, Nat.mod_lt _ (by positivity), ?_⟩
    · rw [hsplit] at hlo
      exact Nat.le_of_mul_le_mul_left hlo (by norm_num)
    · rw [show L - 1 + 1 = L by omega]; exact hhi
    · rw [show L - 1 + 1 = L by omega]
      calc y = y / 10 ^ t * 10 ^ t + y % 10 ^ t := (Nat.div_add_mod' y (10 ^ t)).symm
        _ = (y / 10 ^ t / 10 ^ L * 10 ^ L + x) * 10 ^ t + y % 10 ^ t := by rw [h1]

/-- Every positive term has a valid successor outside any given finite list. -/
theorem exists_succ {p : ℕ} (hp : 0 < p) (l : List ℕ) :
    ∃ m, 0 < m ∧ m ∉ l ∧ PresentIn p (3 * m) := by
  have h1 : 10 ^ Nat.log 10 p ≤ p := Nat.pow_log_le_self 10 hp.ne'
  have h2 : p < 10 ^ (Nat.log 10 p + 1) := Nat.lt_pow_succ_log_self (by norm_num) p
  obtain ⟨P, hP⟩ : ∃ P, P = l.sum + 1 := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = P * 10 ^ (Nat.log 10 p + 1) + p := ⟨_, rfl⟩
  have hYP : P ≤ Y := by
    have : P ≤ P * 10 ^ (Nat.log 10 p + 1) := Nat.le_mul_of_pos_right P (by positivity)
    omega
  obtain ⟨r, hr⟩ : ∃ r, r = (3 - Y * 10 % 3) % 3 := ⟨_, rfl⟩
  have hr3 : r < 10 ^ 1 := by norm_num; omega
  have hdiv : (Y * 10 + r) % 3 = 0 := by omega
  refine ⟨(Y * 10 + r) / 3, by omega, ?_, ?_⟩
  · intro hmem
    have := List.le_sum_of_mem hmem
    omega
  · have hc : Contains p (3 * ((Y * 10 + r) / 3)) := by
      unfold Contains
      refine ⟨Nat.log 10 p, P, 1, r, h1, h2, hr3, ?_⟩
      rw [pow_one, ← hY]
      omega
    exact (contains_iff.1 hc).2

theorem a_one : a 1 = 1 := by simp [a, terms]

theorem a_succ_succ (n : ℕ) : a (n + 2) =
    sInf {m : ℕ | 0 < m ∧ m ∉ terms (n + 1) ∧ PresentIn (a (n + 1)) (3 * m)} := by
  have e : terms (n + 2) = terms (n + 1) ++ [sInf {m : ℕ | 0 < m ∧ m ∉ terms (n + 1) ∧
      PresentIn ((terms (n + 1)).getLastD 0) (3 * m)}] := rfl
  unfold a
  rw [e]
  simp

theorem seq_step (n : ℕ) (hp : 0 < a (n + 1)) :
    0 < a (n + 2) ∧ a (n + 2) ∉ terms (n + 1) ∧ PresentIn (a (n + 1)) (3 * a (n + 2)) ∧
    ∀ m, 0 < m → m ∉ terms (n + 1) → PresentIn (a (n + 1)) (3 * m) → a (n + 2) ≤ m := by
  obtain ⟨m0, hm0⟩ := exists_succ hp (terms (n + 1))
  have hne : Set.Nonempty {m : ℕ | 0 < m ∧ m ∉ terms (n + 1) ∧ PresentIn (a (n + 1)) (3 * m)} :=
    ⟨m0, hm0⟩
  have hmem := Nat.sInf_mem hne
  rw [← a_succ_succ] at hmem
  refine ⟨hmem.1, hmem.2.1, hmem.2.2, fun m h1 h2 h3 => ?_⟩
  rw [a_succ_succ]
  exact Nat.sInf_le ⟨h1, h2, h3⟩

theorem a_pos : ∀ n, 0 < a (n + 1)
  | 0 => by rw [show (0 : ℕ) + 1 = 1 from rfl, a_one]; norm_num
  | n + 1 => (seq_step n (a_pos n)).1

theorem terms_succ' (n : ℕ) : terms (n + 1) = terms n ++ [a (n + 1)] := by
  obtain ⟨x, hx⟩ := terms_succ_ex n
  have hax : a (n + 1) = x := by unfold a; rw [hx]; simp
  rw [hax, hx]

theorem terms_eq_map : ∀ n, terms n = (List.range n).map (fun j => a (j + 1)) := by
  intro n
  induction n with
  | zero => simp [terms]
  | succ n ih => rw [terms_succ', ih, List.range_succ, List.map_append]; simp

theorem mem_terms (n x : ℕ) : x ∈ terms (n + 1) ↔ ∃ j ≤ n, a (j + 1) = x := by
  rw [terms_eq_map, List.mem_map]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j, by rw [List.mem_range] at hj; omega, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j, List.mem_range.2 (by omega), rfl⟩

theorem isSeq : IsSequence (fun n => a (n + 1)) := by
  unfold IsSequence
  beta_reduce
  refine ⟨a_one, fun n => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := seq_step n (a_pos n)
  refine ⟨h1, ?_, ?_, ?_⟩
  · intro j hj heq
    exact h2 ((mem_terms n _).2 ⟨j, hj, heq.symm⟩)
  · exact contains_iff.2 ⟨a_pos n, h3⟩
  · intro b hb hc hne
    apply h4 b hb
    · intro hbm
      obtain ⟨j, hj, hjb⟩ := (mem_terms n b).1 hbm
      exact hne j hj hjb.symm
    · exact (contains_iff.1 hc).2

theorem isSeq_unique {f : ℕ → ℕ} (hf : IsSequence f) : ∀ n, f n = a (n + 1) := by
  have hA := isSeq
  unfold IsSequence at hf hA
  beta_reduce at hA
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · rw [hf.1]; exact hA.1.symm
    · obtain ⟨f1, f2, f3, f4⟩ := hf.2 n
      obtain ⟨g1, g2, g3, g4⟩ := hA.2 n
      have hfn : f n = a (n + 1) := ih n (by omega)
      have hj : ∀ j ≤ n, f j = a (j + 1) := fun j hj => ih j (by omega)
      apply le_antisymm
      · apply f4 _ g1
        · rw [hfn]; exact g3
        · intro j hj' heq
          rw [hj j hj'] at heq
          exact g2 j hj' heq
      · apply g4 _ f1
        · rw [← hfn]; exact f3
        · intro j hj' heq
          rw [← hj j hj'] at heq
          exact f2 j hj' heq

end OMA.A338942Aux

open OMA.A338942Aux in
theorem OMA.solution : type_of% @OMA.S_oeis_a338942.main := by
  refine ⟨⟨_, isSeq⟩, fun f hf n hn => ?_⟩
  rw [isSeq_unique hf n, isSeq_unique hf (n - 16), show n - 16 + 1 = n + 1 - 16 by omega]
  exact main' (n + 1) (by omega)
