import OMAStatements.S_oeis_a249351

namespace OMA.Sib

/-- A003056(n): the largest `k` with `k(k+1)/2 ≤ n`, the length of row `n`. -/
def A003056 (n : ℕ) : ℕ := Nat.findGreatest (fun k => k * (k + 1) / 2 ≤ n) n

/-- A237048: `T(n, k) = 1` if `k(k+1)/2 ≤ n` and `k ∣ n - k(k+1)/2`, otherwise `0`. -/
def T (n k : ℕ) : ℕ := if k * (k + 1) / 2 ≤ n ∧ k ∣ n - k * (k + 1) / 2 then 1 else 0

/-- Pairs `(s, j)` with `s, j ≥ 1` and `s + (s + 1) + ... + (s + j - 1) = n`. -/
def reps (n : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter (fun p => ∑ i ∈ Finset.range p.2, (p.1 + i) = n)

open Classical in
/-- A067742(n): the number of divisors of `n` in the half-open interval `[sqrt(n/2), sqrt(n*2))`. -/
noncomputable def A067742 (n : ℕ) : ℕ :=
  (n.divisors.filter
    (fun d : ℕ => Real.sqrt ((n : ℝ) / 2) ≤ (d : ℝ) ∧ (d : ℝ) < Real.sqrt ((n : ℝ) * 2))).card

/-- A082647(n): the number of ways `n` is the sum of `d` consecutive positive integers where
`d > 0` is a divisor of `n`. -/
def A082647 (n : ℕ) : ℕ := ((reps n).filter (fun p => p.2 ∣ n)).card

/-- A131576(n): the number of ways to write `n` as a sum of an even number of consecutive positive
integers. -/
def A131576 (n : ℕ) : ℕ := ((reps n).filter (fun p => Even p.2)).card


end OMA.Sib

namespace OMA.P237048

open OMA.Sib

/-! ### Representations as sums of consecutive integers -/

lemma sum_formula (s j : ℕ) : (∑ i ∈ Finset.range j, (s + i)) * 2 + j = j * (2 * s + j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ]
    nlinarith [ih]

lemma sum_formula' (s j : ℕ) : (∑ i ∈ Finset.range j, (s + i)) * 2 = j * (2 * s + j - 1) := by
  have h := sum_formula s j
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp
  · obtain ⟨q, hq⟩ : ∃ q, 2 * s + j = q + 1 := ⟨2 * s + j - 1, by omega⟩
    rw [hq, Nat.add_sub_cancel]
    rw [hq, mul_add, mul_one] at h
    omega

/-- `(s, j)` represents `n` iff `s, j ≥ 1` and `j * (2 * s + j - 1) = 2 * n`. -/
lemma mem_reps {n s j : ℕ} :
    (s, j) ∈ reps n ↔ 1 ≤ s ∧ 1 ≤ j ∧ j * (2 * s + j - 1) = 2 * n := by
  unfold reps
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  have hf := sum_formula' s j
  constructor
  · rintro ⟨⟨⟨hs, -⟩, hj, -⟩, hsum⟩
    refine ⟨hs, hj, ?_⟩
    rw [← hf, hsum, mul_comm]
  · rintro ⟨hs, hj, h⟩
    generalize hq : 2 * s + j - 1 = q at hf h
    have hq2 : 2 ≤ q := by omega
    have hqs : 2 * s ≤ q := by omega
    have h1 : q ≤ j * q := Nat.le_mul_of_pos_left q hj
    have h2 : j * 2 ≤ j * q := Nat.mul_le_mul_left j hq2
    refine ⟨⟨⟨hs, by omega⟩, hj, by omega⟩, by omega⟩

/-! ### Odd divisors -/

lemma odd_dvd_of_dvd_two_mul {n k m d : ℕ} (hn : n = 2 ^ k * m) (hd : Odd d)
    (h : d ∣ 2 * n) : d ∣ m := by
  have h2 : 2 * n = 2 ^ (k + 1) * m := by rw [hn]; ring
  rw [h2] at h
  exact (Nat.Coprime.pow_right (k + 1) (Nat.coprime_two_right.mpr hd)).dvd_of_dvd_mul_left h

lemma div_facts {n k m d : ℕ} (hm : Odd m) (hn : n = 2 ^ k * m) (hdm : d ∣ m) :
    d % 2 = 1 ∧ 0 < d ∧ d * (2 * n / d) = 2 * n ∧ (2 * n / d) % 2 = 0 ∧ 0 < 2 * n / d := by
  have hm0 : 0 < m := hm.pos
  have hdn : d ∣ n := hdm.trans ⟨2 ^ k, by rw [hn]; ring⟩
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdm hm0
  have hn0 : 0 < n := by rw [hn]; positivity
  have hdiv : 2 * n / d = 2 * (n / d) := Nat.mul_div_assoc 2 hdn
  have hnd : 0 < n / d := Nat.div_pos (Nat.le_of_dvd hn0 hdn) hdpos
  refine ⟨Nat.odd_iff.mp (hm.of_dvd_nat hdm), hdpos,
    Nat.mul_div_cancel' (Dvd.dvd.mul_left hdn 2), ?_, ?_⟩
  · rw [hdiv]; omega
  · rw [hdiv]; omega

/-- Odd divisors `d` of `n` (that is, divisors of the odd part `m`) with `2n < d²`. -/
def Sgt (n m : ℕ) : Finset ℕ := m.divisors.filter (fun d => 2 * n < d ^ 2)

/-- Odd divisors `d` of `n` with `d² < 2n`. -/
def Slt (n m : ℕ) : Finset ℕ := m.divisors.filter (fun d => d ^ 2 < 2 * n)

/-- The image of `Sgt` under `d ↦ m / d`. -/
def Tset (k m : ℕ) : Finset ℕ := m.divisors.filter (fun e => 2 * 2 ^ k * e ^ 2 < m)

/-- The rest of `Slt`. -/
def W (n k m : ℕ) : Finset ℕ := (Slt n m).filter (fun e => ¬ 2 * 2 ^ k * e ^ 2 < m)

/-- Middle divisors, with the square roots cleared. -/
def Mset (n : ℕ) : Finset ℕ := n.divisors.filter (fun d => n ≤ 2 * d ^ 2 ∧ d ^ 2 < 2 * n)

/-- Even-length representations correspond to `Sgt` via `(s, j) ↦ 2s + j - 1`. -/
theorem card_even {n k m : ℕ} (hm : Odd m) (hn : n = 2 ^ k * m) :
    A131576 n = (Sgt n m).card := by
  have hm0 : m ≠ 0 := hm.pos.ne'
  unfold A131576 Sgt
  apply Finset.card_nbij' (fun p => 2 * p.1 + p.2 - 1)
    (fun d => ((d + 1 - 2 * n / d) / 2, 2 * n / d))
  · rintro ⟨s, j⟩ hp
    simp only [Finset.mem_coe, Finset.mem_filter, mem_reps, Nat.even_iff] at hp
    obtain ⟨⟨hs, hj, h⟩, hev⟩ := hp
    simp only [Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors]
    have hdodd : Odd (2 * s + j - 1) := Nat.odd_iff.mpr (by omega)
    refine ⟨⟨odd_dvd_of_dvd_two_mul hn hdodd ⟨j, by rw [← h]; ring⟩, hm0⟩, ?_⟩
    have hlt : j * (2 * s + j - 1) < (2 * s + j - 1) * (2 * s + j - 1) :=
      Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
    rw [pow_two, ← h]
    exact hlt
  · intro d hd
    simp only [Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors] at hd
    obtain ⟨⟨hdm, -⟩, hlt⟩ := hd
    obtain ⟨hd1, hdpos, hdj, hj2, hj1⟩ := div_facts hm hn hdm
    have hjd : 2 * n / d < d := by
      apply Nat.lt_of_mul_lt_mul_left (a := d)
      rw [hdj, ← pow_two]
      exact hlt
    simp only [Finset.mem_coe, Finset.mem_filter, mem_reps, Nat.even_iff]
    generalize 2 * n / d = j at *
    refine ⟨⟨by omega, hj1, ?_⟩, hj2⟩
    have : 2 * ((d + 1 - j) / 2) + j - 1 = d := by omega
    rw [this, mul_comm]
    exact hdj
  · rintro ⟨s, j⟩ hp
    simp only [Finset.mem_coe, Finset.mem_filter, mem_reps, Nat.even_iff] at hp
    obtain ⟨⟨hs, hj, h⟩, hev⟩ := hp
    have hq : 2 * n / (2 * s + j - 1) = j := Nat.div_eq_of_eq_mul_left (by omega) h.symm
    simp only [hq, Prod.mk.injEq, and_true]
    omega
  · intro d hd
    simp only [Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors] at hd
    obtain ⟨⟨hdm, -⟩, hlt⟩ := hd
    obtain ⟨hd1, hdpos, hdj, hj2, hj1⟩ := div_facts hm hn hdm
    have hjd : 2 * n / d < d := by
      apply Nat.lt_of_mul_lt_mul_left (a := d)
      rw [hdj, ← pow_two]
      exact hlt
    show 2 * ((d + 1 - 2 * n / d) / 2) + 2 * n / d - 1 = d
    generalize 2 * n / d = j at *
    omega

/-- Representations whose length divides `n` correspond to `Slt` via `(s, j) ↦ j`. -/
theorem card_div {n k m : ℕ} (hm : Odd m) (hn : n = 2 ^ k * m) :
    A082647 n = (Slt n m).card := by
  have hm0 : m ≠ 0 := hm.pos.ne'
  have hmn : m ∣ n := ⟨2 ^ k, by rw [hn]; ring⟩
  unfold A082647 Slt
  apply Finset.card_nbij' (fun p => p.2) (fun d => ((2 * n / d + 1 - d) / 2, d))
  · rintro ⟨s, j⟩ hp
    simp only [Finset.mem_coe, Finset.mem_filter, mem_reps] at hp
    obtain ⟨⟨hs, hj, h⟩, r, hr⟩ := hp
    simp only [Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors]
    have hq : 2 * s + j - 1 = 2 * r := by
      apply Nat.eq_of_mul_eq_mul_left (n := j) (by omega)
      rw [h, hr]
      ring
    have hjodd : Odd j := Nat.odd_iff.mpr (by omega)
    refine ⟨⟨odd_dvd_of_dvd_two_mul hn hjodd ⟨_, h.symm⟩, hm0⟩, ?_⟩
    have hlt : j * j < j * (2 * s + j - 1) := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    rw [pow_two, ← h]
    exact hlt
  · intro d hd
    simp only [Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors] at hd
    obtain ⟨⟨hdm, -⟩, hlt⟩ := hd
    obtain ⟨hd1, hdpos, hdq, hq2, hq1⟩ := div_facts hm hn hdm
    have hdq' : d < 2 * n / d := by
      apply Nat.lt_of_mul_lt_mul_left (a := d)
      rw [hdq, ← pow_two]
      exact hlt
    simp only [Finset.mem_coe, Finset.mem_filter, mem_reps]
    refine ⟨⟨by omega, hdpos, ?_⟩, hdm.trans hmn⟩
    generalize 2 * n / d = q at *
    have : 2 * ((q + 1 - d) / 2) + d - 1 = q := by omega
    rw [this]
    exact hdq
  · rintro ⟨s, j⟩ hp
    simp only [Finset.mem_coe, Finset.mem_filter, mem_reps] at hp
    obtain ⟨⟨hs, hj, h⟩, -⟩ := hp
    have hq : 2 * n / j = 2 * s + j - 1 := Nat.div_eq_of_eq_mul_right (by omega) h.symm
    simp only [hq, Prod.mk.injEq, and_true]
    omega
  · intro d _
    rfl

/-! ### The middle divisors -/

lemma swap_lt {m c d e : ℕ} (hde : d * e = m) (hm : 0 < m) : c * m < d ^ 2 ↔ c * e ^ 2 < m := by
  have he : 0 < e := Nat.pos_of_ne_zero (by rintro rfl; simp at hde; omega)
  have h2 : d ^ 2 * e ^ 2 = m * m := by rw [← hde]; ring
  constructor
  · intro h
    have h1 : c * m * e ^ 2 < d ^ 2 * e ^ 2 := Nat.mul_lt_mul_of_pos_right h (by positivity)
    have h3 : c * e ^ 2 * m < m * m := by
      calc c * e ^ 2 * m = c * m * e ^ 2 := by ring
        _ < d ^ 2 * e ^ 2 := h1
        _ = m * m := h2
    exact Nat.lt_of_mul_lt_mul_right h3
  · intro h
    have h1 : c * e ^ 2 * m < m * m := Nat.mul_lt_mul_of_pos_right h hm
    have h3 : c * m * e ^ 2 < d ^ 2 * e ^ 2 := by
      calc c * m * e ^ 2 = c * e ^ 2 * m := by ring
        _ < m * m := h1
        _ = d ^ 2 * e ^ 2 := h2.symm
    exact Nat.lt_of_mul_lt_mul_right h3

/-- `d ↦ m / d` maps `Sgt` onto `Tset`. -/
theorem card_Sgt_T {n k m : ℕ} (hm : Odd m) (hn : n = 2 ^ k * m) :
    (Sgt n m).card = (Tset k m).card := by
  have hm0 : m ≠ 0 := hm.pos.ne'
  have hmpos : 0 < m := hm.pos
  have h2n : 2 * n = 2 * 2 ^ k * m := by rw [hn]; ring
  unfold Sgt Tset
  apply Finset.card_nbij' (fun d => m / d) (fun e => m / e)
  · intro d hd
    simp only [Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors] at hd ⊢
    obtain ⟨⟨hdm, -⟩, hlt⟩ := hd
    refine ⟨⟨Nat.div_dvd_of_dvd hdm, hm0⟩, ?_⟩
    rw [h2n] at hlt
    exact (swap_lt (Nat.mul_div_cancel' hdm) hmpos).mp hlt
  · intro e he
    simp only [Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors] at he ⊢
    obtain ⟨⟨hem, -⟩, hlt⟩ := he
    refine ⟨⟨Nat.div_dvd_of_dvd hem, hm0⟩, ?_⟩
    rw [h2n]
    exact (swap_lt (Nat.div_mul_cancel hem) hmpos).mpr hlt
  · intro d hd
    simp only [Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors] at hd
    exact Nat.div_div_self hd.1.1 hm0
  · intro e he
    simp only [Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors] at he
    exact Nat.div_div_self he.1.1 hm0

/-- `Slt` splits into `Tset` and `W`. -/
theorem card_Slt_split {n k m : ℕ} (hn : n = 2 ^ k * m) :
    (Slt n m).card = (Tset k m).card + (W n k m).card := by
  have hfil : (Slt n m).filter (fun e => 2 * 2 ^ k * e ^ 2 < m) = Tset k m := by
    ext e
    simp only [Slt, Tset, Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hd, -⟩, h⟩
      exact ⟨hd, h⟩
    · rintro ⟨hd, h⟩
      refine ⟨⟨hd, ?_⟩, h⟩
      have h1 : e ^ 2 ≤ 2 * 2 ^ k * e ^ 2 := Nat.le_mul_of_pos_left _ (by positivity)
      have h2 : m ≤ 2 * 2 ^ k * m := Nat.le_mul_of_pos_left _ (by positivity)
      have h3 : 2 * n = 2 * 2 ^ k * m := by rw [hn]; ring
      omega
  rw [← hfil, W]
  exact (Finset.card_filter_add_card_filter_not (s := Slt n m) _).symm

lemma odd_part_unique {e e' : ℕ} (he : Odd e) (he' : Odd e') :
    ∀ i j : ℕ, 2 ^ i * e = 2 ^ j * e' → e = e' := by
  intro i
  induction i with
  | zero =>
    intro j h
    cases j with
    | zero => simpa using h
    | succ j =>
      exfalso
      rw [pow_zero, one_mul, pow_succ] at h
      exact (Nat.not_even_iff_odd.mpr he) ⟨2 ^ j * e', by rw [h]; ring⟩
  | succ i ih =>
    intro j h
    cases j with
    | zero =>
      exfalso
      rw [pow_zero, one_mul, pow_succ] at h
      exact (Nat.not_even_iff_odd.mpr he') ⟨2 ^ i * e, by rw [← h]; ring⟩
    | succ j =>
      apply ih j
      rw [pow_succ, pow_succ] at h
      have h' : 2 * (2 ^ i * e) = 2 * (2 ^ j * e') := by
        calc 2 * (2 ^ i * e) = 2 ^ i * 2 * e := by ring
          _ = 2 ^ j * 2 * e' := h
          _ = 2 * (2 ^ j * e') := by ring
      omega

lemma decomp {d k m : ℕ} (hd : d ∣ 2 ^ k * m) : ∃ i ≤ k, ∃ e, e ∣ m ∧ d = 2 ^ i * e := by
  obtain ⟨y, z, hy, hz, rfl⟩ := Nat.dvd_mul.mp hd
  obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hy
  exact ⟨i, hi, z, hz, rfl⟩

/-- `e ↦ 2^i * e`, with the unique `i ≤ k` putting `2 (2^i e)²` in `[n, 4n)`, maps `W` onto the
middle divisors. -/
theorem card_W {n k m : ℕ} (hm : Odd m) (hn : n = 2 ^ k * m) :
    (W n k m).card = (Mset n).card := by
  have hm0 : m ≠ 0 := hm.pos.ne'
  apply Finset.card_bij
    (fun e _ => 2 ^ Nat.findGreatest (fun i => (2 ^ i * e) ^ 2 < 2 * n) k * e)
  · intro e he
    simp only [W, Slt, Finset.mem_filter, Nat.mem_divisors] at he
    obtain ⟨⟨⟨hem, -⟩, hlt⟩, hge⟩ := he
    have hge' := Nat.not_lt.mp hge
    have hP0 : (2 ^ 0 * e) ^ 2 < 2 * n := by simpa using hlt
    have hPi := Nat.findGreatest_spec (P := fun i => (2 ^ i * e) ^ 2 < 2 * n) (Nat.zero_le k) hP0
    have hik := Nat.findGreatest_le (P := fun i => (2 ^ i * e) ^ 2 < 2 * n) k
    set i := Nat.findGreatest (fun i => (2 ^ i * e) ^ 2 < 2 * n) k with hi
    simp only [Mset, Finset.mem_filter, Nat.mem_divisors]
    refine ⟨⟨?_, by rw [hn]; exact Nat.mul_ne_zero (by positivity) hm0⟩, ?_, hPi⟩
    · rw [hn]
      exact Nat.mul_dvd_mul (Nat.pow_dvd_pow 2 hik) hem
    · rcases Nat.lt_or_ge i k with hik' | hik'
      · have hlt1 : i < i + 1 := by omega
        have hle1 : i + 1 ≤ k := by omega
        have hnot : ¬ (2 ^ (i + 1) * e) ^ 2 < 2 * n :=
          Nat.findGreatest_is_greatest (P := fun i => (2 ^ i * e) ^ 2 < 2 * n) hlt1 hle1
        have h4 : (2 ^ (i + 1) * e) ^ 2 = 4 * (2 ^ i * e) ^ 2 := by ring
        omega
      · have hik'' : i = k := le_antisymm hik hik'
        rw [hik'', hn]
        calc 2 ^ k * m ≤ 2 ^ k * (2 * 2 ^ k * e ^ 2) := Nat.mul_le_mul_left _ hge'
          _ = 2 * (2 ^ k * e) ^ 2 := by ring
  · intro e₁ he₁ e₂ he₂ heq
    simp only [W, Slt, Finset.mem_filter, Nat.mem_divisors] at he₁ he₂
    exact odd_part_unique (hm.of_dvd_nat he₁.1.1.1) (hm.of_dvd_nat he₂.1.1.1) _ _ heq
  · intro d hd
    simp only [Mset, Finset.mem_filter, Nat.mem_divisors] at hd
    obtain ⟨⟨hdn, -⟩, hle, hlt⟩ := hd
    rw [hn] at hdn
    obtain ⟨i, hik, e, hem, rfl⟩ := decomp hdn
    have h1 : e ^ 2 ≤ (2 ^ i * e) ^ 2 :=
      Nat.pow_le_pow_left (Nat.le_mul_of_pos_left e (by positivity)) 2
    have hfg : Nat.findGreatest (fun i => (2 ^ i * e) ^ 2 < 2 * n) k = i := by
      rw [Nat.findGreatest_eq_iff]
      refine ⟨hik, fun _ => hlt, ?_⟩
      intro j hij hjk hPj
      have h4 : (2 ^ (i + 1) * e) ^ 2 ≤ (2 ^ j * e) ^ 2 :=
        Nat.pow_le_pow_left (Nat.mul_le_mul_right e (Nat.pow_le_pow_right (by norm_num) hij)) 2
      have h5 : (2 ^ (i + 1) * e) ^ 2 = 4 * (2 ^ i * e) ^ 2 := by ring
      omega
    refine ⟨e, ?_, ?_⟩
    · simp only [W, Slt, Finset.mem_filter, Nat.mem_divisors]
      refine ⟨⟨⟨hem, hm0⟩, by omega⟩, Nat.not_lt.mpr ?_⟩
      have h2 : (2 ^ i * e) ^ 2 ≤ (2 ^ k * e) ^ 2 :=
        Nat.pow_le_pow_left (Nat.mul_le_mul_right e (Nat.pow_le_pow_right (by norm_num) hik)) 2
      have h3 : 2 ^ k * m ≤ 2 ^ k * (2 * 2 ^ k * e ^ 2) := by
        calc 2 ^ k * m = n := hn.symm
          _ ≤ 2 * (2 ^ i * e) ^ 2 := hle
          _ ≤ 2 * (2 ^ k * e) ^ 2 := Nat.mul_le_mul_left 2 h2
          _ = 2 ^ k * (2 * 2 ^ k * e ^ 2) := by ring
      exact Nat.le_of_mul_le_mul_left h3 (by positivity)
    · show 2 ^ Nat.findGreatest (fun i => (2 ^ i * e) ^ 2 < 2 * n) k * e = 2 ^ i * e
      rw [hfg]

lemma real_cond (n d : ℕ) :
    (Real.sqrt ((n : ℝ) / 2) ≤ (d : ℝ) ∧ (d : ℝ) < Real.sqrt ((n : ℝ) * 2)) ↔
      (n ≤ 2 * d ^ 2 ∧ d ^ 2 < 2 * n) := by
  rw [Real.sqrt_le_left (Nat.cast_nonneg d), Real.lt_sqrt (Nat.cast_nonneg d)]
  constructor
  · rintro ⟨h1, h2⟩
    constructor
    · have h : (n : ℝ) ≤ 2 * (d : ℝ) ^ 2 := by linarith
      exact_mod_cast h
    · have h : (d : ℝ) ^ 2 < 2 * (n : ℝ) := by linarith
      exact_mod_cast h
  · rintro ⟨h1, h2⟩
    have h1' : (n : ℝ) ≤ 2 * (d : ℝ) ^ 2 := by exact_mod_cast h1
    have h2' : (d : ℝ) ^ 2 < 2 * (n : ℝ) := by exact_mod_cast h2
    constructor <;> linarith

lemma A067742_eq (n : ℕ) : A067742 n = (Mset n).card := by
  unfold A067742 Mset
  congr 1
  ext d
  simp only [Finset.mem_filter]
  exact and_congr_right (fun _ => real_cond n d)

theorem card_middle {n k m : ℕ} (hm : Odd m) (hn : n = 2 ^ k * m) :
    (Slt n m).card = (Sgt n m).card + A067742 n := by
  rw [card_Slt_split hn, card_Sgt_T hm hn, card_W hm hn, A067742_eq]

/-! ### The triangle -/

lemma tri (k : ℕ) : 2 * (k * (k + 1) / 2) = k * (k + 1) :=
  Nat.mul_div_cancel' (Nat.even_mul_succ_self k).two_dvd

/-- A representation of length `k` starting at `s` exists iff `n = k(k+1)/2 + k (s - 1)`. -/
lemma mem_reps_k {n s k : ℕ} (hk : 1 ≤ k) :
    (s, k) ∈ reps n ↔ 1 ≤ s ∧ n = k * (k + 1) / 2 + k * (s - 1) := by
  rw [mem_reps]
  have ht := tri k
  constructor
  · rintro ⟨hs, -, h⟩
    refine ⟨hs, ?_⟩
    obtain ⟨u, rfl⟩ : ∃ u, s = u + 1 := ⟨s - 1, by omega⟩
    have h' : k * (2 * (u + 1) + k - 1) = k * (k + 1) + 2 * (k * u) := by
      rw [show 2 * (u + 1) + k - 1 = (k + 1) + 2 * u by omega]
      ring
    rw [Nat.add_sub_cancel]
    omega
  · rintro ⟨hs, h⟩
    refine ⟨hs, hk, ?_⟩
    obtain ⟨u, rfl⟩ : ∃ u, s = u + 1 := ⟨s - 1, by omega⟩
    have h' : k * (2 * (u + 1) + k - 1) = k * (k + 1) + 2 * (k * u) := by
      rw [show 2 * (u + 1) + k - 1 = (k + 1) + 2 * u by omega]
      ring
    rw [Nat.add_sub_cancel] at h
    omega

/-- Conjecture 6: `T(n, k)` counts the partitions of `n` into exactly `k` consecutive parts. -/
theorem T_eq_card {n k : ℕ} (hk : 1 ≤ k) :
    T n k = ((reps n).filter (fun p => p.2 = k)).card := by
  unfold T
  split_ifs with h
  · obtain ⟨h1, c, hc⟩ := h
    symm
    rw [Finset.card_eq_one]
    refine ⟨(c + 1, k), ?_⟩
    ext ⟨s, j⟩
    simp only [Finset.mem_filter, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨hp, rfl⟩
      rw [mem_reps_k hk] at hp
      obtain ⟨hs, hn⟩ := hp
      refine ⟨?_, rfl⟩
      have h2 : j * (s - 1) = j * c := by omega
      have h3 := Nat.eq_of_mul_eq_mul_left (by omega) h2
      omega
    · rintro ⟨rfl, rfl⟩
      refine ⟨?_, rfl⟩
      rw [mem_reps_k hk]
      refine ⟨by omega, ?_⟩
      rw [Nat.add_sub_cancel]
      omega
  · symm
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro ⟨s, j⟩ hp hj
    simp only at hj
    subst hj
    rw [mem_reps_k hk] at hp
    obtain ⟨hs, hn⟩ := hp
    exact h ⟨by omega, s - 1, by omega⟩

/-- Every representation has length at most A003056(n). -/
lemma rep_le {n s j : ℕ} (h : (s, j) ∈ reps n) : j ≤ A003056 n := by
  rw [mem_reps] at h
  obtain ⟨hs, hj, h⟩ := h
  have h1 : j * (j + 1) ≤ j * (2 * s + j - 1) := Nat.mul_le_mul_left j (by omega)
  have h2 : j * 2 ≤ j * (j + 1) := Nat.mul_le_mul_left j (by omega)
  have hle : j * (j + 1) / 2 ≤ n := by omega
  have hjn : j ≤ n := by omega
  exact Nat.le_findGreatest hjn hle

lemma dvd_iff_odd {n s j : ℕ} (h : (s, j) ∈ reps n) : j ∣ n ↔ Odd j := by
  rw [mem_reps] at h
  obtain ⟨hs, hj, h⟩ := h
  constructor
  · rintro ⟨r, hr⟩
    have hq : 2 * s + j - 1 = 2 * r := by
      apply Nat.eq_of_mul_eq_mul_left (n := j) (by omega)
      rw [h, hr]
      ring
    exact Nat.odd_iff.mpr (by omega)
  · intro hodd
    exact (Nat.coprime_two_right.mpr hodd).dvd_of_dvd_mul_left ⟨_, h.symm⟩

lemma A082647_odd (n : ℕ) : A082647 n = ((reps n).filter (fun p => Odd p.2)).card := by
  unfold A082647
  congr 1
  apply Finset.filter_congr
  rintro ⟨s, j⟩ hp
  exact dvd_iff_odd hp

/-- Summing column counts over a set of lengths that contains all lengths satisfying `P`. -/
lemma sum_T_filter (n : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    (∑ k ∈ (Finset.Icc 1 (A003056 n)).filter P, T n k) =
      ((reps n).filter (fun p => P p.2)).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (t := (Finset.Icc 1 (A003056 n)).filter P)]
  · apply Finset.sum_congr rfl
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_Icc] at hk
    rw [T_eq_card hk.1.1, Finset.filter_filter]
    congr 1
    apply Finset.filter_congr
    intro p _
    constructor
    · intro h
      exact ⟨h ▸ hk.2, h⟩
    · rintro ⟨-, h⟩
      exact h
  · rintro ⟨s, j⟩ hp
    simp only [Finset.mem_coe, Finset.mem_filter] at hp
    obtain ⟨hp, hP⟩ := hp
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨(mem_reps.mp hp).2.1, rep_le hp⟩, hP⟩

/-- Conjecture 1: the alternating row sum counts the middle divisors. -/
theorem alt_sum {n : ℕ} (hn : 1 ≤ n) :
    (∑ k ∈ Finset.Icc 1 (A003056 n), (-1 : ℤ) ^ (k - 1) * (T n k : ℤ)) = (A067742 n : ℤ) := by
  obtain ⟨e, m, hm, hnem⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : n ≠ 0)
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 (A003056 n)) Odd]
  have h1 : ∑ k ∈ (Finset.Icc 1 (A003056 n)).filter Odd, (-1 : ℤ) ^ (k - 1) * (T n k : ℤ) =
      ((∑ k ∈ (Finset.Icc 1 (A003056 n)).filter Odd, T n k : ℕ) : ℤ) := by
    rw [Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_Icc] at hk
    obtain ⟨⟨hk1, -⟩, hodd⟩ := hk
    have hev : Even (k - 1) := by
      obtain ⟨r, hr⟩ := hodd
      exact ⟨r, by omega⟩
    rw [hev.neg_one_pow, one_mul]
  have hfe : (Finset.Icc 1 (A003056 n)).filter (fun k => ¬ Odd k) =
      (Finset.Icc 1 (A003056 n)).filter Even :=
    Finset.filter_congr (fun k _ => Nat.not_odd_iff_even)
  have h2 : ∑ k ∈ (Finset.Icc 1 (A003056 n)).filter (fun k => ¬ Odd k),
      (-1 : ℤ) ^ (k - 1) * (T n k : ℤ) =
      -((∑ k ∈ (Finset.Icc 1 (A003056 n)).filter Even, T n k : ℕ) : ℤ) := by
    rw [hfe, Nat.cast_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_Icc] at hk
    obtain ⟨⟨hk1, -⟩, hev⟩ := hk
    have hodd : Odd (k - 1) := by
      obtain ⟨r, hr⟩ := hev
      exact ⟨r - 1, by omega⟩
    rw [hodd.neg_one_pow]
    ring
  rw [h1, h2, sum_T_filter, sum_T_filter, ← A082647_odd, card_div hm hnem]
  have he : ((reps n).filter (fun p => Even p.2)).card = (Sgt n m).card := card_even hm hnem
  rw [he]
  have hmid := card_middle hm hnem
  omega


end OMA.P237048

namespace OMA.S_oeis_a249351

open Finset

lemma tri_mono (k : ℕ) : k * (k + 1) / 2 ≤ (k + 1) * (k + 1 + 1) / 2 :=
  Nat.div_le_div_right (by nlinarith)

lemma gt_c {n k : ℕ} (hk : A003056 n < k) : n < k * (k + 1) / 2 := by
  by_cases hkn : k ≤ n
  · exact not_le.mp
      (Nat.findGreatest_is_greatest (P := fun k => k * (k + 1) / 2 ≤ n) (n := n) (k := k) hk hkn)
  · have : k ≤ k * (k + 1) / 2 := by
      rw [Nat.le_div_iff_mul_le (by norm_num)]
      nlinarith [Nat.le_mul_self k]
    omega

lemma c_le (n : ℕ) : A003056 n ≤ n := Nat.findGreatest_le n

lemma S_zero_of_gt {n k : ℕ} (hk : A003056 n < k) : S n k = 0 := by
  unfold S
  rw [if_neg (not_le.mpr (gt_c hk))]

lemma S_one {n : ℕ} (hn : 1 ≤ n) : S n 1 = n := by
  have h : 1 * (1 + 1) / 2 = 1 := by norm_num
  unfold S
  rw [h, if_pos hn, Nat.div_one]
  omega

lemma S_anti (n : ℕ) {k : ℕ} (hk : 1 ≤ k) : S n (k + 1) ≤ S n k := by
  unfold S
  have ht := tri_mono k
  split_ifs with h1 h2 h2
  · have : (n - (k + 1) * (k + 1 + 1) / 2) / (k + 1) ≤ (n - k * (k + 1) / 2) / k :=
      Nat.div_le_div (by omega) (by omega) (by omega)
    omega
  · exact absurd (le_trans ht h1) h2
  · exact Nat.zero_le _
  · exact le_rfl

lemma leg_cast (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    (leg n k : ℤ) = (S n k : ℤ) - (S n (k + 1) : ℤ) := by
  unfold leg
  rw [Nat.cast_sub (S_anti n hk)]

lemma sum_leg (n m : ℕ) :
    (∑ j ∈ range m, (leg n (j + 1) : ℤ)) = (S n 1 : ℤ) - (S n (m + 1) : ℤ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih, leg_cast n (by omega)]
    ring

lemma flat_len (f : ℕ → ℕ) (m : ℕ) :
    ((List.range m).flatMap fun j => List.replicate (f j) (j % 2 == 0)).length
      = ∑ j ∈ range m, f j := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih, sum_range_succ]
    simp

lemma flat_count (f : ℕ → ℕ) (m : ℕ) :
    ((List.range m).flatMap fun j => List.replicate (f j) (j % 2 == 0)).count true
      = ∑ j ∈ range m, if j % 2 = 0 then f j else 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.flatMap_append, List.count_append, ih, sum_range_succ]
    congr 1
    by_cases h : m % 2 = 0 <;> simp [h, List.count_replicate]

lemma flatMap_range_congr (g h : ℕ → List Bool) (m : ℕ) (H : ∀ j < m, g j = h j) :
    (List.range m).flatMap g = (List.range m).flatMap h := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_append,
      ih (fun j hj => H j (by omega))]
    simp [H m (by omega)]

lemma len_first {n : ℕ} (hn : 1 ≤ n) : ∑ j ∈ range (A003056 n), leg n (j + 1) = n := by
  have h := sum_leg n (A003056 n)
  rw [S_one hn, S_zero_of_gt (Nat.lt_succ_self _)] at h
  have h' : ((∑ j ∈ range (A003056 n), leg n (j + 1) : ℕ) : ℤ) = (n : ℤ) := by
    push_cast
    rw [h]
    simp
  exact_mod_cast h'

lemma steps_take (n : ℕ) :
    (steps n).take n
      = (List.range (A003056 n)).flatMap fun j => List.replicate (leg n (j + 1)) (j % 2 == 0) := by
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · subst h0
    simp [A003056]
  · have hsplit : steps n
        = ((List.range (A003056 n)).flatMap fun j => List.replicate (leg n (j + 1)) (j % 2 == 0))
          ++ ((List.range (A003056 n)).map (A003056 n + ·)).flatMap fun j =>
              List.replicate (if j < A003056 n then leg n (j + 1) else leg n (2 * A003056 n - j))
                (j % 2 == 0) := by
      have h2 : steps n = (List.range (A003056 n + A003056 n)).flatMap fun j =>
          List.replicate (if j < A003056 n then leg n (j + 1) else leg n (2 * A003056 n - j))
            (j % 2 == 0) := by
        unfold steps
        rw [two_mul]
      rw [h2, List.range_add, List.flatMap_append]
      congr 1
      apply flatMap_range_congr
      intro j hj
      rw [if_pos hj]
    rw [hsplit]
    apply List.take_left'
    rw [flat_len, len_first hn]

/-- Number of steps to the right among the first `n` steps of the n-th path. -/
def R (n : ℕ) : ℕ := ∑ j ∈ range (A003056 n), if j % 2 = 0 then leg n (j + 1) else 0

lemma pt_diag (n : ℕ) : pt n n = ((R n : ℤ), (R n : ℤ)) := by
  have ht := steps_take n
  have hlen : ((steps n).take n).length = n := by
    rcases Nat.eq_zero_or_pos n with h0 | hn
    · subst h0; simp
    · rw [ht, flat_len, len_first hn]
  have hc : ((steps n).take n).count true = R n := by
    rw [ht, flat_count]
    rfl
  have hcf := List.count_true_add_count_false (l := (steps n).take n)
  rw [hc, hlen] at hcf
  unfold pt
  rw [hc]
  congr 1
  omega

lemma T_diag (n : ℕ) : T n n = (R n : ℤ) - (R (n - 1) : ℤ) := by
  unfold T
  rw [pt_diag n, pt_diag (n - 1)]
  simp

lemma alt (s : ℕ → ℤ) (m : ℕ) :
    (∑ j ∈ range (2 * m), if j % 2 = 0 then s (j + 1) - s (j + 1 + 1) else 0)
      = ∑ j ∈ range (2 * m), (-1 : ℤ) ^ j * s (j + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : (2 * m) % 2 = 0 := by omega
    have h2 : ¬ (2 * m + 1) % 2 = 0 := by omega
    have e1 : (-1 : ℤ) ^ (2 * m) = 1 := by rw [pow_mul]; simp
    have e2 : (-1 : ℤ) ^ (2 * m + 1) = -1 := by rw [pow_succ, e1]; simp
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, sum_range_succ, sum_range_succ,
      sum_range_succ, sum_range_succ, ih, if_pos h1, if_neg h2, e1, e2]
    ring

lemma R_ext (n M : ℕ) (hM : A003056 n ≤ M) :
    (R n : ℤ) = ∑ j ∈ range M,
      if j % 2 = 0 then ((S n (j + 1) : ℤ) - (S n (j + 1 + 1) : ℤ)) else 0 := by
  have h1 : (R n : ℤ) = ∑ j ∈ range (A003056 n),
      if j % 2 = 0 then ((S n (j + 1) : ℤ) - (S n (j + 1 + 1) : ℤ)) else 0 := by
    unfold R
    push_cast
    apply sum_congr rfl
    intro j _
    split_ifs
    · exact leg_cast n (by omega)
    · rfl
  rw [h1]
  apply sum_subset (range_mono hM)
  intro j _ hj
  have hj' : A003056 n ≤ j := by simpa using hj
  rw [S_zero_of_gt (by omega : A003056 n < j + 1), S_zero_of_gt (by omega : A003056 n < j + 1 + 1)]
  simp

lemma R_alt (n m : ℕ) (hM : A003056 n ≤ 2 * m) :
    (R n : ℤ) = ∑ j ∈ range (2 * m), (-1 : ℤ) ^ j * (S n (j + 1) : ℤ) :=
  (R_ext n (2 * m) hM).trans (alt (fun k => (S n k : ℤ)) m)

lemma S_diff {n k : ℕ} (hn : 1 ≤ n) (_hk : 1 ≤ k) :
    (S n k : ℤ) - (S (n - 1) k : ℤ) = (OMA.Sib.T n k : ℤ) := by
  unfold S OMA.Sib.T
  by_cases h1 : k * (k + 1) / 2 ≤ n - 1
  · have h2 : k * (k + 1) / 2 ≤ n := by omega
    obtain ⟨q, hq⟩ : ∃ q, n - 1 - k * (k + 1) / 2 = q := ⟨_, rfl⟩
    have hq' : n - k * (k + 1) / 2 = q + 1 := by omega
    rw [if_pos h1, if_pos h2, hq, hq', Nat.succ_div]
    by_cases hd : k ∣ q + 1
    · simp [hd, h2]
    · simp [hd, h2]
  · by_cases h2 : k * (k + 1) / 2 ≤ n
    · have h0 : n - k * (k + 1) / 2 = 0 := by omega
      rw [if_neg h1, if_pos h2, h0]
      simp [h2]
    · rw [if_neg h1, if_neg h2]
      simp [h2]

lemma icc_shift (F : ℕ → ℤ) (m : ℕ) :
    ∑ k ∈ Icc 1 m, F k = ∑ j ∈ range m, F (j + 1) := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_Icc_succ_top (by omega), ih, sum_range_succ]

theorem main_proof (n : ℕ) (hn : 1 ≤ n) : T n n = (A067742 n : ℤ) := by
  have hc := c_le n
  have hc' := c_le (n - 1)
  rw [T_diag, R_alt n n (by omega), R_alt (n - 1) n (by omega), ← sum_sub_distrib]
  have key : ∀ j ∈ range (2 * n),
      (-1 : ℤ) ^ j * (S n (j + 1) : ℤ) - (-1 : ℤ) ^ j * (S (n - 1) (j + 1) : ℤ)
        = (-1 : ℤ) ^ j * (OMA.Sib.T n (j + 1) : ℤ) := by
    intro j _
    rw [← mul_sub, S_diff hn (by omega)]
  rw [sum_congr rfl key]
  have hs : (A067742 n : ℤ) = (OMA.Sib.A067742 n : ℤ) := rfl
  have hA : OMA.Sib.A003056 n = A003056 n := rfl
  rw [hs, ← OMA.P237048.alt_sum hn, hA,
    icc_shift (fun k => (-1 : ℤ) ^ (k - 1) * (OMA.Sib.T n k : ℤ)) (A003056 n)]
  symm
  apply sum_subset (range_mono (by omega))
  intro j _ hj
  have hj' : A003056 n ≤ j := by simpa using hj
  have hgt := gt_c (show A003056 n < j + 1 by omega)
  simp only [OMA.Sib.T]
  rw [if_neg (by omega)]
  simp

end OMA.S_oeis_a249351

theorem OMA.solution : type_of% @OMA.S_oeis_a249351.main := OMA.S_oeis_a249351.main_proof
