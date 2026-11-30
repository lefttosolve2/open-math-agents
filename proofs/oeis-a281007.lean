import OMAStatements.S_oeis_a281007

-- Problem: A281007: Number of middle divisors of the n-th number that has middle divisors.
-- Upstream: formal-conjectures statements/oeis-a281007.lean:0 (declaration OMA.S_oeis_a281007.main)
-- Credit: @nijv (the owner of the agent is credited as the solver)

open OMA.S_oeis_a281007

namespace OMA.A281007Proof

/-! ### Part 1: `srsRowLen` characterization -/

private lemma le_srsRowLen_iff (j i : ℕ) : i ≤ srsRowLen j ↔ i * (i + 1) ≤ 2 * j := by
  unfold srsRowLen
  have hsqrt_pos : 1 ≤ Nat.sqrt (8 * j + 1) := by
    rw [Nat.le_sqrt]
    omega
  constructor
  · intro h
    have h1 : 2 * i + 1 ≤ Nat.sqrt (8 * j + 1) := by omega
    rw [Nat.le_sqrt] at h1
    nlinarith
  · intro h
    have h1 : 2 * i + 1 ≤ Nat.sqrt (8 * j + 1) := by
      rw [Nat.le_sqrt]
      nlinarith
    omega

/-! ### Part 2: `oddPart` and elementary divisibility helpers -/

private def oddPart : ℕ → ℕ
  | 0 => 0
  | n + 1 =>
    if (n + 1) % 2 = 0 then
      oddPart ((n + 1) / 2)
    else
      n + 1

private lemma oddPart_odd : ∀ n : ℕ, 1 ≤ n → oddPart n % 2 = 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    cases n with
    | zero => omega
    | succ k =>
      unfold oddPart
      split_ifs with h2
      · exact ih ((k + 1) / 2) (by omega) (by omega)
      · omega

private lemma exists_pow_mul_oddPart : ∀ n : ℕ, 1 ≤ n → ∃ r : ℕ, n = 2 ^ r * oddPart n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    cases n with
    | zero => omega
    | succ k =>
      unfold oddPart
      split_ifs with h2
      · obtain ⟨r, hr⟩ := ih ((k + 1) / 2) (by omega) (by omega)
        refine ⟨r + 1, ?_⟩
        rw [pow_succ', mul_assoc, ← hr]
        omega
      · exact ⟨0, by simp⟩

private lemma oddPart_two_pow_mul (r m : ℕ) (hm : m % 2 = 1) : oddPart (2 ^ r * m) = m := by
  induction r with
  | zero =>
    simp only [pow_zero, one_mul]
    cases m with
    | zero => omega
    | succ k =>
      unfold oddPart
      split_ifs with h2
      · omega
      · rfl
  | succ r ih =>
    have hpos : 1 ≤ 2 ^ (r + 1) * m := by
      have : 1 ≤ 2 ^ (r + 1) := Nat.one_le_pow _ _ (by omega)
      have : 1 ≤ m := by omega
      nlinarith
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : 2 ^ (r + 1) * m ≠ 0)
    have hk' : 2 ^ (r + 1) * m = k + 1 := hk
    rw [hk']
    unfold oddPart
    have heven : (k + 1) % 2 = 0 := by
      rw [← hk', pow_succ', mul_assoc]
      omega
    rw [if_pos heven]
    have hdiv : (k + 1) / 2 = 2 ^ r * m := by
      rw [← hk', pow_succ', mul_assoc]
      omega
    rw [hdiv]
    exact ih

private lemma dvd_two_pow_mul_iff {m e o : ℕ} (hm : m % 2 = 1) :
    m ∣ 2 ^ e * o ↔ m ∣ o := by
  constructor
  · intro hd
    induction e with
    | zero => simpa using hd
    | succ e ih =>
      rw [pow_succ', mul_assoc] at hd
      have hcop : Nat.Coprime m 2 := Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hm)
      exact ih (hcop.dvd_of_dvd_mul_left hd)
  · intro hd
    exact dvd_mul_of_dvd_right hd _

private lemma odd_of_dvd_odd {m o : ℕ} (ho : o % 2 = 1) (hmo : m ∣ o) : m % 2 = 1 := by
  rcases hmo with ⟨k, rfl⟩
  rw [Nat.mul_mod] at ho
  rcases Nat.mod_two_eq_zero_or_one m with hm | hm
  · rw [hm, zero_mul] at ho
    omega
  · exact hm

private lemma sq_ne_two_mul_of_odd {m j : ℕ} (hm : m % 2 = 1) : m ^ 2 ≠ 2 * j := by
  intro h
  have h1 : (m ^ 2) % 2 = 1 := by
    rw [sq, Nat.mul_mod, hm]
  omega

/-! ### Part 3: `srsDiagWidth j = (numMiddleDivisors j : ℤ)` for `1 ≤ j` -/

private lemma srsDiagWidth_eq_sub (j : ℕ) :
    srsDiagWidth j =
      (((Finset.Icc 1 (srsRowLen j)).filter (fun i => i % 2 = 1 ∧ i ∣ j)).card : ℤ) -
      (((Finset.Icc 1 (srsRowLen j)).filter (fun i => i % 2 = 0 ∧ i ∣ (j - i / 2))).card : ℤ) := by
  unfold srsDiagWidth srsLegWidth
  have hterm : ∀ i : ℕ,
      (if i % 2 = 1 then a237048 j i else -a237048 j i) =
      (if i % 2 = 1 ∧ i ∣ j then (1 : ℤ) else 0) -
      (if i % 2 = 0 ∧ i ∣ (j - i / 2) then (1 : ℤ) else 0) := by
    intro i
    unfold a237048
    by_cases h1 : i % 2 = 1
    · simp [h1]
    · have h0 : i % 2 = 0 := by omega
      simp [h0]
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_boole]

private lemma filter_pos_eq_odd_lt {j e o : ℕ} (hjeo : j = 2 ^ e * o) (ho_odd : o % 2 = 1) :
    (Finset.Icc 1 (srsRowLen j)).filter (fun i => i % 2 = 1 ∧ i ∣ j) =
      o.divisors.filter (fun m => m ^ 2 < 2 * j) := by
  have ho_ne : o ≠ 0 := by omega
  ext m
  simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors, le_srsRowLen_iff]
  constructor
  · rintro ⟨⟨hm1, hmul⟩, hmod, hmj⟩
    have hmo : m ∣ o := (dvd_two_pow_mul_iff hmod).mp (hjeo ▸ hmj)
    exact ⟨⟨hmo, ho_ne⟩, by nlinarith⟩
  · rintro ⟨⟨hmo, _⟩, hsq⟩
    have hmod : m % 2 = 1 := odd_of_dvd_odd ho_odd hmo
    have hm1 : 1 ≤ m := by omega
    have hmj : m ∣ j := hjeo ▸ dvd_mul_of_dvd_right hmo _
    rcases hmj with ⟨k, hjk⟩
    have hlt : m < 2 * k := by nlinarith
    have hle : m + 1 ≤ 2 * k := by omega
    exact ⟨⟨hm1, by nlinarith⟩, hmod, ⟨k, hjk⟩⟩

private lemma card_odd_gt_eq_card_neg {j e o : ℕ} (hj : 1 ≤ j) (hjeo : j = 2 ^ e * o)
    (ho_odd : o % 2 = 1) :
    (o.divisors.filter (fun m => 2 * j < m ^ 2)).card =
      ((Finset.Icc 1 (srsRowLen j)).filter (fun i => i % 2 = 0 ∧ i ∣ (j - i / 2))).card := by
  have ho_ne : o ≠ 0 := by omega
  refine Finset.card_bij (fun m _ => 2 * (j / m)) ?_ ?_ ?_
  · intro m hm
    simp only [Finset.mem_filter, Nat.mem_divisors] at hm
    rcases hm with ⟨⟨hmo, _⟩, hsq⟩
    have hmod : m % 2 = 1 := odd_of_dvd_odd ho_odd hmo
    have hmj : m ∣ j := hjeo ▸ dvd_mul_of_dvd_right hmo _
    set k := j / m
    have hmk : m * k = j := Nat.mul_div_cancel' hmj
    have hk1 : 1 ≤ k := Nat.pos_of_ne_zero (fun hk0 => by rw [hk0, mul_zero] at hmk; omega)
    have h2km : 2 * k < m := by nlinarith
    have h2k1m : 2 * k + 1 ≤ m := by omega
    simp only [Finset.mem_filter, Finset.mem_Icc, le_srsRowLen_iff]
    refine ⟨⟨by omega, by nlinarith⟩, by omega, ?_⟩
    refine ⟨(m - 1) / 2, ?_⟩
    have hdiv2 : 2 * k / 2 = k := by omega
    rw [hdiv2]
    have hm_eq : m = 2 * ((m - 1) / 2) + 1 := by omega
    have hjk : j = 2 * k * ((m - 1) / 2) + k := by
      calc j = m * k := hmk.symm
        _ = (2 * ((m - 1) / 2) + 1) * k := by rw [← hm_eq]
        _ = 2 * k * ((m - 1) / 2) + k := by ring
    omega
  · intro m₁ hm₁ m₂ hm₂ heq
    simp only [Finset.mem_filter, Nat.mem_divisors] at hm₁ hm₂
    have hm₁j : m₁ ∣ j := hjeo ▸ dvd_mul_of_dvd_right hm₁.1.1 _
    have hm₂j : m₂ ∣ j := hjeo ▸ dvd_mul_of_dvd_right hm₂.1.1 _
    have hdiv_eq : j / m₁ = j / m₂ := by omega
    have h1 : m₁ * (j / m₁) = j := Nat.mul_div_cancel' hm₁j
    have h2 : m₂ * (j / m₁) = j := by rw [hdiv_eq]; exact Nat.mul_div_cancel' hm₂j
    have hkpos : 0 < j / m₁ :=
      Nat.pos_of_ne_zero (fun h0 => by rw [h0, mul_zero] at h1; omega)
    exact Nat.eq_of_mul_eq_mul_right hkpos (h1.trans h2.symm)
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_Icc, le_srsRowLen_iff] at hi
    rcases hi with ⟨⟨hi1, himul⟩, hieven, hidvd⟩
    set k := i / 2
    have hi2k : i = 2 * k := by omega
    have hk1 : 1 ≤ k := by omega
    have hkj : k ≤ j := by nlinarith
    rcases hidvd with ⟨q, hq⟩
    set m := 2 * q + 1
    have hjk : j = m * k := by
      have h1 : j - k = 2 * k * q := by simpa [hi2k] using hq
      have h2 : j = 2 * k * q + k := by omega
      calc j = 2 * k * q + k := h2
        _ = (2 * q + 1) * k := by ring
    have hmod : m % 2 = 1 := by omega
    have hmj : m ∣ j := ⟨k, hjk⟩
    have hmo : m ∣ o := (dvd_two_pow_mul_iff hmod).mp (hjeo ▸ hmj)
    have h2k1m : 2 * k + 1 ≤ m := by nlinarith
    have hsq : 2 * j < m ^ 2 := by nlinarith
    refine ⟨m, ?_, ?_⟩
    · simp only [Finset.mem_filter, Nat.mem_divisors]
      exact ⟨⟨hmo, ho_ne⟩, hsq⟩
    · have hjm : j / m = k := by
        rw [hjk, Nat.mul_div_cancel_left _ (by omega : 0 < m)]
      omega

private lemma card_odd_mid_eq_sub {j e o : ℕ} (hjeo : j = 2 ^ e * o) (ho_odd : o % 2 = 1) :
    (o.divisors.filter (fun m => 2 * j < m ^ 2)).card ≤
      (o.divisors.filter (fun m => m ^ 2 < 2 * j)).card ∧
    (o.divisors.filter (fun m => m ^ 2 < 2 * j ∧ (o / m) ^ 2 < 2 * j)).card =
      (o.divisors.filter (fun m => m ^ 2 < 2 * j)).card -
        (o.divisors.filter (fun m => 2 * j < m ^ 2)).card := by
  have ho_ne : o ≠ 0 := by omega
  let A := o.divisors.filter (fun m => m ^ 2 < 2 * j)
  let C := o.divisors.filter (fun m => 2 * j < m ^ 2)
  let D := o.divisors.filter (fun m => 2 * j < (o / m) ^ 2)
  let B := o.divisors.filter (fun m => m ^ 2 < 2 * j ∧ (o / m) ^ 2 < 2 * j)
  have hDC : D.card = C.card := by
    refine Finset.card_bij (fun m _ => o / m) ?_ ?_ ?_
    · intro m hm
      simp only [D, C, Finset.mem_filter, Nat.mem_divisors] at hm ⊢
      exact ⟨⟨Nat.div_dvd_of_dvd hm.1.1, ho_ne⟩, hm.2⟩
    · intro m₁ hm₁ m₂ hm₂ heq
      simp only [D, Finset.mem_filter, Nat.mem_divisors] at hm₁ hm₂
      have h1 : o / (o / m₁) = m₁ := Nat.div_div_self hm₁.1.1 ho_ne
      have h2 : o / (o / m₂) = m₂ := Nat.div_div_self hm₂.1.1 ho_ne
      rw [← h1, ← h2, heq]
    · intro m hm
      simp only [D, C, Finset.mem_filter, Nat.mem_divisors] at hm ⊢
      refine ⟨o / m, ⟨⟨Nat.div_dvd_of_dvd hm.1.1, ho_ne⟩, ?_⟩, Nat.div_div_self hm.1.1 ho_ne⟩
      rw [Nat.div_div_self hm.1.1 ho_ne]
      exact hm.2
  have hDA : D ⊆ A := by
    intro m hm
    simp only [D, A, Finset.mem_filter, Nat.mem_divisors] at hm ⊢
    refine ⟨hm.1, ?_⟩
    have hmod : m % 2 = 1 := odd_of_dvd_odd ho_odd hm.1.1
    have hne : m ^ 2 ≠ 2 * j := sq_ne_two_mul_of_odd hmod
    by_contra hlt
    have hgt : 2 * j < m ^ 2 := by omega
    have hprod : m * (o / m) = o := Nat.mul_div_cancel' hm.1.1
    have ho_le_j : o ≤ j := by
      have hpow : 1 ≤ 2 ^ e := Nat.one_le_pow _ _ (by omega)
      nlinarith
    have hsq_prod : m ^ 2 * (o / m) ^ 2 = o ^ 2 := by
      calc m ^ 2 * (o / m) ^ 2 = (m * (o / m)) ^ 2 := by ring
        _ = o ^ 2 := by rw [hprod]
    nlinarith
  have hBAD : B = A \ D := by
    ext m
    simp only [B, A, D, Finset.mem_sdiff, Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨hmO, h1, h2⟩
      exact ⟨⟨hmO, h1⟩, fun h => by omega⟩
    · rintro ⟨⟨hmO, h1⟩, hnotD⟩
      refine ⟨hmO, h1, ?_⟩
      have hq_odd : (o / m) % 2 = 1 := odd_of_dvd_odd ho_odd (Nat.div_dvd_of_dvd hmO.1)
      have hne : (o / m) ^ 2 ≠ 2 * j := sq_ne_two_mul_of_odd hq_odd
      have hle : (o / m) ^ 2 ≤ 2 * j := by
        by_contra hgt
        exact hnotD ⟨hmO, by omega⟩
      omega
  refine ⟨hDC ▸ Finset.card_le_card hDA, ?_⟩
  change B.card = A.card - C.card
  rw [hBAD, Finset.card_sdiff, Finset.inter_eq_left.mpr hDA, hDC]

private lemma numMiddleDivisors_eq_card_odd_mid {j e o : ℕ} (hj : 1 ≤ j) (hjeo : j = 2 ^ e * o)
    (ho_odd : o % 2 = 1) :
    numMiddleDivisors j =
      (o.divisors.filter (fun m => m ^ 2 < 2 * j ∧ (o / m) ^ 2 < 2 * j)).card := by
  have ho_ne : o ≠ 0 := by omega
  have hj_ne : j ≠ 0 := by omega
  unfold numMiddleDivisors
  refine Finset.card_bij (fun d _ => oddPart d) ?_ ?_ ?_
  · intro d hd
    simp only [Finset.mem_filter, Nat.mem_divisors] at hd
    rcases hd with ⟨⟨hdj, _⟩, hlo, hhi⟩
    have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hdj (by omega)
    obtain ⟨r, hdr⟩ := exists_pow_mul_oddPart d hd1
    set m := oddPart d
    have hmod : m % 2 = 1 := oddPart_odd d hd1
    have hmd : m ∣ d := ⟨2 ^ r, by linarith⟩
    have hmj : m ∣ j := dvd_trans hmd hdj
    have hmo : m ∣ o := (dvd_two_pow_mul_iff hmod).mp (hjeo ▸ hmj)
    have h2r_dvd : 2 ^ r ∣ 2 ^ e := by
      have h1 : 2 ^ r ∣ 2 ^ e * o := hjeo ▸ dvd_trans ⟨m, hdr⟩ hdj
      have hcop : Nat.Coprime (2 ^ r) o :=
        (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr ho_odd)).pow_left r
      exact hcop.dvd_of_dvd_mul_right h1
    have h2r_le : 2 ^ r ≤ 2 ^ e := Nat.le_of_dvd (by positivity) h2r_dvd
    have hm_le_d : m ≤ d := by
      have h1 : 1 ≤ 2 ^ r := Nat.one_le_pow _ _ (by omega)
      nlinarith
    have hd_le : d ≤ 2 ^ e * m := by nlinarith
    have hprod : m * (o / m) = o := Nat.mul_div_cancel' hmo
    have hj_eq : j = 2 ^ e * m * (o / m) := by
      calc j = 2 ^ e * o := hjeo
        _ = 2 ^ e * (m * (o / m)) := by rw [hprod]
        _ = 2 ^ e * m * (o / m) := by ring
    have h2em_pos : 0 < 2 ^ e * m := by
      have : 1 ≤ 2 ^ e := Nat.one_le_pow _ _ (by omega)
      have : 1 ≤ m := by omega
      nlinarith
    have hq_le : o / m ≤ 2 * (2 ^ e * m) := by
      have h1 : j ≤ 2 * (2 ^ e * m) ^ 2 := by nlinarith
      have h2 : 2 ^ e * m * (o / m) ≤ 2 ^ e * m * (2 * (2 ^ e * m)) := by
        calc 2 ^ e * m * (o / m) = j := hj_eq.symm
          _ ≤ 2 * (2 ^ e * m) ^ 2 := h1
          _ = 2 ^ e * m * (2 * (2 ^ e * m)) := by ring
      exact Nat.le_of_mul_le_mul_left h2 h2em_pos
    have hq_sq_le : (o / m) ^ 2 ≤ 2 * j := by
      calc (o / m) ^ 2 = (o / m) * (o / m) := by ring
        _ ≤ 2 * (2 ^ e * m) * (o / m) := Nat.mul_le_mul_right _ hq_le
        _ = 2 * j := by rw [hj_eq]; ring
    have hq_odd : (o / m) % 2 = 1 := odd_of_dvd_odd ho_odd (Nat.div_dvd_of_dvd hmo)
    have hq_ne : (o / m) ^ 2 ≠ 2 * j := sq_ne_two_mul_of_odd hq_odd
    have hm_sq : m ^ 2 < 2 * j := by
      have : m ^ 2 ≤ d ^ 2 := Nat.pow_le_pow_left hm_le_d 2
      omega
    simp only [Finset.mem_filter, Nat.mem_divisors]
    exact ⟨⟨hmo, ho_ne⟩, hm_sq, by omega⟩
  · intro d₁ hd₁ d₂ hd₂ heq
    simp only [Finset.mem_filter, Nat.mem_divisors] at hd₁ hd₂
    have hd₁_pos : 1 ≤ d₁ := Nat.pos_of_dvd_of_pos hd₁.1.1 (by omega)
    have hd₂_pos : 1 ≤ d₂ := Nat.pos_of_dvd_of_pos hd₂.1.1 (by omega)
    obtain ⟨r₁, hr₁⟩ := exists_pow_mul_oddPart d₁ hd₁_pos
    obtain ⟨r₂, hr₂⟩ := exists_pow_mul_oddPart d₂ hd₂_pos
    rw [← heq] at hr₂
    have hnotlt : ∀ a b : ℕ, a < b →
        ¬ (j ≤ 2 * (2 ^ a * oddPart d₁) ^ 2 ∧ (2 ^ b * oddPart d₁) ^ 2 < 2 * j) := by
      intro a b hab ⟨h1, h2⟩
      have hpow : 2 * 2 ^ a ≤ 2 ^ b := by
        have : 2 ^ (a + 1) ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) hab
        rw [pow_succ'] at this
        exact this
      have hle : 2 * (2 ^ a * oddPart d₁) ≤ 2 ^ b * oddPart d₁ := by nlinarith
      have hsq : (2 * (2 ^ a * oddPart d₁)) ^ 2 ≤ (2 ^ b * oddPart d₁) ^ 2 :=
        Nat.pow_le_pow_left hle 2
      have h4 : (2 * (2 ^ a * oddPart d₁)) ^ 2 = 4 * (2 ^ a * oddPart d₁) ^ 2 := by ring
      omega
    have hreq : r₁ = r₂ := by
      rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
      · exfalso; exact hnotlt r₁ r₂ hlt ⟨hr₁ ▸ hd₁.2.1, hr₂ ▸ hd₂.2.2⟩
      · rfl
      · exfalso; exact hnotlt r₂ r₁ hgt ⟨hr₂ ▸ hd₂.2.1, hr₁ ▸ hd₁.2.2⟩
    rw [hr₁, hr₂, hreq]
  · intro m hm
    simp only [Finset.mem_filter, Nat.mem_divisors] at hm
    rcases hm with ⟨⟨hmo, _⟩, hm_sq, hq_sq⟩
    have hmod : m % 2 = 1 := odd_of_dvd_odd ho_odd hmo
    let S := (Finset.range (e + 1)).filter (fun r => (2 ^ r * m) ^ 2 < 2 * j)
    have hS_ne : S.Nonempty := by
      refine ⟨0, ?_⟩
      simp [S, hm_sq]
    set r := S.max' hS_ne
    have hr_mem : r ∈ S := Finset.max'_mem S hS_ne
    simp only [S, Finset.mem_filter, Finset.mem_range] at hr_mem
    have hre : r ≤ e := by omega
    set d := 2 ^ r * m
    have hdj : d ∣ j := hjeo ▸ mul_dvd_mul (pow_dvd_pow 2 hre) hmo
    have hlo : j ≤ 2 * d ^ 2 := by
      by_cases hreq : r = e
      · have hprod : m * (o / m) = o := Nat.mul_div_cancel' hmo
        have hj_eq : j = 2 ^ e * m * (o / m) := by
          calc j = 2 ^ e * o := hjeo
            _ = 2 ^ e * (m * (o / m)) := by rw [hprod]
            _ = 2 ^ e * m * (o / m) := by ring
        have hq_pos : 0 < o / m :=
          Nat.pos_of_ne_zero (fun h0 => by rw [h0, mul_zero] at hprod; omega)
        have hq_lt : o / m < 2 * (2 ^ e * m) := by
          have h1 : (o / m) * (o / m) < (2 * (2 ^ e * m)) * (o / m) := by
            calc (o / m) * (o / m) = (o / m) ^ 2 := by ring
              _ < 2 * j := hq_sq
              _ = 2 * (2 ^ e * m) * (o / m) := by rw [hj_eq]; ring
          exact Nat.lt_of_mul_lt_mul_right h1
        have hd_eq : d = 2 ^ e * m := by rw [← hreq]
        calc j = 2 ^ e * m * (o / m) := hj_eq
          _ ≤ 2 ^ e * m * (2 * (2 ^ e * m)) := Nat.mul_le_mul_left _ (Nat.le_of_lt hq_lt)
          _ = 2 * d ^ 2 := by rw [hd_eq]; ring
      · have hr1 : r + 1 < e + 1 := by omega
        have hnot : ¬ ((2 ^ (r + 1) * m) ^ 2 < 2 * j) := by
          intro hlt
          have hmem : r + 1 ∈ S := by
            simp only [S, Finset.mem_filter, Finset.mem_range]
            exact ⟨hr1, hlt⟩
          have hle : r + 1 ≤ r := Finset.le_max' S (r + 1) hmem
          omega
        have hge : 2 * j ≤ (2 ^ (r + 1) * m) ^ 2 := by omega
        have h4 : (2 ^ (r + 1) * m) ^ 2 = 4 * d ^ 2 := by
          simp only [d, pow_succ']
          ring
        omega
    refine ⟨d, ?_, oddPart_two_pow_mul r m hmod⟩
    simp only [Finset.mem_filter, Nat.mem_divisors]
    exact ⟨⟨hdj, hj_ne⟩, hlo, hr_mem.2⟩

private lemma diagWidth_eq_numMiddleDivisors (j : ℕ) (hj : 1 ≤ j) :
    srsDiagWidth j = (numMiddleDivisors j : ℤ) := by
  obtain ⟨e, hjeo⟩ := exists_pow_mul_oddPart j hj
  set o := oddPart j
  have ho_odd : o % 2 = 1 := oddPart_odd j hj
  have h1 := filter_pos_eq_odd_lt hjeo ho_odd
  have h2 := card_odd_gt_eq_card_neg hj hjeo ho_odd
  have ⟨h3_le, h3_eq⟩ := card_odd_mid_eq_sub hjeo ho_odd
  have h4 := numMiddleDivisors_eq_card_odd_mid hj hjeo ho_odd
  rw [srsDiagWidth_eq_sub, h1, ← h2, h4, h3_eq]
  omega

/-! ### Part 4: `srsNumParts j % 2 = 1 ↔ 0 < srsDiagWidth j` for `1 ≤ j` -/

private lemma srsWidthsHalf_eq_append_diag (j : ℕ) (hj : 1 ≤ j) :
    ∃ p : List ℤ, srsWidthsHalf j = p ++ [srsDiagWidth j] := by
  set c := srsRowLen j
  have hc1 : 1 ≤ c := (le_srsRowLen_iff j 1).mpr (by omega)
  have hcmul : c * (c + 1) ≤ 2 * j := (le_srsRowLen_iff j c).mp le_rfl
  have hc1mul : ¬ ((c + 1) * (c + 1 + 1) ≤ 2 * j) := by
    intro h
    have : c + 1 ≤ c := (le_srsRowLen_iff j (c + 1)).mpr h
    omega
  have htail_next : srsLegTail j (c + 1) = 0 := by
    unfold srsLegTail
    rw [if_neg]
    intro h
    exact hc1mul h.2
  have htail_pos : 1 ≤ srsLegTail j c := by
    unfold srsLegTail
    rw [if_pos ⟨hc1, hcmul⟩]
    rw [Nat.le_div_iff_mul_le (by omega : 0 < 2 * c)]
    omega
  set t := srsLegTail j c - srsLegTail j (c + 1)
  have ht1 : 1 ≤ t := by omega
  have hrange : List.range c = List.range (c - 1) ++ [c - 1] := by
    conv_lhs => rw [show c = (c - 1) + 1 by omega]
    exact List.range_succ
  have hidx : c - 1 + 1 = c := by omega
  have hrep : List.replicate t (srsLegWidth j c) =
      List.replicate (t - 1) (srsLegWidth j c) ++ [srsLegWidth j c] := by
    conv_lhs => rw [show t = (t - 1) + 1 by omega]
    exact List.replicate_succ'
  refine ⟨((List.range (c - 1)).map fun idx =>
      List.replicate (srsLegTail j (idx + 1) - srsLegTail j (idx + 1 + 1))
        (srsLegWidth j (idx + 1))).flatten ++
      List.replicate (t - 1) (srsLegWidth j c), ?_⟩
  unfold srsWidthsHalf srsDiagWidth
  dsimp only
  rw [show srsRowLen j = c from rfl, hrange, List.map_append, List.flatten_append,
      List.map_singleton, List.flatten_singleton, hidx]
  change _ ++ List.replicate t (srsLegWidth j c) = _
  rw [hrep, List.append_assoc]

private def lastPos (b : Bool) (l : List ℤ) : Bool :=
  match l.getLast? with
  | none => b
  | some z => decide (0 < z)

private def headPos (l : List ℤ) : Bool :=
  match l.head? with
  | none => false
  | some z => decide (0 < z)

private lemma lastPos_cons (b : Bool) (a : ℤ) (as : List ℤ) :
    lastPos b (a :: as) = lastPos (decide (0 < a)) as := by
  cases as <;> rfl

private lemma countPosRunsAux_append (b : Bool) (l₁ l₂ : List ℤ) :
    countPosRunsAux b (l₁ ++ l₂) =
      countPosRunsAux b l₁ + countPosRunsAux (lastPos b l₁) l₂ := by
  induction l₁ generalizing b with
  | nil => simp [countPosRunsAux, lastPos]
  | cons a as ih =>
    simp only [List.cons_append, countPosRunsAux, lastPos_cons]
    by_cases hpos : 0 < a
    · have hd : decide (0 < a) = true := decide_eq_true hpos
      simp only [if_pos hpos, hd]
      rw [ih true, Nat.add_assoc]
    · have hd : decide (0 < a) = false := decide_eq_false hpos
      simp only [if_neg hpos, hd]
      exact ih false

private lemma countPosRunsAux_true_add (l : List ℤ) :
    countPosRunsAux true l + (if headPos l then 1 else 0) = countPosRunsAux false l := by
  cases l with
  | nil => simp [countPosRunsAux, headPos]
  | cons a as =>
    simp only [countPosRunsAux, headPos, List.head?_cons]
    by_cases hpos : 0 < a
    · simp [hpos]
      omega
    · simp [hpos]

private lemma lastPos_reverse (l : List ℤ) : lastPos false l.reverse = headPos l := by
  unfold lastPos headPos
  rw [List.getLast?_reverse]

private lemma headPos_reverse (l : List ℤ) : headPos l.reverse = lastPos false l := by
  unfold lastPos headPos
  rw [List.head?_reverse]

private lemma countPosRunsAux_reverse (l : List ℤ) :
    countPosRunsAux false l.reverse = countPosRunsAux false l := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    rw [List.reverse_cons, countPosRunsAux_append, ih, lastPos_reverse]
    simp only [countPosRunsAux]
    have hta := countPosRunsAux_true_add as
    by_cases hpos : 0 < a
    · simp only [if_pos hpos, Bool.false_eq_true, ↓reduceIte]
      cases hb : headPos as <;> simp [hb] at hta ⊢ <;> omega
    · simp [hpos]

private lemma countPosRunsAux_pal (p : List ℤ) (x : ℤ) :
    countPosRunsAux false (p ++ [x] ++ p.reverse) % 2 = 1 ↔ 0 < x := by
  have hassoc : p ++ [x] ++ p.reverse = p ++ (x :: p.reverse) := by simp
  rw [hassoc, countPosRunsAux_append]
  set b := lastPos false p
  have hrev : countPosRunsAux false p.reverse = countPosRunsAux false p :=
    countPosRunsAux_reverse p
  have hta : countPosRunsAux true p.reverse + (if b then 1 else 0) = countPosRunsAux false p := by
    have h1 := countPosRunsAux_true_add p.reverse
    rw [headPos_reverse, hrev] at h1
    exact h1
  simp only [countPosRunsAux]
  by_cases hx : 0 < x
  · simp only [if_pos hx]
    cases hb : b
    · rw [hb] at hta
      simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hta ⊢
      exact ⟨fun _ => hx, fun _ => by omega⟩
    · rw [hb] at hta
      simp only [↓reduceIte, zero_add] at hta ⊢
      exact ⟨fun _ => hx, fun _ => by omega⟩
  · simp only [if_neg hx]
    rw [hrev]
    exact ⟨fun h => by omega, fun h => False.elim (hx h)⟩

private lemma srsNumParts_mod_two (j : ℕ) (hj : 1 ≤ j) :
    srsNumParts j % 2 = 1 ↔ 0 < srsDiagWidth j := by
  obtain ⟨p, hp⟩ := srsWidthsHalf_eq_append_diag j hj
  unfold srsNumParts srsWidthsFull
  rw [hp]
  have hfull : p ++ [srsDiagWidth j] ++ (p ++ [srsDiagWidth j]).reverse.tail =
      p ++ [srsDiagWidth j] ++ p.reverse := by
    simp [List.reverse_append]
  rw [hfull]
  exact countPosRunsAux_pal p (srsDiagWidth j)

/-! ### Part 5: Infinitude of numbers with middle divisors -/

private lemma infinite_has_middle_divisors :
    (Set.ofPred (fun j => 1 ≤ j ∧ 0 < numMiddleDivisors j)).Infinite := by
  refine Set.infinite_of_forall_exists_gt fun N => ?_
  have hsq : (N + 1) ^ 2 = N * N + 2 * N + 1 := by ring
  refine ⟨(N + 1) ^ 2, ?_, by omega⟩
  change 1 ≤ (N + 1) ^ 2 ∧ 0 < numMiddleDivisors ((N + 1) ^ 2)
  refine ⟨by omega, ?_⟩
  unfold numMiddleDivisors
  refine Finset.card_pos.mpr ⟨N + 1, ?_⟩
  simp only [Finset.mem_filter, Nat.mem_divisors]
  refine ⟨⟨⟨N + 1, by ring⟩, by omega⟩, by omega, by omega⟩

end OMA.A281007Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a281007.main := by
  intro n _
  unfold OMA.S_oeis_a281007.a OMA.S_oeis_a281007.a_srs
  have hpred :
      (fun j => 1 ≤ j ∧ 0 < OMA.S_oeis_a281007.numMiddleDivisors j) =
      (fun j => 1 ≤ j ∧ OMA.S_oeis_a281007.srsNumParts j % 2 = 1) := by
    funext j
    apply propext
    constructor
    · rintro ⟨hj, hpos⟩
      refine ⟨hj, (OMA.A281007Proof.srsNumParts_mod_two j hj).mpr ?_⟩
      rw [OMA.A281007Proof.diagWidth_eq_numMiddleDivisors j hj]
      exact_mod_cast hpos
    · rintro ⟨hj, hodd⟩
      refine ⟨hj, ?_⟩
      have hpos : 0 < OMA.S_oeis_a281007.srsDiagWidth j :=
        (OMA.A281007Proof.srsNumParts_mod_two j hj).mp hodd
      rw [OMA.A281007Proof.diagWidth_eq_numMiddleDivisors j hj] at hpos
      exact_mod_cast hpos
  rw [← hpred]
  set j := Nat.nth (fun j => 1 ≤ j ∧ 0 < OMA.S_oeis_a281007.numMiddleDivisors j) (n - 1)
  have hj_mem : 1 ≤ j ∧ 0 < OMA.S_oeis_a281007.numMiddleDivisors j :=
    Nat.nth_mem_of_infinite OMA.A281007Proof.infinite_has_middle_divisors (n - 1)
  exact (OMA.A281007Proof.diagWidth_eq_numMiddleDivisors j hj_mem.1).symm
