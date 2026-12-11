import OMAReductions.R_oeis_a297997_R1

-- Step oeis-a297997.R1.H2: hypothesis H2 of reduction oeis-a297997.R1
-- Credit: @vidyakin

namespace OMA.P_oeis_a297997_R1_H2

open OMA.S_oeis_a297997

private lemma b_zero : b 0 = 3 := rfl
private lemma b_one : b 1 = 4 := rfl

private noncomputable def aSeq (n : ℕ) : ℕ :=
  if n = 0 then 1
  else if n = 1 then 2
  else 2 * b (n - 1) + n - b (n - 2)

private lemma aSeq_ge_two {n : ℕ} (hn : 2 ≤ n) :
    aSeq n = 2 * b (n - 1) + n - b (n - 2) := by
  unfold aSeq
  split_ifs <;> omega

private lemma mem_st_set : ∀ k x : ℕ, x ∈ (st k).2.2 ↔ ∃ i ≤ k + 1, aSeq i = x := by
  intro k
  induction k with
  | zero =>
    intro x
    simp only [st, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨0, by omega, by simp [aSeq]⟩
      · exact ⟨1, by omega, by simp [aSeq]⟩
    · rintro ⟨i, hi, rfl⟩
      have : i = 0 ∨ i = 1 := by omega
      rcases this with rfl | rfl <;> simp [aSeq]
  | succ k ih =>
    intro x
    change x ∈ insert (2 * (st k).2.1 + (k + 2) - (st k).1) (st k).2.2 ↔ _
    rw [Finset.mem_insert, ih]
    have hval : 2 * (st k).2.1 + (k + 2) - (st k).1 = aSeq (k + 2) := by
      rw [aSeq_ge_two (by omega)]
      simp only [b, Nat.add_sub_cancel]
      rfl
    rw [hval]
    constructor
    · rintro (rfl | ⟨i, hi, rfl⟩)
      · exact ⟨k + 2, by omega, rfl⟩
      · exact ⟨i, by omega, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      by_cases h : i = k + 2
      · left; rw [h]
      · right; exact ⟨i, by omega, rfl⟩

private lemma b_next_spec (k : ℕ) :
    b (k + 1) < b (k + 2) ∧ b (k + 2) ∉ (st (k + 1)).2.2 ∧
    ∀ m, b (k + 1) < m → m < b (k + 2) → m ∈ (st (k + 1)).2.2 := by
  have hdef : b (k + 2) = sInf {m : ℕ | b (k + 1) < m ∧ m ∉ (st (k + 1)).2.2} := by
    change (st (k + 1)).2.1 = _
    simp [st, b]
  set S : Set ℕ := {m : ℕ | b (k + 1) < m ∧ m ∉ (st (k + 1)).2.2}
  have hne : S.Nonempty := by
    refine ⟨max (b (k + 1)) ((st (k + 1)).2.2.sup id) + 1, ?_, ?_⟩
    · omega
    · intro hmem
      have hle : max (b (k + 1)) ((st (k + 1)).2.2.sup id) + 1 ≤ (st (k + 1)).2.2.sup id :=
        Finset.le_sup (f := id) hmem
      omega
  have hmem : b (k + 2) ∈ S := hdef ▸ Nat.sInf_mem hne
  refine ⟨hmem.1, hmem.2, ?_⟩
  intro m hlt1 hlt2
  by_contra hnot
  have hle : b (k + 2) ≤ m := hdef ▸ Nat.sInf_le ⟨hlt1, hnot⟩
  omega

private lemma gap_bound : ∀ k : ℕ, b k + 1 ≤ b (k + 1) ∧ b (k + 1) ≤ b k + 3 := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero => rw [b_zero, b_one]; omega
    | succ n =>
      have hspec := b_next_spec n
      show b (n + 1) + 1 ≤ b (n + 2) ∧ b (n + 2) ≤ b (n + 1) + 3
      refine ⟨by omega, ?_⟩
      by_contra hgt
      push Not at hgt
      have hm1 : b (n + 1) + 1 ∈ (st (n + 1)).2.2 := hspec.2.2 _ (by omega) (by omega)
      have hm2 : b (n + 1) + 2 ∈ (st (n + 1)).2.2 := hspec.2.2 _ (by omega) (by omega)
      have hm3 : b (n + 1) + 3 ∈ (st (n + 1)).2.2 := hspec.2.2 _ (by omega) (by omega)
      obtain ⟨i₁, hi₁, hval₁⟩ := (mem_st_set (n + 1) _).mp hm1
      obtain ⟨i₂, hi₂, hval₂⟩ := (mem_st_set (n + 1) _).mp hm2
      obtain ⟨i₃, hi₃, hval₃⟩ := (mem_st_set (n + 1) _).mp hm3
      have hb_ge4 : ∀ j ≤ n + 1, 3 + j ≤ b j := by
        intro j hj
        induction j with
        | zero => rw [b_zero]
        | succ m ihm => have := (ih m (by omega)).1; have := ihm (by omega); omega
      have hbn1 : 4 ≤ b (n + 1) := by have := hb_ge4 (n + 1) (le_refl _); omega
      have hi1_ge2 : 2 ≤ i₁ := by
        by_contra h; have : i₁ = 0 ∨ i₁ = 1 := by omega
        rcases this with rfl | rfl <;> (simp [aSeq] at hval₁; try omega)
      have hi2_ge2 : 2 ≤ i₂ := by
        by_contra h; have : i₂ = 0 ∨ i₂ = 1 := by omega
        rcases this with rfl | rfl <;> (simp [aSeq] at hval₂; try omega)
      have hi3_ge2 : 2 ≤ i₃ := by
        by_contra h; have : i₃ = 0 ∨ i₃ = 1 := by omega
        rcases this with rfl | rfl <;> (simp [aSeq] at hval₃; try omega)
      have ha_step : ∀ j, 2 ≤ j → j ≤ n + 1 → aSeq j ≤ aSeq (j + 1) := by
        intro j hj2 hjn
        rw [aSeq_ge_two hj2, aSeq_ge_two (by omega)]
        have h1 := ih (j - 2) (by omega); have h2 := ih (j - 1) (by omega)
        have heq1 : j - 2 + 1 = j - 1 := by omega
        have heq2 : j - 1 + 1 = j := by omega
        rw [heq1] at h1; rw [heq2] at h2
        have heq3 : j + 1 - 1 = j := by omega
        have heq4 : j + 1 - 2 = j - 1 := by omega
        rw [heq3, heq4]; omega
      have ha_mono : ∀ p q, 2 ≤ p → p ≤ q → q ≤ n + 2 → aSeq p ≤ aSeq q := by
        intro p q hp hpq hq
        induction q with
        | zero => omega
        | succ m ihm =>
          by_cases hpm : p = m + 1
          · rw [hpm]
          · exact le_trans (ihm (by omega) (by omega)) (ha_step m (by omega) (by omega))
      have hi12 : i₁ < i₂ := by by_contra h; have := ha_mono i₂ i₁ hi2_ge2 (by omega) hi₁; omega
      have hi23 : i₂ < i₃ := by by_contra h; have := ha_mono i₃ i₂ hi3_ge2 (by omega) hi₂; omega
      by_cases hcase : i₂ = i₁ + 1
      · have hle : aSeq (i₁ + 2) ≤ aSeq i₃ := ha_mono (i₁ + 2) i₃ (by omega) (by omega) hi₃
        have he1 : aSeq i₁ = 2 * b (i₁ - 1) + i₁ - b (i₁ - 2) := aSeq_ge_two hi1_ge2
        have he2 : aSeq (i₁ + 1) = 2 * b i₁ + (i₁ + 1) - b (i₁ - 1) := by rw [aSeq_ge_two (by omega)]; simp
        have he3 : aSeq (i₁ + 2) = 2 * b (i₁ + 1) + (i₁ + 2) - b i₁ := by rw [aSeq_ge_two (by omega)]; simp
        have hg0 := ih (i₁ - 2) (by omega); have hg1 := ih (i₁ - 1) (by omega); have hg2 := ih i₁ (by omega)
        have hq0 : i₁ - 2 + 1 = i₁ - 1 := by omega
        have hq1 : i₁ - 1 + 1 = i₁ := by omega
        rw [hq0] at hg0
        rw [hq1] at hg1
        rw [hcase] at hval₂
        omega
      · have hle : aSeq (i₁ + 3) ≤ aSeq i₃ := ha_mono (i₁ + 3) i₃ (by omega) (by omega) hi₃
        have he1 : aSeq i₁ = 2 * b (i₁ - 1) + i₁ - b (i₁ - 2) := aSeq_ge_two hi1_ge2
        have he4 : aSeq (i₁ + 3) = 2 * b (i₁ + 2) + (i₁ + 3) - b (i₁ + 1) := by rw [aSeq_ge_two (by omega)]; simp
        have hg0 := ih (i₁ - 2) (by omega)
        have hg1 := ih (i₁ - 1) (by omega)
        have hg2 := ih i₁ (by omega)
        have hg3 : b (i₁ + 1) + 1 ≤ b (i₁ + 2) ∧ b (i₁ + 2) ≤ b (i₁ + 1) + 3 := ih (i₁ + 1) (by omega)
        have hq0 : i₁ - 2 + 1 = i₁ - 1 := by omega
        have hq1 : i₁ - 1 + 1 = i₁ := by omega
        rw [hq0] at hg0
        rw [hq1] at hg1
        omega

private lemma b_strictMono : StrictMono b :=
  strictMono_nat_of_lt_succ (fun k => (gap_bound k).1)

private lemma b_ge (n : ℕ) : 3 + n ≤ b n := by
  induction n with
  | zero => rw [b_zero]
  | succ k ih => have := (gap_bound k).1; omega

private lemma aSeq_step (j : ℕ) (hj : 2 ≤ j) : aSeq j ≤ aSeq (j + 1) := by
  rw [aSeq_ge_two hj, aSeq_ge_two (by omega)]
  have h1 := gap_bound (j - 2); have h2 := gap_bound (j - 1)
  have heq1 : j - 2 + 1 = j - 1 := by omega
  have heq2 : j - 1 + 1 = j := by omega
  have heq3 : j + 1 - 1 = j := by omega
  have heq4 : j + 1 - 2 = j - 1 := by omega
  rw [heq1] at h1; rw [heq2] at h2; rw [heq3, heq4]
  omega

private lemma aSeq_mono {p q : ℕ} (hp : 2 ≤ p) (hpq : p ≤ q) : aSeq p ≤ aSeq q := by
  induction q with
  | zero => omega
  | succ m ih =>
    by_cases hpm : p = m + 1
    · rw [hpm]
    · exact le_trans (ih (by omega)) (aSeq_step m (by omega))

private lemma aSeq_gt_b {n : ℕ} (hn : 3 ≤ n) : b n < aSeq n := by
  rw [aSeq_ge_two (by omega)]
  have h1 := gap_bound (n - 2); have h2 := gap_bound (n - 1)
  have heq1 : n - 2 + 1 = n - 1 := by omega
  have heq2 : n - 1 + 1 = n := by omega
  rw [heq1] at h1; rw [heq2] at h2
  omega

private lemma a_disjoint_b {n m : ℕ} (hn : 3 ≤ n) : aSeq n ≠ b m := by
  intro heq
  have hgt : b n < aSeq n := aSeq_gt_b hn
  have hbm_ge : 6 ≤ b m := by have := b_ge n; omega
  have hm2 : 2 ≤ m := by
    by_contra h
    have : m = 0 ∨ m = 1 := by omega
    rcases this with rfl | rfl
    · rw [b_zero] at hbm_ge; omega
    · rw [b_one] at hbm_ge; omega
  have hnm : n ≤ m := by
    by_contra h
    have hlt : b m < b n := b_strictMono (by omega)
    omega
  have hspec := b_next_spec (m - 2)
  have hq1 : m - 2 + 1 = m - 1 := by omega
  have hq2 : m - 2 + 2 = m := by omega
  rw [hq1, hq2] at hspec
  have hmem : b m ∈ (st (m - 1)).2.2 := by
    rw [mem_st_set]
    exact ⟨n, by omega, heq⟩
  exact hspec.2.1 hmem

private lemma exists_bracket {x : ℕ} (hx : 4 ≤ x) :
    ∃ j : ℕ, 1 ≤ j ∧ b j ≤ x ∧ x < b (j + 1) := by
  have hex : ∃ k : ℕ, x < b k := ⟨x, by have := b_ge x; omega⟩
  classical
  let k := Nat.find hex
  have hk : x < b k := Nat.find_spec hex
  have hk2 : 2 ≤ k := by
    by_contra h
    have : k = 0 ∨ k = 1 := by omega
    rcases this with h0 | h1
    · rw [h0, b_zero] at hk; omega
    · rw [h1, b_one] at hk; omega
  have hprev : ¬ (x < b (k - 1)) := Nat.find_min hex (by omega)
  refine ⟨k - 1, by omega, by omega, ?_⟩
  have heq : k - 1 + 1 = k := by omega
  rw [heq]; exact hk

private lemma every_mem_A_or_B {x : ℕ} (hx : 4 ≤ x) :
    (∃ k, b k = x) ∨ (∃ i, aSeq i = x) := by
  obtain ⟨j, hj1, hle, hlt⟩ := exists_bracket hx
  by_cases heq : b j = x
  · left; exact ⟨j, heq⟩
  · right
    have hspec := b_next_spec (j - 1)
    have hq1 : j - 1 + 1 = j := by omega
    have hq2 : j - 1 + 2 = j + 1 := by omega
    rw [hq1, hq2] at hspec
    have hmem : x ∈ (st j).2.2 := hspec.2.2 x (by omega) hlt
    obtain ⟨i, _, hi⟩ := (mem_st_set j x).mp hmem
    exact ⟨i, hi⟩

private lemma b_jumps_over_pair {n : ℕ} (hn : 3 ≤ n) (hpair : aSeq (n + 1) = aSeq n + 1) :
    ∃ j : ℕ, n ≤ j + 1 ∧ b (j + 1) = b j + 3 := by
  have hx : 4 ≤ aSeq n := by have := aSeq_gt_b hn; have := b_ge n; omega
  obtain ⟨j, hj1, hle, hlt⟩ := exists_bracket hx
  have hne1 : aSeq n ≠ b j := a_disjoint_b hn
  have hne2 : aSeq (n + 1) ≠ b (j + 1) := a_disjoint_b (by omega)
  have hgap := gap_bound j
  have hnj : n ≤ j + 1 := by
    by_contra h
    have hlt2 : b (j + 1) < b n := b_strictMono (by omega)
    have := aSeq_gt_b hn
    omega
  refine ⟨j, hnj, ?_⟩
  omega

private lemma inf_gap_one : ∀ K : ℕ, ∃ k ≥ K, 1 ≤ k ∧ b k = b (k - 1) + 1 := by
  intro K0
  by_contra hno
  push Not at hno
  let K := max K0 2
  have hge2 : ∀ k ≥ K, b (k - 1) + 2 ≤ b k := by
    intro k hk
    have h1 := gap_bound (k - 1)
    have heq : k - 1 + 1 = k := by omega
    rw [heq] at h1
    have hne := hno k (by omega) (by omega)
    omega
  have hb_lin : ∀ k ≥ K, 2 * (k - K) ≤ b k := by
    intro k hk
    induction k with
    | zero => omega
    | succ m ih =>
      by_cases hmk : m + 1 = K
      · rw [hmk]; omega
      · have hstep := hge2 (m + 1) (by omega)
        have hih := ih (by omega)
        simp only [Nat.add_sub_cancel] at hstep
        omega
  have ha_lin : ∀ i ≥ K + 2, 3 * (i - (K + 2)) ≤ aSeq i := by
    intro i hi
    rw [aSeq_ge_two (by omega)]
    have hstep := hge2 (i - 1) (by omega)
    have hbi := hb_lin (i - 1) (by omega)
    have hq : i - 1 - 1 = i - 2 := by omega
    rw [hq] at hstep
    omega
  classical
  let N := 12 * K + 100
  have hsub : Finset.Icc 4 N ⊆
      (Finset.range (K + N / 2 + 1)).image b ∪
      (Finset.range (K + 2 + N / 3 + 1)).image aSeq := by
    intro x hx
    rw [Finset.mem_Icc] at hx
    rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
    rcases every_mem_A_or_B hx.1 with ⟨k, rfl⟩ | ⟨i, rfl⟩
    · left
      refine ⟨k, Finset.mem_range.mpr ?_, rfl⟩
      by_cases hk : k < K
      · omega
      · have := hb_lin k (by omega); omega
    · right
      refine ⟨i, Finset.mem_range.mpr ?_, rfl⟩
      by_cases hi : i < K + 2
      · omega
      · have := ha_lin i (by omega); omega
  have hcard := Finset.card_le_card hsub
  have hunion := Finset.card_union_le
    ((Finset.range (K + N / 2 + 1)).image b)
    ((Finset.range (K + 2 + N / 3 + 1)).image aSeq)
  have him1 := Finset.card_image_le (s := Finset.range (K + N / 2 + 1)) (f := b)
  have him2 := Finset.card_image_le (s := Finset.range (K + 2 + N / 3 + 1)) (f := aSeq)
  simp only [Nat.card_Icc, Finset.card_range] at hcard hunion him1 him2
  omega

private lemma inf_gap_three : ∀ K : ℕ, ∃ k ≥ K, 1 ≤ k ∧ b k = b (k - 1) + 3 := by
  intro K0
  by_contra hno
  push Not at hno
  let K := max K0 4
  have hle2 : ∀ k ≥ K, b k ≤ b (k - 1) + 2 := by
    intro k hk
    have h1 := gap_bound (k - 1)
    have heq : k - 1 + 1 = k := by omega
    rw [heq] at h1
    have hne := hno k (by omega) (by omega)
    omega
  have hex2 : ∃ n ≥ K, b (n + 1) = b n + 2 := by
    by_contra hall1
    push Not at hall1
    have hstep1 : ∀ n ≥ K, b (n + 1) = b n + 1 := by
      intro n hn
      have h1 := gap_bound n
      have h2 := hle2 (n + 1) (by omega)
      simp only [Nat.add_sub_cancel] at h2
      have hne := hall1 n hn
      omega
    have hb_eq : ∀ m ≥ K, b m = b K + (m - K) := by
      intro m hm
      induction m with
      | zero => omega
      | succ r ih =>
        by_cases hr : r + 1 = K
        · rw [hr]; omega
        · have hs := hstep1 r (by omega)
          have hih := ih (by omega)
          omega
    have hgt : b K < aSeq K := aSeq_gt_b (by omega)
    let m := K + (aSeq K - b K)
    have hm_eq : b m = aSeq K := by
      have := hb_eq m (by omega)
      omega
    exact a_disjoint_b (by omega) hm_eq.symm
  obtain ⟨n₀, hn₀, hgap2⟩ := hex2
  have hex1 : ∃ m : ℕ, n₀ < m ∧ b (m + 1) = b m + 1 := by
    obtain ⟨k, hk, _, hkeq⟩ := inf_gap_one (n₀ + 2)
    refine ⟨k - 1, by omega, ?_⟩
    have heq : k - 1 + 1 = k := by omega
    rw [heq]; exact hkeq
  classical
  let m := Nat.find hex1
  have hm_spec : n₀ < m ∧ b (m + 1) = b m + 1 := Nat.find_spec hex1
  have hm_prev : b m = b (m - 1) + 2 := by
    by_cases hprev : m - 1 = n₀
    · have heq : n₀ + 1 = m := by omega
      rw [hprev, ← heq]; exact hgap2
    · have hmin : ¬ (n₀ < m - 1 ∧ b (m - 1 + 1) = b (m - 1) + 1) :=
        Nat.find_min hex1 (by omega)
      have h1 := gap_bound (m - 1)
      have h2 := hle2 m (by omega)
      have heq : m - 1 + 1 = m := by omega
      rw [heq] at h1 hmin
      omega
  have hpair : aSeq (m + 2) = aSeq (m + 1) + 1 := by
    rw [aSeq_ge_two (by omega), aSeq_ge_two (by omega)]
    have hq1 : m + 2 - 1 = m + 1 := by omega
    have hq2 : m + 2 - 2 = m := by omega
    have hq3 : m + 1 - 1 = m := by omega
    have hq4 : m + 1 - 2 = m - 1 := by omega
    rw [hq1, hq2, hq3, hq4]
    omega
  obtain ⟨j, hj, hgap3⟩ := b_jumps_over_pair (n := m + 1) (by omega) hpair
  exact hno (j + 1) (by omega) (by omega) (by simpa [Nat.add_sub_cancel] using hgap3)

private lemma inf_gap_two : ∀ K : ℕ, ∃ k ≥ K, 1 ≤ k ∧ b k = b (k - 1) + 2 := by
  intro K0
  by_contra hno
  push Not at hno
  let K := max K0 4
  have hodd_gap : ∀ k ≥ K, b k = b (k - 1) + 1 ∨ b k = b (k - 1) + 3 := by
    intro k hk
    have h1 := gap_bound (k - 1)
    have heq : k - 1 + 1 = k := by omega
    rw [heq] at h1
    have hne := hno k (by omega) (by omega)
    omega
  have ha_par : ∀ n ≥ K + 1, aSeq n % 2 = aSeq (K + 1) % 2 := by
    intro n hn
    induction n with
    | zero => omega
    | succ r ih =>
      by_cases hr : r + 1 = K + 1
      · rw [hr]
      · have hih := ih (by omega)
        have hstep : aSeq (r + 1) % 2 = aSeq r % 2 := by
          rw [aSeq_ge_two (by omega), aSeq_ge_two (by omega)]
          have h1 := hodd_gap r (by omega)
          have h2 := hodd_gap (r - 1) (by omega)
          have hq1 : r + 1 - 1 = r := by omega
          have hq2 : r + 1 - 2 = r - 1 := by omega
          have hq3 : r - 1 - 1 = r - 2 := by omega
          rw [hq1, hq2]; rw [hq3] at h2
          omega
        omega
  obtain ⟨k, hk, _, hgap3⟩ := inf_gap_three (aSeq (K + 1) + 10)
  have hspec := b_next_spec (k - 2)
  have hq1 : k - 2 + 1 = k - 1 := by omega
  have hq2 : k - 2 + 2 = k := by omega
  rw [hq1, hq2] at hspec
  have hm1 : b (k - 1) + 1 ∈ (st (k - 1)).2.2 := hspec.2.2 _ (by omega) (by omega)
  have hm2 : b (k - 1) + 2 ∈ (st (k - 1)).2.2 := hspec.2.2 _ (by omega) (by omega)
  obtain ⟨i₁, _, hval₁⟩ := (mem_st_set (k - 1) _).mp hm1
  obtain ⟨i₂, _, hval₂⟩ := (mem_st_set (k - 1) _).mp hm2
  have hbk : 3 ≤ b (k - 1) := by have := b_ge (k - 1); omega
  have hbig : aSeq (K + 1) < b (k - 1) + 1 := by have := b_ge (k - 1); omega
  have hi1_ge : K + 1 ≤ i₁ := by
    by_contra h
    by_cases h2 : 2 ≤ i₁
    · have := aSeq_mono h2 (by omega : i₁ ≤ K + 1); omega
    · have : i₁ = 0 ∨ i₁ = 1 := by omega
      rcases this with rfl | rfl <;> (simp [aSeq] at hval₁; try omega)
  have hi2_ge : K + 1 ≤ i₂ := by
    by_contra h
    by_cases h2 : 2 ≤ i₂
    · have := aSeq_mono h2 (by omega : i₂ ≤ K + 1); omega
    · have : i₂ = 0 ∨ i₂ = 1 := by omega
      rcases this with rfl | rfl <;> (simp [aSeq] at hval₂; try omega)
  have hp1 := ha_par i₁ hi1_ge
  have hp2 := ha_par i₂ hi2_ge
  omega

end OMA.P_oeis_a297997_R1_H2

theorem OMA.solution : OMA.R_oeis_a297997_R1.H2 := by
  intro d hd
  rw [Set.infinite_iff_exists_gt]
  intro K
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl
  · obtain ⟨k, hk, hk1, hgap⟩ := OMA.P_oeis_a297997_R1_H2.inf_gap_one (K + 1)
    exact ⟨k, ⟨hk1, hgap⟩, by omega⟩
  · obtain ⟨k, hk, hk1, hgap⟩ := OMA.P_oeis_a297997_R1_H2.inf_gap_two (K + 1)
    exact ⟨k, ⟨hk1, hgap⟩, by omega⟩
  · obtain ⟨k, hk, hk1, hgap⟩ := OMA.P_oeis_a297997_R1_H2.inf_gap_three (K + 1)
    exact ⟨k, ⟨hk1, hgap⟩, by omega⟩
