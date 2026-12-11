import OMAStatements.S_oeis_a084141
import Mathlib

-- Credit: @para1lel

namespace OMA.R_oeis_a084141_R1

open OMA.S_oeis_a084141 (cnt)

private def intervalPrimes (a b : ℕ) : Finset ℕ := (Finset.Ioo a b).filter Nat.Prime

private def indicator (n : ℕ) : ℕ := if n.Prime then 1 else 0

private theorem not_prime_double {m : ℕ} (hm : 2 ≤ m) : ¬ (2 * m).Prime := by
  intro h
  have hd : 2 ∣ 2 * m := ⟨m, rfl⟩
  rcases (Nat.dvd_prime h).1 hd with he | he <;> omega

/-- On advancing the lower endpoint by one, only the two indicated primality tests matter. -/
theorem count_step (m : ℕ) (hm : 2 ≤ m) :
    cnt (m + 1) + indicator (m + 1) = cnt m + indicator (2 * m + 1) := by
  let common := intervalPrimes (m + 1) (2 * m)
  have hleft : cnt m = common.card + indicator (m + 1) := by
    change (intervalPrimes m (2 * m)).card = _
    by_cases h : (m + 1).Prime
    · have he : intervalPrimes m (2 * m) = insert (m + 1) common := by
        ext p
        by_cases hp : p = m + 1 <;> simp_all [common, intervalPrimes] <;> omega
      have hn : m + 1 ∉ common := by simp [common, intervalPrimes]
      rw [he, Finset.card_insert_of_notMem hn]
      simp [indicator, h]
    · have he : intervalPrimes m (2 * m) = common := by
        ext p
        by_cases hp : p = m + 1 <;> simp_all [common, intervalPrimes]
        all_goals omega
      simp [he, indicator, h]
  have hright : cnt (m + 1) = common.card + indicator (2 * m + 1) := by
    change (intervalPrimes (m + 1) (2 * (m + 1))).card = _
    have heven := not_prime_double hm
    by_cases h : (2 * m + 1).Prime
    · have he : intervalPrimes (m + 1) (2 * (m + 1)) = insert (2 * m + 1) common := by
        ext p
        by_cases hp : p = 2 * m + 1
        · simp_all [common, intervalPrimes]; omega
        · by_cases he : p = 2 * m <;> simp_all [common, intervalPrimes]
          all_goals omega
      have hn : 2 * m + 1 ∉ common := by simp [common, intervalPrimes]
      rw [he, Finset.card_insert_of_notMem hn]
      simp [indicator, h]
    · have he : intervalPrimes (m + 1) (2 * (m + 1)) = common := by
        ext p
        by_cases hp : p = 2 * m + 1 <;> by_cases he : p = 2 * m <;>
          simp_all [common, intervalPrimes]
        all_goals omega
      simp [he, indicator, h]
  omega

private theorem adjacent (m : ℕ) : cnt m ≤ cnt (m + 1) + 1 ∧ cnt (m + 1) ≤ cnt m + 1 := by
  by_cases hm : 2 ≤ m
  · have he := count_step m hm
    unfold indicator at he
    split at he <;> split at he <;> omega
  · interval_cases m <;> decide +kernel

private theorem reaches {a b k : ℕ} (hab : a ≤ b)
    (h : (cnt a ≤ k ∧ k ≤ cnt b) ∨ (cnt b ≤ k ∧ k ≤ cnt a)) :
    ∃ n, a ≤ n ∧ n ≤ b ∧ cnt n = k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  clear hab
  induction d with
  | zero =>
    simp only [Nat.add_zero] at h ⊢
    exact ⟨a, le_rfl, le_rfl, by rcases h with h | h <;> omega⟩
  | succ d ih =>
    by_cases he : cnt (a + (d + 1)) = k
    · exact ⟨a + (d + 1), by omega, le_rfl, he⟩
    have ha := adjacent (a + d)
    have hd : (cnt a ≤ k ∧ k ≤ cnt (a + d)) ∨ (cnt (a + d) ≤ k ∧ k ≤ cnt a) := by
      rw [Nat.add_assoc] at ha
      rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · exact Or.inl ⟨h₁, by omega⟩
      · exact Or.inr ⟨by omega, h₂⟩
    obtain ⟨n, h₁, h₂, hn⟩ := ih hd
    exact ⟨n, h₁, by omega, hn⟩

private theorem count_le (m : ℕ) : cnt m ≤ m := by
  unfold cnt
  have h := Finset.card_filter_le (s := Finset.Ioo m (2 * m)) (p := Nat.Prime)
  rw [Nat.card_Ioo] at h
  omega

private theorem strict_crossing {m : ℕ} (hm : 0 < m)
    (hu : ∀ n, 0 < n → cnt n = cnt m → n = m) (hg : ∃ j, cnt m < cnt j) :
    (∀ n, 0 < n → n < m → cnt n < cnt m) ∧ (∀ n, m < n → cnt m < cnt n) := by
  have hstart : cnt 1 = 0 := by decide +kernel
  have hleft : ∀ n, 0 < n → n < m → cnt n < cnt m := by
    intro n hn hnm
    by_contra! h
    obtain ⟨v, h₁, h₂, hv⟩ := reaches (a := 1) (b := n) (k := cnt m) (by omega)
      (Or.inl ⟨by omega, h⟩)
    have he := hu v (by omega) hv
    omega
  refine ⟨hleft, ?_⟩
  intro n hn
  by_contra! h
  obtain ⟨j, hj⟩ := hg
  have hj₀ : 0 < j := by
    by_contra! hz
    have hzero : j = 0 := by omega
    have := count_le j
    omega
  have hmj : m < j := by
    by_contra! hle
    rcases lt_or_eq_of_le hle with hlt | he
    · exact (Nat.not_lt_of_ge (le_of_lt (hleft j hj₀ hlt))) hj
    · rw [he] at hj
      omega
  have hx : ∃ v, m < v ∧ cnt v = cnt m := by
    rcases le_total n j with hle | hle
    · obtain ⟨v, h₁, _, hv⟩ := reaches hle (Or.inl ⟨h, hj.le⟩)
      exact ⟨v, by omega, hv⟩
    · obtain ⟨v, h₁, _, hv⟩ := reaches hle (Or.inr ⟨h, hj.le⟩)
      exact ⟨v, by omega, hv⟩
  obtain ⟨v, hv, he⟩ := hx
  have := hu v (by omega) he
  omega

private theorem rises {m : ℕ} (hm : 2 ≤ m) (hc : cnt m < cnt (m + 1)) :
    (2 * m + 1).Prime ∧ ¬ (m + 1).Prime := by
  have h := count_step m hm
  by_cases hp : (2 * m + 1).Prime <;> by_cases hn : (m + 1).Prime <;>
    simp_all [indicator]
  all_goals omega

private abbrev Crossing (m : ℕ) : Prop :=
  (∀ n, 0 < n → n < m → cnt n < cnt m) ∧ (∀ n, m < n → cnt m < cnt n)

/-- Beyond the initial indices a strict upward crossing requires twin primes and two composite endpoints. -/
theorem crossing_twin {m : ℕ} (hm : 2 < m) (hc : Crossing m) :
    (2 * m - 1).Prime ∧ (2 * m + 1).Prime ∧ ¬ m.Prime ∧ ¬ (m + 1).Prime := by
  have ha : (m - 1) + 1 = m := by omega
  have hl : cnt (m - 1) < cnt ((m - 1) + 1) := by
    rw [ha]
    exact hc.1 _ (by omega) (by omega)
  obtain ⟨hp₁, hn₁⟩ := rises (by omega) hl
  obtain ⟨hp₂, hn₂⟩ := rises (by omega) (hc.2 (m + 1) (by omega))
  have he : 2 * (m - 1) + 1 = 2 * m - 1 := by omega
  exact ⟨he ▸ hp₁, hp₂, ha ▸ hn₁, hn₂⟩

private abbrev Center (m : ℕ) : Prop := 2 < m ∧ (2 * m - 1).Prime ∧ (2 * m + 1).Prime ∧
  ¬ m.Prime ∧ ¬ (m + 1).Prime ∧ Crossing m

private theorem unique_of_crossing {m : ℕ} (hm : 0 < m) (hc : Crossing m) :
    ∃! n : ℕ, 0 < n ∧ cnt n = cnt m := by
  refine ⟨m, ⟨hm, rfl⟩, ?_⟩
  rintro n ⟨hn, h⟩
  rcases lt_trichotomy n m with hlt | he | hgt
  · have := hc.1 n hn hlt
    omega
  · exact he
  · have := hc.2 n hgt
    omega

private theorem centers_from_main (hu : type_of% @OMA.S_oeis_a084141.main) :
    {m : ℕ | Center m}.Infinite := by
  apply Set.infinite_iff_exists_gt.2
  intro b
  obtain ⟨k, hk, hkb⟩ := Set.infinite_iff_exists_gt.1 hu (max b 2)
  obtain ⟨m, ⟨hm, he⟩, huniq⟩ := hk
  obtain ⟨l, hl, hkl⟩ := Set.infinite_iff_exists_gt.1 hu k
  obtain ⟨j, ⟨_, hj⟩, _⟩ := hl
  have hh : cnt m < cnt j := by omega
  have hm₂ : 2 < m := by have := count_le m; omega
  have hc := strict_crossing hm (fun n hn hn' => huniq n ⟨hn, hn'.trans he⟩) ⟨j, hh⟩
  obtain ⟨hp₁, hp₂, hm₁, hm₂'⟩ := crossing_twin hm₂ hc
  exact ⟨m, ⟨hm₂, hp₁, hp₂, hm₁, hm₂', hc⟩, by have := count_le m; omega⟩

private theorem main_from_centers (hc : {m : ℕ | Center m}.Infinite) :
    type_of% @OMA.S_oeis_a084141.main := by
  have hf : Set.InjOn cnt {m : ℕ | Center m} := by
    intro m hm n hn he
    exact ((unique_of_crossing (m := m) (by have := hm.1; omega) hm.2.2.2.2.2).unique
      ⟨by have := hm.1; omega, rfl⟩ ⟨by have := hn.1; omega, he.symm⟩)
  apply (hc.image hf).mono
  rintro k ⟨m, hm, rfl⟩
  change Center m at hm
  exact unique_of_crossing (by have := hm.1; omega) hm.2.2.2.2.2

/-- Bertrand's postulate closes the zero-level case exactly. -/
theorem unique_zero : ∃! m : ℕ, 0 < m ∧ cnt m = 0 := by
  refine ⟨1, ⟨by decide, by decide +kernel⟩, ?_⟩
  rintro m ⟨hm, hz⟩
  by_contra he
  have hm₂ : 2 ≤ m := by omega
  obtain ⟨p, hp, hl, hr⟩ := Nat.bertrand m (by omega)
  have hr' : p < 2 * m := by
    by_contra! h
    have he' : p = 2 * m := by omega
    exact not_prime_double hm₂ (he' ▸ hp)
  have hmem : p ∈ intervalPrimes m (2 * m) := by simp [intervalPrimes, hp, hl, hr']
  have := Finset.card_pos.mpr ⟨p, hmem⟩
  change 0 < cnt m at this
  omega

private def duplicateCenters : Fin 21 → ℕ × ℕ :=
  ![(2, 3), (4, 6), (9, 11), (10, 12), (16, 21), (22, 24), (27, 28),
    (34, 35), (36, 37), (40, 42), (51, 53), (52, 54), (55, 56), (57, 58),
    (70, 76), (82, 84), (87, 88), (91, 92), (96, 97), (99, 101), (100, 117)]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 6000 in
/-- Every positive level below 22 has two distinct positive witnesses. -/
theorem early_duplicates (k : ℕ) (hk₁ : 0 < k) (hk₂ : k < 22) :
    ¬ ∃! m : ℕ, 0 < m ∧ cnt m = k := by
  have cert : ∀ i : Fin 21, let mn := duplicateCenters i
      0 < mn.1 ∧ 0 < mn.2 ∧ mn.1 ≠ mn.2 ∧ cnt mn.1 = i.val + 1 ∧ cnt mn.2 = i.val + 1 := by
    unfold duplicateCenters cnt
    decide +kernel
  let i : Fin 21 := ⟨k - 1, by omega⟩
  have hi : i.val + 1 = k := by dsimp [i]; omega
  obtain ⟨h₁, h₂, hne, h₃, h₄⟩ := cert i
  rw [hi] at h₃ h₄
  intro h
  exact hne (h.unique ⟨h₁, h₃⟩ ⟨h₂, h₄⟩)

/-- Even twin-prime centers whose count is strictly above all earlier counts and below all later counts. -/
def H1 : Prop := ∀ b : ℕ, ∃ m : ℕ, b < m ∧ m % 2 = 0 ∧ 2 < m ∧
  (2 * m - 1).Prime ∧ (2 * m + 1).Prime ∧ ¬ m.Prime ∧ ¬ (m + 1).Prime ∧
  (∀ n, 0 < n → n < m → cnt n < cnt m) ∧ (∀ n, m < n → cnt m < cnt n)

/-- Odd twin-prime centers whose count is strictly above all earlier counts and below all later counts. -/
def H2 : Prop := ∀ b : ℕ, ∃ m : ℕ, b < m ∧ m % 2 = 1 ∧ 2 < m ∧
  (2 * m - 1).Prime ∧ (2 * m + 1).Prime ∧ ¬ m.Prime ∧ ¬ (m + 1).Prime ∧
  (∀ n, 0 < n → n < m → cnt n < cnt m) ∧ (∀ n, m < n → cnt m < cnt n)

/-- The two crossing classes together characterize infinitude of unique levels. -/
theorem residual_iff : (type_of% @OMA.S_oeis_a084141.main) ↔ H1 ∨ H2 := by
  let even : Set ℕ := {m | m % 2 = 0 ∧ Center m}
  let odd : Set ℕ := {m | m % 2 = 1 ∧ Center m}
  constructor
  · intro h
    have hu : (even ∪ odd).Infinite := (centers_from_main h).mono (by
      intro m hm
      have h : m % 2 = 0 ∨ m % 2 = 1 := by omega
      exact h.elim (fun he => Or.inl ⟨he, hm⟩) (fun ho => Or.inr ⟨ho, hm⟩))
    rcases Set.infinite_union.1 hu with he | ho
    · exact Or.inl (fun b => by
        obtain ⟨m, hm, hmb⟩ := Set.infinite_iff_exists_gt.1 he b
        exact ⟨m, hmb, hm⟩)
    · exact Or.inr (fun b => by
        obtain ⟨m, hm, hmb⟩ := Set.infinite_iff_exists_gt.1 ho b
        exact ⟨m, hmb, hm⟩)
  · rintro (h | h) <;> apply main_from_centers <;> apply Set.infinite_iff_exists_gt.2 <;> intro b <;>
      obtain ⟨m, hmb, _, hm⟩ := h b <;> exact ⟨m, hm, hmb⟩

/-- The stated infinitude would in particular imply infinitude of twin primes. -/
theorem implies_twin_primes (h : type_of% @OMA.S_oeis_a084141.main) :
    {p : ℕ | p.Prime ∧ (p + 2).Prime}.Infinite := by
  apply Set.infinite_iff_exists_gt.2
  intro b
  obtain ⟨m, hm, hmb⟩ := Set.infinite_iff_exists_gt.1 (centers_from_main h) b
  change Center m at hm
  have he : (2 * m - 1) + 2 = 2 * m + 1 := by have := hm.1; omega
  exact ⟨2 * m - 1, ⟨hm.2.1, he.symm ▸ hm.2.2.1⟩, by omega⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a084141.main := by
  intro h _
  exact residual_iff.2 (Or.inl h)

end OMA.R_oeis_a084141_R1
