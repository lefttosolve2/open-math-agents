import OMAStatements.S_arxiv_2208_01175
import Mathlib

open OMA.S_arxiv_2208_01175

namespace OMA.P_arxiv_2208_01175
open Finset

def indep (n : ℕ) : Finset (Finset ℕ) :=
  (range n).powerset.filter (fun s => ∀ i ∈ s, i + 1 ∉ s)

lemma card_le_of_mem {n : ℕ} {s : Finset ℕ} (hs : s ∈ indep n) : s.card ≤ n := by
  have h := (mem_filter.1 hs).1
  rw [mem_powerset] at h
  simpa using card_le_card h

lemma a_eq (n k : ℕ) : a n k = ((indep n).filter (fun s => s.card = k)).card := by
  unfold a indep
  rw [filter_filter]
  congr 1
  apply filter_congr
  intro s _
  exact and_comm

lemma R_eq {K : Type} [Field K] (n : ℕ) (q : K) :
    R n q = ∑ s ∈ indep n, (q - 1) ^ ((n : ℤ) - 2 * s.card) * q ^ s.card := by
  unfold R
  rw [← sum_fiberwise_of_maps_to (s := indep n) (t := range (n + 1)) (g := fun s => s.card)
    (fun s hs => by simpa [Nat.lt_succ_iff] using card_le_of_mem hs)]
  apply sum_congr rfl
  intro k _
  rw [sum_congr rfl (fun s hs => by rw [(mem_filter.1 hs).2]), sum_const, nsmul_eq_mul, a_eq]
  ring

lemma split_sum {M : Type} [AddCommMonoid M] (n : ℕ) (f : Finset ℕ → M) :
    ∑ s ∈ indep (n + 2), f s =
      ∑ s ∈ indep (n + 1), f s + ∑ s ∈ indep n, f (insert (n + 1) s) := by
  rw [← sum_filter_add_sum_filter_not (indep (n + 2)) (fun s => n + 1 ∈ s), add_comm]
  congr 1
  · apply sum_congr
    · ext s
      simp only [indep, mem_filter, mem_powerset, subset_iff, mem_range]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        refine ⟨fun i hi => ?_, h2⟩
        have := h1 hi
        rcases Nat.lt_or_ge i (n + 1) with h | h
        · exact h
        · exact absurd (show i = n + 1 by omega ▸ hi) h3
      · rintro ⟨h1, h2⟩
        refine ⟨⟨fun i hi => by have := h1 hi; omega, h2⟩, fun h => ?_⟩
        have := h1 h
        omega
    · intro _ _; rfl
  · have inj : Set.InjOn (insert (n + 1)) (indep n : Set (Finset ℕ)) := by
      intro s hs t ht hst
      have hs' : n + 1 ∉ s := fun h => by
        have := (mem_powerset.1 (mem_filter.1 (mem_coe.1 hs)).1) h
        simp at this
      have ht' : n + 1 ∉ t := fun h => by
        have := (mem_powerset.1 (mem_filter.1 (mem_coe.1 ht)).1) h
        simp at this
      have h3 := congrArg (fun u => u.erase (n + 1)) hst
      simpa [erase_insert hs', erase_insert ht'] using h3
    rw [← sum_image (s := indep n) (g := insert (n + 1)) (f := f) inj]
    apply sum_congr _ (fun _ _ => rfl)
    ext s
    simp only [indep, mem_filter, mem_powerset, subset_iff, mem_range, mem_image]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨s.erase (n + 1), ⟨fun i hi => ?_, fun i hi hi' => ?_⟩, insert_erase h3⟩
      · rw [mem_erase] at hi
        have := h1 hi.2
        have hn : i ≠ n := by
          rintro rfl
          exact h2 _ hi.2 h3
        omega
      · rw [mem_erase] at hi hi'
        exact h2 i hi.2 hi'.2
    · rintro ⟨t, ⟨h1, h2⟩, rfl⟩
      refine ⟨⟨fun i hi => ?_, fun i hi hi' => ?_⟩, mem_insert_self _ _⟩
      · rw [mem_insert] at hi
        rcases hi with rfl | hi
        · omega
        · have := h1 hi; omega
      · rw [mem_insert] at hi hi'
        rcases hi with rfl | hi
        · rcases hi' with h | h
          · omega
          · have := h1 h; omega
        · have := h1 hi
          rcases hi' with h | h
          · omega
          · exact h2 i hi h


noncomputable def W {K : Type} [Field K] (q : K) (n : ℕ) : K :=
  ∑ s ∈ indep n, (q - 1) ^ ((n : ℤ) - 2 * s.card) * q ^ s.card

lemma W_rec {K : Type} [Field K] (q : K) (hq : q - 1 ≠ 0) (n : ℕ) :
    W q (n + 2) = (q - 1) * W q (n + 1) + q * W q n := by
  unfold W
  rw [split_sum, mul_sum, mul_sum]
  congr 1
  · apply sum_congr rfl
    intro s _
    have : ((n + 2 : ℕ) : ℤ) - 2 * s.card = (((n + 1 : ℕ) : ℤ) - 2 * s.card) + 1 := by
      push_cast; ring
    rw [this, zpow_add_one₀ hq]
    ring
  · apply sum_congr rfl
    intro s hs
    have hs' : n + 1 ∉ s := fun h => by
      have := (mem_powerset.1 (mem_filter.1 hs).1) h
      simp at this
    rw [card_insert_of_notMem hs']
    have : ((n + 2 : ℕ) : ℤ) - 2 * ((s.card + 1 : ℕ) : ℤ) = (n : ℤ) - 2 * s.card := by
      push_cast; ring
    rw [this, pow_succ]
    ring

lemma W_zero {K : Type} [Field K] (q : K) : W q 0 = 1 := by
  have : indep 0 = {∅} := by decide
  simp [W, this]

lemma W_one {K : Type} [Field K] (q : K) (hq : q - 1 ≠ 0) :
    (q - 1) * W q 1 = q ^ 2 - q + 1 := by
  have : indep 1 = {∅, {0}} := by decide
  rw [W, this, sum_insert (by decide), sum_singleton]
  simp only [card_empty, card_singleton, Nat.cast_one, Nat.cast_zero, mul_zero, sub_zero,
    pow_zero, mul_one, zpow_one, pow_one]
  rw [show (1 : ℤ) - 2 = -1 by norm_num, zpow_neg_one]
  field_simp
  ring

noncomputable def E {K : Type} [Field K] (q : K) (m : ℕ) : K :=
  ∑ j ∈ range (m + 1), q ^ (2 * j)

lemma A_formula {K : Type} [Field K] (q : K) (hq : q - 1 ≠ 0) (m : ℕ) :
    (q - 1) * W q (2 * m) = (q - 1) * E q m ∧
      (q - 1) * W q (2 * m + 1) = E q (m + 1) - q * E q m := by
  induction m with
  | zero =>
    refine ⟨by simp [W_zero, E], ?_⟩
    rw [W_one q hq]
    simp [E, sum_range_succ]
    ring
  | succ m ih =>
    have hE1 : E q (m + 1) = E q m + q ^ (2 * m + 2) := by
      simp [E, sum_range_succ (n := m + 1)]
      ring_nf
    have hE2 : E q (m + 1 + 1) = E q (m + 1) + q ^ (2 * m + 4) := by
      simp [E, sum_range_succ (n := m + 1 + 1)]
      ring_nf
    have h1 : (q - 1) * W q (2 * (m + 1)) = (q - 1) * E q (m + 1) := by
      rw [show 2 * (m + 1) = 2 * m + 2 by ring, W_rec q hq]
      linear_combination (q - 1) * ih.2 + q * ih.1
    refine ⟨h1, ?_⟩
    rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by ring, W_rec q hq,
      show 2 * m + 1 + 1 = 2 * (m + 1) by ring]
    linear_combination (q - 1) * h1 + q * ih.2 - hE2 + (q ^ 2) * hE1

lemma alt_sum {K : Type} [Field K] (q : K) (m : ℕ) :
    ∑ j ∈ range (2 * m + 1 + 2), (-q) ^ j = E q (m + 1) - q * E q m := by
  induction m with
  | zero => simp [E, sum_range_succ]; ring
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 + 2 = (2 * m + 1 + 2) + 1 + 1 by ring, sum_range_succ,
      sum_range_succ, ih]
    simp only [E, sum_range_succ (n := m + 1 + 1), sum_range_succ (n := m + 1)]
    have h1 : (-q) ^ (2 * m + 1 + 2) = -q ^ (2 * m + 3) := by
      rw [show 2 * m + 1 + 2 = 2 * (m + 1) + 1 by ring, pow_succ, pow_mul]; ring
    have h2 : (-q) ^ (2 * m + 1 + 2 + 1) = q ^ (2 * m + 4) := by
      rw [show 2 * m + 1 + 2 + 1 = 2 * (m + 2) by ring, pow_mul]; ring
    rw [h1, h2]
    simp only [sum_range_succ]
    ring

end OMA.P_arxiv_2208_01175

open OMA.P_arxiv_2208_01175 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2208_01175.main := by
  intro K _ q hq n
  have hq' : q - 1 ≠ 0 := sub_ne_zero.2 hq
  have hR : R n q = W q n := R_eq n q
  refine ⟨fun ⟨m, hm⟩ => ?_, fun ⟨m, hm⟩ => ?_⟩
  · have hn : n = 2 * m := by omega
    subst hn
    rw [hR, show 2 * m / 2 = m by omega]
    exact mul_left_cancel₀ hq' (A_formula q hq' m).1
  · subst hm
    rw [hR, (A_formula q hq' m).2, alt_sum]
