import OMAStatements.S_arxiv_2208_01175
import Mathlib

namespace OMA.D220801

open OMA.S_arxiv_2208_01175 Finset

lemma a_rec (n k : ℕ) : a (n + 2) (k + 1) = a (n + 1) (k + 1) + a n k := by
  unfold a
  rw [← Finset.card_filter_add_card_filter_not (fun s : Finset ℕ => n + 1 ∈ s)]
  rw [Finset.filter_filter, Finset.filter_filter, add_comm]
  congr 1
  · congr 1
    ext s
    simp only [mem_filter, mem_powerset]
    constructor
    · rintro ⟨hs, ⟨hc, hi⟩, hn⟩
      refine ⟨fun x hx => ?_, hc, hi⟩
      have := hs hx
      simp only [mem_range] at this ⊢
      have : x ≠ n + 1 := fun h => hn (h ▸ hx)
      omega
    · rintro ⟨hs, hc, hi⟩
      refine ⟨fun x hx => ?_, ⟨hc, hi⟩, fun h => ?_⟩
      · have := hs hx; simp only [mem_range] at this ⊢; omega
      · have := hs h; simp at this
  · symm
    rw [← Finset.card_image_of_injOn (f := insert (n + 1))]
    · congr 1
      ext t
      simp only [mem_filter, mem_powerset, mem_image]
      constructor
      · rintro ⟨s, ⟨hs, hc, hi⟩, rfl⟩
        have hns : n + 1 ∉ s := fun h => by have := hs h; simp at this
        refine ⟨fun x hx => ?_, ⟨?_, fun i hi' hi1 => ?_⟩, Finset.mem_insert_self _ _⟩
        · rcases Finset.mem_insert.mp hx with h | h
          · simp [h]
          · have := hs h; simp only [mem_range] at this ⊢; omega
        · rw [Finset.card_insert_of_notMem hns, hc]
        · rcases Finset.mem_insert.mp hi' with h | h
          · subst h
            rcases Finset.mem_insert.mp hi1 with h' | h'
            · omega
            · have := hs h'; simp only [mem_range] at this; omega
          · rcases Finset.mem_insert.mp hi1 with h' | h'
            · have := hs h; simp only [mem_range] at this; omega
            · exact hi i h h'
      · rintro ⟨ht, ⟨hc, hi⟩, hn⟩
        refine ⟨t.erase (n + 1), ⟨fun x hx => ?_, ?_, fun i hi' hi1 => ?_⟩, Finset.insert_erase hn⟩
        · have hx' := Finset.mem_of_mem_erase hx
          have hne := Finset.ne_of_mem_erase hx
          have := ht hx'
          simp only [mem_range] at this ⊢
          have hxn : x ≠ n := by
            rintro rfl
            exact hi x hx' hn
          omega
        · rw [Finset.card_erase_of_mem hn, hc]; rfl
        · exact hi i (Finset.mem_of_mem_erase hi') (Finset.mem_of_mem_erase hi1)
    · intro s hs t ht hst
      simp only [coe_filter, mem_powerset] at hs ht
      have hns : n + 1 ∉ s := fun h => by have := hs.1 h; simp at this
      have hnt : n + 1 ∉ t := fun h => by have := ht.1 h; simp at this
      rw [← Finset.erase_insert hns, ← Finset.erase_insert hnt]
      exact congrArg (fun u => Finset.erase u (n + 1)) hst

lemma a_zero (m : ℕ) : a m 0 = 1 := by
  unfold a
  rw [Finset.card_eq_one]
  refine ⟨∅, ?_⟩
  ext s
  simp only [mem_filter, mem_powerset, Finset.card_eq_zero, mem_singleton]
  constructor
  · rintro ⟨-, h, -⟩; exact h
  · rintro rfl; simp

lemma a_big (m k : ℕ) (h : m < k) : a m k = 0 := by
  unfold a
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro s hs ⟨hc, -⟩
  rw [mem_powerset] at hs
  have := Finset.card_le_card hs
  simp at this
  omega

lemma a_one_one : a 1 1 = 1 := by decide

lemma R_rec {K : Type} [Field K] (q : K) (hq : q ≠ 1) (n : ℕ) :
    R (n + 2) q = (q - 1) * R (n + 1) q + q * R n q := by
  have rne : q - 1 ≠ 0 := sub_ne_zero.mpr hq
  set r := q - 1 with hr
  let A : ℕ → K := fun k => (a (n + 1) (k + 1) : K) * r ^ ((n : ℤ) - 2 * k) * q ^ (k + 1)
  let B : ℕ → K := fun k => (a n k : K) * r ^ ((n : ℤ) - 2 * k) * q ^ (k + 1)
  have h1 : R (n + 2) q = r ^ ((n : ℤ) + 2) + ∑ k ∈ range (n + 2), (A k + B k) := by
    unfold R
    simp only [← hr]
    rw [Finset.sum_range_succ', add_comm]
    congr 1
    · rw [a_zero]; push_cast; ring_nf
    · apply Finset.sum_congr rfl
      intro k _
      simp only [A, B]
      rw [a_rec]
      have e : ((n + 2 : ℕ) : ℤ) - 2 * ((k + 1 : ℕ) : ℤ) = (n : ℤ) - 2 * k := by push_cast; ring
      rw [e]
      push_cast
      ring
  have h2 : r * R (n + 1) q = r ^ ((n : ℤ) + 2) + ∑ k ∈ range (n + 1), A k := by
    unfold R
    simp only [← hr]
    rw [Finset.sum_range_succ', mul_add, Finset.mul_sum, add_comm]
    congr 1
    · rw [a_zero]; push_cast
      rw [pow_zero, mul_one, one_mul, ← zpow_one_add₀ rne]
      ring_nf
    · apply Finset.sum_congr rfl
      intro k _
      simp only [A]
      have e : (n : ℤ) - 2 * k = 1 + (((n + 1 : ℕ) : ℤ) - 2 * ((k + 1 : ℕ) : ℤ)) := by push_cast; ring
      rw [e, zpow_one_add₀ rne]
      ring
  have h3 : q * R n q = ∑ k ∈ range (n + 1), B k := by
    unfold R
    simp only [← hr]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    simp only [B]
    ring
  have hA : A (n + 1) = 0 := by simp [A, a_big (n + 1) (n + 2) (by omega)]
  have hB : B (n + 1) = 0 := by simp [B, a_big n (n + 1) (by omega)]
  rw [h1, h2, h3, Finset.sum_add_distrib, Finset.sum_range_succ, Finset.sum_range_succ (f := B),
    hA, hB]
  ring

lemma negp {K : Type} [Field K] (q : K) (k : ℕ) : (-q) ^ (2 * k + 1) = -(q ^ (2 * k + 1)) :=
  Odd.neg_pow ⟨k, rfl⟩ q

lemma negp' {K : Type} [Field K] (q : K) (k : ℕ) : (-q) ^ (2 * k + 2) = q ^ (2 * k + 2) :=
  Even.neg_pow ⟨k + 1, by ring⟩ q

lemma salt {K : Type} [Field K] (q : K) (m : ℕ) :
    ∑ j ∈ range (2 * m + 5), (-q) ^ j =
      ∑ j ∈ range (2 * m + 3), (-q) ^ j - q ^ (2 * m + 3) + q ^ (2 * m + 4) := by
  have e1 : (-q) ^ (2 * m + 3) = -(q ^ (2 * m + 3)) := by
    rw [show 2 * m + 3 = 2 * (m + 1) + 1 by ring]; exact negp q (m + 1)
  have e2 : (-q) ^ (2 * m + 4) = q ^ (2 * m + 4) := by
    rw [show 2 * m + 4 = 2 * (m + 1) + 2 by ring]; exact negp' q (m + 1)
  rw [show 2 * m + 5 = (2 * m + 4) + 1 by ring, Finset.sum_range_succ,
    show 2 * m + 4 = (2 * m + 3) + 1 by ring, Finset.sum_range_succ, ← show 2 * m + 4 = (2 * m + 3) + 1 by ring,
    e1, e2]
  ring

lemma seven {K : Type} [Field K] (q : K) (m : ℕ) :
    ∑ j ∈ range (m + 2), q ^ (2 * j) = ∑ j ∈ range (m + 1), q ^ (2 * j) + q ^ (2 * m + 2) := by
  rw [Finset.sum_range_succ]; ring_nf

lemma I1 {K : Type} [Field K] (q : K) (m : ℕ) :
    ∑ j ∈ range (2 * m + 3), (-q) ^ j + q * ∑ j ∈ range (m + 1), q ^ (2 * j) =
      ∑ j ∈ range (m + 2), q ^ (2 * j) := by
  induction m with
  | zero => simp [Finset.sum_range_succ]; ring
  | succ m ih =>
    rw [show 2 * (m + 1) + 3 = 2 * m + 5 by ring, salt, show m + 1 + 1 = m + 2 by ring,
      show m + 1 + 2 = (m + 1) + 2 by ring, seven q (m + 1), seven q m]
    rw [seven q m] at ih
    linear_combination ih

lemma I2 {K : Type} [Field K] (q : K) (m : ℕ) :
    (q - 1) ^ 2 * ∑ j ∈ range (m + 2), q ^ (2 * j) + q * ∑ j ∈ range (2 * m + 3), (-q) ^ j =
      ∑ j ∈ range (2 * m + 5), (-q) ^ j := by
  induction m with
  | zero => simp [Finset.sum_range_succ]; ring
  | succ m ih =>
    rw [salt q (m + 1), show 2 * (m + 1) + 3 = 2 * m + 5 by ring, salt q m,
      show m + 1 + 2 = (m + 1) + 2 by ring, seven q (m + 1)]
    rw [salt q m] at ih
    linear_combination ih

lemma both {K : Type} [Field K] (q : K) (hq : q ≠ 1) (m : ℕ) :
    R (2 * m) q = ∑ j ∈ range (m + 1), q ^ (2 * j) ∧
      (q - 1) * R (2 * m + 1) q = ∑ j ∈ range (2 * m + 3), (-q) ^ j := by
  have rne : q - 1 ≠ 0 := sub_ne_zero.mpr hq
  induction m with
  | zero =>
    constructor
    · simp [R, a_zero]
    · simp only [R, mul_zero, zero_add, Finset.sum_range_succ, Finset.sum_range_zero, a_zero,
        a_one_one]
      push_cast
      have hx : (q - 1) * (q - 1)⁻¹ = 1 := mul_inv_cancel₀ rne
      norm_num
      linear_combination q * hx
  | succ m ih =>
    obtain ⟨h0, h1⟩ := ih
    have e2 : R (2 * (m + 1)) q = ∑ j ∈ range (m + 1 + 1), q ^ (2 * j) := by
      rw [show 2 * (m + 1) = 2 * m + 2 by ring, R_rec q hq, h1, h0, show m + 1 + 1 = m + 2 by ring]
      exact I1 q m
    refine ⟨e2, ?_⟩
    rw [show 2 * (m + 1) + 1 = 2 * m + 1 + 2 by ring, R_rec q hq,
      show 2 * m + 1 + 1 = 2 * (m + 1) by ring, e2, show 2 * (m + 1) + 3 = 2 * m + 5 by ring,
      ← I2 q m, show m + 1 + 1 = m + 2 by ring]
    linear_combination q * h1

theorem key_main : ∀ (K : Type) [Field K] (q : K), q ≠ 1 → ∀ n : ℕ,
    (Even n → R n q = ∑ j ∈ Finset.range (n / 2 + 1), q ^ (2 * j)) ∧
    (Odd n → (q - 1) * R n q = ∑ j ∈ Finset.range (n + 2), (-q) ^ j) := by
  intro K _ q hq n
  refine ⟨fun ⟨m, hm⟩ => ?_, fun ⟨m, hm⟩ => ?_⟩
  · subst hm
    rw [show m + m = 2 * m by ring, Nat.mul_div_cancel_left m two_pos]
    exact (both q hq m).1
  · subst hm
    rw [show 2 * m + 1 + 2 = 2 * m + 3 by ring]
    exact (both q hq m).2

end OMA.D220801

theorem OMA.solution : type_of% @OMA.S_arxiv_2208_01175.main := OMA.D220801.key_main
