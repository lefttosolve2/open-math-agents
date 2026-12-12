import OMAStatements.S_oeis_a219552

/-!
The positive fixed point 8 and square-plus-one preimages make the survivor
set infinite. Within a square bracket an adjacent pair has first images
`m*r` and `m*(r+1)`. A positive proportion of pairs surviving any finite
number of steps, together with a uniform bound on late failures, gives
arbitrarily large consecutive survivors and hence first differences of 1.
-/

namespace OMA.R_oeis_a219552_R1

open OMA.S_oeis_a219552 (f P a d)
open Function Finset

private theorem f_bracket {m r : ℕ} (hr : r ≤ 2 * m) : f (m ^ 2 + r) = m * r := by
  unfold f
  have hs : Nat.sqrt (m ^ 2 + r) = m := by
    symm
    apply Nat.eq_sqrt'.mpr
    constructor
    · omega
    · rw [show (m + 1) ^ 2 = m ^ 2 + 2 * m + 1 by ring]
      omega
  rw [hs, Nat.add_sub_cancel_left]

private theorem survive_preimage {x : ℕ} (hx : 0 < x) (hf : P (f x)) : P x := by
  refine ⟨hx, ?_⟩
  intro k
  cases k with
  | zero => simpa only [Function.iterate_zero, id_eq] using hx.ne'
  | succ k => simpa only [Function.iterate_succ_apply] using hf.2 k

private theorem survive_image {x : ℕ} (hx : P x) : P (f x) := by
  refine ⟨Nat.pos_of_ne_zero ?_, ?_⟩
  · simpa only [Function.iterate_one] using hx.2 1
  · intro k
    simpa only [Function.iterate_succ_apply] using hx.2 (k + 1)

/-- Consecutive survivors within a square bracket are exactly the surviving consecutive multiples. -/
theorem bracket_pair {m r : ℕ} (hr : 0 < r) (hbound : r < 2 * m) :
    P (m ^ 2 + r) ∧ P (m ^ 2 + r + 1) ↔ P (m * r) ∧ P (m * (r + 1)) := by
  have he : f (m ^ 2 + r + 1) = m * (r + 1) := by
    rw [show m ^ 2 + r + 1 = m ^ 2 + (r + 1) by omega,
      f_bracket (by omega : r + 1 ≤ 2 * m)]
  have hf := f_bracket (by omega : r ≤ 2 * m)
  constructor
  · rintro ⟨h₁, h₂⟩
    exact ⟨hf ▸ survive_image h₁, he ▸ survive_image h₂⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨survive_preimage (by omega) (hf ▸ h₁), survive_preimage (by omega) (he ▸ h₂)⟩

private theorem survive_eight : P 8 := by
  have he : f 8 = 8 := by decide +kernel
  refine ⟨by decide, ?_⟩
  intro k
  induction k with
  | zero => decide
  | succ k ih => simpa only [Function.iterate_succ_apply, he] using ih

private theorem preimage_one {m : ℕ} (hm : P m) : P (m ^ 2 + 1) := by
  apply survive_preimage (by omega)
  simpa only [f_bracket (m := m) (r := 1) (by have := hm.1; omega), Nat.mul_one] using hm

private theorem infiniteP : (Set.ofPred P).Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro B
  have h : ∃ m, P m ∧ B < m := by
    induction B with
    | zero => exact ⟨8, survive_eight, by decide⟩
    | succ B ih =>
      obtain ⟨m, hm, hlt⟩ := ih
      have hpow : m ≤ m ^ 2 := by
        simpa using Nat.pow_le_pow_right hm.1 (by decide : 1 ≤ 2)
      exact ⟨m ^ 2 + 1, preimage_one hm, by omega⟩
  obtain ⟨m, hm, hmB⟩ := h
  exact ⟨m, hm, hmB⟩

private theorem index_of_pair {x : ℕ} (hx : P x) (hy : P (x + 1)) :
    ∃ j : ℕ, Nat.nth P j = x ∧ Nat.nth P (j + 1) = x + 1 := by
  obtain ⟨j, _, hj⟩ := Nat.exists_lt_card_nth_eq hx
  obtain ⟨k, _, hk⟩ := Nat.exists_lt_card_nth_eq hy
  have hjk : j < k := (Nat.nth_lt_nth infiniteP).mp (by omega)
  have hlt : Nat.nth P j < Nat.nth P (j + 1) := Nat.nth_strictMono infiniteP (by omega)
  have hle : Nat.nth P (j + 1) ≤ Nat.nth P k := Nat.nth_monotone infiniteP (by omega)
  exact ⟨j, hj, by omega⟩

/-- Infinitely many jumps of 1 are equivalent to unbounded consecutive positive survivors. -/
theorem consecutive_iff :
    {n : ℕ | 1 ≤ n ∧ d n = 1}.Infinite ↔ {x : ℕ | P x ∧ P (x + 1)}.Infinite := by
  constructor
  · intro hinf
    apply Set.infinite_of_forall_exists_gt
    intro B
    obtain ⟨n, hn, hnB⟩ := hinf.exists_gt (B + 1)
    change 1 ≤ n ∧ d n = 1 at hn
    have hlow : n - 1 ≤ Nat.nth P (n - 1) := (Nat.nth_strictMono infiniteP).id_le (n - 1)
    have hp := Nat.nth_mem_of_infinite infiniteP (n - 1)
    have hq := Nat.nth_mem_of_infinite infiniteP n
    have hd := hn.2
    unfold d a at hd
    rw [show n + 1 - 1 = n by omega] at hd
    have he : Nat.nth P (n - 1) + 1 = Nat.nth P n := by omega
    exact ⟨Nat.nth P (n - 1), ⟨hp, he ▸ hq⟩, (show B < n - 1 by omega).trans_le hlow⟩
  · intro hinf
    apply Set.infinite_of_forall_exists_gt
    intro B
    obtain ⟨x, hx, hxB⟩ := hinf.exists_gt (Nat.nth P B)
    change P x ∧ P (x + 1) at hx
    obtain ⟨j, hj, hk⟩ := index_of_pair hx.1 hx.2
    have hjB : B < j := (Nat.nth_lt_nth infiniteP).mp (by omega)
    refine ⟨j + 1, ⟨by omega, ?_⟩, by omega⟩
    change Nat.nth P (j + 1 + 1 - 1) - Nat.nth P (j + 1 - 1) = 1
    rw [show j + 1 + 1 - 1 = j + 1 by omega, show j + 1 - 1 = j by omega, hk, hj]
    omega

private def survivesThrough (T x : ℕ) : Prop := ∀ k ≤ T, f^[k] x ≠ 0

private noncomputable def candidates (m T : ℕ) : Finset ℕ := by
  classical
  exact (range (2 * m)).filter fun r => 0 < r ∧
    survivesThrough T (m * r) ∧ survivesThrough T (m * (r + 1))

private noncomputable def lateFailures (m T : ℕ) : Finset ℕ := by
  classical
  exact (candidates m T).filter fun r => ¬ (P (m * r) ∧ P (m * (r + 1)))

/-- A positive proportion of residues survives any finite time in arbitrarily large square brackets. -/
def H1 : Prop := ∃ c : ℕ, 0 < c ∧ ∀ T B : ℕ, ∃ m : ℕ, B < m ∧ m ≤ c * (candidates m T).card

/-- Uniformly in large square brackets, the proportion of late failures tends to zero. -/
def H2 : Prop := ∀ c : ℕ, 0 < c → ∃ T B : ℕ, ∀ m : ℕ, B < m → c * (lateFailures m T).card < m

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a219552.main := by
  classical
  intro h₁ h₂
  obtain ⟨c, hc, hmany⟩ := h₁
  obtain ⟨T, B, hsmall⟩ := h₂ c hc
  apply consecutive_iff.mpr
  apply Set.infinite_of_forall_exists_gt
  intro X
  obtain ⟨m, hm, hcard⟩ := hmany T (max B X)
  have hmB : B < m := (le_max_left _ _).trans_lt hm
  have hmX : X < m := (le_max_right _ _).trans_lt hm
  have hlt : (lateFailures m T).card < (candidates m T).card := by
    by_contra! hle
    exact (not_lt_of_ge (hcard.trans (Nat.mul_le_mul_left c hle))) (hsmall m hmB)
  have hsome : ∃ r ∈ candidates m T, r ∉ lateFailures m T := by
    by_contra! h
    exact (not_lt_of_ge (Finset.card_le_card h)) hlt
  obtain ⟨r, hr, hgood⟩ := hsome
  have hpair : P (m * r) ∧ P (m * (r + 1)) := by
    by_contra hbad
    exact hgood (Finset.mem_filter.mpr ⟨hr, hbad⟩)
  obtain ⟨hbound, hpos, _, _⟩ := Finset.mem_filter.mp hr
  have hltR := Finset.mem_range.mp hbound
  have hmPos : 0 < m := by omega
  have hpow : m ≤ m ^ 2 := by
    simpa using Nat.pow_le_pow_right hmPos (by decide : 1 ≤ 2)
  exact ⟨m ^ 2 + r, (bracket_pair hpos hltR).mpr hpair, by omega⟩

end OMA.R_oeis_a219552_R1
