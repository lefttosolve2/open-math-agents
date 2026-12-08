import OMAReductions.R_oeis_a388425_R1_H2_R2

/-!
# A388425, step R1.H2.R2.H1: the `s = 11`, `k = 10 j` closed form

`ParallelA388425.periodic_digit_count` (from `reductions/oeis-a388425.R1.lean`) turns
`A368558 q` with `q * 11 + 1 = 3 ^ k` into the number of `i ≤ q` with `11 i ∈ W k`, where
`W k` is the set of numbers below `3 ^ k` whose ternary digits are `0` or `2`.  Since every
element of `W k` is below `3 ^ k = 11 q + 1`, this is the number of elements of `W k`
divisible by `11` (`count_image`).

Write `cnt k r` for the number of elements of `W k` that are `≡ r (mod 11)`.  The new top
digit gives `cnt (k + 1) r = cnt k r + cnt k (r - 2 * 3 ^ k)` (residues mod `11`,
`cnt_succ`), so `cnt k r = F k r` for the explicit recursion `F` (`cnt_eq_F`).

Because `3 ^ 10 ≡ 1 (mod 11)`, ten more digits act on residues exactly as the first ten
digits do.  The map is linear and doubles constants, so if `F (10 j) r = A + [r = 0]` then
`F (10 j + 10) r = 2 ^ 10 * A + F 10 r` (`F_shift`).  The kernel computes
`F 10 r = 93 + [r = 0]` (`F_ten`).  Hence `F (10 j) r = A j + [r = 0]` with
`A (j + 1) = 1024 * A j + 93`, i.e. `11 * A j + 1 = 1024 ^ j` (`A_spec`).  With
`32 ^ (2 j) = 1024 ^ j` this is the stated formula.
-/

namespace OMA.Q2_oeis_a388425_R1_H2_R2_H1

open OMA.S_oeis_a388425

/-- The ternary words with digits `0` and `2`, exactly as in `periodic_digit_count`. -/
def W : ℕ → Finset ℕ := Nat.rec {0} (fun k s => s ∪ s.image (fun j => 2 * 3 ^ k + j))

theorem W_zero : W 0 = {0} := rfl

theorem W_succ (k : ℕ) : W (k + 1) = W k ∪ (W k).image (fun j => 2 * 3 ^ k + j) := rfl

theorem W_lt : ∀ k a, a ∈ W k → a < 3 ^ k := by
  intro k
  induction k with
  | zero =>
    intro a h
    rw [W_zero, Finset.mem_singleton] at h
    rw [h]
    norm_num
  | succ k ih =>
    intro a h
    rw [W_succ, Finset.mem_union, Finset.mem_image] at h
    rcases h with h | ⟨b, hb, hba⟩
    · have := ih a h
      rw [pow_succ]
      omega
    · have := ih b hb
      rw [pow_succ]
      omega

/-- Adding the top digit `0` or `2` at position `k`. -/
theorem cnt_succ (k r : ℕ) (hr : r < 11) :
    ((W (k + 1)).filter (fun w => w % 11 = r)).card =
      ((W k).filter (fun w => w % 11 = r)).card +
        ((W k).filter (fun w => w % 11 = (r + 11 - 2 * 3 ^ k % 11) % 11)).card := by
  have hinj : Function.Injective (fun j : ℕ => 2 * 3 ^ k + j) := by
    intro a b h
    simp only at h
    omega
  have hdisj : Disjoint ((W k).filter (fun w => w % 11 = r))
      (((W k).image (fun j => 2 * 3 ^ k + j)).filter (fun w => w % 11 = r)) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    rw [Finset.mem_filter] at ha hb
    obtain ⟨b, _, hba⟩ := Finset.mem_image.1 hb.1
    have h1 := W_lt k a ha.1
    omega
  rw [W_succ, Finset.filter_union, Finset.card_union_of_disjoint hdisj, Finset.filter_image,
    Finset.card_image_of_injective _ hinj]
  congr 1
  congr 1
  apply Finset.filter_congr
  intro x _
  try dsimp only
  omega

/-- Residue counts, by the digit recursion. -/
def F : ℕ → ℕ → ℕ
  | 0, r => if r = 0 then 1 else 0
  | k + 1, r => F k r + F k ((r + 11 - 2 * 3 ^ k % 11) % 11)

theorem cnt_eq_F : ∀ k r, r < 11 → ((W k).filter (fun w => w % 11 = r)).card = F k r := by
  intro k
  induction k with
  | zero =>
    intro r hr
    rw [W_zero, Finset.filter_singleton]
    simp only [F, Nat.zero_mod]
    by_cases h : r = 0
    · subst h
      rw [if_pos (rfl : (0 : ℕ) = 0), if_pos (rfl : (0 : ℕ) = 0), Finset.card_singleton]
    · rw [if_neg (Ne.symm h), if_neg h, Finset.card_empty]
  | succ k ih =>
    intro r hr
    rw [cnt_succ k r hr, ih r hr, ih ((r + 11 - 2 * 3 ^ k % 11) % 11) (Nat.mod_lt _ (by norm_num))]
    simp only [F]

theorem pow_ten_mul_mod (j : ℕ) : (3 : ℕ) ^ (10 * j) % 11 = 1 := by
  rw [pow_mul, Nat.pow_mod]
  norm_num

theorem pow_mod_eleven (j i : ℕ) : 3 ^ (10 * j + i) % 11 = 3 ^ i % 11 := by
  rw [pow_add, Nat.mul_mod, pow_ten_mul_mod, one_mul, Nat.mod_mod]

/-- Ten digits starting at a multiple of ten act like the first ten digits. -/
theorem F_shift (j A : ℕ) (hA : ∀ r, r < 11 → F (10 * j) r = A + (if r = 0 then 1 else 0)) :
    ∀ i r, r < 11 → F (10 * j + i) r = 2 ^ i * A + F i r := by
  intro i
  induction i with
  | zero =>
    intro r hr
    simp only [Nat.add_zero, pow_zero, one_mul, F]
    exact hA r hr
  | succ i ih =>
    intro r hr
    have hm : 2 * 3 ^ (10 * j + i) % 11 = 2 * 3 ^ i % 11 := by
      rw [Nat.mul_mod, pow_mod_eleven, ← Nat.mul_mod]
    rw [← Nat.add_assoc]
    simp only [F]
    rw [hm, ih r hr, ih ((r + 11 - 2 * 3 ^ i % 11) % 11) (Nat.mod_lt _ (by norm_num)), pow_succ]
    ring

theorem F_ten : ∀ r, r < 11 → F 10 r = 93 + (if r = 0 then 1 else 0) := by
  decide +kernel

/-- `A j = (1024 ^ j - 1) / 11`. -/
def A : ℕ → ℕ
  | 0 => 0
  | j + 1 => 1024 * A j + 93

theorem A_spec : ∀ j, 11 * A j + 1 = 1024 ^ j := by
  intro j
  induction j with
  | zero => simp [A]
  | succ j ih =>
    rw [A, pow_succ]
    omega

theorem F_ten_mul : ∀ j r, r < 11 → F (10 * j) r = A j + (if r = 0 then 1 else 0) := by
  intro j
  induction j with
  | zero =>
    intro r hr
    simp only [F, A, Nat.zero_add]
  | succ j ih =>
    intro r hr
    have h := F_shift j (A j) ih 10 r hr
    rw [show 10 * (j + 1) = 10 * j + 10 by ring, h, F_ten r hr, A]
    ring

/-- The count over `i ≤ q` is the number of words divisible by `11`. -/
theorem count_image (k q : ℕ) (hq : q * 11 + 1 = 3 ^ k) :
    ((Finset.range (q + 1)).filter (fun i => i * 11 ∈ W k)).card =
      ((W k).filter (fun w => w % 11 = 0)).card := by
  have hinj : Function.Injective (fun i : ℕ => i * 11) := by
    intro a b h
    simp only at h
    omega
  rw [← Finset.card_image_of_injective _ hinj]
  congr 1
  ext w
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨i, ⟨_, hw⟩, rfl⟩
    exact ⟨hw, by omega⟩
  · rintro ⟨hw, h0⟩
    have hlt := W_lt k w hw
    refine ⟨w / 11, ⟨by omega, ?_⟩, by omega⟩
    rw [Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h0)]
    exact hw

theorem closed_form : OMA.R_oeis_a388425_R1_H2_R2.H1 := by
  intro j hj
  have hmod : (3 : ℕ) ^ (10 * j) % 11 = 1 := pow_ten_mul_mod j
  have hle : 1 ≤ (3 : ℕ) ^ (10 * j) := Nat.one_le_pow _ _ (by norm_num)
  have hkey : ((3 : ℕ) ^ (10 * j) - 1) / 11 * 11 + 1 = 3 ^ (10 * j) := by omega
  have hqpos : 0 < ((3 : ℕ) ^ (10 * j) - 1) / 11 := by
    have h10 : (59049 : ℕ) ≤ 3 ^ (10 * j) :=
      calc (59049 : ℕ) = 3 ^ 10 := by norm_num
        _ ≤ 3 ^ (10 * j) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  rw [ParallelA388425.periodic_digit_count (10 * j) _ 11 (by omega) hqpos hkey]
  change ((Finset.range (((3 : ℕ) ^ (10 * j) - 1) / 11 + 1)).filter
    (fun i => i * 11 ∈ W (10 * j))).card = _
  rw [count_image _ _ hkey, cnt_eq_F _ 0 (by norm_num), F_ten_mul j 0 (by norm_num),
    if_pos (rfl : (0 : ℕ) = 0)]
  have hA := A_spec j
  have h32 : (32 : ℕ) ^ (2 * j) = 1024 ^ j := by
    rw [pow_mul]
    norm_num
  rw [h32]
  omega

end OMA.Q2_oeis_a388425_R1_H2_R2_H1

theorem OMA.solution : OMA.R_oeis_a388425_R1_H2_R2.H1 :=
  OMA.Q2_oeis_a388425_R1_H2_R2_H1.closed_form
