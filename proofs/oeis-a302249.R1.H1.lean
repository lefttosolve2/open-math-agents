import OMAReductions.R_oeis_a302249_R1
import Mathlib

/-!
# Proof of `oeis-a302249.R1.H1`

The Gaussian divisor count `gdiv k` is computed for every `k ≤ 200` by a fast double loop that
is proved equal to the definition, and checked against a table in the kernel. The table shows
that the records below `200` are `1, 2, 4, 6, 8, 10, 20, 30, 40, 60, 100, 120, 180` and that
`200` is the next one, so the 14th record is `200` and `a 14 = gdiv 200 = 63`.
-/

namespace OMA.A302249R1H1

open OMA.S_oeis_a302249

def cntY (n x : ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => cntY n x m +
      (if (n * x) % (x * x + m * m) == 0 && (n * m) % (x * x + m * m) == 0 then 1 else 0)

def cntX (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | x + 1 => cntX n x + cntY n (x + 1) (n + 1)

lemma cond_eq (n x m : ℕ) :
    ((n * x) % (x * x + m * m) == 0 && (n * m) % (x * x + m * m) == 0)
      = decide ((x ^ 2 + m ^ 2) ∣ n * x ∧ (x ^ 2 + m ^ 2) ∣ n * m) := by
  rw [Bool.eq_iff_iff]
  simp [Nat.dvd_iff_mod_eq_zero, sq]

lemma cntY_eq (n x m : ℕ) : cntY n x m =
    ((Finset.range m).filter (fun y => (x ^ 2 + y ^ 2) ∣ n * x ∧ (x ^ 2 + y ^ 2) ∣ n * y)).card := by
  induction m with
  | zero => simp [cntY]
  | succ m ih =>
    rw [cntY, ih, cond_eq, Finset.range_add_one, Finset.filter_insert]
    by_cases h : (x ^ 2 + m ^ 2) ∣ n * x ∧ (x ^ 2 + m ^ 2) ∣ n * m
    · rw [if_pos h, Finset.card_insert_of_notMem (by simp)]
      simp [h]
    · rw [if_neg h]
      simp [h]

lemma cntX_eq (n X : ℕ) : cntX n X = ∑ x ∈ Finset.Icc 1 X,
    ((Finset.range (n + 1)).filter
      (fun y => (x ^ 2 + y ^ 2) ∣ n * x ∧ (x ^ 2 + y ^ 2) ∣ n * y)).card := by
  induction X with
  | zero => simp [cntX]
  | succ X ih =>
    rw [cntX, ih, Finset.sum_Icc_succ_top (by omega), cntY_eq]

lemma gdiv_eq (n : ℕ) : gdiv n = cntX n n := by
  rw [cntX_eq, gdiv, Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Finset.card_filter]

def T : List ℕ := [0, 1, 3, 2, 5, 4, 6, 2, 7, 3, 12, 2, 10, 4, 6, 8, 9, 4, 9, 2, 20, 4, 6, 2, 14, 9, 12, 4, 10, 4, 24, 2, 11, 4, 12, 8, 15, 4, 6, 8, 28, 4, 12, 2, 10, 12, 6, 2, 18, 3, 27, 8, 20, 4, 12, 8, 14, 4, 12, 2, 40, 4, 6, 6, 13, 16, 12, 2, 20, 4, 24, 2, 21, 4, 12, 18, 10, 4, 24, 2, 36, 5, 12, 2, 20, 16, 6, 8, 14, 4, 36, 8, 10, 4, 6, 8, 22, 4, 9, 6, 45, 4, 24, 2, 28, 16, 12, 2, 20, 4, 24, 8, 18, 4, 12, 8, 20, 12, 6, 8, 56, 3, 12, 8, 10, 16, 18, 2, 15, 4, 48, 2, 20, 4, 6, 16, 28, 4, 12, 2, 40, 4, 6, 8, 27, 16, 12, 6, 20, 4, 54, 2, 14, 12, 12, 8, 40, 4, 6, 8, 44, 4, 15, 2, 20, 16, 6, 2, 28, 9, 48, 6, 10, 4, 24, 18, 18, 4, 12, 2, 60, 4, 24, 8, 14, 16, 12, 8, 10, 8, 24, 2, 26, 4, 12, 32, 15, 4, 18, 2, 63]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tab : ∀ k < 201, cntX k k = T.getD k 0 := by decide +kernel

def IsRecT (m : ℕ) : Prop := 0 < m ∧ ∀ k < m, 0 < k → T.getD k 0 < T.getD m 0

instance : DecidablePred IsRecT := fun m => by unfold IsRecT; infer_instance

lemma hg (k : ℕ) (hk : k ≤ 200) : gdiv k = T.getD k 0 := by
  rw [gdiv_eq]; exact tab k (by omega)

lemma isRec_iff (m : ℕ) (hm : m ≤ 200) : IsRec m ↔ IsRecT m := by
  unfold IsRec IsRecT
  constructor
  · rintro ⟨h0, h⟩
    refine ⟨h0, fun k hk hk0 => ?_⟩
    have := h k hk0 hk
    rwa [hg k (by omega), hg m hm] at this
  · rintro ⟨h0, h⟩
    refine ⟨h0, fun k hk0 hk => ?_⟩
    rw [hg k (by omega), hg m hm]
    exact h k hk hk0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma countT : ((Finset.range 200).filter IsRecT).card = 13 := by decide +kernel

set_option maxRecDepth 100000 in
lemma rec200 : IsRecT 200 := by decide +kernel

end OMA.A302249R1H1

open OMA.S_oeis_a302249 OMA.A302249R1H1 in
theorem OMA.solution : OMA.R_oeis_a302249_R1.H1 := by
  classical
  have hrec : IsRec 200 := (isRec_iff 200 le_rfl).2 rec200
  have hcount : Nat.count IsRec 200 = 13 := by
    rw [Nat.count_eq_card_filter_range]
    rw [← countT]
    congr 1
    refine Finset.filter_congr (fun m hm => ?_)
    exact isRec_iff m (by simp at hm; omega)
  have hnth : Nat.nth IsRec 13 = 200 := by
    rw [← hcount]
    exact Nat.nth_count hrec
  show gdiv (A279254 14) = 63
  rw [A279254, show 14 - 1 = 13 from rfl, hnth, hg 200 le_rfl]
  rfl
