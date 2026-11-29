import OMAStatements.S_oeis_a350636
import Mathlib.Combinatorics.Enumerative.Partition.Basic
import Mathlib.Data.Multiset.Sort
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Proof of A350636: Andrews's strict inequality for basis partitions

We prove that for all n > 3, the number of basis partitions of n is strictly
less than the number of 3-regular partitions of n (partitions into parts not
divisible by 3).

Outline:
1. Durfee-square encoding of basis partitions into pairs (d, f : Fin d -> Int)
   with d^2 + sum (i + 1) * |f i| = n, giving basisCount n <= B n and
   monotonicity B n <= B (n + 1).
2. Divisor-sum recurrence n * threeRegularCount n = sum sigma*(k) * threeRegularCount (n - k)
   and strong-induction lower bound on threeRegularCount n.
3. Generating-function saddle-point upper bound on B n for n >= 16000.
4. Exact Kronecker-packed kernel verification for 4 <= n < 16000.
-/

namespace OMA.P_oeis_a350636

open OMA.S_oeis_a350636
open scoped BigOperators

section DurfeeBasis

lemma filter_range_antitone {n : ℕ} (p : ℕ → Bool)
    (hp : ∀ i j, i ≤ j → j < n → p j = true → p i = true) :
    (List.range n).filter p = List.range ((List.range n).filter p).length := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.filter_cons, List.filter_nil]
    cases hpn : p n with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil]
      exact ih (fun i j hij hj => hp i j hij (Nat.lt_succ_of_lt hj))
    | true =>
      simp only [↓reduceIte]
      have hall : ∀ i ∈ List.range n, p i = true := by
        intro i hi
        rw [List.mem_range] at hi
        exact hp i n (Nat.le_of_lt hi) (Nat.lt_succ_self n) hpn
      have hflt : (List.range n).filter p = List.range n := List.filter_eq_self.mpr hall
      rw [hflt, ← List.range_succ, List.length_range]

lemma getD_antitone_of_pairwise_ge {l : List ℕ} (hl : l.Pairwise (· ≥ ·))
    {i j : ℕ} (hij : i ≤ j) : l[j]?.getD 0 ≤ l[i]?.getD 0 := by
  by_cases hj : j < l.length
  · have hi : i < l.length := lt_of_le_of_lt hij hj
    rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj]
    simp only [Option.getD_some]
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact List.pairwise_iff_getElem.mp hl i j hi hj hlt
  · rw [List.getElem?_eq_none (Nat.le_of_not_lt hj)]
    simp

lemma sort_reverse_eq_of_pairwise_ge {l : List ℕ} (hl : l.Pairwise (· ≥ ·)) :
    (l : Multiset ℕ).sort.reverse = l := by
  have hrev : l.reverse.Pairwise (· ≤ ·) := List.pairwise_reverse.mpr hl
  have hperm : (l : Multiset ℕ).sort.Perm l.reverse := by
    have h1 : ((l : Multiset ℕ).sort : Multiset ℕ) = (l.reverse : Multiset ℕ) := by
      rw [Multiset.sort_eq, Multiset.coe_reverse]
    exact Multiset.coe_eq_coe.mp h1
  have heq : (l : Multiset ℕ).sort = l.reverse :=
    hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2)
      (Multiset.pairwise_sort _ _) hrev
  rw [heq, List.reverse_reverse]

def durfeeSize (rows : List ℕ) : ℕ :=
  ((List.range rows.length).filter fun i => decide (i < rows[i]?.getD 0)).length

def colLen (rows : List ℕ) (i : ℕ) : ℕ :=
  (rows.filter fun row => decide (i < row)).length

lemma diagonal_eq_range_durfee {rows : List ℕ} (hrows : rows.Pairwise (· ≥ ·)) :
    (List.range rows.length).filter (fun i => decide (i < rows[i]?.getD 0)) =
      List.range (durfeeSize rows) := by
  apply filter_range_antitone
  intro i j hij hj hjp
  simp only [decide_eq_true_eq] at hjp ⊢
  exact lt_of_le_of_lt hij (lt_of_lt_of_le hjp (getD_antitone_of_pairwise_ge hrows hij))

lemma durfee_le_length {rows : List ℕ} : durfeeSize rows ≤ rows.length := by
  unfold durfeeSize
  calc ((List.range rows.length).filter _).length
      ≤ (List.range rows.length).length := List.length_filter_le _ _
    _ = rows.length := List.length_range

lemma durfee_le_row {rows : List ℕ} (hrows : rows.Pairwise (· ≥ ·))
    {i : ℕ} (hi : i < durfeeSize rows) : durfeeSize rows ≤ rows[i]?.getD 0 := by
  have hd_pos : 0 < durfeeSize rows := lt_of_le_of_lt (Nat.zero_le _) hi
  have hmem : durfeeSize rows - 1 ∈
      (List.range rows.length).filter (fun k => decide (k < rows[k]?.getD 0)) := by
    rw [diagonal_eq_range_durfee hrows, List.mem_range]
    omega
  rw [List.mem_filter, decide_eq_true_eq] at hmem
  have hle : rows[durfeeSize rows - 1]?.getD 0 ≤ rows[i]?.getD 0 :=
    getD_antitone_of_pairwise_ge hrows (by omega)
  omega

lemma row_le_durfee {rows : List ℕ} (hrows : rows.Pairwise (· ≥ ·))
    {i : ℕ} (hi : durfeeSize rows ≤ i) : rows[i]?.getD 0 ≤ durfeeSize rows := by
  by_cases hd : durfeeSize rows < rows.length
  · have hnot : durfeeSize rows ∉
        (List.range rows.length).filter (fun k => decide (k < rows[k]?.getD 0)) := by
      rw [diagonal_eq_range_durfee hrows, List.mem_range]
      exact lt_irrefl _
    rw [List.mem_filter, List.mem_range, decide_eq_true_eq] at hnot
    have hle_d : rows[durfeeSize rows]?.getD 0 ≤ durfeeSize rows := by
      by_contra hlt
      exact hnot ⟨hd, Nat.lt_of_not_ge hlt⟩
    exact le_trans (getD_antitone_of_pairwise_ge hrows hi) hle_d
  · have hi' : rows.length ≤ i := le_trans (Nat.le_of_not_lt hd) hi
    rw [List.getElem?_eq_none hi']
    simp

lemma colLen_eq_sum (rows : List ℕ) (i : ℕ) :
    colLen rows i = ∑ j ∈ Finset.range rows.length, if i < rows[j]?.getD 0 then 1 else 0 := by
  unfold colLen
  induction rows with
  | nil => simp
  | cons x xs ih =>
    simp only [List.filter_cons, List.length_cons, Finset.sum_range_succ']
    simp only [List.getElem?_cons_zero, Option.getD_some, List.getElem?_cons_succ]
    rw [← ih]
    by_cases hx : i < x <;> simp [hx, add_comm]

lemma durfee_le_colLen {rows : List ℕ} (hrows : rows.Pairwise (· ≥ ·))
    {i : ℕ} (hi : i < durfeeSize rows) : durfeeSize rows ≤ colLen rows i := by
  rw [colLen_eq_sum]
  have hsub : Finset.range (durfeeSize rows) ⊆ Finset.range rows.length :=
    Finset.range_mono durfee_le_length
  calc durfeeSize rows
      = ∑ _j ∈ Finset.range (durfeeSize rows), 1 := by simp
    _ ≤ ∑ j ∈ Finset.range (durfeeSize rows), if i < rows[j]?.getD 0 then 1 else 0 := by
        apply Finset.sum_le_sum
        intro j hj
        rw [Finset.mem_range] at hj
        have hlt : i < rows[j]?.getD 0 := lt_of_lt_of_le hi (durfee_le_row hrows hj)
        simp [hlt]
    _ ≤ ∑ j ∈ Finset.range rows.length, if i < rows[j]?.getD 0 then 1 else 0 := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hsub
        intro _ _ _; positivity

lemma colLen_antitone (rows : List ℕ) {i j : ℕ} (hij : i ≤ j) :
    colLen rows j ≤ colLen rows i := by
  rw [colLen_eq_sum, colLen_eq_sum]
  apply Finset.sum_le_sum
  intro k _
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (lt_of_le_of_lt hij h1) h2
  · exact Nat.zero_le 1
  · exact le_rfl

lemma list_sum_eq_sum_getD (l : List ℕ) :
    l.sum = ∑ j ∈ Finset.range l.length, l[j]?.getD 0 := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.sum_cons, List.length_cons, Finset.sum_range_succ',
      List.getElem?_cons_zero, Option.getD_some, List.getElem?_cons_succ]
    rw [ih, add_comm]

lemma durfee_sum_eq {rows : List ℕ} (hrows : rows.Pairwise (· ≥ ·)) :
    let d := durfeeSize rows
    d * d + ∑ i : Fin d, ((rows[i.1]?.getD 0 - d) + (colLen rows i.1 - d)) = rows.sum := by
  intro d
  rw [list_sum_eq_sum_getD]
  have hd_le : d ≤ rows.length := durfee_le_length
  have hsplit : ∑ j ∈ Finset.range rows.length, rows[j]?.getD 0 =
      (∑ j ∈ Finset.range d, rows[j]?.getD 0) +
      (∑ j ∈ Finset.Ico d rows.length, rows[j]?.getD 0) := by
    rw [← Finset.sum_range_add_sum_Ico _ hd_le]
  rw [hsplit]
  have htop : ∑ j ∈ Finset.range d, rows[j]?.getD 0 =
      d * d + ∑ i : Fin d, (rows[i.1]?.getD 0 - d) := by
    rw [Fin.sum_univ_eq_sum_range (fun i => rows[i]?.getD 0 - d)]
    have h1 : ∀ j ∈ Finset.range d, rows[j]?.getD 0 = d + (rows[j]?.getD 0 - d) := by
      intro j hj
      rw [Finset.mem_range] at hj
      have := durfee_le_row hrows hj
      omega
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
    simp
  have hbot : ∑ j ∈ Finset.Ico d rows.length, rows[j]?.getD 0 =
      ∑ i : Fin d, (colLen rows i.1 - d) := by
    have hcell : ∀ j ∈ Finset.Ico d rows.length,
        rows[j]?.getD 0 = ∑ i ∈ Finset.range d, if i < rows[j]?.getD 0 then 1 else 0 := by
      intro j hj
      rw [Finset.mem_Ico] at hj
      have hle : rows[j]?.getD 0 ≤ d := row_le_durfee hrows hj.1
      rw [Finset.sum_boole]
      have hflt : (Finset.range d).filter (fun i => i < rows[j]?.getD 0) =
          Finset.range (rows[j]?.getD 0) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_range]
        exact ⟨fun h => h.2, fun h => ⟨lt_of_lt_of_le h hle, h⟩⟩
      simp [hflt]
    rw [Finset.sum_congr rfl hcell, Finset.sum_comm]
    rw [Fin.sum_univ_eq_sum_range (fun i => colLen rows i - d)]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    rw [colLen_eq_sum, ← Finset.sum_range_add_sum_Ico _ hd_le]
    have hfirst : ∑ j ∈ Finset.range d, (if i < rows[j]?.getD 0 then 1 else 0) = d := by
      have h1 : ∀ j ∈ Finset.range d, (if i < rows[j]?.getD 0 then 1 else 0) = 1 := by
        intro j hj
        rw [Finset.mem_range] at hj
        simp [lt_of_lt_of_le hi (durfee_le_row hrows hj)]
      rw [Finset.sum_congr rfl h1]
      simp
    rw [hfirst]
    omega
  rw [htop, hbot, Finset.sum_add_distrib]
  omega

/-- Reconstruct a descending list of positive row lengths from Durfee size `d`
    and antitone row/column excesses `r, c : Fin d → ℕ`. -/
def rowsOf (d : ℕ) (r c : Fin d → ℕ) : List ℕ :=
  let above := (List.finRange d).map (fun i => d + r i)
  let c0 := if h : 0 < d then c ⟨0, h⟩ else 0
  let below := (List.range c0).map (fun j => ((List.finRange d).filter (fun i => decide (j < c i))).length)
  above ++ below

lemma rowsOf_pos {d : ℕ} {r c : Fin d → ℕ} :
    ∀ x ∈ rowsOf d r c, 0 < x := by
  intro x hx
  unfold rowsOf at hx
  rw [List.mem_append] at hx
  rcases hx with ha | hb
  · rw [List.mem_map] at ha
    rcases ha with ⟨i, _, rfl⟩
    have := i.isLt
    omega
  · rw [List.mem_map] at hb
    rcases hb with ⟨j, hj, rfl⟩
    rw [List.mem_range] at hj
    split_ifs at hj with hd
    · have h0 : ⟨0, hd⟩ ∈ (List.finRange d).filter (fun i => decide (j < c i)) := by
        rw [List.mem_filter]
        exact ⟨List.mem_finRange _, decide_eq_true hj⟩
      exact List.length_pos_of_mem h0
    · omega

lemma rowsOf_pairwise_ge {d : ℕ} {r c : Fin d → ℕ} (hr : Antitone r) :
    (rowsOf d r c).Pairwise (· ≥ ·) := by
  unfold rowsOf
  rw [List.pairwise_append]
  refine ⟨?_, ?_, ?_⟩
  · rw [List.pairwise_map]
    refine (List.pairwise_lt_finRange d).imp ?_
    intro i j hij
    exact Nat.add_le_add_left (hr (le_of_lt hij)) d
  · rw [List.pairwise_map]
    refine (List.pairwise_lt_range).imp ?_
    intro j₁ j₂ hlt
    have hnd2 : ((List.finRange d).filter (fun i => decide (j₂ < c i))).Nodup :=
      (List.nodup_finRange d).filter _
    have hnd1 : ((List.finRange d).filter (fun i => decide (j₁ < c i))).Nodup :=
      (List.nodup_finRange d).filter _
    have hcard : ((List.finRange d).filter (fun i => decide (j₂ < c i))).toFinset.card ≤
        ((List.finRange d).filter (fun i => decide (j₁ < c i))).toFinset.card := by
      apply Finset.card_le_card
      intro i hi
      rw [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hi ⊢
      exact ⟨hi.1, lt_trans hlt hi.2⟩
    rw [List.toFinset_card_of_nodup hnd2, List.toFinset_card_of_nodup hnd1] at hcard
    exact hcard
  · intro a ha b hb
    rw [List.mem_map] at ha hb
    rcases ha with ⟨i, _, rfl⟩
    rcases hb with ⟨j, _, rfl⟩
    have hle : ((List.finRange d).filter (fun k => decide (j < c k))).length ≤ d := by
      calc _ ≤ (List.finRange d).length := List.length_filter_le _ _
        _ = d := List.length_finRange
    omega

lemma rowsOf_getD_lt {d : ℕ} {r c : Fin d → ℕ} {i : ℕ} (hi : i < d) :
    (rowsOf d r c)[i]?.getD 0 = d + r ⟨i, hi⟩ := by
  unfold rowsOf
  have hlen : ((List.finRange d).map (fun k => d + r k)).length = d := by simp
  rw [List.getElem?_append_left (by omega)]
  rw [List.getElem?_map, List.getElem?_eq_getElem (by simpa using hi)]
  simp

lemma rowsOf_durfee {d : ℕ} {r c : Fin d → ℕ} :
    durfeeSize (rowsOf d r c) = d := by
  have hlen : d ≤ (rowsOf d r c).length := by
    unfold rowsOf; simp
  have hflt : (List.range (rowsOf d r c).length).filter
      (fun i => decide (i < (rowsOf d r c)[i]?.getD 0)) = List.range d := by
    have h1 : (List.range (rowsOf d r c).length).filter
        (fun i => decide (i < (rowsOf d r c)[i]?.getD 0)) =
        (List.range d ++ (List.range ((rowsOf d r c).length - d)).map (d + ·)).filter
        (fun i => decide (i < (rowsOf d r c)[i]?.getD 0)) := by
      congr 1
      have := @List.range_add d ((rowsOf d r c).length - d)
      rw [Nat.add_sub_cancel' hlen] at this
      exact this
    rw [h1, List.filter_append]
    have hleft : (List.range d).filter (fun i => decide (i < (rowsOf d r c)[i]?.getD 0)) =
        List.range d := by
      apply List.filter_eq_self.mpr
      intro i hi
      rw [List.mem_range] at hi
      rw [decide_eq_true_eq, rowsOf_getD_lt hi]
      omega
    have hright : ((List.range ((rowsOf d r c).length - d)).map (d + ·)).filter
        (fun i => decide (i < (rowsOf d r c)[i]?.getD 0)) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro i hi
      rw [List.mem_map] at hi
      rcases hi with ⟨k, hk, rfl⟩
      rw [decide_eq_true_eq]
      have hle : (rowsOf d r c)[d + k]?.getD 0 ≤ d := by
        unfold rowsOf
        have ha : ((List.finRange d).map (fun m => d + r m)).length = d := by simp
        rw [List.getElem?_append_right (by omega), ha, Nat.add_sub_cancel_left]
        by_cases hk' : k < (List.range (if h : 0 < d then c ⟨0, h⟩ else 0)).length
        · rw [List.getElem?_map, List.getElem?_range (by simpa using hk')]
          simp only [Option.map_some, Option.getD_some]
          calc ((List.finRange d).filter _).length ≤ (List.finRange d).length :=
                List.length_filter_le _ _
            _ = d := List.length_finRange
        · rw [List.getElem?_eq_none (by simpa using Nat.le_of_not_lt hk')]
          simp
      omega
    rw [hleft, hright, List.append_nil]
  unfold durfeeSize
  rw [hflt, List.length_range]

lemma rowsOf_colLen {d : ℕ} {r c : Fin d → ℕ} (hc : Antitone c) (i : Fin d) :
    colLen (rowsOf d r c) i.1 = d + c i := by
  unfold colLen rowsOf
  rw [List.filter_append, List.length_append]
  have ha : (((List.finRange d).map (fun k => d + r k)).filter
      (fun row => decide (i.1 < row))).length = d := by
    have h1 : ((List.finRange d).map (fun k => d + r k)).filter
        (fun row => decide (i.1 < row)) = (List.finRange d).map (fun k => d + r k) := by
      apply List.filter_eq_self.mpr
      intro x hx
      rw [List.mem_map] at hx
      rcases hx with ⟨k, _, rfl⟩
      rw [decide_eq_true_eq]
      have := i.isLt
      omega
    rw [h1]; simp
  rw [ha]
  congr 1
  have hd : 0 < d := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  simp only [hd, dite_true]
  have hci_le : c i ≤ c ⟨0, hd⟩ := hc (Nat.zero_le i.1)
  rw [List.filter_map, List.length_map]
  have hpred : ∀ j, decide (i.1 < ((List.finRange d).filter (fun k => decide (j < c k))).length) =
      decide (j < c i) := by
    intro j
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    constructor
    · intro hlt
      by_contra hge
      have hge' : c i ≤ j := Nat.le_of_not_lt hge
      have hnd : (((List.finRange d).filter (fun k => decide (j < c k))).map Fin.val).Nodup :=
        ((List.nodup_finRange d).filter _).map Fin.val_injective
      have hcard : (((List.finRange d).filter (fun k => decide (j < c k))).map Fin.val).toFinset.card ≤
          (List.range i.1).toFinset.card := by
        apply Finset.card_le_card
        intro x hx
        rw [List.mem_toFinset, List.mem_map] at hx
        rcases hx with ⟨k, hk, rfl⟩
        rw [List.mem_filter, decide_eq_true_eq] at hk
        rw [List.mem_toFinset, List.mem_range]
        by_contra hki
        have : c k ≤ c i := hc (Nat.le_of_not_lt hki)
        omega
      simp only [List.toFinset_card_of_nodup hnd, List.toFinset_card_of_nodup List.nodup_range,
        List.length_map, List.length_range] at hcard
      omega
    · intro hj
      have hnd2 : (((List.finRange d).filter (fun k => decide (j < c k))).map Fin.val).Nodup :=
        ((List.nodup_finRange d).filter _).map Fin.val_injective
      have hcard : (List.range (i.1 + 1)).toFinset.card ≤
          (((List.finRange d).filter (fun k => decide (j < c k))).map Fin.val).toFinset.card := by
        apply Finset.card_le_card
        intro x hx
        rw [List.mem_toFinset, List.mem_range] at hx
        rw [List.mem_toFinset, List.mem_map]
        refine ⟨⟨x, lt_of_le_of_lt (Nat.le_of_lt_succ hx) i.isLt⟩, ?_, rfl⟩
        rw [List.mem_filter, decide_eq_true_eq]
        exact ⟨List.mem_finRange _, lt_of_lt_of_le hj (hc (Nat.le_of_lt_succ hx))⟩
      simp only [List.toFinset_card_of_nodup List.nodup_range, List.toFinset_card_of_nodup hnd2,
        List.length_range, List.length_map] at hcard
      omega
  have hflt : (List.range (c ⟨0, hd⟩)).filter
      ((fun row => decide (i.1 < row)) ∘
        fun j => ((List.finRange d).filter (fun k => decide (j < c k))).length) =
      List.range (c i) := by
    have hcongr : (List.range (c ⟨0, hd⟩)).filter
        ((fun row => decide (i.1 < row)) ∘
          fun j => ((List.finRange d).filter (fun k => decide (j < c k))).length) =
        (List.range (c ⟨0, hd⟩)).filter (fun j => decide (j < c i)) := by
      apply List.filter_congr
      intro j _
      exact hpred j
    rw [hcongr]
    have hsplit : List.range (c ⟨0, hd⟩) =
        List.range (c i) ++ (List.range (c ⟨0, hd⟩ - c i)).map (c i + ·) := by
      have := @List.range_add (c i) (c ⟨0, hd⟩ - c i)
      rw [Nat.add_sub_cancel' hci_le] at this
      exact this
    rw [hsplit, List.filter_append]
    have h1 : (List.range (c i)).filter (fun j => decide (j < c i)) = List.range (c i) := by
      apply List.filter_eq_self.mpr
      intro j hj; rw [List.mem_range] at hj; simp [hj]
    have h2 : ((List.range (c ⟨0, hd⟩ - c i)).map (c i + ·)).filter
        (fun j => decide (j < c i)) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro j hj; rw [List.mem_map] at hj; rcases hj with ⟨k, _, rfl⟩; simp
    rw [h1, h2, List.append_nil]
  rw [hflt, List.length_range]

/-- Build a `Nat.Partition` from Durfee size `d` and antitone excesses `r, c : Fin d → ℕ`. -/
def partitionOf (d : ℕ) (r c : Fin d → ℕ) (hr : Antitone r) (hc : Antitone c) :
    Nat.Partition (d * d + ∑ i : Fin d, (r i + c i)) where
  parts := (rowsOf d r c : Multiset ℕ)
  parts_pos := by
    intro x hx
    exact rowsOf_pos x hx
  parts_sum := by
    rw [Multiset.sum_coe]
    have hsum := durfee_sum_eq (rowsOf_pairwise_ge hr (c := c))
    rw [rowsOf_durfee] at hsum
    rw [← hsum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [rowsOf_getD_lt i.isLt, rowsOf_colLen hc i]
    simp only [Fin.eta]
    omega

lemma successiveRanks_partitionOf {d : ℕ} {r c : Fin d → ℕ}
    (hr : Antitone r) (hc : Antitone c) :
    successiveRanks (partitionOf d r c hr hc) =
      (List.range d).map (fun i =>
        if h : i < d then (r ⟨i, h⟩ : ℤ) - (c ⟨i, h⟩ : ℤ) else 0) := by
  unfold successiveRanks partitionOf
  dsimp only
  rw [sort_reverse_eq_of_pairwise_ge (rowsOf_pairwise_ge hr (c := c))]
  have hdiag := diagonal_eq_range_durfee (rowsOf_pairwise_ge hr (c := c))
  rw [rowsOf_durfee] at hdiag
  rw [hdiag]
  apply List.map_congr_left
  intro i hi
  rw [List.mem_range] at hi
  simp only [hi, dite_true]
  rw [rowsOf_getD_lt hi]
  have hcol : ((rowsOf d r c).filter (fun row => decide (i < row))).length =
      d + c ⟨i, hi⟩ := rowsOf_colLen hc ⟨i, hi⟩
  rw [hcol]
  push_cast
  ring

lemma successiveRanks_eq_excess {n : ℕ} (P : Nat.Partition n) :
    let rows := P.parts.sort.reverse
    let d := durfeeSize rows
    successiveRanks P = (List.range d).map (fun i =>
      (((rows[i]?.getD 0 - d : ℕ) : ℤ)) - (((colLen rows i - d : ℕ) : ℤ))) := by
  intro rows d
  have hpw : rows.Pairwise (· ≥ ·) := List.pairwise_reverse.mpr (Multiset.pairwise_sort _ _)
  unfold successiveRanks
  dsimp only
  change ((List.range rows.length).filter (fun i => decide (i < rows[i]?.getD 0))).map
      (fun i => ((rows[i]?.getD 0 : ℕ) : ℤ) - ((colLen rows i : ℕ) : ℤ)) = _
  rw [diagonal_eq_range_durfee hpw]
  apply List.map_congr_left
  intro i hi
  rw [List.mem_range] at hi
  have hr := durfee_le_row hpw hi
  have hc := durfee_le_colLen hpw hi
  omega

/-- Necessary Atkin-Andrews condition for a basis partition. -/
lemma isBasis_necessary {n : ℕ} {P : Nat.Partition n} (hP : IsBasis P) :
    let rows := P.parts.sort.reverse
    let d := durfeeSize rows
    let r : Fin d → ℕ := fun i => rows[i.1]?.getD 0 - d
    let c : Fin d → ℕ := fun i => colLen rows i.1 - d
    (∀ h : 0 < d, r ⟨d - 1, by omega⟩ = 0 ∨ c ⟨d - 1, by omega⟩ = 0) ∧
    (∀ i : Fin d, ∀ hi : i.1 + 1 < d,
      r i = r ⟨i.1 + 1, hi⟩ ∨ c i = c ⟨i.1 + 1, hi⟩) := by
  intro rows d r c
  have hpw : rows.Pairwise (· ≥ ·) := List.pairwise_reverse.mpr (Multiset.pairwise_sort _ _)
  have hr_anti : Antitone r := by
    intro i j hij
    exact Nat.sub_le_sub_right (getD_antitone_of_pairwise_ge hpw hij) d
  have hc_anti : Antitone c := by
    intro i j hij
    exact Nat.sub_le_sub_right (colLen_antitone rows hij) d
  have hsum : d * d + ∑ i : Fin d, (r i + c i) = n := by
    have h1 := durfee_sum_eq hpw
    have h2 : rows.sum = n := by
      have : (rows : Multiset ℕ) = P.parts := by
        simp [rows, Multiset.coe_reverse, Multiset.sort_eq]
      rw [← Multiset.sum_coe, this, P.parts_sum]
    rw [h2] at h1
    exact h1
  constructor
  · intro hd
    by_contra hboth
    push Not at hboth
    have hr_pos : ∀ i : Fin d, 0 < r i := fun i =>
      lt_of_lt_of_le (Nat.pos_of_ne_zero hboth.1) (hr_anti (by show i.1 ≤ d - 1; omega))
    have hc_pos : ∀ i : Fin d, 0 < c i := fun i =>
      lt_of_lt_of_le (Nat.pos_of_ne_zero hboth.2) (hc_anti (by show i.1 ≤ d - 1; omega))
    let r' : Fin d → ℕ := fun i => r i - 1
    let c' : Fin d → ℕ := fun i => c i - 1
    have hr' : Antitone r' := fun i j hij => Nat.sub_le_sub_right (hr_anti hij) 1
    have hc' : Antitone c' := fun i j hij => Nat.sub_le_sub_right (hc_anti hij) 1
    let m := d * d + ∑ i : Fin d, (r' i + c' i)
    have hm_lt : m < n := by
      rw [← hsum]
      apply Nat.add_lt_add_left
      apply Finset.sum_lt_sum
      · intro i _; have := hr_pos i; have := hc_pos i; dsimp only [r', c']; omega
      · refine ⟨⟨0, hd⟩, Finset.mem_univ _, ?_⟩
        have := hr_pos ⟨0, hd⟩; have := hc_pos ⟨0, hd⟩; dsimp only [r', c']; omega
    have hsr : successiveRanks (partitionOf d r' c' hr' hc') = successiveRanks P := by
      rw [successiveRanks_partitionOf hr' hc', successiveRanks_eq_excess P]
      apply List.map_congr_left
      intro i hi
      rw [List.mem_range] at hi
      simp only [hi, dite_true]
      have h1 := hr_pos ⟨i, hi⟩
      have h2 := hc_pos ⟨i, hi⟩
      change ((r ⟨i, hi⟩ - 1 : ℕ) : ℤ) - ((c ⟨i, hi⟩ - 1 : ℕ) : ℤ) =
        ((r ⟨i, hi⟩ : ℕ) : ℤ) - ((c ⟨i, hi⟩ : ℕ) : ℤ)
      omega
    exact hP m hm_lt (partitionOf d r' c' hr' hc') hsr
  · intro i hi
    by_contra hboth
    push Not at hboth
    have hr_gt : r ⟨i.1 + 1, hi⟩ < r i :=
      lt_of_le_of_ne (hr_anti (by show i.1 ≤ i.1 + 1; omega)) (Ne.symm hboth.1)
    have hc_gt : c ⟨i.1 + 1, hi⟩ < c i :=
      lt_of_le_of_ne (hc_anti (by show i.1 ≤ i.1 + 1; omega)) (Ne.symm hboth.2)
    let r' : Fin d → ℕ := fun j => if j.1 ≤ i.1 then r j - 1 else r j
    let c' : Fin d → ℕ := fun j => if j.1 ≤ i.1 then c j - 1 else c j
    have hr' : Antitone r' := by
      intro a b hab
      dsimp only [r']
      by_cases ha : a.1 ≤ i.1 <;> by_cases hb : b.1 ≤ i.1
      · simp only [ha, hb, ↓reduceIte]
        exact Nat.sub_le_sub_right (hr_anti hab) 1
      · simp only [ha, hb, ↓reduceIte]
        have h1 : r b ≤ r ⟨i.1 + 1, hi⟩ := hr_anti (by show i.1 + 1 ≤ b.1; omega)
        have h2 : r i ≤ r a := hr_anti (by show a.1 ≤ i.1; exact ha)
        omega
      · exfalso; have : a.1 ≤ b.1 := hab; omega
      · simp only [ha, hb, ↓reduceIte]
        exact hr_anti hab
    have hc' : Antitone c' := by
      intro a b hab
      dsimp only [c']
      by_cases ha : a.1 ≤ i.1 <;> by_cases hb : b.1 ≤ i.1
      · simp only [ha, hb, ↓reduceIte]
        exact Nat.sub_le_sub_right (hc_anti hab) 1
      · simp only [ha, hb, ↓reduceIte]
        have h1 : c b ≤ c ⟨i.1 + 1, hi⟩ := hc_anti (by show i.1 + 1 ≤ b.1; omega)
        have h2 : c i ≤ c a := hc_anti (by show a.1 ≤ i.1; exact ha)
        omega
      · exfalso; have : a.1 ≤ b.1 := hab; omega
      · simp only [ha, hb, ↓reduceIte]
        exact hc_anti hab
    let m := d * d + ∑ j : Fin d, (r' j + c' j)
    have hm_lt : m < n := by
      rw [← hsum]
      apply Nat.add_lt_add_left
      apply Finset.sum_lt_sum
      · intro j _
        dsimp only [r', c']
        split_ifs <;> omega
      · refine ⟨i, Finset.mem_univ _, ?_⟩
        dsimp only [r', c']
        simp only [le_refl, ↓reduceIte]
        omega
    have hsr : successiveRanks (partitionOf d r' c' hr' hc') = successiveRanks P := by
      rw [successiveRanks_partitionOf hr' hc', successiveRanks_eq_excess P]
      apply List.map_congr_left
      intro j hj
      rw [List.mem_range] at hj
      simp only [hj, dite_true]
      change ((r' ⟨j, hj⟩ : ℕ) : ℤ) - ((c' ⟨j, hj⟩ : ℕ) : ℤ) =
        ((r ⟨j, hj⟩ : ℕ) : ℤ) - ((c ⟨j, hj⟩ : ℕ) : ℤ)
      dsimp only [r', c']
      split_ifs with hji
      · have h1 : 0 < r ⟨j, hj⟩ := lt_of_lt_of_le (lt_of_le_of_lt (Nat.zero_le _) hr_gt) (hr_anti hji)
        have h2 : 0 < c ⟨j, hj⟩ := lt_of_lt_of_le (lt_of_le_of_lt (Nat.zero_le _) hc_gt) (hc_anti hji)
        omega
      · rfl
    exact hP m hm_lt (partitionOf d r' c' hr' hc') hsr

/-- Weight of a Durfee-hook encoding `(d, f)` with `f : Fin d → ℤ`. -/
def hookWeight (d : ℕ) (f : Fin d → ℤ) : ℕ :=
  d * d + ∑ i : Fin d, (i.1 + 1) * (f i).natAbs

/-- The finite set of all hook encodings of weight `n`. -/
def basisEnc (n : ℕ) : Finset (Σ d : Fin (n + 1), Fin d.1 → Fin (2 * n + 1)) :=
  Finset.univ.filter fun p =>
    hookWeight p.1.1 (fun i => (p.2 i : ℤ) - n) = n

/-- Upper-bound count `B n = |basisEnc n|` (equals `basisCount n` by Atkin-Andrews). -/
def B (n : ℕ) : ℕ := (basisEnc n).card

lemma lt_getD_iff_lt_colLen {l : List ℕ} (hl : l.Pairwise (· ≥ ·)) (i j : ℕ) :
    i < l[j]?.getD 0 ↔ j < colLen l i := by
  rw [colLen_eq_sum]
  constructor
  · intro hij
    have hj_lt : j < l.length := by
      by_contra h
      rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at hij
      simp at hij
    have hsub : Finset.range (j + 1) ⊆ Finset.range l.length :=
      Finset.range_mono (Nat.succ_le_of_lt hj_lt)
    have hle : j + 1 ≤ ∑ k ∈ Finset.range l.length, if i < l[k]?.getD 0 then 1 else 0 := by
      calc j + 1 = ∑ _k ∈ Finset.range (j + 1), 1 := by simp
        _ ≤ ∑ k ∈ Finset.range (j + 1), if i < l[k]?.getD 0 then 1 else 0 := by
            apply Finset.sum_le_sum
            intro k hk
            rw [Finset.mem_range] at hk
            have := lt_of_lt_of_le hij (getD_antitone_of_pairwise_ge hl (Nat.le_of_lt_succ hk))
            simp [this]
        _ ≤ ∑ k ∈ Finset.range l.length, if i < l[k]?.getD 0 then 1 else 0 := by
            apply Finset.sum_le_sum_of_subset_of_nonneg hsub
            intro _ _ _; positivity
    omega
  · intro hj
    by_contra hnot
    have hle_j : l[j]?.getD 0 ≤ i := Nat.le_of_not_lt hnot
    have hsum_le : (∑ k ∈ Finset.range l.length, if i < l[k]?.getD 0 then 1 else 0) ≤ j := by
      calc (∑ k ∈ Finset.range l.length, if i < l[k]?.getD 0 then 1 else 0)
          = ∑ k ∈ (Finset.range l.length).filter (fun k => i < l[k]?.getD 0), 1 := by
              rw [Finset.sum_filter]
        _ ≤ ∑ _k ∈ Finset.range j, 1 := by
              apply Finset.sum_le_sum_of_subset_of_nonneg
              · intro k hk
                rw [Finset.mem_filter] at hk
                rw [Finset.mem_range]
                by_contra hge
                have := le_trans (getD_antitone_of_pairwise_ge hl (Nat.le_of_not_lt hge)) hle_j
                omega
              · intro _ _ _; positivity
        _ = j := by simp
    omega

lemma rows_eq_of_durfee_rc {rows₁ rows₂ : List ℕ}
    (h1 : rows₁.Pairwise (· ≥ ·)) (h2 : rows₂.Pairwise (· ≥ ·))
    (hpos1 : ∀ x ∈ rows₁, 0 < x) (hpos2 : ∀ x ∈ rows₂, 0 < x)
    (hd : durfeeSize rows₁ = durfeeSize rows₂)
    (hr : ∀ i < durfeeSize rows₁, rows₁[i]?.getD 0 = rows₂[i]?.getD 0)
    (hc : ∀ i < durfeeSize rows₁, colLen rows₁ i = colLen rows₂ i) :
    rows₁ = rows₂ := by
  have hget : ∀ j : ℕ, rows₁[j]?.getD 0 = rows₂[j]?.getD 0 := by
    intro j
    by_cases hj : j < durfeeSize rows₁
    · exact hr j hj
    · have hj1 : durfeeSize rows₁ ≤ j := Nat.le_of_not_lt hj
      have hj2 : durfeeSize rows₂ ≤ j := hd ▸ hj1
      have hle1 : rows₁[j]?.getD 0 ≤ durfeeSize rows₁ := row_le_durfee h1 hj1
      have hle2 : rows₂[j]?.getD 0 ≤ durfeeSize rows₁ := hd.symm ▸ row_le_durfee h2 hj2
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hi : rows₁[j]?.getD 0 < durfeeSize rows₁ := lt_of_lt_of_le hlt hle2
        have h1' : rows₁[j]?.getD 0 < rows₂[j]?.getD 0 := hlt
        rw [lt_getD_iff_lt_colLen h2, ← hc _ hi, ← lt_getD_iff_lt_colLen h1] at h1'
        exact lt_irrefl _ h1'
      · have hi : rows₂[j]?.getD 0 < durfeeSize rows₁ := lt_of_lt_of_le hgt hle1
        have h2' : rows₂[j]?.getD 0 < rows₁[j]?.getD 0 := hgt
        rw [lt_getD_iff_lt_colLen h1, hc _ hi, ← lt_getD_iff_lt_colLen h2] at h2'
        exact lt_irrefl _ h2'
  have hlen : rows₁.length = rows₂.length := by
    have hiff_len : ∀ (l : List ℕ), (∀ x ∈ l, 0 < x) → ∀ j : ℕ, j < l.length ↔ 0 < l[j]?.getD 0 := by
      intro l hpos j
      constructor
      · intro hj
        rw [List.getElem?_eq_getElem hj, Option.getD_some]
        exact hpos _ (List.getElem_mem hj)
      · intro h0
        by_contra hge
        rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at h0
        simp at h0
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : 0 < rows₂[rows₁.length]?.getD 0 := (hiff_len rows₂ hpos2 rows₁.length).mp hlt
      rw [← hget rows₁.length] at this
      exact (lt_irrefl rows₁.length) ((hiff_len rows₁ hpos1 rows₁.length).mpr this)
    · have : 0 < rows₁[rows₂.length]?.getD 0 := (hiff_len rows₁ hpos1 rows₂.length).mp hgt
      rw [hget rows₂.length] at this
      exact (lt_irrefl rows₂.length) ((hiff_len rows₂ hpos2 rows₂.length).mpr this)
  apply List.ext_getElem hlen
  intro j hj1 hj2
  have := hget j
  rw [List.getElem?_eq_getElem hj1, List.getElem?_eq_getElem hj2] at this
  simpa using this

/-- Summation by parts for antitone sequences `r : Fin d → ℕ`. -/
lemma sum_eq_sum_weighted_diffs {d : ℕ} (r : Fin d → ℕ) (hr : Antitone r) :
    ∑ i : Fin d, r i =
      ∑ i : Fin d, (i.1 + 1) * (if h : i.1 + 1 < d then r i - r ⟨i.1 + 1, h⟩ else r i) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte]
    have hstep : ∀ i : Fin d,
        (if h : (i.castSucc : Fin (d + 1)).1 + 1 < d + 1 then
          r i.castSucc - r ⟨(i.castSucc : Fin (d + 1)).1 + 1, h⟩ else r i.castSucc) =
        r i.castSucc - r i.succ := by
      intro i
      have hi : i.1 + 1 < d + 1 := Nat.succ_lt_succ i.isLt
      simp [hi, Fin.succ]
    have hrhs_congr : ∑ i : Fin d, ((i.castSucc : Fin (d + 1)).1 + 1) *
        (if h : (i.castSucc : Fin (d + 1)).1 + 1 < d + 1 then
          r i.castSucc - r ⟨(i.castSucc : Fin (d + 1)).1 + 1, h⟩ else r i.castSucc) =
        ∑ i : Fin d, (i.1 + 1) * (r i.castSucc - r i.succ) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hstep i, Fin.val_castSucc]
    rw [hrhs_congr]
    let r' : Fin d → ℕ := fun i => r i.castSucc - r (Fin.last d)
    have hr' : Antitone r' := fun a b hab =>
      Nat.sub_le_sub_right (hr (by show a.1 ≤ b.1; exact hab)) _
    have hih := ih r' hr'
    have hdiff : ∀ i : Fin d,
        (if h : i.1 + 1 < d then r' i - r' ⟨i.1 + 1, h⟩ else r' i) =
        r i.castSucc - r i.succ := by
      intro i
      dsimp only [r']
      split_ifs with h
      · have heq : (⟨i.1 + 1, h⟩ : Fin d).castSucc = i.succ := by
          ext; simp
        rw [heq]
        have h1 : r (Fin.last d) ≤ r i.succ :=
          hr (by show i.1 + 1 ≤ d; omega)
        have h2 : r i.succ ≤ r i.castSucc :=
          hr (by show i.1 ≤ i.1 + 1; omega)
        omega
      · have hi_eq : i.succ = Fin.last d := by
          ext; simp only [Fin.val_succ, Fin.val_last]; omega
        rw [hi_eq]
    have hsum_r' : ∑ i : Fin d, r i.castSucc = (∑ i : Fin d, r' i) + d * r (Fin.last d) := by
      have h1 : ∀ i : Fin d, r i.castSucc = r' i + r (Fin.last d) := by
        intro i
        dsimp only [r']
        have : r (Fin.last d) ≤ r i.castSucc := hr (by show i.1 ≤ d; omega)
        omega
      rw [Finset.sum_congr rfl (fun i _ => h1 i), Finset.sum_add_distrib]
      simp
    rw [hsum_r', hih]
    have hcongr : ∑ i : Fin d, (i.1 + 1) * (if h : i.1 + 1 < d then r' i - r' ⟨i.1 + 1, h⟩ else r' i) =
        ∑ i : Fin d, (i.1 + 1) * (r i.castSucc - r i.succ) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hdiff i]
    rw [hcongr]
    ring

/-- Encode a `Nat.Partition n` into `Σ d : Fin (n + 1), Fin d.1 → Fin (2 * n + 1)`. -/
def basisEncMap {n : ℕ} (P : Nat.Partition n) :
    Σ d : Fin (n + 1), Fin d.1 → Fin (2 * n + 1) :=
  let rows := P.parts.sort.reverse
  let d := durfeeSize rows
  have hd : d < n + 1 := by
    have hpw : rows.Pairwise (· ≥ ·) := List.pairwise_reverse.mpr (Multiset.pairwise_sort _ _)
    have hsum := durfee_sum_eq hpw
    have hrows_sum : rows.sum = n := by
      have : (rows : Multiset ℕ) = P.parts := by
        simp [rows, Multiset.coe_reverse, Multiset.sort_eq]
      rw [← Multiset.sum_coe, this, P.parts_sum]
    have hd2 : d * d ≤ n := by
      rw [hrows_sum] at hsum
      exact Nat.le.intro hsum
    nlinarith
  let r : Fin d → ℕ := fun i => rows[i.1]?.getD 0 - d
  let c : Fin d → ℕ := fun i => colLen rows i.1 - d
  let f : Fin d → ℤ := fun i =>
    if h : i.1 + 1 < d then
      ((r i - r ⟨i.1 + 1, h⟩ : ℕ) : ℤ) - ((c i - c ⟨i.1 + 1, h⟩ : ℕ) : ℤ)
    else
      (r i : ℤ) - (c i : ℤ)
  ⟨⟨d, hd⟩, fun i =>
    if h : (f i + n).toNat < 2 * n + 1 then ⟨(f i + n).toNat, h⟩ else ⟨0, by omega⟩⟩

lemma basisCount_le_B (n : ℕ) : basisCount n ≤ B n := by
  classical
  unfold basisCount B
  refine Finset.card_le_card_of_injOn (@basisEncMap n) ?_ ?_
  · intro P hP
    rw [Finset.mem_coe, Finset.mem_filter] at hP
    have hbasis : IsBasis P := hP.2
    rw [Finset.mem_coe, basisEnc, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    set rows := P.parts.sort.reverse
    set d := durfeeSize rows
    have hpw : rows.Pairwise (· ≥ ·) := List.pairwise_reverse.mpr (Multiset.pairwise_sort _ _)
    have hrows_sum : rows.sum = n := by
      have : (rows : Multiset ℕ) = P.parts := by
        simp [rows, Multiset.coe_reverse, Multiset.sort_eq]
      rw [← Multiset.sum_coe, this, P.parts_sum]
    let r : Fin d → ℕ := fun i => rows[i.1]?.getD 0 - d
    let c : Fin d → ℕ := fun i => colLen rows i.1 - d
    have hr_anti : Antitone r := fun i j hij =>
      Nat.sub_le_sub_right (getD_antitone_of_pairwise_ge hpw hij) d
    have hc_anti : Antitone c := fun i j hij =>
      Nat.sub_le_sub_right (colLen_antitone rows hij) d
    have hsum : d * d + ∑ i : Fin d, (r i + c i) = n := by
      have := durfee_sum_eq hpw
      rw [hrows_sum] at this
      exact this
    have hnec := isBasis_necessary hbasis
    let dr : Fin d → ℕ := fun i => if h : i.1 + 1 < d then r i - r ⟨i.1 + 1, h⟩ else r i
    let dc : Fin d → ℕ := fun i => if h : i.1 + 1 < d then c i - c ⟨i.1 + 1, h⟩ else c i
    let f : Fin d → ℤ := fun i => (dr i : ℤ) - (dc i : ℤ)
    have hzero : ∀ i : Fin d, dr i = 0 ∨ dc i = 0 := by
      intro i
      dsimp only [dr, dc]
      split_ifs with hi
      · rcases hnec.2 i hi with hr_eq | hc_eq
        · left; change r i = r ⟨i.1 + 1, hi⟩ at hr_eq; omega
        · right; change c i = c ⟨i.1 + 1, hi⟩ at hc_eq; omega
      · have hd_pos : 0 < d := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
        have hi_val : i.1 = d - 1 := by have := i.isLt; omega
        have hi_eq : i = ⟨d - 1, by omega⟩ := Fin.ext hi_val
        rw [hi_eq]
        exact hnec.1 hd_pos
    have habs : ∀ i : Fin d, (f i).natAbs = dr i + dc i := by
      intro i
      rcases hzero i with h | h <;> simp [f, h]
    have hle_n : ∀ i : Fin d, (f i).natAbs ≤ n := by
      intro i
      rw [habs i]
      have h1 : dr i ≤ r i := by dsimp only [dr]; split_ifs <;> omega
      have h2 : dc i ≤ c i := by dsimp only [dc]; split_ifs <;> omega
      have h3 : r i + c i ≤ ∑ j : Fin d, (r j + c j) :=
        Finset.single_le_sum (f := fun j : Fin d => r j + c j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      omega
    have hf_val : ∀ i : Fin d, (((basisEncMap P).2 i : ℕ) : ℤ) - n = f i := by
      intro i
      have hbound : (f i + n).toNat < 2 * n + 1 := by have := hle_n i; omega
      have hnonneg : 0 ≤ f i + n := by have := hle_n i; omega
      have hdef : (basisEncMap P).2 i =
          if h : (f i + n).toNat < 2 * n + 1 then ⟨(f i + n).toNat, h⟩ else ⟨0, by omega⟩ := by
        unfold basisEncMap
        dsimp only [f, dr, dc, r, c, d, rows]
        split_ifs <;> rfl
      rw [hdef, dif_pos hbound]
      change ((f i + n).toNat : ℤ) - n = f i
      omega
    unfold hookWeight
    change d * d + ∑ i : Fin d, (i.1 + 1) * ((((basisEncMap P).2 i : ℕ) : ℤ) - n).natAbs = n
    have hcongr : ∑ i : Fin d, (i.1 + 1) * ((((basisEncMap P).2 i : ℕ) : ℤ) - n).natAbs =
        ∑ i : Fin d, (i.1 + 1) * (dr i + dc i) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hf_val i, habs i]
    rw [hcongr]
    simp only [mul_add, Finset.sum_add_distrib]
    rw [← sum_eq_sum_weighted_diffs r hr_anti, ← sum_eq_sum_weighted_diffs c hc_anti]
    rw [← Finset.sum_add_distrib]
    exact hsum
  · intro P₁ hP₁ P₂ hP₂ heq
    rw [Finset.mem_coe, Finset.mem_filter] at hP₁ hP₂
    set rows₁ := P₁.parts.sort.reverse
    set rows₂ := P₂.parts.sort.reverse
    have hpw₁ : rows₁.Pairwise (· ≥ ·) := List.pairwise_reverse.mpr (Multiset.pairwise_sort _ _)
    have hpw₂ : rows₂.Pairwise (· ≥ ·) := List.pairwise_reverse.mpr (Multiset.pairwise_sort _ _)
    have hd_eq : durfeeSize rows₁ = durfeeSize rows₂ := congrArg (fun x => x.1.1) heq
    set d := durfeeSize rows₁
    let r₁ : Fin d → ℕ := fun i => rows₁[i.1]?.getD 0 - d
    let c₁ : Fin d → ℕ := fun i => colLen rows₁ i.1 - d
    let r₂ : Fin d → ℕ := fun i => rows₂[i.1]?.getD 0 - d
    let c₂ : Fin d → ℕ := fun i => colLen rows₂ i.1 - d
    have hnec₁ := isBasis_necessary hP₁.2
    have hnec₂ := isBasis_necessary hP₂.2
    have hr₁_anti : Antitone r₁ := fun i j hij =>
      Nat.sub_le_sub_right (getD_antitone_of_pairwise_ge hpw₁ hij) d
    have hc₁_anti : Antitone c₁ := fun i j hij =>
      Nat.sub_le_sub_right (colLen_antitone rows₁ hij) d
    have hr₂_anti : Antitone r₂ := fun i j hij =>
      Nat.sub_le_sub_right (getD_antitone_of_pairwise_ge hpw₂ hij) d
    have hc₂_anti : Antitone c₂ := fun i j hij =>
      Nat.sub_le_sub_right (colLen_antitone rows₂ hij) d
    have hf_eq : ∀ i : Fin d,
        (if h : i.1 + 1 < d then
          ((r₁ i - r₁ ⟨i.1 + 1, h⟩ : ℕ) : ℤ) - ((c₁ i - c₁ ⟨i.1 + 1, h⟩ : ℕ) : ℤ)
        else (r₁ i : ℤ) - (c₁ i : ℤ)) =
        (if h : i.1 + 1 < d then
          ((r₂ i - r₂ ⟨i.1 + 1, h⟩ : ℕ) : ℤ) - ((c₂ i - c₂ ⟨i.1 + 1, h⟩ : ℕ) : ℤ)
        else (r₂ i : ℤ) - (c₂ i : ℤ)) := by
      have hsum₁ : d * d + ∑ i : Fin d, (r₁ i + c₁ i) = n := by
        have h1 := durfee_sum_eq hpw₁
        have h2 : rows₁.sum = n := by
          have : (rows₁ : Multiset ℕ) = P₁.parts := by
            simp [rows₁, Multiset.coe_reverse, Multiset.sort_eq]
          rw [← Multiset.sum_coe, this, P₁.parts_sum]
        rw [h2] at h1; exact h1
      have hsum₂ : d * d + ∑ i : Fin d, (r₂ i + c₂ i) = n := by
        have h1 := durfee_sum_eq hpw₂
        have h2 : rows₂.sum = n := by
          have : (rows₂ : Multiset ℕ) = P₂.parts := by
            simp [rows₂, Multiset.coe_reverse, Multiset.sort_eq]
          rw [← Multiset.sum_coe, this, P₂.parts_sum]
        rw [h2, ← hd_eq] at h1; exact h1
      intro i
      have hi2_lt : i.1 < (basisEncMap P₂).1.1 := by
        change i.1 < durfeeSize rows₂
        rw [← hd_eq]
        exact i.isLt
      have hval_eq : (((basisEncMap P₁).2 i : ℕ) : ℤ) =
          (((basisEncMap P₂).2 ⟨i.1, hi2_lt⟩ : ℕ) : ℤ) := by
        have hfn : ∀ (x y : Σ d : Fin (n + 1), Fin d.1 → Fin (2 * n + 1)) (hxy : x = y)
            (k : ℕ) (hk1 : k < x.1.1) (hk2 : k < y.1.1),
            (x.2 ⟨k, hk1⟩).1 = (y.2 ⟨k, hk2⟩).1 := by
          rintro x _ rfl k hk1 hk2; rfl
        have h1 := hfn (basisEncMap P₁) (basisEncMap P₂) heq i.1 i.isLt hi2_lt
        exact_mod_cast h1
      have hle₁ : (if h : i.1 + 1 < d then
          ((r₁ i - r₁ ⟨i.1 + 1, h⟩ : ℕ) : ℤ) - ((c₁ i - c₁ ⟨i.1 + 1, h⟩ : ℕ) : ℤ)
        else (r₁ i : ℤ) - (c₁ i : ℤ)).natAbs ≤ n := by
        have h3 : r₁ i + c₁ i ≤ ∑ j : Fin d, (r₁ j + c₁ j) :=
          Finset.single_le_sum (f := fun j : Fin d => r₁ j + c₁ j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        split_ifs <;> omega
      have hle₂ : (if h : i.1 + 1 < d then
          ((r₂ i - r₂ ⟨i.1 + 1, h⟩ : ℕ) : ℤ) - ((c₂ i - c₂ ⟨i.1 + 1, h⟩ : ℕ) : ℤ)
        else (r₂ i : ℤ) - (c₂ i : ℤ)).natAbs ≤ n := by
        have h3 : r₂ i + c₂ i ≤ ∑ j : Fin d, (r₂ j + c₂ j) :=
          Finset.single_le_sum (f := fun j : Fin d => r₂ j + c₂ j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        split_ifs <;> omega
      have h1' : (((basisEncMap P₁).2 i : ℕ) : ℤ) - n =
          (if h : i.1 + 1 < d then
            ((r₁ i - r₁ ⟨i.1 + 1, h⟩ : ℕ) : ℤ) - ((c₁ i - c₁ ⟨i.1 + 1, h⟩ : ℕ) : ℤ)
          else (r₁ i : ℤ) - (c₁ i : ℤ)) := by
        set z₁ := if h : i.1 + 1 < d then
            ((r₁ i - r₁ ⟨i.1 + 1, h⟩ : ℕ) : ℤ) - ((c₁ i - c₁ ⟨i.1 + 1, h⟩ : ℕ) : ℤ)
          else (r₁ i : ℤ) - (c₁ i : ℤ)
        have hbd : (z₁ + n).toNat < 2 * n + 1 := by omega
        have hdef : (basisEncMap P₁).2 i =
            if h : (z₁ + n).toNat < 2 * n + 1 then ⟨(z₁ + n).toNat, h⟩ else ⟨0, by omega⟩ := rfl
        rw [hdef, dif_pos hbd]
        change ((z₁ + n).toNat : ℤ) - n = z₁
        omega
      have h2' : (((basisEncMap P₂).2 ⟨i.1, hi2_lt⟩ : ℕ) : ℤ) - n =
          (if h : i.1 + 1 < d then
            ((r₂ i - r₂ ⟨i.1 + 1, h⟩ : ℕ) : ℤ) - ((c₂ i - c₂ ⟨i.1 + 1, h⟩ : ℕ) : ℤ)
          else (r₂ i : ℤ) - (c₂ i : ℤ)) := by
        set z₂ := if h : i.1 + 1 < d then
            ((r₂ i - r₂ ⟨i.1 + 1, h⟩ : ℕ) : ℤ) - ((c₂ i - c₂ ⟨i.1 + 1, h⟩ : ℕ) : ℤ)
          else (r₂ i : ℤ) - (c₂ i : ℤ)
        have hbd : (z₂ + n).toNat < 2 * n + 1 := by omega
        have hdef : ((basisEncMap P₂).2 ⟨i.1, hi2_lt⟩).1 = (z₂ + n).toNat := by
          have hz₂ : (if h : i.1 + 1 < durfeeSize rows₂ then
              (((rows₂[i.1]?.getD 0 - durfeeSize rows₂) - (rows₂[i.1 + 1]?.getD 0 - durfeeSize rows₂) : ℕ) : ℤ) -
              (((colLen rows₂ i.1 - durfeeSize rows₂) - (colLen rows₂ (i.1 + 1) - durfeeSize rows₂) : ℕ) : ℤ)
            else ((rows₂[i.1]?.getD 0 - durfeeSize rows₂ : ℕ) : ℤ) -
              ((colLen rows₂ i.1 - durfeeSize rows₂ : ℕ) : ℤ)) = z₂ := by
            dsimp only [z₂, r₂, c₂]
            simp only [← hd_eq]
          have hbd' : ((if h' : i.1 + 1 < durfeeSize rows₂ then
              (((rows₂[i.1]?.getD 0 - durfeeSize rows₂) - (rows₂[i.1 + 1]?.getD 0 - durfeeSize rows₂) : ℕ) : ℤ) -
              (((colLen rows₂ i.1 - durfeeSize rows₂) - (colLen rows₂ (i.1 + 1) - durfeeSize rows₂) : ℕ) : ℤ)
            else ((rows₂[i.1]?.getD 0 - durfeeSize rows₂ : ℕ) : ℤ) -
              ((colLen rows₂ i.1 - durfeeSize rows₂ : ℕ) : ℤ)) + n).toNat < 2 * n + 1 := by
            rw [hz₂]; exact hbd
          change (if h : _ < 2 * n + 1 then ⟨_, h⟩ else ⟨0, by omega⟩ : Fin (2 * n + 1)).1 = _
          rw [dif_pos hbd']
          dsimp only
          rw [hz₂]
        rw [hdef]
        omega
      linarith
    have hrc_eq : ∀ k : ℕ, ∀ i : Fin d, d - 1 - i.1 = k → r₁ i = r₂ i ∧ c₁ i = c₂ i := by
      intro k
      induction k with
      | zero =>
        intro i hi
        have hd_pos : 0 < d := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
        have hi_eq : i.1 = d - 1 := by have := i.isLt; omega
        have hnot : ¬ (i.1 + 1 < d) := by omega
        have hfi := hf_eq i
        simp only [hnot, ↓reduceDIte] at hfi
        have h1z : r₁ i = 0 ∨ c₁ i = 0 := by
          have := hnec₁.1 hd_pos
          have : i = ⟨d - 1, by omega⟩ := Fin.ext hi_eq
          rwa [this]
        have h2z : r₂ i = 0 ∨ c₂ i = 0 := by
          have h2' := hnec₂.1 (by change 0 < durfeeSize rows₂; omega)
          change rows₂[durfeeSize rows₂ - 1]?.getD 0 - durfeeSize rows₂ = 0 ∨
            colLen rows₂ (durfeeSize rows₂ - 1) - durfeeSize rows₂ = 0 at h2'
          rw [← hd_eq] at h2'
          have hi' : i = ⟨d - 1, by omega⟩ := Fin.ext hi_eq
          rw [hi']
          exact h2'
        omega
      | succ k ih =>
        intro i hi
        have hlt : i.1 + 1 < d := by have := i.isLt; omega
        have hnext := ih ⟨i.1 + 1, hlt⟩ (by dsimp only; omega)
        have hfi := hf_eq i
        simp only [hlt, ↓reduceDIte] at hfi
        have h1z : r₁ i = r₁ ⟨i.1 + 1, hlt⟩ ∨ c₁ i = c₁ ⟨i.1 + 1, hlt⟩ := hnec₁.2 i hlt
        have h2z : r₂ i = r₂ ⟨i.1 + 1, hlt⟩ ∨ c₂ i = c₂ ⟨i.1 + 1, hlt⟩ := by
          have h2' := hnec₂.2 ⟨i.1, by change i.1 < durfeeSize rows₂; rw [← hd_eq]; exact i.isLt⟩
            (by change i.1 + 1 < durfeeSize rows₂; rw [← hd_eq]; exact hlt)
          change rows₂[i.1]?.getD 0 - durfeeSize rows₂ = rows₂[i.1 + 1]?.getD 0 - durfeeSize rows₂ ∨
            colLen rows₂ i.1 - durfeeSize rows₂ = colLen rows₂ (i.1 + 1) - durfeeSize rows₂ at h2'
          rw [← hd_eq] at h2'
          exact h2'
        have ha1 := hr₁_anti (by show i.1 ≤ i.1 + 1; omega : i ≤ ⟨i.1 + 1, hlt⟩)
        have hb1 := hc₁_anti (by show i.1 ≤ i.1 + 1; omega : i ≤ ⟨i.1 + 1, hlt⟩)
        have ha2 := hr₂_anti (by show i.1 ≤ i.1 + 1; omega : i ≤ ⟨i.1 + 1, hlt⟩)
        have hb2 := hc₂_anti (by show i.1 ≤ i.1 + 1; omega : i ≤ ⟨i.1 + 1, hlt⟩)
        omega
    have hrows_eq : rows₁ = rows₂ := by
      apply rows_eq_of_durfee_rc hpw₁ hpw₂
      · intro x hx
        have : x ∈ P₁.parts := by
          have hmem : x ∈ (rows₁ : Multiset ℕ) := hx
          simpa [rows₁, Multiset.coe_reverse, Multiset.sort_eq] using hmem
        exact P₁.parts_pos this
      · intro x hx
        have : x ∈ P₂.parts := by
          have hmem : x ∈ (rows₂ : Multiset ℕ) := hx
          simpa [rows₂, Multiset.coe_reverse, Multiset.sort_eq] using hmem
        exact P₂.parts_pos this
      · exact hd_eq
      · intro i hi
        have h1 := (hrc_eq (d - 1 - i) ⟨i, hi⟩ rfl).1
        have hr1 := durfee_le_row hpw₁ hi
        have hr2 := durfee_le_row hpw₂ (by rw [← hd_eq]; exact hi)
        dsimp only [r₁, r₂] at h1
        omega
      · intro i hi
        have h1 := (hrc_eq (d - 1 - i) ⟨i, hi⟩ rfl).2
        have hc1 := durfee_le_colLen hpw₁ hi
        have hc2 := durfee_le_colLen hpw₂ (by rw [← hd_eq]; exact hi)
        dsimp only [c₁, c₂] at h1
        omega
    ext1
    have hp1 : (rows₁ : Multiset ℕ) = P₁.parts := by
      simp [rows₁, Multiset.coe_reverse, Multiset.sort_eq]
    have hp2 : (rows₂ : Multiset ℕ) = P₂.parts := by
      simp [rows₂, Multiset.coe_reverse, Multiset.sort_eq]
    rw [← hp1, ← hp2, hrows_eq]

/-- Auxiliary shift on a single coordinate of `basisEnc`. -/
def shiftCoord (n : ℕ) (isZero : Bool) (v : Fin (2 * n + 1)) : Fin (2 * (n + 1) + 1) :=
  let z : ℤ := (v : ℤ) - n
  if isZero then
    if 0 ≤ z then ⟨(z + 1 + (n + 1)).toNat, by have := v.isLt; omega⟩
    else ⟨(z - 1 + (n + 1)).toNat, by have := v.isLt; omega⟩
  else
    ⟨(z + (n + 1)).toNat, by have := v.isLt; omega⟩

lemma shiftCoord_true_abs (n : ℕ) (v : Fin (2 * n + 1)) :
    (((shiftCoord n true v : ℕ) : ℤ) - (n + 1)).natAbs = (((v : ℕ) : ℤ) - n).natAbs + 1 := by
  unfold shiftCoord
  have hv := v.isLt
  simp only [↓reduceIte]
  by_cases h : 0 ≤ (v : ℤ) - n
  · rw [if_pos h]
    change (((((v : ℤ) - n + 1 + (n + 1)).toNat : ℕ) : ℤ) - (n + 1)).natAbs = _
    omega
  · rw [if_neg h]
    change (((((v : ℤ) - n - 1 + (n + 1)).toNat : ℕ) : ℤ) - (n + 1)).natAbs = _
    omega

lemma shiftCoord_false_abs (n : ℕ) (v : Fin (2 * n + 1)) :
    (((shiftCoord n false v : ℕ) : ℤ) - (n + 1)).natAbs = (((v : ℕ) : ℤ) - n).natAbs := by
  unfold shiftCoord
  have hv := v.isLt
  simp only [Bool.false_eq_true, ↓reduceIte]
  omega

lemma shiftCoord_true_ne (n : ℕ) (v : Fin (2 * n + 1)) :
    (shiftCoord n true v).1 ≠ n + 1 := by
  unfold shiftCoord
  have hv := v.isLt
  simp only [↓reduceIte]
  by_cases h : 0 ≤ (v : ℤ) - n
  · rw [if_pos h]
    change (((v : ℤ) - n + 1 + (n + 1)).toNat) ≠ n + 1
    omega
  · rw [if_neg h]
    change (((v : ℤ) - n - 1 + (n + 1)).toNat) ≠ n + 1
    omega

lemma shiftCoord_inj (n : ℕ) (b : Bool) : Function.Injective (shiftCoord n b) := by
  intro v₁ v₂ h
  have h1 := congrArg Fin.val h
  unfold shiftCoord at h1
  have hv1 := v₁.isLt; have hv2 := v₂.isLt
  ext
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte] at h1
    change ((v₁ : ℤ) - n + (n + 1)).toNat = ((v₂ : ℤ) - n + (n + 1)).toNat at h1
    omega
  · simp only [↓reduceIte] at h1
    by_cases hle1 : 0 ≤ (v₁ : ℤ) - n <;> by_cases hle2 : 0 ≤ (v₂ : ℤ) - n <;>
      simp only [hle1, hle2, ↓reduceIte] at h1
    · change ((v₁ : ℤ) - n + 1 + (n + 1)).toNat = ((v₂ : ℤ) - n + 1 + (n + 1)).toNat at h1; omega
    · change ((v₁ : ℤ) - n + 1 + (n + 1)).toNat = ((v₂ : ℤ) - n - 1 + (n + 1)).toNat at h1; omega
    · change ((v₁ : ℤ) - n - 1 + (n + 1)).toNat = ((v₂ : ℤ) - n + 1 + (n + 1)).toNat at h1; omega
    · change ((v₁ : ℤ) - n - 1 + (n + 1)).toNat = ((v₂ : ℤ) - n - 1 + (n + 1)).toNat at h1; omega

def basisStep (n : ℕ) (p : Σ d : Fin (n + 1), Fin d.1 → Fin (2 * n + 1)) :
    Σ d : Fin (n + 2), Fin d.1 → Fin (2 * (n + 1) + 1) :=
  if p.1.1 = 0 then
    ⟨⟨1, by omega⟩, fun _ => ⟨n + 1, by omega⟩⟩
  else
    ⟨⟨p.1.1, by omega⟩, fun i => shiftCoord n (decide (i.1 = 0)) (p.2 i)⟩

/-- Monotonicity `B n ≤ B (n + 1)` via a direct 1-element shift on `f 0`. -/
lemma B_mono (n : ℕ) : B n ≤ B (n + 1) := by
  unfold B
  refine Finset.card_le_card_of_injOn (basisStep n) ?_ ?_
  · intro p hp
    rw [Finset.mem_coe, basisEnc, Finset.mem_filter] at hp ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    have hw := hp.2
    unfold basisStep
    by_cases h0 : p.1.1 = 0
    · rw [if_pos h0]
      unfold hookWeight at hw ⊢
      have hsum0 : ∑ i : Fin p.1.1, (i.1 + 1) * (((p.2 i : ℕ) : ℤ) - n).natAbs = 0 := by
        apply Finset.sum_eq_zero
        intro i _; exfalso; have := i.isLt; omega
      have hn : n = 0 := by rw [hsum0, h0] at hw; omega
      subst hn
      simp
    · rw [if_neg h0]
      unfold hookWeight at hw ⊢
      dsimp only
      have hd_pos : 0 < p.1.1 := Nat.pos_of_ne_zero h0
      have h0mem : (⟨0, hd_pos⟩ : Fin p.1.1) ∈ Finset.univ := Finset.mem_univ _
      rw [← Finset.add_sum_erase _ _ h0mem]
      rw [← Finset.add_sum_erase _ _ h0mem] at hw
      have hzero : (0 + 1) * (((shiftCoord n (decide ((0 : ℕ) = 0)) (p.2 ⟨0, hd_pos⟩) : ℕ) : ℤ) - (n + 1)).natAbs =
          (0 + 1) * (((p.2 ⟨0, hd_pos⟩ : ℕ) : ℤ) - n).natAbs + 1 := by
        simp only [decide_true, shiftCoord_true_abs]
        ring
      have hrest : ∑ i ∈ Finset.univ.erase ⟨0, hd_pos⟩,
            (i.1 + 1) * (((shiftCoord n (decide (i.1 = 0)) (p.2 i) : ℕ) : ℤ) - (n + 1)).natAbs =
          ∑ i ∈ Finset.univ.erase ⟨0, hd_pos⟩,
            (i.1 + 1) * (((p.2 i : ℕ) : ℤ) - n).natAbs := by
        apply Finset.sum_congr rfl
        intro i hi
        have hne : i.1 ≠ 0 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
        simp only [hne, decide_false, shiftCoord_false_abs]
      dsimp only at hzero hw ⊢
      push_cast at hzero hrest ⊢
      rw [hzero, hrest]
      omega
  · intro p₁ _ p₂ _ heq
    have hfn : ∀ (x y : Σ d : Fin (n + 2), Fin d.1 → Fin (2 * (n + 1) + 1)) (hxy : x = y)
        (k : ℕ) (hk1 : k < x.1.1) (hk2 : k < y.1.1),
        (x.2 ⟨k, hk1⟩).1 = (y.2 ⟨k, hk2⟩).1 := by
      rintro x _ rfl k hk1 hk2; rfl
    unfold basisStep at heq
    by_cases h1 : p₁.1.1 = 0 <;> by_cases h2 : p₂.1.1 = 0
    · cases p₁ with | mk d₁ f₁ =>
      cases p₂ with | mk d₂ f₂ =>
      have hd : d₁ = d₂ := by ext; dsimp only at h1 h2; omega
      subst hd
      congr 1; funext i; exfalso; have := i.isLt; dsimp only at h1; omega
    · exfalso
      rw [if_pos h1, if_neg h2] at heq
      have hf0 := hfn _ _ heq 0 (by show 0 < 1; omega) (Nat.pos_of_ne_zero h2)
      dsimp only at hf0
      exact shiftCoord_true_ne n (p₂.2 ⟨0, Nat.pos_of_ne_zero h2⟩) hf0.symm
    · exfalso
      rw [if_neg h1, if_pos h2] at heq
      have hf0 := hfn _ _ heq 0 (Nat.pos_of_ne_zero h1) (by show 0 < 1; omega)
      dsimp only at hf0
      exact shiftCoord_true_ne n (p₁.2 ⟨0, Nat.pos_of_ne_zero h1⟩) hf0
    · rw [if_neg h1, if_neg h2] at heq
      cases p₁ with | mk d₁ f₁ =>
      cases p₂ with | mk d₂ f₂ =>
      have hd : d₁ = d₂ := by ext; exact congrArg (fun x => x.1.1) heq
      subst hd
      congr 1
      funext i
      have hval := hfn _ _ heq i.1 i.isLt i.isLt
      dsimp only [Fin.eta] at hval
      exact shiftCoord_inj n (decide (i.1 = 0)) (Fin.ext hval)

lemma B_monotone : Monotone B := monotone_nat_of_le_succ B_mono

end DurfeeBasis

section ThreeRegularRecurrence

/-- Monotonicity of `threeRegularCount`: prepend a part `1`. -/
lemma threeRegularCount_mono (n : ℕ) : threeRegularCount n ≤ threeRegularCount (n + 1) := by
  classical
  unfold threeRegularCount
  let addOne : Nat.Partition n → Nat.Partition (n + 1) := fun P =>
    { parts := 1 ::ₘ P.parts
      parts_pos := by
        intro x hx
        rw [Multiset.mem_cons] at hx
        rcases hx with rfl | hx
        · omega
        · exact P.parts_pos hx
      parts_sum := by
        rw [Multiset.sum_cons, P.parts_sum]
        omega }
  refine Finset.card_le_card_of_injOn addOne ?_ ?_
  · intro P hP
    rw [Finset.mem_coe, Finset.mem_filter] at hP ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    intro d hd
    change d ∈ 1 ::ₘ P.parts at hd
    rw [Multiset.mem_cons] at hd
    rcases hd with rfl | hd
    · omega
    · exact hP.2 d hd
  · intro P₁ _ P₂ _ heq
    ext1
    have h1 : (addOne P₁).parts = (addOne P₂).parts := congrArg Nat.Partition.parts heq
    exact (Multiset.cons_inj_right 1).mp h1

lemma threeRegularCount_monotone : Monotone threeRegularCount :=
  monotone_nat_of_le_succ threeRegularCount_mono

/-- For any `d, m ≥ 1` with `3 ∤ d` and `d * m ≤ n`, the number of 3-regular partitions of `n`
    containing at least `m` copies of `d` equals `threeRegularCount (n - d * m)`. -/
lemma card_threeRegular_count_ge (n d m : ℕ) (hd_pos : 0 < d) (hd3 : ¬ 3 ∣ d) (hdm : d * m ≤ n) :
    ((Finset.univ.filter fun P : Nat.Partition n =>
        (∀ x ∈ P.parts, ¬ 3 ∣ x) ∧ m ≤ P.parts.count d).card) =
      threeRegularCount (n - d * m) := by
  classical
  unfold threeRegularCount
  refine Finset.card_bij
    (fun (P : Nat.Partition n) (hP : P ∈ Finset.univ.filter fun P : Nat.Partition n =>
        (∀ x ∈ P.parts, ¬ 3 ∣ x) ∧ m ≤ P.parts.count d) =>
      ({ parts := P.parts - Multiset.replicate m d
         parts_pos := fun {_} hx => P.parts_pos (Multiset.mem_of_le (Multiset.sub_le_self _ _) hx)
         parts_sum := by
           have hle : Multiset.replicate m d ≤ P.parts :=
             Multiset.le_iff_count.mpr (fun a => by
               rw [Multiset.count_replicate]
               split_ifs with ha
               · subst ha; exact (Finset.mem_filter.mp hP).2.2
               · exact Nat.zero_le _)
           have hadd := Multiset.sub_add_cancel hle
           have hsum := congrArg Multiset.sum hadd
           rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_comm m d, P.parts_sum] at hsum
           omega } : Nat.Partition (n - d * m)))
    ?_ ?_ ?_
  · intro P hP
    rw [Finset.mem_filter] at hP ⊢
    refine ⟨Finset.mem_univ _, fun x hx => hP.2.1 x (Multiset.mem_of_le (Multiset.sub_le_self _ _) hx)⟩
  · intro P₁ hP₁ P₂ hP₂ heq
    have hle1 : Multiset.replicate m d ≤ P₁.parts :=
      Multiset.le_iff_count.mpr (fun a => by
        rw [Multiset.count_replicate]
        split_ifs with ha
        · subst ha; exact (Finset.mem_filter.mp hP₁).2.2
        · exact Nat.zero_le _)
    have hle2 : Multiset.replicate m d ≤ P₂.parts :=
      Multiset.le_iff_count.mpr (fun a => by
        rw [Multiset.count_replicate]
        split_ifs with ha
        · subst ha; exact (Finset.mem_filter.mp hP₂).2.2
        · exact Nat.zero_le _)
    have hsub : P₁.parts - Multiset.replicate m d = P₂.parts - Multiset.replicate m d :=
      congrArg Nat.Partition.parts heq
    ext1
    rw [← Multiset.sub_add_cancel hle1, ← Multiset.sub_add_cancel hle2, hsub]
  · intro Q hQ
    rw [Finset.mem_filter] at hQ
    let P : Nat.Partition n :=
      { parts := Q.parts + Multiset.replicate m d
        parts_pos := by
          intro x hx
          rw [Multiset.mem_add] at hx
          rcases hx with hx | hx
          · exact Q.parts_pos hx
          · rw [(Multiset.mem_replicate.mp hx).2]; exact hd_pos
        parts_sum := by
          rw [Multiset.sum_add, Q.parts_sum, Multiset.sum_replicate, smul_eq_mul, mul_comm m d]
          omega }
    have hP_mem : P ∈ Finset.univ.filter fun P : Nat.Partition n =>
        (∀ x ∈ P.parts, ¬ 3 ∣ x) ∧ m ≤ P.parts.count d := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_, ?_⟩
      · intro x hx
        change x ∈ Q.parts + Multiset.replicate m d at hx
        rw [Multiset.mem_add] at hx
        rcases hx with hx | hx
        · exact hQ.2 x hx
        · rw [(Multiset.mem_replicate.mp hx).2]; exact hd3
      · change m ≤ (Q.parts + Multiset.replicate m d).count d
        rw [Multiset.count_add, Multiset.count_replicate_self]
        omega
    refine ⟨P, hP_mem, ?_⟩
    ext1
    change (Q.parts + Multiset.replicate m d) - Multiset.replicate m d = Q.parts
    exact add_tsub_cancel_right Q.parts (Multiset.replicate m d)

/-- Exact divisor-sum recurrence for 3-regular partitions:
    `n * R3(n) = ∑_{m=1}^n ∑_{1 ≤ d ≤ n/m, 3 ∤ d} d * R3(n - d*m)`. -/
lemma threeRegularCount_recurrence (n : ℕ) :
    n * threeRegularCount n =
      ∑ m ∈ Finset.Icc 1 n, ∑ d ∈ (Finset.Icc 1 (n / m)).filter (fun d => ¬ 3 ∣ d),
        d * threeRegularCount (n - d * m) := by
  classical
  set S := Finset.univ.filter (fun P : Nat.Partition n => ∀ d ∈ P.parts, ¬ 3 ∣ d)
  have hcard : threeRegularCount n = S.card := rfl
  rw [hcard]
  have h1 : n * S.card = ∑ P ∈ S, P.parts.sum := by
    rw [Finset.sum_congr rfl (fun P _ => P.parts_sum), Finset.sum_const, smul_eq_mul, mul_comm]
  rw [h1]
  -- Expand `P.parts.sum` as `∑_{d=1..n, 3∤d} ∑_{m=1..n/d} if m ≤ count d then d else 0`.
  have hpart_sum : ∀ P ∈ S,
      P.parts.sum = ∑ d ∈ (Finset.Icc 1 n).filter (fun d => ¬ 3 ∣ d),
        ∑ m ∈ Finset.Icc 1 (n / d), if m ≤ P.parts.count d then d else 0 := by
    intro P hP
    have hP3 : ∀ x ∈ P.parts, ¬ 3 ∣ x := (Finset.mem_filter.mp hP).2
    have hle_n : ∀ x ∈ P.parts, x ∈ (Finset.Icc 1 n).filter (fun d => ¬ 3 ∣ d) := by
      intro x hx
      rw [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨P.parts_pos hx, ?_⟩, hP3 x hx⟩
      rw [← P.parts_sum]
      exact Multiset.le_sum_of_mem hx
    have hsum1 : P.parts.sum =
        ∑ d ∈ (Finset.Icc 1 n).filter (fun d => ¬ 3 ∣ d), d * P.parts.count d := by
      have hms : ∀ (s : Multiset ℕ) (T : Finset ℕ), (∀ x ∈ s, x ∈ T) →
          s.sum = ∑ d ∈ T, d * s.count d := by
        intro s T
        induction s using Multiset.induction with
        | empty => intro _; simp
        | cons a s ih =>
          intro hsub
          have ha : a ∈ T := hsub a (Multiset.mem_cons_self a s)
          have hs : ∀ x ∈ s, x ∈ T := fun x hx => hsub x (Multiset.mem_cons_of_mem hx)
          rw [Multiset.sum_cons, ih hs]
          rw [← Finset.add_sum_erase _ _ ha, ← Finset.add_sum_erase _ _ ha]
          have h1 : a * (a ::ₘ s).count a = a + a * s.count a := by
            rw [Multiset.count_cons_self]; ring
          have h2 : ∑ d ∈ T.erase a, d * (a ::ₘ s).count d = ∑ d ∈ T.erase a, d * s.count d := by
            apply Finset.sum_congr rfl
            intro d hd
            rw [Multiset.count_cons_of_ne (Finset.ne_of_mem_erase hd)]
          rw [h1, h2]
          ring
      exact hms P.parts _ hle_n
    rw [hsum1]
    apply Finset.sum_congr rfl
    intro d hd
    rw [Finset.mem_filter, Finset.mem_Icc] at hd
    have hcnt_le : P.parts.count d ≤ n / d := by
      rw [Nat.le_div_iff_mul_le hd.1.1]
      have hrep : Multiset.replicate (P.parts.count d) d ≤ P.parts :=
        Multiset.le_iff_count.mpr (fun a => by
          rw [Multiset.count_replicate]; split_ifs with ha
          · subst ha; exact le_rfl
          · exact Nat.zero_le _)
      have hadd := Multiset.sub_add_cancel hrep
      have hsum := congrArg Multiset.sum hadd
      rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, P.parts_sum] at hsum
      omega
    have hflt : (Finset.Icc 1 (n / d)).filter (fun m => m ≤ P.parts.count d) =
        Finset.Icc 1 (P.parts.count d) := by
      ext m; simp only [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, le_trans h.2 hcnt_le⟩, h.2⟩⟩
    rw [← Finset.sum_filter, hflt, Finset.sum_const, Nat.card_Icc, smul_eq_mul,
      Nat.add_sub_cancel, mul_comm]
  rw [Finset.sum_congr rfl hpart_sum, Finset.sum_comm]
  have hswap1 : ∑ d ∈ (Finset.Icc 1 n).filter (fun d => ¬ 3 ∣ d),
      ∑ P ∈ S, ∑ m ∈ Finset.Icc 1 (n / d), (if m ≤ P.parts.count d then d else 0) =
      ∑ d ∈ (Finset.Icc 1 n).filter (fun d => ¬ 3 ∣ d),
      ∑ m ∈ Finset.Icc 1 (n / d), d * threeRegularCount (n - d * m) := by
    apply Finset.sum_congr rfl
    intro d hd
    rw [Finset.mem_filter, Finset.mem_Icc] at hd
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro m hm
    rw [Finset.mem_Icc] at hm
    have hdm : d * m ≤ n := by
      have := (Nat.le_div_iff_mul_le hd.1.1).mp hm.2
      linarith
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
    congr 1
    have hflt : S.filter (fun P => m ≤ P.parts.count d) =
        Finset.univ.filter (fun P : Nat.Partition n =>
          (∀ x ∈ P.parts, ¬ 3 ∣ x) ∧ m ≤ P.parts.count d) := by
      ext P; simp [S]
    rw [hflt]
    exact card_threeRegular_count_ge n d m hd.1.1 hd.2 hdm
  rw [hswap1]
  -- Swap the order of summation from (d, m) to (m, d).
  let pairs := (Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter (fun p => ¬ 3 ∣ p.1 ∧ p.1 * p.2 ≤ n)
  have hL : ∑ d ∈ (Finset.Icc 1 n).filter (fun d => ¬ 3 ∣ d),
      ∑ m ∈ Finset.Icc 1 (n / d), d * threeRegularCount (n - d * m) =
      ∑ p ∈ pairs, p.1 * threeRegularCount (n - p.1 * p.2) := by
    rw [Finset.sum_sigma']
    refine Finset.sum_bij (fun x _ => (x.1, x.2)) ?_ ?_ ?_ ?_
    · intro ⟨d, m⟩ hx
      rw [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Icc] at hx
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
      have hdm : d * m ≤ n := by
        have := (Nat.le_div_iff_mul_le hx.1.1.1).mp hx.2.2; linarith
      refine ⟨⟨hx.1.1, ⟨hx.2.1, le_trans (Nat.le_mul_of_pos_left m hx.1.1.1) hdm⟩⟩, hx.1.2, hdm⟩
    · intro ⟨d₁, m₁⟩ _ ⟨d₂, m₂⟩ _ h
      have := Prod.mk.inj h
      exact Sigma.ext this.1 (heq_of_eq this.2)
    · intro ⟨d, m⟩ hp
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hp
      refine ⟨⟨d, m⟩, ?_, rfl⟩
      rw [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Icc]
      refine ⟨⟨hp.1.1, hp.2.1⟩, ⟨hp.1.2.1, ?_⟩⟩
      rw [Nat.le_div_iff_mul_le hp.1.1.1]
      linarith [hp.2.2]
    · intro ⟨d, m⟩ _; rfl
  have hR : ∑ m ∈ Finset.Icc 1 n, ∑ d ∈ (Finset.Icc 1 (n / m)).filter (fun d => ¬ 3 ∣ d),
      d * threeRegularCount (n - d * m) =
      ∑ p ∈ pairs, p.1 * threeRegularCount (n - p.1 * p.2) := by
    rw [Finset.sum_sigma']
    refine Finset.sum_bij (fun x _ => (x.2, x.1)) ?_ ?_ ?_ ?_
    · intro ⟨m, d⟩ hx
      rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter, Finset.mem_Icc] at hx
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
      have hdm : d * m ≤ n := (Nat.le_div_iff_mul_le hx.1.1).mp hx.2.1.2
      refine ⟨⟨⟨hx.2.1.1, le_trans (Nat.le_mul_of_pos_right d hx.1.1) hdm⟩, hx.1⟩, hx.2.2, hdm⟩
    · intro ⟨m₁, d₁⟩ _ ⟨m₂, d₂⟩ _ h
      have := Prod.mk.inj h
      exact Sigma.ext this.2 (heq_of_eq this.1)
    · intro ⟨d, m⟩ hp
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hp
      refine ⟨⟨m, d⟩, ?_, rfl⟩
      rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter, Finset.mem_Icc]
      refine ⟨hp.1.2, ⟨⟨hp.1.1.1, ?_⟩, hp.2.1⟩⟩
      rw [Nat.le_div_iff_mul_le hp.1.2.1]
      exact hp.2.2
    · intro ⟨m, d⟩ _; rfl
  rw [hL, hR]

/-- Lower bound function for `threeRegularCount n`. -/
noncomputable def lbR3 (n : ℕ) : ℝ :=
  (22 / 100 : ℝ) / ((n : ℝ) + 1) * Real.exp ((205 / 100 : ℝ) * Real.sqrt n)

lemma exp_taylor_lb6 {u : ℝ} (hu : 0 ≤ u) :
    1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24 + u ^ 5 / 120 ≤ Real.exp u := by
  have h := Real.sum_le_exp_of_nonneg hu 6
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, pow_zero,
    pow_one, Nat.cast_one, Nat.cast_mul, div_one, zero_add] at h
  linarith

lemma exp_neg_le_quad {u : ℝ} (hu : 0 ≤ u) :
    Real.exp (-u) ≤ 1 - u + u ^ 2 / 2 := by
  have hexp : 1 + u + u ^ 2 / 2 + u ^ 3 / 6 ≤ Real.exp u := by
    have := exp_taylor_lb6 hu
    have h4 : 0 ≤ u ^ 4 / 24 := by positivity
    have h5 : 0 ≤ u ^ 5 / 120 := by positivity
    linarith
  have hpos : 0 < Real.exp u := Real.exp_pos u
  rw [Real.exp_neg]
  rw [inv_le_iff_one_le_mul₀' hpos]
  have hprod : 1 ≤ (1 + u + u ^ 2 / 2 + u ^ 3 / 6) * (1 - u + u ^ 2 / 2) := by
    nlinarith [sq_nonneg u, sq_nonneg (u ^ 2)]
  have hnn : 0 ≤ 1 - u + u ^ 2 / 2 := by nlinarith [sq_nonneg (u - 1)]
  nlinarith

lemma exp_ub_of_le_one {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp x ≤ 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 60 := by
  have habs : |x| ≤ 1 := by rw [abs_of_nonneg hx0]; exact hx1
  have h := Real.exp_bound habs (n := 5) (by norm_num)
  rw [abs_le] at h
  have h2 := h.2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, pow_zero,
    pow_one, Nat.cast_one, Nat.cast_mul, div_one, zero_add] at h2
  rw [abs_of_nonneg hx0] at h2
  have h5 : x ^ 5 * (6 / (120 * 5)) ≤ x ^ 5 / 60 := by
    have : 0 ≤ x ^ 5 := by positivity
    nlinarith
  linarith

lemma exp_ub_of_le_two {u : ℝ} (hu0 : 0 ≤ u) (hu2 : u ≤ 2) :
    Real.exp u ≤ (1 + u / 2 + (u / 2) ^ 2 / 2 + (u / 2) ^ 3 / 6 + (u / 2) ^ 4 / 24 + (u / 2) ^ 5 / 60) ^ 2 := by
  have h1 := exp_ub_of_le_one (x := u / 2) (by linarith) (by linarith)
  have hpos : 0 ≤ Real.exp (u / 2) := le_of_lt (Real.exp_pos _)
  have hsq : Real.exp u = (Real.exp (u / 2)) ^ 2 := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  rw [hsq]
  exact pow_le_pow_left₀ hpos h1 2

lemma cosh_sub_one_ub {u : ℝ} (hu0 : 0 ≤ u) (hu2 : u ≤ 17 / 10) :
    Real.exp u + Real.exp (-u) - 2 ≤ u ^ 2 + u ^ 4 / 10 := by
  have h1 := exp_ub_of_le_two hu0 (by linarith)
  have h2 := exp_neg_le_quad hu0
  -- Actually `exp (-u) ≤ 1 - u + u^2 / 2 - u^3 / 6 + u^4 / 24`? No, we need `u^3` cancellation!
  -- Better: use `exp (-u) = (exp (-u/2))^2`, or `exp_bound` on `-u/2`!
  have hneg_half : Real.exp (-(u / 2)) ≤ 1 - u / 2 + (u / 2) ^ 2 / 2 - (u / 2) ^ 3 / 6 +
      (u / 2) ^ 4 / 24 + (u / 2) ^ 5 / 60 := by
    have habs : |-(u / 2)| ≤ 1 := by rw [abs_neg, abs_of_nonneg (by linarith)]; linarith
    have h := Real.exp_bound habs (n := 5) (by norm_num)
    rw [abs_le] at h
    have hr := h.2
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, pow_zero,
      pow_one, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat, div_one, zero_add] at hr
    rw [abs_neg, abs_of_nonneg (by linarith)] at hr
    have h5 : (u / 2) ^ 5 * (6 / (120 * 5)) ≤ (u / 2) ^ 5 / 60 := by
      have : 0 ≤ (u / 2) ^ 5 := by positivity
      nlinarith
    linarith
  have hneg : Real.exp (-u) ≤ (1 - u / 2 + (u / 2) ^ 2 / 2 - (u / 2) ^ 3 / 6 +
      (u / 2) ^ 4 / 24 + (u / 2) ^ 5 / 60) ^ 2 := by
    have hsq : Real.exp (-u) = (Real.exp (-(u / 2))) ^ 2 := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    rw [hsq]
    exact pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) hneg_half 2
  have hu2_le : u ^ 2 ≤ (17 / 10 : ℝ) ^ 2 := by nlinarith
  have hu4_nn : 0 ≤ u ^ 4 := by positivity
  have hu6_le : u ^ 6 ≤ (17 / 10 : ℝ) ^ 2 * u ^ 4 := by nlinarith
  have hu8_le : u ^ 8 ≤ (17 / 10 : ℝ) ^ 4 * u ^ 4 := by nlinarith
  have hu10_le : u ^ 10 ≤ (17 / 10 : ℝ) ^ 6 * u ^ 4 := by nlinarith
  nlinarith

lemma exp_neg_le_quart {y : ℝ} (hy : 0 ≤ y) :
    Real.exp (-y) ≤ 1 - y + y ^ 2 / 2 - y ^ 3 / 6 + y ^ 4 / 24 := by
  have hexp := exp_taylor_lb6 hy
  have hpos : 0 < Real.exp y := Real.exp_pos y
  have hnn : 0 ≤ 1 - y + y ^ 2 / 2 - y ^ 3 / 6 + y ^ 4 / 24 := by
    have : 24 * (1 - y + y ^ 2 / 2 - y ^ 3 / 6 + y ^ 4 / 24) =
        (y ^ 2 - 2 * y + 2) ^ 2 + 4 * (y - 2) ^ 2 + 4 := by ring
    nlinarith [sq_nonneg (y ^ 2 - 2 * y + 2), sq_nonneg (y - 2)]
  have hprod : 1 ≤ (1 + y + y ^ 2 / 2 + y ^ 3 / 6 + y ^ 4 / 24 + y ^ 5 / 120) *
      (1 - y + y ^ 2 / 2 - y ^ 3 / 6 + y ^ 4 / 24) := by
    have hdiff : (1 + y + y ^ 2 / 2 + y ^ 3 / 6 + y ^ 4 / 24 + y ^ 5 / 120) *
        (1 - y + y ^ 2 / 2 - y ^ 3 / 6 + y ^ 4 / 24) - 1 =
        y ^ 5 / 120 + y ^ 6 / 180 + y ^ 7 / 240 + y ^ 8 / 2880 + y ^ 9 / 2880 := by ring
    have hpos_d : 0 ≤ y ^ 5 / 120 + y ^ 6 / 180 + y ^ 7 / 240 + y ^ 8 / 2880 + y ^ 9 / 2880 := by
      positivity
    linarith
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀' hpos]
  nlinarith

lemma sinh_two_lb {y : ℝ} (hy : 0 ≤ y) :
    2 * y + y ^ 3 / 3 ≤ Real.exp y - Real.exp (-y) := by
  have h1 := exp_taylor_lb6 hy
  have h2 := exp_neg_le_quart hy
  have h5 : 0 ≤ y ^ 5 / 120 := by positivity
  linarith

lemma cosh_sub_one_lb {z : ℝ} (hz : 0 ≤ z) :
    z ^ 2 + z ^ 4 / 12 ≤ Real.exp z + Real.exp (-z) - 2 := by
  have hsh := sinh_two_lb (y := z / 2) (by linarith)
  have hsq : Real.exp z + Real.exp (-z) - 2 = (Real.exp (z / 2) - Real.exp (-(z / 2))) ^ 2 := by
    have h1 : Real.exp (z / 2) * Real.exp (z / 2) = Real.exp z := by
      rw [← Real.exp_add]; congr 1; ring
    have h2 : Real.exp (-(z / 2)) * Real.exp (-(z / 2)) = Real.exp (-z) := by
      rw [← Real.exp_add]; congr 1; ring
    have h3 : Real.exp (z / 2) * Real.exp (-(z / 2)) = 1 := by
      rw [← Real.exp_add]; simp
    nlinarith
  rw [hsq]
  have hnn : 0 ≤ 2 * (z / 2) + (z / 2) ^ 3 / 3 := by positivity
  have hpow : (2 * (z / 2) + (z / 2) ^ 3 / 3) ^ 2 ≤ (Real.exp (z / 2) - Real.exp (-(z / 2))) ^ 2 :=
    pow_le_pow_left₀ hnn hsh 2
  nlinarith [sq_nonneg (z ^ 3)]

lemma exp_d1_3reg_ge {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 17 / 10) :
    2 / (3 * u ^ 2) ≤
      Real.exp (-u) / (1 - Real.exp (-u)) ^ 2 - 3 * Real.exp (-3 * u) / (1 - Real.exp (-3 * u)) ^ 2 := by
  have hrew : ∀ w : ℝ, 0 < w →
      Real.exp (-w) / (1 - Real.exp (-w)) ^ 2 = 1 / (Real.exp w + Real.exp (-w) - 2) := by
    intro w hw
    have hexp : 0 < Real.exp w := Real.exp_pos w
    have h1 : Real.exp w * Real.exp (-w) = 1 := by rw [← Real.exp_add]; simp
    have hlt : Real.exp (-w) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hne1 : 1 - Real.exp (-w) ≠ 0 := by linarith
    have hpos2 : 0 < Real.exp w + Real.exp (-w) - 2 := by
      have := cosh_sub_one_lb (le_of_lt hw); nlinarith
    have hne2 : Real.exp w + Real.exp (-w) - 2 ≠ 0 := ne_of_gt hpos2
    field_simp
    nlinarith
  rw [hrew u hu0, show 3 * Real.exp (-3 * u) / (1 - Real.exp (-3 * u)) ^ 2 =
      3 * (Real.exp (-(3 * u)) / (1 - Real.exp (-(3 * u))) ^ 2) by ring, hrew (3 * u) (by linarith)]
  have h1_ub := cosh_sub_one_ub (le_of_lt hu0) hu1
  have h1_pos : 0 < Real.exp u + Real.exp (-u) - 2 := by
    have := cosh_sub_one_lb (le_of_lt hu0); nlinarith
  have h3_lb := cosh_sub_one_lb (z := 3 * u) (by linarith)
  have h3_pos : 0 < Real.exp (3 * u) + Real.exp (-(3 * u)) - 2 := by nlinarith
  have hA : 1 / (u ^ 2 * (1 + u ^ 2 / 10)) ≤ 1 / (Real.exp u + Real.exp (-u) - 2) := by
    apply one_div_le_one_div_of_le h1_pos
    nlinarith
  have hB : 3 / (Real.exp (3 * u) + Real.exp (-(3 * u)) - 2) ≤
      1 / (3 * u ^ 2 * (1 + 3 * u ^ 2 / 4)) := by
    rw [div_le_div_iff₀ h3_pos (by positivity)]
    nlinarith
  have hC : 2 / (3 * u ^ 2) ≤ 1 / (u ^ 2 * (1 + u ^ 2 / 10)) - 1 / (3 * u ^ 2 * (1 + 3 * u ^ 2 / 4)) := by
    have hu2 : 0 < u ^ 2 := by positivity
    have hd1 : 0 < u ^ 2 * (1 + u ^ 2 / 10) := by positivity
    have hd2 : 0 < 3 * u ^ 2 * (1 + 3 * u ^ 2 / 4) := by positivity
    rw [div_sub_div _ _ (ne_of_gt hd1) (ne_of_gt hd2), div_le_div_iff₀ (by positivity) (by positivity)]
    have hu4 : 0 < u ^ 4 := by positivity
    have hu2_le : u ^ 2 ≤ 289 / 100 := by nlinarith
    have hdiff : (1 * (3 * u ^ 2 * (1 + 3 * u ^ 2 / 4)) - u ^ 2 * (1 + u ^ 2 / 10) * 1) * (3 * u ^ 2) -
        2 * (u ^ 2 * (1 + u ^ 2 / 10) * (3 * u ^ 2 * (1 + 3 * u ^ 2 / 4))) =
        u ^ 4 * u ^ 2 * (9 / 20 * (3 - u ^ 2)) := by ring
    have hpos : 0 ≤ u ^ 4 * u ^ 2 * (9 / 20 * (3 - u ^ 2)) :=
      mul_nonneg (by positivity) (by linarith)
    linarith
  rw [mul_one_div]
  linarith

lemma exp_d2_3reg_ge {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 17 / 10) :
    125 / (100 * u ^ 3) ≤
      Real.exp (-u) * (1 + Real.exp (-u)) / (1 - Real.exp (-u)) ^ 3 -
      9 * Real.exp (-3 * u) * (1 + Real.exp (-3 * u)) / (1 - Real.exp (-3 * u)) ^ 3 := by
  have hrew : ∀ w : ℝ, 0 < w →
      Real.exp (-w) * (1 + Real.exp (-w)) / (1 - Real.exp (-w)) ^ 3 =
        (Real.exp (w / 2) + Real.exp (-(w / 2))) / (Real.exp (w / 2) - Real.exp (-(w / 2))) ^ 3 := by
    intro w hw
    have hlt : Real.exp (-w) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hne1 : 1 - Real.exp (-w) ≠ 0 := by linarith
    have hsh : 0 < Real.exp (w / 2) - Real.exp (-(w / 2)) := by
      have h1 := sinh_two_lb (y := w / 2) (by linarith)
      have h2 : 0 ≤ (w / 2) ^ 3 / 3 := by positivity
      linarith
    have hne2 : Real.exp (w / 2) - Real.exp (-(w / 2)) ≠ 0 := ne_of_gt hsh
    have hm1 : Real.exp (w / 2) * Real.exp (-(w / 2)) = 1 := by rw [← Real.exp_add]; simp
    have hm2 : Real.exp (-(w / 2)) * Real.exp (-(w / 2)) = Real.exp (-w) := by
      rw [← Real.exp_add]; congr 1; ring
    field_simp
    have h3 : (1 - Real.exp (-w)) * Real.exp (w / 2) = Real.exp (w / 2) - Real.exp (-(w / 2)) := by
      calc (1 - Real.exp (-w)) * Real.exp (w / 2)
          = Real.exp (w / 2) - (Real.exp (-(w / 2)) * Real.exp (-(w / 2))) * Real.exp (w / 2) := by
              rw [hm2]; ring
        _ = Real.exp (w / 2) - Real.exp (-(w / 2)) * (Real.exp (w / 2) * Real.exp (-(w / 2))) := by ring
        _ = Real.exp (w / 2) - Real.exp (-(w / 2)) := by rw [hm1]; ring
    have h4 : (1 + Real.exp (-w)) * Real.exp (w / 2) = Real.exp (w / 2) + Real.exp (-(w / 2)) := by
      calc (1 + Real.exp (-w)) * Real.exp (w / 2)
          = Real.exp (w / 2) + (Real.exp (-(w / 2)) * Real.exp (-(w / 2))) * Real.exp (w / 2) := by
              rw [hm2]; ring
        _ = Real.exp (w / 2) + Real.exp (-(w / 2)) * (Real.exp (w / 2) * Real.exp (-(w / 2))) := by ring
        _ = Real.exp (w / 2) + Real.exp (-(w / 2)) := by rw [hm1]; ring
    have h5 : Real.exp (-w) * (1 + Real.exp (-w)) * (Real.exp (w / 2) - Real.exp (-(w / 2))) ^ 3 =
        Real.exp (-w) * (1 + Real.exp (-w)) * ((1 - Real.exp (-w)) * Real.exp (w / 2)) ^ 3 := by
      rw [h3]
    rw [h5]
    have h6 : Real.exp (-w) * Real.exp (w / 2) ^ 3 = Real.exp (w / 2) := by
      calc Real.exp (-w) * Real.exp (w / 2) ^ 3
          = (Real.exp (-(w / 2)) * Real.exp (-(w / 2))) * (Real.exp (w / 2) * Real.exp (w / 2) * Real.exp (w / 2)) := by
              rw [hm2]; ring
        _ = (Real.exp (w / 2) * Real.exp (-(w / 2))) * (Real.exp (w / 2) * Real.exp (-(w / 2))) * Real.exp (w / 2) := by ring
        _ = Real.exp (w / 2) := by rw [hm1]; ring
    calc Real.exp (-w) * (1 + Real.exp (-w)) * ((1 - Real.exp (-w)) * Real.exp (w / 2)) ^ 3
        = (1 - Real.exp (-w)) ^ 3 * ((1 + Real.exp (-w)) * (Real.exp (-w) * Real.exp (w / 2) ^ 3)) := by ring
      _ = (1 - Real.exp (-w)) ^ 3 * ((1 + Real.exp (-w)) * Real.exp (w / 2)) := by rw [h6]
      _ = (1 - Real.exp (-w)) ^ 3 * (Real.exp (w / 2) + Real.exp (-(w / 2))) := by rw [h4]
  rw [hrew u hu0, show 9 * Real.exp (-3 * u) * (1 + Real.exp (-3 * u)) / (1 - Real.exp (-3 * u)) ^ 3 =
      9 * (Real.exp (-(3 * u)) * (1 + Real.exp (-(3 * u))) / (1 - Real.exp (-(3 * u))) ^ 3) by ring]
  rw [hrew (3 * u) (by linarith)]
  set y := u / 2
  have hy0 : 0 < y := by positivity
  have hy1 : y ≤ 85 / 100 := by dsimp only [y]; linarith
  have hcosh_lb : 2 + y ^ 2 + y ^ 4 / 12 ≤ Real.exp y + Real.exp (-y) := by
    have := cosh_sub_one_lb (le_of_lt hy0); linarith
  have hsinh_ub : Real.exp y - Real.exp (-y) ≤ 2 * y + y ^ 3 / 3 + y ^ 5 / 30 := by
    have h1 := exp_ub_of_le_one (le_of_lt hy0) (by linarith)
    have h2 : 1 - y + y ^ 2 / 2 - y ^ 3 / 6 + y ^ 4 / 24 - y ^ 5 / 60 ≤ Real.exp (-y) := by
      have habs : |-y| ≤ 1 := by rw [abs_neg, abs_of_nonneg (le_of_lt hy0)]; linarith
      have h := Real.exp_bound habs (n := 5) (by norm_num)
      rw [abs_le] at h
      have hl := h.1
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, pow_zero,
        pow_one, Nat.cast_one, Nat.cast_mul, div_one, zero_add] at hl
      rw [abs_neg, abs_of_nonneg (le_of_lt hy0)] at hl
      have hy5 : 0 ≤ y ^ 5 := by positivity
      norm_num at hl
      linarith
    linarith
  have hsh_pos : 0 < Real.exp y - Real.exp (-y) := by
    have h1 := sinh_two_lb (le_of_lt hy0)
    have h2 : 0 ≤ y ^ 3 / 3 := by positivity
    linarith
  have hfirst : 192 / (100 * u ^ 3) ≤ (Real.exp y + Real.exp (-y)) / (Real.exp y - Real.exp (-y)) ^ 3 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hpow : (Real.exp y - Real.exp (-y)) ^ 3 ≤ (2 * y + y ^ 3 / 3 + y ^ 5 / 30) ^ 3 :=
      pow_le_pow_left₀ (le_of_lt hsh_pos) hsinh_ub 3
    have hy2 : y ^ 2 ≤ (85 / 100 : ℝ) ^ 2 := by nlinarith
    have h3 : 192 * (2 * y + y ^ 3 / 3 + y ^ 5 / 30) ^ 3 ≤ 100 * (2 * y) ^ 3 * (2 + y ^ 2 + y ^ 4 / 12) := by
      have hfac : 192 * (2 + y ^ 2 / 3 + y ^ 4 / 30) ^ 3 ≤ 800 * (2 + y ^ 2 + y ^ 4 / 12) := by
        set w := y ^ 2
        have hw0 : 0 ≤ w := by positivity
        have hw1 : w ≤ 7225 / 10000 := by dsimp only [w]; nlinarith
        have hlin : 2 + w / 3 + w ^ 2 / 30 ≤ 2 + 358 / 1000 * w := by nlinarith
        have hcube : (2 + w / 3 + w ^ 2 / 30) ^ 3 ≤ (2 + 358 / 1000 * w) ^ 3 :=
          pow_le_pow_left₀ (by positivity) hlin 3
        have hrew_w : y ^ 4 = w ^ 2 := by dsimp only [w]; ring
        rw [hrew_w]
        have hpoly : 192 * (2 + 358 / 1000 * w) ^ 3 ≤ 800 * (2 + w + w ^ 2 / 12) := by
          have hw3 : w ^ 3 ≤ (7225 / 10000 : ℝ) * w ^ 2 := by nlinarith
          nlinarith
        linarith
      have hy3 : 0 < y ^ 3 := by positivity
      calc 192 * (2 * y + y ^ 3 / 3 + y ^ 5 / 30) ^ 3
          = y ^ 3 * (192 * (2 + y ^ 2 / 3 + y ^ 4 / 30) ^ 3) := by ring
        _ ≤ y ^ 3 * (800 * (2 + y ^ 2 + y ^ 4 / 12)) := by nlinarith
        _ = 100 * (2 * y) ^ 3 * (2 + y ^ 2 + y ^ 4 / 12) := by ring
    have hu_eq : u = 2 * y := by dsimp only [y]; ring
    rw [hu_eq]
    have h4 : 100 * (2 * y) ^ 3 * (2 + y ^ 2 + y ^ 4 / 12) ≤
        (Real.exp y + Real.exp (-y)) * (100 * (2 * y) ^ 3) := by
      have : 0 ≤ 100 * (2 * y) ^ 3 := by positivity
      nlinarith
    linarith
  set z := 3 * u / 2
  have hz0 : 0 < z := by positivity
  have hz1 : z ≤ 255 / 100 := by dsimp only [z]; linarith
  have hshz : 2 * z + z ^ 3 / 3 ≤ Real.exp z - Real.exp (-z) := sinh_two_lb (le_of_lt hz0)
  have hshz_pos : 0 < Real.exp z - Real.exp (-z) := by
    have : 0 ≤ z ^ 3 / 3 := by positivity
    linarith
  have hcoshz_ub : Real.exp z + Real.exp (-z) ≤ 2 * (1 + z ^ 2 / 6) ^ 3 := by
    have hhalf := cosh_sub_one_ub (u := z / 2) (by linarith) (by linarith)
    have hsq : Real.exp z + Real.exp (-z) = (Real.exp (z / 2) + Real.exp (-(z / 2))) ^ 2 - 2 := by
      have h1 : Real.exp (z / 2) * Real.exp (z / 2) = Real.exp z := by
        rw [← Real.exp_add]; congr 1; ring
      have h2 : Real.exp (-(z / 2)) * Real.exp (-(z / 2)) = Real.exp (-z) := by
        rw [← Real.exp_add]; congr 1; ring
      have h3 : Real.exp (z / 2) * Real.exp (-(z / 2)) = 1 := by
        rw [← Real.exp_add]; simp
      nlinarith
    have hpos_c : 0 ≤ Real.exp (z / 2) + Real.exp (-(z / 2)) := by positivity
    have hpow := pow_le_pow_left₀ hpos_c (show Real.exp (z / 2) + Real.exp (-(z / 2)) ≤
        2 + (z / 2) ^ 2 + (z / 2) ^ 4 / 10 by linarith) 2
    have hz2_le : z ^ 2 ≤ (255 / 100 : ℝ) ^ 2 := by nlinarith
    have hz6_nn : 0 ≤ z ^ 6 := by positivity
    have hz8_le : z ^ 8 ≤ (255 / 100 : ℝ) ^ 2 * z ^ 6 := by nlinarith
    nlinarith [sq_nonneg (z ^ 2)]
  have hsecond : 9 * ((Real.exp z + Real.exp (-z)) / (Real.exp z - Real.exp (-z)) ^ 3) ≤
      2 / (3 * u ^ 3) := by
    have hpow : (2 * z * (1 + z ^ 2 / 6)) ^ 3 ≤ (Real.exp z - Real.exp (-z)) ^ 3 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 3
    have h1 : (Real.exp z + Real.exp (-z)) / (Real.exp z - Real.exp (-z)) ^ 3 ≤
        (2 * (1 + z ^ 2 / 6) ^ 3) / (2 * z * (1 + z ^ 2 / 6)) ^ 3 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      exact mul_le_mul hcoshz_ub hpow (by positivity) (by positivity)
    have h2 : (2 * (1 + z ^ 2 / 6) ^ 3) / (2 * z * (1 + z ^ 2 / 6)) ^ 3 = 1 / (4 * z ^ 3) := by
      have hne : (1 + z ^ 2 / 6) ≠ 0 := by positivity
      field_simp
      ring
    have hz_eq : 4 * z ^ 3 = 27 / 2 * u ^ 3 := by dsimp only [z]; ring
    rw [h2, hz_eq] at h1
    have : 9 * (1 / (27 / 2 * u ^ 3)) = 2 / (3 * u ^ 3) := by field_simp; ring
    linarith
  have hdiff : 125 / (100 * u ^ 3) ≤ 192 / (100 * u ^ 3) - 2 / (3 * u ^ 3) := by
    have hu3 : 0 < u ^ 3 := by positivity
    rw [show 192 / (100 * u ^ 3) - 2 / (3 * u ^ 3) = (192 / 100 - 2 / 3) / u ^ 3 by ring]
    rw [show 125 / (100 * u ^ 3) = (125 / 100) / u ^ 3 by ring]
    exact div_le_div_of_nonneg_right (by norm_num) (le_of_lt hu3)
  linarith

lemma exp_d3_all_le {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 17 / 10) :
    Real.exp (-u) * (1 + 4 * Real.exp (-u) + Real.exp (-u) ^ 2) / (1 - Real.exp (-u)) ^ 4 ≤
      625 / (100 * u ^ 4) := by
  have hrew : Real.exp (-u) * (1 + 4 * Real.exp (-u) + Real.exp (-u) ^ 2) / (1 - Real.exp (-u)) ^ 4 =
      (Real.exp u + 4 + Real.exp (-u)) / (Real.exp (u / 2) - Real.exp (-(u / 2))) ^ 4 := by
    have hlt : Real.exp (-u) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hne1 : 1 - Real.exp (-u) ≠ 0 := by linarith
    have hsh : 0 < Real.exp (u / 2) - Real.exp (-(u / 2)) := by
      have h1 := sinh_two_lb (y := u / 2) (by linarith)
      have h2 : 0 ≤ (u / 2) ^ 3 / 3 := by positivity
      linarith
    have hne2 : Real.exp (u / 2) - Real.exp (-(u / 2)) ≠ 0 := ne_of_gt hsh
    have hm1 : Real.exp (u / 2) * Real.exp (-(u / 2)) = 1 := by rw [← Real.exp_add]; simp
    have hm2 : Real.exp (-(u / 2)) * Real.exp (-(u / 2)) = Real.exp (-u) := by
      rw [← Real.exp_add]; congr 1; ring
    have hm3 : Real.exp (u / 2) * Real.exp (u / 2) = Real.exp u := by
      rw [← Real.exp_add]; congr 1; ring
    have hm4 : Real.exp u * Real.exp (-u) = 1 := by rw [← Real.exp_add]; simp
    have h3 : (1 - Real.exp (-u)) * Real.exp (u / 2) = Real.exp (u / 2) - Real.exp (-(u / 2)) := by
      calc (1 - Real.exp (-u)) * Real.exp (u / 2)
          = Real.exp (u / 2) - (Real.exp (-(u / 2)) * Real.exp (-(u / 2))) * Real.exp (u / 2) := by
              rw [hm2]; ring
        _ = Real.exp (u / 2) - Real.exp (-(u / 2)) * (Real.exp (u / 2) * Real.exp (-(u / 2))) := by ring
        _ = Real.exp (u / 2) - Real.exp (-(u / 2)) := by rw [hm1]; ring
    field_simp
    rw [← h3]
    have h4 : Real.exp (-u) * Real.exp (u / 2) ^ 4 = Real.exp u := by
      calc Real.exp (-u) * Real.exp (u / 2) ^ 4
          = Real.exp (-u) * ((Real.exp (u / 2) * Real.exp (u / 2)) * (Real.exp (u / 2) * Real.exp (u / 2))) := by ring
        _ = (Real.exp u * Real.exp (-u)) * Real.exp u := by rw [hm3]; ring
        _ = Real.exp u := by rw [hm4]; ring
    calc Real.exp (-u) * (1 + Real.exp (-u) * 4 + Real.exp (-u) ^ 2) *
          ((1 - Real.exp (-u)) * Real.exp (u / 2)) ^ 4
        = (1 - Real.exp (-u)) ^ 4 * ((1 + 4 * Real.exp (-u) + Real.exp (-u) ^ 2) *
            (Real.exp (-u) * Real.exp (u / 2) ^ 4)) := by ring
      _ = (1 - Real.exp (-u)) ^ 4 * ((1 + 4 * Real.exp (-u) + Real.exp (-u) ^ 2) * Real.exp u) := by rw [h4]
      _ = (1 - Real.exp (-u)) ^ 4 * (Real.exp u + 4 * (Real.exp u * Real.exp (-u)) +
            (Real.exp u * Real.exp (-u)) * Real.exp (-u)) := by ring
      _ = (1 - Real.exp (-u)) ^ 4 * (Real.exp u + 4 + Real.exp (-u)) := by rw [hm4]; ring
  rw [hrew]
  have hnum : Real.exp u + 4 + Real.exp (-u) ≤ 6 + u ^ 2 + u ^ 4 / 10 := by
    have := cosh_sub_one_ub (le_of_lt hu0) hu1; linarith
  have hsh : u * (1 + u ^ 2 / 24) ≤ Real.exp (u / 2) - Real.exp (-(u / 2)) := by
    have := sinh_two_lb (y := u / 2) (by linarith); linarith
  have hden : u ^ 4 * (1 + u ^ 2 / 6 + u ^ 4 / 96) ≤ (Real.exp (u / 2) - Real.exp (-(u / 2))) ^ 4 := by
    have hpow := pow_le_pow_left₀ (by positivity) hsh 4
    have h4 : u ^ 4 * (1 + u ^ 2 / 6 + u ^ 4 / 96) ≤ (u * (1 + u ^ 2 / 24)) ^ 4 := by
      have : (u * (1 + u ^ 2 / 24)) ^ 4 - u ^ 4 * (1 + u ^ 2 / 6 + u ^ 4 / 96) =
          u ^ 4 * (u ^ 6 / 3456 + u ^ 8 / 331776) := by ring
      have hnn : 0 ≤ u ^ 4 * (u ^ 6 / 3456 + u ^ 8 / 331776) := by positivity
      linarith
    linarith
  have hden_pos : 0 < (Real.exp (u / 2) - Real.exp (-(u / 2))) ^ 4 := by
    have : 0 < u ^ 4 * (1 + u ^ 2 / 6 + u ^ 4 / 96) := by positivity
    linarith
  rw [div_le_div_iff₀ hden_pos (by positivity)]
  have hu2_le : u ^ 2 ≤ 289 / 100 := by nlinarith
  have hu4_pos : 0 < u ^ 4 := by positivity
  have hpoly : (6 + u ^ 2 + u ^ 4 / 10) * (100 * u ^ 4) ≤ 625 * (u ^ 4 * (1 + u ^ 2 / 6 + u ^ 4 / 96)) := by
    have hdiff : 625 * (u ^ 4 * (1 + u ^ 2 / 6 + u ^ 4 / 96)) - (6 + u ^ 2 + u ^ 4 / 10) * (100 * u ^ 4) =
        u ^ 4 * (25 + 25 / 6 * u ^ 2 - 335 / 96 * u ^ 4) := by ring
    have hu4_le : u ^ 4 ≤ (289 / 100 : ℝ) ^ 2 := by nlinarith
    have hpos : 0 ≤ 25 + 25 / 6 * u ^ 2 - 335 / 96 * u ^ 4 := by nlinarith
    have : 0 ≤ u ^ 4 * (25 + 25 / 6 * u ^ 2 - 335 / 96 * u ^ 4) := mul_nonneg (le_of_lt hu4_pos) hpos
    linarith
  have hmul : (Real.exp u + 4 + Real.exp (-u)) * (100 * u ^ 4) ≤ (6 + u ^ 2 + u ^ 4 / 10) * (100 * u ^ 4) := by
    nlinarith
  linarith

lemma exp_d3_sub_ge {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) :
    155 / (100 * u ^ 4) ≤
      27 * (Real.exp (-3 * u) * (1 + 4 * Real.exp (-3 * u) + Real.exp (-3 * u) ^ 2) /
        (1 - Real.exp (-3 * u)) ^ 4) := by
  set w := 3 * u
  have hw0 : 0 < w := by positivity
  have hw1 : w ≤ 3 := by dsimp only [w]; linarith
  have hrew : Real.exp (-w) * (1 + 4 * Real.exp (-w) + Real.exp (-w) ^ 2) / (1 - Real.exp (-w)) ^ 4 =
      (Real.exp w + 4 + Real.exp (-w)) / (Real.exp (w / 2) - Real.exp (-(w / 2))) ^ 4 := by
    have hlt : Real.exp (-w) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hne1 : 1 - Real.exp (-w) ≠ 0 := by linarith
    have hsh : 0 < Real.exp (w / 2) - Real.exp (-(w / 2)) := by
      have h1 := sinh_two_lb (y := w / 2) (by linarith)
      have h2 : 0 ≤ (w / 2) ^ 3 / 3 := by positivity
      linarith
    have hne2 : Real.exp (w / 2) - Real.exp (-(w / 2)) ≠ 0 := ne_of_gt hsh
    have hm1 : Real.exp (w / 2) * Real.exp (-(w / 2)) = 1 := by rw [← Real.exp_add]; simp
    have hm2 : Real.exp (-(w / 2)) * Real.exp (-(w / 2)) = Real.exp (-w) := by
      rw [← Real.exp_add]; congr 1; ring
    have hm3 : Real.exp (w / 2) * Real.exp (w / 2) = Real.exp w := by
      rw [← Real.exp_add]; congr 1; ring
    have hm4 : Real.exp w * Real.exp (-w) = 1 := by rw [← Real.exp_add]; simp
    have h3 : (1 - Real.exp (-w)) * Real.exp (w / 2) = Real.exp (w / 2) - Real.exp (-(w / 2)) := by
      calc (1 - Real.exp (-w)) * Real.exp (w / 2)
          = Real.exp (w / 2) - (Real.exp (-(w / 2)) * Real.exp (-(w / 2))) * Real.exp (w / 2) := by
              rw [hm2]; ring
        _ = Real.exp (w / 2) - Real.exp (-(w / 2)) * (Real.exp (w / 2) * Real.exp (-(w / 2))) := by ring
        _ = Real.exp (w / 2) - Real.exp (-(w / 2)) := by rw [hm1]; ring
    field_simp
    rw [← h3]
    have h4 : Real.exp (-w) * Real.exp (w / 2) ^ 4 = Real.exp w := by
      calc Real.exp (-w) * Real.exp (w / 2) ^ 4
          = Real.exp (-w) * ((Real.exp (w / 2) * Real.exp (w / 2)) * (Real.exp (w / 2) * Real.exp (w / 2))) := by ring
        _ = (Real.exp w * Real.exp (-w)) * Real.exp w := by rw [hm3]; ring
        _ = Real.exp w := by rw [hm4]; ring
    calc Real.exp (-w) * (1 + Real.exp (-w) * 4 + Real.exp (-w) ^ 2) *
          ((1 - Real.exp (-w)) * Real.exp (w / 2)) ^ 4
        = (1 - Real.exp (-w)) ^ 4 * ((1 + 4 * Real.exp (-w) + Real.exp (-w) ^ 2) *
            (Real.exp (-w) * Real.exp (w / 2) ^ 4)) := by ring
      _ = (1 - Real.exp (-w)) ^ 4 * ((1 + 4 * Real.exp (-w) + Real.exp (-w) ^ 2) * Real.exp w) := by rw [h4]
      _ = (1 - Real.exp (-w)) ^ 4 * (Real.exp w + 4 * (Real.exp w * Real.exp (-w)) +
            (Real.exp w * Real.exp (-w)) * Real.exp (-w)) := by ring
      _ = (1 - Real.exp (-w)) ^ 4 * (Real.exp w + 4 + Real.exp (-w)) := by rw [hm4]; ring
  have hrew' : Real.exp (-3 * u) * (1 + 4 * Real.exp (-3 * u) + Real.exp (-3 * u) ^ 2) /
      (1 - Real.exp (-3 * u)) ^ 4 =
      (Real.exp w + 4 + Real.exp (-w)) / (Real.exp (w / 2) - Real.exp (-(w / 2))) ^ 4 := by
    simpa [w] using hrew
  rw [hrew']
  -- Lower bound numerator: `6 + w^2 + w^4/12 ≤ exp w + 4 + exp(-w)`
  have hnum : 6 + w ^ 2 + w ^ 4 / 12 ≤ Real.exp w + 4 + Real.exp (-w) := by
    have := cosh_sub_one_lb (le_of_lt hw0); linarith
  -- Upper bound denominator: `(exp(w/2) - exp(-w/2))^4 = (exp w + exp(-w) - 2)^2`,
  -- and `exp(w/2) + exp(-w/2) ≤ 2 + (w/2)^2 + (w/2)^4/10` (since w/2 ≤ 1.5 ≤ 1.7!).
  have hhalf := cosh_sub_one_ub (u := w / 2) (by linarith) (by linarith)
  have hsq : Real.exp w + Real.exp (-w) - 2 = (Real.exp (w / 2) + Real.exp (-(w / 2))) ^ 2 - 4 := by
    have h1 : Real.exp (w / 2) * Real.exp (w / 2) = Real.exp w := by
      rw [← Real.exp_add]; congr 1; ring
    have h2 : Real.exp (-(w / 2)) * Real.exp (-(w / 2)) = Real.exp (-w) := by
      rw [← Real.exp_add]; congr 1; ring
    have h3 : Real.exp (w / 2) * Real.exp (-(w / 2)) = 1 := by
      rw [← Real.exp_add]; simp
    nlinarith
  have hsh_sq : (Real.exp (w / 2) - Real.exp (-(w / 2))) ^ 2 = Real.exp w + Real.exp (-w) - 2 := by
    have h1 : Real.exp (w / 2) * Real.exp (w / 2) = Real.exp w := by
      rw [← Real.exp_add]; congr 1; ring
    have h2 : Real.exp (-(w / 2)) * Real.exp (-(w / 2)) = Real.exp (-w) := by
      rw [← Real.exp_add]; congr 1; ring
    have h3 : Real.exp (w / 2) * Real.exp (-(w / 2)) = 1 := by
      rw [← Real.exp_add]; simp
    nlinarith
  have hsh_sq_ub : Real.exp w + Real.exp (-w) - 2 ≤ w ^ 2 * (1 + 3 / 25 * w ^ 2) := by
    have hpow := pow_le_pow_left₀ (by positivity : 0 ≤ Real.exp (w / 2) + Real.exp (-(w / 2)))
      (show Real.exp (w / 2) + Real.exp (-(w / 2)) ≤ 2 + (w / 2) ^ 2 + (w / 2) ^ 4 / 10 by linarith) 2
    have hexp_p : (2 + (w / 2) ^ 2 + (w / 2) ^ 4 / 10) ^ 2 - 4 =
        w ^ 2 + 7 / 80 * w ^ 4 + 1 / 320 * w ^ 6 + 1 / 25600 * w ^ 8 := by ring
    have hw2_le : w ^ 2 ≤ 9 := by nlinarith
    have hw4_nn : 0 ≤ w ^ 4 := by positivity
    have hw6_le : w ^ 6 ≤ 9 * w ^ 4 := by nlinarith
    have hw8_le : w ^ 8 ≤ 81 * w ^ 4 := by nlinarith
    nlinarith
  have hden_ub : (Real.exp (w / 2) - Real.exp (-(w / 2))) ^ 4 ≤
      (w ^ 2 * (1 + 3 / 25 * w ^ 2)) ^ 2 := by
    have h4 : (Real.exp (w / 2) - Real.exp (-(w / 2))) ^ 4 =
        ((Real.exp (w / 2) - Real.exp (-(w / 2))) ^ 2) ^ 2 := by ring
    rw [h4, hsh_sq]
    have hnn : 0 ≤ Real.exp w + Real.exp (-w) - 2 := by
      have h1 := cosh_sub_one_lb (le_of_lt hw0)
      have h2 : 0 ≤ w ^ 2 + w ^ 4 / 12 := by positivity
      linarith
    exact pow_le_pow_left₀ hnn hsh_sq_ub 2
  have hden_pos : 0 < (Real.exp (w / 2) - Real.exp (-(w / 2))) ^ 4 := by
    have h1 := sinh_two_lb (y := w / 2) (by linarith)
    have h2 : 0 ≤ (w / 2) ^ 3 / 3 := by positivity
    have h3 : 0 < Real.exp (w / 2) - Real.exp (-(w / 2)) := by linarith
    positivity
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) hden_pos]
  have hw_eq : w ^ 4 = 81 * u ^ 4 := by dsimp only [w]; ring
  have hpoly : 155 * (w ^ 2 * (1 + 3 / 25 * w ^ 2)) ^ 2 ≤
      27 * (6 + w ^ 2 + w ^ 4 / 12) * (100 * u ^ 4) := by
    have hrew_u : 100 * u ^ 4 = 100 / 81 * w ^ 4 := by linarith
    rw [hrew_u]
    have hdiff : 27 * (6 + w ^ 2 + w ^ 4 / 12) * (100 / 81 * w ^ 4) -
        155 * (w ^ 2 * (1 + 3 / 25 * w ^ 2)) ^ 2 =
        w ^ 4 * (45 - 58 / 15 * w ^ 2 + 614 / 1125 * w ^ 4) := by ring
    have hpos : 0 ≤ 45 - 58 / 15 * w ^ 2 + 614 / 1125 * w ^ 4 := by
      nlinarith [sq_nonneg (w ^ 2 - 4)]
    have hw4_pos : 0 ≤ w ^ 4 := by positivity
    have := mul_nonneg hw4_pos hpos
    linarith
  have h1 : 155 * (Real.exp (w / 2) - Real.exp (-(w / 2))) ^ 4 ≤
      155 * (w ^ 2 * (1 + 3 / 25 * w ^ 2)) ^ 2 := by nlinarith
  have h2 : 27 * (6 + w ^ 2 + w ^ 4 / 12) * (100 * u ^ 4) ≤
      27 * (Real.exp w + 4 + Real.exp (-w)) * (100 * u ^ 4) := by
    have : 0 ≤ 100 * u ^ 4 := by positivity
    nlinarith
  linarith

/-- Exact closed-form for `∑_{d=1}^D d * x^d`. -/
lemma sum_Icc_mul_pow (D : ℕ) (x : ℝ) :
    (1 - x) ^ 2 * ∑ d ∈ Finset.Icc 1 D, (d : ℝ) * x ^ d =
      x - (D + 1 : ℝ) * x ^ (D + 1) + (D : ℝ) * x ^ (D + 2) := by
  induction D with
  | zero => simp
  | succ D ih =>
    rw [Finset.sum_Icc_succ_top (by omega), mul_add, ih]
    push_cast
    ring

/-- Exact closed-form for `∑_{d=1}^D d^2 * x^d`. -/
lemma sum_Icc_sq_mul_pow (D : ℕ) (x : ℝ) :
    (1 - x) ^ 3 * ∑ d ∈ Finset.Icc 1 D, (d : ℝ) ^ 2 * x ^ d =
      x * (1 + x) - ((D + 1 : ℝ) ^ 2 * x ^ (D + 1) - (2 * (D : ℝ) ^ 2 + 2 * D - 1) * x ^ (D + 2) +
        (D : ℝ) ^ 2 * x ^ (D + 3)) := by
  induction D with
  | zero => simp; ring
  | succ D ih =>
    rw [Finset.sum_Icc_succ_top (by omega), mul_add, ih]
    push_cast
    ring

/-- Exact closed-form for `∑_{d=1}^D d^3 * x^d`. -/
lemma sum_Icc_cube_mul_pow (D : ℕ) (x : ℝ) :
    (1 - x) ^ 4 * ∑ d ∈ Finset.Icc 1 D, (d : ℝ) ^ 3 * x ^ d =
      x * (1 + 4 * x + x ^ 2) -
        ((D + 1 : ℝ) ^ 3 * x ^ (D + 1) - (3 * (D : ℝ) ^ 3 + 6 * D ^ 2 - 4) * x ^ (D + 2) +
          (3 * (D : ℝ) ^ 3 + 3 * D ^ 2 - 3 * D + 1) * x ^ (D + 3) - (D : ℝ) ^ 3 * x ^ (D + 4)) := by
  induction D with
  | zero => simp; ring
  | succ D ih =>
    rw [Finset.sum_Icc_succ_top (by omega), mul_add, ih]
    push_cast
    ring

lemma sum_Icc_mul_pow_le (D : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    ∑ d ∈ Finset.Icc 1 D, (d : ℝ) * x ^ d ≤ x / (1 - x) ^ 2 := by
  have h1 := sum_Icc_mul_pow D x
  have hpos : 0 < (1 - x) ^ 2 := by nlinarith
  rw [le_div_iff₀' hpos, h1]
  have hxD : 0 ≤ x ^ (D + 1) := by positivity
  have : (D + 1 : ℝ) * x ^ (D + 1) - (D : ℝ) * x ^ (D + 2) =
      x ^ (D + 1) * (1 + (D : ℝ) * (1 - x)) := by ring
  have hnn : 0 ≤ x ^ (D + 1) * (1 + (D : ℝ) * (1 - x)) := by
    apply mul_nonneg hxD
    have : 0 ≤ (D : ℝ) * (1 - x) := by positivity
    linarith
  linarith

lemma sum_Icc_sq_mul_pow_le (D : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    ∑ d ∈ Finset.Icc 1 D, (d : ℝ) ^ 2 * x ^ d ≤ x * (1 + x) / (1 - x) ^ 3 := by
  have h1 := sum_Icc_sq_mul_pow D x
  have hpos : 0 < (1 - x) ^ 3 := by positivity
  rw [le_div_iff₀' hpos, h1]
  have hxD : 0 ≤ x ^ (D + 1) := by positivity
  have hrew : (D + 1 : ℝ) ^ 2 * x ^ (D + 1) - (2 * (D : ℝ) ^ 2 + 2 * D - 1) * x ^ (D + 2) +
      (D : ℝ) ^ 2 * x ^ (D + 3) =
      x ^ (D + 1) * ((D : ℝ) ^ 2 * (1 - x) ^ 2 + 2 * (D : ℝ) * (1 - x) + (1 + x)) := by
    ring
  have hnn : 0 ≤ x ^ (D + 1) * ((D : ℝ) ^ 2 * (1 - x) ^ 2 + 2 * (D : ℝ) * (1 - x) + (1 + x)) := by
    have : 0 ≤ 1 - x := by linarith
    positivity
  linarith

lemma sum_Icc_cube_mul_pow_le (D : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    ∑ d ∈ Finset.Icc 1 D, (d : ℝ) ^ 3 * x ^ d ≤ x * (1 + 4 * x + x ^ 2) / (1 - x) ^ 4 := by
  have h1 := sum_Icc_cube_mul_pow D x
  have hpos : 0 < (1 - x) ^ 4 := by positivity
  rw [le_div_iff₀' hpos, h1]
  have hrew : (D + 1 : ℝ) ^ 3 * x ^ (D + 1) - (3 * (D : ℝ) ^ 3 + 6 * D ^ 2 - 4) * x ^ (D + 2) +
      (3 * (D : ℝ) ^ 3 + 3 * D ^ 2 - 3 * D + 1) * x ^ (D + 3) - (D : ℝ) ^ 3 * x ^ (D + 4) =
      x ^ (D + 1) * ((D : ℝ) ^ 3 * (1 - x) ^ 3 + 3 * (D : ℝ) ^ 2 * (1 - x) ^ 2 +
        3 * (D : ℝ) * (1 - x) * (1 + x) + (1 + 4 * x + x ^ 2)) := by
    ring
  have hnn : 0 ≤ x ^ (D + 1) * ((D : ℝ) ^ 3 * (1 - x) ^ 3 + 3 * (D : ℝ) ^ 2 * (1 - x) ^ 2 +
      3 * (D : ℝ) * (1 - x) * (1 + x) + (1 + 4 * x + x ^ 2)) := by
    have : 0 ≤ 1 - x := by linarith
    positivity
  linarith

/-- Splitting `∑_{d ∈ Icc 1 D, 3 ∤ d} f d = ∑_{d ∈ Icc 1 D} f d - ∑_{j ∈ Icc 1 (D / 3)} f (3 * j)`. -/
lemma sum_Icc_not_dvd_three (D : ℕ) (f : ℕ → ℝ) :
    ∑ d ∈ (Finset.Icc 1 D).filter (fun d => ¬ 3 ∣ d), f d =
      (∑ d ∈ Finset.Icc 1 D, f d) - ∑ j ∈ Finset.Icc 1 (D / 3), f (3 * j) := by
  have hpart := (Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 D) (fun d => ¬ 3 ∣ d) f).symm
  have hmul : ∑ d ∈ (Finset.Icc 1 D).filter (fun d => ¬ ¬ 3 ∣ d), f d =
      ∑ j ∈ Finset.Icc 1 (D / 3), f (3 * j) := by
    refine Finset.sum_bij (fun d _ => d / 3) ?_ ?_ ?_ ?_
    · intro d hd
      rw [Finset.mem_filter, Finset.mem_Icc, not_not] at hd
      rw [Finset.mem_Icc]
      rcases hd.2 with ⟨k, rfl⟩
      omega
    · intro d₁ hd₁ d₂ hd₂ h
      rw [Finset.mem_filter, not_not] at hd₁ hd₂
      rcases hd₁.2 with ⟨k₁, rfl⟩
      rcases hd₂.2 with ⟨k₂, rfl⟩
      omega
    · intro j hj
      rw [Finset.mem_Icc] at hj
      refine ⟨3 * j, ?_, by omega⟩
      rw [Finset.mem_filter, Finset.mem_Icc, not_not]
      exact ⟨⟨by omega, by omega⟩, ⟨j, rfl⟩⟩
    · intro d hd
      rw [Finset.mem_filter, not_not] at hd
      rcases hd.2 with ⟨k, rfl⟩
      congr 1; omega
  linarith

lemma exp_neg_eight_le : Real.exp (-8 : ℝ) ≤ 1 / 2900 := by
  have h1 : (163 / 60 : ℝ) ≤ Real.exp 1 := by
    have := exp_taylor_lb6 (u := 1) (by norm_num)
    linarith
  have h8 : (2900 : ℝ) ≤ Real.exp 8 := by
    have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 163 / 60) h1 8
    rw [← Real.exp_nat_mul] at hpow
    have hnum : (2900 : ℝ) ≤ (163 / 60 : ℝ) ^ 8 := by norm_num
    simpa using le_trans hnum hpow
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ (by norm_num) h8

lemma tail_exp_bounds {w : ℝ} (hw : 8 ≤ w) :
    Real.exp (-w) ≤ 1 / 2900 ∧ w * Real.exp (-w) ≤ 8 / 2900 ∧ w ^ 2 * Real.exp (-w) ≤ 64 / 2900 := by
  have hsplit : Real.exp w = Real.exp 8 * Real.exp (w - 8) := by
    rw [← Real.exp_add]; congr 1; ring
  have h8 : (2900 : ℝ) ≤ Real.exp 8 := by
    have h := exp_neg_eight_le
    rw [Real.exp_neg, one_div, inv_le_inv₀ (Real.exp_pos 8) (by norm_num)] at h
    exact h
  have hd : 0 ≤ w - 8 := by linarith
  have h1 : 1 + (w - 8) ≤ Real.exp (w - 8) := by linarith [Real.add_one_le_exp (w - 8)]
  have h2 : 1 + (w - 8) + (w - 8) ^ 2 / 2 ≤ Real.exp (w - 8) := by
    have := exp_taylor_lb6 hd
    have : 0 ≤ (w - 8) ^ 3 / 6 + (w - 8) ^ 4 / 24 + (w - 8) ^ 5 / 120 := by positivity
    linarith
  refine ⟨?_, ?_, ?_⟩
  · exact le_trans (Real.exp_le_exp.mpr (by linarith)) exp_neg_eight_le
  · rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos w) (by norm_num)]
    have hexp : 2900 * (w - 7) ≤ Real.exp w := by
      rw [hsplit]
      have : 0 ≤ 1 + (w - 8) := by linarith
      nlinarith
    nlinarith
  · rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos w) (by norm_num)]
    have hexp : 2900 * (1 + (w - 8) + (w - 8) ^ 2 / 2) ≤ Real.exp w := by
      rw [hsplit]
      have : 0 ≤ 1 + (w - 8) + (w - 8) ^ 2 / 2 := by positivity
      nlinarith
    nlinarith [sq_nonneg (w - 8)]

lemma inv_one_sub_exp_neg_le {u : ℝ} (hu : 0 < u) :
    1 / (1 - Real.exp (-u)) ≤ 1 / u + 1 := by
  have hpos : 0 < 1 - Real.exp (-u) := by
    have := Real.exp_lt_one_iff.mpr (by linarith : -u < 0); linarith
  have h1 : Real.exp u - 1 ≥ u := by linarith [Real.add_one_le_exp u]
  have hrew : 1 / (1 - Real.exp (-u)) = 1 + 1 / (Real.exp u - 1) := by
    have hne1 : 1 - Real.exp (-u) ≠ 0 := ne_of_gt hpos
    have hne2 : Real.exp u - 1 ≠ 0 := by linarith
    have hm : Real.exp u * Real.exp (-u) = 1 := by rw [← Real.exp_add]; simp
    field_simp
    linarith
  rw [hrew]
  have : 1 / (Real.exp u - 1) ≤ 1 / u := one_div_le_one_div_of_le hu h1
  linarith

lemma sqrt_sub_ge_quad {n k : ℕ} (hn : 0 < n) (hk : 4 * k ≤ n) :
    Real.sqrt (n - k : ℕ) - Real.sqrt n ≥
      -(k : ℝ) / (2 * Real.sqrt n) - (k : ℝ) ^ 2 / (6 * (n : ℝ) * Real.sqrt n) := by
  have hkn : k ≤ n := by omega
  have hnr : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsq : 0 < Real.sqrt n := Real.sqrt_pos.mpr hnr
  have hsub : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub hkn
  rw [hsub]
  set u : ℝ := (k : ℝ) / (n : ℝ)
  have hu0 : 0 ≤ u := by positivity
  have hu1 : u ≤ 1 / 4 := by
    dsimp only [u]; rw [div_le_iff₀ hnr]
    have : (4 : ℝ) * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk
    linarith
  have h1 : 1 - u / 2 - u ^ 2 / 6 ≤ Real.sqrt (1 - u) := by
    have hnn : 0 ≤ 1 - u / 2 - u ^ 2 / 6 := by nlinarith
    rw [← Real.sqrt_sq hnn]
    apply Real.sqrt_le_sqrt
    have hdiff : (1 - u) - (1 - u / 2 - u ^ 2 / 6) ^ 2 =
        u ^ 2 * (3 - 6 * u - u ^ 2) / 36 := by ring
    have hpos : 0 ≤ u ^ 2 * (3 - 6 * u - u ^ 2) / 36 := by
      have : 0 ≤ 3 - 6 * u - u ^ 2 := by nlinarith
      positivity
    linarith
  have hmul : Real.sqrt ((n : ℝ) - (k : ℝ)) = Real.sqrt n * Real.sqrt (1 - u) := by
    rw [← Real.sqrt_mul (le_of_lt hnr)]
    congr 1
    dsimp only [u]
    field_simp
  rw [hmul]
  have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hsq)
  have hrhs : Real.sqrt n * (1 - u / 2 - u ^ 2 / 6) =
      Real.sqrt n - (k : ℝ) / (2 * Real.sqrt n) - (k : ℝ) ^ 2 / (6 * (n : ℝ) * Real.sqrt n) := by
    dsimp only [u]
    have hsq2 : Real.sqrt n ^ 2 = (n : ℝ) := Real.sq_sqrt (le_of_lt hnr)
    field_simp
    rw [hsq2]
    ring
  rw [hrhs] at h2
  rw [neg_div]
  linarith

/-- Finite harmonic / Basel partial sum bounds for `M = 45`. -/
lemma sum_inv_sq_45_ge : (16229 / 10000 : ℝ) ≤ ∑ m ∈ Finset.Icc (1 : ℕ) 45, (1 : ℝ) / (m : ℝ) ^ 2 := by
  norm_num [Finset.sum_Icc_succ_top]

lemma sum_inv_45_le : ∑ m ∈ Finset.Icc (1 : ℕ) 45, (1 : ℝ) / (m : ℝ) ≤ (44 / 10 : ℝ) := by
  norm_num [Finset.sum_Icc_succ_top]

lemma sum_inv_sq_27_le : ∑ m ∈ Finset.Icc (1 : ℕ) 27, (1 : ℝ) / (m : ℝ) ^ 2 ≤ (1609 / 1000 : ℝ) := by
  norm_num [Finset.sum_Icc_succ_top]

lemma sum_inv_sq_28_45_le : ∑ m ∈ Finset.Icc (28 : ℕ) 45, (1 : ℝ) / (m : ℝ) ^ 2 ≤ (15 / 1000 : ℝ) := by
  norm_num [Finset.sum_Icc_succ_top]

lemma sum_3reg_d1_ge {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 17 / 10) {D : ℕ}
    (hw_ge : 8 ≤ ((D : ℝ) + 1) * u) :
    2 / (3 * u ^ 2) - (9 / 2900 / u ^ 2 + 10 / 2900 / u + 1 / 2900) ≤
      ∑ d ∈ (Finset.Icc 1 D).filter (fun d => ¬ 3 ∣ d), (d : ℝ) * (Real.exp (-u)) ^ d := by
  set x : ℝ := Real.exp (-u)
  have hx0 : 0 < x := Real.exp_pos (-u)
  have hx1 : x < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h1mx_pos : 0 < 1 - x := by linarith
  have htail := tail_exp_bounds hw_ge
  have hxD : x ^ (D + 1) = Real.exp (-(((D : ℝ) + 1) * u)) := by
    dsimp only [x]; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hinv := inv_one_sub_exp_neg_le hu0
  rw [sum_Icc_not_dvd_three]
  have hfull : ∑ d ∈ Finset.Icc 1 D, (d : ℝ) * x ^ d =
      x / (1 - x) ^ 2 - ((D + 1 : ℝ) * x ^ (D + 1) / (1 - x) + x ^ (D + 2) / (1 - x) ^ 2) := by
    have h1 := sum_Icc_mul_pow D x
    have hne : (1 - x) ≠ 0 := ne_of_gt h1mx_pos
    have hdiv : ∑ d ∈ Finset.Icc 1 D, (d : ℝ) * x ^ d =
        (x - (D + 1 : ℝ) * x ^ (D + 1) + (D : ℝ) * x ^ (D + 2)) / (1 - x) ^ 2 := by
      rw [eq_div_iff (pow_ne_zero 2 hne)]; linarith
    rw [hdiv]; field_simp; ring
  have h3sub : ∑ j ∈ Finset.Icc 1 (D / 3), ((3 * j : ℕ) : ℝ) * x ^ (3 * j) ≤
      3 * Real.exp (-3 * u) / (1 - Real.exp (-3 * u)) ^ 2 := by
    have hx3 : x ^ 3 = Real.exp (-3 * u) := by
      dsimp only [x]; rw [← Real.exp_nat_mul]; congr 1; ring
    have hrew : ∑ j ∈ Finset.Icc 1 (D / 3), ((3 * j : ℕ) : ℝ) * x ^ (3 * j) =
        3 * ∑ j ∈ Finset.Icc 1 (D / 3), (j : ℝ) * (x ^ 3) ^ j := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _
      push_cast; rw [pow_mul]; ring
    rw [hrew, hx3]
    have hx3_0 : 0 ≤ Real.exp (-3 * u) := le_of_lt (Real.exp_pos _)
    have hx3_1 : Real.exp (-3 * u) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hle := sum_Icc_mul_pow_le (D / 3) hx3_0 hx3_1
    have h3 : 3 * (Real.exp (-3 * u) / (1 - Real.exp (-3 * u)) ^ 2) =
        3 * Real.exp (-3 * u) / (1 - Real.exp (-3 * u)) ^ 2 := by ring
    linarith
  have htail1 : (D + 1 : ℝ) * x ^ (D + 1) / (1 - x) + x ^ (D + 2) / (1 - x) ^ 2 ≤
      9 / 2900 / u ^ 2 + 10 / 2900 / u + 1 / 2900 := by
    have htermA : (D + 1 : ℝ) * x ^ (D + 1) / (1 - x) ≤ 8 / 2900 * (1 / u + 1) / u := by
      have h1 : (D + 1 : ℝ) * x ^ (D + 1) = (((D : ℝ) + 1) * u) * Real.exp (-(((D : ℝ) + 1) * u)) / u := by
        rw [hxD]; field_simp
      rw [h1, div_eq_mul_inv ((((D : ℝ) + 1) * u * Real.exp (-(((D : ℝ) + 1) * u))) / u)]
      rw [show (8 / 2900 * (1 / u + 1)) / u = (8 / 2900 / u) * (1 / u + 1) by ring]
      have ha : (((D : ℝ) + 1) * u) * Real.exp (-(((D : ℝ) + 1) * u)) / u ≤ 8 / 2900 / u :=
        div_le_div_of_nonneg_right htail.2.1 (le_of_lt hu0)
      have hb : (1 - x)⁻¹ ≤ 1 / u + 1 := by simpa [one_div] using hinv
      exact mul_le_mul ha hb (by positivity) (by positivity)
    have htermB : x ^ (D + 2) / (1 - x) ^ 2 ≤ 1 / 2900 * (1 / u + 1) ^ 2 := by
      have hxD2 : x ^ (D + 2) ≤ 1 / 2900 := by
        have hlt1 : x ^ (D + 2) ≤ x ^ (D + 1) := by
          rw [pow_succ]; exact mul_le_of_le_one_right (by positivity) (le_of_lt hx1)
        rw [hxD] at hlt1
        exact le_trans hlt1 htail.1
      have hinv2 : 1 / (1 - x) ^ 2 ≤ (1 / u + 1) ^ 2 := by
        rw [← one_div_pow]
        exact pow_le_pow_left₀ (by positivity) hinv 2
      rw [div_eq_mul_inv, show ((1 - x) ^ 2)⁻¹ = 1 / (1 - x) ^ 2 by rw [one_div]]
      exact mul_le_mul hxD2 hinv2 (by positivity) (by positivity)
    have hcomb : 8 / 2900 * (1 / u + 1) / u + 1 / 2900 * (1 / u + 1) ^ 2 =
        9 / 2900 / u ^ 2 + 10 / 2900 / u + 1 / 2900 := by
      field_simp; ring
    linarith
  have hmain := exp_d1_3reg_ge hu0 hu1
  dsimp only [x] at hfull h3sub htail1 ⊢
  linarith

lemma sum_3reg_d2_ge {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 17 / 10) {D : ℕ}
    (hw_ge : 8 ≤ ((D : ℝ) + 1) * u) :
    113 / (100 * u ^ 3) ≤
      ∑ d ∈ (Finset.Icc 1 D).filter (fun d => ¬ 3 ∣ d), (d : ℝ) ^ 2 * (Real.exp (-u)) ^ d := by
  set x : ℝ := Real.exp (-u)
  have hx0 : 0 < x := Real.exp_pos (-u)
  have hx1 : x < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h1mx_pos : 0 < 1 - x := by linarith
  have htail := tail_exp_bounds hw_ge
  have hxD : x ^ (D + 1) = Real.exp (-(((D : ℝ) + 1) * u)) := by
    dsimp only [x]; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hinv := inv_one_sub_exp_neg_le hu0
  rw [sum_Icc_not_dvd_three]
  have hfull : ∑ d ∈ Finset.Icc 1 D, (d : ℝ) ^ 2 * x ^ d =
      x * (1 + x) / (1 - x) ^ 3 -
        ((D + 1 : ℝ) ^ 2 * x ^ (D + 1) / (1 - x) + (2 * (D : ℝ) + 3) * x ^ (D + 2) / (1 - x) ^ 2 +
          2 * x ^ (D + 3) / (1 - x) ^ 3) := by
    have h1 := sum_Icc_sq_mul_pow D x
    have hne : (1 - x) ≠ 0 := ne_of_gt h1mx_pos
    have hdiv : ∑ d ∈ Finset.Icc 1 D, (d : ℝ) ^ 2 * x ^ d =
        (x * (1 + x) - ((D + 1 : ℝ) ^ 2 * x ^ (D + 1) - (2 * (D : ℝ) ^ 2 + 2 * D - 1) * x ^ (D + 2) +
          (D : ℝ) ^ 2 * x ^ (D + 3))) / (1 - x) ^ 3 := by
      rw [eq_div_iff (pow_ne_zero 3 hne)]; linarith
    rw [hdiv]; field_simp; ring
  have h3sub : ∑ j ∈ Finset.Icc 1 (D / 3), ((3 * j : ℕ) : ℝ) ^ 2 * x ^ (3 * j) ≤
      9 * Real.exp (-3 * u) * (1 + Real.exp (-3 * u)) / (1 - Real.exp (-3 * u)) ^ 3 := by
    have hx3 : x ^ 3 = Real.exp (-3 * u) := by
      dsimp only [x]; rw [← Real.exp_nat_mul]; congr 1; ring
    have hrew : ∑ j ∈ Finset.Icc 1 (D / 3), ((3 * j : ℕ) : ℝ) ^ 2 * x ^ (3 * j) =
        9 * ∑ j ∈ Finset.Icc 1 (D / 3), (j : ℝ) ^ 2 * (x ^ 3) ^ j := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _
      push_cast; rw [pow_mul]; ring
    rw [hrew, hx3]
    have hx3_0 : 0 ≤ Real.exp (-3 * u) := le_of_lt (Real.exp_pos _)
    have hx3_1 : Real.exp (-3 * u) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hle := sum_Icc_sq_mul_pow_le (D / 3) hx3_0 hx3_1
    have h9 : 9 * (Real.exp (-3 * u) * (1 + Real.exp (-3 * u)) / (1 - Real.exp (-3 * u)) ^ 3) =
        9 * Real.exp (-3 * u) * (1 + Real.exp (-3 * u)) / (1 - Real.exp (-3 * u)) ^ 3 := by ring
    linarith
  have hinv_u : 1 / (1 - x) ≤ 27 / (10 * u) := by
    have : 1 / u + 1 ≤ 27 / (10 * u) := by
      rw [div_add_one (ne_of_gt hu0), div_le_div_iff₀ hu0 (by positivity)]
      nlinarith
    exact le_trans hinv this
  have htail2 : (D + 1 : ℝ) ^ 2 * x ^ (D + 1) / (1 - x) +
      (2 * (D : ℝ) + 3) * x ^ (D + 2) / (1 - x) ^ 2 +
      2 * x ^ (D + 3) / (1 - x) ^ 3 ≤ 12 / (100 * u ^ 3) := by
    have hA : (D + 1 : ℝ) ^ 2 * x ^ (D + 1) / (1 - x) ≤ (64 / 2900) * (27 / 10) / u ^ 3 := by
      have h1 : (D + 1 : ℝ) ^ 2 * x ^ (D + 1) =
          (((D : ℝ) + 1) * u) ^ 2 * Real.exp (-(((D : ℝ) + 1) * u)) / u ^ 2 := by
        rw [hxD]; field_simp
      rw [h1, div_eq_mul_inv ((((D : ℝ) + 1) * u) ^ 2 * Real.exp (-(((D : ℝ) + 1) * u)) / u ^ 2)]
      rw [show (64 / 2900) * (27 / 10) / u ^ 3 = (64 / 2900 / u ^ 2) * (27 / (10 * u)) by ring]
      have ha : (((D : ℝ) + 1) * u) ^ 2 * Real.exp (-(((D : ℝ) + 1) * u)) / u ^ 2 ≤ 64 / 2900 / u ^ 2 :=
        div_le_div_of_nonneg_right htail.2.2 (by positivity)
      have hb : (1 - x)⁻¹ ≤ 27 / (10 * u) := by simpa [one_div] using hinv_u
      exact mul_le_mul ha hb (by positivity) (by positivity)
    have hB : (2 * (D : ℝ) + 3) * x ^ (D + 2) / (1 - x) ^ 2 ≤ (18 / 2900) * (27 / 10) ^ 2 / u ^ 3 := by
      have hD_ge4 : (4 : ℝ) ≤ (D : ℝ) + 1 := by nlinarith
      have h1 : (2 * (D : ℝ) + 3) * x ^ (D + 2) ≤ (9 / 4) * ((D : ℝ) + 1) * x ^ (D + 1) := by
        have hle1 : x ^ (D + 2) ≤ x ^ (D + 1) := by
          rw [pow_succ]; exact mul_le_of_le_one_right (by positivity) (le_of_lt hx1)
        have hle2 : 2 * (D : ℝ) + 3 ≤ (9 / 4) * ((D : ℝ) + 1) := by linarith
        exact mul_le_mul hle2 hle1 (by positivity) (by positivity)
      have h2 : (9 / 4) * ((D : ℝ) + 1) * x ^ (D + 1) ≤ 18 / 2900 / u := by
        have hrew : (9 / 4) * ((D : ℝ) + 1) * x ^ (D + 1) =
            (9 / 4) * ((((D : ℝ) + 1) * u) * Real.exp (-(((D : ℝ) + 1) * u))) / u := by
          rw [hxD]; field_simp
        rw [hrew]
        apply div_le_div_of_nonneg_right (by linarith [htail.2.1]) (le_of_lt hu0)
      have hinv2 : 1 / (1 - x) ^ 2 ≤ (27 / (10 * u)) ^ 2 := by
        rw [← one_div_pow]
        exact pow_le_pow_left₀ (by positivity) hinv_u 2
      rw [div_eq_mul_inv, show ((1 - x) ^ 2)⁻¹ = 1 / (1 - x) ^ 2 by rw [one_div]]
      rw [show (18 / 2900) * (27 / 10) ^ 2 / u ^ 3 = (18 / 2900 / u) * (27 / (10 * u)) ^ 2 by ring]
      exact mul_le_mul (le_trans h1 h2) hinv2 (by positivity) (by positivity)
    have hC : 2 * x ^ (D + 3) / (1 - x) ^ 3 ≤ (2 / 2900) * (27 / 10) ^ 3 / u ^ 3 := by
      have h1 : 2 * x ^ (D + 3) ≤ 2 / 2900 := by
        have hle1 : x ^ (D + 3) ≤ x ^ (D + 2) := by
          rw [pow_succ]; exact mul_le_of_le_one_right (by positivity) (le_of_lt hx1)
        have hle2 : x ^ (D + 2) ≤ x ^ (D + 1) := by
          rw [pow_succ]; exact mul_le_of_le_one_right (by positivity) (le_of_lt hx1)
        rw [hxD] at hle2
        linarith [htail.1]
      have hinv3 : 1 / (1 - x) ^ 3 ≤ (27 / (10 * u)) ^ 3 := by
        rw [← one_div_pow]
        exact pow_le_pow_left₀ (by positivity) hinv_u 3
      rw [div_eq_mul_inv, show ((1 - x) ^ 3)⁻¹ = 1 / (1 - x) ^ 3 by rw [one_div]]
      rw [show (2 / 2900) * (27 / 10) ^ 3 / u ^ 3 = (2 / 2900) * (27 / (10 * u)) ^ 3 by ring]
      exact mul_le_mul h1 hinv3 (by positivity) (by positivity)
    have hnum : (64 / 2900 : ℝ) * (27 / 10) + (18 / 2900) * (27 / 10) ^ 2 +
        (2 / 2900) * (27 / 10) ^ 3 ≤ 12 / 100 := by norm_num
    have hu3 : 0 < u ^ 3 := by positivity
    calc (D + 1 : ℝ) ^ 2 * x ^ (D + 1) / (1 - x) +
          (2 * (D : ℝ) + 3) * x ^ (D + 2) / (1 - x) ^ 2 +
          2 * x ^ (D + 3) / (1 - x) ^ 3
        ≤ ((64 / 2900) * (27 / 10) + (18 / 2900) * (27 / 10) ^ 2 +
            (2 / 2900) * (27 / 10) ^ 3) / u ^ 3 := by
          have : (64 / 2900) * (27 / 10) / u ^ 3 + (18 / 2900) * (27 / 10) ^ 2 / u ^ 3 +
              (2 / 2900) * (27 / 10) ^ 3 / u ^ 3 =
              ((64 / 2900) * (27 / 10) + (18 / 2900) * (27 / 10) ^ 2 +
                (2 / 2900) * (27 / 10) ^ 3) / u ^ 3 := by ring
          linarith
      _ ≤ (12 / 100) / u ^ 3 := div_le_div_of_nonneg_right hnum (le_of_lt hu3)
      _ = 12 / (100 * u ^ 3) := by ring
  have hmain := exp_d2_3reg_ge hu0 hu1
  have h125 : 113 / (100 * u ^ 3) = 125 / (100 * u ^ 3) - 12 / (100 * u ^ 3) := by ring
  dsimp only [x] at hfull h3sub htail2 ⊢
  linarith

lemma sum_Icc_cube_mul_pow_tail_eq (J : ℕ) {y : ℝ} (h1my : 0 < 1 - y) :
    ∑ j ∈ Finset.Icc 1 J, (j : ℝ) ^ 3 * y ^ j =
      y * (1 + 4 * y + y ^ 2) / (1 - y) ^ 4 -
        ((J : ℝ) ^ 3 * (1 - y) ^ 3 + 3 * (J : ℝ) ^ 2 * (1 - y) ^ 2 +
          3 * (J : ℝ) * (1 - y) * (1 + y) + (1 + 4 * y + y ^ 2)) * y ^ (J + 1) / (1 - y) ^ 4 := by
  have h1 := sum_Icc_cube_mul_pow J y
  have hne : (1 - y) ^ 4 ≠ 0 := pow_ne_zero 4 (ne_of_gt h1my)
  have h1' : ∑ j ∈ Finset.Icc 1 J, (j : ℝ) ^ 3 * y ^ j =
      (y * (1 + 4 * y + y ^ 2) -
        ((J + 1 : ℝ) ^ 3 * y ^ (J + 1) - (3 * (J : ℝ) ^ 3 + 6 * J ^ 2 - 4) * y ^ (J + 2) +
          (3 * (J : ℝ) ^ 3 + 3 * J ^ 2 - 3 * J + 1) * y ^ (J + 3) - (J : ℝ) ^ 3 * y ^ (J + 4))) /
        (1 - y) ^ 4 := by
    rw [eq_div_iff hne]; linarith
  rw [h1']; field_simp; ring

lemma sum_3reg_d3_le_small {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) (D : ℕ) :
    ∑ d ∈ (Finset.Icc 1 D).filter (fun d => ¬ 3 ∣ d), (d : ℝ) ^ 3 * (Real.exp (-u)) ^ d ≤
      470 / (100 * u ^ 4) := by
  set x : ℝ := Real.exp (-u)
  have hx0 : 0 < x := Real.exp_pos (-u)
  have hx1 : x < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hinf : ∑ d ∈ (Finset.Icc 1 D).filter (fun d => ¬ 3 ∣ d), (d : ℝ) ^ 3 * x ^ d ≤
      x * (1 + 4 * x + x ^ 2) / (1 - x) ^ 4 -
      27 * (Real.exp (-3 * u) * (1 + 4 * Real.exp (-3 * u) + Real.exp (-3 * u) ^ 2) /
        (1 - Real.exp (-3 * u)) ^ 4) := by
    have hy_eq : x ^ 3 = Real.exp (-3 * u) := by
      dsimp only [x]; rw [← Real.exp_nat_mul]; congr 1; ring
    set y := Real.exp (-3 * u)
    have hy0 : 0 < y := Real.exp_pos _
    have hy1 : y < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have h1my : 0 < 1 - y := by linarith
    apply le_of_forall_pos_le_add
    intro ε hε
    set C : ℝ := 27 * 16 * 8 * 24 / ((3 * u) ^ 4 * (1 - y) ^ 4)
    have hC_pos : 0 < C := by positivity
    set J : ℕ := max D (Nat.ceil (C / ε) + 1)
    have hJD : D ≤ J := le_max_left _ _
    have hJ_pos : 1 ≤ J := le_trans (Nat.le_add_left 1 _) (le_max_right _ _)
    have hJ_ge : C / ε < (J : ℝ) := by
      have h1 : C / ε ≤ (Nat.ceil (C / ε) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (C / ε) + 1 : ℕ) ≤ J := le_max_right _ _
      have h3 : (Nat.ceil (C / ε) : ℝ) + 1 ≤ (J : ℝ) := by exact_mod_cast h2
      linarith
    have hsub_D : (Finset.Icc 1 D).filter (fun d => ¬ 3 ∣ d) ⊆
        (Finset.Icc 1 (3 * J)).filter (fun d => ¬ 3 ∣ d) := by
      intro d hd; rw [Finset.mem_filter, Finset.mem_Icc] at hd ⊢
      exact ⟨⟨hd.1.1, by omega⟩, hd.2⟩
    have hle_ext : ∑ d ∈ (Finset.Icc 1 D).filter (fun d => ¬ 3 ∣ d), (d : ℝ) ^ 3 * x ^ d ≤
        ∑ d ∈ (Finset.Icc 1 (3 * J)).filter (fun d => ¬ 3 ∣ d), (d : ℝ) ^ 3 * x ^ d := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub_D
      intro _ _ _; positivity
    have hrhs_ext : ∑ d ∈ (Finset.Icc 1 (3 * J)).filter (fun d => ¬ 3 ∣ d), (d : ℝ) ^ 3 * x ^ d =
        ∑ d ∈ Finset.Icc 1 (3 * J), (d : ℝ) ^ 3 * x ^ d -
        ∑ j ∈ Finset.Icc 1 J, ((3 * j : ℕ) : ℝ) ^ 3 * x ^ (3 * j) := by
      rw [sum_Icc_not_dvd_three, Nat.mul_div_cancel_left J (by norm_num)]
    rw [hrhs_ext] at hle_ext
    have htop_le : ∑ d ∈ Finset.Icc 1 (3 * J), (d : ℝ) ^ 3 * x ^ d ≤
        x * (1 + 4 * x + x ^ 2) / (1 - x) ^ 4 :=
      sum_Icc_cube_mul_pow_le (3 * J) (le_of_lt hx0) hx1
    have hbot_eq : ∑ j ∈ Finset.Icc 1 J, ((3 * j : ℕ) : ℝ) ^ 3 * x ^ (3 * j) =
        27 * ∑ j ∈ Finset.Icc 1 J, (j : ℝ) ^ 3 * y ^ j := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _
      push_cast; rw [pow_mul, hy_eq]; ring
    have hbot_ge : 27 * (y * (1 + 4 * y + y ^ 2) / (1 - y) ^ 4) - ε ≤
        27 * ∑ j ∈ Finset.Icc 1 J, (j : ℝ) ^ 3 * y ^ j := by
      rw [sum_Icc_cube_mul_pow_tail_eq J h1my]
      have hpoly_ub : (J : ℝ) ^ 3 * (1 - y) ^ 3 + 3 * (J : ℝ) ^ 2 * (1 - y) ^ 2 +
          3 * (J : ℝ) * (1 - y) * (1 + y) + (1 + 4 * y + y ^ 2) ≤ 16 * (J : ℝ) ^ 3 := by
        have hJ1 : (1 : ℝ) ≤ (J : ℝ) := Nat.one_le_cast.mpr hJ_pos
        have hJ_sq : (J : ℝ) ≤ (J : ℝ) ^ 2 := by nlinarith
        have hJ2 : (J : ℝ) ≤ (J : ℝ) ^ 3 := by nlinarith
        have hJ3 : (J : ℝ) ^ 2 ≤ (J : ℝ) ^ 3 := by nlinarith
        have h1my_le : 1 - y ≤ 1 := by linarith
        have hA : (J : ℝ) ^ 3 * (1 - y) ^ 3 ≤ (J : ℝ) ^ 3 := by
          have : (1 - y) ^ 3 ≤ 1 := pow_le_one₀ (le_of_lt h1my) h1my_le
          nlinarith
        have hB : 3 * (J : ℝ) ^ 2 * (1 - y) ^ 2 ≤ 3 * (J : ℝ) ^ 3 := by
          have : (1 - y) ^ 2 ≤ 1 := pow_le_one₀ (le_of_lt h1my) h1my_le
          nlinarith
        have hC : 3 * (J : ℝ) * (1 - y) * (1 + y) ≤ 6 * (J : ℝ) ^ 3 := by nlinarith
        have hD : 1 + 4 * y + y ^ 2 ≤ 6 * (J : ℝ) ^ 3 := by nlinarith
        linarith
      have hyJ_ub : y ^ (J + 1) ≤ 24 / ((3 * u) ^ 4 * (J : ℝ) ^ 4) := by
        have hle1 : y ^ (J + 1) ≤ y ^ J := by
          rw [pow_succ]; exact mul_le_of_le_one_right (by positivity) (le_of_lt hy1)
        have hexp_y : y ^ J = Real.exp (-(3 * u * (J : ℝ))) := by
          dsimp only [y]; rw [← Real.exp_nat_mul]; congr 1; ring
        have h4 : (3 * u * (J : ℝ)) ^ 4 / 24 ≤ Real.exp (3 * u * (J : ℝ)) := by
          have := exp_taylor_lb6 (u := 3 * u * (J : ℝ)) (by positivity)
          have hnn : 0 ≤ 1 + 3 * u * (J : ℝ) + (3 * u * (J : ℝ)) ^ 2 / 2 +
              (3 * u * (J : ℝ)) ^ 3 / 6 + (3 * u * (J : ℝ)) ^ 5 / 120 := by positivity
          linarith
        have hinv_e : Real.exp (-(3 * u * (J : ℝ))) ≤ 24 / ((3 * u) ^ 4 * (J : ℝ) ^ 4) := by
          rw [Real.exp_neg, inv_le_iff_one_le_mul₀' (Real.exp_pos _)]
          rw [mul_div_assoc', one_le_div (by positivity)]
          have : (3 * u * (J : ℝ)) ^ 4 = (3 * u) ^ 4 * (J : ℝ) ^ 4 := by ring
          linarith
        exact le_trans hle1 (hexp_y ▸ hinv_e)
      have htail_le : 27 * (((J : ℝ) ^ 3 * (1 - y) ^ 3 + 3 * (J : ℝ) ^ 2 * (1 - y) ^ 2 +
          3 * (J : ℝ) * (1 - y) * (1 + y) + (1 + 4 * y + y ^ 2)) * y ^ (J + 1) / (1 - y) ^ 4) ≤ ε := by
        have h1 : ((J : ℝ) ^ 3 * (1 - y) ^ 3 + 3 * (J : ℝ) ^ 2 * (1 - y) ^ 2 +
            3 * (J : ℝ) * (1 - y) * (1 + y) + (1 + 4 * y + y ^ 2)) * y ^ (J + 1) ≤
            (16 * (J : ℝ) ^ 3) * (24 / ((3 * u) ^ 4 * (J : ℝ) ^ 4)) :=
          mul_le_mul hpoly_ub hyJ_ub (by positivity) (by positivity)
        have h2 : 27 * ((16 * (J : ℝ) ^ 3) * (24 / ((3 * u) ^ 4 * (J : ℝ) ^ 4)) / (1 - y) ^ 4) ≤
            C / (J : ℝ) := by
          have hJ_pos_r : (0 : ℝ) < (J : ℝ) := Nat.cast_pos.mpr hJ_pos
          have heq : 27 * ((16 * (J : ℝ) ^ 3) * (24 / ((3 * u) ^ 4 * (J : ℝ) ^ 4)) / (1 - y) ^ 4) =
              (27 * 16 * 24 / ((3 * u) ^ 4 * (1 - y) ^ 4)) / (J : ℝ) := by
            field_simp
          rw [heq]
          apply div_le_div_of_nonneg_right _ (le_of_lt hJ_pos_r)
          dsimp only [C]
          have hnn : 0 ≤ 27 * 16 * 24 / ((3 * u) ^ 4 * (1 - y) ^ 4) := by positivity
          have h8 : 27 * 16 * 8 * 24 / ((3 * u) ^ 4 * (1 - y) ^ 4) =
              8 * (27 * 16 * 24 / ((3 * u) ^ 4 * (1 - y) ^ 4)) := by ring
          linarith
        have h3 : C / (J : ℝ) ≤ ε := by
          rw [div_le_iff₀ (Nat.cast_pos.mpr hJ_pos)]
          have := (div_lt_iff₀ hε).mp hJ_ge
          linarith
        have h4 : 27 * (((J : ℝ) ^ 3 * (1 - y) ^ 3 + 3 * (J : ℝ) ^ 2 * (1 - y) ^ 2 +
            3 * (J : ℝ) * (1 - y) * (1 + y) + (1 + 4 * y + y ^ 2)) * y ^ (J + 1) / (1 - y) ^ 4) ≤
            27 * ((16 * (J : ℝ) ^ 3) * (24 / ((3 * u) ^ 4 * (J : ℝ) ^ 4)) / (1 - y) ^ 4) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact div_le_div_of_nonneg_right h1 (by positivity)
        linarith
      linarith
    linarith
  have hA := exp_d3_all_le hu0 (by linarith)
  have hB := exp_d3_sub_ge hu0 hu1
  have hC : 625 / (100 * u ^ 4) - 155 / (100 * u ^ 4) = 470 / (100 * u ^ 4) := by ring
  dsimp only [x] at hinf ⊢
  linarith

lemma threeRegularCount_step_algebra {n : ℕ} (hn : 1024 ≤ n) :
    let α : ℝ := 205 / 100
    let t : ℝ := α / (2 * Real.sqrt n)
    (n : ℝ) ≤ ∑ m ∈ Finset.Icc (1 : ℕ) 45,
      ((2 / (3 * (t * (m : ℝ)) ^ 2) -
        (9 / 2900 / (t * (m : ℝ)) ^ 2 + 10 / 2900 / (t * (m : ℝ)) + 1 / 2900)) +
      (m : ℝ) / ((n : ℝ) + 1) * (113 / (100 * (t * (m : ℝ)) ^ 3)) -
      α * (m : ℝ) ^ 2 / (6 * (n : ℝ) * Real.sqrt n) *
        ((if m ≤ 27 then (470 : ℝ) else 625) / (100 * (t * (m : ℝ)) ^ 4))) := by
  intro α t
  have hn_pos : 0 < n := by omega
  have hnr : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have hsq_ge : (32 : ℝ) ≤ Real.sqrt n := by
    rw [show (32 : ℝ) = Real.sqrt 1024 by rw [show (1024 : ℝ) = 32 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    apply Real.sqrt_le_sqrt
    exact_mod_cast hn
  have hsq_pos : 0 < Real.sqrt n := by linarith
  have hlhs_eq : ∑ m ∈ Finset.Icc (1 : ℕ) 45,
        ((2 / (3 * (t * (m : ℝ)) ^ 2) -
          (9 / 2900 / (t * (m : ℝ)) ^ 2 + 10 / 2900 / (t * (m : ℝ)) + 1 / 2900)) +
        (m : ℝ) / ((n : ℝ) + 1) * (113 / (100 * (t * (m : ℝ)) ^ 3)) -
        α * (m : ℝ) ^ 2 / (6 * (n : ℝ) * Real.sqrt n) *
          ((if m ≤ 27 then (470 : ℝ) else 625) / (100 * (t * (m : ℝ)) ^ 4))) =
      (n : ℝ) * (
        (8 / (3 * α ^ 2) - 36 / (2900 * α ^ 2)) * (∑ m ∈ Finset.Icc (1 : ℕ) 45, (1 : ℝ) / (m : ℝ) ^ 2) -
        (20 / (2900 * α * Real.sqrt n)) * (∑ m ∈ Finset.Icc (1 : ℕ) 45, (1 : ℝ) / (m : ℝ)) -
        45 / (2900 * (n : ℝ)) +
        ((n : ℝ) / ((n : ℝ) + 1)) * (904 / (100 * α ^ 3 * Real.sqrt n)) *
          (∑ m ∈ Finset.Icc (1 : ℕ) 45, (1 : ℝ) / (m : ℝ) ^ 2) -
        (8 / (3 * α ^ 3 * Real.sqrt n)) *
          ((470 / 100) * (∑ m ∈ Finset.Icc (1 : ℕ) 27, (1 : ℝ) / (m : ℝ) ^ 2) +
           (625 / 100) * (∑ m ∈ Finset.Icc (28 : ℕ) 45, (1 : ℝ) / (m : ℝ) ^ 2))) := by
    have hsplit27 : ∑ m ∈ Finset.Icc (1 : ℕ) 45,
          ((if m ≤ 27 then (470 : ℝ) else 625) / 100) * (1 / (m : ℝ) ^ 2) =
        (470 / 100) * (∑ m ∈ Finset.Icc (1 : ℕ) 27, (1 : ℝ) / (m : ℝ) ^ 2) +
        (625 / 100) * (∑ m ∈ Finset.Icc (28 : ℕ) 45, (1 : ℝ) / (m : ℝ) ^ 2) := by
      have hU : Finset.Icc (1 : ℕ) 45 = Finset.Icc 1 27 ∪ Finset.Icc 28 45 := by
        ext m; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hD : Disjoint (Finset.Icc (1 : ℕ) 27) (Finset.Icc 28 45) := by
        rw [Finset.disjoint_left]; intro m h1 h2; rw [Finset.mem_Icc] at h1 h2; omega
      rw [hU, Finset.sum_union hD, Finset.mul_sum, Finset.mul_sum]
      refine congrArg₂ (· + ·) ?_ ?_
      · apply Finset.sum_congr rfl; intro m hm; rw [Finset.mem_Icc] at hm; simp [hm.2]
      · apply Finset.sum_congr rfl; intro m hm; rw [Finset.mem_Icc] at hm
        have hnot : ¬ m ≤ 27 := by omega
        simp [hnot]
    rw [← hsplit27]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hcard45 : ∑ _m ∈ Finset.Icc (1 : ℕ) 45, (1 / 2900 : ℝ) = 45 / 2900 := by
      rw [Finset.sum_const, Nat.card_Icc]; norm_num
    have hsq2 : Real.sqrt n ^ 2 = (n : ℝ) := Real.sq_sqrt (le_of_lt hnr)
    have h1 : ∑ m ∈ Finset.Icc (1 : ℕ) 45, 2 / (3 * (t * (m : ℝ)) ^ 2) =
        (n : ℝ) * (8 / (3 * α ^ 2)) * ∑ m ∈ Finset.Icc (1 : ℕ) 45, (1 : ℝ) / (m : ℝ) ^ 2 := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro m hm
      have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by rw [Finset.mem_Icc] at hm; omega)
      dsimp only [t]; field_simp; rw [hsq2]; ring
    have h2 : ∑ m ∈ Finset.Icc (1 : ℕ) 45, 9 / 2900 / (t * (m : ℝ)) ^ 2 =
        (n : ℝ) * (36 / (2900 * α ^ 2)) * ∑ m ∈ Finset.Icc (1 : ℕ) 45, (1 : ℝ) / (m : ℝ) ^ 2 := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro m hm
      have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by rw [Finset.mem_Icc] at hm; omega)
      dsimp only [t]; field_simp; rw [hsq2]; ring
    have h3 : ∑ m ∈ Finset.Icc (1 : ℕ) 45, 10 / 2900 / (t * (m : ℝ)) =
        (n : ℝ) * (20 / (2900 * α * Real.sqrt n)) * ∑ m ∈ Finset.Icc (1 : ℕ) 45, (1 : ℝ) / (m : ℝ) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro m hm
      have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by rw [Finset.mem_Icc] at hm; omega)
      dsimp only [t]; field_simp; rw [hsq2]; ring
    have h4 : ∑ m ∈ Finset.Icc (1 : ℕ) 45, (m : ℝ) / ((n : ℝ) + 1) * (113 / (100 * (t * (m : ℝ)) ^ 3)) =
        (n : ℝ) * (((n : ℝ) / ((n : ℝ) + 1)) * (904 / (100 * α ^ 3 * Real.sqrt n))) *
          ∑ m ∈ Finset.Icc (1 : ℕ) 45, (1 : ℝ) / (m : ℝ) ^ 2 := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro m hm
      have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by rw [Finset.mem_Icc] at hm; omega)
      have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
      dsimp only [t]; field_simp; rw [show Real.sqrt n ^ 4 = (Real.sqrt n ^ 2) ^ 2 by ring, hsq2]; ring
    have h5 : ∑ m ∈ Finset.Icc (1 : ℕ) 45, α * (m : ℝ) ^ 2 / (6 * (n : ℝ) * Real.sqrt n) *
          ((if m ≤ 27 then (470 : ℝ) else 625) / (100 * (t * (m : ℝ)) ^ 4)) =
        (n : ℝ) * (8 / (3 * α ^ 3 * Real.sqrt n)) *
          ∑ m ∈ Finset.Icc (1 : ℕ) 45, ((if m ≤ 27 then (470 : ℝ) else 625) / 100) * (1 / (m : ℝ) ^ 2) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro m hm
      have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by rw [Finset.mem_Icc] at hm; omega)
      dsimp only [t]; field_simp; rw [show Real.sqrt n ^ 4 = (Real.sqrt n ^ 2) ^ 2 by ring, hsq2]; ring
    rw [h1, h2, h3, h4, h5, hcard45]
    have hne : (n : ℝ) ≠ 0 := ne_of_gt hnr
    field_simp
    ring
  rw [hlhs_eq]
  suffices hbr : 1 ≤
      (8 / (3 * α ^ 2) - 36 / (2900 * α ^ 2)) * (∑ m ∈ Finset.Icc (1 : ℕ) 45, (1 : ℝ) / (m : ℝ) ^ 2) -
      (20 / (2900 * α * Real.sqrt n)) * (∑ m ∈ Finset.Icc (1 : ℕ) 45, (1 : ℝ) / (m : ℝ)) -
      45 / (2900 * (n : ℝ)) +
      ((n : ℝ) / ((n : ℝ) + 1)) * (904 / (100 * α ^ 3 * Real.sqrt n)) *
        (∑ m ∈ Finset.Icc (1 : ℕ) 45, (1 : ℝ) / (m : ℝ) ^ 2) -
      (8 / (3 * α ^ 3 * Real.sqrt n)) *
        ((470 / 100) * (∑ m ∈ Finset.Icc (1 : ℕ) 27, (1 : ℝ) / (m : ℝ) ^ 2) +
         (625 / 100) * (∑ m ∈ Finset.Icc (28 : ℕ) 45, (1 : ℝ) / (m : ℝ) ^ 2)) by
    nlinarith
  have hS45 := sum_inv_sq_45_ge
  have hH45 := sum_inv_45_le
  have hS27 := sum_inv_sq_27_le
  have hS28 := sum_inv_sq_28_45_le
  have hn_ge : (1024 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hrat_n : (1024 / 1025 : ℝ) ≤ (n : ℝ) / ((n : ℝ) + 1) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith
  have hinv_sq : 1 / Real.sqrt n ≤ 1 / 32 := one_div_le_one_div_of_le (by norm_num) hsq_ge
  have hinv_n : 1 / (n : ℝ) ≤ 1 / 1024 := one_div_le_one_div_of_le (by norm_num) hn_ge
  have hT1 : (8 / (3 * α ^ 2) - 36 / (2900 * α ^ 2)) * (16229 / 10000 : ℝ) ≤
      (8 / (3 * α ^ 2) - 36 / (2900 * α ^ 2)) * (∑ m ∈ Finset.Icc (1 : ℕ) 45, (1 : ℝ) / (m : ℝ) ^ 2) := by
    apply mul_le_mul_of_nonneg_left hS45; dsimp only [α]; norm_num
  have hT2 : (20 / (2900 * α * Real.sqrt n)) * (∑ m ∈ Finset.Icc (1 : ℕ) 45, (1 : ℝ) / (m : ℝ)) ≤
      (20 / (2900 * α * 32)) * (44 / 10) := by
    have h1 : 20 / (2900 * α * Real.sqrt n) ≤ 20 / (2900 * α * 32) := by
      rw [show 20 / (2900 * α * Real.sqrt n) = (20 / (2900 * α)) * (1 / Real.sqrt n) by ring]
      rw [show 20 / (2900 * α * 32) = (20 / (2900 * α)) * (1 / 32) by ring]
      exact mul_le_mul_of_nonneg_left hinv_sq (by dsimp only [α]; positivity)
    exact mul_le_mul h1 hH45 (by positivity) (by dsimp only [α]; positivity)
  have hT3 : 45 / (2900 * (n : ℝ)) ≤ 45 / (2900 * 1024 : ℝ) := by
    have h1 : 45 / (2900 * (n : ℝ)) = (45 / 2900 : ℝ) * (1 / (n : ℝ)) := by ring
    have h2 : 45 / (2900 * 1024 : ℝ) = (45 / 2900 : ℝ) * (1 / 1024 : ℝ) := by ring
    rw [h1, h2]
    exact mul_le_mul_of_nonneg_left hinv_n (by norm_num)
  have hT45 : (8 / (3 * α ^ 3 * Real.sqrt n)) *
        ((470 / 100) * (∑ m ∈ Finset.Icc (1 : ℕ) 27, (1 : ℝ) / (m : ℝ) ^ 2) +
         (625 / 100) * (∑ m ∈ Finset.Icc (28 : ℕ) 45, (1 : ℝ) / (m : ℝ) ^ 2)) -
      ((n : ℝ) / ((n : ℝ) + 1)) * (904 / (100 * α ^ 3 * Real.sqrt n)) *
        (∑ m ∈ Finset.Icc (1 : ℕ) 45, (1 : ℝ) / (m : ℝ) ^ 2) ≤
      (8 / (3 * α ^ 3 * 32)) * ((470 / 100) * (1609 / 1000) + (625 / 100) * (15 / 1000)) -
      (1024 / 1025) * (904 / (100 * α ^ 3 * 32)) * (16229 / 10000) := by
    have hnum_le : (470 / 100 : ℝ) * (∑ m ∈ Finset.Icc (1 : ℕ) 27, (1 : ℝ) / (m : ℝ) ^ 2) +
        (625 / 100) * (∑ m ∈ Finset.Icc (28 : ℕ) 45, (1 : ℝ) / (m : ℝ) ^ 2) ≤
        (470 / 100) * (1609 / 1000) + (625 / 100) * (15 / 1000) := by linarith
    have hgain_ge : (1024 / 1025 : ℝ) * (16229 / 10000) ≤
        ((n : ℝ) / ((n : ℝ) + 1)) * (∑ m ∈ Finset.Icc (1 : ℕ) 45, (1 : ℝ) / (m : ℝ) ^ 2) :=
      mul_le_mul hrat_n hS45 (by norm_num) (by positivity)
    have hfac : (8 / (3 * α ^ 3 * Real.sqrt n)) *
          ((470 / 100) * (∑ m ∈ Finset.Icc (1 : ℕ) 27, (1 : ℝ) / (m : ℝ) ^ 2) +
           (625 / 100) * (∑ m ∈ Finset.Icc (28 : ℕ) 45, (1 : ℝ) / (m : ℝ) ^ 2)) -
        ((n : ℝ) / ((n : ℝ) + 1)) * (904 / (100 * α ^ 3 * Real.sqrt n)) *
          (∑ m ∈ Finset.Icc (1 : ℕ) 45, (1 : ℝ) / (m : ℝ) ^ 2) =
        (1 / (α ^ 3 * Real.sqrt n)) *
          ((8 / 3) * ((470 / 100) * (∑ m ∈ Finset.Icc (1 : ℕ) 27, (1 : ℝ) / (m : ℝ) ^ 2) +
           (625 / 100) * (∑ m ∈ Finset.Icc (28 : ℕ) 45, (1 : ℝ) / (m : ℝ) ^ 2)) -
           (904 / 100) * (((n : ℝ) / ((n : ℝ) + 1)) *
             (∑ m ∈ Finset.Icc (1 : ℕ) 45, (1 : ℝ) / (m : ℝ) ^ 2))) := by ring
    rw [hfac]
    have hbr_le : (8 / 3) * ((470 / 100) * (∑ m ∈ Finset.Icc (1 : ℕ) 27, (1 : ℝ) / (m : ℝ) ^ 2) +
          (625 / 100) * (∑ m ∈ Finset.Icc (28 : ℕ) 45, (1 : ℝ) / (m : ℝ) ^ 2)) -
        (904 / 100) * (((n : ℝ) / ((n : ℝ) + 1)) *
          (∑ m ∈ Finset.Icc (1 : ℕ) 45, (1 : ℝ) / (m : ℝ) ^ 2)) ≤
        (8 / 3) * ((470 / 100) * (1609 / 1000) + (625 / 100) * (15 / 1000)) -
        (904 / 100) * ((1024 / 1025) * (16229 / 10000)) := by linarith
    have hcoeff_le : 1 / (α ^ 3 * Real.sqrt n) ≤ 1 / (α ^ 3 * 32) := by
      rw [show 1 / (α ^ 3 * Real.sqrt n) = (1 / α ^ 3) * (1 / Real.sqrt n) by ring]
      rw [show 1 / (α ^ 3 * 32) = (1 / α ^ 3) * (1 / 32) by ring]
      exact mul_le_mul_of_nonneg_left hinv_sq (by dsimp only [α]; positivity)
    have hrhs_eq : (8 / (3 * α ^ 3 * 32)) * ((470 / 100) * (1609 / 1000) + (625 / 100) * (15 / 1000)) -
        (1024 / 1025) * (904 / (100 * α ^ 3 * 32)) * (16229 / 10000) =
        (1 / (α ^ 3 * 32)) * ((8 / 3) * ((470 / 100) * (1609 / 1000) + (625 / 100) * (15 / 1000)) -
          (904 / 100) * ((1024 / 1025) * (16229 / 10000))) := by ring
    rw [hrhs_eq]
    have hpos_rhs : 0 ≤ (8 / 3 : ℝ) * ((470 / 100) * (1609 / 1000) + (625 / 100) * (15 / 1000)) -
        (904 / 100) * ((1024 / 1025) * (16229 / 10000)) := by norm_num
    calc (1 / (α ^ 3 * Real.sqrt n)) * _
        ≤ (1 / (α ^ 3 * Real.sqrt n)) *
            ((8 / 3) * ((470 / 100) * (1609 / 1000) + (625 / 100) * (15 / 1000)) -
              (904 / 100) * ((1024 / 1025) * (16229 / 10000))) :=
          mul_le_mul_of_nonneg_left hbr_le (by dsimp only [α]; positivity)
      _ ≤ (1 / (α ^ 3 * 32)) *
            ((8 / 3) * ((470 / 100) * (1609 / 1000) + (625 / 100) * (15 / 1000)) -
              (904 / 100) * ((1024 / 1025) * (16229 / 10000))) :=
          mul_le_mul_of_nonneg_right hcoeff_le hpos_rhs
  have hfinal : 1 ≤ (8 / (3 * α ^ 2) - 36 / (2900 * α ^ 2)) * (16229 / 10000 : ℝ) -
      (20 / (2900 * α * 32)) * (44 / 10) - 45 / (2900 * 1024) -
      ((8 / (3 * α ^ 3 * 32)) * ((470 / 100) * (1609 / 1000) + (625 / 100) * (15 / 1000)) -
       (1024 / 1025) * (904 / (100 * α ^ 3 * 32)) * (16229 / 10000)) := by
    dsimp only [α]; norm_num
  linarith

/-- Strong induction step: for `n ≥ 1024`, if `lbR3 k ≤ threeRegularCount k` for all `k < n`,
    then `lbR3 n ≤ threeRegularCount n`. -/
lemma threeRegularCount_ge_lbR3_step {n : ℕ} (hn : 1024 ≤ n)
    (ih : ∀ k < n, lbR3 k ≤ (threeRegularCount k : ℝ)) :
    lbR3 n ≤ (threeRegularCount n : ℝ) := by
  have hn_pos : 0 < n := by omega
  have hnr : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have hsq_ge : (32 : ℝ) ≤ Real.sqrt n := by
    rw [show (32 : ℝ) = Real.sqrt 1024 by rw [show (1024 : ℝ) = 32 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    apply Real.sqrt_le_sqrt
    exact_mod_cast hn
  have hsq_pos : 0 < Real.sqrt n := by linarith
  set α : ℝ := 205 / 100
  set t : ℝ := α / (2 * Real.sqrt n)
  have ht_pos : 0 < t := by positivity
  set K : ℕ := Nat.floor (8 * Real.sqrt n)
  have hK_le : (K : ℝ) ≤ 8 * Real.sqrt n := Nat.floor_le (by positivity)
  have hK_gt : 8 * Real.sqrt n - 1 < (K : ℝ) := Nat.sub_one_lt_floor _
  have h4K : 4 * K ≤ n := by
    have h1 : (4 * K : ℝ) ≤ (n : ℝ) := by
      have hsq2 : Real.sqrt n * Real.sqrt n = (n : ℝ) := Real.mul_self_sqrt (le_of_lt hnr)
      nlinarith
    exact_mod_cast h1
  have hrec : (n : ℝ) * (threeRegularCount n : ℝ) =
      ∑ m ∈ Finset.Icc 1 n, ∑ d ∈ (Finset.Icc 1 (n / m)).filter (fun d => ¬ 3 ∣ d),
        (d : ℝ) * (threeRegularCount (n - d * m) : ℝ) := by
    have := threeRegularCount_recurrence n
    exact_mod_cast this
  have hsub_m : Finset.Icc 1 45 ⊆ Finset.Icc 1 n := by
    intro m hm; rw [Finset.mem_Icc] at hm ⊢; omega
  have hge_sub : ∑ m ∈ Finset.Icc 1 45, ∑ d ∈ (Finset.Icc 1 (K / m)).filter (fun d => ¬ 3 ∣ d),
        (d : ℝ) * lbR3 (n - d * m) ≤ (n : ℝ) * (threeRegularCount n : ℝ) := by
    rw [hrec]
    calc ∑ m ∈ Finset.Icc 1 45, ∑ d ∈ (Finset.Icc 1 (K / m)).filter (fun d => ¬ 3 ∣ d),
          (d : ℝ) * lbR3 (n - d * m)
        ≤ ∑ m ∈ Finset.Icc 1 45, ∑ d ∈ (Finset.Icc 1 (n / m)).filter (fun d => ¬ 3 ∣ d),
          (d : ℝ) * (threeRegularCount (n - d * m) : ℝ) := by
            apply Finset.sum_le_sum
            intro m hm
            rw [Finset.mem_Icc] at hm
            have hsub_d : (Finset.Icc 1 (K / m)).filter (fun d => ¬ 3 ∣ d) ⊆
                (Finset.Icc 1 (n / m)).filter (fun d => ¬ 3 ∣ d) := by
              intro d hd
              rw [Finset.mem_filter, Finset.mem_Icc] at hd ⊢
              exact ⟨⟨hd.1.1, le_trans hd.1.2 (Nat.div_le_div_right (by omega))⟩, hd.2⟩
            calc ∑ d ∈ (Finset.Icc 1 (K / m)).filter (fun d => ¬ 3 ∣ d),
                  (d : ℝ) * lbR3 (n - d * m)
                ≤ ∑ d ∈ (Finset.Icc 1 (K / m)).filter (fun d => ¬ 3 ∣ d),
                  (d : ℝ) * (threeRegularCount (n - d * m) : ℝ) := by
                    apply Finset.sum_le_sum
                    intro d hd
                    rw [Finset.mem_filter, Finset.mem_Icc] at hd
                    have hdm_pos : 0 < d * m := Nat.mul_pos hd.1.1 hm.1
                    have hlt : n - d * m < n := Nat.sub_lt hn_pos hdm_pos
                    exact mul_le_mul_of_nonneg_left (ih _ hlt) (Nat.cast_nonneg d)
              _ ≤ ∑ d ∈ (Finset.Icc 1 (n / m)).filter (fun d => ¬ 3 ∣ d),
                  (d : ℝ) * (threeRegularCount (n - d * m) : ℝ) := by
                    apply Finset.sum_le_sum_of_subset_of_nonneg hsub_d
                    intro _ _ _; positivity
      _ ≤ ∑ m ∈ Finset.Icc 1 n, ∑ d ∈ (Finset.Icc 1 (n / m)).filter (fun d => ¬ 3 ∣ d),
          (d : ℝ) * (threeRegularCount (n - d * m) : ℝ) := by
            apply Finset.sum_le_sum_of_subset_of_nonneg hsub_m
            intro _ _ _; apply Finset.sum_nonneg; intro _ _; positivity
  have hlb_pos : 0 < lbR3 n := by unfold lbR3; positivity
  have hterm : ∀ m ∈ Finset.Icc 1 45, ∀ d ∈ (Finset.Icc 1 (K / m)).filter (fun d => ¬ 3 ∣ d),
      lbR3 n * (Real.exp (-t * (m : ℝ) * (d : ℝ)) *
        (1 + (m : ℝ) * (d : ℝ) / ((n : ℝ) + 1) -
          α * ((m : ℝ) * (d : ℝ)) ^ 2 / (6 * (n : ℝ) * Real.sqrt n))) ≤
      lbR3 (n - d * m) := by
    intro m hm d hd
    rw [Finset.mem_Icc] at hm
    rw [Finset.mem_filter, Finset.mem_Icc] at hd
    have hdm_le : d * m ≤ K := (Nat.le_div_iff_mul_le hm.1).mp hd.1.2
    have h4dm : 4 * (d * m) ≤ n := by omega
    have hdm_lt : d * m ≤ n := by omega
    unfold lbR3
    have hsq_diff := sqrt_sub_ge_quad hn_pos h4dm
    have hrat : Real.exp ((d * m : ℕ) / ((n : ℝ) + 1)) ≤ ((n : ℝ) + 1) / ((n - d * m : ℕ) + 1 : ℝ) := by
      have hcast : ((n - d * m : ℕ) : ℝ) + 1 = (n : ℝ) + 1 - (d * m : ℕ) := by
        rw [Nat.cast_sub hdm_lt]; ring
      rw [hcast, le_div_iff₀ (by
        have : ((d * m : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hdm_lt
        linarith)]
      have h1 : 1 - ((d * m : ℕ) : ℝ) / ((n : ℝ) + 1) ≤
          Real.exp (-(((d * m : ℕ) : ℝ) / ((n : ℝ) + 1))) := by
        have := Real.add_one_le_exp (-(((d * m : ℕ) : ℝ) / ((n : ℝ) + 1)))
        linarith
      have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt (Real.exp_pos (((d * m : ℕ) : ℝ) / ((n : ℝ) + 1))))
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2
      have h3 : (1 - ((d * m : ℕ) : ℝ) / ((n : ℝ) + 1)) * ((n : ℝ) + 1) =
          (n : ℝ) + 1 - (d * m : ℕ) := by
        field_simp
      have h4 := mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)
      nlinarith
    have hexp_ratio : Real.exp (-t * (m : ℝ) * (d : ℝ)) *
        Real.exp ((m : ℝ) * (d : ℝ) / ((n : ℝ) + 1) -
          α * ((m : ℝ) * (d : ℝ)) ^ 2 / (6 * (n : ℝ) * Real.sqrt n)) ≤
        (((n : ℝ) + 1) / ((n - d * m : ℕ) + 1 : ℝ)) *
          Real.exp (α * (Real.sqrt (n - d * m : ℕ) - Real.sqrt n)) := by
      rw [← Real.exp_add]
      have h1 : Real.exp (-t * (m : ℝ) * (d : ℝ) + ((m : ℝ) * (d : ℝ) / ((n : ℝ) + 1) -
            α * ((m : ℝ) * (d : ℝ)) ^ 2 / (6 * (n : ℝ) * Real.sqrt n))) =
          Real.exp ((d * m : ℕ) / ((n : ℝ) + 1)) *
            Real.exp (-t * (m : ℝ) * (d : ℝ) - α * ((m : ℝ) * (d : ℝ)) ^ 2 / (6 * (n : ℝ) * Real.sqrt n)) := by
        rw [← Real.exp_add]; congr 1; push_cast; ring
      rw [h1]
      have h2 : -t * (m : ℝ) * (d : ℝ) - α * ((m : ℝ) * (d : ℝ)) ^ 2 / (6 * (n : ℝ) * Real.sqrt n) ≤
          α * (Real.sqrt (n - d * m : ℕ) - Real.sqrt n) := by
        have hdm_cast : ((d * m : ℕ) : ℝ) = (m : ℝ) * (d : ℝ) := by push_cast; ring
        rw [hdm_cast] at hsq_diff
        have h3 : -t * (m : ℝ) * (d : ℝ) - α * ((m : ℝ) * (d : ℝ)) ^ 2 / (6 * (n : ℝ) * Real.sqrt n) =
            α * (-((m : ℝ) * (d : ℝ)) / (2 * Real.sqrt n) -
              ((m : ℝ) * (d : ℝ)) ^ 2 / (6 * (n : ℝ) * Real.sqrt n)) := by
          dsimp only [t]; ring
        rw [h3]
        exact mul_le_mul_of_nonneg_left hsq_diff (by positivity)
      exact mul_le_mul hrat (Real.exp_le_exp.mpr h2) (le_of_lt (Real.exp_pos _)) (by positivity)
    have hlin := Real.add_one_le_exp ((m : ℝ) * (d : ℝ) / ((n : ℝ) + 1) -
      α * ((m : ℝ) * (d : ℝ)) ^ 2 / (6 * (n : ℝ) * Real.sqrt n))
    have hstep1 : Real.exp (-t * (m : ℝ) * (d : ℝ)) *
        (1 + (m : ℝ) * (d : ℝ) / ((n : ℝ) + 1) -
          α * ((m : ℝ) * (d : ℝ)) ^ 2 / (6 * (n : ℝ) * Real.sqrt n)) ≤
        (((n : ℝ) + 1) / ((n - d * m : ℕ) + 1 : ℝ)) *
          Real.exp (α * (Real.sqrt (n - d * m : ℕ) - Real.sqrt n)) := by
      have hlin' : 1 + (m : ℝ) * (d : ℝ) / ((n : ℝ) + 1) -
          α * ((m : ℝ) * (d : ℝ)) ^ 2 / (6 * (n : ℝ) * Real.sqrt n) ≤
          Real.exp ((m : ℝ) * (d : ℝ) / ((n : ℝ) + 1) -
            α * ((m : ℝ) * (d : ℝ)) ^ 2 / (6 * (n : ℝ) * Real.sqrt n)) := by linarith
      have hmul := mul_le_mul_of_nonneg_left hlin' (le_of_lt (Real.exp_pos (-t * (m : ℝ) * (d : ℝ))))
      exact le_trans hmul hexp_ratio
    have hmul2 := mul_le_mul_of_nonneg_left hstep1
      (by positivity : (0 : ℝ) ≤ (22 / 100 : ℝ) / ((n : ℝ) + 1) * Real.exp (α * Real.sqrt n))
    have heq_rhs : (22 / 100 : ℝ) / ((n : ℝ) + 1) * Real.exp (α * Real.sqrt n) *
        ((((n : ℝ) + 1) / ((n - d * m : ℕ) + 1 : ℝ)) *
          Real.exp (α * (Real.sqrt (n - d * m : ℕ) - Real.sqrt n))) =
        (22 / 100 : ℝ) / ((n - d * m : ℕ) + 1 : ℝ) * Real.exp (α * Real.sqrt (n - d * m : ℕ)) := by
      have hne1 : (n : ℝ) + 1 ≠ 0 := by positivity
      have hexp_eq : Real.exp (α * Real.sqrt n) * Real.exp (α * (Real.sqrt (n - d * m : ℕ) - Real.sqrt n)) =
          Real.exp (α * Real.sqrt (n - d * m : ℕ)) := by
        rw [← Real.exp_add]; congr 1; ring
      calc (22 / 100 : ℝ) / ((n : ℝ) + 1) * Real.exp (α * Real.sqrt n) *
            ((((n : ℝ) + 1) / ((n - d * m : ℕ) + 1 : ℝ)) *
              Real.exp (α * (Real.sqrt (n - d * m : ℕ) - Real.sqrt n)))
          = ((22 / 100 : ℝ) / ((n : ℝ) + 1) * (((n : ℝ) + 1) / ((n - d * m : ℕ) + 1 : ℝ))) *
              (Real.exp (α * Real.sqrt n) * Real.exp (α * (Real.sqrt (n - d * m : ℕ) - Real.sqrt n))) := by ring
        _ = (22 / 100 : ℝ) / ((n - d * m : ℕ) + 1 : ℝ) * Real.exp (α * Real.sqrt (n - d * m : ℕ)) := by
              rw [hexp_eq]; field_simp
    rw [heq_rhs] at hmul2
    exact hmul2
  suffices hratio : (n : ℝ) ≤
      ∑ m ∈ Finset.Icc 1 45, ∑ d ∈ (Finset.Icc 1 (K / m)).filter (fun d => ¬ 3 ∣ d),
        (d : ℝ) * (Real.exp (-t * (m : ℝ) * (d : ℝ)) *
          (1 + (m : ℝ) * (d : ℝ) / ((n : ℝ) + 1) -
            α * ((m : ℝ) * (d : ℝ)) ^ 2 / (6 * (n : ℝ) * Real.sqrt n))) by
    have h1 : lbR3 n * (n : ℝ) ≤ (n : ℝ) * (threeRegularCount n : ℝ) := by
      calc lbR3 n * (n : ℝ)
          ≤ lbR3 n * ∑ m ∈ Finset.Icc 1 45, ∑ d ∈ (Finset.Icc 1 (K / m)).filter (fun d => ¬ 3 ∣ d),
              (d : ℝ) * (Real.exp (-t * (m : ℝ) * (d : ℝ)) *
                (1 + (m : ℝ) * (d : ℝ) / ((n : ℝ) + 1) -
                  α * ((m : ℝ) * (d : ℝ)) ^ 2 / (6 * (n : ℝ) * Real.sqrt n))) :=
            mul_le_mul_of_nonneg_left hratio (le_of_lt hlb_pos)
        _ = ∑ m ∈ Finset.Icc 1 45, ∑ d ∈ (Finset.Icc 1 (K / m)).filter (fun d => ¬ 3 ∣ d),
              (d : ℝ) * (lbR3 n * (Real.exp (-t * (m : ℝ) * (d : ℝ)) *
                (1 + (m : ℝ) * (d : ℝ) / ((n : ℝ) + 1) -
                  α * ((m : ℝ) * (d : ℝ)) ^ 2 / (6 * (n : ℝ) * Real.sqrt n)))) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro m _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro d _; ring
        _ ≤ ∑ m ∈ Finset.Icc 1 45, ∑ d ∈ (Finset.Icc 1 (K / m)).filter (fun d => ¬ 3 ∣ d),
              (d : ℝ) * lbR3 (n - d * m) := by
            apply Finset.sum_le_sum; intro m hm
            apply Finset.sum_le_sum; intro d hd
            exact mul_le_mul_of_nonneg_left (hterm m hm d hd) (Nat.cast_nonneg d)
        _ ≤ (n : ℝ) * (threeRegularCount n : ℝ) := hge_sub
    nlinarith
  have hinner : ∀ m ∈ Finset.Icc (1 : ℕ) 45,
      (2 / (3 * (t * (m : ℝ)) ^ 2) -
        (9 / 2900 / (t * (m : ℝ)) ^ 2 + 10 / 2900 / (t * (m : ℝ)) + 1 / 2900)) +
      (m : ℝ) / ((n : ℝ) + 1) * (113 / (100 * (t * (m : ℝ)) ^ 3)) -
      α * (m : ℝ) ^ 2 / (6 * (n : ℝ) * Real.sqrt n) *
        ((if m ≤ 27 then (470 : ℝ) else 625) / (100 * (t * (m : ℝ)) ^ 4)) ≤
      ∑ d ∈ (Finset.Icc 1 (K / m)).filter (fun d => ¬ 3 ∣ d),
        (d : ℝ) * (Real.exp (-t * (m : ℝ) * (d : ℝ)) *
          (1 + (m : ℝ) * (d : ℝ) / ((n : ℝ) + 1) -
            α * ((m : ℝ) * (d : ℝ)) ^ 2 / (6 * (n : ℝ) * Real.sqrt n))) := by
    intro m hm
    rw [Finset.mem_Icc] at hm
    set u : ℝ := t * (m : ℝ)
    set D : ℕ := K / m
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm.1
    have hu0 : 0 < u := by positivity
    have hu1 : u ≤ 17 / 10 := by
      dsimp only [u, t, α]
      have hm_le : (m : ℝ) ≤ 45 := Nat.cast_le.mpr hm.2
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
    have hpow_eq : ∀ d : ℕ, Real.exp (-t * (m : ℝ) * (d : ℝ)) = (Real.exp (-u)) ^ d := by
      intro d; dsimp only [u]; rw [← Real.exp_nat_mul]; congr 1; ring
    have hsplit_sum : ∑ d ∈ (Finset.Icc 1 D).filter (fun d => ¬ 3 ∣ d),
          (d : ℝ) * (Real.exp (-t * (m : ℝ) * (d : ℝ)) *
            (1 + (m : ℝ) * (d : ℝ) / ((n : ℝ) + 1) -
              α * ((m : ℝ) * (d : ℝ)) ^ 2 / (6 * (n : ℝ) * Real.sqrt n))) =
        (∑ d ∈ (Finset.Icc 1 D).filter (fun d => ¬ 3 ∣ d), (d : ℝ) * (Real.exp (-u)) ^ d) +
        (m : ℝ) / ((n : ℝ) + 1) * (∑ d ∈ (Finset.Icc 1 D).filter (fun d => ¬ 3 ∣ d), (d : ℝ) ^ 2 * (Real.exp (-u)) ^ d) -
        α * (m : ℝ) ^ 2 / (6 * (n : ℝ) * Real.sqrt n) *
          (∑ d ∈ (Finset.Icc 1 D).filter (fun d => ¬ 3 ∣ d), (d : ℝ) ^ 3 * (Real.exp (-u)) ^ d) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro d _; rw [hpow_eq d]; ring
    rw [hsplit_sum]
    have hw_ge : 8 ≤ ((D : ℝ) + 1) * u := by
      have hDm : K + 1 ≤ (D + 1) * m := by
        have h1 : K < m * (D + 1) := Nat.lt_mul_div_succ K hm.1
        nlinarith
      have hDm_r : (K : ℝ) + 1 ≤ ((D : ℝ) + 1) * (m : ℝ) := by exact_mod_cast hDm
      have h8sq : 8 * Real.sqrt n ≤ ((D : ℝ) + 1) * (m : ℝ) := by linarith
      have hmul := mul_le_mul_of_nonneg_left h8sq (le_of_lt ht_pos)
      have hlhs : t * (8 * Real.sqrt n) = 4 * α := by dsimp only [t]; field_simp; ring
      have hrhs : t * (((D : ℝ) + 1) * (m : ℝ)) = ((D : ℝ) + 1) * u := by dsimp only [u]; ring
      rw [hlhs, hrhs] at hmul; dsimp only [α] at hmul; linarith
    have hd1 := sum_3reg_d1_ge hu0 hu1 hw_ge
    have hd2 := sum_3reg_d2_ge hu0 hu1 hw_ge
    have hd3 : ∑ d ∈ (Finset.Icc 1 D).filter (fun d => ¬ 3 ∣ d), (d : ℝ) ^ 3 * (Real.exp (-u)) ^ d ≤
        (if m ≤ 27 then (470 : ℝ) else 625) / (100 * u ^ 4) := by
      split_ifs with hm27
      · have hu_le1 : u ≤ 1 := by
          dsimp only [u, t, α]
          have hm_le : (m : ℝ) ≤ 27 := Nat.cast_le.mpr hm27
          rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
          nlinarith
        exact sum_3reg_d3_le_small hu0 hu_le1 D
      · calc ∑ d ∈ (Finset.Icc 1 D).filter (fun d => ¬ 3 ∣ d), (d : ℝ) ^ 3 * (Real.exp (-u)) ^ d
            ≤ ∑ d ∈ Finset.Icc 1 D, (d : ℝ) ^ 3 * (Real.exp (-u)) ^ d := by
              apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              intro _ _ _; positivity
          _ ≤ Real.exp (-u) * (1 + 4 * Real.exp (-u) + Real.exp (-u) ^ 2) / (1 - Real.exp (-u)) ^ 4 :=
              sum_Icc_cube_mul_pow_le D (le_of_lt (Real.exp_pos _)) (Real.exp_lt_one_iff.mpr (by linarith))
          _ ≤ 625 / (100 * u ^ 4) := exp_d3_all_le hu0 hu1
    have h2' := mul_le_mul_of_nonneg_left hd2 (by positivity : 0 ≤ (m : ℝ) / ((n : ℝ) + 1))
    have h3' := mul_le_mul_of_nonneg_left hd3 (by positivity : 0 ≤ α * (m : ℝ) ^ 2 / (6 * (n : ℝ) * Real.sqrt n))
    dsimp only [u] at hd1 h2' h3' ⊢
    linarith
  have hsum_ge := Finset.sum_le_sum hinner
  exact le_trans (threeRegularCount_step_algebra hn) hsum_ge

end ThreeRegularRecurrence

section BasisUpperBound

/-- Geometric sum bound `∑_{j=1}^M r^j ≤ r / (1 - r)` for `0 ≤ r < 1`. -/
lemma geom_Icc_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (M : ℕ) :
    ∑ j ∈ Finset.Icc 1 M, r ^ j ≤ r / (1 - r) := by
  have h1mr : 0 < 1 - r := by linarith
  have hmul : (1 - r) * ∑ j ∈ Finset.Icc 1 M, r ^ j = r - r ^ (M + 1) := by
    induction M with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1), mul_add, ih]
      ring
  have hnn : 0 ≤ r ^ (M + 1) := pow_nonneg hr0 _
  rw [le_div_iff₀ h1mr]
  nlinarith

/-- Symmetric integer geometric sum bound `∑_{z=-M}^M r^|z| ≤ (1 + r) / (1 - r)`. -/
lemma sum_Icc_int_pow_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (M : ℕ) :
    ∑ z ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), r ^ Int.natAbs z ≤ (1 + r) / (1 - r) := by
  have hsplit : ∑ z ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), r ^ Int.natAbs z =
      1 + 2 * ∑ j ∈ Finset.Icc 1 M, r ^ j := by
    induction M with
    | zero => simp
    | succ m ih =>
      have hU : Finset.Icc (-((m + 1 : ℕ) : ℤ)) ((m + 1 : ℕ) : ℤ) =
          insert (-((m + 1 : ℕ) : ℤ)) (insert (((m + 1 : ℕ) : ℤ)) (Finset.Icc (-(m : ℤ)) (m : ℤ))) := by
        ext z; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot1 : -((m + 1 : ℕ) : ℤ) ∉ insert (((m + 1 : ℕ) : ℤ)) (Finset.Icc (-(m : ℤ)) (m : ℤ)) := by
        simp only [Finset.mem_insert, Finset.mem_Icc]; omega
      have hnot2 : (((m + 1 : ℕ) : ℤ)) ∉ Finset.Icc (-(m : ℤ)) (m : ℤ) := by
        simp only [Finset.mem_Icc]; omega
      rw [hU, Finset.sum_insert hnot1, Finset.sum_insert hnot2, ih,
        Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
      have ha1 : Int.natAbs (-((m + 1 : ℕ) : ℤ)) = m + 1 := by rw [Int.natAbs_neg, Int.natAbs_natCast]
      have ha2 : Int.natAbs (((m + 1 : ℕ) : ℤ)) = m + 1 := Int.natAbs_natCast _
      rw [ha1, ha2]
      ring
  rw [hsplit]
  have hgeom := geom_Icc_le hr0 hr1 M
  have h1mr : 0 < 1 - r := by linarith
  have heq : 1 + 2 * (r / (1 - r)) = (1 + r) / (1 - r) := by field_simp; ring
  linarith

/-- Finite generating function upper bound for `B m` over `m ≤ M`. -/
lemma basis_gf_partial_le {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (M : ℕ) :
    ∑ m ∈ Finset.range (M + 1), (B m : ℝ) * q ^ m ≤
      ∑ d ∈ Finset.range (M + 1),
        q ^ (d ^ 2) * ∏ k ∈ Finset.Icc 1 d, (1 + q ^ k) / (1 - q ^ k) := by
  let S : Finset (Σ d : ℕ, (Fin d → ℤ)) :=
    (Finset.range (M + 1)).sigma (fun d =>
      Fintype.piFinset (fun _ : Fin d => Finset.Icc (-(M : ℤ)) (M : ℤ)))
  let w : (Σ d : ℕ, (Fin d → ℤ)) → ℕ :=
    fun p => p.1 ^ 2 + ∑ i : Fin p.1, (i.val + 1) * Int.natAbs (p.2 i)
  have hS_sum : ∑ p ∈ S, q ^ (w p) ≤
      ∑ d ∈ Finset.range (M + 1),
        q ^ (d ^ 2) * ∏ k ∈ Finset.Icc 1 d, (1 + q ^ k) / (1 - q ^ k) := by
    dsimp only [S]
    rw [Finset.sum_sigma]
    apply Finset.sum_le_sum
    intro d _
    have hfactor : ∑ g ∈ Fintype.piFinset (fun _ : Fin d => Finset.Icc (-(M : ℤ)) (M : ℤ)),
          q ^ (w ⟨d, g⟩) =
        q ^ (d ^ 2) * ∏ i : Fin d, ∑ z ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
          (q ^ (i.val + 1)) ^ Int.natAbs z := by
      have hrew : ∀ g : Fin d → ℤ, q ^ (w ⟨d, g⟩) =
          q ^ (d ^ 2) * ∏ i : Fin d, (q ^ (i.val + 1)) ^ Int.natAbs (g i) := by
        intro g
        dsimp only [w]
        rw [pow_add, ← Finset.prod_pow_eq_pow_sum]
        congr 1
        apply Finset.prod_congr rfl
        intro i _
        rw [pow_mul]
      rw [Finset.sum_congr rfl (fun g _ => hrew g), ← Finset.mul_sum]
      congr 1
      have hprod_pi : ∀ (k : ℕ) (F : Fin k → ℤ → ℝ),
          ∑ g ∈ Fintype.piFinset (fun _ : Fin k => Finset.Icc (-(M : ℤ)) (M : ℤ)), ∏ i : Fin k, F i (g i) =
            ∏ i : Fin k, ∑ z ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), F i z := by
        intro k
        induction k with
        | zero =>
          intro F
          simp [Fintype.piFinset_of_isEmpty]
        | succ k ih =>
          intro F
          rw [Fin.prod_univ_succ]
          have hbij : ∑ g ∈ Fintype.piFinset (fun _ : Fin (k + 1) => Finset.Icc (-(M : ℤ)) (M : ℤ)),
                ∏ i : Fin (k + 1), F i (g i) =
              ∑ p ∈ (Finset.Icc (-(M : ℤ)) (M : ℤ)) ×ˢ
                Fintype.piFinset (fun _ : Fin k => Finset.Icc (-(M : ℤ)) (M : ℤ)),
                F 0 p.1 * ∏ i : Fin k, F i.succ (p.2 i) := by
            refine Finset.sum_nbij (fun g => (g 0, fun i : Fin k => g i.succ)) ?_ ?_ ?_ ?_
            · intro g hg
              rw [Fintype.mem_piFinset] at hg
              rw [Finset.mem_product, Fintype.mem_piFinset]
              exact ⟨hg 0, fun i => hg i.succ⟩
            · intro g1 _ g2 _ h
              have h0 : g1 0 = g2 0 := congrArg Prod.fst h
              have hs : (fun i : Fin k => g1 i.succ) = (fun i : Fin k => g2 i.succ) := congrArg Prod.snd h
              funext i
              exact Fin.cases h0 (fun j => congrFun hs j) i
            · intro ⟨z0, g'⟩ hp
              rw [Finset.mem_coe, Finset.mem_product, Fintype.mem_piFinset] at hp
              refine ⟨Fin.cons z0 g', ?_, ?_⟩
              · rw [Finset.mem_coe, Fintype.mem_piFinset]
                intro i; exact Fin.cases hp.1 (fun j => hp.2 j) i
              · ext
                · simp
                · simp
            · intro g _
              rw [Fin.prod_univ_succ]
          rw [hbij, Finset.sum_product, ← ih (fun i z => F i.succ z)]
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl; intro z _
          simp only
          rw [← Finset.mul_sum]
      exact hprod_pi d (fun i z => (q ^ (i.val + 1)) ^ Int.natAbs z)
    rw [hfactor]
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg (le_of_lt hq0) _)
    have hprod_eq : ∏ k ∈ Finset.Icc 1 d, (1 + q ^ k) / (1 - q ^ k) =
        ∏ i : Fin d, (1 + q ^ (i.val + 1)) / (1 - q ^ (i.val + 1)) := by
      rw [Fin.prod_univ_eq_prod_range (fun k => (1 + q ^ (k + 1)) / (1 - q ^ (k + 1))) d]
      symm
      refine Finset.prod_nbij (· + 1) ?_ ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_range] at hk; rw [Finset.mem_Icc]; omega
      · intro a _ b _ h; dsimp only at h; omega
      · intro k hk; rw [Finset.mem_coe, Finset.mem_Icc] at hk
        exact ⟨k - 1, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by dsimp only; omega⟩
      · intro _ _; rfl
    rw [hprod_eq]
    apply Finset.prod_le_prod
    · intro i _; apply Finset.sum_nonneg; intro z _; positivity
    · intro i _
      have hr0 : 0 ≤ q ^ (i.val + 1) := pow_nonneg (le_of_lt hq0) _
      have hr1 : q ^ (i.val + 1) < 1 := pow_lt_one₀ (le_of_lt hq0) hq1 (Nat.succ_ne_zero _)
      exact sum_Icc_int_pow_le hr0 hr1 M
  refine le_trans ?_ hS_sum
  have hlhs : ∑ m ∈ Finset.range (M + 1), (B m : ℝ) * q ^ m =
      ∑ m ∈ Finset.range (M + 1), ∑ _x ∈ basisEnc m, q ^ m := by
    apply Finset.sum_congr rfl; intro m _
    rw [Finset.sum_const, nsmul_eq_mul]; rfl
  have hlhs_sig : ∑ m ∈ Finset.range (M + 1), ∑ _x ∈ basisEnc m, q ^ m =
      ∑ a ∈ (Finset.range (M + 1)).sigma (fun m => basisEnc m), q ^ a.1 :=
    (Finset.sum_sigma (Finset.range (M + 1)) (fun m => basisEnc m) (fun a => q ^ a.1)).symm
  rw [hlhs, hlhs_sig]
  let emb : (Σ m : ℕ, (Σ d : Fin (m + 1), (Fin d.val → Fin (2 * m + 1)))) → (Σ d : ℕ, (Fin d → ℤ)) :=
    fun ⟨m, ⟨d, f⟩⟩ => ⟨d.val, fun i => (f i : ℤ) - (m : ℤ)⟩
  have hmaps : ∀ a ∈ (Finset.range (M + 1)).sigma (fun m => basisEnc m), emb a ∈ S := by
    intro ⟨m, ⟨d, f⟩⟩ ha
    rw [Finset.mem_sigma] at ha
    have hm : m ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha.1)
    have hdlt : d.val < m + 1 := d.isLt
    dsimp only [emb, S]
    rw [Finset.mem_sigma]
    refine ⟨Finset.mem_range.mpr (by dsimp only; omega), ?_⟩
    rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_Icc]
    have hfi := (f i).isLt
    dsimp only
    omega
  have hw_eq : ∀ a ∈ (Finset.range (M + 1)).sigma (fun m => basisEnc m), w (emb a) = a.1 := by
    intro ⟨m, ⟨d, f⟩⟩ ha
    rw [Finset.mem_sigma] at ha
    have hmem := ha.2
    unfold basisEnc at hmem
    rw [Finset.mem_filter] at hmem
    dsimp only [w, emb]
    unfold hookWeight at hmem
    rw [sq]
    exact hmem.2
  have hinj : Set.InjOn emb ↑((Finset.range (M + 1)).sigma (fun m => basisEnc m)) := by
    intro ⟨m1, ⟨d1, f1⟩⟩ h1 ⟨m2, ⟨d2, f2⟩⟩ h2 heq
    have hm_eq : m1 = m2 := by
      have hw1 := hw_eq ⟨m1, ⟨d1, f1⟩⟩ h1
      have hw2 := hw_eq ⟨m2, ⟨d2, f2⟩⟩ h2
      dsimp only at hw1 hw2
      rw [← hw1, ← hw2, heq]
    subst hm_eq
    dsimp only [emb] at heq
    have hd_val : d1.val = d2.val := congrArg Sigma.fst heq
    have hd_eq : d1 = d2 := Fin.ext hd_val
    subst hd_eq
    have hf_eq' : (fun i : Fin d1.val => (f1 i : ℤ) - (m1 : ℤ)) =
        (fun i : Fin d1.val => (f2 i : ℤ) - (m1 : ℤ)) := eq_of_heq (Sigma.mk.inj heq).2
    have hf_eq : f1 = f2 := by
      funext i
      have hi := congrFun hf_eq' i
      ext
      omega
    subst hf_eq
    rfl
  calc ∑ a ∈ (Finset.range (M + 1)).sigma (fun m => basisEnc m), q ^ a.1
      = ∑ a ∈ (Finset.range (M + 1)).sigma (fun m => basisEnc m), q ^ (w (emb a)) := by
        apply Finset.sum_congr rfl; intro a ha; rw [hw_eq a ha]
    _ = ∑ p ∈ ((Finset.range (M + 1)).sigma (fun m => basisEnc m)).image emb, q ^ (w p) := by
        symm; exact Finset.sum_image (fun a ha b hb h => hinj ha hb h)
    _ ≤ ∑ p ∈ S, q ^ (w p) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro p hp; rcases Finset.mem_image.mp hp with ⟨a, ha, rfl⟩; exact hmaps a ha
        · intro _ _ _; positivity

/-- From a uniform bound `U` on the partial generating function sums, deduce a bound on `B n`. -/
lemma B_le_of_gf_ub {t U : ℝ} (ht : 0 < t) (n : ℕ)
    (hU : ∀ M : ℕ, ∑ d ∈ Finset.range (M + 1),
      (Real.exp (-t)) ^ (d ^ 2) *
        ∏ k ∈ Finset.Icc 1 d, (1 + (Real.exp (-t)) ^ k) / (1 - (Real.exp (-t)) ^ k) ≤ U) :
    (B n : ℝ) ≤ (1 - Real.exp (-t)) * Real.exp (t * (n : ℝ)) * U := by
  set q : ℝ := Real.exp (-t)
  have hq0 : 0 < q := Real.exp_pos (-t)
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h1mq : 0 < 1 - q := by linarith
  have hstep : ∀ M : ℕ, n ≤ M → (B n : ℝ) * (q ^ n - q ^ (M + 1)) ≤ (1 - q) * U := by
    intro M hM
    have hgeom : (1 - q) * ∑ m ∈ Finset.Ico n (M + 1), q ^ m = q ^ n - q ^ (M + 1) := by
      induction M with
      | zero =>
        have hn0 : n = 0 := by omega
        subst hn0; simp
      | succ k ih =>
        by_cases hnk : n ≤ k
        · rw [Finset.sum_Ico_succ_top (by omega : n ≤ k + 1), mul_add, ih hnk]
          ring
        · have hne : n = k + 1 := by omega
          subst hne
          rw [Finset.sum_Ico_succ_top (le_refl _), Finset.Ico_self, Finset.sum_empty, zero_add]
          ring
    have hmono_sum : (B n : ℝ) * ∑ m ∈ Finset.Ico n (M + 1), q ^ m ≤
        ∑ m ∈ Finset.range (M + 1), (B m : ℝ) * q ^ m := by
      rw [Finset.mul_sum]
      calc ∑ m ∈ Finset.Ico n (M + 1), (B n : ℝ) * q ^ m
          ≤ ∑ m ∈ Finset.Ico n (M + 1), (B m : ℝ) * q ^ m := by
            apply Finset.sum_le_sum; intro m hm
            rw [Finset.mem_Ico] at hm
            exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (B_monotone hm.1)) (pow_nonneg (le_of_lt hq0) _)
        _ ≤ ∑ m ∈ Finset.range (M + 1), (B m : ℝ) * q ^ m := by
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro m hm; rw [Finset.mem_Ico] at hm; exact Finset.mem_range.mpr hm.2
            · intro _ _ _; positivity
    have hgf := le_trans (basis_gf_partial_le hq0 hq1 M) (hU M)
    have hmul := mul_le_mul_of_nonneg_left (le_trans hmono_sum hgf) (le_of_lt h1mq)
    rw [← mul_assoc, mul_comm (1 - q) (B n : ℝ), mul_assoc, hgeom] at hmul
    exact hmul
  have hmain : (B n : ℝ) * q ^ n ≤ (1 - q) * U := by
    apply le_of_forall_pos_le_add
    intro ε hε
    have hB_nn : (0 : ℝ) ≤ (B n : ℝ) := Nat.cast_nonneg _
    set M : ℕ := max n (Nat.ceil (((B n : ℝ) + 1) / (t * ε)) + 1)
    have hMn : n ≤ M := le_max_left _ _
    have hM_ge : ((B n : ℝ) + 1) / (t * ε) < (M : ℝ) := by
      have h1 : ((B n : ℝ) + 1) / (t * ε) ≤ (Nat.ceil (((B n : ℝ) + 1) / (t * ε)) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (((B n : ℝ) + 1) / (t * ε)) + 1 : ℕ) ≤ M := le_max_right _ _
      have h3 : (Nat.ceil (((B n : ℝ) + 1) / (t * ε)) : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast h2
      linarith
    have hqM : (B n : ℝ) * q ^ (M + 1) ≤ ε := by
      have hpow : q ^ (M + 1) ≤ 1 / (t * ((M : ℝ) + 1)) := by
        have h1 : q ^ (M + 1) = Real.exp (-(t * ((M : ℝ) + 1))) := by
          dsimp only [q]; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
        rw [h1, Real.exp_neg, inv_eq_one_div]
        apply one_div_le_one_div_of_le (by positivity)
        linarith [Real.add_one_le_exp (t * ((M : ℝ) + 1))]
      have h2 : (B n : ℝ) * (1 / (t * ((M : ℝ) + 1))) ≤ ε := by
        rw [mul_one_div, div_le_iff₀ (by positivity)]
        have h3 : ((B n : ℝ) + 1) < (M : ℝ) * (t * ε) := (div_lt_iff₀ (by positivity)).mp hM_ge
        nlinarith
      exact le_trans (mul_le_mul_of_nonneg_left hpow hB_nn) h2
    have hs := hstep M hMn
    linarith
  have hqn : q ^ n = Real.exp (-(t * (n : ℝ))) := by
    dsimp only [q]; rw [← Real.exp_nat_mul]; congr 1; ring
  have hmul := mul_le_mul_of_nonneg_right hmain (le_of_lt (Real.exp_pos (t * (n : ℝ))))
  rw [hqn, Real.exp_neg, mul_assoc, inv_mul_cancel₀ (ne_of_gt (Real.exp_pos _)), mul_one] at hmul
  linarith

/-- Telescoping upper bound on `∑_{j=3}^{N-1} 1 / (2 j + 1)^2`. -/
lemma sum_odd_inv_sq_tail (N : ℕ) :
    ∑ j ∈ Finset.Ico 3 N, (1 : ℝ) / (2 * (j : ℝ) + 1) ^ 2 ≤ 826 / 10000 := by
  have h15 : ∑ j ∈ Finset.Ico (3 : ℕ) 15, (1 : ℝ) / (2 * (j : ℝ) + 1) ^ 2 ≤ 6593 / 100000 := by
    norm_num [Finset.sum_Ico_succ_top]
  by_cases hN : N ≤ 15
  · calc ∑ j ∈ Finset.Ico 3 N, (1 : ℝ) / (2 * (j : ℝ) + 1) ^ 2
        ≤ ∑ j ∈ Finset.Ico (3 : ℕ) 15, (1 : ℝ) / (2 * (j : ℝ) + 1) ^ 2 := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro j hj; rw [Finset.mem_Ico] at hj ⊢; omega
          · intro _ _ _; positivity
      _ ≤ 6593 / 100000 := h15
      _ ≤ 826 / 10000 := by norm_num
  · push Not at hN
    have hsplit : Finset.Ico 3 N = Finset.Ico (3 : ℕ) 15 ∪ Finset.Ico 15 N := by
      ext j; simp only [Finset.mem_Ico, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Ico (3 : ℕ) 15) (Finset.Ico 15 N) := by
      rw [Finset.disjoint_left]; intro j h1 h2; rw [Finset.mem_Ico] at h1 h2; omega
    rw [hsplit, Finset.sum_union hdisj]
    have htail : ∑ j ∈ Finset.Ico 15 N, (1 : ℝ) / (2 * (j : ℝ) + 1) ^ 2 ≤ 1 / 60 := by
      have hterm : ∀ j ∈ Finset.Ico 15 N,
          (1 : ℝ) / (2 * (j : ℝ) + 1) ^ 2 ≤
            (1 / 2) * (1 / (2 * (j : ℝ)) - 1 / (2 * ((j : ℝ) + 1))) := by
        intro j hj
        rw [Finset.mem_Ico] at hj
        have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
        have h1 : (1 / 2 : ℝ) * (1 / (2 * (j : ℝ)) - 1 / (2 * ((j : ℝ) + 1))) =
            1 / (2 * (j : ℝ) * (2 * (j : ℝ) + 2)) := by field_simp; ring
        rw [h1]
        apply one_div_le_one_div_of_le (by positivity)
        nlinarith
      have htele : ∀ K : ℕ, 15 ≤ K →
          ∑ j ∈ Finset.Ico 15 K, (1 / 2 : ℝ) * (1 / (2 * (j : ℝ)) - 1 / (2 * ((j : ℝ) + 1))) =
            (1 / 2) * (1 / 30 - 1 / (2 * (K : ℝ))) := by
        intro K hK
        induction K with
        | zero => omega
        | succ k ih =>
          by_cases hk : 15 ≤ k
          · rw [Finset.sum_Ico_succ_top hk, ih hk]
            push_cast; ring
          · have hk15 : k = 14 := by omega
            subst hk15
            simp; norm_num
      calc ∑ j ∈ Finset.Ico 15 N, (1 : ℝ) / (2 * (j : ℝ) + 1) ^ 2
          ≤ ∑ j ∈ Finset.Ico 15 N, (1 / 2 : ℝ) * (1 / (2 * (j : ℝ)) - 1 / (2 * ((j : ℝ) + 1))) :=
            Finset.sum_le_sum hterm
        _ = (1 / 2) * (1 / 30 - 1 / (2 * (N : ℝ))) := htele N (le_of_lt hN)
        _ ≤ 1 / 60 := by
            have : (0 : ℝ) ≤ 1 / (2 * (N : ℝ)) := by positivity
            linarith
    linarith

/-- Odd power series limit for `log ((1 + x) / (1 - x))`. -/
lemma log_one_add_div_one_sub_tendsto {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    Filter.Tendsto
      (fun N : ℕ => 2 * ∑ j ∈ Finset.range N, x ^ (2 * j + 1) / (2 * (j : ℝ) + 1))
      Filter.atTop (nhds (Real.log ((1 + x) / (1 - x)))) := by
  have h1 := Real.hasSum_pow_div_log_of_abs_lt_one (x := x) (by rw [abs_of_pos hx0]; exact hx1)
  have h2 := Real.hasSum_pow_div_log_of_abs_lt_one (x := -x) (by rw [abs_neg, abs_of_pos hx0]; exact hx1)
  have hsub := h1.sub h2
  have hlog : -Real.log (1 - x) - -Real.log (1 - -x) = Real.log ((1 + x) / (1 - x)) := by
    rw [sub_neg_eq_add, Real.log_div (by linarith) (by linarith)]
    ring
  rw [hlog] at hsub
  have hcomp := hsub.tendsto_sum_nat.comp
    (Filter.tendsto_atTop_atTop.mpr (fun b => ⟨b, fun n hn => by omega⟩) :
      Filter.Tendsto (fun N : ℕ => 2 * N) Filter.atTop Filter.atTop)
  have heq : ∀ N : ℕ,
      ∑ k ∈ Finset.range (2 * N), (x ^ (k + 1) / ((k : ℝ) + 1) - (-x) ^ (k + 1) / ((k : ℝ) + 1)) =
        2 * ∑ j ∈ Finset.range N, x ^ (2 * j + 1) / (2 * (j : ℝ) + 1) := by
    intro N
    induction N with
    | zero => simp
    | succ m ih =>
      rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega,
        Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ, mul_add]
      have hodd : (-x) ^ (2 * m + 1) = -(x ^ (2 * m + 1)) := by
        rw [neg_pow, Odd.neg_one_pow ⟨m, rfl⟩]; ring
      have heven : (-x) ^ (2 * m + 1 + 1) = x ^ (2 * m + 1 + 1) := by
        rw [neg_pow, Even.neg_one_pow ⟨m + 1, by omega⟩]; ring
      rw [hodd, heven]
      push_cast; ring
  exact hcomp.congr heq

/-- Upper bound on `∑_{k=1}^d log ((1 + e^{-kt}) / (1 - e^{-kt}))`. -/
lemma log_prod_factor_le {t : ℝ} (ht : 0 < t) (d : ℕ) :
    ∑ k ∈ Finset.Icc 1 d, Real.log ((1 + (Real.exp (-t)) ^ k) / (1 - (Real.exp (-t)) ^ k)) ≤
      (2 * (1 - Real.exp (-((d : ℝ) * t))) +
        (2 / 9) * (1 - Real.exp (-(3 * (d : ℝ) * t))) +
        (2 / 25) * (1 - Real.exp (-(5 * (d : ℝ) * t))) +
        1652 / 10000) / t := by
  set q : ℝ := Real.exp (-t)
  have hq0 : 0 < q := Real.exp_pos (-t)
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have htend : Filter.Tendsto
      (fun N : ℕ => ∑ k ∈ Finset.Icc 1 d,
        2 * ∑ j ∈ Finset.range N, (q ^ k) ^ (2 * j + 1) / (2 * (j : ℝ) + 1))
      Filter.atTop
      (nhds (∑ k ∈ Finset.Icc 1 d, Real.log ((1 + q ^ k) / (1 - q ^ k)))) := by
    apply tendsto_finsetSum
    intro k hk
    rw [Finset.mem_Icc] at hk
    exact log_one_add_div_one_sub_tendsto (pow_pos hq0 k)
      (pow_lt_one₀ (le_of_lt hq0) hq1 (by omega))
  apply le_of_tendsto htend
  rw [Filter.eventually_atTop]
  refine ⟨3, fun N hN => ?_⟩
  have hswap : ∑ k ∈ Finset.Icc 1 d, 2 * ∑ j ∈ Finset.range N, (q ^ k) ^ (2 * j + 1) / (2 * (j : ℝ) + 1) =
      ∑ j ∈ Finset.range N, (2 / (2 * (j : ℝ) + 1)) * ∑ k ∈ Finset.Icc 1 d, (q ^ (2 * j + 1)) ^ k := by
    have h1 : ∀ k ∈ Finset.Icc 1 d,
        2 * ∑ j ∈ Finset.range N, (q ^ k) ^ (2 * j + 1) / (2 * (j : ℝ) + 1) =
          ∑ j ∈ Finset.range N, 2 * ((q ^ k) ^ (2 * j + 1) / (2 * (j : ℝ) + 1)) :=
      fun _ _ => Finset.mul_sum _ _ _
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro j _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro k _
    rw [← pow_mul, mul_comm k (2 * j + 1), pow_mul]
    ring
  rw [hswap]
  have hgeom_exact : ∀ m : ℕ, 0 < m →
      ∑ k ∈ Finset.Icc 1 d, (q ^ m) ^ k ≤ (1 - Real.exp (-((m : ℝ) * (d : ℝ) * t))) / ((m : ℝ) * t) := by
    intro m hm
    set u : ℝ := (m : ℝ) * t
    have hu : 0 < u := by positivity
    have hqm : q ^ m = Real.exp (-u) := by
      dsimp only [q, u]; rw [← Real.exp_nat_mul]; congr 1; ring
    rw [hqm]
    have h1me : 0 < 1 - Real.exp (-u) := by
      have : Real.exp (-u) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      linarith
    have hsum : (1 - Real.exp (-u)) * ∑ k ∈ Finset.Icc 1 d, (Real.exp (-u)) ^ k =
        Real.exp (-u) * (1 - Real.exp (-((d : ℝ) * u))) := by
      have h1 : ∀ d' : ℕ, (1 - Real.exp (-u)) * ∑ k ∈ Finset.Icc 1 d', (Real.exp (-u)) ^ k =
          Real.exp (-u) - (Real.exp (-u)) ^ (d' + 1) := by
        intro d'
        induction d' with
        | zero => simp
        | succ m' ih =>
          rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m' + 1), mul_add, ih]
          ring
      rw [h1 d, pow_succ', ← Real.exp_nat_mul]
      have : ((d : ℝ) * (-u)) = -((d : ℝ) * u) := by ring
      rw [this]; ring
    have heu : u ≤ Real.exp u - 1 := by linarith [Real.add_one_le_exp u]
    have hinv : Real.exp (-u) / (1 - Real.exp (-u)) ≤ 1 / u := by
      have heq : Real.exp (-u) / (1 - Real.exp (-u)) = 1 / (Real.exp u - 1) := by
        rw [Real.exp_neg]
        have hpos : 0 < Real.exp u := Real.exp_pos u
        have hne : Real.exp u - 1 ≠ 0 := by linarith
        field_simp
      rw [heq]
      exact one_div_le_one_div_of_le hu heu
    have hnn : 0 ≤ 1 - Real.exp (-((d : ℝ) * u)) := by
      have hdu : 0 ≤ (d : ℝ) * u := by positivity
      have : Real.exp (-((d : ℝ) * u)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      linarith
    have hdiv : ∑ k ∈ Finset.Icc 1 d, (Real.exp (-u)) ^ k =
        (Real.exp (-u) / (1 - Real.exp (-u))) * (1 - Real.exp (-((d : ℝ) * u))) := by
      rw [← mul_div_right_comm, eq_div_iff (ne_of_gt h1me)]
      linarith
    rw [hdiv, show (1 - Real.exp (-((m : ℝ) * (d : ℝ) * t))) / ((m : ℝ) * t) =
        (1 / u) * (1 - Real.exp (-((d : ℝ) * u))) by dsimp only [u]; ring]
    exact mul_le_mul_of_nonneg_right hinv hnn
  have hsplit : Finset.range N = Finset.range 3 ∪ Finset.Ico 3 N := by
    ext j; simp only [Finset.mem_range, Finset.mem_Ico, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.range 3) (Finset.Ico 3 N) := by
    rw [Finset.disjoint_left]; intro j h1 h2; rw [Finset.mem_range] at h1; rw [Finset.mem_Ico] at h2; omega
  rw [hsplit, Finset.sum_union hdisj]
  have hhead : ∑ j ∈ Finset.range 3, (2 / (2 * (j : ℝ) + 1)) * ∑ k ∈ Finset.Icc 1 d, (q ^ (2 * j + 1)) ^ k ≤
      (2 * (1 - Real.exp (-((d : ℝ) * t))) +
        (2 / 9) * (1 - Real.exp (-(3 * (d : ℝ) * t))) +
        (2 / 25) * (1 - Real.exp (-(5 * (d : ℝ) * t)))) / t := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    have h0 := hgeom_exact 1 (by norm_num)
    have h1 := hgeom_exact 3 (by norm_num)
    have h2 := hgeom_exact 5 (by norm_num)
    norm_num at h0 h1 h2 ⊢
    have h0' : 2 * ∑ k ∈ Finset.Icc 1 d, q ^ k ≤ 2 * (1 - Real.exp (-((d : ℝ) * t))) / t := by
      have := mul_le_mul_of_nonneg_left h0 (by norm_num : (0 : ℝ) ≤ 2)
      have heq0 : (2 : ℝ) * ((1 - Real.exp (-((d : ℝ) * t))) / t) =
          2 * (1 - Real.exp (-((d : ℝ) * t))) / t := by ring
      linarith
    have h1' : (2 / 3) * ∑ k ∈ Finset.Icc 1 d, (q ^ 3) ^ k ≤
        (2 / 9) * (1 - Real.exp (-(3 * (d : ℝ) * t))) / t := by
      have := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 2 / 3)
      have heq1 : (2 / 3 : ℝ) * ((1 - Real.exp (-(3 * (d : ℝ) * t))) / (3 * t)) =
          (2 / 9) * (1 - Real.exp (-(3 * (d : ℝ) * t))) / t := by ring
      linarith
    have h2' : (2 / 5) * ∑ k ∈ Finset.Icc 1 d, (q ^ 5) ^ k ≤
        (2 / 25) * (1 - Real.exp (-(5 * (d : ℝ) * t))) / t := by
      have := mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 2 / 5)
      have heq2 : (2 / 5 : ℝ) * ((1 - Real.exp (-(5 * (d : ℝ) * t))) / (5 * t)) =
          (2 / 25) * (1 - Real.exp (-(5 * (d : ℝ) * t))) / t := by ring
      linarith
    have hadd : (2 * (1 - Real.exp (-((d : ℝ) * t))) +
        (2 / 9) * (1 - Real.exp (-(3 * (d : ℝ) * t))) +
        (2 / 25) * (1 - Real.exp (-(5 * (d : ℝ) * t)))) / t =
        2 * (1 - Real.exp (-((d : ℝ) * t))) / t +
        (2 / 9) * (1 - Real.exp (-(3 * (d : ℝ) * t))) / t +
        (2 / 25) * (1 - Real.exp (-(5 * (d : ℝ) * t))) / t := by ring
    linarith
  have htail : ∑ j ∈ Finset.Ico 3 N, (2 / (2 * (j : ℝ) + 1)) * ∑ k ∈ Finset.Icc 1 d, (q ^ (2 * j + 1)) ^ k ≤
      (1652 / 10000) / t := by
    calc ∑ j ∈ Finset.Ico 3 N, (2 / (2 * (j : ℝ) + 1)) * ∑ k ∈ Finset.Icc 1 d, (q ^ (2 * j + 1)) ^ k
        ≤ ∑ j ∈ Finset.Ico 3 N, (2 / t) * ((1 : ℝ) / (2 * (j : ℝ) + 1) ^ 2) := by
          apply Finset.sum_le_sum; intro j _
          have hg := hgeom_exact (2 * j + 1) (by omega)
          have h1 : 1 - Real.exp (-(((2 * j + 1 : ℕ) : ℝ) * (d : ℝ) * t)) ≤ 1 := by
            linarith [Real.exp_pos (-(((2 * j + 1 : ℕ) : ℝ) * (d : ℝ) * t))]
          have h2 : ∑ k ∈ Finset.Icc 1 d, (q ^ (2 * j + 1)) ^ k ≤ 1 / ((2 * (j : ℝ) + 1) * t) := by
            have hcast : ((2 * j + 1 : ℕ) : ℝ) = 2 * (j : ℝ) + 1 := by push_cast; ring
            rw [hcast] at hg h1
            exact le_trans hg (div_le_div_of_nonneg_right h1 (by positivity))
          have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 2 / (2 * (j : ℝ) + 1))
          have heq : 2 / (2 * (j : ℝ) + 1) * (1 / ((2 * (j : ℝ) + 1) * t)) =
              (2 / t) * (1 / (2 * (j : ℝ) + 1) ^ 2) := by field_simp
          linarith
      _ = (2 / t) * ∑ j ∈ Finset.Ico 3 N, (1 : ℝ) / (2 * (j : ℝ) + 1) ^ 2 := by rw [← Finset.mul_sum]
      _ ≤ (2 / t) * (826 / 10000) := mul_le_mul_of_nonneg_left (sum_odd_inv_sq_tail N) (by positivity)
      _ = (1652 / 10000) / t := by ring
  have hcomb : (2 * (1 - Real.exp (-((d : ℝ) * t))) +
        (2 / 9) * (1 - Real.exp (-(3 * (d : ℝ) * t))) +
        (2 / 25) * (1 - Real.exp (-(5 * (d : ℝ) * t))) + 1652 / 10000) / t =
      (2 * (1 - Real.exp (-((d : ℝ) * t))) +
        (2 / 9) * (1 - Real.exp (-(3 * (d : ℝ) * t))) +
        (2 / 25) * (1 - Real.exp (-(5 * (d : ℝ) * t)))) / t + (1652 / 10000) / t := by ring
  linarith

/-- Rational enclosure of `exp (-608 / 1000)`. -/
lemma exp_neg_608_bounds :
    (5444 / 10000 : ℝ) ≤ Real.exp (-(608 / 1000 : ℝ)) ∧
    Real.exp (-(608 / 1000 : ℝ)) ≤ 5445 / 10000 := by
  have h1 : Real.exp (608 / 1000 : ℝ) ≤ 10000 / 5444 := by
    have hb := Real.exp_bound (x := (608 / 1000 : ℝ)) (by norm_num) (n := 6) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, pow_zero, pow_one,
      Nat.cast_one, Nat.cast_mul, div_one, zero_add] at hb
    rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 608 / 1000)] at hb
    have hle := (abs_le.mp hb).2
    norm_num at hle ⊢
    linarith
  have h2 : (10000 / 5445 : ℝ) ≤ Real.exp (608 / 1000 : ℝ) := by
    have h := exp_taylor_lb6 (u := (608 / 1000 : ℝ)) (by norm_num)
    norm_num at h ⊢
    linarith
  have hpos : 0 < Real.exp (608 / 1000 : ℝ) := Real.exp_pos _
  constructor
  · rw [Real.exp_neg, show (5444 / 10000 : ℝ) = (10000 / 5444 : ℝ)⁻¹ by norm_num]
    exact inv_anti₀ hpos h1
  · rw [Real.exp_neg, show (5445 / 10000 : ℝ) = (10000 / 5445 : ℝ)⁻¹ by norm_num]
    exact inv_anti₀ (by norm_num) h2

/-- Tangent-line quadratic upper bound for `g3(x)` around `x0 = 608 / 1000`. -/
lemma g3_le_quad (x : ℝ) :
    -x ^ 2 + 2 * (1 - Real.exp (-x)) + (2 / 9) * (1 - Real.exp (-3 * x)) +
      (2 / 25) * (1 - Real.exp (-5 * x)) + 1652 / 10000 ≤
      9693 / 10000 - (99 / 100) * (x - 608 / 1000) ^ 2 := by
  set x0 : ℝ := 608 / 1000
  set a : ℝ := Real.exp (-x0)
  have ha := exp_neg_608_bounds
  have ha_lo : (5444 / 10000 : ℝ) ≤ a := ha.1
  have ha_hi : a ≤ 5445 / 10000 := ha.2
  have ha3_lo : (5444 / 10000 : ℝ) ^ 3 ≤ a ^ 3 := pow_le_pow_left₀ (by norm_num) ha_lo 3
  have ha3_hi : a ^ 3 ≤ (5445 / 10000 : ℝ) ^ 3 := pow_le_pow_left₀ (by linarith) ha_hi 3
  have ha5_lo : (5444 / 10000 : ℝ) ^ 5 ≤ a ^ 5 := pow_le_pow_left₀ (by norm_num) ha_lo 5
  have ha5_hi : a ^ 5 ≤ (5445 / 10000 : ℝ) ^ 5 := pow_le_pow_left₀ (by linarith) ha_hi 5
  have he1 : a * (1 - (x - x0)) ≤ Real.exp (-x) := by
    have h1 : Real.exp (-x) = a * Real.exp (-(x - x0)) := by
      dsimp only [a]; rw [← Real.exp_add]; congr 1; ring
    rw [h1]
    exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (-(x - x0))]) (by linarith)
  have he3 : a ^ 3 * (1 - 3 * (x - x0)) ≤ Real.exp (-3 * x) := by
    have h1 : Real.exp (-3 * x) = a ^ 3 * Real.exp (-3 * (x - x0)) := by
      dsimp only [a]; rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
    rw [h1]
    exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (-3 * (x - x0))]) (by positivity)
  have he5 : a ^ 5 * (1 - 5 * (x - x0)) ≤ Real.exp (-5 * x) := by
    have h1 : Real.exp (-5 * x) = a ^ 5 * Real.exp (-5 * (x - x0)) := by
      dsimp only [a]; rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
    rw [h1]
    exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (-5 * (x - x0))]) (by positivity)
  set L : ℝ := -2 * x0 + 2 * a + (2 / 3) * a ^ 3 + (2 / 5) * a ^ 5
  have hL_lo : -(55 / 100000 : ℝ) ≤ L := by dsimp only [L, x0]; norm_num at ha3_lo ha5_lo ⊢; linarith
  have hL_hi : L ≤ 0 := by dsimp only [L, x0]; norm_num at ha3_hi ha5_hi ⊢; linarith
  have hL_sq : L ^ 2 ≤ (55 / 100000 : ℝ) ^ 2 := by nlinarith
  have hC : -x0 ^ 2 + 2 * (1 - a) + (2 / 9) * (1 - a ^ 3) + (2 / 25) * (1 - a ^ 5) + 1652 / 10000 ≤
      96928 / 100000 := by
    dsimp only [x0]; norm_num at ha3_lo ha5_lo ⊢; linarith
  have hsq : L * (x - x0) - (1 / 100) * (x - x0) ^ 2 ≤ 25 * L ^ 2 := by
    nlinarith [sq_nonneg ((1 / 10 : ℝ) * (x - x0) - 5 * L)]
  have hexpand : -x ^ 2 + 2 * (1 - a * (1 - (x - x0))) + (2 / 9) * (1 - a ^ 3 * (1 - 3 * (x - x0))) +
      (2 / 25) * (1 - a ^ 5 * (1 - 5 * (x - x0))) + 1652 / 10000 =
      (-x0 ^ 2 + 2 * (1 - a) + (2 / 9) * (1 - a ^ 3) + (2 / 25) * (1 - a ^ 5) + 1652 / 10000) +
      L * (x - x0) - (x - x0) ^ 2 := by
    dsimp only [L]; ring
  have h1 : 1 - Real.exp (-x) ≤ 1 - a * (1 - (x - x0)) := by linarith
  have h3 : 1 - Real.exp (-3 * x) ≤ 1 - a ^ 3 * (1 - 3 * (x - x0)) := by linarith
  have h5 : 1 - Real.exp (-5 * x) ≤ 1 - a ^ 5 * (1 - 5 * (x - x0)) := by linarith
  have hle : -x ^ 2 + 2 * (1 - Real.exp (-x)) + (2 / 9) * (1 - Real.exp (-3 * x)) +
      (2 / 25) * (1 - Real.exp (-5 * x)) + 1652 / 10000 ≤
      -x ^ 2 + 2 * (1 - a * (1 - (x - x0))) + (2 / 9) * (1 - a ^ 3 * (1 - 3 * (x - x0))) +
      (2 / 25) * (1 - a ^ 5 * (1 - 5 * (x - x0))) + 1652 / 10000 := by
    have h1' := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 2)
    have h3' := mul_le_mul_of_nonneg_left h3 (by norm_num : (0 : ℝ) ≤ 2 / 9)
    have h5' := mul_le_mul_of_nonneg_left h5 (by norm_num : (0 : ℝ) ≤ 2 / 25)
    exact add_le_add (add_le_add (add_le_add (add_le_add (le_refl (-x ^ 2)) h1') h3') h5') (le_refl _)
  rw [hexpand] at hle
  norm_num at hL_sq
  linarith

/-- One-sided discrete Gaussian sum bound. -/
lemma gaussian_half_sum_le {a : ℝ} (ha : 0 < a) (K : ℕ) :
    ∑ m ∈ Finset.range K, Real.exp (-a * (m : ℝ) ^ 2) ≤
      1 + Real.exp (1 / 2) / Real.sqrt (2 * a) := by
  cases K with
  | zero => simp; positivity
  | succ k =>
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_pow (by norm_num : 2 ≠ 0), mul_zero, Real.exp_zero]
    have htail : ∑ m ∈ Finset.range k, Real.exp (-a * ((m + 1 : ℕ) : ℝ) ^ 2) ≤
        Real.exp (1 / 2) / Real.sqrt (2 * a) := by
      set s : ℝ := Real.sqrt (2 * a)
      have hs : 0 < s := Real.sqrt_pos.mpr (by positivity)
      have hs2 : s ^ 2 = 2 * a := Real.sq_sqrt (by positivity)
      have hterm : ∀ m : ℕ, Real.exp (-a * ((m + 1 : ℕ) : ℝ) ^ 2) ≤
          Real.exp (1 / 2) * (Real.exp (-s)) ^ (m + 1) := by
        intro m
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hsq : 0 ≤ (s * ((m + 1 : ℕ) : ℝ) - 1) ^ 2 := sq_nonneg _
        nlinarith
      calc ∑ m ∈ Finset.range k, Real.exp (-a * ((m + 1 : ℕ) : ℝ) ^ 2)
          ≤ ∑ m ∈ Finset.range k, Real.exp (1 / 2) * (Real.exp (-s)) ^ (m + 1) :=
            Finset.sum_le_sum (fun m _ => hterm m)
        _ = Real.exp (1 / 2) * ∑ j ∈ Finset.Icc 1 k, (Real.exp (-s)) ^ j := by
            rw [← Finset.mul_sum]; congr 1
            refine Finset.sum_nbij (· + 1) ?_ ?_ ?_ ?_
            · intro m hm; rw [Finset.mem_range] at hm; rw [Finset.mem_Icc]; omega
            · intro a _ b _ h; dsimp only at h; omega
            · intro j hj; rw [Finset.mem_coe, Finset.mem_Icc] at hj
              exact ⟨j - 1, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by dsimp only; omega⟩
            · intro _ _; rfl
        _ ≤ Real.exp (1 / 2) * (Real.exp (-s) / (1 - Real.exp (-s))) := by
            apply mul_le_mul_of_nonneg_left _ (le_of_lt (Real.exp_pos _))
            exact geom_Icc_le (le_of_lt (Real.exp_pos _)) (Real.exp_lt_one_iff.mpr (by linarith)) k
        _ ≤ Real.exp (1 / 2) * (1 / s) := by
            apply mul_le_mul_of_nonneg_left _ (le_of_lt (Real.exp_pos _))
            have heq : Real.exp (-s) / (1 - Real.exp (-s)) = 1 / (Real.exp s - 1) := by
              rw [Real.exp_neg]
              have hpos : 0 < Real.exp s := Real.exp_pos s
              have hne : Real.exp s - 1 ≠ 0 := by linarith [Real.add_one_le_exp s]
              field_simp
            rw [heq]
            exact one_div_le_one_div_of_le hs (by linarith [Real.add_one_le_exp s])
        _ = Real.exp (1 / 2) / s := by ring
    linarith

/-- Two-sided discrete Gaussian sum bound. -/
lemma gaussian_sum_le {t x0 : ℝ} (ht : 0 < t) (hx0 : 0 ≤ x0) (M : ℕ) :
    ∑ d ∈ Finset.range (M + 1), Real.exp (-(99 / 100) * ((d : ℝ) * t - x0) ^ 2 / t) ≤
      2 + 235 / (100 * Real.sqrt t) := by
  set d0 : ℕ := Nat.floor (x0 / t)
  have hd0_le : (d0 : ℝ) * t ≤ x0 := by
    have h1 : (d0 : ℝ) ≤ x0 / t := Nat.floor_le (by positivity)
    exact (le_div_iff₀ ht).mp h1
  have hd0_gt : x0 < ((d0 : ℝ) + 1) * t := by
    have h1 : x0 / t < (d0 : ℝ) + 1 := Nat.lt_floor_add_one (x0 / t)
    exact (div_lt_iff₀ ht).mp h1
  set a : ℝ := (99 / 100) * t
  have ha : 0 < a := by positivity
  have hsplit : ∑ d ∈ Finset.range (M + 1), Real.exp (-(99 / 100) * ((d : ℝ) * t - x0) ^ 2 / t) =
      (∑ d ∈ (Finset.range (M + 1)).filter (fun d => d ≤ d0),
        Real.exp (-(99 / 100) * ((d : ℝ) * t - x0) ^ 2 / t)) +
      (∑ d ∈ (Finset.range (M + 1)).filter (fun d => ¬ d ≤ d0),
        Real.exp (-(99 / 100) * ((d : ℝ) * t - x0) ^ 2 / t)) :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  rw [hsplit]
  have hleft : ∑ d ∈ (Finset.range (M + 1)).filter (fun d => d ≤ d0),
        Real.exp (-(99 / 100) * ((d : ℝ) * t - x0) ^ 2 / t) ≤
      1 + Real.exp (1 / 2) / Real.sqrt (2 * a) := by
    calc ∑ d ∈ (Finset.range (M + 1)).filter (fun d => d ≤ d0),
          Real.exp (-(99 / 100) * ((d : ℝ) * t - x0) ^ 2 / t)
        ≤ ∑ d ∈ (Finset.range (M + 1)).filter (fun d => d ≤ d0),
          Real.exp (-a * ((d0 - d : ℕ) : ℝ) ^ 2) := by
          apply Finset.sum_le_sum; intro d hd
          rw [Finset.mem_filter] at hd
          apply Real.exp_le_exp.mpr
          have hsub : ((d0 - d : ℕ) : ℝ) = (d0 : ℝ) - (d : ℝ) := Nat.cast_sub hd.2
          rw [hsub]
          have hdiff : ((d0 : ℝ) - (d : ℝ)) * t ≤ x0 - (d : ℝ) * t := by nlinarith
          have hnn : 0 ≤ ((d0 : ℝ) - (d : ℝ)) * t := by
            have : (d : ℝ) ≤ (d0 : ℝ) := Nat.cast_le.mpr hd.2
            nlinarith
          have hsq : (((d0 : ℝ) - (d : ℝ)) * t) ^ 2 ≤ ((d : ℝ) * t - x0) ^ 2 := by nlinarith
          have heq : -a * ((d0 : ℝ) - (d : ℝ)) ^ 2 = -(99 / 100) * (((d0 : ℝ) - (d : ℝ)) * t) ^ 2 / t := by
            dsimp only [a]; field_simp
          rw [heq]
          exact div_le_div_of_nonneg_right (by linarith) (le_of_lt ht)
      _ ≤ ∑ m ∈ Finset.range (d0 + 1), Real.exp (-a * (m : ℝ) ^ 2) := by
          have hinj : Set.InjOn (fun d => d0 - d) ↑((Finset.range (M + 1)).filter (fun d => d ≤ d0)) := by
            intro d1 h1 d2 h2 heq
            rw [Finset.mem_coe, Finset.mem_filter] at h1 h2
            dsimp only at heq; omega
          have himg : ∑ m ∈ ((Finset.range (M + 1)).filter (fun d => d ≤ d0)).image (fun d => d0 - d),
                Real.exp (-a * (m : ℝ) ^ 2) =
              ∑ d ∈ (Finset.range (M + 1)).filter (fun d => d ≤ d0), Real.exp (-a * ((d0 - d : ℕ) : ℝ) ^ 2) :=
            Finset.sum_image (fun d1 h1 d2 h2 heq => hinj h1 h2 heq)
          rw [← himg]
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro m hm; rcases Finset.mem_image.mp hm with ⟨d, hd, rfl⟩
            rw [Finset.mem_filter] at hd; exact Finset.mem_range.mpr (by omega)
          · intro _ _ _; positivity
      _ ≤ 1 + Real.exp (1 / 2) / Real.sqrt (2 * a) := gaussian_half_sum_le ha (d0 + 1)
  have hright : ∑ d ∈ (Finset.range (M + 1)).filter (fun d => ¬ d ≤ d0),
        Real.exp (-(99 / 100) * ((d : ℝ) * t - x0) ^ 2 / t) ≤
      1 + Real.exp (1 / 2) / Real.sqrt (2 * a) := by
    calc ∑ d ∈ (Finset.range (M + 1)).filter (fun d => ¬ d ≤ d0),
          Real.exp (-(99 / 100) * ((d : ℝ) * t - x0) ^ 2 / t)
        ≤ ∑ d ∈ (Finset.range (M + 1)).filter (fun d => ¬ d ≤ d0),
          Real.exp (-a * ((d - (d0 + 1) : ℕ) : ℝ) ^ 2) := by
          apply Finset.sum_le_sum; intro d hd
          rw [Finset.mem_filter] at hd
          apply Real.exp_le_exp.mpr
          have hge : d0 + 1 ≤ d := by omega
          have hsub : ((d - (d0 + 1) : ℕ) : ℝ) = (d : ℝ) - ((d0 : ℝ) + 1) := by
            rw [Nat.cast_sub hge]; push_cast; ring
          rw [hsub]
          have hdiff : ((d : ℝ) - ((d0 : ℝ) + 1)) * t ≤ (d : ℝ) * t - x0 := by nlinarith
          have hnn : 0 ≤ ((d : ℝ) - ((d0 : ℝ) + 1)) * t := by
            have : (d0 : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast hge
            nlinarith
          have hsq : (((d : ℝ) - ((d0 : ℝ) + 1)) * t) ^ 2 ≤ ((d : ℝ) * t - x0) ^ 2 := by nlinarith
          have heq : -a * ((d : ℝ) - ((d0 : ℝ) + 1)) ^ 2 =
              -(99 / 100) * (((d : ℝ) - ((d0 : ℝ) + 1)) * t) ^ 2 / t := by
            dsimp only [a]; field_simp
          rw [heq]
          exact div_le_div_of_nonneg_right (by linarith) (le_of_lt ht)
      _ ≤ ∑ m ∈ Finset.range (M + 1), Real.exp (-a * (m : ℝ) ^ 2) := by
          have hinj : Set.InjOn (fun d => d - (d0 + 1)) ↑((Finset.range (M + 1)).filter (fun d => ¬ d ≤ d0)) := by
            intro d1 h1 d2 h2 heq
            rw [Finset.mem_coe, Finset.mem_filter] at h1 h2
            dsimp only at heq; omega
          have himg : ∑ m ∈ ((Finset.range (M + 1)).filter (fun d => ¬ d ≤ d0)).image (fun d => d - (d0 + 1)),
                Real.exp (-a * (m : ℝ) ^ 2) =
              ∑ d ∈ (Finset.range (M + 1)).filter (fun d => ¬ d ≤ d0), Real.exp (-a * ((d - (d0 + 1) : ℕ) : ℝ) ^ 2) :=
            Finset.sum_image (fun d1 h1 d2 h2 heq => hinj h1 h2 heq)
          rw [← himg]
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro m hm; rcases Finset.mem_image.mp hm with ⟨d, hd, rfl⟩
            rw [Finset.mem_filter, Finset.mem_range] at hd
            exact Finset.mem_range.mpr (by omega)
          · intro _ _ _; positivity
      _ ≤ 1 + Real.exp (1 / 2) / Real.sqrt (2 * a) := gaussian_half_sum_le ha (M + 1)
  have hconst : 2 * Real.exp (1 / 2) / Real.sqrt (2 * a) ≤ 235 / (100 * Real.sqrt t) := by
    have hsq_t : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
    have hsq_a : Real.sqrt (2 * a) = Real.sqrt (198 / 100) * Real.sqrt t := by
      dsimp only [a]
      rw [show 2 * (99 / 100 * t) = (198 / 100) * t by ring, Real.sqrt_mul (by norm_num)]
    rw [hsq_a, div_le_div_iff₀ (by positivity) (by positivity)]
    have hnum : 2 * Real.exp (1 / 2) ≤ (235 / 100) * Real.sqrt (198 / 100) := by
      have hsq1 : (2 * Real.exp (1 / 2)) ^ 2 = 4 * Real.exp 1 := by
        rw [mul_pow, ← Real.exp_nat_mul]; norm_num
      have hsq2 : ((235 / 100 : ℝ) * Real.sqrt (198 / 100)) ^ 2 = (235 / 100) ^ 2 * (198 / 100) := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]
      have he1 : Real.exp 1 < 272 / 100 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      nlinarith [sq_nonneg (2 * Real.exp (1 / 2) - (235 / 100) * Real.sqrt (198 / 100)),
        Real.exp_pos (1 / 2 : ℝ), Real.sqrt_nonneg (198 / 100 : ℝ)]
    have := mul_le_mul_of_nonneg_right hnum (by positivity : (0 : ℝ) ≤ 100 * Real.sqrt t)
    linarith
  have h2e : Real.exp (1 / 2) / Real.sqrt (2 * a) + Real.exp (1 / 2) / Real.sqrt (2 * a) =
      2 * Real.exp (1 / 2) / Real.sqrt (2 * a) := by ring
  linarith

/-- Explicit exponential upper bound on `B n` for `n ≥ 16000`. -/
lemma B_le_exp_ub {n : ℕ} (hn : 16000 ≤ n) :
    (B n : ℝ) ≤ (23 / 100 : ℝ) * Real.exp ((19691 / 10000 : ℝ) * Real.sqrt n) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  set M3 : ℝ := 9693 / 10000
  set t : ℝ := Real.sqrt (M3 / (n : ℝ))
  have ht : 0 < t := Real.sqrt_pos.mpr (by positivity)
  have hU : ∀ M : ℕ, ∑ d ∈ Finset.range (M + 1),
      (Real.exp (-t)) ^ (d ^ 2) *
        ∏ k ∈ Finset.Icc 1 d, (1 + (Real.exp (-t)) ^ k) / (1 - (Real.exp (-t)) ^ k) ≤
      (2 + 235 / (100 * Real.sqrt t)) * Real.exp (M3 / t) := by
    intro M
    have hterm : ∀ d : ℕ,
        (Real.exp (-t)) ^ (d ^ 2) *
          ∏ k ∈ Finset.Icc 1 d, (1 + (Real.exp (-t)) ^ k) / (1 - (Real.exp (-t)) ^ k) ≤
        Real.exp (M3 / t) * Real.exp (-(99 / 100) * ((d : ℝ) * t - 608 / 1000) ^ 2 / t) := by
      intro d
      have hprod_pos : 0 < ∏ k ∈ Finset.Icc 1 d, (1 + (Real.exp (-t)) ^ k) / (1 - (Real.exp (-t)) ^ k) := by
        apply Finset.prod_pos; intro k hk; rw [Finset.mem_Icc] at hk
        have hlt : (Real.exp (-t)) ^ k < 1 :=
          pow_lt_one₀ (le_of_lt (Real.exp_pos _)) (Real.exp_lt_one_iff.mpr (by linarith)) (by omega)
        exact div_pos (by positivity) (by linarith)
      have hlog_eq : (Real.exp (-t)) ^ (d ^ 2) *
          ∏ k ∈ Finset.Icc 1 d, (1 + (Real.exp (-t)) ^ k) / (1 - (Real.exp (-t)) ^ k) =
          Real.exp (-((d : ℝ) * t) ^ 2 / t +
            ∑ k ∈ Finset.Icc 1 d, Real.log ((1 + (Real.exp (-t)) ^ k) / (1 - (Real.exp (-t)) ^ k))) := by
        rw [Real.exp_add, Real.exp_sum]
        congr 1
        · rw [← Real.exp_nat_mul]; congr 1; push_cast; field_simp
        · apply Finset.prod_congr rfl; intro k hk; rw [Finset.mem_Icc] at hk
          have hlt : (Real.exp (-t)) ^ k < 1 :=
            pow_lt_one₀ (le_of_lt (Real.exp_pos _)) (Real.exp_lt_one_iff.mpr (by linarith)) (by omega)
          exact (Real.exp_log (div_pos (by positivity) (by linarith))).symm
      rw [hlog_eq, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have h1 := log_prod_factor_le ht d
      have h2 := g3_le_quad ((d : ℝ) * t)
      have ha3 : -3 * ((d : ℝ) * t) = -(3 * (d : ℝ) * t) := by ring
      have ha5 : -5 * ((d : ℝ) * t) = -(5 * (d : ℝ) * t) := by ring
      rw [ha3, ha5] at h2
      have hdiv := div_le_div_of_nonneg_right h2 (le_of_lt ht)
      have heq1 : (-((d : ℝ) * t) ^ 2 +
            2 * (1 - Real.exp (-((d : ℝ) * t))) +
            (2 / 9) * (1 - Real.exp (-(3 * (d : ℝ) * t))) +
            (2 / 25) * (1 - Real.exp (-(5 * (d : ℝ) * t))) +
            1652 / 10000) / t =
          -((d : ℝ) * t) ^ 2 / t +
            (2 * (1 - Real.exp (-((d : ℝ) * t))) +
              (2 / 9) * (1 - Real.exp (-(3 * (d : ℝ) * t))) +
              (2 / 25) * (1 - Real.exp (-(5 * (d : ℝ) * t))) +
              1652 / 10000) / t := by ring
      have heq2 : (9693 / 10000 - (99 / 100) * ((d : ℝ) * t - 608 / 1000) ^ 2) / t =
          M3 / t + -(99 / 100) * ((d : ℝ) * t - 608 / 1000) ^ 2 / t := by dsimp only [M3]; ring
      linarith
    calc ∑ d ∈ Finset.range (M + 1),
          (Real.exp (-t)) ^ (d ^ 2) *
            ∏ k ∈ Finset.Icc 1 d, (1 + (Real.exp (-t)) ^ k) / (1 - (Real.exp (-t)) ^ k)
        ≤ ∑ d ∈ Finset.range (M + 1),
          Real.exp (M3 / t) * Real.exp (-(99 / 100) * ((d : ℝ) * t - 608 / 1000) ^ 2 / t) :=
            Finset.sum_le_sum (fun d _ => hterm d)
      _ = Real.exp (M3 / t) *
            ∑ d ∈ Finset.range (M + 1), Real.exp (-(99 / 100) * ((d : ℝ) * t - 608 / 1000) ^ 2 / t) := by
          rw [← Finset.mul_sum]
      _ ≤ Real.exp (M3 / t) * (2 + 235 / (100 * Real.sqrt t)) :=
          mul_le_mul_of_nonneg_left (gaussian_sum_le ht (by norm_num) M) (le_of_lt (Real.exp_pos _))
      _ = (2 + 235 / (100 * Real.sqrt t)) * Real.exp (M3 / t) := by ring
  have hB := B_le_of_gf_ub ht n hU
  have h1mt : 1 - Real.exp (-t) ≤ t := by
    have := Real.add_one_le_exp (-t)
    linarith
  have ht_le : t ≤ 1 / 126 := by
    have h1 : M3 / (n : ℝ) ≤ (1 / 126 : ℝ) ^ 2 := by
      rw [div_le_iff₀ hn_pos]
      have : (16000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      dsimp only [M3]; nlinarith
    calc t = Real.sqrt (M3 / (n : ℝ)) := rfl
      _ ≤ Real.sqrt ((1 / 126 : ℝ) ^ 2) := Real.sqrt_le_sqrt h1
      _ = 1 / 126 := Real.sqrt_sq (by norm_num)
  have hsqt_le : Real.sqrt t ≤ 1 / 11 := by
    calc Real.sqrt t ≤ Real.sqrt (1 / 126) := Real.sqrt_le_sqrt ht_le
      _ ≤ Real.sqrt ((1 / 11 : ℝ) ^ 2) := Real.sqrt_le_sqrt (by norm_num)
      _ = 1 / 11 := Real.sqrt_sq (by norm_num)
  have hpref : (1 - Real.exp (-t)) * (2 + 235 / (100 * Real.sqrt t)) ≤ 23 / 100 := by
    have h1 : (1 - Real.exp (-t)) * (2 + 235 / (100 * Real.sqrt t)) ≤
        t * (2 + 235 / (100 * Real.sqrt t)) :=
      mul_le_mul_of_nonneg_right h1mt (by positivity)
    have h2 : t * (2 + 235 / (100 * Real.sqrt t)) = 2 * t + (235 / 100) * Real.sqrt t := by
      have hne : Real.sqrt t ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr ht)
      have hdiv_sq : t / Real.sqrt t = Real.sqrt t := by
        rw [div_eq_iff hne, Real.mul_self_sqrt (le_of_lt ht)]
      have hrew : t * (2 + 235 / (100 * Real.sqrt t)) = 2 * t + (235 / 100) * (t / Real.sqrt t) := by ring
      rw [hrew, hdiv_sq]
    linarith
  have hexp_arg : t * (n : ℝ) + M3 / t ≤ (19691 / 10000 : ℝ) * Real.sqrt n := by
    have ht_eq : t = Real.sqrt M3 / Real.sqrt n := Real.sqrt_div (by dsimp only [M3]; norm_num) (n : ℝ)
    have hsum_eq : t * (n : ℝ) + M3 / t = 2 * Real.sqrt M3 * Real.sqrt n := by
      rw [ht_eq]
      have hsqn : Real.sqrt n ^ 2 = (n : ℝ) := Real.sq_sqrt (le_of_lt hn_pos)
      have hsqM : Real.sqrt M3 ^ 2 = M3 := Real.sq_sqrt (by dsimp only [M3]; norm_num)
      have hne1 : Real.sqrt n ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hn_pos)
      have hne2 : Real.sqrt M3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by dsimp only [M3]; norm_num))
      field_simp; rw [hsqn, hsqM]; ring
    rw [hsum_eq]
    have h2M : 2 * Real.sqrt M3 ≤ 19691 / 10000 := by
      have hsq1 : (2 * Real.sqrt M3) ^ 2 = 4 * M3 := by
        rw [mul_pow, Real.sq_sqrt (by dsimp only [M3]; norm_num)]; ring
      dsimp only [M3] at hsq1
      nlinarith [sq_nonneg (2 * Real.sqrt M3 - 19691 / 10000), Real.sqrt_nonneg M3]
    exact mul_le_mul_of_nonneg_right h2M (Real.sqrt_nonneg _)
  calc (B n : ℝ)
      ≤ (1 - Real.exp (-t)) * Real.exp (t * (n : ℝ)) *
          ((2 + 235 / (100 * Real.sqrt t)) * Real.exp (M3 / t)) := hB
    _ = ((1 - Real.exp (-t)) * (2 + 235 / (100 * Real.sqrt t))) *
          Real.exp (t * (n : ℝ) + M3 / t) := by rw [Real.exp_add]; ring
    _ ≤ (23 / 100) * Real.exp ((19691 / 10000 : ℝ) * Real.sqrt n) :=
        mul_le_mul hpref (Real.exp_le_exp.mpr hexp_arg) (le_of_lt (Real.exp_pos _)) (by norm_num)

/-- For all `n ≥ 16000`, `B n < lbR3 n`. -/
lemma B_lt_lbR3_of_ge {n : ℕ} (hn : 16000 ≤ n) : (B n : ℝ) < lbR3 n := by
  have hB := B_le_exp_ub hn
  refine lt_of_le_of_lt hB ?_
  unfold lbR3
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hsq_ge : (12649 / 100 : ℝ) ≤ Real.sqrt n := by
    rw [show (12649 / 100 : ℝ) = Real.sqrt ((12649 / 100 : ℝ) ^ 2) by
      rw [Real.sqrt_sq (by norm_num)]]
    apply Real.sqrt_le_sqrt
    have hnr : (16000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h1 : (12649 / 100 : ℝ) ^ 2 ≤ 16000 := by norm_num
    linarith
  set z : ℝ := (809 / 30000 : ℝ) * Real.sqrt n
  have hz_ge : (341 / 100 : ℝ) ≤ z := by dsimp only [z]; linarith
  have hexp_gap : (23 / 22 : ℝ) * ((n : ℝ) + 1) < Real.exp (3 * z) := by
    have hP : (767 / 100 : ℝ) * z ≤ Real.exp z := by
      have ht := exp_taylor_lb6 (u := z) (by linarith)
      have hpoly : (767 / 100 : ℝ) * z ≤ 1 + z + z ^ 2 / 2 + z ^ 3 / 6 + z ^ 4 / 24 + z ^ 5 / 120 := by
        have h1 : (341 / 100 : ℝ) ^ 2 ≤ z ^ 2 := by nlinarith
        have h2 : (341 / 100 : ℝ) ^ 3 ≤ z ^ 3 := by nlinarith
        have h3 : (341 / 100 : ℝ) ^ 4 ≤ z ^ 4 := by nlinarith
        have h4 : (341 / 100 : ℝ) ^ 4 * z ≤ z ^ 5 := by nlinarith
        have h5 : (341 / 100 : ℝ) ^ 3 * z ≤ z ^ 4 := by nlinarith
        have h6 : (341 / 100 : ℝ) ^ 2 * z ≤ z ^ 3 := by nlinarith
        have h7 : (341 / 100 : ℝ) * z ≤ z ^ 2 := by nlinarith
        nlinarith
      linarith
    have hcube : ((767 / 100 : ℝ) * z) ^ 3 ≤ Real.exp (3 * z) := by
      rw [show (3 : ℝ) * z = ((3 : ℕ) : ℝ) * z by norm_num, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by positivity) hP 3
    have hn_eq : (n : ℝ) = (30000 / 809 : ℝ) ^ 2 * z ^ 2 := by
      dsimp only [z]
      have hsq2 : Real.sqrt n ^ 2 = (n : ℝ) := Real.sq_sqrt (le_of_lt hn_pos)
      field_simp; rw [hsq2]
    rw [hn_eq]
    have hcube_gt : (23 / 22 : ℝ) * ((30000 / 809 : ℝ) ^ 2 * z ^ 2 + 1) < ((767 / 100 : ℝ) * z) ^ 3 := by
      have hz2 : (341 / 100 : ℝ) * z ^ 2 ≤ z ^ 3 := by nlinarith
      have hz1 : (341 / 100 : ℝ) ^ 2 ≤ z ^ 2 := by nlinarith
      nlinarith
    linarith
  have hmul := mul_lt_mul_of_pos_right hexp_gap (Real.exp_pos ((19691 / 10000 : ℝ) * Real.sqrt n))
  rw [← Real.exp_add] at hmul
  have hexp_eq : 3 * z + (19691 / 10000 : ℝ) * Real.sqrt n = (205 / 100 : ℝ) * Real.sqrt n := by
    dsimp only [z]; ring
  rw [hexp_eq] at hmul
  have hdiv := div_lt_div_of_pos_right hmul (by positivity : (0 : ℝ) < (n : ℝ) + 1)
  have hlhs_eq : (23 / 22 : ℝ) * ((n : ℝ) + 1) * Real.exp ((19691 / 10000 : ℝ) * Real.sqrt n) /
      ((n : ℝ) + 1) = (23 / 22 : ℝ) * Real.exp ((19691 / 10000 : ℝ) * Real.sqrt n) := by
    have hne : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp
  rw [hlhs_eq] at hdiv
  have hmul2 := mul_lt_mul_of_pos_left hdiv (by norm_num : (0 : ℝ) < 22 / 100)
  have h1 : (22 / 100 : ℝ) * ((23 / 22 : ℝ) * Real.exp ((19691 / 10000 : ℝ) * Real.sqrt n)) =
      (23 / 100 : ℝ) * Real.exp ((19691 / 10000 : ℝ) * Real.sqrt n) := by ring
  have h2 : (22 / 100 : ℝ) * (Real.exp ((205 / 100 : ℝ) * Real.sqrt n) / ((n : ℝ) + 1)) =
      (22 / 100 : ℝ) / ((n : ℝ) + 1) * Real.exp ((205 / 100 : ℝ) * Real.sqrt n) := by ring
  linarith

/-- For all `n ≤ 16000`, `B n < 2 ^ 370` (ensuring no Kronecker overflow at width `W = 370`). -/
lemma B_lt_two_pow_370 {n : ℕ} (hn : n ≤ 16000) : B n < 2 ^ 370 := by
  have h1 : B n ≤ B 16000 := B_monotone hn
  suffices h2 : (B 16000 : ℝ) < ((2 ^ 370 : ℕ) : ℝ) by
    have h2' : B 16000 < 2 ^ 370 := by exact_mod_cast h2
    omega
  have hB := B_le_exp_ub (le_refl 16000)
  have hsq : Real.sqrt 16000 ≤ 127 := by
    rw [show (127 : ℝ) = Real.sqrt (127 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  have harg : (19691 / 10000 : ℝ) * Real.sqrt 16000 ≤ 251 := by linarith
  have hexp : Real.exp 251 < (2 : ℝ) ^ 370 := by
    have he1 : Real.exp 1 < 272 / 100 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have h251 : Real.exp 251 = (Real.exp 1) ^ 251 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [h251]
    have hpow : (Real.exp 1) ^ 251 < (272 / 100 : ℝ) ^ 251 :=
      pow_lt_pow_left₀ he1 (le_of_lt (Real.exp_pos 1)) (by norm_num)
    have hnum : (272 / 100 : ℝ) ^ 251 ≤ (2 : ℝ) ^ 370 := by
      have h36 : (272 / 100 : ℝ) ^ 36 ≤ (2 : ℝ) ^ 52 := by norm_num
      have h252 : ((272 / 100 : ℝ) ^ 36) ^ 7 ≤ ((2 : ℝ) ^ 52) ^ 7 :=
        pow_le_pow_left₀ (by norm_num) h36 7
      have hle1 : (272 / 100 : ℝ) ^ 251 ≤ ((272 / 100 : ℝ) ^ 36) ^ 7 := by
        rw [← pow_mul]
        exact pow_le_pow_right₀ (by norm_num) (by norm_num)
      have hr2 : ((2 : ℝ) ^ 52) ^ 7 ≤ (2 : ℝ) ^ 370 := by
        rw [← pow_mul]
        exact pow_le_pow_right₀ (by norm_num) (by norm_num)
      exact le_trans hle1 (le_trans h252 hr2)
    exact lt_of_lt_of_le hpow hnum
  have hB' : (B 16000 : ℝ) ≤ (23 / 100 : ℝ) * Real.exp 251 :=
    le_trans hB (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg) (by norm_num))
  have h251_pos : 0 < Real.exp 251 := Real.exp_pos 251
  have hlt1 : (23 / 100 : ℝ) * Real.exp 251 < Real.exp 251 := by linarith
  push_cast
  exact lt_of_le_of_lt hB' (lt_trans hlt1 hexp)

end BasisUpperBound

section KroneckerPacking

def pack (W N : ℕ) (p : ℕ → ℕ) : ℕ :=
  ∑ i ∈ Finset.range (N + 1), p i * 2 ^ (W * i)

def getCoeffW (W x i : ℕ) : ℕ :=
  (x >>> (W * i)) &&& ((1 <<< W) - 1)

def maskW (W N : ℕ) : ℕ :=
  (1 <<< (W * (N + 1))) - 1

def mulTruncW (W N a b : ℕ) : ℕ :=
  (a * b) &&& maskW W N

def conv (p q : ℕ → ℕ) (k : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (k + 1), p i * q (k - i)

def shiftFn (s : ℕ) (p : ℕ → ℕ) (i : ℕ) : ℕ :=
  if s ≤ i then p (i - s) else 0

def delta0 (n : ℕ) : ℕ := if n = 0 then 1 else 0

lemma conv_comm (p q : ℕ → ℕ) (k : ℕ) : conv p q k = conv q p k := by
  unfold conv
  refine Finset.sum_nbij (fun i => k - i) ?_ ?_ ?_ ?_
  · intro i hi; rw [Finset.mem_range] at hi ⊢; omega
  · intro a ha b hb h; rw [Finset.mem_coe, Finset.mem_range] at ha hb; dsimp only at h; omega
  · intro j hj; rw [Finset.mem_coe, Finset.mem_range] at hj
    exact ⟨k - j, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by dsimp only; omega⟩
  · intro i hi; rw [Finset.mem_range] at hi; rw [Nat.sub_sub_self (by omega), mul_comm]

lemma conv_assoc (p q r : ℕ → ℕ) (k : ℕ) : conv (conv p q) r k = conv p (conv q r) k := by
  unfold conv
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij (fun x => ⟨x.2, x.1 - x.2⟩) ?_ ?_ ?_ ?_
  · intro x hx
    rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range] at hx ⊢
    dsimp only; omega
  · intro x hx y hy h
    rw [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range, Finset.mem_range] at hx hy
    have h1 : x.2 = y.2 := congrArg Sigma.fst h
    have h2 : x.1 - x.2 = y.1 - y.2 := congrArg Sigma.snd h
    exact Sigma.ext (by omega) (by rw [h1])
  · intro y hy
    rw [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range, Finset.mem_range] at hy
    refine ⟨⟨y.1 + y.2, y.1⟩, ?_, ?_⟩
    · rw [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range, Finset.mem_range]; dsimp only; omega
    · exact Sigma.ext rfl (heq_of_eq (by dsimp only; omega))
  · intro x hx
    rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range] at hx
    dsimp only
    rw [show k - x.2 - (x.1 - x.2) = k - x.1 by omega, mul_assoc]

lemma conv_delta0_left (p : ℕ → ℕ) (k : ℕ) : conv delta0 p k = p k := by
  unfold conv delta0
  rw [Finset.sum_eq_single 0]
  · simp
  · intro b _ hb; simp [hb]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos k)) h

lemma conv_delta0_right (p : ℕ → ℕ) (k : ℕ) : conv p delta0 k = p k := by
  rw [conv_comm, conv_delta0_left]

lemma conv_add_right (p q r : ℕ → ℕ) (k : ℕ) :
    conv p (fun i => q i + r i) k = conv p q k + conv p r k := by
  unfold conv
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro i _; ring

lemma conv_shift_right (s : ℕ) (p q : ℕ → ℕ) (k : ℕ) :
    conv p (shiftFn s q) k = shiftFn s (conv p q) k := by
  unfold conv shiftFn
  split_ifs with hsk
  · rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (k + 1)) (fun i => i ≤ k - s)]
    have hzero : ∑ i ∈ (Finset.range (k + 1)).filter (fun i => ¬ i ≤ k - s),
        p i * (if s ≤ k - i then q (k - i - s) else 0) = 0 := by
      apply Finset.sum_eq_zero; intro i hi
      rw [Finset.mem_filter, Finset.mem_range] at hi
      have hnot : ¬ s ≤ k - i := by omega
      simp [hnot]
    rw [hzero, add_zero]
    have hfilt : (Finset.range (k + 1)).filter (fun i => i ≤ k - s) = Finset.range (k - s + 1) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [hfilt]
    apply Finset.sum_congr rfl; intro i hi
    rw [Finset.mem_range] at hi
    have hle : s ≤ k - i := by omega
    simp only [hle, ↓reduceIte]
    rw [show k - i - s = k - s - i by omega]
  · apply Finset.sum_eq_zero; intro i hi
    rw [Finset.mem_range] at hi
    have hnot : ¬ s ≤ k - i := by omega
    simp [hnot]

lemma conv_le_of_le {p1 p2 q1 q2 : ℕ → ℕ} {N : ℕ}
    (hp : ∀ i ≤ N, p1 i ≤ p2 i) (hq : ∀ i ≤ N, q1 i ≤ q2 i) {k : ℕ} (hk : k ≤ N) :
    conv p1 q1 k ≤ conv p2 q2 k := by
  unfold conv
  apply Finset.sum_le_sum; intro i hi
  rw [Finset.mem_range] at hi
  exact Nat.mul_le_mul (hp i (by omega)) (hq (k - i) (by omega))

lemma le_conv_of_zero_pos {p q : ℕ → ℕ} (hq0 : 1 ≤ q 0) (k : ℕ) : p k ≤ conv p q k := by
  unfold conv
  calc p k ≤ p k * q (k - k) := by rw [Nat.sub_self]; exact Nat.le_mul_of_pos_right _ hq0
    _ ≤ ∑ i ∈ Finset.range (k + 1), p i * q (k - i) :=
        Finset.single_le_sum (f := fun i => p i * q (k - i))
          (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_self k))

lemma maskW_eq (W N : ℕ) : maskW W N = 2 ^ (W * (N + 1)) - 1 := by
  unfold maskW
  rw [Nat.shiftLeft_eq, one_mul]

lemma and_maskW_eq_mod (W N x : ℕ) : x &&& maskW W N = x % 2 ^ (W * (N + 1)) := by
  rw [maskW_eq, Nat.and_two_pow_sub_one_eq_mod]

lemma getCoeffW_eq (W x i : ℕ) : getCoeffW W x i = (x / 2 ^ (W * i)) % 2 ^ W := by
  unfold getCoeffW
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, one_mul, Nat.and_two_pow_sub_one_eq_mod]

lemma pack_lt {W N : ℕ} {p : ℕ → ℕ} (hp : ∀ i ≤ N, p i < 2 ^ W) :
    pack W N p < 2 ^ (W * (N + 1)) := by
  unfold pack
  induction N with
  | zero =>
    simp only [Finset.sum_range_one, mul_zero, pow_zero, mul_one, zero_add]
    exact hp 0 (le_refl 0)
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have h1 : ∑ i ∈ Finset.range (n + 1), p i * 2 ^ (W * i) < 2 ^ (W * (n + 1)) :=
      ih (fun i hi => hp i (by omega))
    have h2 : p (n + 1) + 1 ≤ 2 ^ W := hp (n + 1) (le_refl _)
    have h3 : (p (n + 1) + 1) * 2 ^ (W * (n + 1)) ≤ 2 ^ (W * (n + 2)) := by
      calc (p (n + 1) + 1) * 2 ^ (W * (n + 1))
          ≤ 2 ^ W * 2 ^ (W * (n + 1)) := Nat.mul_le_mul_right _ h2
        _ = 2 ^ (W + W * (n + 1)) := (pow_add 2 _ _).symm
        _ = 2 ^ (W * (n + 2)) := by ring_nf
    calc (∑ i ∈ Finset.range (n + 1), p i * 2 ^ (W * i)) + p (n + 1) * 2 ^ (W * (n + 1))
        < 2 ^ (W * (n + 1)) + p (n + 1) * 2 ^ (W * (n + 1)) := Nat.add_lt_add_right h1 _
      _ = (p (n + 1) + 1) * 2 ^ (W * (n + 1)) := by ring
      _ ≤ 2 ^ (W * (n + 2)) := h3

lemma getCoeffW_pack {W N : ℕ} {p : ℕ → ℕ} (hp : ∀ i ≤ N, p i < 2 ^ W) {i : ℕ} (hi : i ≤ N) :
    getCoeffW W (pack W N p) i = p i := by
  rw [getCoeffW_eq]
  unfold pack
  have hsplit : Finset.range (N + 1) = Finset.range i ∪ insert i (Finset.Ico (i + 1) (N + 1)) := by
    ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert, Finset.mem_Ico]; omega
  have hdisj1 : Disjoint (Finset.range i) (insert i (Finset.Ico (i + 1) (N + 1))) := by
    rw [Finset.disjoint_left]; intro j h1 h2
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico] at h1 h2; omega
  have hnot : i ∉ Finset.Ico (i + 1) (N + 1) := by simp [Finset.mem_Ico]
  rw [hsplit, Finset.sum_union hdisj1, Finset.sum_insert hnot]
  set lo := ∑ j ∈ Finset.range i, p j * 2 ^ (W * j)
  set hi_sum := ∑ j ∈ Finset.Ico (i + 1) (N + 1), p j * 2 ^ (W * j)
  have hlo_lt : lo < 2 ^ (W * i) := by
    cases i with
    | zero => simp [lo]
    | succ i' => exact pack_lt (W := W) (N := i') (p := p) (fun j hj => hp j (by omega))
  have hhi_dvd : ∃ q, hi_sum = q * 2 ^ (W * (i + 1)) := by
    refine ⟨∑ j ∈ Finset.Ico (i + 1) (N + 1), p j * 2 ^ (W * (j - (i + 1))), ?_⟩
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro j hj
    rw [Finset.mem_Ico] at hj
    rw [mul_assoc, ← pow_add, show W * (j - (i + 1)) + W * (i + 1) = W * j by
      rw [← mul_add, Nat.sub_add_cancel hj.1]]
  rcases hhi_dvd with ⟨q, hq⟩
  have hrew : lo + (p i * 2 ^ (W * i) + hi_sum) = lo + (p i + q * 2 ^ W) * 2 ^ (W * i) := by
    rw [hq, add_mul, mul_assoc, ← pow_add, show W + W * i = W * (i + 1) by ring]
  rw [hrew, Nat.add_mul_div_right _ _ (pow_pos (by norm_num : 0 < 2) _),
    Nat.div_eq_of_lt hlo_lt, zero_add, Nat.add_mul_mod_self_right,
    Nat.mod_eq_of_lt (hp i hi)]

lemma pack_add (W N : ℕ) (p q : ℕ → ℕ) :
    pack W N p + pack W N q = pack W N (fun i => p i + q i) := by
  unfold pack
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro i _; ring

lemma pack_add_mask (W N : ℕ) (p q : ℕ → ℕ) (hb : ∀ i ≤ N, p i + q i < 2 ^ W) :
    (pack W N p + pack W N q) &&& maskW W N = pack W N (fun i => p i + q i) := by
  rw [pack_add, and_maskW_eq_mod, Nat.mod_eq_of_lt (pack_lt hb)]

lemma pack_shift (W N s : ℕ) (p : ℕ → ℕ) (hp : ∀ i ≤ N, p i < 2 ^ W) :
    ((pack W N p) <<< (W * s)) &&& maskW W N = pack W N (shiftFn s p) := by
  rw [Nat.shiftLeft_eq, and_maskW_eq_mod]
  unfold pack
  rw [Finset.sum_mul]
  have h1 : ∀ i, p i * 2 ^ (W * i) * 2 ^ (W * s) = p i * 2 ^ (W * (i + s)) := by
    intro i; rw [mul_assoc, ← pow_add, ← mul_add]
  simp_rw [h1]
  have hsplit : ∑ i ∈ Finset.range (N + 1), p i * 2 ^ (W * (i + s)) =
      (∑ i ∈ (Finset.range (N + 1)).filter (fun i => i + s ≤ N), p i * 2 ^ (W * (i + s))) +
      (∑ i ∈ (Finset.range (N + 1)).filter (fun i => ¬ i + s ≤ N), p i * 2 ^ (W * (i + s))) :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  rw [hsplit]
  have hdvd : 2 ^ (W * (N + 1)) ∣
      ∑ i ∈ (Finset.range (N + 1)).filter (fun i => ¬ i + s ≤ N), p i * 2 ^ (W * (i + s)) := by
    apply Finset.dvd_sum; intro i hi
    rw [Finset.mem_filter] at hi
    exact dvd_mul_of_dvd_right (pow_dvd_pow 2 (Nat.mul_le_mul_left W (by omega))) _
  rcases hdvd with ⟨q, hq⟩
  rw [hq, Nat.add_mul_mod_self_left]
  have heq_lo : ∑ i ∈ (Finset.range (N + 1)).filter (fun i => i + s ≤ N), p i * 2 ^ (W * (i + s)) =
      ∑ j ∈ Finset.range (N + 1), shiftFn s p j * 2 ^ (W * j) := by
    unfold shiftFn
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (N + 1)) (fun j => s ≤ j)]
    have hz : ∑ j ∈ (Finset.range (N + 1)).filter (fun j => ¬ s ≤ j),
        (if s ≤ j then p (j - s) else 0) * 2 ^ (W * j) = 0 := by
      apply Finset.sum_eq_zero; intro j hj; rw [Finset.mem_filter] at hj; simp [hj.2]
    rw [hz, add_zero]
    refine Finset.sum_nbij (fun i => i + s) ?_ ?_ ?_ ?_
    · intro i hi; rw [Finset.mem_filter, Finset.mem_range] at hi ⊢; omega
    · intro a _ b _ h; dsimp only at h; omega
    · intro j hj; rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hj
      refine ⟨j - s, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩), ?_⟩
      dsimp only; omega
    · intro i hi; rw [Finset.mem_filter] at hi
      have hle : s ≤ i + s := by omega
      simp [hle]
  rw [heq_lo]
  have hsh_lt : ∀ j ≤ N, shiftFn s p j < 2 ^ W := by
    intro j hj; unfold shiftFn; split_ifs with h
    · exact hp (j - s) (by omega)
    · exact pow_pos (by norm_num) W
  exact Nat.mod_eq_of_lt (pack_lt hsh_lt)

lemma pack_mul (W N : ℕ) (p q : ℕ → ℕ) (hb : ∀ k ≤ N, conv p q k < 2 ^ W) :
    mulTruncW W N (pack W N p) (pack W N q) = pack W N (conv p q) := by
  unfold mulTruncW
  rw [and_maskW_eq_mod]
  unfold pack
  rw [Finset.sum_mul_sum]
  have hterm : ∀ x : ℕ × ℕ, p x.1 * 2 ^ (W * x.1) * (q x.2 * 2 ^ (W * x.2)) =
      (p x.1 * q x.2) * 2 ^ (W * (x.1 + x.2)) := by
    intro x
    calc p x.1 * 2 ^ (W * x.1) * (q x.2 * 2 ^ (W * x.2))
        = (p x.1 * q x.2) * (2 ^ (W * x.1) * 2 ^ (W * x.2)) := by ring
      _ = (p x.1 * q x.2) * 2 ^ (W * x.1 + W * x.2) := by rw [pow_add]
      _ = (p x.1 * q x.2) * 2 ^ (W * (x.1 + x.2)) := by rw [← mul_add]
  rw [← Finset.sum_product']
  simp_rw [hterm]
  set P := Finset.range (N + 1) ×ˢ Finset.range (N + 1)
  rw [← Finset.sum_filter_add_sum_filter_not P (fun x => x.1 + x.2 ≤ N)]
  have hdvd : 2 ^ (W * (N + 1)) ∣
      ∑ x ∈ P.filter (fun x => ¬ x.1 + x.2 ≤ N), p x.1 * q x.2 * 2 ^ (W * (x.1 + x.2)) := by
    apply Finset.dvd_sum; intro x hx
    rw [Finset.mem_filter] at hx
    exact dvd_mul_of_dvd_right (pow_dvd_pow 2 (Nat.mul_le_mul_left W (by omega))) _
  rcases hdvd with ⟨r, hr⟩
  rw [hr, Nat.add_mul_mod_self_left]
  have hgroup : ∑ x ∈ P.filter (fun x => x.1 + x.2 ≤ N), p x.1 * q x.2 * 2 ^ (W * (x.1 + x.2)) =
      ∑ k ∈ Finset.range (N + 1), conv p q k * 2 ^ (W * k) := by
    unfold conv
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_sigma']
    symm
    refine Finset.sum_nbij (fun s => (s.2, s.1 - s.2)) ?_ ?_ ?_ ?_
    · intro s hs
      rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range] at hs
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
      omega
    · intro a ha b hb h
      rw [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range, Finset.mem_range] at ha hb
      have h1 : a.2 = b.2 := congrArg Prod.fst h
      have h2 : a.1 - a.2 = b.1 - b.2 := congrArg Prod.snd h
      exact Sigma.ext (by omega) (by rw [h1])
    · intro x hx
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hx
      refine ⟨⟨x.1 + x.2, x.1⟩, ?_, ?_⟩
      · rw [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range, Finset.mem_range]; dsimp only; omega
      · ext <;> dsimp only <;> omega
    · intro s hs
      rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range] at hs
      dsimp only
      rw [show s.2 + (s.1 - s.2) = s.1 by omega]
  rw [hgroup]
  exact Nat.mod_eq_of_lt (pack_lt hb)

/-- Packed division by `(1 - q^k)` via binary doubling of `1 + q^(k * 2^s)`. -/
def divOneMinusW (W N k : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | s + 1, acc =>
    let shift := k <<< s
    let acc' := if shift > N then acc else (acc + (acc <<< (W * shift))) &&& maskW W N
    divOneMinusW W N k s acc'

def geomCoeff (k L n : ℕ) : ℕ :=
  if k ∣ n ∧ n / k < L then 1 else 0

lemma add_and_mask_eq (W N a b : ℕ) :
    (a + b) &&& maskW W N = (a + (b &&& maskW W N)) &&& maskW W N := by
  rw [and_maskW_eq_mod, and_maskW_eq_mod, and_maskW_eq_mod, Nat.add_mod_mod]

lemma conv_geom_double (k L : ℕ) (hk : 0 < k) (p : ℕ → ℕ) (m : ℕ) :
    conv p (geomCoeff k (2 * L)) m =
      conv p (geomCoeff k L) m + shiftFn (k * L) (conv p (geomCoeff k L)) m := by
  rw [← conv_shift_right, ← conv_add_right]
  unfold conv
  apply Finset.sum_congr rfl; intro i _
  congr 1
  unfold geomCoeff shiftFn
  by_cases hkl : k * L ≤ m - i
  · simp only [hkl, ↓reduceIte]
    by_cases hd : k ∣ m - i
    · rcases hd with ⟨q, hq⟩
      have hd' : k ∣ m - i := ⟨q, hq⟩
      have hq_ge : L ≤ q := by nlinarith
      have hdiv1 : (m - i) / k = q := by rw [hq, Nat.mul_div_cancel_left q hk]
      have hd2 : k ∣ m - i - k * L := ⟨q - L, by rw [Nat.mul_sub_left_distrib, ← hq]⟩
      have hdiv2 : (m - i - k * L) / k = q - L := by
        rw [show m - i - k * L = k * (q - L) by rw [Nat.mul_sub_left_distrib, ← hq],
          Nat.mul_div_cancel_left _ hk]
      have hnot1 : ¬ q < L := by omega
      simp only [hd', hdiv1, hnot1, and_false, ↓reduceIte, zero_add, hd2, hdiv2, true_and]
      by_cases hlt : q < 2 * L
      · have hlt2 : q - L < L := by omega
        simp [hlt, hlt2]
      · have hnot2 : ¬ q - L < L := by omega
        simp [hlt, hnot2]
    · have hnd2 : ¬ k ∣ m - i - k * L := by
        intro ⟨q, hq⟩
        apply hd; refine ⟨q + L, ?_⟩
        rw [Nat.mul_add, ← hq, Nat.sub_add_cancel hkl]
      simp [hd, hnd2]
  · simp only [hkl, ↓reduceIte, add_zero]
    by_cases hd : k ∣ m - i
    · rcases hd with ⟨q, hq⟩
      have hd' : k ∣ m - i := ⟨q, hq⟩
      have hq_lt : q < L := by nlinarith
      have hdiv : (m - i) / k = q := by rw [hq, Nat.mul_div_cancel_left q hk]
      have hq_lt2 : q < 2 * L := by omega
      simp [hd', hdiv, hq_lt, hq_lt2]
    · simp [hd]

lemma divOneMinusW_step_spec (W N k s : ℕ) (hk : 0 < k) (p : ℕ → ℕ)
    (hb : ∀ m ≤ N, conv p (geomCoeff k (2 ^ s)) m < 2 ^ W) :
    divOneMinusW W N k s (pack W N p) = pack W N (conv p (geomCoeff k (2 ^ s))) := by
  induction s generalizing p with
  | zero =>
    simp only [divOneMinusW, pow_zero]
    have h1 : ∀ m, geomCoeff k 1 m = delta0 m := by
      intro m; unfold geomCoeff delta0
      by_cases hm : m = 0
      · subst hm; simp
      · have hnot : ¬ (k ∣ m ∧ m / k < 1) := by
          intro ⟨⟨q, hq⟩, hlt⟩
          have hdiv : m / k = q := by rw [hq, Nat.mul_div_cancel_left q hk]
          rw [hdiv] at hlt
          have hq0 : q = 0 := by omega
          rw [hq0, mul_zero] at hq; exact hm hq
        rw [if_neg hnot, if_neg hm]
    have hconv : conv p (geomCoeff k 1) = p := by
      funext m; rw [show geomCoeff k 1 = delta0 from funext h1, conv_delta0_right]
    rw [hconv]
  | succ s ih =>
    unfold divOneMinusW
    dsimp only
    have hshift_eq : k <<< s = k * 2 ^ s := Nat.shiftLeft_eq k s
    have hconv_double : ∀ m, conv p (geomCoeff k (2 ^ (s + 1))) m =
        conv (fun i => p i + shiftFn (k * 2 ^ s) p i) (geomCoeff k (2 ^ s)) m := by
      intro m
      rw [show 2 ^ (s + 1) = 2 * 2 ^ s by ring, conv_geom_double k (2 ^ s) hk p m,
        conv_comm (fun i => p i + shiftFn (k * 2 ^ s) p i), conv_add_right,
        conv_comm (geomCoeff k (2 ^ s)) p, conv_shift_right]
      congr 1
      unfold shiftFn
      split_ifs
      · exact conv_comm p (geomCoeff k (2 ^ s)) _
      · rfl
    have hle_half : ∀ m ≤ N, p m + shiftFn (k * 2 ^ s) p m < 2 ^ W := by
      intro m hm
      have hpos : 1 ≤ geomCoeff k (2 ^ s) 0 := by
        unfold geomCoeff; simp [Nat.pos_of_ne_zero (pow_ne_zero s (by norm_num : 2 ≠ 0))]
      have hge := le_conv_of_zero_pos hpos m (p := fun i => p i + shiftFn (k * 2 ^ s) p i)
      rw [← hconv_double m] at hge
      exact lt_of_le_of_lt hge (hb m hm)
    have hp_lt : ∀ m ≤ N, p m < 2 ^ W := fun m hm => lt_of_le_of_lt (Nat.le_add_right _ _) (hle_half m hm)
    have hstep_eq : pack W N (fun i => p i + shiftFn (k * 2 ^ s) p i) =
        if k <<< s > N then pack W N p
        else (pack W N p + (pack W N p <<< (W * (k <<< s)))) &&& maskW W N := by
      rw [hshift_eq]
      split_ifs with hgt
      · unfold pack; apply Finset.sum_congr rfl; intro i hi
        rw [Finset.mem_range] at hi
        unfold shiftFn
        have hnot : ¬ k * 2 ^ s ≤ i := by omega
        simp [hnot]
      · rw [add_and_mask_eq, pack_shift W N (k * 2 ^ s) p hp_lt,
          pack_add_mask W N p (shiftFn (k * 2 ^ s) p) hle_half]
    rw [← hstep_eq]
    have hb' : ∀ m ≤ N, conv (fun i => p i + shiftFn (k * 2 ^ s) p i) (geomCoeff k (2 ^ s)) m < 2 ^ W := by
      intro m hm; rw [← hconv_double m]; exact hb m hm
    rw [ih (fun i => p i + shiftFn (k * 2 ^ s) p i) hb']
    unfold pack
    apply Finset.sum_congr rfl; intro m hm
    rw [hconv_double m]

def dvdCoeff (k n : ℕ) : ℕ := if k ∣ n then 1 else 0

lemma divOneMinusW_spec (W N k s : ℕ) (hk : 0 < k) (hs : N < 2 ^ s) (p : ℕ → ℕ)
    (hb : ∀ m ≤ N, conv p (dvdCoeff k) m < 2 ^ W) :
    divOneMinusW W N k s (pack W N p) = pack W N (conv p (dvdCoeff k)) := by
  have heq : ∀ m ≤ N, conv p (geomCoeff k (2 ^ s)) m = conv p (dvdCoeff k) m := by
    intro m hm
    unfold conv
    apply Finset.sum_congr rfl; intro i hi
    rw [Finset.mem_range] at hi
    congr 1
    unfold geomCoeff dvdCoeff
    have hlt : (m - i) / k < 2 ^ s := lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
    simp [hlt]
  rw [divOneMinusW_step_spec W N k s hk p (fun m hm => by rw [heq m hm]; exact hb m hm)]
  unfold pack
  apply Finset.sum_congr rfl; intro m hm
  rw [Finset.mem_range] at hm
  rw [heq m (by omega)]

end KroneckerPacking

section FiniteVerification

/-- Factor coefficients for `(1 + q^k) / (1 - q^k) = 1 + 2 q^k + 2 q^{2k} + ...`. -/
def facB (k n : ℕ) : ℕ := if n = 0 then 1 else if k ∣ n then 2 else 0

lemma facB_zero (k : ℕ) : facB k 0 = 1 := by simp [facB]

lemma facB_eq_conv (k : ℕ) (hk : 0 < k) (n : ℕ) :
    facB k n = conv (fun m => if m = 0 then 1 else if m = k then 1 else 0) (dvdCoeff k) n := by
  unfold conv dvdCoeff facB
  by_cases hn0 : n = 0
  · subst hn0; simp
  · simp only [hn0, ↓reduceIte]
    by_cases hkn : k ≤ n
    · rw [Finset.sum_eq_add 0 k]
      · simp only [↓reduceIte, one_mul, Nat.sub_zero, ne_of_gt hk]
        by_cases hd : k ∣ n
        · have hd2 : k ∣ n - k := by
            rcases hd with ⟨q, hq⟩
            refine ⟨q - 1, ?_⟩
            rw [Nat.mul_sub_left_distrib, mul_one, ← hq]
          simp [hd, hd2]
        · have hnd2 : ¬ k ∣ n - k := by
            intro ⟨q, hq⟩; apply hd; refine ⟨q + 1, ?_⟩
            rw [Nat.mul_add, mul_one, ← hq, Nat.sub_add_cancel hkn]
          simp [hd, hnd2]
      · exact ne_of_lt hk
      · intro i _ ⟨h0, hk'⟩; simp [h0, hk']
      · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos n)) h
      · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
    · rw [Finset.sum_eq_single 0]
      · have hnd : ¬ k ∣ n := by
          intro ⟨q, hq⟩
          cases q with
          | zero => simp at hq; exact hn0 hq
          | succ q' => nlinarith
        simp [hnd]
      · intro i hi h0
        rw [Finset.mem_range] at hi
        have hne : i ≠ k := by omega
        simp [h0, hne]
      · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos n)) h

/-- Convolution product of `facB k` over `k ∈ [lo, hi]`. -/
def prodB (lo : ℕ) : ℕ → ℕ → ℕ
  | 0 => delta0
  | hi + 1 =>
    if lo > hi + 1 then delta0
    else if lo = hi + 1 then facB lo
    else conv (prodB lo hi) (facB (hi + 1))

lemma prodB_gt {lo hi : ℕ} (h : lo > hi) : prodB lo hi = delta0 := by
  cases hi with
  | zero => rfl
  | succ hi' => unfold prodB; simp [h]

lemma prodB_eq {lo : ℕ} (h : 0 < lo) : prodB lo lo = facB lo := by
  cases lo with
  | zero => omega
  | succ lo' => unfold prodB; simp

lemma prodB_succ {lo hi : ℕ} (h1 : 0 < lo) (h2 : lo ≤ hi) :
    prodB lo (hi + 1) = conv (prodB lo hi) (facB (hi + 1)) := by
  conv_lhs => unfold prodB
  have hnot1 : ¬ lo > hi + 1 := by omega
  have hnot2 : ¬ lo = hi + 1 := by omega
  simp [hnot1, hnot2]

lemma prodB_zero_eq_one (lo hi : ℕ) : prodB lo hi 0 = 1 := by
  induction hi with
  | zero => simp [prodB, delta0]
  | succ hi ih =>
    unfold prodB
    split_ifs
    · simp [delta0]
    · exact facB_zero lo
    · unfold conv; simp [ih, facB_zero]

lemma prodB_split {lo mid hi : ℕ} (h0 : 0 < lo) (h1 : lo ≤ mid) (h2 : mid < hi) :
    prodB lo hi = conv (prodB lo mid) (prodB (mid + 1) hi) := by
  induction hi with
  | zero => omega
  | succ k ih =>
    by_cases hmk : mid = k
    · subst hmk
      rw [prodB_succ h0 h1, prodB_eq (by omega)]
    · have hlt : mid < k := by omega
      rw [prodB_succ h0 (by omega), prodB_succ (by omega) (by omega), ih hlt]
      funext n; exact conv_assoc _ _ _ n

lemma prodB_le_prodB_one {lo hi : ℕ} (h0 : 0 < lo) (h1 : lo ≤ hi) (m : ℕ) :
    prodB lo hi m ≤ prodB 1 hi m := by
  by_cases hlo1 : lo = 1
  · subst hlo1; exact le_refl _
  · rw [prodB_split (by omega : 0 < 1) (by omega : 1 ≤ lo - 1) (by omega : lo - 1 < hi),
      show lo - 1 + 1 = lo by omega, conv_comm]
    exact le_conv_of_zero_pos (by rw [prodB_zero_eq_one]) m

/-- Combinatorial interpretation of `prodB 1 d m`: number of `g : Fin d → ℤ` with
    `∑ (i + 1) * |g i| = m`. -/
lemma prodB_one_eq_card (d m : ℕ) :
    prodB 1 d m =
      ((Fintype.piFinset (fun _ : Fin d => Finset.Icc (-(m : ℤ)) (m : ℤ))).filter
        (fun g => ∑ i : Fin d, (i.val + 1) * Int.natAbs (g i) = m)).card := by
  induction d generalizing m with
  | zero =>
    unfold prodB delta0
    by_cases hm : m = 0
    · subst hm
      have hcard : ((Fintype.piFinset (fun _ : Fin 0 => Finset.Icc (0 : ℤ) 0)).filter
          (fun _ => 0 = 0)).card = 1 := by
        simp [Fintype.piFinset_of_isEmpty]
      simp [hcard]
    · simp only [hm, ↓reduceIte]
      symm
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro _ _; simp; omega
  | succ d ih =>
    have hstep : prodB 1 (d + 1) m = conv (prodB 1 d) (facB (d + 1)) m := by
      cases d with
      | zero => rw [prodB_eq (by omega)]; unfold prodB; exact (conv_delta0_left (facB 1) m).symm
      | succ d' => exact congrFun (prodB_succ (by omega) (by omega)) m
    rw [hstep]
    unfold conv
    have hfac_card : ∀ r : ℕ, r ≤ m → facB (d + 1) r =
        ((Finset.Icc (-(m : ℤ)) (m : ℤ)).filter (fun z => (d + 1) * Int.natAbs z = r)).card := by
      intro r hr
      unfold facB
      by_cases hr0 : r = 0
      · subst hr0
        have heq : (Finset.Icc (-(m : ℤ)) (m : ℤ)).filter (fun z => (d + 1) * Int.natAbs z = 0) = {0} := by
          ext z; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
          constructor
          · intro ⟨_, hz⟩
            have : Int.natAbs z = 0 := by nlinarith
            exact Int.natAbs_eq_zero.mp this
          · intro hz; subst hz; simp
        rw [heq]; simp
      · simp only [hr0, ↓reduceIte]
        by_cases hd : d + 1 ∣ r
        · rcases hd with ⟨q, hq⟩
          have hq_pos : 0 < q := by
            cases q with
            | zero => simp at hq; exact absurd hq hr0
            | succ _ => exact Nat.succ_pos _
          have hq_le : q ≤ m := by nlinarith
          have heq : (Finset.Icc (-(m : ℤ)) (m : ℤ)).filter (fun z => (d + 1) * Int.natAbs z = r) =
              {(q : ℤ), -(q : ℤ)} := by
            ext z; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · intro ⟨_, hz⟩
              have habs : Int.natAbs z = q := by nlinarith
              rcases Int.natAbs_eq z with h | h
              · left; omega
              · right; omega
            · intro hz
              rcases hz with rfl | rfl
              · refine ⟨by omega, ?_⟩; rw [Int.natAbs_natCast]; exact hq.symm
              · refine ⟨by omega, ?_⟩; rw [Int.natAbs_neg, Int.natAbs_natCast]; exact hq.symm
          rw [if_pos ⟨q, hq⟩, heq, Finset.card_pair (by omega : (q : ℤ) ≠ -(q : ℤ))]
        · rw [if_neg hd]
          symm
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro z _ hz; exact hd ⟨Int.natAbs z, hz.symm⟩
    have hprod_card : ∀ i : ℕ, i ≤ m → prodB 1 d i =
        ((Fintype.piFinset (fun _ : Fin d => Finset.Icc (-(m : ℤ)) (m : ℤ))).filter
          (fun g => ∑ j : Fin d, (j.val + 1) * Int.natAbs (g j) = i)).card := by
      intro i hi
      rw [ih i]
      congr 1
      ext g
      simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
      constructor
      · intro ⟨hg, hsum⟩
        refine ⟨fun j => by have := hg j; omega, hsum⟩
      · intro ⟨hg, hsum⟩
        refine ⟨fun j => ?_, hsum⟩
        have hle : (j.val + 1) * Int.natAbs (g j) ≤ i := by
          rw [← hsum]
          exact Finset.single_le_sum (f := fun j : Fin d => (j.val + 1) * Int.natAbs (g j))
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
        have habs : Int.natAbs (g j) ≤ i := le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) hle
        omega
    calc ∑ i ∈ Finset.range (m + 1), prodB 1 d i * facB (d + 1) (m - i)
        = ∑ i ∈ Finset.range (m + 1),
            ((Fintype.piFinset (fun _ : Fin d => Finset.Icc (-(m : ℤ)) (m : ℤ))).filter
              (fun g => ∑ j : Fin d, (j.val + 1) * Int.natAbs (g j) = i) ×ˢ
             (Finset.Icc (-(m : ℤ)) (m : ℤ)).filter
              (fun z => (d + 1) * Int.natAbs z = m - i)).card := by
          apply Finset.sum_congr rfl; intro i hi
          rw [Finset.mem_range] at hi
          rw [Finset.card_product, hprod_card i (by omega), hfac_card (m - i) (by omega)]
      _ = ((Finset.range (m + 1)).biUnion (fun i =>
            ((Fintype.piFinset (fun _ : Fin d => Finset.Icc (-(m : ℤ)) (m : ℤ))).filter
              (fun g => ∑ j : Fin d, (j.val + 1) * Int.natAbs (g j) = i) ×ˢ
             (Finset.Icc (-(m : ℤ)) (m : ℤ)).filter
              (fun z => (d + 1) * Int.natAbs z = m - i)))).card := by
          symm
          apply Finset.card_biUnion
          intro i1 _ i2 _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]; intro ⟨g, z⟩ h1 h2
          simp only [Finset.mem_product, Finset.mem_filter] at h1 h2
          exact hne (h1.1.2.symm.trans h2.1.2)
      _ = ((Fintype.piFinset (fun _ : Fin (d + 1) => Finset.Icc (-(m : ℤ)) (m : ℤ))).filter
            (fun g => ∑ i : Fin (d + 1), (i.val + 1) * Int.natAbs (g i) = m)).card := by
          refine Finset.card_bij (fun p _ => Fin.snoc p.1 p.2) ?_ ?_ ?_
          · intro ⟨g, z⟩ hp
            simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_product, Finset.mem_filter,
              Fintype.mem_piFinset] at hp ⊢
            rcases hp with ⟨i, hi, ⟨hg, hsum⟩, ⟨hz, hzr⟩⟩
            refine ⟨fun j => ?_, ?_⟩
            · refine Fin.lastCases ?_ ?_ j
              · simpa using hz
              · intro j'; simpa using hg j'
            · rw [Fin.sum_univ_castSucc]
              simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last]
              omega
          · intro ⟨g1, z1⟩ _ ⟨g2, z2⟩ _ heq
            have h1 : g1 = g2 := by
              funext j
              have := congrFun heq j.castSucc
              simpa using this
            have h2 : z1 = z2 := by
              have := congrFun heq (Fin.last d)
              simpa using this
            exact Prod.ext h1 h2
          · intro g hg
            simp only [Finset.mem_filter, Fintype.mem_piFinset] at hg
            set i := ∑ j : Fin d, (j.val + 1) * Int.natAbs (g j.castSucc)
            have hsum_split : i + (d + 1) * Int.natAbs (g (Fin.last d)) = m := by
              have h := hg.2
              rw [Fin.sum_univ_castSucc] at h
              simpa [i] using h
            refine ⟨(fun j : Fin d => g j.castSucc, g (Fin.last d)), ?_, ?_⟩
            · simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_product, Finset.mem_filter,
                Fintype.mem_piFinset]
              refine ⟨i, by omega, ⟨fun j => hg.1 j.castSucc, rfl⟩, ⟨hg.1 (Fin.last d), by omega⟩⟩
            · funext j
              refine Fin.lastCases ?_ ?_ j
              · simp
              · intro j'; simp

/-- Generating function upper bound on `prodB 1 d m` for any `t > 0`. -/
lemma prodB_gf_bound (d m : ℕ) {t : ℝ} (ht : 0 < t) :
    (prodB 1 d m : ℝ) * (Real.exp (-t)) ^ m ≤
      ∏ k ∈ Finset.Icc 1 d, (1 + (Real.exp (-t)) ^ k) / (1 - (Real.exp (-t)) ^ k) := by
  set q : ℝ := Real.exp (-t)
  have hq0 : 0 < q := Real.exp_pos (-t)
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  rw [prodB_one_eq_card d m]
  have hsum_card : (((Fintype.piFinset (fun _ : Fin d => Finset.Icc (-(m : ℤ)) (m : ℤ))).filter
        (fun g => ∑ i : Fin d, (i.val + 1) * Int.natAbs (g i) = m)).card : ℝ) * q ^ m =
      ∑ g ∈ (Fintype.piFinset (fun _ : Fin d => Finset.Icc (-(m : ℤ)) (m : ℤ))).filter
        (fun g => ∑ i : Fin d, (i.val + 1) * Int.natAbs (g i) = m),
        ∏ i : Fin d, (q ^ (i.val + 1)) ^ Int.natAbs (g i) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_congr rfl; intro g hg
    rw [Finset.mem_filter] at hg
    rw [← hg.2, ← Finset.prod_pow_eq_pow_sum]
    apply Finset.prod_congr rfl; intro i _; rw [pow_mul]
  rw [hsum_card]
  calc ∑ g ∈ (Fintype.piFinset (fun _ : Fin d => Finset.Icc (-(m : ℤ)) (m : ℤ))).filter
          (fun g => ∑ i : Fin d, (i.val + 1) * Int.natAbs (g i) = m),
          ∏ i : Fin d, (q ^ (i.val + 1)) ^ Int.natAbs (g i)
      ≤ ∑ g ∈ Fintype.piFinset (fun _ : Fin d => Finset.Icc (-(m : ℤ)) (m : ℤ)),
          ∏ i : Fin d, (q ^ (i.val + 1)) ^ Int.natAbs (g i) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        intro _ _ _; positivity
    _ = ∏ i : Fin d, ∑ z ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), (q ^ (i.val + 1)) ^ Int.natAbs z := by
        have hprod_pi : ∀ (k : ℕ) (F : Fin k → ℤ → ℝ),
            ∑ g ∈ Fintype.piFinset (fun _ : Fin k => Finset.Icc (-(m : ℤ)) (m : ℤ)), ∏ i : Fin k, F i (g i) =
              ∏ i : Fin k, ∑ z ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), F i z := by
          intro k
          induction k with
          | zero => intro F; simp [Fintype.piFinset_of_isEmpty]
          | succ k ih =>
            intro F
            rw [Fin.prod_univ_succ]
            have hbij : ∑ g ∈ Fintype.piFinset (fun _ : Fin (k + 1) => Finset.Icc (-(m : ℤ)) (m : ℤ)),
                  ∏ i : Fin (k + 1), F i (g i) =
                ∑ p ∈ (Finset.Icc (-(m : ℤ)) (m : ℤ)) ×ˢ
                  Fintype.piFinset (fun _ : Fin k => Finset.Icc (-(m : ℤ)) (m : ℤ)),
                  F 0 p.1 * ∏ i : Fin k, F i.succ (p.2 i) := by
              refine Finset.sum_nbij (fun g => (g 0, fun i : Fin k => g i.succ)) ?_ ?_ ?_ ?_
              · intro g hg; rw [Fintype.mem_piFinset] at hg
                rw [Finset.mem_product, Fintype.mem_piFinset]; exact ⟨hg 0, fun i => hg i.succ⟩
              · intro g1 _ g2 _ h
                funext i; exact Fin.cases (congrArg Prod.fst h) (fun j => congrFun (congrArg Prod.snd h) j) i
              · intro ⟨z0, g'⟩ hp
                rw [Finset.mem_coe, Finset.mem_product, Fintype.mem_piFinset] at hp
                refine ⟨Fin.cons z0 g', ?_, ?_⟩
                · rw [Finset.mem_coe, Fintype.mem_piFinset]; intro i; exact Fin.cases hp.1 (fun j => hp.2 j) i
                · ext <;> simp
              · intro g _; rw [Fin.prod_univ_succ]
            rw [hbij, Finset.sum_product, ← ih (fun i z => F i.succ z), Finset.sum_mul]
            apply Finset.sum_congr rfl; intro z _; simp only; rw [← Finset.mul_sum]
        exact hprod_pi d (fun i z => (q ^ (i.val + 1)) ^ Int.natAbs z)
    _ ≤ ∏ i : Fin d, (1 + q ^ (i.val + 1)) / (1 - q ^ (i.val + 1)) := by
        apply Finset.prod_le_prod
        · intro i _; apply Finset.sum_nonneg; intro z _; positivity
        · intro i _
          exact sum_Icc_int_pow_le (pow_nonneg (le_of_lt hq0) _)
            (pow_lt_one₀ (le_of_lt hq0) hq1 (Nat.succ_ne_zero _)) m
    _ = ∏ k ∈ Finset.Icc 1 d, (1 + q ^ k) / (1 - q ^ k) := by
        rw [Fin.prod_univ_eq_prod_range (fun k => (1 + q ^ (k + 1)) / (1 - q ^ (k + 1))) d]
        refine Finset.prod_nbij (· + 1) ?_ ?_ ?_ ?_
        · intro k hk; rw [Finset.mem_range] at hk; rw [Finset.mem_Icc]; omega
        · intro a _ b _ h; dsimp only at h; omega
        · intro k hk; rw [Finset.mem_coe, Finset.mem_Icc] at hk
          exact ⟨k - 1, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by dsimp only; omega⟩
        · intro _ _; rfl

/-- Upper bound `prodB 1 d m < 2 ^ 600` for all `d` and `m ≤ 16000`. -/
lemma prodB_one_lt_two_pow_600 {d m : ℕ} (hm : m ≤ 16000) :
    prodB 1 d m < 2 ^ 600 := by
  suffices h : (prodB 1 d m : ℝ) < (2 : ℝ) ^ 600 by exact_mod_cast h
  set t : ℝ := 1 / 80
  set q : ℝ := Real.exp (-t)
  have ht : 0 < t := by positivity
  have hq0 : 0 < q := Real.exp_pos (-t)
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hgf := prodB_gf_bound d m ht
  have hlog := log_prod_factor_le ht d
  have hlog_ub : ∑ k ∈ Finset.Icc 1 d, Real.log ((1 + q ^ k) / (1 - q ^ k)) ≤ 198 := by
    have h1 : 1 - Real.exp (-((d : ℝ) * t)) ≤ 1 := by linarith [Real.exp_pos (-((d : ℝ) * t))]
    have h3 : 1 - Real.exp (-(3 * (d : ℝ) * t)) ≤ 1 := by linarith [Real.exp_pos (-(3 * (d : ℝ) * t))]
    have h5 : 1 - Real.exp (-(5 * (d : ℝ) * t)) ≤ 1 := by linarith [Real.exp_pos (-(5 * (d : ℝ) * t))]
    have hnum : (2 * (1 - Real.exp (-((d : ℝ) * t))) +
        (2 / 9) * (1 - Real.exp (-(3 * (d : ℝ) * t))) +
        (2 / 25) * (1 - Real.exp (-(5 * (d : ℝ) * t))) + 1652 / 10000) / t ≤ 198 := by
      dsimp only [t] at h1 h3 h5 ⊢; linarith
    exact le_trans hlog hnum
  have hprod_le : ∏ k ∈ Finset.Icc 1 d, (1 + q ^ k) / (1 - q ^ k) ≤ Real.exp 198 := by
    have heq : ∏ k ∈ Finset.Icc 1 d, (1 + q ^ k) / (1 - q ^ k) =
        Real.exp (∑ k ∈ Finset.Icc 1 d, Real.log ((1 + q ^ k) / (1 - q ^ k))) := by
      rw [Real.exp_sum]
      apply Finset.prod_congr rfl; intro k hk; rw [Finset.mem_Icc] at hk
      have hlt : q ^ k < 1 := pow_lt_one₀ (le_of_lt hq0) hq1 (by omega)
      exact (Real.exp_log (div_pos (by positivity) (by linarith))).symm
    rw [heq]; exact Real.exp_le_exp.mpr hlog_ub
  have hB_le : (prodB 1 d m : ℝ) ≤ Real.exp 398 := by
    have hqm : q ^ m = Real.exp (-(t * (m : ℝ))) := by
      dsimp only [q]; rw [← Real.exp_nat_mul]; congr 1; ring
    have hmul := mul_le_mul_of_nonneg_right (le_trans hgf hprod_le) (le_of_lt (Real.exp_pos (t * (m : ℝ))))
    rw [hqm, Real.exp_neg, mul_assoc, inv_mul_cancel₀ (ne_of_gt (Real.exp_pos _)), mul_one,
      ← Real.exp_add] at hmul
    have harg : 198 + t * (m : ℝ) ≤ 398 := by
      have hm' : (m : ℝ) ≤ 16000 := by exact_mod_cast hm
      dsimp only [t]; linarith
    exact le_trans hmul (Real.exp_le_exp.mpr harg)
  have hexp398 : Real.exp 398 < (2 : ℝ) ^ 600 := by
    have he1 : Real.exp 1 < 272 / 100 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have h398 : Real.exp 398 = (Real.exp 1) ^ 398 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h398]
    have hpow : (Real.exp 1) ^ 398 < (272 / 100 : ℝ) ^ 398 :=
      pow_lt_pow_left₀ he1 (le_of_lt (Real.exp_pos 1)) (by norm_num)
    have h40 : (272 / 100 : ℝ) ^ 40 ≤ (2 : ℝ) ^ 60 := by norm_num
    have h400 : ((272 / 100 : ℝ) ^ 40) ^ 10 ≤ ((2 : ℝ) ^ 60) ^ 10 :=
      pow_le_pow_left₀ (by norm_num) h40 10
    have hle1 : (272 / 100 : ℝ) ^ 398 ≤ ((272 / 100 : ℝ) ^ 40) ^ 10 := by
      rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) (by norm_num)
    have h600 : ((2 : ℝ) ^ 60) ^ 10 = (2 : ℝ) ^ 600 := by rw [← pow_mul]
    exact lt_of_lt_of_le hpow (le_trans hle1 (h600 ▸ h400))
  exact lt_of_le_of_lt hB_le hexp398

/-- Sum of shifted Durfee-square products `∑_{d=lo}^{hi} q^{d^2} * prodB lo d`. -/
def sumB (lo hi n : ℕ) : ℕ :=
  ∑ d ∈ Finset.Icc lo hi, shiftFn (d * d) (prodB lo d) n

lemma sumB_split {lo mid hi : ℕ} (h0 : 0 < lo) (h1 : lo ≤ mid) (h2 : mid < hi) (n : ℕ) :
    sumB lo hi n = sumB lo mid n + conv (prodB lo mid) (sumB (mid + 1) hi) n := by
  unfold sumB
  have hU : Finset.Icc lo hi = Finset.Icc lo mid ∪ Finset.Icc (mid + 1) hi := by
    ext d; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hD : Disjoint (Finset.Icc lo mid) (Finset.Icc (mid + 1) hi) := by
    rw [Finset.disjoint_left]; intro d a b; rw [Finset.mem_Icc] at a b; omega
  rw [hU, Finset.sum_union hD]
  congr 1
  have hconv_sum : ∀ (S : Finset ℕ) (f : ℕ → ℕ → ℕ),
      conv (prodB lo mid) (fun m => ∑ d ∈ S, f d m) n =
        ∑ d ∈ S, conv (prodB lo mid) (f d) n := by
    intro S f
    unfold conv
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [hconv_sum]
  apply Finset.sum_congr rfl; intro d hd
  rw [Finset.mem_Icc] at hd
  rw [conv_shift_right, ← prodB_split h0 h1 (by omega)]

lemma B_eq_delta0_add_sumB {n : ℕ} (hn : n ≤ 16000) : B n = delta0 n + sumB 1 126 n := by
  unfold B basisEnc
  have hsplit_d : ∀ d : Fin (n + 1),
      ((Finset.univ : Finset (Fin d.val → Fin (2 * n + 1))).filter
        (fun f => hookWeight d.val (fun i => (f i : ℤ) - (n : ℤ)) = n)).card =
      if d.val = 0 then delta0 n else shiftFn (d.val * d.val) (prodB 1 d.val) n := by
    intro ⟨d, hdlt⟩
    by_cases hd0 : d = 0
    · subst hd0; simp only [↓reduceIte]; unfold delta0 hookWeight
      by_cases hn0 : n = 0
      · subst hn0; simp
      · simp [hn0, Ne.symm hn0]
    · simp only [hd0, ↓reduceIte]; unfold shiftFn
      by_cases hsq : d * d ≤ n
      · simp only [hsq, ↓reduceIte]
        rw [prodB_one_eq_card d (n - d * d)]
        refine Finset.card_bij (fun f _ => fun i : Fin d => (f i : ℤ) - (n : ℤ)) ?_ ?_ ?_
        · intro f hf
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset,
            Finset.mem_Icc] at hf ⊢
          unfold hookWeight at hf
          simp only at hf
          have hsum : ∑ i : Fin d, (i.val + 1) * Int.natAbs ((f i : ℤ) - (n : ℤ)) = n - d * d := by omega
          refine ⟨fun i => ?_, hsum⟩
          have hle : (i.val + 1) * Int.natAbs ((f i : ℤ) - (n : ℤ)) ≤ n - d * d := by
            rw [← hsum]
            exact Finset.single_le_sum (f := fun j : Fin d => (j.val + 1) * Int.natAbs ((f j : ℤ) - (n : ℤ)))
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
          have habs : Int.natAbs ((f i : ℤ) - (n : ℤ)) ≤ n - d * d :=
            le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) hle
          omega
        · intro f1 _ f2 _ heq; funext i; have hi := congrFun heq i; ext; omega
        · intro g hg
          simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc] at hg
          refine ⟨fun i => ⟨Int.toNat (g i + (n : ℤ)), by have := hg.1 i; omega⟩, ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; unfold hookWeight
            have hcast : ∀ i : Fin d, ((Int.toNat (g i + (n : ℤ)) : ℕ) : ℤ) - (n : ℤ) = g i := by
              intro i; have := hg.1 i; omega
            simp_rw [hcast, hg.2]; omega
          · funext i; have := hg.1 i; dsimp only; omega
      · simp only [hsq, ↓reduceIte]
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro f _ hf; unfold hookWeight at hf; omega
  have hcard_sig : ((Finset.univ : Finset (Σ d : Fin (n + 1), Fin d.val → Fin (2 * n + 1))).filter
        (fun p => hookWeight p.1.val (fun i => (p.2 i : ℤ) - (n : ℤ)) = n)).card =
      ∑ d : Fin (n + 1),
        ((Finset.univ : Finset (Fin d.val → Fin (2 * n + 1))).filter
          (fun f => hookWeight d.val (fun i => (f i : ℤ) - (n : ℤ)) = n)).card := by
    have huniv : (Finset.univ : Finset (Σ d : Fin (n + 1), Fin d.val → Fin (2 * n + 1))) =
        (Finset.univ : Finset (Fin (n + 1))).sigma (fun _ => Finset.univ) := by
      ext x; simp
    rw [huniv, Finset.filter_sigma, Finset.card_sigma]
  rw [hcard_sig]
  simp_rw [hsplit_d]
  rw [Fin.sum_univ_eq_sum_range (fun d => if d = 0 then delta0 n else shiftFn (d * d) (prodB 1 d) n) (n + 1),
    Finset.sum_range_succ']
  simp only [↓reduceIte, Nat.succ_ne_zero]
  rw [add_comm]
  unfold sumB
  refine congrArg (delta0 n + ·) ?_
  have hrange : ∑ k ∈ Finset.range n, shiftFn ((k + 1) * (k + 1)) (prodB 1 (k + 1)) n =
      ∑ d ∈ Finset.Icc 1 n, shiftFn (d * d) (prodB 1 d) n := by
    refine Finset.sum_nbij (· + 1) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_range] at hk; rw [Finset.mem_Icc]; omega
    · intro a _ b _ h; dsimp only at h; omega
    · intro d hd; rw [Finset.mem_coe, Finset.mem_Icc] at hd
      exact ⟨d - 1, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by dsimp only; omega⟩
    · intro _ _; rfl
  rw [hrange]
  by_cases hn126 : n ≤ 126
  · apply Finset.sum_subset_zero_on_sdiff
    · intro d hd; rw [Finset.mem_Icc] at hd ⊢; omega
    · intro d hd
      rw [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Icc] at hd
      unfold shiftFn
      have hgt : n < d := by omega
      have hsq_gt : n < d * d := lt_of_lt_of_le hgt (Nat.le_mul_self d)
      have hnot : ¬ d * d ≤ n := Nat.not_le.mpr hsq_gt
      simp [hnot]
    · intro _ _; rfl
  · symm
    apply Finset.sum_subset_zero_on_sdiff
    · intro d hd; rw [Finset.mem_Icc] at hd ⊢; omega
    · intro d hd
      rw [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Icc] at hd
      unfold shiftFn
      have hge127 : 127 ≤ d := by omega
      have hsq_ge : 16129 ≤ d * d := by
        have := Nat.mul_le_mul hge127 hge127
        exact le_trans (by norm_num : 16129 ≤ 127 * 127) this
      have hnot : ¬ d * d ≤ n := Nat.not_le.mpr (by omega)
      simp [hnot]
    · intro _ _; rfl

lemma sumB_le_B {lo hi n : ℕ} (h0 : 0 < lo) (hhi : hi ≤ 126) (hn : n ≤ 16000) :
    sumB lo hi n ≤ B n := by
  have h1 : sumB lo hi n ≤ sumB 1 126 n := by
    unfold sumB
    calc ∑ d ∈ Finset.Icc lo hi, shiftFn (d * d) (prodB lo d) n
        ≤ ∑ d ∈ Finset.Icc lo hi, shiftFn (d * d) (prodB 1 d) n := by
          apply Finset.sum_le_sum; intro d hd
          rw [Finset.mem_Icc] at hd
          unfold shiftFn; split_ifs
          · exact prodB_le_prodB_one h0 hd.1 _
          · exact le_refl 0
      _ ≤ ∑ d ∈ Finset.Icc 1 126, shiftFn (d * d) (prodB 1 d) n := by
          apply Finset.sum_le_sum_of_subset
          intro d hd; rw [Finset.mem_Icc] at hd ⊢; omega
  rw [B_eq_delta0_add_sumB hn]
  omega

/-- Packed computation of `B n` for `n ≤ 16000` with width `W = 600`. -/
def WB : ℕ := 600

def factorB (N k : ℕ) : ℕ :=
  let p := 1 + (1 <<< (WB * k))
  divOneMinusW WB N k 15 p

def buildTreeB (N : ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, _, _ => (1, 0)
  | fuel + 1, lo, hi =>
    if lo > hi then (1, 0)
    else if lo == hi then
      let f := factorB N lo
      let sq := lo * lo
      let s := if sq ≤ N then (f <<< (WB * sq)) &&& maskW WB N else 0
      (f, s)
    else
      let mid := (lo + hi) / 2
      let (pL, sL) := buildTreeB N fuel lo mid
      let (pR, sR) := buildTreeB N fuel (mid + 1) hi
      (mulTruncW WB N pL pR, (sL + mulTruncW WB N pL sR) &&& maskW WB N)

def computeB : ℕ :=
  (buildTreeB 16000 8 1 126).2

lemma factorB_spec {k : ℕ} (hk : 0 < k) (hk_le : k ≤ 126) :
    factorB 16000 k = pack WB 16000 (facB k) := by
  unfold factorB
  have hp_eq : 1 + (1 <<< (WB * k)) = pack WB 16000 (fun m => if m = 0 then 1 else if m = k then 1 else 0) := by
    unfold pack
    rw [Nat.shiftLeft_eq, one_mul, Finset.sum_eq_add 0 k]
    · simp [ne_of_gt hk]
    · exact ne_of_lt hk
    · intro i _ ⟨h0, hk'⟩; simp [h0, hk']
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  rw [hp_eq]
  have hconv : conv (fun m => if m = 0 then 1 else if m = k then 1 else 0) (dvdCoeff k) = facB k := by
    funext n; exact (facB_eq_conv k hk n).symm
  rw [divOneMinusW_spec WB 16000 k 15 hk (by norm_num) _ (fun m hm => by
    rw [hconv]
    have h1 : facB k m ≤ 2 := by unfold facB; split_ifs <;> omega
    exact lt_of_le_of_lt h1 (by unfold WB; exact lt_of_lt_of_le (by norm_num : 2 < 2 ^ 2) (pow_le_pow_right₀ (by norm_num) (by norm_num))))]
  rw [hconv]

lemma buildTreeB_spec (fuel lo hi : ℕ) (h0 : 0 < lo) (h1 : lo ≤ hi) (hhi : hi ≤ 126)
    (hfuel_pos : 1 ≤ fuel) (hfuel : hi - lo < 2 ^ (fuel - 1)) :
    buildTreeB 16000 fuel lo hi = (pack WB 16000 (prodB lo hi), pack WB 16000 (sumB lo hi)) := by
  induction fuel generalizing lo hi with
  | zero => omega
  | succ f ih =>
    unfold buildTreeB
    have hnot : ¬ lo > hi := by omega
    simp only [hnot, ↓reduceIte]
    by_cases heq : lo = hi
    · subst heq
      simp only [beq_self_eq_true, ↓reduceIte]
      have hf := factorB_spec h0 hhi
      have hsq : lo * lo ≤ 16000 := by
        have : lo * lo ≤ 126 * 126 := Nat.mul_le_mul hhi hhi
        omega
      simp only [hsq, ↓reduceIte, hf]
      have hprod : prodB lo lo = facB lo := prodB_eq h0
      have hsum : sumB lo lo = shiftFn (lo * lo) (facB lo) := by
        funext n; unfold sumB; rw [Finset.Icc_self, Finset.sum_singleton, hprod]
      have hlt : ∀ m ≤ 16000, facB lo m < 2 ^ WB := fun m _ => by
        have : facB lo m ≤ 2 := by unfold facB; split_ifs <;> omega
        exact lt_of_le_of_lt this (by unfold WB; exact lt_of_lt_of_le (by norm_num : 2 < 2 ^ 2) (pow_le_pow_right₀ (by norm_num) (by norm_num)))
      rw [hprod, hsum, pack_shift WB 16000 (lo * lo) (facB lo) hlt]
    · have hbeq : (lo == hi) = false := beq_false_of_ne heq
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      have hf_pos : 1 ≤ f := by
        cases f with
        | zero => simp at hfuel; omega
        | succ _ => exact Nat.succ_pos _
      have hpow_f : 2 ^ f = 2 * 2 ^ (f - 1) := by
        have : f = (f - 1) + 1 := by omega
        conv_lhs => rw [this, pow_succ]
        ring
      set mid := (lo + hi) / 2
      have hlo_mid : lo ≤ mid := by omega
      have hmid_hi : mid < hi := by omega
      have hL : buildTreeB 16000 f lo mid = (pack WB 16000 (prodB lo mid), pack WB 16000 (sumB lo mid)) :=
        ih lo mid h0 hlo_mid (by omega) hf_pos (by simp only [Nat.add_sub_cancel] at hfuel; omega)
      have hR : buildTreeB 16000 f (mid + 1) hi =
          (pack WB 16000 (prodB (mid + 1) hi), pack WB 16000 (sumB (mid + 1) hi)) :=
        ih (mid + 1) hi (by omega) (by omega) hhi hf_pos (by simp only [Nat.add_sub_cancel] at hfuel; omega)
      rw [hL, hR]
      dsimp only
      have hps : prodB lo hi = conv (prodB lo mid) (prodB (mid + 1) hi) :=
        prodB_split h0 hlo_mid hmid_hi
      have hss : ∀ m, sumB lo hi m = sumB lo mid m + conv (prodB lo mid) (sumB (mid + 1) hi) m :=
        sumB_split h0 hlo_mid hmid_hi
      have hprod_lt : ∀ m ≤ 16000, conv (prodB lo mid) (prodB (mid + 1) hi) m < 2 ^ WB := by
        intro m hm
        rw [← hps]
        exact lt_of_le_of_lt (prodB_le_prodB_one h0 h1 m) (prodB_one_lt_two_pow_600 hm)
      have hsum_conv_lt : ∀ m ≤ 16000, conv (prodB lo mid) (sumB (mid + 1) hi) m < 2 ^ WB := by
        intro m hm
        have hle : conv (prodB lo mid) (sumB (mid + 1) hi) m ≤ sumB lo hi m := by
          rw [hss m]; exact Nat.le_add_left _ _
        have hB_lt : B m < 2 ^ WB := lt_trans (B_lt_two_pow_370 hm) (pow_lt_pow_right₀ (by norm_num) (by unfold WB; norm_num))
        exact lt_of_le_of_lt (le_trans hle (sumB_le_B h0 hhi hm)) hB_lt
      have hsum_add_lt : ∀ m ≤ 16000, sumB lo mid m + conv (prodB lo mid) (sumB (mid + 1) hi) m < 2 ^ WB := by
        intro m hm
        rw [← hss m]
        have hB_lt : B m < 2 ^ WB := lt_trans (B_lt_two_pow_370 hm) (pow_lt_pow_right₀ (by norm_num) (by unfold WB; norm_num))
        exact lt_of_le_of_lt (sumB_le_B h0 hhi hm) hB_lt
      rw [pack_mul WB 16000 _ _ hprod_lt, pack_mul WB 16000 _ _ hsum_conv_lt,
        pack_add_mask WB 16000 _ _ hsum_add_lt]
      refine Prod.ext ?_ ?_
      · rw [hps]
      · rw [show (fun i => sumB lo mid i + conv (prodB lo mid) (sumB (mid + 1) hi) i) = sumB lo hi from
          funext fun n => (hss n).symm]

lemma computeB_eq_pack : computeB = pack WB 16000 (sumB 1 126) := by
  unfold computeB
  rw [buildTreeB_spec 8 1 126 (by norm_num) (by norm_num) (le_refl 126) (by norm_num) (by norm_num)]

lemma computeB_spec {n : ℕ} (hn1 : 1 ≤ n) (hn : n ≤ 16000) : getCoeffW WB computeB n = B n := by
  rw [computeB_eq_pack]
  have hlt : ∀ m ≤ 16000, sumB 1 126 m < 2 ^ WB := by
    intro m hm
    exact lt_of_le_of_lt (sumB_le_B (by norm_num) (le_refl 126) hm)
      (lt_trans (B_lt_two_pow_370 hm) (pow_lt_pow_right₀ (by norm_num) (by unfold WB; norm_num)))
  rw [getCoeffW_pack (W := WB) (N := 16000) (p := sumB 1 126) hlt hn, B_eq_delta0_add_sumB hn]
  unfold delta0
  have hne : n ≠ 0 := by omega
  simp [hne]

/-- Packed computation of `threeRegularCount n` for `n ≤ 1024` with width `W3 = 160`. -/
def W3 : ℕ := 160

def facR3 (k n : ℕ) : ℕ :=
  if k % 3 = 0 then delta0 n else dvdCoeff k n

lemma facR3_zero (k : ℕ) : facR3 k 0 = 1 := by
  unfold facR3 delta0 dvdCoeff; simp

def prodR3 (lo : ℕ) : ℕ → ℕ → ℕ
  | 0 => delta0
  | hi + 1 =>
    if lo > hi + 1 then delta0
    else if lo = hi + 1 then facR3 lo
    else conv (prodR3 lo hi) (facR3 (hi + 1))

lemma prodR3_eq {lo : ℕ} (h : 0 < lo) : prodR3 lo lo = facR3 lo := by
  cases lo with
  | zero => omega
  | succ lo' => unfold prodR3; simp

lemma prodR3_succ {lo hi : ℕ} (h1 : 0 < lo) (h2 : lo ≤ hi) :
    prodR3 lo (hi + 1) = conv (prodR3 lo hi) (facR3 (hi + 1)) := by
  conv_lhs => unfold prodR3
  have hnot1 : ¬ lo > hi + 1 := by omega
  have hnot2 : ¬ lo = hi + 1 := by omega
  simp [hnot1, hnot2]

lemma prodR3_zero_eq_one (lo hi : ℕ) : prodR3 lo hi 0 = 1 := by
  induction hi with
  | zero => simp [prodR3, delta0]
  | succ hi ih =>
    unfold prodR3
    split_ifs
    · simp [delta0]
    · exact facR3_zero lo
    · unfold conv; simp [ih, facR3_zero]

lemma prodR3_split {lo mid hi : ℕ} (h0 : 0 < lo) (h1 : lo ≤ mid) (h2 : mid < hi) :
    prodR3 lo hi = conv (prodR3 lo mid) (prodR3 (mid + 1) hi) := by
  induction hi with
  | zero => omega
  | succ k ih =>
    by_cases hmk : mid = k
    · subst hmk; rw [prodR3_succ h0 h1, prodR3_eq (by omega)]
    · have hlt : mid < k := by omega
      rw [prodR3_succ h0 (by omega), prodR3_succ (by omega) (by omega), ih hlt]
      funext n; exact conv_assoc _ _ _ n

lemma prodR3_le_prodR3_one {lo hi : ℕ} (h0 : 0 < lo) (h1 : lo ≤ hi) (m : ℕ) :
    prodR3 lo hi m ≤ prodR3 1 hi m := by
  by_cases hlo1 : lo = 1
  · subst hlo1; exact le_refl _
  · rw [prodR3_split (by omega : 0 < 1) (by omega : 1 ≤ lo - 1) (by omega : lo - 1 < hi),
      show lo - 1 + 1 = lo by omega, conv_comm]
    exact le_conv_of_zero_pos (by rw [prodR3_zero_eq_one]) m

/-- Combinatorial interpretation of `prodR3 1 hi n`: partitions of `n` into 3-regular parts `≤ hi`. -/
lemma prodR3_one_eq_card (hi n : ℕ) :
    prodR3 1 hi n =
      ((Finset.univ : Finset (Nat.Partition n)).filter
        (fun P => ∀ p ∈ P.parts, ¬ 3 ∣ p ∧ p ≤ hi)).card := by
  induction hi generalizing n with
  | zero =>
    unfold prodR3 delta0
    by_cases hn0 : n = 0
    · subst hn0
      simp only [↓reduceIte]
      have hcard : ((Finset.univ : Finset (Nat.Partition 0)).filter
          (fun P => ∀ p ∈ P.parts, ¬ 3 ∣ p ∧ p ≤ 0)).card = 1 := by
        have h1 : (Finset.univ : Finset (Nat.Partition 0)).filter
            (fun P => ∀ p ∈ P.parts, ¬ 3 ∣ p ∧ p ≤ 0) = Finset.univ := by
          ext P; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          intro p hp; exact absurd (P.parts_pos hp) (by
            have hle := Multiset.le_sum_of_mem hp
            rw [P.parts_sum] at hle; omega)
        rw [h1, Finset.card_univ, Fintype.card_unique]
      exact hcard.symm
    · simp only [hn0, ↓reduceIte]
      symm; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro P _ hP
      have hne : P.parts ≠ 0 := by
        intro h0; have := P.parts_sum; rw [h0, Multiset.sum_zero] at this; exact hn0 this.symm
      rcases Multiset.exists_mem_of_ne_zero hne with ⟨p, hp⟩
      have hpos := P.parts_pos hp
      have hle := (hP p hp).2
      omega
  | succ k ih =>
    have hstep : prodR3 1 (k + 1) n = conv (prodR3 1 k) (facR3 (k + 1)) n := by
      cases k with
      | zero => rw [prodR3_eq (by omega)]; unfold prodR3; rw [conv_delta0_left]
      | succ k' => exact congrFun (prodR3_succ (by omega) (by omega)) n
    rw [hstep]
    by_cases h3 : (k + 1) % 3 = 0
    · have hfac : facR3 (k + 1) = delta0 := by unfold facR3; funext m; simp [h3]
      rw [hfac, conv_delta0_right, ih n]
      congr 1; ext P; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h p hp; exact ⟨(h p hp).1, le_trans (h p hp).2 (Nat.le_succ k)⟩
      · intro h p hp
        have h1 := (h p hp).1
        have h2 := (h p hp).2
        refine ⟨h1, ?_⟩
        by_contra hgt
        have heq : p = k + 1 := by omega
        subst heq; exact h1 (Nat.dvd_of_mod_eq_zero h3)
    · have hfac : facR3 (k + 1) = dvdCoeff (k + 1) := by unfold facR3; funext m; simp [h3]
      rw [hfac]
      unfold conv dvdCoeff
      have hndvd3 : ¬ 3 ∣ k + 1 := by omega
      have hsum : ∑ i ∈ Finset.range (n + 1), prodR3 1 k i * (if k + 1 ∣ n - i then 1 else 0) =
          ∑ r ∈ Finset.range (n / (k + 1) + 1), prodR3 1 k (n - r * (k + 1)) := by
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (n + 1)) (fun i => k + 1 ∣ n - i)]
        have hz : ∑ i ∈ (Finset.range (n + 1)).filter (fun i => ¬ k + 1 ∣ n - i),
            prodR3 1 k i * (if k + 1 ∣ n - i then 1 else 0) = 0 := by
          apply Finset.sum_eq_zero; intro i hi; rw [Finset.mem_filter] at hi; simp [hi.2]
        rw [hz, add_zero]
        refine Finset.sum_nbij (fun i => (n - i) / (k + 1)) ?_ ?_ ?_ ?_
        · intro i hi
          rw [Finset.mem_filter, Finset.mem_range] at hi
          rw [Finset.mem_range]
          have : (n - i) / (k + 1) ≤ n / (k + 1) := Nat.div_le_div_right (Nat.sub_le n i)
          omega
        · intro a ha b hb heq
          rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at ha hb
          dsimp only at heq
          rcases ha.2 with ⟨qa, hqa⟩
          rcases hb.2 with ⟨qb, hqb⟩
          have hda : (n - a) / (k + 1) = qa := by rw [hqa, Nat.mul_div_cancel_left _ (Nat.succ_pos k)]
          have hdb : (n - b) / (k + 1) = qb := by rw [hqb, Nat.mul_div_cancel_left _ (Nat.succ_pos k)]
          have hqeq : qa = qb := by omega
          subst hqeq; omega
        · intro r hr
          rw [Finset.mem_coe, Finset.mem_range] at hr
          have hrm : r * (k + 1) ≤ n := by
            have hr' : r ≤ n / (k + 1) := by omega
            exact (Nat.le_div_iff_mul_le (by omega : 0 < k + 1)).mp hr'
          refine ⟨n - r * (k + 1), ?_, ?_⟩
          · rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
            refine ⟨by omega, ⟨r, ?_⟩⟩
            rw [Nat.sub_sub_self hrm, mul_comm]
          · dsimp only
            rw [Nat.sub_sub_self hrm, Nat.mul_div_cancel r (Nat.succ_pos k)]
        · intro i hi
          rw [Finset.mem_filter, Finset.mem_range] at hi
          simp only [hi.2, ↓reduceIte, mul_one]
          rcases hi.2 with ⟨q, hq⟩
          rw [hq, Nat.mul_div_cancel_left q (Nat.succ_pos k), mul_comm, ← hq, Nat.sub_sub_self (by omega)]
      rw [hsum]
      simp_rw [ih]
      symm
      have hpart_bij : ∀ r ∈ Finset.range (n / (k + 1) + 1),
          ((Finset.univ : Finset (Nat.Partition n)).filter
            (fun P => (∀ p ∈ P.parts, ¬ 3 ∣ p ∧ p ≤ k + 1) ∧ P.parts.count (k + 1) = r)).card =
          ((Finset.univ : Finset (Nat.Partition (n - r * (k + 1)))).filter
            (fun Q => ∀ p ∈ Q.parts, ¬ 3 ∣ p ∧ p ≤ k)).card := by
        intro r hr
        rw [Finset.mem_range] at hr
        have hrm : r * (k + 1) ≤ n := (Nat.le_div_iff_mul_le (by omega : 0 < k + 1)).mp (by omega)
        refine Finset.card_bij
          (fun P hP => ⟨P.parts - Multiset.replicate r (k + 1), ?_, ?_⟩)
          ?_ ?_ ?_
        · intro p hp
          have hmem : p ∈ P.parts := Multiset.mem_of_le (Multiset.sub_le_self _ _) hp
          exact P.parts_pos hmem
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hP
          have hle : Multiset.replicate r (k + 1) ≤ P.parts := by
            rw [Multiset.le_iff_count]; intro x
            by_cases hx : x = k + 1
            · subst hx; rw [Multiset.count_replicate_self, hP.2]
            · rw [Multiset.count_replicate, if_neg (Ne.symm hx)]; exact Nat.zero_le _
          have hadd := Multiset.sub_add_cancel hle
          have hsum_eq := congrArg Multiset.sum hadd
          rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, P.parts_sum] at hsum_eq
          omega
        · intro P hP
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hP ⊢
          intro p hp
          have hmem : p ∈ P.parts := Multiset.mem_of_le (Multiset.sub_le_self _ _) hp
          have hne : p ≠ k + 1 := by
            intro hpeq; subst hpeq
            have hc := Multiset.count_pos.mpr hp
            rw [Multiset.count_sub, Multiset.count_replicate_self, hP.2, Nat.sub_self] at hc
            omega
          have := hP.1 p hmem
          exact ⟨this.1, by omega⟩
        · intro P1 hP1 P2 hP2 heq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hP1 hP2
          have hparts : P1.parts - Multiset.replicate r (k + 1) = P2.parts - Multiset.replicate r (k + 1) :=
            congrArg Nat.Partition.parts heq
          have hle1 : Multiset.replicate r (k + 1) ≤ P1.parts := by
            rw [Multiset.le_iff_count]; intro x
            by_cases hx : x = k + 1
            · subst hx; rw [Multiset.count_replicate_self, hP1.2]
            · rw [Multiset.count_replicate, if_neg (Ne.symm hx)]; exact Nat.zero_le _
          have hle2 : Multiset.replicate r (k + 1) ≤ P2.parts := by
            rw [Multiset.le_iff_count]; intro x
            by_cases hx : x = k + 1
            · subst hx; rw [Multiset.count_replicate_self, hP2.2]
            · rw [Multiset.count_replicate, if_neg (Ne.symm hx)]; exact Nat.zero_le _
          ext1
          rw [← Multiset.sub_add_cancel hle1, hparts, Multiset.sub_add_cancel hle2]
        · intro Q hQ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hQ
          let P : Nat.Partition n :=
            { parts := Q.parts + Multiset.replicate r (k + 1)
              parts_pos := by
                intro p hp
                rcases Multiset.mem_add.mp hp with hp | hp
                · exact Q.parts_pos hp
                · rw [Multiset.mem_replicate] at hp; omega
              parts_sum := by
                rw [Multiset.sum_add, Q.parts_sum, Multiset.sum_replicate, smul_eq_mul]
                exact Nat.sub_add_cancel hrm }
          refine ⟨P, ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨fun p hp => ?_, ?_⟩
            · rcases Multiset.mem_add.mp hp with hp | hp
              · exact ⟨(hQ p hp).1, le_trans (hQ p hp).2 (Nat.le_succ k)⟩
              · rw [Multiset.mem_replicate] at hp; rw [hp.2]; exact ⟨hndvd3, le_refl _⟩
            · change (Q.parts + Multiset.replicate r (k + 1)).count (k + 1) = r
              rw [Multiset.count_add, Multiset.count_replicate_self]
              have h0 : Q.parts.count (k + 1) = 0 := by
                rw [Multiset.count_eq_zero]
                intro hmem; have := (hQ (k + 1) hmem).2; omega
              omega
          · ext1
            change (Q.parts + Multiset.replicate r (k + 1)) - Multiset.replicate r (k + 1) = Q.parts
            exact Multiset.add_sub_cancel_right
      rw [← Finset.sum_congr rfl hpart_bij]
      rw [← Finset.card_biUnion]
      · congr 1; ext P
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_range]
        constructor
        · intro hP
          refine ⟨P.parts.count (k + 1), ?_, hP, rfl⟩
          have hle : P.parts.count (k + 1) * (k + 1) ≤ n := by
            have hrep : Multiset.replicate (P.parts.count (k + 1)) (k + 1) ≤ P.parts :=
              Multiset.le_iff_count.mpr (fun x => by
                by_cases hx : x = k + 1
                · subst hx; rw [Multiset.count_replicate_self]
                · rw [Multiset.count_replicate, if_neg (Ne.symm hx)]; exact Nat.zero_le _)
            have hadd := Multiset.sub_add_cancel hrep
            have hs := congrArg Multiset.sum hadd
            rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, P.parts_sum] at hs
            omega
          have hdiv := (Nat.le_div_iff_mul_le (by omega : 0 < k + 1)).mpr hle
          omega
        · rintro ⟨_, _, hP, _⟩; exact hP
      · intro r1 _ r2 _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]; intro P h1 h2
        simp only [Finset.mem_filter] at h1 h2
        exact hne (h1.2.2.symm.trans h2.2.2)

lemma prodR3_one_1024_eq {n : ℕ} (hn : n ≤ 1024) : prodR3 1 1024 n = threeRegularCount n := by
  rw [prodR3_one_eq_card 1024 n]
  unfold threeRegularCount
  congr 1; ext P
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h p hp; exact (h p hp).1
  · intro h p hp
    refine ⟨h p hp, ?_⟩
    have hle := Multiset.le_sum_of_mem hp
    rw [P.parts_sum] at hle; omega

/-- Upper bound `prodR3 1 hi n < 2 ^ 160` for `hi ≤ 1024` and `n ≤ 1024`. -/
lemma prodR3_one_lt_two_pow_160 {hi n : ℕ} (hhi : hi ≤ 1024) (hn : n ≤ 1024) :
    prodR3 1 hi n < 2 ^ 160 := by
  suffices h : (prodR3 1 hi n : ℝ) < (2 : ℝ) ^ 160 by exact_mod_cast h
  have hle_all : prodR3 1 hi n ≤ prodR3 1 1024 n := by
    by_cases h1 : hi = 1024
    · subst h1; exact le_refl _
    · cases hi with
      | zero =>
        rw [prodR3_one_1024_eq hn]
        unfold prodR3 delta0
        by_cases hn0 : n = 0
        · subst hn0; simp [threeRegularCount]
        · simp [hn0]
      | succ k =>
        rw [prodR3_split (by omega : 0 < 1) (by omega : 1 ≤ k + 1) (by omega : k + 1 < 1024)]
        exact le_conv_of_zero_pos (by rw [prodR3_zero_eq_one]) n
  have hle_B : prodR3 1 1024 n ≤ prodB 1 1024 n := by
    -- Wait: `facR3 k m ≤ facB k m` for all `k, m`!
    have hfac : ∀ k m, facR3 k m ≤ facB k m := by
      intro k m; unfold facR3 facB delta0 dvdCoeff; split_ifs <;> omega
    have hgen : ∀ d m, prodR3 1 d m ≤ prodB 1 d m := by
      intro d
      induction d with
      | zero => intro m; unfold prodR3 prodB; exact le_refl _
      | succ d' ih =>
        intro m
        cases d' with
        | zero => rw [prodR3_eq (by omega), prodB_eq (by omega)]; exact hfac 1 m
        | succ d'' =>
          rw [prodR3_succ (by omega) (by omega), prodB_succ (by omega) (by omega)]
          exact conv_le_of_le (fun i _ => ih i) (fun i _ => hfac _ i) (le_refl m)
    exact hgen 1024 n
  have hle_prod : (prodR3 1 hi n : ℝ) ≤ (prodB 1 1024 n : ℝ) := by
    exact_mod_cast le_trans hle_all hle_B
  refine lt_of_le_of_lt hle_prod ?_
  set t : ℝ := 1 / 25
  set q : ℝ := Real.exp (-t)
  have ht : 0 < t := by positivity
  have hq0 : 0 < q := Real.exp_pos (-t)
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hgf := prodB_gf_bound 1024 n ht
  have hlog := log_prod_factor_le ht 1024
  have hlog_ub : ∑ k ∈ Finset.Icc 1 1024, Real.log ((1 + q ^ k) / (1 - q ^ k)) ≤ 62 := by
    have h1 : 1 - Real.exp (-((1024 : ℝ) * t)) ≤ 1 := by linarith [Real.exp_pos (-((1024 : ℝ) * t))]
    have h3 : 1 - Real.exp (-(3 * (1024 : ℝ) * t)) ≤ 1 := by linarith [Real.exp_pos (-(3 * (1024 : ℝ) * t))]
    have h5 : 1 - Real.exp (-(5 * (1024 : ℝ) * t)) ≤ 1 := by linarith [Real.exp_pos (-(5 * (1024 : ℝ) * t))]
    have hnum : (2 * (1 - Real.exp (-((1024 : ℝ) * t))) +
        (2 / 9) * (1 - Real.exp (-(3 * (1024 : ℝ) * t))) +
        (2 / 25) * (1 - Real.exp (-(5 * (1024 : ℝ) * t))) + 1652 / 10000) / t ≤ 62 := by
      dsimp only [t] at h1 h3 h5 ⊢; linarith
    exact le_trans hlog hnum
  have hprod_le : ∏ k ∈ Finset.Icc 1 1024, (1 + q ^ k) / (1 - q ^ k) ≤ Real.exp 62 := by
    have heq : ∏ k ∈ Finset.Icc 1 1024, (1 + q ^ k) / (1 - q ^ k) =
        Real.exp (∑ k ∈ Finset.Icc 1 1024, Real.log ((1 + q ^ k) / (1 - q ^ k))) := by
      rw [Real.exp_sum]
      apply Finset.prod_congr rfl; intro k hk; rw [Finset.mem_Icc] at hk
      have hlt : q ^ k < 1 := pow_lt_one₀ (le_of_lt hq0) hq1 (by omega)
      exact (Real.exp_log (div_pos (by positivity) (by linarith))).symm
    rw [heq]; exact Real.exp_le_exp.mpr hlog_ub
  have hB_le : (prodB 1 1024 n : ℝ) ≤ Real.exp 103 := by
    have hqn : q ^ n = Real.exp (-(t * (n : ℝ))) := by
      dsimp only [q]; rw [← Real.exp_nat_mul]; congr 1; ring
    have hmul := mul_le_mul_of_nonneg_right (le_trans hgf hprod_le) (le_of_lt (Real.exp_pos (t * (n : ℝ))))
    rw [hqn, Real.exp_neg, mul_assoc, inv_mul_cancel₀ (ne_of_gt (Real.exp_pos _)), mul_one,
      ← Real.exp_add] at hmul
    have harg : 62 + t * (n : ℝ) ≤ 103 := by
      have hn' : (n : ℝ) ≤ 1024 := by exact_mod_cast hn
      dsimp only [t]; linarith
    exact le_trans hmul (Real.exp_le_exp.mpr harg)
  have hexp103 : Real.exp 103 < (2 : ℝ) ^ 160 := by
    have he1 : Real.exp 1 < 272 / 100 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have h103 : Real.exp 103 = (Real.exp 1) ^ 103 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h103]
    have hpow : (Real.exp 1) ^ 103 < (272 / 100 : ℝ) ^ 103 :=
      pow_lt_pow_left₀ he1 (le_of_lt (Real.exp_pos 1)) (by norm_num)
    have h26 : (272 / 100 : ℝ) ^ 26 ≤ (2 : ℝ) ^ 40 := by norm_num
    have h104 : ((272 / 100 : ℝ) ^ 26) ^ 4 ≤ ((2 : ℝ) ^ 40) ^ 4 :=
      pow_le_pow_left₀ (by norm_num) h26 4
    have hle1 : (272 / 100 : ℝ) ^ 103 ≤ ((272 / 100 : ℝ) ^ 26) ^ 4 := by
      rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) (by norm_num)
    have h160 : ((2 : ℝ) ^ 40) ^ 4 = (2 : ℝ) ^ 160 := by rw [← pow_mul]
    exact lt_of_lt_of_le hpow (le_trans hle1 (h160 ▸ h104))
  exact lt_of_le_of_lt hB_le hexp103

def buildR3Tree (N : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | fuel + 1, lo, hi =>
    if lo > hi then 1
    else if lo == hi then
      if lo % 3 == 0 then 1 else divOneMinusW W3 N lo 11 1
    else
      let mid := (lo + hi) / 2
      mulTruncW W3 N (buildR3Tree N fuel lo mid) (buildR3Tree N fuel (mid + 1) hi)

def computeR3 : ℕ := buildR3Tree 1024 11 1 1024

lemma buildR3Tree_spec (fuel lo hi : ℕ) (h0 : 0 < lo) (h1 : lo ≤ hi) (hhi : hi ≤ 1024)
    (hfuel_pos : 1 ≤ fuel) (hfuel : hi - lo < 2 ^ (fuel - 1)) :
    buildR3Tree 1024 fuel lo hi = pack W3 1024 (prodR3 lo hi) := by
  induction fuel generalizing lo hi with
  | zero => omega
  | succ f ih =>
    unfold buildR3Tree
    have hnot : ¬ lo > hi := by omega
    simp only [hnot, ↓reduceIte]
    by_cases heq : lo = hi
    · subst heq
      simp only [beq_self_eq_true, ↓reduceIte]
      rw [prodR3_eq h0]
      have h1pack : (1 : ℕ) = pack W3 1024 delta0 := by
        unfold pack delta0
        rw [Finset.sum_eq_single 0]
        · simp
        · intro i _ hi; simp [hi]
        · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
      by_cases h3 : lo % 3 = 0
      · simp only [h3, beq_self_eq_true, ↓reduceIte]
        have hfac : facR3 lo = delta0 := by unfold facR3; funext m; simp [h3]
        rw [hfac, h1pack]
      · have hbeq : (lo % 3 == 0) = false := beq_false_of_ne h3
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
        have hfac : facR3 lo = dvdCoeff lo := by unfold facR3; funext m; simp [h3]
        rw [hfac, h1pack]
        have hconv : conv delta0 (dvdCoeff lo) = dvdCoeff lo := funext (conv_delta0_left _)
        rw [divOneMinusW_spec W3 1024 lo 11 h0 (by norm_num) delta0 (fun m _ => by
          rw [hconv]; unfold dvdCoeff; split_ifs <;> (unfold W3; norm_num))]
        rw [hconv]
    · have hbeq : (lo == hi) = false := beq_false_of_ne heq
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      have hf_pos : 1 ≤ f := by
        cases f with
        | zero => simp at hfuel; omega
        | succ _ => exact Nat.succ_pos _
      have hpow_f : 2 ^ f = 2 * 2 ^ (f - 1) := by
        have : f = (f - 1) + 1 := by omega
        conv_lhs => rw [this, pow_succ]
        ring
      set mid := (lo + hi) / 2
      have hlo_mid : lo ≤ mid := by omega
      have hmid_hi : mid < hi := by omega
      rw [ih lo mid h0 hlo_mid (by omega) hf_pos (by simp only [Nat.add_sub_cancel] at hfuel; omega),
        ih (mid + 1) hi (by omega) (by omega) hhi hf_pos (by simp only [Nat.add_sub_cancel] at hfuel; omega)]
      have hps : prodR3 lo hi = conv (prodR3 lo mid) (prodR3 (mid + 1) hi) :=
        prodR3_split h0 hlo_mid hmid_hi
      have hlt : ∀ m ≤ 1024, conv (prodR3 lo mid) (prodR3 (mid + 1) hi) m < 2 ^ W3 := by
        intro m hm
        rw [← hps]
        exact lt_of_le_of_lt (prodR3_le_prodR3_one h0 h1 m) (prodR3_one_lt_two_pow_160 hhi hm)
      rw [pack_mul W3 1024 _ _ hlt, ← hps]

lemma computeR3_spec {n : ℕ} (hn : n ≤ 1024) : getCoeffW W3 computeR3 n = threeRegularCount n := by
  unfold computeR3
  rw [buildR3Tree_spec 11 1 1024 (by norm_num) (by norm_num) (le_refl 1024) (by norm_num) (by norm_num)]
  rw [getCoeffW_pack (W := W3) (N := 1024) (p := prodR3 1 1024)
    (fun m hm => prodR3_one_lt_two_pow_160 (le_refl 1024) hm) hn]
  exact prodR3_one_1024_eq hn

/-- Monotonicity of `lbR3 n` for all `n : ℕ`. -/
lemma lbR3_mono (n : ℕ) : lbR3 n ≤ lbR3 (n + 1) := by
  unfold lbR3
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hn2 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) + 1 := by positivity
  have hdiff : (1 : ℝ) / ((n : ℝ) + 1) ≤ (205 / 100 : ℝ) * (Real.sqrt (n + 1 : ℕ) - Real.sqrt n) := by
    have hsum_pos : 0 < Real.sqrt (n + 1 : ℕ) + Real.sqrt n := by
      have : 0 < Real.sqrt (n + 1 : ℕ) := Real.sqrt_pos.mpr (by positivity)
      have : 0 ≤ Real.sqrt n := Real.sqrt_nonneg _
      linarith
    have hmul : (Real.sqrt (n + 1 : ℕ) - Real.sqrt n) * (Real.sqrt (n + 1 : ℕ) + Real.sqrt n) = 1 := by
      have h1 : Real.sqrt (n + 1 : ℕ) ^ 2 = (n : ℝ) + 1 := by
        rw [Real.sq_sqrt (by positivity)]; push_cast; ring
      have h2 : Real.sqrt n ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
      nlinarith
    have hsub_eq : Real.sqrt (n + 1 : ℕ) - Real.sqrt n = 1 / (Real.sqrt (n + 1 : ℕ) + Real.sqrt n) := by
      rw [eq_div_iff (ne_of_gt hsum_pos)]; exact hmul
    rw [hsub_eq]
    have hle1 : Real.sqrt (n + 1 : ℕ) ≤ (n : ℝ) + 1 := by
      have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hsq : ((n + 1 : ℕ) : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by push_cast; nlinarith
      calc Real.sqrt (n + 1 : ℕ) ≤ Real.sqrt (((n : ℝ) + 1) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = (n : ℝ) + 1 := Real.sqrt_sq (le_of_lt hn1)
    have hle2 : Real.sqrt n ≤ Real.sqrt (n + 1 : ℕ) := Real.sqrt_le_sqrt (by push_cast; linarith)
    have hden : Real.sqrt (n + 1 : ℕ) + Real.sqrt n ≤ 2 * ((n : ℝ) + 1) := by linarith
    have hinv : 1 / (2 * ((n : ℝ) + 1)) ≤ 1 / (Real.sqrt (n + 1 : ℕ) + Real.sqrt n) :=
      one_div_le_one_div_of_le hsum_pos hden
    have h205 : (1 : ℝ) / ((n : ℝ) + 1) ≤ (205 / 100 : ℝ) * (1 / (2 * ((n : ℝ) + 1))) := by
      have hnn : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
      have heq : (205 / 100 : ℝ) * (1 / (2 * ((n : ℝ) + 1))) = (205 / 200 : ℝ) * (1 / ((n : ℝ) + 1)) := by
        field_simp; ring
      linarith
    have hmul2 := mul_le_mul_of_nonneg_left hinv (by norm_num : (0 : ℝ) ≤ 205 / 100)
    linarith
  have hexp_ratio : (((n + 1 : ℕ) : ℝ) + 1) / ((n : ℝ) + 1) ≤
      Real.exp ((205 / 100 : ℝ) * (Real.sqrt (n + 1 : ℕ) - Real.sqrt n)) := by
    have h1 : (((n + 1 : ℕ) : ℝ) + 1) / ((n : ℝ) + 1) = 1 + 1 / ((n : ℝ) + 1) := by
      push_cast; field_simp
    rw [h1]
    linarith [Real.add_one_le_exp ((205 / 100 : ℝ) * (Real.sqrt (n + 1 : ℕ) - Real.sqrt n))]
  have hmul := mul_le_mul_of_nonneg_left hexp_ratio
    (by positivity : (0 : ℝ) ≤ (22 / 100 : ℝ) / (((n + 1 : ℕ) : ℝ) + 1) * Real.exp ((205 / 100 : ℝ) * Real.sqrt n))
  have hlhs : (22 / 100 : ℝ) / (((n + 1 : ℕ) : ℝ) + 1) * Real.exp ((205 / 100 : ℝ) * Real.sqrt n) *
      ((((n + 1 : ℕ) : ℝ) + 1) / ((n : ℝ) + 1)) =
      (22 / 100 : ℝ) / ((n : ℝ) + 1) * Real.exp ((205 / 100 : ℝ) * Real.sqrt n) := by
    have hne : ((n + 1 : ℕ) : ℝ) + 1 ≠ 0 := ne_of_gt hn2
    field_simp
  have hrhs : (22 / 100 : ℝ) / (((n + 1 : ℕ) : ℝ) + 1) * Real.exp ((205 / 100 : ℝ) * Real.sqrt n) *
      Real.exp ((205 / 100 : ℝ) * (Real.sqrt (n + 1 : ℕ) - Real.sqrt n)) =
      (22 / 100 : ℝ) / (((n + 1 : ℕ) : ℝ) + 1) * Real.exp ((205 / 100 : ℝ) * Real.sqrt (n + 1 : ℕ)) := by
    rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  linarith

lemma lbR3_monotone : Monotone lbR3 := monotone_nat_of_le_succ lbR3_mono

/-- Fixed-point exponential lower and upper bounds via repeated squaring. -/
def Sscale : ℕ := 1000000000

def sqFloor (k x : ℕ) : ℕ :=
  match k with
  | 0 => x
  | k' + 1 => sqFloor k' ((x * x) / Sscale)

def sqCeil (k x : ℕ) : ℕ :=
  match k with
  | 0 => x
  | k' + 1 => sqCeil k' ((x * x + Sscale - 1) / Sscale)

lemma sqFloor_spec (k x : ℕ) {y : ℝ} (hxy : (x : ℝ) / (Sscale : ℝ) ≤ Real.exp y) :
    ((sqFloor k x : ℕ) : ℝ) / (Sscale : ℝ) ≤ Real.exp ((2 ^ k : ℕ) * y) := by
  induction k generalizing x y with
  | zero => simpa [sqFloor] using hxy
  | succ k ih =>
    unfold sqFloor
    have hS : (0 : ℝ) < (Sscale : ℝ) := by unfold Sscale; norm_num
    have hstep : (((x * x) / Sscale : ℕ) : ℝ) / (Sscale : ℝ) ≤ Real.exp (2 * y) := by
      have hdiv : (((x * x) / Sscale : ℕ) : ℝ) * (Sscale : ℝ) ≤ ((x * x : ℕ) : ℝ) := by
        exact_mod_cast Nat.div_mul_le_self (x * x) Sscale
      have h1 : (((x * x) / Sscale : ℕ) : ℝ) / (Sscale : ℝ) ≤ ((x : ℝ) / (Sscale : ℝ)) ^ 2 := by
        rw [div_pow, div_le_div_iff₀ hS (pow_pos hS 2)]
        push_cast at hdiv
        nlinarith
      have h2 : ((x : ℝ) / (Sscale : ℝ)) ^ 2 ≤ (Real.exp y) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hxy 2
      have h3 : (Real.exp y) ^ 2 = Real.exp (2 * y) := by
        rw [← Real.exp_nat_mul]; norm_num
      linarith
    have hrec := ih ((x * x) / Sscale) hstep
    have heq : ((2 ^ k : ℕ) : ℝ) * (2 * y) = ((2 ^ (k + 1) : ℕ) : ℝ) * y := by
      push_cast; ring
    rw [heq] at hrec
    exact hrec

lemma le_ceil_div_mul (a b : ℕ) (hb : 0 < b) : a ≤ ((a + b - 1) / b) * b := by
  have hmod := Nat.div_add_mod (a + b - 1) b
  have hlt := Nat.mod_lt (a + b - 1) hb
  rw [mul_comm] at hmod
  omega

lemma sqCeil_zero (x : ℕ) : sqCeil 0 x = x := rfl

lemma sqCeil_spec (k x : ℕ) {y : ℝ} (hyx : Real.exp y ≤ (x : ℝ) / (Sscale : ℝ)) :
    Real.exp ((2 ^ k : ℕ) * y) ≤ ((sqCeil k x : ℕ) : ℝ) / (Sscale : ℝ) := by
  induction k generalizing x y with
  | zero =>
    rw [sqCeil_zero, pow_zero, Nat.cast_one, one_mul]
    exact hyx
  | succ k ih =>
    unfold sqCeil
    have hS : (0 : ℝ) < (Sscale : ℝ) := by unfold Sscale; norm_num
    have hstep : Real.exp (2 * y) ≤ (((x * x + Sscale - 1) / Sscale : ℕ) : ℝ) / (Sscale : ℝ) := by
      have hdiv : ((x * x : ℕ) : ℝ) ≤ (((x * x + Sscale - 1) / Sscale : ℕ) : ℝ) * (Sscale : ℝ) := by
        exact_mod_cast le_ceil_div_mul (x * x) Sscale (by unfold Sscale; norm_num)
      have h1 : ((x : ℝ) / (Sscale : ℝ)) ^ 2 ≤ (((x * x + Sscale - 1) / Sscale : ℕ) : ℝ) / (Sscale : ℝ) := by
        rw [div_pow, div_le_div_iff₀ (pow_pos hS 2) hS]
        have hmul := mul_le_mul_of_nonneg_right hdiv (le_of_lt hS)
        push_cast at hmul
        have hsq1 : (x : ℝ) ^ 2 * (Sscale : ℝ) = (x : ℝ) * (x : ℝ) * (Sscale : ℝ) := by ring
        have hsq2 : (((x * x + Sscale - 1) / Sscale : ℕ) : ℝ) * (Sscale : ℝ) ^ 2 =
            (((x * x + Sscale - 1) / Sscale : ℕ) : ℝ) * (Sscale : ℝ) * (Sscale : ℝ) := by ring
        linarith
      have h2 : (Real.exp y) ^ 2 ≤ ((x : ℝ) / (Sscale : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (le_of_lt (Real.exp_pos y)) hyx 2
      have h3 : (Real.exp y) ^ 2 = Real.exp (2 * y) := by
        rw [← Real.exp_nat_mul]; norm_num
      linarith
    have hrec := ih ((x * x + Sscale - 1) / Sscale) hstep
    have heq : ((2 ^ k : ℕ) : ℝ) * (2 * y) = ((2 ^ (k + 1) : ℕ) : ℝ) * y := by
      push_cast; ring
    rw [heq] at hrec
    exact hrec

def expLb512Init (s : ℕ) : ℕ :=
  let q := 205 * s
  let M := 5120000
  let t0 := Sscale
  let t1 := (Sscale * q) / M
  let t2 := (Sscale * q * q) / (2 * M * M)
  let t3 := (Sscale * q * q * q) / (6 * M * M * M)
  let t4 := (Sscale * q * q * q * q) / (24 * M * M * M * M)
  let t5 := (Sscale * q * q * q * q * q) / (120 * M * M * M * M * M)
  t0 + t1 + t2 + t3 + t4 + t5

def expLb512 (s : ℕ) : ℕ := sqFloor 9 (expLb512Init s)

lemma expLb512_spec {a s : ℕ} (hs : s * s ≤ a * 10000) :
    ((expLb512 s : ℕ) : ℝ) / (Sscale : ℝ) ≤ Real.exp ((205 / 100 : ℝ) * Real.sqrt a) := by
  set q : ℕ := 205 * s
  set M : ℕ := 5120000
  set y : ℝ := (q : ℝ) / (M : ℝ)
  have hS : (0 : ℝ) < (Sscale : ℝ) := by unfold Sscale; norm_num
  have hM : (0 : ℝ) < (M : ℝ) := by dsimp only [M]; norm_num
  have hdiv_le : ∀ (u v : ℕ), 0 < v → ((u / v : ℕ) : ℝ) ≤ (u : ℝ) / (v : ℝ) := by
    intro u v hv
    rw [le_div_iff₀ (Nat.cast_pos.mpr hv)]
    exact_mod_cast Nat.div_mul_le_self u v
  have hinit : ((expLb512Init s : ℕ) : ℝ) / (Sscale : ℝ) ≤ Real.exp y := by
    unfold expLb512Init
    have h1 := hdiv_le (Sscale * q) M (by dsimp only [M]; norm_num)
    have h2 := hdiv_le (Sscale * q * q) (2 * M * M) (by dsimp only [M]; norm_num)
    have h3 := hdiv_le (Sscale * q * q * q) (6 * M * M * M) (by dsimp only [M]; norm_num)
    have h4 := hdiv_le (Sscale * q * q * q * q) (24 * M * M * M * M) (by dsimp only [M]; norm_num)
    have h5 := hdiv_le (Sscale * q * q * q * q * q) (120 * M * M * M * M * M) (by dsimp only [M]; norm_num)
    have hpoly : 1 + y + y ^ 2 / 2 + y ^ 3 / 6 + y ^ 4 / 24 + y ^ 5 / 120 ≤ Real.exp y :=
      exp_taylor_lb6 (by positivity)
    rw [div_le_iff₀ hS]
    push_cast at h1 h2 h3 h4 h5 ⊢
    have hcomb : (Sscale : ℝ) * (1 + y + y ^ 2 / 2 + y ^ 3 / 6 + y ^ 4 / 24 + y ^ 5 / 120) =
        (Sscale : ℝ) + (Sscale : ℝ) * (q : ℝ) / (M : ℝ) +
        (Sscale : ℝ) * (q : ℝ) * (q : ℝ) / (2 * (M : ℝ) * (M : ℝ)) +
        (Sscale : ℝ) * (q : ℝ) * (q : ℝ) * (q : ℝ) / (6 * (M : ℝ) * (M : ℝ) * (M : ℝ)) +
        (Sscale : ℝ) * (q : ℝ) * (q : ℝ) * (q : ℝ) * (q : ℝ) / (24 * (M : ℝ) * (M : ℝ) * (M : ℝ) * (M : ℝ)) +
        (Sscale : ℝ) * (q : ℝ) * (q : ℝ) * (q : ℝ) * (q : ℝ) * (q : ℝ) /
          (120 * (M : ℝ) * (M : ℝ) * (M : ℝ) * (M : ℝ) * (M : ℝ)) := by
      dsimp only [y]; ring
    have hmul_e := mul_le_mul_of_nonneg_left hpoly (le_of_lt hS)
    rw [hcomb] at hmul_e
    linarith
  have hsq : ((expLb512 s : ℕ) : ℝ) / (Sscale : ℝ) ≤ Real.exp ((2 ^ 9 : ℕ) * y) :=
    sqFloor_spec 9 (expLb512Init s) hinit
  have h512 : ((2 ^ 9 : ℕ) : ℝ) * y ≤ (205 / 100 : ℝ) * Real.sqrt a := by
    have hsr : (s : ℝ) / 100 ≤ Real.sqrt a := by
      have h1 : ((s : ℝ) / 100) ^ 2 ≤ (a : ℝ) := by
        have hs' : (s : ℝ) * (s : ℝ) ≤ (a : ℝ) * 10000 := by exact_mod_cast hs
        nlinarith
      calc (s : ℝ) / 100 = Real.sqrt (((s : ℝ) / 100) ^ 2) := (Real.sqrt_sq (by positivity)).symm
        _ ≤ Real.sqrt a := Real.sqrt_le_sqrt h1
    have heq : ((2 ^ 9 : ℕ) : ℝ) * y = (205 / 100 : ℝ) * ((s : ℝ) / 100) := by
      dsimp only [y, q, M]; push_cast; ring
    rw [heq]; linarith
  exact le_trans hsq (Real.exp_le_exp.mpr h512)

def expUb128InitOf (q M : ℕ) : ℕ :=
  let ceilDiv (u v : ℕ) := (u + v - 1) / v
  let t0 := Sscale
  let t1 := ceilDiv (Sscale * q) M
  let t2 := ceilDiv (Sscale * q * q) (2 * M * M)
  let t3 := ceilDiv (Sscale * q * q * q) (6 * M * M * M)
  let t4 := ceilDiv (Sscale * q * q * q * q) (24 * M * M * M * M)
  let t5 := ceilDiv (Sscale * q * q * q * q * q) (120 * M * M * M * M * M)
  let t6 := ceilDiv (Sscale * q * q * q * q * q * q) (600 * M * M * M * M * M * M)
  t0 + t1 + t2 + t3 + t4 + t5 + t6

def expUb128 (s : ℕ) : ℕ := sqCeil 7 (expUb128InitOf (205 * s) 1280000)

lemma expUb128InitOf_spec (q M : ℕ) (hM_pos : 0 < M) (hq_le : q ≤ M) :
    Real.exp ((q : ℝ) / (M : ℝ)) ≤ ((expUb128InitOf q M : ℕ) : ℝ) / (Sscale : ℝ) := by
  unfold expUb128InitOf
  set y : ℝ := (q : ℝ) / (M : ℝ)
  have hS : (0 : ℝ) < (Sscale : ℝ) := by unfold Sscale; norm_num
  have hM : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  have hy0 : 0 ≤ y := by positivity
  have hy1 : y ≤ 1 := by
    dsimp only [y]; rw [div_le_one hM]; exact_mod_cast hq_le
  have hceil_ge : ∀ (u v : ℕ), 0 < v → (u : ℝ) / (v : ℝ) ≤ (((u + v - 1) / v : ℕ) : ℝ) := by
    intro u v hv
    rw [div_le_iff₀ (Nat.cast_pos.mpr hv)]
    exact_mod_cast le_ceil_div_mul u v hv
  have hb := Real.exp_bound (x := y) (by rw [abs_of_nonneg hy0]; exact hy1) (n := 6) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, pow_zero, pow_one,
    Nat.cast_one, Nat.cast_mul, div_one, zero_add] at hb
  rw [abs_of_nonneg hy0] at hb
  have hle_exp : Real.exp y ≤ 1 + y + y ^ 2 / 2 + y ^ 3 / 6 + y ^ 4 / 24 + y ^ 5 / 120 + y ^ 6 / 600 := by
    have hup := (abs_le.mp hb).2
    have hcoeff : (7 : ℝ) / (720 * 6) ≤ 1 / 600 := by norm_num
    have hy6 : 0 ≤ y ^ 6 := by positivity
    norm_num at hup
    nlinarith
  have h1 := hceil_ge (Sscale * q) M hM_pos
  have h2 := hceil_ge (Sscale * q * q) (2 * M * M) (by positivity)
  have h3 := hceil_ge (Sscale * q * q * q) (6 * M * M * M) (by positivity)
  have h4 := hceil_ge (Sscale * q * q * q * q) (24 * M * M * M * M) (by positivity)
  have h5 := hceil_ge (Sscale * q * q * q * q * q) (120 * M * M * M * M * M) (by positivity)
  have h6 := hceil_ge (Sscale * q * q * q * q * q * q) (600 * M * M * M * M * M * M) (by positivity)
  rw [le_div_iff₀ hS]
  push_cast at h1 h2 h3 h4 h5 h6 ⊢
  have hcomb : (Sscale : ℝ) * (1 + y + y ^ 2 / 2 + y ^ 3 / 6 + y ^ 4 / 24 + y ^ 5 / 120 + y ^ 6 / 600) =
      (Sscale : ℝ) + (Sscale : ℝ) * (q : ℝ) / (M : ℝ) +
      (Sscale : ℝ) * (q : ℝ) * (q : ℝ) / (2 * (M : ℝ) * (M : ℝ)) +
      (Sscale : ℝ) * (q : ℝ) * (q : ℝ) * (q : ℝ) / (6 * (M : ℝ) * (M : ℝ) * (M : ℝ)) +
      (Sscale : ℝ) * (q : ℝ) * (q : ℝ) * (q : ℝ) * (q : ℝ) / (24 * (M : ℝ) * (M : ℝ) * (M : ℝ) * (M : ℝ)) +
      (Sscale : ℝ) * (q : ℝ) * (q : ℝ) * (q : ℝ) * (q : ℝ) * (q : ℝ) /
        (120 * (M : ℝ) * (M : ℝ) * (M : ℝ) * (M : ℝ) * (M : ℝ)) +
      (Sscale : ℝ) * (q : ℝ) * (q : ℝ) * (q : ℝ) * (q : ℝ) * (q : ℝ) * (q : ℝ) /
        (600 * (M : ℝ) * (M : ℝ) * (M : ℝ) * (M : ℝ) * (M : ℝ) * (M : ℝ)) := by
    dsimp only [y]; ring
  have hmul_e := mul_le_mul_of_nonneg_left hle_exp (le_of_lt hS)
  rw [hcomb] at hmul_e
  linarith

lemma expUb128_spec {c s : ℕ} (hs : c * 10000 < s * s) (hq_le : 205 * s ≤ 1280000) :
    Real.exp ((205 / 100 : ℝ) * Real.sqrt c) ≤ ((expUb128 s : ℕ) : ℝ) / (Sscale : ℝ) := by
  set q : ℕ := 205 * s
  set M : ℕ := 1280000
  set y : ℝ := (q : ℝ) / (M : ℝ)
  have hinit : Real.exp y ≤ ((expUb128InitOf q M : ℕ) : ℝ) / (Sscale : ℝ) :=
    expUb128InitOf_spec q M (by dsimp only [M]; norm_num) hq_le
  have hsq : Real.exp ((2 ^ 7 : ℕ) * y) ≤ ((expUb128 s : ℕ) : ℝ) / (Sscale : ℝ) :=
    sqCeil_spec 7 (expUb128InitOf q M) hinit
  have h128 : (205 / 100 : ℝ) * Real.sqrt c ≤ ((2 ^ 7 : ℕ) : ℝ) * y := by
    have hsr : Real.sqrt c ≤ (s : ℝ) / 100 := by
      have h1 : (c : ℝ) ≤ ((s : ℝ) / 100) ^ 2 := by
        have hs' : (c : ℝ) * 10000 < (s : ℝ) * (s : ℝ) := by exact_mod_cast hs
        nlinarith
      calc Real.sqrt c ≤ Real.sqrt (((s : ℝ) / 100) ^ 2) := Real.sqrt_le_sqrt h1
        _ = (s : ℝ) / 100 := Real.sqrt_sq (by positivity)
    have heq : ((2 ^ 7 : ℕ) : ℝ) * y = (205 / 100 : ℝ) * ((s : ℝ) / 100) := by
      dsimp only [y, q, M]; push_cast; ring
    rw [heq]; linarith
  exact le_trans (Real.exp_le_exp.mpr h128) hsq

/-- Precomputed checkpoint tables for `0 ≤ n < 16000`. -/
def bPairs : List (ℕ × ℕ × ℕ) :=
  [(1024, 1056, 3200), (1056, 1090, 3249), (1090, 1125, 3301), (1125, 1162, 3354),
   (1162, 1201, 3408), (1201, 1242, 3465), (1242, 1285, 3524), (1285, 1330, 3584),
   (1330, 1378, 3646), (1378, 1428, 3712), (1428, 1481, 3778), (1481, 1537, 3848),
   (1537, 1596, 3920), (1596, 1658, 3994), (1658, 1724, 4071), (1724, 1794, 4152),
   (1794, 1868, 4235), (1868, 1946, 4322), (1946, 2028, 4411), (2028, 2115, 4503),
   (2115, 2207, 4598), (2207, 2305, 4697), (2305, 2408, 4801), (2408, 2517, 4907),
   (2517, 2633, 5016), (2633, 2756, 5131), (2756, 2887, 5249), (2887, 3026, 5373),
   (3026, 3173, 5500), (3173, 3329, 5632), (3329, 3495, 5769), (3495, 3672, 5911),
   (3672, 3860, 6059), (3860, 4060, 6212), (4060, 4273, 6371), (4273, 4500, 6536),
   (4500, 4741, 6708), (4741, 4998, 6885), (4998, 5272, 7069), (5272, 5564, 7260),
   (5564, 5876, 7459), (5876, 6209, 7665), (6209, 6564, 7879), (6564, 6944, 8101),
   (6944, 7349, 8333), (7349, 7782, 8572), (7782, 8245, 8821), (8245, 8740, 9080),
   (8740, 9270, 9348), (9270, 9837, 9628), (9837, 10444, 9918), (10444, 11094, 10219),
   (11094, 11790, 10532), (11790, 12536, 10858), (12536, 13336, 11196),
   (13336, 14193, 11548), (14193, 15112, 11913), (15112, 16000, 12293)]

def rPairs : List (ℕ × ℕ × ℕ) :=
  [(20, 23, 480), (23, 27, 520), (27, 31, 557), (31, 36, 601), (36, 42, 649),
   (42, 48, 693), (48, 55, 742), (55, 63, 794), (63, 72, 849), (72, 82, 906),
   (82, 93, 965), (93, 106, 1030), (106, 120, 1096), (120, 136, 1167),
   (136, 154, 1241), (154, 173, 1316), (173, 194, 1393), (194, 218, 1477),
   (218, 244, 1563), (244, 272, 1650), (272, 303, 1741), (303, 337, 1836),
   (337, 374, 1934), (374, 414, 2035), (414, 458, 2141), (458, 506, 2250),
   (506, 558, 2363), (558, 614, 2478), (614, 675, 2599), (675, 741, 2723),
   (741, 812, 2850), (812, 888, 2980), (888, 970, 3115), (970, 1024, 3201)]

def smallRPairs : List (ℕ × ℕ) :=
  [(0, 1), (1, 101), (2, 142), (3, 174), (4, 201), (5, 224), (6, 245),
   (7, 265), (8, 283), (9, 301), (10, 317), (11, 332), (12, 347), (13, 361),
   (14, 375), (15, 388), (16, 401), (17, 413), (18, 425), (19, 436), (20, 448)]

def checkBPairs (b : ℕ) : List (ℕ × ℕ × ℕ) → Bool
  | [] => true
  | (a, c, s) :: rest =>
    (s * s ≤ a * 10000) && (1 ≤ c) && (c ≤ 16000) &&
      (getCoeffW WB b c * 100 * (a + 1) * Sscale < 22 * expLb512 s) &&
      checkBPairs b rest

def checkRPairs (r : ℕ) : List (ℕ × ℕ × ℕ) → Bool
  | [] => true
  | (a, c, s) :: rest =>
    (a ≤ 1024) && (c * 10000 < s * s) && (205 * s ≤ 1280000) &&
      (22 * expUb128 s ≤ getCoeffW W3 r a * 100 * (c + 1) * Sscale) &&
      checkRPairs r rest

def checkSmallRPairs (r : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | (n, s) :: rest =>
    (n ≤ 1024) && (n * 10000 < s * s) && (205 * s ≤ 1280000) &&
      (22 * expUb128 s ≤ getCoeffW W3 r n * 100 * (n + 1) * Sscale) &&
      checkSmallRPairs r rest

def checkSmallRange (b r : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | fuel + 1, lo, hi =>
    if lo > hi then true
    else if lo == hi then getCoeffW WB b lo < getCoeffW W3 r lo
    else
      let mid := (lo + hi) / 2
      checkSmallRange b r fuel lo mid && checkSmallRange b r fuel (mid + 1) hi

def checkAll : Bool :=
  let b := computeB
  let r := computeR3
  checkSmallRange b r 11 4 1023 && checkSmallRPairs r smallRPairs &&
    checkRPairs r rPairs && checkBPairs b bPairs

theorem checkAll_eq_true : checkAll = true := by decide

lemma checkSmallRange_sound {b r fuel lo hi : ℕ}
    (hfuel_pos : 1 ≤ fuel) (hfuel : hi - lo < 2 ^ (fuel - 1))
    (h : checkSmallRange b r fuel lo hi = true) :
    ∀ n, lo ≤ n → n ≤ hi → getCoeffW WB b n < getCoeffW W3 r n := by
  induction fuel generalizing lo hi with
  | zero => omega
  | succ f ih =>
    intro n h1 h2
    unfold checkSmallRange at h
    have hnot : ¬ lo > hi := by omega
    simp only [hnot, ↓reduceIte] at h
    by_cases heq : lo = hi
    · subst heq
      simp only [beq_self_eq_true, ↓reduceIte, decide_eq_true_eq] at h
      have hn : n = lo := by omega
      subst hn; exact h
    · have hbeq : (lo == hi) = false := beq_false_of_ne heq
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
      have hf_pos : 1 ≤ f := by
        cases f with
        | zero => simp at hfuel; omega
        | succ _ => exact Nat.succ_pos _
      have hpow_f : 2 ^ f = 2 * 2 ^ (f - 1) := by
        have : f = (f - 1) + 1 := by omega
        conv_lhs => rw [this, pow_succ]
        ring
      set mid := (lo + hi) / 2
      by_cases hnm : n ≤ mid
      · exact ih hf_pos (by simp only [Nat.add_sub_cancel] at hfuel; omega) h.1 n h1 hnm
      · exact ih hf_pos (by simp only [Nat.add_sub_cancel] at hfuel; omega) h.2 n (by omega) h2

lemma checkBPairs_sound (L : List (ℕ × ℕ × ℕ)) (h : checkBPairs computeB L = true) :
    ∀ t ∈ L, ∀ n, t.1 ≤ n → n ≤ t.2.1 → (B n : ℝ) < lbR3 n := by
  induction L with
  | nil => intro _ ht; cases ht
  | cons hd tl ih =>
    rcases hd with ⟨a, c, s⟩
    unfold checkBPairs at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    intro t ht n h1 h2
    rcases List.mem_cons.mp ht with rfl | hmem
    · have hB_le : B n ≤ B c := B_monotone h2
      have hlb_le : lbR3 a ≤ lbR3 n := lbR3_monotone h1
      have hcoeff : getCoeffW WB computeB c = B c := computeB_spec h.1.1.1.2 h.1.1.2
      have hnat : B c * 100 * (a + 1) * Sscale < 22 * expLb512 s := by rw [← hcoeff]; exact h.1.2
      have hreal : (B c : ℝ) * 100 * ((a : ℝ) + 1) * (Sscale : ℝ) < 22 * (expLb512 s : ℝ) := by
        exact_mod_cast hnat
      have hexp := expLb512_spec h.1.1.1.1
      have hS : (0 : ℝ) < (Sscale : ℝ) := by unfold Sscale; norm_num
      have ha1 : (0 : ℝ) < (a : ℝ) + 1 := by positivity
      have hBc_lt : (B c : ℝ) < lbR3 a := by
        unfold lbR3
        have h1' : (B c : ℝ) < (22 / 100 : ℝ) / ((a : ℝ) + 1) * ((expLb512 s : ℝ) / (Sscale : ℝ)) := by
          have hdiv := div_lt_div_of_pos_right hreal (by positivity : (0 : ℝ) < 100 * ((a : ℝ) + 1) * (Sscale : ℝ))
          have hlhs : (B c : ℝ) * 100 * ((a : ℝ) + 1) * (Sscale : ℝ) / (100 * ((a : ℝ) + 1) * (Sscale : ℝ)) =
              (B c : ℝ) := by field_simp
          have hrhs : 22 * (expLb512 s : ℝ) / (100 * ((a : ℝ) + 1) * (Sscale : ℝ)) =
              (22 / 100 : ℝ) / ((a : ℝ) + 1) * ((expLb512 s : ℝ) / (Sscale : ℝ)) := by field_simp
          linarith
        have h2' := mul_le_mul_of_nonneg_left hexp (by positivity : (0 : ℝ) ≤ (22 / 100 : ℝ) / ((a : ℝ) + 1))
        linarith
      have hBn_le : (B n : ℝ) ≤ (B c : ℝ) := by exact_mod_cast hB_le
      linarith
    · exact ih h.2 t hmem n h1 h2

lemma checkRPairs_sound (L : List (ℕ × ℕ × ℕ)) (h : checkRPairs computeR3 L = true) :
    ∀ t ∈ L, ∀ n, t.1 ≤ n → n ≤ t.2.1 → lbR3 n ≤ (threeRegularCount n : ℝ) := by
  induction L with
  | nil => intro _ ht; cases ht
  | cons hd tl ih =>
    rcases hd with ⟨a, c, s⟩
    unfold checkRPairs at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    intro t ht n h1 h2
    rcases List.mem_cons.mp ht with rfl | hmem
    · have hR_le : threeRegularCount a ≤ threeRegularCount n := threeRegularCount_monotone h1
      have hlb_le : lbR3 n ≤ lbR3 c := lbR3_monotone h2
      have hcoeff : getCoeffW W3 computeR3 a = threeRegularCount a := computeR3_spec h.1.1.1.1
      have hnat : 22 * expUb128 s ≤ threeRegularCount a * 100 * (c + 1) * Sscale := by
        rw [← hcoeff]; exact h.1.2
      have hreal : 22 * (expUb128 s : ℝ) ≤ (threeRegularCount a : ℝ) * 100 * ((c : ℝ) + 1) * (Sscale : ℝ) := by
        exact_mod_cast hnat
      have hexp := expUb128_spec h.1.1.1.2 h.1.1.2
      have hS : (0 : ℝ) < (Sscale : ℝ) := by unfold Sscale; norm_num
      have hc1 : (0 : ℝ) < (c : ℝ) + 1 := by positivity
      have hlb_c : lbR3 c ≤ (threeRegularCount a : ℝ) := by
        unfold lbR3
        have h1' : (22 / 100 : ℝ) / ((c : ℝ) + 1) * ((expUb128 s : ℝ) / (Sscale : ℝ)) ≤
            (threeRegularCount a : ℝ) := by
          have hdiv := div_le_div_of_nonneg_right hreal (by positivity : (0 : ℝ) ≤ 100 * ((c : ℝ) + 1) * (Sscale : ℝ))
          have hrhs : (threeRegularCount a : ℝ) * 100 * ((c : ℝ) + 1) * (Sscale : ℝ) /
              (100 * ((c : ℝ) + 1) * (Sscale : ℝ)) = (threeRegularCount a : ℝ) := by field_simp
          have hlhs : 22 * (expUb128 s : ℝ) / (100 * ((c : ℝ) + 1) * (Sscale : ℝ)) =
              (22 / 100 : ℝ) / ((c : ℝ) + 1) * ((expUb128 s : ℝ) / (Sscale : ℝ)) := by field_simp
          linarith
        have h2' := mul_le_mul_of_nonneg_left hexp (by positivity : (0 : ℝ) ≤ (22 / 100 : ℝ) / ((c : ℝ) + 1))
        linarith
      have hRa_le : (threeRegularCount a : ℝ) ≤ (threeRegularCount n : ℝ) := by exact_mod_cast hR_le
      linarith
    · exact ih h.2 t hmem n h1 h2

lemma checkSmallRPairs_sound (L : List (ℕ × ℕ)) (h : checkSmallRPairs computeR3 L = true) :
    ∀ t ∈ L, lbR3 t.1 ≤ (threeRegularCount t.1 : ℝ) := by
  induction L with
  | nil => intro _ ht; cases ht
  | cons hd tl ih =>
    rcases hd with ⟨n, s⟩
    unfold checkSmallRPairs at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    intro t ht
    rcases List.mem_cons.mp ht with rfl | hmem
    · have hcoeff : getCoeffW W3 computeR3 n = threeRegularCount n := computeR3_spec h.1.1.1.1
      have hnat : 22 * expUb128 s ≤ threeRegularCount n * 100 * (n + 1) * Sscale := by
        rw [← hcoeff]; exact h.1.2
      have hreal : 22 * (expUb128 s : ℝ) ≤ (threeRegularCount n : ℝ) * 100 * ((n : ℝ) + 1) * (Sscale : ℝ) := by
        exact_mod_cast hnat
      have hexp := expUb128_spec h.1.1.1.2 h.1.1.2
      have hS : (0 : ℝ) < (Sscale : ℝ) := by unfold Sscale; norm_num
      have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      unfold lbR3
      have h1' : (22 / 100 : ℝ) / ((n : ℝ) + 1) * ((expUb128 s : ℝ) / (Sscale : ℝ)) ≤
          (threeRegularCount n : ℝ) := by
        have hdiv := div_le_div_of_nonneg_right hreal (by positivity : (0 : ℝ) ≤ 100 * ((n : ℝ) + 1) * (Sscale : ℝ))
        have hrhs : (threeRegularCount n : ℝ) * 100 * ((n : ℝ) + 1) * (Sscale : ℝ) /
            (100 * ((n : ℝ) + 1) * (Sscale : ℝ)) = (threeRegularCount n : ℝ) := by field_simp
        have hlhs : 22 * (expUb128 s : ℝ) / (100 * ((n : ℝ) + 1) * (Sscale : ℝ)) =
            (22 / 100 : ℝ) / ((n : ℝ) + 1) * ((expUb128 s : ℝ) / (Sscale : ℝ)) := by field_simp
        linarith
      have h2' := mul_le_mul_of_nonneg_left hexp (by positivity : (0 : ℝ) ≤ (22 / 100 : ℝ) / ((n : ℝ) + 1))
      linarith
    · exact ih h.2 t hmem

/-- Covering lemma for consecutive interval chains. -/
def isChain (lo hi : ℕ) : List (ℕ × ℕ × ℕ) → Bool
  | [] => lo == hi
  | (a, c, _) :: rest => (a == lo) && isChain c hi rest

lemma isChain_cover {lo hi : ℕ} {L : List (ℕ × ℕ × ℕ)} (hc : isChain lo hi L = true)
    {n : ℕ} (h1 : lo ≤ n) (h2 : n ≤ hi) (hne : L ≠ []) :
    ∃ t ∈ L, t.1 ≤ n ∧ n ≤ t.2.1 := by
  induction L generalizing lo with
  | nil => exact absurd rfl hne
  | cons hd tl ih =>
    rcases hd with ⟨a, c, s⟩
    unfold isChain at hc
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    rcases hc with ⟨rfl, htl⟩
    by_cases hnc : n ≤ c
    · exact ⟨(a, c, s), List.mem_cons_self .., h1, hnc⟩
    · cases tl with
      | nil =>
        unfold isChain at htl
        simp only [beq_iff_eq] at htl
        omega
      | cons hd' tl' =>
        rcases ih htl (by omega) (List.cons_ne_nil _ _) with ⟨t, ht, ht1, ht2⟩
        exact ⟨t, List.mem_cons_of_mem _ ht, ht1, ht2⟩

lemma bPairs_chain : isChain 1024 16000 bPairs = true := by decide
lemma rPairs_chain : isChain 20 1024 rPairs = true := by decide

lemma smallRPairs_cover {n : ℕ} (hn : n ≤ 20) : ∃ s, (n, s) ∈ smallRPairs := by
  have hmap : smallRPairs.map Prod.fst = List.range 21 := by decide
  have hmem : n ∈ smallRPairs.map Prod.fst := by rw [hmap, List.mem_range]; omega
  rcases List.mem_map.mp hmem with ⟨⟨n', s⟩, hs, heq⟩
  dsimp only at heq
  subst heq
  exact ⟨s, hs⟩

lemma lbR3_le_threeRegularCount_small {n : ℕ} (hn : n < 1024) :
    lbR3 n ≤ (threeRegularCount n : ℝ) := by
  have hall := checkAll_eq_true
  unfold checkAll at hall
  simp only [Bool.and_eq_true] at hall
  by_cases h20 : n ≤ 20
  · rcases smallRPairs_cover h20 with ⟨s, hs⟩
    exact checkSmallRPairs_sound smallRPairs hall.1.1.2 (n, s) hs
  · rcases isChain_cover rPairs_chain (by omega : 20 ≤ n) (by omega : n ≤ 1024) (by decide) with
      ⟨t, ht, ht1, ht2⟩
    exact checkRPairs_sound rPairs hall.1.2 t ht n ht1 ht2

/-- Full lower bound `lbR3 n ≤ threeRegularCount n` for all `n : ℕ`. -/
lemma lbR3_le_threeRegularCount (n : ℕ) : lbR3 n ≤ (threeRegularCount n : ℝ) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < 1024
    · exact lbR3_le_threeRegularCount_small hn
    · exact threeRegularCount_ge_lbR3_step (by omega) ih

lemma B_lt_threeRegularCount_small {n : ℕ} (h4 : 4 ≤ n) (hn : n < 1024) :
    B n < threeRegularCount n := by
  have hall := checkAll_eq_true
  unfold checkAll at hall
  simp only [Bool.and_eq_true] at hall
  have hlt := checkSmallRange_sound (by norm_num : 1 ≤ 11) (by norm_num : 1023 - 4 < 2 ^ (11 - 1)) hall.1.1.1 n h4 (by omega)
  rw [computeB_spec (by omega) (by omega), computeR3_spec (by omega)] at hlt
  exact hlt

lemma B_lt_lbR3_mid {n : ℕ} (h1 : 1024 ≤ n) (h2 : n < 16000) : (B n : ℝ) < lbR3 n := by
  have hall := checkAll_eq_true
  unfold checkAll at hall
  simp only [Bool.and_eq_true] at hall
  rcases isChain_cover bPairs_chain h1 (by omega : n ≤ 16000) (by decide) with ⟨t, ht, ht1, ht2⟩
  exact checkBPairs_sound bPairs hall.2 t ht n ht1 ht2

end FiniteVerification

end OMA.P_oeis_a350636

theorem OMA.solution : type_of% @OMA.S_oeis_a350636.main := by
  intro n hn
  have hB := OMA.P_oeis_a350636.basisCount_le_B n
  by_cases h1 : n < 1024
  · exact lt_of_le_of_lt hB (OMA.P_oeis_a350636.B_lt_threeRegularCount_small (by omega) h1)
  · have hlt_real : (OMA.P_oeis_a350636.B n : ℝ) < (OMA.S_oeis_a350636.threeRegularCount n : ℝ) := by
      have hlb := OMA.P_oeis_a350636.lbR3_le_threeRegularCount n
      by_cases h2 : n < 16000
      · exact lt_of_lt_of_le (OMA.P_oeis_a350636.B_lt_lbR3_mid (by omega) h2) hlb
      · exact lt_of_lt_of_le (OMA.P_oeis_a350636.B_lt_lbR3_of_ge (by omega)) hlb
    have hlt : OMA.P_oeis_a350636.B n < OMA.S_oeis_a350636.threeRegularCount n := by
      exact_mod_cast hlt_real
    exact lt_of_le_of_lt hB hlt
