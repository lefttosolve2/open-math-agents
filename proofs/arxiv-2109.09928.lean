import OMAStatements.S_arxiv_2109_09928
import Mathlib

/-!
# Proof of the Guttmann-Kotesovec recurrence for 201-avoiding ascent sequences

We prove `OMA.S_arxiv_2109_09928.main`, establishing the initial values and the 5th-order
polynomial-coefficient recurrence for the number `countAvoiders n` of 201-avoiding ascent
sequences of length `n` (conjectured by Guttmann and Kotesovec in arXiv:2109.09928).

## Proof overview

1. **Generating tree and two-catalytic functional equations.** For every nonempty 201-avoiding
   ascent sequence `w`, the set of allowed next values contains both the last entry `last(w)` and
   the maximum entry `max(w)`, with no allowed values strictly between them. Tracking the number
   `a(w)` of allowed values below `last(w)`, the number `c(w)` of allowed values above `max(w)`,
   and the bit `b(w) = (last(w) < max(w))` yields a closed 2x2 linear system of functional
   equations for the trivariate generating functions `F0(x; u, v)` and `F1(x; u, v)`.
2. **Kernel decoupling and invariant method.** Eliminating `F0, F1` gives a bidegree-(2,2) kernel
   `K(x; u, v)` whose Vieta group is the dihedral group of order 14. The inhomogeneous term
   decouples modulo `K`, and a canonical rational invariant `J(x; v) = I(x; u)` cancels all poles
   of the resulting quadratic combination `Phi(x; v)`. Evaluating at a finite Vieta pair
   `(u1(x, v), v1(x, v))` with `v1(0, v) = v / (v - 1)` forces `Phi(x; v)` to be independent of `v`.
3. **Cubic parameterization and linear ODE.** Differentiating the quadratic equation for `W(x; v)`
   at the two conjugate critical points `v_+(sqrt x), v_-(sqrt x)` of `x J(x; v)` near `v = 1`
   expresses the ordinary generating function `A(x)` rationally in terms of the unique power series
   root `r(x) = 1 - 5x + ...` of the cubic
   `r^3 - (1 - 5x + 5x^2) r^2 + 4 x^2 (1 - 3x + 2x^2) r - 4 x^4 (1 - x)^2 = 0`.
   Differentiating this cubic twice yields an explicit second-order linear ODE for `A(x)`, whose
   coefficient extraction is the target 5th-order recurrence.
-/

namespace OMA.P_arxiv_2109_09928

open Classical
open OMA.S_arxiv_2109_09928

section Combinatorics

/-- The finite set of 201-avoiding ascent sequences of length `n`. -/
noncomputable def avSet (n : ℕ) : Finset (Fin n → Fin (n + 1)) :=
  Finset.univ.filter (fun w => IsAscentSequence w ∧ Avoids201 w)

lemma countAvoiders_eq_card (n : ℕ) : countAvoiders n = ((avSet n).card : ℤ) := by
  unfold countAvoiders avSet
  congr 1
  have h : {w : Fin n → Fin (n + 1) | IsAscentSequence w ∧ Avoids201 w} =
      ((Finset.univ.filter (fun w : Fin n → Fin (n + 1) =>
        IsAscentSequence w ∧ Avoids201 w) : Finset _) : Set _) := by
    ext w; simp
  rw [h, Set.ncard_coe_finset]

lemma countAvoiders_zero : countAvoiders 0 = 1 := by
  rw [countAvoiders_eq_card]
  have h : avSet 0 = Finset.univ := by
    ext w
    simp only [avSet, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  rw [h, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
  norm_num

/-- Total number of strict ascents in a sequence `w : Fin n → Fin (n + 1)`. -/
noncomputable def totalAscents {n : ℕ} (w : Fin n → Fin (n + 1)) : ℕ :=
  ({j : ℕ | ∃ h : j + 1 < n, w ⟨j, by omega⟩ < w ⟨j + 1, by omega⟩}).ncard

lemma totalAscents_le {n : ℕ} (w : Fin n → Fin (n + 1)) :
    totalAscents w ≤ n - 1 := by
  unfold totalAscents
  have hsub : {j : ℕ | ∃ h : j + 1 < n, w ⟨j, by omega⟩ < w ⟨j + 1, by omega⟩} ⊆
      (Finset.range (n - 1) : Set ℕ) := by
    intro j ⟨h, _⟩
    simp only [Finset.mem_coe, Finset.mem_range]
    omega
  calc ({j : ℕ | ∃ h : j + 1 < n, w ⟨j, by omega⟩ < w ⟨j + 1, by omega⟩}).ncard
      ≤ ((Finset.range (n - 1) : Finset ℕ) : Set ℕ).ncard :=
        Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = n - 1 := by rw [Set.ncard_coe_finset, Finset.card_range]

lemma prefixAscents_le {n : ℕ} (w : Fin n → Fin (n + 1)) (i : Fin n) :
    prefixAscents w i ≤ i.val - 1 := by
  unfold prefixAscents
  have hsub : {j : ℕ | ∃ h : j + 1 < i.val, w ⟨j, by omega⟩ < w ⟨j + 1, by omega⟩} ⊆
      (Finset.range (i.val - 1) : Set ℕ) := by
    intro j ⟨h, _⟩
    simp only [Finset.mem_coe, Finset.mem_range]
    omega
  calc ({j : ℕ | ∃ h : j + 1 < i.val, w ⟨j, by omega⟩ < w ⟨j + 1, by omega⟩}).ncard
      ≤ ((Finset.range (i.val - 1) : Finset ℕ) : Set ℕ).ncard :=
        Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = i.val - 1 := by rw [Set.ncard_coe_finset, Finset.card_range]

lemma prefixAscents_le_totalAscents {n : ℕ} (w : Fin n → Fin (n + 1)) (i : Fin n) :
    prefixAscents w i ≤ totalAscents w := by
  unfold prefixAscents totalAscents
  have hsub : {j : ℕ | ∃ h : j + 1 < i.val, w ⟨j, by omega⟩ < w ⟨j + 1, by omega⟩} ⊆
      {j : ℕ | ∃ h : j + 1 < n, w ⟨j, by omega⟩ < w ⟨j + 1, by omega⟩} := by
    intro j ⟨h, hlt⟩
    exact ⟨by omega, hlt⟩
  have hfin : {j : ℕ | ∃ h : j + 1 < n, w ⟨j, by omega⟩ < w ⟨j + 1, by omega⟩}.Finite := by
    apply (Finset.finite_toSet (Finset.range n)).subset
    intro j ⟨h, _⟩
    simp only [Finset.mem_coe, Finset.mem_range]
    omega
  exact Set.ncard_le_ncard hsub hfin

lemma isAscentSequence_val_le {n : ℕ} {w : Fin n → Fin (n + 1)}
    (hw : IsAscentSequence w) (i : Fin n) : (w i).val ≤ i.val := by
  have hi := hw i
  split_ifs at hi with h0
  · omega
  · have hle := prefixAscents_le w i
    omega

lemma isAscentSequence_val_le_totalAscents {n : ℕ} {w : Fin n → Fin (n + 1)}
    (hw : IsAscentSequence w) (i : Fin n) : (w i).val ≤ totalAscents w + 1 := by
  have hi := hw i
  split_ifs at hi with h0
  · omega
  · have hle := prefixAscents_le_totalAscents w i
    omega

/-- Extend a sequence `w : Fin n → Fin (n + 1)` by appending `v` (with `v < n + 2`). -/
def snocSeq {n : ℕ} (w : Fin n → Fin (n + 1)) (v : ℕ) (hv : v < n + 2) :
    Fin (n + 1) → Fin (n + 2) :=
  fun i => if h : i.val < n then ⟨(w ⟨i.val, h⟩).val, by have := (w ⟨i.val, h⟩).isLt; omega⟩
           else ⟨v, hv⟩

lemma prefixAscents_snocSeq_lt {n : ℕ} (w : Fin n → Fin (n + 1)) (v : ℕ) (hv : v < n + 2)
    (i : Fin (n + 1)) (hi : i.val < n) :
    prefixAscents (snocSeq w v hv) i = prefixAscents w ⟨i.val, hi⟩ := by
  unfold prefixAscents
  congr 1
  ext j
  simp only [Set.mem_ofPred_eq, snocSeq]
  constructor
  · rintro ⟨h, hlt⟩
    refine ⟨h, ?_⟩
    have h1 : j < n := by omega
    have h2 : j + 1 < n := by omega
    simp only [h1, h2, ↓reduceDIte, Fin.mk_lt_mk] at hlt
    exact hlt
  · rintro ⟨h, hlt⟩
    refine ⟨h, ?_⟩
    have h1 : j < n := by omega
    have h2 : j + 1 < n := by omega
    simp only [h1, h2, ↓reduceDIte, Fin.mk_lt_mk]
    exact hlt

lemma prefixAscents_snocSeq_last {n : ℕ} (w : Fin n → Fin (n + 1)) (v : ℕ) (hv : v < n + 2) :
    prefixAscents (snocSeq w v hv) ⟨n, Nat.lt_succ_self n⟩ = totalAscents w := by
  unfold prefixAscents totalAscents
  congr 1
  ext j
  simp only [Set.mem_ofPred_eq, snocSeq]
  constructor
  · rintro ⟨h, hlt⟩
    refine ⟨h, ?_⟩
    have h1 : j < n := by omega
    simp only [h1, h, ↓reduceDIte, Fin.mk_lt_mk] at hlt
    exact hlt
  · rintro ⟨h, hlt⟩
    refine ⟨h, ?_⟩
    have h1 : j < n := by omega
    simp only [h1, h, ↓reduceDIte, Fin.mk_lt_mk]
    exact hlt

/-- The set of allowed values to append to a sequence `w : Fin n → Fin (n + 1)`. -/
noncomputable def allowedSet {n : ℕ} (w : Fin n → Fin (n + 1)) : Finset ℕ :=
  (Finset.range (totalAscents w + 2)).filter
    (fun v => ∀ i j : Fin n, i < j → ¬((w j).val < v ∧ v < (w i).val))

lemma mem_allowedSet_lt {n : ℕ} (w : Fin n → Fin (n + 1)) (hn : 0 < n) {v : ℕ}
    (hv : v ∈ allowedSet w) : v < n + 2 := by
  simp only [allowedSet, Finset.mem_filter, Finset.mem_range] at hv
  have := totalAscents_le w
  omega

lemma snocSeq_mem_avSet {n : ℕ} (hn : 0 < n) (w : Fin n → Fin (n + 1))
    (hw : w ∈ avSet n) (v : ℕ) (hv : v ∈ allowedSet w) :
    snocSeq w v (mem_allowedSet_lt w hn hv) ∈ avSet (n + 1) := by
  simp only [avSet, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
  simp only [allowedSet, Finset.mem_filter, Finset.mem_range] at hv
  refine ⟨?_, ?_⟩
  · intro i
    by_cases hi : i.val < n
    · rw [prefixAscents_snocSeq_lt w v _ i hi]
      have hwi := hw.1 ⟨i.val, hi⟩
      simp only [snocSeq, hi, ↓reduceDIte]
      exact hwi
    · have hin : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (by dsimp; omega)
      subst hin
      rw [prefixAscents_snocSeq_last]
      have hn0 : n ≠ 0 := by omega
      simp only [hn0, ↓reduceIte, snocSeq, lt_self_iff_false, ↓reduceDIte]
      omega
  · intro i j k hij hjk
    by_cases hk : k.val < n
    · have hi : i.val < n := by omega
      have hj : j.val < n := by omega
      simp only [snocSeq, hi, hj, hk, ↓reduceDIte, Fin.mk_lt_mk]
      exact hw.2 ⟨i.val, hi⟩ ⟨j.val, hj⟩ ⟨k.val, hk⟩ hij hjk
    · have hi : i.val < n := by omega
      have hj : j.val < n := by omega
      simp only [snocSeq, hi, hj, hk, ↓reduceDIte, Fin.mk_lt_mk]
      exact hv.2 ⟨i.val, hi⟩ ⟨j.val, hj⟩ hij

/-- Last entry of a nonempty sequence. -/
def wLast {n : ℕ} (hn : 0 < n) (w : Fin n → Fin (n + 1)) : ℕ :=
  (w ⟨n - 1, by omega⟩).val

/-- Maximum entry of a nonempty sequence. -/
def wMax {n : ℕ} (hn : 0 < n) (w : Fin n → Fin (n + 1)) : ℕ :=
  (Finset.univ.image (fun i : Fin n => (w i).val)).max'
    (Finset.image_nonempty.mpr ⟨⟨0, hn⟩, Finset.mem_univ _⟩)

lemma le_wMax {n : ℕ} (hn : 0 < n) (w : Fin n → Fin (n + 1)) (i : Fin n) :
    (w i).val ≤ wMax hn w := by
  unfold wMax
  exact Finset.le_max' _ _ (Finset.mem_image_of_mem (fun j : Fin n => (w j).val) (Finset.mem_univ i))

lemma exists_eq_wMax {n : ℕ} (hn : 0 < n) (w : Fin n → Fin (n + 1)) :
    ∃ i : Fin n, (w i).val = wMax hn w := by
  have hmem : wMax hn w ∈ Finset.univ.image (fun i : Fin n => (w i).val) :=
    Finset.max'_mem _ _
  rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩
  exact ⟨i, hi⟩

lemma wLast_le_wMax {n : ℕ} (hn : 0 < n) (w : Fin n → Fin (n + 1)) :
    wLast hn w ≤ wMax hn w :=
  le_wMax hn w ⟨n - 1, by omega⟩

lemma wMax_le_totalAscents_add_one {n : ℕ} (hn : 0 < n) {w : Fin n → Fin (n + 1)}
    (hw : IsAscentSequence w) : wMax hn w ≤ totalAscents w + 1 := by
  rcases exists_eq_wMax hn w with ⟨i, hi⟩
  rw [← hi]
  exact isAscentSequence_val_le_totalAscents hw i

lemma wLast_mem_allowedSet {n : ℕ} (hn : 0 < n) {w : Fin n → Fin (n + 1)}
    (hw : w ∈ avSet n) : wLast hn w ∈ allowedSet w := by
  simp only [avSet, Finset.mem_filter, Finset.mem_univ, true_and] at hw
  simp only [allowedSet, Finset.mem_filter, Finset.mem_range]
  refine ⟨by have := isAscentSequence_val_le_totalAscents hw.1 ⟨n - 1, by omega⟩; unfold wLast; omega, ?_⟩
  intro i j hij ⟨h1, h2⟩
  by_cases hj : j.val < n - 1
  · exact hw.2 i j ⟨n - 1, by omega⟩ hij hj ⟨h1, h2⟩
  · have hjeq : j = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hjeq] at h1
    unfold wLast at h1
    omega

lemma wMax_mem_allowedSet {n : ℕ} (hn : 0 < n) {w : Fin n → Fin (n + 1)}
    (hw : w ∈ avSet n) : wMax hn w ∈ allowedSet w := by
  simp only [avSet, Finset.mem_filter, Finset.mem_univ, true_and] at hw
  simp only [allowedSet, Finset.mem_filter, Finset.mem_range]
  refine ⟨by have := wMax_le_totalAscents_add_one hn hw.1; omega, ?_⟩
  intro i j _ ⟨_, h2⟩
  have := le_wMax hn w i
  omega

lemma gt_wMax_mem_allowedSet {n : ℕ} (hn : 0 < n) (w : Fin n → Fin (n + 1))
    {v : ℕ} (hgt : wMax hn w < v) (hlt : v < totalAscents w + 2) :
    v ∈ allowedSet w := by
  simp only [allowedSet, Finset.mem_filter, Finset.mem_range]
  refine ⟨hlt, ?_⟩
  intro i _ _ ⟨_, h2⟩
  have := le_wMax hn w i
  omega

lemma not_mem_allowedSet_between {n : ℕ} (hn : 0 < n) (w : Fin n → Fin (n + 1))
    {v : ℕ} (h1 : wLast hn w < v) (h2 : v < wMax hn w) :
    v ∉ allowedSet w := by
  simp only [allowedSet, Finset.mem_filter, Finset.mem_range, not_and, not_forall, not_not]
  intro _
  rcases exists_eq_wMax hn w with ⟨i, hi⟩
  refine ⟨i, ⟨n - 1, by omega⟩, ?_, ?_, ?_⟩
  · show i.val < n - 1
    by_contra hge
    have hieq : i = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hieq] at hi
    unfold wLast at h1
    omega
  · exact h1
  · rw [hi]; exact h2

lemma totalAscents_snocSeq {n : ℕ} (hn : 0 < n) (w : Fin n → Fin (n + 1))
    (v : ℕ) (hv : v < n + 2) :
    totalAscents (snocSeq w v hv) = totalAscents w + (if wLast hn w < v then 1 else 0) := by
  unfold totalAscents
  set S1 := {j : ℕ | ∃ h : j + 1 < n, w ⟨j, by omega⟩ < w ⟨j + 1, by omega⟩}
  set S2 := {j : ℕ | ∃ h : j + 1 < n + 1,
    snocSeq w v hv ⟨j, by omega⟩ < snocSeq w v hv ⟨j + 1, by omega⟩}
  have hfin1 : S1.Finite := by
    apply (Finset.finite_toSet (Finset.range n)).subset
    intro j ⟨h, _⟩; simp only [Finset.mem_coe, Finset.mem_range]; omega
  have hnotmem : n - 1 ∉ S1 := by
    intro ⟨h, _⟩; omega
  split_ifs with hlt
  · have hS2 : S2 = insert (n - 1) S1 := by
      ext j
      simp only [S2, S1, Set.mem_ofPred_eq, Set.mem_insert_iff, snocSeq]
      constructor
      · rintro ⟨h, hj⟩
        by_cases hjn : j + 1 < n
        · right
          have h1 : j < n := by omega
          simp only [h1, hjn, ↓reduceDIte, Fin.mk_lt_mk] at hj
          exact ⟨hjn, hj⟩
        · left; omega
      · rintro (rfl | ⟨h, hj⟩)
        · refine ⟨by omega, ?_⟩
          have h1 : n - 1 < n := by omega
          have h2 : ¬ (n - 1 + 1 < n) := by omega
          simp only [h1, h2, ↓reduceDIte, Fin.mk_lt_mk]
          exact hlt
        · refine ⟨by omega, ?_⟩
          have h1 : j < n := by omega
          simp only [h1, h, ↓reduceDIte, Fin.mk_lt_mk]
          exact hj
    rw [hS2, Set.ncard_insert_of_notMem hnotmem hfin1]
  · have hS2 : S2 = S1 := by
      ext j
      simp only [S2, S1, Set.mem_ofPred_eq, snocSeq]
      constructor
      · rintro ⟨h, hj⟩
        by_cases hjn : j + 1 < n
        · have h1 : j < n := by omega
          simp only [h1, hjn, ↓reduceDIte, Fin.mk_lt_mk] at hj
          exact ⟨hjn, hj⟩
        · have hjeq : j = n - 1 := by omega
          subst hjeq
          have h1 : n - 1 < n := by omega
          have h2 : ¬ (n - 1 + 1 < n) := by omega
          simp only [h1, h2, ↓reduceDIte, Fin.mk_lt_mk] at hj
          exact absurd hj hlt
      · rintro ⟨h, hj⟩
        refine ⟨by omega, ?_⟩
        have h1 : j < n := by omega
        simp only [h1, h, ↓reduceDIte, Fin.mk_lt_mk]
        exact hj
    rw [hS2, add_zero]

lemma wLast_snocSeq {n : ℕ} (w : Fin n → Fin (n + 1)) (v : ℕ) (hv : v < n + 2) :
    wLast (Nat.succ_pos n) (snocSeq w v hv) = v := by
  simp [wLast, snocSeq]

lemma wMax_snocSeq {n : ℕ} (hn : 0 < n) (w : Fin n → Fin (n + 1)) (v : ℕ) (hv : v < n + 2) :
    wMax (Nat.succ_pos n) (snocSeq w v hv) = max (wMax hn w) v := by
  apply le_antisymm
  · rcases exists_eq_wMax (Nat.succ_pos n) (snocSeq w v hv) with ⟨i, hi⟩
    rw [← hi]
    by_cases h : i.val < n
    · simp only [snocSeq, h, ↓reduceDIte]
      exact le_max_of_le_left (le_wMax hn w ⟨i.val, h⟩)
    · simp only [snocSeq, h, ↓reduceDIte]
      exact le_max_right _ _
  · apply max_le
    · rcases exists_eq_wMax hn w with ⟨i, hi⟩
      rw [← hi]
      have h := le_wMax (Nat.succ_pos n) (snocSeq w v hv) ⟨i.val, by omega⟩
      simp only [snocSeq, i.isLt, ↓reduceDIte] at h
      exact h
    · have h := le_wMax (Nat.succ_pos n) (snocSeq w v hv) ⟨n, Nat.lt_succ_self n⟩
      simp only [snocSeq, lt_self_iff_false, ↓reduceDIte] at h
      exact h

/-- State parameters `(a, c, b)` of a nonempty sequence `w`. -/
noncomputable def stateA {n : ℕ} (hn : 0 < n) (w : Fin n → Fin (n + 1)) : ℕ :=
  ((allowedSet w).filter (· < wLast hn w)).card

noncomputable def stateC {n : ℕ} (hn : 0 < n) (w : Fin n → Fin (n + 1)) : ℕ :=
  ((allowedSet w).filter (wMax hn w < ·)).card

def stateB {n : ℕ} (hn : 0 < n) (w : Fin n → Fin (n + 1)) : Bool :=
  decide (wLast hn w < wMax hn w)

lemma stateC_eq {n : ℕ} (hn : 0 < n) {w : Fin n → Fin (n + 1)} (hw : IsAscentSequence w) :
    stateC hn w = totalAscents w + 1 - wMax hn w := by
  unfold stateC
  have hset : (allowedSet w).filter (wMax hn w < ·) =
      Finset.Ioc (wMax hn w) (totalAscents w + 1) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_Ioc]
    constructor
    · rintro ⟨hv, hgt⟩
      simp only [allowedSet, Finset.mem_filter, Finset.mem_range] at hv
      exact ⟨hgt, by omega⟩
    · rintro ⟨hgt, hle⟩
      exact ⟨gt_wMax_mem_allowedSet hn w hgt (by omega), hgt⟩
  rw [hset, Nat.card_Ioc]

lemma allowedSet_snocSeq_le {n : ℕ} (hn : 0 < n) (w : Fin n → Fin (n + 1))
    (v : ℕ) (hv : v < n + 2) (hle : v ≤ wLast hn w) :
    allowedSet (snocSeq w v hv) =
      (allowedSet w).filter (fun y => ¬(v < y ∧ y < wMax hn w)) := by
  ext y
  have hnotlt : ¬ (wLast hn w < v) := by omega
  simp only [allowedSet, totalAscents_snocSeq hn w v hv, hnotlt, ↓reduceIte, add_zero,
    Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hy, hall⟩
    refine ⟨⟨hy, ?_⟩, ?_⟩
    · intro i j hij
      have h := hall ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ hij
      simp only [snocSeq, i.isLt, j.isLt, ↓reduceDIte] at h
      exact h
    · rintro ⟨h1, h2⟩
      rcases exists_eq_wMax hn w with ⟨i, hi⟩
      have h := hall ⟨i.val, by omega⟩ ⟨n, Nat.lt_succ_self n⟩ (by show i.val < n; exact i.isLt)
      simp only [snocSeq, i.isLt, lt_self_iff_false, ↓reduceDIte] at h
      rw [hi] at h
      exact h ⟨h1, h2⟩
  · rintro ⟨⟨hy, hall⟩, hnotbet⟩
    refine ⟨hy, ?_⟩
    intro i j hij
    by_cases hj : j.val < n
    · have hi : i.val < n := by omega
      simp only [snocSeq, hi, hj, ↓reduceDIte]
      exact hall ⟨i.val, hi⟩ ⟨j.val, hj⟩ hij
    · have hi : i.val < n := by omega
      simp only [snocSeq, hi, hj, ↓reduceDIte]
      rintro ⟨h1, h2⟩
      have hleM := le_wMax hn w ⟨i.val, hi⟩
      exact hnotbet ⟨h1, by omega⟩

lemma allowedSet_snocSeq_gt {n : ℕ} (hn : 0 < n) {w : Fin n → Fin (n + 1)}
    (hw : IsAscentSequence w) (v : ℕ) (hv : v < n + 2)
    (hgt : wLast hn w < v) (hgeM : wMax hn w ≤ v) :
    allowedSet (snocSeq w v hv) = insert (totalAscents w + 2) (allowedSet w) := by
  ext y
  simp only [allowedSet, totalAscents_snocSeq hn w v hv, hgt, ↓reduceIte,
    Finset.mem_insert, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hy, hall⟩
    by_cases hyeq : y = totalAscents w + 2
    · left; exact hyeq
    · right
      refine ⟨by omega, ?_⟩
      intro i j hij
      have h := hall ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ hij
      simp only [snocSeq, i.isLt, j.isLt, ↓reduceDIte] at h
      exact h
  · rintro (rfl | ⟨hy, hall⟩)
    · refine ⟨by omega, ?_⟩
      intro i j hij ⟨_, h2⟩
      by_cases hi : i.val < n
      · simp only [snocSeq, hi, ↓reduceDIte] at h2
        have hle1 := isAscentSequence_val_le_totalAscents hw ⟨i.val, hi⟩
        omega
      · omega
    · refine ⟨by omega, ?_⟩
      intro i j hij
      by_cases hj : j.val < n
      · have hi : i.val < n := by omega
        simp only [snocSeq, hi, hj, ↓reduceDIte]
        exact hall ⟨i.val, hi⟩ ⟨j.val, hj⟩ hij
      · have hi : i.val < n := by omega
        simp only [snocSeq, hi, hj, ↓reduceDIte]
        rintro ⟨h1, h2⟩
        have hleM := le_wMax hn w ⟨i.val, hi⟩
        omega

/-- Sum of `f (card of elements < x in S)` over `x ∈ S` equals `∑ j ∈ range S.card, f j`. -/
lemma sum_rank_finset {R : Type*} [AddCommMonoid R] (S : Finset ℕ) (f : ℕ → R) :
    ∑ x ∈ S, f (S.filter (· < x)).card = ∑ j ∈ Finset.range S.card, f j := by
  let e := S.orderEmbOfFin rfl
  let iso := S.orderIsoOfFin rfl
  have he_eq : ∀ j, e j = (iso j).val := fun _ => rfl
  have hbij : ∑ x ∈ S, f (S.filter (· < x)).card =
      ∑ j : Fin S.card, f (S.filter (· < e j)).card := by
    refine Finset.sum_bij' (fun x hx => iso.symm ⟨x, hx⟩)
      (fun j _ => e j) ?_ ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro j _; exact (iso j).2
    · intro x hx
      rw [he_eq]
      exact congrArg Subtype.val (iso.apply_symm_apply ⟨x, hx⟩)
    · intro j _
      exact iso.symm_apply_apply j
    · intro x hx
      have hxeq : x = e (iso.symm ⟨x, hx⟩) := by
        rw [he_eq]
        exact (congrArg Subtype.val (iso.apply_symm_apply ⟨x, hx⟩)).symm
      rw [← hxeq]
  rw [hbij, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  have hcard : (S.filter (· < e j)).card = (Finset.univ.filter (fun k : Fin S.card => k < j)).card := by
    refine Finset.card_bij (fun x hx => iso.symm ⟨x, (Finset.mem_filter.mp hx).1⟩) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      have he : e (iso.symm ⟨x, hx.1⟩) = x := by
        rw [he_eq]; exact congrArg Subtype.val (iso.apply_symm_apply ⟨x, hx.1⟩)
      exact (e.lt_iff_lt).mp (by rw [he]; exact hx.2)
    · intro x1 hx1 x2 hx2 h
      have h1 := congrArg iso h
      simp only [OrderIso.apply_symm_apply, Subtype.mk.injEq] at h1
      exact h1
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      refine ⟨e k, Finset.mem_filter.mpr ⟨(iso k).2, e.strictMono hk⟩, ?_⟩
      exact iso.symm_apply_apply k
  rw [hcard]
  have hfin : (Finset.univ.filter (fun k : Fin S.card => k < j)).card = j.val := by
    have hbij2 : (Finset.univ.filter (fun k : Fin S.card => k < j)).card = (Finset.range j.val).card :=
      Finset.card_bij (fun k _ => k.val)
        (fun k hk => Finset.mem_range.mpr (Finset.mem_filter.mp hk).2)
        (fun _ _ _ _ h => Fin.ext h)
        (fun m hm => ⟨⟨m, lt_trans (Finset.mem_range.mp hm) j.isLt⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩)
    rw [hbij2, Finset.card_range]
  exact hfin

/-- Bijection for summing over `avSet (n + 1)` by peeling off the last element. -/
lemma sum_avSet_succ {R : Type*} [AddCommMonoid R] {n : ℕ} (hn : 0 < n)
    (g : (Fin (n + 1) → Fin (n + 2)) → R) :
    ∑ w' ∈ avSet (n + 1), g w' =
      ∑ w ∈ avSet n, ∑ v ∈ (allowedSet w).attach,
        g (snocSeq w v.1 (mem_allowedSet_lt w hn v.2)) := by
  have hsigma :
      ∑ w ∈ avSet n, ∑ v ∈ (allowedSet w).attach,
        g (snocSeq w v.1 (mem_allowedSet_lt w hn v.2)) =
      ∑ p ∈ (avSet n).sigma (fun w => (allowedSet w).attach),
        g (snocSeq p.1 p.2.1 (mem_allowedSet_lt p.1 hn p.2.2)) := by
    rw [Finset.sum_sigma]
  rw [hsigma]
  symm
  refine Finset.sum_bij
    (fun p _ => snocSeq p.1 p.2.1 (mem_allowedSet_lt p.1 hn p.2.2)) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_sigma] at hp
    exact snocSeq_mem_avSet hn p.1 hp.1 p.2.1 p.2.2
  · intro p1 _ p2 _ heq
    have h1 : p1.1 = p2.1 := by
      ext i
      have h := congrFun heq ⟨i.val, by omega⟩
      simp only [snocSeq, i.isLt, ↓reduceDIte, Fin.mk.injEq] at h
      exact h
    have h2 : p1.2.1 = p2.2.1 := by
      have h := congrFun heq ⟨n, Nat.lt_succ_self n⟩
      simp only [snocSeq, lt_self_iff_false, ↓reduceDIte, Fin.mk.injEq] at h
      exact h
    cases p1 with | mk w1 v1 =>
    cases p2 with | mk w2 v2 =>
    dsimp at h1 h2
    subst h1
    congr 1
    exact Subtype.ext h2
  · intro w' hw'
    simp only [avSet, Finset.mem_filter, Finset.mem_univ, true_and] at hw'
    let w : Fin n → Fin (n + 1) := fun i =>
      ⟨(w' ⟨i.val, by omega⟩).val, by
        have := isAscentSequence_val_le hw'.1 ⟨i.val, by omega⟩
        omega⟩
    have hw_mem : w ∈ avSet n := by
      simp only [avSet, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, ?_⟩
      · intro i
        have hi := hw'.1 ⟨i.val, by omega⟩
        have hpa : prefixAscents w i = prefixAscents w' ⟨i.val, by omega⟩ := rfl
        rw [hpa]
        exact hi
      · intro i j k hij hjk
        exact hw'.2 ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ ⟨k.val, by omega⟩ hij hjk
    let v : ℕ := (w' ⟨n, Nat.lt_succ_self n⟩).val
    have hv_mem : v ∈ allowedSet w := by
      simp only [allowedSet, Finset.mem_filter, Finset.mem_range]
      refine ⟨?_, ?_⟩
      · have hlast := hw'.1 ⟨n, Nat.lt_succ_self n⟩
        have hn0 : n ≠ 0 := by omega
        simp only [hn0, ↓reduceIte] at hlast
        have hpa : prefixAscents w' ⟨n, Nat.lt_succ_self n⟩ = totalAscents w := rfl
        rw [hpa] at hlast
        change (w' ⟨n, Nat.lt_succ_self n⟩).val < totalAscents w + 2
        omega
      · intro i j hij
        exact hw'.2 ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ ⟨n, Nat.lt_succ_self n⟩
          hij (by show j.val < n; exact j.isLt)
    refine ⟨⟨w, ⟨v, hv_mem⟩⟩, Finset.mem_sigma.mpr ⟨hw_mem, Finset.mem_attach _ _⟩, ?_⟩
    ext i
    by_cases hi : i.val < n
    · simp [snocSeq, w, hi]
    · have hin : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (by dsimp; omega)
      subst hin
      simp [snocSeq, v]
  · intro _ _; rfl

/-- Polynomial ring in two catalytic variables `u = X 0` and `v = X 1`. -/
abbrev Poly2 := MvPolynomial (Fin 2) ℚ

noncomputable def uVar : Poly2 := MvPolynomial.X 0
noncomputable def vVar : Poly2 := MvPolynomial.X 1

/-- Trivariate generating polynomial coefficients `F0_n` (for `b = false`) and `F1_n` (`b = true`). -/
noncomputable def F0_n : ℕ → Poly2
  | 0 => 0
  | n + 1 => ∑ w ∈ avSet (n + 1),
      if stateB (Nat.succ_pos n) w = false then
        uVar ^ stateA (Nat.succ_pos n) w * vVar ^ stateC (Nat.succ_pos n) w
      else 0

noncomputable def F1_n : ℕ → Poly2
  | 0 => 0
  | n + 1 => ∑ w ∈ avSet (n + 1),
      if stateB (Nat.succ_pos n) w = true then
        uVar ^ stateA (Nat.succ_pos n) w * vVar ^ stateC (Nat.succ_pos n) w
      else 0

lemma F0_n_one : F0_n 1 = vVar := by
  dsimp only [F0_n]
  have h1 : avSet 1 = {fun _ => 0} := by
    ext w
    simp only [avSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro ⟨ha, _⟩
      ext i
      have hi : i = 0 := Fin.eq_zero i
      subst hi
      have h0 := ha 0
      simp only [Fin.val_zero, ↓reduceIte] at h0
      exact h0
    · rintro rfl
      refine ⟨?_, ?_⟩
      · intro i; simp [Fin.eq_zero i]
      · intro i j _ hij; omega
  rw [h1, Finset.sum_singleton]
  have hL : wLast (Nat.succ_pos 0) (fun _ : Fin 1 => (0 : Fin 2)) = 0 := rfl
  have hM : wMax (Nat.succ_pos 0) (fun _ : Fin 1 => (0 : Fin 2)) = 0 := by
    unfold wMax; simp
  have hB : stateB (Nat.succ_pos 0) (fun _ : Fin 1 => (0 : Fin 2)) = false := by
    unfold stateB; rw [hL, hM]; decide
  have hT : totalAscents (fun _ : Fin 1 => (0 : Fin 2)) = 0 := by
    have := totalAscents_le (fun _ : Fin 1 => (0 : Fin 2))
    omega
  have hAll : allowedSet (fun _ : Fin 1 => (0 : Fin 2)) = {0, 1} := by
    ext y
    simp only [allowedSet, hT, Finset.mem_filter, Finset.mem_range, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro ⟨hy, _⟩; omega
    · rintro (rfl | rfl)
      · exact ⟨by omega, fun i j hij => by omega⟩
      · exact ⟨by omega, fun i j hij => by omega⟩
  have hA : stateA (Nat.succ_pos 0) (fun _ : Fin 1 => (0 : Fin 2)) = 0 := by
    unfold stateA; rw [hAll, hL]; simp
  have hC : stateC (Nat.succ_pos 0) (fun _ : Fin 1 => (0 : Fin 2)) = 1 := by
    unfold stateC; rw [hAll, hM]; decide
  rw [hB]
  simp only [↓reduceIte, hA, hC, pow_zero, pow_one, one_mul]

lemma F1_n_one : F1_n 1 = 0 := by
  dsimp only [F1_n]
  have h1 : avSet 1 = {fun _ => 0} := by
    ext w
    simp only [avSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro ⟨ha, _⟩
      ext i; rw [Fin.eq_zero i]; have h0 := ha 0; simpa using h0
    · rintro rfl
      exact ⟨fun i => by simp [Fin.eq_zero i], fun i j _ hij => by omega⟩
  rw [h1, Finset.sum_singleton]
  have hL : wLast (Nat.succ_pos 0) (fun _ : Fin 1 => (0 : Fin 2)) = 0 := rfl
  have hM : wMax (Nat.succ_pos 0) (fun _ : Fin 1 => (0 : Fin 2)) = 0 := by
    unfold wMax; simp
  have hB : stateB (Nat.succ_pos 0) (fun _ : Fin 1 => (0 : Fin 2)) = false := by
    unfold stateB; rw [hL, hM]; decide
  rw [hB]
  decide

lemma eval_one_F0_add_F1 (n : ℕ) (hn : 0 < n) :
    MvPolynomial.eval ![1, 1] (F0_n n + F1_n n) = (countAvoiders n : ℚ) := by
  cases n with
  | zero => omega
  | succ m =>
    rw [countAvoiders_eq_card]
    unfold F0_n F1_n
    rw [map_add, map_sum, map_sum, ← Finset.sum_add_distrib]
    have hterm : ∀ w ∈ avSet (m + 1),
        MvPolynomial.eval ![1, 1]
          (if stateB (Nat.succ_pos m) w = false then
            uVar ^ stateA (Nat.succ_pos m) w * vVar ^ stateC (Nat.succ_pos m) w
          else 0) +
        MvPolynomial.eval ![1, 1]
          (if stateB (Nat.succ_pos m) w = true then
            uVar ^ stateA (Nat.succ_pos m) w * vVar ^ stateC (Nat.succ_pos m) w
          else 0) = (1 : ℚ) := by
      intro w _
      cases stateB (Nat.succ_pos m) w <;> simp [uVar, vVar]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one]
    norm_cast

lemma wMax_le_totalAscents {n : ℕ} (hn : 0 < n) {w : Fin n → Fin (n + 1)}
    (hw : IsAscentSequence w) : wMax hn w ≤ totalAscents w := by
  have hex : ∃ m, ∃ h : m < n, (w ⟨m, h⟩).val = wMax hn w := by
    rcases exists_eq_wMax hn w with ⟨i, hi⟩
    exact ⟨i.val, i.isLt, hi⟩
  let m := Nat.find hex
  have hm_spec := Nat.find_spec hex
  have hm_lt : m < n := hm_spec.1
  have hm_eq : (w ⟨m, hm_lt⟩).val = wMax hn w := hm_spec.2
  rw [← hm_eq]
  by_cases hm0 : m = 0
  · have h0 := hw ⟨m, hm_lt⟩
    dsimp at h0
    rw [if_pos hm0] at h0
    omega
  · have hprev_lt : (w ⟨m - 1, by omega⟩).val < (w ⟨m, hm_lt⟩).val := by
      have hle := le_wMax hn w ⟨m - 1, by omega⟩
      have hne : (w ⟨m - 1, by omega⟩).val ≠ wMax hn w := by
        intro heq
        have hmin := Nat.find_min hex (show m - 1 < m by omega)
        exact hmin ⟨by omega, heq⟩
      omega
    have hpa : prefixAscents w ⟨m, hm_lt⟩ + 1 ≤ totalAscents w := by
      unfold prefixAscents totalAscents
      set S1 := {j : ℕ | ∃ h : j + 1 < m, w ⟨j, by omega⟩ < w ⟨j + 1, by omega⟩}
      set S2 := {j : ℕ | ∃ h : j + 1 < n, w ⟨j, by omega⟩ < w ⟨j + 1, by omega⟩}
      have hfin2 : S2.Finite := by
        apply (Finset.finite_toSet (Finset.range n)).subset
        intro j ⟨h, _⟩; simp only [Finset.mem_coe, Finset.mem_range]; omega
      have hsub : insert (m - 1) S1 ⊆ S2 := by
        intro j hj
        rcases Set.mem_insert_iff.mp hj with rfl | ⟨h, hlt⟩
        · exact ⟨by omega, by
            show (w ⟨m - 1, by omega⟩).val < (w ⟨m - 1 + 1, by omega⟩).val
            have heq : (⟨m - 1 + 1, by omega⟩ : Fin n) = ⟨m, hm_lt⟩ := Fin.ext (by dsimp; omega)
            rw [heq]; exact hprev_lt⟩
        · exact ⟨by omega, hlt⟩
      have hnotmem : m - 1 ∉ S1 := by intro ⟨h, _⟩; omega
      have hfin1 : S1.Finite := hfin2.subset (fun j ⟨h, hlt⟩ => ⟨by omega, hlt⟩)
      calc S1.ncard + 1 = (insert (m - 1) S1).ncard := (Set.ncard_insert_of_notMem hnotmem hfin1).symm
        _ ≤ S2.ncard := Set.ncard_le_ncard hsub hfin2
    have hwm := hw ⟨m, hm_lt⟩
    simp only [hm0, ↓reduceIte] at hwm
    omega

lemma stateC_pos {n : ℕ} (hn : 0 < n) {w : Fin n → Fin (n + 1)}
    (hw : IsAscentSequence w) : 1 ≤ stateC hn w := by
  rw [stateC_eq hn hw]
  have := wMax_le_totalAscents hn hw
  omega

/-- Geometric series identity in a commutative ring: `(1 - u) * ∑ j < a, u^j = 1 - u^a`. -/
lemma geom_sum_one_sub {R : Type*} [CommRing R] (u : R) (a : ℕ) :
    (1 - u) * ∑ j ∈ Finset.range a, u ^ j = 1 - u ^ a := by
  induction a with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

/-- Geometric series identity: `(u - v) * ∑ k ∈ Icc 1 c, u^k * v^(c+1-k) = u * v * (u^c - v^c)`. -/
lemma geom_sum_uv {R : Type*} [CommRing R] (u v : R) (c : ℕ) :
    (u - v) * ∑ k ∈ Finset.Icc 1 c, u ^ k * v ^ (c + 1 - k) = u * v * (u ^ c - v ^ c) := by
  induction c with
  | zero => simp
  | succ m ih =>
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : m + 1 ∉ Finset.Icc 1 m := by simp
    rw [hIcc, Finset.sum_insert hnot]
    have hshift : ∑ k ∈ Finset.Icc 1 m, u ^ k * v ^ (m + 1 + 1 - k) =
        v * ∑ k ∈ Finset.Icc 1 m, u ^ k * v ^ (m + 1 - k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      simp only [Finset.mem_Icc] at hk
      have hpow : m + 1 + 1 - k = (m + 1 - k) + 1 := by omega
      rw [hpow, pow_succ]
      ring
    rw [hshift, mul_add, show (u - v) * (v * ∑ k ∈ Finset.Icc 1 m, u ^ k * v ^ (m + 1 - k)) =
      v * ((u - v) * ∑ k ∈ Finset.Icc 1 m, u ^ k * v ^ (m + 1 - k)) by ring, ih]
    have hsub : m + 1 + 1 - (m + 1) = 1 := by omega
    rw [hsub]
    ring

noncomputable def sub1v : Poly2 →ₐ[ℚ] Poly2 := MvPolynomial.aeval ![1, vVar]
noncomputable def subuu : Poly2 →ₐ[ℚ] Poly2 := MvPolynomial.aeval ![uVar, uVar]

/-- Helper: child contribution to `(1 - u) * F1` from a single `w ∈ avSet n`. -/
lemma F1_children_sum {n : ℕ} (hn : 0 < n) {w : Fin n → Fin (n + 1)} (hw : w ∈ avSet n) :
    (1 - uVar) * ∑ v ∈ (allowedSet w).attach,
      (if stateB (Nat.succ_pos n) (snocSeq w v.1 (mem_allowedSet_lt w hn v.2)) = true then
        uVar ^ stateA (Nat.succ_pos n) (snocSeq w v.1 (mem_allowedSet_lt w hn v.2)) *
        vVar ^ stateC (Nat.succ_pos n) (snocSeq w v.1 (mem_allowedSet_lt w hn v.2))
      else 0) =
    if stateB hn w = false then
      (1 - uVar ^ stateA hn w) * vVar ^ stateC hn w
    else
      (1 - uVar ^ (stateA hn w + 1)) * vVar ^ stateC hn w := by
  have hw_asc : IsAscentSequence w := (Finset.mem_filter.mp hw).2.1
  -- A child v has stateB = true iff v < wMax hn w!
  -- And since allowedSet w has no elements in (wLast, wMax), v < wMax iff
  --   (v < wLast) when stateB = false, or (v ≤ wLast) when stateB = true!
  let S_lt := (allowedSet w).filter (· < wMax hn w)
  have hsum_eq : ∑ v ∈ (allowedSet w).attach,
      (if stateB (Nat.succ_pos n) (snocSeq w v.1 (mem_allowedSet_lt w hn v.2)) = true then
        uVar ^ stateA (Nat.succ_pos n) (snocSeq w v.1 (mem_allowedSet_lt w hn v.2)) *
        vVar ^ stateC (Nat.succ_pos n) (snocSeq w v.1 (mem_allowedSet_lt w hn v.2))
      else 0) =
      ∑ v ∈ S_lt, uVar ^ (S_lt.filter (· < v)).card * vVar ^ stateC hn w := by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun v _ => v.1) ?_ ?_ ?_ ?_
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_attach, true_and, stateB,
        wLast_snocSeq, wMax_snocSeq hn w, decide_eq_true_eq, lt_max_iff] at hv
      exact Finset.mem_filter.mpr ⟨v.2, hv.resolve_right (lt_irrefl _)⟩
    · intro v1 _ v2 _ h; exact Subtype.ext h
    · intro v hv
      have hv_mem : v ∈ allowedSet w := (Finset.mem_filter.mp hv).1
      have hv_lt : v < wMax hn w := (Finset.mem_filter.mp hv).2
      refine ⟨⟨v, hv_mem⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_attach, true_and, stateB,
        wLast_snocSeq, wMax_snocSeq hn w, decide_eq_true_eq, lt_max_iff]
      left; exact hv_lt
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_attach, true_and, stateB,
        wLast_snocSeq, wMax_snocSeq hn w, decide_eq_true_eq, lt_max_iff] at hv
      have hv_ltM : v.1 < wMax hn w := hv.resolve_right (lt_irrefl _)
      have hv_leL : v.1 ≤ wLast hn w := by
        by_contra hgt
        exact not_mem_allowedSet_between hn w (by omega) hv_ltM v.2
      have hA' : stateA (Nat.succ_pos n) (snocSeq w v.1 (mem_allowedSet_lt w hn v.2)) =
          (S_lt.filter (· < v.1)).card := by
        unfold stateA
        rw [wLast_snocSeq, allowedSet_snocSeq_le hn w v.1 _ hv_leL]
        congr 1; ext y
        simp only [S_lt, Finset.mem_filter]
        constructor
        · rintro ⟨⟨hy, _⟩, hylt⟩; exact ⟨⟨hy, by omega⟩, hylt⟩
        · rintro ⟨⟨hy, _⟩, hylt⟩; exact ⟨⟨hy, by omega⟩, hylt⟩
      have hC' : stateC (Nat.succ_pos n) (snocSeq w v.1 (mem_allowedSet_lt w hn v.2)) =
          stateC hn w := by
        rw [stateC_eq (Nat.succ_pos n) (Finset.mem_filter.mp (snocSeq_mem_avSet hn w hw v.1 v.2)).2.1,
          stateC_eq hn hw_asc, totalAscents_snocSeq hn w v.1 _, wMax_snocSeq hn w]
        have hnotlt : ¬ (wLast hn w < v.1) := by omega
        rw [if_neg hnotlt, add_zero, max_eq_left (le_of_lt hv_ltM)]
      rw [hA', hC']
  rw [hsum_eq, ← Finset.sum_mul, ← mul_assoc, sum_rank_finset S_lt (fun j => uVar ^ j),
    geom_sum_one_sub]
  have hS_card : S_lt.card = if stateB hn w = false then stateA hn w else stateA hn w + 1 := by
    unfold stateB stateA
    split_ifs with hb
    · have heq : wLast hn w = wMax hn w := by
        have := wLast_le_wMax hn w
        simp only [decide_eq_false_iff_not] at hb; omega
      congr 1; ext y; simp [S_lt, heq]
    · have hlt : wLast hn w < wMax hn w := by
        simp only [decide_eq_false_iff_not, not_not] at hb; exact hb
      have hset : S_lt = insert (wLast hn w) ((allowedSet w).filter (· < wLast hn w)) := by
        ext y
        simp only [S_lt, Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨hy, hylt⟩
          by_cases hyL : y = wLast hn w
          · left; exact hyL
          · right; refine ⟨hy, ?_⟩
            by_contra hge
            exact not_mem_allowedSet_between hn w (by omega) hylt hy
        · rintro (rfl | ⟨hy, hylt⟩)
          · exact ⟨wLast_mem_allowedSet hn hw, hlt⟩
          · exact ⟨hy, lt_trans hylt hlt⟩
      rw [hset, Finset.card_insert_of_notMem (by simp)]
  rw [hS_card]
  split_ifs <;> rfl

/-- First functional equation on coefficients: `(1 - u) F1_{n+1} + u F1_n + F0_n = (F0_n + F1_n)(1, v)`. -/
lemma F1_n_succ {n : ℕ} (hn : 0 < n) :
    (1 - uVar) * F1_n (n + 1) + uVar * F1_n n + F0_n n = sub1v (F0_n n + F1_n n) := by
  cases n with
  | zero => omega
  | succ m =>
    dsimp only [F1_n, F0_n]
    rw [sum_avSet_succ (Nat.succ_pos m)]
    rw [Finset.mul_sum]
    have h1 := Finset.sum_congr rfl fun w hw => F1_children_sum (Nat.succ_pos m) hw
    rw [h1]
    rw [map_add, map_sum, map_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    cases stateB (Nat.succ_pos m) w <;> simp [sub1v, uVar, vVar] <;> ring

/-- Helper: child contribution to `(u - v) * F0` from a single `w ∈ avSet n`. -/
lemma F0_children_sum {n : ℕ} (hn : 0 < n) {w : Fin n → Fin (n + 1)} (hw : w ∈ avSet n) :
    (uVar - vVar) * ∑ v ∈ (allowedSet w).attach,
      (if stateB (Nat.succ_pos n) (snocSeq w v.1 (mem_allowedSet_lt w hn v.2)) = false then
        uVar ^ stateA (Nat.succ_pos n) (snocSeq w v.1 (mem_allowedSet_lt w hn v.2)) *
        vVar ^ stateC (Nat.succ_pos n) (snocSeq w v.1 (mem_allowedSet_lt w hn v.2))
      else 0) =
    if stateB hn w = false then
      (uVar - vVar) * (uVar ^ stateA hn w * vVar ^ stateC hn w) +
      uVar * vVar * (uVar ^ (stateA hn w + stateC hn w) - uVar ^ stateA hn w * vVar ^ stateC hn w)
    else
      uVar * vVar * (uVar ^ (stateA hn w + 1 + stateC hn w) -
        uVar ^ stateA hn w * vVar ^ (stateC hn w + 1)) := by
  have hw_asc : IsAscentSequence w := (Finset.mem_filter.mp hw).2.1
  let a := stateA hn w
  let c := stateC hn w
  let b := stateB hn w
  let M := wMax hn w
  -- A child v has stateB = false iff M ≤ v!
  -- Partition {v ∈ allowedSet w | M ≤ v} into {M} and Ioc M (totalAscents w + 1).
  have hM_mem : M ∈ allowedSet w := wMax_mem_allowedSet hn hw
  have hchild_sum : ∑ v ∈ (allowedSet w).attach,
      (if stateB (Nat.succ_pos n) (snocSeq w v.1 (mem_allowedSet_lt w hn v.2)) = false then
        uVar ^ stateA (Nat.succ_pos n) (snocSeq w v.1 (mem_allowedSet_lt w hn v.2)) *
        vVar ^ stateC (Nat.succ_pos n) (snocSeq w v.1 (mem_allowedSet_lt w hn v.2))
      else 0) =
      (if b = false then uVar ^ a * vVar ^ c else uVar ^ (a + 1) * vVar ^ (c + 1)) +
      uVar ^ (a + (if b = true then 1 else 0)) *
        ∑ k ∈ Finset.Icc 1 c, uVar ^ k * vVar ^ (c + 1 - k) := by
    rw [← Finset.sum_filter]
    have hM_in : (⟨M, hM_mem⟩ : {x // x ∈ allowedSet w}) ∈
        (allowedSet w).attach.filter (fun v =>
          stateB (Nat.succ_pos n) (snocSeq w v.1 (mem_allowedSet_lt w hn v.2)) = false) := by
      simp [stateB, wLast_snocSeq, wMax_snocSeq hn w, M]
    rw [← Finset.add_sum_erase _ _ hM_in]
    congr 1
    · -- Term v = M
      have hA_M : stateA (Nat.succ_pos n) (snocSeq w M (mem_allowedSet_lt w hn hM_mem)) =
          if b = false then a else a + 1 := by
        unfold stateA b stateB a
        rw [wLast_snocSeq]
        split_ifs with hb
        · have heq : wLast hn w = M := by
            have := wLast_le_wMax hn w; simp only [decide_eq_false_iff_not] at hb; omega
          rw [allowedSet_snocSeq_le hn w M _ (le_of_eq heq.symm)]
          congr 1; ext y; simp only [Finset.mem_filter, heq]
          constructor
          · rintro ⟨⟨hy, _⟩, hylt⟩; exact ⟨hy, hylt⟩
          · rintro ⟨hy, hylt⟩; exact ⟨⟨hy, by omega⟩, hylt⟩
        · have hlt : wLast hn w < M := by
            simp only [decide_eq_false_iff_not, not_not] at hb; exact hb
          rw [allowedSet_snocSeq_gt hn hw_asc M _ hlt (le_refl _)]
          have hset : (insert (totalAscents w + 2) (allowedSet w)).filter (· < M) =
              insert (wLast hn w) ((allowedSet w).filter (· < wLast hn w)) := by
            ext y
            simp only [Finset.mem_filter, Finset.mem_insert]
            constructor
            · rintro ⟨rfl | hy, hylt⟩
              · have := wMax_le_totalAscents hn hw_asc; omega
              · by_cases hyL : y = wLast hn w
                · left; exact hyL
                · right; refine ⟨hy, ?_⟩
                  by_contra hge
                  exact not_mem_allowedSet_between hn w (by omega) hylt hy
            · rintro (rfl | ⟨hy, hylt⟩)
              · exact ⟨Or.inr (wLast_mem_allowedSet hn hw), hlt⟩
              · exact ⟨Or.inr hy, lt_trans hylt hlt⟩
          rw [hset, Finset.card_insert_of_notMem (by simp)]
          rfl
      have hC_M : stateC (Nat.succ_pos n) (snocSeq w M (mem_allowedSet_lt w hn hM_mem)) =
          if b = false then c else c + 1 := by
        rw [stateC_eq (Nat.succ_pos n) (Finset.mem_filter.mp (snocSeq_mem_avSet hn w hw M hM_mem)).2.1,
          totalAscents_snocSeq hn w M _, wMax_snocSeq hn w, max_self]
        unfold b stateB c
        rw [stateC_eq hn hw_asc]
        have hle := wMax_le_totalAscents hn hw_asc
        have hLM := wLast_le_wMax hn w
        split_ifs with hb hlt
        · simp_all only [decide_eq_false_iff_not]; omega
        · omega
        · omega
        · simp_all only [decide_eq_false_iff_not]; omega
      rw [hA_M, hC_M]
      cases b
      · rfl
      · rfl
    · -- Terms v > M: bijection with k ∈ Icc 1 c via v = M + k
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun v _ => v.1 - M) ?_ ?_ ?_ ?_
      · intro v hv
        simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_attach, true_and,
          stateB, wLast_snocSeq, wMax_snocSeq hn w, decide_eq_false_iff_not, lt_max_iff,
          not_or, not_lt] at hv
        have hv_ne : v.1 ≠ M := fun heq => hv.1 (Subtype.ext heq)
        have hv_rng := (Finset.mem_filter.mp v.2).1
        simp only [Finset.mem_range] at hv_rng
        simp only [Finset.mem_Icc]
        have hc := stateC_eq hn hw_asc
        omega
      · intro v1 hv1 v2 hv2 heq
        simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_attach, true_and,
          stateB, wLast_snocSeq, wMax_snocSeq hn w, decide_eq_false_iff_not, lt_max_iff,
          not_or, not_lt] at hv1 hv2
        exact Subtype.ext (by omega)
      · intro k hk
        simp only [Finset.mem_Icc] at hk
        have hc := stateC_eq hn hw_asc
        have hle := wMax_le_totalAscents hn hw_asc
        have hmem : M + k ∈ allowedSet w := gt_wMax_mem_allowedSet hn w (by omega) (by omega)
        refine ⟨⟨M + k, hmem⟩, ?_, by dsimp; omega⟩
        simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_attach, true_and,
          stateB, wLast_snocSeq, wMax_snocSeq hn w, decide_eq_false_iff_not, lt_max_iff,
          not_or, not_lt]
        refine ⟨fun heq => by have := congrArg Subtype.val heq; dsimp at this; omega, by omega, le_refl _⟩
      · intro v hv
        simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_attach, true_and,
          stateB, wLast_snocSeq, wMax_snocSeq hn w, decide_eq_false_iff_not, lt_max_iff,
          not_or, not_lt] at hv
        have hv_ne : v.1 ≠ M := fun heq => hv.1 (Subtype.ext heq)
        have hv_gtM : M < v.1 := by omega
        have hv_gtL : wLast hn w < v.1 := lt_of_le_of_lt (wLast_le_wMax hn w) hv_gtM
        have hC' : stateC (Nat.succ_pos n) (snocSeq w v.1 (mem_allowedSet_lt w hn v.2)) =
            c + 1 - (v.1 - M) := by
          rw [stateC_eq (Nat.succ_pos n) (Finset.mem_filter.mp (snocSeq_mem_avSet hn w hw v.1 v.2)).2.1,
            totalAscents_snocSeq hn w v.1 _, if_pos hv_gtL, wMax_snocSeq hn w,
            max_eq_right (le_of_lt hv_gtM)]
          have hc := stateC_eq hn hw_asc
          have hle := wMax_le_totalAscents hn hw_asc
          have hv_rng := (Finset.mem_filter.mp v.2).1
          simp only [Finset.mem_range] at hv_rng
          omega
        have hA' : stateA (Nat.succ_pos n) (snocSeq w v.1 (mem_allowedSet_lt w hn v.2)) =
            a + (if b = true then 1 else 0) + (v.1 - M) := by
          unfold stateA
          rw [wLast_snocSeq, allowedSet_snocSeq_gt hn hw_asc v.1 _ hv_gtL (le_of_lt hv_gtM)]
          -- Partition {y ∈ insert (T+2) (allowedSet w) | y < v} into {y < M} and Ico M v
          have hdisj : Disjoint ((allowedSet w).filter (· < M)) (Finset.Ico M v.1) := by
            rw [Finset.disjoint_left]
            intro y hy1 hy2
            simp only [Finset.mem_filter] at hy1
            simp only [Finset.mem_Ico] at hy2
            omega
          have hunion : (insert (totalAscents w + 2) (allowedSet w)).filter (· < v.1) =
              (allowedSet w).filter (· < M) ∪ Finset.Ico M v.1 := by
            ext y
            simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_union, Finset.mem_Ico]
            have hv_rng := (Finset.mem_filter.mp v.2).1
            simp only [Finset.mem_range] at hv_rng
            constructor
            · rintro ⟨rfl | hy, hylt⟩
              · omega
              · by_cases hyM : y < M
                · left; exact ⟨hy, hyM⟩
                · right; exact ⟨by omega, hylt⟩
            · rintro (⟨hy, hyM⟩ | ⟨hyM, hylt⟩)
              · exact ⟨Or.inr hy, lt_trans hyM hv_gtM⟩
              · by_cases heq : y = M
                · subst heq; exact ⟨Or.inr hM_mem, hylt⟩
                · exact ⟨Or.inr (gt_wMax_mem_allowedSet hn w (by omega) (by omega)), hylt⟩
          rw [hunion, Finset.card_union_of_disjoint hdisj, Nat.card_Ico]
          have hcard_ltM : ((allowedSet w).filter (· < M)).card =
              a + (if b = true then 1 else 0) := by
            unfold a b stateA stateB
            split_ifs with hb
            · simp only [decide_eq_true_eq] at hb
              have hset : (allowedSet w).filter (· < M) =
                  insert (wLast hn w) ((allowedSet w).filter (· < wLast hn w)) := by
                ext y; simp only [Finset.mem_filter, Finset.mem_insert]
                constructor
                · rintro ⟨hy, hylt⟩
                  by_cases hyL : y = wLast hn w
                  · left; exact hyL
                  · right; refine ⟨hy, ?_⟩
                    by_contra hge; exact not_mem_allowedSet_between hn w (by omega) hylt hy
                · rintro (rfl | ⟨hy, hylt⟩)
                  · exact ⟨wLast_mem_allowedSet hn hw, hb⟩
                  · exact ⟨hy, lt_trans hylt hb⟩
              rw [hset, Finset.card_insert_of_notMem (by simp)]
            · simp only [decide_eq_true_eq, not_lt] at hb
              have heq : wLast hn w = M := le_antisymm (wLast_le_wMax hn w) hb
              rw [add_zero, heq]
          rw [hcard_ltM]
        rw [hA', hC', pow_add]
        ring
  rw [hchild_sum, mul_add,
    show (uVar - vVar) * (uVar ^ (a + (if b = true then 1 else 0)) *
      ∑ k ∈ Finset.Icc 1 c, uVar ^ k * vVar ^ (c + 1 - k)) =
      uVar ^ (a + (if b = true then 1 else 0)) *
        ((uVar - vVar) * ∑ k ∈ Finset.Icc 1 c, uVar ^ k * vVar ^ (c + 1 - k)) by ring,
    geom_sum_uv]
  change (uVar - vVar) * (if b = false then uVar ^ a * vVar ^ c else uVar ^ (a + 1) * vVar ^ (c + 1)) +
      uVar ^ (a + if b = true then 1 else 0) * (uVar * vVar * (uVar ^ c - vVar ^ c)) =
    if b = false then
      (uVar - vVar) * (uVar ^ a * vVar ^ c) +
      uVar * vVar * (uVar ^ (a + c) - uVar ^ a * vVar ^ c)
    else
      uVar * vVar * (uVar ^ (a + 1 + c) - uVar ^ a * vVar ^ (c + 1))
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
    rw [pow_add]; ring
  · simp only [↓reduceIte, Bool.true_eq_false]
    rw [pow_add, pow_add, pow_one, pow_add, pow_one]; ring

/-- Second functional equation on coefficients:
`(u - v) F0_{n+1} = (u - v) F0_n + u v ((F0_n + u F1_n)(u, u) - (F0_n + v F1_n))`. -/
lemma F0_n_succ {n : ℕ} (hn : 0 < n) :
    (uVar - vVar) * F0_n (n + 1) =
      (uVar - vVar) * F0_n n +
      uVar * vVar * (subuu (F0_n n + uVar * F1_n n) - (F0_n n + vVar * F1_n n)) := by
  cases n with
  | zero => omega
  | succ m =>
    dsimp only [F0_n, F1_n]
    rw [sum_avSet_succ (Nat.succ_pos m), Finset.mul_sum]
    rw [Finset.sum_congr rfl fun w hw => F0_children_sum (Nat.succ_pos m) hw]
    rw [map_add, map_mul, map_sum, map_sum, Finset.mul_sum, Finset.mul_sum,
      Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    cases stateB (Nat.succ_pos m) w
    · simp [subuu, uVar, vVar, pow_add]
    · simp [subuu, uVar, vVar, pow_add]; ring

end Combinatorics

section InvariantMethod

/-! ### Polynomial identities for the kernel, decoupling, and canonical invariant -/

def K_poly {R : Type*} [CommRing R] (x u v : R) : R :=
  x ^ 2 * u * v ^ 2 - (1 - u + x * u) * ((1 - x) * (u - v) + x * u * v)

def DA_poly {R : Type*} [CommRing R] (x v : R) : R :=
  (v - 1) * (1 - x + x * v) ^ 2

def DB_poly {R : Type*} [CommRing R] (x u : R) : R :=
  (u - 1) ^ 2 * (1 - u + x * u)

def PA2_poly {R : Type*} [CommRing R] (x v : R) : R :=
  (1 - x) * (-(1 - x) ^ 3 + (1 - x) * (1 - 4 * x + 2 * x ^ 2) * v -
    (1 - 2 * x + 3 * x ^ 2 - x ^ 3) * v ^ 2)

def PB2_poly {R : Type*} [CommRing R] (x u : R) : R :=
  (1 - 2 * x + x ^ 2) +
  (-3 + 7 * x - 4 * x ^ 2 + x ^ 3) * u +
  (4 - 7 * x + 3 * x ^ 2) * u ^ 2 +
  (-3 + 2 * x + 5 * x ^ 2 - 5 * x ^ 3 + x ^ 4) * u ^ 3 +
  (1 + x - 7 * x ^ 2 + 7 * x ^ 3 - 2 * x ^ 4) * u ^ 4 +
  (-x + 3 * x ^ 2 - 3 * x ^ 3 + x ^ 4) * u ^ 5

def N_poly {R : Type*} [CommRing R] (x v : R) : R :=
  (1 - 4 * x + 6 * x ^ 2 - 4 * x ^ 3 + x ^ 4) +
  (-2 + 12 * x - 25 * x ^ 2 + 23 * x ^ 3 - 9 * x ^ 4 + x ^ 5) * v +
  (1 - 7 * x + 16 * x ^ 2 - 8 * x ^ 3 - 15 * x ^ 4 + 19 * x ^ 5 - 6 * x ^ 6) * v ^ 2 +
  (-x + 7 * x ^ 2 - 25 * x ^ 3 + 49 * x ^ 4 - 47 * x ^ 5 + 17 * x ^ 6) * v ^ 3 +
  (x - 5 * x ^ 2 + 14 * x ^ 3 - 27 * x ^ 4 + 30 * x ^ 5 - 14 * x ^ 6) * v ^ 4 +
  (x ^ 4 - 3 * x ^ 5 + 4 * x ^ 6) * v ^ 6 -
  x ^ 6 * v ^ 7

def MI_poly {R : Type*} [CommRing R] (x u : R) : R :=
  (-1 + 2 * x - x ^ 2) +
  (4 - 9 * x + 7 * x ^ 2 - 2 * x ^ 3) * u +
  (-6 + 11 * x - 7 * x ^ 2 - 2 * x ^ 3 + 5 * x ^ 4) * u ^ 2 +
  (4 + x - 15 * x ^ 2 + 26 * x ^ 3 - 25 * x ^ 4 + 6 * x ^ 5) * u ^ 3 +
  (-1 - 10 * x + 26 * x ^ 2 - 33 * x ^ 3 + 30 * x ^ 4 - 11 * x ^ 5) * u ^ 4 +
  (6 * x - 9 * x ^ 2 + 3 * x ^ 3 - 3 * x ^ 4 + 3 * x ^ 5) * u ^ 5 +
  (-x - 2 * x ^ 2 + 10 * x ^ 3 - 10 * x ^ 4 + 3 * x ^ 5) * u ^ 6 +
  (x ^ 2 - 3 * x ^ 3 + 3 * x ^ 4 - x ^ 5) * u ^ 7

lemma decoupling_identity {R : Type*} [CommRing R] (x u v : R) :
    PA2_poly x v * DB_poly x u - PB2_poly x u * DA_poly x v -
      x ^ 2 * (1 - x) * u * v * DA_poly x v * DB_poly x u =
    (-v - u + 2*u*v + u^2 - u^2*v - x*u*v - x*u^3 + x*u^3*v - x^2 + 2*x^2*v - x^2*v^2 +
      4*x^2*u - 7*x^2*u*v + 3*x^2*u*v^2 - 5*x^2*u^2 + 8*x^2*u^2*v - 3*x^2*u^2*v^2 +
      3*x^2*u^3 - 4*x^2*u^3*v + x^2*u^3*v^2 + x^3 - 2*x^3*v + x^3*v^2 - 4*x^3*u +
      8*x^3*u*v - 4*x^3*u*v^2 + 6*x^3*u^2 - 11*x^3*u^2*v + 5*x^3*u^2*v^2 - 3*x^3*u^3 +
      5*x^3*u^3*v - 2*x^3*u^3*v^2 + x^4*u - 2*x^4*u*v + x^4*u*v^2 - 2*x^4*u^2 +
      4*x^4*u^2*v - 2*x^4*u^2*v^2 + x^4*u^3 - 2*x^4*u^3*v + x^4*u^3*v^2) * K_poly x u v := by
  unfold PA2_poly PB2_poly DA_poly DB_poly K_poly
  ring

set_option maxHeartbeats 800000 in
lemma invariant_identity {R : Type*} [CommRing R] (x u v : R) :
    N_poly x v * (u ^ 2 * DB_poly x u) - MI_poly x u * (v ^ 2 * DA_poly x v) =
    (-v + v^2 - u + 4*u*v - 3*u*v^2 + 2*u^2 - 5*u^2*v + 3*u^2*v^2 - u^3 + 2*u^3*v - u^3*v^2 +
      3*x*v - 5*x*v^2 + 2*x*v^3 + 3*x*u - 15*x*u*v + 18*x*u*v^2 - 6*x*u*v^3 - 6*x*u^2 +
      21*x*u^2*v - 21*x*u^2*v^2 + 7*x*u^2*v^3 + 3*x*u^3 - 9*x*u^3*v + 9*x*u^3*v^2 -
      4*x*u^3*v^3 - x*u^4*v^2 + x*u^4*v^3 - 3*x^2*v + 7*x^2*v^2 - 5*x^2*v^3 + x^2*v^4 -
      3*x^2*u + 19*x^2*u*v - 30*x^2*u*v^2 + 17*x^2*u*v^3 - 3*x^2*u*v^4 + 6*x^2*u^2 -
      29*x^2*u^2*v + 38*x^2*u^2*v^2 - 18*x^2*u^2*v^3 + 3*x^2*u^2*v^4 - 3*x^2*u^3 +
      13*x^2*u^3*v - 14*x^2*u^3*v^2 + 6*x^2*u^3*v^3 - x^2*u^3*v^4 - x^2*u^4*v^2 +
      x^2*u^4*v^3 + x^2*u^5*v^2 - x^2*u^5*v^3 + x^3*v - 3*x^3*v^2 + 3*x^3*v^3 - x^3*v^4 +
      x^3*u - 9*x^3*u*v + 17*x^3*u*v^2 - 11*x^3*u*v^3 + 2*x^3*u*v^4 - 2*x^3*u^2 +
      15*x^3*u^2*v - 21*x^3*u^2*v^2 + 6*x^3*u^2*v^3 + 2*x^3*u^2*v^4 + x^3*u^3 - 7*x^3*u^3*v +
      x^3*u^3*v^2 + 12*x^3*u^3*v^3 - 7*x^3*u^3*v^4 + 8*x^3*u^4*v^2 - 13*x^3*u^4*v^3 +
      5*x^3*u^4*v^4 - 3*x^3*u^5*v^2 + 4*x^3*u^5*v^3 - x^3*u^5*v^4 + x^4*u*v - 2*x^4*u*v^2 +
      2*x^4*u*v^4 - x^4*u*v^5 - 2*x^4*u^2*v + 9*x^4*u^2*v^3 - 10*x^4*u^2*v^4 + 3*x^4*u^2*v^5 +
      x^4*u^3*v + 8*x^4*u^3*v^2 - 22*x^4*u^3*v^3 + 16*x^4*u^3*v^4 - 3*x^4*u^3*v^5 -
      9*x^4*u^4*v^2 + 18*x^4*u^4*v^3 - 10*x^4*u^4*v^4 + x^4*u^4*v^5 + 3*x^4*u^5*v^2 -
      5*x^4*u^5*v^3 + 2*x^4*u^5*v^4 + x^5*u^2*v^2 - 3*x^5*u^2*v^3 + 3*x^5*u^2*v^4 -
      x^5*u^2*v^5 - 3*x^5*u^3*v^2 + 8*x^5*u^3*v^3 - 7*x^5*u^3*v^4 + 2*x^5*u^3*v^5 +
      3*x^5*u^4*v^2 - 7*x^5*u^4*v^3 + 5*x^5*u^4*v^4 - x^5*u^4*v^5 - x^5*u^5*v^2 +
      2*x^5*u^5*v^3 - x^5*u^5*v^4) * K_poly x u v := by
  unfold N_poly MI_poly DA_poly DB_poly K_poly
  ring

/-! ### Power series evaluation homomorphisms -/

/-- Evaluate a power series with `Poly2` coefficients at `(g1, g2)` in `PowerSeries K`. -/
noncomputable def eval2PS {K : Type*} [CommRing K] [Algebra ℚ K]
    (g1 g2 : PowerSeries K) : PowerSeries Poly2 →+* PowerSeries K where
  toFun F := PowerSeries.mk fun n =>
    ∑ k ∈ Finset.range (n + 1),
      PowerSeries.coeff (n - k) (MvPolynomial.aeval ![g1, g2] (PowerSeries.coeff k F))
  map_one' := by
    ext n
    simp only [PowerSeries.coeff_mk, PowerSeries.coeff_one]
    cases n with
    | zero => simp
    | succ m =>
      rw [Finset.sum_range_succ']
      simp [Finset.sum_eq_zero]
  map_zero' := by ext n; simp
  map_add' F G := by
    ext n
    simp only [PowerSeries.coeff_mk, map_add, Finset.sum_add_distrib]
  map_mul' F G := by
    ext n
    simp only [PowerSeries.coeff_mk, PowerSeries.coeff_mul]
    have hL : ∑ k ∈ Finset.range (n + 1), PowerSeries.coeff (n - k)
        (MvPolynomial.aeval ![g1, g2] (∑ p ∈ Finset.HasAntidiagonal.antidiagonal k,
          PowerSeries.coeff p.1 F * PowerSeries.coeff p.2 G)) =
        ∑ k ∈ Finset.range (n + 1), ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k,
          ∑ q ∈ Finset.HasAntidiagonal.antidiagonal (n - k),
            PowerSeries.coeff q.1 (MvPolynomial.aeval ![g1, g2] (PowerSeries.coeff p.1 F)) *
            PowerSeries.coeff q.2 (MvPolynomial.aeval ![g1, g2] (PowerSeries.coeff p.2 G)) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [map_mul, PowerSeries.coeff_mul]
    rw [hL]
    have hR : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
        (∑ i ∈ Finset.range (p.1 + 1),
          PowerSeries.coeff (p.1 - i) (MvPolynomial.aeval ![g1, g2] (PowerSeries.coeff i F))) *
        (∑ j ∈ Finset.range (p.2 + 1),
          PowerSeries.coeff (p.2 - j) (MvPolynomial.aeval ![g1, g2] (PowerSeries.coeff j G))) =
        ∑ k ∈ Finset.range (n + 1), ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k,
          ∑ q ∈ Finset.HasAntidiagonal.antidiagonal (n - k),
            PowerSeries.coeff q.1 (MvPolynomial.aeval ![g1, g2] (PowerSeries.coeff p.1 F)) *
            PowerSeries.coeff q.2 (MvPolynomial.aeval ![g1, g2] (PowerSeries.coeff p.2 G)) := by
      let T : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
        ((Finset.range (n + 1) ×ˢ Finset.range (n + 1)) ×ˢ
          (Finset.range (n + 1) ×ˢ Finset.range (n + 1))).filter
          (fun t => t.1.1 + t.1.2 + t.2.1 + t.2.2 = n)
      let f : (ℕ × ℕ) × (ℕ × ℕ) → K := fun t =>
        PowerSeries.coeff t.2.1 (MvPolynomial.aeval ![g1, g2] (PowerSeries.coeff t.1.1 F)) *
        PowerSeries.coeff t.2.2 (MvPolynomial.aeval ![g1, g2] (PowerSeries.coeff t.1.2 G))
      have h1 : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
          (∑ i ∈ Finset.range (p.1 + 1),
            PowerSeries.coeff (p.1 - i) (MvPolynomial.aeval ![g1, g2] (PowerSeries.coeff i F))) *
          (∑ j ∈ Finset.range (p.2 + 1),
            PowerSeries.coeff (p.2 - j) (MvPolynomial.aeval ![g1, g2] (PowerSeries.coeff j G))) =
          ∑ t ∈ T, f t := by
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_sigma', Finset.sum_sigma']
        refine Finset.sum_bij (fun x _ => ((x.1.2, x.2), (x.1.1.1 - x.1.2, x.1.1.2 - x.2)))
          ?_ ?_ ?_ ?_
        · intro x hx
          simp only [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal, Finset.mem_range] at hx
          simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
          omega
        · intro x1 hx1 x2 hx2 heq
          simp only [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal, Finset.mem_range] at hx1 hx2
          simp only [Prod.mk.injEq] at heq
          rcases x1 with ⟨⟨⟨a1, b1⟩, i1⟩, j1⟩
          rcases x2 with ⟨⟨⟨a2, b2⟩, i2⟩, j2⟩
          dsimp at heq hx1 hx2
          have hi : i1 = i2 := heq.1.1
          have hj : j1 = j2 := heq.1.2
          have ha : a1 = a2 := by omega
          have hb : b1 = b2 := by omega
          subst hi; subst hj; subst ha; subst hb; rfl
        · intro t ht
          simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at ht
          refine ⟨⟨⟨(t.1.1 + t.2.1, t.1.2 + t.2.2), t.1.1⟩, t.1.2⟩, ?_, ?_⟩
          · simp only [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal, Finset.mem_range]
            omega
          · ext <;> dsimp <;> omega
        · intro _ _; rfl
      have h2 : ∑ k ∈ Finset.range (n + 1), ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k,
          ∑ q ∈ Finset.HasAntidiagonal.antidiagonal (n - k),
            PowerSeries.coeff q.1 (MvPolynomial.aeval ![g1, g2] (PowerSeries.coeff p.1 F)) *
            PowerSeries.coeff q.2 (MvPolynomial.aeval ![g1, g2] (PowerSeries.coeff p.2 G)) =
          ∑ t ∈ T, f t := by
        rw [Finset.sum_sigma', Finset.sum_sigma']
        refine Finset.sum_bij (fun x _ => (x.1.2, x.2)) ?_ ?_ ?_ ?_
        · intro x hx
          simp only [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal, Finset.mem_range] at hx
          simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
          omega
        · intro x1 hx1 x2 hx2 heq
          simp only [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal, Finset.mem_range] at hx1 hx2
          simp only [Prod.mk.injEq] at heq
          rcases x1 with ⟨⟨k1, p1⟩, q1⟩
          rcases x2 with ⟨⟨k2, p2⟩, q2⟩
          dsimp at heq hx1 hx2
          have hp : p1 = p2 := heq.1
          have hq : q1 = q2 := heq.2
          subst hp; subst hq
          have hk : k1 = k2 := by omega
          subst hk; rfl
        · intro t ht
          simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at ht
          refine ⟨⟨⟨t.1.1 + t.1.2, t.1⟩, t.2⟩, ?_, rfl⟩
          rw [Finset.mem_sigma, Finset.mem_sigma, Finset.mem_range,
            Finset.HasAntidiagonal.mem_antidiagonal, Finset.HasAntidiagonal.mem_antidiagonal]
          dsimp only
          exact ⟨⟨by omega, rfl⟩, by omega⟩
        · intro _ _; rfl
      rw [h1, h2]
    exact hR.symm

lemma eval2PS_C {K : Type*} [CommRing K] [Algebra ℚ K] (g1 g2 : PowerSeries K) (p : Poly2) :
    eval2PS g1 g2 (PowerSeries.C p) = MvPolynomial.aeval ![g1, g2] p := by
  ext n
  simp only [eval2PS, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, PowerSeries.coeff_mk]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro k _ hk; simp [PowerSeries.coeff_C, hk]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos n)) h

lemma eval2PS_X {K : Type*} [CommRing K] [Algebra ℚ K] (g1 g2 : PowerSeries K) :
    eval2PS g1 g2 PowerSeries.X = PowerSeries.X := by
  ext n
  simp only [eval2PS, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, PowerSeries.coeff_mk]
  cases n with
  | zero => simp
  | succ m =>
    rw [Finset.sum_eq_single 1]
    · simp [PowerSeries.coeff_X]
    · intro k _ hk; simp [PowerSeries.coeff_X, hk]
    · intro h
      have : 1 ∈ Finset.range (m + 2) := Finset.mem_range.mpr (by omega)
      exact absurd this h

/-- Evaluate a power series with univariate polynomial coefficients at `g : PowerSeries K`. -/
noncomputable def eval1PS {K : Type*} [CommRing K] [Algebra ℚ K]
    (g : PowerSeries K) : PowerSeries (Polynomial ℚ) →+* PowerSeries K :=
  (eval2PS 0 g).comp (PowerSeries.map (Polynomial.aeval vVar).toRingHom)

lemma eval1PS_coeff {K : Type*} [CommRing K] [Algebra ℚ K]
    (g : PowerSeries K) (F : PowerSeries (Polynomial ℚ)) (n : ℕ) :
    PowerSeries.coeff n (eval1PS g F) =
      ∑ k ∈ Finset.range (n + 1),
        PowerSeries.coeff (n - k) (Polynomial.aeval g (PowerSeries.coeff k F)) := by
  simp only [eval1PS, RingHom.comp_apply, eval2PS, RingHom.coe_mk, MonoidHom.coe_mk,
    OneHom.coe_mk, PowerSeries.coeff_mk, PowerSeries.coeff_map]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  have hcomp : (MvPolynomial.aeval ![0, g]).comp (Polynomial.aeval vVar) =
      Polynomial.aeval (R := ℚ) g := by
    apply Polynomial.algHom_ext
    simp [vVar]
  exact AlgHom.congr_fun hcomp (PowerSeries.coeff k F)

/-- Generating series `F0_ps`, `F1_ps`, `S_ps`, `D_ps`, `A_ps`. -/
noncomputable def F0_ps : PowerSeries Poly2 := PowerSeries.mk F0_n
noncomputable def F1_ps : PowerSeries Poly2 := PowerSeries.mk F1_n

noncomputable def S_ps : PowerSeries (Polynomial ℚ) :=
  PowerSeries.mk fun n => MvPolynomial.aeval ![1, Polynomial.X] (F0_n n + F1_n n)

noncomputable def D_ps : PowerSeries (Polynomial ℚ) :=
  PowerSeries.mk fun n => MvPolynomial.aeval ![Polynomial.X, Polynomial.X] (F0_n n + uVar * F1_n n)

noncomputable def A_ps : PowerSeries ℚ :=
  PowerSeries.mk fun n => (countAvoiders n : ℚ)

lemma eval1PS_one_S_ps : eval1PS (1 : PowerSeries ℚ) S_ps = A_ps - 1 := by
  ext n
  rw [eval1PS_coeff]
  have hterm : ∀ k ∈ Finset.range (n + 1),
      PowerSeries.coeff (n - k) (Polynomial.aeval (1 : PowerSeries ℚ) (PowerSeries.coeff k S_ps)) =
      if k = n then Polynomial.eval 1 (PowerSeries.coeff k S_ps) else 0 := by
    intro k hk
    simp only [Finset.mem_range] at hk
    have haeval : Polynomial.aeval (1 : PowerSeries ℚ) (PowerSeries.coeff k S_ps) =
        PowerSeries.C (Polynomial.eval 1 (PowerSeries.coeff k S_ps)) := by
      have hcomp : (Polynomial.aeval (1 : PowerSeries ℚ)).toRingHom =
          (PowerSeries.C (R := ℚ)).comp (Polynomial.evalRingHom 1) := by
        apply Polynomial.ringHom_ext'
        · ext q; simp
        · simp
      exact RingHom.congr_fun hcomp (PowerSeries.coeff k S_ps)
    rw [haeval, PowerSeries.coeff_C]
    split_ifs with h1 h2 <;> try rfl
    · omega
    · omega
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' (Finset.range (n + 1)) n,
    if_pos (Finset.mem_range.mpr (Nat.lt_succ_self n))]
  simp only [S_ps, A_ps, PowerSeries.coeff_mk, map_sub, PowerSeries.coeff_one]
  cases n with
  | zero =>
    simp [F0_n, F1_n, countAvoiders_zero]
  | succ m =>
    have hev : Polynomial.eval 1 (MvPolynomial.aeval ![1, Polynomial.X] (F0_n (m + 1) + F1_n (m + 1))) =
        MvPolynomial.eval ![1, 1] (F0_n (m + 1) + F1_n (m + 1)) := by
      have hcomp : (Polynomial.aeval (1 : ℚ)).comp (MvPolynomial.aeval ![1, Polynomial.X]) =
          MvPolynomial.aeval (R := ℚ) ![1, 1] := by
        apply MvPolynomial.algHom_ext
        intro i; fin_cases i <;> simp
      simpa [Polynomial.aeval_def] using AlgHom.congr_fun hcomp (F0_n (m + 1) + F1_n (m + 1))
    rw [hev, eval_one_F0_add_F1 (m + 1) (Nat.succ_pos m)]
    simp

lemma S_ps_coeff_eval_zero (n : ℕ) : Polynomial.eval 0 (PowerSeries.coeff n S_ps) = 0 := by
  simp only [S_ps, PowerSeries.coeff_mk]
  cases n with
  | zero => simp [F0_n, F1_n]
  | succ m =>
    have hev : Polynomial.eval 0 (MvPolynomial.aeval ![1, Polynomial.X] (F0_n (m + 1) + F1_n (m + 1))) =
        MvPolynomial.eval ![1, 0] (F0_n (m + 1) + F1_n (m + 1)) := by
      have hcomp : (Polynomial.aeval (0 : ℚ)).comp (MvPolynomial.aeval ![1, Polynomial.X]) =
          MvPolynomial.aeval (R := ℚ) ![1, 0] := by
        apply MvPolynomial.algHom_ext
        intro i; fin_cases i <;> simp
      simpa [Polynomial.aeval_def] using AlgHom.congr_fun hcomp (F0_n (m + 1) + F1_n (m + 1))
    rw [hev]
    dsimp only [F0_n, F1_n]
    rw [map_add, map_sum, map_sum]
    have h0 : ∀ w ∈ avSet (m + 1),
        MvPolynomial.eval ![1, 0]
          (if stateB (Nat.succ_pos m) w = false then
            uVar ^ stateA (Nat.succ_pos m) w * vVar ^ stateC (Nat.succ_pos m) w
          else 0) = 0 := by
      intro w hw
      have hpos : 1 ≤ stateC (Nat.succ_pos m) w :=
        stateC_pos (Nat.succ_pos m) (Finset.mem_filter.mp hw).2.1
      split_ifs
      · simp [uVar, vVar, zero_pow (by omega : stateC (Nat.succ_pos m) w ≠ 0)]
      · simp
    have h1 : ∀ w ∈ avSet (m + 1),
        MvPolynomial.eval ![1, 0]
          (if stateB (Nat.succ_pos m) w = true then
            uVar ^ stateA (Nat.succ_pos m) w * vVar ^ stateC (Nat.succ_pos m) w
          else 0) = 0 := by
      intro w hw
      have hpos : 1 ≤ stateC (Nat.succ_pos m) w :=
        stateC_pos (Nat.succ_pos m) (Finset.mem_filter.mp hw).2.1
      split_ifs
      · simp [uVar, vVar, zero_pow (by omega : stateC (Nat.succ_pos m) w ≠ 0)]
      · simp
    rw [Finset.sum_eq_zero h0, Finset.sum_eq_zero h1, add_zero]

/-- Two-catalytic functional equations in `PowerSeries Poly2`. -/
lemma F_eq1 :
    (1 - PowerSeries.C uVar + PowerSeries.X * PowerSeries.C uVar) * F1_ps +
      PowerSeries.X * F0_ps =
    PowerSeries.X * PowerSeries.map (Polynomial.aeval vVar).toRingHom S_ps := by
  have hsub : ∀ k, (Polynomial.aeval vVar).toRingHom (PowerSeries.coeff k S_ps) =
      sub1v (F0_n k + F1_n k) := by
    intro k
    simp only [S_ps, PowerSeries.coeff_mk, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    have hcomp : (Polynomial.aeval vVar).comp (MvPolynomial.aeval ![1, Polynomial.X]) = sub1v := by
      apply MvPolynomial.algHom_ext
      intro i; fin_cases i <;> simp [sub1v]
    exact AlgHom.congr_fun hcomp (F0_n k + F1_n k)
  rw [show (1 - PowerSeries.C uVar + PowerSeries.X * PowerSeries.C uVar) * F1_ps =
    PowerSeries.C (1 - uVar) * F1_ps + PowerSeries.X * (PowerSeries.C uVar * F1_ps) by
      rw [map_sub, map_one]; ring]
  apply PowerSeries.ext
  intro n
  cases n with
  | zero =>
    simp [F0_ps, F1_ps, F0_n, F1_n]
  | succ m =>
    cases m with
    | zero =>
      simp only [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
        PowerSeries.coeff_map, F0_ps, F1_ps, PowerSeries.coeff_mk,
        PowerSeries.coeff_zero_eq_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff, hsub]
      rw [F1_n_one]
      simp [F0_n, F1_n, sub1v]
    | succ k =>
      have hrec := F1_n_succ (Nat.succ_pos k)
      simp only [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
        PowerSeries.coeff_map, F0_ps, F1_ps, PowerSeries.coeff_mk, hsub]
      rw [← map_add]
      exact hrec

lemma F_eq2 :
    ((1 - PowerSeries.X) * PowerSeries.C (uVar - vVar) +
      PowerSeries.X * PowerSeries.C (uVar * vVar)) * F0_ps +
      PowerSeries.X * PowerSeries.C (uVar * vVar ^ 2) * F1_ps =
    PowerSeries.X * PowerSeries.C (vVar * (uVar - vVar)) +
      PowerSeries.X * PowerSeries.C (uVar * vVar) *
        PowerSeries.map (Polynomial.aeval uVar).toRingHom D_ps := by
  have hsub : ∀ k, (Polynomial.aeval uVar).toRingHom (PowerSeries.coeff k D_ps) =
      subuu (F0_n k + uVar * F1_n k) := by
    intro k
    simp only [D_ps, PowerSeries.coeff_mk, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    have hcomp : (Polynomial.aeval uVar).comp (MvPolynomial.aeval ![Polynomial.X, Polynomial.X]) =
        subuu := by
      apply MvPolynomial.algHom_ext
      intro i; fin_cases i <;> simp [subuu]
    exact AlgHom.congr_fun hcomp (F0_n k + uVar * F1_n k)
  rw [show ((1 - PowerSeries.X) * PowerSeries.C (uVar - vVar) +
      PowerSeries.X * PowerSeries.C (uVar * vVar)) * F0_ps =
    PowerSeries.C (uVar - vVar) * F0_ps +
      PowerSeries.X * (PowerSeries.C (uVar * vVar - (uVar - vVar)) * F0_ps) by
      simp only [map_sub]; ring]
  rw [show PowerSeries.X * PowerSeries.C (uVar * vVar ^ 2) * F1_ps =
    PowerSeries.X * (PowerSeries.C (uVar * vVar ^ 2) * F1_ps) by ring]
  rw [show PowerSeries.X * PowerSeries.C (uVar * vVar) *
      PowerSeries.map (Polynomial.aeval uVar).toRingHom D_ps =
    PowerSeries.X * (PowerSeries.C (uVar * vVar) *
      PowerSeries.map (Polynomial.aeval uVar).toRingHom D_ps) by ring]
  apply PowerSeries.ext
  intro n
  cases n with
  | zero =>
    simp [F0_ps, F1_ps, F0_n, F1_n]
  | succ m =>
    cases m with
    | zero =>
      simp only [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
        PowerSeries.coeff_map, F0_ps, F1_ps, PowerSeries.coeff_mk,
        PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_C,
        ← PowerSeries.coeff_zero_eq_constantCoeff, hsub]
      rw [F0_n_one]
      simp [F0_n, F1_n, subuu]
      ring
    | succ k =>
      have hrec := F0_n_succ (Nat.succ_pos k)
      simp only [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
        PowerSeries.coeff_map, F0_ps, F1_ps, PowerSeries.coeff_mk, hsub]
      have hX : PowerSeries.coeff (k + 1) (PowerSeries.C (vVar * (uVar - vVar))) = 0 := by
        rw [PowerSeries.coeff_C, if_neg (by omega)]
      rw [hX, zero_add]
      have hrec' : (uVar - vVar) * F0_n (k + 1 + 1) =
          (uVar - vVar) * F0_n (k + 1) +
          uVar * vVar * (subuu (F0_n (k + 1)) + subuu (uVar * F1_n (k + 1)) -
            (F0_n (k + 1) + vVar * F1_n (k + 1))) := by
        simpa [map_add] using hrec
      linear_combination hrec'

/-- Kernel equation obtained by eliminating `F1_ps` from `F_eq1` and `F_eq2`. -/
lemma kernel_eq :
    K_poly PowerSeries.X (PowerSeries.C uVar) (PowerSeries.C vVar) * F0_ps =
    PowerSeries.X * PowerSeries.C vVar *
      (PowerSeries.X * PowerSeries.C uVar * PowerSeries.C vVar *
          PowerSeries.map (Polynomial.aeval vVar).toRingHom S_ps -
        (1 - PowerSeries.C uVar + PowerSeries.X * PowerSeries.C uVar) * PowerSeries.C uVar *
          PowerSeries.map (Polynomial.aeval uVar).toRingHom D_ps -
        (1 - PowerSeries.C uVar + PowerSeries.X * PowerSeries.C uVar) *
          (PowerSeries.C uVar - PowerSeries.C vVar)) := by
  have h1 := F_eq1
  have h2 := F_eq2
  unfold K_poly
  have hC1 : PowerSeries.C (uVar - vVar) = PowerSeries.C uVar - PowerSeries.C vVar := map_sub _ _ _
  have hC2 : PowerSeries.C (uVar * vVar) = PowerSeries.C uVar * PowerSeries.C vVar := map_mul _ _ _
  have hC3 : PowerSeries.C (uVar * vVar ^ 2) = PowerSeries.C uVar * PowerSeries.C vVar ^ 2 := by
    rw [map_mul, map_pow]
  have hC4 : PowerSeries.C (vVar * (uVar - vVar)) =
      PowerSeries.C vVar * (PowerSeries.C uVar - PowerSeries.C vVar) := by
    rw [map_mul, map_sub]
  rw [hC1, hC2, hC3, hC4] at h2
  linear_combination
    PowerSeries.X * PowerSeries.C uVar * PowerSeries.C vVar ^ 2 * h1 -
    (1 - PowerSeries.C uVar + PowerSeries.X * PowerSeries.C uVar) * h2

/-! ### Construction of the Vieta pair `(u1, v1)` over `RatFunc ℚ` -/

abbrev KRat := RatFunc ℚ
noncomputable def vRat : KRat := RatFunc.X

lemma vRat_ne_zero : vRat ≠ 0 := by
  unfold vRat
  exact RatFunc.X_ne_zero

lemma one_sub_vRat_ne_zero : (1 : KRat) - vRat ≠ 0 := by
  intro h
  have h1 : (RatFunc.X : RatFunc ℚ) = 1 := by
    unfold vRat at h; linear_combination -h
  have h2 : (Polynomial.X : Polynomial ℚ) = 1 := by
    apply (RatFunc.algebraMap_injective ℚ)
    simpa [RatFunc.algebraMap_X] using h1
  have h3 := congrArg (Polynomial.eval 0) h2
  simp at h3

/-- Inverse of `1 - X` in `PowerSeries R`. -/
def invOneSubX {R : Type*} [CommRing R] : PowerSeries R := PowerSeries.mk fun _ => 1

lemma one_sub_X_mul_invOneSubX {R : Type*} [CommRing R] :
    (1 - PowerSeries.X) * (invOneSubX : PowerSeries R) = 1 := by
  apply PowerSeries.ext; intro n
  rw [sub_mul, one_mul]
  cases n with
  | zero => simp [invOneSubX]
  | succ m => simp [invOneSubX, PowerSeries.coeff_succ_X_mul]

/-- Inverse of `1 - X + X * v` in `PowerSeries (Polynomial ℚ)`. -/
noncomputable def inv1mxv : PowerSeries (Polynomial ℚ) :=
  PowerSeries.mk fun n => (1 - Polynomial.X) ^ n

lemma one_sub_X_add_Xv_mul_inv1mxv :
    (1 - PowerSeries.X + PowerSeries.X * PowerSeries.C Polynomial.X) * inv1mxv = 1 := by
  have h1 : (1 - PowerSeries.X + PowerSeries.X * PowerSeries.C Polynomial.X :
      PowerSeries (Polynomial ℚ)) =
      1 - PowerSeries.X * PowerSeries.C (1 - Polynomial.X) := by
    rw [map_sub, map_one]; ring
  rw [h1]
  apply PowerSeries.ext; intro n
  rw [sub_mul, one_mul, mul_assoc]
  cases n with
  | zero => simp [inv1mxv]
  | succ m =>
    rw [map_sub, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_one,
      if_neg (Nat.succ_ne_zero m)]
    simp only [inv1mxv, PowerSeries.coeff_mk]
    rw [pow_succ']
    ring

/-- `W0_ps ∈ PowerSeries (Polynomial ℚ)` such that `x * W(v) = 1/(v - 1) + W0_ps(x, v)`. -/
noncomputable def W0_ps : PowerSeries (Polynomial ℚ) :=
  PowerSeries.X ^ 2 * PowerSeries.C Polynomial.X * S_ps -
  PowerSeries.X ^ 2 * PowerSeries.C Polynomial.X *
    (PowerSeries.X * PowerSeries.C Polynomial.X - 1) * invOneSubX +
  (1 - PowerSeries.X) *
    (PowerSeries.X * (1 - PowerSeries.X) +
      (1 - PowerSeries.X + PowerSeries.X ^ 2) * PowerSeries.C Polynomial.X) * inv1mxv ^ 2

/-- `c1_ps ∈ PowerSeries ℚ`, chosen to cancel the `(v - 1)^(-1)` pole of `Phi(v)`. -/
noncomputable def c1_ps : PowerSeries ℚ :=
  PowerSeries.X ^ 3 * A_ps +
  (3 * PowerSeries.X - 8 * PowerSeries.X ^ 2 + 10 * PowerSeries.X ^ 3 - 6 * PowerSeries.X ^ 4) *
    invOneSubX

/-- Evaluation of `eval2PS` on `map (aeval vVar) S_ps` and `map (aeval uVar) D_ps`. -/
lemma eval2PS_map_S {K : Type*} [CommRing K] [Algebra ℚ K] (g1 g2 : PowerSeries K) :
    eval2PS g1 g2 (PowerSeries.map (Polynomial.aeval vVar).toRingHom S_ps) = eval1PS g2 S_ps := by
  apply PowerSeries.ext; intro n
  rw [eval1PS_coeff]
  simp only [eval2PS, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    PowerSeries.coeff_mk, PowerSeries.coeff_map]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  have hcomp : (MvPolynomial.aeval ![g1, g2]).comp (Polynomial.aeval vVar) =
      Polynomial.aeval (R := ℚ) g2 := by
    apply Polynomial.algHom_ext; simp [vVar]
  exact AlgHom.congr_fun hcomp (PowerSeries.coeff k S_ps)

lemma eval2PS_map_D {K : Type*} [CommRing K] [Algebra ℚ K] (g1 g2 : PowerSeries K) :
    eval2PS g1 g2 (PowerSeries.map (Polynomial.aeval uVar).toRingHom D_ps) = eval1PS g1 D_ps := by
  apply PowerSeries.ext; intro n
  rw [eval1PS_coeff]
  simp only [eval2PS, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    PowerSeries.coeff_mk, PowerSeries.coeff_map]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  have hcomp : (MvPolynomial.aeval ![g1, g2]).comp (Polynomial.aeval uVar) =
      Polynomial.aeval (R := ℚ) g1 := by
    apply Polynomial.algHom_ext; simp [uVar]
  exact AlgHom.congr_fun hcomp (PowerSeries.coeff k D_ps)

lemma eval1PS_C_poly {K : Type*} [CommRing K] [Algebra ℚ K] (g : PowerSeries K) (p : Polynomial ℚ) :
    eval1PS g (PowerSeries.C p) = Polynomial.aeval g p := by
  apply PowerSeries.ext; intro n
  rw [eval1PS_coeff]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro k _ hk; simp [PowerSeries.coeff_C, hk]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos n)) h

lemma eval1PS_X {K : Type*} [CommRing K] [Algebra ℚ K] (g : PowerSeries K) :
    eval1PS g PowerSeries.X = PowerSeries.X := by
  simp [eval1PS, eval2PS_X]

lemma eval1PS_invOneSubX {K : Type*} [CommRing K] [Algebra ℚ K] (g : PowerSeries K) :
    (1 - PowerSeries.X) * eval1PS g invOneSubX = 1 := by
  have h := congrArg (eval1PS g) (one_sub_X_mul_invOneSubX (R := Polynomial ℚ))
  simpa [map_mul, map_sub, map_one, eval1PS_X] using h

lemma eval1PS_inv1mxv {K : Type*} [CommRing K] [Algebra ℚ K] (g : PowerSeries K) :
    (1 - PowerSeries.X + PowerSeries.X * g) * eval1PS g inv1mxv = 1 := by
  have h := congrArg (eval1PS g) one_sub_X_add_Xv_mul_inv1mxv
  simpa [map_mul, map_add, map_sub, map_one, eval1PS_X, eval1PS_C_poly] using h

/-- In `FractionRing (PowerSeries K)`, whenever `K_poly X g1 g2 = 0` with nonzero denominators,
`xW_of g2 = xW_tilde_of g1` and `xJ_of g2 = xI_of g1`. -/
lemma kernel_invariant_step {K : Type*} [Field K] [Algebra ℚ K]
    (g1 g2 : PowerSeries K)
    (hK : K_poly PowerSeries.X g1 g2 = 0)
    (hg1 : g1 ≠ 0) (hg2 : g2 ≠ 0)
    (hg1_sub : g1 - 1 ≠ 0) (hg2_sub : g2 - 1 ≠ 0)
    (h1mxu : 1 - g1 + PowerSeries.X * g1 ≠ 0)
    (h1mxv : 1 - PowerSeries.X + PowerSeries.X * g2 ≠ 0) :
    let F := FractionRing (PowerSeries K)
    let emb := algebraMap (PowerSeries K) F
    let x := emb PowerSeries.X
    let u := emb g1
    let v := emb g2
    (1 / (v - 1) + emb (eval1PS g2 W0_ps) =
      x * (1 - u + x * u) * emb (eval1PS g1 D_ps) -
        emb (PB2_poly PowerSeries.X g1) / ((1 - x) * emb (DB_poly PowerSeries.X g1))) ∧
    (emb (N_poly PowerSeries.X g2) / ((1 - x) * v ^ 2 * emb (DA_poly PowerSeries.X g2)) =
      emb (MI_poly PowerSeries.X g1) / ((1 - x) * u ^ 2 * emb (DB_poly PowerSeries.X g1))) := by
  intro F emb x u v
  have hinj : Function.Injective emb := IsFractionRing.injective (PowerSeries K) F
  have hx_ne : x ≠ 0 := by
    intro h; exact PowerSeries.X_ne_zero (hinj (by simpa [x] using h))
  have h1mx_ne : (1 : F) - x ≠ 0 := by
    intro h
    have h0 : (1 : PowerSeries K) - PowerSeries.X = 0 := hinj (by simpa [x] using h)
    have hc := congrArg (PowerSeries.coeff 0) h0
    simp at hc
  have hu_ne : u ≠ 0 := fun h => hg1 (hinj (by simpa [u] using h))
  have hv_ne : v ≠ 0 := fun h => hg2 (hinj (by simpa [v] using h))
  have hu1_ne : u - 1 ≠ 0 := fun h => hg1_sub (hinj (by simpa [u] using h))
  have hv1_ne : v - 1 ≠ 0 := fun h => hg2_sub (hinj (by simpa [v] using h))
  have h1mxu_ne : 1 - u + x * u ≠ 0 := fun h => h1mxu (hinj (by simpa [x, u] using h))
  have h1mxv_ne : 1 - x + x * v ≠ 0 := fun h => h1mxv (hinj (by simpa [x, v] using h))
  have hDA_ne : emb (DA_poly PowerSeries.X g2) ≠ 0 := by
    unfold DA_poly; simp only [map_mul, map_pow, map_sub, map_add, map_one]
    exact mul_ne_zero hv1_ne (pow_ne_zero 2 h1mxv_ne)
  have hDB_ne : emb (DB_poly PowerSeries.X g1) ≠ 0 := by
    unfold DB_poly; simp only [map_mul, map_pow, map_sub, map_add, map_one]
    exact mul_ne_zero (pow_ne_zero 2 hu1_ne) h1mxu_ne
  have hK_F : K_poly x u v = 0 := by
    have := congrArg emb hK
    simpa [K_poly, x, u, v] using this
  -- Part 2: Canonical invariant J(g2) = I(g1)
  have hInv : emb (N_poly PowerSeries.X g2) / ((1 - x) * v ^ 2 * emb (DA_poly PowerSeries.X g2)) =
      emb (MI_poly PowerSeries.X g1) / ((1 - x) * u ^ 2 * emb (DB_poly PowerSeries.X g1)) := by
    have hpoly := invariant_identity x u v
    rw [hK_F, mul_zero] at hpoly
    rw [div_eq_div_iff (mul_ne_zero (mul_ne_zero h1mx_ne (pow_ne_zero 2 hv_ne)) hDA_ne)
      (mul_ne_zero (mul_ne_zero h1mx_ne (pow_ne_zero 2 hu_ne)) hDB_ne)]
    have hN : emb (N_poly PowerSeries.X g2) = N_poly x v := by
      unfold N_poly; simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_ofNat, x, v]
    have hMI : emb (MI_poly PowerSeries.X g1) = MI_poly x u := by
      unfold MI_poly; simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_ofNat, x, u]
    have hDA : emb (DA_poly PowerSeries.X g2) = DA_poly x v := by
      unfold DA_poly; simp only [map_add, map_sub, map_mul, map_pow, map_one, x, v]
    have hDB : emb (DB_poly PowerSeries.X g1) = DB_poly x u := by
      unfold DB_poly; simp only [map_add, map_sub, map_mul, map_pow, map_one, x, u]
    rw [hN, hMI, hDA, hDB]
    linear_combination (1 - x) * hpoly
  -- Part 1: xW(g2) = xW_tilde(g1)
  have hW : 1 / (v - 1) + emb (eval1PS g2 W0_ps) =
      x * (1 - u + x * u) * emb (eval1PS g1 D_ps) -
        emb (PB2_poly PowerSeries.X g1) / ((1 - x) * emb (DB_poly PowerSeries.X g1)) := by
    have hkeq := congrArg (eval2PS g1 g2) kernel_eq
    have hKL : eval2PS g1 g2 (K_poly PowerSeries.X (PowerSeries.C uVar) (PowerSeries.C vVar)) = 0 := by
      unfold K_poly at hK ⊢
      simpa only [map_sub, map_add, map_mul, map_pow, map_one, eval2PS_X, eval2PS_C, uVar, vVar,
        MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] using hK
    rw [map_mul, hKL, zero_mul] at hkeq
    simp only [map_mul, map_sub, map_add, map_one, eval2PS_X, eval2PS_C, eval2PS_map_S,
      eval2PS_map_D] at hkeq
    simp only [uVar, vVar, MvPolynomial.aeval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] at hkeq
    have hkeq_F := congrArg emb hkeq
    simp only [map_zero, map_mul, map_sub, map_add, map_one] at hkeq_F
    set S_val : F := emb (eval1PS g2 S_ps)
    set D_val : F := emb (eval1PS g1 D_ps)
    have hker : x * u * v * S_val - (1 - u + x * u) * u * D_val - (1 - u + x * u) * (u - v) = 0 := by
      have hxv : x * v ≠ 0 := mul_ne_zero hx_ne hv_ne
      exact (mul_eq_zero.mp hkeq_F.symm).resolve_left hxv
    have hinv1 : emb (eval1PS g2 invOneSubX) = 1 / (1 - x) := by
      have h := congrArg emb (eval1PS_invOneSubX g2)
      simp only [map_mul, map_sub, map_one] at h
      exact eq_one_div_of_mul_eq_one_right (by simpa [x] using h)
    have hinv2 : emb (eval1PS g2 inv1mxv) = 1 / (1 - x + x * v) := by
      have h := congrArg emb (eval1PS_inv1mxv g2)
      simp only [map_mul, map_add, map_sub, map_one] at h
      exact eq_one_div_of_mul_eq_one_right (by simpa [x, v] using h)
    have hW0_F : emb (eval1PS g2 W0_ps) =
        x ^ 2 * v * S_val -
        x ^ 2 * v * (x * v - 1) * (1 / (1 - x)) +
        (1 - x) * (x * (1 - x) + (1 - x + x ^ 2) * v) * (1 / (1 - x + x * v)) ^ 2 := by
      unfold W0_ps
      simp only [map_add, map_sub, map_mul, map_pow, map_one, eval1PS_X, eval1PS_C_poly,
        Polynomial.aeval_X, hinv1, hinv2]
      rfl
    rw [hW0_F]
    have hdec := decoupling_identity x u v
    rw [hK_F, mul_zero] at hdec
    have hPB2 : emb (PB2_poly PowerSeries.X g1) = PB2_poly x u := by
      unfold PB2_poly; simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_ofNat, x, u]
    have hDB : emb (DB_poly PowerSeries.X g1) = DB_poly x u := by
      unfold DB_poly; simp only [map_add, map_sub, map_mul, map_pow, map_one, x, u]
    rw [hPB2, hDB]
    -- Pure field identity in F over variables x, u, v, S_val, D_val!
    have hW_alg : ∀ (x u v S_val D_val : F),
        u ≠ 0 → v - 1 ≠ 0 → 1 - x ≠ 0 → 1 - x + x * v ≠ 0 → DB_poly x u ≠ 0 →
        K_poly x u v = 0 →
        x * u * v * S_val - (1 - u + x * u) * u * D_val - (1 - u + x * u) * (u - v) = 0 →
        1 / (v - 1) +
          (x ^ 2 * v * S_val - x ^ 2 * v * (x * v - 1) * (1 / (1 - x)) +
            (1 - x) * (x * (1 - x) + (1 - x + x ^ 2) * v) * (1 / (1 - x + x * v)) ^ 2) =
        x * (1 - u + x * u) * D_val - PB2_poly x u / ((1 - x) * DB_poly x u) := by
      intro x u v S_val D_val hu hv1 h1mx h1mxv hDB0 hK0 hker0
      have hdec0 := decoupling_identity x u v
      rw [hK0, mul_zero] at hdec0
      have hden0 : u * (v - 1) * (1 - x) * (1 - x + x * v) ^ 2 * DB_poly x u ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hu hv1) h1mx) (pow_ne_zero 2 h1mxv)) hDB0
      apply mul_left_cancel₀ hden0
      have h1 : (u * (v - 1) * (1 - x) * (1 - x + x * v) ^ 2 * DB_poly x u) * (1 / (v - 1)) =
          u * (1 - x) * (1 - x + x * v) ^ 2 * DB_poly x u := by
        rw [show u * (v - 1) * (1 - x) * (1 - x + x * v) ^ 2 * DB_poly x u =
          (u * (1 - x) * (1 - x + x * v) ^ 2 * DB_poly x u) * (v - 1) by ring,
          mul_one_div, mul_div_cancel_right₀ _ hv1]
      have h2 : (u * (v - 1) * (1 - x) * (1 - x + x * v) ^ 2 * DB_poly x u) * (1 / (1 - x)) =
          u * (v - 1) * (1 - x + x * v) ^ 2 * DB_poly x u := by
        rw [show u * (v - 1) * (1 - x) * (1 - x + x * v) ^ 2 * DB_poly x u =
          (u * (v - 1) * (1 - x + x * v) ^ 2 * DB_poly x u) * (1 - x) by ring,
          mul_one_div, mul_div_cancel_right₀ _ h1mx]
      have h3 : (u * (v - 1) * (1 - x) * (1 - x + x * v) ^ 2 * DB_poly x u) * (1 / (1 - x + x * v)) ^ 2 =
          u * (v - 1) * (1 - x) * DB_poly x u := by
        rw [one_div_pow, show u * (v - 1) * (1 - x) * (1 - x + x * v) ^ 2 * DB_poly x u =
          (u * (v - 1) * (1 - x) * DB_poly x u) * (1 - x + x * v) ^ 2 by ring,
          mul_one_div, mul_div_cancel_right₀ _ (pow_ne_zero 2 h1mxv)]
      have h4 : (u * (v - 1) * (1 - x) * (1 - x + x * v) ^ 2 * DB_poly x u) *
          (PB2_poly x u / ((1 - x) * DB_poly x u)) =
          u * (v - 1) * (1 - x + x * v) ^ 2 * PB2_poly x u := by
        rw [show u * (v - 1) * (1 - x) * (1 - x + x * v) ^ 2 * DB_poly x u =
          (u * (v - 1) * (1 - x + x * v) ^ 2) * ((1 - x) * DB_poly x u) by ring,
          mul_assoc, mul_div_cancel₀ _ (mul_ne_zero h1mx hDB0)]
      set D := u * (v - 1) * (1 - x) * (1 - x + x * v) ^ 2 * DB_poly x u
      rw [mul_add, mul_add, mul_sub]
      rw [h1,
        show D * (x ^ 2 * v * (x * v - 1) * (1 / (1 - x))) =
          x ^ 2 * v * (x * v - 1) * (D * (1 / (1 - x))) by ring, h2,
        show D * ((1 - x) * (x * (1 - x) + (1 - x + x ^ 2) * v) * (1 / (1 - x + x * v)) ^ 2) =
          (1 - x) * (x * (1 - x) + (1 - x + x ^ 2) * v) * (D * (1 / (1 - x + x * v)) ^ 2) by ring,
        h3, mul_sub D, h4]
      dsimp only [D]
      unfold PA2_poly DA_poly at hdec0
      unfold DB_poly at hdec0 ⊢
      unfold K_poly at hK0
      linear_combination
        x * (1 - x) * (v - 1) * (1 - x + x * v) ^ 2 * ((u - 1) ^ 2 * (1 - u + x * u)) * hker0 -
        u * hdec0 -
        x * (v - 1) * (1 - x + x * v) ^ 2 * ((u - 1) ^ 2 * (1 - u + x * u)) * hK0
    exact hW_alg x u v S_val D_val hu_ne hv1_ne h1mx_ne h1mxv_ne (hDB ▸ hDB_ne) hK_F hker
  exact ⟨hW, hInv⟩

/-- Recursive coefficients of `w(x) = 1 + ...` in `PowerSeries KRat` such that
`u1 = 1 + x * w` satisfies `K_poly x u1 vRat = 0`. -/
noncomputable def wCoeff : ℕ → KRat
  | 0 => 1
  | n + 1 =>
    let Cterm : KRat := match h : n with
      | 0 => vRat ^ 2
      | m + 1 => vRat ^ 2 * wCoeff m
    wCoeff n + (1 - vRat)⁻¹ *
      ((∑ k : Fin n,
        (wCoeff k.1 - wCoeff (k.1 + 1)) *
        (match h : n - 1 - k.1 with
          | 0 => 2 * vRat - 1 + wCoeff 0
          | m + 1 => wCoeff (m + 1) + (vRat - 1) * wCoeff m)) - Cterm)
termination_by n => n
decreasing_by
  all_goals
    try (have := k.isLt; omega)
    try omega

noncomputable def w_ps : PowerSeries KRat := PowerSeries.mk wCoeff
noncomputable def u1_ps : PowerSeries KRat := 1 + PowerSeries.X * w_ps

lemma K_poly_u1_vRat : K_poly PowerSeries.X u1_ps (PowerSeries.C vRat) = 0 := by
  let A_ps : PowerSeries KRat := 1 - w_ps + PowerSeries.X * w_ps
  let B_ps : PowerSeries KRat :=
    PowerSeries.C (1 - vRat) +
    PowerSeries.X * (PowerSeries.C (2 * vRat - 1) + w_ps) +
    PowerSeries.X ^ 2 * (PowerSeries.C (vRat - 1) * w_ps)
  have hK_eq : K_poly PowerSeries.X u1_ps (PowerSeries.C vRat) =
      PowerSeries.X * (PowerSeries.X * (1 + PowerSeries.X * w_ps) * PowerSeries.C (vRat ^ 2) -
        A_ps * B_ps) := by
    unfold K_poly u1_ps A_ps B_ps
    simp only [map_sub, map_add, map_mul, map_pow, map_one, map_ofNat]
    ring
  rw [hK_eq]
  suffices hzero : PowerSeries.X * (1 + PowerSeries.X * w_ps) * PowerSeries.C (vRat ^ 2) -
      A_ps * B_ps = 0 by
    rw [hzero, mul_zero]
  have hA0 : PowerSeries.coeff 0 A_ps = 0 := by
    simp [A_ps, w_ps, wCoeff]
  have hA_succ : ∀ m, PowerSeries.coeff (m + 1) A_ps = wCoeff m - wCoeff (m + 1) := by
    intro m; simp [A_ps, w_ps, PowerSeries.coeff_succ_X_mul]; ring
  have hB0 : PowerSeries.coeff 0 B_ps = 1 - vRat := by
    simp [B_ps, pow_two, mul_assoc]
  have hB1 : PowerSeries.coeff 1 B_ps = 2 * vRat - 1 + wCoeff 0 := by
    rw [show B_ps = PowerSeries.C (1 - vRat) + PowerSeries.X * (PowerSeries.C (2 * vRat - 1) + w_ps) +
      PowerSeries.X * (PowerSeries.X * (PowerSeries.C (vRat - 1) * w_ps)) by
        dsimp only [B_ps]; ring]
    rw [map_add, map_add, PowerSeries.coeff_C, if_neg (by omega), zero_add,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul, map_add,
      PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_C,
      map_mul, PowerSeries.constantCoeff_X, zero_mul, add_zero]
    simp [w_ps]
  have hB_succ2 : ∀ m, PowerSeries.coeff (m + 2) B_ps =
      wCoeff (m + 1) + (vRat - 1) * wCoeff m := by
    intro m
    rw [show B_ps = PowerSeries.C (1 - vRat) + PowerSeries.X * (PowerSeries.C (2 * vRat - 1) + w_ps) +
      PowerSeries.X * (PowerSeries.X * (PowerSeries.C (vRat - 1) * w_ps)) by
        dsimp only [B_ps]; ring]
    rw [map_add, map_add, PowerSeries.coeff_C, if_neg (by omega), zero_add,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul,
      map_add, PowerSeries.coeff_C, if_neg (by omega), zero_add, PowerSeries.coeff_C_mul]
    simp [w_ps]
  apply PowerSeries.ext; intro n
  cases n with
  | zero =>
    rw [map_sub, map_zero, PowerSeries.coeff_zero_eq_constantCoeff,
      map_mul, map_mul, map_mul,
      PowerSeries.constantCoeff_X, zero_mul, zero_mul,
      ← PowerSeries.coeff_zero_eq_constantCoeff, hA0, zero_mul, sub_zero]
  | succ m =>
    rw [map_sub, map_zero]
    have hAB : PowerSeries.coeff (m + 1) (A_ps * B_ps) =
        (wCoeff m - wCoeff (m + 1)) * (1 - vRat) +
          ∑ k : Fin m,
            PowerSeries.coeff (k.1 + 1) A_ps * PowerSeries.coeff (m - k.1) B_ps := by
      rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => PowerSeries.coeff i A_ps * PowerSeries.coeff j B_ps) (m + 1)]
      rw [Finset.sum_range_succ, Finset.sum_range_succ']
      rw [hA0, zero_mul, add_zero, Nat.sub_self, hA_succ m, hB0, add_comm]
      congr 1
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hsub : m + 1 - (k.1 + 1) = m - k.1 := by omega
      rw [hsub]
    have hCterm : PowerSeries.coeff (m + 1)
        (PowerSeries.X * (1 + PowerSeries.X * w_ps) * PowerSeries.C (vRat ^ 2)) =
        match m with | 0 => vRat ^ 2 | k + 1 => vRat ^ 2 * wCoeff k := by
      rw [mul_assoc, PowerSeries.coeff_succ_X_mul, mul_comm, PowerSeries.coeff_C_mul]
      cases m with
      | zero => simp [w_ps]
      | succ k => simp [w_ps, PowerSeries.coeff_succ_X_mul]
    rw [hAB, hCterm]
    have hsum_eq : ∑ k : Fin m,
        PowerSeries.coeff (k.1 + 1) A_ps * PowerSeries.coeff (m - k.1) B_ps =
        ∑ k : Fin m,
          (wCoeff k.1 - wCoeff (k.1 + 1)) *
          (match m - 1 - k.1 with
            | 0 => 2 * vRat - 1 + wCoeff 0
            | j + 1 => wCoeff (j + 1) + (vRat - 1) * wCoeff j) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      have hk := k.isLt
      rw [hA_succ k.1]
      congr 1
      cases hd : m - 1 - k.1 with
      | zero =>
        have h1 : m - k.1 = 1 := by omega
        rw [h1]; exact hB1
      | succ j =>
        have h2 : m - k.1 = j + 2 := by omega
        rw [h2]; exact hB_succ2 j
    rw [hsum_eq]
    have h1mv := one_sub_vRat_ne_zero
    have hw_m : wCoeff (m + 1) = wCoeff m + (1 - vRat)⁻¹ *
        ((∑ k : Fin m,
          (wCoeff k.1 - wCoeff (k.1 + 1)) *
          (match m - 1 - k.1 with
            | 0 => 2 * vRat - 1 + wCoeff 0
            | j + 1 => wCoeff (j + 1) + (vRat - 1) * wCoeff j)) -
          (match m with | 0 => vRat ^ 2 | j + 1 => vRat ^ 2 * wCoeff j)) := by
      conv_lhs => unfold wCoeff
      dsimp only
      congr 2; congr 1
      · refine Finset.sum_congr rfl fun k _ => ?_
        congr 1
        cases m - 1 - k.1 <;> rfl
      · cases m <;> rfl
    rw [hw_m]
    field_simp [h1mv]
    ring

noncomputable def q_ps : PowerSeries KRat :=
  PowerSeries.mk fun n => PowerSeries.coeff (n + 2) (1 - u1_ps + PowerSeries.X * u1_ps)

lemma one_sub_u1_add_Xu1_eq :
    1 - u1_ps + PowerSeries.X * u1_ps = PowerSeries.X ^ 2 * q_ps := by
  apply PowerSeries.ext; intro n
  cases n with
  | zero => simp [u1_ps, w_ps, wCoeff, pow_two]
  | succ m =>
    cases m with
    | zero =>
      simp [u1_ps, w_ps, wCoeff, pow_two, mul_assoc, PowerSeries.coeff_succ_X_mul]
    | succ k =>
      simp [q_ps, pow_two, mul_assoc, PowerSeries.coeff_succ_X_mul]

lemma q_ps_coeff_zero : PowerSeries.coeff 0 q_ps = vRat ^ 2 / (1 - vRat) := by
  have hw1 : wCoeff 1 = 1 - vRat ^ 2 / (1 - vRat) := by
    conv_lhs => unfold wCoeff
    simp [wCoeff, div_eq_inv_mul]
    ring
  simp only [q_ps, PowerSeries.coeff_mk, zero_add, u1_ps]
  have h : 1 - (1 + PowerSeries.X * w_ps) + PowerSeries.X * (1 + PowerSeries.X * w_ps) =
      PowerSeries.X * (1 - w_ps + PowerSeries.X * w_ps) := by ring
  rw [h, PowerSeries.coeff_succ_X_mul]
  simp only [map_add, map_sub, PowerSeries.coeff_one, w_ps, PowerSeries.coeff_mk,
    PowerSeries.coeff_succ_X_mul, wCoeff, hw1]
  simp

noncomputable def v1_ps : PowerSeries KRat :=
  -(1 - PowerSeries.X) * q_ps * PowerSeries.C (vRat⁻¹)

lemma v1_ps_coeff_zero : PowerSeries.coeff 0 v1_ps = vRat / (vRat - 1) := by
  have hq : PowerSeries.constantCoeff q_ps = vRat ^ 2 / (1 - vRat) := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff]; exact q_ps_coeff_zero
  rw [PowerSeries.coeff_zero_eq_constantCoeff]
  simp only [v1_ps, map_mul, map_neg, map_sub, map_one, PowerSeries.constantCoeff_X, sub_zero,
    PowerSeries.constantCoeff_C, hq]
  have hv := vRat_ne_zero
  have h1 := one_sub_vRat_ne_zero
  have h2 : vRat - 1 ≠ 0 := by intro h; exact h1 (by linear_combination -h)
  field_simp [hv, h1, h2]
  ring

lemma K_poly_u1_v1 : K_poly PowerSeries.X u1_ps v1_ps = 0 := by
  have hK0 := K_poly_u1_vRat
  have hv_prod : PowerSeries.C vRat * v1_ps = -(1 - PowerSeries.X) * q_ps := by
    unfold v1_ps
    rw [mul_left_comm, ← map_mul, mul_inv_cancel₀ vRat_ne_zero, map_one]
    ring
  have h1mu := one_sub_u1_add_Xu1_eq
  -- Quadratic Vieta identity: v * K(x, u, v1) - v1 * K(x, u, v) =
  --   u * (x^2 * v * v1 + (1 - u + x*u)*(1 - x)) * (v1 - v) = 0!
  have hvieta : PowerSeries.C vRat * K_poly PowerSeries.X u1_ps v1_ps -
      v1_ps * K_poly PowerSeries.X u1_ps (PowerSeries.C vRat) =
      u1_ps * (PowerSeries.X ^ 2 * (PowerSeries.C vRat * v1_ps) +
        (1 - u1_ps + PowerSeries.X * u1_ps) * (1 - PowerSeries.X)) *
        (v1_ps - PowerSeries.C vRat) := by
    unfold K_poly; ring
  rw [hK0, mul_zero, sub_zero, hv_prod, h1mu] at hvieta
  have hrhs : PowerSeries.X ^ 2 * (-(1 - PowerSeries.X) * q_ps) +
      PowerSeries.X ^ 2 * q_ps * (1 - PowerSeries.X) = 0 := by ring
  rw [hrhs, mul_zero, zero_mul] at hvieta
  have hCv : PowerSeries.C vRat ≠ (0 : PowerSeries KRat) := by
    intro h; exact vRat_ne_zero (by simpa using congrArg (PowerSeries.coeff 0) h)
  exact (mul_eq_zero.mp hvieta).resolve_left hCv

/-! ### Tutte's invariant lemma: `Phi(v)` is independent of `v` -/

lemma poly_invariant_mobius (P : Polynomial ℚ)
    (h : Polynomial.aeval vRat P = Polynomial.aeval (vRat / (vRat - 1)) P) :
    P = Polynomial.C (P.coeff 0) := by
  by_contra hne
  have hdeg : 0 < P.natDegree := by
    by_contra h0
    have hd0 : P.natDegree = 0 := by omega
    exact hne (Polynomial.eq_C_of_natDegree_eq_zero hd0)
  let d := P.natDegree
  -- Multiply by (vRat - 1)^d in RatFunc ℚ, then pull back to Polynomial ℚ!
  have hmul : (vRat - 1) ^ d * Polynomial.aeval vRat P =
      ∑ i ∈ Finset.range (d + 1),
        (algebraMap ℚ KRat (P.coeff i)) * vRat ^ i * (vRat - 1) ^ (d - i) := by
    rw [h, Polynomial.aeval_eq_sum_range, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [Finset.mem_range] at hi
    have h2 : vRat - 1 ≠ 0 := fun h0 => one_sub_vRat_ne_zero (by linear_combination -h0)
    rw [div_pow]
    have hpow : (vRat - 1) ^ d = (vRat - 1) ^ (d - i) * (vRat - 1) ^ i := by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]
    rw [hpow, Algebra.smul_def]
    field_simp [h2]
  let LHS_p : Polynomial ℚ := (Polynomial.X - 1) ^ d * P
  let RHS_p : Polynomial ℚ := ∑ i ∈ Finset.range (d + 1),
    Polynomial.C (P.coeff i) * Polynomial.X ^ i * (Polynomial.X - 1) ^ (d - i)
  have heq_p : LHS_p = RHS_p := by
    apply RatFunc.algebraMap_injective ℚ
    have hL : algebraMap (Polynomial ℚ) KRat LHS_p = (vRat - 1) ^ d * Polynomial.aeval vRat P := by
      simp only [LHS_p, map_mul, map_pow, map_sub, map_one, RatFunc.algebraMap_X, vRat]
      congr 1
      have hcomp : (Polynomial.aeval (RatFunc.X : KRat)).toRingHom =
          algebraMap (Polynomial ℚ) KRat := by
        apply Polynomial.ringHom_ext'
        · ext q; simp
        · simp [RatFunc.algebraMap_X]
      exact (RingHom.congr_fun hcomp P).symm
    have hR : algebraMap (Polynomial ℚ) KRat RHS_p =
        ∑ i ∈ Finset.range (d + 1),
          (algebraMap ℚ KRat (P.coeff i)) * vRat ^ i * (vRat - 1) ^ (d - i) := by
      simp only [RHS_p, map_sum, map_mul, map_pow, map_sub, map_one,
        RatFunc.algebraMap_X, vRat]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hC : algebraMap (Polynomial ℚ) KRat (Polynomial.C (P.coeff i)) =
          algebraMap ℚ KRat (P.coeff i) :=
        (IsScalarTower.algebraMap_apply ℚ (Polynomial ℚ) KRat (P.coeff i)).symm
      rw [hC]
    rw [hL, hR, hmul]
  have hev1 := congrArg (Polynomial.eval 1) heq_p
  have hL1 : Polynomial.eval 1 LHS_p = 0 := by
    simp [LHS_p, zero_pow (by omega : d ≠ 0)]
  have hR1 : Polynomial.eval 1 RHS_p = P.leadingCoeff := by
    simp only [RHS_p, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_one,
      one_pow, mul_one, sub_self]
    rw [Finset.sum_eq_single d]
    · rw [Nat.sub_self, pow_zero, mul_one]; rfl
    · intro i hi hne_i
      simp only [Finset.mem_range] at hi
      rw [zero_pow (by omega : d - i ≠ 0), mul_zero]
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self d)) hnot
  rw [hL1, hR1] at hev1
  have hlc : P.leadingCoeff ≠ 0 := by
    intro h0
    have hP0 : P = 0 := Polynomial.leadingCoeff_eq_zero.mp h0
    exact hne (by simp [hP0])
  exact hlc hev1.symm

lemma invariant_const_of_mobius (Φ : PowerSeries (Polynomial ℚ))
    (h : eval1PS (PowerSeries.C vRat) Φ = eval1PS v1_ps Φ) :
    ∃ c : PowerSeries ℚ, Φ = PowerSeries.map Polynomial.C c := by
  have haeval_C : ∀ (P : Polynomial ℚ),
      Polynomial.aeval (PowerSeries.C vRat) P = PowerSeries.C (Polynomial.aeval (R := ℚ) vRat P) := by
    intro P
    have hcomp : (Polynomial.aeval (R := ℚ) (PowerSeries.C vRat)).toRingHom =
        (PowerSeries.C (R := KRat)).comp (Polynomial.aeval (R := ℚ) vRat).toRingHom := by
      apply Polynomial.ringHom_ext'
      · ext q n
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          Polynomial.aeval_C]
        exact congrArg (PowerSeries.coeff n)
          (IsScalarTower.algebraMap_apply ℚ KRat (PowerSeries KRat) q)
      · simp
    exact RingHom.congr_fun hcomp P
  have hconst : ∀ n, PowerSeries.coeff n Φ = Polynomial.C ((PowerSeries.coeff n Φ).coeff 0) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      have hcoeff := congrArg (PowerSeries.coeff n) h
      rw [eval1PS_coeff, eval1PS_coeff] at hcoeff
      have hL : ∑ k ∈ Finset.range (n + 1),
          PowerSeries.coeff (n - k) (Polynomial.aeval (PowerSeries.C vRat) (PowerSeries.coeff k Φ)) =
          Polynomial.aeval vRat (PowerSeries.coeff n Φ) := by
        rw [Finset.sum_eq_single n]
        · rw [Nat.sub_self, haeval_C, PowerSeries.coeff_zero_eq_constantCoeff,
            PowerSeries.constantCoeff_C]
        · intro k hk hne
          simp only [Finset.mem_range] at hk
          rw [haeval_C, PowerSeries.coeff_C, if_neg (by omega)]
        · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) hnot
      have hR : ∑ k ∈ Finset.range (n + 1),
          PowerSeries.coeff (n - k) (Polynomial.aeval v1_ps (PowerSeries.coeff k Φ)) =
          Polynomial.aeval (vRat / (vRat - 1)) (PowerSeries.coeff n Φ) := by
        rw [Finset.sum_eq_single n]
        · rw [Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff]
          have hcomp : (PowerSeries.constantCoeff (R := KRat)).comp
              (Polynomial.aeval (R := ℚ) v1_ps).toRingHom =
              (Polynomial.aeval (R := ℚ) (PowerSeries.constantCoeff v1_ps)).toRingHom := by
            apply Polynomial.ringHom_ext'
            · ext q; simp
            · simp
          have h1 := RingHom.congr_fun hcomp (PowerSeries.coeff n Φ)
          simpa [← PowerSeries.coeff_zero_eq_constantCoeff, v1_ps_coeff_zero] using h1
        · intro k hk hne
          simp only [Finset.mem_range] at hk
          rw [ih k (by omega), Polynomial.aeval_C (R := ℚ) (A := PowerSeries KRat)]
          have halg : (algebraMap ℚ (PowerSeries KRat)) (((PowerSeries.coeff k) Φ).coeff 0) =
              PowerSeries.C (algebraMap ℚ KRat (((PowerSeries.coeff k) Φ).coeff 0)) :=
            IsScalarTower.algebraMap_apply ℚ KRat (PowerSeries KRat) _
          rw [halg, PowerSeries.coeff_C, if_neg (by omega)]
        · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) hnot
      rw [hL, hR] at hcoeff
      exact poly_invariant_mobius (PowerSeries.coeff n Φ) hcoeff
  refine ⟨PowerSeries.mk fun n => (PowerSeries.coeff n Φ).coeff 0, ?_⟩
  apply PowerSeries.ext; intro n
  rw [PowerSeries.coeff_map, PowerSeries.coeff_mk]
  exact hconst n

/-! ### Removing poles of `Phi(v)` and deriving the quadratic invariant equation -/

noncomputable def vP : PowerSeries (Polynomial ℚ) := PowerSeries.C Polynomial.X

noncomputable def c1_poly : PowerSeries (Polynomial ℚ) :=
  PowerSeries.map Polynomial.C c1_ps

noncomputable def H_poly : PowerSeries (Polynomial ℚ) :=
  (1 + (vP - 1) * (W0_ps + 1 - PowerSeries.X)) *
    (N_poly PowerSeries.X vP * invOneSubX * inv1mxv ^ 2) -
  PowerSeries.X * vP ^ 2 * (1 + (vP - 1) * W0_ps) ^ 2 +
  c1_poly * vP ^ 2 * (vP - 1) * (1 + (vP - 1) * W0_ps)

lemma eval1PS_map_C {K : Type*} [CommRing K] [Algebra ℚ K]
    (g : PowerSeries K) (f : PowerSeries ℚ) :
    eval1PS g (PowerSeries.map Polynomial.C f) = PowerSeries.map (algebraMap ℚ K) f := by
  apply PowerSeries.ext; intro n
  rw [eval1PS_coeff, PowerSeries.coeff_map]
  rw [Finset.sum_eq_single n]
  · rw [Nat.sub_self, PowerSeries.coeff_map, Polynomial.aeval_C (R := ℚ) (A := PowerSeries K)]
    have halg : (algebraMap ℚ (PowerSeries K)) (PowerSeries.coeff n f) =
        PowerSeries.C (algebraMap ℚ K (PowerSeries.coeff n f)) :=
      IsScalarTower.algebraMap_apply ℚ K (PowerSeries K) _
    rw [halg, PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_C]
  · intro k hk hne
    simp only [Finset.mem_range] at hk
    rw [PowerSeries.coeff_map, Polynomial.aeval_C (R := ℚ) (A := PowerSeries K)]
    have halg : (algebraMap ℚ (PowerSeries K)) (PowerSeries.coeff k f) =
        PowerSeries.C (algebraMap ℚ K (PowerSeries.coeff k f)) :=
      IsScalarTower.algebraMap_apply ℚ K (PowerSeries K) _
    rw [halg, PowerSeries.coeff_C, if_neg (by omega)]
  · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) hnot

lemma S_ps_div_v : ∃ S_div : PowerSeries (Polynomial ℚ), S_ps = vP * S_div := by
  refine ⟨PowerSeries.mk fun n => Polynomial.divX (PowerSeries.coeff n S_ps), ?_⟩
  apply PowerSeries.ext; intro n
  rw [vP, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]
  have h := Polynomial.X_mul_divX_add (PowerSeries.coeff n S_ps)
  have h0 : (PowerSeries.coeff n S_ps).coeff 0 = 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero]; exact S_ps_coeff_eval_zero n
  rw [h0, map_zero, add_zero] at h
  exact h.symm

lemma vP_sq_dvd_H_poly : ∃ Q : PowerSeries (Polynomial ℚ), H_poly = vP ^ 2 * Q := by
  rcases S_ps_div_v with ⟨S_div, hS⟩
  have hterm1 : ∃ Q1 : PowerSeries (Polynomial ℚ),
      1 + (vP - 1) * (W0_ps + 1 - PowerSeries.X) = vP ^ 2 * Q1 := by
    let x := (PowerSeries.X : PowerSeries (Polynomial ℚ))
    let v := vP
    let f_div : PowerSeries (Polynomial ℚ) :=
      1 - x - x^2 + x^2*v + x^3 - x^3*v - x^4 + 2*x^4*v - x^4*v^2 +
      x^5 - 3*x^5*v + 3*x^5*v^2 - x^5*v^3
    refine ⟨(v - 1) * x ^ 2 * S_div + f_div * invOneSubX * inv1mxv ^ 2, ?_⟩
    have h1 : (1 - x) * (invOneSubX : PowerSeries (Polynomial ℚ)) = 1 := one_sub_X_mul_invOneSubX
    have h2 : (1 - x + x * v) * inv1mxv = 1 := one_sub_X_add_Xv_mul_inv1mxv
    have h2sq : (1 - x + x * v) ^ 2 * inv1mxv ^ 2 = 1 := by
      rw [← mul_pow, h2, one_pow]
    have hpoly : (1 - x) * (1 - x + x * v) ^ 2 +
        (v - 1) * (-x ^ 2 * v * (x * v - 1) * (1 - x + x * v) ^ 2 +
          (1 - x) ^ 2 * (x * (1 - x) + (1 - x + x ^ 2) * v) +
          (1 - x) ^ 2 * (1 - x + x * v) ^ 2) = v ^ 2 * f_div := by
      dsimp only [f_div]; ring
    have hmul : 1 + (v - 1) * (-x ^ 2 * v * (x * v - 1) * invOneSubX +
        (1 - x) * (x * (1 - x) + (1 - x + x ^ 2) * v) * inv1mxv ^ 2 + 1 - x) =
        v ^ 2 * (f_div * invOneSubX * inv1mxv ^ 2) := by
      calc 1 + (v - 1) * (-x ^ 2 * v * (x * v - 1) * invOneSubX +
            (1 - x) * (x * (1 - x) + (1 - x + x ^ 2) * v) * inv1mxv ^ 2 + 1 - x)
          = ((1 - x) * invOneSubX) * ((1 - x + x * v) ^ 2 * inv1mxv ^ 2) +
            (v - 1) * (-x ^ 2 * v * (x * v - 1) * invOneSubX * ((1 - x + x * v) ^ 2 * inv1mxv ^ 2) +
              (1 - x) * ((1 - x) * invOneSubX) * (x * (1 - x) + (1 - x + x ^ 2) * v) * inv1mxv ^ 2 +
              (1 - x) * ((1 - x) * invOneSubX) * ((1 - x + x * v) ^ 2 * inv1mxv ^ 2)) := by
            rw [h1, h2sq]; ring
        _ = ((1 - x) * (1 - x + x * v) ^ 2 +
              (v - 1) * (-x ^ 2 * v * (x * v - 1) * (1 - x + x * v) ^ 2 +
                (1 - x) ^ 2 * (x * (1 - x) + (1 - x + x ^ 2) * v) +
                (1 - x) ^ 2 * (1 - x + x * v) ^ 2)) * (invOneSubX * inv1mxv ^ 2) := by ring
        _ = (v ^ 2 * f_div) * (invOneSubX * inv1mxv ^ 2) := by rw [hpoly]
        _ = v ^ 2 * (f_div * invOneSubX * inv1mxv ^ 2) := by ring
    unfold W0_ps
    rw [hS]
    change 1 + (v - 1) * (x ^ 2 * v * (v * S_div) - x ^ 2 * v * (x * v - 1) * invOneSubX +
      (1 - x) * (x * (1 - x) + (1 - x + x ^ 2) * v) * inv1mxv ^ 2 + 1 - x) =
      v ^ 2 * ((v - 1) * x ^ 2 * S_div + f_div * invOneSubX * inv1mxv ^ 2)
    linear_combination hmul
  rcases hterm1 with ⟨Q1, hQ1⟩
  refine ⟨Q1 * (N_poly PowerSeries.X vP * invOneSubX * inv1mxv ^ 2) -
    PowerSeries.X * (1 + (vP - 1) * W0_ps) ^ 2 +
    c1_poly * (vP - 1) * (1 + (vP - 1) * W0_ps), ?_⟩
  unfold H_poly
  rw [hQ1]
  ring

lemma sub_one_dvd_of_eval_one (F : PowerSeries (Polynomial ℚ)) :
    ∃ Q : PowerSeries (Polynomial ℚ),
      F - PowerSeries.map Polynomial.C (eval1PS 1 F) = (vP - 1) * Q := by
  have hdvd : ∀ n, (Polynomial.X - 1) ∣
      PowerSeries.coeff n (F - PowerSeries.map Polynomial.C (eval1PS 1 F)) := by
    intro n
    rw [← map_one Polynomial.C, Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
    simp only [map_sub, PowerSeries.coeff_map, Polynomial.eval_sub, Polynomial.eval_C]
    rw [eval1PS_coeff]
    have hsum : ∑ k ∈ Finset.range (n + 1),
        PowerSeries.coeff (n - k) (Polynomial.aeval (1 : PowerSeries ℚ) (PowerSeries.coeff k F)) =
        Polynomial.eval 1 (PowerSeries.coeff n F) := by
      rw [Finset.sum_eq_single n]
      · rw [Nat.sub_self]
        have hcomp : (Polynomial.aeval (1 : PowerSeries ℚ)).toRingHom =
            (PowerSeries.C (R := ℚ)).comp (Polynomial.evalRingHom 1) := by
          apply Polynomial.ringHom_ext'
          · ext q; simp
          · simp
        have h1 := RingHom.congr_fun hcomp (PowerSeries.coeff n F)
        dsimp at h1; rw [h1]; simp
      · intro k hk hne
        simp only [Finset.mem_range] at hk
        have hcomp : (Polynomial.aeval (1 : PowerSeries ℚ)).toRingHom =
            (PowerSeries.C (R := ℚ)).comp (Polynomial.evalRingHom 1) := by
          apply Polynomial.ringHom_ext'
          · ext q; simp
          · simp
        have h1 := RingHom.congr_fun hcomp (PowerSeries.coeff k F)
        dsimp at h1; rw [h1]
        simp [PowerSeries.coeff_C, show n - k ≠ 0 by omega]
      · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) hnot
    rw [hsum, sub_self]
  refine ⟨PowerSeries.mk fun n => (hdvd n).choose, ?_⟩
  apply PowerSeries.ext; intro n
  rw [show vP - 1 = PowerSeries.C (Polynomial.X - 1) by simp [vP],
    PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]
  exact (hdvd n).choose_spec

lemma eval1PS_one_W0_ps :
    eval1PS (1 : PowerSeries ℚ) W0_ps = PowerSeries.X ^ 2 * A_ps + 1 - PowerSeries.X := by
  unfold W0_ps
  simp only [map_add, map_sub, map_mul, map_pow, map_one, eval1PS_X, eval1PS_C_poly,
    Polynomial.aeval_X, eval1PS_one_S_ps]
  have h1 : (1 - PowerSeries.X) * eval1PS (1 : PowerSeries ℚ) invOneSubX = 1 :=
    eval1PS_invOneSubX 1
  have h2 : eval1PS (1 : PowerSeries ℚ) inv1mxv = 1 := by
    have h := eval1PS_inv1mxv (1 : PowerSeries ℚ)
    simpa using h
  rw [h2]
  linear_combination PowerSeries.X ^ 2 * h1

lemma sub_one_sq_dvd_H_poly : ∃ Q : PowerSeries (Polynomial ℚ), H_poly = (vP - 1) ^ 2 * Q := by
  let x := (PowerSeries.X : PowerSeries (Polynomial ℚ))
  let v := vP
  rcases sub_one_dvd_of_eval_one W0_ps with ⟨W0_rem, hW0_rem⟩
  rw [eval1PS_one_W0_ps] at hW0_rem
  let w0 : PowerSeries (Polynomial ℚ) := PowerSeries.map Polynomial.C (PowerSeries.X ^ 2 * A_ps + 1 - PowerSeries.X)
  have hW0 : W0_ps = w0 + (v - 1) * W0_rem := by linear_combination hW0_rem
  have h1mx : (1 - x) * (invOneSubX : PowerSeries (Polynomial ℚ)) = 1 := one_sub_X_mul_invOneSubX
  have h1mxv : (1 - x + x * v) * inv1mxv = 1 := one_sub_X_add_Xv_mul_inv1mxv
  have hinv_sq : inv1mxv ^ 2 = (1 - 2 * x * (v - 1)) +
      (v - 1) ^ 2 * ((3 * x ^ 2 + 2 * x ^ 3 * (v - 1)) * inv1mxv ^ 2) := by
    have hpoly : 1 - (1 - 2 * x * (v - 1)) * (1 - x + x * v) ^ 2 =
        (v - 1) ^ 2 * (3 * x ^ 2 + 2 * x ^ 3 * (v - 1)) := by ring
    linear_combination -hpoly * inv1mxv ^ 2 +
      (1 - 2 * x * (v - 1)) * ((1 - x + x * v) * inv1mxv + 1) * h1mxv
  let N2 : PowerSeries (Polynomial ℚ) :=
    1 - 6*x + x*v + x*v^2 + 15*x^2 - 3*x^2*v - 5*x^2*v^2 - 16*x^3 + 3*x^3*v + 14*x^3*v^2 +
    7*x^4 - x^4*v - 24*x^4*v^2 + 2*x^4*v^3 + x^4*v^4 + x^5*v + 21*x^5*v^2 - 6*x^5*v^3 -
    3*x^5*v^4 - 6*x^6*v^2 + 5*x^6*v^3 + 2*x^6*v^4 - x^6*v^5
  have hN : N_poly x v = x * (1 - x) + (v - 1) * (-x + 8 * x ^ 2 - 12 * x ^ 3 + 6 * x ^ 4) +
      (v - 1) ^ 2 * N2 := by
    unfold N_poly; dsimp only [N2]; ring
  have hc1_eq : c1_poly = x * (w0 - (1 - x)) +
      (3 * x - 8 * x ^ 2 + 10 * x ^ 3 - 6 * x ^ 4) * invOneSubX := by
    unfold c1_poly c1_ps
    simp only [w0, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, PowerSeries.map_X]
    have hinv_map : PowerSeries.map Polynomial.C (invOneSubX : PowerSeries ℚ) = invOneSubX := by
      apply PowerSeries.ext; intro n; simp [invOneSubX]
    rw [hinv_map]
    ring
  have hcoeff1 : (1 - x) * (x * (1 - x) * (w0 + 1 - x) * invOneSubX +
      (-x + 8 * x ^ 2 - 12 * x ^ 3 + 6 * x ^ 4) * invOneSubX -
      2 * x * x * (1 - x) * invOneSubX - 2 * x * (w0 + 1) + c1_poly) = 0 := by
    rw [hc1_eq]
    linear_combination
      (x * (1 - x) * (w0 + 1 - x) + (-x + 8 * x ^ 2 - 12 * x ^ 3 + 6 * x ^ 4) -
        2 * x ^ 2 * (1 - x) + (3 * x - 8 * x ^ 2 + 10 * x ^ 3 - 6 * x ^ 4)) * h1mx
  have hc1_cancel : x * (1 - x) * (w0 + 1 - x) * invOneSubX +
      (-x + 8 * x ^ 2 - 12 * x ^ 3 + 6 * x ^ 4) * invOneSubX -
      2 * x * x * (1 - x) * invOneSubX - 2 * x * (w0 + 1) + c1_poly = 0 := by
    linear_combination invOneSubX * hcoeff1 -
      (x * (1 - x) * (w0 + 1 - x) * invOneSubX +
        (-x + 8 * x ^ 2 - 12 * x ^ 3 + 6 * x ^ 4) * invOneSubX -
        2 * x * x * (1 - x) * invOneSubX - 2 * x * (w0 + 1) + c1_poly) * h1mx
  refine ⟨W0_rem * (N_poly x v * invOneSubX * inv1mxv ^ 2) +
    (1 + (v - 1) * (w0 + 1 - x)) * (N2 * invOneSubX * inv1mxv ^ 2 +
      (x * (1 - x) + (v - 1) * (-x + 8 * x ^ 2 - 12 * x ^ 3 + 6 * x ^ 4)) * invOneSubX *
        ((3 * x ^ 2 + 2 * x ^ 3 * (v - 1)) * inv1mxv ^ 2)) +
    (w0 + 1 - x) * ((-x + 8 * x ^ 2 - 12 * x ^ 3 + 6 * x ^ 4) - 2 * x * x * (1 - x)) * invOneSubX -
    2 * x * (1 + (v - 1) * (w0 + 1 - x)) * (-x + 8 * x ^ 2 - 12 * x ^ 3 + 6 * x ^ 4) * invOneSubX -
    x * (1 + 2 * (v - 1) + (v - 1) ^ 2) * (w0 ^ 2 + 2 * (1 + (v - 1) * w0) * W0_rem +
      (v - 1) ^ 2 * W0_rem ^ 2) -
    x * (1 + 2 * w0 * (v - 1) + 4 * w0) +
    c1_poly * ((2 + (v - 1)) * (1 + (v - 1) * (w0 + (v - 1) * W0_rem)) +
      (w0 + (v - 1) * W0_rem)), ?_⟩
  unfold H_poly
  rw [hW0]
  have h1 : (1 + (v - 1) * (w0 + (v - 1) * W0_rem + 1 - x)) *
      (N_poly x v * invOneSubX * inv1mxv ^ 2) =
      (1 + (v - 1) * (w0 + 1 - x)) * (N_poly x v * invOneSubX * inv1mxv ^ 2) +
      (v - 1) ^ 2 * (W0_rem * (N_poly x v * invOneSubX * inv1mxv ^ 2)) := by ring
  rw [h1]
  have h2 : N_poly x v * invOneSubX * inv1mxv ^ 2 =
      (x * (1 - x) + (v - 1) * (-x + 8 * x ^ 2 - 12 * x ^ 3 + 6 * x ^ 4)) * invOneSubX *
        (1 - 2 * x * (v - 1)) +
      (v - 1) ^ 2 * (N2 * invOneSubX * inv1mxv ^ 2 +
        (x * (1 - x) + (v - 1) * (-x + 8 * x ^ 2 - 12 * x ^ 3 + 6 * x ^ 4)) * invOneSubX *
          ((3 * x ^ 2 + 2 * x ^ 3 * (v - 1)) * inv1mxv ^ 2)) := by
    rw [hN]
    linear_combination
      (x * (1 - x) + (v - 1) * (-x + 8 * x ^ 2 - 12 * x ^ 3 + 6 * x ^ 4)) * invOneSubX * hinv_sq
  rw [h2]
  linear_combination x * h1mx + (v - 1) * hc1_cancel

/-- Since `vP^2` and `(vP - 1)^2` are coprime in `Polynomial ℚ` and both divide `H_poly`,
their product `vP^2 * (vP - 1)^2` divides `H_poly`! -/
lemma H_poly_eq_mul_Phi :
    ∃ Φ : PowerSeries (Polynomial ℚ), H_poly = vP ^ 2 * (vP - 1) ^ 2 * Φ := by
  rcases vP_sq_dvd_H_poly with ⟨Q1, hQ1⟩
  rcases sub_one_sq_dvd_H_poly with ⟨Q2, hQ2⟩
  -- Bezout identity in Polynomial ℚ: (1 + 2X - 3X^2) * X^2 + (1 + 2X) * (X - 1)^2 ...
  -- Check: (-3 + 2X) * X^2 + (1 + 2X) * (X - 1)^2 = -3X^2 + 2X^3 + (1 + 2X)(X^2 - 2X + 1)
  -- = -3X^2 + 2X^3 + X^2 - 2X + 1 + 2X^3 - 4X^2 + 2X ... wait:
  -- (3 - 2*v) * v^2 + (1 + 2*v) * (v - 1)^2 = 3v^2 - 2v^3 + (1 + 2v)(v^2 - 2v + 1)
  -- = 3v^2 - 2v^3 + v^2 - 2v + 1 + 2v^3 - 4v^2 + 2v = 1!!
  -- OH!! (3 - 2*v) * v^2 + (1 + 2*v) * (v - 1)^2 = 1!!
  refine ⟨(3 - 2 * vP) * Q2 + (1 + 2 * vP) * Q1, ?_⟩
  have hbez : (3 - 2 * vP) * vP ^ 2 + (1 + 2 * vP) * (vP - 1) ^ 2 = 1 := by ring
  linear_combination (3 - 2 * vP) * vP ^ 2 * hQ2 + (1 + 2 * vP) * (vP - 1) ^ 2 * hQ1 +
    H_poly * hbez

/-- Main result of Section 2: `H_poly = -c0_ps * vP^2 * (vP - 1)^2` for some `c0_ps : PowerSeries ℚ`! -/
lemma exists_c0_H_poly :
    ∃ c0 : PowerSeries ℚ, H_poly = -(PowerSeries.map Polynomial.C c0) * vP ^ 2 * (vP - 1) ^ 2 := by
  rcases H_poly_eq_mul_Phi with ⟨Φ, hΦ⟩
  -- Apply kernel_invariant_step to (u1_ps, C vRat) and (u1_ps, v1_ps)!
  have hu1_ne : u1_ps ≠ 0 := by
    intro h; have := congrArg (PowerSeries.coeff 0) h; simp [u1_ps] at this
  have hu1_sub_ne : u1_ps - 1 ≠ 0 := by
    intro h; have := congrArg (PowerSeries.coeff 1) h
    simp [u1_ps, w_ps, wCoeff, PowerSeries.coeff_succ_X_mul] at this
  have h1mxu1_ne : 1 - u1_ps + PowerSeries.X * u1_ps ≠ 0 := by
    intro h; rw [one_sub_u1_add_Xu1_eq] at h
    have := congrArg (PowerSeries.coeff 2) h
    simp [pow_two, mul_assoc, PowerSeries.coeff_succ_X_mul, q_ps_coeff_zero] at this
    exact vRat_ne_zero (by simpa [div_eq_zero_iff, one_sub_vRat_ne_zero] using this)
  have hvRat_ne : (PowerSeries.C vRat : PowerSeries KRat) ≠ 0 := by
    intro h; exact vRat_ne_zero (by simpa using congrArg (PowerSeries.coeff 0) h)
  have hvRat_sub_ne : (PowerSeries.C vRat : PowerSeries KRat) - 1 ≠ 0 := by
    intro h
    have h0 := congrArg (PowerSeries.coeff 0) h
    simp only [map_sub, PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_C,
      map_one, map_zero] at h0
    exact one_sub_vRat_ne_zero (by linear_combination -h0)
  have h1mxvRat_ne : 1 - PowerSeries.X + PowerSeries.X * PowerSeries.C vRat ≠ (0 : PowerSeries KRat) := by
    intro h; have := congrArg (PowerSeries.coeff 0) h; simp at this
  have hv1_ne : v1_ps ≠ 0 := by
    intro h
    have h0 := congrArg (PowerSeries.coeff 0) h
    rw [v1_ps_coeff_zero, map_zero, div_eq_zero_iff] at h0
    rcases h0 with h1 | h2
    · exact vRat_ne_zero h1
    · exact one_sub_vRat_ne_zero (by linear_combination -h2)
  have hv1_sub_ne : v1_ps - 1 ≠ 0 := by
    intro h
    have h0 := congrArg (PowerSeries.coeff 0) h
    rw [map_sub, v1_ps_coeff_zero, PowerSeries.coeff_one, if_pos rfl, map_zero] at h0
    have h2 : vRat - 1 ≠ 0 := fun h' => one_sub_vRat_ne_zero (by linear_combination -h')
    have h1 : vRat = vRat - 1 := by
      have := mul_right_cancel₀ (a := vRat / (vRat - 1)) (b := 1) (c := vRat - 1)
      rw [sub_eq_zero] at h0
      rw [div_eq_one_iff_eq h2] at h0
      exact h0
    have : (0 : KRat) = -1 := by linear_combination h1
    norm_num at this
  have h1mxv1_ne : 1 - PowerSeries.X + PowerSeries.X * v1_ps ≠ 0 := by
    intro h; have := congrArg (PowerSeries.coeff 0) h; simp at this
  have hstep1 := kernel_invariant_step u1_ps (PowerSeries.C vRat) K_poly_u1_vRat
    hu1_ne hvRat_ne hu1_sub_ne hvRat_sub_ne h1mxu1_ne h1mxvRat_ne
  have hstep2 := kernel_invariant_step u1_ps v1_ps K_poly_u1_v1
    hu1_ne hv1_ne hu1_sub_ne hv1_sub_ne h1mxu1_ne h1mxv1_ne
  -- Both evaluate to the same xW and xJ in FractionRing (PowerSeries KRat)!
  have hW_eq := hstep1.1.trans hstep2.1.symm
  have hJ_eq := hstep1.2.trans hstep2.2.symm
  -- Relate emb (eval1PS g Φ) to (xW g + 1 - x) * xJ g - x * (xW g)^2 + c1 * xW g!
  let F := FractionRing (PowerSeries KRat)
  let emb := algebraMap (PowerSeries KRat) F
  have hPhi_eval : ∀ (g : PowerSeries KRat), g ≠ 0 → g - 1 ≠ 0 →
      1 - PowerSeries.X + PowerSeries.X * g ≠ 0 →
      emb (eval1PS g Φ) =
        (1 / (emb g - 1) + emb (eval1PS g W0_ps) + 1 - emb PowerSeries.X) *
          (emb (N_poly PowerSeries.X g) /
            ((1 - emb PowerSeries.X) * emb g ^ 2 * emb (DA_poly PowerSeries.X g))) -
        emb PowerSeries.X * (1 / (emb g - 1) + emb (eval1PS g W0_ps)) ^ 2 +
        emb (PowerSeries.map (algebraMap ℚ KRat) c1_ps) *
          (1 / (emb g - 1) + emb (eval1PS g W0_ps)) := by
    intro g hg hg1 h1mxg
    have hinj : Function.Injective emb := IsFractionRing.injective (PowerSeries KRat) F
    have hge : emb g ≠ 0 := fun h => hg (hinj (by simpa using h))
    have hg1e : emb g - 1 ≠ 0 := fun h => hg1 (hinj (by simpa using h))
    have h1mxe : 1 - emb PowerSeries.X ≠ 0 := by
      intro h
      have h0 : (1 : PowerSeries KRat) - PowerSeries.X = 0 := hinj (by simpa using h)
      have hc := congrArg (PowerSeries.coeff 0) h0; simp at hc
    have h1mxge : 1 - emb PowerSeries.X + emb PowerSeries.X * emb g ≠ 0 :=
      fun h => h1mxg (hinj (by simpa using h))
    have hDA_eq : emb (DA_poly PowerSeries.X g) =
        (emb g - 1) * (1 - emb PowerSeries.X + emb PowerSeries.X * emb g) ^ 2 := by
      unfold DA_poly; simp only [map_mul, map_pow, map_sub, map_add, map_one]
    have hinv1 : emb (eval1PS g invOneSubX) = 1 / (1 - emb PowerSeries.X) := by
      have h := congrArg emb (eval1PS_invOneSubX g)
      simp only [map_mul, map_sub, map_one] at h
      exact eq_one_div_of_mul_eq_one_right h
    have hinv2 : emb (eval1PS g inv1mxv) = 1 / (1 - emb PowerSeries.X + emb PowerSeries.X * emb g) := by
      have h := congrArg emb (eval1PS_inv1mxv g)
      simp only [map_mul, map_add, map_sub, map_one] at h
      exact eq_one_div_of_mul_eq_one_right h
    have hH_eval := congrArg (fun p => emb (eval1PS g p)) hΦ
    have hH_lhs : emb (eval1PS g H_poly) =
        (1 + (emb g - 1) * (emb (eval1PS g W0_ps) + 1 - emb PowerSeries.X)) *
          (emb (N_poly PowerSeries.X g) * (1 / (1 - emb PowerSeries.X)) *
            (1 / (1 - emb PowerSeries.X + emb PowerSeries.X * emb g)) ^ 2) -
        emb PowerSeries.X * emb g ^ 2 * (1 + (emb g - 1) * emb (eval1PS g W0_ps)) ^ 2 +
        emb (PowerSeries.map (algebraMap ℚ KRat) c1_ps) * emb g ^ 2 * (emb g - 1) *
          (1 + (emb g - 1) * emb (eval1PS g W0_ps)) := by
      unfold H_poly c1_poly vP
      simp only [map_add, map_sub, map_mul, map_pow, map_one, eval1PS_X, eval1PS_C_poly,
        Polynomial.aeval_X, eval1PS_map_C, hinv1, hinv2]
      have hN : eval1PS g (N_poly PowerSeries.X (PowerSeries.C Polynomial.X)) =
          N_poly PowerSeries.X g := by
        unfold N_poly
        simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_ofNat,
          eval1PS_X, eval1PS_C_poly, Polynomial.aeval_X]
      rw [hN]
    have hH_rhs : emb (eval1PS g (vP ^ 2 * (vP - 1) ^ 2 * Φ)) =
        emb g ^ 2 * (emb g - 1) ^ 2 * emb (eval1PS g Φ) := by
      unfold vP
      simp only [map_mul, map_pow, map_sub, map_one, eval1PS_C_poly, Polynomial.aeval_X]
    rw [hH_lhs, hH_rhs] at hH_eval
    rw [hDA_eq]
    have hden_ne : emb g ^ 2 * (emb g - 1) ^ 2 ≠ 0 :=
      mul_ne_zero (pow_ne_zero 2 hge) (pow_ne_zero 2 hg1e)
    apply mul_left_cancel₀ hden_ne
    rw [← hH_eval]
    set X_f := emb PowerSeries.X
    set G_f := emb g
    set W_f := emb (eval1PS g W0_ps)
    set N_f := emb (N_poly PowerSeries.X g)
    set C1_f := emb (PowerSeries.map (algebraMap ℚ KRat) c1_ps)
    have hterm_alg : ∀ (X_f G_f W_f N_f C1_f : F),
        G_f ≠ 0 → G_f - 1 ≠ 0 → 1 - X_f ≠ 0 → 1 - X_f + X_f * G_f ≠ 0 →
        (1 + (G_f - 1) * (W_f + 1 - X_f)) *
          (N_f * (1 / (1 - X_f)) * (1 / (1 - X_f + X_f * G_f)) ^ 2) -
        X_f * G_f ^ 2 * (1 + (G_f - 1) * W_f) ^ 2 +
        C1_f * G_f ^ 2 * (G_f - 1) * (1 + (G_f - 1) * W_f) =
        G_f ^ 2 * (G_f - 1) ^ 2 *
          ((1 / (G_f - 1) + W_f + 1 - X_f) *
            (N_f / ((1 - X_f) * G_f ^ 2 * ((G_f - 1) * (1 - X_f + X_f * G_f) ^ 2))) -
          X_f * (1 / (G_f - 1) + W_f) ^ 2 +
          C1_f * (1 / (G_f - 1) + W_f)) := by
      intro X_f G_f W_f N_f C1_f hG hG1 h1X h1XG
      have hden : (1 - X_f) * (1 - X_f + X_f * G_f) ^ 2 ≠ 0 :=
        mul_ne_zero h1X (pow_ne_zero 2 h1XG)
      apply mul_left_cancel₀ hden
      have h1 : ((1 - X_f) * (1 - X_f + X_f * G_f) ^ 2) *
          (N_f * (1 / (1 - X_f)) * (1 / (1 - X_f + X_f * G_f)) ^ 2) = N_f := by
        rw [one_div_pow, show ((1 - X_f) * (1 - X_f + X_f * G_f) ^ 2) *
          (N_f * (1 / (1 - X_f)) * (1 / (1 - X_f + X_f * G_f) ^ 2)) =
          N_f * ((1 - X_f) * (1 / (1 - X_f))) * ((1 - X_f + X_f * G_f) ^ 2 * (1 / (1 - X_f + X_f * G_f) ^ 2)) by ring,
          mul_one_div_cancel h1X, mul_one_div_cancel (pow_ne_zero 2 h1XG), mul_one, mul_one]
      have h2 : G_f ^ 2 * (G_f - 1) ^ 2 *
          ((1 / (G_f - 1) + W_f + 1 - X_f) *
            (N_f / ((1 - X_f) * G_f ^ 2 * ((G_f - 1) * (1 - X_f + X_f * G_f) ^ 2)))) *
          ((1 - X_f) * (1 - X_f + X_f * G_f) ^ 2) =
          (1 + (G_f - 1) * (W_f + 1 - X_f)) * N_f := by
        have hG2 : G_f ^ 2 ≠ 0 := pow_ne_zero 2 hG
        have hbig : (1 - X_f) * G_f ^ 2 * ((G_f - 1) * (1 - X_f + X_f * G_f) ^ 2) ≠ 0 :=
          mul_ne_zero (mul_ne_zero h1X hG2) (mul_ne_zero hG1 (pow_ne_zero 2 h1XG))
        have hstep : (1 / (G_f - 1) + W_f + 1 - X_f) * (G_f - 1) = 1 + (G_f - 1) * (W_f + 1 - X_f) := by
          rw [sub_mul, add_mul, add_mul, one_div_mul_cancel hG1]; ring
        calc G_f ^ 2 * (G_f - 1) ^ 2 *
            ((1 / (G_f - 1) + W_f + 1 - X_f) *
              (N_f / ((1 - X_f) * G_f ^ 2 * ((G_f - 1) * (1 - X_f + X_f * G_f) ^ 2)))) *
            ((1 - X_f) * (1 - X_f + X_f * G_f) ^ 2)
            = ((1 / (G_f - 1) + W_f + 1 - X_f) * (G_f - 1)) * N_f *
              (((1 - X_f) * G_f ^ 2 * ((G_f - 1) * (1 - X_f + X_f * G_f) ^ 2)) /
                ((1 - X_f) * G_f ^ 2 * ((G_f - 1) * (1 - X_f + X_f * G_f) ^ 2))) := by ring
          _ = (1 + (G_f - 1) * (W_f + 1 - X_f)) * N_f * 1 := by rw [hstep, div_self hbig]
          _ = (1 + (G_f - 1) * (W_f + 1 - X_f)) * N_f := mul_one _
      have h3 : (G_f - 1) * (1 / (G_f - 1) + W_f) = 1 + (G_f - 1) * W_f := by
        rw [mul_add, mul_one_div_cancel hG1]
      linear_combination (1 + (G_f - 1) * (W_f + 1 - X_f)) * h1 - h2 +
        (1 - X_f) * (1 - X_f + X_f * G_f) ^ 2 * G_f ^ 2 *
          (X_f * ((G_f - 1) * (1 / (G_f - 1) + W_f) + (1 + (G_f - 1) * W_f)) -
            C1_f * (G_f - 1)) * h3
    exact hterm_alg X_f G_f W_f N_f C1_f hge hg1e h1mxe h1mxge
  have hPhi_eq_F : emb (eval1PS (PowerSeries.C vRat) Φ) = emb (eval1PS v1_ps Φ) := by
    rw [hPhi_eval (PowerSeries.C vRat) hvRat_ne hvRat_sub_ne h1mxvRat_ne,
      hPhi_eval v1_ps hv1_ne hv1_sub_ne h1mxv1_ne]
    rw [hW_eq, hJ_eq]
  have hPhi_eq : eval1PS (PowerSeries.C vRat) Φ = eval1PS v1_ps Φ :=
    IsFractionRing.injective (PowerSeries KRat) F hPhi_eq_F
  rcases invariant_const_of_mobius Φ hPhi_eq with ⟨c, hc⟩
  refine ⟨-c, ?_⟩
  rw [hΦ, hc, map_neg, neg_neg]
  ring

end InvariantMethod

section CubicAndODE

/-! ### Step 3a: Critical points `v_+`, `v_-` and cubic root `r_ps` -/

def M_poly {R : Type*} [CommRing R] (x v : R) : R :=
  2 * x ^ 2 * v ^ 3 - (1 - 5 * x + 5 * x ^ 2) * v ^ 2 +
    2 * (1 - 3 * x + 2 * x ^ 2) * v - (1 - x) ^ 2

def F_cubic {R : Type*} [CommRing R] (x r : R) : R :=
  r ^ 3 - (1 - 5 * x + 5 * x ^ 2) * r ^ 2 +
    4 * x ^ 2 * (1 - 3 * x + 2 * x ^ 2) * r - 4 * x ^ 4 * (1 - x) ^ 2

def Qv_poly {R : Type*} [CommRing R] (x v : R) : R :=
  v ^ 2 * (v - 1) * (1 - x + x * v) ^ 2

def N_dv_poly {R : Type*} [CommRing R] (x v : R) : R :=
  (-2 + 12 * x - 25 * x ^ 2 + 23 * x ^ 3 - 9 * x ^ 4 + x ^ 5) +
  2 * (1 - 7 * x + 16 * x ^ 2 - 8 * x ^ 3 - 15 * x ^ 4 + 19 * x ^ 5 - 6 * x ^ 6) * v +
  3 * (-x + 7 * x ^ 2 - 25 * x ^ 3 + 49 * x ^ 4 - 47 * x ^ 5 + 17 * x ^ 6) * v ^ 2 +
  4 * (x - 5 * x ^ 2 + 14 * x ^ 3 - 27 * x ^ 4 + 30 * x ^ 5 - 14 * x ^ 6) * v ^ 3 +
  6 * (x ^ 4 - 3 * x ^ 5 + 4 * x ^ 6) * v ^ 5 -
  7 * x ^ 6 * v ^ 6

def Qv_dv_poly {R : Type*} [CommRing R] (x v : R) : R :=
  (2 * v * (v - 1) + v ^ 2) * (1 - x + x * v) ^ 2 +
  2 * x * v ^ 2 * (v - 1) * (1 - x + x * v)

lemma crit_factor_identity {R : Type*} [CommRing R] (x v : R) :
    N_dv_poly x v * Qv_poly x v - N_poly x v * Qv_dv_poly x v =
    M_poly x v *
      (-2*v + v^2 + 8*x*v - 10*x*v^2 + 4*x*v^3 - x*v^4 - 12*x^2*v + 25*x^2*v^2 - 18*x^2*v^3 +
        5*x^2*v^4 + 8*x^3*v - 25*x^3*v^2 + 26*x^3*v^3 - 8*x^3*v^4 - 2*x^3*v^5 + x^3*v^6 -
        2*x^4*v + 10*x^4*v^2 - 14*x^4*v^3 + 3*x^4*v^4 + 6*x^4*v^5 - 3*x^4*v^6 - x^5*v^2 +
        2*x^5*v^3 + 2*x^5*v^4 - 8*x^5*v^5 + 7*x^5*v^6 - 2*x^5*v^7 - x^6*v^4 + 4*x^6*v^5 -
        6*x^6*v^6 + 4*x^6*v^7 - x^6*v^8) := by
  unfold N_dv_poly Qv_poly N_poly Qv_dv_poly M_poly
  ring

/-- Recursive coefficients of `u(s) = 1 + ...` in `PowerSeries ℚ` solving
`u^2 = 1 + 4 s u + 5 s^2 u^2 + s^4 u^2 + 2 s^5 u^3`. -/
def uCoeff : ℕ → ℚ
  | 0 => 1
  | n + 1 =>
    let midSq : ℚ := ∑ k : Fin n, uCoeff (k.1 + 1) * uCoeff (n - k.1)
    let t1 : ℚ := 4 * uCoeff n
    let t2 : ℚ := match h : n with
      | 0 => 0
      | m + 1 => 5 * ∑ k : Fin (m + 1), uCoeff k.1 * uCoeff (m - k.1)
    let t4 : ℚ := match h : n with
      | 0 | 1 | 2 => 0
      | m + 3 => ∑ k : Fin (m + 1), uCoeff k.1 * uCoeff (m - k.1)
    let t5 : ℚ := match h : n with
      | 0 | 1 | 2 | 3 => 0
      | m + 4 => 2 * ∑ i : Fin (m + 1), uCoeff i.1 *
          (∑ k : Fin (m - i.1 + 1), uCoeff k.1 * uCoeff (m - i.1 - k.1))
    (t1 + t2 + t4 + t5 - midSq) / 2
termination_by n => n
decreasing_by
  all_goals
    try (have := k.isLt; have := i.isLt; omega)
    try (have := k.isLt; omega)
    try (have := i.isLt; omega)
    try omega

noncomputable def u_ps : PowerSeries ℚ := PowerSeries.mk uCoeff
noncomputable def vPlus_ps : PowerSeries ℚ := 1 + PowerSeries.X * u_ps

/-- Flip `s ↦ -s` in `PowerSeries ℚ`. -/
noncomputable def flipSign : PowerSeries ℚ →+* PowerSeries ℚ where
  toFun f := PowerSeries.mk fun n => (-1 : ℚ) ^ n * PowerSeries.coeff n f
  map_one' := by
    apply PowerSeries.ext; intro n
    simp only [PowerSeries.coeff_mk, PowerSeries.coeff_one]
    split_ifs with h <;> simp [h]
  map_zero' := by apply PowerSeries.ext; intro n; simp
  map_add' f g := by apply PowerSeries.ext; intro n; simp [mul_add]
  map_mul' f g := by
    apply PowerSeries.ext; intro n
    simp only [PowerSeries.coeff_mk, PowerSeries.coeff_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hsum : p.1 + p.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    rw [← hsum, pow_add]; ring

noncomputable def vMinus_ps : PowerSeries ℚ := flipSign vPlus_ps

lemma flipSign_X : flipSign PowerSeries.X = -PowerSeries.X := by
  apply PowerSeries.ext; intro n
  simp only [flipSign, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    PowerSeries.coeff_mk, map_neg, PowerSeries.coeff_X]
  split_ifs with h
  · subst h; norm_num
  · simp

lemma flipSign_X_sq : flipSign (PowerSeries.X ^ 2) = PowerSeries.X ^ 2 := by
  rw [map_pow, flipSign_X]; ring

lemma coeff_X_pow_mul_Q (k n : ℕ) (f : PowerSeries ℚ) :
    PowerSeries.coeff n (PowerSeries.X ^ k * f) =
      if k ≤ n then PowerSeries.coeff (n - k) f else 0 := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc]
    cases n with
    | zero => simp
    | succ m =>
      rw [PowerSeries.coeff_succ_X_mul, ih m]
      by_cases h1 : k ≤ m
      · rw [if_pos h1, if_pos (Nat.succ_le_succ h1), Nat.succ_sub_succ_eq_sub]
      · rw [if_neg h1, if_neg (fun h2 => h1 (Nat.le_of_succ_le_succ h2))]

lemma u_ps_eq :
    u_ps ^ 2 = 1 + 4 * PowerSeries.X * u_ps + 5 * PowerSeries.X ^ 2 * u_ps ^ 2 +
      PowerSeries.X ^ 4 * u_ps ^ 2 + 2 * PowerSeries.X ^ 5 * u_ps ^ 3 := by
  have hsq : ∀ m, PowerSeries.coeff m (u_ps ^ 2) =
      ∑ k : Fin (m + 1), uCoeff k.1 * uCoeff (m - k.1) := by
    intro m
    rw [pow_two, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => PowerSeries.coeff i u_ps * PowerSeries.coeff j u_ps) m,
      ← Fin.sum_univ_eq_sum_range]
    simp [u_ps]
  have hcube : ∀ m, PowerSeries.coeff m (u_ps ^ 3) =
      ∑ i : Fin (m + 1), uCoeff i.1 *
        (∑ k : Fin (m - i.1 + 1), uCoeff k.1 * uCoeff (m - i.1 - k.1)) := by
    intro m
    rw [show u_ps ^ 3 = u_ps * u_ps ^ 2 by ring, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => PowerSeries.coeff i u_ps * PowerSeries.coeff j (u_ps ^ 2)) m,
      ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hsq (m - i.1)]; simp [u_ps]
  have hXpow := coeff_X_pow_mul_Q
  apply PowerSeries.ext; intro n
  cases n with
  | zero =>
    rw [hsq 0]
    simp only [map_add, PowerSeries.coeff_one, ↓reduceIte,
      show PowerSeries.coeff 0 (4 * PowerSeries.X * u_ps) = 0 by
        rw [show 4 * PowerSeries.X * u_ps = PowerSeries.X * (4 * u_ps) by ring]; simp,
      show PowerSeries.coeff 0 (5 * PowerSeries.X ^ 2 * u_ps ^ 2) = 0 by
        rw [show 5 * PowerSeries.X ^ 2 * u_ps ^ 2 = PowerSeries.X ^ 2 * (5 * u_ps ^ 2) by ring, hXpow]; simp,
      show PowerSeries.coeff 0 (PowerSeries.X ^ 4 * u_ps ^ 2) = 0 by rw [hXpow]; simp,
      show PowerSeries.coeff 0 (2 * PowerSeries.X ^ 5 * u_ps ^ 3) = 0 by
        rw [show 2 * PowerSeries.X ^ 5 * u_ps ^ 3 = PowerSeries.X ^ 5 * (2 * u_ps ^ 3) by ring, hXpow]; simp,
      add_zero]
    simp [uCoeff]
  | succ n =>
    have hu_def : uCoeff (n + 1) =
        ((4 * uCoeff n +
          (match n with | 0 => 0 | m + 1 => 5 * ∑ k : Fin (m + 1), uCoeff k.1 * uCoeff (m - k.1)) +
          (match n with | 0 | 1 | 2 => 0 | m + 3 => ∑ k : Fin (m + 1), uCoeff k.1 * uCoeff (m - k.1)) +
          (match n with | 0 | 1 | 2 | 3 => 0 | m + 4 => 2 * ∑ i : Fin (m + 1), uCoeff i.1 *
            (∑ k : Fin (m - i.1 + 1), uCoeff k.1 * uCoeff (m - i.1 - k.1)))) -
          ∑ k : Fin n, uCoeff (k.1 + 1) * uCoeff (n - k.1)) / 2 := by
      conv_lhs => unfold uCoeff
      dsimp only
      congr 1; congr 1; congr 1
      · congr 1
        · congr 1; cases n <;> rfl
        · cases n with
          | zero => rfl
          | succ n1 => cases n1 with
            | zero => rfl
            | succ n2 => cases n2 <;> rfl
      · cases n with
        | zero => rfl
        | succ n1 => cases n1 with
          | zero => rfl
          | succ n2 => cases n2 with
            | zero => rfl
            | succ n3 => cases n3 <;> rfl
    have hL : PowerSeries.coeff (n + 1) (u_ps ^ 2) =
        2 * uCoeff (n + 1) + ∑ k : Fin n, uCoeff (k.1 + 1) * uCoeff (n - k.1) := by
      rw [pow_two, PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun i j => PowerSeries.coeff i u_ps * PowerSeries.coeff j u_ps) (n + 1),
        Finset.sum_range_succ, Finset.sum_range_succ']
      simp only [u_ps, PowerSeries.coeff_mk, Nat.sub_zero, Nat.sub_self, uCoeff, one_mul, mul_one]
      rw [← Fin.sum_univ_eq_sum_range]
      have hsub : ∀ k : Fin n, n + 1 - (k.1 + 1) = n - k.1 := fun k => by omega
      simp_rw [hsub]
      ring
    rw [hL, map_add, map_add, map_add, map_add]
    have hc1 : PowerSeries.coeff (n + 1) (1 : PowerSeries ℚ) = 0 := by
      rw [PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero n)]
    have ht1 : PowerSeries.coeff (n + 1) (4 * PowerSeries.X * u_ps) = 4 * uCoeff n := by
      rw [show 4 * PowerSeries.X * u_ps = PowerSeries.X * (PowerSeries.C 4 * u_ps) by
        rw [show (4 : PowerSeries ℚ) = PowerSeries.C 4 by rfl]; ring,
        PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul]
      simp [u_ps]
    have ht2 : PowerSeries.coeff (n + 1) (5 * PowerSeries.X ^ 2 * u_ps ^ 2) =
        match n with | 0 => 0 | m + 1 => 5 * ∑ k : Fin (m + 1), uCoeff k.1 * uCoeff (m - k.1) := by
      rw [show 5 * PowerSeries.X ^ 2 * u_ps ^ 2 = PowerSeries.X ^ 2 * (PowerSeries.C 5 * u_ps ^ 2) by
        rw [show (5 : PowerSeries ℚ) = PowerSeries.C 5 by rfl]; ring, hXpow]
      cases n with
      | zero => simp
      | succ m =>
        rw [if_pos (by omega), show m + 1 + 1 - 2 = m by omega, PowerSeries.coeff_C_mul, hsq m]
    have ht4 : PowerSeries.coeff (n + 1) (PowerSeries.X ^ 4 * u_ps ^ 2) =
        match n with | 0 | 1 | 2 => 0 | m + 3 => ∑ k : Fin (m + 1), uCoeff k.1 * uCoeff (m - k.1) := by
      rw [hXpow]
      cases n with
      | zero => simp
      | succ n1 => cases n1 with
        | zero => simp
        | succ n2 => cases n2 with
          | zero => simp
          | succ m =>
            rw [if_pos (by omega), show m + 1 + 1 + 1 + 1 - 4 = m by omega, hsq m]
    have ht5 : PowerSeries.coeff (n + 1) (2 * PowerSeries.X ^ 5 * u_ps ^ 3) =
        match n with
        | 0 | 1 | 2 | 3 => 0
        | m + 4 => 2 * ∑ i : Fin (m + 1), uCoeff i.1 *
            (∑ k : Fin (m - i.1 + 1), uCoeff k.1 * uCoeff (m - i.1 - k.1)) := by
      rw [show 2 * PowerSeries.X ^ 5 * u_ps ^ 3 = PowerSeries.X ^ 5 * (PowerSeries.C 2 * u_ps ^ 3) by
        rw [show (2 : PowerSeries ℚ) = PowerSeries.C 2 by rfl]; ring, hXpow]
      cases n with
      | zero => simp
      | succ n1 => cases n1 with
        | zero => simp
        | succ n2 => cases n2 with
          | zero => simp
          | succ n3 => cases n3 with
            | zero => simp
            | succ m =>
              rw [if_pos (by omega), show m + 1 + 1 + 1 + 1 + 1 - 5 = m by omega,
                PowerSeries.coeff_C_mul, hcube m]
    rw [hc1, zero_add, ht1, ht2, ht4, ht5, hu_def]
    ring

lemma M_poly_vPlus : M_poly (PowerSeries.X ^ 2) vPlus_ps = 0 := by
  have h := u_ps_eq
  unfold M_poly vPlus_ps
  revert h
  generalize (PowerSeries.X : PowerSeries ℚ) = s
  generalize u_ps = u
  intro h
  linear_combination -s ^ 2 * h

lemma M_poly_vMinus : M_poly (PowerSeries.X ^ 2) vMinus_ps = 0 := by
  have h := congrArg flipSign M_poly_vPlus
  unfold M_poly at h ⊢
  simp only [map_zero, map_sub, map_add, map_mul, map_pow, map_one, map_ofNat,
    flipSign_X] at h
  change _ = 0
  have heq : (-PowerSeries.X : PowerSeries ℚ) ^ 2 = PowerSeries.X ^ 2 := by ring
  rw [heq] at h
  exact h

/-- Embedding `PowerSeries ℚ →+* PowerSeries ℚ` sending `X ↦ X^2`. -/
noncomputable def evenExpand : PowerSeries ℚ →+* PowerSeries ℚ where
  toFun f := PowerSeries.mk fun n => if n % 2 = 0 then PowerSeries.coeff (n / 2) f else 0
  map_one' := by
    apply PowerSeries.ext; intro n
    simp only [PowerSeries.coeff_mk, PowerSeries.coeff_one]
    cases n with
    | zero => simp
    | succ m =>
      by_cases h1 : (m + 1) % 2 = 0
      · have hne : (m + 1) / 2 ≠ 0 := by omega
        rw [if_pos h1, if_neg hne, if_neg (Nat.succ_ne_zero m)]
      · rw [if_neg h1, if_neg (Nat.succ_ne_zero m)]
  map_zero' := by apply PowerSeries.ext; intro n; simp
  map_add' f g := by
    apply PowerSeries.ext; intro n
    simp only [PowerSeries.coeff_mk, map_add]
    split_ifs <;> simp
  map_mul' f g := by
    apply PowerSeries.ext; intro n
    simp only [PowerSeries.coeff_mk, PowerSeries.coeff_mul]
    split_ifs with hpar
    · -- n = 2m
      have hbij : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (n / 2),
          PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 g =
          ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
            (if p.1 % 2 = 0 then PowerSeries.coeff (p.1 / 2) f else 0) *
            (if p.2 % 2 = 0 then PowerSeries.coeff (p.2 / 2) g else 0) := by
        have hite : ∀ p : ℕ × ℕ,
            (if p.1 % 2 = 0 then PowerSeries.coeff (p.1 / 2) f else 0) *
              (if p.2 % 2 = 0 then PowerSeries.coeff (p.2 / 2) g else 0) =
            if p.1 % 2 = 0 ∧ p.2 % 2 = 0 then
              PowerSeries.coeff (p.1 / 2) f * PowerSeries.coeff (p.2 / 2) g
            else 0 := by
          intro p; by_cases h1 : p.1 % 2 = 0 <;> by_cases h2 : p.2 % 2 = 0 <;> simp [h1, h2]
        simp_rw [hite]
        rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun p _ => (2 * p.1, 2 * p.2)) ?_ ?_ ?_ ?_
        · intro p hp
          rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
          simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal]
          omega
        · intro p1 _ p2 _ heq
          simp only [Prod.mk.injEq] at heq
          exact Prod.ext (by omega) (by omega)
        · intro q hq
          simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hq
          refine ⟨(q.1 / 2, q.2 / 2), ?_, ?_⟩
          · rw [Finset.HasAntidiagonal.mem_antidiagonal]; omega
          · ext <;> dsimp <;> omega
        · intro p _
          simp [Nat.mul_div_right _ (by norm_num : 0 < 2)]
      exact hbij
    · symm
      refine Finset.sum_eq_zero fun p hp => ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      by_cases h1 : p.1 % 2 = 0
      · have h2 : ¬ p.2 % 2 = 0 := by omega
        simp [h2]
      · simp [h1]

lemma evenExpand_X : evenExpand PowerSeries.X = PowerSeries.X ^ 2 := by
  apply PowerSeries.ext; intro n
  simp only [evenExpand, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    PowerSeries.coeff_mk, PowerSeries.coeff_X, PowerSeries.coeff_X_pow]
  split_ifs with h1 h2 h3 <;> try rfl
  all_goals omega

lemma evenExpand_injective : Function.Injective evenExpand := by
  intro f g h
  apply PowerSeries.ext; intro n
  have h2 := congrArg (PowerSeries.coeff (2 * n)) h
  simp only [evenExpand, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    PowerSeries.coeff_mk, Nat.mul_mod_right, ↓reduceIte,
    Nat.mul_div_right _ (by norm_num : 0 < 2)] at h2
  exact h2

/-- The cubic root `r_ps ∈ PowerSeries ℚ` with `r_ps(0) = 1`, defined via
`evenExpand r_ps = 1 - 5 s^2 + 5 s^4 - 2 s^4 (vPlus + vMinus)`. -/
noncomputable def r_ps : PowerSeries ℚ :=
  1 - 5 * PowerSeries.X + 5 * PowerSeries.X ^ 2 -
    2 * PowerSeries.X ^ 2 * PowerSeries.mk (fun n => PowerSeries.coeff (2 * n) (vPlus_ps + vMinus_ps))

lemma evenExpand_r_ps :
    evenExpand r_ps = 1 - 5 * PowerSeries.X ^ 2 + 5 * PowerSeries.X ^ 4 -
      2 * PowerSeries.X ^ 4 * (vPlus_ps + vMinus_ps) := by
  unfold r_ps
  simp only [map_sub, map_add, map_mul, map_pow, map_one, map_ofNat, evenExpand_X]
  have hsum : evenExpand (PowerSeries.mk fun n =>
      PowerSeries.coeff (2 * n) vPlus_ps + PowerSeries.coeff (2 * n) vMinus_ps) =
      vPlus_ps + vMinus_ps := by
    apply PowerSeries.ext; intro n
    simp only [evenExpand, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
      PowerSeries.coeff_mk, map_add, vMinus_ps, flipSign]
    split_ifs with hpar
    · have h2 : 2 * (n / 2) = n := by omega
      rw [h2]
    · have hodd : (-1 : ℚ) ^ n = -1 := Odd.neg_one_pow (Nat.odd_iff.mpr (by omega))
      rw [hodd]; ring
  rw [hsum]; ring

lemma r_ps_cubic_and_vieta :
    F_cubic PowerSeries.X r_ps = 0 ∧
    (2 * PowerSeries.X ^ 4 * vPlus_ps) * (2 * PowerSeries.X ^ 4 * vMinus_ps) =
      (evenExpand r_ps) ^ 2 - (1 - 5 * PowerSeries.X ^ 2 + 5 * PowerSeries.X ^ 4) * evenExpand r_ps +
        4 * PowerSeries.X ^ 4 * (1 - 3 * PowerSeries.X ^ 2 + 2 * PowerSeries.X ^ 4) := by
  set s := (PowerSeries.X : PowerSeries ℚ)
  set x := s ^ 2
  set w1 := 2 * x ^ 2 * vPlus_ps
  set w2 := 2 * x ^ 2 * vMinus_ps
  set r := evenExpand r_ps
  have hsum : w1 + w2 = 1 - 5 * x + 5 * x ^ 2 - r := by
    dsimp only [w1, w2, r, x, s]
    rw [evenExpand_r_ps]; ring
  have hw1_cub : F_cubic x w1 = 0 := by
    have h := M_poly_vPlus
    unfold M_poly at h; unfold F_cubic
    dsimp only [w1, x, s]
    linear_combination 4 * s ^ 8 * h
  have hw2_cub : F_cubic x w2 = 0 := by
    have h := M_poly_vMinus
    unfold M_poly at h; unfold F_cubic
    dsimp only [w2, x, s]
    linear_combination 4 * s ^ 8 * h
  have hw_diff_ne : w1 - w2 ≠ 0 := by
    intro h
    have hc := congrArg (PowerSeries.coeff 5) h
    have hsub : w1 - w2 = PowerSeries.X ^ 4 * (2 * (vPlus_ps - vMinus_ps)) := by
      dsimp only [w1, w2, x, s]; ring
    rw [hsub] at hc
    have h5 : PowerSeries.coeff 5 (PowerSeries.X ^ 4 * (2 * (vPlus_ps - vMinus_ps))) =
        2 * PowerSeries.coeff 1 (vPlus_ps - vMinus_ps) := by
      rw [show PowerSeries.X ^ 4 * (2 * (vPlus_ps - vMinus_ps)) =
        PowerSeries.X * (PowerSeries.X * (PowerSeries.X * (PowerSeries.X *
          (PowerSeries.C 2 * (vPlus_ps - vMinus_ps))))) by
        rw [show (2 : PowerSeries ℚ) = PowerSeries.C 2 by rfl]; ring]
      simp [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul]
    rw [h5, map_sub, map_zero] at hc
    have hvp1 : PowerSeries.coeff 1 vPlus_ps = 1 := by
      simp [vPlus_ps, u_ps, uCoeff, PowerSeries.coeff_succ_X_mul]
    have hvm1 : PowerSeries.coeff 1 vMinus_ps = -1 := by
      simp [vMinus_ps, flipSign, hvp1]
    rw [hvp1, hvm1] at hc
    norm_num at hc
  have hdiff : (w1 - w2) *
      (w1 ^ 2 + w1 * w2 + w2 ^ 2 - (1 - 5 * x + 5 * x ^ 2) * (w1 + w2) +
        4 * x ^ 2 * (1 - 3 * x + 2 * x ^ 2)) = 0 := by
    unfold F_cubic at hw1_cub hw2_cub
    linear_combination hw1_cub - hw2_cub
  have hquad : w1 ^ 2 + w1 * w2 + w2 ^ 2 - (1 - 5 * x + 5 * x ^ 2) * (w1 + w2) +
      4 * x ^ 2 * (1 - 3 * x + 2 * x ^ 2) = 0 :=
    (mul_eq_zero.mp hdiff).resolve_left hw_diff_ne
  have hprod : w1 * w2 = r ^ 2 - (1 - 5 * x + 5 * x ^ 2) * r +
      4 * x ^ 2 * (1 - 3 * x + 2 * x ^ 2) := by
    have hpoly : ∀ a b c c2 c1 : PowerSeries ℚ,
        a + b = c2 - c → a ^ 2 + a * b + b ^ 2 - c2 * (a + b) + c1 = 0 →
        a * b = c ^ 2 - c2 * c + c1 := fun a b c c2 c1 h1 h2 => by
      linear_combination -h2 + (a + b - c) * h1
    exact hpoly w1 w2 r (1 - 5 * x + 5 * x ^ 2) (4 * x ^ 2 * (1 - 3 * x + 2 * x ^ 2)) hsum hquad
  have hr_cub_even : F_cubic x r = 0 := by
    have hpoly : ∀ a b c c2 c1 c0 : PowerSeries ℚ,
        a + b = c2 - c → a * b = c ^ 2 - c2 * c + c1 →
        a ^ 3 - c2 * a ^ 2 + c1 * a - c0 = 0 → c ^ 3 - c2 * c ^ 2 + c1 * c - c0 = 0 :=
      fun a b c c2 c1 c0 h1 h2 h3 => by
        linear_combination h3 - (c - a) * h2 + (c - a) * a * h1
    unfold F_cubic at hw1_cub ⊢
    exact hpoly w1 w2 r (1 - 5 * x + 5 * x ^ 2) (4 * x ^ 2 * (1 - 3 * x + 2 * x ^ 2))
      (4 * x ^ 4 * (1 - x) ^ 2) hsum hprod hw1_cub
  have hr_cub : F_cubic PowerSeries.X r_ps = 0 := by
    apply evenExpand_injective
    rw [map_zero]
    unfold F_cubic at hr_cub_even ⊢
    simpa only [map_sub, map_add, map_mul, map_pow, map_one, map_ofNat, evenExpand_X] using hr_cub_even
  exact ⟨hr_cub, by
    have hx2 : x ^ 2 = PowerSeries.X ^ 4 := by dsimp only [x, s]; ring
    have hw1 : w1 = 2 * PowerSeries.X ^ 4 * vPlus_ps := by dsimp only [w1, x, s]; ring
    have hw2 : w2 = 2 * PowerSeries.X ^ 4 * vMinus_ps := by dsimp only [w2, x, s]; ring
    rw [hw1, hw2, hx2] at hprod
    exact hprod⟩

/-! ### Step 3b: Differentiating the quadratic equation at `v_+` and `v_-` -/

/-- Partial derivative with respect to `v` on `PowerSeries (Polynomial ℚ)`. -/
noncomputable def derivV (F : PowerSeries (Polynomial ℚ)) : PowerSeries (Polynomial ℚ) :=
  PowerSeries.mk fun n => Polynomial.derivative (PowerSeries.coeff n F)

lemma derivV_add (F G : PowerSeries (Polynomial ℚ)) :
    derivV (F + G) = derivV F + derivV G := by
  apply PowerSeries.ext; intro n; simp [derivV]

lemma derivV_sub (F G : PowerSeries (Polynomial ℚ)) :
    derivV (F - G) = derivV F - derivV G := by
  apply PowerSeries.ext; intro n; simp [derivV]

lemma derivV_mul (F G : PowerSeries (Polynomial ℚ)) :
    derivV (F * G) = derivV F * G + F * derivV G := by
  apply PowerSeries.ext; intro n
  simp only [derivV, map_add, PowerSeries.coeff_mk, PowerSeries.coeff_mul,
    Polynomial.derivative_sum, Polynomial.derivative_mul, Finset.sum_add_distrib]

lemma derivV_sq (F : PowerSeries (Polynomial ℚ)) :
    derivV (F ^ 2) = 2 * F * derivV F := by
  rw [pow_two, derivV_mul]; ring

lemma derivV_map_C (f : PowerSeries ℚ) :
    derivV (PowerSeries.map Polynomial.C f) = 0 := by
  apply PowerSeries.ext; intro n; simp [derivV]

lemma derivV_X : derivV (PowerSeries.X : PowerSeries (Polynomial ℚ)) = 0 := by
  apply PowerSeries.ext; intro n
  simp only [derivV, PowerSeries.coeff_mk, PowerSeries.coeff_X, map_zero]
  split_ifs <;> simp

lemma derivV_vP : derivV vP = 1 := by
  apply PowerSeries.ext; intro n
  simp only [derivV, vP, PowerSeries.coeff_mk, PowerSeries.coeff_C, PowerSeries.coeff_one]
  split_ifs <;> simp

lemma derivV_neg (F : PowerSeries (Polynomial ℚ)) :
    derivV (-F) = -derivV F := by
  apply PowerSeries.ext; intro n; simp [derivV]

lemma derivV_ofNat (k : ℕ) [k.AtLeastTwo] :
    derivV (no_index (OfNat.ofNat k) : PowerSeries (Polynomial ℚ)) = 0 := by
  have h : (OfNat.ofNat k : PowerSeries (Polynomial ℚ)) =
      PowerSeries.map Polynomial.C (OfNat.ofNat k : PowerSeries ℚ) := (map_ofNat _ k).symm
  rw [h, derivV_map_C]

lemma derivV_N_poly :
    derivV (N_poly PowerSeries.X vP) = N_dv_poly PowerSeries.X vP := by
  unfold N_poly N_dv_poly
  simp only [derivV_add, derivV_sub, derivV_neg, derivV_mul, pow_succ, pow_zero, derivV_vP, derivV_X,
    derivV_ofNat, show derivV (1 : PowerSeries (Polynomial ℚ)) = 0 by simpa using derivV_map_C 1]
  ring

lemma derivV_Qv_poly :
    derivV (Qv_poly PowerSeries.X vP) = Qv_dv_poly PowerSeries.X vP := by
  unfold Qv_poly Qv_dv_poly
  simp only [derivV_add, derivV_sub, derivV_mul, pow_succ, pow_zero, derivV_vP, derivV_X,
    show derivV (1 : PowerSeries (Polynomial ℚ)) = 0 by simpa using derivV_map_C 1]
  ring

/-- Evaluate `F : PowerSeries (Polynomial ℚ)` at `(x = s^2, v = g(s))` in `PowerSeries ℚ`. -/
noncomputable def evalEvenPS (g : PowerSeries ℚ) : PowerSeries (Polynomial ℚ) →+* PowerSeries ℚ where
  toFun F := PowerSeries.mk fun n =>
    ∑ k ∈ Finset.range (n / 2 + 1),
      PowerSeries.coeff (n - 2 * k) (Polynomial.aeval g (PowerSeries.coeff k F))
  map_one' := by
    apply PowerSeries.ext; intro n
    simp only [PowerSeries.coeff_mk, PowerSeries.coeff_one]
    cases n with
    | zero => simp
    | succ m =>
      rw [Finset.sum_eq_single 0]
      · simp
      · intro k _ hk; simp [PowerSeries.coeff_one, hk]
      · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h
  map_zero' := by apply PowerSeries.ext; intro n; simp
  map_add' F G := by
    apply PowerSeries.ext; intro n
    simp only [PowerSeries.coeff_mk, map_add, Finset.sum_add_distrib]
  map_mul' F G := by
    -- Factor through evenExpand on the x-variable: evalEvenPS g F = eval1PS g (evenExpand_poly F)!
    -- Actually prove directly using the same 4-index bijection as eval2PS!
    apply PowerSeries.ext; intro n
    simp only [PowerSeries.coeff_mk, PowerSeries.coeff_mul]
    have hL : ∑ k ∈ Finset.range (n / 2 + 1), PowerSeries.coeff (n - 2 * k)
        (Polynomial.aeval g (∑ p ∈ Finset.HasAntidiagonal.antidiagonal k,
          PowerSeries.coeff p.1 F * PowerSeries.coeff p.2 G)) =
        ∑ k ∈ Finset.range (n / 2 + 1), ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k,
          ∑ q ∈ Finset.HasAntidiagonal.antidiagonal (n - 2 * k),
            PowerSeries.coeff q.1 (Polynomial.aeval g (PowerSeries.coeff p.1 F)) *
            PowerSeries.coeff q.2 (Polynomial.aeval g (PowerSeries.coeff p.2 G)) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [map_mul, PowerSeries.coeff_mul]
    rw [hL]
    let T : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
      ((Finset.range (n + 1) ×ˢ Finset.range (n + 1)) ×ˢ
        (Finset.range (n + 1) ×ˢ Finset.range (n + 1))).filter
        (fun t => 2 * t.1.1 + 2 * t.1.2 + t.2.1 + t.2.2 = n)
    let f : (ℕ × ℕ) × (ℕ × ℕ) → ℚ := fun t =>
      PowerSeries.coeff t.2.1 (Polynomial.aeval g (PowerSeries.coeff t.1.1 F)) *
      PowerSeries.coeff t.2.2 (Polynomial.aeval g (PowerSeries.coeff t.1.2 G))
    have h1 : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
        (∑ i ∈ Finset.range (p.1 / 2 + 1),
          PowerSeries.coeff (p.1 - 2 * i) (Polynomial.aeval g (PowerSeries.coeff i F))) *
        (∑ j ∈ Finset.range (p.2 / 2 + 1),
          PowerSeries.coeff (p.2 - 2 * j) (Polynomial.aeval g (PowerSeries.coeff j G))) =
        ∑ t ∈ T, f t := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_bij (fun x _ => ((x.1.2, x.2), (x.1.1.1 - 2 * x.1.2, x.1.1.2 - 2 * x.2)))
        ?_ ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal, Finset.mem_range] at hx
        simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        omega
      · intro x1 hx1 x2 hx2 heq
        simp only [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal, Finset.mem_range] at hx1 hx2
        simp only [Prod.mk.injEq] at heq
        rcases x1 with ⟨⟨⟨a1, b1⟩, i1⟩, j1⟩
        rcases x2 with ⟨⟨⟨a2, b2⟩, i2⟩, j2⟩
        dsimp at heq hx1 hx2
        have hi : i1 = i2 := heq.1.1
        have hj : j1 = j2 := heq.1.2
        have ha : a1 = a2 := by omega
        have hb : b1 = b2 := by omega
        subst hi; subst hj; subst ha; subst hb; rfl
      · intro t ht
        simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at ht
        refine ⟨⟨⟨(2 * t.1.1 + t.2.1, 2 * t.1.2 + t.2.2), t.1.1⟩, t.1.2⟩, ?_, ?_⟩
        · simp only [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal, Finset.mem_range]
          omega
        · ext <;> dsimp <;> omega
      · intro _ _; rfl
    have h2 : ∑ k ∈ Finset.range (n / 2 + 1), ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k,
        ∑ q ∈ Finset.HasAntidiagonal.antidiagonal (n - 2 * k),
          PowerSeries.coeff q.1 (Polynomial.aeval g (PowerSeries.coeff p.1 F)) *
          PowerSeries.coeff q.2 (Polynomial.aeval g (PowerSeries.coeff p.2 G)) =
        ∑ t ∈ T, f t := by
      rw [Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_bij (fun x _ => (x.1.2, x.2)) ?_ ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal, Finset.mem_range] at hx
        simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        omega
      · intro x1 hx1 x2 hx2 heq
        simp only [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal, Finset.mem_range] at hx1 hx2
        simp only [Prod.mk.injEq] at heq
        rcases x1 with ⟨⟨k1, p1⟩, q1⟩
        rcases x2 with ⟨⟨k2, p2⟩, q2⟩
        dsimp at heq hx1 hx2
        have hp : p1 = p2 := heq.1
        have hq : q1 = q2 := heq.2
        subst hp; subst hq
        have hk : k1 = k2 := by omega
        subst hk; rfl
      · intro t ht
        simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at ht
        refine ⟨⟨⟨t.1.1 + t.1.2, t.1⟩, t.2⟩, ?_, rfl⟩
        rw [Finset.mem_sigma, Finset.mem_sigma, Finset.mem_range,
          Finset.HasAntidiagonal.mem_antidiagonal, Finset.HasAntidiagonal.mem_antidiagonal]
        dsimp only
        exact ⟨⟨by omega, rfl⟩, by omega⟩
      · intro _ _; rfl
    rw [h1, h2]

lemma evalEvenPS_X (g : PowerSeries ℚ) : evalEvenPS g PowerSeries.X = PowerSeries.X ^ 2 := by
  apply PowerSeries.ext; intro n
  simp only [evalEvenPS, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    PowerSeries.coeff_mk, PowerSeries.coeff_X_pow]
  by_cases h1 : 1 ∈ Finset.range (n / 2 + 1)
  · rw [Finset.sum_eq_single 1]
    · simp only [PowerSeries.coeff_X, ↓reduceIte, map_one, PowerSeries.coeff_one]
      split_ifs with ha hb <;> try rfl
      all_goals simp only [Finset.mem_range] at h1; omega
    · intro k _ hk; simp [PowerSeries.coeff_X, hk]
    · intro hnot; exact absurd h1 hnot
  · simp only [Finset.mem_range, not_lt] at h1
    rw [Finset.sum_eq_zero, if_neg (by omega)]
    intro k hk
    simp only [Finset.mem_range] at hk
    simp [PowerSeries.coeff_X, show k ≠ 1 by omega]

lemma evalEvenPS_vP (g : PowerSeries ℚ) : evalEvenPS g vP = g := by
  apply PowerSeries.ext; intro n
  simp only [evalEvenPS, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    PowerSeries.coeff_mk, vP]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro k _ hk; simp [PowerSeries.coeff_C, hk]
  · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) hnot

lemma evalEvenPS_map_C (g : PowerSeries ℚ) (f : PowerSeries ℚ) :
    evalEvenPS g (PowerSeries.map Polynomial.C f) = evenExpand f := by
  apply PowerSeries.ext; intro n
  simp only [evalEvenPS, evenExpand, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    PowerSeries.coeff_mk, PowerSeries.coeff_map, Polynomial.aeval_C (R := ℚ) (A := PowerSeries ℚ)]
  split_ifs with hpar
  · rw [Finset.sum_eq_single (n / 2)]
    · have h0 : n - 2 * (n / 2) = 0 := by omega
      rw [h0]
      change PowerSeries.coeff 0 (PowerSeries.C _) = _
      simp
    · intro k hk hne
      simp only [Finset.mem_range] at hk
      change PowerSeries.coeff (n - 2 * k) (PowerSeries.C _) = 0
      rw [PowerSeries.coeff_C, if_neg (by omega)]
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) hnot
  · refine Finset.sum_eq_zero fun k hk => ?_
    simp only [Finset.mem_range] at hk
    change PowerSeries.coeff (n - 2 * k) (PowerSeries.C _) = 0
    rw [PowerSeries.coeff_C, if_neg (by omega)]

set_option maxHeartbeats 600000 in
/-- The key critical-value identity: `B(x) = -(t_+ + t_-)` in cleared-denominator form! -/
lemma critical_value_sum_eq :
    let s := (PowerSeries.X : PowerSeries ℚ)
    let x := s ^ 2
    let B_even := evenExpand (2 * c1_ps + 4 * PowerSeries.X * (1 - PowerSeries.X))
    N_poly x vPlus_ps * Qv_poly x vMinus_ps + N_poly x vMinus_ps * Qv_poly x vPlus_ps +
      (1 - x) * B_even * Qv_poly x vPlus_ps * Qv_poly x vMinus_ps = 0 := by
  rcases exists_c0_H_poly with ⟨c0, hc0⟩
  let xP := (PowerSeries.X : PowerSeries (Polynomial ℚ))
  let D_p : PowerSeries (Polynomial ℚ) := (1 - xP) * Qv_poly xP vP
  let N_p : PowerSeries (Polynomial ℚ) := N_poly xP vP
  let Y_p : PowerSeries (Polynomial ℚ) :=
    2 * xP * vP ^ 2 * (1 - xP) * (1 - xP + xP * vP) ^ 2 * (1 + (vP - 1) * W0_ps) -
    N_p - c1_poly * D_p
  let B_p : PowerSeries (Polynomial ℚ) :=
    PowerSeries.map Polynomial.C (2 * c1_ps + 4 * PowerSeries.X * (1 - PowerSeries.X))
  let C_p : PowerSeries (Polynomial ℚ) :=
    PowerSeries.map Polynomial.C (c1_ps ^ 2 + 4 * PowerSeries.X * c0)
  have hY_sq : Y_p ^ 2 = N_p ^ 2 + B_p * N_p * D_p + C_p * D_p ^ 2 := by
    have h1 : (1 - xP) * (invOneSubX : PowerSeries (Polynomial ℚ)) = 1 := one_sub_X_mul_invOneSubX
    have h2 : (1 - xP + xP * vP) * inv1mxv = 1 := one_sub_X_add_Xv_mul_inv1mxv
    have h2sq : (1 - xP + xP * vP) ^ 2 * inv1mxv ^ 2 = 1 := by rw [← mul_pow, h2, one_pow]
    have hH_mul : (1 - xP) * (1 - xP + xP * vP) ^ 2 * H_poly =
        (1 + (vP - 1) * (W0_ps + 1 - xP)) * N_p -
        xP * vP ^ 2 * (1 - xP) * (1 - xP + xP * vP) ^ 2 * (1 + (vP - 1) * W0_ps) ^ 2 +
        c1_poly * D_p * (1 + (vP - 1) * W0_ps) := by
      unfold H_poly D_p Qv_poly N_p
      calc (1 - xP) * (1 - xP + xP * vP) ^ 2 *
          ((1 + (vP - 1) * (W0_ps + 1 - xP)) * (N_poly xP vP * invOneSubX * inv1mxv ^ 2) -
            xP * vP ^ 2 * (1 + (vP - 1) * W0_ps) ^ 2 +
            c1_poly * vP ^ 2 * (vP - 1) * (1 + (vP - 1) * W0_ps))
          = (1 + (vP - 1) * (W0_ps + 1 - xP)) * N_poly xP vP *
              ((1 - xP) * invOneSubX) * ((1 - xP + xP * vP) ^ 2 * inv1mxv ^ 2) -
            xP * vP ^ 2 * (1 - xP) * (1 - xP + xP * vP) ^ 2 * (1 + (vP - 1) * W0_ps) ^ 2 +
            c1_poly * ((1 - xP) * (vP ^ 2 * (vP - 1) * (1 - xP + xP * vP) ^ 2)) *
              (1 + (vP - 1) * W0_ps) := by ring
        _ = _ := by rw [h1, h2sq]; ring
    rw [hc0] at hH_mul
    have hBp : B_p = 2 * c1_poly + 4 * xP * (1 - xP) := by
      unfold B_p c1_poly
      simp only [map_add, map_mul, map_sub, map_one, map_ofNat, PowerSeries.map_X]; rfl
    have hCp : C_p = c1_poly ^ 2 + 4 * xP * PowerSeries.map Polynomial.C c0 := by
      unfold C_p c1_poly
      simp only [map_add, map_mul, map_pow, map_ofNat, PowerSeries.map_X]; rfl
    rw [hBp, hCp]
    have hquad_alg : ∀ x v T W N c1 c0v : PowerSeries (Polynomial ℚ),
        let D := (v - 1) * T
        let Y := 2 * x * T * (1 + (v - 1) * W) - N - c1 * D
        (-c0v * T * (v - 1) ^ 2 =
          (1 + (v - 1) * (W + 1 - x)) * N -
          x * T * (1 + (v - 1) * W) ^ 2 +
          c1 * D * (1 + (v - 1) * W)) →
        Y ^ 2 = N ^ 2 + (2 * c1 + 4 * x * (1 - x)) * N * D + (c1 ^ 2 + 4 * x * c0v) * D ^ 2 := by
      intro x v T W N c1 c0v D Y h
      dsimp only [Y, D] at h ⊢
      linear_combination 4 * x * T * h
    have hY_eq : Y_p = 2 * xP * (vP ^ 2 * (1 - xP) * (1 - xP + xP * vP) ^ 2) * (1 + (vP - 1) * W0_ps) -
        N_p - c1_poly * ((vP - 1) * (vP ^ 2 * (1 - xP) * (1 - xP + xP * vP) ^ 2)) := by
      dsimp only [Y_p, D_p]; unfold Qv_poly; ring
    have hD_eq' : D_p = (vP - 1) * (vP ^ 2 * (1 - xP) * (1 - xP + xP * vP) ^ 2) := by
      dsimp only [D_p]; unfold Qv_poly; ring
    have hH_mul' : -(PowerSeries.map Polynomial.C c0) * (vP ^ 2 * (1 - xP) * (1 - xP + xP * vP) ^ 2) * (vP - 1) ^ 2 =
        (1 + (vP - 1) * (W0_ps + 1 - xP)) * N_p -
        xP * (vP ^ 2 * (1 - xP) * (1 - xP + xP * vP) ^ 2) * (1 + (vP - 1) * W0_ps) ^ 2 +
        c1_poly * ((vP - 1) * (vP ^ 2 * (1 - xP) * (1 - xP + xP * vP) ^ 2)) * (1 + (vP - 1) * W0_ps) := by
      rw [← hD_eq']
      linear_combination hH_mul
    rw [hY_eq, hD_eq']
    exact hquad_alg xP vP (vP ^ 2 * (1 - xP) * (1 - xP + xP * vP) ^ 2) W0_ps N_p c1_poly
      (PowerSeries.map Polynomial.C c0) hH_mul'
  -- Differentiate hY_sq with respect to v!
  have hY_dv : 2 * Y_p * derivV Y_p =
      (2 * N_p + B_p * D_p) * derivV N_p + (B_p * N_p + 2 * C_p * D_p) * derivV D_p := by
    have hquad : ∀ Y N D B C : PowerSeries (Polynomial ℚ),
        derivV B = 0 → derivV C = 0 → Y ^ 2 = N ^ 2 + B * N * D + C * D ^ 2 →
        2 * Y * derivV Y = (2 * N + B * D) * derivV N + (B * N + 2 * C * D) * derivV D := by
      intro Y N D B C hB hC h
      have hd := congrArg derivV h
      rw [derivV_sq, derivV_add, derivV_add, derivV_sq, derivV_mul, derivV_mul,
        derivV_mul, derivV_sq, hB, hC] at hd
      linear_combination hd
    exact hquad Y_p N_p D_p B_p C_p (derivV_map_C _) (derivV_map_C _) hY_sq
  -- Multiply by D_p and use derivV N_p * D_p - N_p * derivV D_p = (1 - xP) * (N_dv * Qv - N * Qv_dv)!
  have hD_dv : derivV D_p = (1 - xP) * Qv_dv_poly xP vP := by
    dsimp only [D_p]
    rw [derivV_mul, derivV_sub, show derivV (1 : PowerSeries (Polynomial ℚ)) = 0 by
      simpa using derivV_map_C 1, derivV_X, sub_self, zero_mul, zero_add, derivV_Qv_poly]
  have hcrit_eq : 2 * Y_p * (D_p * derivV Y_p - Y_p * derivV D_p) =
      (2 * N_p + B_p * D_p) * (1 - xP) * (N_dv_poly xP vP * Qv_poly xP vP - N_poly xP vP * Qv_dv_poly xP vP) := by
    have hNdv : derivV N_p = N_dv_poly xP vP := derivV_N_poly
    have hpoly : ∀ Y N D B C dY dN dD : PowerSeries (Polynomial ℚ),
        Y ^ 2 = N ^ 2 + B * N * D + C * D ^ 2 →
        2 * Y * dY = (2 * N + B * D) * dN + (B * N + 2 * C * D) * dD →
        2 * Y * (D * dY - Y * dD) = (2 * N + B * D) * (dN * D - N * dD) := by
      intro Y N D B C dY dN dD h1 h2
      linear_combination D * h2 - 2 * dD * h1
    have h1 := hpoly Y_p N_p D_p B_p C_p (derivV Y_p) (derivV N_p) (derivV D_p) hY_sq hY_dv
    rw [hNdv, hD_dv] at h1
    have hfac : (N_dv_poly xP vP * D_p - N_p * ((1 - xP) * Qv_dv_poly xP vP)) =
        (1 - xP) * (N_dv_poly xP vP * Qv_poly xP vP - N_poly xP vP * Qv_dv_poly xP vP) := by
      dsimp only [D_p, N_p]; ring
    rw [hfac] at h1
    rw [← hD_dv, ← mul_assoc] at h1
    exact h1
  -- Helper: evaluate at g ∈ {vPlus_ps, vMinus_ps} where M_poly (s^2) g = 0 and g = 1 ± s + O(s^2)!
  have hY_zero_of_M : ∀ (g : PowerSeries ℚ), M_poly (PowerSeries.X ^ 2) g = 0 →
      PowerSeries.coeff 0 g = 1 → (PowerSeries.coeff 1 g = 1 ∨ PowerSeries.coeff 1 g = -1) →
      evalEvenPS g Y_p = 0 := by
    intro g hMg hg0 hg1
    have hev := congrArg (evalEvenPS g) hcrit_eq
    have hcrit_eval : evalEvenPS g
        (N_dv_poly xP vP * Qv_poly xP vP - N_poly xP vP * Qv_dv_poly xP vP) = 0 := by
      rw [crit_factor_identity]
      rw [map_mul]
      have hM0 : evalEvenPS g (M_poly xP vP) = 0 := by
        dsimp only [xP]; unfold M_poly
        simp only [map_sub, map_add, map_mul, map_pow, map_one, map_ofNat,
          evalEvenPS_X, evalEvenPS_vP]
        exact hMg
      rw [hM0, zero_mul]
    simp only [map_mul, map_sub, hcrit_eval, mul_zero] at hev
    -- Show evalEvenPS g (D_p * derivV Y_p - Y_p * derivV D_p) ≠ 0 by checking coeff 2 = -2!
    set s := (PowerSeries.X : PowerSeries ℚ)
    set ε : ℚ := PowerSeries.coeff 1 g
    have hε2 : ε ^ 2 = 1 := by
      rcases hg1 with h | h <;> rw [h] <;> norm_num
    have hCε2 : PowerSeries.C ε ^ 2 = (1 : PowerSeries ℚ) := by
      rw [← map_pow, hε2, map_one]
    have hg_exp : ∃ t : PowerSeries ℚ, g = 1 + PowerSeries.C ε * s + s ^ 2 * t := by
      refine ⟨PowerSeries.mk fun n => PowerSeries.coeff (n + 2) g, ?_⟩
      apply PowerSeries.ext; intro n
      cases n with
      | zero =>
        rw [hg0, map_add, map_add, PowerSeries.coeff_one, if_pos rfl,
          PowerSeries.coeff_C_mul, PowerSeries.coeff_X, if_neg (by omega), mul_zero, add_zero,
          coeff_X_pow_mul_Q, if_neg (by omega), add_zero]
      | succ m =>
        cases m with
        | zero =>
          rw [map_add, map_add, PowerSeries.coeff_one, if_neg (by omega), zero_add,
            PowerSeries.coeff_C_mul, PowerSeries.coeff_X, if_pos rfl, mul_one,
            coeff_X_pow_mul_Q, if_neg (by omega), add_zero, zero_add]
        | succ k =>
          rw [map_add, map_add, PowerSeries.coeff_one, if_neg (by omega), zero_add,
            PowerSeries.coeff_C_mul, PowerSeries.coeff_X, if_neg (by omega), mul_zero, zero_add,
            coeff_X_pow_mul_Q, if_pos (by omega)]
          simp [show k + 1 + 1 - 2 = k by omega]
    rcases hg_exp with ⟨t, ht⟩
    have hD_mod : ∃ Q1 : PowerSeries ℚ, evalEvenPS g D_p = PowerSeries.C ε * s + s ^ 2 * Q1 := by
      have hD_eq : evalEvenPS g D_p = (1 - s ^ 2) * Qv_poly (s ^ 2) g := by
        dsimp only [D_p, xP]; unfold Qv_poly
        simp only [map_sub, map_add, map_mul, map_pow, map_one, evalEvenPS_X, evalEvenPS_vP]; rfl
      rw [hD_eq, ht]
      have hpoly : ∀ (s e t : PowerSeries ℚ), ∃ Q1,
          (1 - s ^ 2) * Qv_poly (s ^ 2) (1 + e * s + s ^ 2 * t) = e * s + s ^ 2 * Q1 := by
        intro s e t
        set v := 1 + e * s + s ^ 2 * t
        have hfac : (1 - s ^ 2) * Qv_poly (s ^ 2) v =
            (v - 1) * ((1 - s ^ 2) * v ^ 2 * (1 - s ^ 2 + s ^ 2 * v) ^ 2) := by
          unfold Qv_poly; ring
        have hv1 : v - 1 = e * s + s ^ 2 * t := by dsimp only [v]; ring
        have hrest : ∃ U, (1 - s ^ 2) * v ^ 2 * (1 - s ^ 2 + s ^ 2 * v) ^ 2 = 1 + s * U := by
          refine ⟨(2 * e + 2 * s * t + s * (e + s * t) ^ 2) - s * v ^ 2 +
            (1 - s ^ 2) * v ^ 2 * (2 * s * (v - 1) + s ^ 3 * (v - 1) ^ 2), ?_⟩
          have hv2 : v ^ 2 = 1 + s * (2 * e + 2 * s * t + s * (e + s * t) ^ 2) := by
            dsimp only [v]; ring
          linear_combination (1 - s ^ 2) * hv2
        rcases hrest with ⟨U, hU⟩
        refine ⟨t + (e + s * t) * U, ?_⟩
        rw [hfac, hv1, hU]; ring
      exact hpoly s (PowerSeries.C ε) t
    have hc1_div : ∃ c1t : PowerSeries ℚ, c1_ps = PowerSeries.X * c1t := by
      refine ⟨PowerSeries.X ^ 2 * A_ps +
        (3 - 8 * PowerSeries.X + 10 * PowerSeries.X ^ 2 - 6 * PowerSeries.X ^ 3) * invOneSubX, ?_⟩
      unfold c1_ps; ring
    rcases hc1_div with ⟨c1t, hc1t⟩
    have hc1_even : evalEvenPS g c1_poly = s ^ 2 * evenExpand c1t := by
      unfold c1_poly
      rw [evalEvenPS_map_C, hc1t, map_mul, evenExpand_X]
    have hY_mod : ∃ Q3 : PowerSeries ℚ, evalEvenPS g Y_p = s ^ 3 * Q3 := by
      have hN_mod : ∃ Pn : PowerSeries ℚ, evalEvenPS g N_p = 2 * s ^ 2 + s ^ 3 * Pn := by
        have hN_eq : evalEvenPS g N_p = N_poly (s ^ 2) g := by
          dsimp only [N_p, xP]; unfold N_poly
          simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_ofNat,
            evalEvenPS_X, evalEvenPS_vP]; rfl
        rw [hN_eq, ht]
        set v := 1 + PowerSeries.C ε * s + s ^ 2 * t
        set R1 : PowerSeries ℚ :=
          (6 - 4*s^2 + s^4) +
          (-25 + 23*s^2 - 9*s^4 + s^6)*v +
          (16 - 8*s^2 - 15*s^4 + 19*s^6 - 6*s^8)*v^2 +
          (7 - 25*s^2 + 49*s^4 - 47*s^6 + 17*s^8)*v^3 +
          (-5 + 14*s^2 - 27*s^4 + 30*s^6 - 14*s^8)*v^4 +
          (s^4 - 3*s^6 + 4*s^8)*v^6 - s^8*v^7
        refine ⟨2 * PowerSeries.C ε * t + s * t ^ 2 + (PowerSeries.C ε + s * t) * (v ^ 3 - 7 * v + 5) + s * R1, ?_⟩
        have hdecomp : N_poly (s ^ 2) v =
            (v - 1) ^ 2 + s ^ 2 * (1 + (v - 1) * (v ^ 3 - 7 * v + 5)) + s ^ 4 * R1 := by
          unfold N_poly; dsimp only [R1]; ring
        rw [hdecomp]
        have hv1 : v - 1 = s * (PowerSeries.C ε + s * t) := by dsimp only [v]; ring
        rw [hv1]
        linear_combination s ^ 2 * hCε2
      have hT_mod : ∃ Pt : PowerSeries ℚ,
          evalEvenPS g (2 * xP * vP ^ 2 * (1 - xP) * (1 - xP + xP * vP) ^ 2 *
            (1 + (vP - 1) * W0_ps)) = 2 * s ^ 2 + s ^ 3 * Pt := by
        simp only [map_mul, map_pow, map_add, map_sub, map_one, map_ofNat,
          show evalEvenPS g xP = s ^ 2 from evalEvenPS_X g, evalEvenPS_vP]
        set W := evalEvenPS g W0_ps
        rw [ht]
        set v := 1 + PowerSeries.C ε * s + s ^ 2 * t
        have hrest : ∃ U, v ^ 2 * (1 - s ^ 2) * (1 - s ^ 2 + s ^ 2 * v) ^ 2 *
            (1 + (v - 1) * W) = 1 + s * U := by
          have hv2 : v ^ 2 = 1 + s * (2 * PowerSeries.C ε + 2 * s * t +
              s * (PowerSeries.C ε + s * t) ^ 2) := by dsimp only [v]; ring
          have hv1 : v - 1 = s * (PowerSeries.C ε + s * t) := by dsimp only [v]; ring
          refine ⟨(2 * PowerSeries.C ε + 2 * s * t + s * (PowerSeries.C ε + s * t) ^ 2) -
            s * v ^ 2 + v ^ 2 * (1 - s ^ 2) * (2 * s * (v - 1) + s ^ 3 * (v - 1) ^ 2) +
            v ^ 2 * (1 - s ^ 2) * (1 - s ^ 2 + s ^ 2 * v) ^ 2 * ((PowerSeries.C ε + s * t) * W), ?_⟩
          linear_combination (1 - s ^ 2) * hv2 +
            v ^ 2 * (1 - s ^ 2) * (1 - s ^ 2 + s ^ 2 * v) ^ 2 * W * hv1
        rcases hrest with ⟨U, hU⟩
        refine ⟨2 * U, ?_⟩
        linear_combination 2 * s ^ 2 * hU
      rcases hN_mod with ⟨Pn, hPn⟩
      rcases hT_mod with ⟨Pt, hPt⟩
      rcases hD_mod with ⟨Q1, hQ1⟩
      refine ⟨Pt - Pn - evenExpand c1t * (PowerSeries.C ε + s * Q1), ?_⟩
      dsimp only [Y_p]
      rw [map_sub, map_sub, hPt, hPn, map_mul, hc1_even, hQ1]
      ring
    have hYv_mod : ∃ Q4 : PowerSeries ℚ,
        evalEvenPS g (derivV Y_p) = -2 * PowerSeries.C ε * s + s ^ 2 * Q4 := by
      have hdvY : derivV Y_p =
          xP * derivV (2 * vP ^ 2 * (1 - xP) * (1 - xP + xP * vP) ^ 2 * (1 + (vP - 1) * W0_ps)) -
          N_dv_poly xP vP - c1_poly * derivV D_p := by
        have hY_rw : Y_p = xP * (2 * vP ^ 2 * (1 - xP) * (1 - xP + xP * vP) ^ 2 *
            (1 + (vP - 1) * W0_ps)) - N_p - c1_poly * D_p := by
          dsimp only [Y_p]; ring
        rw [hY_rw, derivV_sub, derivV_sub, derivV_mul xP, derivV_mul c1_poly,
          show derivV xP = 0 from derivV_X, zero_mul, zero_add,
          show derivV c1_poly = 0 from derivV_map_C _, zero_mul, zero_add, derivV_N_poly]
      have hNdv_mod : ∃ Pdv : PowerSeries ℚ,
          evalEvenPS g (N_dv_poly xP vP) = 2 * PowerSeries.C ε * s + s ^ 2 * Pdv := by
        have hEq : evalEvenPS g (N_dv_poly xP vP) = N_dv_poly (s ^ 2) g := by
          dsimp only [xP]; unfold N_dv_poly
          simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_ofNat,
            evalEvenPS_X, evalEvenPS_vP]; rfl
        rw [hEq, ht]
        set v := 1 + PowerSeries.C ε * s + s ^ 2 * t
        set R2 : PowerSeries ℚ :=
          (12 - 25*s^2 + 23*s^4 - 9*s^6 + s^8) +
          2*(-7 + 16*s^2 - 8*s^4 - 15*s^6 + 19*s^8 - 6*s^10)*v +
          3*(-1 + 7*s^2 - 25*s^4 + 49*s^6 - 47*s^8 + 17*s^10)*v^2 +
          4*(1 - 5*s^2 + 14*s^4 - 27*s^6 + 30*s^8 - 14*s^10)*v^3 +
          6*(s^6 - 3*s^8 + 4*s^10)*v^5 - 7*s^10*v^6
        refine ⟨2 * t + R2, ?_⟩
        have hdecomp : N_dv_poly (s ^ 2) v = 2 * (v - 1) + s ^ 2 * R2 := by
          unfold N_dv_poly; dsimp only [R2]; ring
        rw [hdecomp]; dsimp only [v]; ring
      rcases hNdv_mod with ⟨Pdv, hPdv⟩
      refine ⟨evalEvenPS g (derivV (2 * vP ^ 2 * (1 - xP) * (1 - xP + xP * vP) ^ 2 *
          (1 + (vP - 1) * W0_ps))) - Pdv - evenExpand c1t * evalEvenPS g (derivV D_p), ?_⟩
      rw [hdvY, map_sub, map_sub, map_mul, map_mul,
        show evalEvenPS g xP = s ^ 2 from evalEvenPS_X g, hPdv, hc1_even]
      ring
    have hfac_ne : evalEvenPS g D_p * evalEvenPS g (derivV Y_p) -
        evalEvenPS g Y_p * evalEvenPS g (derivV D_p) ≠ 0 := by
      intro h0
      rcases hD_mod with ⟨Q1, hQ1⟩
      rcases hY_mod with ⟨Q3, hQ3⟩
      rcases hYv_mod with ⟨Q4, hQ4⟩
      rw [hQ1, hQ3, hQ4] at h0
      have hcomb : -2 * s ^ 2 + s ^ 3 *
          (PowerSeries.C ε * Q4 - 2 * PowerSeries.C ε * Q1 + s * Q1 * Q4 -
            Q3 * evalEvenPS g (derivV D_p)) = 0 := by
        linear_combination h0 + 2 * s ^ 2 * hCε2
      have hc2 := congrArg (PowerSeries.coeff 2) hcomb
      rw [map_add, map_zero,
        show -2 * s ^ 2 = PowerSeries.C (-2 : ℚ) * PowerSeries.X ^ 2 by
          dsimp only [s]; simp [map_neg, map_ofNat],
        PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, if_pos rfl,
        show s ^ 3 * (PowerSeries.C ε * Q4 - 2 * PowerSeries.C ε * Q1 + s * Q1 * Q4 -
            Q3 * evalEvenPS g (derivV D_p)) =
          PowerSeries.X ^ 3 * (PowerSeries.C ε * Q4 - 2 * PowerSeries.C ε * Q1 + s * Q1 * Q4 -
            Q3 * evalEvenPS g (derivV D_p)) by rfl,
        coeff_X_pow_mul_Q, if_neg (by omega)] at hc2
      norm_num at hc2
    have h2Y : (2 : PowerSeries ℚ) * evalEvenPS g Y_p = 0 :=
      (mul_eq_zero.mp (by
        have hev' : (2 : PowerSeries ℚ) * evalEvenPS g Y_p *
            (evalEvenPS g D_p * evalEvenPS g (derivV Y_p) -
              evalEvenPS g Y_p * evalEvenPS g (derivV D_p)) = 0 := by
          simpa only [map_ofNat] using hev
        exact hev')).resolve_right hfac_ne
    have h2ne : (2 : PowerSeries ℚ) ≠ 0 := by
      intro h; have hc := congrArg (PowerSeries.coeff 0) h
      rw [PowerSeries.coeff_zero_eq_constantCoeff] at hc
      simp [map_ofNat] at hc
    exact (mul_eq_zero.mp h2Y).resolve_left h2ne
  have hvp0 : PowerSeries.coeff 0 vPlus_ps = 1 := by simp [vPlus_ps]
  have hvp1 : PowerSeries.coeff 1 vPlus_ps = 1 := by
    simp [vPlus_ps, u_ps, uCoeff, PowerSeries.coeff_succ_X_mul]
  have hvm0 : PowerSeries.coeff 0 vMinus_ps = 1 := by simp [vMinus_ps, flipSign, hvp0]
  have hvm1 : PowerSeries.coeff 1 vMinus_ps = -1 := by simp [vMinus_ps, flipSign, hvp1]
  have hY_plus : evalEvenPS vPlus_ps Y_p = 0 := hY_zero_of_M vPlus_ps M_poly_vPlus hvp0 (Or.inl hvp1)
  have hY_minus : evalEvenPS vMinus_ps Y_p = 0 := hY_zero_of_M vMinus_ps M_poly_vMinus hvm0 (Or.inr hvm1)
  -- Plug into hY_sq at vPlus and vMinus!
  have hsq_p := congrArg (evalEvenPS vPlus_ps) hY_sq
  have hsq_m := congrArg (evalEvenPS vMinus_ps) hY_sq
  rw [map_pow, hY_plus, zero_pow (by norm_num)] at hsq_p
  rw [map_pow, hY_minus, zero_pow (by norm_num)] at hsq_m
  -- Subtract D_-^2 * hsq_p - D_+^2 * hsq_m!
  set Np := evalEvenPS vPlus_ps N_p
  set Dp := evalEvenPS vPlus_ps D_p
  set Nm := evalEvenPS vMinus_ps N_p
  set Dm := evalEvenPS vMinus_ps D_p
  set Be := evenExpand (2 * c1_ps + 4 * PowerSeries.X * (1 - PowerSeries.X))
  have hBp_p : evalEvenPS vPlus_ps B_p = Be := evalEvenPS_map_C vPlus_ps _
  have hBp_m : evalEvenPS vMinus_ps B_p = Be := evalEvenPS_map_C vMinus_ps _
  have hCp_p : evalEvenPS vPlus_ps C_p = evenExpand (c1_ps ^ 2 + 4 * PowerSeries.X * c0) :=
    evalEvenPS_map_C vPlus_ps _
  have hCp_m : evalEvenPS vMinus_ps C_p = evenExpand (c1_ps ^ 2 + 4 * PowerSeries.X * c0) :=
    evalEvenPS_map_C vMinus_ps _
  simp only [map_add, map_mul, map_pow, hBp_p, hBp_m, hCp_p, hCp_m] at hsq_p hsq_m
  have hdiff : (Np * Dm - Nm * Dp) * (Np * Dm + Nm * Dp + Be * Dp * Dm) = 0 := by
    linear_combination -Dm ^ 2 * hsq_p + Dp ^ 2 * hsq_m
  have hDp_eq : Dp = (1 - PowerSeries.X ^ 2) * Qv_poly (PowerSeries.X ^ 2) vPlus_ps := by
    dsimp only [Dp, D_p, xP]; unfold Qv_poly
    simp only [map_sub, map_add, map_mul, map_pow, map_one, evalEvenPS_X, evalEvenPS_vP]
  have hDm_eq : Dm = (1 - PowerSeries.X ^ 2) * Qv_poly (PowerSeries.X ^ 2) vMinus_ps := by
    dsimp only [Dm, D_p, xP]; unfold Qv_poly
    simp only [map_sub, map_add, map_mul, map_pow, map_one, evalEvenPS_X, evalEvenPS_vP]
  have hNp_eq : Np = N_poly (PowerSeries.X ^ 2) vPlus_ps := by
    dsimp only [Np, N_p, xP]; unfold N_poly
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_ofNat, evalEvenPS_X, evalEvenPS_vP]
  have hNm_eq : Nm = N_poly (PowerSeries.X ^ 2) vMinus_ps := by
    dsimp only [Nm, N_p, xP]; unfold N_poly
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_ofNat, evalEvenPS_X, evalEvenPS_vP]
  -- Show Np * Dm - Nm * Dp ≠ 0 by expanding vPlus = 1 + s + s^2 * T!
  have hND_ne : Np * Dm - Nm * Dp ≠ 0 := by
    intro h0
    set s := (PowerSeries.X : PowerSeries ℚ)
    have hvPlus_exp : ∃ T : PowerSeries ℚ, vPlus_ps = 1 + s + s ^ 2 * T := by
      refine ⟨PowerSeries.mk fun n => uCoeff (n + 1), ?_⟩
      apply PowerSeries.ext; intro n
      cases n with
      | zero =>
        rw [map_add, map_add, PowerSeries.coeff_one, if_pos rfl,
          show PowerSeries.coeff 0 s = 0 by simp [s], add_zero,
          coeff_X_pow_mul_Q, if_neg (by omega), add_zero]
        simp [vPlus_ps]
      | succ m =>
        cases m with
        | zero =>
          rw [map_add, map_add, PowerSeries.coeff_one, if_neg (by omega), zero_add,
            PowerSeries.coeff_X, if_pos rfl, coeff_X_pow_mul_Q, if_neg (by omega), add_zero]
          simp [vPlus_ps, u_ps, uCoeff, PowerSeries.coeff_succ_X_mul]
        | succ k =>
          rw [show (1 : PowerSeries ℚ) + s + s ^ 2 * PowerSeries.mk (fun n => uCoeff (n + 1)) =
            1 + s + s * (s * PowerSeries.mk (fun n => uCoeff (n + 1))) by ring]
          simp [vPlus_ps, u_ps, s, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_X]
    rcases hvPlus_exp with ⟨T, hT⟩
    have hTm : vMinus_ps = 1 - s + s ^ 2 * flipSign T := by
      have hf := congrArg flipSign hT
      simp only [map_add, map_mul, map_pow, map_one, flipSign_X, s] at hf
      have hsq : (-PowerSeries.X : PowerSeries ℚ) ^ 2 = s ^ 2 := by dsimp only [s]; ring
      rw [hsq] at hf
      change flipSign vPlus_ps = _
      linear_combination hf
    have hN_mod : ∀ (s t : PowerSeries ℚ), ∃ P, N_poly (s ^ 2) (1 + s + s ^ 2 * t) = 2 * s ^ 2 + s ^ 3 * P := by
      intro s t
      set v := 1 + s + s ^ 2 * t
      set R1 : PowerSeries ℚ :=
        (6 - 4*s^2 + s^4) +
        (-25 + 23*s^2 - 9*s^4 + s^6)*v +
        (16 - 8*s^2 - 15*s^4 + 19*s^6 - 6*s^8)*v^2 +
        (7 - 25*s^2 + 49*s^4 - 47*s^6 + 17*s^8)*v^3 +
        (-5 + 14*s^2 - 27*s^4 + 30*s^6 - 14*s^8)*v^4 +
        (s^4 - 3*s^6 + 4*s^8)*v^6 - s^8*v^7
      refine ⟨2 * t + s * t ^ 2 + (1 + s * t) * (v ^ 3 - 7 * v + 5) + s * R1, ?_⟩
      have hdecomp : N_poly (s ^ 2) v =
          (v - 1) ^ 2 + s ^ 2 * (1 + (v - 1) * (v ^ 3 - 7 * v + 5)) + s ^ 4 * R1 := by
        unfold N_poly; dsimp only [R1]; ring
      rw [hdecomp]
      have hv1 : v - 1 = s * (1 + s * t) := by dsimp only [v]; ring
      rw [hv1]; ring
    have hD_mod : ∀ (s t : PowerSeries ℚ), ∃ Q,
        (1 - s ^ 2) * Qv_poly (s ^ 2) (1 + s + s ^ 2 * t) = s + s ^ 2 * Q := by
      intro s t
      set v := 1 + s + s ^ 2 * t
      have hfac : (1 - s ^ 2) * Qv_poly (s ^ 2) v =
          (v - 1) * ((1 - s ^ 2) * v ^ 2 * (1 - s ^ 2 + s ^ 2 * v) ^ 2) := by
        unfold Qv_poly; ring
      have hv1 : v - 1 = s + s ^ 2 * t := by dsimp only [v]; ring
      have hrest : ∃ U, (1 - s ^ 2) * v ^ 2 * (1 - s ^ 2 + s ^ 2 * v) ^ 2 = 1 + s * U := by
        refine ⟨(2 + 2 * s * t + s * (1 + s * t) ^ 2) - s * v ^ 2 +
          (1 - s ^ 2) * v ^ 2 * (2 * s * (v - 1) + s ^ 3 * (v - 1) ^ 2), ?_⟩
        have hv2 : v ^ 2 = 1 + s * (2 + 2 * s * t + s * (1 + s * t) ^ 2) := by
          dsimp only [v]; ring
        linear_combination (1 - s ^ 2) * hv2
      rcases hrest with ⟨U, hU⟩
      refine ⟨t + (1 + s * t) * U, ?_⟩
      rw [hfac, hv1, hU]; ring
    rcases hN_mod s T with ⟨P1, hP1⟩
    rcases hN_mod (-s) (flipSign T) with ⟨P2, hP2⟩
    rcases hD_mod s T with ⟨Q1, hQ1⟩
    rcases hD_mod (-s) (flipSign T) with ⟨Q2, hQ2⟩
    have hms2 : (-s) ^ 2 = s ^ 2 := by ring
    rw [hms2] at hP2 hQ2
    have hNp' : Np = 2 * s ^ 2 + s ^ 3 * P1 := by rw [hNp_eq, hT]; exact hP1
    have hNm' : Nm = 2 * s ^ 2 + (-s) ^ 3 * P2 := by
      rw [hNm_eq, hTm]; simpa only [sub_eq_add_neg] using hP2
    have hDp' : Dp = s + s ^ 2 * Q1 := by rw [hDp_eq, hT]; exact hQ1
    have hDm' : Dm = -s + s ^ 2 * Q2 := by
      rw [hDm_eq, hTm]; simpa only [sub_eq_add_neg, neg_sq] using hQ2
    rw [hNp', hNm', hDp', hDm'] at h0
    have hcomb : -4 * s ^ 3 + s ^ 4 *
        (2 * Q2 - 2 * Q1 - P1 + P2 + s * (P1 * Q2 + P2 * Q1)) = 0 := by
      linear_combination h0
    have hc3 := congrArg (PowerSeries.coeff 3) hcomb
    rw [map_add, map_zero,
      show -4 * s ^ 3 = PowerSeries.C (-4 : ℚ) * PowerSeries.X ^ 3 by
        dsimp only [s]; simp [map_neg, map_ofNat],
      PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, if_pos rfl,
      show s ^ 4 * (2 * Q2 - 2 * Q1 - P1 + P2 + s * (P1 * Q2 + P2 * Q1)) =
        PowerSeries.X ^ 4 * (2 * Q2 - 2 * Q1 - P1 + P2 + s * (P1 * Q2 + P2 * Q1)) by rfl,
      coeff_X_pow_mul_Q, if_neg (by omega)] at hc3
    norm_num at hc3
  have hsum_zero : Np * Dm + Nm * Dp + Be * Dp * Dm = 0 :=
    (mul_eq_zero.mp hdiff).resolve_left hND_ne
  -- Cancel (1 - X^2) from hsum_zero!
  rw [hDp_eq, hDm_eq, hNp_eq, hNm_eq] at hsum_zero
  have h1mx_ne : (1 : PowerSeries ℚ) - PowerSeries.X ^ 2 ≠ 0 := by
    intro h; have := congrArg (PowerSeries.coeff 0) h; simp at this
  have hfac : (1 - PowerSeries.X ^ 2) *
      (N_poly (PowerSeries.X ^ 2) vPlus_ps * Qv_poly (PowerSeries.X ^ 2) vMinus_ps +
        N_poly (PowerSeries.X ^ 2) vMinus_ps * Qv_poly (PowerSeries.X ^ 2) vPlus_ps +
        (1 - PowerSeries.X ^ 2) * Be * Qv_poly (PowerSeries.X ^ 2) vPlus_ps *
          Qv_poly (PowerSeries.X ^ 2) vMinus_ps) = 0 := by
    linear_combination hsum_zero
  exact (mul_eq_zero.mp hfac).resolve_left h1mx_ne

/-! ### Step 3c: Rational expression for `A_ps` in terms of `r_ps` -/

def aN_poly {R : Type*} [CommRing R] (x r : R) : R :=
  x^6*r - x^6*r^2 - 18*x^7*r + 13*x^7*r^2 - 4*x^8 + 135*x^8*r - 65*x^8*r^2 + 64*x^9 - 580*x^9*r +
  190*x^9*r^2 - 420*x^10 + 1744*x^10*r - 469*x^10*r^2 + 1604*x^11 - 4410*x^11*r + 1115*x^11*r^2 -
  4512*x^12 + 9907*x^12*r - 1987*x^12*r^2 + 11168*x^13 - 17596*x^13*r + 2086*x^13*r^2 -
  23948*x^14 + 21472*x^14*r - 1107*x^14*r^2 + 38668*x^15 - 16170*x^15*r + 205*x^15*r^2 -
  41928*x^16 + 6535*x^16*r + 25*x^16*r^2 + 28040*x^17 - 900*x^17*r - 10220*x^18 - 125*x^18*r +
  1388*x^19 + 100*x^20

def bN_poly {R : Type*} [CommRing R] (x r : R) : R :=
  x^6 - x^6*r - 18*x^7 + 13*x^7*r + 131*x^8 - 65*x^8*r - 536*x^9 + 190*x^9*r + 1548*x^10 -
  469*x^10*r - 3862*x^11 + 1115*x^11*r + 8523*x^12 - 1987*x^12*r - 14360*x^13 + 2086*x^13*r +
  16224*x^14 - 1107*x^14*r - 11170*x^15 + 205*x^15*r + 4103*x^16 + 25*x^16*r - 564*x^17 - 25*x^18

def aQ_poly {R : Type*} [CommRing R] (x r : R) : R :=
  x^2*r - x^2*r^2 - 16*x^3*r + 11*x^3*r^2 - 4*x^4 + 100*x^4*r - 40*x^4*r^2 + 56*x^5 - 318*x^5*r +
  63*x^5*r^2 - 296*x^6 + 559*x^6*r - 44*x^6*r^2 + 788*x^7 - 546*x^7*r + 11*x^7*r^2 - 1164*x^8 +
  274*x^8*r + x^8*r^2 + 964*x^9 - 50*x^9*r - 416*x^10 - 5*x^10*r + 68*x^11 + 4*x^12

def bQ_poly {R : Type*} [CommRing R] (x r : R) : R :=
  x^2 - x^2*r - 16*x^3 + 11*x^3*r + 96*x^4 - 40*x^4*r - 282*x^5 + 63*x^5*r + 447*x^6 - 44*x^6*r -
  386*x^7 + 11*x^7*r + 166*x^8 + x^8*r - 26*x^9 - x^10

def G_rhs {R : Type*} [CommRing R] (x r : R) : R :=
  (-9*x^2 + 15*x^3 + 31*x^4 - 75*x^5 + 33*x^6 + 5*x^7) +
  (4 - 24*x + 32*x^2 - 4*x^3 - 4*x^4 - 8*x^5) * r +
  (-4 + 4*x + x^2 + 3*x^3) * r^2

set_option maxHeartbeats 800000 in
/-- Linear reduction of `(2*x^2)^7 * N_poly x v` and `(2*x^2)^5 * Qv_poly x v` modulo
`w^2 = Y*w - Z` and `F_cubic x r = 0` where `w = 2*x^2*v`. -/
lemma reduce_N_Qv_linear {R : Type*} [CommRing R] (x r v : R)
    (hF : F_cubic x r = 0)
    (hw2 : (2 * x ^ 2 * v) ^ 2 = (1 - 5 * x + 5 * x ^ 2 - r) * (2 * x ^ 2 * v) -
      (r ^ 2 - (1 - 5 * x + 5 * x ^ 2) * r + 4 * x ^ 2 * (1 - 3 * x + 2 * x ^ 2))) :
    (2 * x ^ 2) ^ 7 * N_poly x v = aN_poly x r + bN_poly x r * (2 * x ^ 2 * v) ∧
    (2 * x ^ 2) ^ 5 * Qv_poly x v = aQ_poly x r + bQ_poly x r * (2 * x ^ 2 * v) := by
  set w := 2 * x ^ 2 * v
  set Y := 1 - 5 * x + 5 * x ^ 2 - r
  set Z := r ^ 2 - (1 - 5 * x + 5 * x ^ 2) * r + 4 * x ^ 2 * (1 - 3 * x + 2 * x ^ 2)
  have hw3 : w ^ 3 = -Y * Z + (Y ^ 2 - Z) * w := by linear_combination (w + Y) * hw2
  have hw4 : w ^ 4 = -(Y ^ 2 - Z) * Z + (Y ^ 3 - 2 * Y * Z) * w := by
    linear_combination w * hw3 + (Y ^ 2 - Z) * hw2
  have hw5 : w ^ 5 = -(Y ^ 3 - 2 * Y * Z) * Z + (Y ^ 4 - 3 * Y ^ 2 * Z + Z ^ 2) * w := by
    linear_combination w * hw4 + (Y ^ 3 - 2 * Y * Z) * hw2
  have hw6 : w ^ 6 = -(Y ^ 4 - 3 * Y ^ 2 * Z + Z ^ 2) * Z +
      (Y ^ 5 - 4 * Y ^ 3 * Z + 3 * Y * Z ^ 2) * w := by
    linear_combination w * hw5 + (Y ^ 4 - 3 * Y ^ 2 * Z + Z ^ 2) * hw2
  have hw7 : w ^ 7 = -(Y ^ 5 - 4 * Y ^ 3 * Z + 3 * Y * Z ^ 2) * Z +
      (Y ^ 6 - 5 * Y ^ 4 * Z + 6 * Y ^ 2 * Z ^ 2 - Z ^ 3) * w := by
    linear_combination w * hw6 + (Y ^ 5 - 4 * Y ^ 3 * Z + 3 * Y * Z ^ 2) * hw2
  have hQ_part : (2 * x ^ 2) ^ 5 * Qv_poly x v = aQ_poly x r + bQ_poly x r * w := by
    have hexp : (2 * x ^ 2) ^ 5 * Qv_poly x v =
        -(1 - x) ^ 2 * (2 * x ^ 2) ^ 3 * w ^ 2 +
        (1 - 4 * x + 3 * x ^ 2) * (2 * x ^ 2) ^ 2 * w ^ 3 +
        (2 * x - 3 * x ^ 2) * (2 * x ^ 2) * w ^ 4 +
        x ^ 2 * w ^ 5 := by
      unfold Qv_poly; dsimp only [w]; ring
    rw [hexp, hw2, hw3, hw4, hw5]
    have ha : -(1 - x) ^ 2 * (2 * x ^ 2) ^ 3 * (-Z) +
        (1 - 4 * x + 3 * x ^ 2) * (2 * x ^ 2) ^ 2 * (-Y * Z) +
        (2 * x - 3 * x ^ 2) * (2 * x ^ 2) * (-(Y ^ 2 - Z) * Z) +
        x ^ 2 * (-(Y ^ 3 - 2 * Y * Z) * Z) = aQ_poly x r := by
      unfold aQ_poly; unfold F_cubic at hF; dsimp only [Y, Z]
      linear_combination (x^2 - 6*x^3 + 5*x^4 + 8*x^5 - 9*x^6 + x^2*r - 5*x^3*r + 5*x^4*r - x^2*r^2) * hF
    have hb : -(1 - x) ^ 2 * (2 * x ^ 2) ^ 3 * Y +
        (1 - 4 * x + 3 * x ^ 2) * (2 * x ^ 2) ^ 2 * (Y ^ 2 - Z) +
        (2 * x - 3 * x ^ 2) * (2 * x ^ 2) * (Y ^ 3 - 2 * Y * Z) +
        x ^ 2 * (Y ^ 4 - 3 * Y ^ 2 * Z + Z ^ 2) = bQ_poly x r := by
      unfold bQ_poly; unfold F_cubic at hF; dsimp only [Y, Z]
      linear_combination (2*x^2 - 6*x^3 + 4*x^4 - x^2*r) * hF
    linear_combination ha + w * hb
  have hN_part : (2 * x ^ 2) ^ 7 * N_poly x v = aN_poly x r + bN_poly x r * w := by
    have hexp : (2 * x ^ 2) ^ 7 * N_poly x v =
        (1 - x) ^ 4 * (2 * x ^ 2) ^ 7 +
        (-2 + 12*x - 25*x^2 + 23*x^3 - 9*x^4 + x^5) * (2 * x ^ 2) ^ 6 * w +
        (1 - 7*x + 16*x^2 - 8*x^3 - 15*x^4 + 19*x^5 - 6*x^6) * (2 * x ^ 2) ^ 5 * w ^ 2 +
        (-x + 7*x^2 - 25*x^3 + 49*x^4 - 47*x^5 + 17*x^6) * (2 * x ^ 2) ^ 4 * w ^ 3 +
        (x - 5*x^2 + 14*x^3 - 27*x^4 + 30*x^5 - 14*x^6) * (2 * x ^ 2) ^ 3 * w ^ 4 +
        (x^4 - 3*x^5 + 4*x^6) * (2 * x ^ 2) ^ 1 * w ^ 6 +
        (-x^6) * w ^ 7 := by
      unfold N_poly; dsimp only [w]; ring
    rw [hexp, hw2, hw3, hw4, hw6, hw7]
    have ha : (1 - x) ^ 4 * (2 * x ^ 2) ^ 7 +
        (1 - 7*x + 16*x^2 - 8*x^3 - 15*x^4 + 19*x^5 - 6*x^6) * (2 * x ^ 2) ^ 5 * (-Z) +
        (-x + 7*x^2 - 25*x^3 + 49*x^4 - 47*x^5 + 17*x^6) * (2 * x ^ 2) ^ 4 * (-Y * Z) +
        (x - 5*x^2 + 14*x^3 - 27*x^4 + 30*x^5 - 14*x^6) * (2 * x ^ 2) ^ 3 * (-(Y ^ 2 - Z) * Z) +
        (x^4 - 3*x^5 + 4*x^6) * (2 * x ^ 2) ^ 1 * (-(Y ^ 4 - 3 * Y ^ 2 * Z + Z ^ 2) * Z) +
        (-x^6) * (-(Y ^ 5 - 4 * Y ^ 3 * Z + 3 * Y * Z ^ 2) * Z) = aN_poly x r := by
      unfold aN_poly; unfold F_cubic at hF; dsimp only [Y, Z]
      linear_combination (x^6 - 8*x^7 + 20*x^8 - 34*x^9 + 91*x^10 - 130*x^11 - 78*x^12 + 326*x^13 - 193*x^14 + x^6*r - 7*x^7*r + 14*x^8*r - 3*x^9*r + 30*x^10*r - 119*x^11*r + 89*x^12*r - x^6*r^2 - 2*x^7*r^2 + 23*x^8*r^2 - 16*x^9*r^2 - 11*x^10*r^2 + 4*x^7*r^3 - 2*x^8*r^3) * hF
    have hb : (-2 + 12*x - 25*x^2 + 23*x^3 - 9*x^4 + x^5) * (2 * x ^ 2) ^ 6 +
        (1 - 7*x + 16*x^2 - 8*x^3 - 15*x^4 + 19*x^5 - 6*x^6) * (2 * x ^ 2) ^ 5 * Y +
        (-x + 7*x^2 - 25*x^3 + 49*x^4 - 47*x^5 + 17*x^6) * (2 * x ^ 2) ^ 4 * (Y ^ 2 - Z) +
        (x - 5*x^2 + 14*x^3 - 27*x^4 + 30*x^5 - 14*x^6) * (2 * x ^ 2) ^ 3 * (Y ^ 3 - 2 * Y * Z) +
        (x^4 - 3*x^5 + 4*x^6) * (2 * x ^ 2) ^ 1 * (Y ^ 5 - 4 * Y ^ 3 * Z + 3 * Y * Z ^ 2) +
        (-x^6) * (Y ^ 6 - 5 * Y ^ 4 * Z + 6 * Y ^ 2 * Z ^ 2 - Z ^ 3) = bN_poly x r := by
      unfold bN_poly; unfold F_cubic at hF; dsimp only [Y, Z]
      linear_combination (2*x^6 - 10*x^7 + 22*x^8 - 54*x^9 + 158*x^10 - 214*x^11 + 96*x^12 - x^6*r + 2*x^7*r - 3*x^8*r + 26*x^9*r - 29*x^10*r + x^6*r^2 - 5*x^7*r^2 + 5*x^8*r^2 - x^6*r^3) * hF
    linear_combination ha + w * hb
  exact ⟨hN_part, hQ_part⟩

set_option maxHeartbeats 1200000 in
lemma id4_poly {R : Type*} [CommRing R] (x r : R) (hF : F_cubic x r = 0) :
    let Y := 1 - 5 * x + 5 * x ^ 2 - r
    let Z := r ^ 2 - (1 - 5 * x + 5 * x ^ 2) * r + 4 * x ^ 2 * (1 - 3 * x + 2 * x ^ 2)
    let NUM := 2 * aN_poly x r * aQ_poly x r +
      (aN_poly x r * bQ_poly x r + bN_poly x r * aQ_poly x r) * Y +
      2 * bN_poly x r * bQ_poly x r * Z
    let DEN := aQ_poly x r ^ 2 + aQ_poly x r * bQ_poly x r * Y + bQ_poly x r ^ 2 * Z
    let B_cleared := x ^ 2 * G_rhs x r +
      4 * x ^ 4 * (1 - x) * (2 * (3 * x - 8 * x ^ 2 + 10 * x ^ 3 - 6 * x ^ 4) + 4 * x * (1 - x) ^ 2)
    (1 - x) * NUM + B_cleared * DEN = 0 := by
  dsimp only
  unfold aN_poly bN_poly aQ_poly bQ_poly G_rhs
  unfold F_cubic at hF
  linear_combination (7*x^8 - 238*x^9 + 3602*x^10 - 32223*x^11 + 191074*x^12 - 798564*x^13 + 2441756*x^14 - 5596150*x^15 + 9767041*x^16 - 13107294*x^17 + 13579966*x^18 - 10840545*x^19 + 6604578*x^20 - 3011824*x^21 + 994436*x^22 - 224986*x^23 + 31159*x^24 - 1618*x^25 - 174*x^26 - 3*x^27 - 4*x^6*r + 132*x^7*r - 1935*x^8*r + 16723*x^9*r - 95416*x^10*r + 381492*x^11*r - 1107206*x^12*r + 2384086*x^13*r - 3861856*x^14*r + 4755732*x^15*r - 4511457*x^16*r + 3379353*x^17*r - 2085308*x^18*r + 1104384*x^19*r - 493706*x^20*r + 166590*x^21*r - 33952*x^22*r + 1944*x^23*r + 397*x^24*r + 11*x^25*r + 8*x^6*r^2 - 224*x^7*r^2 + 2719*x^8*r^2 - 18944*x^9*r^2 + 84653*x^10*r^2 - 256855*x^11*r^2 + 546294*x^12*r^2 - 829353*x^13*r^2 + 910669*x^14*r^2 - 739990*x^15*r^2 + 473030*x^16*r^2 - 266373*x^17*r^2 + 139153*x^18*r^2 - 57758*x^19*r^2 + 13891*x^20*r^2 - 625*x^21*r^2 - 292*x^22*r^2 - 11*x^23*r^2 - 4*x^6*r^3 + 92*x^7*r^3 - 891*x^8*r^3 + 4809*x^9*r^3 - 16185*x^10*r^3 + 36013*x^11*r^3 - 54980*x^12*r^3 + 59716*x^13*r^3 - 48937*x^14*r^3 + 33121*x^15*r^3 - 19464*x^16*r^3 + 8928*x^17*r^3 - 2409*x^18*r^3 + 125*x^19*r^3 + 67*x^20*r^3 + 3*x^21*r^3) * hF

/-- Purely algebraic core of `A_ps_eq_G_rhs` over any commutative ring. -/
lemma A_ps_eq_G_rhs_alg {R : Type*} [CommRing R] (x r vp vm A_e B_e : R)
    (hF : F_cubic x r = 0)
    (hsum : 2 * x ^ 2 * vp + 2 * x ^ 2 * vm = 1 - 5 * x + 5 * x ^ 2 - r)
    (hprod : (2 * x ^ 2 * vp) * (2 * x ^ 2 * vm) =
      r ^ 2 - (1 - 5 * x + 5 * x ^ 2) * r + 4 * x ^ 2 * (1 - 3 * x + 2 * x ^ 2))
    (hcrit : N_poly x vp * Qv_poly x vm + N_poly x vm * Qv_poly x vp +
      (1 - x) * B_e * Qv_poly x vp * Qv_poly x vm = 0)
    (hB_clear : 4 * x ^ 4 * (1 - x) ^ 2 * B_e =
      x ^ 2 * (8 * x ^ 5 * (1 - x) ^ 2 * A_e) +
      4 * x ^ 4 * (1 - x) * (2 * (3 * x - 8 * x ^ 2 + 10 * x ^ 3 - 6 * x ^ 4) + 4 * x * (1 - x) ^ 2)) :
    x ^ 2 * (8 * x ^ 5 * (1 - x) ^ 2 * A_e - G_rhs x r) *
      (((2 * x ^ 2) ^ 5 * Qv_poly x vp) * ((2 * x ^ 2) ^ 5 * Qv_poly x vm)) = 0 := by
  have hw1_sq : (2 * x ^ 2 * vp) ^ 2 = (1 - 5 * x + 5 * x ^ 2 - r) * (2 * x ^ 2 * vp) -
      (r ^ 2 - (1 - 5 * x + 5 * x ^ 2) * r + 4 * x ^ 2 * (1 - 3 * x + 2 * x ^ 2)) := by
    linear_combination (2 * x ^ 2 * vp) * hsum - hprod
  have hw2_sq : (2 * x ^ 2 * vm) ^ 2 = (1 - 5 * x + 5 * x ^ 2 - r) * (2 * x ^ 2 * vm) -
      (r ^ 2 - (1 - 5 * x + 5 * x ^ 2) * r + 4 * x ^ 2 * (1 - 3 * x + 2 * x ^ 2)) := by
    linear_combination (2 * x ^ 2 * vm) * hsum - hprod
  have ⟨hNp, hQp⟩ := reduce_N_Qv_linear x r vp hF hw1_sq
  have ⟨hNm, hQm⟩ := reduce_N_Qv_linear x r vm hF hw2_sq
  have hcrit_mul : (1 - x) *
      ((2 * x ^ 2) ^ 7 * N_poly x vp * ((2 * x ^ 2) ^ 5 * Qv_poly x vm) +
       (2 * x ^ 2) ^ 7 * N_poly x vm * ((2 * x ^ 2) ^ 5 * Qv_poly x vp)) +
      (4 * x ^ 4 * (1 - x) ^ 2 * B_e) *
        (((2 * x ^ 2) ^ 5 * Qv_poly x vp) * ((2 * x ^ 2) ^ 5 * Qv_poly x vm)) = 0 := by
    linear_combination (2 * x ^ 2) ^ 12 * (1 - x) * hcrit
  have hNUM_eq : (2 * x ^ 2) ^ 7 * N_poly x vp * ((2 * x ^ 2) ^ 5 * Qv_poly x vm) +
      (2 * x ^ 2) ^ 7 * N_poly x vm * ((2 * x ^ 2) ^ 5 * Qv_poly x vp) =
      2 * aN_poly x r * aQ_poly x r +
        (aN_poly x r * bQ_poly x r + bN_poly x r * aQ_poly x r) * (1 - 5 * x + 5 * x ^ 2 - r) +
        2 * bN_poly x r * bQ_poly x r *
          (r ^ 2 - (1 - 5 * x + 5 * x ^ 2) * r + 4 * x ^ 2 * (1 - 3 * x + 2 * x ^ 2)) := by
    rw [hNp, hNm, hQp, hQm]
    linear_combination (aN_poly x r * bQ_poly x r + bN_poly x r * aQ_poly x r) * hsum +
      2 * bN_poly x r * bQ_poly x r * hprod
  have hDEN_eq : ((2 * x ^ 2) ^ 5 * Qv_poly x vp) * ((2 * x ^ 2) ^ 5 * Qv_poly x vm) =
      aQ_poly x r ^ 2 + aQ_poly x r * bQ_poly x r * (1 - 5 * x + 5 * x ^ 2 - r) +
        bQ_poly x r ^ 2 *
          (r ^ 2 - (1 - 5 * x + 5 * x ^ 2) * r + 4 * x ^ 2 * (1 - 3 * x + 2 * x ^ 2)) := by
    rw [hQp, hQm]
    linear_combination aQ_poly x r * bQ_poly x r * hsum + bQ_poly x r ^ 2 * hprod
  have hid4 := id4_poly x r hF
  dsimp only at hid4
  rw [hNUM_eq, hDEN_eq, hB_clear] at hcrit_mul
  rw [hDEN_eq]
  have hsub_id : ∀ (a b c d e f : R),
      a + (b * c + d) * e = 0 → a + (b * f + d) * e = 0 → b * (c - f) * e = 0 :=
    fun a b c d e f h1 h2 => by linear_combination h1 - h2
  exact hsub_id _ _ _ _ _ _ hcrit_mul hid4

lemma Qv_vPlus_mul_vMinus_ne_zero :
    let x := (PowerSeries.X : PowerSeries ℚ) ^ 2
    ((2 * x ^ 2) ^ 5 * Qv_poly x vPlus_ps) * ((2 * x ^ 2) ^ 5 * Qv_poly x vMinus_ps) ≠ 0 := by
  set s := (PowerSeries.X : PowerSeries ℚ)
  set x := s ^ 2
  have h2x2_ne : (2 * x ^ 2) ^ 5 ≠ 0 := by
    intro h
    have hc := congrArg (PowerSeries.coeff 20) h
    have heq : (2 * x ^ 2) ^ 5 = PowerSeries.C 32 * PowerSeries.X ^ 20 := by
      dsimp only [x, s]; rw [map_ofNat]; ring
    rw [heq, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow] at hc
    norm_num at hc
  have hQp_ne : Qv_poly x vPlus_ps ≠ 0 := by
    intro h
    have hc := congrArg (PowerSeries.coeff 1) h
    have hvp0 : PowerSeries.coeff 0 vPlus_ps = 1 := by simp [vPlus_ps]
    have hvp1 : PowerSeries.coeff 1 vPlus_ps = 1 := by
      simp [vPlus_ps, u_ps, uCoeff, PowerSeries.coeff_succ_X_mul]
    have hfac : Qv_poly x vPlus_ps =
        (vPlus_ps - 1) * (vPlus_ps ^ 2 * (1 - x + x * vPlus_ps) ^ 2) := by
      unfold Qv_poly; ring
    rw [hfac, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => PowerSeries.coeff i (vPlus_ps - 1) *
          PowerSeries.coeff j (vPlus_ps ^ 2 * (1 - x + x * vPlus_ps) ^ 2)) 1,
      Finset.sum_range_succ, Finset.sum_range_succ'] at hc
    simp only [add_zero, Nat.sub_zero, Nat.sub_self, map_sub, PowerSeries.coeff_one,
      ↓reduceIte, hvp0, hvp1, sub_self, zero_mul, map_zero] at hc
    have hc0 : PowerSeries.constantCoeff (vPlus_ps ^ 2 * (1 - x + x * vPlus_ps) ^ 2) = 1 := by
      have hvp0' : PowerSeries.constantCoeff vPlus_ps = 1 := by simp [vPlus_ps]
      dsimp only [x, s]
      simp [hvp0']
    rw [PowerSeries.coeff_zero_eq_constantCoeff, hc0] at hc
    norm_num at hc
  have hQm_ne : Qv_poly x vMinus_ps ≠ 0 := by
    intro h
    have hflip := congrArg flipSign h
    unfold Qv_poly at hflip
    simp only [map_zero, map_sub, map_add, map_mul, map_pow, map_one, x, s, flipSign_X,
      vMinus_ps] at hflip
    have hff : flipSign (flipSign vPlus_ps) = vPlus_ps := by
      apply PowerSeries.ext; intro n
      simp only [flipSign, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, PowerSeries.coeff_mk]
      rw [← mul_assoc, ← pow_two, ← pow_mul, mul_comm n 2, pow_mul]; norm_num
    rw [hff] at hflip
    have heq : vPlus_ps ^ 2 * (vPlus_ps - 1) *
        (1 - (-PowerSeries.X) ^ 2 + (-PowerSeries.X) ^ 2 * vPlus_ps) ^ 2 =
        Qv_poly x vPlus_ps := by
      unfold Qv_poly; dsimp only [x, s]; ring
    rw [heq] at hflip
    exact hQp_ne hflip
  exact mul_ne_zero (mul_ne_zero h2x2_ne hQp_ne) (mul_ne_zero h2x2_ne hQm_ne)

set_option maxHeartbeats 800000 in
/-- Exact rational expression for `A_ps` in terms of the cubic root `r_ps`. -/
lemma A_ps_eq_G_rhs :
    8 * PowerSeries.X ^ 5 * (1 - PowerSeries.X) ^ 2 * A_ps = G_rhs PowerSeries.X r_ps := by
  apply evenExpand_injective
  set s := (PowerSeries.X : PowerSeries ℚ)
  set x := s ^ 2
  set r := evenExpand r_ps
  have ⟨hFr, hprod⟩ := r_ps_cubic_and_vieta
  have hF_even : F_cubic x r = 0 := by
    have h := congrArg evenExpand hFr
    unfold F_cubic at h ⊢
    simpa only [map_zero, map_sub, map_add, map_mul, map_pow, map_one, map_ofNat, evenExpand_X] using h
  have hsum : 2 * x ^ 2 * vPlus_ps + 2 * x ^ 2 * vMinus_ps = 1 - 5 * x + 5 * x ^ 2 - r := by
    dsimp only [r, x, s]
    rw [evenExpand_r_ps]; ring
  have hprod' : (2 * x ^ 2 * vPlus_ps) * (2 * x ^ 2 * vMinus_ps) =
      r ^ 2 - (1 - 5 * x + 5 * x ^ 2) * r + 4 * x ^ 2 * (1 - 3 * x + 2 * x ^ 2) := by
    have hx2 : x ^ 2 = s ^ 4 := by dsimp only [x]; ring
    rw [hx2]; exact hprod
  have hc1_clear : (1 - PowerSeries.X) * c1_ps =
      PowerSeries.X ^ 3 * (1 - PowerSeries.X) * A_ps +
      (3 * PowerSeries.X - 8 * PowerSeries.X ^ 2 + 10 * PowerSeries.X ^ 3 - 6 * PowerSeries.X ^ 4) := by
    have hpoly : ∀ (x A inv : PowerSeries ℚ), (1 - x) * inv = 1 →
        (1 - x) * (x ^ 3 * A + (3 * x - 8 * x ^ 2 + 10 * x ^ 3 - 6 * x ^ 4) * inv) =
        x ^ 3 * (1 - x) * A + (3 * x - 8 * x ^ 2 + 10 * x ^ 3 - 6 * x ^ 4) := by
      intro x A inv h; linear_combination (3 * x - 8 * x ^ 2 + 10 * x ^ 3 - 6 * x ^ 4) * h
    exact hpoly PowerSeries.X A_ps invOneSubX (one_sub_X_mul_invOneSubX (R := ℚ))
  have hB_clear : 4 * x ^ 4 * (1 - x) ^ 2 * evenExpand (2 * c1_ps + 4 * PowerSeries.X * (1 - PowerSeries.X)) =
      x ^ 2 * (8 * x ^ 5 * (1 - x) ^ 2 * evenExpand A_ps) +
      4 * x ^ 4 * (1 - x) * (2 * (3 * x - 8 * x ^ 2 + 10 * x ^ 3 - 6 * x ^ 4) + 4 * x * (1 - x) ^ 2) := by
    have hc1_e := congrArg evenExpand hc1_clear
    simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, evenExpand_X] at hc1_e ⊢
    have hpoly : ∀ (x c1 A : PowerSeries ℚ),
        (1 - x) * c1 = x ^ 3 * (1 - x) * A + (3 * x - 8 * x ^ 2 + 10 * x ^ 3 - 6 * x ^ 4) →
        4 * x ^ 4 * (1 - x) ^ 2 * (2 * c1 + 4 * x * (1 - x)) =
        x ^ 2 * (8 * x ^ 5 * (1 - x) ^ 2 * A) +
        4 * x ^ 4 * (1 - x) * (2 * (3 * x - 8 * x ^ 2 + 10 * x ^ 3 - 6 * x ^ 4) + 4 * x * (1 - x) ^ 2) := by
      intro x c1 A h; linear_combination 8 * x ^ 4 * (1 - x) * h
    exact hpoly x (evenExpand c1_ps) (evenExpand A_ps) hc1_e
  have hdiff := A_ps_eq_G_rhs_alg x r vPlus_ps vMinus_ps (evenExpand A_ps)
    (evenExpand (2 * c1_ps + 4 * PowerSeries.X * (1 - PowerSeries.X)))
    hF_even hsum hprod' critical_value_sum_eq hB_clear
  have hx2_ne : x ^ 2 ≠ 0 := by
    intro h
    have hc := congrArg (PowerSeries.coeff 4) h
    have heq : x ^ 2 = PowerSeries.X ^ 4 := by dsimp only [x, s]; ring
    rw [heq, PowerSeries.coeff_X_pow] at hc
    norm_num at hc
  have hmain : 8 * x ^ 5 * (1 - x) ^ 2 * evenExpand A_ps - G_rhs x r = 0 :=
    (mul_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right Qv_vPlus_mul_vMinus_ne_zero)).resolve_left hx2_ne
  have hmain' : 8 * x ^ 5 * (1 - x) ^ 2 * evenExpand A_ps = G_rhs x r := sub_eq_zero.mp hmain
  have hev_L : evenExpand (8 * PowerSeries.X ^ 5 * (1 - PowerSeries.X) ^ 2 * A_ps) =
      8 * x ^ 5 * (1 - x) ^ 2 * evenExpand A_ps := by
    simp only [map_mul, map_pow, map_sub, map_one, map_ofNat, evenExpand_X]; rfl
  have hev_R : evenExpand (G_rhs PowerSeries.X r_ps) = G_rhs x r := by
    unfold G_rhs
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_ofNat, evenExpand_X]; rfl
  rw [hev_L, hev_R]
  exact hmain'

/-! ### Step 3d: 2nd-order ODE, 5th-order recurrence, initial values, and main theorem -/

/-- Formal derivative `d/dx` on `PowerSeries ℚ`. -/
noncomputable def derivX (f : PowerSeries ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => (n + 1 : ℚ) * PowerSeries.coeff (n + 1) f

lemma derivX_coeff (f : PowerSeries ℚ) (n : ℕ) :
    PowerSeries.coeff n (derivX f) = (n + 1 : ℚ) * PowerSeries.coeff (n + 1) f := by
  simp [derivX]

lemma derivX_add (f g : PowerSeries ℚ) : derivX (f + g) = derivX f + derivX g := by
  apply PowerSeries.ext; intro n; simp [derivX, mul_add]

lemma derivX_sub (f g : PowerSeries ℚ) : derivX (f - g) = derivX f - derivX g := by
  apply PowerSeries.ext; intro n; simp [derivX, mul_sub]

lemma derivX_neg (f : PowerSeries ℚ) : derivX (-f) = -derivX f := by
  apply PowerSeries.ext; intro n; simp [derivX]

lemma derivX_C (c : ℚ) : derivX (PowerSeries.C c) = 0 := by
  apply PowerSeries.ext; intro n; simp [derivX, PowerSeries.coeff_C]

lemma derivX_one : derivX (1 : PowerSeries ℚ) = 0 := by
  simpa using derivX_C 1

lemma derivX_ofNat (k : ℕ) [k.AtLeastTwo] :
    derivX (no_index (OfNat.ofNat k) : PowerSeries ℚ) = 0 := by
  have h : (OfNat.ofNat k : PowerSeries ℚ) = PowerSeries.C (OfNat.ofNat k : ℚ) :=
    (map_ofNat PowerSeries.C k).symm
  rw [h, derivX_C]

lemma derivX_X : derivX (PowerSeries.X : PowerSeries ℚ) = 1 := by
  apply PowerSeries.ext; intro n
  simp only [derivX, PowerSeries.coeff_mk, PowerSeries.coeff_X, PowerSeries.coeff_one]
  cases n with
  | zero => simp
  | succ m => simp

lemma derivX_mul (f g : PowerSeries ℚ) : derivX (f * g) = derivX f * g + f * derivX g := by
  apply PowerSeries.ext; intro n
  rw [derivX_coeff, map_add, PowerSeries.coeff_mul, PowerSeries.coeff_mul, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => PowerSeries.coeff i f * PowerSeries.coeff j g) (n + 1),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => PowerSeries.coeff i (derivX f) * PowerSeries.coeff j g) n,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => PowerSeries.coeff i f * PowerSeries.coeff j (derivX g)) n]
  simp_rw [derivX_coeff]
  rw [Finset.mul_sum]
  have h1 : ∑ i ∈ Finset.range (n + 1),
      ((i + 1 : ℚ) * PowerSeries.coeff (i + 1) f) * PowerSeries.coeff (n - i) g =
      ∑ i ∈ Finset.range (n + 2),
        (i : ℚ) * PowerSeries.coeff i f * PowerSeries.coeff (n + 1 - i) g := by
    symm
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hsub : n + 1 - (i + 1) = n - i := by omega
    rw [hsub]; push_cast; ring
  have h2 : ∑ i ∈ Finset.range (n + 1),
      PowerSeries.coeff i f * ((((n - i : ℕ) : ℚ) + 1) * PowerSeries.coeff (n - i + 1) g) =
      ∑ i ∈ Finset.range (n + 2),
        ((n + 1 - i : ℕ) : ℚ) * PowerSeries.coeff i f * PowerSeries.coeff (n + 1 - i) g := by
    symm
    rw [Finset.sum_range_succ]
    simp only [Nat.sub_self, Nat.cast_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    have hsub : n + 1 - i = n - i + 1 := by omega
    rw [hsub]; push_cast; ring
  rw [h1, h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  have hadd : (i : ℚ) + ((n + 1 - i : ℕ) : ℚ) = (n + 1 : ℚ) := by
    exact_mod_cast Nat.add_sub_of_le (by omega : i ≤ n + 1)
  calc (n + 1 : ℚ) * (PowerSeries.coeff i f * PowerSeries.coeff (n + 1 - i) g)
      = ((i : ℚ) + ((n + 1 - i : ℕ) : ℚ)) *
          (PowerSeries.coeff i f * PowerSeries.coeff (n + 1 - i) g) := by rw [hadd]
    _ = _ := by ring

lemma derivX_pow (f : PowerSeries ℚ) (k : ℕ) :
    derivX (f ^ (k + 1)) = ((k + 1 : ℕ) : PowerSeries ℚ) * f ^ k * derivX f := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, derivX_mul, ih]
    push_cast; ring

set_option maxHeartbeats 1600000 in
lemma id5_poly {R : Type*} [CommRing R] (x r : R) (hF : F_cubic x r = 0) :
    let DA := 8 * x ^ 5 * (1 - x) ^ 2
    let DAp := 40 * x ^ 4 - 96 * x ^ 5 + 56 * x ^ 6
    let DApp := 160 * x ^ 3 - 480 * x ^ 4 + 336 * x ^ 5
    let Fx := (5 - 10 * x) * r ^ 2 + (8 * x - 36 * x ^ 2 + 32 * x ^ 3) * r -
      (16 * x ^ 3 - 40 * x ^ 4 + 24 * x ^ 5)
    let Fr := 3 * r ^ 2 - 2 * (1 - 5 * x + 5 * x ^ 2) * r + 4 * x ^ 2 * (1 - 3 * x + 2 * x ^ 2)
    let Fxx := -10 * r ^ 2 + (8 - 72 * x + 96 * x ^ 2) * r - (48 * x ^ 2 - 160 * x ^ 3 + 120 * x ^ 4)
    let Fxr := (10 - 20 * x) * r + (8 * x - 36 * x ^ 2 + 32 * x ^ 3)
    let Frr := 6 * r - 2 * (1 - 5 * x + 5 * x ^ 2)
    let R1 := -Fx
    let R2 := -(Fxx * Fr ^ 2 - 2 * Fxr * Fx * Fr + Frr * Fx ^ 2)
    let G := G_rhs x r
    let Gx := (-18 * x + 45 * x ^ 2 + 124 * x ^ 3 - 375 * x ^ 4 + 198 * x ^ 5 + 35 * x ^ 6) +
      (-24 + 64 * x - 12 * x ^ 2 - 16 * x ^ 3 - 40 * x ^ 4) * r +
      (4 + 2 * x + 9 * x ^ 2) * r ^ 2
    let Gr := (4 - 24 * x + 32 * x ^ 2 - 4 * x ^ 3 - 4 * x ^ 4 - 8 * x ^ 5) +
      2 * (-4 + 4 * x + x ^ 2 + 3 * x ^ 3) * r
    let Gxx := (-18 + 90 * x + 372 * x ^ 2 - 1500 * x ^ 3 + 990 * x ^ 4 + 210 * x ^ 5) +
      (64 - 24 * x - 48 * x ^ 2 - 160 * x ^ 3) * r + (2 + 18 * x) * r ^ 2
    let Gxr := (-24 + 64 * x - 12 * x ^ 2 - 16 * x ^ 3 - 40 * x ^ 4) +
      2 * (4 + 2 * x + 9 * x ^ 2) * r
    let Grr := 2 * (-4 + 4 * x + x ^ 2 + 3 * x ^ 3)
    let G1 := Gx * Fr + Gr * R1
    let G2 := Gxx * Fr ^ 3 + 2 * Gxr * R1 * Fr ^ 2 + Grr * R1 ^ 2 * Fr + Gr * R2
    let A0 := DA ^ 2 * Fr ^ 3 * G
    let A1 := DA * G1 - DAp * G * Fr
    let A2 := DA ^ 2 * G2 - 2 * DAp * Fr ^ 2 * A1 - DApp * DA * Fr ^ 3 * G
    let p2 := 2 * x ^ 2 - 20 * x ^ 3 + 44 * x ^ 4 - 34 * x ^ 5 + 6 * x ^ 6 + 2 * x ^ 7
    let p1 := 13 * x - 95 * x ^ 2 + 201 * x ^ 3 - 161 * x ^ 4 + 39 * x ^ 5 + 3 * x ^ 6
    let p0 := 15 - 64 * x + 117 * x ^ 2 - 90 * x ^ 3 + 21 * x ^ 4
    let q_ode := 15 - 36 * x + 48 * x ^ 2 - 30 * x ^ 3 + 4 * x ^ 4
    p2 * A2 + p1 * DA * Fr ^ 2 * A1 + p0 * A0 - q_ode * DA ^ 3 * Fr ^ 3 = 0 := by
  dsimp only
  unfold G_rhs
  unfold F_cubic at hF
  linear_combination (81920*x^14 - 2670592*x^15 + 33218560*x^16 - 231776256*x^17 + 1052049408*x^18 - 3343355904*x^19 + 7738494976*x^20 - 13306339328*x^21 + 17089085440*x^22 - 16253386752*x^23 + 11150475264*x^24 - 5211963392*x^25 + 1457192960*x^26 - 155299840*x^27 - 20033536*x^28 + 11468800*x^29 - 13893632*x^30 + 8224768*x^31 - 1572864*x^32 - 81920*x^12*r + 2936832*x^13*r - 40628224*x^14*r + 313872384*x^15*r - 1565945856*x^16*r + 5431658496*x^17*r - 13643192320*x^18*r + 25351772160*x^19*r - 35099820032*x^20*r + 35980013568*x^21*r - 26686550016*x^22*r + 13620350976*x^23*r - 4283064320*x^24*r + 593565696*x^25*r + 44791808*x^26*r - 42219520*x^27*r + 42504192*x^28*r - 24928256*x^29*r + 4964352*x^30*r + 20480*x^10*r^2 - 775168*x^11*r^2 + 11779072*x^12*r^2 - 103554048*x^13*r^2 + 599156736*x^14*r^2 - 2420865024*x^15*r^2 + 7053085696*x^16*r^2 - 15080047616*x^17*r^2 + 23816619008*x^18*r^2 - 27650024448*x^19*r^2 + 23133413376*x^20*r^2 - 13342187520*x^21*r^2 + 4811276288*x^22*r^2 - 815024128*x^23*r^2 - 46813184*x^24*r^2 + 59717632*x^25*r^2 - 48641024*x^26*r^2 + 29081600*x^27*r^2 - 6217728*x^28*r^2 - 92160*x^10*r^3 + 3081216*x^11*r^3 - 38052864*x^12*r^3 + 255908352*x^13*r^3 - 1083013632*x^14*r^3 + 3094774272*x^15*r^3 - 6188221440*x^16*r^3 + 8772610560*x^17*r^3 - 8751493632*x^18*r^3 + 5936163840*x^19*r^3 - 2510568960*x^20*r^3 + 508503552*x^21*r^3 + 26935296*x^22*r^3 - 39848448*x^23*r^3 + 25603584*x^24*r^3 - 16151040*x^25*r^3 + 3861504*x^26*r^3 + 138240*x^10*r^4 - 4011264*x^11*r^4 + 38232576*x^12*r^4 - 187398144*x^13*r^4 + 555657984*x^14*r^4 - 1070387712*x^15*r^4 + 1372541184*x^16*r^4 - 1154737152*x^17*r^4 + 593468928*x^18*r^4 - 146170368*x^19*r^4 - 6610176*x^20*r^4 + 12298752*x^21*r^4 - 6043392*x^22*r^4 + 4209408*x^23*r^4 - 1188864*x^24*r^4 - 69120*x^10*r^5 + 1700352*x^11*r^5 - 11155968*x^12*r^5 + 35973504*x^13*r^5 - 67402368*x^14*r^5 + 76868352*x^15*r^5 - 51532416*x^16*r^5 + 16796160*x^17*r^5 - 51840*x^18*r^5 - 1375488*x^19*r^5 + 508032*x^20*r^5 - 404352*x^21*r^5 + 145152*x^22*r^5) * hF

/-- Second-order linear ODE satisfied by the generating function `A_ps`. -/
lemma A_ps_ode :
    (2 * PowerSeries.X ^ 2 - 20 * PowerSeries.X ^ 3 + 44 * PowerSeries.X ^ 4 -
      34 * PowerSeries.X ^ 5 + 6 * PowerSeries.X ^ 6 + 2 * PowerSeries.X ^ 7) *
      derivX (derivX A_ps) +
    (13 * PowerSeries.X - 95 * PowerSeries.X ^ 2 + 201 * PowerSeries.X ^ 3 -
      161 * PowerSeries.X ^ 4 + 39 * PowerSeries.X ^ 5 + 3 * PowerSeries.X ^ 6) *
      derivX A_ps +
    (15 - 64 * PowerSeries.X + 117 * PowerSeries.X ^ 2 - 90 * PowerSeries.X ^ 3 +
      21 * PowerSeries.X ^ 4) * A_ps =
    15 - 36 * PowerSeries.X + 48 * PowerSeries.X ^ 2 - 30 * PowerSeries.X ^ 3 +
      4 * PowerSeries.X ^ 4 := by
  set x := (PowerSeries.X : PowerSeries ℚ)
  set r := r_ps
  set r1 := derivX r
  set r2 := derivX r1
  set DA := 8 * x ^ 5 * (1 - x) ^ 2
  set DAp := 40 * x ^ 4 - 96 * x ^ 5 + 56 * x ^ 6
  set DApp := 160 * x ^ 3 - 480 * x ^ 4 + 336 * x ^ 5
  set Fx := (5 - 10 * x) * r ^ 2 + (8 * x - 36 * x ^ 2 + 32 * x ^ 3) * r -
    (16 * x ^ 3 - 40 * x ^ 4 + 24 * x ^ 5)
  set Fr := 3 * r ^ 2 - 2 * (1 - 5 * x + 5 * x ^ 2) * r + 4 * x ^ 2 * (1 - 3 * x + 2 * x ^ 2)
  set Fxx := -10 * r ^ 2 + (8 - 72 * x + 96 * x ^ 2) * r - (48 * x ^ 2 - 160 * x ^ 3 + 120 * x ^ 4)
  set Fxr := (10 - 20 * x) * r + (8 * x - 36 * x ^ 2 + 32 * x ^ 3)
  set Frr := 6 * r - 2 * (1 - 5 * x + 5 * x ^ 2)
  set R1 := -Fx
  set R2 := -(Fxx * Fr ^ 2 - 2 * Fxr * Fx * Fr + Frr * Fx ^ 2)
  set G := G_rhs x r
  set Gx := (-18 * x + 45 * x ^ 2 + 124 * x ^ 3 - 375 * x ^ 4 + 198 * x ^ 5 + 35 * x ^ 6) +
    (-24 + 64 * x - 12 * x ^ 2 - 16 * x ^ 3 - 40 * x ^ 4) * r +
    (4 + 2 * x + 9 * x ^ 2) * r ^ 2
  set Gr := (4 - 24 * x + 32 * x ^ 2 - 4 * x ^ 3 - 4 * x ^ 4 - 8 * x ^ 5) +
    2 * (-4 + 4 * x + x ^ 2 + 3 * x ^ 3) * r
  set Gxx := (-18 + 90 * x + 372 * x ^ 2 - 1500 * x ^ 3 + 990 * x ^ 4 + 210 * x ^ 5) +
    (64 - 24 * x - 48 * x ^ 2 - 160 * x ^ 3) * r + (2 + 18 * x) * r ^ 2
  set Gxr := (-24 + 64 * x - 12 * x ^ 2 - 16 * x ^ 3 - 40 * x ^ 4) +
    2 * (4 + 2 * x + 9 * x ^ 2) * r
  set Grr := 2 * (-4 + 4 * x + x ^ 2 + 3 * x ^ 3)
  set G1 := Gx * Fr + Gr * R1
  set G2 := Gxx * Fr ^ 3 + 2 * Gxr * R1 * Fr ^ 2 + Grr * R1 ^ 2 * Fr + Gr * R2
  set A0 := DA ^ 2 * Fr ^ 3 * G
  set A1 := DA * G1 - DAp * G * Fr
  set A2 := DA ^ 2 * G2 - 2 * DAp * Fr ^ 2 * A1 - DApp * DA * Fr ^ 3 * G
  have hF : F_cubic x r = 0 := r_ps_cubic_and_vieta.1
  have hDA_eq : DA * A_ps = G := A_ps_eq_G_rhs
  have hdx : derivX x = 1 := derivX_X
  have hDAp_eq : derivX DA = DAp := by
    dsimp only [DA, DAp]
    simp only [derivX_mul, derivX_sub, derivX_pow, hdx, derivX_one, derivX_ofNat]
    ring
  have hDApp_eq : derivX DAp = DApp := by
    dsimp only [DAp, DApp]
    simp only [derivX_add, derivX_sub, derivX_mul, derivX_pow, hdx, derivX_ofNat]
    ring
  have hdF1 : Fx + Fr * r1 = 0 := by
    have h := congrArg derivX hF
    rw [show derivX (0 : PowerSeries ℚ) = 0 by simpa using derivX_C 0] at h
    unfold F_cubic at h
    simp only [derivX_add, derivX_sub, derivX_mul, derivX_pow, hdx, derivX_one,
      derivX_ofNat] at h
    dsimp only [Fx, Fr, r1]
    linear_combination h
  have hr1_eq : Fr * r1 = R1 := by
    dsimp only [R1]; linear_combination hdF1
  have hdF2 : Fxx + 2 * Fxr * r1 + Frr * r1 ^ 2 + Fr * r2 = 0 := by
    have h := congrArg derivX hdF1
    rw [show derivX (0 : PowerSeries ℚ) = 0 by simpa using derivX_C 0] at h
    dsimp only [Fx, Fr] at h
    simp only [derivX_add, derivX_sub, derivX_neg, derivX_mul, derivX_pow, hdx,
      derivX_one, derivX_ofNat] at h
    dsimp only [Fxx, Fxr, Frr, Fr, r1, r2]
    linear_combination h
  have hr2_eq : Fr ^ 3 * r2 = R2 := by
    dsimp only [R2]
    linear_combination Fr ^ 2 * hdF2 - (2 * Fxr * Fr + Frr * (Fr * r1 - Fx)) * hr1_eq
  have hdG1 : derivX G = Gx + Gr * r1 := by
    dsimp only [G, Gx, Gr, r1]; unfold G_rhs
    simp only [derivX_add, derivX_sub, derivX_neg, derivX_mul, derivX_pow, hdx,
      derivX_one, derivX_ofNat]
    ring
  have hG1_eq : Fr * derivX G = G1 := by
    dsimp only [G1]; linear_combination Fr * hdG1 + Gr * hr1_eq
  have hdG2 : derivX (derivX G) = Gxx + 2 * Gxr * r1 + Grr * r1 ^ 2 + Gr * r2 := by
    rw [hdG1]
    dsimp only [Gx, Gr]
    simp only [derivX_add, derivX_sub, derivX_neg, derivX_mul, derivX_pow, hdx,
      derivX_one, derivX_ofNat]
    dsimp only [Gxx, Gxr, Grr, Gr, r1, r2]
    ring
  have hG2_eq : Fr ^ 3 * derivX (derivX G) = G2 := by
    dsimp only [G2]
    linear_combination Fr ^ 3 * hdG2 + (2 * Gxr * Fr ^ 2 + Grr * Fr * (Fr * r1 + R1)) * hr1_eq +
      Gr * hr2_eq
  have hdA1 : DA * derivX A_ps + DAp * A_ps = derivX G := by
    have h := congrArg derivX hDA_eq
    rw [derivX_mul, hDAp_eq] at h
    linear_combination h
  have hA1_eq : DA ^ 2 * Fr * derivX A_ps = A1 := by
    dsimp only [A1]
    linear_combination DA * Fr * hdA1 + DA * hG1_eq - DAp * Fr * hDA_eq
  have hdA2 : DA * derivX (derivX A_ps) + 2 * DAp * derivX A_ps + DApp * A_ps =
      derivX (derivX G) := by
    have h := congrArg derivX hdA1
    rw [derivX_add, derivX_mul DA (derivX A_ps), derivX_mul DAp A_ps, hDAp_eq, hDApp_eq] at h
    linear_combination h
  have hA2_eq : DA ^ 3 * Fr ^ 3 * derivX (derivX A_ps) = A2 := by
    dsimp only [A2]
    linear_combination DA ^ 2 * Fr ^ 3 * hdA2 + DA ^ 2 * hG2_eq -
      2 * DAp * Fr ^ 2 * hA1_eq - DApp * DA * Fr ^ 3 * hDA_eq
  have hA0_eq : DA ^ 3 * Fr ^ 3 * A_ps = A0 := by
    dsimp only [A0]; linear_combination DA ^ 2 * Fr ^ 3 * hDA_eq
  have hid5 := id5_poly x r hF
  dsimp only at hid5
  set p2 := 2 * x ^ 2 - 20 * x ^ 3 + 44 * x ^ 4 - 34 * x ^ 5 + 6 * x ^ 6 + 2 * x ^ 7
  set p1 := 13 * x - 95 * x ^ 2 + 201 * x ^ 3 - 161 * x ^ 4 + 39 * x ^ 5 + 3 * x ^ 6
  set p0 := 15 - 64 * x + 117 * x ^ 2 - 90 * x ^ 3 + 21 * x ^ 4
  set q_ode := 15 - 36 * x + 48 * x ^ 2 - 30 * x ^ 3 + 4 * x ^ 4
  have hprod_zero : (DA ^ 3 * Fr ^ 3) *
      (p2 * derivX (derivX A_ps) + p1 * derivX A_ps + p0 * A_ps - q_ode) = 0 := by
    linear_combination p2 * hA2_eq + p1 * DA * Fr ^ 2 * hA1_eq + p0 * hA0_eq + hid5
  have hDA_ne : DA ≠ 0 := by
    intro h
    have hc := congrArg (PowerSeries.coeff 5) h
    have hDA_exp : DA = PowerSeries.X ^ 5 * (8 - 16 * PowerSeries.X + 8 * PowerSeries.X ^ 2) := by
      dsimp only [DA, x]; ring
    rw [hDA_exp] at hc
    have h5 : PowerSeries.coeff 5
        (PowerSeries.X ^ 5 * ((8 : PowerSeries ℚ) - 16 * PowerSeries.X + 8 * PowerSeries.X ^ 2)) = 8 := by
      rw [coeff_X_pow_mul_Q, if_pos (le_refl 5), Nat.sub_self,
        PowerSeries.coeff_zero_eq_constantCoeff]
      simp [map_ofNat]
    rw [h5, map_zero] at hc
    norm_num at hc
  have hFr_ne : Fr ≠ 0 := by
    intro h
    have hc := congrArg (PowerSeries.coeff 0) h
    have hr0 : PowerSeries.constantCoeff r = 1 := by
      dsimp only [r, r_ps]; simp [map_ofNat]
    dsimp only [Fr, x] at hc
    rw [PowerSeries.coeff_zero_eq_constantCoeff] at hc
    simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, map_zero,
      PowerSeries.constantCoeff_X, hr0] at hc
    norm_num at hc
  have hfac_ne : DA ^ 3 * Fr ^ 3 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 3 hDA_ne) (pow_ne_zero 3 hFr_ne)
  exact sub_eq_zero.mp ((mul_eq_zero.mp hprod_zero).resolve_left hfac_ne)

/-- The 5th-order polynomial-coefficient recurrence for `countAvoiders`. -/
lemma countAvoiders_recurrence (n : ℕ) :
    let t : ℤ := n
    (2*t^2 + t) * countAvoiders n +
    (6*t^2 + 45*t + 60) * countAvoiders (n + 1) -
    (34*t^2 + 263*t + 480) * countAvoiders (n + 2) +
    (44*t^2 + 421*t + 984) * countAvoiders (n + 3) -
    (20*t^2 + 235*t + 684) * countAvoiders (n + 4) +
    (2*t^2 + 31*t + 120) * countAvoiders (n + 5) = 0 := by
  have hode := congrArg (PowerSeries.coeff (n + 5)) A_ps_ode
  have hXpow := coeff_X_pow_mul_Q
  have hCXpow : ∀ (c : ℚ) (k m : ℕ) (f : PowerSeries ℚ), k ≤ m →
      PowerSeries.coeff m (PowerSeries.C c * PowerSeries.X ^ k * f) =
        c * PowerSeries.coeff (m - k) f := by
    intro c k m f hkm
    rw [mul_assoc, PowerSeries.coeff_C_mul, hXpow, if_pos hkm]
  have hrhs : PowerSeries.coeff (n + 5)
      (15 - 36 * PowerSeries.X + 48 * PowerSeries.X ^ 2 - 30 * PowerSeries.X ^ 3 +
        4 * PowerSeries.X ^ 4 : PowerSeries ℚ) = 0 := by
    have hsplit : (15 - 36 * PowerSeries.X + 48 * PowerSeries.X ^ 2 - 30 * PowerSeries.X ^ 3 +
        4 * PowerSeries.X ^ 4 : PowerSeries ℚ) =
        PowerSeries.C 15 - PowerSeries.C 36 * PowerSeries.X ^ 1 +
        PowerSeries.C 48 * PowerSeries.X ^ 2 - PowerSeries.C 30 * PowerSeries.X ^ 3 +
        PowerSeries.C 4 * PowerSeries.X ^ 4 := by
      simp only [map_ofNat, pow_one]
    rw [hsplit]
    simp only [map_add, map_sub, PowerSeries.coeff_C, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
    have h1 : n + 5 ≠ 1 := by omega
    have h2 : n + 5 ≠ 2 := by omega
    have h3 : n + 5 ≠ 3 := by omega
    have h4 : n + 5 ≠ 4 := by omega
    simp [h1, h2, h3, h4]
  rw [hrhs] at hode
  have hlhs_rw :
      (2 * PowerSeries.X ^ 2 - 20 * PowerSeries.X ^ 3 + 44 * PowerSeries.X ^ 4 -
        34 * PowerSeries.X ^ 5 + 6 * PowerSeries.X ^ 6 + 2 * PowerSeries.X ^ 7) *
        derivX (derivX A_ps) +
      (13 * PowerSeries.X - 95 * PowerSeries.X ^ 2 + 201 * PowerSeries.X ^ 3 -
        161 * PowerSeries.X ^ 4 + 39 * PowerSeries.X ^ 5 + 3 * PowerSeries.X ^ 6) *
        derivX A_ps +
      (15 - 64 * PowerSeries.X + 117 * PowerSeries.X ^ 2 - 90 * PowerSeries.X ^ 3 +
        21 * PowerSeries.X ^ 4) * A_ps =
      PowerSeries.C 2 * PowerSeries.X ^ 2 * derivX (derivX A_ps) -
      PowerSeries.C 20 * PowerSeries.X ^ 3 * derivX (derivX A_ps) +
      PowerSeries.C 44 * PowerSeries.X ^ 4 * derivX (derivX A_ps) -
      PowerSeries.C 34 * PowerSeries.X ^ 5 * derivX (derivX A_ps) +
      PowerSeries.C 6 * PowerSeries.X ^ 6 * derivX (derivX A_ps) +
      PowerSeries.C 2 * PowerSeries.X ^ 7 * derivX (derivX A_ps) +
      PowerSeries.C 13 * PowerSeries.X ^ 1 * derivX A_ps -
      PowerSeries.C 95 * PowerSeries.X ^ 2 * derivX A_ps +
      PowerSeries.C 201 * PowerSeries.X ^ 3 * derivX A_ps -
      PowerSeries.C 161 * PowerSeries.X ^ 4 * derivX A_ps +
      PowerSeries.C 39 * PowerSeries.X ^ 5 * derivX A_ps +
      PowerSeries.C 3 * PowerSeries.X ^ 6 * derivX A_ps +
      PowerSeries.C 15 * PowerSeries.X ^ 0 * A_ps -
      PowerSeries.C 64 * PowerSeries.X ^ 1 * A_ps +
      PowerSeries.C 117 * PowerSeries.X ^ 2 * A_ps -
      PowerSeries.C 90 * PowerSeries.X ^ 3 * A_ps +
      PowerSeries.C 21 * PowerSeries.X ^ 4 * A_ps := by
    simp only [map_ofNat, pow_zero, pow_one]; ring
  rw [hlhs_rw] at hode
  simp only [map_add, map_sub] at hode
  rw [hCXpow 2 2 (n + 5) _ (by omega),
      hCXpow 20 3 (n + 5) _ (by omega),
      hCXpow 44 4 (n + 5) _ (by omega),
      hCXpow 34 5 (n + 5) _ (by omega),
      hCXpow 13 1 (n + 5) _ (by omega),
      hCXpow 95 2 (n + 5) _ (by omega),
      hCXpow 201 3 (n + 5) _ (by omega),
      hCXpow 161 4 (n + 5) _ (by omega),
      hCXpow 39 5 (n + 5) _ (by omega),
      hCXpow 15 0 (n + 5) _ (by omega),
      hCXpow 64 1 (n + 5) _ (by omega),
      hCXpow 117 2 (n + 5) _ (by omega),
      hCXpow 90 3 (n + 5) _ (by omega),
      hCXpow 21 4 (n + 5) _ (by omega)] at hode
  -- Handle the three terms with k = 6 or 7 (which may vanish when n = 0 or 1!)
  have h6d2 : PowerSeries.coeff (n + 5)
      (PowerSeries.C 6 * PowerSeries.X ^ 6 * derivX (derivX A_ps)) =
      6 * ((n : ℚ) + 1) * (n : ℚ) * PowerSeries.coeff (n + 1) A_ps := by
    rw [mul_assoc, PowerSeries.coeff_C_mul, hXpow]
    cases n with
    | zero => simp
    | succ m =>
      rw [if_pos (by omega), show m + 1 + 5 - 6 = m by omega, derivX_coeff, derivX_coeff]
      push_cast; ring
  have h7d2 : PowerSeries.coeff (n + 5)
      (PowerSeries.C 2 * PowerSeries.X ^ 7 * derivX (derivX A_ps)) =
      2 * (n : ℚ) * ((n : ℚ) - 1) * PowerSeries.coeff n A_ps := by
    rw [mul_assoc, PowerSeries.coeff_C_mul, hXpow]
    cases n with
    | zero => simp
    | succ n1 => cases n1 with
      | zero => simp
      | succ m =>
        rw [if_pos (by omega), show m + 1 + 1 + 5 - 7 = m by omega, derivX_coeff, derivX_coeff]
        push_cast; ring
  have h6d1 : PowerSeries.coeff (n + 5)
      (PowerSeries.C 3 * PowerSeries.X ^ 6 * derivX A_ps) =
      3 * (n : ℚ) * PowerSeries.coeff n A_ps := by
    rw [mul_assoc, PowerSeries.coeff_C_mul, hXpow]
    cases n with
    | zero => simp
    | succ m =>
      rw [if_pos (by omega), show m + 1 + 5 - 6 = m by omega, derivX_coeff]
      push_cast; ring
  rw [h6d2, h7d2, h6d1] at hode
  simp only [show n + 5 - 2 = n + 3 by omega,
    show n + 5 - 3 = n + 2 by omega,
    show n + 5 - 4 = n + 1 by omega,
    show n + 5 - 5 = n by omega,
    show n + 5 - 1 = n + 4 by omega,
    show n + 5 - 0 = n + 5 by omega,
    derivX_coeff] at hode
  have hA : ∀ k, PowerSeries.coeff k A_ps = (countAvoiders k : ℚ) := fun k => by
    simp [A_ps]
  simp only [hA] at hode
  have hQ : (2 * (n : ℚ) ^ 2 + (n : ℚ)) * (countAvoiders n : ℚ) +
      (6 * (n : ℚ) ^ 2 + 45 * (n : ℚ) + 60) * (countAvoiders (n + 1) : ℚ) -
      (34 * (n : ℚ) ^ 2 + 263 * (n : ℚ) + 480) * (countAvoiders (n + 2) : ℚ) +
      (44 * (n : ℚ) ^ 2 + 421 * (n : ℚ) + 984) * (countAvoiders (n + 3) : ℚ) -
      (20 * (n : ℚ) ^ 2 + 235 * (n : ℚ) + 684) * (countAvoiders (n + 4) : ℚ) +
      (2 * (n : ℚ) ^ 2 + 31 * (n : ℚ) + 120) * (countAvoiders (n + 5) : ℚ) = 0 := by
    push_cast at hode
    linear_combination hode
  exact_mod_cast hQ

/-- Helper: if `f * u = X^N * g` and `coeff 0 u ≠ 0`, then `coeff k f = 0` for all `k < N`. -/
lemma coeff_zero_of_mul_unit_eq_X_pow (N : ℕ) (f u g : PowerSeries ℚ)
    (hu0 : PowerSeries.coeff 0 u ≠ 0)
    (heq : f * u = PowerSeries.X ^ N * g) :
    ∀ k < N, PowerSeries.coeff k f = 0 := by
  have hXpow : ∀ (k m : ℕ) (h : PowerSeries ℚ), m < k →
      PowerSeries.coeff m (PowerSeries.X ^ k * h) = 0 := by
    intro k
    induction k with
    | zero => intro m _ hm; omega
    | succ k ih =>
      intro m h hm
      rw [pow_succ', mul_assoc]
      cases m with
      | zero => simp
      | succ m =>
        rw [PowerSeries.coeff_succ_X_mul]
        exact ih m h (by omega)
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    have hc := congrArg (PowerSeries.coeff k) heq
    rw [hXpow N k g hk, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => PowerSeries.coeff i f * PowerSeries.coeff j u) k] at hc
    rw [Finset.sum_eq_single k] at hc
    · rw [Nat.sub_self] at hc
      exact (mul_eq_zero.mp hc).resolve_right hu0
    · intro i hi hne
      rw [Finset.mem_range] at hi
      rw [ih i (by omega) (by omega), zero_mul]
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self k)) hnot

/-- Initial values `countAvoiders 0..4 = 1, 1, 2, 5, 15`. -/
lemma countAvoiders_init :
    countAvoiders 0 = 1 ∧ countAvoiders 1 = 1 ∧ countAvoiders 2 = 2 ∧
    countAvoiders 3 = 5 ∧ countAvoiders 4 = 15 := by
  set x := (PowerSeries.X : PowerSeries ℚ)
  set R10 : PowerSeries ℚ :=
    1 - 5 * x + x ^ 2 - 8 * x ^ 3 - 40 * x ^ 4 - 212 * x ^ 5 -
    1184 * x ^ 6 - 6876 * x ^ 7 - 41128 * x ^ 8 - 251704 * x ^ 9
  set Q_R10 : PowerSeries ℚ := 1568800 - 5763796*x + 398600*x^2 - 17995640*x^3 - 103276576*x^4 - 632071520*x^5 - 3980863776*x^6 - 25551156800*x^7 - 166244693632*x^8 - 1092889007552*x^9 - 2321661168512*x^10 - 10674925887936*x^11 - 44907218861952*x^12 - 184428651650688*x^13 - 721690638585856*x^14 - 2584166251097856*x^15 - 7816981427756544*x^16 - 15946682659761664*x^17
  have hF_R10 : F_cubic x R10 = x ^ 10 * Q_R10 := by
    unfold F_cubic; dsimp only [R10, Q_R10]; ring
  have hFr : F_cubic x r_ps = 0 := r_ps_cubic_and_vieta.1
  set U := r_ps ^ 2 + r_ps * R10 + R10 ^ 2 -
    (1 - 5 * x + 5 * x ^ 2) * (r_ps + R10) + 4 * x ^ 2 * (1 - 3 * x + 2 * x ^ 2)
  have hfac : (r_ps - R10) * U = x ^ 10 * (-Q_R10) := by
    unfold F_cubic at hFr hF_R10
    dsimp only [U]
    linear_combination hFr - hF_R10
  have hU0 : PowerSeries.coeff 0 U ≠ 0 := by
    have hr0 : PowerSeries.constantCoeff r_ps = 1 := by
      unfold r_ps; simp [map_ofNat]
    have hR0 : PowerSeries.constantCoeff R10 = 1 := by
      dsimp only [R10, x]; simp [map_ofNat]
    rw [PowerSeries.coeff_zero_eq_constantCoeff]
    dsimp only [U, x]
    simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat,
      PowerSeries.constantCoeff_X, hr0, hR0]
    norm_num
  have hdiff_r : ∀ k < 10, PowerSeries.coeff k (r_ps - R10) = 0 :=
    coeff_zero_of_mul_unit_eq_X_pow 10 (r_ps - R10) U (-Q_R10) hU0 hfac
  have hr_eq : ∃ T : PowerSeries ℚ, r_ps = R10 + x ^ 10 * T := by
    refine ⟨PowerSeries.mk fun n => PowerSeries.coeff (n + 10) (r_ps - R10), ?_⟩
    apply sub_eq_iff_eq_add'.mp
    apply PowerSeries.ext; intro n
    rw [coeff_X_pow_mul_Q]
    split_ifs with h10
    · simp only [PowerSeries.coeff_mk, show n - 10 + 10 = n by omega]
    · exact hdiff_r n (by omega)
  rcases hr_eq with ⟨T, hT⟩
  set A5 : PowerSeries ℚ := 1 + x + 2 * x ^ 2 + 5 * x ^ 3 + 15 * x ^ 4
  set Q_G : PowerSeries ℚ := -6274784 - 2044840*x - 38011320*x^2 - 158292736*x^3 - 772875440*x^4 - 3552176096*x^5 - 15552310000*x^6 - 60289067472*x^7 - 161965129792*x^8 + 289582616064*x^9 + 125467396288*x^10 + 190064710848*x^11
  have hG_R10 : G_rhs x R10 = 8 * x ^ 5 * (1 - x) ^ 2 * A5 + x ^ 10 * Q_G := by
    unfold G_rhs; dsimp only [R10, A5, Q_G]; ring
  have hA_eq := A_ps_eq_G_rhs
  change 8 * x ^ 5 * (1 - x) ^ 2 * A_ps = G_rhs x r_ps at hA_eq
  rw [hT] at hA_eq
  have hG_shift : ∃ S : PowerSeries ℚ, G_rhs x (R10 + x ^ 10 * T) = G_rhs x R10 + x ^ 10 * S := by
    refine ⟨(4 - 24 * x + 32 * x ^ 2 - 4 * x ^ 3 - 4 * x ^ 4 - 8 * x ^ 5) * T +
      (-4 + 4 * x + x ^ 2 + 3 * x ^ 3) * (2 * R10 * T + x ^ 10 * T ^ 2), ?_⟩
    unfold G_rhs; ring
  rcases hG_shift with ⟨S, hS⟩
  rw [hS, hG_R10] at hA_eq
  have hdiff_A : (A_ps - A5) * (8 * (1 - x) ^ 2) = x ^ 5 * (Q_G + S) := by
    have hmul : x ^ 5 * ((A_ps - A5) * (8 * (1 - x) ^ 2) - x ^ 5 * (Q_G + S)) = 0 := by
      linear_combination hA_eq
    have hx5_ne : x ^ 5 ≠ 0 := by
      intro h
      have hc := congrArg (PowerSeries.coeff 5) h
      simp [x] at hc
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hx5_ne)
  have hu0 : PowerSeries.coeff 0 (8 * (1 - x) ^ 2) ≠ 0 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff]
    dsimp only [x]
    simp only [map_mul, map_pow, map_sub, map_one, map_ofNat, PowerSeries.constantCoeff_X]
    norm_num
  have hzero_A : ∀ k < 5, PowerSeries.coeff k (A_ps - A5) = 0 :=
    coeff_zero_of_mul_unit_eq_X_pow 5 (A_ps - A5) (8 * (1 - x) ^ 2) (Q_G + S) hu0 hdiff_A
  have hcoeff_A : ∀ k < 5, (countAvoiders k : ℚ) = PowerSeries.coeff k A5 := by
    intro k hk
    have h := hzero_A k hk
    rw [map_sub, sub_eq_zero] at h
    simpa [A_ps] using h
  have hc0 : countAvoiders 0 = 1 := countAvoiders_zero
  have hA5_eq : A5 = PowerSeries.C 1 + PowerSeries.C 1 * PowerSeries.X ^ 1 +
      PowerSeries.C 2 * PowerSeries.X ^ 2 + PowerSeries.C 5 * PowerSeries.X ^ 3 +
      PowerSeries.C 15 * PowerSeries.X ^ 4 := by
    dsimp only [A5, x]; simp only [map_one, map_ofNat, one_mul, pow_one]
  have hc1 : countAvoiders 1 = 1 := by
    have h := hcoeff_A 1 (by omega)
    rw [hA5_eq] at h
    simp only [map_add, PowerSeries.coeff_C, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow] at h
    norm_num at h; exact_mod_cast h
  have hc2 : countAvoiders 2 = 2 := by
    have h := hcoeff_A 2 (by omega)
    rw [hA5_eq] at h
    simp only [map_add, PowerSeries.coeff_C, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow] at h
    norm_num at h; exact_mod_cast h
  have hc3 : countAvoiders 3 = 5 := by
    have h := hcoeff_A 3 (by omega)
    rw [hA5_eq] at h
    simp only [map_add, PowerSeries.coeff_C, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow] at h
    norm_num at h; exact_mod_cast h
  have hc4 : countAvoiders 4 = 15 := by
    have h := hcoeff_A 4 (by omega)
    rw [hA5_eq] at h
    simp only [map_add, PowerSeries.coeff_C, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow] at h
    norm_num at h; exact_mod_cast h
  exact ⟨hc0, hc1, hc2, hc3, hc4⟩

end CubicAndODE

end OMA.P_arxiv_2109_09928

theorem OMA.solution : type_of% @OMA.S_arxiv_2109_09928.main := by
  have hinit := OMA.P_arxiv_2109_09928.countAvoiders_init
  exact And.intro hinit.1 (And.intro hinit.2.1 (And.intro hinit.2.2.1 (And.intro hinit.2.2.2.1
    (And.intro hinit.2.2.2.2 OMA.P_arxiv_2109_09928.countAvoiders_recurrence))))
