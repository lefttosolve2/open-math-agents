import OMAStatements.S_mo_374371
import Mathlib

/-!
# Proof of mo-374371

Proves that `∀ j ∈ [1, n], 0 ≤ (Finset.univ.val.map x).esymm j` iff `∀ i, 0 ≤ x i`.
For `←`, each term in `Multiset.esymm` is a product of nonnegative entries. For `→`, proves
`((s.map (fun a => t + a)).prod) = ∑ j ∈ Finset.range (s.card + 1), s.esymm j * t ^ (s.card - j)`
by `Multiset.induction_on`; if some `x i < 0`, setting `t = -x i > 0` makes the product `0`
while the `j = 0` term `t ^ n` is strictly positive and all remaining terms are nonnegative.
-/

open OMA.S_mo_374371

private lemma esymm_zero' (s : Multiset ℝ) : s.esymm 0 = 1 := by
  simp [Multiset.esymm]

private lemma esymm_cons' (a : ℝ) (s : Multiset ℝ) (j : ℕ) :
    (a ::ₘ s).esymm (j + 1) = a * s.esymm j + s.esymm (j + 1) := by
  simp only [Multiset.esymm, Multiset.powersetCard_cons, Multiset.map_add, Multiset.sum_add,
    Multiset.map_map, Function.comp_def, Multiset.prod_cons]
  rw [add_comm]
  congr 1
  have hmul : ∀ m : Multiset (Multiset ℝ),
      (Multiset.map (fun x => a * x.prod) m).sum = a * (Multiset.map Multiset.prod m).sum := by
    intro m
    induction m using Multiset.induction_on with
    | empty => simp
    | cons b m ih => simp only [Multiset.map_cons, Multiset.sum_cons, ih]; ring
  exact hmul (Multiset.powersetCard j s)

private lemma prod_add_eq_sum_esymm (s : Multiset ℝ) (t : ℝ) :
    (s.map (fun a => t + a)).prod =
      ∑ j ∈ Finset.range (s.card + 1), s.esymm j * t ^ (s.card - j) := by
  induction s using Multiset.induction_on with
  | empty => simp [esymm_zero']
  | cons a s ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, ih, Multiset.card_cons, Finset.mul_sum]
      have h0 : s.esymm 0 * t ^ (s.card + 1) = (a ::ₘ s).esymm 0 * t ^ (s.card + 1 - 0) := by
        simp [esymm_zero']
      have hsplit : ∑ j ∈ Finset.range (s.card + 2), (a ::ₘ s).esymm j * t ^ (s.card + 1 - j) =
          (a ::ₘ s).esymm 0 * t ^ (s.card + 1 - 0) +
            ∑ j ∈ Finset.range (s.card + 1), (a ::ₘ s).esymm (j + 1) * t ^ (s.card - j) := by
        rw [Finset.sum_range_succ', add_comm]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        congr 2
        omega
      rw [hsplit, ← h0]
      have hterm : ∑ j ∈ Finset.range (s.card + 1),
          (t + a) * (s.esymm j * t ^ (s.card - j)) =
          (∑ j ∈ Finset.range (s.card + 1), s.esymm j * t ^ (s.card - j + 1)) +
          (∑ j ∈ Finset.range (s.card + 1), a * s.esymm j * t ^ (s.card - j)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      rw [hterm]
      have hshift1 : ∑ j ∈ Finset.range (s.card + 1), s.esymm j * t ^ (s.card - j + 1) =
          s.esymm 0 * t ^ (s.card + 1) +
            ∑ j ∈ Finset.range s.card, s.esymm (j + 1) * t ^ (s.card - (j + 1) + 1) := by
        rw [Finset.sum_range_succ']
        simp only [Nat.sub_zero]
        rw [add_comm]
      have hzero : s.esymm (s.card + 1) = 0 := by
        simp only [Multiset.esymm]
        have hnil : Multiset.powersetCard (s.card + 1) s = 0 := by
          rw [Multiset.eq_zero_iff_forall_notMem]
          intro q hq
          obtain ⟨hsub, hcard⟩ := Multiset.mem_powersetCard.mp hq
          have := Multiset.card_le_card hsub
          omega
        rw [hnil, Multiset.map_zero, Multiset.sum_zero]
      have hshift2 : ∑ j ∈ Finset.range (s.card + 1), s.esymm (j + 1) * t ^ (s.card - j) =
          (∑ j ∈ Finset.range s.card, s.esymm (j + 1) * t ^ (s.card - (j + 1) + 1)) +
            s.esymm (s.card + 1) * t ^ 0 := by
        rw [Finset.sum_range_succ]
        simp only [Nat.sub_self, hzero, zero_mul, add_zero]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjlt : j < s.card := Finset.mem_range.mp hj
        congr 2
        omega
      have hsum_cons : ∑ j ∈ Finset.range (s.card + 1),
          (a ::ₘ s).esymm (j + 1) * t ^ (s.card - j) =
          (∑ j ∈ Finset.range (s.card + 1), a * s.esymm j * t ^ (s.card - j)) +
          (∑ j ∈ Finset.range (s.card + 1), s.esymm (j + 1) * t ^ (s.card - j)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [esymm_cons']
        ring
      rw [hsum_cons, hshift1, hshift2]
      simp [hzero]
      ring

private lemma esymm_nonneg_of_nonneg (s : Multiset ℝ) (hs : ∀ y ∈ s, 0 ≤ y) (j : ℕ) :
    0 ≤ s.esymm j := by
  simp only [Multiset.esymm]
  refine Multiset.sum_nonneg fun p hp => ?_
  rw [Multiset.mem_map] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  refine Multiset.prod_nonneg fun y hy => ?_
  have hsub : q ≤ s := (Multiset.mem_powersetCard.mp hq).1
  exact hs y (Multiset.subset_of_le hsub hy)

theorem OMA.solution : type_of% @OMA.S_mo_374371.main := by
  intro n x
  constructor
  · intro h i
    by_contra hlt
    push Not at hlt
    let s : Multiset ℝ := Finset.univ.val.map x
    have hcard : s.card = n := by simp [s]
    have hprod : (s.map (fun a => (-x i) + a)).prod = 0 := by
      refine Multiset.prod_eq_zero ?_
      rw [Multiset.mem_map]
      refine ⟨x i, ?_, by ring⟩
      simp [s]
    have hsum := prod_add_eq_sum_esymm s (-x i)
    rw [hprod, hcard] at hsum
    have hpos : 0 < ∑ j ∈ Finset.range (n + 1), s.esymm j * (-x i) ^ (n - j) := by
      rw [Finset.sum_range_succ']
      have h0 : 0 < s.esymm 0 * (-x i) ^ (n - 0) := by
        rw [esymm_zero', one_mul, Nat.sub_zero]
        exact pow_pos (neg_pos.mpr hlt) n
      have hrest : 0 ≤ ∑ j ∈ Finset.range n, s.esymm (j + 1) * (-x i) ^ (n - (j + 1)) := by
        refine Finset.sum_nonneg fun j hj => ?_
        have hjlt : j < n := Finset.mem_range.mp hj
        exact mul_nonneg (h (j + 1) (by omega) (by omega)) (pow_nonneg (neg_pos.mpr hlt).le _)
      linarith
    linarith
  · intro hx j _ _
    refine esymm_nonneg_of_nonneg _ (fun y hy => ?_) j
    rw [Multiset.mem_map] at hy
    obtain ⟨i, _, rfl⟩ := hy
    exact hx i
