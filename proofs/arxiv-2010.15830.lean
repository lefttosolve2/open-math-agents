import OMAStatements.S_arxiv_2010_15830
import Mathlib

/-!
Last-exit decomposition: P_z(hit C) = sum over x in C of green z x * P_x(escape C), from the Markov
property and transience (the last visit to C is a.s. well defined). With symmetry of green this
gives two expressions for the cross term, one monotone in A and one monotone in B.
-/

open OMA.S_arxiv_2010_15830 in
open MeasureTheory in
open scoped ENNReal in
theorem OMA.solution : type_of% @OMA.S_arxiv_2010_15830.main := by
  intro d X hsym _ A A' B B' hA hB
  have hcoord : ∀ n (s : Set (Site d)), MeasurableSet {p : OMA.S_arxiv_2010_15830.Path d | p n ∈ s} :=
    fun n s => measurable_pi_apply n (Set.to_countable s).measurableSet
  have hesc : ∀ C : Finset (Site d), MeasurableSet (escape C) := by
    intro C
    have h : escape C = ⋂ n : ℕ,
        {p : OMA.S_arxiv_2010_15830.Path d | p (n + 1) ∈ (↑C : Set (Site d))ᶜ} := by
      ext p
      simp [escape]
    rw [h]
    exact MeasurableSet.iInter fun n => hcoord (n + 1) _
  have hshift : ∀ n : ℕ, Measurable (fun p : OMA.S_arxiv_2010_15830.Path d => fun j => p (n + j)) :=
    fun n => measurable_pi_lambda _ fun j => measurable_pi_apply (n + j)
  have hE : ∀ (C : Finset (Site d)) (n : ℕ) (x : Site d),
      MeasurableSet {p : OMA.S_arxiv_2010_15830.Path d | p n = x ∧ (fun j => p (n + j)) ∈ escape C} :=
    fun C n x => (hcoord n {x}).inter (hshift n (hesc C))
  have LE : ∀ (z : Site d) (C : Finset (Site d)),
      X.law z (hit C) = ∑ x ∈ C, green X z x * X.law x (escape C) := by
    intro z C
    obtain ⟨F, hFdef⟩ : ∃ F : ℕ → Set (OMA.S_arxiv_2010_15830.Path d),
        F = fun n => ⋃ x ∈ C, {p : OMA.S_arxiv_2010_15830.Path d |
          p n = x ∧ (fun j => p (n + j)) ∈ escape C} := ⟨_, rfl⟩
    have hF : ∀ n, X.law z (F n) = ∑ x ∈ C, X.law z (atSite n x) * X.law x (escape C) := by
      intro n
      rw [hFdef, measure_biUnion_finset]
      · exact Finset.sum_congr rfl fun x _ => X.markov z x n _ (hesc C)
      · intro x _ y _ hxy
        exact Set.disjoint_left.mpr fun p hp hq => hxy (hp.1.symm.trans hq.1)
      · intro x _
        exact hE C n x
    have hFmem : ∀ n p, p ∈ F n ↔ (p n ∈ C ∧ ∀ j : ℕ, p (n + (j + 1)) ∉ C) := by
      intro n p
      rw [hFdef]
      simp only [Set.mem_iUnion]
      constructor
      · rintro ⟨x, hx, hpx, hes⟩
        exact ⟨hpx ▸ hx, hes⟩
      · rintro ⟨h1, h2⟩
        exact ⟨p n, h1, rfl, h2⟩
    have hFm : ∀ n, MeasurableSet (F n) := by
      intro n
      rw [hFdef]
      exact Finset.measurableSet_biUnion C fun x _ => hE C n x
    have key : ∀ m n, m < n → Disjoint (F m) (F n) := by
      intro m n hmn
      rw [Set.disjoint_left]
      intro p hp hq
      have h1 := ((hFmem m p).mp hp).2 (n - m - 1)
      have h2 := ((hFmem n p).mp hq).1
      have h3 : m + (n - m - 1 + 1) = n := by omega
      rw [h3] at h1
      exact h1 h2
    have hdisj : Pairwise (Function.onFun Disjoint F) := by
      intro m n hmn
      rcases lt_or_gt_of_ne hmn with h | h
      · exact key m n h
      · exact (key n m h).symm
    have hae : X.law z (hit C) = X.law z (⋃ n, F n) := by
      refine measure_congr (Filter.eventuallyEq_set.mpr ?_)
      filter_upwards [X.transient z C] with p hp
      rw [Set.mem_iUnion]
      constructor
      · rintro ⟨m, hm⟩
        obtain ⟨N, hN⟩ := hp
        have hmN : m ≤ N := by
          by_contra hc
          exact hN m (by omega) hm
        refine ⟨Nat.findGreatest (fun k => p k ∈ C) N,
          (hFmem _ p).mpr ⟨Nat.findGreatest_spec (P := fun k => p k ∈ C) hmN hm, fun j hj => ?_⟩⟩
        have hle : Nat.findGreatest (fun k => p k ∈ C) N + (j + 1) ≤ N := by
          by_contra hc
          exact hN _ (by omega) hj
        exact Nat.findGreatest_is_greatest (P := fun k => p k ∈ C) (by omega) hle hj
      · rintro ⟨m, hm⟩
        exact ⟨m, ((hFmem m p).mp hm).1⟩
    rw [hae, measure_iUnion hdisj hFm, tsum_congr hF,
      Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [ENNReal.tsum_mul_right]
    rfl
  have ha : ∀ A B : Finset (Site d), crossTerm X A B =
      (2 * (d : ℝ≥0∞)) * ∑ x ∈ A, X.law x (escape A) * X.law x (hit B) := by
    intro A B
    unfold OMA.S_arxiv_2010_15830.crossTerm
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [LE x B, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    ring
  have hb : ∀ A B : Finset (Site d), crossTerm X A B =
      (2 * (d : ℝ≥0∞)) * ∑ y ∈ B, X.law y (hit A) * X.law y (escape B) := by
    intro A B
    unfold OMA.S_arxiv_2010_15830.crossTerm
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [LE y A, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hsym x y]
    ring
  have hitmono : ∀ C C' : Finset (Site d), C ⊆ C' → hit C ⊆ hit C' :=
    fun C C' h p ⟨n, hn⟩ => ⟨n, h hn⟩
  have h1 : crossTerm X A B ≤ crossTerm X A' B := by
    rw [hb A B, hb A' B]
    gcongr with y hy
    exact hitmono A A' hA
  have h2 : crossTerm X A' B ≤ crossTerm X A' B' := by
    rw [ha A' B, ha A' B']
    gcongr with x hx
    exact hitmono B B' hB
  have hfin : crossTerm X A' B' ≠ ⊤ := by
    rw [ha A' B']
    refine ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.natCast_ne_top d))
      (ENNReal.sum_ne_top.mpr fun x _ => ?_)
    have := X.probability x
    exact ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)
  exact ENNReal.toReal_mono hfin (h1.trans h2)
