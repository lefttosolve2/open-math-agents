import OMAStatements.S_mo_360554

/-!
Credit: @bigdegenenergy
Proof of the countable Poisson-mixture identity for the scan event.
-/

open MeasureTheory

namespace OMA.S_mo_360554

def Pw (T τ : ℝ) (n k : ℕ) (s : (Fin k → ℝ) → ℝ) (x : Fin k → ℝ) : Prop :=
  0 ≤ s x ∧ s x + τ ≤ T ∧
    (Finset.univ.filter (fun i : Fin k => s x < x i ∧ x i ≤ s x + τ)).card = n

lemma meas_Pw (T τ : ℝ) (n k : ℕ) (s : (Fin k → ℝ) → ℝ) (hs : Measurable s) :
    MeasurableSet {x : Fin k → ℝ | Pw T τ n k s x} := by
  have hx : ∀ i : Fin k, Measurable (fun x : Fin k → ℝ => x i) :=
    fun i => measurable_pi_apply i
  have h1 : MeasurableSet {x : Fin k → ℝ | 0 ≤ s x} := measurableSet_le measurable_const hs
  have h2 : MeasurableSet {x : Fin k → ℝ | s x + τ ≤ T} :=
    measurableSet_le (hs.add_const τ) measurable_const
  have h3 : MeasurableSet {x : Fin k → ℝ |
      (Finset.univ.filter (fun i : Fin k => s x < x i ∧ x i ≤ s x + τ)).card = n} := by
    have hg : Measurable (fun x : Fin k → ℝ =>
        (Finset.univ.filter (fun i : Fin k => s x < x i ∧ x i ≤ s x + τ)).card) := by
      have hfe : (fun x : Fin k → ℝ =>
          (Finset.univ.filter (fun i : Fin k => s x < x i ∧ x i ≤ s x + τ)).card) =
          fun x => ∑ i : Fin k, if (s x < x i ∧ x i ≤ s x + τ) then 1 else 0 := by
        funext x
        rw [Finset.card_filter]
      rw [hfe]
      refine Finset.measurable_sum _ (fun i _ => ?_)
      refine Measurable.ite ?_ measurable_const measurable_const
      exact (measurableSet_lt hs (hx i)).inter (measurableSet_le (hx i) (hs.add_const τ))
    exact hg (measurableSet_singleton n)
  exact h1.inter (h2.inter h3)

lemma window_iff (T τ : ℝ) (n k : ℕ) (x : Fin k → ℝ) :
    window T τ n k x ↔ Pw T τ n k (fun _ => 0) x ∨
      (∃ j : Fin k, Pw T τ n k (fun y => y j - τ) x) ∨
      ∃ j : Fin k, Pw T τ n k (fun y => y j) x := by
  constructor
  · rintro ⟨t, ht0, htT, htc⟩
    obtain ⟨C, hC⟩ : ∃ C : Finset ℝ, C = insert 0
        (Finset.univ.image (fun j : Fin k => x j - τ) ∪ Finset.univ.image x) := ⟨_, rfl⟩
    have h0C : (0 : ℝ) ∈ C := by
      rw [hC]; exact Finset.mem_insert_self _ _
    have hxC : ∀ j : Fin k, x j ∈ C := by
      intro j
      rw [hC]
      exact Finset.mem_insert_of_mem
        (Finset.mem_union_right _ (Finset.mem_image_of_mem x (Finset.mem_univ j)))
    have hxτC : ∀ j : Fin k, x j - τ ∈ C := by
      intro j
      rw [hC]
      exact Finset.mem_insert_of_mem
        (Finset.mem_union_left _ (Finset.mem_image_of_mem (fun j : Fin k => x j - τ)
          (Finset.mem_univ j)))
    have hne : (C.filter (fun q => q ≤ t)).Nonempty :=
      ⟨0, Finset.mem_filter.2 ⟨h0C, ht0⟩⟩
    obtain ⟨p, hp, hpmax⟩ := Finset.exists_max_image (C.filter (fun q => q ≤ t)) (fun q => q) hne
    rw [Finset.mem_filter] at hp
    obtain ⟨hpC, hpt⟩ := hp
    have hmax : ∀ q ∈ C, q ≤ t → q ≤ p :=
      fun q hq hqt => hpmax q (Finset.mem_filter.2 ⟨hq, hqt⟩)
    have hp0 : 0 ≤ p := hmax 0 h0C ht0
    have key : ∀ j : Fin k, (p < x j ∧ x j ≤ p + τ) ↔ (t < x j ∧ x j ≤ t + τ) := by
      intro j
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨?_, by linarith⟩
        by_contra h
        have := hmax (x j) (hxC j) (not_lt.1 h)
        linarith
      · rintro ⟨h1, h2⟩
        refine ⟨by linarith, ?_⟩
        have := hmax (x j - τ) (hxτC j) (by linarith)
        linarith
    have hcard : (Finset.univ.filter (fun i : Fin k => p < x i ∧ x i ≤ p + τ)).card = n := by
      rw [← htc]
      congr 1
      exact Finset.filter_congr (fun j _ => key j)
    have hpP : 0 ≤ p ∧ p + τ ≤ T ∧
        (Finset.univ.filter (fun i : Fin k => p < x i ∧ x i ≤ p + τ)).card = n :=
      ⟨hp0, by linarith, hcard⟩
    have hpC' := hpC
    rw [hC, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_image] at hpC'
    rcases hpC' with h | ⟨j, _, hj⟩ | ⟨j, _, hj⟩
    · subst h
      exact Or.inl hpP
    · subst hj
      exact Or.inr (Or.inl ⟨j, hpP⟩)
    · subst hj
      exact Or.inr (Or.inr ⟨j, hpP⟩)
  · rintro (h | ⟨j, h⟩ | ⟨j, h⟩)
    · obtain ⟨h1, h2, h3⟩ := h
      exact ⟨0, h1, h2, h3⟩
    · obtain ⟨h1, h2, h3⟩ := h
      exact ⟨x j - τ, h1, h2, h3⟩
    · obtain ⟨h1, h2, h3⟩ := h
      exact ⟨x j, h1, h2, h3⟩

lemma meas_slice (T τ : ℝ) (n k : ℕ) :
    MeasurableSet {x : Fin k → ℝ | window T τ n k x} := by
  have h : {x : Fin k → ℝ | window T τ n k x} =
      {x | Pw T τ n k (fun _ => 0) x} ∪
        ((⋃ j : Fin k, {x | Pw T τ n k (fun y => y j - τ) x}) ∪
          ⋃ j : Fin k, {x | Pw T τ n k (fun y => y j) x}) := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_iUnion]
    exact window_iff T τ n k x
  rw [h]
  refine (meas_Pw T τ n k _ measurable_const).union
    ((MeasurableSet.iUnion fun j => ?_).union (MeasurableSet.iUnion fun j => ?_))
  · exact meas_Pw T τ n k (fun y => y j - τ)
      ((measurable_pi_apply j).sub (measurable_const (a := τ)))
  · exact meas_Pw T τ n k _ (measurable_pi_apply j)

lemma meas_sigma_mk (k : ℕ) : Measurable (fun x : Fin k → ℝ => (⟨k, x⟩ : Config)) := by
  intro s hs
  exact (MeasurableSpace.measurableSet_iInf.1 hs) k

lemma meas_scan (T τ : ℝ) (n : ℕ) : MeasurableSet (scanEvent T τ n) := by
  refine MeasurableSpace.measurableSet_iInf.2 (fun k => ?_)
  exact meas_slice T τ n k

end OMA.S_mo_360554

theorem OMA.solution : type_of% @OMA.S_mo_360554.main := by
  intro r T τ n _ _
  have hm : MeasurableSet (OMA.S_mo_360554.scanEvent T τ n) :=
    OMA.S_mo_360554.meas_scan T τ n
  unfold OMA.S_mo_360554.scanMeasure
  rw [Measure.sum_apply _ hm]
  refine tsum_congr (fun k => ?_)
  rw [Measure.smul_apply, Measure.map_apply (OMA.S_mo_360554.meas_sigma_mk k) hm, smul_eq_mul]
  rfl
