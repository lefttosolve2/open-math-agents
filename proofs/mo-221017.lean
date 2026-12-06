import OMAStatements.S_mo_221017
import Mathlib

namespace OMA.X_mo_221017

open Finset

/-- Support reduction: a finite convex combination can be replaced by one with at most `k+1`
atoms, with the same `k` linear moments and an objective that is not larger. -/
theorem reduce {ι : Type} (k : ℕ) (A : ι → Fin k → ℝ) (c : ι → ℝ) :
    ∀ (n : ℕ) (t : Finset ι) (w : ι → ℝ), t.card = n → (∀ j ∈ t, 0 ≤ w j) → ∑ j ∈ t, w j = 1 →
      ∃ (t' : Finset ι) (w' : ι → ℝ), t' ⊆ t ∧ t'.card ≤ k + 1 ∧ (∀ j ∈ t', 0 ≤ w' j) ∧
        ∑ j ∈ t', w' j = 1 ∧ (∑ j ∈ t', w' j • A j = ∑ j ∈ t, w j • A j) ∧
        ∑ j ∈ t', w' j * c j ≤ ∑ j ∈ t, w j * c j := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro t w htn hw hsum
    by_cases hle : t.card ≤ k + 1
    · exact ⟨t, w, Subset.refl _, hle, hw, hsum, rfl, le_refl _⟩
    · by_cases hz : ∃ j0 ∈ t, w j0 = 0
      · obtain ⟨j0, hj0, hw0⟩ := hz
        have hcard : (t.erase j0).card < n := by
          rw [card_erase_of_mem hj0]
          have : 0 < t.card := card_pos.2 ⟨j0, hj0⟩
          omega
        obtain ⟨t', w', hsub, hc, hnn, hs1, hA, hcc⟩ := ih _ hcard (t.erase j0) w rfl
          (fun j hj => hw j (mem_of_mem_erase hj))
          (by rw [sum_erase _ hw0]; exact hsum)
        refine ⟨t', w', hsub.trans (erase_subset _ _), hc, hnn, hs1, ?_, ?_⟩
        · rw [hA, sum_erase]
          rw [hw0, zero_smul]
        · refine hcc.trans (le_of_eq ?_)
          rw [sum_erase]
          rw [hw0, zero_mul]
      · have hpos : ∀ j ∈ t, 0 < w j := by
          intro j hj
          rcases (hw j hj).lt_or_eq with h | h
          · exact h
          · exact absurd ⟨j, hj, h.symm⟩ hz
        -- a linear relation among the atoms
        have hnl : ¬ LinearIndependent ℝ (fun j : t => ((A j, (1 : ℝ)) : (Fin k → ℝ) × ℝ)) := by
          intro hli
          have h1 := hli.fintype_card_le_finrank
          have h2 : Module.finrank ℝ ((Fin k → ℝ) × ℝ) = k + 1 := by simp
          rw [h2, Fintype.card_coe] at h1
          exact hle h1
        obtain ⟨g, hg, i0, hi0⟩ := Fintype.not_linearIndependent_iff.1 hnl
        let d0 : ι → ℝ := fun j => if h : j ∈ t then g ⟨j, h⟩ else 0
        have hd0 : ∀ j : t, d0 j = g j := fun j => by
          simp only [d0, dif_pos j.2]
        have hsum0 : ∑ j ∈ t, d0 j • ((A j, (1 : ℝ)) : (Fin k → ℝ) × ℝ) = 0 := by
          rw [← sum_coe_sort t (fun j => d0 j • ((A j, (1 : ℝ)) : (Fin k → ℝ) × ℝ))]
          rw [← hg]
          exact sum_congr rfl fun j _ => by rw [hd0 j]
        have hA0 : ∑ j ∈ t, d0 j • A j = 0 := by
          have := congrArg Prod.fst hsum0
          simpa [Prod.fst_sum] using this
        have hS0 : ∑ j ∈ t, d0 j = 0 := by
          have := congrArg Prod.snd hsum0
          simpa [Prod.snd_sum] using this
        -- choose the sign
        obtain ⟨σ, hσ, hσc⟩ : ∃ σ : ℝ, σ ≠ 0 ∧ σ * ∑ j ∈ t, d0 j * c j ≤ 0 := by
          by_cases h : ∑ j ∈ t, d0 j * c j ≤ 0
          · exact ⟨1, one_ne_zero, by simpa using h⟩
          · exact ⟨-1, by norm_num, by linarith [not_le.1 h]⟩
        let d : ι → ℝ := fun j => σ * d0 j
        have hA : ∑ j ∈ t, d j • A j = 0 := by
          have : ∑ j ∈ t, d j • A j = σ • ∑ j ∈ t, d0 j • A j := by
            rw [smul_sum]
            exact sum_congr rfl fun j _ => by simp only [d, mul_smul]
          rw [this, hA0, smul_zero]
        have hS : ∑ j ∈ t, d j = 0 := by
          have : ∑ j ∈ t, d j = σ * ∑ j ∈ t, d0 j := by rw [mul_sum]
          rw [this, hS0, mul_zero]
        have hC : ∑ j ∈ t, d j * c j ≤ 0 := by
          have : ∑ j ∈ t, d j * c j = σ * ∑ j ∈ t, d0 j * c j := by
            rw [mul_sum]
            exact sum_congr rfl fun j _ => by simp only [d, mul_assoc]
          rw [this]; exact hσc
        have hdne : d i0 ≠ 0 := by
          simp only [d, hd0 i0]
          exact mul_ne_zero hσ hi0
        have hneg : ∃ j ∈ t, d j < 0 := by
          by_contra hcon
          have hnn : ∀ j ∈ t, 0 ≤ d j := fun j hj => not_lt.1 fun h => hcon ⟨j, hj, h⟩
          have := (sum_eq_zero_iff_of_nonneg hnn).1 hS i0 i0.2
          exact hdne this
        have hNe : (t.filter fun j => d j < 0).Nonempty := by
          obtain ⟨j, hj, hjd⟩ := hneg
          exact ⟨j, mem_filter.2 ⟨hj, hjd⟩⟩
        obtain ⟨j0, hj0, hmin⟩ := exists_min_image _ (fun j => w j / (-d j)) hNe
        rw [mem_filter] at hj0
        obtain ⟨hj0t, hj0d⟩ := hj0
        set ε : ℝ := w j0 / (-d j0) with hε
        have hεpos : 0 < ε := div_pos (hpos j0 hj0t) (by linarith)
        let w' : ι → ℝ := fun j => w j + ε * d j
        have hw'nn : ∀ j ∈ t, 0 ≤ w' j := by
          intro j hj
          by_cases hdj : d j < 0
          · have h1 := hmin j (mem_filter.2 ⟨hj, hdj⟩)
            have h2 : ε * (-d j) ≤ w j := by
              rw [← le_div_iff₀ (by linarith)]
              exact h1
            simp only [w']
            linarith
          · have h1 : 0 ≤ ε * d j := mul_nonneg hεpos.le (not_lt.1 hdj)
            simp only [w']
            linarith [hw j hj]
        have hw'0 : w' j0 = 0 := by
          have hne : d j0 ≠ 0 := hj0d.ne
          have h1 : ε * d j0 = -w j0 := by
            rw [hε, div_neg, neg_mul, div_mul_cancel₀ _ hne]
          simp only [w']
          linarith
        have hs1 : ∑ j ∈ t, w' j = 1 := by
          simp only [w', sum_add_distrib, ← mul_sum, hS, hsum]
          ring
        have hAA : ∑ j ∈ t, w' j • A j = ∑ j ∈ t, w j • A j := by
          have : ∑ j ∈ t, w' j • A j = ∑ j ∈ t, w j • A j + ε • ∑ j ∈ t, d j • A j := by
            rw [smul_sum, ← sum_add_distrib]
            exact sum_congr rfl fun j _ => by simp only [w', add_smul, mul_smul]
          rw [this, hA, smul_zero, add_zero]
        have hCC : ∑ j ∈ t, w' j * c j ≤ ∑ j ∈ t, w j * c j := by
          have : ∑ j ∈ t, w' j * c j = ∑ j ∈ t, w j * c j + ε * ∑ j ∈ t, d j * c j := by
            rw [mul_sum, ← sum_add_distrib]
            exact sum_congr rfl fun j _ => by simp only [w']; ring
          rw [this]
          nlinarith
        have hcard : (t.erase j0).card < n := by
          rw [card_erase_of_mem hj0t]
          have : 0 < t.card := card_pos.2 ⟨j0, hj0t⟩
          omega
        obtain ⟨t', w'', hsub, hc, hnn, hs1', hA', hcc⟩ := ih _ hcard (t.erase j0) w' rfl
          (fun j hj => hw'nn j (mem_of_mem_erase hj))
          (by rw [sum_erase _ hw'0]; exact hs1)
        refine ⟨t', w'', hsub.trans (erase_subset _ _), hc, hnn, hs1', ?_, ?_⟩
        · rw [hA', sum_erase, hAA]
          rw [hw'0, zero_smul]
        · refine hcc.trans ?_
          rw [sum_erase]
          · exact hCC
          · rw [hw'0, zero_mul]

/-- Re-index a combination with at most `k+1` atoms by `Fin (k+1)`. -/
theorem pad {ι X : Type} [Nonempty X] (k : ℕ) (t : Finset ι) (ht : t.card ≤ k + 1)
    (x : ι → X) (w : ι → ℝ) (hw : ∀ j ∈ t, 0 ≤ w j) :
    ∃ (x' : Fin (k + 1) → X) (w' : Fin (k + 1) → ℝ), (∀ j, 0 ≤ w' j) ∧
      ∀ φ : X → ℝ, ∑ j, w' j * φ (x' j) = ∑ i ∈ t, w i * φ (x i) := by
  classical
  obtain ⟨e⟩ : Nonempty (t ↪ Fin (k + 1)) :=
    Function.Embedding.nonempty_of_card_le (by simpa using ht)
  let x' : Fin (k + 1) → X := fun j =>
    if h : ∃ i : t, e i = j then x (h.choose : t) else Classical.arbitrary X
  let w' : Fin (k + 1) → ℝ := fun j =>
    if h : ∃ i : t, e i = j then w (h.choose : t) else 0
  have hch : ∀ i : t, ∀ h : ∃ i' : t, e i' = e i, h.choose = i := fun i h =>
    e.injective h.choose_spec
  refine ⟨x', w', ?_, ?_⟩
  · intro j
    by_cases h : ∃ i : t, e i = j
    · simp only [w', dif_pos h]
      exact hw _ (h.choose).2
    · simp only [w', dif_neg h]
      exact le_refl _
  · intro φ
    rw [← sum_coe_sort t (fun i => w i * φ (x i))]
    rw [← sum_subset (subset_univ (univ.map e))]
    · rw [sum_map]
      apply sum_congr rfl
      intro i _
      have h : ∃ i' : t, e i' = e i := ⟨i, rfl⟩
      simp only [w', x', dif_pos h, hch i h]
    · intro j _ hj
      have h : ¬ ∃ i : t, e i = j := by
        rintro ⟨i, rfl⟩
        exact hj (mem_map_of_mem e (mem_univ i))
      simp only [w', dif_neg h, zero_mul]

open MeasureTheory Filter Topology in
theorem core (X : Type) [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    (k : ℕ) (f : X → ℝ) (g : Fin k → X → ℝ) (hf : Continuous f) (hg : ∀ i, Continuous (g i))
    (hfeas : ∃ mu : Measure X, OMA.S_mo_221017.feasible X k g mu) :
    ∃ (x : Fin (k + 1) → X) (w : Fin (k + 1) → ℝ),
      (∀ j, 0 ≤ w j) ∧ Finset.univ.sum w = 1 ∧
      (∀ i : Fin k, Finset.univ.sum (fun j => w j * g i (x j)) ≤ 0) ∧
      ∀ mu : Measure X, OMA.S_mo_221017.feasible X k g mu →
        Finset.univ.sum (fun j => w j * f (x j)) ≤ integral mu f := by
  classical
  obtain ⟨mu0, hmu0P, hmu0⟩ := hfeas
  haveI : Nonempty X := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    have h1 : mu0 Set.univ = 1 := measure_univ
    rw [Set.eq_empty_of_isEmpty Set.univ, measure_empty] at h1
    exact zero_ne_one h1
  let Ψ1 : (Fin (k + 1) → X) × (Fin (k + 1) → ℝ) → (Fin k → ℝ) :=
    fun q i => ∑ j, q.2 j * g i (q.1 j)
  let Ψ2 : (Fin (k + 1) → X) × (Fin (k + 1) → ℝ) → ℝ := fun q => ∑ j, q.2 j * f (q.1 j)
  have hΨ1 : Continuous Ψ1 := by
    apply continuous_pi
    intro i
    apply continuous_finsetSum
    intro j _
    exact ((continuous_apply j).comp continuous_snd).mul
      ((hg i).comp ((continuous_apply j).comp continuous_fst))
  have hΨ2 : Continuous Ψ2 := by
    apply continuous_finsetSum
    intro j _
    exact ((continuous_apply j).comp continuous_snd).mul
      (hf.comp ((continuous_apply j).comp continuous_fst))
  let Q0 : Set ((Fin (k + 1) → X) × (Fin (k + 1) → ℝ)) :=
    Set.univ ×ˢ stdSimplex ℝ (Fin (k + 1))
  have hQ0 : IsCompact Q0 := isCompact_univ.prod (isCompact_stdSimplex ℝ (Fin (k + 1)))
  -- finite combinations are dominated by combinations of k+1 atoms
  have stepA : ∀ (ι : Type) (t : Finset ι) (w : ι → ℝ) (x : ι → X), (∀ j ∈ t, 0 ≤ w j) →
      ∑ j ∈ t, w j = 1 → ∃ q ∈ Q0, (∀ i, Ψ1 q i = ∑ j ∈ t, w j * g i (x j)) ∧
        Ψ2 q ≤ ∑ j ∈ t, w j * f (x j) := by
    intro ι t w x hw hsum
    obtain ⟨t', w', -, hc, hnn, hs1, hA, hcc⟩ :=
      reduce k (fun j i => g i (x j)) (fun j => f (x j)) t.card t w rfl hw hsum
    obtain ⟨x'', w'', hnn'', hφ⟩ := pad k t' hc x w' hnn
    refine ⟨(x'', w''), ⟨Set.mem_univ _, hnn'', ?_⟩, ?_, ?_⟩
    · have := hφ (fun _ => 1)
      simpa [hs1] using this
    · intro i
      have h1 := hφ (g i)
      have h2 := congrFun hA i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h2
      show ∑ j, w'' j * g i (x'' j) = _
      rw [h1, h2]
    · have h1 := hφ f
      show ∑ j, w'' j * f (x'' j) ≤ _
      rw [h1]
      exact hcc
  let Φ : X → (Fin k → ℝ) × ℝ := fun x => ((fun i => g i x), f x)
  have hΦ : Continuous Φ := (continuous_pi fun i => hg i).prodMk hf
  let U : Set ((Fin k → ℝ) × ℝ) := {z | ∃ q ∈ Q0, Ψ1 q = z.1 ∧ Ψ2 q ≤ z.2}
  have hUc : IsClosed U := by
    apply IsSeqClosed.isClosed
    intro zs z hzs hlim
    choose qs hqs hq1 hq2 using hzs
    obtain ⟨a, ha, φ, hφ, hφlim⟩ := hQ0.tendsto_subseq hqs
    have hz1 : Tendsto (fun n => (zs (φ n)).1) atTop (𝓝 z.1) :=
      (continuous_fst.tendsto z).comp (hlim.comp hφ.tendsto_atTop)
    have hz2 : Tendsto (fun n => (zs (φ n)).2) atTop (𝓝 z.2) :=
      (continuous_snd.tendsto z).comp (hlim.comp hφ.tendsto_atTop)
    have ha1 : Tendsto (fun n => Ψ1 (qs (φ n))) atTop (𝓝 (Ψ1 a)) :=
      (hΨ1.tendsto a).comp hφlim
    have ha2 : Tendsto (fun n => Ψ2 (qs (φ n))) atTop (𝓝 (Ψ2 a)) :=
      (hΨ2.tendsto a).comp hφlim
    refine ⟨a, ha, ?_, ?_⟩
    · have : (fun n => Ψ1 (qs (φ n))) = fun n => (zs (φ n)).1 := funext fun n => hq1 (φ n)
      rw [this] at ha1
      exact tendsto_nhds_unique ha1 hz1
    · exact le_of_tendsto_of_tendsto' ha2 hz2 fun n => hq2 (φ n)
  have hconv : convexHull ℝ (Set.range Φ) ⊆ U := by
    intro z hz
    rw [_root_.convexHull_eq] at hz
    obtain ⟨ι, t, w, y, hw0, hw1, hy, rfl⟩ := hz
    let x : ι → X := fun i => if h : i ∈ t then (hy i h).choose else Classical.arbitrary X
    have hx : ∀ i ∈ t, Φ (x i) = y i := by
      intro i hi
      simp only [x, dif_pos hi]
      exact (hy i hi).choose_spec
    obtain ⟨q, hq, hq1, hq2⟩ := stepA ι t w x hw0 hw1
    have hcm : t.centerMass w y = ∑ i ∈ t, w i • Φ (x i) := by
      rw [Finset.centerMass_eq_of_sum_1 _ _ hw1]
      exact Finset.sum_congr rfl fun i hi => by rw [hx i hi]
    refine ⟨q, hq, ?_, ?_⟩
    · rw [hcm]
      funext i
      rw [hq1 i, Prod.fst_sum, Finset.sum_apply]
      exact Finset.sum_congr rfl fun j _ => by simp [Φ]
    · rw [hcm, Prod.snd_sum]
      refine hq2.trans (le_of_eq ?_)
      exact Finset.sum_congr rfl fun j _ => by simp [Φ]
  have hclos : closure (convexHull ℝ (Set.range Φ)) ⊆ U := closure_minimal hconv hUc
  -- moments of feasible measures
  have stepC : ∀ mu : Measure X, IsProbabilityMeasure mu →
      ∃ q ∈ Q0, (∀ i, Ψ1 q i = integral mu (g i)) ∧ Ψ2 q ≤ integral mu f := by
    intro mu hmu
    have hint : Integrable Φ mu :=
      hΦ.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace Φ)
    have hmem : ∫ x, Φ x ∂mu ∈ closure (convexHull ℝ (Set.range Φ)) :=
      Convex.integral_mem (convex_convexHull ℝ _).closure isClosed_closure
        (ae_of_all _ fun x => subset_closure (subset_convexHull ℝ _ (Set.mem_range_self x))) hint
    obtain ⟨q, hq, hq1, hq2⟩ := hclos hmem
    refine ⟨q, hq, ?_, ?_⟩
    · intro i
      rw [hq1, fst_integral hint]
      have hgi : ∀ i, Integrable (fun x => g i x) mu := fun i =>
        (hg i).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      exact eval_integral (f := fun x i => g i x) hgi i
    · rw [snd_integral hint] at hq2
      exact hq2
  -- minimize over feasible configurations
  let Qf : Set ((Fin (k + 1) → X) × (Fin (k + 1) → ℝ)) := Q0 ∩ {q | ∀ i, Ψ1 q i ≤ 0}
  have hQf : IsCompact Qf := by
    apply hQ0.inter_right
    have : {q : (Fin (k + 1) → X) × (Fin (k + 1) → ℝ) | ∀ i, Ψ1 q i ≤ 0}
        = ⋂ i, {q | Ψ1 q i ≤ 0} := by
      ext q; simp
    rw [this]
    exact isClosed_iInter fun i => isClosed_le ((continuous_apply i).comp hΨ1) continuous_const
  have hQfne : Qf.Nonempty := by
    obtain ⟨q, hq, hq1, -⟩ := stepC mu0 hmu0P
    exact ⟨q, hq, fun i => by rw [hq1 i]; exact hmu0 i⟩
  obtain ⟨qm, hqm, hmin⟩ := hQf.exists_isMinOn hQfne hΨ2.continuousOn
  refine ⟨qm.1, qm.2, hqm.1.2.1, hqm.1.2.2, fun i => hqm.2 i, ?_⟩
  rintro mu ⟨hmuP, hmu⟩
  obtain ⟨q, hq, hq1, hq2⟩ := stepC mu hmuP
  have hqf : q ∈ Qf := ⟨hq, fun i => by rw [hq1 i]; exact hmu i⟩
  exact (hmin hqf).trans hq2

end OMA.X_mo_221017

theorem OMA.solution : type_of% @OMA.S_mo_221017.main := by
  intro X _ _ _ _ k f g hf hg hfeas
  exact OMA.X_mo_221017.core X k f g hf hg hfeas
