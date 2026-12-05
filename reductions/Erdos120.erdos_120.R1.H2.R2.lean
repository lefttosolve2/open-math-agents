import OMAReductions.R_Erdos120_erdos_120_R1

/-!
# Erdős 120 and the number of translation centers at a fixed scale

For a compact set K and a pattern A, call b a center at scale s if s*A+b is contained in K.
It suffices to find a compact K of positive measure and finitely many nonzero multipliers
such that every nonzero s has a multiple in this family with only countably many centers.
The construction is needed only for very fast subsequences.

The measure-theoretic bridge below is unconditional. Every positive-measure compact K
contains a common positive core under a Cantor family of translations. A finite list of
nonzero rescalings of a further positive core can then be placed in the first core by
translation. Any copy in the final core would yield continuum many centers in K for every
one of the prescribed multiples of its scale.

The common-translate argument is an elementary special case of Eggleston's rectangle
theorem, applied to the relation x+y ∈ K. See S. Żeberski, arXiv:math/0204146.
For context on exceptional affine parameters see N. Kulkarni and N. Mora Cuéllar,
arXiv:2611.15734. The reduction below and its Lean proofs were written for this step.
-/

namespace OMA.R_Erdos120_erdos_120_R1_H2_R2

open Set Filter MeasureTheory Topology Erdos120
open scoped Pointwise ENNReal

/-- Arbitrarily small positive translations can retain any prescribed strict lower bound
on the measure of a compact set and its overlap with its translate. -/
private theorem small_shift {K : Set ℝ} (hK : IsCompact K) {v : ℝ≥0∞}
    (hv : v < volume K) {δ : ℝ} (hδ : 0 < δ) :
    ∃ t : ℝ, 0 < t ∧ t < δ ∧ v < volume ((-t +ᵥ K) ∩ K) := by
  have hz := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have negz : Tendsto (fun k : ℕ => -(1 / ((k : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using hz.neg
  have defect := negz.eventually <| eventually_nhds_zero_measure_vadd_sdiff_lt
    (μ := volume) hK hK.isClosed (tsub_pos_of_lt hv).ne'
  obtain ⟨k, hk, hkδ⟩ := (defect.and (hz.eventually_lt_const hδ)).exists
  let t : ℝ := 1 / ((k : ℝ) + 1)
  refine ⟨t, by dsimp [t]; positivity, hkδ, ?_⟩
  change volume ((-t +ᵥ K) \ K) < volume K - v at hk
  by_contra! hsmall
  have hvfin : v ≠ ⊤ := (hv.trans hK.measure_lt_top).ne
  have hsum := measure_sdiff_add_inter (μ := volume) (-t +ᵥ K) hK.measurableSet
  rw [measure_vadd] at hsum
  have hlt : volume K < volume K := calc
    volume K = _ := hsum.symm
    _ ≤ volume ((-t +ᵥ K) \ K) + v := add_le_add_right hsmall _
    _ < (volume K - v) + v := by simpa [add_comm] using ENNReal.add_lt_add_left hvfin hk
    _ = volume K := tsub_add_cancel_of_le hv.le
  exact hlt.false

/-- Both choices at stage n preserve membership in the preceding compact set. -/
private theorem finite_shifts {K : ℕ → Set ℝ} {t : ℕ → ℝ}
    (keep : ∀ n, K (n + 1) ⊆ K n)
    (shift : ∀ n x, x ∈ K (n + 1) → x + t n ∈ K n) :
    ∀ n (F : Finset ℕ), F ⊆ Finset.range n → ∀ x ∈ K n, x + ∑ i ∈ F, t i ∈ K 0 := by
  intro n
  induction n with
  | zero =>
    intro F hf x hx
    have hempty : F = ∅ := Finset.subset_empty.mp (by simpa using hf)
    simpa [hempty] using hx
  | succ n ih =>
    intro F hf x hx
    by_cases hn : n ∈ F
    · have hsub : F.erase n ⊆ Finset.range n := by
        intro i hi
        have h := Finset.mem_range.mp (hf (Finset.mem_of_mem_erase hi))
        have hne := Finset.ne_of_mem_erase hi
        exact Finset.mem_range.mpr (by omega)
      have hmem := ih (F.erase n) hsub (x + t n) (shift n x hx)
      rw [← Finset.sum_erase_add F t hn]
      simpa only [add_assoc, add_left_comm, add_comm] using hmem
    · apply ih F _ x (keep n hx)
      intro i hi
      have h := Finset.mem_range.mp (hf hi)
      have hne : i ≠ n := fun he => hn (he ▸ hi)
      exact Finset.mem_range.mpr (by omega)

/-- The closure of the finite subsums of a positive null sequence contains a continuous
injection of Cantor space. A fresh summand gives another point in each neighborhood. -/
private theorem cantor_in_subsums {t : ℕ → ℝ} (hp : ∀ n, 0 < t n)
    (ht : Tendsto t atTop (𝓝 0)) :
    ∃ f : (ℕ → Bool) → ℝ, range f ⊆ closure (range (fun F : Finset ℕ => ∑ i ∈ F, t i)) ∧
      Continuous f ∧ Function.Injective f := by
  let T := range (fun F : Finset ℕ => ∑ i ∈ F, t i)
  have denseSelf : Preperfect T := by
    apply preperfect_iff_nhds.mpr
    rintro _ ⟨F, rfl⟩ U hU
    obtain ⟨N, hN⟩ := F.exists_nat_subset_range
    have hlim : Tendsto (fun n => (∑ i ∈ F, t i) + t n) atTop (𝓝 (∑ i ∈ F, t i)) := by
      simpa using tendsto_const_nhds.add ht
    have hnear : ∀ᶠ n in atTop, (∑ i ∈ F, t i) + t n ∈ U := hlim hU
    obtain ⟨n, hmem, hn⟩ := (hnear.and (eventually_ge_atTop N)).exists
    have hnF : n ∉ F := fun hf => (Finset.mem_range.mp (hN hf)).not_ge hn
    refine ⟨_, ⟨hmem, ⟨insert n F, ?_⟩⟩, ?_⟩
    · simp [Finset.sum_insert hnF, add_comm]
    · have := hp n
      linarith
  exact denseSelf.perfect_closure.exists_nat_bool_injection (range_nonempty _).closure

/-- A single positive-measure set has a continuum of common translates in K.
The injection has compact image because Cantor space is compact. -/
theorem common_cantor_translates {K : Set ℝ} (hK : IsCompact K) {v : ℝ≥0∞}
    (hv : v < volume K) : ∃ E : Set ℝ, IsCompact E ∧ v ≤ volume E ∧
    ∃ f : (ℕ → Bool) → ℝ, Continuous f ∧ Function.Injective f ∧
      ∀ x ∈ E, ∀ q, x + f q ∈ K := by
  classical
  let S := {L : Set ℝ // IsCompact L ∧ v < volume L}
  have pick (n : ℕ) (L : S) : ∃ d : ℝ, 0 < d ∧ d < 1 / ((n : ℝ) + 1) ∧
      v < volume ((-d +ᵥ L.val) ∩ L.val) := small_shift L.property.1 L.property.2 (by positivity)
  choose d dpos dsmall dvol using pick
  let next (n : ℕ) (L : S) : S :=
    ⟨(-d n L +ᵥ L.val) ∩ L.val, (L.property.1.vadd _).inter_right L.property.1.isClosed, dvol n L⟩
  let L : ℕ → S := Nat.rec ⟨K, hK, hv⟩ next
  let t (n : ℕ) := d n (L n)
  have keep (n : ℕ) : (L (n+1)).val ⊆ (L n).val := inter_subset_right
  have shift (n : ℕ) (x : ℝ) (hx : x ∈ (L (n+1)).val) : x + t n ∈ (L n).val := by
    have h : x ∈ -t n +ᵥ (L n).val := hx.1
    have h' : -(-t n) + x ∈ (L n).val := mem_vadd_set_iff_neg_vadd_mem.mp h
    rw [neg_neg] at h'
    rw [add_comm x (t n)]
    exact h'
  have tlim : Tendsto t atTop (𝓝 0) := squeeze_zero (fun n => (dpos n (L n)).le)
    (fun n => (dsmall n (L n)).le) tendsto_one_div_add_atTop_nhds_zero_nat
  let E : Set ℝ := ⋂ n, (L n).val
  have hEclosed : IsClosed E := isClosed_iInter (fun n => (L n).property.1.isClosed)
  have hEcomp : IsCompact E := hK.of_isClosed_subset hEclosed (iInter_subset _ 0)
  have hlim := tendsto_measure_iInter_atTop (μ := volume)
    (fun n => (L n).property.1.measurableSet.nullMeasurableSet)
    (antitone_nat_of_succ_le keep) ⟨0, (hK.measure_lt_top (μ := volume)).ne⟩
  obtain ⟨f, hfrange, hcont, hinj⟩ := cantor_in_subsums (fun n => dpos n (L n)) tlim
  refine ⟨E, hEcomp, ge_of_tendsto' hlim (fun n => (L n).property.2.le), f, hcont, hinj, ?_⟩
  intro x hx q
  have hsub : range (fun F : Finset ℕ => ∑ i ∈ F, t i) ⊆ (fun y => x + y) ⁻¹' K := by
    rintro _ ⟨F, rfl⟩
    obtain ⟨n, hF⟩ := F.exists_nat_subset_range
    exact finite_shifts (K := fun j => (L j).val) (t := t) keep shift n F hF x (mem_iInter.mp hx n)
  exact (closure_minimal hsub (hK.isClosed.preimage (by fun_prop))) (hfrange (mem_range_self q))

/-- For two positive-measure sets, a translate of the second overlaps the first in
positive measure. Tonelli calculates the integral of the overlap over all translations. -/
private theorem positive_overlap {A B : Set ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (vA : 0 < volume A) (vB : 0 < volume B) :
    ∃ c : ℝ, 0 < volume (A ∩ (fun x => c + x) ⁻¹' B) := by
  let C := (fun z : ℝ × ℝ => (z.1 + z.2, z.2)) ⁻¹' (B ×ˢ A)
  have hC : MeasurableSet C := (hB.prod hA).preimage (by fun_prop)
  have positive : 0 < (volume.prod volume) C := by
    change 0 < (volume.prod volume) ((fun z : ℝ × ℝ => (z.1 + z.2, z.2)) ⁻¹' (B ×ˢ A))
    rw [(measurePreserving_add_prod volume volume).measure_preimage (hB.prod hA).nullMeasurableSet,
      Measure.prod_prod]
    exact ENNReal.mul_pos vB.ne' vA.ne'
  have slice (c : ℝ) : (Prod.mk c) ⁻¹' C = A ∩ (fun x => c + x) ⁻¹' B := by
    ext x
    exact and_comm
  by_contra! hn
  rw [Measure.prod_apply hC] at positive
  simp_rw [slice, fun c => nonpos_iff_eq_zero.mp (hn c)] at positive
  simp at positive

/-- Every finite family of specified nonzero dilations of a common positive core
can be translated independently into a given positive-measure set. -/
private theorem place_scales {E : Set ℝ} (hm : MeasurableSet E) (hpos : 0 < volume E)
    (R : Finset ℝ) (hnz : ∀ r ∈ R, r ≠ 0) :
    ∃ F : Set ℝ, MeasurableSet F ∧ 0 < volume F ∧
      ∀ r ∈ R, ∃ c : ℝ, ∀ x ∈ F, r * x + c ∈ E := by
  classical
  induction R using Finset.induction_on with
  | empty => exact ⟨E, hm, hpos, by simp⟩
  | @insert r R hr ih =>
    obtain ⟨A, hA, vA, place⟩ := ih (fun u hu => hnz u (Finset.mem_insert_of_mem hu))
    have hr0 := hnz r (Finset.mem_insert_self r R)
    let B := (fun x : ℝ => r*x) ⁻¹' E
    have hB : MeasurableSet B := hm.preimage (by fun_prop)
    have vB : 0 < volume B := by
      change 0 < volume ((fun x : ℝ => r*x) ⁻¹' E)
      rw [Real.volume_preimage_mul_left hr0]
      exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (abs_pos.mpr (inv_ne_zero hr0))).ne' hpos.ne'
    obtain ⟨b, hbig⟩ := positive_overlap hA hB vA vB
    refine ⟨_, hA.inter (hB.preimage (by fun_prop)), hbig, ?_⟩
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl | hu
    · refine ⟨u*b, fun x hx => ?_⟩
      have h : u * (b + x) ∈ E := hx.2
      have heq : u * x + u * b = u * (b + x) := by ring
      rwa [heq]
    · obtain ⟨c, hc⟩ := place u hu
      exact ⟨c, fun x hx => hc x hx.1⟩

/-- On very fast positive sequences, find a finite set of multipliers which cannot all
have uncountably many centers at any common nonzero scale. -/
def H1 : Prop :=
  ∀ b : ℕ → ℝ, (∀ n, 0 < b n) → b 0 < 1 / 2 →
    (∀ n, b (n + 1) < (b n)^2 / ((n : ℝ) + 2)) →
    ∃ K : Set ℝ, IsCompact K ∧ 0 < volume K ∧ ∃ R : Finset ℝ,
      (∀ r ∈ R, r ≠ 0) ∧ ∀ s : ℝ, s ≠ 0 → ∃ r ∈ R,
        {y : ℝ | ∀ n, (r*s) * b n + y ∈ K}.Countable

/-- A positive core whose prescribed dilations have a Cantor family of placements inside K. -/
def H2 : Prop :=
  ∀ K : Set ℝ, IsCompact K → 0 < volume K → ∀ R : Finset ℝ, (∀ r ∈ R, r ≠ 0) →
    ∃ F : Set ℝ, MeasurableSet F ∧ 0 < volume F ∧ ∀ r ∈ R,
      ∃ f : (ℕ → Bool) → ℝ, Continuous f ∧ Function.Injective f ∧
        ∀ x ∈ F, ∀ q, r*x + f q ∈ K

/-- The geometric hypothesis of this reduction holds for all compact K of positive measure. -/
theorem placements : H2 := by
  intro K hK hpos R hr
  obtain ⟨v, hv, hvK⟩ := exists_between hpos
  obtain ⟨E, hE, hvE, f, hcont, hinj, inside⟩ := common_cantor_translates hK hvK
  obtain ⟨F, hF, vF, fit⟩ := place_scales hE.measurableSet (hv.trans_le hvE) R hr
  refine ⟨F, hF, vF, ?_⟩
  intro r hR
  obtain ⟨c, hc⟩ := fit r hR
  refine ⟨fun q => c + f q, continuous_const.add hcont, (add_right_injective c).comp hinj, ?_⟩
  intro x hx q
  simpa only [add_assoc] using inside (r*x+c) (hc x hx) q

private theorem cantor_not_countable : ¬ Countable (ℕ → Bool) := by
  intro h
  obtain ⟨g, hg⟩ := exists_surjective_nat (ℕ → Bool)
  obtain ⟨n, hn⟩ := hg (fun j => !(g j j))
  have heq := congrFun hn n
  change g n n = !(g n n) at heq
  cases e : g n n <;> simp [e] at heq

/-- Countable center fibers on a finite obstruction to common rescaling suffice. -/
theorem avoidance_of_countable_centers (place : H2) {b : ℕ → ℝ} {K : Set ℝ}
    (hK : IsCompact K) (hvol : 0 < volume K) {R : Finset ℝ} (hr : ∀ r ∈ R, r ≠ 0)
    (hthin : ∀ s : ℝ, s ≠ 0 → ∃ r ∈ R, {y : ℝ | ∀ n, (r*s) * b n + y ∈ K}.Countable) :
    Erdos120For (range b) := by
  obtain ⟨F, hF, vF, hf⟩ := place K hK hvol R hr
  refine ⟨F, hF, vF, ?_⟩
  intro s d hs copy
  obtain ⟨r, hR, hcount⟩ := hthin s hs
  obtain ⟨f, _, hinj, hfit⟩ := hf r hR
  let g := fun q => r*d + f q
  have g_inj : Function.Injective g := (add_right_injective (r*d)).comp hinj
  have mem (q : ℕ → Bool) : ∀ n, (r*s) * b n + g q ∈ K := by
    intro n
    have h := hfit (s*b n+d) (copy ⟨_, mem_range_self n, rfl⟩) q
    have heq : (r*s) * b n + g q = r * (s*b n+d) + f q := by dsimp [g]; ring
    rwa [heq]
  apply cantor_not_countable
  apply countable_univ_iff.mp
  exact (hcount.preimage g_inj).mono (fun q _ => mem q)

/-- Positivity and convergence to zero allow an arbitrarily fast prescribed thinning. -/
private theorem fast_subsequence {a : ℕ → ℝ} (hp : ∀ n, 0 < a n)
    (hz : Tendsto a atTop (𝓝 0)) : ∃ k : ℕ → ℕ, StrictMono k ∧ a (k 0) < 1 / 2 ∧
    ∀ n, a (k (n + 1)) < (a (k n))^2 / ((n : ℝ) + 2) := by
  obtain ⟨i, hi⟩ := (hz.eventually_lt_const (by norm_num : (0:ℝ) < 1/2)).exists
  have pick (n j : ℕ) : ∃ l : ℕ, j < l ∧ a l < (a j)^2 / ((n : ℝ) + 2) := by
    have hpos : 0 < (a j)^2 / ((n : ℝ) + 2) := div_pos (sq_pos_of_pos (hp j)) (by positivity)
    exact ((eventually_gt_atTop j).and (hz.eventually_lt_const hpos)).exists
  choose next later smaller using pick
  let k : ℕ → ℕ := Nat.rec i next
  exact ⟨k, strictMono_nat_of_lt_succ (fun n => later n (k n)), hi, fun n => smaller n (k n)⟩

theorem main : H1 → H2 → OMA.R_Erdos120_erdos_120_R1.H2 := by
  intro centers place a _ hpos hlim _
  obtain ⟨k, _, hstart, hfast⟩ := fast_subsequence hpos hlim
  obtain ⟨K, hK, hv, R, hr, hthin⟩ := centers (a ∘ k) (fun n => hpos (k n)) hstart hfast
  apply OMA.R_Erdos120_erdos_120_R1.good_mono (range_comp_subset_range k a)
  exact avoidance_of_countable_centers place hK hv hr hthin

end OMA.R_Erdos120_erdos_120_R1_H2_R2
