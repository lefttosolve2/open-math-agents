import OMAStatements.S_mo_107177
import Mathlib.Probability.StrongLaw
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Instances.Nat

/-! Probability infrastructure simplified using Mathlib; the original
counterexample and strong-law argument are due to @Git-Tim1 (PR #11318). -/

open MeasureTheory Filter ProbabilityTheory Finset OMA.S_mo_107177
open scoped Topology ENNReal

namespace M10

abbrev V : Type := ℕ × ℝ

/-- The class of subsets of `ℕ × ℝ` with finite horizontal slices. -/
def C : Set (Set V) :=
  {A | ∀ k : ℕ, {r : ℝ | (k, r) ∈ A}.Finite}

lemma cmC {A : Set V} (hA : A ∈ C) : A.Countable := by
  have hEq : A = ⋃ k : ℕ, (Prod.mk k) '' {r : ℝ | (k, r) ∈ A} := by
    ext ⟨k, r⟩
    simp
  rw [hEq]
  exact Set.countable_iUnion fun k => ((hA k).countable).image (Prod.mk k)

lemma msmC {A : Set V} (hA : A ∈ C) : MeasurableSet A :=
  (cmC hA).measurableSet

lemma peocz {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {E : Set Ω} (hE : MeasurableSet E)
    (hEc : P Eᶜ = 0) : P E = 1 := by
  exact (prob_compl_eq_zero_iff hE).mp hEc

lemma pczo {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {E : Set Ω} (hE : MeasurableSet E)
    (hE1 : P E = 1) : P Eᶜ = 0 := by
  exact (prob_compl_eq_zero_iff hE).mpr hE1

lemma pie1 {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {E F : Set Ω}
    (hE : MeasurableSet E) (hF : MeasurableSet F) (hE1 : P E = 1) (hF1 : P F = 1) :
    P (E ∩ F) = 1 := by
  exact (mem_ae_iff_prob_eq_one (hE.inter hF)).mp
    (Filter.inter_mem ((mem_ae_iff_prob_eq_one hE).mpr hE1)
      ((mem_ae_iff_prob_eq_one hF).mpr hF1))

lemma mrfs {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ : Measure α) [IsFiniteMeasure μ] (F : Finset α) :
    μ.real (F : Set α) = ∑ a ∈ F, μ.real {a} := by
  exact (sum_measureReal_singleton (μ := μ) F).symm

lemma cAt (μ : Measure V) [IsProbabilityMeasure μ] :
    {v : V | μ {v} ≠ 0}.Countable := by
  simpa only [pos_iff_ne_zero] using
    (Measure.countable_meas_pos_of_disjoint_iUnion (μ := μ)
      (fun v : V => measurableSet_singleton v)
      (fun _ _ h => Set.disjoint_singleton.mpr h))

lemma eesi {α : Type*} (x : ℕ → α) (A : Set α) (n : ℕ) :
    empirical x A n =
      (∑ k ∈ range n, A.indicator (fun _ => (1 : ℝ)) (x k)) / (n : ℝ) := by
  classical
  unfold empirical
  congr 1
  simp only [Set.indicator_apply, sum_boole]

lemma mEmp {α : Type*} [MeasurableSpace α] {A : Set α}
    (hA : MeasurableSet A) (n : ℕ) :
    Measurable (fun x : ℕ → α => empirical x A n) := by
  have hEq : (fun x : ℕ → α => empirical x A n) =
      fun x => (∑ k ∈ range n, A.indicator (fun _ => (1 : ℝ)) (x k)) / (n : ℝ) := by
    ext x
    exact eesi x A n
  rw [hEq]
  refine Measurable.div_const ?_ _
  refine measurable_sum _ fun k _ => ?_
  exact (measurable_const.indicator hA).comp (measurable_pi_apply k)

lemma eNn {α : Type*} (x : ℕ → α) (A : Set α) (n : ℕ) :
    0 ≤ empirical x A n := by
  unfold empirical
  positivity

lemma eMn {α : Type*} (x : ℕ → α) {A B : Set α} (hAB : A ⊆ B) (n : ℕ) :
    empirical x A n ≤ empirical x B n := by
  classical
  unfold empirical
  gcongr

lemma eEm {α : Type*} (x : ℕ → α) (n : ℕ) :
    empirical x ∅ n = 0 := by
  unfold empirical
  simp

lemma eud {α : Type*} (x : ℕ → α) {A B : Set α}
    (hAB : Disjoint A B) (n : ℕ) :
    empirical x (A ∪ B) n =
      empirical x A n + empirical x B n := by
  rw [eesi, eesi, eesi,
    ← add_div, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  exact congrFun (Set.indicator_union_of_disjoint hAB _) (x k)

lemma efes {α : Type*} (x : ℕ → α) (F : Finset α) (n : ℕ) :
    empirical x (F : Set α) n = ∑ a ∈ F, empirical x {a} n := by
  classical
  induction F using Finset.induction_on with
  | empty => simp [eEm]
  | insert a s ha ih =>
    rw [coe_insert, Set.insert_eq,
      eud x (Set.disjoint_singleton_left.mpr (by simpa using ha)),
      ih, sum_insert ha]

lemma elcdnr {α : Type*} (x : ℕ → α) (F : Finset α)
    (hno : ∀ i j, i < j → x i = x j → x i ∉ (F : Set α)) (n : ℕ) :
    empirical x (F : Set α) n ≤ (F.card : ℝ) / (n : ℝ) := by
  classical
  unfold empirical
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
  exact_mod_cast show (((range n).filter (fun k => x k ∈ (F : Set α))).card) ≤ F.card by
    set s := (range n).filter (fun k => x k ∈ (F : Set α))
    have hinj : Set.InjOn x (s : Set ℕ) := by
      intro i hi j hj hij
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · exact absurd (mem_filter.mp hi).2 (hno i j hlt hij)
      · rfl
      · exact absurd (mem_filter.mp hj).2 (hno j i hgt hij.symm)
    have hsub : s.image x ⊆ F := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨k, hk, rfl⟩
      exact mem_coe.mp (mem_filter.mp hk).2
    calc
      s.card = (s.image x).card := (card_image_of_injOn hinj).symm
      _ ≤ F.card := Finset.card_le_card hsub

lemma eeofm {α : Type*} (x : ℕ → α) (A : Set α) {n : ℕ}
    (hn : 1 ≤ n) (hmem : ∀ k < n, x k ∈ A) :
    empirical x A n = 1 := by
  classical
  unfold empirical
  have hfilt : (range n).filter (fun k => x k ∈ A) = range n := by
    ext k
    simp only [mem_filter, mem_range, and_iff_left_iff_imp]
    exact hmem k
  rw [hfilt, card_range]
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  exact div_self hn0

/-- The SLLN event for a single measurable set has full product measure. -/
def sEv (μ : Measure V) (A : Set V) : Set (ℕ → V) :=
  {x : ℕ → V | Tendsto (empirical x A) atTop (𝓝 (μ.real A))}

lemma mssE (μ : Measure V) {A : Set V} (hA : MeasurableSet A) :
    MeasurableSet (sEv μ A) :=
  measurableSet_tendsto (𝓝 (μ.real A)) (mEmp hA)

lemma psE (μ : Measure V) [IsProbabilityMeasure μ] {A : Set V}
    (hA : MeasurableSet A) :
    (Measure.infinitePi (fun _ : ℕ => μ)) (sEv μ A) = 1 := by
  let P : Measure (ℕ → V) := Measure.infinitePi (fun _ : ℕ => μ)
  let f : V → ℝ := A.indicator (fun _ => (1 : ℝ))
  have hf : Measurable f := measurable_const.indicator hA
  let X : ℕ → (ℕ → V) → ℝ := fun k x => f (x k)
  have hXmeas : ∀ k, Measurable (X k) := fun k => hf.comp (measurable_pi_apply k)
  have hint : Integrable (X 0) P := by
    refine Integrable.of_bound (hXmeas 0).aestronglyMeasurable 1 (ae_of_all P fun x => ?_)
    show ‖A.indicator (fun _ => (1 : ℝ)) (x 0)‖ ≤ 1
    by_cases hx : x 0 ∈ A <;> simp [hx]
  have hindep : Pairwise (Function.onFun (· ⟂ᵢ[P] ·) X) := by
    have hi : iIndepFun X P := iIndepFun_infinitePi (P := fun _ : ℕ => μ) (fun _ => hf)
    exact fun i j hij => hi.indepFun hij
  have hmap : ∀ k, P.map (X k) = μ.map f := fun k => by
    change P.map (f ∘ fun x : ℕ → V => x k) = μ.map f
    rw [← Measure.map_map hf (measurable_pi_apply k), Measure.infinitePi_map_eval]
  have hident : ∀ k, IdentDistrib (X k) (X 0) P P := fun k =>
    { aemeasurable_fst := (hXmeas k).aemeasurable
      aemeasurable_snd := (hXmeas 0).aemeasurable
      map_eq := by rw [hmap k, hmap 0] }
  have hmean : ∫ x, X 0 x ∂P = μ.real A := by
    change ∫ x, f (x 0) ∂P = μ.real A
    rw [← integral_map (measurable_pi_apply 0).aemeasurable hf.aestronglyMeasurable,
      Measure.infinitePi_map_eval]
    change ∫ v, A.indicator (fun _ => (1 : ℝ)) v ∂μ = μ.real A
    rw [integral_indicator hA, setIntegral_const, smul_eq_mul, mul_one]
  have hae := ProbabilityTheory.strong_law_ae_real X hint hindep hident
  rw [hmean] at hae
  have hcompl : P (sEv μ A)ᶜ = 0 := by
    have hEq : (sEv μ A)ᶜ =
        {x : ℕ → V | ¬ Tendsto (fun n => (∑ k ∈ range n, X k x) / (n : ℝ))
          atTop (𝓝 (μ.real A))} := by
      ext x
      simp only [Set.mem_compl_iff, sEv, Set.mem_ofPred_eq]
      refine not_congr (tendsto_congr fun n => ?_)
      exact eesi x A n
    rw [hEq]
    exact ae_iff.mp hae
  exact peocz P (mssE μ hA) hcompl

/-- The event that no non-atom of `μ` appears twice in the sample sequence. -/
def nrE (μ : Measure V) : Set (ℕ → V) :=
  ⋂ (i : ℕ) (j : ℕ) (_ : i < j), {x : ℕ → V | x i = x j → μ {x i} ≠ 0}

lemma msnr (μ : Measure V) [IsProbabilityMeasure μ] :
    MeasurableSet (nrE μ) := by
  let S : Set V := {v : V | μ {v} ≠ 0}
  have hS : MeasurableSet S := (cAt μ).measurableSet
  let D : Set (V × V) := Set.diagonal V ∩ (Sᶜ ×ˢ Set.univ)
  have hD : MeasurableSet D := isClosed_diagonal.measurableSet.inter (hS.compl.prod .univ)
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => ?_
  have hEq : {x : ℕ → V | x i = x j → μ {x i} ≠ 0} =
      ((fun x : ℕ → V => (x i, x j)) ⁻¹' D)ᶜ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_preimage, D, Set.mem_inter_iff,
      Set.mem_diagonal_iff, Set.mem_prod, Set.mem_univ, and_true, S]
    tauto
  rw [hEq]
  exact (hD.preimage ((measurable_pi_apply i).prodMk (measurable_pi_apply j))).compl

lemma pnrE (μ : Measure V) [IsProbabilityMeasure μ] :
    (Measure.infinitePi (fun _ : ℕ => μ)) (nrE μ) = 1 := by
  let P : Measure (ℕ → V) := Measure.infinitePi (fun _ : ℕ => μ)
  let S : Set V := {v : V | μ {v} ≠ 0}
  have hS : MeasurableSet S := (cAt μ).measurableSet
  let D : Set (V × V) := Set.diagonal V ∩ (Sᶜ ×ˢ Set.univ)
  have hD : MeasurableSet D := isClosed_diagonal.measurableSet.inter (hS.compl.prod .univ)
  have hprod0 : (μ.prod μ) D = 0 := by
    rw [Measure.prod_apply hD]
    have hslice : ∀ u : V, μ (Prod.mk u ⁻¹' D) = 0 := fun u => by
      by_cases hu : μ {u} = 0
      · have hsub : Prod.mk u ⁻¹' D ⊆ {u} := by
          intro v hv
          simp only [Set.mem_preimage, D, Set.mem_inter_iff, Set.mem_diagonal_iff] at hv
          exact hv.1.symm
        exact le_antisymm ((measure_mono hsub).trans_eq hu) zero_le
      · have hemp : Prod.mk u ⁻¹' D = ∅ := by
          ext v
          simp [D, S, hu]
        rw [hemp, measure_empty]
    simp [hslice]
  refine peocz P (msnr μ) ?_
  rw [nrE, Set.compl_iInter]
  refine measure_iUnion_null fun i => ?_
  rw [Set.compl_iInter]
  refine measure_iUnion_null fun j => ?_
  rw [Set.compl_iInter]
  refine measure_iUnion_null fun hij => ?_
  have hEq : ({x : ℕ → V | x i = x j → μ {x i} ≠ 0})ᶜ =
      (fun x : ℕ → V => (x i, x j)) ⁻¹' D := by
    ext x
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_preimage, D, Set.mem_inter_iff,
      Set.mem_diagonal_iff, Set.mem_prod, Set.mem_univ, and_true, S]
    tauto
  rw [hEq, ← Measure.map_apply ((measurable_pi_apply i).prodMk (measurable_pi_apply j)) hD,
    Measure.infinitePi_map_eval_prod (ne_of_lt hij)]
  exact hprod0

def tSt (M : ℕ) : Set V :=
  {p : V | M ≤ p.1}

lemma mstS (M : ℕ) : MeasurableSet (tSt M) :=
  measurable_fst measurableSet_Ici

lemma tmrt (μ : Measure V) [IsProbabilityMeasure μ] :
    Tendsto (fun M : ℕ => μ.real (tSt M)) atTop (𝓝 0) := by
  have hanti : Antitone tSt := fun m n hmn p hp => le_trans hmn hp
  have hinter : ⋂ M : ℕ, tSt M = ∅ := by
    ext ⟨k, r⟩
    simp only [Set.mem_iInter, tSt, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
      not_forall]
    exact ⟨k + 1, by omega⟩
  have hμ : Tendsto (fun M : ℕ => μ (tSt M)) atTop (𝓝 0) := by
    have h := tendsto_measure_iInter_atTop (μ := μ)
      (fun M => (mstS M).nullMeasurableSet) hanti ⟨0, measure_ne_top μ _⟩
    rwa [hinter, measure_empty] at h
  simpa [Measure.real, Function.comp_def] using
    (ENNReal.tendsto_toReal (by simp : (0 : ℝ≥0∞) ≠ ⊤)).comp hμ

lemma teof (μ : Measure V) [IsProbabilityMeasure μ]
    {x : ℕ → V}
    (hatom : ∀ a : V, μ {a} ≠ 0 → x ∈ sEv μ {a})
    (hno : x ∈ nrE μ)
    (F : Finset V) :
    Tendsto (empirical x (F : Set V)) atTop (𝓝 (μ.real (F : Set V))) := by
  classical
  let Fatom : Finset V := F.filter (fun v => μ {v} ≠ 0)
  let Fnon : Finset V := F.filter (fun v => μ {v} = 0)
  have hdisj : Disjoint (Fatom : Set V) (Fnon : Set V) := by
    rw [Set.disjoint_left]
    intro v hv1 hv2
    simp only [mem_coe, Fatom, Fnon, mem_filter] at hv1 hv2
    exact hv1.2 hv2.2
  have hunion : (F : Set V) = (Fatom : Set V) ∪ (Fnon : Set V) := by
    ext v
    simp only [mem_coe, Set.mem_union, Fatom, Fnon, mem_filter]
    by_cases hv : μ {v} = 0 <;> tauto
  have hatom_lim :
      Tendsto (empirical x (Fatom : Set V)) atTop (𝓝 (μ.real (Fatom : Set V))) := by
    have h1 : empirical x (Fatom : Set V) =
        fun n => ∑ a ∈ Fatom, empirical x {a} n := by
      ext n
      exact efes x Fatom n
    rw [h1, mrfs]
    refine tendsto_finsetSum Fatom fun a ha => ?_
    exact hatom a (mem_filter.mp ha).2
  have hnon_meas : μ.real (Fnon : Set V) = 0 := by
    rw [mrfs]
    refine sum_eq_zero fun a ha => ?_
    have ha0 : μ {a} = 0 := (mem_filter.mp ha).2
    simp [Measure.real, ha0]
  have hnon_lim :
      Tendsto (empirical x (Fnon : Set V)) atTop (𝓝 (μ.real (Fnon : Set V))) := by
    rw [hnon_meas]
    have hupper : Tendsto (fun n : ℕ => (Fnon.card : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    refine squeeze_zero (fun n => eNn x _ n) (fun n => ?_) hupper
    refine elcdnr x Fnon (fun i j hij hEq hmem => ?_) n
    have hmem' := mem_filter.mp (mem_coe.mp hmem)
    have hne : μ {x i} ≠ 0 := by
      have h1 := Set.mem_iInter.mp hno i
      have h2 := Set.mem_iInter.mp h1 j
      have h3 := Set.mem_iInter.mp h2 hij
      exact h3 hEq
    exact hne hmem'.2
  have hEqFun : empirical x (F : Set V) =
      fun n => empirical x (Fatom : Set V) n +
        empirical x (Fnon : Set V) n := by
    ext n
    rw [hunion, eud x hdisj]
  rw [hEqFun, hunion, measureReal_union hdisj Fnon.finite_toSet.measurableSet]
  exact hatom_lim.add hnon_lim

lemma sslC : simultaneousStrongLaw C := by
  intro μ hμ
  let P : Measure (ℕ → V) := Measure.infinitePi (fun _ : ℕ => μ)
  let S : Set V := {v : V | μ {v} ≠ 0}
  let E1 : Set (ℕ → V) := ⋂ a ∈ S, sEv μ {a}
  let E2 : Set (ℕ → V) := nrE μ
  let E3 : Set (ℕ → V) := ⋂ M : ℕ, sEv μ (tSt M)
  have hE1m : MeasurableSet E1 :=
    MeasurableSet.biInter (cAt μ) fun a _ =>
      mssE μ (measurableSet_singleton a)
  have hE2m : MeasurableSet E2 := msnr μ
  have hE3m : MeasurableSet E3 :=
    MeasurableSet.iInter fun M => mssE μ (mstS M)
  have hE1p : P E1 = 1 := by
    refine peocz P hE1m ?_
    have hc : E1ᶜ = ⋃ a ∈ S, (sEv μ {a})ᶜ := by
      ext x
      simp [E1]
    rw [hc]
    exact (measure_biUnion_null_iff (cAt μ)).mpr fun a _ =>
      pczo P (mssE μ (measurableSet_singleton a))
        (psE μ (measurableSet_singleton a))
  have hE2p : P E2 = 1 := pnrE μ
  have hE3p : P E3 = 1 := by
    refine peocz P hE3m ?_
    rw [Set.compl_iInter]
    exact measure_iUnion_null fun M =>
      pczo P (mssE μ (mstS M))
        (psE μ (mstS M))
  refine ⟨E1 ∩ E2 ∩ E3, (hE1m.inter hE2m).inter hE3m,
    pie1 P (hE1m.inter hE2m) hE3m (pie1 P hE1m hE2m hE1p hE2p) hE3p, ?_⟩
  rintro x ⟨⟨hx1, hx2⟩, hx3⟩ A hA
  rw [Metric.tendsto_atTop]
  intro ε hε
  have htail0 := Metric.tendsto_atTop.mp (tmrt μ) (ε / 4) (by linarith)
  obtain ⟨M, hM⟩ := htail0
  have hμtail : μ.real (tSt M) < ε / 4 := by
    have h0 := hM M le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at h0
    exact h0
  let Ahead : Set V := A \ tSt M
  let Atail : Set V := A ∩ tSt M
  have hAhead_fin : Ahead.Finite := by
    have hsub : Ahead ⊆ ⋃ k ∈ range M, (Prod.mk k) '' {r : ℝ | (k, r) ∈ A} := by
      intro ⟨k, r⟩ hkr
      simp only [Ahead, Set.mem_sdiff, tSt, Set.mem_ofPred_eq, not_le] at hkr
      exact Set.mem_biUnion (mem_range.mpr hkr.2) ⟨r, hkr.1, rfl⟩
    exact (Set.Finite.biUnion (finite_toSet (range M)) fun k _ =>
      (hA k).image (Prod.mk k)).subset hsub
  let F : Finset V := hAhead_fin.toFinset
  have hFcoe : (F : Set V) = Ahead := Set.Finite.coe_toFinset hAhead_fin
  have hhatom : ∀ a : V, μ {a} ≠ 0 → x ∈ sEv μ {a} := fun a ha => by
    have h := Set.mem_iInter.mp hx1 a
    exact Set.mem_iInter.mp h ha
  have hhead_lim : Tendsto (empirical x Ahead) atTop (𝓝 (μ.real Ahead)) := by
    rw [← hFcoe]
    exact teof μ hhatom hx2 F
  obtain ⟨N1, hN1⟩ := Metric.tendsto_atTop.mp hhead_lim (ε / 4) (by linarith)
  have htail_lim : Tendsto (empirical x (tSt M)) atTop
      (𝓝 (μ.real (tSt M))) := Set.mem_iInter.mp hx3 M
  obtain ⟨N2, hN2⟩ := Metric.tendsto_atTop.mp htail_lim (ε / 4) (by linarith)
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have hdisj : Disjoint Ahead Atail := Set.disjoint_left.mpr fun _ hp1 hp2 => hp1.2 hp2.2
  have hunion : A = Ahead ∪ Atail := (Set.sdiff_union_inter A (tSt M)).symm
  have hAtail_meas : MeasurableSet Atail :=
    (msmC hA).inter (mstS M)
  have hemp_add : empirical x A n =
      empirical x Ahead n + empirical x Atail n := by
    conv_lhs => rw [hunion]
    exact eud x hdisj n
  have hμ_add : μ.real A = μ.real Ahead + μ.real Atail := by
    conv_lhs => rw [hunion]
    exact measureReal_union hdisj hAtail_meas
  have h1 : |empirical x Ahead n - μ.real Ahead| < ε / 4 := by
    simpa [Real.dist_eq] using hN1 n (le_trans (le_max_left _ _) hn)
  have h2 : |empirical x (tSt M) n - μ.real (tSt M)| < ε / 4 := by
    simpa [Real.dist_eq] using hN2 n (le_trans (le_max_right _ _) hn)
  have h2' : empirical x (tSt M) n < ε / 2 := by
    have := (abs_lt.mp h2).2
    linarith
  have h3 : empirical x Atail n ≤ empirical x (tSt M) n :=
    eMn x Set.inter_subset_right n
  have h3' : 0 ≤ empirical x Atail n := eNn x Atail n
  have h4 : μ.real Atail ≤ μ.real (tSt M) := measureReal_mono Set.inter_subset_right
  have h4' : 0 ≤ μ.real Atail := measureReal_nonneg
  rw [Real.dist_eq, hemp_add, hμ_add]
  have h1' := abs_lt.mp h1
  rw [abs_lt]
  constructor <;> linarith

/-- Atomless probability measure supported on slice `{j} × [0, 1]`. -/
noncomputable def sMs (j : ℕ) : Measure V :=
  (volume.restrict (Set.Icc (0 : ℝ) 1)).map (Prod.mk j)

lemma ipmu :
    IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  constructor
  rw [Measure.restrict_apply_univ, Real.volume_Icc]
  norm_num

lemma ipms (j : ℕ) :
    IsProbabilityMeasure (sMs j) := by
  have := ipmu
  exact Measure.isProbabilityMeasure_map measurable_prodMk_left.aemeasurable

lemma smso (j : ℕ) :
    sMs j {p : V | p.1 = j} = 1 := by
  have := ipmu
  have hmeas : MeasurableSet {p : V | p.1 = j} := measurable_fst (measurableSet_singleton j)
  rw [sMs, Measure.map_apply measurable_prodMk_left hmeas]
  have hpre : Prod.mk j ⁻¹' {p : V | p.1 = j} = Set.univ := by
    ext r
    simp
  rw [hpre, measure_univ]

lemma smr0fs (j : ℕ) {A : Set V}
    (hA : MeasurableSet A) (hfin : {r : ℝ | (j, r) ∈ A}.Finite) :
    (sMs j).real A = 0 := by
  have h0 : sMs j A = 0 := by
    rw [sMs, Measure.map_apply measurable_prodMk_left hA]
    refine le_antisymm ?_ zero_le
    calc
      (volume.restrict (Set.Icc (0 : ℝ) 1)) (Prod.mk j ⁻¹' A)
          ≤ volume (Prod.mk j ⁻¹' A) := Measure.restrict_le_self _
      _ = 0 := hfin.countable.measure_zero volume
  simp [Measure.real, h0]

lemma ebs (j : ℕ) {G : Set (Set V)}
    (hG : universallyGlivenkoCantelli G) :
    ∃ (x : ℕ → V) (n : ℕ), 1 ≤ n ∧ (∀ k : ℕ, (x k).1 = j) ∧
      ∀ A ∈ G, |empirical x A n - (sMs j).real A| < 1 / 2 := by
  have : IsProbabilityMeasure (sMs j) := ipms j
  let P : Measure (ℕ → V) := Measure.infinitePi (fun _ : ℕ => sMs j)
  obtain ⟨E, hEm, hEp, hEprop⟩ := hG (sMs j) inferInstance
  let Slice : Set V := {p : V | p.1 = j}
  have hSlicem : MeasurableSet Slice := measurable_fst (measurableSet_singleton j)
  let Ωj : Set (ℕ → V) := ⋂ k : ℕ, (fun x : ℕ → V => x k) ⁻¹' Slice
  have hΩm : MeasurableSet Ωj :=
    MeasurableSet.iInter fun k => hSlicem.preimage (measurable_pi_apply k)
  have hΩp : P Ωj = 1 := by
    refine peocz P hΩm ?_
    rw [Set.compl_iInter]
    refine measure_iUnion_null fun k => ?_
    have hpre : ((fun x : ℕ → V => x k) ⁻¹' Slice)ᶜ = (fun x : ℕ → V => x k) ⁻¹' Sliceᶜ := rfl
    rw [hpre, ← Measure.map_apply (measurable_pi_apply k) hSlicem.compl,
      Measure.infinitePi_map_eval]
    exact pczo (sMs j) hSlicem (smso j)
  have hInter : P (E ∩ Ωj) = 1 := pie1 P hEm hΩm hEp hΩp
  have hne : (E ∩ Ωj).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty.mp hemp, measure_empty] at hInter
    exact zero_ne_one hInter
  obtain ⟨x, hxE, hxΩ⟩ := hne
  obtain ⟨N, hN⟩ := hEprop x hxE (1 / 2) (by norm_num)
  refine ⟨x, max N 1, le_max_right N 1, fun k => ?_, fun A hA => hN (max N 1) (le_max_left N 1) A hA⟩
  exact Set.mem_iInter.mp hxΩ k

lemma ncuu :
    ¬ ∃ G : ℕ → Set (Set V), C = (⋃ j, G j) ∧
      ∀ j, universallyGlivenkoCantelli (G j) := by
  rintro ⟨G, hC, hG⟩
  choose x n hn hx hbound using fun j => ebs j (hG j)
  let F : ℕ → Finset ℝ := fun j => (range (n j)).image (fun k => (x j k).2)
  let Astar : Set V := {p : V | p.2 ∈ F p.1}
  have hAstar_mem : Astar ∈ C := by
    intro k
    have hEq : {r : ℝ | (k, r) ∈ Astar} = (F k : Set ℝ) := by
      ext r
      simp [Astar]
    rw [hEq]
    exact (F k).finite_toSet
  have hAstar_union : Astar ∈ ⋃ j, G j := by rwa [← hC]
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hAstar_union
  have hμ0 : (sMs j).real Astar = 0 :=
    smr0fs j (msmC hAstar_mem) (hAstar_mem j)
  have hemp1 : empirical (x j) Astar (n j) = 1 := by
    refine eeofm (x j) Astar (hn j) fun k hk => ?_
    show (x j k).2 ∈ F (x j k).1
    rw [hx j k]
    exact mem_image_of_mem (fun k => (x j k).2) (mem_range.mpr hk)
  have hlt := hbound j Astar hj
  rw [hemp1, hμ0] at hlt
  norm_num at hlt

end M10

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_107177.main) := by
  intro hmain
  have h := hmain M10.V M10.C
    (fun _ hA => M10.msmC hA)
    M10.sslC
  exact M10.ncuu h
