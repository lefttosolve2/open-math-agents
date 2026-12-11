import OMAStatements.S_mo_364121
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push

open OMA.S_mo_364121
open Filter MeasureTheory MeasureTheory.Measure ProbabilityTheory
open scoped Topology ENNReal BigOperators

local instance {n : ℕ} : MeasurableSpace (Finset (Fin n)) := ⊤
local instance {n : ℕ} : MeasurableSingletonClass (Finset (Fin n)) := ⟨fun _ => trivial⟩

private theorem scale_nonneg (p : ℝ) (hp : 0 < p) (hp' : p < 1) (n : ℕ) :
    0 ≤ scale p n := by
  let r := (1 - p)^2
  have hr : 0 < r := by dsimp [r]; positivity
  have hr' : r < 1 := by
    dsimp [r]
    nlinarith [mul_pos (sub_pos.mpr hp') hp]
  have hq : 1 - 2 * p * (1 - p)^2 * (2 - p) = r^2 + (1-r)^2 := by dsimp [r]; ring
  have hq0 : 0 < r^2 + (1-r)^2 := by positivity
  have hq1 : r^2 + (1-r)^2 < 1 := by nlinarith [mul_pos hr (sub_pos.mpr hr')]
  have hlog : 0 ≤ Real.log (1 / (1 - 2 * p * (1 - p)^2 * (2 - p))) := by
    rw [hq]
    exact Real.log_nonneg ((le_div_iff₀ hq0).2 (by simpa using hq1.le))
  unfold scale
  exact div_nonneg (mul_nonneg (by norm_num) (Real.log_natCast_nonneg n)) hlog

private theorem limitInterpretation (p : unitInterval) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1) :
    (∃ r : ℕ → ℝ, Tendsto r atTop (𝓝 0) ∧
        Tendsto (fun n => success p n (r n)) atTop (𝓝 1)) ↔
      ∀ ε : ℝ, 0 < ε → Tendsto (fun n => success p n ε) atTop (𝓝 1) := by
  classical
  have mono (n : ℕ) : Monotone (success p n) := by
    intro a b hab
    apply measureReal_mono (h₂ := measure_ne_top _ _)
    intro G hG
    exact le_trans hG (mul_le_mul_of_nonneg_right (by linarith) (scale_nonneg p hp hp' n))
  have upper (n : ℕ) (r : ℝ) : success p n r ≤ 1 := measureReal_le_one
  constructor
  · rintro ⟨r, hr, hsuccess⟩ ε hε
    apply tendsto_order.2
    refine ⟨fun a ha => ?_, fun b hb => .of_forall fun n => (upper n ε).trans_lt hb⟩
    filter_upwards [hsuccess.eventually (lt_mem_nhds ha), hr.eventually (gt_mem_nhds hε)] with n hn hn'
    exact hn.trans_le (mono n hn'.le)
  · intro h
    let err (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
    have err_pos (k : ℕ) : 0 < err k := by dsimp [err]; positivity
    have herr : Tendsto err atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have cutoff (k : ℕ) : ∃ N : ℕ, ∀ n ≥ N, 1 - err k < success p n (err k) :=
      eventually_atTop.1 ((h (err k) (err_pos k)).eventually (lt_mem_nhds (sub_lt_self 1 (err_pos k))))
    choose N hN using cutoff
    let j (n : ℕ) := Nat.findGreatest (fun k => N k ≤ n) n
    have hj : Tendsto j atTop atTop := by
      apply tendsto_atTop.2
      intro k
      filter_upwards [eventually_ge_atTop (max k (N k))] with n hn
      exact Nat.le_findGreatest ((le_max_left _ _).trans hn) ((le_max_right _ _).trans hn)
    refine ⟨fun n => err (j n), herr.comp hj, tendsto_order.2 ⟨?_, ?_⟩⟩
    · intro a ha
      filter_upwards [(herr.comp hj).eventually (gt_mem_nhds (show 0 < 1 - a by linarith)),
        eventually_ge_atTop (N 0)] with n hn hn'
      have hvalid : N (j n) ≤ n :=
        Nat.findGreatest_spec (P := fun k => N k ≤ n) (m := 0) (Nat.zero_le n) hn'
      change err (j n) < 1 - a at hn
      have hstep : a < 1 - err (j n) := by linarith only [hn]
      exact hstep.trans (hN (j n) n hvalid)
    · exact fun b hb => .of_forall fun n => (upper n (err (j n))).trans_lt hb

private theorem edgeDistance_eq_zero {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n)
    (e : Sym2 (Fin n)) : edgeDistance G v e = 0 ↔ v ∈ e := by
  classical
  constructor
  · intro hz
    by_contra hn
    have h : (1 : ℕ∞) ≤ edgeDistance G v e := by
      apply Finset.le_inf
      intro u hu
      apply Order.one_le_iff_pos.2
      exact G.edist_pos_of_ne (fun h => hn (by simpa [h] using Sym2.mem_toFinset.mp hu))
    rw [hz] at h
    norm_num at h
  · intro hv
    have h : edgeDistance G v e ≤ G.edist v v := Finset.inf_le (Sym2.mem_toFinset.mpr hv)
    exact le_antisymm (by simpa using h) bot_le

private theorem edim_spec {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) :
    edim G ≤ k ↔ ∃ W : Finset (Fin n), W.card ≤ k ∧ Resolves G W := by
  classical
  have hall : Resolves G Finset.univ := by
    intro e _ f _ hne
    by_contra! h
    apply hne (Sym2.ext fun v => ?_)
    specialize h v (Finset.mem_univ v)
    rw [← edgeDistance_eq_zero G, ← edgeDistance_eq_zero G, h]
  constructor
  · intro h
    have hset : ({j | ∃ W : Finset (Fin n), W.card = j ∧ Resolves G W} : Set ℕ).Nonempty :=
      ⟨_, Finset.univ, rfl, hall⟩
    obtain ⟨W, hW, hR⟩ := Nat.sInf_mem hset
    exact ⟨W, hW.le.trans h, hR⟩
  · rintro ⟨W, hW, hR⟩
    have hmin : edim G ≤ W.card := Nat.sInf_le ⟨W, rfl, hR⟩
    exact hmin.trans hW

private theorem unresolved {n : ℕ} (G : SimpleGraph (Fin n)) (W : Finset (Fin n))
    (h : ¬ Resolves G W) :
    ∃ e ∈ G.edgeSet, ∃ f ∈ G.edgeSet, e ≠ f ∧ Misses G W e f := by
  classical
  unfold Resolves at h
  push Not at h
  exact h

private theorem present_le {n k : ℕ} (p : unitInterval) (hkn : k ≤ n)
    (e f : Sym2 (Fin n)) (he : ¬e.IsDiag) (hf : ¬f.IsDiag) (hef : e ≠ f) :
    trials n k p (present e f) ≤ ENNReal.ofReal p ^ 2 := by
  classical
  have hnonempty : ({W : Finset (Fin n) | W.card = k} : Set _).Nonempty := by
    obtain ⟨W, _, hW⟩ := Finset.exists_subset_card_eq
      (s := (Finset.univ : Finset (Fin n))) (by simpa using hkn)
    exact ⟨W, hW⟩
  have : IsProbabilityMeasure (landmarks n k) :=
    isProbabilityMeasure_uniformOn (Set.toFinite _) hnonempty
  have hrect : present e f = {G : SimpleGraph (Fin n) | e ∈ G.edgeSet ∧ f ∈ G.edgeSet} ×ˢ
      (Set.univ : Set (Finset (Fin n))) := by ext x; simp [present]
  rw [trials, hrect, Measure.prod_prod, measure_univ, mul_one, SimpleGraph.binomialRandom_apply]
  let μ (g : Sym2 (Fin n)) : Measure Prop :=
    unitInterval.toNNReal p • Measure.dirac (¬g.IsDiag) +
      unitInterval.toNNReal (unitInterval.symm p) • Measure.dirac False
  have (g : Sym2 (Fin n)) : IsProbabilityMeasure (μ g) := ⟨by
    simp [μ]⟩
  change infinitePi μ _ ≤ _
  calc
    _ ≤ infinitePi μ (Set.pi (↑({e, f} : Finset (Sym2 (Fin n)))) (fun _ => {True})) := by
      apply measure_mono
      rintro g ⟨G, ⟨hGe, hGf⟩, rfl⟩
      intro i hi
      have : i = e ∨ i = f := by simpa using hi
      rcases this with rfl | rfl
      · simpa using hGe
      · simpa using hGf
    _ = ENNReal.ofReal p ^ 2 := by
      rw [infinitePi_pi μ (by simp)]
      have coord (g : Sym2 (Fin n)) (hg : ¬g.IsDiag) :
          μ g {True} = ENNReal.ofReal p := by
        change (unitInterval.toNNReal p • dirac (¬g.IsDiag) +
          unitInterval.toNNReal (unitInterval.symm p) • dirac False) {True} = ENNReal.ofReal p
        rw [Measure.add_apply, Measure.coe_nnreal_smul_apply, Measure.coe_nnreal_smul_apply]
        have htrue : (¬g.IsDiag) = True := propext ⟨fun _ => trivial, fun _ => hg⟩
        have hzero : dirac False ({True} : Set Prop) = 0 := by
          rw [Measure.dirac_apply' _ (measurableSet_singleton _)]
          exact Set.indicator_of_notMem (by simp) _
        rw [htrue, Measure.dirac_apply_of_mem (Set.mem_singleton True), hzero, mul_one, mul_zero, add_zero]
        exact congrArg (fun x : NNReal => (x : ℝ≥0∞)) (Real.toNNReal_of_nonneg p.property.1).symm
      rw [Finset.prod_pair hef, coord e he, coord f hf, pow_two]

private theorem jointBound {n k : ℕ} (p : unitInterval) (hp : 0 < (p : ℝ))
    (hk : 1 ≤ k) (hkn : k ≤ n)
    (hmiss : ∀ e f : Sym2 (Fin n), ¬e.IsDiag → ¬f.IsDiag → e ≠ f →
      trials n k p (jointMiss e f) ≤
        trials n k p (present e f) * (((n : ℝ≥0∞)^4)⁻¹ * (ENNReal.ofReal p ^ 2)⁻¹)) :
    (7 / 8 : ℝ≥0∞) ≤ (SimpleGraph.binomialRandom (Fin n) p) {G | edim G ≤ k} := by
  classical
  let numbering := Fintype.equivFin (Sym2 (Fin n))
  let edgeOrder : LinearOrder (Sym2 (Fin n)) := LinearOrder.lift' numbering numbering.injective
  let edges := (⊤ : SimpleGraph (Fin n)).edgeFinset
  let pairs := (edges ×ˢ edges).filter (fun ef => numbering ef.1 < numbering ef.2)
  have pair_mem (e f : Sym2 (Fin n)) (he : e ∈ edges) (hf : f ∈ edges)
      (h : numbering e < numbering f) : (e, f) ∈ pairs := by
    change (e, f) ∈ (edges ×ˢ edges).filter (fun ef => numbering ef.1 < numbering ef.2)
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨he, hf⟩, h⟩
  let B (ef : Sym2 (Fin n) × Sym2 (Fin n)) := jointMiss ef.1 ef.2
  let target : Set (SimpleGraph (Fin n)) := {G | edim G ≤ k}
  let μ := SimpleGraph.binomialRandom (Fin n) p
  let T : Set (Finset (Fin n)) := {W | W.card = k}
  have hnonempty : T.Nonempty := by
    obtain ⟨W, _, hW⟩ := Finset.exists_subset_card_eq
      (s := (Finset.univ : Finset (Fin n))) (by simpa using hkn)
    exact ⟨W, hW⟩
  have hcover : targetᶜ ×ˢ T ⊆ ⋃ ef ∈ pairs, B ef := by
    rintro ⟨G, W⟩ ⟨hG, hW⟩
    change ¬ edim G ≤ k at hG
    change W.card = k at hW
    have hfail : ¬ Resolves G W := fun h => hG ((edim_spec G k).2 ⟨W, hW.le, h⟩)
    obtain ⟨e, he, f, hf, hne, hbad⟩ := unresolved G W hfail
    have he' : e ∈ edges := by
      simpa [edges, SimpleGraph.edgeSet_top] using G.edgeSet_subset_compl_diagSet he
    have hf' : f ∈ edges := by
      simpa [edges, SimpleGraph.edgeSet_top] using G.edgeSet_subset_compl_diagSet hf
    rcases lt_or_gt_of_ne (fun h => hne (numbering.injective h)) with hlt | hlt
    · exact Set.mem_iUnion₂.mpr ⟨(e, f), pair_mem e f he' hf' hlt, ⟨⟨he, hf⟩, hbad⟩⟩
    · exact Set.mem_iUnion₂.mpr ⟨(f, e), pair_mem f e hf' he' hlt,
        ⟨⟨hf, he⟩, fun v hv => (hbad v hv).symm⟩⟩
  have hone : landmarks n k T = 1 :=
    uniformOn_self (Set.toFinite _) hnonempty
  have hp0 : (ENNReal.ofReal p ^ 2) ≠ 0 := by positivity
  have hpt : (ENNReal.ofReal p ^ 2) ≠ ∞ := by finiteness
  have hbound : (∑ ef ∈ pairs, trials n k p (B ef)) ≤
      (pairs.card : ℝ≥0∞) * ((n : ℝ≥0∞)^4)⁻¹ := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun ef hmem => ?_
    change ef ∈ (edges ×ˢ edges).filter (fun ef => numbering ef.1 < numbering ef.2) at hmem
    obtain ⟨hpair, hlt⟩ := Finset.mem_filter.mp hmem
    have hne : ef.1 ≠ ef.2 := fun h => (ne_of_lt hlt) (congrArg numbering h)
    obtain ⟨he, hf⟩ := Finset.mem_product.mp hpair
    have he' : ¬ef.1.IsDiag := SimpleGraph.not_isDiag_of_mem_edgeFinset he
    have hf' : ¬ef.2.IsDiag := SimpleGraph.not_isDiag_of_mem_edgeFinset hf
    calc
      _ ≤ trials n k p (present ef.1 ef.2) * _ := hmiss _ _ he' hf' hne
      _ ≤ ENNReal.ofReal p ^ 2 * _ :=
        mul_le_mul_of_nonneg_right (present_le p hkn _ _ he' hf' hne) (by positivity)
      _ = _ := by rw [mul_left_comm, ENNReal.mul_inv_cancel hp0 hpt, mul_one]
  have hn : 0 < n := by omega
  have hn4 : 0 < (n : ℝ)^4 := by positivity
  have hc : (edges.card : ℝ) ≤ (n : ℝ)^2 / 2 := by
    have hcard : edges.card = n.choose 2 := by
      change (⊤ : SimpleGraph (Fin n)).edgeFinset.card = _
      rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
    have hnat : edges.card * 2 ≤ n^2 := by
      rw [hcard, Nat.choose_two_right, pow_two]
      exact (Nat.div_mul_le_self _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    have hcast : (edges.card : ℝ) * 2 ≤ (n : ℝ)^2 := by exact_mod_cast hnat
    linarith
  have hreal : (pairs.card : ℝ) * ((n : ℝ)^4)⁻¹ ≤ 1 / 8 := by
    rw [← div_eq_mul_inv, div_le_iff₀ hn4]
    have hpairCard : pairs.card = edges.card.choose 2 := by
      exact @Finset.card_product_filter_lt _ edges edgeOrder
    have hnat : pairs.card * 2 ≤ edges.card^2 := by
      rw [hpairCard, Nat.choose_two_right, pow_two]
      exact (Nat.div_mul_le_self _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    have hcast : (pairs.card : ℝ) * 2 ≤ (edges.card : ℝ)^2 := by exact_mod_cast hnat
    have hpow := pow_le_pow_left₀ (show 0 ≤ (edges.card : ℝ) by positivity) hc 2
    calc
      (pairs.card : ℝ) ≤ (edges.card : ℝ)^2 / 2 := by linarith
      _ ≤ ((n : ℝ)^2 / 2)^2 / 2 := div_le_div_of_nonneg_right hpow (by norm_num)
      _ = 1 / 8 * (n : ℝ)^4 := by ring
  have heighth : (pairs.card : ℝ≥0∞) * ((n : ℝ≥0∞)^4)⁻¹ ≤ 1 / 8 := by
    have h := ENNReal.ofReal_le_ofReal hreal
    simpa [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_inv_of_pos hn4,
      ENNReal.ofReal_pow (Nat.cast_nonneg _),
      ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 8)] using h
  have hcomplement : μ targetᶜ ≤ 1 / 8 := by
    calc
      μ targetᶜ = trials n k p (targetᶜ ×ˢ T) := by
        rw [trials, Measure.prod_prod, hone, mul_one]
      _ ≤ trials n k p (⋃ ef ∈ pairs, B ef) := measure_mono hcover
      _ ≤ ∑ ef ∈ pairs, trials n k p (B ef) := measure_biUnion_finset_le pairs B
      _ ≤ 1 / 8 := hbound.trans heighth
  have : MeasurableSingletonClass (SimpleGraph (Fin n)) := ⟨fun G => by
    have hpre : SimpleGraph.Adj ⁻¹' {G.Adj} = {G} := by ext H; simp [SimpleGraph.adj_inj]
    rw [← hpre]
    exact SimpleGraph.measurable_adj (measurableSet_singleton _)⟩
  have hTargetMeas : MeasurableSet target := (Set.toFinite target).measurableSet
  rw [measure_compl hTargetMeas (measure_ne_top μ _), measure_univ] at hcomplement
  have h := (tsub_le_iff_tsub_le.mp hcomplement : (1 : ℝ≥0∞) - 1 / 8 ≤ μ target)
  calc
    (7 / 8 : ℝ≥0∞) = 1 - 1 / 8 := by
      have hdiff : ENNReal.ofReal (7 / 8) = ENNReal.ofReal 1 - ENNReal.ofReal (1 / 8) := by
        rw [← ENNReal.ofReal_sub _ (by norm_num)]
        norm_num
      simpa [ENNReal.ofReal_div_of_pos (show (0 : ℝ) < 8 by norm_num)] using hdiff
    _ ≤ μ target := h

theorem OMA.solution : type_of% @OMA.S_mo_364121.main := by
  refine ⟨fun G k => edim_spec G k, limitInterpretation, ?_, ?_⟩
  · intro n k G p hp hk hkn hcard hmiss
    classical
    let pairs := G.edgeFinset ×ˢ G.edgeFinset
    let B (ef : Sym2 (Fin n) × Sym2 (Fin n)) : Set (Finset (Fin n)) :=
      if ef.1 = ef.2 then ∅ else {W | Misses G W ef.1 ef.2}
    have hnonempty : ({W : Finset (Fin n) | W.card = k} : Set _).Nonempty := by
      obtain ⟨W, _, hW⟩ := Finset.exists_subset_card_eq
        (s := (Finset.univ : Finset (Fin n))) (by simpa using hkn)
      exact ⟨W, hW⟩
    have hunion := measure_biUnion_finset_le (μ := landmarks n k) pairs B
    have hbound : (∑ ef ∈ pairs, landmarks n k (B ef)) ≤
        (pairs.card : ℝ≥0∞) * (((n : ℝ≥0∞)^4)⁻¹ * (ENNReal.ofReal p ^ 2)⁻¹) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun ef hef => ?_
      rcases Finset.mem_product.mp hef with ⟨he, hf⟩
      by_cases h : ef.1 = ef.2
      · simp [B, h]
      · simpa [B, h] using hmiss ef.1 (by simpa using he) ef.2 (by simpa using hf) h
    have hlt : (pairs.card : ℝ≥0∞) * (((n : ℝ≥0∞)^4)⁻¹ * (ENNReal.ofReal p ^ 2)⁻¹) < 1 := by
      have hn : 0 < n := by omega
      have h0 : 0 < (n : ℝ)^4 * (p : ℝ)^2 := by positivity
      have hc : (pairs.card : ℝ) < (n : ℝ)^4 * (p : ℝ)^2 := by
        simpa only [pairs, Finset.card_product, Nat.cast_mul, pow_two,
          SimpleGraph.edgeFinset, ← Set.ncard_eq_toFinset_card'] using hcard
      have hreal : (pairs.card : ℝ) * (((n : ℝ)^4)⁻¹ * ((p : ℝ)^2)⁻¹) < 1 := by
        rw [← mul_inv, ← div_eq_mul_inv, div_lt_iff₀ h0, one_mul]
        exact hc
      have ht := (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 1)).2 hreal
      simpa [ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ENNReal.ofReal_mul (show 0 ≤ ((n : ℝ)^4)⁻¹ by positivity),
        ENNReal.ofReal_inv_of_pos (show 0 < (n : ℝ)^4 by positivity),
        ENNReal.ofReal_inv_of_pos (show 0 < (p : ℝ)^2 by positivity),
        ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_pow hp.le] using ht
    have hfound : ∃ W : Finset (Fin n), W.card = k ∧ Resolves G W := by
      by_contra! h
      have hcover : {W : Finset (Fin n) | W.card = k} ⊆ ⋃ ef ∈ pairs, B ef := by
        intro W hW
        obtain ⟨e, he, f, hf, hne, hbad⟩ := unresolved G W (h W hW)
        exact Set.mem_iUnion₂.mpr ⟨(e, f), Finset.mem_product.mpr ⟨by simpa using he,
          by simpa using hf⟩, by simpa [B, hne] using hbad⟩
      have hone := uniformOn_eq_one_of (Set.toFinite _) hnonempty hcover
      exact (lt_irrefl (1 : ℝ≥0∞)) (by simpa [landmarks, hone] using hunion.trans_lt (hbound.trans_lt hlt))
    obtain ⟨W, hW, hR⟩ := hfound
    exact (edim_spec G k).2 ⟨W, hW.le, hR⟩
  · exact jointBound
