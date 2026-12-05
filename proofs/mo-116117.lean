import OMAStatements.S_mo_116117
import Mathlib

namespace MO116117Proof

open MeasureTheory ProbabilityTheory unitInterval Filter Topology
open scoped Classical
open OMA.S_mo_116117

/-! ### Section 1: Parameters and numerical bounds -/

private noncomputable def pR : ℝ := 501 / 1000
private noncomputable def qR : ℝ := 499 / 1000
private noncomputable def tR : ℝ := 101 / 100

private noncomputable def p0 : I := ⟨pR, by norm_num [pR], by norm_num [pR]⟩

private noncomputable def phiR (s : Bool) : ℝ :=
  if s then pR * tR / (tR - qR) else pR + pR * qR / (tR * (tR - qR))

private noncomputable def lamR : ℝ :=
  qR / (1 - pR * tR) * phiR true - qR ^ 4 * (phiR true - phiR false)

private lemma pR_pos : 0 < pR := by norm_num [pR]
private lemma qR_pos : 0 < qR := by norm_num [qR]
private lemma pR_lt_one : pR < 1 := by norm_num [pR]
private lemma qR_lt_one : qR < 1 := by norm_num [qR]
private lemma pR_add_qR : pR + qR = 1 := by norm_num [pR, qR]
private lemma one_lt_tR : 1 < tR := by norm_num [tR]
private lemma tR_pos : 0 < tR := by norm_num [tR]
private lemma pR_mul_tR_lt_one : pR * tR < 1 := by norm_num [pR, tR]
private lemma qR_mul_tR_inv_lt_one : qR * tR⁻¹ < 1 := by norm_num [qR, tR]
private lemma phiR_false_pos : 0 < phiR false := by norm_num [phiR, pR, qR, tR]
private lemma phiR_true_pos : 0 < phiR true := by norm_num [phiR, pR, qR, tR]
private lemma phiR_false_le_true : phiR false ≤ phiR true := by norm_num [phiR, pR, qR, tR]
private lemma lamR_pos : 0 < lamR := by norm_num [lamR, phiR, pR, qR, tR]
private lemma lamR_lt_one : lamR < 1 := by norm_num [lamR, phiR, pR, qR, tR]

private noncomputable def pE : ENNReal := ENNReal.ofReal pR
private noncomputable def qE : ENNReal := ENNReal.ofReal qR
private noncomputable def phiE (s : Bool) : ENNReal := ENNReal.ofReal (phiR s)
private noncomputable def lamE : ENNReal := ENNReal.ofReal lamR

private noncomputable def tZ (r : ℤ) : ENNReal := ENNReal.ofReal (tR ^ r)

private lemma tZ_add (a b : ℤ) : tZ (a + b) = tZ a * tZ b := by
  unfold tZ
  rw [zpow_add₀ (ne_of_gt tR_pos), ENNReal.ofReal_mul (zpow_nonneg (le_of_lt tR_pos) _)]

private lemma tZ_sub (a b : ℤ) : tZ (a - b) = tZ a * tZ (-b) := by
  rw [sub_eq_add_neg, tZ_add]

private lemma tZ_natCast (n : ℕ) : tZ (n : ℤ) = (ENNReal.ofReal tR) ^ n := by
  unfold tZ
  rw [zpow_natCast, ENNReal.ofReal_pow (le_of_lt tR_pos)]

private lemma tZ_neg_natCast (n : ℕ) : tZ (-(n : ℤ)) = (ENNReal.ofReal tR⁻¹) ^ n := by
  unfold tZ
  rw [zpow_neg, zpow_natCast, ← inv_pow, ENNReal.ofReal_pow (inv_nonneg.mpr (le_of_lt tR_pos))]

private lemma one_le_tZ {r : ℤ} (hr : 0 ≤ r) : (1 : ENNReal) ≤ tZ r := by
  unfold tZ
  rw [← ENNReal.ofReal_one]
  apply ENNReal.ofReal_le_ofReal
  exact one_le_zpow₀ (le_of_lt one_lt_tR) hr

private lemma phiE_false_le (s : Bool) : phiE false ≤ phiE s := by
  cases s
  · exact le_rfl
  · exact ENNReal.ofReal_le_ofReal phiR_false_le_true

private lemma phiE_false_ne_zero : phiE false ≠ 0 := by
  unfold phiE
  rw [ne_eq, ENNReal.ofReal_eq_zero]
  linarith [phiR_false_pos]

private lemma lamE_lt_one : lamE < 1 := by
  unfold lamE
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_lt_ofReal_iff zero_lt_one |>.mpr lamR_lt_one

private lemma tsum_geom_ofReal {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (∑' n : ℕ, (ENNReal.ofReal r) ^ n) = ENNReal.ofReal (1 - r)⁻¹ := by
  rw [ENNReal.tsum_geometric]
  have h1 : (1 : ENNReal) - ENNReal.ofReal r = ENNReal.ofReal (1 - r) := by
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_sub 1 hr0]
  rw [h1, ENNReal.ofReal_inv_of_pos (by linarith)]

/-! ### Section 2: Product Bernoulli measure on `ι → Prop` -/

private noncomputable def ν : Measure Prop :=
  (toNNReal p0 : ENNReal) • Measure.dirac True +
  (toNNReal (σ p0) : ENNReal) • Measure.dirac False

private lemma toNNReal_p0_eq : (toNNReal p0 : ENNReal) = pE := by
  unfold pE p0
  rw [ENNReal.ofReal_eq_coe_nnreal (le_of_lt pR_pos)]
  rfl

private lemma toNNReal_symm_p0_eq : (toNNReal (σ p0) : ENNReal) = qE := by
  unfold qE
  rw [ENNReal.ofReal_eq_coe_nnreal (le_of_lt qR_pos)]
  congr 1
  apply Subtype.ext
  change 1 - pR = qR
  linarith [pR_add_qR]

private lemma ν_true : ν {True} = pE := by
  unfold ν
  have hFT : ¬ (False ∈ ({True} : Set Prop)) := by simp
  simp [Measure.dirac_apply' _ (MeasurableSet.of_discrete), hFT, toNNReal_p0_eq]

private lemma ν_false : ν {False} = qE := by
  unfold ν
  have hTF : ¬ (True ∈ ({False} : Set Prop)) := by simp
  simp [Measure.dirac_apply' _ (MeasurableSet.of_discrete), hTF, toNNReal_symm_p0_eq]

private instance : IsProbabilityMeasure ν := by
  constructor
  unfold ν
  simp only [Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one,
    toNNReal_p0_eq, toNNReal_symm_p0_eq]
  unfold pE qE
  rw [← ENNReal.ofReal_add (le_of_lt pR_pos) (le_of_lt qR_pos), pR_add_qR, ENNReal.ofReal_one]

private noncomputable def μPi (ι : Type*) : Measure (ι → Prop) :=
  Measure.infinitePi (fun _ : ι => ν)

private instance (ι : Type*) : IsProbabilityMeasure (μPi ι) := by
  unfold μPi
  infer_instance

private lemma μPi_open_closed {ι : Type*} [DecidableEq ι] (A B : Finset ι)
    (hAB : Disjoint A B) :
    μPi ι {ω | (∀ a ∈ A, ω a) ∧ (∀ b ∈ B, ¬ ω b)} = pE ^ A.card * qE ^ B.card := by
  let t : ι → Set Prop := fun i => if i ∈ A then {True} else {False}
  have hset : {ω : ι → Prop | (∀ a ∈ A, ω a) ∧ (∀ b ∈ B, ¬ ω b)} =
      ((↑(A ∪ B) : Set ι).pi t) := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_pi, Finset.mem_coe, Finset.mem_union, t]
    constructor
    · rintro ⟨hA, hB⟩ i hi
      rcases hi with hiA | hiB
      · rw [if_pos hiA]
        exact propext ⟨fun _ => trivial, fun _ => hA i hiA⟩
      · have hiA : i ∉ A := Finset.disjoint_right.mp hAB hiB
        rw [if_neg hiA]
        exact propext ⟨fun h => False.elim (hB i hiB h), False.elim⟩
    · intro h
      refine ⟨fun a ha => ?_, fun b hb => ?_⟩
      · have ha' := h a (Or.inl ha)
        rw [if_pos ha] at ha'
        exact (Set.mem_singleton_iff.mp ha').mpr trivial
      · have hb' := h b (Or.inr hb)
        have hbA : b ∉ A := Finset.disjoint_right.mp hAB hb
        rw [if_neg hbA] at hb'
        exact fun hω => (Set.mem_singleton_iff.mp hb').mp hω
  rw [hset]
  unfold μPi
  rw [Measure.infinitePi_pi _ (fun i _ => MeasurableSet.of_discrete)]
  rw [Finset.prod_union hAB]
  have h1 : ∏ i ∈ A, ν (t i) = pE ^ A.card := by
    calc
      ∏ i ∈ A, ν (t i) = ∏ _i ∈ A, pE :=
        Finset.prod_congr rfl (fun i hi => by simp only [t, if_pos hi, ν_true])
      _ = pE ^ A.card := Finset.prod_const pE
  have h2 : ∏ i ∈ B, ν (t i) = qE ^ B.card := by
    calc
      ∏ i ∈ B, ν (t i) = ∏ _i ∈ B, qE :=
        Finset.prod_congr rfl (fun i hi => by
          have hiA : i ∉ A := Finset.disjoint_right.mp hAB hi
          simp only [t, if_neg hiA, ν_false])
      _ = qE ^ B.card := Finset.prod_const qE
  rw [h1, h2]

private lemma μPi_map_split {ι : Type*} (P : ι → Prop) [DecidablePred P] :
    Measure.map (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => Prop) P) (μPi ι) =
      (μPi {i // P i}).prod (μPi {i // ¬ P i}) := by
  symm
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => Prop) P
  let C1 : Set (Set ({i // P i} → Prop)) :=
    squareCylinders (fun _ => {s : Set Prop | MeasurableSet s})
  let C2 : Set (Set ({i // ¬ P i} → Prop)) :=
    squareCylinders (fun _ => {s : Set Prop | MeasurableSet s})
  have huniv1 : (Set.univ : Set ({i // P i} → Prop)) ∈ C1 := by
    refine ⟨∅, fun _ => Set.univ, fun _ _ => by simp, ?_⟩
    simp
  have huniv2 : (Set.univ : Set ({i // ¬ P i} → Prop)) ∈ C2 := by
    refine ⟨∅, fun _ => Set.univ, fun _ _ => by simp, ?_⟩
    simp
  let span1 : (μPi {i // P i}).FiniteSpanningSetsIn C1 :=
    { set := fun _ => Set.univ
      set_mem := fun _ => huniv1
      finite := fun _ => by simp [μPi]
      spanning := by ext x; simp }
  let span2 : (μPi {i // ¬ P i}).FiniteSpanningSetsIn C2 :=
    { set := fun _ => Set.univ
      set_mem := fun _ => huniv2
      finite := fun _ => by simp [μPi]
      spanning := by ext x; simp }
  refine Measure.prod_eq_generateFrom
    (generateFrom_squareCylinders) (generateFrom_squareCylinders)
    (isPiSystem_squareCylinders (fun _ _ hs _ ht _ => hs.inter ht) (fun _ => MeasurableSet.univ))
    (isPiSystem_squareCylinders (fun _ _ hs _ ht _ => hs.inter ht) (fun _ => MeasurableSet.univ))
    span1 span2 ?_
  rintro s ⟨I1, A1, hA1, rfl⟩ t ⟨I2, A2, hA2, rfl⟩
  have hs_meas : MeasurableSet ((↑I1 : Set {i // P i}).pi A1) :=
    MeasurableSet.pi (Finset.countable_toSet I1) (fun _ _ => MeasurableSet.of_discrete)
  have ht_meas : MeasurableSet ((↑I2 : Set {i // ¬ P i}).pi A2) :=
    MeasurableSet.pi (Finset.countable_toSet I2) (fun _ _ => MeasurableSet.of_discrete)
  rw [Measure.map_apply e.measurable (hs_meas.prod ht_meas)]
  classical
  let f1 : {i // P i} ↪ ι := ⟨Subtype.val, Subtype.val_injective⟩
  let f2 : {i // ¬ P i} ↪ ι := ⟨Subtype.val, Subtype.val_injective⟩
  let J1 : Finset ι := I1.map f1
  let J2 : Finset ι := I2.map f2
  have hdisj : Disjoint J1 J2 := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_map.mp hx1 with ⟨⟨a, ha⟩, _, rfl⟩
    rcases Finset.mem_map.mp hx2 with ⟨⟨b, hb⟩, _, hba⟩
    have hba' : b = a := hba
    exact hb (hba'.symm ▸ ha)
  let B : ι → Set Prop := fun i =>
    if hi : P i then A1 ⟨i, hi⟩ else A2 ⟨i, hi⟩
  have hpre : e ⁻¹' (((↑I1 : Set {i // P i}).pi A1) ×ˢ ((↑I2 : Set {i // ¬ P i}).pi A2)) =
      ((↑(J1 ∪ J2) : Set ι).pi B) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_pi, Finset.mem_coe, Finset.mem_union,
      e, MeasurableEquiv.piEquivPiSubtypeProd_apply, J1, J2, Finset.mem_map, f1, f2,
      Function.Embedding.coeFn_mk, B]
    constructor
    · rintro ⟨h1, h2⟩ i (⟨⟨a, ha⟩, haI, rfl⟩ | ⟨⟨b, hb⟩, hbI, rfl⟩)
      · rw [dif_pos ha]
        exact h1 ⟨a, ha⟩ haI
      · rw [dif_neg hb]
        exact h2 ⟨b, hb⟩ hbI
    · intro h
      refine ⟨fun a ha => ?_, fun b hb => ?_⟩
      · have := h a.1 (Or.inl ⟨a, ha, rfl⟩)
        rwa [dif_pos a.2] at this
      · have := h b.1 (Or.inr ⟨b, hb, rfl⟩)
        rwa [dif_neg b.2] at this
  rw [hpre]
  unfold μPi
  rw [Measure.infinitePi_pi _ (fun _ _ => MeasurableSet.of_discrete)]
  rw [Measure.infinitePi_pi _ (fun _ _ => MeasurableSet.of_discrete)]
  rw [Measure.infinitePi_pi _ (fun _ _ => MeasurableSet.of_discrete)]
  rw [Finset.prod_union hdisj]
  congr 1
  · rw [Finset.prod_map]
    refine Finset.prod_congr rfl (fun a _ => ?_)
    simp [f1, B, a.2]
  · rw [Finset.prod_map]
    refine Finset.prod_congr rfl (fun b _ => ?_)
    simp [f2, B, b.2]

private lemma measurable_from_prod_countable_left {α β γ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    [Countable α] [DiscreteMeasurableSpace α]
    {f : α × β → γ} (hf : ∀ a, Measurable (fun b => f (a, b))) :
    Measurable f := by
  intro s hs
  have hpre : f ⁻¹' s = ⋃ a : α, ({a} : Set α) ×ˢ ((fun b => f (a, b)) ⁻¹' s) := by
    ext ⟨a, b⟩
    simp
  rw [hpre]
  exact MeasurableSet.iUnion fun a => (MeasurableSet.of_discrete).prod (hf a hs)

private lemma measurable_eval_prop {ι : Type*} (e : ι) :
    Measurable (fun ω : ι → Prop => ω e) :=
  measurable_pi_apply e

private lemma measurableSet_eval_true {ι : Type*} (e : ι) :
    MeasurableSet {ω : ι → Prop | ω e} := by
  have : {ω : ι → Prop | ω e} = (fun ω : ι → Prop => ω e) ⁻¹' {True} := by
    ext ω; simp
  rw [this]
  exact measurable_eval_prop e MeasurableSet.of_discrete

private lemma measurableSet_eval_false {ι : Type*} (e : ι) :
    MeasurableSet {ω : ι → Prop | ¬ ω e} :=
  (measurableSet_eval_true e).compl

/-! ### Section 3: Dominating right-frontier process and cluster invariant -/

private def good0 (ω : Edge → Prop) : Prop :=
  ∃ k : ℕ, ¬ ω (((k : ℤ), 0), false)

private noncomputable def R0 (ω : Edge → Prop) : ℤ :=
  if h : good0 ω then (Nat.find h : ℤ) else 0

private def hasU (n : ℕ) (R : ℤ) (s : Bool) (ω : Edge → Prop) : Prop :=
  if s then ∃ d : ℕ, ω ((R - (d : ℤ), (n : ℤ)), true)
  else ω ((R, (n : ℤ)), true) ∨ ∃ d : ℕ, ω ((R - 2 - (d : ℤ), (n : ℤ)), true)

private noncomputable def nextU (n : ℕ) (R : ℤ) (s : Bool) (ω : Edge → Prop) : ℤ :=
  if s then
    if h : ∃ d : ℕ, ω ((R - (d : ℤ), (n : ℤ)), true) then R - (Nat.find h : ℤ) else R
  else
    if ω ((R, (n : ℤ)), true) then R
    else if h : ∃ d : ℕ, ω ((R - 2 - (d : ℤ), (n : ℤ)), true) then R - 2 - (Nat.find h : ℤ) else R

private def hasH (n : ℕ) (u : ℤ) (ω : Edge → Prop) : Prop :=
  ∃ m : ℕ, ¬ ω ((u + (m : ℤ), (n + 1 : ℤ)), false)

private noncomputable def nextH (n : ℕ) (u : ℤ) (ω : Edge → Prop) : ℕ :=
  if h : hasH n u ω then Nat.find h else 0

private def stepGood (n : ℕ) (R : ℤ) (s : Bool) (ω : Edge → Prop) : Prop :=
  hasU n R s ω ∧ hasH n (nextU n R s ω) ω

private noncomputable def nextR (n : ℕ) (R : ℤ) (s : Bool) (ω : Edge → Prop) : ℤ :=
  nextU n R s ω + (nextH n (nextU n R s ω) ω : ℤ)

private noncomputable def nextS (n : ℕ) (R : ℤ) (s : Bool) (ω : Edge → Prop) : Bool :=
  let u := nextU n R s ω
  @decide
    (ω ((u, (n + 1 : ℤ)), false) ∨
     ω ((u - 1, (n + 1 : ℤ)), false) ∨
     ω ((u - 2, (n + 1 : ℤ)), false) ∨
     ω ((u - 1, (n : ℤ)), true))
    (Classical.propDecidable _)

private noncomputable def stateSeq : ℕ → (Edge → Prop) → ℤ × Bool × Prop
  | 0, ω => (R0 ω, true, good0 ω)
  | n + 1, ω =>
    let st := stateSeq n ω
    (nextR n st.1 st.2.1 ω, nextS n st.1 st.2.1 ω, st.2.2 ∧ stepGood n st.1 st.2.1 ω)

private noncomputable def Rn (n : ℕ) (ω : Edge → Prop) : ℤ := (stateSeq n ω).1
private noncomputable def sn (n : ℕ) (ω : Edge → Prop) : Bool := (stateSeq n ω).2.1
private def Gn (n : ℕ) (ω : Edge → Prop) : Prop := (stateSeq n ω).2.2

private def domSet (R : ℤ) (s : Bool) (x : ℤ) : Prop :=
  x ≤ R ∧ (s = false → x ≠ R - 1)

private def pastPred (n : ℕ) (e : Edge) : Prop :=
  e.1.2 < (n : ℤ) ∨ (e.1.2 = (n : ℤ) ∧ e.2 = false)

private instance (n : ℕ) : DecidablePred (pastPred n) := fun e => by
  unfold pastPred; infer_instance

private lemma step_congr_hv_hh (n : ℕ) (R : ℤ) (s : Bool) {ω₁ ω₂ : Edge → Prop}
    (hv : ∀ x : ℤ, ω₁ ((x, (n : ℤ)), true) = ω₂ ((x, (n : ℤ)), true))
    (hh : ∀ x : ℤ, ω₁ ((x, (n + 1 : ℤ)), false) = ω₂ ((x, (n + 1 : ℤ)), false)) :
    (nextR n R s ω₁, nextS n R s ω₁, stepGood n R s ω₁) =
    (nextR n R s ω₂, nextS n R s ω₂, stepGood n R s ω₂) := by
  have hhasU : hasU n R s ω₁ = hasU n R s ω₂ := by
    unfold hasU; simp only [hv]
  have hU : nextU n R s ω₁ = nextU n R s ω₂ := by
    unfold nextU
    cases s
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hv R]
      by_cases hR : ω₂ ((R, (n : ℤ)), true)
      · rw [if_pos hR, if_pos hR]
      · rw [if_neg hR, if_neg hR]
        by_cases hex : ∃ d : ℕ, ω₁ ((R - 2 - (d : ℤ), (n : ℤ)), true)
        · have hex2 : ∃ d : ℕ, ω₂ ((R - 2 - (d : ℤ), (n : ℤ)), true) := by
            simpa only [hv] using hex
          rw [dif_pos hex, dif_pos hex2]
          congr 1; congr 1
          exact Nat.find_congr' (by intro m; rw [hv])
        · have hex2 : ¬ ∃ d : ℕ, ω₂ ((R - 2 - (d : ℤ), (n : ℤ)), true) := by
            simpa only [hv] using hex
          rw [dif_neg hex, dif_neg hex2]
    · simp only [↓reduceIte]
      by_cases hex : ∃ d : ℕ, ω₁ ((R - (d : ℤ), (n : ℤ)), true)
      · have hex2 : ∃ d : ℕ, ω₂ ((R - (d : ℤ), (n : ℤ)), true) := by
          simpa only [hv] using hex
        rw [dif_pos hex, dif_pos hex2]
        congr 1; congr 1
        exact Nat.find_congr' (by intro m; rw [hv])
      · have hex2 : ¬ ∃ d : ℕ, ω₂ ((R - (d : ℤ), (n : ℤ)), true) := by
          simpa only [hv] using hex
        rw [dif_neg hex, dif_neg hex2]
  have hhasH : hasH n (nextU n R s ω₁) ω₁ = hasH n (nextU n R s ω₂) ω₂ := by
    rw [hU]; unfold hasH; simp only [hh]
  have hH : nextH n (nextU n R s ω₁) ω₁ = nextH n (nextU n R s ω₂) ω₂ := by
    rw [hU]; unfold nextH
    by_cases hh1 : hasH n (nextU n R s ω₂) ω₁
    · have hh2 : hasH n (nextU n R s ω₂) ω₂ := by simpa only [hasH, hh] using hh1
      rw [dif_pos hh1, dif_pos hh2]
      exact Nat.find_congr' (by intro m; rw [hh])
    · have hh2 : ¬ hasH n (nextU n R s ω₂) ω₂ := by simpa only [hasH, hh] using hh1
      rw [dif_neg hh1, dif_neg hh2]
  have hR' : nextR n R s ω₁ = nextR n R s ω₂ := by
    unfold nextR; rw [hH, hU]
  have hS' : nextS n R s ω₁ = nextS n R s ω₂ := by
    unfold nextS; dsimp only; rw [hU]; simp only [hh, hv]; exact decide_eq_decide.mpr Iff.rfl
  have hG' : stepGood n R s ω₁ = stepGood n R s ω₂ := by
    unfold stepGood; rw [hhasU, hhasH]
  rw [hR', hS', hG']

private lemma stateSeq_congr (n : ℕ) {ω₁ ω₂ : Edge → Prop}
    (h : ∀ e, pastPred n e → ω₁ e = ω₂ e) :
    stateSeq n ω₁ = stateSeq n ω₂ := by
  induction n with
  | zero =>
    have h0 : ∀ k : ℕ, ω₁ (((k : ℤ), 0), false) = ω₂ (((k : ℤ), 0), false) :=
      fun k => h (((k : ℤ), 0), false) (Or.inr ⟨rfl, rfl⟩)
    have hgood : good0 ω₁ = good0 ω₂ := by
      unfold good0
      simp only [h0]
    have hR : R0 ω₁ = R0 ω₂ := by
      unfold R0
      by_cases hg : good0 ω₁
      · have hg2 : good0 ω₂ := hgood ▸ hg
        rw [dif_pos hg, dif_pos hg2]
        congr 1
        exact Nat.find_congr' (by intro m; rw [h0])
      · have hg2 : ¬ good0 ω₂ := hgood ▸ hg
        rw [dif_neg hg, dif_neg hg2]
    change (R0 ω₁, true, good0 ω₁) = (R0 ω₂, true, good0 ω₂)
    rw [hR, hgood]
  | succ n ih =>
    have hprev : stateSeq n ω₁ = stateSeq n ω₂ := by
      apply ih
      intro e he
      apply h e
      rcases he with hlt | ⟨heq, _⟩
      · left; omega
      · left; omega
    have hv : ∀ x : ℤ, ω₁ ((x, (n : ℤ)), true) = ω₂ ((x, (n : ℤ)), true) :=
      fun x => h ((x, (n : ℤ)), true) (Or.inl (by dsimp; omega))
    have hh : ∀ x : ℤ, ω₁ ((x, (n + 1 : ℤ)), false) = ω₂ ((x, (n + 1 : ℤ)), false) :=
      fun x => h ((x, (n + 1 : ℤ)), false) (Or.inr ⟨by simp, rfl⟩)
    change (nextR n (stateSeq n ω₁).1 (stateSeq n ω₁).2.1 ω₁,
            nextS n (stateSeq n ω₁).1 (stateSeq n ω₁).2.1 ω₁,
            (stateSeq n ω₁).2.2 ∧ stepGood n (stateSeq n ω₁).1 (stateSeq n ω₁).2.1 ω₁) =
           (nextR n (stateSeq n ω₂).1 (stateSeq n ω₂).2.1 ω₂,
            nextS n (stateSeq n ω₂).1 (stateSeq n ω₂).2.1 ω₂,
            (stateSeq n ω₂).2.2 ∧ stepGood n (stateSeq n ω₂).1 (stateSeq n ω₂).2.1 ω₂)
    rw [hprev]
    have hst := step_congr_hv_hh n (stateSeq n ω₂).1 (stateSeq n ω₂).2.1 hv hh
    have h1 := congrArg Prod.fst hst
    have h2 := congrArg (fun p => p.2.1) hst
    have h3 := congrArg (fun p => p.2.2) hst
    dsimp only at h1 h2 h3
    rw [h1, h2, h3]

private lemma step_congr (n : ℕ) (R : ℤ) (s : Bool) {ω₁ ω₂ : Edge → Prop}
    (h : ∀ e, ¬ pastPred n e → ω₁ e = ω₂ e) :
    (nextR n R s ω₁, nextS n R s ω₁, stepGood n R s ω₁) =
    (nextR n R s ω₂, nextS n R s ω₂, stepGood n R s ω₂) := by
  have hv : ∀ x : ℤ, ω₁ ((x, (n : ℤ)), true) = ω₂ ((x, (n : ℤ)), true) := by
    intro x
    apply h
    unfold pastPred
    simp
  have hh : ∀ x : ℤ, ω₁ ((x, (n + 1 : ℤ)), false) = ω₂ ((x, (n + 1 : ℤ)), false) := by
    intro x
    apply h
    unfold pastPred
    push_neg
    exact ⟨by dsimp; omega, fun heq => by dsimp at heq; omega⟩
  exact step_congr_hv_hh n R s hv hh

/-! #### Cluster reachability lemmas -/

private def HorizStep (S : Set Edge) (y : ℤ) (a b : ℤ) : Prop :=
  (b = a + 1 ∧ ((a, y), false) ∈ S) ∨ (a = b + 1 ∧ ((b, y), false) ∈ S)

private abbrev HorizReach (S : Set Edge) (y : ℤ) := Relation.ReflTransGen (HorizStep S y)

private lemma step_y_bounds {S : Set Edge} {u w : ℤ × ℤ} (h : Step S u w) :
    u.2 ≤ w.2 ∧ w.2 ≤ u.2 + 1 := by
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · simp
  · simp
  · simp

private lemma cluster_y_nonneg {S : Set Edge} {w : ℤ × ℤ} (hw : w ∈ cluster S) :
    0 ≤ w.2 := by
  change Relation.ReflTransGen (Step S) (0, 0) w at hw
  induction hw with
  | refl => simp
  | tail _ hstep ih =>
    have hb := step_y_bounds hstep
    omega

private lemma cluster_reach_level {S : Set Edge} {w : ℤ × ℤ} (hw : w ∈ cluster S) :
    ∀ k : ℕ, (k : ℤ) ≤ w.2 → ∃ x : ℤ, (x, (k : ℤ)) ∈ cluster S := by
  change Relation.ReflTransGen (Step S) (0, 0) w at hw
  induction hw with
  | refl =>
    intro k hk
    have hk0 : k = 0 := by omega
    subst hk0
    exact ⟨0, Relation.ReflTransGen.refl⟩
  | @tail u v huv hstep ih =>
    intro k hk
    rcases le_or_gt (k : ℤ) u.2 with hle | hgt
    · exact ih k hle
    · have hb := step_y_bounds hstep
      have hkv : v.2 = (k : ℤ) := by omega
      exact ⟨v.1, by rw [← hkv, Prod.mk.eta]; exact huv.tail hstep⟩

private lemma cluster_level_zero {S : Set Edge} {x : ℤ} (hx : (x, 0) ∈ cluster S) :
    HorizReach S 0 0 x := by
  have aux : ∀ w : ℤ × ℤ, Relation.ReflTransGen (Step S) (0, 0) w → w.2 = 0 →
      HorizReach S 0 0 w.1 := by
    intro w hw
    induction hw with
    | refl => intro _; exact Relation.ReflTransGen.refl
    | @tail u v huv hstep ih =>
      intro hv0
      have hu0 : 0 ≤ u.2 := cluster_y_nonneg huv
      have hb := step_y_bounds hstep
      rcases hstep with ⟨rfl, he⟩ | ⟨hu_eq, he⟩ | ⟨rfl, _⟩
      · have hu2 : u.2 = 0 := by simpa using hv0
        have ih' := ih hu2
        refine ih'.tail (Or.inl ⟨rfl, ?_⟩)
        have hup : u = (u.1, 0) := Prod.ext rfl hu2
        rwa [← hup]
      · have hu2 : u.2 = 0 := by
          have := congrArg Prod.snd hu_eq
          simp at this
          omega
        have ih' := ih hu2
        have hx_eq : u.1 = v.1 + 1 := by
          have := congrArg Prod.fst hu_eq
          simpa using this
        refine ih'.tail (Or.inr ⟨hx_eq, ?_⟩)
        have hvp : v = (v.1, 0) := Prod.ext rfl hv0
        rwa [← hvp]
      · simp at hv0
        omega
  exact aux (x, 0) hx rfl

private lemma cluster_level_succ {S : Set Edge} {n : ℕ} {x : ℤ}
    (hx : (x, (n + 1 : ℤ)) ∈ cluster S) :
    ∃ v : ℤ, (v, (n : ℤ)) ∈ cluster S ∧ ((v, (n : ℤ)), true) ∈ S ∧
      HorizReach S (n + 1 : ℤ) v x := by
  have aux : ∀ w : ℤ × ℤ, Relation.ReflTransGen (Step S) (0, 0) w → w.2 = (n + 1 : ℤ) →
      ∃ v : ℤ, (v, (n : ℤ)) ∈ cluster S ∧ ((v, (n : ℤ)), true) ∈ S ∧
        HorizReach S (n + 1 : ℤ) v w.1 := by
    intro w hw
    induction hw with
    | refl =>
      intro h0
      simp at h0
      omega
    | @tail u v huv hstep ih =>
      intro hv_eq
      rcases hstep with ⟨rfl, he⟩ | ⟨hu_eq, he⟩ | ⟨rfl, he⟩
      · have hu_y : u.2 = (n + 1 : ℤ) := by simpa using hv_eq
        rcases ih hu_y with ⟨z, hz1, hz2, hz3⟩
        refine ⟨z, hz1, hz2, hz3.tail (Or.inl ⟨rfl, ?_⟩)⟩
        have hup : u = (u.1, (n + 1 : ℤ)) := Prod.ext rfl hu_y
        rwa [← hup]
      · have hu_y : u.2 = (n + 1 : ℤ) := by
          have := congrArg Prod.snd hu_eq
          simp at this
          omega
        have hu_x : u.1 = v.1 + 1 := by
          have := congrArg Prod.fst hu_eq
          simpa using this
        rcases ih hu_y with ⟨z, hz1, hz2, hz3⟩
        refine ⟨z, hz1, hz2, hz3.tail (Or.inr ⟨hu_x, ?_⟩)⟩
        have hvp : v = (v.1, (n + 1 : ℤ)) := Prod.ext rfl hv_eq
        rwa [← hvp]
      · have hu_y : u.2 = (n : ℤ) := by
          simp at hv_eq
          omega
        have hup : u = (u.1, (n : ℤ)) := Prod.ext rfl hu_y
        refine ⟨u.1, ?_, ?_, by simpa using (Relation.ReflTransGen.refl : HorizReach S (n + 1 : ℤ) u.1 u.1)⟩
        · rwa [← hup]
        · rwa [← hup]
  exact aux (x, (n + 1 : ℤ)) hx rfl

private lemma horizReach_le {S : Set Edge} {y v x b : ℤ}
    (hr : HorizReach S y v x) (hvb : v ≤ b) (hb : ((b, y), false) ∉ S) :
    x ≤ b := by
  induction hr with
  | refl => exact hvb
  | @tail a c _ hstep ih =>
    rcases hstep with ⟨rfl, he⟩ | ⟨rfl, _⟩
    · by_cases hab : a = b
      · subst hab; exact False.elim (hb he)
      · omega
    · omega

private lemma horizReach_isolated {S : Set Edge} {y v x : ℤ}
    (hr : HorizReach S y v x)
    (hR : ((x, y), false) ∉ S) (hL : ((x - 1, y), false) ∉ S) :
    v = x := by
  rcases Relation.ReflTransGen.cases_tail hr with rfl | ⟨a, _, hstep⟩
  · rfl
  · rcases hstep with ⟨hx, he⟩ | ⟨ha, he⟩
    · have : a = x - 1 := by omega
      subst this
      exact False.elim (hL he)
    · exact False.elim (hR he)

private lemma nextU_max {n : ℕ} {R : ℤ} {s : Bool} {ω : Edge → Prop}
    (hu : hasU n R s ω) {v : ℤ} (hv_dom : domSet R s v) (hv_open : ω ((v, (n : ℤ)), true)) :
    v ≤ nextU n R s ω := by
  unfold hasU at hu
  unfold nextU
  cases s
  · simp only [Bool.false_eq_true, ↓reduceIte] at hu ⊢
    by_cases hR : ω ((R, (n : ℤ)), true)
    · rw [if_pos hR]
      exact hv_dom.1
    · rw [if_neg hR]
      rcases hu with hR' | hex
      · exact False.elim (hR hR')
      · rw [dif_pos hex]
        have hv_ne_R : v ≠ R := fun h => hR (h ▸ hv_open)
        have hv_ne_R1 : v ≠ R - 1 := hv_dom.2 rfl
        have hv_le : v ≤ R - 2 := by have := hv_dom.1; omega
        let k : ℕ := (R - 2 - v).toNat
        have hk_eq : R - 2 - (k : ℤ) = v := by omega
        have hk_open : ω ((R - 2 - (k : ℤ), (n : ℤ)), true) := hk_eq ▸ hv_open
        have hfind : Nat.find hex ≤ k := Nat.find_min' hex hk_open
        omega
  · simp only [↓reduceIte] at hu ⊢
    rw [dif_pos hu]
    have hv_le : v ≤ R := hv_dom.1
    let k : ℕ := (R - v).toNat
    have hk_eq : R - (k : ℤ) = v := by omega
    have hk_open : ω ((R - (k : ℤ), (n : ℤ)), true) := hk_eq ▸ hv_open
    have hfind : Nat.find hu ≤ k := Nat.find_min' hu hk_open
    omega

private lemma cluster_le_domSet (n : ℕ) {ω : Edge → Prop} (hG : Gn n ω) :
    ∀ x : ℤ, (x, (n : ℤ)) ∈ cluster {e | ω e} → domSet (Rn n ω) (sn n ω) x := by
  induction n with
  | zero =>
    intro x hx
    have h0 : good0 ω := hG
    have hR0_closed : ¬ ω ((R0 ω, 0), false) := by
      unfold R0
      rw [dif_pos h0]
      exact Nat.find_spec h0
    have hR0_nonneg : 0 ≤ R0 ω := by
      unfold R0
      rw [dif_pos h0]
      exact Nat.cast_nonneg _
    have hreach := cluster_level_zero hx
    refine ⟨horizReach_le hreach hR0_nonneg hR0_closed, fun h => by cases h⟩
  | succ n ih =>
    intro x hx
    rcases hG with ⟨hGn, hstepG⟩
    rcases hstepG with ⟨hu_ex, hh_ex⟩
    have hx' : (x, (n + 1 : ℤ)) ∈ cluster {e | ω e} := by simpa using hx
    rcases cluster_level_succ hx' with ⟨v, hv_cl, hv_open, hreach⟩
    have hv_dom : domSet (Rn n ω) (sn n ω) v := ih hGn v hv_cl
    let u := nextU n (Rn n ω) (sn n ω) ω
    have hvu : v ≤ u := nextU_max hu_ex hv_dom hv_open
    have hH_closed : ¬ ω ((u + (nextH n u ω : ℤ), (n + 1 : ℤ)), false) := by
      unfold nextH
      split_ifs with h
      · exact Nat.find_spec h
      · exact False.elim (h hh_ex)
    have hRn1 : Rn (n + 1) ω = u + (nextH n u ω : ℤ) := rfl
    have hsn1 : sn (n + 1) ω = nextS n (Rn n ω) (sn n ω) ω := rfl
    have hx_le : x ≤ Rn (n + 1) ω := by
      rw [hRn1]
      exact horizReach_le hreach (by omega) hH_closed
    refine ⟨hx_le, fun hs_false => ?_⟩
    rw [hsn1] at hs_false
    unfold nextS at hs_false
    dsimp only at hs_false
    have hnot : ¬ (ω ((u, (n + 1 : ℤ)), false) ∨
        ω ((u - 1, (n + 1 : ℤ)), false) ∨
        ω ((u - 2, (n + 1 : ℤ)), false) ∨
        ω ((u - 1, (n : ℤ)), true)) := by
      intro hor
      have : (@decide
        (ω ((u, (n + 1 : ℤ)), false) ∨
         ω ((u - 1, (n + 1 : ℤ)), false) ∨
         ω ((u - 2, (n + 1 : ℤ)), false) ∨
         ω ((u - 1, (n : ℤ)), true))
        (Classical.propDecidable _)) = true := @decide_eq_true _ (Classical.propDecidable _) hor
      rw [this] at hs_false
      cases hs_false
    push_neg at hnot
    rcases hnot with ⟨he1, he2, he3, he4⟩
    have hH0 : nextH n u ω = 0 := by
      unfold nextH
      split_ifs with h
      · exact Nat.eq_zero_of_le_zero (Nat.find_min' h (by simpa using he1))
      · rfl
    have hRn1_u : Rn (n + 1) ω = u := by
      rw [hRn1, hH0]; simp
    intro hx_eq
    rw [hRn1_u] at hx_eq
    subst hx_eq
    have hv_eq : v = u - 1 :=
      horizReach_isolated hreach he2 (by simpa [sub_sub] using he3)
    subst hv_eq
    exact he4 hv_open

/-! ### Section 4: Measurability of `stateSeq` and `Z` -/

private noncomputable def Z (n : ℕ) (ω : Edge → Prop) : ENNReal :=
  if Gn n ω then tZ (Rn n ω) * phiE (sn n ω) else 0

private lemma measurable_good0 : Measurable good0 := by
  have : good0 ⁻¹' {True} = ⋃ k : ℕ, {ω : Edge → Prop | ¬ ω (((k : ℤ), 0), false)} := by
    ext ω; simp [good0]
  intro s _
  by_cases hT : True ∈ s <;> by_cases hF : False ∈ s
  · have : good0 ⁻¹' s = Set.univ := by
      ext ω; simp only [Set.mem_preimage, Set.mem_univ, iff_true]
      by_cases hg : good0 ω
      · rwa [eq_true hg]
      · rwa [eq_false hg]
    rw [this]; exact MeasurableSet.univ
  · have : good0 ⁻¹' s = ⋃ k : ℕ, {ω : Edge → Prop | ¬ ω (((k : ℤ), 0), false)} := by
      ext ω; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_setOf_eq]
      constructor
      · intro h
        by_contra hng
        have hfalse : good0 ω = False := eq_false hng
        rw [hfalse] at h
        exact hF h
      · intro hg
        have htrue : good0 ω = True := eq_true hg
        rwa [htrue]
    rw [this]
    exact MeasurableSet.iUnion fun k => measurableSet_eval_false _
  · have : good0 ⁻¹' s = (⋃ k : ℕ, {ω : Edge → Prop | ¬ ω (((k : ℤ), 0), false)})ᶜ := by
      ext ω; simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_iUnion, Set.mem_setOf_eq]
      constructor
      · intro h hg
        have htrue : good0 ω = True := eq_true hg
        rw [htrue] at h
        exact hT h
      · intro hng
        have hfalse : good0 ω = False := eq_false hng
        rwa [hfalse]
    rw [this]
    exact (MeasurableSet.iUnion fun k => measurableSet_eval_false _).compl
  · have : good0 ⁻¹' s = ∅ := by
      ext ω; simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
      by_cases hg : good0 ω
      · rwa [eq_true hg]
      · rwa [eq_false hg]
    rw [this]; exact MeasurableSet.empty

private lemma measurable_prop_of_measurableSet {α : Type*} [MeasurableSpace α]
    {p : α → Prop} (hp : MeasurableSet {a | p a}) : Measurable p := by
  intro s _
  by_cases hT : True ∈ s <;> by_cases hF : False ∈ s
  · have : p ⁻¹' s = Set.univ := by
      ext a; simp only [Set.mem_preimage, Set.mem_univ, iff_true]
      by_cases h : p a
      · rwa [eq_true h]
      · rwa [eq_false h]
    rw [this]; exact MeasurableSet.univ
  · have : p ⁻¹' s = {a | p a} := by
      ext a; simp only [Set.mem_preimage, Set.mem_setOf_eq]
      constructor
      · intro ha; by_contra h; rw [eq_false h] at ha; exact hF ha
      · intro h; rwa [eq_true h]
    rw [this]; exact hp
  · have : p ⁻¹' s = {a | p a}ᶜ := by
      ext a; simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_setOf_eq]
      constructor
      · intro ha h; rw [eq_true h] at ha; exact hT ha
      · intro h; rwa [eq_false h]
    rw [this]; exact hp.compl
  · have : p ⁻¹' s = ∅ := by
      ext a; simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
      by_cases h : p a
      · rwa [eq_true h]
      · rwa [eq_false h]
    rw [this]; exact MeasurableSet.empty

private lemma measurable_natFind {α : Type*} [MeasurableSpace α]
    {P : ℕ → α → Prop} [∀ a, DecidablePred (fun k => P k a)]
    (hP : ∀ k, MeasurableSet {a | P k a}) :
    Measurable (fun a => if h : ∃ k, P k a then Nat.find h else 0) := by
  refine measurable_to_countable' (fun m => ?_)
  have hset : (fun a => if h : ∃ k, P k a then Nat.find h else 0) ⁻¹' {m} =
      (if m = 0 then (⋃ k, {a | P k a})ᶜ else ∅) ∪
      ({a | P m a} ∩ ⋂ j < m, {a | P j a}ᶜ) := by
    ext a
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_inter_iff,
      Set.mem_iInter, Set.mem_compl_iff, Set.mem_setOf_eq, Set.mem_iUnion]
    by_cases hex : ∃ k, P k a
    · rw [dif_pos hex]
      have hnotc : a ∉ (if m = 0 then (⋃ k, {a | P k a})ᶜ else ∅) := by
        split_ifs
        · simp [hex]
        · simp
      simp only [hnotc, false_or]
      constructor
      · intro hfind
        subst hfind
        exact ⟨Nat.find_spec hex, fun j hj => Nat.find_min hex hj⟩
      · rintro ⟨hm, hmin⟩
        exact le_antisymm (Nat.find_min' hex hm)
          (not_lt.mp fun hlt => hmin (Nat.find hex) hlt (Nat.find_spec hex))
    · rw [dif_neg hex]
      have hnotm : ¬ P m a := fun hm => hex ⟨m, hm⟩
      simp only [hnotm, false_and, or_false]
      split_ifs with hm0
      · subst hm0; simp; intro i hi; exact hex ⟨i, hi⟩
      · simp [Ne.symm hm0]
  rw [hset]
  refine MeasurableSet.union ?_ ?_
  · split_ifs
    · exact (MeasurableSet.iUnion hP).compl
    · exact MeasurableSet.empty
  · exact (hP m).inter (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => (hP j).compl)

private lemma measurable_nextU (n : ℕ) (R : ℤ) (s : Bool) :
    Measurable (nextU n R s) := by
  unfold nextU
  cases s
  · simp only [Bool.false_eq_true, ↓reduceIte]
    refine Measurable.ite (measurableSet_eval_true ((R, (n : ℤ)), true)) measurable_const ?_
    have hf : Measurable (fun ω : Edge → Prop =>
        if h : ∃ d : ℕ, ω ((R - 2 - (d : ℤ), (n : ℤ)), true) then Nat.find h else 0) :=
      measurable_natFind (fun d => measurableSet_eval_true _)
    have hcomp : (fun ω : Edge → Prop =>
        if h : ∃ d : ℕ, ω ((R - 2 - (d : ℤ), (n : ℤ)), true) then R - 2 - (Nat.find h : ℤ) else R) =
        (fun ω => if (∃ d : ℕ, ω ((R - 2 - (d : ℤ), (n : ℤ)), true)) then
          R - 2 - ((if h : ∃ d : ℕ, ω ((R - 2 - (d : ℤ), (n : ℤ)), true) then Nat.find h else 0 : ℕ) : ℤ)
          else R) := by
      ext ω; split_ifs <;> rfl
    rw [hcomp]
    have hms : MeasurableSet {ω : Edge → Prop | ∃ d : ℕ, ω ((R - 2 - (d : ℤ), (n : ℤ)), true)} := by
      have : {ω : Edge → Prop | ∃ d : ℕ, ω ((R - 2 - (d : ℤ), (n : ℤ)), true)} =
          ⋃ d : ℕ, {ω : Edge → Prop | ω ((R - 2 - (d : ℤ), (n : ℤ)), true)} := by ext ω; simp
      rw [this]; exact MeasurableSet.iUnion fun d => measurableSet_eval_true _
    refine Measurable.ite hms ?_ measurable_const
    exact measurable_const.sub (measurable_of_countable _ |>.comp hf)
  · simp only [↓reduceIte]
    have hf : Measurable (fun ω : Edge → Prop =>
        if h : ∃ d : ℕ, ω ((R - (d : ℤ), (n : ℤ)), true) then Nat.find h else 0) :=
      measurable_natFind (fun d => measurableSet_eval_true _)
    have hcomp : (fun ω : Edge → Prop =>
        if h : ∃ d : ℕ, ω ((R - (d : ℤ), (n : ℤ)), true) then R - (Nat.find h : ℤ) else R) =
        (fun ω => if (∃ d : ℕ, ω ((R - (d : ℤ), (n : ℤ)), true)) then
          R - ((if h : ∃ d : ℕ, ω ((R - (d : ℤ), (n : ℤ)), true) then Nat.find h else 0 : ℕ) : ℤ)
          else R) := by
      ext ω; split_ifs <;> rfl
    rw [hcomp]
    have hms : MeasurableSet {ω : Edge → Prop | ∃ d : ℕ, ω ((R - (d : ℤ), (n : ℤ)), true)} := by
      have : {ω : Edge → Prop | ∃ d : ℕ, ω ((R - (d : ℤ), (n : ℤ)), true)} =
          ⋃ d : ℕ, {ω : Edge → Prop | ω ((R - (d : ℤ), (n : ℤ)), true)} := by ext ω; simp
      rw [this]; exact MeasurableSet.iUnion fun d => measurableSet_eval_true _
    refine Measurable.ite hms ?_ measurable_const
    exact measurable_const.sub (measurable_of_countable _ |>.comp hf)

private lemma measurable_nextH_fixed (n : ℕ) (u : ℤ) :
    Measurable (nextH n u) := by
  change Measurable (fun ω : Edge → Prop => if h : ∃ m : ℕ, ¬ ω ((u + (m : ℤ), (n + 1 : ℤ)), false) then Nat.find h else 0)
  exact measurable_natFind (fun m => measurableSet_eval_false _)

private lemma measurable_step_triple (n : ℕ) (R : ℤ) (s : Bool) :
    Measurable (fun ω : Edge → Prop => (nextR n R s ω, nextS n R s ω, stepGood n R s ω)) := by
  have hU : Measurable (nextU n R s) := measurable_nextU n R s
  have hpair : Measurable (fun ω : Edge → Prop => (nextU n R s ω, ω)) :=
    hU.prodMk measurable_id
  have hH : Measurable (fun ω : Edge → Prop => nextH n (nextU n R s ω) ω) :=
    (measurable_from_prod_countable_left (f := fun p : ℤ × (Edge → Prop) => nextH n p.1 p.2)
      (fun u => measurable_nextH_fixed n u)).comp hpair
  have hR' : Measurable (nextR n R s) :=
    hU.add ((measurable_of_countable _).comp hH)
  have hS' : Measurable (nextS n R s) := by
    have haux : Measurable (fun p : ℤ × (Edge → Prop) =>
        @decide
          (p.2 ((p.1, (n + 1 : ℤ)), false) ∨
           p.2 ((p.1 - 1, (n + 1 : ℤ)), false) ∨
           p.2 ((p.1 - 2, (n + 1 : ℤ)), false) ∨
           p.2 ((p.1 - 1, (n : ℤ)), true))
          (Classical.propDecidable _)) := by
      refine measurable_from_prod_countable_left (fun u => ?_)
      have hset : MeasurableSet {ω : Edge → Prop |
          ω ((u, (n + 1 : ℤ)), false) ∨
          ω ((u - 1, (n + 1 : ℤ)), false) ∨
          ω ((u - 2, (n + 1 : ℤ)), false) ∨
          ω ((u - 1, (n : ℤ)), true)} := by
        have h1 : {ω : Edge → Prop |
            ω ((u, (n + 1 : ℤ)), false) ∨
            ω ((u - 1, (n + 1 : ℤ)), false) ∨
            ω ((u - 2, (n + 1 : ℤ)), false) ∨
            ω ((u - 1, (n : ℤ)), true)} =
          (({ω | ω ((u, (n + 1 : ℤ)), false)} ∪ {ω | ω ((u - 1, (n + 1 : ℤ)), false)}) ∪
            {ω | ω ((u - 2, (n + 1 : ℤ)), false)}) ∪ {ω | ω ((u - 1, (n : ℤ)), true)} := by
          ext ω; simp; tauto
        rw [h1]
        exact (((measurableSet_eval_true _).union (measurableSet_eval_true _)).union
          (measurableSet_eval_true _)).union (measurableSet_eval_true _)
      have hprop := measurable_prop_of_measurableSet hset
      exact (measurable_of_countable (fun P : Prop => @decide P (Classical.propDecidable P))).comp hprop
    exact haux.comp hpair
  have hhasU : Measurable (hasU n R s) := by
    apply measurable_prop_of_measurableSet
    unfold hasU
    cases s
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have h1 : {a : Edge → Prop | a ((R, (n : ℤ)), true) ∨ ∃ d : ℕ, a ((R - 2 - (d : ℤ), (n : ℤ)), true)} =
          {a | a ((R, (n : ℤ)), true)} ∪ ⋃ d : ℕ, {a | a ((R - 2 - (d : ℤ), (n : ℤ)), true)} := by
        ext ω; simp
      rw [h1]
      exact (measurableSet_eval_true _).union (MeasurableSet.iUnion fun d => measurableSet_eval_true _)
    · simp only [↓reduceIte]
      have h1 : {a : Edge → Prop | ∃ d : ℕ, a ((R - (d : ℤ), (n : ℤ)), true)} =
          ⋃ d : ℕ, {a | a ((R - (d : ℤ), (n : ℤ)), true)} := by
        ext ω; simp
      rw [h1]
      exact MeasurableSet.iUnion fun d => measurableSet_eval_true _
  have hhasH : Measurable (fun ω : Edge → Prop => hasH n (nextU n R s ω) ω) := by
    have haux : Measurable (fun p : ℤ × (Edge → Prop) => hasH n p.1 p.2) :=
      measurable_from_prod_countable_left (fun u => by
        apply measurable_prop_of_measurableSet
        have h1 : {a : Edge → Prop | hasH n u a} =
            ⋃ m : ℕ, {a | ¬ a ((u + (m : ℤ), (n + 1 : ℤ)), false)} := by
          ext ω; simp [hasH]
        rw [h1]
        exact MeasurableSet.iUnion fun m => measurableSet_eval_false _)
    exact haux.comp hpair
  have hG' : Measurable (stepGood n R s) :=
    (measurable_of_countable (fun p : Prop × Prop => p.1 ∧ p.2)).comp (hhasU.prodMk hhasH)
  exact hR'.prodMk (hS'.prodMk hG')

private lemma measurable_stateSeq (n : ℕ) : Measurable (stateSeq n) := by
  induction n with
  | zero =>
    have hR0 : Measurable R0 := by
      have hf : Measurable (fun ω : Edge → Prop => if h : good0 ω then Nat.find h else 0) :=
        measurable_natFind (P := fun k (ω : Edge → Prop) => ¬ ω (((k : ℤ), 0), false))
          (fun k => measurableSet_eval_false _)
      have hcomp : R0 = fun ω =>
          if good0 ω then ((if h : good0 ω then Nat.find h else 0 : ℕ) : ℤ) else 0 := by
        ext ω; unfold R0; split_ifs <;> rfl
      rw [hcomp]
      have hms : MeasurableSet {ω : Edge → Prop | good0 ω} := by
        have h1 : {ω : Edge → Prop | good0 ω} = ⋃ k : ℕ, {ω | ¬ ω (((k : ℤ), 0), false)} := by
          ext ω; simp [good0]
        rw [h1]; exact MeasurableSet.iUnion fun k => measurableSet_eval_false _
      refine Measurable.ite hms ?_ measurable_const
      exact (measurable_of_countable _).comp hf
    exact hR0.prodMk (measurable_const.prodMk measurable_good0)
  | succ n ih =>
    have hpair : Measurable (fun ω : Edge → Prop => (stateSeq n ω, ω)) :=
      ih.prodMk measurable_id
    have haux : Measurable (fun p : (ℤ × Bool × Prop) × (Edge → Prop) =>
        (nextR n p.1.1 p.1.2.1 p.2,
         nextS n p.1.1 p.1.2.1 p.2,
         p.1.2.2 ∧ stepGood n p.1.1 p.1.2.1 p.2)) := by
      refine measurable_from_prod_countable_left (fun st => ?_)
      have ht := measurable_step_triple n st.1 st.2.1
      have hf : Measurable (fun q : ℤ × Bool × Prop => (q.1, q.2.1, st.2.2 ∧ q.2.2)) :=
        measurable_of_countable _
      exact hf.comp ht
    exact haux.comp hpair

private lemma measurable_Z (n : ℕ) : Measurable (Z n) := by
  have hf : Measurable (fun st : ℤ × Bool × Prop => if st.2.2 then tZ st.1 * phiE st.2.1 else 0) :=
    measurable_of_countable _
  exact hf.comp (measurable_stateSeq n)

/-! ### Section 5: Nullity of `BadH` and `BadV`, hence `Gn` holds almost surely -/

private def BadH : Set (Edge → Prop) :=
  ⋃ (u : ℤ) (y : ℕ), {ω | ∀ m : ℕ, ω ((u + (m : ℤ), (y : ℤ)), false)}

private def BadV : Set (Edge → Prop) :=
  ⋃ (R : ℤ) (y : ℕ), {ω | ∀ d : ℕ, ¬ ω ((R - (d : ℤ), (y : ℤ)), true)}

private lemma μPi_BadH_zero : μPi Edge BadH = 0 := by
  unfold BadH
  refine measure_iUnion_null fun u => measure_iUnion_null fun y => ?_
  have hle : ∀ N : ℕ, μPi Edge {ω | ∀ m : ℕ, ω ((u + (m : ℤ), (y : ℤ)), false)} ≤ pE ^ N := by
    intro N
    let A : Finset Edge := (Finset.range N).image (fun m : ℕ => ((u + (m : ℤ), (y : ℤ)), false))
    have hcard : A.card = N := by
      rw [Finset.card_image_of_injective]
      · exact Finset.card_range N
      · intro a b hab
        have h1 : u + (a : ℤ) = u + (b : ℤ) := congrArg (fun e : Edge => e.1.1) hab
        omega
    have hsub : {ω : Edge → Prop | ∀ m : ℕ, ω ((u + (m : ℤ), (y : ℤ)), false)} ⊆
        {ω : Edge → Prop | (∀ a ∈ A, ω a) ∧ (∀ b ∈ (∅ : Finset Edge), ¬ ω b)} := by
      intro ω hω
      refine ⟨fun a ha => ?_, fun _ hb => (by cases hb)⟩
      rcases Finset.mem_image.mp ha with ⟨m, _, rfl⟩
      exact hω m
    calc
      μPi Edge {ω | ∀ m : ℕ, ω ((u + (m : ℤ), (y : ℤ)), false)}
          ≤ μPi Edge {ω | (∀ a ∈ A, ω a) ∧ (∀ b ∈ (∅ : Finset Edge), ¬ ω b)} := measure_mono hsub
      _ = pE ^ A.card * qE ^ (∅ : Finset Edge).card := μPi_open_closed A ∅ (Finset.disjoint_empty_right A)
      _ = pE ^ N := by rw [hcard]; simp
  have htend : Tendsto (fun N : ℕ => pE ^ N) atTop (nhds 0) := by
    have hp1 : pE < 1 := by
      unfold pE
      rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr pR_lt_one
    exact ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hp1
  exact le_zero_iff.mp (ge_of_tendsto htend (Eventually.of_forall hle))

private lemma μPi_BadV_zero : μPi Edge BadV = 0 := by
  unfold BadV
  refine measure_iUnion_null fun R => measure_iUnion_null fun y => ?_
  have hle : ∀ N : ℕ, μPi Edge {ω | ∀ d : ℕ, ¬ ω ((R - (d : ℤ), (y : ℤ)), true)} ≤ qE ^ N := by
    intro N
    let B : Finset Edge := (Finset.range N).image (fun d : ℕ => ((R - (d : ℤ), (y : ℤ)), true))
    have hcard : B.card = N := by
      rw [Finset.card_image_of_injective]
      · exact Finset.card_range N
      · intro a b hab
        have h1 : R - (a : ℤ) = R - (b : ℤ) := congrArg (fun e : Edge => e.1.1) hab
        omega
    have hsub : {ω : Edge → Prop | ∀ d : ℕ, ¬ ω ((R - (d : ℤ), (y : ℤ)), true)} ⊆
        {ω : Edge → Prop | (∀ a ∈ (∅ : Finset Edge), ω a) ∧ (∀ b ∈ B, ¬ ω b)} := by
      intro ω hω
      refine ⟨fun _ ha => (by cases ha), fun b hb => ?_⟩
      rcases Finset.mem_image.mp hb with ⟨d, _, rfl⟩
      exact hω d
    calc
      μPi Edge {ω | ∀ d : ℕ, ¬ ω ((R - (d : ℤ), (y : ℤ)), true)}
          ≤ μPi Edge {ω | (∀ a ∈ (∅ : Finset Edge), ω a) ∧ (∀ b ∈ B, ¬ ω b)} := measure_mono hsub
      _ = pE ^ (∅ : Finset Edge).card * qE ^ B.card := μPi_open_closed ∅ B (Finset.disjoint_empty_left B)
      _ = qE ^ N := by rw [hcard]; simp
  have htend : Tendsto (fun N : ℕ => qE ^ N) atTop (nhds 0) := by
    have hq1 : qE < 1 := by
      unfold qE
      rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr qR_lt_one
    exact ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hq1
  exact le_zero_iff.mp (ge_of_tendsto htend (Eventually.of_forall hle))

private lemma not_bad_imp_Gn {ω : Edge → Prop} (hH : ω ∉ BadH) (hV : ω ∉ BadV) :
    ∀ n : ℕ, Gn n ω := by
  have hH' : ∀ (u : ℤ) (y : ℕ), ∃ m : ℕ, ¬ ω ((u + (m : ℤ), (y : ℤ)), false) := by
    intro u y
    by_contra hall
    push_neg at hall
    exact hH (Set.mem_iUnion.mpr ⟨u, Set.mem_iUnion.mpr ⟨y, hall⟩⟩)
  have hV' : ∀ (R : ℤ) (y : ℕ), ∃ d : ℕ, ω ((R - (d : ℤ), (y : ℤ)), true) := by
    intro R y
    by_contra hall
    push_neg at hall
    exact hV (Set.mem_iUnion.mpr ⟨R, Set.mem_iUnion.mpr ⟨y, hall⟩⟩)
  intro n
  induction n with
  | zero =>
    simpa [Gn, stateSeq, good0] using hH' 0 0
  | succ n ih =>
    refine ⟨ih, ?_, ?_⟩
    · change hasU n (Rn n ω) (sn n ω) ω
      unfold hasU
      cases sn n ω
      · right; exact hV' (Rn n ω - 2) n
      · exact hV' (Rn n ω) n
    · change hasH n (nextU n (Rn n ω) (sn n ω) ω) ω
      simpa [hasH] using hH' (nextU n (Rn n ω) (sn n ω) ω) (n + 1)

/-! ### Section 6: Exact lintegral of `Z 0` and one-step contraction -/

private lemma lintegral_Z_zero :
    ∫⁻ ω, Z 0 ω ∂(μPi Edge) = ENNReal.ofReal (qR / (1 - pR * tR)) * phiE true := by
  let E0 : ℕ → Set (Edge → Prop) := fun k =>
    {ω | (∀ j < k, ω (((j : ℤ), 0), false)) ∧ ¬ ω (((k : ℤ), 0), false)}
  have hE0_meas : ∀ k, MeasurableSet (E0 k) := by
    intro k
    have hset : E0 k = (⋂ j : ℕ, ⋂ (_ : j < k), {ω : Edge → Prop | ω (((j : ℤ), 0), false)}) ∩
        {ω : Edge → Prop | ¬ ω (((k : ℤ), 0), false)} := by
      ext ω; simp [E0]
    rw [hset]
    exact (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => measurableSet_eval_true _).inter
      (measurableSet_eval_false _)
  have hE0_vol : ∀ k, μPi Edge (E0 k) = pE ^ k * qE := by
    intro k
    let A : Finset Edge := (Finset.range k).image (fun j : ℕ => (((j : ℤ), 0), false))
    let B : Finset Edge := {(((k : ℤ), 0), false)}
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_singleton_right]
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨j, hj, heq⟩
      rw [Finset.mem_range] at hj
      have h1 : (j : ℤ) = (k : ℤ) := congrArg (fun e : Edge => e.1.1) heq
      omega
    have hcardA : A.card = k := by
      rw [Finset.card_image_of_injective]
      · exact Finset.card_range k
      · intro a b hab
        have h1 : (a : ℤ) = (b : ℤ) := congrArg (fun e : Edge => e.1.1) hab
        omega
    have hset : E0 k = {ω | (∀ a ∈ A, ω a) ∧ (∀ b ∈ B, ¬ ω b)} := by
      ext ω
      simp only [E0, A, B, Set.mem_setOf_eq, Finset.mem_image, Finset.mem_range,
        Finset.mem_singleton, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
        forall_eq]
    rw [hset, μPi_open_closed A B hdisj, hcardA]
    simp [B]
  have hZ0 : Z 0 = fun ω => ∑' k : ℕ, (E0 k).indicator (fun _ => tZ (k : ℤ) * phiE true) ω := by
    ext ω
    unfold Z Gn Rn sn stateSeq
    dsimp only
    by_cases hg : good0 ω
    · rw [if_pos hg]
      let k0 := Nat.find hg
      have hR0 : R0 ω = (k0 : ℤ) := by unfold R0; rw [dif_pos hg]
      rw [hR0]
      symm
      rw [tsum_eq_single k0]
      · rw [Set.indicator_of_mem]
        exact ⟨fun j hj => not_not.mp (Nat.find_min hg hj), Nat.find_spec hg⟩
      · intro k hk
        rw [Set.indicator_of_notMem]
        rintro ⟨h1, h2⟩
        rcases lt_or_gt_of_ne hk with hlt | hgt
        · exact Nat.find_min hg hlt h2
        · exact Nat.find_spec hg (h1 k0 hgt)
    · rw [if_neg hg]
      symm
      rw [ENNReal.tsum_eq_zero]
      intro k
      rw [Set.indicator_of_notMem]
      rintro ⟨_, h2⟩
      exact hg ⟨k, h2⟩
  rw [hZ0, lintegral_tsum (fun k => (measurable_const.indicator (hE0_meas k)).aemeasurable)]
  simp_rw [lintegral_indicator_const (hE0_meas _), hE0_vol, tZ_natCast]
  have hterm : ∀ k : ℕ, (ENNReal.ofReal tR) ^ k * phiE true * (pE ^ k * qE) =
      (qE * phiE true) * (ENNReal.ofReal (pR * tR)) ^ k := by
    intro k
    have hpt : ENNReal.ofReal (pR * tR) = pE * ENNReal.ofReal tR :=
      ENNReal.ofReal_mul (le_of_lt pR_pos)
    rw [hpt, mul_pow]
    ring
  simp_rw [hterm]
  rw [ENNReal.tsum_mul_left, tsum_geom_ofReal (by positivity [pR_pos, tR_pos]) pR_mul_tR_lt_one]
  unfold qE
  rw [mul_right_comm, ← ENNReal.ofReal_mul (le_of_lt qR_pos), div_eq_mul_inv]

private lemma lintegral_u_factor (n : ℕ) (R : ℤ) (s : Bool)
    (G : ℤ → (Edge → Prop) → ENNReal)
    (hG_meas : ∀ u, Measurable (G u))
    (c : ENNReal)
    (hG_eval : ∀ (u : ℤ) (B_hi : Finset Edge),
      (∀ e ∈ B_hi, e.2 = true ∧ e.1.2 = (n : ℤ) ∧ u < e.1.1) →
      ∫⁻ ω, ({ω | ω ((u, (n : ℤ)), true) ∧ ∀ b ∈ B_hi, ¬ ω b}).indicator (G u) ω ∂(μPi Edge) =
        pE * qE ^ B_hi.card * c) :
    ∫⁻ ω, (if hasU n R s ω then tZ (nextU n R s ω) * G (nextU n R s ω) ω else 0) ∂(μPi Edge) =
      tZ R * phiE s * c := by
  cases s
  · -- s = false: case u = R, plus u = R - 2 - d (d : ℕ)
    let E_top : Set (Edge → Prop) := {ω | ω ((R, (n : ℤ)), true)}
    let E_d : ℕ → Set (Edge → Prop) := fun d =>
      {ω | ¬ ω ((R, (n : ℤ)), true) ∧
           (∀ j < d, ¬ ω ((R - 2 - (j : ℤ), (n : ℤ)), true)) ∧
           ω ((R - 2 - (d : ℤ), (n : ℤ)), true)}
    have hEtop_meas : MeasurableSet E_top := measurableSet_eval_true _
    have hEd_meas : ∀ d, MeasurableSet (E_d d) := by
      intro d
      have hset : E_d d = {ω : Edge → Prop | ¬ ω ((R, (n : ℤ)), true)} ∩
          ((⋂ j : ℕ, ⋂ (_ : j < d), {ω : Edge → Prop | ¬ ω ((R - 2 - (j : ℤ), (n : ℤ)), true)}) ∩
           {ω : Edge → Prop | ω ((R - 2 - (d : ℤ), (n : ℤ)), true)}) := by
        ext ω; simp [E_d]
      rw [hset]
      exact (measurableSet_eval_false _).inter
        ((MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => measurableSet_eval_false _).inter
          (measurableSet_eval_true _))
    have hsplit : (fun ω => if hasU n R false ω then tZ (nextU n R false ω) * G (nextU n R false ω) ω else 0) =
        fun ω =>
          E_top.indicator (fun ω => tZ R * G R ω) ω +
          ∑' d : ℕ, (E_d d).indicator (fun ω => tZ (R - 2 - (d : ℤ)) * G (R - 2 - (d : ℤ)) ω) ω := by
      ext ω
      by_cases hR : ω ((R, (n : ℤ)), true)
      · have hhas : hasU n R false ω := Or.inl hR
        have hu : nextU n R false ω = R := by unfold nextU; simp [hR]
        rw [if_pos hhas, hu, Set.indicator_of_mem (show ω ∈ E_top from hR)]
        have hsum0 : (∑' d : ℕ, (E_d d).indicator (fun ω => tZ (R - 2 - (d : ℤ)) * G (R - 2 - (d : ℤ)) ω) ω) = 0 := by
          rw [ENNReal.tsum_eq_zero]
          intro d
          rw [Set.indicator_of_notMem]
          rintro ⟨hnotR, _⟩
          exact hnotR hR
        rw [hsum0, add_zero]
      · rw [Set.indicator_of_notMem (show ω ∉ E_top from hR), zero_add]
        by_cases hex : ∃ d : ℕ, ω ((R - 2 - (d : ℤ), (n : ℤ)), true)
        · have hhas : hasU n R false ω := Or.inr hex
          let d0 := Nat.find hex
          have hu : nextU n R false ω = R - 2 - (d0 : ℤ) := by
            unfold nextU; simp [hR, dif_pos hex, d0]
          rw [if_pos hhas, hu]
          symm
          rw [tsum_eq_single d0]
          · rw [Set.indicator_of_mem]
            exact ⟨hR, fun j hj => Nat.find_min hex hj, Nat.find_spec hex⟩
          · intro d hd
            rw [Set.indicator_of_notMem]
            rintro ⟨_, h1, h2⟩
            rcases lt_or_gt_of_ne hd with hlt | hgt
            · exact Nat.find_min hex hlt h2
            · exact h1 d0 hgt (Nat.find_spec hex)
        · have hhas : ¬ hasU n R false ω := by
            unfold hasU; simp [hR, hex]
          rw [if_neg hhas]
          symm
          rw [ENNReal.tsum_eq_zero]
          intro d
          rw [Set.indicator_of_notMem]
          rintro ⟨_, _, h2⟩
          exact hex ⟨d, h2⟩
    rw [hsplit, lintegral_add_left (f := fun ω => E_top.indicator (fun ω => tZ R * G R ω) ω)
      ((measurable_const.mul (hG_meas R)).indicator hEtop_meas)]
    rw [lintegral_tsum (f := fun d ω => (E_d d).indicator (fun ω => tZ (R - 2 - (d : ℤ)) * G (R - 2 - (d : ℤ)) ω) ω)
      (fun d => ((measurable_const.mul (hG_meas _)).indicator (hEd_meas d)).aemeasurable)]
    -- Top term
    have htop_eq : ∫⁻ ω, E_top.indicator (fun ω => tZ R * G R ω) ω ∂(μPi Edge) = tZ R * (pE * c) := by
      have hset : {ω : Edge → Prop | ω ((R, (n : ℤ)), true) ∧ ∀ b ∈ (∅ : Finset Edge), ¬ ω b} = E_top := by
        ext ω; simp [E_top]
      have hind : E_top.indicator (fun ω => tZ R * G R ω) =
          fun ω => tZ R * ({ω | ω ((R, (n : ℤ)), true) ∧ ∀ b ∈ (∅ : Finset Edge), ¬ ω b}).indicator (G R) ω := by
        ext ω; rw [hset]
        by_cases h : ω ∈ E_top
        · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
        · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, mul_zero]
      rw [hind]
      dsimp only
      rw [lintegral_const_mul _ ((hG_meas R).indicator (hset.symm ▸ hEtop_meas))]
      have hev := hG_eval R ∅ (fun _ hb => by cases hb)
      simp only [Finset.card_empty, pow_zero, mul_one] at hev
      rw [hev]
    -- Each d term
    have hd_eq : ∀ d : ℕ,
        ∫⁻ ω, (E_d d).indicator (fun ω => tZ (R - 2 - (d : ℤ)) * G (R - 2 - (d : ℤ)) ω) ω ∂(μPi Edge) =
          tZ R * (tZ (-2) * pE * qE * c) * (qE * ENNReal.ofReal tR⁻¹) ^ d := by
      intro d
      let B_hi : Finset Edge := insert ((R, (n : ℤ)), true)
        ((Finset.range d).image (fun j : ℕ => ((R - 2 - (j : ℤ), (n : ℤ)), true)))
      have hcardB : B_hi.card = d + 1 := by
        rw [Finset.card_insert_of_notMem]
        · rw [Finset.card_image_of_injective, Finset.card_range]
          intro a b hab
          have h1 : R - 2 - (a : ℤ) = R - 2 - (b : ℤ) := congrArg (fun e : Edge => e.1.1) hab
          omega
        · intro hmem
          rcases Finset.mem_image.mp hmem with ⟨j, _, heq⟩
          have h1 : R - 2 - (j : ℤ) = R := congrArg (fun e : Edge => e.1.1) heq
          omega
      have hB_gt : ∀ e ∈ B_hi, e.2 = true ∧ e.1.2 = (n : ℤ) ∧ R - 2 - (d : ℤ) < e.1.1 := by
        intro e he
        rcases Finset.mem_insert.mp he with rfl | himg
        · exact ⟨rfl, rfl, by dsimp; omega⟩
        · rcases Finset.mem_image.mp himg with ⟨j, hj, rfl⟩
          rw [Finset.mem_range] at hj
          exact ⟨rfl, rfl, by dsimp; omega⟩
      have hEd_eq : E_d d = {ω | ω ((R - 2 - (d : ℤ), (n : ℤ)), true) ∧ ∀ b ∈ B_hi, ¬ ω b} := by
        ext ω
        simp only [E_d, B_hi, Set.mem_setOf_eq, Finset.mem_insert, Finset.mem_image,
          Finset.mem_range, forall_eq_or_imp, forall_exists_index, and_imp,
          forall_apply_eq_imp_iff₂]
        tauto
      have hind : (E_d d).indicator (fun ω => tZ (R - 2 - (d : ℤ)) * G (R - 2 - (d : ℤ)) ω) =
          fun ω => tZ (R - 2 - (d : ℤ)) *
            ({ω | ω ((R - 2 - (d : ℤ), (n : ℤ)), true) ∧ ∀ b ∈ B_hi, ¬ ω b}).indicator (G (R - 2 - (d : ℤ))) ω := by
        ext ω; rw [hEd_eq]
        by_cases h : ω ∈ {ω | ω ((R - 2 - (d : ℤ), (n : ℤ)), true) ∧ ∀ b ∈ B_hi, ¬ ω b}
        · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
        · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, mul_zero]
      rw [hind, lintegral_const_mul _ ((hG_meas _).indicator (hEd_eq ▸ hEd_meas d))]
      rw [hG_eval (R - 2 - (d : ℤ)) B_hi hB_gt, hcardB]
      have ht_split : tZ (R - 2 - (d : ℤ)) = tZ R * tZ (-2) * (ENNReal.ofReal tR⁻¹) ^ d := by
        rw [tZ_sub, tZ_sub, tZ_neg_natCast]
      rw [ht_split, pow_succ, mul_pow]
      ring
    rw [htop_eq]
    simp_rw [hd_eq]
    rw [ENNReal.tsum_mul_left]
    have hqt : qE * ENNReal.ofReal tR⁻¹ = ENNReal.ofReal (qR * tR⁻¹) := by
      unfold qE; rw [ENNReal.ofReal_mul (le_of_lt qR_pos)]
    rw [hqt, tsum_geom_ofReal (by positivity [qR_pos, tR_pos]) qR_mul_tR_inv_lt_one]
    have hphi : tZ R * (pE * c) + tZ R * (tZ (-2) * pE * qE * c) * ENNReal.ofReal (1 - qR * tR⁻¹)⁻¹ =
        tZ R * (pE + tZ (-2) * pE * qE * ENNReal.ofReal (1 - qR * tR⁻¹)⁻¹) * c := by ring
    rw [hphi]
    congr 2
    unfold phiE pE qE tZ
    have h1 : tR ^ (-2 : ℤ) = (tR ^ 2)⁻¹ := by norm_num [tR]
    rw [h1]
    rw [← ENNReal.ofReal_mul (by positivity [tR_pos]),
        ← ENNReal.ofReal_mul (by positivity [tR_pos, pR_pos]),
        ← ENNReal.ofReal_mul (by positivity [tR_pos, pR_pos, qR_pos]),
        ← ENNReal.ofReal_add (le_of_lt pR_pos) (by
          have : 0 < 1 - qR * tR⁻¹ := by linarith [qR_mul_tR_inv_lt_one]
          positivity [tR_pos, pR_pos, qR_pos])]
    congr 1
    norm_num [phiR, pR, qR, tR]
  · -- s = true: u = R - d (d : ℕ)
    let E_d : ℕ → Set (Edge → Prop) := fun d =>
      {ω | (∀ j < d, ¬ ω ((R - (j : ℤ), (n : ℤ)), true)) ∧
           ω ((R - (d : ℤ), (n : ℤ)), true)}
    have hEd_meas : ∀ d, MeasurableSet (E_d d) := by
      intro d
      have hset : E_d d =
          (⋂ j : ℕ, ⋂ (_ : j < d), {ω : Edge → Prop | ¬ ω ((R - (j : ℤ), (n : ℤ)), true)}) ∩
          {ω : Edge → Prop | ω ((R - (d : ℤ), (n : ℤ)), true)} := by
        ext ω; simp [E_d]
      rw [hset]
      exact (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => measurableSet_eval_false _).inter
        (measurableSet_eval_true _)
    have hsplit : (fun ω => if hasU n R true ω then tZ (nextU n R true ω) * G (nextU n R true ω) ω else 0) =
        fun ω => ∑' d : ℕ, (E_d d).indicator (fun ω => tZ (R - (d : ℤ)) * G (R - (d : ℤ)) ω) ω := by
      ext ω
      by_cases hex : ∃ d : ℕ, ω ((R - (d : ℤ), (n : ℤ)), true)
      · have hhas : hasU n R true ω := hex
        let d0 := Nat.find hex
        have hu : nextU n R true ω = R - (d0 : ℤ) := by
          unfold nextU; simp [dif_pos hex, d0]
        rw [if_pos hhas, hu]
        symm
        rw [tsum_eq_single d0]
        · rw [Set.indicator_of_mem]
          exact ⟨fun j hj => Nat.find_min hex hj, Nat.find_spec hex⟩
        · intro d hd
          rw [Set.indicator_of_notMem]
          rintro ⟨h1, h2⟩
          rcases lt_or_gt_of_ne hd with hlt | hgt
          · exact Nat.find_min hex hlt h2
          · exact h1 d0 hgt (Nat.find_spec hex)
      · have hhas : ¬ hasU n R true ω := hex
        rw [if_neg hhas]
        symm
        rw [ENNReal.tsum_eq_zero]
        intro d
        rw [Set.indicator_of_notMem]
        rintro ⟨_, h2⟩
        exact hex ⟨d, h2⟩
    rw [hsplit, lintegral_tsum (f := fun d ω => (E_d d).indicator (fun ω => tZ (R - (d : ℤ)) * G (R - (d : ℤ)) ω) ω)
      (fun d => ((measurable_const.mul (hG_meas _)).indicator (hEd_meas d)).aemeasurable)]
    have hd_eq : ∀ d : ℕ,
        ∫⁻ ω, (E_d d).indicator (fun ω => tZ (R - (d : ℤ)) * G (R - (d : ℤ)) ω) ω ∂(μPi Edge) =
          tZ R * (pE * c) * (qE * ENNReal.ofReal tR⁻¹) ^ d := by
      intro d
      let B_hi : Finset Edge := (Finset.range d).image (fun j : ℕ => ((R - (j : ℤ), (n : ℤ)), true))
      have hcardB : B_hi.card = d := by
        rw [Finset.card_image_of_injective]
        · exact Finset.card_range d
        · intro a b hab
          have h1 : R - (a : ℤ) = R - (b : ℤ) := congrArg (fun e : Edge => e.1.1) hab
          omega
      have hB_gt : ∀ e ∈ B_hi, e.2 = true ∧ e.1.2 = (n : ℤ) ∧ R - (d : ℤ) < e.1.1 := by
        intro e he
        rcases Finset.mem_image.mp he with ⟨j, hj, rfl⟩
        rw [Finset.mem_range] at hj
        exact ⟨rfl, rfl, by dsimp; omega⟩
      have hEd_eq : E_d d = {ω | ω ((R - (d : ℤ), (n : ℤ)), true) ∧ ∀ b ∈ B_hi, ¬ ω b} := by
        ext ω
        simp only [E_d, B_hi, Set.mem_setOf_eq, Finset.mem_image, Finset.mem_range,
          forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
        tauto
      have hind : (E_d d).indicator (fun ω => tZ (R - (d : ℤ)) * G (R - (d : ℤ)) ω) =
          fun ω => tZ (R - (d : ℤ)) *
            ({ω | ω ((R - (d : ℤ), (n : ℤ)), true) ∧ ∀ b ∈ B_hi, ¬ ω b}).indicator (G (R - (d : ℤ))) ω := by
        ext ω; rw [hEd_eq]
        by_cases h : ω ∈ {ω | ω ((R - (d : ℤ), (n : ℤ)), true) ∧ ∀ b ∈ B_hi, ¬ ω b}
        · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
        · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, mul_zero]
      rw [hind, lintegral_const_mul _ ((hG_meas _).indicator (hEd_eq ▸ hEd_meas d))]
      rw [hG_eval (R - (d : ℤ)) B_hi hB_gt, hcardB]
      rw [tZ_sub, tZ_neg_natCast, mul_pow]
      ring
    simp_rw [hd_eq]
    rw [ENNReal.tsum_mul_left]
    have hqt : qE * ENNReal.ofReal tR⁻¹ = ENNReal.ofReal (qR * tR⁻¹) := by
      unfold qE; rw [ENNReal.ofReal_mul (le_of_lt qR_pos)]
    rw [hqt, tsum_geom_ofReal (by positivity [qR_pos, tR_pos]) qR_mul_tR_inv_lt_one]
    have hphi : tZ R * (pE * c) * ENNReal.ofReal (1 - qR * tR⁻¹)⁻¹ =
        tZ R * (pE * ENNReal.ofReal (1 - qR * tR⁻¹)⁻¹) * c := by ring
    rw [hphi]
    congr 2
    unfold phiE pE
    rw [← ENNReal.ofReal_mul (le_of_lt pR_pos)]
    congr 1
    norm_num [phiR, pR, qR, tR]

private lemma lintegral_step_edge (n : ℕ) (R : ℤ) (s : Bool) :
    ∫⁻ ω, (if stepGood n R s ω then tZ (nextR n R s ω) * phiE (nextS n R s ω) else 0) ∂(μPi Edge) =
      tZ R * phiE s * lamE := by
  let G : ℤ → (Edge → Prop) → ENNReal := fun u ω =>
    if hasH n u ω then
      tZ (nextH n u ω : ℤ) *
      phiE (@decide
        (ω ((u, (n + 1 : ℤ)), false) ∨
         ω ((u - 1, (n + 1 : ℤ)), false) ∨
         ω ((u - 2, (n + 1 : ℤ)), false) ∨
         ω ((u - 1, (n : ℤ)), true))
        (Classical.propDecidable _))
    else 0
  have hfun_eq : (fun ω => if stepGood n R s ω then tZ (nextR n R s ω) * phiE (nextS n R s ω) else 0) =
      fun ω => if hasU n R s ω then tZ (nextU n R s ω) * G (nextU n R s ω) ω else 0 := by
    ext ω
    unfold stepGood nextR nextS
    dsimp only [G]
    by_cases hu : hasU n R s ω
    · by_cases hh : hasH n (nextU n R s ω) ω
      · simp only [hu, hh, and_self, ↓reduceIte, tZ_add, mul_assoc]
      · simp only [hu, hh, and_false, ↓reduceIte, mul_zero]
    · simp only [hu, false_and, ↓reduceIte]
  rw [hfun_eq]
  have hG_meas : ∀ u, Measurable (G u) := by
    intro u
    have hh_set : MeasurableSet {ω : Edge → Prop | hasH n u ω} := by
      have h1 : {ω : Edge → Prop | hasH n u ω} =
          ⋃ m : ℕ, {ω : Edge → Prop | ¬ ω ((u + (m : ℤ), (n + 1 : ℤ)), false)} := by
        ext ω; simp [hasH]
      rw [h1]
      exact MeasurableSet.iUnion fun m => measurableSet_eval_false _
    have hH : Measurable (nextH n u) := measurable_nextH_fixed n u
    have hS : Measurable (fun ω : Edge → Prop =>
        @decide
          (ω ((u, (n + 1 : ℤ)), false) ∨
           ω ((u - 1, (n + 1 : ℤ)), false) ∨
           ω ((u - 2, (n + 1 : ℤ)), false) ∨
           ω ((u - 1, (n : ℤ)), true))
          (Classical.propDecidable _)) := by
      have hset : MeasurableSet {ω : Edge → Prop |
          ω ((u, (n + 1 : ℤ)), false) ∨
          ω ((u - 1, (n + 1 : ℤ)), false) ∨
          ω ((u - 2, (n + 1 : ℤ)), false) ∨
          ω ((u - 1, (n : ℤ)), true)} := by
        have h1 : {ω : Edge → Prop |
            ω ((u, (n + 1 : ℤ)), false) ∨
            ω ((u - 1, (n + 1 : ℤ)), false) ∨
            ω ((u - 2, (n + 1 : ℤ)), false) ∨
            ω ((u - 1, (n : ℤ)), true)} =
          (({ω | ω ((u, (n + 1 : ℤ)), false)} ∪ {ω | ω ((u - 1, (n + 1 : ℤ)), false)}) ∪
            {ω | ω ((u - 2, (n + 1 : ℤ)), false)}) ∪ {ω | ω ((u - 1, (n : ℤ)), true)} := by
          ext ω; simp; tauto
        rw [h1]
        exact (((measurableSet_eval_true _).union (measurableSet_eval_true _)).union
          (measurableSet_eval_true _)).union (measurableSet_eval_true _)
      exact (measurable_of_countable (fun P : Prop => @decide P (Classical.propDecidable P))).comp
        (measurable_prop_of_measurableSet hset)
    exact Measurable.ite hh_set
      (((measurable_of_countable (fun k : ℕ => tZ (k : ℤ))).comp hH).mul
        ((measurable_of_countable phiE).comp hS))
      measurable_const
  apply lintegral_u_factor n R s G hG_meas lamE
  intro u B_hi hB_hi
  -- Split {ω | ω (u,n,true) ∧ ∀ b ∈ B_hi, ¬ ω b} ∩ hasH into disjoint finite cylinders!
  let eU : Edge := ((u, (n : ℤ)), true)
  let e1 : Edge := ((u, (n + 1 : ℤ)), false)
  let e2 : Edge := ((u - 1, (n + 1 : ℤ)), false)
  let e3 : Edge := ((u - 2, (n + 1 : ℤ)), false)
  let e4 : Edge := ((u - 1, (n : ℤ)), true)
  let Base : Set (Edge → Prop) := {ω | ω eU ∧ ∀ b ∈ B_hi, ¬ ω b}
  have heU_notB : eU ∉ B_hi := fun h => by
    have := (hB_hi eU h).2.2; dsimp [eU] at this; omega
  have he4_notB : e4 ∉ B_hi := fun h => by
    have := (hB_hi e4 h).2.2; dsimp [e4] at this; omega
  have hfalse_notB : ∀ x : ℤ, ((x, (n + 1 : ℤ)), false) ∉ B_hi := fun x h => by
    have := (hB_hi _ h).1; cases this
  -- 4 finite pieces for m = 0, plus a tsum over m' : ℕ for m = m' + 1!
  let S00 : Set (Edge → Prop) := {ω | ω ∈ Base ∧ ¬ ω e1 ∧ ¬ ω e2 ∧ ¬ ω e3 ∧ ¬ ω e4}
  let S01 : Set (Edge → Prop) := {ω | ω ∈ Base ∧ ¬ ω e1 ∧ ω e2}
  let S02 : Set (Edge → Prop) := {ω | ω ∈ Base ∧ ¬ ω e1 ∧ ¬ ω e2 ∧ ω e3}
  let S03 : Set (Edge → Prop) := {ω | ω ∈ Base ∧ ¬ ω e1 ∧ ¬ ω e2 ∧ ¬ ω e3 ∧ ω e4}
  let Sm : ℕ → Set (Edge → Prop) := fun m' =>
    {ω | ω ∈ Base ∧ (∀ j < m' + 1, ω ((u + (j : ℤ), (n + 1 : ℤ)), false)) ∧
      ¬ ω ((u + ((m' + 1 : ℕ) : ℤ), (n + 1 : ℤ)), false)}
  have hBase_meas : MeasurableSet Base := by
    have hset : Base = {ω : Edge → Prop | ω eU} ∩ ⋂ b ∈ B_hi, {ω : Edge → Prop | ¬ ω b} := by
      ext ω; simp [Base]
    rw [hset]
    exact (measurableSet_eval_true eU).inter
      (MeasurableSet.biInter (Finset.countable_toSet B_hi) fun b _ => measurableSet_eval_false b)
  have hS00_meas : MeasurableSet S00 := by
    have hset : S00 = Base ∩ ({ω | ¬ ω e1} ∩ ({ω | ¬ ω e2} ∩ ({ω | ¬ ω e3} ∩ {ω | ¬ ω e4}))) := by
      ext ω; simp [S00]; tauto
    rw [hset]
    exact hBase_meas.inter ((measurableSet_eval_false e1).inter ((measurableSet_eval_false e2).inter
      ((measurableSet_eval_false e3).inter (measurableSet_eval_false e4))))
  have hS01_meas : MeasurableSet S01 := by
    have hset : S01 = Base ∩ ({ω | ¬ ω e1} ∩ {ω | ω e2}) := by ext ω; simp [S01]; tauto
    rw [hset]
    exact hBase_meas.inter ((measurableSet_eval_false e1).inter (measurableSet_eval_true e2))
  have hS02_meas : MeasurableSet S02 := by
    have hset : S02 = Base ∩ ({ω | ¬ ω e1} ∩ ({ω | ¬ ω e2} ∩ {ω | ω e3})) := by ext ω; simp [S02]; tauto
    rw [hset]
    exact hBase_meas.inter ((measurableSet_eval_false e1).inter
      ((measurableSet_eval_false e2).inter (measurableSet_eval_true e3)))
  have hS03_meas : MeasurableSet S03 := by
    have hset : S03 = Base ∩ ({ω | ¬ ω e1} ∩ ({ω | ¬ ω e2} ∩ ({ω | ¬ ω e3} ∩ {ω | ω e4}))) := by
      ext ω; simp [S03]; tauto
    rw [hset]
    exact hBase_meas.inter ((measurableSet_eval_false e1).inter ((measurableSet_eval_false e2).inter
      ((measurableSet_eval_false e3).inter (measurableSet_eval_true e4))))
  have hSm_meas : ∀ m', MeasurableSet (Sm m') := by
    intro m'
    have hset : Sm m' = Base ∩
        ((⋂ j : ℕ, ⋂ (_ : j < m' + 1), {ω : Edge → Prop | ω ((u + (j : ℤ), (n + 1 : ℤ)), false)}) ∩
         {ω : Edge → Prop | ¬ ω ((u + ((m' + 1 : ℕ) : ℤ), (n + 1 : ℤ)), false)}) := by
      ext ω; simp [Sm]; tauto
    rw [hset]
    exact hBase_meas.inter
      ((MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => measurableSet_eval_true _).inter
        (measurableSet_eval_false _))
  -- Pointwise decomposition of Base.indicator (G u)
  have hdecomp : Base.indicator (G u) = fun ω =>
      S00.indicator (fun _ => phiE false) ω +
      S01.indicator (fun _ => phiE true) ω +
      S02.indicator (fun _ => phiE true) ω +
      S03.indicator (fun _ => phiE true) ω +
      ∑' m' : ℕ, (Sm m').indicator (fun _ => tZ ((m' + 1 : ℕ) : ℤ) * phiE true) ω := by
    ext ω
    by_cases hB : ω ∈ Base
    · rw [Set.indicator_of_mem hB]
      by_cases h1 : ω e1
      · -- m >= 1 if hasH, else 0
        have h00 : ω ∉ S00 := fun h => h.2.1 h1
        have h01 : ω ∉ S01 := fun h => h.2.1 h1
        have h02 : ω ∉ S02 := fun h => h.2.1 h1
        have h03 : ω ∉ S03 := fun h => h.2.1 h1
        simp only [Set.indicator_of_notMem h00, Set.indicator_of_notMem h01,
          Set.indicator_of_notMem h02, Set.indicator_of_notMem h03, zero_add]
        dsimp only [G]
        by_cases hh : hasH n u ω
        · rw [if_pos hh]
          have hH_pos : 0 < nextH n u ω := by
            unfold nextH
            rw [dif_pos hh]
            by_contra h0
            have hz : Nat.find hh = 0 := by omega
            have hspec := Nat.find_spec hh
            rw [hz] at hspec
            exact hspec (by simpa [e1] using h1)
          let m0 := nextH n u ω - 1
          have hm0_eq : m0 + 1 = nextH n u ω := by omega
          have hdec : (@decide (ω e1 ∨ ω e2 ∨ ω e3 ∨ ω e4) (Classical.propDecidable _)) = true :=
            @decide_eq_true _ (Classical.propDecidable _) (Or.inl h1)
          rw [hdec, ← hm0_eq]
          symm
          rw [tsum_eq_single m0]
          · rw [Set.indicator_of_mem]
            refine ⟨hB, fun j hj => ?_, ?_⟩
            · have hj' : j < Nat.find hh := by
                have : nextH n u ω = Nat.find hh := by unfold nextH; rw [dif_pos hh]
                omega
              exact not_not.mp (Nat.find_min hh hj')
            · have : m0 + 1 = Nat.find hh := by
                have : nextH n u ω = Nat.find hh := by unfold nextH; rw [dif_pos hh]
                omega
              rw [this]
              exact Nat.find_spec hh
          · intro m' hm'
            rw [Set.indicator_of_notMem]
            rintro ⟨_, hlt, hcl⟩
            have hfind_eq : Nat.find hh = m0 + 1 := by
              have : nextH n u ω = Nat.find hh := by unfold nextH; rw [dif_pos hh]
              omega
            rcases lt_or_gt_of_ne hm' with h1' | h2'
            · exact Nat.find_min hh (by omega) hcl
            · exact (hfind_eq ▸ Nat.find_spec hh) (hlt (m0 + 1) (by omega))
        · rw [if_neg hh]
          symm
          rw [ENNReal.tsum_eq_zero]
          intro m'
          rw [Set.indicator_of_notMem]
          rintro ⟨_, _, hcl⟩
          exact hh ⟨m' + 1, hcl⟩
      · -- ¬ ω e1, so hasH holds with nextH = 0!
        have hh : hasH n u ω := ⟨0, by simpa [e1] using h1⟩
        have hH0 : nextH n u ω = 0 := by
          unfold nextH
          rw [dif_pos hh]
          exact Nat.eq_zero_of_le_zero (Nat.find_min' hh (by simpa [e1] using h1))
        have hsum0 : (∑' m' : ℕ, (Sm m').indicator (fun _ => tZ ((m' + 1 : ℕ) : ℤ) * phiE true) ω) = 0 := by
          rw [ENNReal.tsum_eq_zero]
          intro m'
          rw [Set.indicator_of_notMem]
          rintro ⟨_, hlt, _⟩
          exact h1 (by simpa [e1] using hlt 0 (Nat.succ_pos m'))
        rw [hsum0, add_zero]
        dsimp only [G]
        rw [if_pos hh, hH0]
        have ht0 : tZ ((0 : ℕ) : ℤ) = 1 := by unfold tZ; simp
        rw [ht0, one_mul]
        by_cases h2 : ω e2
        · have hdec : (@decide (ω e1 ∨ ω e2 ∨ ω e3 ∨ ω e4) (Classical.propDecidable _)) = true :=
            @decide_eq_true _ (Classical.propDecidable _) (Or.inr (Or.inl h2))
          rw [hdec]
          have h00 : ω ∉ S00 := fun h => h.2.2.1 h2
          have h01 : ω ∈ S01 := ⟨hB, h1, h2⟩
          have h02 : ω ∉ S02 := fun h => h.2.2.1 h2
          have h03 : ω ∉ S03 := fun h => h.2.2.1 h2
          simp [h00, h01, h02, h03]
        · by_cases h3 : ω e3
          · have hdec : (@decide (ω e1 ∨ ω e2 ∨ ω e3 ∨ ω e4) (Classical.propDecidable _)) = true :=
              @decide_eq_true _ (Classical.propDecidable _) (Or.inr (Or.inr (Or.inl h3)))
            rw [hdec]
            have h00 : ω ∉ S00 := fun h => h.2.2.2.1 h3
            have h01 : ω ∉ S01 := fun h => h2 h.2.2
            have h02 : ω ∈ S02 := ⟨hB, h1, h2, h3⟩
            have h03 : ω ∉ S03 := fun h => h.2.2.2.1 h3
            simp [h00, h01, h02, h03]
          · by_cases h4 : ω e4
            · have hdec : (@decide (ω e1 ∨ ω e2 ∨ ω e3 ∨ ω e4) (Classical.propDecidable _)) = true :=
                @decide_eq_true _ (Classical.propDecidable _) (Or.inr (Or.inr (Or.inr h4)))
              rw [hdec]
              have h00 : ω ∉ S00 := fun h => h.2.2.2.2 h4
              have h01 : ω ∉ S01 := fun h => h2 h.2.2
              have h02 : ω ∉ S02 := fun h => h3 h.2.2.2
              have h03 : ω ∈ S03 := ⟨hB, h1, h2, h3, h4⟩
              simp [h00, h01, h02, h03]
            · have hdec : (@decide (ω e1 ∨ ω e2 ∨ ω e3 ∨ ω e4) (Classical.propDecidable _)) = false :=
                @decide_eq_false _ (Classical.propDecidable _) (by tauto)
              rw [hdec]
              have h00 : ω ∈ S00 := ⟨hB, h1, h2, h3, h4⟩
              have h01 : ω ∉ S01 := fun h => h2 h.2.2
              have h02 : ω ∉ S02 := fun h => h3 h.2.2.2
              have h03 : ω ∉ S03 := fun h => h4 h.2.2.2.2
              simp [h00, h01, h02, h03]
    · rw [Set.indicator_of_notMem hB]
      have h00 : ω ∉ S00 := fun h => hB h.1
      have h01 : ω ∉ S01 := fun h => hB h.1
      have h02 : ω ∉ S02 := fun h => hB h.1
      have h03 : ω ∉ S03 := fun h => hB h.1
      have hm0 : ∀ m', ω ∉ Sm m' := fun m' h => hB h.1
      simp [h00, h01, h02, h03, hm0]
  -- Now integrate each cylinder using μPi_open_closed!
  have hvol00 : μPi Edge S00 = pE * qE ^ B_hi.card * qE ^ 4 := by
    let A : Finset Edge := {eU}
    let B : Finset Edge := insert e1 (insert e2 (insert e3 (insert e4 B_hi)))
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_singleton_left]
      simp only [B, Finset.mem_insert, not_or]
      refine ⟨?_, ?_, ?_, ?_, heU_notB⟩
      · intro h; have := congrArg Prod.snd h; cases this
      · intro h; have := congrArg Prod.snd h; cases this
      · intro h; have := congrArg Prod.snd h; cases this
      · intro h; have := congrArg (fun e : Edge => e.1.1) h; dsimp [eU, e4] at this; omega
    have hcardB : B.card = B_hi.card + 4 := by
      have h1 : e1 ∉ insert e2 (insert e3 (insert e4 B_hi)) := by
        simp only [Finset.mem_insert, not_or]
        refine ⟨?_, ?_, ?_, hfalse_notB _⟩
        · intro h; have := congrArg (fun e : Edge => e.1.1) h; dsimp [e1, e2] at this; omega
        · intro h; have := congrArg (fun e : Edge => e.1.1) h; dsimp [e1, e3] at this; omega
        · intro h; have := congrArg Prod.snd h; cases this
      have h2 : e2 ∉ insert e3 (insert e4 B_hi) := by
        simp only [Finset.mem_insert, not_or]
        refine ⟨?_, ?_, hfalse_notB _⟩
        · intro h; have := congrArg (fun e : Edge => e.1.1) h; dsimp [e2, e3] at this; omega
        · intro h; have := congrArg Prod.snd h; cases this
      have h3 : e3 ∉ insert e4 B_hi := by
        simp only [Finset.mem_insert, not_or]
        exact ⟨fun h => (by have := congrArg Prod.snd h; cases this), hfalse_notB _⟩
      rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
          Finset.card_insert_of_notMem h3, Finset.card_insert_of_notMem he4_notB]
    have hset : S00 = {ω | (∀ a ∈ A, ω a) ∧ (∀ b ∈ B, ¬ ω b)} := by
      ext ω; simp only [S00, Base, A, B, Set.mem_setOf_eq, Finset.mem_singleton, Finset.mem_insert,
        forall_eq, forall_eq_or_imp]; tauto
    rw [hset, μPi_open_closed A B hdisj, hcardB, Finset.card_singleton, pow_one, pow_add]
    ring
  have hvol01 : μPi Edge S01 = pE * qE ^ B_hi.card * (qE * pE) := by
    let A : Finset Edge := {eU, e2}
    let B : Finset Edge := insert e1 B_hi
    have heU_ne_e2 : eU ≠ e2 := fun h => by have := congrArg Prod.snd h; cases this
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro x hxA hxB
      rcases Finset.mem_insert.mp hxA with rfl | hx2
      · rcases Finset.mem_insert.mp hxB with h1 | hB
        · have := congrArg Prod.snd h1; cases this
        · exact heU_notB hB
      · rw [Finset.mem_singleton.mp hx2] at hxB
        rcases Finset.mem_insert.mp hxB with h1 | hB
        · have := congrArg (fun e : Edge => e.1.1) h1; dsimp [e1, e2] at this; omega
        · exact hfalse_notB _ hB
    have hcardA : A.card = 2 := by rw [Finset.card_pair heU_ne_e2]
    have hcardB : B.card = B_hi.card + 1 := Finset.card_insert_of_notMem (hfalse_notB _)
    have hset : S01 = {ω | (∀ a ∈ A, ω a) ∧ (∀ b ∈ B, ¬ ω b)} := by
      ext ω; simp only [S01, Base, A, B, Set.mem_setOf_eq, Finset.mem_insert, Finset.mem_singleton,
        forall_eq_or_imp, forall_eq]; tauto
    rw [hset, μPi_open_closed A B hdisj, hcardA, hcardB, pow_succ]
    ring
  have hvol02 : μPi Edge S02 = pE * qE ^ B_hi.card * (qE ^ 2 * pE) := by
    let A : Finset Edge := {eU, e3}
    let B : Finset Edge := insert e1 (insert e2 B_hi)
    have heU_ne_e3 : eU ≠ e3 := fun h => by have := congrArg Prod.snd h; cases this
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro x hxA hxB
      rcases Finset.mem_insert.mp hxA with rfl | hx3
      · rcases Finset.mem_insert.mp hxB with h1 | h2B
        · have := congrArg Prod.snd h1; cases this
        · rcases Finset.mem_insert.mp h2B with h2 | hB
          · have := congrArg Prod.snd h2; cases this
          · exact heU_notB hB
      · rw [Finset.mem_singleton.mp hx3] at hxB
        rcases Finset.mem_insert.mp hxB with h1 | h2B
        · have := congrArg (fun e : Edge => e.1.1) h1; dsimp [e1, e3] at this; omega
        · rcases Finset.mem_insert.mp h2B with h2 | hB
          · have := congrArg (fun e : Edge => e.1.1) h2; dsimp [e2, e3] at this; omega
          · exact hfalse_notB _ hB
    have hcardA : A.card = 2 := by rw [Finset.card_pair heU_ne_e3]
    have hcardB : B.card = B_hi.card + 2 := by
      have h1 : e1 ∉ insert e2 B_hi := by
        simp only [Finset.mem_insert, not_or]
        exact ⟨fun h => by have := congrArg (fun e : Edge => e.1.1) h; dsimp [e1, e2] at this; omega,
               hfalse_notB _⟩
      rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem (hfalse_notB _)]
    have hset : S02 = {ω | (∀ a ∈ A, ω a) ∧ (∀ b ∈ B, ¬ ω b)} := by
      ext ω; simp only [S02, Base, A, B, Set.mem_setOf_eq, Finset.mem_insert, Finset.mem_singleton,
        forall_eq_or_imp, forall_eq]; tauto
    rw [hset, μPi_open_closed A B hdisj, hcardA, hcardB, pow_add]
    ring
  have hvol03 : μPi Edge S03 = pE * qE ^ B_hi.card * (qE ^ 3 * pE) := by
    let A : Finset Edge := {eU, e4}
    let B : Finset Edge := insert e1 (insert e2 (insert e3 B_hi))
    have heU_ne_e4 : eU ≠ e4 := fun h => by
      have := congrArg (fun e : Edge => e.1.1) h; dsimp [eU, e4] at this; omega
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro x hxA hxB
      rcases Finset.mem_insert.mp hxA with rfl | hx4
      · rcases Finset.mem_insert.mp hxB with h1 | h23B
        · have := congrArg Prod.snd h1; cases this
        · rcases Finset.mem_insert.mp h23B with h2 | h3B
          · have := congrArg Prod.snd h2; cases this
          · rcases Finset.mem_insert.mp h3B with h3 | hB
            · have := congrArg Prod.snd h3; cases this
            · exact heU_notB hB
      · rw [Finset.mem_singleton.mp hx4] at hxB
        rcases Finset.mem_insert.mp hxB with h1 | h23B
        · have := congrArg Prod.snd h1; cases this
        · rcases Finset.mem_insert.mp h23B with h2 | h3B
          · have := congrArg Prod.snd h2; cases this
          · rcases Finset.mem_insert.mp h3B with h3 | hB
            · have := congrArg Prod.snd h3; cases this
            · exact he4_notB hB
    have hcardA : A.card = 2 := by rw [Finset.card_pair heU_ne_e4]
    have hcardB : B.card = B_hi.card + 3 := by
      have h1 : e1 ∉ insert e2 (insert e3 B_hi) := by
        simp only [Finset.mem_insert, not_or]
        refine ⟨?_, ?_, hfalse_notB _⟩
        · intro h; have := congrArg (fun e : Edge => e.1.1) h; dsimp [e1, e2] at this; omega
        · intro h; have := congrArg (fun e : Edge => e.1.1) h; dsimp [e1, e3] at this; omega
      have h2 : e2 ∉ insert e3 B_hi := by
        simp only [Finset.mem_insert, not_or]
        exact ⟨fun h => by have := congrArg (fun e : Edge => e.1.1) h; dsimp [e2, e3] at this; omega,
               hfalse_notB _⟩
      rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
          Finset.card_insert_of_notMem (hfalse_notB _)]
    have hset : S03 = {ω | (∀ a ∈ A, ω a) ∧ (∀ b ∈ B, ¬ ω b)} := by
      ext ω; simp only [S03, Base, A, B, Set.mem_setOf_eq, Finset.mem_insert, Finset.mem_singleton,
        forall_eq_or_imp, forall_eq]; tauto
    rw [hset, μPi_open_closed A B hdisj, hcardA, hcardB, pow_add]
    ring
  have hvolm : ∀ m' : ℕ, μPi Edge (Sm m') = pE * qE ^ B_hi.card * (pE ^ (m' + 1) * qE) := by
    intro m'
    let Am : Finset Edge :=
      insert eU ((Finset.range (m' + 1)).image (fun j : ℕ => ((u + (j : ℤ), (n + 1 : ℤ)), false)))
    let em : Edge := ((u + ((m' + 1 : ℕ) : ℤ), (n + 1 : ℤ)), false)
    let Bm : Finset Edge := insert em B_hi
    have hdisj : Disjoint Am Bm := by
      rw [Finset.disjoint_left]
      intro x hxA hxB
      rcases Finset.mem_insert.mp hxA with rfl | himg
      · rcases Finset.mem_insert.mp hxB with hem | hB
        · have := congrArg Prod.snd hem; cases this
        · exact heU_notB hB
      · rcases Finset.mem_image.mp himg with ⟨j, hj, rfl⟩
        rw [Finset.mem_range] at hj
        rcases Finset.mem_insert.mp hxB with hem | hB
        · have := congrArg (fun e : Edge => e.1.1) hem; dsimp [em] at this; omega
        · exact hfalse_notB _ hB
    have hcardA : Am.card = m' + 2 := by
      rw [Finset.card_insert_of_notMem]
      · rw [Finset.card_image_of_injective, Finset.card_range]
        intro a b hab
        have h1 : u + (a : ℤ) = u + (b : ℤ) := congrArg (fun e : Edge => e.1.1) hab
        omega
      · intro hmem
        rcases Finset.mem_image.mp hmem with ⟨_, _, heq⟩
        have := congrArg Prod.snd heq; cases this
    have hcardB : Bm.card = B_hi.card + 1 := Finset.card_insert_of_notMem (hfalse_notB _)
    have hset : Sm m' = {ω | (∀ a ∈ Am, ω a) ∧ (∀ b ∈ Bm, ¬ ω b)} := by
      ext ω
      simp only [Sm, Base, Am, Bm, em, Set.mem_setOf_eq, Finset.mem_insert, Finset.mem_image,
        Finset.mem_range, forall_eq_or_imp, forall_exists_index, and_imp,
        forall_apply_eq_imp_iff₂]
      tauto
    rw [hset, μPi_open_closed Am Bm hdisj, hcardA, hcardB, pow_succ, pow_succ]
    ring
  rw [hdecomp]
  dsimp only
  rw [lintegral_add_left (f := fun ω =>
        S00.indicator (fun _ => phiE false) ω + S01.indicator (fun _ => phiE true) ω +
        S02.indicator (fun _ => phiE true) ω + S03.indicator (fun _ => phiE true) ω)
      ((((measurable_const.indicator hS00_meas).add
        (measurable_const.indicator hS01_meas)).add
        (measurable_const.indicator hS02_meas)).add
        (measurable_const.indicator hS03_meas))]
  rw [lintegral_add_left (f := fun ω =>
        S00.indicator (fun _ => phiE false) ω + S01.indicator (fun _ => phiE true) ω +
        S02.indicator (fun _ => phiE true) ω)
      (((measurable_const.indicator hS00_meas).add
        (measurable_const.indicator hS01_meas)).add
        (measurable_const.indicator hS02_meas))]
  rw [lintegral_add_left (f := fun ω =>
        S00.indicator (fun _ => phiE false) ω + S01.indicator (fun _ => phiE true) ω)
      ((measurable_const.indicator hS00_meas).add
        (measurable_const.indicator hS01_meas))]
  rw [lintegral_add_left (f := fun ω => S00.indicator (fun _ => phiE false) ω)
      (measurable_const.indicator hS00_meas)]
  rw [lintegral_tsum (f := fun m' ω => (Sm m').indicator (fun _ => tZ ((m' + 1 : ℕ) : ℤ) * phiE true) ω)
      (fun m' => (measurable_const.indicator (hSm_meas m')).aemeasurable)]
  simp_rw [lintegral_indicator_const hS00_meas, lintegral_indicator_const hS01_meas,
    lintegral_indicator_const hS02_meas, lintegral_indicator_const hS03_meas,
    lintegral_indicator_const (hSm_meas _),
    hvol00, hvol01, hvol02, hvol03, hvolm, tZ_natCast]
  have hsum_m :
      (∑' m' : ℕ, (ENNReal.ofReal tR) ^ (m' + 1) * phiE true * (pE * qE ^ B_hi.card * (pE ^ (m' + 1) * qE))) =
      pE * qE ^ B_hi.card * (phiE true * qE * (pE * ENNReal.ofReal tR) * ENNReal.ofReal (1 - pR * tR)⁻¹) := by
    have hterm : ∀ m' : ℕ,
        (ENNReal.ofReal tR) ^ (m' + 1) * phiE true * (pE * qE ^ B_hi.card * (pE ^ (m' + 1) * qE)) =
        (pE * qE ^ B_hi.card * (phiE true * qE * (pE * ENNReal.ofReal tR))) *
          (ENNReal.ofReal (pR * tR)) ^ m' := by
      intro m'
      have hpt : ENNReal.ofReal (pR * tR) = pE * ENNReal.ofReal tR :=
        ENNReal.ofReal_mul (le_of_lt pR_pos)
      rw [hpt, mul_pow, pow_succ, pow_succ]
      ring
    simp_rw [hterm]
    rw [ENNReal.tsum_mul_left, tsum_geom_ofReal (by positivity [pR_pos, tR_pos]) pR_mul_tR_lt_one]
    ring
  rw [hsum_m]
  have hfac :
      phiE false * (pE * qE ^ B_hi.card * qE ^ 4) +
      phiE true * (pE * qE ^ B_hi.card * (qE * pE)) +
      phiE true * (pE * qE ^ B_hi.card * (qE ^ 2 * pE)) +
      phiE true * (pE * qE ^ B_hi.card * (qE ^ 3 * pE)) +
      pE * qE ^ B_hi.card * (phiE true * qE * (pE * ENNReal.ofReal tR) * ENNReal.ofReal (1 - pR * tR)⁻¹) =
      pE * qE ^ B_hi.card *
        (phiE false * qE ^ 4 +
         phiE true * (qE * pE + qE ^ 2 * pE + qE ^ 3 * pE +
           qE * (pE * ENNReal.ofReal tR) * ENNReal.ofReal (1 - pR * tR)⁻¹)) := by
    ring
  rw [hfac]
  congr 1
  unfold lamE phiE pE qE
  have h1m : 0 < 1 - pR * tR := by linarith [pR_mul_tR_lt_one]
  rw [← ENNReal.ofReal_pow (le_of_lt qR_pos),
      ← ENNReal.ofReal_mul (le_of_lt phiR_false_pos),
      ← ENNReal.ofReal_mul (le_of_lt qR_pos),
      ← ENNReal.ofReal_pow (le_of_lt qR_pos),
      ← ENNReal.ofReal_mul (by positivity [qR_pos]),
      ← ENNReal.ofReal_pow (le_of_lt qR_pos),
      ← ENNReal.ofReal_mul (by positivity [qR_pos]),
      ← ENNReal.ofReal_mul (le_of_lt pR_pos),
      ← ENNReal.ofReal_mul (le_of_lt qR_pos),
      ← ENNReal.ofReal_mul (by positivity [qR_pos, pR_pos, tR_pos]),
      ← ENNReal.ofReal_add (by positivity [qR_pos, pR_pos]) (by positivity [qR_pos, pR_pos]),
      ← ENNReal.ofReal_add (by positivity [qR_pos, pR_pos]) (by positivity [qR_pos, pR_pos]),
      ← ENNReal.ofReal_add (by positivity [qR_pos, pR_pos]) (by positivity [qR_pos, pR_pos, tR_pos, h1m]),
      ← ENNReal.ofReal_mul (le_of_lt phiR_true_pos),
      ← ENNReal.ofReal_add (by positivity [phiR_false_pos, qR_pos])
        (by positivity [phiR_true_pos, qR_pos, pR_pos, tR_pos, h1m])]
  congr 1
  norm_num [lamR, phiR, pR, qR, tR]

private lemma lintegral_Z_succ (n : ℕ) :
    ∫⁻ ω, Z (n + 1) ω ∂(μPi Edge) = (∫⁻ ω, Z n ω ∂(μPi Edge)) * lamE := by
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Edge => Prop) (pastPred n)
  let μ1 := μPi {x : Edge // pastPred n x}
  let μ2 := μPi {x : Edge // ¬ pastPred n x}
  have hmap : Measure.map e (μPi Edge) = μ1.prod μ2 := μPi_map_split (pastPred n)
  have h1 : ∫⁻ ω, Z (n + 1) ω ∂(μPi Edge) =
      ∫⁻ p : ({x : Edge // pastPred n x} → Prop) × ({x : Edge // ¬ pastPred n x} → Prop),
        Z (n + 1) (e.symm p) ∂(μ1.prod μ2) := by
    rw [← hmap, lintegral_map_equiv]
    simp
  rw [h1, lintegral_prod (f := fun p => Z (n + 1) (e.symm p))
    ((measurable_Z (n + 1)).comp e.symm.measurable).aemeasurable]
  -- Evaluate the inner integral for each fixed ω1
  have hinner : ∀ ω1 : {x : Edge // pastPred n x} → Prop,
      ∫⁻ ω2, Z (n + 1) (e.symm (ω1, ω2)) ∂μ2 =
        Z n (e.symm (ω1, fun _ => False)) * lamE := by
    intro ω1
    let ω1_ext : Edge → Prop := e.symm (ω1, fun _ => False)
    have hpast : ∀ ω2, stateSeq n (e.symm (ω1, ω2)) = stateSeq n ω1_ext := by
      intro ω2
      apply stateSeq_congr n
      intro x hx
      have hL : e.symm (ω1, ω2) x = ω1 ⟨x, hx⟩ := by
        change (Equiv.piEquivPiSubtypeProd (pastPred n) (fun _ => Prop)).symm (ω1, ω2) x = ω1 ⟨x, hx⟩
        simp [Equiv.piEquivPiSubtypeProd_symm_apply, hx]
      have hR : ω1_ext x = ω1 ⟨x, hx⟩ := by
        change (Equiv.piEquivPiSubtypeProd (pastPred n) (fun _ => Prop)).symm (ω1, fun _ => False) x = ω1 ⟨x, hx⟩
        simp [Equiv.piEquivPiSubtypeProd_symm_apply, hx]
      rw [hL, hR]
    by_cases hG : Gn n ω1_ext
    · -- Good on past: rewrite integrand via step_congr and push back to μPi Edge!
      let R := Rn n ω1_ext
      let s := sn n ω1_ext
      have hZ_eq : ∀ ω2, Z (n + 1) (e.symm (ω1, ω2)) =
          (if stepGood n R s (e.symm (ω1, ω2)) then
            tZ (nextR n R s (e.symm (ω1, ω2))) * phiE (nextS n R s (e.symm (ω1, ω2)))
          else 0) := by
        intro ω2
        unfold Z Gn Rn sn stateSeq
        dsimp only
        rw [hpast ω2]
        have hG' : (stateSeq n ω1_ext).2.2 := hG
        simp only [hG', true_and]
        rfl
      simp_rw [hZ_eq]
      -- Notice this depends ONLY on ω2, so its μ2-integral equals its (μ1.prod μ2)-integral = μPi Edge-integral!
      let f_step : (Edge → Prop) → ENNReal := fun ω =>
        if stepGood n R s ω then tZ (nextR n R s ω) * phiE (nextS n R s ω) else 0
      have hf_meas : Measurable f_step := by
        have htr := measurable_step_triple n R s
        have hc : Measurable (fun st : ℤ × Bool × Prop => if st.2.2 then tZ st.1 * phiE st.2.1 else 0) :=
          measurable_of_countable _
        exact hc.comp htr
      have hf_indep : ∀ (ω1' : {x : Edge // pastPred n x} → Prop) (ω2 : {x : Edge // ¬ pastPred n x} → Prop),
          f_step (e.symm (ω1', ω2)) = f_step (e.symm (ω1, ω2)) := by
        intro ω1' ω2
        have hst := step_congr n R s (ω₁ := e.symm (ω1', ω2)) (ω₂ := e.symm (ω1, ω2)) (fun x hx => by
          change (Equiv.piEquivPiSubtypeProd (pastPred n) (fun _ => Prop)).symm (ω1', ω2) x =
                 (Equiv.piEquivPiSubtypeProd (pastPred n) (fun _ => Prop)).symm (ω1, ω2) x
          simp [Equiv.piEquivPiSubtypeProd_symm_apply, hx])
        have h1' := congrArg Prod.fst hst
        have h2' := congrArg (fun p => p.2.1) hst
        have h3' := congrArg (fun p => p.2.2) hst
        dsimp only at h1' h2' h3'
        simp only [f_step, h1', h2', h3']
      have hlift : ∫⁻ ω2, f_step (e.symm (ω1, ω2)) ∂μ2 = ∫⁻ ω, f_step ω ∂(μPi Edge) := by
        calc
          ∫⁻ ω2, f_step (e.symm (ω1, ω2)) ∂μ2
              = ∫⁻ _ω1', (∫⁻ ω2, f_step (e.symm (ω1, ω2)) ∂μ2) ∂μ1 := by
                rw [lintegral_const, measure_univ, mul_one]
          _ = ∫⁻ ω1', (∫⁻ ω2, f_step (e.symm (ω1', ω2)) ∂μ2) ∂μ1 := by
                congr 1; ext ω1'; congr 1; ext ω2; exact (hf_indep ω1' ω2).symm
          _ = ∫⁻ p, f_step (e.symm p) ∂(μ1.prod μ2) := by
                rw [← lintegral_prod (f := fun p => f_step (e.symm p))
                  (hf_meas.comp e.symm.measurable).aemeasurable]
          _ = ∫⁻ ω, f_step ω ∂(μPi Edge) := by
                rw [← hmap, lintegral_map_equiv]
                simp
      rw [hlift, lintegral_step_edge n R s]
      unfold Z
      rw [if_pos hG]
    · -- Not good on past: both sides are 0!
      have hZ0 : ∀ ω2, Z (n + 1) (e.symm (ω1, ω2)) = 0 := by
        intro ω2
        unfold Z Gn stateSeq
        dsimp only
        rw [hpast ω2]
        have hG' : ¬ (stateSeq n ω1_ext).2.2 := hG
        simp [hG']
      simp_rw [hZ0, lintegral_zero]
      unfold Z
      rw [if_neg hG, zero_mul]
  simp_rw [hinner]
  rw [lintegral_mul_const (f := fun x => Z n (e.symm (x, fun _ => False))) _
    ((measurable_Z n).comp
      (e.symm.measurable.comp (measurable_id.prodMk measurable_const)))]
  congr 1
  -- Lift ∫⁻ ω1, Z n (e.symm (ω1, fun _ => False)) ∂μ1 back to ∫⁻ ω, Z n ω ∂(μPi Edge)
  have hZn_indep : ∀ (ω1 : {x : Edge // pastPred n x} → Prop) (ω2 : {x : Edge // ¬ pastPred n x} → Prop),
      Z n (e.symm (ω1, ω2)) = Z n (e.symm (ω1, fun _ => False)) := by
    intro ω1 ω2
    have hst : stateSeq n (e.symm (ω1, ω2)) = stateSeq n (e.symm (ω1, fun _ => False)) := by
      apply stateSeq_congr n
      intro x hx
      change (Equiv.piEquivPiSubtypeProd (pastPred n) (fun _ => Prop)).symm (ω1, ω2) x =
             (Equiv.piEquivPiSubtypeProd (pastPred n) (fun _ => Prop)).symm (ω1, fun _ => False) x
      simp [Equiv.piEquivPiSubtypeProd_symm_apply, hx]
    unfold Z Gn Rn sn
    rw [hst]
  calc
    ∫⁻ ω1, Z n (e.symm (ω1, fun _ => False)) ∂μ1
        = ∫⁻ ω1, (∫⁻ _ω2, Z n (e.symm (ω1, fun _ => False)) ∂μ2) ∂μ1 := by
          congr 1; ext ω1; rw [lintegral_const, measure_univ, mul_one]
    _ = ∫⁻ ω1, (∫⁻ ω2, Z n (e.symm (ω1, ω2)) ∂μ2) ∂μ1 := by
          congr 1; ext ω1; congr 1; ext ω2; exact (hZn_indep ω1 ω2).symm
    _ = ∫⁻ p, Z n (e.symm p) ∂(μ1.prod μ2) := by
          rw [← lintegral_prod (f := fun p => Z n (e.symm p))
            ((measurable_Z n).comp e.symm.measurable).aemeasurable]
    _ = ∫⁻ ω, Z n ω ∂(μPi Edge) := by
          rw [← hmap, lintegral_map_equiv]
          simp

private noncomputable def C0 : ENNReal :=
  ENNReal.ofReal (qR / (1 - pR * tR)) * phiE true

private lemma C0_ne_top : C0 ≠ ⊤ := by
  unfold C0 phiE
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top

private lemma lintegral_Z_eq (n : ℕ) :
    ∫⁻ ω, Z n ω ∂(μPi Edge) = C0 * lamE ^ n := by
  induction n with
  | zero =>
    rw [pow_zero, mul_one]
    exact lintegral_Z_zero
  | succ n ih =>
    rw [lintegral_Z_succ, ih, pow_succ, mul_assoc]

/-! ### Section 7: Horizontal reflection symmetry and proof that `theta p0 = 0` -/

private def reflEdge : Edge ≃ Edge where
  toFun
    | ((x, y), false) => ((-x - 1, y), false)
    | ((x, y), true) => ((-x, y), true)
  invFun
    | ((x, y), false) => ((-x - 1, y), false)
    | ((x, y), true) => ((-x, y), true)
  left_inv := by
    rintro ⟨⟨x, y⟩, b⟩
    cases b <;> simp
  right_inv := by
    rintro ⟨⟨x, y⟩, b⟩
    cases b <;> simp

private lemma step_refl {ω : Edge → Prop} {u w : ℤ × ℤ} :
    Step {e | ω (reflEdge e)} u w ↔ Step {e | ω e} (-u.1, u.2) (-w.1, w.2) := by
  rcases u with ⟨ux, uy⟩
  rcases w with ⟨wx, wy⟩
  constructor
  · rintro (⟨h, he⟩ | ⟨h, he⟩ | ⟨h, he⟩)
    · have hx : wx = ux + 1 := by simpa using congrArg Prod.fst h
      have hy : wy = uy := by simpa using congrArg Prod.snd h
      right; left
      refine ⟨Prod.ext (by dsimp; omega) (by dsimp; omega), ?_⟩
      change ω ((-wx, wy), false)
      have he' : ω ((-ux - 1, uy), false) := he
      have h1 : (-wx : ℤ) = -ux - 1 := by omega
      rw [h1, hy]; exact he'
    · have hx : ux = wx + 1 := by simpa using congrArg Prod.fst h
      have hy : uy = wy := by simpa using congrArg Prod.snd h
      left
      refine ⟨Prod.ext (by dsimp; omega) (by dsimp; omega), ?_⟩
      change ω ((-ux, uy), false)
      have he' : ω ((-wx - 1, wy), false) := he
      have h1 : (-ux : ℤ) = -wx - 1 := by omega
      rw [h1, hy]; exact he'
    · have hx : wx = ux := by simpa using congrArg Prod.fst h
      have hy : wy = uy + 1 := by simpa using congrArg Prod.snd h
      right; right
      refine ⟨Prod.ext (by dsimp; omega) (by dsimp; omega), ?_⟩
      exact he
  · rintro (⟨h, he⟩ | ⟨h, he⟩ | ⟨h, he⟩)
    · have hx : -wx = -ux + 1 := by simpa using congrArg Prod.fst h
      have hy : wy = uy := by simpa using congrArg Prod.snd h
      right; left
      refine ⟨Prod.ext (by dsimp; omega) (by dsimp; omega), ?_⟩
      change ω ((-wx - 1, wy), false)
      have h1 : (-wx - 1 : ℤ) = -ux := by omega
      rw [h1, hy]; exact he
    · have hx : -ux = -wx + 1 := by simpa using congrArg Prod.fst h
      have hy : uy = wy := by simpa using congrArg Prod.snd h
      left
      refine ⟨Prod.ext (by dsimp; omega) (by dsimp; omega), ?_⟩
      change ω ((-ux - 1, uy), false)
      have h1 : (-ux - 1 : ℤ) = -wx := by omega
      rw [h1, hy]; exact he
    · have hx : -wx = -ux := by simpa using congrArg Prod.fst h
      have hy : wy = uy + 1 := by simpa using congrArg Prod.snd h
      right; right
      refine ⟨Prod.ext (by dsimp; omega) (by dsimp; omega), ?_⟩
      exact he

private lemma cluster_refl {ω : Edge → Prop} {x y : ℤ} :
    (x, y) ∈ cluster {e | ω (reflEdge e)} ↔ (-x, y) ∈ cluster {e | ω e} := by
  have fwd : ∀ (ω' : Edge → Prop) (w : ℤ × ℤ),
      w ∈ cluster {e | ω' (reflEdge e)} → (-w.1, w.2) ∈ cluster {e | ω' e} := by
    intro ω' w hw
    change Relation.ReflTransGen (Step {e | ω' (reflEdge e)}) (0, 0) w at hw
    induction hw with
    | refl =>
      change Relation.ReflTransGen (Step {e | ω' e}) (0, 0) (-(0 : ℤ), 0)
      simpa using (Relation.ReflTransGen.refl : Relation.ReflTransGen (Step {e | ω' e}) (0, 0) (0, 0))
    | tail _ hstep ih =>
      exact ih.tail (step_refl.mp hstep)
  constructor
  · exact fwd ω (x, y)
  · intro h
    have h' : (-x, y) ∈ cluster {e | (fun e => ω (reflEdge e)) (reflEdge e)} := by
      have hinv : ∀ e, reflEdge (reflEdge e) = e := fun e => reflEdge.left_inv e
      simpa [hinv] using h
    have := fwd (fun e => ω (reflEdge e)) (-x, y) h'
    simpa using this

private lemma μPi_preimage_refl (S : Set (Edge → Prop)) (hS : MeasurableSet S) :
    μPi Edge ((fun ω e => ω (reflEdge e)) ⁻¹' S) = μPi Edge S := by
  let e := MeasurableEquiv.piCongrLeft (fun _ : Edge => Prop) reflEdge
  have hmap : Measure.map e (μPi Edge) = μPi Edge :=
    Measure.infinitePi_map_piCongrLeft (fun _ => ν) reflEdge
  have he_eq : (e : (Edge → Prop) → (Edge → Prop)) = fun ω x => ω (reflEdge x) := by
    ext ω x
    simp [e, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft, reflEdge]
  calc
    μPi Edge ((fun ω e => ω (reflEdge e)) ⁻¹' S)
        = μPi Edge (e ⁻¹' S) := by rw [he_eq]
    _ = Measure.map e (μPi Edge) S := (Measure.map_apply e.measurable hS).symm
    _ = μPi Edge S := by rw [hmap]

private lemma μPi_reach_nonneg_le (n : ℕ) :
    μPi Edge {ω | ∃ x : ℤ, 0 ≤ x ∧ (x, (n : ℤ)) ∈ cluster {e | ω e}} ≤
      (C0 / phiE false) * lamE ^ n := by
  let S := {ω : Edge → Prop | ∃ x : ℤ, 0 ≤ x ∧ (x, (n : ℤ)) ∈ cluster {e | ω e}}
  have hsub : S ⊆ BadH ∪ BadV ∪ {ω | phiE false ≤ Z n ω} := by
    intro ω hω
    by_cases hH : ω ∈ BadH
    · exact Or.inl (Or.inl hH)
    · by_cases hV : ω ∈ BadV
      · exact Or.inl (Or.inr hV)
      · right
        have hGn : Gn n ω := not_bad_imp_Gn hH hV n
        rcases hω with ⟨x, hx0, hxcl⟩
        have hdom : domSet (Rn n ω) (sn n ω) x := cluster_le_domSet n hGn x hxcl
        have hR0 : 0 ≤ Rn n ω := le_trans hx0 hdom.1
        change phiE false ≤ Z n ω
        unfold Z
        rw [if_pos hGn]
        calc
          phiE false = 1 * phiE false := (one_mul _).symm
          _ ≤ tZ (Rn n ω) * phiE (sn n ω) := mul_le_mul' (one_le_tZ hR0) (phiE_false_le _)
  have hle_good : μPi Edge {ω | phiE false ≤ Z n ω} ≤ (C0 / phiE false) * lamE ^ n := by
    have hmarkov := mul_meas_ge_le_lintegral (μ := μPi Edge) (measurable_Z n) (phiE false)
    rw [lintegral_Z_eq n] at hmarkov
    have hdiv : C0 / phiE false * lamE ^ n = (C0 * lamE ^ n) / phiE false := by
      rw [div_eq_mul_inv, div_eq_mul_inv]; ring
    rw [hdiv]
    exact (ENNReal.le_div_iff_mul_le (Or.inl phiE_false_ne_zero)
      (Or.inl ENNReal.ofReal_ne_top)).mpr (by rw [mul_comm]; exact hmarkov)
  calc
    μPi Edge S
        ≤ μPi Edge (BadH ∪ BadV ∪ {ω | phiE false ≤ Z n ω}) := measure_mono hsub
    _ ≤ μPi Edge (BadH ∪ BadV) + μPi Edge {ω | phiE false ≤ Z n ω} := measure_union_le _ _
    _ ≤ μPi Edge BadH + μPi Edge BadV + μPi Edge {ω | phiE false ≤ Z n ω} :=
        add_le_add (measure_union_le _ _) le_rfl
    _ = μPi Edge {ω | phiE false ≤ Z n ω} := by rw [μPi_BadH_zero, μPi_BadV_zero]; simp
    _ ≤ (C0 / phiE false) * lamE ^ n := hle_good

private lemma measurableSet_cluster_mem (w : ℤ × ℤ) :
    MeasurableSet {ω : Edge → Prop | w ∈ cluster {e | ω e}} := by
  -- A path from (0,0) to w has some finite length k : ℕ and visits some list of vertices
  let Path : ℕ → ℤ × ℤ → Set (Edge → Prop) :=
    Nat.rec
      (fun v => if v = (0, 0) then Set.univ else ∅)
      (fun _ prev v =>
        (prev (v - (1, 0)) ∩ {ω | ω ((v - (1, 0), false))}) ∪
        (prev (v + (1, 0)) ∩ {ω | ω ((v, false))}) ∪
        (prev (v - (0, 1)) ∩ {ω | ω ((v - (0, 1), true))}))
  have hP_meas : ∀ k v, MeasurableSet (Path k v) := by
    intro k
    induction k with
    | zero =>
      intro v; dsimp [Path]; split_ifs <;> simp
    | succ k ih =>
      intro v; dsimp [Path]
      exact (((ih _).inter (measurableSet_eval_true _)).union
        ((ih _).inter (measurableSet_eval_true _))).union
        ((ih _).inter (measurableSet_eval_true _))
  have hP_iff : ∀ k v ω, ω ∈ Path k v → v ∈ cluster {e | ω e} := by
    intro k
    induction k with
    | zero =>
      intro v ω h
      dsimp [Path] at h
      split_ifs at h with hv
      · subst hv; exact Relation.ReflTransGen.refl
      · cases h
    | succ k ih =>
      intro v ω h
      dsimp [Path] at h
      rcases h with (⟨hp, he⟩ | ⟨hp, he⟩) | ⟨hp, he⟩
      · exact (ih _ ω hp).tail (Or.inl ⟨by simp, he⟩)
      · exact (ih _ ω hp).tail (Or.inr (Or.inl ⟨by simp, he⟩))
      · exact (ih _ ω hp).tail (Or.inr (Or.inr ⟨by simp, he⟩))
  have hcl_imp : ∀ v ω, v ∈ cluster {e | ω e} → ∃ k, ω ∈ Path k v := by
    intro v ω hv
    change Relation.ReflTransGen (Step {e | ω e}) (0, 0) v at hv
    induction hv with
    | refl => exact ⟨0, by simp [Path]⟩
    | @tail u v _ hstep ih =>
      rcases ih with ⟨k, hk⟩
      refine ⟨k + 1, ?_⟩
      dsimp [Path]
      rcases hstep with ⟨rfl, he⟩ | ⟨hu_eq, he⟩ | ⟨rfl, he⟩
      · left; left; exact ⟨by simpa using hk, by simpa using he⟩
      · left; right; exact ⟨by simpa [hu_eq] using hk, he⟩
      · right; exact ⟨by simpa using hk, by simpa using he⟩
  have heq : {ω : Edge → Prop | w ∈ cluster {e | ω e}} = ⋃ k : ℕ, Path k w := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_iUnion]
    exact ⟨hcl_imp w ω, fun ⟨k, hk⟩ => hP_iff k w ω hk⟩
  rw [heq]
  exact MeasurableSet.iUnion fun k => hP_meas k w

private lemma μPi_reach_le (n : ℕ) :
    μPi Edge {ω | ∃ x : ℤ, (x, (n : ℤ)) ∈ cluster {e | ω e}} ≤
      2 * (C0 / phiE false) * lamE ^ n := by
  let Spos := {ω : Edge → Prop | ∃ x : ℤ, 0 ≤ x ∧ (x, (n : ℤ)) ∈ cluster {e | ω e}}
  let Sneg := {ω : Edge → Prop | ∃ x : ℤ, x ≤ 0 ∧ (x, (n : ℤ)) ∈ cluster {e | ω e}}
  have hSpos_meas : MeasurableSet Spos := by
    have : Spos = ⋃ x : ℤ, ⋃ (_ : 0 ≤ x), {ω | (x, (n : ℤ)) ∈ cluster {e | ω e}} := by
      ext ω; simp [Spos]
    rw [this]
    exact MeasurableSet.iUnion fun x => MeasurableSet.iUnion fun _ => measurableSet_cluster_mem _
  have hneg_eq : Sneg = (fun ω e => ω (reflEdge e)) ⁻¹' Spos := by
    ext ω
    simp only [Sneg, Spos, Set.mem_preimage, Set.mem_setOf_eq]
    constructor
    · rintro ⟨x, hx0, hxcl⟩
      exact ⟨-x, by omega, cluster_refl.mpr (by simpa using hxcl)⟩
    · rintro ⟨x, hx0, hxcl⟩
      exact ⟨-x, by omega, cluster_refl.mp hxcl⟩
  have hSneg_eq : μPi Edge Sneg = μPi Edge Spos := by
    rw [hneg_eq, μPi_preimage_refl Spos hSpos_meas]
  have hsub : {ω : Edge → Prop | ∃ x : ℤ, (x, (n : ℤ)) ∈ cluster {e | ω e}} ⊆ Spos ∪ Sneg := by
    rintro ω ⟨x, hx⟩
    rcases le_total 0 x with h | h
    · exact Or.inl ⟨x, h, hx⟩
    · exact Or.inr ⟨x, h, hx⟩
  calc
    μPi Edge {ω | ∃ x : ℤ, (x, (n : ℤ)) ∈ cluster {e | ω e}}
        ≤ μPi Edge (Spos ∪ Sneg) := measure_mono hsub
    _ ≤ μPi Edge Spos + μPi Edge Sneg := measure_union_le _ _
    _ = 2 * μPi Edge Spos := by rw [hSneg_eq, two_mul]
    _ ≤ 2 * ((C0 / phiE false) * lamE ^ n) := by gcongr; exact μPi_reach_nonneg_le n
    _ = 2 * (C0 / phiE false) * lamE ^ n := by ring

private lemma μPi_infinite_cluster_zero :
    μPi Edge {ω : Edge → Prop | (cluster {e | ω e}).Infinite} = 0 := by
  let BadRefl : Set (Edge → Prop) :=
    (fun ω e => ω (reflEdge e)) ⁻¹' (BadH ∪ BadV)
  have hBadRefl_zero : μPi Edge BadRefl = 0 := by
    have hBadH_meas : MeasurableSet BadH := by
      refine MeasurableSet.iUnion fun u => MeasurableSet.iUnion fun y => ?_
      have hset : {ω : Edge → Prop | ∀ m : ℕ, ω ((u + (m : ℤ), (y : ℤ)), false)} =
          ⋂ m : ℕ, {ω : Edge → Prop | ω ((u + (m : ℤ), (y : ℤ)), false)} := by
        ext ω; simp
      rw [hset]
      exact MeasurableSet.iInter fun m => measurableSet_eval_true _
    have hBadV_meas : MeasurableSet BadV := by
      refine MeasurableSet.iUnion fun R => MeasurableSet.iUnion fun y => ?_
      have hset : {ω : Edge → Prop | ∀ d : ℕ, ¬ ω ((R - (d : ℤ), (y : ℤ)), true)} =
          ⋂ d : ℕ, {ω : Edge → Prop | ¬ ω ((R - (d : ℤ), (y : ℤ)), true)} := by
        ext ω; simp
      rw [hset]
      exact MeasurableSet.iInter fun d => measurableSet_eval_false _
    rw [μPi_preimage_refl _ (hBadH_meas.union hBadV_meas)]
    exact le_zero_iff.mp
      ((measure_union_le BadH BadV).trans (by rw [μPi_BadH_zero, μPi_BadV_zero]; simp))
  let ReachAll : Set (Edge → Prop) :=
    ⋂ n : ℕ, {ω | ∃ x : ℤ, (x, (n : ℤ)) ∈ cluster {e | ω e}}
  have hReachAll_zero : μPi Edge ReachAll = 0 := by
    have hle : ∀ n : ℕ, μPi Edge ReachAll ≤ 2 * (C0 / phiE false) * lamE ^ n := fun n =>
      (measure_mono (Set.iInter_subset _ n)).trans (μPi_reach_le n)
    have hfin : 2 * (C0 / phiE false) ≠ ⊤ := by
      refine ENNReal.mul_ne_top (by simp) ?_
      exact ENNReal.div_ne_top C0_ne_top phiE_false_ne_zero
    have htend : Tendsto (fun n : ℕ => 2 * (C0 / phiE false) * lamE ^ n) atTop (nhds 0) := by
      have hpow := ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one lamE_lt_one
      simpa using ENNReal.Tendsto.const_mul hpow (Or.inr hfin)
    exact le_zero_iff.mp (ge_of_tendsto htend (Eventually.of_forall hle))
  have hsub : {ω : Edge → Prop | (cluster {e | ω e}).Infinite} ⊆
      BadH ∪ BadV ∪ BadRefl ∪ ReachAll := by
    intro ω hinf
    by_cases hH : ω ∈ BadH
    · exact Or.inl (Or.inl (Or.inl hH))
    · by_cases hV : ω ∈ BadV
      · exact Or.inl (Or.inl (Or.inr hV))
      · by_cases hR : ω ∈ BadRefl
        · exact Or.inl (Or.inr hR)
        · right
          have hG : ∀ n, Gn n ω := not_bad_imp_Gn hH hV
          have hG_refl : ∀ n, Gn n (fun e => ω (reflEdge e)) := by
            have hHR : (fun e => ω (reflEdge e)) ∉ BadH := fun h => hR (Or.inl h)
            have hVR : (fun e => ω (reflEdge e)) ∉ BadV := fun h => hR (Or.inr h)
            exact not_bad_imp_Gn hHR hVR
          -- Show cluster has unbounded height; otherwise bounded in x at each height => finite!
          have hunb : ∀ n : ℕ, ∃ w ∈ cluster {e | ω e}, (n : ℤ) ≤ w.2 := by
            intro n
            by_contra hbdd
            push_neg at hbdd
            have hfin_cl : (cluster {e | ω e}).Finite := by
              have hcl_sub : cluster {e | ω e} ⊆
                  ⋃ y ∈ Finset.range n,
                    (Set.Icc (-Rn y (fun e => ω (reflEdge e))) (Rn y ω)) ×ˢ {(y : ℤ)} := by
                rintro ⟨x, y⟩ hxy
                have hy0 : 0 ≤ y := cluster_y_nonneg hxy
                have hyn : y < (n : ℤ) := hbdd (x, y) hxy
                let k : ℕ := y.toNat
                have hk_eq : (k : ℤ) = y := Int.toNat_of_nonneg hy0
                have hkn : k ∈ Finset.range n := Finset.mem_range.mpr (by omega)
                rw [Set.mem_iUnion₂]
                refine ⟨k, hkn, ?_, by simp [hk_eq]⟩
                have hxr : x ≤ Rn k ω := (cluster_le_domSet k (hG k) x (hk_eq.symm ▸ hxy)).1
                have hxl : -x ≤ Rn k (fun e => ω (reflEdge e)) := by
                  have hcl' : (-x, (k : ℤ)) ∈ cluster {e | ω (reflEdge e)} :=
                    cluster_refl.mpr (by simpa [hk_eq] using hxy)
                  exact (cluster_le_domSet k (hG_refl k) (-x) hcl').1
                exact ⟨by omega, hxr⟩
              refine Set.Finite.subset ?_ hcl_sub
              exact Set.Finite.biUnion (Finset.finite_toSet _) fun y _ =>
                (Set.finite_Icc _ _).prod (Set.finite_singleton _)
            exact hinf hfin_cl
          rw [Set.mem_iInter]
          intro n
          rcases hunb n with ⟨w, hw, hwn⟩
          exact cluster_reach_level hw n hwn
  apply le_zero_iff.mp
  calc
    μPi Edge {ω | (cluster {e | ω e}).Infinite}
        ≤ μPi Edge (BadH ∪ BadV ∪ BadRefl ∪ ReachAll) := measure_mono hsub
    _ ≤ μPi Edge (BadH ∪ BadV ∪ BadRefl) + μPi Edge ReachAll := measure_union_le _ _
    _ ≤ μPi Edge (BadH ∪ BadV) + μPi Edge BadRefl + μPi Edge ReachAll :=
        add_le_add (measure_union_le _ _) le_rfl
    _ ≤ μPi Edge BadH + μPi Edge BadV + μPi Edge BadRefl + μPi Edge ReachAll :=
        add_le_add (add_le_add (measure_union_le _ _) le_rfl) le_rfl
    _ = 0 := by rw [μPi_BadH_zero, μPi_BadV_zero, hBadRefl_zero, hReachAll_zero]; simp

private lemma theta_p0_eq_zero : theta p0 = 0 := by
  unfold theta
  rw [setBernoulli_apply]
  have himg : (fun t : Set Edge => fun i : Edge => i ∈ t) '' {s : Set Edge | (cluster s).Infinite} =
      {ω : Edge → Prop | (cluster {e | ω e}).Infinite} := by
    ext ω
    simp only [Set.mem_image, Set.mem_setOf_eq]
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact hs
    · intro hω
      exact ⟨{e | ω e}, hω, rfl⟩
  rw [himg]
  have hmeas_eq :
      (Measure.infinitePi fun i : Edge =>
        toNNReal p0 • Measure.dirac (i ∈ (Set.univ : Set Edge)) +
        toNNReal (σ p0) • Measure.dirac False) = μPi Edge := by
    unfold μPi ν
    congr 1
  rw [hmeas_eq, μPi_infinite_cluster_zero]
  simp

private lemma half_lt_pc : (1 / 2 : ℝ) < pc := by
  have hp0_mem : (p0 : ℝ) ∈ (fun p : I => (p : ℝ)) '' {p | theta p = 0} :=
    ⟨p0, theta_p0_eq_zero, rfl⟩
  have hbdd : BddAbove ((fun p : I => (p : ℝ)) '' {p | theta p = 0}) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨p, _, rfl⟩
    exact p.2.2
  have hle : (p0 : ℝ) ≤ pc := le_csSup hbdd hp0_mem
  have hlt : (1 / 2 : ℝ) < (p0 : ℝ) := by norm_num [p0, pR]
  exact lt_of_lt_of_le hlt hle

end MO116117Proof

theorem OMA.solution : type_of% @OMA.S_mo_116117.main :=
  MO116117Proof.half_lt_pc
