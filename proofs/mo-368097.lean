import OMAStatements.S_mo_368097
import Mathlib

namespace OMA.P368097

open OMA.S_mo_368097 MeasureTheory Filter Topology

def Valid (m : Margins) : Prop :=
  0 ≤ m.a ∧ 0 ≤ m.b ∧ 0 ≤ m.c ∧ 0 ≤ m.d

noncomputable def hazard (r s : ℝ) (m : Margins) : ℝ :=
  (r / (r + m.a + m.b) + s / (s + m.c + m.d)) / 2

lemma isProbabilityMeasure_uniform : IsProbabilityMeasure uniform := by
  refine ⟨?_⟩
  simp only [uniform, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Icc]
  norm_num

noncomputable def piUnif (k : ℕ) : Measure (Fin k → ℝ) :=
  Measure.pi (fun _ : Fin k => uniform)

lemma isProbabilityMeasure_piUnif (k : ℕ) : IsProbabilityMeasure (piUnif k) := by
  have : IsProbabilityMeasure uniform := isProbabilityMeasure_uniform
  dsimp [piUnif]
  infer_instance

def extend (k : ℕ) (u : Fin k → ℝ) : ℕ → ℝ :=
  fun t => if h : t < k then u ⟨t, h⟩ else 0

noncomputable def runFrom (r s : ℝ) (st : State) (u : ℕ → ℝ) : ℕ → State
  | 0 => st
  | k + 1 => step r s (runFrom r s st u k) (u k)

lemma runFrom_live (r s : ℝ) (m : Margins) (u : ℕ → ℝ) (k : ℕ) :
    runFrom r s (.live m) u k = run r s m u k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [runFrom, run, ih]

lemma runFrom_hitX (r s : ℝ) (u : ℕ → ℝ) (k : ℕ) :
    runFrom r s .hitX u k = .hitX := by
  induction k with
  | zero => rfl
  | succ k ih => simp [runFrom, step, ih]

lemma runFrom_hitY (r s : ℝ) (u : ℕ → ℝ) (k : ℕ) :
    runFrom r s .hitY u k = .hitY := by
  induction k with
  | zero => rfl
  | succ k ih => simp [runFrom, step, ih]

lemma runFrom_succ_left (r s : ℝ) (st : State) (u : ℕ → ℝ) (k : ℕ) :
    runFrom r s st u (k + 1) = runFrom r s (step r s st (u 0)) (fun t => u (t + 1)) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [runFrom] at ih ⊢
    rw [ih]

lemma runFrom_congr (r s : ℝ) (st : State) {u v : ℕ → ℝ} (k : ℕ)
    (huv : ∀ t < k, u t = v t) :
    runFrom r s st u k = runFrom r s st v k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [runFrom]
    rw [ih (fun t ht => huv t (Nat.lt_succ_of_lt ht)), huv k (Nat.lt_succ_self k)]

section Measurability

abbrev EncState := ℝ × ℝ × ℝ × ℝ × ℝ

def encodeState : State → EncState
  | .live m => (0, m.a, m.b, m.c, m.d)
  | .hitX => (1, 0, 0, 0, 0)
  | .hitY => (2, 0, 0, 0, 0)

noncomputable def decodeState (x : EncState) : State :=
  if x.1 = 0 then .live ⟨x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2⟩
  else if x.1 = 1 then .hitX
  else .hitY

lemma decode_encode (st : State) : decodeState (encodeState st) = st := by
  cases st with
  | live m => simp [decodeState, encodeState]
  | hitX => simp [decodeState, encodeState]
  | hitY => simp [decodeState, encodeState]

lemma encode_injective : Function.Injective encodeState := by
  intro st1 st2 h
  have := congrArg decodeState h
  simpa [decode_encode] using this

lemma measurable_stepEnc (r s : ℝ) :
    Measurable (fun p : EncState × ℝ => encodeState (step r s (decodeState p.1) p.2)) := by
  have mk : Measurable (fun p : EncState × ℝ => p.1.1) := measurable_fst.comp measurable_fst
  have ma : Measurable (fun p : EncState × ℝ => p.1.2.1) :=
    measurable_fst.comp (measurable_snd.comp measurable_fst)
  have mb : Measurable (fun p : EncState × ℝ => p.1.2.2.1) :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))
  have mc : Measurable (fun p : EncState × ℝ => p.1.2.2.2.1) :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_fst)))
  have md : Measurable (fun p : EncState × ℝ => p.1.2.2.2.2) :=
    measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_fst)))
  have mu : Measurable (fun p : EncState × ℝ => p.2) := measurable_snd
  have mx : Measurable (fun p : EncState × ℝ => 2 * p.2 * (r + p.1.2.1 + p.1.2.2.1)) :=
    (measurable_const.mul mu).mul ((measurable_const.add ma).add mb)
  have my : Measurable (fun p : EncState × ℝ => (2 * p.2 - 1) * (s + p.1.2.2.2.1 + p.1.2.2.2.2)) :=
    ((measurable_const.mul mu).sub measurable_const).mul ((measurable_const.add mc).add md)
  let fn : EncState × ℝ → EncState := fun p =>
    let k := p.1.1
    let a := p.1.2.1
    let b := p.1.2.2.1
    let c := p.1.2.2.2.1
    let d := p.1.2.2.2.2
    let u := p.2
    if k = 0 then
      if u < 1 / 2 then
        let x := 2 * u * (r + a + b)
        if x < a then (0, a - x, b, c, d)
        else if x ≤ a + r then (1, 0, 0, 0, 0)
        else (0, a, x - a - r, c, d)
      else
        let y := (2 * u - 1) * (s + c + d)
        if y < c then (0, a, b, c - y, d)
        else if y ≤ c + s then (2, 0, 0, 0, 0)
        else (0, a, b, c, y - c - s)
    else if k = 1 then (1, 0, 0, 0, 0)
    else (2, 0, 0, 0, 0)
  have hfn : Measurable fn := by
    refine Measurable.ite (mk (MeasurableSet.singleton 0)) ?_ ?_
    · refine Measurable.ite (measurableSet_lt mu measurable_const) ?_ ?_
      · refine Measurable.ite (measurableSet_lt mx ma) ?_ ?_
        · exact measurable_const.prodMk ((ma.sub mx).prodMk (mb.prodMk (mc.prodMk md)))
        · refine Measurable.ite (measurableSet_le mx (ma.add measurable_const)) measurable_const ?_
          exact measurable_const.prodMk (ma.prodMk (((mx.sub ma).sub measurable_const).prodMk (mc.prodMk md)))
      · refine Measurable.ite (measurableSet_lt my mc) ?_ ?_
        · exact measurable_const.prodMk (ma.prodMk (mb.prodMk ((mc.sub my).prodMk md)))
        · refine Measurable.ite (measurableSet_le my (mc.add measurable_const)) measurable_const ?_
          exact measurable_const.prodMk (ma.prodMk (mb.prodMk (mc.prodMk ((my.sub mc).sub measurable_const))))
    · exact Measurable.ite (mk (MeasurableSet.singleton 1)) measurable_const measurable_const
  have heq : fn = fun p : EncState × ℝ => encodeState (step r s (decodeState p.1) p.2) := by
    funext p
    dsimp [fn, decodeState]
    by_cases hk0 : p.1.1 = 0
    · simp only [if_pos hk0, step, encodeState]
      by_cases hu : p.2 < 1 / 2
      · simp only [if_pos hu]
        by_cases hx1 : 2 * p.2 * (r + p.1.2.1 + p.1.2.2.1) < p.1.2.1
        · simp [hx1]
        · by_cases hx2 : 2 * p.2 * (r + p.1.2.1 + p.1.2.2.1) ≤ p.1.2.1 + r
          · simp [hx1, hx2]
          · simp [hx1, hx2]
      · simp only [if_neg hu]
        by_cases hy1 : (2 * p.2 - 1) * (s + p.1.2.2.2.1 + p.1.2.2.2.2) < p.1.2.2.2.1
        · simp [hy1]
        · by_cases hy2 : (2 * p.2 - 1) * (s + p.1.2.2.2.1 + p.1.2.2.2.2) ≤ p.1.2.2.2.1 + s
          · simp [hy1, hy2]
          · simp [hy1, hy2]
    · by_cases hk1 : p.1.1 = 1
      · simp [hk0, hk1, step, encodeState]
      · simp [hk0, hk1, step, encodeState]
  exact heq ▸ hfn

lemma measurable_runFromEnc (r s : ℝ) (k : ℕ) :
    Measurable (fun p : EncState × (Fin k → ℝ) =>
      encodeState (runFrom r s (decodeState p.1) (extend k p.2) k)) := by
  induction k with
  | zero =>
    have hfun : (fun p : EncState × (Fin 0 → ℝ) =>
        encodeState (runFrom r s (decodeState p.1) (extend 0 p.2) 0)) =
        (fun p : EncState × (Fin 0 → ℝ) => encodeState (decodeState p.1)) := by
      ext p <;> rfl
    have hdec : Measurable (fun x : EncState => encodeState (decodeState x)) := by
      let g : EncState → EncState := fun x =>
        if x.1 = 0 then (0, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2)
        else if x.1 = 1 then (1, 0, 0, 0, 0)
        else (2, 0, 0, 0, 0)
      have hg : Measurable g := by
        refine Measurable.ite (measurable_fst (MeasurableSet.singleton 0)) ?_ ?_
        · exact measurable_const.prodMk measurable_snd
        · exact Measurable.ite (measurable_fst (MeasurableSet.singleton 1)) measurable_const measurable_const
      have heq : g = fun x => encodeState (decodeState x) := by
        funext x
        dsimp [g, decodeState]
        by_cases hx0 : x.1 = 0
        · simp [hx0, encodeState]
        · by_cases hx1 : x.1 = 1
          · simp [hx0, hx1, encodeState]
          · simp [hx0, hx1, encodeState]
      exact heq ▸ hg
    exact hfun ▸ hdec.comp measurable_fst
  | succ k ih =>
    have hm_trunc : Measurable (fun p : EncState × (Fin (k + 1) → ℝ) =>
        (p.1, fun i : Fin k => p.2 i.castSucc)) :=
      measurable_fst.prodMk (measurable_pi_lambda _ (fun i => (measurable_pi_apply i.castSucc).comp measurable_snd))
    have hm_prev : Measurable (fun p : EncState × (Fin (k + 1) → ℝ) =>
        encodeState (runFrom r s (decodeState p.1) (extend k (fun i => p.2 i.castSucc)) k)) :=
      ih.comp hm_trunc
    have hm_pair : Measurable (fun p : EncState × (Fin (k + 1) → ℝ) =>
        (encodeState (runFrom r s (decodeState p.1) (extend k (fun i => p.2 i.castSucc)) k), p.2 (Fin.last k))) :=
      hm_prev.prodMk ((measurable_pi_apply (Fin.last k)).comp measurable_snd)
    have hcomp := (measurable_stepEnc r s).comp hm_pair
    have heq : ((fun p => encodeState (step r s (decodeState p.1) p.2)) ∘
        (fun p : EncState × (Fin (k + 1) → ℝ) =>
          (encodeState (runFrom r s (decodeState p.1) (extend k (fun i => p.2 i.castSucc)) k), p.2 (Fin.last k)))) =
        (fun p : EncState × (Fin (k + 1) → ℝ) =>
          encodeState (runFrom r s (decodeState p.1) (extend (k + 1) p.2) (k + 1))) := by
      funext p
      simp only [Function.comp_apply, runFrom, decode_encode]
      have hrun : runFrom r s (decodeState p.1) (extend k fun i => p.2 i.castSucc) k =
          runFrom r s (decodeState p.1) (extend (k + 1) p.2) k := by
        refine runFrom_congr r s (decodeState p.1) k ?_
        intro t ht
        simp [extend, ht, Nat.lt_succ_of_lt ht]
      have hk : p.2 (Fin.last k) = extend (k + 1) p.2 k := by
        simp only [extend, Nat.lt_succ_self, ↓reduceDIte]
        rfl
      rw [hrun, hk]
    exact heq ▸ hcomp

lemma measurableSet_hitEvent (r s : ℝ) (m : Margins) (k : ℕ) (hit : State) :
    MeasurableSet {u : Fin k → ℝ | run r s m (extend k u) k = hit} := by
  have hm : Measurable (fun u : Fin k → ℝ => encodeState (run r s m (extend k u) k)) := by
    have h := (measurable_runFromEnc r s k).comp
      (measurable_const.prodMk measurable_id : Measurable (fun u : Fin k → ℝ => (encodeState (.live m), u)))
    have heq : ((fun p : EncState × (Fin k → ℝ) => encodeState (runFrom r s (decodeState p.1) (extend k p.2) k)) ∘
        (fun u : Fin k → ℝ => (encodeState (.live m), u))) =
        (fun u : Fin k → ℝ => encodeState (run r s m (extend k u) k)) := by
      funext u
      simp [decode_encode, runFrom_live]
    exact heq ▸ h
  have hpre : {u : Fin k → ℝ | run r s m (extend k u) k = hit} =
      (fun u : Fin k → ℝ => encodeState (run r s m (extend k u) k)) ⁻¹' {encodeState hit} := by
    ext u
    exact encode_injective.eq_iff.symm
  rw [hpre]
  exact hm (MeasurableSet.singleton (encodeState hit))

lemma measurableSet_hitEvent_step (r s : ℝ) (m : Margins) (k : ℕ) (hit : State) :
    MeasurableSet {p : ℝ × (Fin k → ℝ) | runFrom r s (step r s (.live m) p.1) (extend k p.2) k = hit} := by
  have hm_step : Measurable (fun p : ℝ × (Fin k → ℝ) =>
      (encodeState (step r s (.live m) p.1), p.2)) := by
    have h1 := (measurable_stepEnc r s).comp
      (measurable_const.prodMk measurable_fst : Measurable (fun p : ℝ × (Fin k → ℝ) => (encodeState (.live m), p.1)))
    have heq1 : ((fun q : EncState × ℝ => encodeState (step r s (decodeState q.1) q.2)) ∘
        (fun p : ℝ × (Fin k → ℝ) => (encodeState (.live m), p.1))) =
        (fun p : ℝ × (Fin k → ℝ) => encodeState (step r s (.live m) p.1)) := by
      funext p
      simp [decode_encode]
    exact (heq1 ▸ h1).prodMk measurable_snd
  have hm : Measurable (fun p : ℝ × (Fin k → ℝ) =>
      encodeState (runFrom r s (step r s (.live m) p.1) (extend k p.2) k)) := by
    have h := (measurable_runFromEnc r s k).comp hm_step
    have heq : ((fun q : EncState × (Fin k → ℝ) => encodeState (runFrom r s (decodeState q.1) (extend k q.2) k)) ∘
        (fun p : ℝ × (Fin k → ℝ) => (encodeState (step r s (.live m) p.1), p.2))) =
        (fun p : ℝ × (Fin k → ℝ) => encodeState (runFrom r s (step r s (.live m) p.1) (extend k p.2) k)) := by
      funext p
      simp [decode_encode]
    exact heq ▸ h
  have hpre : {p : ℝ × (Fin k → ℝ) | runFrom r s (step r s (.live m) p.1) (extend k p.2) k = hit} =
      (fun p : ℝ × (Fin k → ℝ) => encodeState (runFrom r s (step r s (.live m) p.1) (extend k p.2) k)) ⁻¹'
        {encodeState hit} := by
    ext p
    exact encode_injective.eq_iff.symm
  rw [hpre]
  exact hm (MeasurableSet.singleton (encodeState hit))

end Measurability

noncomputable def stepProb (r s : ℝ) (m : Margins) (k : ℕ) (hit : State) (u0 : ℝ) : ℝ :=
  (piUnif k {v : Fin k → ℝ | runFrom r s (step r s (.live m) u0) (extend k v) k = hit}).toReal

lemma measurable_stepProb (r s : ℝ) (m : Margins) (k : ℕ) (hit : State) :
    Measurable (stepProb r s m k hit) := by
  have := isProbabilityMeasure_piUnif k
  let S : Set (ℝ × (Fin k → ℝ)) :=
    {p | runFrom r s (step r s (.live m) p.1) (extend k p.2) k = hit}
  have hS : MeasurableSet S := measurableSet_hitEvent_step r s m k hit
  exact (measurable_measure_prodMk_left (ν := piUnif k) hS).ennreal_toReal

lemma stepProb_nonneg (r s : ℝ) (m : Margins) (k : ℕ) (hit : State) (u0 : ℝ) :
    0 ≤ stepProb r s m k hit u0 :=
  ENNReal.toReal_nonneg

lemma stepProb_le_one (r s : ℝ) (m : Margins) (k : ℕ) (hit : State) (u0 : ℝ) :
    stepProb r s m k hit u0 ≤ 1 := by
  have := isProbabilityMeasure_piUnif k
  unfold stepProb
  calc (piUnif k {v | runFrom r s (step r s (.live m) u0) (extend k v) k = hit}).toReal
      ≤ (piUnif k Set.univ).toReal :=
        ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.subset_univ _))
    _ = 1 := by simp

lemma stepProb_live (r s : ℝ) (m : Margins) (k : ℕ) (hit : State) (u0 : ℝ)
    {m' : Margins} (hst : step r s (.live m) u0 = .live m') :
    stepProb r s m k hit u0 = hitProb r s m' k hit := by
  unfold stepProb hitProb
  rw [hst]
  congr 2
  ext v
  simp only [Set.mem_setOf_eq, runFrom_live]
  rfl

lemma stepProb_hitX_hitX (r s : ℝ) (m : Margins) (k : ℕ) (u0 : ℝ)
    (hst : step r s (.live m) u0 = .hitX) :
    stepProb r s m k .hitX u0 = 1 := by
  have := isProbabilityMeasure_piUnif k
  unfold stepProb
  rw [hst]
  simp [runFrom_hitX]

lemma stepProb_hitX_hitY (r s : ℝ) (m : Margins) (k : ℕ) (u0 : ℝ)
    (hst : step r s (.live m) u0 = .hitY) :
    stepProb r s m k .hitX u0 = 0 := by
  unfold stepProb
  rw [hst]
  have hemp : {v : Fin k → ℝ | runFrom r s .hitY (extend k v) k = .hitX} = ∅ := by
    ext v
    simp [runFrom_hitY]
  rw [hemp, measure_empty, ENNReal.toReal_zero]

lemma stepProb_hitY_hitX (r s : ℝ) (m : Margins) (k : ℕ) (u0 : ℝ)
    (hst : step r s (.live m) u0 = .hitX) :
    stepProb r s m k .hitY u0 = 0 := by
  unfold stepProb
  rw [hst]
  have hemp : {v : Fin k → ℝ | runFrom r s .hitX (extend k v) k = .hitY} = ∅ := by
    ext v
    simp [runFrom_hitX]
  rw [hemp, measure_empty, ENNReal.toReal_zero]

lemma stepProb_hitY_hitY (r s : ℝ) (m : Margins) (k : ℕ) (u0 : ℝ)
    (hst : step r s (.live m) u0 = .hitY) :
    stepProb r s m k .hitY u0 = 1 := by
  have := isProbabilityMeasure_piUnif k
  unfold stepProb
  rw [hst]
  simp [runFrom_hitY]

lemma piUnif_stepProb_eq (r s : ℝ) (m : Margins) (k : ℕ) (hit : State) (u0 : ℝ) :
    piUnif k {v | runFrom r s (step r s (.live m) u0) (extend k v) k = hit} =
      ENNReal.ofReal (stepProb r s m k hit u0) := by
  have := isProbabilityMeasure_piUnif k
  unfold stepProb
  rw [ENNReal.ofReal_toReal (measure_ne_top _ _)]

lemma integrableOn_stepProb (r s : ℝ) (m : Margins) (k : ℕ) (hit : State) :
    IntegrableOn (stepProb r s m k hit) (Set.Icc 0 1) volume := by
  have hmeas : AEStronglyMeasurable (stepProb r s m k hit) (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    (measurable_stepProb r s m k hit).aestronglyMeasurable
  have hbound : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Icc (0 : ℝ) 1) volume :=
    integrableOn_const (by simp) (by norm_num)
  refine hbound.mono' hmeas ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (stepProb_nonneg r s m k hit x)]
  exact stepProb_le_one r s m k hit x

lemma intervalIntegrable_stepProb (r s : ℝ) (m : Margins) (k : ℕ) (hit : State)
    {p q : ℝ} (hp0 : 0 ≤ p) (hpq : p ≤ q) (hq1 : q ≤ 1) :
    IntervalIntegrable (stepProb r s m k hit) volume p q := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hpq]
  exact (integrableOn_stepProb r s m k hit).mono_set (fun x hx => ⟨hp0.trans hx.1.le, hx.2.trans hq1⟩)

lemma hitProb_nonneg (r s : ℝ) (m : Margins) (k : ℕ) (hit : State) :
    0 ≤ hitProb r s m k hit :=
  ENNReal.toReal_nonneg

lemma hitProb_le_one (r s : ℝ) (m : Margins) (k : ℕ) (hit : State) :
    hitProb r s m k hit ≤ 1 := by
  have := isProbabilityMeasure_piUnif k
  unfold hitProb
  change (piUnif k _).toReal ≤ 1
  calc (piUnif k _).toReal ≤ (piUnif k Set.univ).toReal :=
        ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.subset_univ _))
    _ = 1 := by simp

lemma hitProb_zero_of_ne (r s : ℝ) (m : Margins) {hit : State} (hne : hit ≠ .live m) :
    hitProb r s m 0 hit = 0 := by
  unfold hitProb
  change (piUnif 0 {u | run r s m (fun t => if h : t < 0 then u ⟨t, h⟩ else 0) 0 = hit}).toReal = 0
  have hemp : ({u : Fin 0 → ℝ | run r s m (fun t => if h : t < 0 then u ⟨t, h⟩ else 0) 0 = hit} : Set (Fin 0 → ℝ)) = ∅ := by
    ext u
    simp [run, hne.symm]
  rw [hemp, measure_empty, ENNReal.toReal_zero]

lemma hitProb_add_le_one (r s : ℝ) (m : Margins) (k : ℕ) :
    hitProb r s m k .hitX + hitProb r s m k .hitY ≤ 1 := by
  have := isProbabilityMeasure_piUnif k
  let AX : Set (Fin k → ℝ) := {u | run r s m (extend k u) k = .hitX}
  let AY : Set (Fin k → ℝ) := {u | run r s m (extend k u) k = .hitY}
  have hdisj : Disjoint AX AY := by
    rw [Set.disjoint_left]
    intro u hX hY
    simp only [AX, AY, Set.mem_setOf_eq] at hX hY
    rw [hX] at hY
    cases hY
  have hmY : MeasurableSet AY := measurableSet_hitEvent r s m k .hitY
  have hsum : piUnif k AX + piUnif k AY = piUnif k (AX ∪ AY) :=
    (measure_union hdisj hmY).symm
  have hle : piUnif k (AX ∪ AY) ≤ 1 :=
    (measure_mono (Set.subset_univ _)).trans_eq measure_univ
  unfold hitProb
  change (piUnif k AX).toReal + (piUnif k AY).toReal ≤ 1
  rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), hsum]
  calc (piUnif k (AX ∪ AY)).toReal ≤ (1 : ENNReal).toReal :=
        ENNReal.toReal_mono ENNReal.one_ne_top hle
    _ = 1 := ENNReal.toReal_one

lemma hitProb_succ_eq_intervalIntegral (r s : ℝ) (m : Margins) (k : ℕ) (hit : State) :
    hitProb r s m (k + 1) hit = ∫ u0 in (0 : ℝ)..1, stepProb r s m k hit u0 := by
  have := isProbabilityMeasure_uniform
  have := isProbabilityMeasure_piUnif k
  have := isProbabilityMeasure_piUnif (k + 1)
  let e : (Fin (k + 1) → ℝ) ≃ᵐ ℝ × (Fin k → ℝ) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0
  have hmp : MeasurePreserving e (piUnif (k + 1)) (uniform.prod (piUnif k)) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => uniform) 0
  let S : Set (Fin (k + 1) → ℝ) := {u | run r s m (extend (k + 1) u) (k + 1) = hit}
  have hS : MeasurableSet S := measurableSet_hitEvent r s m (k + 1) hit
  let T : Set (ℝ × (Fin k → ℝ)) :=
    {p | runFrom r s (step r s (.live m) p.1) (extend k p.2) k = hit}
  have hT : MeasurableSet T := measurableSet_hitEvent_step r s m k hit
  have hpre : e.symm ⁻¹' S = T := by
    ext p
    simp only [S, T, Set.mem_preimage, Set.mem_setOf_eq, ← runFrom_live]
    rw [runFrom_succ_left]
    have h0 : extend (k + 1) (e.symm p) 0 = p.1 := by
      simp [extend, e, MeasurableEquiv.piFinSuccAbove_symm_apply]
    rw [h0]
    have hrun : runFrom r s (step r s (.live m) p.1) (fun t => extend (k + 1) (e.symm p) (t + 1)) k =
        runFrom r s (step r s (.live m) p.1) (extend k p.2) k := by
      refine runFrom_congr r s (step r s (.live m) p.1) k ?_
      intro t ht
      have hsucc : extend (k + 1) (e.symm p) (t + 1) = p.2 ⟨t, ht⟩ := by
        simp only [extend, Nat.succ_lt_succ ht, ↓reduceDIte, e, MeasurableEquiv.piFinSuccAbove_symm_apply]
        exact Fin.cons_succ (α := fun _ => ℝ) p.1 p.2 ⟨t, ht⟩
      rw [hsucc]
      simp [extend, ht]
    rw [hrun]
  have hmeas_eq : piUnif (k + 1) S = (uniform.prod (piUnif k)) T := by
    rw [← hpre, (hmp.symm.measure_preimage hS.nullMeasurableSet)]
  have hprod : (uniform.prod (piUnif k)) T =
      ∫⁻ u0, ENNReal.ofReal (stepProb r s m k hit u0) ∂uniform := by
    rw [Measure.prod_apply hT]
    refine lintegral_congr (fun u0 => ?_)
    exact piUnif_stepProb_eq r s m k hit u0
  unfold hitProb
  change (piUnif (k + 1) S).toReal = _
  rw [hmeas_eq, hprod]
  have hint : (∫⁻ u0, ENNReal.ofReal (stepProb r s m k hit u0) ∂uniform).toReal =
      ∫ u0 in Set.Icc (0 : ℝ) 1, stepProb r s m k hit u0 := by
    rw [← integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ (fun u0 => stepProb_nonneg r s m k hit u0))
      (measurable_stepProb r s m k hit).aestronglyMeasurable]
    exact rfl
  rw [hint, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]

lemma integral_Icc_hitProb_eq_intervalIntegral (r s : ℝ) (k : ℕ) (hit : State)
    (upd : ℝ → Margins) {R : ℝ} (hR : 0 ≤ R) :
    (∫ t in Set.Icc 0 R, hitProb r s (upd t) k hit) = ∫ t in (0 : ℝ)..R, hitProb r s (upd t) k hit := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hR]

lemma integral_congr_Ioo {f g : ℝ → ℝ} {p q : ℝ} (hpq : p ≤ q)
    (hfg : ∀ u ∈ Set.Ioo p q, f u = g u) :
    (∫ u in p..q, f u) = ∫ u in p..q, g u := by
  refine intervalIntegral.integral_congr_ae ?_
  have hq : ∀ᵐ u : ℝ, u ≠ q := compl_mem_ae_iff.mpr Real.volume_singleton
  filter_upwards [hq] with u huq hu_ioc
  rw [Set.uIoc_of_le hpq] at hu_ioc
  exact hfg u ⟨hu_ioc.1, lt_of_le_of_ne hu_ioc.2 huq⟩

lemma integral_split_six {f : ℝ → ℝ} {t1 t2 t3 t4 t5 : ℝ}
    (h01 : IntervalIntegrable f volume 0 t1)
    (h12 : IntervalIntegrable f volume t1 t2)
    (h23 : IntervalIntegrable f volume t2 t3)
    (h34 : IntervalIntegrable f volume t3 t4)
    (h45 : IntervalIntegrable f volume t4 t5)
    (h56 : IntervalIntegrable f volume t5 1) :
    (∫ u in (0 : ℝ)..1, f u) =
      (∫ u in (0 : ℝ)..t1, f u) + (∫ u in t1..t2, f u) +
      (∫ u in t2..t3, f u) + (∫ u in t3..t4, f u) +
      (∫ u in t4..t5, f u) + (∫ u in t5..1, f u) := by
  have h02 := (intervalIntegral.integral_add_adjacent_intervals h01 h12).symm
  have h03 := (intervalIntegral.integral_add_adjacent_intervals (h01.trans h12) h23).symm
  have h04 := (intervalIntegral.integral_add_adjacent_intervals ((h01.trans h12).trans h23) h34).symm
  have h05 := (intervalIntegral.integral_add_adjacent_intervals (((h01.trans h12).trans h23).trans h34) h45).symm
  have h06 := (intervalIntegral.integral_add_adjacent_intervals ((((h01.trans h12).trans h23).trans h34).trans h45) h56).symm
  linarith

lemma step_Ioo_1 {r s : ℝ} {m : Margins} (hr : 0 < r) (ha : 0 ≤ m.a) (hb : 0 ≤ m.b)
    {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) (m.a / (2 * (r + m.a + m.b)))) :
    step r s (.live m) u = .live { m with a := m.a - 2 * u * (r + m.a + m.b) } := by
  have hLx2 : 0 < 2 * (r + m.a + m.b) := by linarith
  have hu_lt : u < 1 / 2 := by
    have hle : m.a / (2 * (r + m.a + m.b)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hLx2 (by norm_num)]
      linarith
    linarith [hu.2]
  have hx_lt : 2 * u * (r + m.a + m.b) < m.a := by
    have := (lt_div_iff₀ hLx2).mp hu.2
    linarith
  dsimp [step]
  rw [if_pos hu_lt, if_pos hx_lt]

lemma step_Ioo_2 {r s : ℝ} {m : Margins} (hr : 0 < r) (ha : 0 ≤ m.a) (hb : 0 ≤ m.b)
    {u : ℝ} (hu : u ∈ Set.Ioo (m.a / (2 * (r + m.a + m.b))) ((m.a + r) / (2 * (r + m.a + m.b)))) :
    step r s (.live m) u = .hitX := by
  have hLx2 : 0 < 2 * (r + m.a + m.b) := by linarith
  have hu_lt : u < 1 / 2 := by
    have hle : (m.a + r) / (2 * (r + m.a + m.b)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hLx2 (by norm_num)]
      linarith
    linarith [hu.2]
  have hx_ge : ¬ (2 * u * (r + m.a + m.b) < m.a) := by
    have := (div_lt_iff₀ hLx2).mp hu.1
    linarith
  have hx_le : 2 * u * (r + m.a + m.b) ≤ m.a + r := by
    have := (lt_div_iff₀ hLx2).mp hu.2
    linarith
  dsimp [step]
  rw [if_pos hu_lt, if_neg hx_ge, if_pos hx_le]

lemma step_Ioo_3 {r s : ℝ} {m : Margins} (hr : 0 < r) (ha : 0 ≤ m.a) (hb : 0 ≤ m.b)
    {u : ℝ} (hu : u ∈ Set.Ioo ((m.a + r) / (2 * (r + m.a + m.b))) (1 / 2)) :
    step r s (.live m) u = .live { m with b := 2 * u * (r + m.a + m.b) - m.a - r } := by
  have hLx2 : 0 < 2 * (r + m.a + m.b) := by linarith
  have hu_lt : u < 1 / 2 := hu.2
  have hx_gt : m.a + r < 2 * u * (r + m.a + m.b) := by
    have := (div_lt_iff₀ hLx2).mp hu.1
    linarith
  have hx_ge : ¬ (2 * u * (r + m.a + m.b) < m.a) := by linarith
  have hx_nle : ¬ (2 * u * (r + m.a + m.b) ≤ m.a + r) := by linarith
  dsimp [step]
  rw [if_pos hu_lt, if_neg hx_ge, if_neg hx_nle]

lemma step_Ioo_4 {r s : ℝ} {m : Margins} (hs : 0 < s) (hc : 0 ≤ m.c) (hd : 0 ≤ m.d)
    {u : ℝ} (hu : u ∈ Set.Ioo (1 / 2 : ℝ) (1 / 2 + m.c / (2 * (s + m.c + m.d)))) :
    step r s (.live m) u = .live { m with c := m.c - (2 * u - 1) * (s + m.c + m.d) } := by
  have hLy2 : 0 < 2 * (s + m.c + m.d) := by linarith
  have hu_ge : ¬ (u < 1 / 2) := by linarith [hu.1]
  have hy_lt : (2 * u - 1) * (s + m.c + m.d) < m.c := by
    have h1 : u - 1 / 2 < m.c / (2 * (s + m.c + m.d)) := by linarith [hu.2]
    have h2 := (lt_div_iff₀ hLy2).mp h1
    linarith
  dsimp [step]
  rw [if_neg hu_ge, if_pos hy_lt]

lemma step_Ioo_5 {r s : ℝ} {m : Margins} (hs : 0 < s) (hc : 0 ≤ m.c) (hd : 0 ≤ m.d)
    {u : ℝ} (hu : u ∈ Set.Ioo (1 / 2 + m.c / (2 * (s + m.c + m.d))) (1 / 2 + (m.c + s) / (2 * (s + m.c + m.d)))) :
    step r s (.live m) u = .hitY := by
  have hLy2 : 0 < 2 * (s + m.c + m.d) := by linarith
  have hc_nonneg : 0 ≤ m.c / (2 * (s + m.c + m.d)) := div_nonneg hc hLy2.le
  have hu_ge : ¬ (u < 1 / 2) := by linarith [hu.1]
  have hy_ge : ¬ ((2 * u - 1) * (s + m.c + m.d) < m.c) := by
    have h1 : m.c / (2 * (s + m.c + m.d)) < u - 1 / 2 := by linarith [hu.1]
    have h2 := (div_lt_iff₀ hLy2).mp h1
    linarith
  have hy_le : (2 * u - 1) * (s + m.c + m.d) ≤ m.c + s := by
    have h1 : u - 1 / 2 < (m.c + s) / (2 * (s + m.c + m.d)) := by linarith [hu.2]
    have h2 := (lt_div_iff₀ hLy2).mp h1
    linarith
  dsimp [step]
  rw [if_neg hu_ge, if_neg hy_ge, if_pos hy_le]

lemma step_Ioo_6 {r s : ℝ} {m : Margins} (hs : 0 < s) (hc : 0 ≤ m.c) (hd : 0 ≤ m.d)
    {u : ℝ} (hu : u ∈ Set.Ioo (1 / 2 + (m.c + s) / (2 * (s + m.c + m.d))) (1 : ℝ)) :
    step r s (.live m) u = .live { m with d := (2 * u - 1) * (s + m.c + m.d) - m.c - s } := by
  have hLy2 : 0 < 2 * (s + m.c + m.d) := by linarith
  have hcs_nonneg : 0 ≤ (m.c + s) / (2 * (s + m.c + m.d)) := div_nonneg (by linarith) hLy2.le
  have hu_ge : ¬ (u < 1 / 2) := by linarith [hu.1]
  have hy_gt : m.c + s < (2 * u - 1) * (s + m.c + m.d) := by
    have h1 : (m.c + s) / (2 * (s + m.c + m.d)) < u - 1 / 2 := by linarith [hu.1]
    have h2 := (div_lt_iff₀ hLy2).mp h1
    linarith
  have hy_ge : ¬ ((2 * u - 1) * (s + m.c + m.d) < m.c) := by linarith
  have hy_nle : ¬ ((2 * u - 1) * (s + m.c + m.d) ≤ m.c + s) := by linarith
  dsimp [step]
  rw [if_neg hu_ge, if_neg hy_ge, if_neg hy_nle]

section Part1

lemma hitProb_hitX_succ_eq_formula {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    {m : Margins} (hm : Valid m) (k : ℕ) :
    hitProb r s m (k + 1) .hitX =
      (r + (∫ a in Set.Icc 0 m.a, hitProb r s {m with a := a} k .hitX) +
        (∫ b in Set.Icc 0 m.b, hitProb r s {m with b := b} k .hitX)) / (2 * (r + m.a + m.b)) +
      ((∫ c in Set.Icc 0 m.c, hitProb r s {m with c := c} k .hitX) +
        (∫ d in Set.Icc 0 m.d, hitProb r s {m with d := d} k .hitX)) / (2 * (s + m.c + m.d)) := by
  rcases hm with ⟨ha, hb, hc, hd⟩
  let Lx := r + m.a + m.b
  let Ly := s + m.c + m.d
  have hLx : 0 < Lx := by dsimp [Lx]; linarith
  have hLy : 0 < Ly := by dsimp [Ly]; linarith
  have hLx2 : 0 < 2 * Lx := by linarith
  have hLy2 : 0 < 2 * Ly := by linarith
  let t1 := m.a / (2 * Lx)
  let t2 := (m.a + r) / (2 * Lx)
  let t3 : ℝ := 1 / 2
  let t4 := 1 / 2 + m.c / (2 * Ly)
  let t5 := 1 / 2 + (m.c + s) / (2 * Ly)
  have ht01 : 0 ≤ t1 := div_nonneg ha hLx2.le
  have ht12 : t1 ≤ t2 := div_le_div_of_nonneg_right (by linarith) hLx2.le
  have ht23 : t2 ≤ t3 := by
    dsimp [t2, t3, Lx]
    rw [div_le_div_iff₀ hLx2 (by norm_num)]
    linarith
  have ht34 : t3 ≤ t4 := by dsimp [t3, t4]; linarith [div_nonneg hc hLy2.le]
  have ht45 : t4 ≤ t5 := by
    dsimp [t4, t5]
    linarith [div_le_div_of_nonneg_right (by linarith : m.c ≤ m.c + s) hLy2.le]
  have ht56 : t5 ≤ 1 := by
    dsimp [t5, Ly]
    have : (m.c + s) / (2 * (s + m.c + m.d)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hLy2 (by norm_num)]
      linarith
    linarith
  have hi01 := intervalIntegrable_stepProb r s m k .hitX le_rfl ht01 (ht12.trans (ht23.trans (ht34.trans (ht45.trans ht56))))
  have hi12 := intervalIntegrable_stepProb r s m k .hitX ht01 ht12 (ht23.trans (ht34.trans (ht45.trans ht56)))
  have hi23 := intervalIntegrable_stepProb r s m k .hitX (ht01.trans ht12) ht23 (ht34.trans (ht45.trans ht56))
  have hi34 := intervalIntegrable_stepProb r s m k .hitX (ht01.trans (ht12.trans ht23)) ht34 (ht45.trans ht56)
  have hi45 := intervalIntegrable_stepProb r s m k .hitX (ht01.trans (ht12.trans (ht23.trans ht34))) ht45 ht56
  have hi56 := intervalIntegrable_stepProb r s m k .hitX (ht01.trans (ht12.trans (ht23.trans (ht34.trans ht45)))) ht56 le_rfl
  rw [hitProb_succ_eq_intervalIntegral, integral_split_six hi01 hi12 hi23 hi34 hi45 hi56]
  have I1 : (∫ u in (0 : ℝ)..t1, stepProb r s m k .hitX u) =
      (∫ a in Set.Icc 0 m.a, hitProb r s {m with a := a} k .hitX) / (2 * Lx) := by
    have hcongr : (∫ u in (0 : ℝ)..t1, stepProb r s m k .hitX u) =
        ∫ u in (0 : ℝ)..t1, hitProb r s {m with a := m.a - (2 * Lx) * u} k .hitX := by
      refine integral_congr_Ioo ht01 (fun u hu => ?_)
      rw [stepProb_live r s m k .hitX u (step_Ioo_1 hr ha hb hu)]
      rw [show m.a - 2 * u * (r + m.a + m.b) = m.a - 2 * Lx * u by dsimp [Lx]; ring]
    rw [hcongr, intervalIntegral.integral_comp_mul_left (fun x => hitProb r s {m with a := m.a - x} k .hitX) hLx2.ne']
    have hmul0 : (2 * Lx) * 0 = 0 := mul_zero _
    have hmult1 : (2 * Lx) * t1 = m.a := by dsimp [t1]; field_simp [hLx2.ne']
    rw [hmul0, hmult1, intervalIntegral.integral_comp_sub_left (fun a => hitProb r s {m with a := a} k .hitX) m.a]
    simp only [sub_self, sub_zero, smul_eq_mul]
    rw [integral_Icc_hitProb_eq_intervalIntegral r s k .hitX (fun a => {m with a := a}) ha]
    ring
  have I2 : (∫ u in t1..t2, stepProb r s m k .hitX u) = r / (2 * Lx) := by
    have hcongr : (∫ u in t1..t2, stepProb r s m k .hitX u) = ∫ _ in t1..t2, (1 : ℝ) := by
      refine integral_congr_Ioo ht12 (fun u hu => ?_)
      exact stepProb_hitX_hitX r s m k u (step_Ioo_2 hr ha hb hu)
    rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, mul_one]
    dsimp [t1, t2]
    ring
  have I3 : (∫ u in t2..t3, stepProb r s m k .hitX u) =
      (∫ b in Set.Icc 0 m.b, hitProb r s {m with b := b} k .hitX) / (2 * Lx) := by
    have hcongr : (∫ u in t2..t3, stepProb r s m k .hitX u) =
        ∫ u in t2..t3, hitProb r s {m with b := (2 * Lx) * u - (m.a + r)} k .hitX := by
      refine integral_congr_Ioo ht23 (fun u hu => ?_)
      rw [stepProb_live r s m k .hitX u (step_Ioo_3 hr ha hb hu)]
      rw [show 2 * u * (r + m.a + m.b) - m.a - r = 2 * Lx * u - (m.a + r) by dsimp [Lx]; ring]
    rw [hcongr, intervalIntegral.integral_comp_mul_left (fun x => hitProb r s {m with b := x - (m.a + r)} k .hitX) hLx2.ne']
    have hmult2 : (2 * Lx) * t2 = m.a + r := by dsimp [t2]; field_simp [hLx2.ne']
    have hmult3 : (2 * Lx) * t3 = m.a + r + m.b := by dsimp [t3, Lx]; ring
    rw [hmult2, hmult3, intervalIntegral.integral_comp_sub_right (fun b => hitProb r s {m with b := b} k .hitX) (m.a + r)]
    have hsub1 : (m.a + r) - (m.a + r) = 0 := sub_self _
    have hsub2 : (m.a + r + m.b) - (m.a + r) = m.b := by ring
    rw [hsub1, hsub2, smul_eq_mul, integral_Icc_hitProb_eq_intervalIntegral r s k .hitX (fun b => {m with b := b}) hb]
    ring
  have I4 : (∫ u in t3..t4, stepProb r s m k .hitX u) =
      (∫ c in Set.Icc 0 m.c, hitProb r s {m with c := c} k .hitX) / (2 * Ly) := by
    have hcongr : (∫ u in t3..t4, stepProb r s m k .hitX u) =
        ∫ u in t3..t4, hitProb r s {m with c := (m.c + Ly) - (2 * Ly) * u} k .hitX := by
      refine integral_congr_Ioo ht34 (fun u hu => ?_)
      rw [stepProb_live r s m k .hitX u (step_Ioo_4 hs hc hd hu)]
      rw [show m.c - (2 * u - 1) * (s + m.c + m.d) = (m.c + Ly) - 2 * Ly * u by dsimp [Ly]; ring]
    rw [hcongr, intervalIntegral.integral_comp_mul_left (fun z => hitProb r s {m with c := (m.c + Ly) - z} k .hitX) hLy2.ne']
    have hmult3 : (2 * Ly) * t3 = Ly := by dsimp [t3]; ring
    have hmult4 : (2 * Ly) * t4 = Ly + m.c := by dsimp [t4]; field_simp [hLy2.ne']
    rw [hmult3, hmult4, intervalIntegral.integral_comp_sub_left (fun c => hitProb r s {m with c := c} k .hitX) (m.c + Ly)]
    have hsub1 : (m.c + Ly) - (Ly + m.c) = 0 := by ring
    have hsub2 : (m.c + Ly) - Ly = m.c := by ring
    rw [hsub1, hsub2, smul_eq_mul, integral_Icc_hitProb_eq_intervalIntegral r s k .hitX (fun c => {m with c := c}) hc]
    ring
  have I5 : (∫ u in t4..t5, stepProb r s m k .hitX u) = 0 := by
    have hcongr : (∫ u in t4..t5, stepProb r s m k .hitX u) = ∫ _ in t4..t5, (0 : ℝ) := by
      refine integral_congr_Ioo ht45 (fun u hu => ?_)
      exact stepProb_hitX_hitY r s m k u (step_Ioo_5 hs hc hd hu)
    rw [hcongr]
    simp
  have I6 : (∫ u in t5..1, stepProb r s m k .hitX u) =
      (∫ d in Set.Icc 0 m.d, hitProb r s {m with d := d} k .hitX) / (2 * Ly) := by
    have hcongr : (∫ u in t5..1, stepProb r s m k .hitX u) =
        ∫ u in t5..1, hitProb r s {m with d := (2 * Ly) * u - (Ly + m.c + s)} k .hitX := by
      refine integral_congr_Ioo ht56 (fun u hu => ?_)
      rw [stepProb_live r s m k .hitX u (step_Ioo_6 hs hc hd hu)]
      rw [show (2 * u - 1) * (s + m.c + m.d) - m.c - s = 2 * Ly * u - (Ly + m.c + s) by dsimp [Ly]; ring]
    rw [hcongr, intervalIntegral.integral_comp_mul_left (fun z => hitProb r s {m with d := z - (Ly + m.c + s)} k .hitX) hLy2.ne']
    have hmult5 : (2 * Ly) * t5 = Ly + m.c + s := by dsimp [t5]; field_simp [hLy2.ne']; ring
    have hmult6 : (2 * Ly) * 1 = Ly + m.c + s + m.d := by dsimp [Ly]; ring
    rw [hmult5, hmult6, intervalIntegral.integral_comp_sub_right (fun d => hitProb r s {m with d := d} k .hitX) (Ly + m.c + s)]
    have hsub1 : (Ly + m.c + s) - (Ly + m.c + s) = 0 := sub_self _
    have hsub2 : (Ly + m.c + s + m.d) - (Ly + m.c + s) = m.d := by ring
    rw [hsub1, hsub2, smul_eq_mul, integral_Icc_hitProb_eq_intervalIntegral r s k .hitX (fun d => {m with d := d}) hd]
    ring
  rw [I1, I2, I3, I4, I5, I6]
  dsimp [Lx, Ly]
  ring

lemma hitProb_hitX_eq_recur {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    ∀ (k : ℕ) (m : Margins), Valid m → hitProb r s m k .hitX = recur r s k m := by
  intro k
  induction k with
  | zero =>
    intro m _
    rw [hitProb_zero_of_ne r s m (by intro h; cases h)]
    rfl
  | succ k ih =>
    intro m hm
    rw [hitProb_hitX_succ_eq_formula hr hs hm k, recur]
    have ha : ∫ a in Set.Icc 0 m.a, hitProb r s {m with a := a} k .hitX =
        ∫ a in Set.Icc 0 m.a, recur r s k {m with a := a} := by
      refine setIntegral_congr_fun measurableSet_Icc (fun a ha => ?_)
      exact ih {m with a := a} ⟨ha.1, hm.2.1, hm.2.2.1, hm.2.2.2⟩
    have hb : ∫ b in Set.Icc 0 m.b, hitProb r s {m with b := b} k .hitX =
        ∫ b in Set.Icc 0 m.b, recur r s k {m with b := b} := by
      refine setIntegral_congr_fun measurableSet_Icc (fun b hb => ?_)
      exact ih {m with b := b} ⟨hm.1, hb.1, hm.2.2.1, hm.2.2.2⟩
    have hc : ∫ c in Set.Icc 0 m.c, hitProb r s {m with c := c} k .hitX =
        ∫ c in Set.Icc 0 m.c, recur r s k {m with c := c} := by
      refine setIntegral_congr_fun measurableSet_Icc (fun c hc => ?_)
      exact ih {m with c := c} ⟨hm.1, hm.2.1, hc.1, hm.2.2.2⟩
    have hd : ∫ d in Set.Icc 0 m.d, hitProb r s {m with d := d} k .hitX =
        ∫ d in Set.Icc 0 m.d, recur r s k {m with d := d} := by
      refine setIntegral_congr_fun measurableSet_Icc (fun d hd => ?_)
      exact ih {m with d := d} ⟨hm.1, hm.2.1, hm.2.2.1, hd.1⟩
    rw [ha, hb, hc, hd]

end Part1

section Survival

lemma hazard_pos {r s : ℝ} (hr : 0 < r) (hs : 0 < s) {m : Margins} (hm : Valid m) :
    0 < hazard r s m := by
  rcases hm with ⟨ha, hb, hc, hd⟩
  have h1 : 0 < r / (r + m.a + m.b) := div_pos hr (by linarith)
  have h2 : 0 < s / (s + m.c + m.d) := div_pos hs (by linarith)
  unfold hazard
  linarith

lemma hazard_le_one {r s : ℝ} (hr : 0 < r) (hs : 0 < s) {m : Margins} (hm : Valid m) :
    hazard r s m ≤ 1 := by
  rcases hm with ⟨ha, hb, hc, hd⟩
  have h1 : r / (r + m.a + m.b) ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
  have h2 : s / (s + m.c + m.d) ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
  unfold hazard
  linarith

lemma hazard_mono {r s : ℝ} (hr : 0 < r) (hs : 0 < s) {m m' : Margins}
    (hm : Valid m) (hm' : Valid m')
    (ha : m'.a ≤ m.a) (hb : m'.b ≤ m.b) (hc : m'.c ≤ m.c) (hd : m'.d ≤ m.d) :
    hazard r s m ≤ hazard r s m' := by
  have hx : r / (r + m.a + m.b) ≤ r / (r + m'.a + m'.b) :=
    div_le_div_of_nonneg_left hr.le (by linarith [hm'.1, hm'.2.1]) (by linarith)
  have hy : s / (s + m.c + m.d) ≤ s / (s + m'.c + m'.d) :=
    div_le_div_of_nonneg_left hs.le (by linarith [hm'.2.2.1, hm'.2.2.2]) (by linarith)
  unfold hazard
  linarith

lemma survProb_le {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    ∀ (k : ℕ) (m : Margins), Valid m →
      1 - hitProb r s m k .hitX - hitProb r s m k .hitY ≤ (1 - hazard r s m) ^ k := by
  intro k
  induction k with
  | zero =>
    intro m _
    rw [hitProb_zero_of_ne r s m (by intro h; cases h), hitProb_zero_of_ne r s m (by intro h; cases h)]
    norm_num
  | succ k ih =>
    intro m hm
    rcases hm with ⟨ha, hb, hc, hd⟩
    have hm_valid : Valid m := ⟨ha, hb, hc, hd⟩
    have hhaz_nonneg : 0 ≤ 1 - hazard r s m := by linarith [hazard_le_one hr hs hm_valid]
    let g : ℝ → ℝ := fun u => 1 - stepProb r s m k .hitX u - stepProb r s m k .hitY u
    have hiX := intervalIntegrable_stepProb r s m k .hitX le_rfl (by norm_num) le_rfl
    have hiY := intervalIntegrable_stepProb r s m k .hitY le_rfl (by norm_num) le_rfl
    have hg_eq : 1 - hitProb r s m (k + 1) .hitX - hitProb r s m (k + 1) .hitY =
        ∫ u in (0 : ℝ)..1, g u := by
      rw [hitProb_succ_eq_intervalIntegral r s m k .hitX, hitProb_succ_eq_intervalIntegral r s m k .hitY]
      have h1c : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 1 := intervalIntegrable_const
      have hsub1 : (∫ _ in (0 : ℝ)..1, (1 : ℝ)) - (∫ u in (0 : ℝ)..1, stepProb r s m k .hitX u) =
          ∫ u in (0 : ℝ)..1, ((1 : ℝ) - stepProb r s m k .hitX u) :=
        (intervalIntegral.integral_sub h1c hiX).symm
      have hsub2 : (∫ u in (0 : ℝ)..1, ((1 : ℝ) - stepProb r s m k .hitX u)) -
          (∫ u in (0 : ℝ)..1, stepProb r s m k .hitY u) =
          ∫ u in (0 : ℝ)..1, g u :=
        (intervalIntegral.integral_sub (h1c.sub hiX) hiY).symm
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul] at hsub1
      linarith
    let Lx := r + m.a + m.b
    let Ly := s + m.c + m.d
    have hLx2 : 0 < 2 * Lx := by dsimp [Lx]; linarith
    have hLy2 : 0 < 2 * Ly := by dsimp [Ly]; linarith
    let t1 := m.a / (2 * Lx)
    let t2 := (m.a + r) / (2 * Lx)
    let t3 : ℝ := 1 / 2
    let t4 := 1 / 2 + m.c / (2 * Ly)
    let t5 := 1 / 2 + (m.c + s) / (2 * Ly)
    have ht01 : 0 ≤ t1 := div_nonneg ha hLx2.le
    have ht12 : t1 ≤ t2 := div_le_div_of_nonneg_right (by linarith) hLx2.le
    have ht23 : t2 ≤ t3 := by
      dsimp [t2, t3, Lx]; rw [div_le_div_iff₀ hLx2 (by norm_num)]; linarith
    have ht34 : t3 ≤ t4 := by dsimp [t3, t4]; linarith [div_nonneg hc hLy2.le]
    have ht45 : t4 ≤ t5 := by
      dsimp [t4, t5]; linarith [div_le_div_of_nonneg_right (by linarith : m.c ≤ m.c + s) hLy2.le]
    have ht56 : t5 ≤ 1 := by
      dsimp [t5, Ly]
      have : (m.c + s) / (2 * (s + m.c + m.d)) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hLy2 (by norm_num)]; linarith
      linarith
    have hig : ∀ {p q : ℝ}, 0 ≤ p → p ≤ q → q ≤ 1 → IntervalIntegrable g volume p q :=
      fun hp0 hpq hq1 => (intervalIntegrable_const.sub (intervalIntegrable_stepProb r s m k .hitX hp0 hpq hq1)).sub
        (intervalIntegrable_stepProb r s m k .hitY hp0 hpq hq1)
    have hg01 := hig le_rfl ht01 (ht12.trans (ht23.trans (ht34.trans (ht45.trans ht56))))
    have hg12 := hig ht01 ht12 (ht23.trans (ht34.trans (ht45.trans ht56)))
    have hg23 := hig (ht01.trans ht12) ht23 (ht34.trans (ht45.trans ht56))
    have hg34 := hig (ht01.trans (ht12.trans ht23)) ht34 (ht45.trans ht56)
    have hg45 := hig (ht01.trans (ht12.trans (ht23.trans ht34))) ht45 ht56
    have hg56 := hig (ht01.trans (ht12.trans (ht23.trans (ht34.trans ht45)))) ht56 le_rfl
    let C := (1 - hazard r s m) ^ k
    have hconst_le : ∀ {p q : ℝ}, p ≤ q → IntervalIntegrable g volume p q →
        (∀ u ∈ Set.Ioo p q, g u ≤ C) → (∫ u in p..q, g u) ≤ (q - p) * C := by
      intro p q hpq hgi hbd
      have hle : (∫ u in p..q, g u) ≤ ∫ _ in p..q, C := by
        refine intervalIntegral.integral_mono_ae_restrict hpq hgi intervalIntegrable_const ?_
        have hp : ∀ᵐ u : ℝ, u ≠ p := compl_mem_ae_iff.mpr Real.volume_singleton
        have hq : ∀ᵐ u : ℝ, u ≠ q := compl_mem_ae_iff.mpr Real.volume_singleton
        have hae : ∀ᵐ u : ℝ ∂volume.restrict (Set.Icc p q), u ∈ Set.Ioo p q := by
          rw [ae_restrict_iff' measurableSet_Icc]
          filter_upwards [hp, hq] with u hup huq huicc
          exact ⟨lt_of_le_of_ne huicc.1 hup.symm, lt_of_le_of_ne huicc.2 huq⟩
        filter_upwards [hae] with u hu
        exact hbd u hu
      simpa [intervalIntegral.integral_const, smul_eq_mul] using hle
    have B1 : (∫ u in (0 : ℝ)..t1, g u) ≤ (t1 - 0) * C := by
      refine hconst_le ht01 hg01 (fun u hu => ?_)
      have hstep := step_Ioo_1 (s := s) hr ha hb hu
      have hm'_a : 0 ≤ m.a - 2 * u * (r + m.a + m.b) := by
        have := (lt_div_iff₀ hLx2).mp hu.2
        dsimp [Lx] at this; linarith
      have hm'_le : m.a - 2 * u * (r + m.a + m.b) ≤ m.a := by
        have : 0 ≤ 2 * u * (r + m.a + m.b) := mul_nonneg (mul_nonneg zero_le_two hu.1.le) (by linarith)
        linarith
      let m' : Margins := { m with a := m.a - 2 * u * (r + m.a + m.b) }
      have hm' : Valid m' := ⟨hm'_a, hb, hc, hd⟩
      dsimp [g]
      rw [stepProb_live r s m k .hitX u hstep, stepProb_live r s m k .hitY u hstep]
      have hih := ih m' hm'
      have hhaz := hazard_mono hr hs hm_valid hm' hm'_le le_rfl le_rfl le_rfl
      have hpow : (1 - hazard r s m') ^ k ≤ C :=
        pow_le_pow_left₀ (by linarith [hazard_le_one hr hs hm']) (by linarith) k
      exact hih.trans hpow
    have B2 : (∫ u in t1..t2, g u) = 0 := by
      have hcongr : (∫ u in t1..t2, g u) = ∫ _ in t1..t2, (0 : ℝ) := by
        refine integral_congr_Ioo ht12 (fun u hu => ?_)
        have hstep := step_Ioo_2 (s := s) hr ha hb hu
        dsimp [g]
        rw [stepProb_hitX_hitX r s m k u hstep, stepProb_hitY_hitX r s m k u hstep]
        ring
      rw [hcongr]; simp
    have B3 : (∫ u in t2..t3, g u) ≤ (t3 - t2) * C := by
      refine hconst_le ht23 hg23 (fun u hu => ?_)
      have hstep := step_Ioo_3 (s := s) hr ha hb hu
      have hm'_b : 0 ≤ 2 * u * (r + m.a + m.b) - m.a - r := by
        have := (div_lt_iff₀ hLx2).mp hu.1
        dsimp [Lx] at this; linarith
      have hm'_le : 2 * u * (r + m.a + m.b) - m.a - r ≤ m.b := by
        have : 2 * u * (r + m.a + m.b) ≤ r + m.a + m.b := by
          have hu2 : u ≤ 1 / 2 := hu.2.le
          nlinarith [show 0 ≤ r + m.a + m.b by linarith]
        linarith
      let m' : Margins := { m with b := 2 * u * (r + m.a + m.b) - m.a - r }
      have hm' : Valid m' := ⟨ha, hm'_b, hc, hd⟩
      dsimp [g]
      rw [stepProb_live r s m k .hitX u hstep, stepProb_live r s m k .hitY u hstep]
      have hih := ih m' hm'
      have hhaz := hazard_mono hr hs hm_valid hm' le_rfl hm'_le le_rfl le_rfl
      have hpow : (1 - hazard r s m') ^ k ≤ C :=
        pow_le_pow_left₀ (by linarith [hazard_le_one hr hs hm']) (by linarith) k
      exact hih.trans hpow
    have B4 : (∫ u in t3..t4, g u) ≤ (t4 - t3) * C := by
      refine hconst_le ht34 hg34 (fun u hu => ?_)
      have hstep := step_Ioo_4 (r := r) hs hc hd hu
      have hm'_c : 0 ≤ m.c - (2 * u - 1) * (s + m.c + m.d) := by
        have hu2 : u < 1 / 2 + m.c / (2 * (s + m.c + m.d)) := hu.2
        have h1 : u - 1 / 2 < m.c / (2 * (s + m.c + m.d)) := by linarith
        have h2 := (lt_div_iff₀ hLy2).mp h1
        dsimp [Ly] at h2; linarith
      have hm'_le : m.c - (2 * u - 1) * (s + m.c + m.d) ≤ m.c := by
        have hu1 : 1 / 2 < u := hu.1
        have : 0 ≤ (2 * u - 1) * (s + m.c + m.d) := mul_nonneg (by linarith) (by linarith)
        linarith
      let m' : Margins := { m with c := m.c - (2 * u - 1) * (s + m.c + m.d) }
      have hm' : Valid m' := ⟨ha, hb, hm'_c, hd⟩
      dsimp [g]
      rw [stepProb_live r s m k .hitX u hstep, stepProb_live r s m k .hitY u hstep]
      have hih := ih m' hm'
      have hhaz := hazard_mono hr hs hm_valid hm' le_rfl le_rfl hm'_le le_rfl
      have hpow : (1 - hazard r s m') ^ k ≤ C :=
        pow_le_pow_left₀ (by linarith [hazard_le_one hr hs hm']) (by linarith) k
      exact hih.trans hpow
    have B5 : (∫ u in t4..t5, g u) = 0 := by
      have hcongr : (∫ u in t4..t5, g u) = ∫ _ in t4..t5, (0 : ℝ) := by
        refine integral_congr_Ioo ht45 (fun u hu => ?_)
        have hstep := step_Ioo_5 (r := r) hs hc hd hu
        dsimp [g]
        rw [stepProb_hitX_hitY r s m k u hstep, stepProb_hitY_hitY r s m k u hstep]
        ring
      rw [hcongr]; simp
    have B6 : (∫ u in t5..1, g u) ≤ (1 - t5) * C := by
      refine hconst_le ht56 hg56 (fun u hu => ?_)
      have hstep := step_Ioo_6 (r := r) hs hc hd hu
      have hm'_d : 0 ≤ (2 * u - 1) * (s + m.c + m.d) - m.c - s := by
        have hu1 : 1 / 2 + (m.c + s) / (2 * (s + m.c + m.d)) < u := hu.1
        have h1 : (m.c + s) / (2 * (s + m.c + m.d)) < u - 1 / 2 := by linarith
        have h2 := (div_lt_iff₀ hLy2).mp h1
        dsimp [Ly] at h2; linarith
      have hm'_le : (2 * u - 1) * (s + m.c + m.d) - m.c - s ≤ m.d := by
        have : (2 * u - 1) * (s + m.c + m.d) ≤ s + m.c + m.d := by
          have hu2 : u ≤ 1 := hu.2.le
          nlinarith [show 0 ≤ s + m.c + m.d by linarith]
        linarith
      let m' : Margins := { m with d := (2 * u - 1) * (s + m.c + m.d) - m.c - s }
      have hm' : Valid m' := ⟨ha, hb, hc, hm'_d⟩
      dsimp [g]
      rw [stepProb_live r s m k .hitX u hstep, stepProb_live r s m k .hitY u hstep]
      have hih := ih m' hm'
      have hhaz := hazard_mono hr hs hm_valid hm' le_rfl le_rfl le_rfl hm'_le
      have hpow : (1 - hazard r s m') ^ k ≤ C :=
        pow_le_pow_left₀ (by linarith [hazard_le_one hr hs hm']) (by linarith) k
      exact hih.trans hpow
    rw [hg_eq, integral_split_six hg01 hg12 hg23 hg34 hg45 hg56]
    have hcoeff : (t1 - 0) + (t3 - t2) + (t4 - t3) + (1 - t5) = 1 - hazard r s m := by
      dsimp [t1, t2, t3, t4, t5, Lx, Ly, hazard]
      field_simp [hLx2.ne', hLy2.ne']
      ring
    calc (∫ u in (0 : ℝ)..t1, g u) + (∫ u in t1..t2, g u) + (∫ u in t2..t3, g u) +
          (∫ u in t3..t4, g u) + (∫ u in t4..t5, g u) + (∫ u in t5..1, g u)
        ≤ (t1 - 0) * C + 0 + (t3 - t2) * C + (t4 - t3) * C + 0 + (1 - t5) * C := by linarith
      _ = ((t1 - 0) + (t3 - t2) + (t4 - t3) + (1 - t5)) * C := by ring
      _ = (1 - hazard r s m) * (1 - hazard r s m) ^ k := by rw [hcoeff]
      _ = (1 - hazard r s m) ^ (k + 1) := by rw [pow_succ']

end Survival

section Part2

lemma runFrom_eq_hitX_of_le (r s : ℝ) (st : State) (u : ℕ → ℝ) {m n : ℕ} (hmn : m ≤ n)
    (hm : runFrom r s st u m = .hitX) :
    runFrom r s st u n = .hitX := by
  induction n with
  | zero =>
    have : m = 0 := Nat.le_zero.mp hmn
    subst this; exact hm
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le hmn with rfl | hlt
    · exact hm
    · simp [runFrom, ih (Nat.lt_succ_iff.mp hlt), step]

lemma runFrom_eq_hitY_of_le (r s : ℝ) (st : State) (u : ℕ → ℝ) {m n : ℕ} (hmn : m ≤ n)
    (hm : runFrom r s st u m = .hitY) :
    runFrom r s st u n = .hitY := by
  induction n with
  | zero =>
    have : m = 0 := Nat.le_zero.mp hmn
    subst this; exact hm
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le hmn with rfl | hlt
    · exact hm
    · simp [runFrom, ih (Nat.lt_succ_iff.mp hlt), step]

lemma hitProb_mono {r s : ℝ} (m : Margins) (hit : State) (hhit : hit = .hitX ∨ hit = .hitY) :
    Monotone (fun k => hitProb r s m k hit) := by
  intro j k hjk
  have := isProbabilityMeasure_uniform
  have := isProbabilityMeasure_piUnif k
  have := isProbabilityMeasure_piUnif j
  let pj : (Fin k → ℝ) → (Fin j → ℝ) := fun u i => u ⟨i.1, Nat.lt_of_lt_of_le i.2 hjk⟩
  have hpj_m : Measurable pj := measurable_pi_lambda _ (fun i => measurable_pi_apply _)
  have hmp : MeasurePreserving pj (piUnif k) (piUnif j) := by
    refine ⟨hpj_m, ?_⟩
    refine (Measure.pi_eq (fun T hT => ?_)).symm
    let S' : Fin k → Set ℝ := fun t => if ht : t.1 < j then T ⟨t.1, ht⟩ else Set.univ
    have hpre : pj ⁻¹' Set.pi Set.univ T = Set.pi Set.univ S' := by
      ext u
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_const, pj]
      constructor
      · intro hu t
        by_cases ht : t.1 < j
        · simp only [S', dif_pos ht]
          exact hu ⟨t.1, ht⟩
        · simp [S', dif_neg ht]
      · intro hu i
        have hi := hu ⟨i.1, Nat.lt_of_lt_of_le i.2 hjk⟩
        simpa [S', dif_pos i.2] using hi
    have hmap := Measure.map_apply (μ := piUnif k) hpj_m (MeasurableSet.univ_pi hT)
    rw [hmap, hpre, piUnif, Measure.pi_pi]
    have h1 : ∀ t : Fin k, uniform (S' t) = if ht : t.1 < j then uniform (T ⟨t.1, ht⟩) else 1 := by
      intro t
      by_cases ht : t.1 < j
      · simp [S', dif_pos ht]
      · simp [S', dif_neg ht]
    simp_rw [h1]
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun t : Fin k => t.1 < j)]
    have hones : ∏ x ∈ Finset.univ.filter (fun t : Fin k => ¬ t.1 < j),
        (if ht : x.1 < j then uniform (T ⟨x.1, ht⟩) else 1) = 1 := by
      refine Finset.prod_eq_one (fun x hx => ?_)
      simp [(Finset.mem_filter.mp hx).2]
    rw [hones, mul_one]
    refine Finset.prod_bij (fun x hx => ⟨x.1, (Finset.mem_filter.mp hx).2⟩) ?_ ?_ ?_ ?_
    · intro _ _; simp
    · intro a1 _ a2 _ h
      exact Fin.ext (congrArg (Fin.val : Fin j → ℕ) h)
    · intro i _
      refine ⟨⟨i.1, Nat.lt_of_lt_of_le i.2 hjk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩, rfl⟩
    · intro x hx
      simp [(Finset.mem_filter.mp hx).2]
  let Aj : Set (Fin j → ℝ) := {u | run r s m (extend j u) j = hit}
  let Ak : Set (Fin k → ℝ) := {u | run r s m (extend k u) k = hit}
  have hmAj : MeasurableSet Aj := measurableSet_hitEvent r s m j hit
  have hsub : pj ⁻¹' Aj ⊆ Ak := by
    intro u hu
    simp only [Aj, Ak, Set.mem_preimage, Set.mem_setOf_eq, ← runFrom_live] at hu ⊢
    have hcon : runFrom r s (.live m) (extend j (pj u)) j = runFrom r s (.live m) (extend k u) j := by
      refine runFrom_congr r s (.live m) j ?_
      intro t ht
      simp [extend, ht, Nat.lt_of_lt_of_le ht hjk, pj]
    rw [hcon] at hu
    rcases hhit with rfl | rfl
    · exact runFrom_eq_hitX_of_le r s (.live m) (extend k u) hjk hu
    · exact runFrom_eq_hitY_of_le r s (.live m) (extend k u) hjk hu
  unfold hitProb
  change (piUnif j Aj).toReal ≤ (piUnif k Ak).toReal
  rw [← hmp.measure_preimage hmAj.nullMeasurableSet]
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)

end Part2

end OMA.P368097

open OMA.S_mo_368097 OMA.P368097 MeasureTheory Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_368097.main := by
  intro r s m hr hs ha hb hc hd
  have hm : Valid m := ⟨ha, hb, hc, hd⟩
  let h := hazard r s m
  have hp1 : ∀ k : ℕ, hitProb r s m k .hitX = recur r s k m ∧
      1 - hitProb r s m k .hitX - hitProb r s m k .hitY ≤ (1 - h) ^ k :=
    fun k => ⟨hitProb_hitX_eq_recur hr hs k m hm, survProb_le hr hs k m hm⟩
  let P : ℝ := ⨆ k : ℕ, hitProb r s m k .hitX
  have hbdd : BddAbove (Set.range (fun k => hitProb r s m k .hitX)) :=
    ⟨1, by rintro _ ⟨k, rfl⟩; exact hitProb_le_one r s m k .hitX⟩
  have hP0 : 0 ≤ P :=
    (hitProb_nonneg r s m 0 .hitX).trans (le_ciSup hbdd 0)
  have hP1 : P ≤ 1 :=
    ciSup_le (fun k => hitProb_le_one r s m k .hitX)
  have hmonoX : Monotone (fun k => hitProb r s m k .hitX) :=
    hitProb_mono m .hitX (Or.inl rfl)
  have hmonoY : Monotone (fun k => hitProb r s m k .hitY) :=
    hitProb_mono m .hitY (Or.inr rfl)
  have htenX : Tendsto (fun k => hitProb r s m k .hitX) atTop (nhds P) :=
    tendsto_atTop_ciSup hmonoX hbdd
  have hhaz_pos : 0 < h := hazard_pos hr hs hm
  have hhaz_le : h ≤ 1 := hazard_le_one hr hs hm
  have h1mh_nonneg : 0 ≤ 1 - h := by linarith
  have h1mh_lt_one : 1 - h < 1 := by linarith
  have hten_pow : Tendsto (fun k : ℕ => (1 - h) ^ k) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one h1mh_nonneg h1mh_lt_one
  have htenY : Tendsto (fun k => hitProb r s m k .hitY) atTop (nhds (1 - P)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (by simpa using (tendsto_const_nhds.sub htenX).sub hten_pow)
      (tendsto_const_nhds.sub htenX) ?_ ?_
    · intro k
      have hsurv := (hp1 k).2
      linarith
    · intro k
      have hsum := hitProb_add_le_one r s m k
      linarith
  have hbounds : ∀ k : ℕ, recur r s k m ≤ P ∧ P ≤ recur r s k m + (1 - h) ^ k := by
    intro k
    rw [← (hp1 k).1]
    refine ⟨le_ciSup hbdd k, ciSup_le (fun n => ?_)⟩
    rcases le_total n k with hnk | hkn
    · have hle : hitProb r s m n .hitX ≤ hitProb r s m k .hitX := hmonoX hnk
      have hpow : 0 ≤ (1 - h) ^ k := pow_nonneg h1mh_nonneg k
      linarith
    · have hleY : hitProb r s m k .hitY ≤ hitProb r s m n .hitY := hmonoY hkn
      have hsum := hitProb_add_le_one r s m n
      have hsurv := (hp1 k).2
      linarith
  exact ⟨hp1, P, hP0, hP1, htenX, htenY, hbounds⟩
