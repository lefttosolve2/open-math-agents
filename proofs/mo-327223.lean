import OMAStatements.S_mo_327223

noncomputable section
open Set Real MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology
namespace OMA.S_mo_327223

def absorb (u : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ := by
  classical
  exact if hitsBy u t then 0 else u t

theorem stopping_representation {u : ℝ≥0 → ℝ} (hu : Continuous u) (T : ℝ≥0)
    (h : hitsBy u T) :
    ∃ τ ≤ T, u τ = 0 ∧ (∀ t, hitsBy u t ↔ τ ≤ t) ∧
      (∀ t, absorb u t = u (min t τ)) := by
  let S := {s | u s = 0}
  have hc : IsClosed S := isClosed_eq hu continuous_const
  obtain ⟨s,hs,he⟩ := h
  have hS : S.Nonempty := ⟨s,he⟩
  have hl := hc.isLeast_csInf hS (OrderBot.bddBelow S)
  have hiff (t : ℝ≥0) : hitsBy u t ↔ sInf S ≤ t := by
    constructor
    · rintro ⟨j,hj,hzero⟩
      exact (hl.2 hzero).trans hj
    · exact fun hτ => ⟨_,hτ,hl.1⟩
  refine ⟨_,(hl.2 he).trans hs,hl.1,hiff,?_⟩
  intro t
  by_cases ht : sInf S ≤ t
  · rw [absorb,if_pos ((hiff t).2 ht),min_eq_right ht]; exact hl.1.symm
  · rw [absorb,if_neg (fun h => ht ((hiff t).1 h)),min_eq_left (le_of_not_ge ht)]

theorem absorb_continuous {u : ℝ≥0 → ℝ} (hu : Continuous u) : Continuous (absorb u) := by
  by_cases h : ∃ t, hitsBy u t
  · obtain ⟨T,hT⟩ := h
    obtain ⟨τ,_,_,_,he⟩ := stopping_representation hu T hT
    rw [show absorb u = fun t => u (min t τ) from funext he]
    exact hu.comp (continuous_id.min continuous_const)
  · have he : absorb u = u := funext fun t => if_neg (fun ht => h ⟨t,ht⟩)
    rwa [he]

def firstZero (u : ℝ≥0 → ℝ) : WithTop ℝ≥0 := by
  classical
  exact if h : ∃ s, u s = 0 then ↑(sInf {s | u s = 0}) else ⊤

theorem firstZero_le {u : ℝ≥0 → ℝ} (hu : Continuous u) (t : ℝ≥0) :
    firstZero u ≤ t ↔ hitsBy u t := by
  classical
  by_cases h : ∃ s, u s=0
  · have hc : IsClosed {s | u s = 0} := isClosed_eq hu continuous_const
    have hl := hc.isLeast_csInf h (OrderBot.bddBelow _)
    simp only [firstZero,dif_pos h,WithTop.coe_le_coe]
    exact ⟨fun hi => ⟨_,hi,hl.1⟩,fun ⟨s,hs,he⟩ => (hl.2 he).trans hs⟩
  · simp only [firstZero,dif_neg h,WithTop.not_top_le_coe,false_iff]
    exact fun ⟨s,_,he⟩ => h ⟨s,he⟩

theorem firstZero_stopping {Ω : Type*} [m : MeasurableSpace Ω] (F : Filtration ℝ≥0 m)
    {X : ℝ≥0 → Ω → ℝ} (had : Adapted F X) (hc : ∀ ω, Continuous (fun s => X s ω)) :
    IsStoppingTime F (fun ω => firstZero (fun s => X s ω)) := by
  classical
  intro t
  let K := Icc (0:ℝ≥0) t
  let : Nonempty K := ⟨⟨0,le_rfl,bot_le⟩⟩
  let d := TopologicalSpace.denseSeq K
  have hd : DenseRange d := TopologicalSpace.denseRange_denseSeq _
  let E := fun n k : ℕ => {ω | |X (d k).1 ω| < 1/((n:ℝ)+1)}
  have hm (n k : ℕ) : MeasurableSet[F t] (E n k) := by
    letI : MeasurableSpace Ω := F t
    have hm : Measurable (X (d k).1) := (had _).mono (F.mono (d k).2.2) le_rfl
    exact measurableSet_lt hm.abs measurable_const
  have he : {ω | firstZero (fun s => X s ω) ≤ t} = ⋂ n : ℕ, ⋃ k : ℕ, E n k := by
    ext ω
    simp only [Set.mem_ofPred_eq,Set.mem_iInter,Set.mem_iUnion,firstZero_le (hc ω)]
    let f := fun r : K => |X r.1 ω|
    have hcf : Continuous f := ((hc ω).comp continuous_subtype_val).abs
    constructor
    · rintro ⟨s,hs,hzero⟩ n
      have hne : (f ⁻¹' Iio (1/((n:ℝ)+1))).Nonempty := by
        refine ⟨⟨s,bot_le,hs⟩,?_⟩
        change |X s ω| < _
        change X s ω = 0 at hzero
        rw [hzero,abs_zero]; positivity
      exact hd.exists_mem_open (isOpen_Iio.preimage hcf) hne
    · intro h
      obtain ⟨s,hs,hmin⟩ := (isCompact_Icc (a:=(0:ℝ≥0)) (b:=t)).exists_isMinOn
        (nonempty_Icc.2 bot_le) (hc ω).abs.continuousOn
      refine ⟨s,hs.2,?_⟩
      by_contra hn
      obtain ⟨n,hn'⟩ := exists_nat_one_div_lt (abs_pos.mpr hn)
      obtain ⟨k,hk⟩ := h n
      exact (not_lt_of_ge (hmin (d k).2)) (lt_trans hk hn')
  rw [he]
  exact MeasurableSet.iInter fun n => MeasurableSet.iUnion (hm n)

def capped (b : ℝ≥0 → ℝ) (s : ℝ≥0) : ℝ :=
  1 + absorb (fun u => raw b u - 1) s

def good (b : ℝ≥0 → ℝ) (m : ℕ) : Prop := ∀ s ∈ Icc (0:ℝ≥0) 1, |raw b s| < (m:ℝ)+1

def position (m : ℕ) (b : ℝ≥0 → ℝ) (t : ℝ≥0) (x : ℝ) (s : ℝ≥0) : ℝ :=
  if s ≤ 1 then x + scale m*(b s-b t)
  else x + scale m*((b 1-b t) + capped b (min (s-1) 1))

def safe (m : ℕ) (b : ℝ≥0 → ℝ) (t : ℝ≥0) (x : ℝ) : Prop :=
  ∀ s ∈ Icc t 2, |position m b t x s| < 1

def exitTime (m : ℕ) (b : ℝ≥0 → ℝ) (t : ℝ≥0) (x : ℝ) : ℝ≥0 :=
  sInf (insert 3 {s ∈ Icc t 3 | 1 ≤ |position m b t x s|})

def bit (a : Prop) : ℝ := by classical exact if a then 1 else 0

theorem raw_zero (b : ℝ≥0 → ℝ) : raw b 0 = 0 := by simp [raw]

theorem raw_cont {b : ℝ≥0 → ℝ} (h : Continuous b) : Continuous (raw b) := by
  unfold raw; fun_prop

theorem capped_zero (b : ℝ≥0 → ℝ) : capped b 0 = 0 := by
  have hn : ¬ hitsBy (fun u => raw b u-1) 0 := by
    rintro ⟨s,hs,h⟩
    have he : s=0 := le_antisymm hs bot_le
    subst s; norm_num [raw_zero] at h
  rw [capped,absorb,if_neg hn,raw_zero]; ring

theorem cap_cont {b : ℝ≥0 → ℝ} (h : Continuous b) : Continuous (capped b) := by
  exact continuous_const.add (absorb_continuous ((raw_cont h).sub continuous_const))

theorem cap_le {b : ℝ≥0 → ℝ} (h : Continuous b) (s : ℝ≥0) : capped b s ≤ 1 := by
  by_cases hx : hitsBy (fun u => raw b u-1) s
  · simp [capped,absorb,hx]
  · have hr : raw b s < 1 := by
      by_contra! hge
      obtain ⟨u,hu,he⟩ := intermediate_value_Icc (show (0:ℝ≥0) ≤ s from bot_le)
        (raw_cont h).continuousOn (show (1:ℝ) ∈ Icc (raw b 0) (raw b s) from ⟨by norm_num [raw_zero],hge⟩)
      exact hx ⟨u,hu.2,by linarith⟩
    simp [capped,absorb,hx]; linarith

theorem cap_lower {b : ℝ≥0 → ℝ} {m : ℕ} (h : good b m) {s : ℝ≥0} (hs : s ≤ 1) :
    -((m:ℝ)+1) < capped b s := by
  have h0 := (abs_lt.mp (h s ⟨bot_le,hs⟩)).1
  by_cases hx : hitsBy (fun u => raw b u-1) s
  · simp [capped,absorb,hx]; linarith
  · simp [capped,absorb,hx]; linarith

theorem position_cont (m : ℕ) {b : ℝ≥0 → ℝ} (h : Continuous b) (t : ℝ≥0) (x : ℝ) :
    Continuous (position m b t x) := by
  unfold position
  apply Continuous.if_le (continuous_const.add (continuous_const.mul (h.sub continuous_const)))
    (continuous_const.add (continuous_const.mul (continuous_const.add
      ((cap_cont h).comp ((continuous_id.sub continuous_const).min continuous_const)))))
    continuous_id continuous_const
  intro s he; change s=1 at he; subst s
  simp [capped_zero]

theorem position_after (m : ℕ) (b : ℝ≥0 → ℝ) (t : ℝ≥0) (x : ℝ) {s : ℝ≥0} (hs : 2 ≤ s) :
    position m b t x s = position m b t x 2 := by
  have ha : ¬ s ≤ 1 := by linarith
  have hm : (1:ℝ≥0) ≤ s-1 := (le_tsub_iff_right (by linarith : (1:ℝ≥0) ≤ s)).2 (by linarith)
  simp [position,ha,min_eq_right hm,show (2:ℝ≥0)-1=1 from tsub_eq_of_eq_add (by norm_num)]

theorem reward_is_survival (m : ℕ) (b : ℝ≥0 → ℝ) {t : ℝ≥0} (ht : t ≤ 1) (x : ℝ) :
    payoff (exitTime m b t x) (position m b t x (exitTime m b t x)) = bit (safe m b t x) := by
  classical
  by_cases hs : safe m b t x
  · have he : {s ∈ Icc t 3 | 1 ≤ |position m b t x s|} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro s ⟨hm,hh⟩
      by_cases h : s ≤ 2
      · exact (hs s ⟨hm.1,h⟩).not_ge hh
      · rw [position_after m b t x (le_of_not_ge h)] at hh
        exact (hs 2 ⟨by linarith,le_rfl⟩).not_ge hh
    have hτ : exitTime m b t x = 3 := by rw [exitTime,he]; simp
    rw [hτ]; norm_num [payoff,bit,hs]
  · obtain ⟨s,hm,h⟩ : ∃ s ∈ Icc t 2, 1 ≤ |position m b t x s| := by
      by_contra! h
      exact hs h
    have he : exitTime m b t x ≤ s := csInf_le (OrderBot.bddBelow _) (Set.mem_insert_of_mem _ ⟨⟨hm.1,by linarith [hm.2]⟩,h⟩)
    have hh : (exitTime m b t x : ℝ) ≤ 2 := by exact_mod_cast he.trans hm.2
    simp [bit,hs,payoff,max_eq_right (by linarith : (exitTime m b t x:ℝ)-2 ≤ 0)]

def bonus (b : ℝ≥0 → ℝ) (t : ℝ≥0) : Prop := b 1-b t < 0 ∧ 1 < b 2-b 1

theorem scale_facts (m : ℕ) : 0 < scale m ∧ scale m ≤ 1/4 ∧ scale m*((m:ℝ)+4)=1 := by
  unfold scale
  refine ⟨by positivity,one_div_le_one_div_of_le (by norm_num) (by linarith [show 0 ≤ (m:ℝ) by positivity]),?_⟩
  field_simp

theorem high_exits (m : ℕ) {b : ℝ≥0 → ℝ} (hb : Continuous b) (hi : 1 < b 2-b 1) :
    ¬ safe m b 1 (center m) := by
  have h2 : 1 < raw b 1 := by simpa [raw,one_add_one_eq_two] using hi
  have ⟨u,hu,he⟩ := intermediate_value_Icc (show (0:ℝ≥0) ≤ 1 by norm_num)
    (raw_cont hb).continuousOn (show (1:ℝ) ∈ Icc (raw b 0) (raw b 1) from ⟨by norm_num [raw_zero],h2.le⟩)
  have hit : hitsBy (fun s => raw b s-1) 1 := ⟨u,hu.2,sub_eq_zero.mpr he⟩
  have hz : capped b 1=1 := by simp [capped,absorb,hit]
  intro h; have h1 := h 2 ⟨by norm_num,le_rfl⟩
  norm_num [position,show (2:ℝ≥0)-1=1 from tsub_eq_of_eq_add (by norm_num),hz,center] at h1

theorem safe_from_left {b : ℝ≥0 → ℝ} (hb : Continuous b) {m : ℕ} (hg : good b m) {x : ℝ}
    (h : center m-1/4 < x) (h' : x<center m) : safe m b 1 x := by
  obtain ⟨hpos,hq,hinv⟩ := scale_facts m
  unfold center at h h'
  intro s hs
  by_cases he : s ≤ 1
  · have hh := le_antisymm he hs.1; subst s
    simp only [position,le_refl,if_true,sub_self,mul_zero,add_zero]
    rw [abs_lt]; constructor <;> linarith
  · let v := min (s-1) 1
    have up := mul_le_mul_of_nonneg_left (cap_le hb v) hpos.le
    have lo := mul_lt_mul_of_pos_left (cap_lower hg (min_le_right (s-1) 1)) hpos
    change scale m * (-((m:ℝ)+1)) < scale m*capped b v at lo
    rw [position,if_neg he,sub_self,zero_add,abs_lt]
    change -1 < x+scale m*capped b v ∧ x+scale m*capped b v < 1
    constructor <;> nlinarith

theorem pre_small {b : ℝ≥0 → ℝ} (hb : Continuous b) {t : ℕ → ℝ≥0}
    (ht : Tendsto t atTop (𝓝 1)) (ht1 : ∀ n, t n ≤ 1) :
    ∀ᶠ n in atTop, ∀ s ∈ Icc (t n) 1, |b s-b (t n)|<1/4 := by
  obtain ⟨δ,hδ,hclose⟩ := Metric.continuousAt_iff.mp (hb.continuousAt (x:=(1:ℝ≥0))) (1/8) (by norm_num)
  filter_upwards [(Metric.tendsto_nhds.mp ht δ hδ)] with n hn s hs
  have hd : dist s 1 ≤ dist (t n) 1 := by
    change |(s:ℝ)-1| ≤ |(t n:ℝ)-1|
    rw [abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast hs.2)),abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast ht1 n))]
    exact neg_le_neg (sub_le_sub_right (by exact_mod_cast hs.1) _)
  have h₁ := hclose (hd.trans_lt hn)
  have h₂ := hclose hn
  have h₃ := dist_triangle (b s) (b 1) (b (t n))
  rw [dist_comm (b 1) (b (t n))] at h₃
  rw [←Real.dist_eq]
  linarith

theorem eventually_safe {b : ℝ≥0 → ℝ} (hb : Continuous b) (m : ℕ) {t : ℕ → ℝ≥0}
    (ht : Tendsto t atTop (𝓝 1)) (ht1 : ∀ n, t n ≤ 1) :
    ∀ᶠ n in atTop, (safe m b 1 (center m) ∨ (bonus b (t n) ∧ good b m)) → safe m b (t n) (center m) := by
  obtain ⟨hpos,hq,hinv⟩ := scale_facts m
  let y := position m b 1 (center m)
  have cy : Continuous y := position_cont m hb _ _
  obtain ⟨a,ha,hmax⟩ := (isCompact_Icc (a:=(1:ℝ≥0)) (b:=2)).exists_isMaxOn
    (nonempty_Icc.2 (by norm_num)) cy.abs.continuousOn
  have dlim : Tendsto (fun n => |scale m*(b 1-b (t n))|) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x:=scale m)).mul
      ((tendsto_const_nhds (x:=b 1)).sub (hb.continuousAt.tendsto.comp ht))).abs
  have gap : ∀ᶠ n in atTop, safe m b 1 (center m) → |scale m*(b 1-b (t n))| < 1-|y a| := by
    by_cases h : safe m b 1 (center m)
    · exact (dlim.eventually_lt_const (by linarith [h a ha] : 0 < 1-|y a|)).mono fun _ hh _ => hh
    · exact Eventually.of_forall fun _ h0 => (h h0).elim
  filter_upwards [pre_small hb ht ht1,gap] with n hpre hg h s hs
  by_cases he : s ≤ 1
  · obtain ⟨hl,hu⟩ := abs_lt.mp (hpre s ⟨hs.1,he⟩)
    rw [position,if_pos he,abs_lt,center]
    constructor <;> nlinarith [mul_lt_mul_of_pos_left hl hpos,mul_lt_mul_of_pos_left hu hpos]
  · have hs0 : s ∈ Icc (1:ℝ≥0) 2 := ⟨le_of_not_ge he,hs.2⟩
    have hy : position m b (t n) (center m) s = y s + scale m*(b 1-b (t n)) := by
      simp [y,position,he]; ring
    rcases h with h|⟨hx,good0⟩
    · rw [hy]; apply (abs_add_le ..).trans_lt
      have ha' : |y s| ≤ |y a| := hmax hs0
      linarith [hg h]
    · obtain ⟨hl,_⟩ := abs_lt.mp (hpre 1 ⟨ht1 n,le_rfl⟩)
      let v := min (s-1) 1
      have lo := mul_lt_mul_of_pos_left (cap_lower good0 (min_le_right (s-1) 1)) hpos
      have up := mul_le_mul_of_nonneg_left (cap_le hb v) hpos.le
      change scale m * (-((m:ℝ)+1)) < scale m*capped b v at lo
      rw [position,if_neg he,abs_lt,center]
      change -1 < _ + scale m*((b 1-b (t n))+capped b v) ∧ _ + scale m*((b 1-b (t n))+capped b v) < 1
      constructor <;> nlinarith [mul_lt_mul_of_pos_left hl hpos,mul_neg_of_pos_of_neg hpos hx.1]

theorem hits_meas {Ω : Type*} [m : MeasurableSpace Ω] {U : ℝ≥0 → Ω → ℝ}
    (hm : ∀ s, Measurable (U s)) (hc : ∀ ω, Continuous (fun s => U s ω)) (t : ℝ≥0) :
    MeasurableSet {ω | hitsBy (fun s => U s ω) t} := by
  let F : Filtration ℝ≥0 m := Filtration.const ℝ≥0 m le_rfl
  have h := firstZero_stopping F (X:=U) (fun s => hm s) hc t
  change MeasurableSet {ω | firstZero (fun s => U s ω) ≤ t} at h
  simpa only [firstZero_le (hc _)] using h

theorem capped_meas {Ω : Type*} [MeasurableSpace Ω] {B : ℝ≥0 → Ω → ℝ}
    (hm : ∀ s, Measurable (B s)) (hc : ∀ ω, Continuous (fun s => B s ω)) (t : ℝ≥0) :
    Measurable (fun ω => capped (fun s => B s ω) t) := by
  classical
  let U := fun t ω => raw (fun s => B s ω) t - 1
  have hU (t : ℝ≥0) : Measurable (U t) := by dsimp [U,raw]; fun_prop
  have ht := hits_meas hU (fun ω => (raw_cont (hc ω)).sub continuous_const) t
  change Measurable (fun ω => 1 + (if hitsBy (fun s => U s ω) t then (0:ℝ) else U t ω))
  exact measurable_const.add (Measurable.ite ht measurable_const (hU t))

theorem position_meas {Ω : Type*} [MeasurableSpace Ω] {B : ℝ≥0 → Ω → ℝ}
    (hm : ∀ s, Measurable (B s)) (hc : ∀ ω, Continuous (fun s => B s ω))
    (m : ℕ) (t : ℝ≥0) (x : ℝ) (s : ℝ≥0) : Measurable (fun ω => position m (fun u => B u ω) t x s) := by
  by_cases h : s ≤ 1
  · simp only [position,if_pos h]; exact measurable_const.add (measurable_const.mul ((hm s).sub (hm t)))
  · simp only [position,if_neg h]; exact measurable_const.add (measurable_const.mul
      (((hm 1).sub (hm t)).add (capped_meas hm hc (min (s-1) 1))))

theorem strict_band_meas {Ω : Type*} [MeasurableSpace Ω] {U : ℝ≥0 → Ω → ℝ}
    (hm : ∀ s, Measurable (U s)) (hc : ∀ ω, Continuous (fun s => U s ω))
    {t T : ℝ≥0} (ht : t ≤ T) (a : ℝ) :
    MeasurableSet {ω | ∀ s ∈ Icc t T, |U s ω| < a} := by
  let V := fun s ω => a - min a |U (max s t) ω|
  have hV (s : ℝ≥0) : Measurable (V s) := measurable_const.sub (measurable_const.min (hm _).abs)
  have cV (ω : Ω) : Continuous (fun s => V s ω) := continuous_const.sub
    (continuous_const.min (((hc ω).comp (continuous_id.max continuous_const)).abs))
  have hh := (hits_meas hV cV T).compl
  convert hh using 1
  ext ω
  change (∀ s ∈ Icc t T, |U s ω|<a) ↔ ¬ hitsBy (fun s => V s ω) T
  constructor
  · rintro h ⟨s,hs,he⟩
    have hlt := h (max s t) ⟨le_max_right _ _,max_le hs ht⟩
    dsimp only [V] at he
    rw [min_eq_right hlt.le] at he; linarith
  · intro h s hs
    by_contra! hge
    apply h
    refine ⟨s,hs.2,?_⟩
    dsimp only [V]; rw [max_eq_left hs.1,min_eq_left hge,sub_self]

theorem safe_meas {Ω : Type*} [MeasurableSpace Ω] {B : ℝ≥0 → Ω → ℝ}
    (hm : ∀ s, Measurable (B s)) (hc : ∀ ω, Continuous (fun s => B s ω))
    (m : ℕ) {t : ℝ≥0} (ht : t ≤ 1) (x : ℝ) : MeasurableSet {ω | safe m (fun u => B u ω) t x} :=
  strict_band_meas (position_meas hm hc m t x) (fun ω => position_cont m (hc ω) t x) (by linarith : t ≤ 2) 1

theorem good_meas {Ω : Type*} [MeasurableSpace Ω] {B : ℝ≥0 → Ω → ℝ}
    (hm : ∀ s, Measurable (B s)) (hc : ∀ ω, Continuous (fun s => B s ω)) (m : ℕ) :
    MeasurableSet {ω | good (fun u => B u ω) m} :=
  strict_band_meas (fun s => (hm (1+s)).sub (hm 1)) (fun ω => raw_cont (hc ω)) (by norm_num : (0:ℝ≥0) ≤ 1) _

theorem bit_meas {Ω : Type*} [MeasurableSpace Ω] {p : Ω → Prop}
    (h : MeasurableSet {ω | p ω}) : Measurable (fun ω => bit (p ω)) := by
  classical
  exact Measurable.ite h measurable_const measurable_const

theorem bit_int {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {p : Ω → Prop}
    (h : MeasurableSet {ω | p ω}) :
    (∫ ω, bit (p ω) ∂P) = P.real {ω | p ω} := by
  classical
  rw [← integral_indicator_one (μ:=P) h]
  apply integral_congr_ae
  exact Eventually.of_forall fun ω => by by_cases he : p ω <;> simp [bit,Set.indicator,he]

def bigTail : ℝ := (gaussianReal 0 1).real (Ioi (1))

theorem bigTail_pos : 0 < bigTail := by
  apply ENNReal.toReal_pos ?_ (measure_ne_top _ _)
  intro hz
  exact (isOpen_Ioi.measure_pos volume nonempty_Ioi).ne' (gaussianReal_absolutelyContinuous' 0 (v:=1) (by norm_num) hz)

theorem gaussian_negative {v : ℝ≥0} (hv : v≠0) : (gaussianReal 0 v).real (Iio 0) = 1/2 := by
  let μ := gaussianReal 0 v
  have hm : μ.map (fun x : ℝ => -x)=μ := by simpa [μ] using (gaussianReal_map_neg (μ:=0) (v:=v))
  have hrev : (fun x : ℝ => -x) ⁻¹' Iio (0:ℝ) = Ioi 0 := by ext x; simp
  have h := congrArg (fun ν : Measure ℝ => ν (Iio 0)) hm
  change (μ.map (fun x : ℝ => -x)) (Iio 0) = _ at h
  rw [Measure.map_apply (by fun_prop) measurableSet_Iio,hrev] at h
  have hz : μ {(0:ℝ)} = 0 := (gaussianReal_absolutelyContinuous 0 hv) (measure_singleton _)
  have he := measure_congr (Iio_ae_eq_Iic' hz)
  have eq1 := probReal_add_probReal_compl (μ:=μ) (s:=Ioi (0:ℝ)) measurableSet_Ioi
  rw [Set.compl_Ioi,measureReal_def,measureReal_def,←he,h] at eq1
  change (μ (Iio 0)).toReal = _
  linarith

theorem bonus_prob {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) {t : ℝ≥0} (ht : t<1) :
    P.real {ω | bonus (fun s => B s ω) t} = (1/2)*bigTail := by
  let grid : Fin 3 → ℝ≥0 := ![t,1,2]
  have hg : Monotone grid := (Fin.monotone_iff_le_succ).2 (by
    intro i; fin_cases i <;> simp [grid,ht.le])
  have hi := (hB.hasIndepIncrements 2 grid hg).indepFun (i:=(0:Fin 2)) (j:=1) (by decide)
  have H : IndepFun (B 1-B t) (B 2-B 1) P := hi
  have j := H.measure_inter_preimage_eq_mul (s:=Iio (0:ℝ)) (t:=Ioi (1)) measurableSet_Iio measurableSet_Ioi
  have u := (hB.hasLaw_sub 1 t).measure_eq (p:=fun x : ℝ => x<0) measurableSet_Iio
  have v := (hB.hasLaw_sub 2 1).measure_eq (p:=fun x : ℝ => 1<x) measurableSet_Ioi
  have hv : nndist ((2:ℝ≥0):ℝ) ((1:ℝ≥0):ℝ) = 1 := by
    apply NNReal.eq; norm_num [Real.dist_eq]
  change P ((B 2-B 1) ⁻¹' Ioi (1)) = (gaussianReal 0 (nndist ((2:ℝ≥0):ℝ) ((1:ℝ≥0):ℝ))) (Ioi (1)) at v
  change P ((B 1-B t) ⁻¹' Iio 0) = (gaussianReal 0 (nndist ((1:ℝ≥0):ℝ) (t:ℝ))) (Iio 0) at u
  rw [hv] at v
  have hn : nndist ((1:ℝ≥0):ℝ) (t:ℝ) ≠ 0 := (not_congr nndist_eq_zero).mpr (by exact_mod_cast ht.ne')
  change P.real ((B 1-B t) ⁻¹' Iio 0 ∩ (B 2-B 1) ⁻¹' Ioi (1)) = _
  rw [measureReal_def,j,u,v,ENNReal.toReal_mul]
  exact congrArg (fun a : ℝ => a*bigTail) (gaussian_negative hn)

def J (m : ℕ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (x : ℝ) : ℝ :=
  ∫ ω, let b := fun s => B s ω
       payoff (exitTime m b t x) (position m b t x (exitTime m b t x)) ∂P

def leftTime (n : ℕ) : ℝ≥0 := (1 - 1/((n:ℝ)+1)).toNNReal

theorem approach : (∀ n, leftTime n < 1) ∧ Tendsto leftTime atTop (𝓝 1) := by
  constructor
  · intro n
    unfold leftTime
    have h : 1 / ((n:ℝ)+1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith [show 0 ≤ (n:ℝ) by positivity])
    rw [Real.toNNReal_lt_iff_lt_coe (sub_nonneg.mpr h)]
    simp only [NNReal.coe_one]; linarith [show (0:ℝ)<1/((n:ℝ)+1) by positivity]
  · have h0 : Tendsto (fun n : ℕ => 1/((n:ℝ)+1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    change Tendsto (fun n : ℕ => (1-1/((n:ℝ)+1)).toNNReal) atTop (𝓝 1)
    simpa [Function.comp_def] using (continuous_real_toNNReal.continuousAt.tendsto.comp
      ((tendsto_const_nhds (x:=(1:ℝ))).sub h0))

theorem bit_bounded (p : Prop) : ‖bit p‖ ≤ 1 := by classical by_cases h : p <;> simp [bit,h]

theorem integrable_bit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {p : Ω → Prop} (hm : MeasurableSet {ω | p ω}) : Integrable (fun ω => bit (p ω)) P :=
  Integrable.of_bound (bit_meas hm).aestronglyMeasurable 1 (Eventually.of_forall fun _ => bit_bounded _)

theorem J_eq (m : ℕ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ)
    {t : ℝ≥0} (ht : t ≤ 1) (x : ℝ) :
    J m P B t x = ∫ ω, bit (safe m (fun s => B s ω) t x) ∂P := by
  exact integral_congr_ae (Eventually.of_forall fun ω => reward_is_survival m _ ht x)

def badMass {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ) (m : ℕ) : ℝ :=
  ∫ ω, bit (¬good (fun s => B s ω) m) ∂P

theorem badMass_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} (hm : ∀ s, Measurable (B s)) (hc : ∀ ω, Continuous (fun s => B s ω)) :
    Tendsto (badMass P B) atTop (𝓝 0) := by
  have h := tendsto_integral_of_dominated_convergence (μ:=P) (fun _ => (1:ℝ))
    (F:=fun m ω => bit (¬good (fun s => B s ω) m)) (f:=fun _ => (0:ℝ))
    (fun m => (bit_meas (good_meas hm hc m).compl).aestronglyMeasurable) (integrable_const _)
    (fun _ => Eventually.of_forall fun _ => bit_bounded _) (Eventually.of_forall fun ω => by
      obtain ⟨s,_,hs⟩ := (isCompact_Icc (a:=(0:ℝ≥0)) (b:=1)).exists_isMaxOn (nonempty_Icc.2 bot_le)
        (raw_cont (hc ω)).abs.continuousOn
      obtain ⟨N,hN⟩ := exists_nat_gt |raw (fun t => B t ω) s|
      apply (tendsto_const_nhds (x:=(0:ℝ))).congr'
      filter_upwards [eventually_ge_atTop N] with m h
      have hg : good (fun t => B t ω) m := fun t ht => by
        have hh := hs ht; have hle : (N:ℝ) ≤ m := by exact_mod_cast h
        dsimp at hh; linarith
      simp [bit,hg])
  change Tendsto (fun m => ∫ ω, bit (¬good (fun s => B s ω) m) ∂P) atTop (𝓝 0)
  simpa using h

theorem spatial_left (m : ℕ) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} (hm : ∀ s, Measurable (B s)) (hc : ∀ ω, Continuous (fun s => B s ω)) {x : ℝ}
    (h : center m-1/4 < x) (h' : x<center m) : 1 ≤ J m P B 1 x + badMass P B m := by
  have h₁ := integrable_bit (P:=P) (safe_meas hm hc m le_rfl x)
  have h₂ := integrable_bit (P:=P) (good_meas hm hc m).compl
  have H := integral_mono (integrable_const (μ:=P) (1:ℝ)) (h₁.add h₂) (fun ω => by
    change 1 ≤ bit (safe m (fun s => B s ω) 1 x) + bit (¬good (fun s => B s ω) m)
    by_cases hg : good (fun s => B s ω) m
    · simp [bit,hg,safe_from_left (hc ω) hg h h']
    · by_cases hs : safe m (fun s => B s ω) 1 x <;> simp [bit,hs,hg])
  simp only [Pi.add_apply] at H
  rw [integral_add h₁ h₂] at H
  simpa [J_eq m P B le_rfl,badMass] using H

theorem time_gap (m : ℕ) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) (hm : ∀ s, Measurable (B s)) (hc : ∀ ω, Continuous (fun s => B s ω)) :
    ∃ err : ℕ → ℝ, Tendsto err atTop (𝓝 0) ∧ ∀ n,
      J m P B 1 (center m) + (1/2)*bigTail ≤ J m P B (leftTime n) (center m) + err n + badMass P B m := by
  classical
  letI : IsProbabilityMeasure P := (hB.hasLaw_eval 1).isProbabilityMeasure
  let base := fun ω => safe m (fun s => B s ω) 1 (center m)
  let now := fun n ω => safe m (fun s => B s ω) (leftTime n) (center m)
  let plus := fun n ω => bonus (fun s => B s ω) (leftTime n)
  let loss := fun n ω => (base ω ∨ (plus n ω ∧ good (fun s => B s ω) m)) ∧ ¬now n ω
  have hb : MeasurableSet {ω | base ω} := safe_meas hm hc m le_rfl _
  have hn (n : ℕ) : MeasurableSet {ω | now n ω} := safe_meas hm hc m (approach.1 n).le _
  have hp (n : ℕ) : MeasurableSet {ω | plus n ω} := (measurableSet_lt ((hm 1).sub (hm _)) measurable_const).inter
    (measurableSet_lt measurable_const ((hm 2).sub (hm 1)))
  have hl (n : ℕ) : MeasurableSet {ω | loss n ω} := (hb.union ((hp n).inter (good_meas hm hc m))).inter (hn n).compl
  refine ⟨fun n => ∫ ω, bit (loss n ω) ∂P,?_,?_⟩
  · have h := tendsto_integral_of_dominated_convergence (μ:=P) (fun _ => (1:ℝ))
      (F:=fun n ω => bit (loss n ω)) (f:=fun _ => (0:ℝ))
      (fun n => (bit_meas (hl n)).aestronglyMeasurable) (integrable_const _)
      (fun n => Eventually.of_forall fun ω => bit_bounded _)
      (Eventually.of_forall fun ω => (tendsto_const_nhds (x:=(0:ℝ))).congr' (by
        filter_upwards [eventually_safe (hc ω) m approach.2 (fun n => (approach.1 n).le)] with n h
        have hnot : ¬loss n ω := fun ⟨ha,hh⟩ => hh (h ha)
        simp [bit,hnot]))
    simpa using h
  · intro n
    have dis (ω : Ω) (h : plus n ω) : ¬ base ω := high_exits m (hc ω) h.2
    have bound (ω : Ω) : bit (base ω)+bit (plus n ω) ≤ bit (now n ω)+bit (loss n ω)+bit (¬good (fun s => B s ω) m) := by
      by_cases hb' : base ω <;> by_cases hp' : plus n ω <;> by_cases hn' : now n ω <;> by_cases hg : good (fun s => B s ω) m
      all_goals first | exact ((dis ω hp') hb').elim | simp [bit,loss,hb',hp',hn',hg]
    have hi := integral_mono ((integrable_bit (P:=P) hb).add (integrable_bit (P:=P) (hp n)))
      (((integrable_bit (P:=P) (hn n)).add (integrable_bit (P:=P) (hl n))).add (integrable_bit (P:=P) (good_meas hm hc m).compl)) bound
    simp only [Pi.add_apply] at hi
    have eqsum := integral_add ((integrable_bit (P:=P) (hn n)).add (integrable_bit (P:=P) (hl n)))
      (integrable_bit (P:=P) (good_meas hm hc m).compl)
    simp only [Pi.add_apply] at eqsum
    rw [integral_add (integrable_bit (P:=P) hb) (integrable_bit (P:=P) (hp n)),eqsum,
        integral_add (integrable_bit (P:=P) (hn n)) (integrable_bit (P:=P) (hl n))] at hi
    rw [J_eq m P B le_rfl,J_eq m P B (approach.1 n).le]
    have plusval : (∫ ω, bit (plus n ω) ∂P) = (1/2)*bigTail :=
      (bit_int P (hp n)).trans (bonus_prob hB (approach.1 n))
    rw [plusval] at hi
    simpa only [base,now,badMass,Set.mem_ofPred_eq] using hi

theorem stopping_facts {b : ℝ≥0 → ℝ} (hb : Continuous b) :
    stopAt b ≤ 1 ∧
    (∀ z : ℝ≥0, z<1 → (stopAt b ≤ z ↔ hitsBy (fun u => raw b u-1) z)) ∧
    (∀ s, capped b (min s 1) = raw b (min s (stopAt b))) := by
  classical
  let f := fun u => raw b u-1
  by_cases h : hitsBy f 1
  · obtain ⟨τ,hτ,hzero,hiff,hrep⟩ := stopping_representation ((raw_cont hb).sub continuous_const) 1 h
    have he : sInf {s | f s=0}=τ :=
      le_antisymm (csInf_le (OrderBot.bddBelow _) hzero)
        (le_csInf ⟨τ,hzero⟩ fun s hs => (hiff s).1 ⟨s,le_rfl,hs⟩)
    have hτ' : stopAt b=τ := by
      change (if hitsBy f 1 then sInf {s | f s=0} else 1)=τ
      rw [if_pos h,he]
    rw [hτ']
    refine ⟨hτ,fun z _ => (hiff z).symm,?_⟩
    intro s; change 1+absorb f (min s 1) = _
    change ∀ z, absorb f z = f (min z τ) at hrep
    rw [hrep,min_assoc,min_eq_right hτ]
    dsimp [f]; ring
  · have he : stopAt b=1 := if_neg h
    rw [he]; refine ⟨le_rfl,?_,?_⟩
    · intro z hz
      constructor
      · intro hh; exact (hz.not_ge hh).elim
      · rintro ⟨u,hu,he⟩; exact (h ⟨u,hu.trans hz.le,he⟩).elim
    · intro s
      have hn : ¬hitsBy f (min s 1) := fun ⟨u,hu,he⟩ => h ⟨u,hu.trans (min_le_right ..),he⟩
      change 1+absorb f (min s 1) = _
      rw [absorb,if_neg hn]; dsimp [f]; ring

theorem rho_bounds {b : ℝ≥0 → ℝ} (hb : Continuous b) : 1 ≤ rho b ∧ rho b ≤ 2 := by
  unfold rho; constructor <;> linarith [(stopping_facts hb).1,show (0:ℝ≥0) ≤ stopAt b from bot_le]

theorem simple_integral (m : ℕ) {b : ℝ≥0 → ℝ} (hb : Continuous b) {t : ℝ≥0} (ht : t ≤ 1) (x : ℝ) (s : ℝ≥0) :
    position m b t x s = stoppedStart m b t x s := by
  rw [stoppedStart,min_eq_left (ht.trans (rho_bounds hb).1)]
  by_cases hs : s ≤ 1
  · rw [position,if_pos hs,min_eq_left (hs.trans (rho_bounds hb).1)]
  · rw [position,if_neg hs,(stopping_facts hb).2.2,raw]
    have eqT : 1+min (s-1) (stopAt b)=min s (rho b) := by
      rw [← min_add_add_left,add_tsub_cancel_of_le (le_of_not_ge hs),rho]
    rw [eqT]; ring

theorem stopping_time {Ω : Type*} [m : MeasurableSpace Ω] (F : Filtration ℝ≥0 m)
    {B : ℝ≥0 → Ω → ℝ} (hm : Adapted F B) (hc : ∀ ω, Continuous (fun s => B s ω)) :
    IsStoppingTime F (fun ω => (rho (fun s => B s ω) : WithTop ℝ≥0)) := by
  intro t
  by_cases h1 : t<1
  · have h : {ω | (rho (fun s => B s ω) : WithTop ℝ≥0) ≤ t} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq,Set.mem_empty_iff_false,iff_false,WithTop.coe_le_coe]
      exact not_le_of_gt (h1.trans_le (rho_bounds (hc ω)).1)
    rw [h]; exact @MeasurableSet.empty Ω (F t)
  by_cases h2 : 2 ≤ t
  · have h : {ω | (rho (fun s => B s ω) : WithTop ℝ≥0) ≤ t} = univ := by
      ext ω; simp only [Set.mem_ofPred_eq,WithTop.coe_le_coe,Set.mem_univ,iff_true]
      exact (rho_bounds (hc ω)).2.trans h2
    rw [h]; exact @MeasurableSet.univ Ω (F t)
  have ht : (1:ℝ≥0) ≤ t := le_of_not_gt h1
  have hz : t-1<1 := (tsub_lt_iff_right ht).2 (by linarith)
  let V := fun u ω => raw (fun s => B s ω) (min u (t-1))-1
  have hmV (u : ℝ≥0) : Measurable[F t] (V u) := by
    letI : MeasurableSpace Ω := F t
    have hle : 1 + min u (t-1) ≤ t := by
      calc
        1+min u (t-1) ≤ 1+(t-1) := by gcongr; exact min_le_right ..
        _ = t := add_tsub_cancel_of_le ht
    exact (((hm _).mono (F.mono hle) le_rfl).sub ((hm 1).mono (F.mono ht) le_rfl)).sub measurable_const
  have hcV (ω : Ω) : Continuous (fun u => V u ω) :=
    ((raw_cont (hc ω)).comp (continuous_id.min continuous_const)).sub continuous_const
  have hh := @hits_meas Ω (F t) V hmV hcV (t-1)
  convert hh using 1
  ext ω
  simp only [Set.mem_ofPred_eq,WithTop.coe_le_coe]
  rw [rho,add_comm,← le_tsub_iff_right ht,(stopping_facts (hc ω)).2.1 _ hz]
  constructor <;> rintro ⟨s,hs,he⟩ <;> refine ⟨s,hs,?_⟩
  · simpa only [V,min_eq_left hs] using he
  · simpa only [V,min_eq_left hs] using he

theorem value_eq (m : ℕ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (B : ℝ≥0 → Ω → ℝ) (hc : ∀ ω, Continuous (fun s => B s ω))
    {t : ℝ≥0} (ht : t ≤ 1) (x : ℝ) : value m P B t x = J m P B t x := by
  apply integral_congr_ae
  apply Eventually.of_forall
  intro ω
  let b := fun s => B s ω
  have eqn : position m b t x = stoppedStart m b t x := funext (simple_integral m (hc ω) ht x)
  change payoff (firstExit (stoppedStart m b t x) t) _ = payoff (firstExit (position m b t x) t) _
  rw [←eqn]; rfl

theorem base_bound (m : ℕ) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) (hm : ∀ s, Measurable (B s)) (hc : ∀ ω, Continuous (fun s => B s ω)) :
    J m P B 1 (center m) + (1/2)*bigTail ≤ 1 := by
  classical
  letI : IsProbabilityMeasure P := (hB.hasLaw_eval 1).isProbabilityMeasure
  let base := fun ω => safe m (fun s => B s ω) 1 (center m)
  let bonus0 := fun ω => bonus (fun s => B s ω) 0
  have hb : MeasurableSet {ω | base ω} := safe_meas hm hc m le_rfl _
  have hp : MeasurableSet {ω | bonus0 ω} := (measurableSet_lt ((hm 1).sub (hm 0)) measurable_const).inter
    (measurableSet_lt measurable_const ((hm 2).sub (hm 1)))
  have bound (ω : Ω) : bit (base ω)+bit (bonus0 ω) ≤ 1 := by
    by_cases h : base ω <;> by_cases k : bonus0 ω
    all_goals first | exact (high_exits m (hc ω) k.2 h).elim | simp [bit,h,k]
  have H := integral_mono ((integrable_bit (P:=P) hb).add (integrable_bit (P:=P) hp))
    (integrable_const (μ:=P) (1:ℝ)) bound
  simp only [Pi.add_apply] at H
  rw [integral_add (integrable_bit (P:=P) hb) (integrable_bit (P:=P) hp)] at H
  have hv : (∫ ω, bit (bonus0 ω) ∂P) = (1/2)*bigTail :=
    (bit_int P hp).trans (bonus_prob hB (t:=0) (by norm_num))
  rw [J_eq m P B le_rfl]
  simpa only [hv,integral_const,probReal_univ,one_smul] using H

theorem failure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) (hm : ∀ s, Measurable (B s)) (hc : ∀ ω, Continuous (fun s => B s ω)) :
    ∃ m : ℕ, center m ∈ Ioo (-1:ℝ) 1 ∧
      ¬ContinuousWithinAt (fun t => value m P B t (center m)) (Icc 0 3) 1 ∧
      ¬UpperSemicontinuousWithinAt (value m P B 1) (Ioo (-1) 1) (center m) := by
  letI : IsProbabilityMeasure P := (hB.hasLaw_eval 1).isProbabilityMeasure
  obtain ⟨m,hmass⟩ := ((badMass_zero (P:=P) hm hc).eventually_lt_const
    (by linarith [bigTail_pos] : 0<bigTail/4)).exists
  obtain ⟨hpos,hq,_⟩ := scale_facts m
  have hx : center m ∈ Ioo (-1:ℝ) 1 := by unfold center; constructor <;> linarith
  have v1 := value_eq m P B hc le_rfl (center m)
  refine ⟨m,hx,?_,?_⟩
  · intro h
    obtain ⟨err,herr,hineq⟩ := time_gap m hB hm hc
    have ht' : Tendsto leftTime atTop (𝓝[Icc (0:ℝ≥0) 3] 1) :=
      tendsto_nhdsWithin_iff.mpr ⟨approach.2,Eventually.of_forall fun n => ⟨bot_le,by
        linarith [(approach.1 n).le]⟩⟩
    have hlim := h.tendsto.comp ht'
    have hj : Tendsto (fun n => J m P B (leftTime n) (center m)) atTop (𝓝 (J m P B 1 (center m))) := by
      convert hlim using 1
      · ext n; exact (value_eq m P B hc (approach.1 n).le _).symm
      · rw [v1]
    have hfinal := le_of_tendsto_of_tendsto' (tendsto_const_nhds (x:=J m P B 1 (center m)+(1/2)*bigTail))
      ((hj.add herr).add (tendsto_const_nhds (x:=badMass P B m))) hineq
    linarith [bigTail_pos]
  · intro h
    have hbase := base_bound m hB hm hc
    let x : ℕ → ℝ := fun n => center m - (1/8:ℝ)*(1/((n:ℝ)+1))
    have xbounds (n : ℕ) : center m-1/4 < x n ∧ x n < center m := by
      have hp : (0:ℝ)<1/((n:ℝ)+1) := by positivity
      have hu : (1:ℝ)/((n:ℝ)+1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith [show 0 ≤ (n:ℝ) by positivity])
      dsimp [x]; constructor <;> linarith
    have h0 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)
    have hlim : Tendsto x atTop (𝓝 (center m)) := by
      simpa [x] using ((tendsto_const_nhds (x:=center m)).sub ((tendsto_const_nhds (x:=(1/8:ℝ))).mul h0))
    have hmem : ∀ n, x n ∈ Ioo (-1:ℝ) 1 := by
      intro n
      obtain ⟨hl,hu⟩ := xbounds n
      unfold center at hl hu
      constructor <;> linarith
    have h' := tendsto_nhdsWithin_iff.mpr ⟨hlim,Eventually.of_forall hmem⟩
    have hstrict : value m P B 1 (center m)<1-badMass P B m := by rw [v1]; linarith [bigTail_pos]
    obtain ⟨n,hn⟩ := (h'.eventually (h _ hstrict)).exists
    rw [value_eq m P B hc le_rfl] at hn
    linarith [spatial_left (P:=P) m hm hc (xbounds n).1 (xbounds n).2]

theorem volatility_adapted {Ω : Type*} [M : MeasurableSpace Ω] (F : Filtration ℝ≥0 M)
    {B : ℝ≥0 → Ω → ℝ} (ha : Adapted F B) (hc : ∀ ω, Continuous (fun s => B s ω)) (m : ℕ) :
    Adapted F (fun s ω => volatility m (fun u => B u ω) s) := by
  intro s
  have hτ := (stopping_time F ha hc).measurableSet_lt s
  letI : MeasurableSpace Ω := F s
  have hle : MeasurableSet {ω | s ≤ rho (fun u => B u ω)} := by
    simpa only [Set.compl_ofPred, WithTop.coe_lt_coe, not_lt] using hτ.compl
  have hboth : MeasurableSet {ω | 0 < s ∧ s ≤ rho (fun u => B u ω)} := by
    by_cases hs : 0 < s
    · simpa only [hs,true_and] using hle
    · simp [hs]
  exact Measurable.ite hboth measurable_const measurable_const

theorem full :
    ∀ {Ω : Type*} [M : MeasurableSpace Ω] (P : Measure Ω) (F : Filtration ℝ≥0 M)
      (B : ℝ≥0 → Ω → ℝ), IsPreBrownianReal B P → Adapted F B →
      (∀ ω, Continuous (fun s => B s ω)) →
      ∃ m : ℕ, center m ∈ Ioo (-1:ℝ) 1 ∧
        IsStoppingTime F (fun ω => (rho (fun s => B s ω) : WithTop ℝ≥0)) ∧
        (∀ ω, rho (fun s => B s ω) ∈ Icc 1 2) ∧
        Adapted F (fun s ω => volatility m (fun u => B u ω) s) ∧
        (∀ s ω, volatility m (fun u => B u ω) s ∈ Icc (0:ℝ) 1) ∧
        Continuous (fun z : ℝ≥0 × ℝ => payoff z.1 z.2) ∧
        ¬ContinuousWithinAt (fun t => value m P B t (center m)) (Icc 0 3) 1 ∧
        ¬UpperSemicontinuousWithinAt (value m P B 1) (Ioo (-1) 1) (center m) ∧
        ¬ContinuousWithinAt (value m P B 1) (Ioo (-1) 1) (center m) := by
  intro Ω M P F B hB ha hc
  obtain ⟨m,hx,ht,hs⟩ := failure hB (fun _ => ha.measurable) hc
  refine ⟨m,hx,stopping_time F ha hc,fun ω => rho_bounds (hc ω),volatility_adapted F ha hc m,?_,?_,ht,hs,
    fun h => hs h.upperSemicontinuousWithinAt⟩
  · intro s ω
    unfold volatility
    split
    · exact ⟨(scale_facts m).1.le,le_trans (scale_facts m).2.1 (by norm_num)⟩
    · exact ⟨le_rfl,zero_le_one⟩
  · unfold payoff
    fun_prop

end OMA.S_mo_327223

theorem OMA.solution : type_of% @OMA.S_mo_327223.main := OMA.S_mo_327223.full
