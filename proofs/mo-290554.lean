import OMAStatements.S_mo_290554

/-!
Test the squared Poincaré inequality by a sum of ramps with optimized
slopes. The test function only varies in the selected slabs.
Lozio
-/

open MeasureTheory Set OMA.S_mo_290554
open scoped ENNReal

namespace Lozio290554

noncomputable def pulse (l r w : ℝ) : ℝ → ℝ :=
  (Ioc l r).indicator (fun _ => w)

lemma pulse_int (l r w : ℝ) : Integrable (pulse l r w) := by
  exact (integrable_indicator_iff measurableSet_Ioc).mpr
    (integrableOn_const (measure_Ioc_lt_top.ne))

lemma pulse_left {l r w t : ℝ} (ht : t ≤ l) :
    (∫ z in l..t, pulse l r w z) = 0 := by
  rw [intervalIntegral.integral_symm,intervalIntegral.integral_of_le ht,pulse,
    setIntegral_indicator measurableSet_Ioc,Ioc_inter_Ioc]
  simp

lemma pulse_right {l r w t : ℝ} (h : l < r) (ht : r ≤ t) :
    (∫ z in l..t, pulse l r w z) = (r-l)*w := by
  rw [intervalIntegral.integral_of_le (h.le.trans ht),pulse,
    setIntegral_indicator measurableSet_Ioc,inter_eq_self_of_subset_right (Ioc_subset_Ioc le_rfl ht),
    setIntegral_const,Real.volume_real_Ioc,max_eq_left (sub_nonneg.mpr h.le),smul_eq_mul]

variable {n : ℕ}

noncomputable def rise (l r w : Fin n → ℝ) (p : Space) : ℝ :=
  ∑ i, ∫ z in l i..p.1, pulse (l i) (r i) (w i) z

noncomputable def velocity (l r w : Fin n → ℝ) (p : Space) : ℝ :=
  ∑ i, pulse (l i) (r i) (w i) p.1

lemma rise_cont (l r w : Fin n → ℝ) : Continuous (rise l r w) := by
  apply continuous_finsetSum
  intro i _
  exact (intervalIntegral.continuous_primitive
    (fun _ _ => (pulse_int (l i) (r i) (w i)).intervalIntegrable) (l i)).comp continuous_fst

lemma energy_expr (l r w : Fin n → ℝ)
    (hd : ∀ i j, i ≠ j → Disjoint (Ioc (l i) (r i)) (Ioc (l j) (r j))) (p : Space) :
    velocity l r w p ^ 2 = ∑ i, (slab (l i) (r i)).indicator (fun _ => w i ^ 2) p := by
  unfold velocity
  by_cases hp : ∃ i, p.1 ∈ Ioc (l i) (r i)
  · obtain ⟨i,hi⟩ := hp
    have hj (j : Fin n) (hne : j ≠ i) : p.1 ∉ Ioc (l j) (r j) :=
      fun h => Set.disjoint_left.mp (hd j i hne) h hi
    rw [Finset.sum_eq_single (f := fun j => pulse (l j) (r j) (w j) p.1) i (fun j _ hne => indicator_of_notMem (hj j hne) _) (by simp)]
    rw [Finset.sum_eq_single (f := fun j => (slab (l j) (r j)).indicator (fun _ => w j ^ 2) p) i (fun j _ hne => indicator_of_notMem
      (show p ∉ slab (l j) (r j) from hj j hne) _) (by simp)]
    rw [pulse,indicator_of_mem hi,indicator_of_mem (show p ∈ slab (l i) (r i) from hi)]
  · push Not at hp
    rw [Finset.sum_eq_zero (f := fun i => pulse (l i) (r i) (w i) p.1) (fun i _ => indicator_of_notMem (hp i) _),
      Finset.sum_eq_zero (f := fun j => (slab (l j) (r j)).indicator (fun _ => w j ^ 2) p) (fun i _ => indicator_of_notMem
        (show p ∉ slab (l i) (r i) from hp i) _)]
    simp

lemma energy_integral (Ω : Set Space) (hb : Bornology.IsBounded Ω) (l r w : Fin n → ℝ)
    (hd : ∀ i j, i ≠ j → Disjoint (Ioc (l i) (r i)) (Ioc (l j) (r j))) :
    MemLp (velocity l r w) 2 (volume.restrict Ω) ∧
    (∫ x in Ω, (velocity l r w x)^2) =
      ∑ i, volume.real (Ω ∩ slab (l i) (r i)) * w i^2 := by
  have hm (i : Fin n) : MeasurableSet (slab (l i) (r i)) :=
    measurable_fst measurableSet_Ioc
  have hs : volume Ω ≠ ⊤ :=
    ((measure_mono subset_closure).trans_lt hb.isCompact_closure.measure_lt_top).ne
  let F (i : Fin n) := (slab (l i) (r i)).indicator (fun _ => w i ^ 2)
  have hi (i : Fin n) (_ : i ∈ Finset.univ) : Integrable (F i) (volume.restrict Ω) :=
    (integrableOn_const hs).indicator (hm i)
  have hm' : Measurable (velocity l r w) := by
    exact Finset.measurable_sum _ (fun i _ => (measurable_const.indicator measurableSet_Ioc).comp measurable_fst)
  constructor
  · rw [memLp_two_iff_integrable_sq hm'.aestronglyMeasurable]
    simp_rw [energy_expr l r w hd]
    exact integrable_finsetSum _ hi
  · simp_rw [energy_expr l r w hd]
    rw [integral_finsetSum _ hi]
    apply Finset.sum_congr rfl
    intro i _
    unfold F
    rw [setIntegral_indicator (hm i),setIntegral_const,smul_eq_mul]

lemma ramps (Ω : Set Space) (hb : Bornology.IsBounded Ω) (l r w : Fin n → ℝ)
    (hd : ∀ i j, i ≠ j → Disjoint (Ioc (l i) (r i)) (Ioc (l j) (r j))) :
    Sobolev Ω (rise l r w) (velocity l r w) (fun _ => 0) (fun _ => 0) := by
  have hc := rise_cont l r w
  have hL : MemLp (rise l r w) 2 (volume.restrict Ω) :=
    (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).mpr
      ((hc.pow 2).continuousOn.integrableOn_compact hb.isCompact_closure |>.mono_set subset_closure)
  have hz : MemLp (fun _ => (0 : ℝ)) 2 (volume.restrict Ω) := MemLp.zero
  refine ⟨hL,(energy_integral Ω hb l r w hd).1,hz,hz,?_,?_,?_⟩
  · apply Filter.Eventually.of_forall
    intro p s t _ _
    have hi (i : Fin n) (_ : i ∈ Finset.univ) :
        IntervalIntegrable (pulse (l i) (r i) (w i)) volume s t :=
      (pulse_int _ _ _).intervalIntegrable
    constructor
    · have eq : (fun t : ℝ => velocity l r w (t,p.2)) = ∑ i, pulse (l i) (r i) (w i) := by
        ext t
        simp [velocity,Finset.sum_apply]
      rw [eq]
      exact IntervalIntegrable.sum _ hi
    · unfold rise velocity
      dsimp only
      rw [intervalIntegral.integral_finsetSum hi, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      exact intervalIntegral.integral_interval_sub_left
        (pulse_int _ _ _).intervalIntegrable (pulse_int _ _ _).intervalIntegrable
  · exact Filter.Eventually.of_forall (fun _ _ _ _ _ => ⟨intervalIntegrable_const,by simp [rise]⟩)
  · exact Filter.Eventually.of_forall (fun _ _ _ _ _ => ⟨intervalIntegrable_const,by simp [rise]⟩)

lemma variance (Ω A B : Set Space) (hb : Bornology.IsBounded Ω)
    (am : MeasurableSet A) (bm : MeasurableSet B) (ha : A ⊆ Ω) (hB : B ⊆ Ω)
    (hab : Disjoint A B) (u : Space → ℝ) (hu : Continuous u)
    (R c : ℝ) (huA : ∀ p ∈ A, u p = 0) (huB : ∀ p ∈ B, u p = R) :
    volume.real A * c^2 + volume.real B * (R-c)^2 ≤ ∫ p in Ω, (u p - c)^2 := by
  let f : Space → ℝ := fun p => (u p - c)^2
  have hc : Continuous f := (hu.sub continuous_const).pow 2
  have hi : IntegrableOn f Ω :=
    (hc.continuousOn.integrableOn_compact hb.isCompact_closure).mono_set subset_closure
  have heA : (∫ p in A, f p) = volume.real A * c^2 := by
    have e : EqOn f (fun _ => c^2) A := fun p hp => by simp [f,huA p hp]
    rw [setIntegral_congr_fun am e,setIntegral_const,smul_eq_mul]
  have heB : (∫ p in B, f p) = volume.real B * (R-c)^2 := by
    have e : EqOn f (fun _ => (R-c)^2) B := fun p hp => by simp [f,huB p hp]
    rw [setIntegral_congr_fun bm e,setIntegral_const,smul_eq_mul]
  rw [← heA, ← heB, ← setIntegral_union hab bm (hi.mono_set ha) (hi.mono_set hB)]
  exact setIntegral_mono_set hi (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
    (Filter.Eventually.of_forall (fun _ h => union_subset ha hB h))

lemma optimize (A B R K c : ℝ) (ha : 0 < A) (hb : 0 < B) (hr : 0 < R)
    (h : A*c^2+B*(R-c)^2 ≤ K*R) : A*B/(A+B)*R ≤ K := by
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < A+B)]
  apply le_of_mul_le_mul_right _ hr
  nlinarith only [sq_nonneg ((A+B)*c-B*R),mul_le_mul_of_nonneg_left h (add_pos ha hb).le]

lemma bound (Ω : Set Space) (_ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (A B : Set Space) (am : MeasurableSet A) (bm : MeasurableSet B) (ha : A ⊆ Ω) (hB : B ⊆ Ω)
    (va : 0 < volume.real A) (vb : 0 < volume.real B)
    (n : ℕ) (hn : 0 < n) (l r : Fin n → ℝ) (hl : ∀ i, l i < r i)
    (hd : ∀ i j, i ≠ j → Disjoint (Ioc (l i) (r i)) (Ioc (l j) (r j)))
    (ha' : ∀ i, ∀ p ∈ A, p.1 ≤ l i) (hb' : ∀ i, ∀ p ∈ B, r i ≤ p.1)
    (hv : ∀ i, 0 < volume.real (Ω ∩ slab (l i) (r i))) :
    ENNReal.ofReal (volume.real A * volume.real B / (volume.real A + volume.real B) *
      ∑ i, (r i - l i)^2 / volume.real (Ω ∩ slab (l i) (r i))) ≤ bestSq Ω := by
  let w (i : Fin n) := (r i - l i) / volume.real (Ω ∩ slab (l i) (r i))
  let R := ∑ i, (r i - l i)^2 / volume.real (Ω ∩ slab (l i) (r i))
  have hr : 0 < R := Finset.sum_pos
    (fun i _ => div_pos (pow_pos (sub_pos.mpr (hl i)) 2) (hv i))
    ⟨⟨0,hn⟩,Finset.mem_univ _⟩
  have hab : Disjoint A B := Set.disjoint_left.mpr (by
    intro p hp hq
    let i : Fin n := ⟨0,hn⟩
    exact (hl i).not_ge ((hb' i p hq).trans (ha' i p hp)))
  have ra : ∀ p ∈ A, rise l r w p = 0 := by
    intro p hp
    exact Finset.sum_eq_zero (fun i _ => pulse_left (ha' i p hp))
  have rb : ∀ p ∈ B, rise l r w p = R := by
    intro p hp
    apply Finset.sum_congr rfl
    intro i _
    rw [pulse_right (hl i) (hb' i p hp)]
    unfold w
    ring
  have hg : (∫ p in Ω, (velocity l r w p)^2) = R := by
    rw [(energy_integral Ω hb l r w hd).2]
    apply Finset.sum_congr rfl
    intro i _
    have := (hv i).ne'
    unfold w
    field_simp
  apply le_iInf
  intro K
  obtain ⟨c,hc⟩ := K.property.2 _ _ _ _ (ramps Ω hb l r w hd)
  simp only [zero_pow (by decide : 2 ≠ 0),add_zero,hg] at hc
  exact ENNReal.ofReal_le_ofReal (optimize _ _ _ _ c va vb hr
    ((variance Ω A B hb am bm ha hB hab _ (rise_cont l r w) R c ra rb).trans hc))

def box (a b e : ℝ) : Set Space := Ioo a b ×ˢ Ioo (-e) e ×ˢ Ioo (-e) e

lemma box_open (a b e : ℝ) : IsOpen (box a b e) :=
  isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo)

lemma box_conn {a b e : ℝ} (hab : a < b) (he : 0 < e) : IsConnected (box a b e) :=
  (isConnected_Ioo hab).prod ((isConnected_Ioo (neg_lt_self he)).prod
    (isConnected_Ioo (neg_lt_self he)))

lemma box_vol {a b e : ℝ} (hab : a < b) (he : 0 < e) :
    volume.real (box a b e) = (b-a)*((2*e)^2) := by
  unfold box
  rw [Measure.real,Measure.volume_eq_prod ℝ (ℝ × ℝ),Measure.prod_prod,
    Measure.volume_eq_prod ℝ ℝ,Measure.prod_prod, ENNReal.toReal_mul,ENNReal.toReal_mul,
    Real.volume_Ioo, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le),
    ENNReal.toReal_ofReal (sub_nonneg.mpr (neg_lt_self he).le)]
  ring

lemma neck (ε : ℝ) (he : 0 < ε) :
    volume.real (dumbbell ε ∩ slab (-1) 1) = 8*ε^2 := by
  have eq : dumbbell ε ∩ slab (-1) 1 = Ioc (-1) 1 ×ˢ Ioo (-ε) ε ×ˢ Ioo (-ε) ε := by
    ext x
    simp only [dumbbell,slab,mem_inter_iff,mem_union,mem_prod,mem_preimage,mem_Ioo,mem_Ioc]
    constructor
    · rintro ⟨h,h1,h2⟩
      rcases h with (⟨_,h⟩|⟨⟨_,h⟩,_⟩)|⟨⟨h,_⟩,_⟩
      · exact ⟨⟨h1,h2⟩,h⟩
      · linarith
      · linarith
    · rintro ⟨⟨h1,h2⟩,h⟩
      exact ⟨Or.inl (Or.inl ⟨⟨by linarith,by linarith⟩,h⟩),h1,h2⟩
  rw [eq,Measure.real,Measure.volume_eq_prod ℝ (ℝ × ℝ),Measure.prod_prod,
    Measure.volume_eq_prod ℝ ℝ,Measure.prod_prod, ENNReal.toReal_mul,ENNReal.toReal_mul,
    Real.volume_Ioc, Real.volume_Ioo, ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 1 - -1),
    ENNReal.toReal_ofReal (sub_nonneg.mpr (neg_lt_self he).le)]
  ring

end Lozio290554

open Lozio290554

theorem OMA.solution : type_of% @OMA.S_mo_290554.main := by
  refine ⟨bound,?_⟩
  intro ε he he'
  have ho : IsOpen (dumbbell ε) :=
    ((box_open (-2) 2 ε).union (box_open (-2) (-1) 1)).union (box_open 1 2 1)
  have hc : IsConnected (dumbbell ε) := by
    have hc₁ : IsConnected (box (-2) 2 ε ∪ box (-2) (-1) 1) := by
      refine IsConnected.union ⟨(-3/2,0,0),?_⟩ (box_conn (by norm_num) he)
        (box_conn (by norm_num) (by norm_num))
      norm_num [box,he]
    refine IsConnected.union ⟨(3/2,0,0),?_⟩ hc₁ (box_conn (by norm_num) (by norm_num))
    norm_num [box,he]
  have sub : dumbbell ε ⊆ box (-2) 2 1 := by
    intro x hx
    simp only [dumbbell,box,mem_union,mem_prod,mem_Ioo] at hx ⊢
    rcases hx with (h|h)|h <;> obtain ⟨⟨_,_⟩,⟨_,_⟩,_,_⟩ := h <;> refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_,?_⟩ <;> linarith
  have hb : Bornology.IsBounded (dumbbell ε) :=
    ((Metric.isBounded_Ioo _ _).prod ((Metric.isBounded_Ioo _ _).prod
      (Metric.isBounded_Ioo _ _))).subset sub
  refine ⟨ho,hc,sub,?_,?_⟩
  · intro h
    have hs : (-3/2,ε,0) ∈ dumbbell ε := by
      refine Or.inl (Or.inr ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_,?_⟩) <;> dsimp <;> linarith
    have ht : (3/2,ε,0) ∈ dumbbell ε := by
      refine Or.inr ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_,?_⟩ <;> dsimp <;> linarith
    have hm := h.midpoint_mem hs ht
    have eq : midpoint ℝ ((-3/2,ε,0) : Space) (3/2,ε,0) = (0,ε,0) := by
      ext <;> simp [midpoint_eq_smul_add] <;> ring
    rw [eq] at hm
    norm_num [dumbbell] at hm
  · have vA : volume.real (box (-2) (-1) 1) = 4 := by
      rw [box_vol (by norm_num) (by norm_num)]
      norm_num
    have vB : volume.real (box 1 2 1) = 4 := by
      rw [box_vol (by norm_num) (by norm_num)]
      norm_num
    have h := bound (dumbbell ε) ho hb _ _ (box_open (-2) (-1) 1).measurableSet
      (box_open 1 2 1).measurableSet
      (fun _ hx => Or.inl (Or.inr hx)) (fun _ hx => Or.inr hx)
      (by rw [vA]; norm_num) (by rw [vB]; norm_num)
      1 (by decide) (fun _ => -1) (fun _ => 1) (fun _ => by norm_num)
      (fun i j hne => False.elim (hne (Subsingleton.elim _ _)))
      (fun _ _ hp => hp.1.2.le) (fun _ _ hp => hp.1.1.le)
      (fun _ => by rw [neck ε he]; positivity)
    rw [vA,vB,Finset.sum_const,Finset.card_univ,Fintype.card_fin,one_smul,neck ε he] at h
    convert h using 2
    field_simp
    ring
