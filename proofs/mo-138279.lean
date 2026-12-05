import OMAStatements.S_mo_138279
namespace D8Well
noncomputable section
open Set
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def theta (b : E) (t : unitInterval) (y : E) : ℝ := max 0 (1-(t:ℝ)/‖y-b‖)

def shrink (b : E) (a : unitInterval × E) : E := b+theta b a.1 a.2 • (a.2-b)

lemma theta_nonneg (b : E) (t : unitInterval) (y : E) : 0 ≤ theta b t y := le_max_left _ _

lemma theta_le_one (b : E) (t : unitInterval) (y : E) : theta b t y ≤ 1 := by
  exact max_le (by norm_num) (sub_le_self _ (div_nonneg t.property.1 (norm_nonneg _)))

lemma shrink_dist (b : E) (a : unitInterval × E) : dist (shrink b a) b ≤ dist a.2 b := by
  unfold shrink
  simp only [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (theta_nonneg b a.1 a.2)]
  exact mul_le_of_le_one_left (norm_nonneg _) (theta_le_one b a.1 a.2)

lemma shrink_at_base (b : E) (t : unitInterval) : shrink b (t,b) = b := by
  simp [shrink]

lemma shrink_at_zero (b y : E) : shrink b (0,y) = y := by
  simp [shrink,theta]

lemma shrink_eq_base (b : E) (t : unitInterval) (y : E) (ht : ‖y-b‖ ≤ (t:ℝ)) :
    shrink b (t,y) = b := by
  by_cases hd : ‖y-b‖ = 0
  · have hy : y=b := sub_eq_zero.mp (norm_eq_zero.mp hd)
    subst y
    exact shrink_at_base b t
  · have hdpos : 0 < ‖y-b‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hd)
    have ht' : 1 ≤ (t:ℝ)/‖y-b‖ := (le_div_iff₀ hdpos).mpr (by simpa using ht)
    have htheta : theta b t y = 0 := max_eq_left (sub_nonpos.mpr ht')
    simp [shrink,htheta]

lemma continuous_shrink (b : E) : Continuous (shrink b) := by
  apply continuous_iff_continuousAt.mpr
  intro a
  by_cases hy : a.2=b
  · apply Metric.continuousAt_iff.mpr
    intro eps heps
    refine ⟨eps,heps,?_⟩
    intro x hx
    have ha : shrink b a=b := by simp [shrink,hy]
    rw [ha]
    have hx2 : dist x.2 b < eps := by
      rw [Prod.dist_eq] at hx
      simpa [hy] using (max_lt_iff.mp hx).2
    exact (shrink_dist b x).trans_lt hx2
  · have hn : ‖a.2-b‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hy)
    have hc : ContinuousAt (fun x : unitInterval × E => theta b x.1 x.2) a := by
      unfold theta
      fun_prop (disch := assumption)
    exact continuousAt_const.add (hc.smul (continuous_snd.sub continuous_const).continuousAt)

def remaining (b : E) (a : unitInterval × E) : unitInterval :=
  ⟨max 0 ((a.1:ℝ)-‖a.2-b‖),le_max_left _ _,
    max_le (by norm_num) ((sub_le_self _ (norm_nonneg _)).trans a.1.property.2)⟩

lemma continuous_remaining (b : E) : Continuous (remaining b) := by
  apply Continuous.subtype_mk
  fun_prop [remaining]

lemma remaining_at_base (b : E) (t : unitInterval) : remaining b (t,b) = t := by
  apply Subtype.ext
  simp [remaining,max_eq_right t.property.1]

lemma remaining_at_zero (b y : E) : remaining b (0,y) = 0 := by
  apply Subtype.ext
  simp [remaining,max_eq_left (neg_nonpos.mpr (norm_nonneg _))]

lemma remaining_at_seam (b : E) (t : unitInterval) (y : E) (ht : ‖y-b‖ = (t:ℝ)) :
    remaining b (t,y) = 0 := by
  apply Subtype.ext
  simp [remaining,ht]

variable {s : Set E}

def shrinkOn (b : s) (hs : StarConvex ℝ b.val s) (a : unitInterval × s) : s :=
  ⟨shrink b.val (a.1,a.2.val),
    hs.add_smul_sub_mem a.2.property (theta_nonneg b.val a.1 a.2.val)
      (theta_le_one b.val a.1 a.2.val)⟩

def timeOn (b : s) (a : unitInterval × s) : unitInterval := remaining b.val (a.1,a.2.val)

lemma continuous_shrinkOn (b : s) (hs : StarConvex ℝ b.val s) : Continuous (shrinkOn b hs) := by
  apply Continuous.subtype_mk
  exact (continuous_shrink b.val).comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))

lemma continuous_timeOn (b : s) : Continuous (timeOn b) := by
  exact (continuous_remaining b.val).comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))

def extension (b : s) (hs : StarConvex ℝ b.val s) {Z : Type} [TopologicalSpace Z]
    (f : s → Z) (p : unitInterval → Z) (a : unitInterval × s) : Z :=
  if ‖a.2.val-b.val‖ ≤ (a.1:ℝ) then p (timeOn b a) else f (shrinkOn b hs a)

lemma continuous_extension (b : s) (hs : StarConvex ℝ b.val s) {Z : Type} [TopologicalSpace Z]
    (f : s → Z) (p : unitInterval → Z) (hf : Continuous f) (hp : Continuous p)
    (hc : p 0 = f b) : Continuous (extension b hs f p) := by
  apply Continuous.if_le (hp.comp (continuous_timeOn b)) (hf.comp (continuous_shrinkOn b hs))
    (by fun_prop) (by fun_prop)
  intro a ha
  have ht : timeOn b a = 0 := remaining_at_seam b.val a.1 a.2.val ha
  have hy : shrinkOn b hs a = b :=
    Subtype.ext (shrink_eq_base b.val a.1 a.2.val ha.le)
  change p (timeOn b a) = f (shrinkOn b hs a)
  rw [ht,hy]
  exact hc

lemma extension_base (b : s) (hs : StarConvex ℝ b.val s) {Z : Type} [TopologicalSpace Z]
    (f : s → Z) (p : unitInterval → Z) (t : unitInterval) : extension b hs f p (t,b) = p t := by
  have hd : ‖b.val-b.val‖ ≤ (t:ℝ) := by simpa using t.property.1
  rw [extension,if_pos hd]
  change p (remaining b.val (t,b.val)) = p t
  rw [remaining_at_base]

lemma extension_zero (b : s) (hs : StarConvex ℝ b.val s) {Z : Type} [TopologicalSpace Z]
    (f : s → Z) (p : unitInterval → Z) (hc : p 0 = f b) (y : s) :
    extension b hs f p (0,y) = f y := by
  by_cases hd : ‖y.val-b.val‖ ≤ (0:ℝ)
  · have hy : y=b := Subtype.ext (sub_eq_zero.mp (norm_eq_zero.mp
      (le_antisymm hd (norm_nonneg _))))
    subst y
    rw [extension_base]
    exact hc
  · change (if ‖y.val-b.val‖ ≤ (0:ℝ) then p (timeOn b (0,y)) else
        f (shrinkOn b hs (0,y))) = f y
    rw [if_neg hd]
    have hy : shrinkOn b hs (0,y) = y := Subtype.ext (shrink_at_zero b.val y.val)
    rw [hy]

lemma star_wellPointed (b : s) (hs : StarConvex ℝ b.val s) : OMA.S_mo_138279.WellPointed b := by
  intro Z _ f p hf hp hc
  exact ⟨extension b hs f p,continuous_extension b hs f p hf hp hc,
    extension_zero b hs f p hc,extension_base b hs f p⟩

lemma homeo_wellPointed {Y Y' : Type} [TopologicalSpace Y] [TopologicalSpace Y']
    (e : Y ≃ₜ Y') (b : Y) (hw : OMA.S_mo_138279.WellPointed (e b)) : OMA.S_mo_138279.WellPointed b := by
  intro Z _ f p hf hp hc
  have hc' : p 0 = (fun y => f (e.symm y)) (e b) := by simpa using hc
  obtain ⟨F,hF,hzero,hbase⟩ := hw Z (fun y => f (e.symm y)) p
    (hf.comp e.symm.continuous) hp hc'
  refine ⟨fun a => F (a.1,e a.2),?_,?_,?_⟩
  · exact hF.comp (continuous_fst.prodMk (e.continuous.comp continuous_snd))
  · intro y
    simpa using hzero (e y)
  · intro t
    exact hbase t

lemma whole : ∀ (X E : Type) [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Set E) (e : OnePoint X ≃ₜ s),
    StarConvex ℝ (e OnePoint.infty).val s → OMA.S_mo_138279.WellPointed (OnePoint.infty : OnePoint X) := by
  intro X E _ _ _ _ _ s e hs
  exact homeo_wellPointed e OnePoint.infty (star_wellPointed (e OnePoint.infty) hs)

end
end D8Well

theorem OMA.solution : type_of% @OMA.S_mo_138279.main := by
  exact D8Well.whole
