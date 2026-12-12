import OMAStatements.S_mo_67861

open Set Filter MeasureTheory ContinuousAlternatingMap Real
open scoped ContDiff Topology BigOperators Interval

namespace OMA.MO67861
open OMA.S_mo_67861

variable {k : ℕ}

private lemma qq (x : Model k) : ∑ i, coord x i = 1 := by
  rw [Fin.sum_univ_succ]
  simp [coord]

private lemma q4 {x : Model k} : x ∈ simplex k ↔ ∀ i, 0 ≤ coord x i := by
  exact ⟨fun h => h.1, fun h => ⟨h, qq x⟩⟩

private lemma qL {y : Fin (k + 1) → ℝ} (hy : ∑ i, y i = 1) :
    coord (fun j => y j.succ) = y := by
  funext i
  refine Fin.cases ?_ (fun _ => rfl) i
  rw [Fin.sum_univ_succ] at hy
  simp only [coord, Fin.cons_zero]
  linarith

private lemma qb (i : Fin (k + 1)) : ContDiff ℝ ∞ (fun x : Model k => coord x i) := by
  refine Fin.cases ?_ (fun i => ?_) i
  · simp only [coord, Fin.cons_zero]
    fun_prop
  · simp only [coord, Fin.cons_succ]
    fun_prop

private lemma qd (s : Finset (Fin (k + 1))) :
    ContDiff ℝ ∞ (faceProj s) := by
  rw [contDiff_pi]
  intro j
  unfold faceProj
  by_cases h : j.succ ∈ s
  · simp only [h, if_true]
    exact (qb _).add <|
      (contDiff_const.sub (ContDiff.sum fun i _ => qb i)).div_const _
  · simp [h, contDiff_const]

private lemma qw {s : Finset (Fin (k + 1))} (hs : s.Nonempty) (x : Model k) :
    coord (faceProj s x) = fun i =>
      if i ∈ s then coord x i + (1 - ∑ i ∈ s, coord x i) / s.card else 0 := by
  refine qL (y := fun i =>
    if i ∈ s then coord x i + (1 - ∑ i ∈ s, coord x i) / s.card else 0) ?_
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_add_distrib]
  simp only [Finset.sum_const, nsmul_eq_mul]
  have hcard : (s.card : ℝ) ≠ 0 := by exact_mod_cast hs.card_ne_zero
  field_simp
  ring

private lemma q9 {p : Model k} {i : Fin (k+1)} :
    i ∈ faceSupport p ↔ 0 < coord p i := by simp [faceSupport]

private lemma q6 {p : Model k} (hp : p ∈ simplex k) : (faceSupport p).Nonempty := by
  by_contra! hn
  have hzero (i) : coord p i = 0 := le_antisymm
    (le_of_not_gt (fun h => by simpa [hn] using q9.mpr h)) (q4.mp hp i)
  simpa [hzero] using qq p

private lemma qH {s : Finset (Fin (k+1))} (_hs : s.Nonempty)
    {x : Model k} (hx : ∀ i ∉ s, coord x i = 0) : faceProj s x = x := by
  have hh : ∑ i ∈ s, coord x i = 1 := by
    rw [← qq x]
    exact Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => hx i hi)
  funext j
  by_cases hj : j.succ ∈ s
  · simp only [faceProj, if_pos hj, hh, sub_self, zero_div, add_zero]
    rfl
  · simpa [faceProj, hj, coord] using hx j.succ hj |>.symm

private lemma qD {p : Model k} (hp : p ∈ simplex k) : faceProj (faceSupport p) p = p := by
  exact qH (q6 hp) (fun i hi =>
    le_antisymm (le_of_not_gt (mt q9.mpr hi)) (q4.mp hp i))

private lemma qT (k : ℕ) : IsCompact (simplex k) := by
  have heq : (fun y : Fin (k+1) → ℝ => fun j : Fin k => y j.succ) ''
      stdSimplex ℝ (Fin (k+1)) = simplex k := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact (show coord (fun j : Fin k => y j.succ) ∈ _ by rwa [qL hy.2])
    · intro hx
      exact ⟨coord x, hx, rfl⟩
  rw [← heq]
  exact (isCompact_stdSimplex ℝ (Fin (k+1))).image (continuous_pi fun j => continuous_apply j.succ)

private lemma qo : (0 : Model k) ∈ simplex k := by
  rw [q4]
  intro i
  refine Fin.cases ?_ (fun _ => ?_) i <;> simp [coord]

private lemma qr {s : Finset (Fin (k+1))} (hs : s.Nonempty)
    {x : Model k} (hx : x ∈ simplex k) : faceProj s x ∈ simplex k := by
  have hn := q4.mp hx
  have hsum : ∑ i ∈ s, coord x i ≤ 1 := by
    rw [← qq x]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => hn i)
  rw [q4, qw hs]
  intro i
  by_cases hi : i ∈ s
  · simpa only [if_pos hi] using
      add_nonneg (hn i) (div_nonneg (sub_nonneg.mpr hsum) (show 0 ≤ (s.card : ℝ) by positivity))
  · simp [hi]

private lemma z2 {s t : Finset (Fin (k+1))} (hs : s.Nonempty) (hst : s ⊆ t)
    (x : Model k) : faceProj s (faceProj t x) = faceProj s x := by
  have ht := hs.mono hst
  have hc : (s.card : ℝ) ≠ 0 := by exact_mod_cast hs.card_ne_zero
  funext j
  by_cases hj : j.succ ∈ s
  · simp only [faceProj, hj, if_true]
    rw [qw ht]
    simp only [if_pos (hst hj)]
    rw [Finset.sum_congr rfl (fun i hi => if_pos (hst hi)), Finset.sum_add_distrib]
    simp only [Finset.sum_const, nsmul_eq_mul]
    field_simp
    ring
  · simp [faceProj, hj]

private noncomputable def q0 {E : Type*} [AddCommGroup E] [Module ℝ E]
    (t : ℝ) (a b : E) : E :=
  (1-t) • a + t • b

private lemma qE (t : ℝ) (a b : Model k) (i : Fin (k+1)) :
    coord (q0 t a b) i = (1-t) * coord a i + t * coord b i := by
  refine Fin.cases ?_ (fun _ => ?_) i
  · simp [coord, q0, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  · rfl

private lemma qf {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    {a b : Model k} (ha : a ∈ simplex k) (hb : b ∈ simplex k) :
    q0 t a b ∈ simplex k := by
  rw [q4]
  intro i
  rw [qE]
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) (q4.mp ha i))
    (mul_nonneg ht.1 (q4.mp hb i))

private lemma qM (s : Finset (Fin (k+1))) (t : ℝ) (a b : Model k) :
    faceProj s (q0 t a b) = q0 t (faceProj s a) (faceProj s b) := by
  funext j
  by_cases hj : j.succ ∈ s
  · simp only [faceProj, q0, hj, if_true, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    change coord (q0 t a b) j.succ +
      (1 - ∑ i ∈ s, coord (q0 t a b) i) / s.card = _
    simp only [qE, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  · simp [faceProj, q0, hj]

private noncomputable def width (k : ℕ) : ℝ := 1 / (2 * ((k : ℝ) + 1))

private lemma qp (k : ℕ) : 0 < width k := by
  unfold width
  positivity

private noncomputable def qY (k : ℕ) (x : ℝ) : ℝ :=
  smoothTransition (1 + x / width k)

private lemma z0 {x : ℝ} (hx : x ≤ -width k) : qY k x = 0 := by
  apply smoothTransition.zero_of_nonpos
  have h := (div_le_iff₀ (qp k)).mpr (show x ≤ -1 * width k by simpa using hx)
  linarith

private lemma qK {x : ℝ} (hx : 0 ≤ x) : qY k x = 1 := by
  apply smoothTransition.one_of_one_le
  linarith [div_nonneg hx (qp k).le]

private noncomputable def q8 (x : Model k) (i : Fin (k+1)) : ℝ :=
  ∏ j, qY k (coord x i - coord x j)

private lemma qC (x : Model k) (i : Fin (k+1)) : 0 ≤ q8 x i :=
  Finset.prod_nonneg (fun _ _ => smoothTransition.nonneg _)

private lemma qu (x : Model k) :
    ∃ j, ∀ i, coord x i ≤ coord x j := by
  classical
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ (coord x) Finset.univ_nonempty
  exact ⟨j, fun i => hj i (Finset.mem_univ _)⟩

private lemma qj (x : Model k) : 0 < ∑ i, q8 x i := by
  obtain ⟨j,hj⟩ := qu x
  have hj' : q8 x j = 1 :=
    Finset.prod_eq_one fun i _ => qK (sub_nonneg.mpr (hj i))
  have h := Finset.single_le_sum (f := q8 x)
    (fun i _ => qC x i) (Finset.mem_univ j)
  linarith

private noncomputable def q5 (x : Model k) : Model k :=
  fun j => q8 x j.succ / ∑ i, q8 x i

private lemma qF (x : Model k) :
    coord (q5 x) = fun i => q8 x i / ∑ j, q8 x j := by
  refine qL (y := fun i => q8 x i / ∑ j, q8 x j) ?_
  rw [← Finset.sum_div, div_self (qj x).ne']

private lemma qy (x : Model k) : q5 x ∈ simplex k := by
  rw [q4, qF]
  exact fun i => div_nonneg (qC x i) (qj x).le

private lemma qB (i : Fin (k+1)) :
    ContDiff ℝ ∞ (fun x : Model k => q8 x i) := by
  unfold q8 qY
  apply contDiff_prod
  intro j _
  exact smoothTransition.contDiff.comp <| contDiff_const.add <|
    (qb i |>.sub (qb j)).div_const _

private lemma qa : ContDiff ℝ ∞ (q5 (k := k)) := by
  rw [contDiff_pi]
  intro j
  apply (qB j.succ).div
  · exact ContDiff.sum fun i _ => qB i
  · exact fun x => (qj x).ne'

private lemma z4 {p : Model k} (j : Fin (k+1)) (hj : ∀ i, coord p i ≤ coord p j) :
    2 * width k ≤ coord p j := by
  have h : 1 ≤ (k+1 : ℝ) * coord p j := by
    calc
      1 = ∑ i, coord p i := (qq p).symm
      _ ≤ ∑ _i : Fin (k+1), coord p j := Finset.sum_le_sum fun i _ => hj i
      _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]
  unfold width
  have hk : (0 : ℝ) < k+1 := by positivity
  rw [show (2 : ℝ) * (1 / (2 * ((k : ℝ) + 1))) = 1 / ((k : ℝ) + 1) by field_simp]
  apply (div_le_iff₀ hk).mpr
  linarith

private lemma qm {p : Model k} (hp : p ∈ simplex k) :
    ∀ᶠ x in 𝓝 p, q5 (faceProj (faceSupport p) x) = q5 x ∧
      faceProj (faceSupport p) (q5 x) = q5 x := by
  classical
  let s := faceSupport p
  have hs : s.Nonempty := q6 hp
  have hpfix : faceProj s p = p := qD hp
  obtain ⟨j, hj⟩ := qu p
  have hgap := z4 j hj
  have hzero (i : Fin (k+1)) (hi : i ∉ s) : coord p i = 0 :=
    le_antisymm (le_of_not_gt (mt q9.mpr hi)) (q4.mp hp i)
  have hcont (i l : Fin (k+1)) :
      Continuous (fun x : Model k => coord x i - coord x l) :=
    (qb i).continuous.sub (qb l).continuous
  have hsign : ∀ᶠ x in 𝓝 p, ∀ i : Fin (k+1),
      q8 (faceProj s x) i = q8 x i ∧ (i ∉ s → q8 x i = 0) := by
    apply Filter.eventually_all.mpr
    intro i
    by_cases hlo : coord p i < width k / 2
    · have hb : coord p i - coord p j < -width k := by linarith [qp k]
      have h₁ : ∀ᶠ x in 𝓝 p, coord x i - coord x j < -width k :=
        (hcont i j).continuousAt.eventually_lt continuousAt_const hb
      have h₂ : ∀ᶠ x in 𝓝 p, coord (faceProj s x) i - coord (faceProj s x) j < -width k := by
        have hh := (hcont i j).comp (qd s).continuous
        exact hh.continuousAt.eventually_lt continuousAt_const (by simpa [hpfix] using hb)
      filter_upwards [h₁, h₂] with x h₁ h₂
      have hw (y : Model k) (hy : coord y i - coord y j < -width k) : q8 y i = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j) (z0 hy.le)
      simp [hw x h₁, hw (faceProj s x) h₂]
    · have hi : i ∈ s := q9.mpr (by linarith [qp k])
      have hout : ∀ᶠ x in 𝓝 p, ∀ l : Fin (k+1), l ∉ s →
          0 ≤ coord x i - coord x l ∧
          0 ≤ coord (faceProj s x) i - coord (faceProj s x) l := by
        apply Filter.eventually_all.mpr
        intro l
        by_cases hl : l ∈ s
        · simp [hl]
        have hb : 0 < coord p i - coord p l := by rw [hzero l hl]; linarith [qp k]
        have h₁ : ∀ᶠ x in 𝓝 p, 0 < coord x i - coord x l :=
          continuousAt_const.eventually_lt (hcont i l).continuousAt hb
        have h₂ : ∀ᶠ x in 𝓝 p, 0 < coord (faceProj s x) i - coord (faceProj s x) l := by
          have hh := (hcont i l).comp (qd s).continuous
          exact continuousAt_const.eventually_lt hh.continuousAt (by simpa [hpfix] using hb)
        filter_upwards [h₁, h₂] with x h₁ h₂
        exact fun _ => ⟨h₁.le,h₂.le⟩
      filter_upwards [hout] with x hout
      refine ⟨?_, fun hn => (hn hi).elim⟩
      unfold q8
      apply Finset.prod_congr rfl
      intro l _
      by_cases hl : l ∈ s
      · congr 1
        rw [qw hs]
        simp only [if_pos hi, if_pos hl]
        ring
      · rw [qK (hout l hl).1, qK (hout l hl).2]
  filter_upwards [hsign] with x hx
  constructor
  · have he : q8 (faceProj s x) = q8 x := funext fun i => (hx i).1
    funext i
    change q8 (faceProj s x) i.succ / ∑ j, q8 (faceProj s x) j =
      q8 x i.succ / ∑ j, q8 x j
    rw [he]
  · apply qH hs
    intro i hi
    rw [qF]
    simp [(hx i).2 hi]

end OMA.MO67861

namespace OMA.MO67861

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]

private noncomputable def q7 (f : ℝ × E → F) (x : E) : F :=
  ∫ t in (0 : ℝ)..1, f (t, x)

private noncomputable def dx (f : ℝ × E → F) (z : ℝ × E) : E →L[ℝ] F :=
  (fderiv ℝ f z).comp (ContinuousLinearMap.inr ℝ ℝ E)

private lemma qc {f : ℝ × E → F} {t : ℝ} {x : E}
    (hf : DifferentiableAt ℝ f (t, x)) :
    HasFDerivAt (fun y => f (t, y)) (dx f (t, x)) x := by
  exact hf.hasFDerivAt.comp x ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x))

private lemma qz {f : ℝ × E → F} {n : ℕ∞ω}
    (hf : ContDiff ℝ (n + 1) f) : ContDiff ℝ n (dx f) := by
  exact ((ContinuousLinearMap.compL ℝ E (ℝ × E) F).flip (ContinuousLinearMap.inr ℝ ℝ E)).contDiff.comp
    (hf.fderiv_right le_rfl)

private lemma qe [ProperSpace E] {f : ℝ × E → F}
    (hf : ContDiff ℝ 1 f) (x : E) :
    HasFDerivAt (q7 f) (q7 (dx f) x) x := by
  have hd := qz (n := 0) (by simpa using hf)
  have hcont : Continuous (dx f) := contDiff_zero.mp hd
  obtain ⟨C, hC⟩ :=
    ((isCompact_Icc (α := ℝ) (a := 0) (b := 1)).prod
      (isCompact_closedBall x 1)).exists_bound_of_continuousOn hcont.continuousOn
  have ht : ∀ᵐ t : ℝ ∂volume.restrict (Ι (0 : ℝ) 1), t ∈ Icc (0 : ℝ) 1 := by
    filter_upwards [ae_restrict_mem (measurableSet_uIoc (a := (0 : ℝ)) (b := 1))] with t ht
    simpa [uIcc_of_le zero_le_one] using uIoc_subset_uIcc ht
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le''
    (Metric.closedBall_mem_nhds x zero_lt_one) (bound := fun _ => C)
  · exact Eventually.of_forall (fun y =>
      (hf.continuous.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable)
  · exact (hf.continuous.comp (continuous_id.prodMk continuous_const)).intervalIntegrable 0 1
  · exact (hcont.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
  · exact ht.mono fun t ht y hy => hC (t, y) ⟨ht, hy⟩
  · exact intervalIntegrable_const
  · exact Eventually.of_forall fun t y _ =>
      qc (hf.differentiable one_ne_zero (t, y))

private lemma qN [ProperSpace E] {f : ℝ × E → F}
    (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (q7 f) := by
  rw [contDiff_infty]
  intro m
  induction m generalizing F with
  | zero =>
    exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun x =>
      (qe (hf.of_le (by simp)) x).continuousAt)
  | succ m ih =>
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_fderiv]
    refine ⟨fun x => (qe (hf.of_le (by simp)) x).differentiableAt,
      by simp, ?_⟩
    have hr : fderiv ℝ (q7 f) = q7 (dx f) :=
      funext fun x => (qe (hf.of_le (by simp)) x).fderiv
    rw [hr]
    exact ih (qz (n := ∞) (by simpa using hf))

private abbrev Alt (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (n : ℕ) :=
  E [⋀^Fin n]→L[ℝ] ℝ

private noncomputable def q2 {n : ℕ} :
    Alt (ℝ × E) n →L[ℝ] Alt E n :=
  compContinuousLinearMapCLM (ContinuousLinearMap.inr ℝ ℝ E)

private noncomputable def q1 {n : ℕ} :
    Alt (ℝ × E) (n+1) →L[ℝ] Alt E n :=
  q2.comp <|
    (ContinuousLinearMap.apply ℝ (Alt (ℝ × E) n) (1, 0)).comp
      curryLeftLI.toContinuousLinearMap

private lemma qt {n : ℕ} (a : Alt (ℝ × E) n) (v : Fin n → E) :
    q2 a v = a (fun i => (0, v i)) := rfl

private lemma ql {n : ℕ} (a : Alt (ℝ × E) (n+1)) (v : Fin n → E) :
    q1 a v = a (Fin.cons (1, 0) (fun i => (0, v i))) := by
  simp [q1, q2, curryLeft_apply_apply, Matrix.vecCons, Function.comp_def]

private lemma qU {n : ℕ} {T : Type*} (a : T) (v : Fin (n+1) → T)
    (i : Fin (n+1)) :
    @Fin.removeNth (n+1) (fun _ => T) i.succ (Fin.cons a v) =
      Fin.cons a (@Fin.removeNth n (fun _ => T) i v) := by
  funext j
  refine Fin.cases ?_ (fun j => ?_) j
  · simp [Fin.removeNth]
  · simp [Fin.removeNth]

private lemma qO {n : ℕ} {a : ℝ × E → Alt (ℝ × E) (n+1)}
    (ha : DifferentiableAt ℝ a (t, x)) :
    q2 (fderiv ℝ a (t, x) (1, 0)) =
      q1 (extDeriv a (t, x)) + extDeriv (fun y => q1 (a (t, y))) x := by
  ext v
  have hd := qc ha
  have hds : DifferentiableAt ℝ (fun y => q1 (a (t, y))) x :=
    (q1.hasFDerivAt.comp x hd).differentiableAt
  rw [ContinuousAlternatingMap.add_apply, ql, extDeriv_apply ha, Fin.sum_univ_succ,
    extDeriv_apply hds]
  simp only [qt, Fin.val_zero, pow_zero, one_smul, Fin.removeNth_zero,
    Fin.tail_cons, Fin.cons_zero, Fin.cons_succ, qU, Fin.val_succ, pow_succ, mul_neg,
    mul_one, neg_smul]
  have hm (i : Fin (n+1)) :
      i.removeNth (fun j => ((0 : ℝ), v j)) = fun j => (0, (i.removeNth v) j) := rfl
  simp only [hm, ← ql, ← qt]
  have hh := ((ContinuousAlternatingMap.apply ℝ E ℝ v).comp q2).hasFDerivAt.comp
    (t, x) ha.hasFDerivAt
  rw [show fderiv ℝ (fun z => q2 (a z) v) (t, x) = _ from hh.fderiv]
  change _ = (q2 (fderiv ℝ a (t, x) (1, 0))) v + _ + _
  
  have he (i : Fin (n+1)) :
      fderiv ℝ (fun z => q1 (a z) (i.removeNth v)) (t, x) (0, v i) =
      fderiv ℝ (fun y => q1 (a (t, y)) (i.removeNth v)) x (v i) := by
    let L := (ContinuousAlternatingMap.apply ℝ E ℝ (i.removeNth v)).comp q1
    have h₁ := L.hasFDerivAt.comp (t, x) ha.hasFDerivAt
    have h₂ := L.hasFDerivAt.comp x hd
    rw [show fderiv ℝ (fun z => q1 (a z) (i.removeNth v)) (t, x) = _ from h₁.fderiv,
      show fderiv ℝ (fun y => q1 (a (t, y)) (i.removeNth v)) x = _ from h₂.fderiv]
    rfl
  simp only [he, Finset.sum_neg_distrib]
  abel

private lemma qI [ProperSpace E] {n : ℕ}
    {a : ℝ × E → Alt E n} (ha : ContDiff ℝ ∞ a) (x : E) :
    extDeriv (q7 a) x = ∫ t in (0 : ℝ)..1, extDeriv (fun y => a (t,y)) x := by
  have h := (qe (ha.of_le (by simp)) x).fderiv
  change alternatizeUncurryFinCLM ℝ E ℝ (fderiv ℝ (q7 a) x) = _
  rw [h]
  unfold q7
  let L := alternatizeUncurryFinCLM (n := n) ℝ E ℝ
  have hi : IntervalIntegrable (fun t => dx a (t,x)) volume 0 1 :=
    ((qz (n := 0) (ha.of_le (by simp))).continuous.comp
      (continuous_id.prodMk continuous_const)).intervalIntegrable 0 1
  calc
    _ = ∫ t in (0 : ℝ)..1, L (dx a (t,x)) := (L.intervalIntegral_comp_comm hi).symm
    _ = _ := by
      apply intervalIntegral.integral_congr
      intro t _
      change _ = L (fderiv ℝ (fun y => a (t,y)) x)
      rw [(qc (ha.differentiable (by simp) (t,x))).fderiv]

private lemma qJ [ProperSpace E] {n : ℕ} {a : ℝ × E → Alt (ℝ × E) (n+1)}
    (ha : ContDiff ℝ ∞ a) (x : E) (hc : ∀ t ∈ Icc (0 : ℝ) 1, extDeriv a (t, x) = 0) :
    extDeriv (q7 (fun z => q1 (a z))) x = q2 (a (1, x)) - q2 (a (0, x)) := by
  have hv : ContDiff ℝ ∞ (fun z => q1 (a z)) := (q1 (E := E) (n := n)).contDiff.comp ha
  rw [qI hv]
  have heq : ∀ t ∈ [[(0 : ℝ), 1]], extDeriv (fun y => q1 (a (t,y))) x =
      q2 (fderiv ℝ a (t,x) (1,0)) := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    simpa [hc t ht] using (qO (ha.differentiable (by simp) (t,x))).symm
  rw [intervalIntegral.integral_congr heq]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => q2 (a (t,x)))
  · intro t _
    have ht : HasFDerivAt (fun s : ℝ => (s, x))
        (ContinuousLinearMap.inl ℝ ℝ E) t :=
      (hasFDerivAt_id t).prodMk (hasFDerivAt_const x t)
    exact (q2.hasFDerivAt.comp t
      ((ha.differentiable (by simp) (t,x)).hasFDerivAt.comp t ht)).hasDerivAt
  · have h : Continuous fun t : ℝ => fderiv ℝ a (t,x) :=
      (ha.continuous_fderiv (by simp)).comp (continuous_id.prodMk continuous_const)
    exact (q2.continuous.comp (h.clm_apply continuous_const)).intervalIntegrable 0 1

private lemma qZ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (n : ℕ) :
    FiniteDimensional ℝ (ContinuousMultilinearMap ℝ (fun _ : Fin n => E) ℝ) := by
  induction n with
  | zero =>
    exact (continuousMultilinearCurryFin0 ℝ E ℝ).toLinearEquiv.symm.finiteDimensional
  | succ n ih =>
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) => E) ℝ).toLinearEquiv.symm.finiteDimensional

private lemma qR {D E F : Type}
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : ℕ} {a : D → Alt F n} {g : D → E →L[ℝ] F}
    (ha : ContDiff ℝ ∞ a) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun p => (a p).compContinuousLinearMap (g p)) := by
  let := qZ (E := E) n
  let I := toContinuousMultilinearMapLI (𝕜 := ℝ) (E := E) (F := ℝ) (ι := Fin n)
  obtain ⟨L, hL⟩ := ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional
    (f := I.toContinuousLinearMap) I.injective
  have hcomp : AnalyticOnNhd ℝ (fun (p : (Fin n → E →L[ℝ] F) ×
      ContinuousMultilinearMap ℝ (fun _ : Fin n => F) ℝ) =>
        p.2.compContinuousLinearMap p.1) univ :=
    ContinuousMultilinearMap.analyticOnNhd_uncurry_compContinuousLinearMap
  have ha' : ContDiff ℝ ∞ (fun p => toContinuousMultilinearMapCLM ℝ (a p)) := by
    let J := toContinuousMultilinearMapLI (𝕜 := ℝ) (E := F) (F := ℝ) (ι := Fin n)
    change ContDiff ℝ ∞ (⇑J ∘ a)
    exact J.contDiff.comp ha
  have ht : ContDiff ℝ ∞ (fun p => (fun _ : Fin n => g p,
      toContinuousMultilinearMapCLM ℝ (a p))) :=
    (contDiff_pi.mpr (fun _ => hg)).prodMk ha'
  convert L.contDiff.comp ((hcomp.contDiff).comp ht) using 1
  funext p
  exact (hL ((a p).compContinuousLinearMap (g p))).symm

end OMA.MO67861

namespace OMA.MO67861
open OMA.S_mo_67861

private lemma qP {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun z : ℝ × E => (z.1, f z.2)) :=
  contDiff_fst.prodMk (hf.comp contDiff_snd)

private lemma qA {D E F : Type}
    [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : ℕ} {f : D → E} {g : E → F} {x : D}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g (f x))
    (a : F → Alt F n) :
    pull f (pull g a) x = pull (g ∘ f) a x := by
  simp only [pull, fderiv_comp x hg hf]
  ext v
  rfl

private lemma qW {D E : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {f g : D → E} {x : D} (h : f =ᶠ[𝓝 x] g) (a : E → Alt E n) :
    pull f a x = pull g a x := by
  simp only [pull, h.self_of_nhds, h.fderiv_eq (𝕜 := ℝ)]

private lemma z5 {D E : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (f : D → E) (a b : E → Alt E n) (x : D) :
    pull f (a + b) x = pull f a x + pull f b x :=
  (compContinuousLinearMapCLM (fderiv ℝ f x)).map_add (a (f x)) (b (f x))

private lemma qn {D E : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [FiniteDimensional ℝ D] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {f : D → E} {a : E → Alt E n}
    (hf : ContDiff ℝ ∞ f) (ha : ContDiff ℝ ∞ a) : ContDiff ℝ ∞ (pull f a) :=
  qR (ha.comp hf) (hf.fderiv_right (by simp))

private noncomputable def qk {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f g : E → E) (z : ℝ × E) : E :=
  q0 z.1 (f z.2) (g z.2)

private lemma qh {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → E} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (qk f g) := by
  unfold qk q0
  exact ((contDiff_const.sub contDiff_fst).smul (hf.comp contDiff_snd)).add
    (contDiff_fst.smul (hg.comp contDiff_snd))

private lemma qx {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {H : ℝ × E → E} {t : ℝ} {x : E}
    (hH : DifferentiableAt ℝ H (t,x)) (a : E → Alt E n) :
    q2 (pull H a (t,x)) = pull (fun y => H (t,y)) a x := by
  unfold pull
  rw [(qc hH).fderiv]
  ext v
  rfl

private noncomputable def q3 {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    (f g : E → E) (w : E → Alt E (n+1)) : E → Alt E n :=
  q7 (fun z => q1 (pull (qk f g) w z))

private lemma qg {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {n : ℕ} {f g : E → E} {w : E → Alt E (n+1)}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hw : ContDiff ℝ ∞ w) :
    ContDiff ℝ ∞ (q3 f g w) :=
  qN ((q1 (E := E) (n := n)).contDiff.comp
    (qn (qh hf hg) hw))

private lemma qi {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {n : ℕ} {f g : E → E} {w : E → Alt E (n+1)} {x : E}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hw : ContDiff ℝ ∞ w)
    (hc : ∀ t ∈ Icc (0 : ℝ) 1, extDeriv w (qk f g (t,x)) = 0) :
    extDeriv (q3 f g w) x = pull g w x - pull f w x := by
  have hH := qh hf hg
  have hclosed t (ht : t ∈ Icc (0 : ℝ) 1) :
      extDeriv (pull (qk f g) w) (t,x) = 0 := by
    unfold pull
    rw [extDeriv_pullback (hw.differentiable (by simp) _) (hH.contDiffAt (x := (t,x)))
      (by
        rw [minSmoothness_of_isRCLikeNormedField]
        exact WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))]
    rw [hc t ht]
    exact map_zero (compContinuousLinearMapCLM _)
  unfold q3
  rw [qJ (qn hH hw) x hclosed, qx
    (hH.differentiable (by simp) _), qx (hH.differentiable (by simp) _)]
  simp only [qk, q0, sub_self, zero_smul, one_smul, zero_add, sub_zero, add_zero]

private lemma qG {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {f : E → E} {t : ℝ} {x : E} (hf : DifferentiableAt ℝ f x)
    (a : ℝ × E → Alt (ℝ × E) (n+1)) :
    q1 (pull (fun z : ℝ × E => (z.1, f z.2)) a (t, x)) =
      pull f (fun y => q1 (a (t,y))) x := by
  have hder : HasFDerivAt (fun z : ℝ × E => (z.1, f z.2))
      ((ContinuousLinearMap.id ℝ ℝ).prodMap (fderiv ℝ f x)) (t,x) := by
    exact (hasFDerivAt_fst (p := (t,x))).prodMk
      (hf.hasFDerivAt.comp (t,x) (hasFDerivAt_snd (p := (t,x))))
  ext v
  simp only [ql, pull, hder.fderiv, compContinuousLinearMap_apply, Function.comp_def]
  congr 1
  funext i
  refine Fin.cases ?_ (fun _ => ?_) i <;> simp

private lemma qs {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {a : ℝ × E → Alt (ℝ × E) (n+1)} {f : E → E}
    (ha : Continuous a) (hf : Differentiable ℝ f) (x : E)
    (he : ∀ t ∈ Icc (0 : ℝ) 1, a (t,x) = pull (fun z : ℝ × E => (z.1, f z.2)) a (t,x)) :
    q7 (fun z => q1 (a z)) x =
      pull f (q7 (fun z => q1 (a z))) x := by
  unfold q7 pull
  let L := compContinuousLinearMapCLM (ι := Fin n) (F := ℝ) (fderiv ℝ f x)
  have hi : IntervalIntegrable (fun t => q1 (a (t, f x))) volume 0 1 :=
    ((q1 (E := E) (n := n)).continuous.comp
      (ha.comp (continuous_id.prodMk continuous_const))).intervalIntegrable 0 1
  calc
    _ = ∫ t in (0 : ℝ)..1, L (q1 (a (t, f x))) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le zero_le_one] at ht
      change q1 (a (t,x)) = _
      rw [he t ht, qG (hf x) a]
      rfl
    _ = _ := L.intervalIntegral_comp_comm hi

variable {k n : ℕ}

private lemma qv {w : Form k n} (hw : ConstantTowardsBoundary w)
    {q : Model k} (hq : q ∈ simplex k) {s : Finset (Fin (k+1))}
    (hqs : faceSupport q ⊆ s) :
    w =ᶠ[𝓝[simplex k] q] pull (faceProj s) w := by
  have hs : s.Nonempty := (q6 hq).mono hqs
  have hfix : faceProj s q = q := by
    apply qH hs
    intro i hi
    exact le_antisymm (le_of_not_gt (fun h => hi (hqs (q9.mpr h))))
      (q4.mp hq i)
  have hP : Tendsto (faceProj s) (𝓝[simplex k] q) (𝓝[simplex k] q) := by
    have h : ContinuousWithinAt (faceProj s) (simplex k) q :=
      (qd s).continuous.continuousWithinAt
    simpa only [hfix] using h.tendsto_nhdsWithin (fun _ hx => qr hs hx)
  have ht := (hw q hq).comp_tendsto hP
  filter_upwards [hw q hq, ht] with x hx hx'
  have hd (r : Finset (Fin (k+1))) : Differentiable ℝ (faceProj r) :=
    (qd r).differentiable (by simp)
  have hcomp : faceProj (faceSupport q) ∘ faceProj s = faceProj (faceSupport q) :=
    funext (z2 (q6 hq) hqs)
  calc
    w x = pull (faceProj (faceSupport q)) w x := hx
    _ = pull (faceProj (faceSupport q) ∘ faceProj s) w x := by rw [hcomp]
    _ = pull (faceProj s) (pull (faceProj (faceSupport q)) w) x :=
      (qA (hd s x) (hd _ _) w).symm
    _ = pull (faceProj s) w x := by
      exact congrArg (fun a => a.compContinuousLinearMap (fderiv ℝ (faceProj s) x)) hx'.symm

private lemma qQ {a b : Form k n} (ha : ConstantTowardsBoundary a)
    (h : EqOn a b (simplex k)) : ConstantTowardsBoundary b := by
  intro p hp
  filter_upwards [ha p hp, eventually_mem_nhdsWithin] with x hx hx'
  have hm := qr (q6 hp) hx'
  calc
    b x = a x := (h hx').symm
    _ = pull (faceProj (faceSupport p)) a x := hx
    _ = pull (faceProj (faceSupport p)) b x := by
      unfold pull
      rw [h hm]

private lemma z3 {w : Form k n} (hw : Smooth w) :
    ∃ a : Form k n, ContDiff ℝ ∞ a ∧ ∀ x ∈ simplex k, a =ᶠ[𝓝 x] w := by
  obtain ⟨U, hU, hSU, hwU⟩ := hw
  obtain ⟨f, hfU, hfs, hf01⟩ := hU.exists_contDiff_support_eq (n := (⊤ : ℕ∞))
  obtain ⟨p, hp, hmin⟩ := (qT k).exists_isMinOn
    ⟨0, qo⟩ hfs.continuous.continuousOn
  have hfp : 0 < f p := by
    have hs : p ∈ Function.support f := hfU.symm ▸ hSU hp
    exact lt_of_le_of_ne (hf01 (mem_range_self p)).1 (Ne.symm hs)
  let g : Model k → ℝ := fun x => Real.smoothTransition (3 / f p * f x - 1)
  have hgs : ContDiff ℝ ∞ g :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul hfs).sub contDiff_const)
  refine ⟨fun x => g x • w x, contDiff_iff_contDiffAt.mpr ?_, ?_⟩
  · intro x
    by_cases hx : x ∈ U
    · exact hgs.contDiffAt.smul (hwU.contDiffAt (hU.mem_nhds hx))
    · have hf0 : f x = 0 := Function.notMem_support.mp (by rwa [hfU])
      have ht : ∀ᶠ y in 𝓝 x, 3 / f p * f y - 1 < 0 := by
        have h : Continuous (fun y => 3 / f p * f y - 1) :=
          (continuous_const.mul hfs.continuous).sub continuous_const
        exact h.continuousAt.eventually_lt continuousAt_const (by simp [hf0])
      have he : (fun y => g y • w y) =ᶠ[𝓝 x] (fun _ => 0) := by
        filter_upwards [ht] with y hy
        simp [g, Real.smoothTransition.zero_of_nonpos hy.le]
      exact contDiffAt_const.congr_of_eventuallyEq he
  · intro x hx
    have hh : 1 < 3 / f p * f x - 1 := by
      have hm : f p ≤ f x := hmin hx
      have he : 3 / f p * f p = 3 := div_mul_cancel₀ _ hfp.ne'
      nlinarith [mul_le_mul_of_nonneg_left hm (show 0 ≤ 3 / f p by positivity)]
    have ht : ∀ᶠ y in 𝓝 x, 1 < 3 / f p * f y - 1 := by
      have h : Continuous (fun y => 3 / f p * f y - 1) :=
        (continuous_const.mul hfs.continuous).sub continuous_const
      exact continuousAt_const.eventually_lt h.continuousAt hh
    filter_upwards [ht] with y hy
    simp [g, Real.smoothTransition.one_of_one_le hy.le]

private lemma qS {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : E) (w : E → Alt E (n+1)) (x : E) : pull (fun _ : E => c) w x = 0 := by
  ext v
  unfold pull
  rw [fderiv_fun_const]
  change (w c) (fun _ => 0) = 0
  exact (w c).map_coord_zero 0 rfl

private lemma qX (w : Form k (n+1)) (hw : ContDiff ℝ ∞ w) :
    ConstantTowardsBoundary (q3 (fun _ => 0) q5 w) := by
  intro p hp
  let s := faceSupport p
  let P := faceProj s
  let Q : ℝ × Model k → ℝ × Model k := fun z => (z.1, P z.2)
  let H : ℝ × Model k → Model k := qk (fun _ => 0) q5
  have hHd := qh (f := fun _ : Model k => 0) contDiff_const qa
  have hQd := qP (qd s)
  have he' : ∀ᶠ x in 𝓝 p, ∀ t : ℝ, H ∘ Q =ᶠ[𝓝 (t,x)] H := by
    filter_upwards [eventually_eventually_nhds.mpr (qm hp)] with x hx
    intro t
    have hh := (continuous_snd.continuousAt (x := (t,x))).tendsto.eventually hx
    filter_upwards [hh] with z hz
    change q0 z.1 0 (q5 (P z.2)) = q0 z.1 0 (q5 z.2)
    rw [hz.1]
  filter_upwards [he'.filter_mono nhdsWithin_le_nhds] with x hx
  apply qs (qn hHd hw).continuous
    ((qd s).differentiable (by simp))
  intro t _
  rw [show (fun z : ℝ × Model k => (z.1, faceProj (faceSupport p) z.2)) = Q from rfl,
    qA (hQd.differentiable (by simp) _) (hHd.differentiable (by simp) _) w]
  exact (qW (hx t) w).symm

private lemma qV {w : Form k (n+1)} (hw : ContDiff ℝ ∞ w)
    (hctb : ConstantTowardsBoundary w) :
    ConstantTowardsBoundary (q3 q5 id w) := by
  intro p hp
  let s := faceSupport p
  let P := faceProj s
  let Q : ℝ × Model k → ℝ × Model k := fun z => (z.1, P z.2)
  let H : ℝ × Model k → Model k := qk q5 id
  have hPs : ContDiff ℝ ∞ P := qd s
  have hHd : ContDiff ℝ ∞ H := qh qa contDiff_id
  have hQd : ContDiff ℝ ∞ Q := qP hPs
  have hmem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {x : Model k} (hx : x ∈ simplex k) :
      H (t,x) ∈ simplex k := qf ht (qy x) hx
  have hcomm : ∀ᶠ x in 𝓝 p, ∀ t : ℝ, P ∘ H =ᶠ[𝓝 (t,x)] H ∘ Q := by
    filter_upwards [eventually_eventually_nhds.mpr (qm hp)] with x hx
    intro t
    have hh := (continuous_snd.continuousAt (x := (t,x))).tendsto.eventually hx
    filter_upwards [hh] with z hz
    change faceProj (faceSupport p) (q0 z.1 (q5 z.2) z.2) =
      q0 z.1 (q5 (faceProj (faceSupport p) z.2))
        (faceProj (faceSupport p) z.2)
    rw [qM, hz.1, hz.2]
  have hfix : ∀ t : ℝ, P (H (t,p)) = H (t,p) := by
    intro t
    change faceProj (faceSupport p) (q0 t (q5 p) p) = _
    have hp' := (qm hp).self_of_nhds
    rw [qM, hp'.2, qD hp]
    rfl
  have htrack : ∀ᶠ x in 𝓝 p, ∀ t ∈ Icc (0 : ℝ) 1,
      x ∈ simplex k → w (H (t,x)) = pull P w (H (t,x)) := by
    have htube : ∀ᶠ x in 𝓝 p, ∀ t ∈ Icc (0 : ℝ) 1,
        t ∈ Icc (0 : ℝ) 1 → x ∈ simplex k → w (H (t,x)) = pull P w (H (t,x)) := by
      apply (isCompact_Icc (α := ℝ)).eventually_forall_of_forall_eventually
      intro t ht
      have hs : (faceSupport (H (t,p))) ⊆ s := by
        intro i hi
        by_contra hn
        have hz : coord (H (t,p)) i = 0 := by
          have hh := congrArg (fun y => coord y i) (hfix t)
          rw [qw (q6 hp)] at hh
          simpa [show i ∉ faceSupport p from hn] using hh.symm
        exact (q9.mp hi).ne' hz
      have he := eventually_nhdsWithin_iff.mp (qv hctb (hmem ht hp) hs)
      have hcont : Continuous (fun z : Model k × ℝ => H (z.2,z.1)) :=
        hHd.continuous.comp (continuous_snd.prodMk continuous_fst)
      filter_upwards [hcont.continuousAt.tendsto.eventually he] with z hz
      exact fun ht hx => hz (hmem ht hx)
    exact htube.mono fun x hx t ht => hx t ht ht
  filter_upwards [hcomm.filter_mono nhdsWithin_le_nhds, htrack.filter_mono nhdsWithin_le_nhds,
    eventually_mem_nhdsWithin] with x hx hx' hxD
  apply qs (qn hHd hw).continuous (hPs.differentiable (by simp))
  intro t ht
  have h1 : pull H w (t,x) = pull H (pull P w) (t,x) :=
    congrArg (fun a => a.compContinuousLinearMap (fderiv ℝ H (t,x))) (hx' t ht hxD)
  calc
    pull H w (t,x) = pull H (pull P w) (t,x) := h1
    _ = pull (P ∘ H) w (t,x) :=
      qA (hHd.differentiable (by simp) _) (hPs.differentiable (by simp) _) w
    _ = pull (H ∘ Q) w (t,x) := qW (hx t) w
    _ = pull Q (pull H w) (t,x) :=
      (qA (hQd.differentiable (by simp) _) (hHd.differentiable (by simp) _) w).symm

private lemma z1 {a b : Form k n} (ha : ConstantTowardsBoundary a)
    (hb : ConstantTowardsBoundary b) : ConstantTowardsBoundary (a + b) := by
  intro p hp
  filter_upwards [ha p hp, hb p hp] with x hax hbx
  rw [z5, Pi.add_apply, hax, hbx]

private lemma solve {w : Form k (n+1)} (hs : Smooth w)
    (hc : ConstantTowardsBoundary w) (hd : ∀ x ∈ simplex k, extDeriv w x = 0) :
    ∃ a : Form k n, Smooth a ∧ ConstantTowardsBoundary a ∧
      ∀ x ∈ simplex k, extDeriv a x = w x := by
  obtain ⟨b, hb, he⟩ := z3 hs
  have hcb := qQ hc (fun x hx => (he x hx).self_of_nhds.symm)
  have hdb : ∀ x ∈ simplex k, extDeriv b x = 0 := fun x hx =>
    (he x hx).extDeriv_eq.trans (hd x hx)
  let a₀ : Form k n := q3 (fun _ => 0) q5 b
  let a₁ : Form k n := q3 q5 id b
  have hs₀ : ContDiff ℝ ∞ a₀ := qg contDiff_const qa hb
  have hs₁ : ContDiff ℝ ∞ a₁ := qg qa contDiff_id hb
  refine ⟨a₀ + a₁, ⟨univ, isOpen_univ, subset_univ _, (hs₀.add hs₁).contDiffOn⟩,
    z1 (qX b hb) (qV hb hcb), ?_⟩
  intro x hx
  have h0 : extDeriv a₀ x = pull q5 b x := by
    rw [qi contDiff_const qa hb
      (fun t ht => hdb _ (qf ht qo (qy x))),
      qS, sub_zero]
  have h1 : extDeriv a₁ x = b x - pull q5 b x := by
    rw [qi qa contDiff_id hb
      (fun t ht => hdb _ (qf ht (qy x) hx))]
    have hid : pull id b x = b x := by
      ext v
      change (b x).compContinuousLinearMap (fderiv ℝ id x) v = _
      rw [(hasFDerivAt_id x).fderiv]
      rfl
    rw [hid]
  rw [extDeriv_add (hs₀.differentiable (by simp) x) (hs₁.differentiable (by simp) x),
    h0, h1, ← (he x hx).self_of_nhds]
  abel

end OMA.MO67861

theorem OMA.solution : type_of% @OMA.S_mo_67861.main := by
  intro k n w hs hc hd
  exact OMA.MO67861.solve hs hc hd
