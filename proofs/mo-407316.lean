import OMAStatements.S_mo_407316

namespace S
open MeasureTheory Set OMA.S_mo_407316

variable {V : Type} [Fintype V] [DecidableEq V]

instance : IsProbabilityMeasure intervalMeasure := ⟨by simp [intervalMeasure, Real.volume_Icc]⟩

lemma ib {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ] {f : α → ℝ} {M : ℝ}
    (hf : Measurable f) (h : ∀ x, |f x| ≤ M) : Integrable f μ :=
  .of_bound hf.aestronglyMeasurable M (.of_forall fun x => (h x : ‖f x‖ ≤ M))

lemma nb {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ] {f : α → ℝ} {c : ℝ}
    (h : ∀ x, |f x| ≤ c) : |∫ x, f x ∂μ| ≤ c := by
  simpa using norm_integral_le_of_norm_le_const (f := f) (μ := μ) (.of_forall h)

lemma mb {a b c d : ℝ} (ha : |a| ≤ c) (hb : |b| ≤ d) : |a * b| ≤ c * d := by
  rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

lemma mb1 {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a * b| ≤ 1 := (mb ha hb).trans_eq (one_mul 1)

lemma d2 {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a - b| ≤ 2 :=
  (abs_sub _ _).trans (by linarith)

lemma bp {ι : Type*} (s : Finset ι) (f : ι → ℝ) (h : ∀ i ∈ s, |f i| ≤ 1) : |∏ i ∈ s, f i| ≤ 1 := by
  rw [Finset.abs_prod]; exact Finset.prod_le_one (fun _ _ => abs_nonneg _) h

lemma ae (K : Kernel) (z : V → ℝ) (e : Sym2 V) : |edgeFactor K z e| ≤ 1 := by
  induction e using Sym2.ind with | _ u v => exact K.abs_value_le_one _

lemma bP (K : Kernel) (z : V → ℝ) (s : Finset (Sym2 V)) : |∏ e ∈ s, edgeFactor K z e| ≤ 1 :=
  bp _ _ fun e _ => ae K z e

lemma bB (b : V → ℝ → ℝ) (hb : ∀ v a, |b v a| ≤ 1) (z : V → ℝ) : |∏ v, b v (z v)| ≤ 1 :=
  bp _ _ fun v _ => hb v _

lemma me (K : Kernel) (e : Sym2 V) : Measurable fun z : V → ℝ => edgeFactor K z e := by
  induction e using Sym2.ind with
  | _ u v => exact K.measurable_value.comp ((measurable_pi_apply u).prodMk (measurable_pi_apply v))

lemma mP (K : Kernel) (s : Finset (Sym2 V)) : Measurable fun z : V → ℝ => ∏ e ∈ s, edgeFactor K z e :=
  Finset.measurable_prod _ fun e _ => me K e

lemma mB {b : V → ℝ → ℝ} (hb : ∀ v, Measurable (b v)) : Measurable fun z : V → ℝ => ∏ v, b v (z v) :=
  Finset.measurable_prod _ fun v _ => (hb v).comp (measurable_pi_apply v)

lemma m1 (U W : Kernel) {b : V → ℝ → ℝ} (hb : ∀ v, Measurable (b v)) (e : Sym2 V)
    (s t : Finset (Sym2 V)) : Measurable fun z : V → ℝ => (∏ v, b v (z v)) *
      (edgeFactor U z e - edgeFactor W z e) * (∏ e ∈ s, edgeFactor U z e) * ∏ e ∈ t, edgeFactor W z e :=
  (((mB hb).mul ((me U e).sub (me W e))).mul (mP U s)).mul (mP W t)

lemma g1 (U W : Kernel) {b : V → ℝ → ℝ} (hb : ∀ v a, |b v a| ≤ 1) (e : Sym2 V)
    (s t : Finset (Sym2 V)) (z : V → ℝ) : |(∏ v, b v (z v)) *
      (edgeFactor U z e - edgeFactor W z e) * (∏ e ∈ s, edgeFactor U z e) * ∏ e ∈ t, edgeFactor W z e| ≤ 2 :=
  (mb (mb (mb (bB b hb z) (d2 (ae U z e) (ae W z e))) (bP U z s)) (bP W z t)).trans_eq (by norm_num)

lemma ec (K : Kernel) {z₁ z₂ : V → ℝ} {e : Sym2 V} (h : ∀ w ∈ e, z₁ w = z₂ w) :
    edgeFactor K z₁ e = edgeFactor K z₂ e := by
  induction e using Sym2.ind with
  | _ u v => simp [edgeFactor, h u (Sym2.mem_mk_left u v), h v (Sym2.mem_mk_right u v)]

lemma ps {u v : V} (hne : u ≠ v) (f : V → ℝ) :
    ∏ w, f w = f u * f v * ∏ w : {w // ¬ (w = u ∨ w = v)}, f w.1 := by
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun w => w = u ∨ w = v) f,
    ← Finset.prod_subtype {u, v} (p := fun w => w = u ∨ w = v) (by simp) f, Finset.prod_pair hne]

def pt (u v : V) (a b : ℝ) (y : {w // ¬ (w = u ∨ w = v)} → ℝ) (w : V) : ℝ :=
  if h1 : w = u then a else if h2 : w = v then b else y ⟨w, fun h => h.elim h1 h2⟩

lemma pt3 {u v : V} (hne : u ≠ v) (a b : ℝ) (y : {w // ¬ (w = u ∨ w = v)} → ℝ) :
    pt u v a b y u = a ∧ pt u v a b y v = b ∧ ∀ w : {w // ¬ (w = u ∨ w = v)}, pt u v a b y w.1 = y w :=
  ⟨by simp [pt], by simp [pt, hne.symm], fun w => by simp [pt, not_or.1 w.2]⟩

lemma ml (u v : V) (b : ℝ) (y : {w // ¬ (w = u ∨ w = v)} → ℝ) : Measurable fun a => pt u v a b y :=
  measurable_pi_lambda _ fun w => by dsimp [pt]; split_ifs <;> fun_prop

lemma mr (u v : V) (a : ℝ) (y : {w // ¬ (w = u ∨ w = v)} → ℝ) : Measurable fun b => pt u v a b y :=
  measurable_pi_lambda _ fun w => by dsimp [pt]; split_ifs <;> fun_prop

lemma sp (K : Kernel) {u v : V} (hne : u ≠ v) (s : Finset (Sym2 V)) (hs : ∀ e ∈ s, e ≠ s(u, v))
    (a b : ℝ) (y : {w // ¬ (w = u ∨ w = v)} → ℝ) : ∏ e ∈ s, edgeFactor K (pt u v a b y) e =
      (∏ e ∈ s.filter (v ∈ ·), edgeFactor K (pt u v 0 b y) e) *
        ∏ e ∈ s.filter (v ∉ ·), edgeFactor K (pt u v a 0 y) e := by
  rw [← Finset.prod_filter_mul_prod_filter_not s (v ∈ ·)]
  congr 1
  · refine Finset.prod_congr rfl fun e he => ec K fun w hw => ?_
    have hu := fun h => (Sym2.mem_and_mem_iff hne).1 ⟨h, (Finset.mem_filter.1 he).2⟩
    simp [pt, show w ≠ u from fun h => hs e (Finset.mem_filter.1 he).1 (hu (h ▸ hw))]
  · refine Finset.prod_congr rfl fun e he => ec K fun w hw => ?_
    simp [pt, show w ≠ v from fun h => (Finset.mem_filter.1 he).2 (h ▸ hw)]

lemma ii {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) :
    ∫ t, (Iic y).indicator (fun _ => (1 : ℝ)) t ∂intervalMeasure = y := by
  rw [integral_indicator measurableSet_Iic, setIntegral_const, smul_eq_mul, mul_one]
  simp only [Measure.real, intervalMeasure, Measure.restrict_apply measurableSet_Iic]
  rw [show Iic y ∩ Icc (0 : ℝ) 1 = Icc 0 y by ext; simp; grind, Real.volume_Icc, sub_zero,
    ENNReal.toReal_ofReal h0]

lemma bu {D : ℝ × ℝ → ℝ} {c : ℝ} (hr : rectBound D c) (hD : Measurable D) (hb : ∀ z, |D z| ≤ 2)
    {p q : ℝ → ℝ} (hp : Measurable p) (hq : Measurable q)
    (hp1 : ∀ a, 0 ≤ p a ∧ p a ≤ 1) (hq1 : ∀ b, 0 ≤ q b ∧ q b ≤ 1) :
    |∫ z, p z.1 * q z.2 * D z ∂(intervalMeasure.prod intervalMeasure)| ≤ c := by
  set μ := intervalMeasure.prod intervalMeasure
  let A : Set ((ℝ × ℝ) × (ℝ × ℝ)) := {x | x.2.1 ≤ p x.1.1} ∩ {x | x.2.2 ≤ q x.1.2}
  have hA : MeasurableSet A :=
    (measurableSet_le (by fun_prop) (by fun_prop)).inter (measurableSet_le (by fun_prop) (by fun_prop))
  let F : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := A.indicator fun x => D x.1
  have hi : Integrable F (μ.prod μ) := ib (M := 2) ((hD.comp measurable_fst).indicator hA) fun x => by
    by_cases hx : x ∈ A <;> simp [F, hx, hb]
  have hl : ∀ z : ℝ × ℝ, ∫ ts, F (z, ts) ∂μ = p z.1 * q z.2 * D z := fun z => by
    have : (fun ts : ℝ × ℝ => F (z, ts)) = fun ts => ((Iic (p z.1)).indicator (fun _ => (1 : ℝ)) ts.1 *
        (Iic (q z.2)).indicator (fun _ => (1 : ℝ)) ts.2) * D z := by
      ext ts
      by_cases h1 : ts.1 ≤ p z.1 <;> by_cases h2 : ts.2 ≤ q z.2 <;>
        simp [F, A, h1, h2, Set.indicator]
    rw [this, integral_mul_const, integral_prod_mul, ii (hp1 _).1 (hp1 _).2, ii (hq1 _).1 (hq1 _).2]
  have hr' : ∀ ts : ℝ × ℝ, |∫ z, F (z, ts) ∂μ| ≤ c := fun ts => by
    have hS : MeasurableSet {a | ts.1 ≤ p a} := measurableSet_le measurable_const hp
    have hT : MeasurableSet {b | ts.2 ≤ q b} := measurableSet_le measurable_const hq
    have : (fun z : ℝ × ℝ => F (z, ts)) = ({a | ts.1 ≤ p a} ×ˢ {b | ts.2 ≤ q b}).indicator D := rfl
    rw [this, integral_indicator (hS.prod hT)]
    exact hr _ _ hS hT
  have := integral_prod F hi
  rw [integral_prod_symm F hi] at this
  simp only [hl] at this
  rw [← this]
  exact nb hr'

lemma pm {f : ℝ → ℝ} (hf : Measurable f) (hb : ∀ a, |f a| ≤ 1) {s : ℝ} (hs : |s| ≤ 1) :
    Measurable (fun a => max (s * f a) 0) ∧ ∀ a, 0 ≤ max (s * f a) 0 ∧ max (s * f a) 0 ≤ 1 :=
  ⟨(hf.const_mul s).max measurable_const, fun a => ⟨le_max_right _ _,
    max_le ((le_abs_self _).trans (mb1 hs (hb a))) zero_le_one⟩⟩

lemma ee (x : ℝ) : x = max (1 * x) 0 - max (-1 * x) 0 := by
  rcases le_total 0 x with h | h <;> simp [h]

def PP (f g : ℝ → ℝ) (D : ℝ × ℝ → ℝ) (s t : ℝ) (z : ℝ × ℝ) : ℝ :=
  max (s * f z.1) 0 * max (t * g z.2) 0 * D z

lemma br {D : ℝ × ℝ → ℝ} {c : ℝ} (hr : rectBound D c) (hD : Measurable D) (hb : ∀ z, |D z| ≤ 2)
    {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g) (hfb : ∀ a, |f a| ≤ 1)
    (hgb : ∀ b, |g b| ≤ 1) :
    |∫ z, f z.1 * g z.2 * D z ∂(intervalMeasure.prod intervalMeasure)| ≤ 4 * c := by
  have k : ∀ s t : ℝ, |s| ≤ 1 → |t| ≤ 1 →
      Integrable (PP f g D s t) (intervalMeasure.prod intervalMeasure) ∧
      |∫ z, PP f g D s t z ∂(intervalMeasure.prod intervalMeasure)| ≤ c := fun s t hs ht => by
    obtain ⟨a1, a2⟩ := pm hf hfb hs
    obtain ⟨b1, b2⟩ := pm hg hgb ht
    exact ⟨ib (M := 2) (((a1.comp measurable_fst).mul (b1.comp measurable_snd)).mul hD) fun z =>
      (mb (mb (abs_of_nonneg (a2 _).1 ▸ (a2 z.1).2) (abs_of_nonneg (b2 _).1 ▸ (b2 z.2).2)) (hb z)).trans_eq
        (by norm_num), bu hr hD hb a1 b1 a2 b2⟩
  have n1 : |(1 : ℝ)| ≤ 1 := by norm_num
  have n2 : |(-1 : ℝ)| ≤ 1 := by norm_num
  have e : ∀ z : ℝ × ℝ, f z.1 * g z.2 * D z = PP f g D 1 1 z - PP f g D 1 (-1) z -
      PP f g D (-1) 1 z + PP f g D (-1) (-1) z := fun z => by
    unfold PP
    conv_lhs => rw [ee (f z.1), ee (g z.2)]
    ring
  obtain ⟨i1, b1⟩ := k 1 1 n1 n1
  obtain ⟨i2, b2⟩ := k 1 (-1) n1 n2
  obtain ⟨i3, b3⟩ := k (-1) 1 n2 n1
  obtain ⟨i4, b4⟩ := k (-1) (-1) n2 n2
  rw [show (fun z => f z.1 * g z.2 * D z) = fun z => PP f g D 1 1 z - PP f g D 1 (-1) z -
      PP f g D (-1) 1 z + PP f g D (-1) (-1) z from funext e]
  rw [integral_add (show Integrable (fun z => PP f g D 1 1 z - PP f g D 1 (-1) z - PP f g D (-1) 1 z) _ from (i1.sub i2).sub i3) i4,
    integral_sub (show Integrable (fun z => PP f g D 1 1 z - PP f g D 1 (-1) z) _ from i1.sub i2) i3, integral_sub i1 i2]
  exact (abs_add_le _ _).trans ((add_le_add ((abs_sub _ _).trans (add_le_add
    ((abs_sub _ _).trans (add_le_add b1 b2)) b3)) b4).trans_eq (by ring))

lemma se (U W : Kernel) {c : ℝ} (hr : rectBound (fun z => U.value z - W.value z) c)
    {b : V → ℝ → ℝ} (hm : ∀ v, Measurable (b v)) (hb : ∀ v a, |b v a| ≤ 1)
    (e : Sym2 V) (s t : Finset (Sym2 V)) (hd : ¬ e.IsDiag) (hs : e ∉ s) (ht : e ∉ t) :
    |∫ z : V → ℝ, (∏ v, b v (z v)) * (edgeFactor U z e - edgeFactor W z e) *
      (∏ e ∈ s, edgeFactor U z e) * (∏ e ∈ t, edgeFactor W z e)
      ∂Measure.pi (fun _ : V => intervalMeasure)| ≤ 4 * c := by
  induction e using Sym2.ind with
  | _ u v =>
  have hne : u ≠ v := fun h => hd (Sym2.mk_isDiag_iff.2 h)
  have hs' : ∀ e ∈ s, e ≠ s(u, v) := fun e he h => hs (h ▸ he)
  have ht' : ∀ e ∈ t, e ≠ s(u, v) := fun e he h => ht (h ▸ he)
  set μV : Measure (V → ℝ) := Measure.pi (fun _ : V => intervalMeasure)
  let p : V → Prop := fun w => w = u ∨ w = v
  set μ₂ : Measure (ℝ × ℝ) := intervalMeasure.prod intervalMeasure
  set μn : Measure ({w // ¬ p w} → ℝ) := Measure.pi (fun _ => intervalMeasure)
  let eI : Fin 2 ≃ {w : V // p w} :=
    { toFun := fun i => if i = 0 then ⟨u, Or.inl rfl⟩ else ⟨v, Or.inr rfl⟩
      invFun := fun w => if w.1 = u then 0 else 1
      left_inv := fun i => by fin_cases i <;> simp [hne.symm]
      right_inv := fun ⟨w, hw⟩ => by rcases hw with rfl | rfl <;> simp [hne.symm] }
  let eS : (V → ℝ) ≃ᵐ (ℝ × ℝ) × ({w // ¬ p w} → ℝ) :=
    (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : V => ℝ) p).trans
      (((MeasurableEquiv.piCongrLeft (fun _ : {w : V // p w} => ℝ) eI).symm.trans
        (MeasurableEquiv.piFinTwo (fun _ : Fin 2 => ℝ))).prodCongr (MeasurableEquiv.refl _))
  have hmp : MeasurePreserving eS μV (μ₂.prod μn) :=
    (((measurePreserving_piFinTwo (fun _ : Fin 2 => intervalMeasure)).comp
      (measurePreserving_piCongrLeft (fun _ : {w : V // p w} => intervalMeasure) eI).symm).prod
      (MeasurePreserving.id μn)).comp
      (measurePreserving_piEquivPiSubtypeProd (fun _ : V => intervalMeasure) p)
  have hk : ∀ (i : Fin 2) (ab : ℝ × ℝ) y, eS.symm (ab, y) (eI i).1 = ![ab.1, ab.2] i := fun i ab y => by
    simp [eS, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, (eI i).2,
      MeasurableEquiv.prodCongr, MeasurableEquiv.piCongrLeft]
  have hs2 : ∀ q, eS.symm q = pt u v q.1.1 q.1.2 q.2 := by
    rintro ⟨⟨a, d⟩, y⟩
    funext w
    by_cases h1 : w = u
    · subst h1; simpa [eI, pt] using hk 0 (a, d) y
    by_cases h2 : w = v
    · subst h2; simpa [eI, pt, hne.symm] using hk 1 (a, d) y
    simp [eS, pt, h1, h2, p, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd,
      MeasurableEquiv.prodCongr]
  let G : (V → ℝ) → ℝ := fun z => (∏ v, b v (z v)) * (edgeFactor U z s(u, v) - edgeFactor W z s(u, v)) *
    (∏ e ∈ s, edgeFactor U z e) * ∏ e ∈ t, edgeFactor W z e
  have hC : Integrable (fun q => G (eS.symm q)) (μ₂.prod μn) :=
    ib ((m1 U W hm _ s t).comp eS.symm.measurable) fun q => g1 U W hb _ s t _
  have hrew : ∫ z, G z ∂μV = ∫ y, ∫ ab, G (pt u v ab.1 ab.2 y) ∂μ₂ ∂μn := by
    rw [show ∫ z, G z ∂μV = ∫ q, G (eS.symm q) ∂(μ₂.prod μn) by
      simpa using hmp.integral_comp' (g := fun q => G (eS.symm q)), integral_prod_symm _ hC]
    simp only [hs2]
  rw [hrew]
  refine nb fun y => ?_
  let fy : ℝ → ℝ := fun a => b u a * (∏ w : {w // ¬ p w}, b w.1 (y w)) *
    (∏ e ∈ s.filter (v ∉ ·), edgeFactor U (pt u v a 0 y) e) * ∏ e ∈ t.filter (v ∉ ·), edgeFactor W (pt u v a 0 y) e
  let gy : ℝ → ℝ := fun d => b v d * (∏ e ∈ s.filter (v ∈ ·), edgeFactor U (pt u v 0 d y) e) *
    ∏ e ∈ t.filter (v ∈ ·), edgeFactor W (pt u v 0 d y) e
  have hf : ∀ ab : ℝ × ℝ, G (pt u v ab.1 ab.2 y) = fy ab.1 * gy ab.2 * (U.value ab - W.value ab) :=
    fun ⟨a, d⟩ => by
      obtain ⟨h1, h2, h3⟩ := pt3 hne a d y
      have he : ∀ K : Kernel, edgeFactor K (pt u v a d y) s(u, v) = K.value (a, d) := fun K => by
        simp [edgeFactor, h1, h2]
      simp only [G, fy, gy, ps hne, sp U hne s hs' , sp W hne t ht', he, h1, h2, h3]
      ring
  simp only [hf]
  exact br hr (U.measurable_value.sub W.measurable_value)
    (fun z => d2 (U.abs_value_le_one z) (W.abs_value_le_one z))
    ((((hm u).mul measurable_const).mul ((mP U _).comp (ml u v 0 y))).mul ((mP W _).comp (ml u v 0 y)))
    (((hm v).mul ((mP U _).comp (mr u v 0 y))).mul ((mP W _).comp (mr u v 0 y)))
    (fun a => mb1 (mb1 (mb1 (hb u a) (bp _ _ fun w _ => hb _ _)) (bP _ _ _)) (bP _ _ _))
    fun d => mb1 (mb1 (hb v d) (bP _ _ _)) (bP _ _ _)

lemma tb (U W : Kernel) {c : ℝ} (hr : rectBound (fun z => U.value z - W.value z) c)
    {b : V → ℝ → ℝ} (hm : ∀ v, Measurable (b v)) (hb : ∀ v a, |b v a| ≤ 1) (s : Finset (Sym2 V)) :
    ∀ t : Finset (Sym2 V), (∀ e ∈ s, ¬ e.IsDiag) → Disjoint s t →
    |∫ z : V → ℝ, (∏ v, b v (z v)) * (∏ e ∈ t, edgeFactor W z e) *
      (∏ e ∈ s, edgeFactor U z e - ∏ e ∈ s, edgeFactor W z e)
      ∂Measure.pi (fun _ : V => intervalMeasure)| ≤ 4 * (s.card : ℝ) * c := by
  set μ : Measure (V → ℝ) := Measure.pi (fun _ : V => intervalMeasure)
  induction s using Finset.induction_on with
  | empty => intro t _ _; simp
  | @insert e s he ih =>
    intro t hnd hd
    have het : e ∉ t := Finset.disjoint_left.1 hd (Finset.mem_insert_self _ _)
    have hpt : ∀ z : V → ℝ, (∏ v, b v (z v)) * (∏ e ∈ t, edgeFactor W z e) *
        (∏ e ∈ insert e s, edgeFactor U z e - ∏ e ∈ insert e s, edgeFactor W z e) =
        (∏ v, b v (z v)) * (edgeFactor U z e - edgeFactor W z e) * (∏ e ∈ s, edgeFactor U z e) *
          (∏ e ∈ t, edgeFactor W z e) + (∏ v, b v (z v)) * (∏ e ∈ insert e t, edgeFactor W z e) *
          (∏ e ∈ s, edgeFactor U z e - ∏ e ∈ s, edgeFactor W z e) := fun z => by
      rw [Finset.prod_insert he, Finset.prod_insert he, Finset.prod_insert het]; ring
    have hi2 : Integrable (fun z => (∏ v, b v (z v)) * (∏ e ∈ insert e t, edgeFactor W z e) *
        (∏ e ∈ s, edgeFactor U z e - ∏ e ∈ s, edgeFactor W z e)) μ :=
      ib (μ := μ) (M := 2) (((mB hm).mul (mP W (insert e t))).mul ((mP U s).sub (mP W s)))
        fun z => (mb (mb (bB b hb z) (bP W z (insert e t))) (d2 (bP U z s) (bP W z s))).trans_eq
          (by norm_num)
    have h2 := ih (insert e t) (fun x hx => hnd x (Finset.mem_insert_of_mem hx))
      (Finset.disjoint_insert_right.2 ⟨he, Finset.disjoint_of_subset_left (Finset.subset_insert _ _) hd⟩)
    have h1 := se U W hr hm hb e s t (hnd e (Finset.mem_insert_self _ _)) he het
    simp only [hpt]
    rw [integral_add (ib (μ := μ) (m1 U W hm e s t) (g1 U W hb e s t)) hi2,
      Finset.card_insert_of_notMem he]
    push_cast
    exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

noncomputable def bo (R : Finset V) (B : {v // v ∈ R} → Set ℝ) (v : V) (a : ℝ) : ℝ :=
  if h : v ∈ R then (B ⟨v, h⟩).indicator (fun _ => 1) a else 1

lemma bo_m {R : Finset V} {B : {v // v ∈ R} → Set ℝ} (hB : ∀ r, MeasurableSet (B r)) (v : V) :
    Measurable (bo R B v) := by
  unfold bo; split_ifs with h
  exacts [measurable_const.indicator (hB _), measurable_const]

lemma bo_b (R : Finset V) (B : {v // v ∈ R} → Set ℝ) (v : V) (a : ℝ) : |bo R B v a| ≤ 1 := by
  unfold bo; split_ifs with h
  · by_cases ha : a ∈ B ⟨v, h⟩ <;> simp [ha]
  · simp

lemma ir (F : SimpleGraph V) [Fintype F.edgeSet] (R : Finset V) (U W : Kernel)
    (B : {v // v ∈ R} → Set ℝ) (hB : ∀ r, MeasurableSet (B r)) :
    ∫ x in pi univ B, rootedDensity F R U x - rootedDensity F R W x ∂Measure.pi (fun _ => intervalMeasure) =
    ∫ z : V → ℝ, (∏ v, bo R B v (z v)) * (∏ e ∈ F.edgeFinset, edgeFactor U z e -
      ∏ e ∈ F.edgeFinset, edgeFactor W z e) ∂Measure.pi (fun _ => intervalMeasure) := by
  set μV := Measure.pi (fun _ : V => intervalMeasure)
  set μR := Measure.pi (fun _ : {v // v ∈ R} => intervalMeasure)
  set μRc := Measure.pi (fun _ : {v // v ∉ R} => intervalMeasure)
  let eR := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : V => ℝ) (· ∈ R)
  have hmp : MeasurePreserving eR μV (μR.prod μRc) := by
    convert measurePreserving_piEquivPiSubtypeProd (fun _ : V => intervalMeasure) (· ∈ R)
  have hind : ∀ x y, ∏ v, bo R B v (eR.symm (x, y) v) = (pi univ B).indicator (fun _ => (1 : ℝ)) x := by
    intro x y; by_cases hx : x ∈ pi univ B
    · rw [indicator_of_mem hx]; refine Finset.prod_eq_one fun v _ => ?_
      dsimp [bo]; split_ifs with hv
      · simp [eR, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, hv, hx ⟨v, hv⟩ (mem_univ _)]
      · rfl
    · rw [indicator_of_notMem hx]; simp only [mem_pi, mem_univ, true_implies, not_forall] at hx
      obtain ⟨r, hr⟩ := hx; refine Finset.prod_eq_zero (Finset.mem_univ r.1) ?_
      simp [bo, r.2, eR, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, hr]
  let G : (V → ℝ) → ℝ := fun z => (∏ v, bo R B v (z v)) *
    (∏ e ∈ F.edgeFinset, edgeFactor U z e - ∏ e ∈ F.edgeFinset, edgeFactor W z e)
  have hGi : Integrable (fun p => G (eR.symm p)) (μR.prod μRc) :=
    ib (M := 2) (((mB (bo_m hB)).mul ((mP U _).sub (mP W _))).comp eR.symm.measurable)
      fun p => (mb (bB _ (bo_b R B) _) (d2 (bP U _ _) (bP W _ _))).trans_eq (by norm_num)
  have hin : ∀ x, ∫ y, G (eR.symm (x, y)) ∂μRc =
      (pi univ B).indicator (fun x => rootedDensity F R U x - rootedDensity F R W x) x := by
    intro x
    have hmy : Measurable fun y => eR.symm (x, y) := eR.symm.measurable.comp (measurable_const.prodMk measurable_id)
    have hq : (fun y => G (eR.symm (x, y))) = fun y => (pi univ B).indicator (fun _ => (1 : ℝ)) x *
        (∏ e ∈ F.edgeFinset, edgeFactor U (eR.symm (x, y)) e - ∏ e ∈ F.edgeFinset, edgeFactor W (eR.symm (x, y)) e) :=
      funext fun y => by dsimp [G]; rw [hind]
    have hU : Integrable (fun y => ∏ e ∈ F.edgeFinset, edgeFactor U (eR.symm (x, y)) e) μRc :=
      ib (M := 1) ((mP U _).comp hmy) fun y => bP U _ _
    have hW : Integrable (fun y => ∏ e ∈ F.edgeFinset, edgeFactor W (eR.symm (x, y)) e) μRc :=
      ib (M := 1) ((mP W _).comp hmy) fun y => bP W _ _
    rw [hq, integral_const_mul, integral_sub hU hW]
    by_cases hx : x ∈ pi univ B <;> simp [hx, rootedDensity, eR, μRc]
  calc ∫ x in pi univ B, rootedDensity F R U x - rootedDensity F R W x ∂μR
      = ∫ x, (pi univ B).indicator (fun x => rootedDensity F R U x - rootedDensity F R W x) x ∂μR :=
        (integral_indicator (MeasurableSet.univ_pi hB)).symm
    _ = ∫ x, ∫ y, G (eR.symm (x, y)) ∂μRc ∂μR := integral_congr_ae (.of_forall fun x => (hin x).symm)
    _ = ∫ p, G (eR.symm p) ∂(μR.prod μRc) := (integral_prod _ hGi).symm
    _ = ∫ z, G z ∂μV := by simpa using (hmp.integral_comp' (g := fun p => G (eR.symm p))).symm

end S

theorem OMA.solution : type_of% @OMA.S_mo_407316.main := by
  intro V _ _ F _ R _ U W c hr B hB
  rw [S.ir F R U W B hB]
  simpa using S.tb U W hr (S.bo_m hB) (S.bo_b R B) F.edgeFinset ∅
    (fun e he => F.not_isDiag_of_mem_edgeSet (F.mem_edgeFinset.1 he)) (Finset.disjoint_empty_right _)
