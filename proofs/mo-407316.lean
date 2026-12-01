-- Adapted from lefttosolve2/open-math-agents#67078 (Apache-2.0); modified.
import OMAStatements.S_mo_407316
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.MeasureTheory.Integral.Pi

open MeasureTheory Set

namespace RootedSignedCut

variable {X : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

/-- A rectangular bound for the integrals of a kernel. -/
def RectBound (D : X × X → ℝ) (c : ℝ) : Prop :=
  ∀ S T : Set X, MeasurableSet S → MeasurableSet T →
    |∫ z in S ×ˢ T, D z ∂μ.prod μ| ≤ c

private lemma integrable_bounded {Y : Type} [MeasurableSpace Y] (ν : Measure Y)
    [IsFiniteMeasure ν] {f : Y → ℝ} (hf : Measurable f)
    {M : ℝ} (hb : ∀ x, |f x| ≤ M) : Integrable f ν :=
  (integrable_const M).mono' hf.aestronglyMeasurable
    (ae_of_all _ fun x => by simpa only [Real.norm_eq_abs] using hb x)

private noncomputable def pairing (D : X × X → ℝ) (u v : X → ℝ) : ℝ :=
  ∫ z, u z.1 * v z.2 * D z ∂μ.prod μ

private lemma pair_integrable {D : X × X → ℝ} {M : ℝ}
    (hm : Measurable D) (hb : ∀ z, |D z| ≤ M)
    {u v : X → ℝ} (hu : Measurable u) (hv : Measurable v)
    (hu1 : ∀ x, |u x| ≤ 1) (hv1 : ∀ x, |v x| ≤ 1) :
    Integrable (fun z : X × X => u z.1 * v z.2 * D z) (μ.prod μ) := by
  refine integrable_bounded _ (((hu.comp measurable_fst).mul (hv.comp measurable_snd)).mul hm)
    (M := M) fun z => ?_
  rw [abs_mul, abs_mul]
  calc |u z.1| * |v z.2| * |D z| ≤ 1 * 1 * |D z| := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul (hu1 _) (hv1 _) (abs_nonneg _) zero_le_one) (abs_nonneg _)
       _ = |D z| := by ring
       _ ≤ M := hb z

private lemma indicator_abs_le (S : Set X) (x : X) :
    |S.indicator (fun _ => (1 : ℝ)) x| ≤ 1 := by
  by_cases hx : x ∈ S <;> simp [hx]

private lemma pairing_left_exists (D : X × X → ℝ) {M : ℝ}
    (hm : Measurable D) (hb : ∀ z, |D z| ≤ M)
    {u v : X → ℝ} (hu : Measurable u) (hv : Measurable v)
    (hu0 : ∀ x, 0 ≤ u x) (hu1 : ∀ x, u x ≤ 1) (hv1 : ∀ x, |v x| ≤ 1) :
    ∃ S : Set X, MeasurableSet S ∧
      |pairing μ D u v| ≤ |pairing μ D (S.indicator (fun _ => 1)) v| := by
  let g : X → ℝ := fun x => ∫ y, v y * D (x,y) ∂μ
  have hgm : Measurable g := by
    exact (((hv.comp measurable_snd).mul hm).stronglyMeasurable.integral_prod_right').measurable
  have hg (x : X) : |g x| ≤ M := by
    have h : ∀ y, ‖v y * D (x,y)‖ ≤ M := by
      intro y
      rw [Real.norm_eq_abs, abs_mul]
      calc |v y| * |D (x,y)| ≤ 1 * |D (x,y)| :=
             mul_le_mul_of_nonneg_right (hv1 y) (abs_nonneg _)
           _ = |D (x,y)| := one_mul _
           _ ≤ M := hb _
    simpa [g, Real.norm_eq_abs] using
      (norm_integral_le_of_norm_le_const (μ := μ) (ae_of_all _ h))
  let S : Set X := {x | 0 ≤ g x}
  have hS : MeasurableSet S := measurableSet_le measurable_const hgm
  let a : X → ℝ := S.indicator (fun _ => 1)
  let b : X → ℝ := Sᶜ.indicator (fun _ => 1)
  have ha : Measurable a := measurable_const.indicator hS
  have hb' : Measurable b := measurable_const.indicator hS.compl
  have ha1 : ∀ x, |a x| ≤ 1 := indicator_abs_le S
  have hb1' : ∀ x, |b x| ≤ 1 := indicator_abs_le Sᶜ
  have huabs : ∀ x, |u x| ≤ 1 := fun x => by rw [abs_of_nonneg (hu0 x)]; exact hu1 x
  have htest (q : X → ℝ) (hq : Measurable q) (hq1 : ∀ x, |q x| ≤ 1) :
      pairing μ D q v = ∫ x, q x * g x ∂μ := by
    rw [pairing, integral_prod _ (pair_integrable μ hm hb hq hv hq1 hv1)]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by
      change (∫ y, q x * v y * D (x,y) ∂μ) = q x * g x
      simp only [mul_assoc, integral_const_mul, g]
  have hi (q : X → ℝ) (hq : Measurable q) (hq1 : ∀ x, |q x| ≤ 1) :
      Integrable (fun x => q x * g x) μ := by
    refine integrable_bounded _ (hq.mul hgm) (M := M) fun x => ?_
    rw [abs_mul]
    calc |q x| * |g x| ≤ 1 * |g x| := mul_le_mul_of_nonneg_right (hq1 x) (abs_nonneg _)
         _ ≤ M := by simpa only [one_mul] using hg x
  have hlow : ∀ x, b x * g x ≤ u x * g x := by
    intro x
    by_cases hx : 0 ≤ g x
    · have hxs : x ∈ S := hx
      simpa [b, hxs] using mul_nonneg (hu0 x) hx
    · have hxs : x ∉ S := hx
      simpa [b, hxs] using mul_le_mul_of_nonpos_right (hu1 x) (le_of_not_ge hx)
  have hhigh : ∀ x, u x * g x ≤ a x * g x := by
    intro x
    by_cases hx : 0 ≤ g x
    · have hxs : x ∈ S := hx
      simpa [a, hxs] using mul_le_mul_of_nonneg_right (hu1 x) hx
    · have hxs : x ∉ S := hx
      simpa [a, hxs] using mul_nonpos_of_nonneg_of_nonpos (hu0 x) (le_of_not_ge hx)
  have hB : pairing μ D b v ≤ pairing μ D u v := by
    rw [htest b hb' hb1', htest u hu huabs]
    exact integral_mono (hi b hb' hb1') (hi u hu huabs) hlow
  have hA : pairing μ D u v ≤ pairing μ D a v := by
    rw [htest u hu huabs, htest a ha ha1]
    exact integral_mono (hi u hu huabs) (hi a ha ha1) hhigh
  by_cases hsign : 0 ≤ pairing μ D u v
  · refine ⟨S, hS, ?_⟩
    rw [abs_of_nonneg hsign]
    exact hA.trans (le_abs_self _)
  · refine ⟨Sᶜ, hS.compl, ?_⟩
    rw [abs_of_neg (lt_of_not_ge hsign)]
    exact (neg_le_neg hB).trans (neg_le_abs _)

private lemma pair_symm (D : X × X → ℝ) (hD : ∀ x y, D (x,y) = D (y,x))
    (u v : X → ℝ) : pairing μ D u v = pairing μ D v u := by
  unfold pairing
  rw [← integral_prod_swap (μ := μ) (ν := μ)]
  apply integral_congr_ae
  exact ae_of_all _ fun z => by
    change u z.2 * v z.1 * D (z.2,z.1) = v z.1 * u z.2 * D z
    rw [hD z.2 z.1, mul_comm (u z.2) (v z.1)]

private lemma pair_indicator (D : X × X → ℝ) {S T : Set X}
    (hS : MeasurableSet S) (hT : MeasurableSet T) :
    pairing μ D (S.indicator (fun _ => 1)) (T.indicator (fun _ => 1)) =
      ∫ z in S ×ˢ T, D z ∂μ.prod μ := by
  unfold pairing
  rw [← integral_indicator (hS.prod hT)]
  apply integral_congr_ae
  exact ae_of_all _ fun z => by
    by_cases hs : z.1 ∈ S <;> by_cases ht : z.2 ∈ T <;> simp [hs, ht]

private lemma nonneg_signed_pair_bound (D : X × X → ℝ) {M c : ℝ}
    (hm : Measurable D) (hb : ∀ z, |D z| ≤ M) (hs : ∀ x y, D (x,y) = D (y,x))
    (hrect : RectBound μ D c) {u v : X → ℝ} (hu : Measurable u) (hv : Measurable v)
    (hu0 : ∀ x, 0 ≤ u x) (hu1 : ∀ x, u x ≤ 1)
    (hv0 : ∀ x, 0 ≤ v x) (hv1 : ∀ x, v x ≤ 1) :
    |pairing μ D u v| ≤ c := by
  obtain ⟨S,hS,h₁⟩ := pairing_left_exists μ D hm hb hu hv hu0 hu1
    (fun x => by rw [abs_of_nonneg (hv0 x)]; exact hv1 x)
  rw [pair_symm μ D hs (S.indicator (fun _ => 1)) v] at h₁
  obtain ⟨T,hT,h₂⟩ := pairing_left_exists μ D hm hb hv (measurable_const.indicator hS)
    hv0 hv1 (indicator_abs_le S)
  rw [pair_indicator μ D hT hS] at h₂
  exact h₁.trans (h₂.trans (hrect T S hT hS))

/-- The signed pairing bound for the ordinary measurable-rectangle cut norm. -/
theorem signed_pair_bound (D : X × X → ℝ) {M c : ℝ}
    (hm : Measurable D) (hb : ∀ z, |D z| ≤ M) (hs : ∀ x y, D (x,y) = D (y,x))
    (hrect : RectBound μ D c) {u v : X → ℝ} (hu : Measurable u) (hv : Measurable v)
    (hu1 : ∀ x, |u x| ≤ 1) (hv1 : ∀ x, |v x| ≤ 1) :
    |∫ z, u z.1 * v z.2 * D z ∂μ.prod μ| ≤ 4*c := by
  let up := fun x => max (u x) 0
  let un := fun x => max (-u x) 0
  let vp := fun x => max (v x) 0
  let vn := fun x => max (-v x) 0
  have hup : Measurable up := hu.max measurable_const
  have hun : Measurable un := hu.neg.max measurable_const
  have hvp : Measurable vp := hv.max measurable_const
  have hvn : Measurable vn := hv.neg.max measurable_const
  have hup0 (x : X) : 0 ≤ up x := le_max_right _ _
  have hun0 (x : X) : 0 ≤ un x := le_max_right _ _
  have hvp0 (x : X) : 0 ≤ vp x := le_max_right _ _
  have hvn0 (x : X) : 0 ≤ vn x := le_max_right _ _
  have hup1 (x : X) : up x ≤ 1 := max_le ((abs_le.mp (hu1 x)).2) zero_le_one
  have hun1 (x : X) : un x ≤ 1 := max_le (by linarith [(abs_le.mp (hu1 x)).1]) zero_le_one
  have hvp1 (x : X) : vp x ≤ 1 := max_le ((abs_le.mp (hv1 x)).2) zero_le_one
  have hvn1 (x : X) : vn x ≤ 1 := max_le (by linarith [(abs_le.mp (hv1 x)).1]) zero_le_one
  have hpp := nonneg_signed_pair_bound μ D hm hb hs hrect hup hvp hup0 hup1 hvp0 hvp1
  have hnp := nonneg_signed_pair_bound μ D hm hb hs hrect hun hvp hun0 hun1 hvp0 hvp1
  have hpn := nonneg_signed_pair_bound μ D hm hb hs hrect hup hvn hup0 hup1 hvn0 hvn1
  have hnn := nonneg_signed_pair_bound μ D hm hb hs hrect hun hvn hun0 hun1 hvn0 hvn1
  have habs (f : X → ℝ) (h0 : ∀ x, 0 ≤ f x) (h1 : ∀ x, f x ≤ 1) (x : X) : |f x| ≤ 1 := by
    rw [abs_of_nonneg (h0 x)]; exact h1 x
  have ipp := pair_integrable μ hm hb hup hvp (habs up hup0 hup1) (habs vp hvp0 hvp1)
  have inp := pair_integrable μ hm hb hun hvp (habs un hun0 hun1) (habs vp hvp0 hvp1)
  have ipn := pair_integrable μ hm hb hup hvn (habs up hup0 hup1) (habs vn hvn0 hvn1)
  have inn := pair_integrable μ hm hb hun hvn (habs un hun0 hun1) (habs vn hvn0 hvn1)
  have hexpand : (∫ z, u z.1 * v z.2 * D z ∂μ.prod μ) =
      pairing μ D up vp - pairing μ D un vp - (pairing μ D up vn - pairing μ D un vn) := by
    unfold pairing
    rw [← integral_sub ipp inp, ← integral_sub ipn inn]
    have hsub := integral_sub (ipp.sub inp) (ipn.sub inn)
    simp only [Pi.sub_apply] at hsub
    rw [← hsub]
    apply integral_congr_ae
    exact ae_of_all _ fun z => by
      change u z.1 * v z.2 * D z =
        (up z.1 * vp z.2 * D z - un z.1 * vp z.2 * D z) -
        (up z.1 * vn z.2 * D z - un z.1 * vn z.2 * D z)
      have hx : u z.1 = up z.1 - un z.1 := (max_zero_sub_max_neg_zero_eq_self _).symm
      have hy : v z.2 = vp z.2 - vn z.2 := (max_zero_sub_max_neg_zero_eq_self _).symm
      nth_rewrite 1 [hx, hy]
      ring
  rw [hexpand]
  calc |pairing μ D up vp - pairing μ D un vp - (pairing μ D up vn - pairing μ D un vn)|
      ≤ |pairing μ D up vp - pairing μ D un vp| + |pairing μ D up vn - pairing μ D un vn| :=
        abs_sub _ _
    _ ≤ (|pairing μ D up vp| + |pairing μ D un vp|) +
          (|pairing μ D up vn| + |pairing μ D un vn|) :=
        add_le_add (abs_sub _ _) (abs_sub _ _)
    _ ≤ 4 * c := by linarith

end RootedSignedCut

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Ported from the TauCetiProject/TauCeti MeasureTheory constructions and integral
files for finite products, under Apache-2.0.
https://github.com/TauCetiProject/TauCeti
https://www.apache.org/licenses/LICENSE-2.0
-/

open Function MeasureTheory MeasureTheory.Measure

namespace RootedRefresh

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
  [∀ i, MeasurableSpace (α i)]

theorem measurePreserving_update_update (μ : ∀ i, Measure (α i))
    [∀ i, SigmaFinite (μ i)] {a b : ι} [IsProbabilityMeasure (μ a)]
    [IsProbabilityMeasure (μ b)] (hab : a ≠ b) :
    MeasurePreserving
      (fun w : (∀ i, α i) × α a × α b => update (update w.1 a w.2.1) b w.2.2)
      ((Measure.pi μ).prod ((μ a).prod (μ b))) (Measure.pi μ) := by
  let s : Finset ι := {a}
  let t : Finset ι := {b}
  have hdis : Disjoint s t := by simp [s, t, hab]
  let p : ι → Prop := fun i => i ∈ s ∪ t
  let splitEquiv := MeasurableEquiv.piEquivPiSubtypeProd α p
  let unionEquiv := MeasurableEquiv.piFinsetUnion α hdis
  let singleA := (MeasurableEquiv.piUnique fun i : s => α i).symm
  let singleB := (MeasurableEquiv.piUnique fun i : t => α i).symm
  have singleA_apply (u : α a) : singleA u ⟨a, by simp [s]⟩ = u := by
    simp only [singleA, MeasurableEquiv.piUnique_symm_apply]
    unfold uniqueElim
    rfl
  have singleB_apply (v : α b) : singleB v ⟨b, by simp [t]⟩ = v := by
    simp only [singleB, MeasurableEquiv.piUnique_symm_apply]
    unfold uniqueElim
    rfl
  -- `MeasurableEquiv.piFinsetUnion` is by definition `Equiv.piFinsetUnion` carrying the
  -- measurability proofs, and Mathlib states the componentwise lemmas
  -- `Equiv.piFinsetUnion_left`/`_right` only for the bare equivalence. Bridge the two once here,
  -- so that neither case below unfolds the measurable-equivalence wrapper again.
  have unionEquiv_coe (w : ((i : s) → α i) × ((i : t) → α i)) :
      unionEquiv w = Equiv.piFinsetUnion α hdis w := rfl
  have unionEquiv_a (u : α a) (v : α b) (ha : a ∈ s ∪ t) :
      unionEquiv (singleA u, singleB v) ⟨a, ha⟩ = u := by
    rw [unionEquiv_coe, Equiv.piFinsetUnion_left α hdis (by simp [s]) ha]
    exact singleA_apply u
  have unionEquiv_b (u : α a) (v : α b) (hb : b ∈ s ∪ t) :
      unionEquiv (singleA u, singleB v) ⟨b, hb⟩ = v := by
    rw [unionEquiv_coe, Equiv.piFinsetUnion_right α hdis (by simp [t]) hb]
    exact singleB_apply v
  have splitEquiv_symm_apply (x : ∀ i : Subtype p, α i)
      (y : ∀ i : {i // ¬p i}, α i) (i : ι) :
      splitEquiv.symm (x, y) i = if hi : p i then x ⟨i, hi⟩ else y ⟨i, hi⟩ :=
    Equiv.piEquivPiSubtypeProd_symm_apply p α (x, y) i
  have splitEquiv_snd_apply (z : ∀ i, α i) (i : ι) (hi : ¬p i) :
      (splitEquiv z).2 ⟨i, hi⟩ = z i := rfl
  have hsplit := measurePreserving_piEquivPiSubtypeProd μ p
  have hsingleA : MeasurePreserving singleA (μ a) (Measure.pi fun i : s => μ i) := by
    simpa [singleA, s] using MeasurePreserving.symm
      (MeasurableEquiv.piUnique fun i : s => α i)
      (measurePreserving_piUnique fun i : s => μ i)
  have hsingleB : MeasurePreserving singleB (μ b) (Measure.pi fun i : t => μ i) := by
    simpa [singleB, t] using MeasurePreserving.symm
      (MeasurableEquiv.piUnique fun i : t => α i)
      (measurePreserving_piUnique fun i : t => μ i)
  have hselected := (measurePreserving_piFinsetUnion hdis μ).comp (hsingleA.prod hsingleB)
  have hpi : (@Measure.pi (Subtype p) (fun i => α i)
      (Finset.Subtype.fintype (s ∪ t)) (fun i => inferInstance) fun i => μ i) =
      @Measure.pi (Subtype p) (fun i => α i) (Subtype.fintype p)
        (fun i => inferInstance) fun i => μ i := by
    congr 1
    exact Subsingleton.elim _ _
  let _ : IsProbabilityMeasure (@Measure.pi (Subtype p) (fun i => α i) (Subtype.fintype p)
      (fun i => inferInstance) fun i => μ i) := by
    constructor
    rw [← hpi, ← hselected.map_eq, Measure.map_apply hselected.measurable MeasurableSet.univ]
    simp
  have hrest := measurePreserving_snd.comp hsplit
  have hcombine := (hselected.prod hrest).comp
    (Measure.measurePreserving_swap (μ := Measure.pi μ) (ν := (μ a).prod (μ b)))
  have hcombine' : MeasurePreserving
      (Prod.map ((MeasurableEquiv.piFinsetUnion α hdis) ∘ Prod.map singleA singleB)
        (Prod.snd ∘ MeasurableEquiv.piEquivPiSubtypeProd α p) ∘ Prod.swap)
      ((Measure.pi μ).prod ((μ a).prod (μ b)))
      ((@Measure.pi (Subtype p) (fun i => α i) (Subtype.fintype p)
          (fun i => inferInstance) fun i => μ i).prod
        (Measure.pi fun i : {i // ¬p i} => μ i)) := by
    refine ⟨hcombine.measurable, ?_⟩
    exact hcombine.map_eq.trans
      (congrArg (fun m => m.prod (Measure.pi fun i : {i // ¬p i} => μ i)) hpi)
  have hrefresh := (MeasurePreserving.symm splitEquiv hsplit).comp hcombine'
  refine hrefresh.congr (by fun_prop) (ae_of_all _ fun w => ?_)
  funext i
  -- `MeasurePreserving.comp` stores this composite function definitionally; expose it once, then
  -- use the application lemmas above for all measurable-equivalence wrappers.
  change splitEquiv.symm
      (unionEquiv (singleA w.2.1, singleB w.2.2), (splitEquiv w.1).2) i =
    update (update w.1 a w.2.1) b w.2.2 i
  rw [splitEquiv_symm_apply]
  by_cases hia : i = a
  · subst i
    simp only [p, s, t, Finset.mem_union, Finset.mem_singleton, true_or, dite_true]
    rw [unionEquiv_a]
    simp [hab]
  · by_cases hib : i = b
    · subst i
      rw [update_self]
      simp only [p, s, t, Finset.mem_union, Finset.mem_singleton, or_true, dite_true]
      rw [unionEquiv_b]
    · simp only [p, s, t, Finset.mem_union, Finset.mem_singleton, hia, hib, false_or,
        dite_false]
      rw [splitEquiv_snd_apply]
      rw [update_of_ne hib, update_of_ne hia]


theorem integral_pi_eq_integral_integral_update {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (μ : ∀ i, Measure (α i)) [∀ i, SigmaFinite (μ i)] {a b : ι}
    [IsProbabilityMeasure (μ a)] [IsProbabilityMeasure (μ b)] (hab : a ≠ b)
    {f : (∀ i, α i) → E} (hf : Integrable f (Measure.pi μ)) :
    ∫ x, f x ∂(Measure.pi μ) =
      ∫ z, (∫ p : α a × α b, f (update (update z a p.1) b p.2) ∂(μ a).prod (μ b))
        ∂(Measure.pi μ) := by
  set g : ((∀ i, α i) × α a × α b) → (∀ i, α i) :=
    fun w => update (update w.1 a w.2.1) b w.2.2 with hg
  have hmp := measurePreserving_update_update μ hab
  have hcomp : Integrable (fun w => f (g w)) ((Measure.pi μ).prod ((μ a).prod (μ b))) :=
    hmp.integrable_comp_of_integrable hf
  have hae : AEStronglyMeasurable f
      (Measure.map g ((Measure.pi μ).prod ((μ a).prod (μ b)))) := by
    rw [hmp.map_eq]
    exact hf.aestronglyMeasurable
  calc ∫ x, f x ∂(Measure.pi μ)
      = ∫ x, f x ∂(Measure.map g ((Measure.pi μ).prod ((μ a).prod (μ b)))) := by
        rw [hmp.map_eq]
    _ = ∫ w, f (g w) ∂((Measure.pi μ).prod ((μ a).prod (μ b))) :=
        integral_map hmp.measurable.aemeasurable hae
    _ = ∫ z, (∫ p : α a × α b, f (update (update z a p.1) b p.2) ∂(μ a).prod (μ b))
          ∂(Measure.pi μ) := integral_prod _ hcomp


end RootedRefresh

open Function MeasureTheory Set

namespace RootedCounting

open OMA.S_mo_407316

private theorem interval_prob : IsProbabilityMeasure intervalMeasure :=
  ⟨by simp [intervalMeasure, Real.volume_Icc]⟩

private noncomputable abbrev piμ (V : Type) [Fintype V] : Measure (V → ℝ) :=
  Measure.pi fun _ => intervalMeasure

private lemma measurable_edge {V : Type} (W : Kernel) (e : Sym2 V) :
    Measurable fun x : V → ℝ => edgeFactor W x e := by
  induction e using Sym2.ind with
  | _ a b => exact W.measurable_value.comp ((measurable_pi_apply a).prodMk (measurable_pi_apply b))

private lemma edge_abs {V : Type} (W : Kernel) (e : Sym2 V) (x : V → ℝ) :
    |edgeFactor W x e| ≤ 1 := by
  induction e using Sym2.ind with
  | _ a b => exact W.abs_value_le_one _

private lemma edge_congr {V : Type} (W : Kernel) {e : Sym2 V} {x y : V → ℝ}
    (h : ∀ v ∈ e, x v = y v) : edgeFactor W x e = edgeFactor W y e := by
  induction e using Sym2.ind with
  | _ a b =>
    change W.value (x a, x b) = W.value (y a, y b)
    rw [h a (by simp), h b (by simp)]

private lemma prod_abs {ι X : Type} (E : Finset ι) (f : ι → X → ℝ)
    (h : ∀ e ∈ E, ∀ x, |f e x| ≤ 1) (x : X) : |∏ e ∈ E, f e x| ≤ 1 := by
  rw [Finset.abs_prod]
  exact Finset.prod_le_one (fun _ _ => abs_nonneg _) (fun e he => h e he x)

private lemma bounded_integrable {X : Type} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] {f : X → ℝ} (hm : Measurable f)
    {C : ℝ} (hb : ∀ x, |f x| ≤ C) : Integrable f μ :=
  (integrable_const C).mono' hm.aestronglyMeasurable
    (ae_of_all _ (fun x => by simpa only [Real.norm_eq_abs] using hb x))

private lemma product_measurable {V : Type} (E : Finset (Sym2 V)) (G : Sym2 V → Kernel) :
    Measurable fun x : V → ℝ => ∏ e ∈ E, edgeFactor (G e) x e :=
  Finset.measurable_prod _ fun e _ => measurable_edge (G e) e

private lemma product_abs {V : Type} (E : Finset (Sym2 V)) (G : Sym2 V → Kernel) (x : V → ℝ) :
    |∏ e ∈ E, edgeFactor (G e) x e| ≤ 1 :=
  prod_abs E (fun e x => edgeFactor (G e) x e) (fun e _ x => edge_abs (G e) e x) x

/-- A root weight that can be separated at each edge under refresh of its endpoints. -/
def Factorable {V : Type} [DecidableEq V] (E : Finset (Sym2 V)) (T : (V → ℝ) → ℝ) : Prop :=
  ∀ a b : V, a ≠ b → s(a,b) ∈ E → ∀ z : V → ℝ,
    ∃ f g : ℝ → ℝ, Measurable f ∧ Measurable g ∧
      (∀ u, |f u| ≤ 1) ∧ (∀ t, |g t| ≤ 1) ∧
      ∀ u t, T (update (update z a u) b t) = f u * g t

variable {V : Type} [Fintype V] [DecidableEq V]

private lemma split_edges (E : Finset (Sym2 V)) (G : Sym2 V → Kernel)
    {a b : V} (hab : a ≠ b) (z : V → ℝ) (u t : ℝ) :
    (∏ e ∈ E.erase s(a,b), edgeFactor (G e) (update (update z a u) b t) e) =
    (∏ e ∈ (E.erase s(a,b)).filter (fun e => b ∉ e), edgeFactor (G e) (update z a u) e) *
      ∏ e ∈ (E.erase s(a,b)).filter (fun e => ¬ b ∉ e), edgeFactor (G e) (update z b t) e := by
  classical
  have nob : ∀ e ∈ (E.erase s(a,b)).filter (fun e => b ∉ e), b ∉ e :=
    fun _ he => (Finset.mem_filter.1 he).2
  have noa : ∀ e ∈ (E.erase s(a,b)).filter (fun e => ¬ b ∉ e), a ∉ e := by
    intro e he
    obtain ⟨hee,hbe⟩ := Finset.mem_filter.1 he
    rw [not_not] at hbe
    intro hae
    exact Finset.ne_of_mem_erase hee ((Sym2.mem_and_mem_iff hab).1 ⟨hae,hbe⟩)
  rw [← Finset.prod_filter_mul_prod_filter_not (E.erase s(a,b)) (fun e => b ∉ e)]
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun e he => ?_)
    (Finset.prod_congr rfl fun e he => ?_)
  · refine edge_congr (G e) fun v hv => ?_
    have hvb : v ≠ b := by rintro rfl; exact nob e he hv
    exact update_of_ne hvb t (update z a u)
  · refine edge_congr (G e) fun v hv => ?_
    have hva : v ≠ a := by rintro rfl; exact noa e he hv
    by_cases hvb : v = b
    · subst v
      rw [update_self, update_self]
    · rw [update_of_ne hvb, update_of_ne hva, update_of_ne hvb]

private lemma weighted_integrable (E : Finset (Sym2 V)) (G : Sym2 V → Kernel)
    {T : (V → ℝ) → ℝ} (hTm : Measurable T) (hT : ∀ x, |T x| ≤ 1) :
    Integrable (fun x => T x * ∏ e ∈ E, edgeFactor (G e) x e) (piμ V) := by
  let _ : IsProbabilityMeasure intervalMeasure := interval_prob
  let _ : IsProbabilityMeasure (piμ V) :=
    inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun _ : V => intervalMeasure)))
  refine bounded_integrable _ (hTm.mul (product_measurable E G)) (C := 1) fun x => ?_
  rw [abs_mul]
  calc |T x| * |∏ e ∈ E, edgeFactor (G e) x e| ≤ 1 * 1 :=
          mul_le_mul (hT x) (product_abs E G x) (abs_nonneg _) zero_le_one
       _ = 1 := by norm_num

private lemma one_swap (E : Finset (Sym2 V)) (G : Sym2 V → Kernel)
    (U W : Kernel) {c : ℝ} (hc : rectBound (fun z => U.value z - W.value z) c)
    {T : (V → ℝ) → ℝ} (hTm : Measurable T) (hT : ∀ x, |T x| ≤ 1)
    (hfac : Factorable E T) {e₀ : Sym2 V} (he : e₀ ∈ E) (hd : ¬ e₀.IsDiag) :
    |∫ x, T x * (∏ e ∈ E.erase e₀, edgeFactor (G e) x e)
        * (edgeFactor U x e₀ - edgeFactor W x e₀) ∂piμ V| ≤ 4*c := by
  revert he hd
  induction e₀ using Sym2.ind with
  | _ a b =>
    intro he hd
    have hab : a ≠ b := fun h => hd (Sym2.mk_isDiag_iff.mpr h)
    let _ : IsProbabilityMeasure intervalMeasure := interval_prob
    let _ : IsProbabilityMeasure (piμ V) :=
      inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun _ : V => intervalMeasure)))
    let D : ℝ × ℝ → ℝ := fun z => U.value z - W.value z
    have hDm : Measurable D := U.measurable_value.sub W.measurable_value
    have hDs (u t : ℝ) : D (u,t) = D (t,u) := by
      change U.value (u,t) - W.value (u,t) = U.value (t,u) - W.value (t,u)
      rw [U.symmetric_value u t, W.symmetric_value u t]
    have hD (z : ℝ × ℝ) : |D z| ≤ 2 := by
      exact (abs_sub _ _).trans (by linarith [U.abs_value_le_one z,W.abs_value_le_one z])
    let J : (V → ℝ) → ℝ := fun x =>
      T x * (∏ e ∈ E.erase s(a,b), edgeFactor (G e) x e) * D (x a,x b)
    have hJm : Measurable J :=
      (hTm.mul (product_measurable _ G)).mul
        (hDm.comp ((measurable_pi_apply a).prodMk (measurable_pi_apply b)))
    have hJ : Integrable J (piμ V) := by
      refine bounded_integrable _ hJm (C := 2) fun x => ?_
      show |T x * (∏ e ∈ E.erase s(a,b), edgeFactor (G e) x e) * D (x a,x b)| ≤ 2
      rw [abs_mul, abs_mul]
      calc |T x| * |∏ e ∈ E.erase s(a,b), edgeFactor (G e) x e| * |D (x a,x b)|
          ≤ 1 * 1 * 2 := by gcongr; exact hT x; exact product_abs _ G x; exact hD _
        _ = 2 := by norm_num
    change |∫ x, J x ∂piμ V| ≤ 4*c
    have hex := RootedRefresh.integral_pi_eq_integral_integral_update
      (fun _ : V => intervalMeasure) hab hJ
    rw [hex]
    have hi (z : V → ℝ) :
        ‖∫ p : ℝ × ℝ, J (update (update z a p.1) b p.2)
          ∂intervalMeasure.prod intervalMeasure‖ ≤ 4*c := by
      obtain ⟨f,g,hfm,hgm,hf,hg,hF⟩ := hfac a b hab he z
      let L (u : ℝ) := f u * ∏ e ∈ (E.erase s(a,b)).filter (fun e => b ∉ e),
        edgeFactor (G e) (update z a u) e
      let R (t : ℝ) := g t * ∏ e ∈ (E.erase s(a,b)).filter (fun e => ¬ b ∉ e),
        edgeFactor (G e) (update z b t) e
      have hL : Measurable L := hfm.mul ((product_measurable _ G).comp (measurable_update z))
      have hR : Measurable R := hgm.mul ((product_measurable _ G).comp (measurable_update z))
      have hL1 (u : ℝ) : |L u| ≤ 1 := by
        change |f u * _| ≤ 1
        rw [abs_mul]
        exact (mul_le_mul (hf u) (product_abs _ G _) (abs_nonneg _) zero_le_one).trans_eq (by norm_num)
      have hR1 (t : ℝ) : |R t| ≤ 1 := by
        change |g t * _| ≤ 1
        rw [abs_mul]
        exact (mul_le_mul (hg t) (product_abs _ G _) (abs_nonneg _) zero_le_one).trans_eq (by norm_num)
      have heq : (∫ p : ℝ × ℝ, J (update (update z a p.1) b p.2)
          ∂intervalMeasure.prod intervalMeasure) =
          ∫ p : ℝ × ℝ, L p.1 * R p.2 * D p ∂intervalMeasure.prod intervalMeasure := by
        apply integral_congr_ae
        exact ae_of_all _ fun p => by
          obtain ⟨u,t⟩ := p
          simp only [J, hF, split_edges E G hab, update_of_ne hab, update_self, L, R]
          ring
      rw [Real.norm_eq_abs, heq]
      exact RootedSignedCut.signed_pair_bound intervalMeasure D hDm hD hDs hc hL hR hL1 hR1
    simpa [Real.norm_eq_abs, measureReal_def] using
      (norm_integral_le_of_norm_le_const (μ := piμ V) (ae_of_all _ hi))

private noncomputable def weighted (E : Finset (Sym2 V)) (G : Sym2 V → Kernel)
    (T : (V → ℝ) → ℝ) : ℝ :=
  ∫ x, T x * ∏ e ∈ E, edgeFactor (G e) x e ∂piμ V

/-- General rooted counting bound for any bounded measurable locally factorable weight. -/
theorem weighted_count (E : Finset (Sym2 V)) (hne : ∀ e ∈ E, ¬ e.IsDiag)
    (U W : Kernel) {c : ℝ} (hc : rectBound (fun z => U.value z - W.value z) c)
    {T : (V → ℝ) → ℝ} (hTm : Measurable T) (hT : ∀ x, |T x| ≤ 1)
    (hfac : Factorable E T) :
    |weighted E (fun _ => U) T - weighted E (fun _ => W) T| ≤ 4 * E.card * c := by
  classical
  let stage (D : Finset (Sym2 V)) := weighted E (fun e => if e ∈ D then U else W) T
  have stages (D : Finset (Sym2 V)) (hsub : D ⊆ E) :
      |stage D - stage ∅| ≤ 4 * D.card * c := by
    induction D using Finset.induction_on with
    | empty => simp
    | @insert e₀ D hnot ih =>
      have he₀ : e₀ ∈ E := hsub (Finset.mem_insert_self _ _)
      have hDE : D ⊆ E := (Finset.subset_insert e₀ D).trans hsub
      have hdiff (x : V → ℝ) :
          T x * (∏ e ∈ E, edgeFactor (if e ∈ insert e₀ D then U else W) x e) -
          T x * (∏ e ∈ E, edgeFactor (if e ∈ D then U else W) x e) =
            T x * (∏ e ∈ E.erase e₀, edgeFactor (if e ∈ D then U else W) x e) *
              (edgeFactor U x e₀ - edgeFactor W x e₀) := by
        rw [← Finset.prod_erase_mul E
          (fun e => edgeFactor (if e ∈ insert e₀ D then U else W) x e) he₀,
          ← Finset.prod_erase_mul E (fun e => edgeFactor (if e ∈ D then U else W) x e) he₀]
        have hcongr : ∀ e ∈ E.erase e₀,
            edgeFactor (if e ∈ insert e₀ D then U else W) x e =
            edgeFactor (if e ∈ D then U else W) x e := by
          intro e he
          simp [Finset.mem_insert, Finset.ne_of_mem_erase he]
        rw [Finset.prod_congr rfl hcongr]
        simp only [Finset.mem_insert_self, if_pos, hnot, if_false]
        ring
      have hstep : |stage (insert e₀ D) - stage D| ≤ 4*c := by
        unfold stage weighted
        rw [← integral_sub (weighted_integrable E _ hTm hT) (weighted_integrable E _ hTm hT)]
        rw [show (fun x : V → ℝ => _) = _ from funext hdiff]
        exact one_swap E _ U W hc hTm hT hfac he₀ (hne _ he₀)
      have ht := abs_sub_le (stage (insert e₀ D)) (stage D) (stage ∅)
      have hi := ih hDE
      rw [Finset.card_insert_of_notMem hnot, Nat.cast_add, Nat.cast_one]
      linarith
  have h0 : stage ∅ = weighted E (fun _ => W) T := by simp [stage]
  have hE : stage E = weighted E (fun _ => U) T := by
    unfold stage weighted
    apply integral_congr_ae
    exact ae_of_all _ fun x => by
      change T x * (∏ e ∈ E, edgeFactor (if e ∈ E then U else W) x e) =
        T x * (∏ e ∈ E, edgeFactor U x e)
      exact congrArg (fun v => T x * v) (Finset.prod_congr rfl fun e he => by simp [he])
  simpa only [h0,hE] using stages E Finset.Subset.rfl

private noncomputable def coordSet (R : Finset V) (B : {v // v ∈ R} → Set ℝ)
    (v : V) : Set ℝ :=
  if h : v ∈ R then B ⟨v,h⟩ else Set.univ

private noncomputable def oneIndicator (S : Set ℝ) : ℝ → ℝ :=
  S.indicator (fun _ => (1 : ℝ))

private lemma oneIndicator_measurable {S : Set ℝ} (hS : MeasurableSet S) :
    Measurable (oneIndicator S) :=
  measurable_const.indicator hS

private lemma oneIndicator_bound (S : Set ℝ) (x : ℝ) : |oneIndicator S x| ≤ 1 := by
  by_cases hx : x ∈ S <;> simp [oneIndicator, hx]

private noncomputable def boxWeight (R : Finset V) (B : {v // v ∈ R} → Set ℝ)
    (x : V → ℝ) : ℝ :=
  ∏ v, oneIndicator (coordSet R B v) (x v)

private lemma coordinate_measurable (R : Finset V) (B : {v // v ∈ R} → Set ℝ)
    (hB : ∀ r, MeasurableSet (B r)) (v : V) :
    MeasurableSet (coordSet R B v) := by
  unfold coordSet
  split
  · exact hB _
  · exact MeasurableSet.univ

private lemma boxWeight_measurable (R : Finset V) (B : {v // v ∈ R} → Set ℝ)
    (hB : ∀ r, MeasurableSet (B r)) : Measurable (boxWeight R B) :=
  Finset.measurable_prod _ fun v _ =>
    (oneIndicator_measurable (coordinate_measurable R B hB v)).comp (measurable_pi_apply v)

private lemma boxWeight_bound (R : Finset V) (B : {v // v ∈ R} → Set ℝ) (x : V → ℝ) :
    |boxWeight R B x| ≤ 1 :=
  prod_abs (Finset.univ : Finset V) (fun (v : V) (y : V → ℝ) => oneIndicator (coordSet R B v) (y v))
    (fun v _ y => oneIndicator_bound _ (y v)) x

private lemma boxWeight_factors (E : Finset (Sym2 V)) (R : Finset V)
    (B : {v // v ∈ R} → Set ℝ) (hB : ∀ r, MeasurableSet (B r)) :
    Factorable E (boxWeight R B) := by
  intro a b _ _ z
  refine ⟨fun u => ∏ v ∈ Finset.univ.erase b, oneIndicator (coordSet R B v) (update z a u v),
    oneIndicator (coordSet R B b), ?_, oneIndicator_measurable (coordinate_measurable R B hB b),
    ?_, oneIndicator_bound _, ?_⟩
  · exact Finset.measurable_prod _ fun v _ =>
      (oneIndicator_measurable (coordinate_measurable R B hB v)).comp
        ((measurable_pi_apply v).comp (measurable_update z))
  · intro u
    exact prod_abs (Finset.univ.erase b)
      (fun v u => oneIndicator (coordSet R B v) (update z a u v))
      (fun v _ u => oneIndicator_bound _ (update z a u v)) u
  · intro u t
    unfold boxWeight
    rw [← Finset.prod_erase_mul Finset.univ
      (fun v => oneIndicator (coordSet R B v) (update (update z a u) b t v))
      (Finset.mem_univ b), update_self]
    congr 1
    exact Finset.prod_congr rfl (fun v hv => by rw [update_of_ne (Finset.ne_of_mem_erase hv)])

private lemma boxWeight_indicator (R : Finset V) (B : {v // v ∈ R} → Set ℝ) (x : V → ℝ) :
    boxWeight R B x =
      (Set.pi Set.univ B).indicator (fun _ => (1 : ℝ)) (fun r => x r.val) := by
  classical
  by_cases h : (fun r : {v // v ∈ R} => x r.val) ∈ Set.pi Set.univ B
  · rw [Set.indicator_of_mem h, boxWeight]
    have hx (r : {v // v ∈ R}) : x r.val ∈ B r := h r (Set.mem_univ r)
    apply Finset.prod_eq_one
    intro v _
    by_cases hv : v ∈ R
    · simpa [coordSet, hv, oneIndicator] using
        (Set.indicator_of_mem (s := B ⟨v,hv⟩) (f := fun _ => (1 : ℝ)) (hx ⟨v,hv⟩))
    · simp [coordSet, hv, oneIndicator]
  · rw [Set.indicator_of_notMem h, boxWeight]
    have h' : ¬ ∀ r : {v // v ∈ R}, x r.val ∈ B r := by
      intro hh
      exact h (fun r _ => hh r)
    obtain ⟨r,hr⟩ := not_forall.mp h'
    apply Finset.prod_eq_zero (Finset.mem_univ r.val)
    have hr' : x r.val ∉ coordSet R B r.val := by
      simpa [coordSet, r.prop] using hr
    simp [oneIndicator, hr']

private lemma weighted_box_integral (F : SimpleGraph V) [Fintype F.edgeSet]
    (R : Finset V) (B : {v // v ∈ R} → Set ℝ) (hB : ∀ r, MeasurableSet (B r)) (W : Kernel) :
    weighted F.edgeFinset (fun _ => W) (boxWeight R B) =
      ∫ x in Set.pi Set.univ B, rootedDensity F R W x ∂piμ {v // v ∈ R} := by
  let _ : IsProbabilityMeasure intervalMeasure := interval_prob
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : V => ℝ) (fun v => v ∈ R)
  have hm : MeasurePreserving e.symm ((piμ {v // v ∈ R}).prod (piμ {v // v ∉ R})) (piμ V) := by
    apply MeasurePreserving.symm e
    have hR : (@Measure.pi {v : V // v ∈ R} (fun _ => ℝ)
        (Subtype.fintype (fun v : V => v ∈ R)) (fun _ => inferInstance) (fun _ => intervalMeasure))
        = piμ {v // v ∈ R} := by
      congr 1
      exact Subsingleton.elim _ _
    have hC : (@Measure.pi {v : V // v ∉ R} (fun _ => ℝ)
        (Subtype.fintype (fun v : V => v ∉ R)) (fun _ => inferInstance) (fun _ => intervalMeasure))
        = piμ {v // v ∉ R} := by
      congr 1
    have hp := measurePreserving_piEquivPiSubtypeProd (fun _ : V => intervalMeasure) (fun v => v ∈ R)
    change MeasurePreserving e (piμ V)
      ((@Measure.pi {v : V // v ∈ R} (fun _ => ℝ)
          (Subtype.fintype (fun v : V => v ∈ R)) (fun _ => inferInstance) (fun _ => intervalMeasure)).prod
       (@Measure.pi {v : V // v ∉ R} (fun _ => ℝ)
          (Subtype.fintype (fun v : V => v ∉ R)) (fun _ => inferInstance) (fun _ => intervalMeasure))) at hp
    rw [hR, hC] at hp
    exact hp
  let f (x : V → ℝ) := boxWeight R B x * ∏ e ∈ F.edgeFinset, edgeFactor W x e
  have hi : Integrable f (piμ V) :=
    weighted_integrable _ _ (boxWeight_measurable R B hB) (boxWeight_bound R B)
  have hprod := hm.integrable_comp_of_integrable hi
  change (∫ x, f x ∂piμ V) = _
  rw [← hm.integral_comp' f, integral_prod (fun z => f (e.symm z))
      (by simpa only [Function.comp_def] using hprod),
    ← integral_indicator (MeasurableSet.pi Set.countable_univ (fun r _ => hB r))]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    have hin (y : {v // v ∉ R} → ℝ) : (fun r : {v // v ∈ R} => e.symm (x,y) r.val) = x := by
      change (e (e.symm (x,y))).1 = x
      rw [e.apply_symm_apply]
    simp only [f, boxWeight_indicator, hin, integral_const_mul]
    by_cases hx : x ∈ Set.pi Set.univ B <;> simp [hx,e,piμ,rootedDensity]

private lemma rootedMeasurable (F : SimpleGraph V) [Fintype F.edgeSet] (R : Finset V) (W : Kernel) :
    Measurable (rootedDensity F R W) := by
  let _ : IsProbabilityMeasure intervalMeasure := interval_prob
  let _ : IsProbabilityMeasure (piμ {v // v ∉ R}) :=
    inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun _ : {v // v ∉ R} => intervalMeasure)))
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : V => ℝ) (fun v => v ∈ R)
  have hm : Measurable (fun p => ∏ a ∈ F.edgeFinset, edgeFactor W (e.symm p) a) :=
    (product_measurable F.edgeFinset (fun _ => W)).comp e.symm.measurable
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := piμ {v // v ∉ R})).measurable

private lemma rootedAbs (F : SimpleGraph V) [Fintype F.edgeSet] (R : Finset V) (W : Kernel)
    (x : {v // v ∈ R} → ℝ) : |rootedDensity F R W x| ≤ 1 := by
  let _ : IsProbabilityMeasure intervalMeasure := interval_prob
  let _ : IsProbabilityMeasure (piμ {v // v ∉ R}) :=
    inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun _ : {v // v ∉ R} => intervalMeasure)))
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : V => ℝ) (fun v => v ∈ R)
  let f : ({v // v ∉ R} → ℝ) → ℝ := fun y =>
    ∏ a ∈ F.edgeFinset, edgeFactor W (e.symm (x,y)) a
  change |∫ y, f y ∂piμ {v // v ∉ R}| ≤ 1
  have hb : ∀ y, ‖f y‖ ≤ 1 := fun y => by
    simpa only [f, Real.norm_eq_abs] using
      product_abs F.edgeFinset (fun _ => W) (e.symm (x,y))
  simpa [Real.norm_eq_abs, measureReal_def] using
    (norm_integral_le_of_norm_le_const (μ := piμ {v // v ∉ R}) (ae_of_all _ hb))

/-- The cut-to-cut estimate for a finite graph and any finite root set. -/
theorem rooted_box_bound (F : SimpleGraph V) [Fintype F.edgeSet] (R : Finset V)
    (U W : Kernel) {c : ℝ} (hc : rectBound (fun z => U.value z - W.value z) c)
    (B : {v // v ∈ R} → Set ℝ) (hB : ∀ r, MeasurableSet (B r)) :
    |∫ x in Set.pi Set.univ B, rootedDensity F R U x - rootedDensity F R W x
      ∂Measure.pi (fun _ => intervalMeasure)| ≤ 4 * F.edgeFinset.card * c := by
  let _ : IsProbabilityMeasure intervalMeasure := interval_prob
  let _ : IsProbabilityMeasure (piμ {v // v ∈ R}) :=
    inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun _ : {v // v ∈ R} => intervalMeasure)))
  have h := weighted_count F.edgeFinset (fun _ he => SimpleGraph.not_isDiag_of_mem_edgeFinset he)
    U W hc (boxWeight_measurable R B hB) (boxWeight_bound R B) (boxWeight_factors _ R B hB)
  rw [weighted_box_integral F R B hB U, weighted_box_integral F R B hB W] at h
  have hInt (K : Kernel) : Integrable (rootedDensity F R K) (piμ {v // v ∈ R}) :=
    bounded_integrable _ (rootedMeasurable F R K) (rootedAbs F R K)
  rw [← integral_sub (hInt U).integrableOn (hInt W).integrableOn] at h
  exact h


end RootedCounting

theorem OMA.solution : type_of% @OMA.S_mo_407316.main := by
  intro V _ _ F _ R _ U W c hc B hB
  exact RootedCounting.rooted_box_bound F R U W hc B hB

/-
Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "{}"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright {yyyy} {name of copyright owner}

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.
-/
