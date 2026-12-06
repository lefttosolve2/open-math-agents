import OMAStatements.S_mo_295221

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section
namespace OMAX

abbrev P := OnePoint ℂ

def fin : P → ℂ
  | (OnePoint.some x) => x
  | OnePoint.infty => 0

def inv : P → P
  | (OnePoint.some x) => if x = 0 then OnePoint.infty else ((x⁻¹ : ℂ) : P)
  | OnePoint.infty => ((0:ℂ) : P)

@[simp] lemma fin_coe (x : ℂ) : fin (x : P) = x := rfl
@[simp] lemma fin_infty : fin (OnePoint.infty : P) = 0 := rfl
@[simp] lemma inv_infty : inv (OnePoint.infty : P) = ((0:ℂ):P) := rfl
lemma inv_coe (x : ℂ) : inv (x : P) = if x = 0 then OnePoint.infty else ((x⁻¹ : ℂ) : P) := rfl
@[simp] lemma inv_zero : inv ((0:ℂ) : P) = OnePoint.infty := by simp [inv_coe]
lemma inv_coe_ne {x : ℂ} (h : x ≠ 0) : inv (x : P) = ((x⁻¹ : ℂ) : P) := by simp [inv_coe, h]

lemma continuousOn_fin : ContinuousOn fin {OnePoint.infty}ᶜ := by
  intro y hy
  induction y using OnePoint.rec with
  | infty => simp at hy
  | coe y0 =>
    apply ContinuousAt.continuousWithinAt
    rw [OnePoint.continuousAt_coe]
    exact continuous_id.continuousAt

lemma tendsto_inv_cocompact : Tendsto (fun x : ℂ => (x⁻¹)) (cocompact ℂ) (𝓝 0) := by
  have := tendsto_inv₀_cobounded (α := ℂ)
  simpa [Metric.cobounded_eq_cocompact] using this

lemma continuous_inv : Continuous inv := by
  rw [OnePoint.continuous_iff]
  constructor
  · simp only [inv_infty]
    rw [coclosedCompact_eq_cocompact]
    have h1 : ∀ᶠ x : ℂ in cocompact ℂ, x ≠ 0 := by
      have := (isCompact_singleton (x := (0:ℂ))).compl_mem_cocompact
      filter_upwards [this] with x hx using hx
    have h2 := (OnePoint.continuous_coe (X := ℂ)).continuousAt.tendsto.comp
      (tendsto_inv_cocompact)
    refine h2.congr' ?_
    filter_upwards [h1] with x hx
    simp [inv_coe_ne hx]
  · rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x = 0
    · subst hx
      simp only [ContinuousAt, inv_zero]
      rw [← nhdsNE_sup_pure]
      refine Tendsto.sup ?_ (by simpa using tendsto_pure_nhds (fun x : ℂ => inv (x : P)) 0)
      have h0 : Tendsto (fun x:ℂ => x⁻¹) (𝓝[≠] 0) (cocompact ℂ) := by
        rw [← Metric.cobounded_eq_cocompact]
        simpa using tendsto_zpow_nhdsNE_zero_cobounded (α := ℂ) (m := -1) (by norm_num)
      have h2 := (OnePoint.tendsto_coe_infty (X := ℂ)).comp
        (by rw [coclosedCompact_eq_cocompact]; exact h0)
      refine h2.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      simp [inv_coe_ne hx]
    · have : (fun y : ℂ => inv (y : P)) =ᶠ[𝓝 x] (fun y : ℂ => ((y⁻¹ : ℂ) : P)) := by
        filter_upwards [isOpen_ne.mem_nhds hx] with y hy
        exact inv_coe_ne hy
      exact ((OnePoint.continuous_coe.continuousAt).comp (continuousAt_inv₀ hx)).congr this.symm


lemma P_cases (x : P) : x = OnePoint.infty ∨ ∃ v : ℂ, x = (v : P) := by
  induction x using OnePoint.rec with
  | infty => exact Or.inl rfl
  | coe v => exact Or.inr ⟨v, rfl⟩

lemma inv_eq_infty_iff (x : P) : inv x = OnePoint.infty ↔ x = ((0:ℂ):P) := by
  rcases P_cases x with rfl | ⟨v, rfl⟩
  · simp
  · by_cases hv : v = 0
    · subst hv; simp
    · rw [inv_coe_ne hv]; simp [hv]

lemma inv_inv (x : P) : inv (inv x) = x := by
  rcases P_cases x with rfl | ⟨v, rfl⟩
  · simp
  · by_cases hv : v = 0
    · subst hv; simp
    · rw [inv_coe_ne hv, inv_coe_ne (inv_ne_zero hv), _root_.inv_inv]

lemma coe_ne_infty (v : ℂ) : (v : P) ≠ OnePoint.infty := OnePoint.coe_ne_infty v

/-- The blow-up of `ℂ × ℙ¹` at `(0, 0)`, as a set of triples `(z, w, ℓ)`. -/
def Cond (x : ℂ × P × P) : Prop :=
  (x.2.1 = OnePoint.infty → x.2.2 = OnePoint.infty) ∧
  ∀ w0 : ℂ, x.2.1 = (w0 : P) →
    (x.2.2 = OnePoint.infty → x.1 = 0) ∧ ∀ v : ℂ, x.2.2 = (v : P) → w0 = v * x.1

universe u

def M : Type u := {x : (ℂ × P × P) × PUnit.{u+1} // Cond x.1}

instance : TopologicalSpace M.{u} := by unfold M; infer_instance
instance : T2Space M.{u} := by unfold M; infer_instance

variable {x : M.{u}}

def M.z (x : M.{u}) : ℂ := (show {x : (ℂ × P × P) × PUnit.{u+1} // Cond x.1} from x).1.1.1
def M.w (x : M.{u}) : P := (show {x : (ℂ × P × P) × PUnit.{u+1} // Cond x.1} from x).1.1.2.1
def M.l (x : M.{u}) : P := (show {x : (ℂ × P × P) × PUnit.{u+1} // Cond x.1} from x).1.1.2.2

lemma M.cond (x : M.{u}) : Cond (x.z, x.w, x.l) :=
  (show {x : (ℂ × P × P) × PUnit.{u+1} // Cond x.1} from x).2

def M.mk (z : ℂ) (w l : P) (h : Cond (z, w, l)) : M.{u} := ⟨((z, w, l), PUnit.unit), h⟩

@[simp] lemma M.mk_z (z : ℂ) (w l : P) (h) : (M.mk.{u} z w l h).z = z := rfl
@[simp] lemma M.mk_w (z : ℂ) (w l : P) (h) : (M.mk.{u} z w l h).w = w := rfl
@[simp] lemma M.mk_l (z : ℂ) (w l : P) (h) : (M.mk.{u} z w l h).l = l := rfl

lemma M.ext' {x y : M.{u}} (h1 : x.z = y.z) (h2 : x.w = y.w) (h3 : x.l = y.l) : x = y := by
  apply Subtype.ext
  apply Prod.ext
  · exact Prod.ext h1 (Prod.ext h2 h3)
  · rfl

lemma M.continuous_z : Continuous (M.z.{u}) :=
  continuous_fst.comp (continuous_fst.comp continuous_subtype_val)
lemma M.continuous_w : Continuous (M.w.{u}) :=
  continuous_fst.comp (continuous_snd.comp (continuous_fst.comp continuous_subtype_val))
lemma M.continuous_l : Continuous (M.l.{u}) :=
  continuous_snd.comp (continuous_snd.comp (continuous_fst.comp continuous_subtype_val))

lemma M.continuous_mk {X : Type*} [TopologicalSpace X] {fz : X → ℂ} {fw fl : X → P}
    (h : ∀ p, Cond (fz p, fw p, fl p))
    (hz : Continuous fz) (hw : Continuous fw) (hl : Continuous fl) :
    Continuous (fun p => M.mk.{u} (fz p) (fw p) (fl p) (h p)) := by
  apply Continuous.subtype_mk
  exact (hz.prodMk (hw.prodMk hl)).prodMk continuous_const

abbrev E2 := Fin 2 → ℂ


lemma cont_vec {X : Type*} [TopologicalSpace X] {f g : X → ℂ} {s : Set X}
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) :
    ContinuousOn (fun p => (![f p, g p] : E2)) s := by
  apply continuousOn_pi.2
  intro i; fin_cases i
  · simpa using hf
  · simpa using hg

lemma vec_eta (p : E2) : (![p 0, p 1] : E2) = p := by
  funext i; fin_cases i <;> rfl

lemma isOpen_ne_pt (y : P) : IsOpen {x : P | x ≠ y} := isOpen_ne

lemma condA (a b : ℂ) : Cond (a, ((b * a : ℂ) : P), ((b : ℂ) : P)) :=
  ⟨fun h => absurd h (coe_ne_infty _), fun w0 hw0 =>
      ⟨fun h => absurd h (coe_ne_infty _), fun v hv => by
        simp only [OnePoint.coe_eq_coe] at hw0 hv; subst hw0; subst hv; rfl⟩⟩

def chartA : OpenPartialHomeomorph M.{u} E2 where
  toFun x := ![x.z, fin x.l]
  invFun p := M.mk (p 0) ((p 1 * p 0 : ℂ) : P) ((p 1 : ℂ) : P) (condA (p 0) (p 1))
  source := {x | x.l ≠ OnePoint.infty}
  target := univ
  map_source' := fun _ _ => mem_univ _
  map_target' := fun p _ => coe_ne_infty (p 1)
  left_inv' := by
    intro x hx
    simp only [mem_ofPred_eq] at hx
    obtain ⟨c1, c2⟩ := x.cond
    simp only at c1 c2
    rcases P_cases x.l with h | ⟨v, hv⟩
    · exact absurd h hx
    rcases P_cases x.w with hw | ⟨w0, hw⟩
    · exact absurd (c1 hw) hx
    have := (c2 w0 hw).2 v hv
    apply M.ext' <;> simp [hv, hw, this]
  right_inv' := by
    intro p _
    change (![p 0, fin ((p 1 : ℂ) : P)] : E2) = p
    rw [fin_coe, vec_eta]
  open_source := (isOpen_ne_pt _).preimage M.continuous_l
  open_target := isOpen_univ
  continuousOn_toFun := cont_vec M.continuous_z.continuousOn
    (continuousOn_fin.comp M.continuous_l.continuousOn (fun x hx => hx))
  continuousOn_invFun := by
    apply Continuous.continuousOn
    apply M.continuous_mk
    · exact continuous_apply 0
    · exact OnePoint.continuous_coe.comp ((continuous_apply 1).mul (continuous_apply 0))
    · exact OnePoint.continuous_coe.comp (continuous_apply 1)


lemma condB (c d : ℂ) : Cond (c * d, ((d : ℂ) : P), inv ((c : ℂ) : P)) := by
  refine ⟨fun h => absurd h (coe_ne_infty _), fun w0 hw0 => ⟨fun h => ?_, fun v hv => ?_⟩⟩
  · rw [inv_eq_infty_iff, OnePoint.coe_eq_coe] at h
    simp [h]
  · simp only [OnePoint.coe_eq_coe] at hw0; subst hw0
    by_cases hc : c = 0
    · subst hc; simp at hv
    · rw [inv_coe_ne hc, OnePoint.coe_eq_coe] at hv
      simp only at hv ⊢
      rw [← hv]; field_simp

def chartB : OpenPartialHomeomorph M.{u} E2 where
  toFun x := ![fin (inv x.l), fin x.w]
  invFun p := M.mk (p 0 * p 1) ((p 1 : ℂ) : P) (inv ((p 0 : ℂ) : P)) (condB (p 0) (p 1))
  source := {x | x.w ≠ OnePoint.infty ∧ x.l ≠ ((0:ℂ):P)}
  target := univ
  map_source' := fun _ _ => mem_univ _
  map_target' := fun p _ => by
    refine ⟨coe_ne_infty (p 1), ?_⟩
    change inv ((p 0 : ℂ) : P) ≠ ((0:ℂ):P)
    by_cases h : p 0 = 0
    · rw [h, inv_zero]; exact (coe_ne_infty _).symm
    · rw [inv_coe_ne h, Ne, OnePoint.coe_eq_coe]; exact inv_ne_zero h
  left_inv' := by
    intro x hx
    obtain ⟨hx1, hx2⟩ := hx
    obtain ⟨c1, c2⟩ := x.cond
    simp only at c1 c2
    rcases P_cases x.w with hw | ⟨w0, hw⟩
    · exact absurd hw hx1
    obtain ⟨c3, c4⟩ := c2 w0 hw
    rcases P_cases x.l with hl | ⟨v, hv⟩
    · have hz := c3 hl
      apply M.ext' <;> simp [hl, hw, hz]
    · have hv0 : v ≠ 0 := by rintro rfl; exact hx2 hv
      have := c4 v hv
      apply M.ext'
      · simp only [M.mk_z, hv, hw, inv_coe_ne hv0, fin_coe, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, this]
        field_simp
      · simp [hw]
      · simp [hv, inv_coe_ne hv0, inv_coe_ne (inv_ne_zero hv0)]
  right_inv' := by
    intro p _
    change (![fin (inv (inv ((p 0 : ℂ) : P))), fin ((p 1 : ℂ) : P)] : E2) = p
    rw [inv_inv, fin_coe, fin_coe, vec_eta]
  open_source := ((isOpen_ne_pt _).preimage M.continuous_w).inter
    ((isOpen_ne_pt _).preimage M.continuous_l)
  open_target := isOpen_univ
  continuousOn_toFun := by
    apply cont_vec
    · refine continuousOn_fin.comp (continuous_inv.comp M.continuous_l).continuousOn ?_
      intro x hx h
      exact hx.2 ((inv_eq_infty_iff _).1 h)
    · exact continuousOn_fin.comp M.continuous_w.continuousOn (fun x hx => hx.1)
  continuousOn_invFun := by
    apply Continuous.continuousOn
    apply M.continuous_mk
    · exact (continuous_apply 0).mul (continuous_apply 1)
    · exact OnePoint.continuous_coe.comp (continuous_apply 1)
    · exact continuous_inv.comp (OnePoint.continuous_coe.comp (continuous_apply 0))

lemma condC (z w' : ℂ) : Cond (z, inv ((w' : ℂ) : P), inv (((w' * z) : ℂ) : P)) := by
  refine ⟨fun h => ?_, fun w0 hw0 => ⟨fun h => ?_, fun v hv => ?_⟩⟩
  · rw [inv_eq_infty_iff, OnePoint.coe_eq_coe] at h
    simp [h]
  · rw [inv_eq_infty_iff, OnePoint.coe_eq_coe] at h
    have hw : w' ≠ 0 := by rintro rfl; simp at hw0
    simpa [hw] using h
  · have hw : w' ≠ 0 := by rintro rfl; simp at hw0
    rw [inv_coe_ne hw, OnePoint.coe_eq_coe] at hw0
    have hwz : w' * z ≠ 0 := by rintro h; rw [h] at hv; simp at hv
    rw [inv_coe_ne hwz, OnePoint.coe_eq_coe] at hv
    have hz : z ≠ 0 := by rintro rfl; simp at hwz
    simp only
    rw [← hw0, ← hv]; field_simp

def chartC : OpenPartialHomeomorph M.{u} E2 where
  toFun x := ![x.z, fin (inv x.w)]
  invFun p := M.mk (p 0) (inv ((p 1 : ℂ) : P)) (inv (((p 1 * p 0) : ℂ) : P)) (condC (p 0) (p 1))
  source := {x | x.w ≠ ((0:ℂ):P)}
  target := univ
  map_source' := fun _ _ => mem_univ _
  map_target' := fun p _ => by
    change inv ((p 1 : ℂ) : P) ≠ ((0:ℂ):P)
    by_cases h : p 1 = 0
    · rw [h, inv_zero]; exact (coe_ne_infty _).symm
    · rw [inv_coe_ne h, Ne, OnePoint.coe_eq_coe]; exact inv_ne_zero h
  left_inv' := by
    intro x hx
    simp only [mem_ofPred_eq] at hx
    obtain ⟨c1, c2⟩ := x.cond
    simp only at c1 c2
    rcases P_cases x.w with hw | ⟨w0, hw⟩
    · have hl := c1 hw
      apply M.ext' <;> simp [hl, hw]
    · have hw0 : w0 ≠ 0 := by rintro rfl; exact hx hw
      obtain ⟨c3, c4⟩ := c2 w0 hw
      apply M.ext'
      · simp
      · simp [hw, inv_coe_ne hw0, inv_coe_ne (inv_ne_zero hw0)]
      · rcases P_cases x.l with hl | ⟨v, hv⟩
        · have hz := c3 hl
          simp [hl, hw, hz, inv_coe_ne hw0]
        · have := c4 v hv
          have hz : x.z ≠ 0 := by rintro h; rw [h] at this; simp at this; exact hw0 this
          have hv0 : v ≠ 0 := by rintro rfl; simp at this; exact hw0 this
          simp only [M.mk_l, hw, hv, inv_coe_ne hw0, fin_coe, Matrix.cons_val_zero,
            Matrix.cons_val_one]
          rw [inv_coe_ne (mul_ne_zero (inv_ne_zero hw0) hz), OnePoint.coe_eq_coe, this]
          field_simp
  right_inv' := by
    intro p _
    change (![p 0, fin (inv (inv ((p 1 : ℂ) : P)))] : E2) = p
    rw [inv_inv, fin_coe, vec_eta]
  open_source := (isOpen_ne_pt _).preimage M.continuous_w
  open_target := isOpen_univ
  continuousOn_toFun := by
    apply cont_vec M.continuous_z.continuousOn
    refine continuousOn_fin.comp (continuous_inv.comp M.continuous_w).continuousOn ?_
    intro x hx h
    exact hx ((inv_eq_infty_iff _).1 h)
  continuousOn_invFun := by
    apply Continuous.continuousOn
    apply M.continuous_mk
    · exact continuous_apply 0
    · exact continuous_inv.comp (OnePoint.continuous_coe.comp (continuous_apply 1))
    · exact continuous_inv.comp (OnePoint.continuous_coe.comp
        ((continuous_apply 1).mul (continuous_apply 0)))


open Classical in
instance instCS : ChartedSpace E2 M.{u} where
  atlas := {chartA, chartB, chartC}
  chartAt x := if x.l ≠ OnePoint.infty then chartA else
    if x.w ≠ OnePoint.infty then chartB else chartC
  mem_chart_source x := by
    by_cases h1 : x.l ≠ OnePoint.infty
    · rw [if_pos h1]; exact h1
    · rw [if_neg h1]
      rw [not_not] at h1
      by_cases h2 : x.w ≠ OnePoint.infty
      · rw [if_pos h2]; exact ⟨h2, by rw [h1]; exact (coe_ne_infty _).symm⟩
      · rw [if_neg h2]
        rw [not_not] at h2
        change x.w ≠ _
        rw [h2]; exact (coe_ne_infty _).symm
  chart_mem_atlas x := by
    simp only [mem_insert_iff, mem_singleton_iff]
    split_ifs <;> simp

lemma cdo_vec {f g : E2 → ℂ} {s : Set E2}
    (hf : ContDiffOn ℂ ω f s) (hg : ContDiffOn ℂ ω g s) :
    ContDiffOn ℂ ω (fun p => (![f p, g p] : E2)) s := by
  apply contDiffOn_pi.2
  intro i; fin_cases i
  · simpa using hf
  · simpa using hg

lemma trans_aux (e e' : OpenPartialHomeomorph M.{u} E2) (S : Set E2) (F : E2 → E2)
    (hS : ∀ p, e.symm p ∈ e'.source → p ∈ S ∧ e' (e.symm p) = F p)
    (hF : ContDiffOn ℂ ω F S) :
    ContDiffOn ℂ ω (𝓘(ℂ, E2) ∘ (e.symm ≫ₕ e') ∘ 𝓘(ℂ, E2).symm)
      (𝓘(ℂ, E2).symm ⁻¹' (e.symm ≫ₕ e').source ∩ range 𝓘(ℂ, E2)) := by
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.id_comp,
    Function.comp_id, preimage_id_eq, id_eq, range_id, inter_univ]
  refine (hF.mono ?_).congr ?_
  · intro p hp
    exact (hS p hp.2).1
  · intro p hp
    exact (hS p hp.2).2

lemma cd0 : ContDiff ℂ ω (fun p : E2 => p 0) := contDiff_apply ℂ ℂ _
lemma cd1 : ContDiff ℂ ω (fun p : E2 => p 1) := contDiff_apply ℂ ℂ _

lemma cdo_inv {f : E2 → ℂ} {s : Set E2} (hf : ContDiff ℂ ω f) (h : ∀ p ∈ s, f p ≠ 0) :
    ContDiffOn ℂ ω (fun p => (f p)⁻¹) s := hf.contDiffOn.inv h

instance instMfd : IsManifold 𝓘(ℂ, E2) ω M.{u} := by
  apply isManifold_of_contDiffOn
  intro e e' he he'
  simp only [atlas] at he he'
  rcases he with rfl | rfl | rfl <;> rcases he' with rfl | rfl | rfl

  · exact trans_aux _ _ univ id (fun p _ => ⟨trivial, chartA.right_inv (mem_univ p)⟩) contDiffOn_id
  · refine trans_aux _ _ {p | p 1 ≠ 0} (fun p => ![(p 1)⁻¹, p 1 * p 0]) (fun p hp => ?_) ?_
    · have h : p 1 ≠ 0 := by
        intro h0; apply hp.2; change ((p 1 : ℂ):P) = _; rw [h0]
      refine ⟨h, ?_⟩
      change (![fin (inv ((p 1 : ℂ) : P)), fin ((p 1 * p 0 : ℂ) : P)] : E2) = _
      rw [inv_coe_ne h]; rfl
    · exact cdo_vec (cdo_inv cd1 (fun p hp => hp)) (cd1.mul cd0).contDiffOn
  · refine trans_aux _ _ {p | p 1 * p 0 ≠ 0} (fun p => ![p 0, (p 1 * p 0)⁻¹]) (fun p hp => ?_) ?_
    · have h : p 1 * p 0 ≠ 0 := by
        intro h0; apply hp; change ((p 1 * p 0 : ℂ):P) = _; rw [h0]
      refine ⟨h, ?_⟩
      change (![p 0, fin (inv ((p 1 * p 0 : ℂ) : P))] : E2) = _
      rw [inv_coe_ne h]; rfl
    · exact cdo_vec cd0.contDiffOn (cdo_inv (cd1.mul cd0) (fun p hp => hp))
  · refine trans_aux _ _ {p | p 0 ≠ 0} (fun p => ![p 0 * p 1, (p 0)⁻¹]) (fun p hp => ?_) ?_
    · have h : p 0 ≠ 0 := by
        intro h0; apply hp; change inv ((p 0 : ℂ):P) = _; rw [h0, inv_zero]
      refine ⟨h, ?_⟩
      change (![p 0 * p 1, fin (inv ((p 0 : ℂ) : P))] : E2) = _
      rw [inv_coe_ne h]; rfl
    · exact cdo_vec (cd0.mul cd1).contDiffOn (cdo_inv cd0 (fun p hp => hp))
  · exact trans_aux _ _ univ id (fun p _ => ⟨trivial, chartB.right_inv (mem_univ p)⟩) contDiffOn_id
  · refine trans_aux _ _ {p | p 1 ≠ 0} (fun p => ![p 0 * p 1, (p 1)⁻¹]) (fun p hp => ?_) ?_
    · have h : p 1 ≠ 0 := by
        intro h0; apply hp; change ((p 1 : ℂ):P) = _; rw [h0]
      refine ⟨h, ?_⟩
      change (![p 0 * p 1, fin (inv ((p 1 : ℂ) : P))] : E2) = _
      rw [inv_coe_ne h]; rfl
    · exact cdo_vec (cd0.mul cd1).contDiffOn (cdo_inv cd1 (fun p hp => hp))
  · refine trans_aux _ _ {p | p 1 * p 0 ≠ 0} (fun p => ![p 0, (p 1 * p 0)⁻¹]) (fun p hp => ?_) ?_
    · have h : p 1 * p 0 ≠ 0 := by
        intro h0; apply hp; change inv ((p 1 * p 0 : ℂ):P) = _; rw [h0, inv_zero]
      refine ⟨h, ?_⟩
      change (![p 0, fin (inv ((p 1 * p 0 : ℂ) : P))] : E2) = _
      rw [inv_coe_ne h]; rfl
    · exact cdo_vec cd0.contDiffOn (cdo_inv (cd1.mul cd0) (fun p hp => hp))
  · refine trans_aux _ _ {p | p 1 ≠ 0} (fun p => ![p 1 * p 0, (p 1)⁻¹]) (fun p hp => ?_) ?_
    · have h : p 1 ≠ 0 := by
        intro h0; apply hp.1; change inv ((p 1 : ℂ):P) = _; rw [h0, inv_zero]
      refine ⟨h, ?_⟩
      change (![fin (inv (inv ((p 1 * p 0 : ℂ) : P))), fin (inv ((p 1 : ℂ) : P))] : E2) = _
      rw [inv_inv, inv_coe_ne h]; rfl
    · exact cdo_vec (cd1.mul cd0).contDiffOn (cdo_inv cd1 (fun p hp => hp))
  · exact trans_aux _ _ univ id (fun p _ => ⟨trivial, chartC.right_inv (mem_univ p)⟩) contDiffOn_id


open Classical in
lemma chartAt_of_l {x : M.{u}} (h : x.l ≠ OnePoint.infty) : chartAt E2 x = chartA := by
  show (if x.l ≠ OnePoint.infty then chartA else _) = _
  rw [if_pos h]

open Classical in
lemma chartAt_of_w {x : M.{u}} (h : x.l = OnePoint.infty) (h' : x.w ≠ OnePoint.infty) :
    chartAt E2 x = chartB := by
  show (if x.l ≠ OnePoint.infty then chartA else
    if x.w ≠ OnePoint.infty then chartB else chartC) = _
  rw [if_neg (not_not.2 h), if_pos h']

open Classical in
lemma chartAt_of_inf {x : M.{u}} (h : x.l = OnePoint.infty) (h' : x.w = OnePoint.infty) :
    chartAt E2 x = chartC := by
  show (if x.l ≠ OnePoint.infty then chartA else
    if x.w ≠ OnePoint.infty then chartB else chartC) = _
  rw [if_neg (not_not.2 h), if_neg (not_not.2 h')]

lemma chartAt_mem (x : M.{u}) : chartAt E2 x = chartA ∨ chartAt E2 x = chartB ∨
    chartAt E2 x = chartC := by
  by_cases h1 : x.l ≠ OnePoint.infty
  · exact Or.inl (chartAt_of_l h1)
  rw [not_not] at h1
  by_cases h2 : x.w ≠ OnePoint.infty
  · exact Or.inr (Or.inl (chartAt_of_w h1 h2))
  rw [not_not] at h2
  exact Or.inr (Or.inr (chartAt_of_inf h1 h2))

@[simp] lemma inv_one_P : inv ((1:ℂ):P) = ((1:ℂ):P) := by
  rw [inv_coe_ne one_ne_zero, inv_one]

@[simp] lemma A_symm_z (p : E2) : (chartA.symm p : M.{u}).z = p 0 := rfl
@[simp] lemma A_symm_w (p : E2) : (chartA.symm p : M.{u}).w = ((p 1 * p 0 : ℂ) : P) := rfl
@[simp] lemma A_symm_l (p : E2) : (chartA.symm p : M.{u}).l = ((p 1 : ℂ) : P) := rfl
@[simp] lemma B_symm_z (p : E2) : (chartB.symm p : M.{u}).z = p 0 * p 1 := rfl
@[simp] lemma B_symm_w (p : E2) : (chartB.symm p : M.{u}).w = ((p 1 : ℂ) : P) := rfl
@[simp] lemma B_symm_l (p : E2) : (chartB.symm p : M.{u}).l = inv ((p 0 : ℂ) : P) := rfl
@[simp] lemma C_symm_z (p : E2) : (chartC.symm p : M.{u}).z = p 0 := rfl
@[simp] lemma C_symm_w (p : E2) : (chartC.symm p : M.{u}).w = inv ((p 1 : ℂ) : P) := rfl
@[simp] lemma C_symm_l (p : E2) : (chartC.symm p : M.{u}).l = inv ((p 1 * p 0 : ℂ) : P) := rfl
@[simp] lemma A_apply (x : M.{u}) : chartA x = ![x.z, fin x.l] := rfl
@[simp] lemma B_apply (x : M.{u}) : chartB x = ![fin (inv x.l), fin x.w] := rfl
@[simp] lemma C_apply (x : M.{u}) : chartC x = ![x.z, fin (inv x.w)] := rfl

def pA : M.{u} := chartA.symm 0
def pB : M.{u} := chartB.symm 0
def pC : M.{u} := chartC.symm 0

instance : SecondCountableTopology M.{u} := by
  apply ChartedSpace.secondCountable_of_countable_cover E2 (s := {pA, pB, pC})
  · apply eq_univ_of_forall
    intro x
    simp only [mem_insert_iff, mem_singleton_iff, iUnion_iUnion_eq_or_left, iUnion_iUnion_eq_left,
      mem_union]
    rw [chartAt_of_l (x := pA) (coe_ne_infty _),
      chartAt_of_w (x := pB) (by simp [pB]) (by simp [pB]),
      chartAt_of_inf (x := pC) (by simp [pC]) (by simp [pC])]
    have := mem_chart_source E2 x
    rcases chartAt_mem x with h | h | h <;> rw [h] at this <;> simp [this]
  · exact (Set.toFinite _).countable

lemma univ_eq : (univ : Set M.{u}) = range chartA.symm ∪ range chartB.symm ∪ range chartC.symm := by
  apply (eq_univ_of_forall _).symm
  intro x
  have := mem_chart_source E2 x
  rcases chartAt_mem x with h | h | h <;> rw [h] at this
  · exact Or.inl (Or.inl ⟨_, chartA.left_inv this⟩)
  · exact Or.inl (Or.inr ⟨_, chartB.left_inv this⟩)
  · exact Or.inr ⟨_, chartC.left_inv this⟩

lemma contA : Continuous (chartA.symm : E2 → M.{u}) := continuousOn_univ.1 chartA.continuousOn_symm
lemma contB : Continuous (chartB.symm : E2 → M.{u}) := continuousOn_univ.1 chartB.continuousOn_symm
lemma contC : Continuous (chartC.symm : E2 → M.{u}) := continuousOn_univ.1 chartC.continuousOn_symm

lemma isConnected_univ_M : IsConnected (univ : Set M.{u}) := by
  rw [univ_eq]
  have hA : IsConnected (range (chartA.symm : E2 → M.{u})) := isConnected_range contA
  have hB : IsConnected (range (chartB.symm : E2 → M.{u})) := isConnected_range contB
  have hC : IsConnected (range (chartC.symm : E2 → M.{u})) := isConnected_range contC
  have e1 : (chartA.symm ![0, 1] : M.{u}) = chartB.symm ![1, 0] := by
    apply M.ext' <;> simp
  have e2 : (chartA.symm ![1, 1] : M.{u}) = chartC.symm ![1, 1] := by
    apply M.ext' <;> simp
  refine IsConnected.union ⟨chartA.symm ![1, 1], Or.inl ⟨_, rfl⟩, ⟨_, e2.symm⟩⟩ ?_ hC
  exact IsConnected.union ⟨chartA.symm ![0, 1], ⟨_, rfl⟩, ⟨_, e1.symm⟩⟩ hA hB


lemma mem_atlasA : chartA ∈ atlas E2 M.{u} := Or.inl rfl
lemma mem_atlasB : chartB ∈ atlas E2 M.{u} := Or.inr (Or.inl rfl)
lemma mem_atlasC : chartC ∈ atlas E2 M.{u} := Or.inr (Or.inr rfl)

lemma symm_smooth {e : OpenPartialHomeomorph M.{u} E2} (he : e ∈ atlas E2 M.{u})
    (ht : e.target = univ) : ContMDiff 𝓘(ℂ, E2) 𝓘(ℂ, E2) ω e.symm := by
  have := contMDiffOn_symm_of_mem_maximalAtlas (I := 𝓘(ℂ, E2)) (n := ω)
    (IsManifold.subset_maximalAtlas he)
  rw [ht] at this
  exact contMDiffOn_univ.1 this

lemma comp_symm_contDiff {F : M.{u} → ℂ} (hF : ContMDiff 𝓘(ℂ, E2) 𝓘(ℂ, ℂ) ω F)
    {e : OpenPartialHomeomorph M.{u} E2} (he : e ∈ atlas E2 M.{u}) (ht : e.target = univ) :
    ContDiff ℂ ω (F ∘ e.symm) :=
  contMDiff_iff_contDiff.1 (hF.comp (symm_smooth he ht))

lemma contMDiff_M_of {F : M.{u} → ℂ}
    (hA : ContDiff ℂ ω (F ∘ chartA.symm)) (hB : ContDiff ℂ ω (F ∘ chartB.symm))
    (hC : ContDiff ℂ ω (F ∘ chartC.symm)) : ContMDiff 𝓘(ℂ, E2) 𝓘(ℂ, ℂ) ω F := by
  intro x
  have key : ∀ e : OpenPartialHomeomorph M.{u} E2, e ∈ atlas E2 M.{u} → x ∈ e.source →
      ContDiff ℂ ω (F ∘ e.symm) → ContMDiffAt 𝓘(ℂ, E2) 𝓘(ℂ, ℂ) ω F x := by
    intro e he hx hc
    have h1 : ContMDiffOn 𝓘(ℂ, E2) 𝓘(ℂ, E2) ω e e.source :=
      contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas he)
    have h2 : ContMDiffOn 𝓘(ℂ, E2) 𝓘(ℂ, ℂ) ω ((F ∘ e.symm) ∘ e) e.source :=
      (contMDiff_iff_contDiff.2 hc).comp_contMDiffOn h1
    have h3 : ContMDiffOn 𝓘(ℂ, E2) 𝓘(ℂ, ℂ) ω F e.source :=
      h2.congr (fun y hy => by simp [e.left_inv hy])
    exact h3.contMDiffAt (e.open_source.mem_nhds hx)
  have hx := mem_chart_source E2 x
  rcases chartAt_mem x with h | h | h <;> rw [h] at hx
  · exact key _ mem_atlasA hx hA
  · exact key _ mem_atlasB hx hB
  · exact key _ mem_atlasC hx hC

lemma smooth_z : ContMDiff 𝓘(ℂ, E2) 𝓘(ℂ, ℂ) ω (M.z.{u}) := by
  apply contMDiff_M_of
  · exact cd0
  · exact cd0.mul cd1
  · exact cd0

def sM (z : ℂ) : M.{u} := chartC.symm ![z, 0]

lemma smooth_sM : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, E2) ω (sM.{u}) := by
  have h1 := symm_smooth (e := (chartC : OpenPartialHomeomorph M.{u} E2)) mem_atlasC rfl
  have h2 : ContDiff ℂ ω (fun z : ℂ => (![z, 0] : E2)) := by
    have : (fun z : ℂ => (![z, 0] : E2)) = (fun z : ℂ => z • (![1, 0] : E2)) := by
      funext z i; fin_cases i <;> simp
    rw [this]
    exact contDiff_id.smul contDiff_const
  exact h1.comp (contMDiff_iff_contDiff.2 h2)

abbrev T : TopologicalSpace.Opens M.{u} := ⊤

def ι (x : M.{u}) : T.{u} := ⟨x, trivial⟩

lemma toTop {g : ℂ → M.{u}} (hg : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, E2) ω g) :
    ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, E2) ω (fun y => ι (g y)) := by
  intro y
  rw [contMDiffAt_iff_target]
  have := hg y
  rw [contMDiffAt_iff_target] at this
  refine ⟨?_, this.2⟩
  exact (Continuous.subtype_mk hg.continuous _).continuousAt

lemma toTopM : ContMDiff 𝓘(ℂ, E2) 𝓘(ℂ, E2) ω (ι.{u}) := by
  intro y
  rw [contMDiffAt_iff_target]
  have := (contMDiff_id : ContMDiff 𝓘(ℂ, E2) 𝓘(ℂ, E2) ω (id : M.{u} → M.{u})) y
  rw [contMDiffAt_iff_target] at this
  refine ⟨?_, this.2⟩
  exact (Continuous.subtype_mk continuous_id _).continuousAt


lemma M.tendsto_of {α : Type*} {l : Filter α} {g : α → M.{u}} {x : M.{u}}
    (hz : Tendsto (fun a => (g a).z) l (𝓝 x.z)) (hw : Tendsto (fun a => (g a).w) l (𝓝 x.w))
    (hl : Tendsto (fun a => (g a).l) l (𝓝 x.l)) : Tendsto g l (𝓝 x) := by
  have hind : Topology.IsInducing
      (fun x : M.{u} => (show {x : (ℂ × P × P) × PUnit.{u+1} // Cond x.1} from x).1) :=
    Topology.IsInducing.subtypeVal
  rw [hind.tendsto_nhds_iff]
  refine Tendsto.prodMk_nhds (hz.prodMk_nhds (hw.prodMk_nhds hl)) ?_
  have : (fun a => (show {x : (ℂ × P × P) × PUnit.{u+1} // Cond x.1} from g a).1.2) =
      fun _ => (show {x : (ℂ × P × P) × PUnit.{u+1} // Cond x.1} from x).1.2 :=
    funext fun _ => Subsingleton.elim _ _
  rw [this]; exact tendsto_const_nhds

lemma tendsto_coe_cocompact : Tendsto (fun b : ℂ => (b : P)) (cocompact ℂ) (𝓝 OnePoint.infty) := by
  rw [← coclosedCompact_eq_cocompact]; exact OnePoint.tendsto_coe_infty

lemma line_contDiff (z : ℂ) : ContDiff ℂ ω (fun b : ℂ => (![z, b] : E2)) := by
  have : (fun b : ℂ => (![z, b] : E2)) = (fun b : ℂ => (![z, 0] : E2) + b • (![0, 1] : E2)) := by
    funext b i; fin_cases i <;> simp
  rw [this]
  exact contDiff_const.add (contDiff_id.smul contDiff_const)

lemma liouville_line {F : M.{u} → ℂ} (hF : ContMDiff 𝓘(ℂ, E2) 𝓘(ℂ, ℂ) ω F)
    {e : OpenPartialHomeomorph M.{u} E2} (he : e ∈ atlas E2 M.{u}) (ht : e.target = univ)
    (z : ℂ) (L : M.{u}) (hL : Tendsto (fun b => e.symm ![z, b]) (cocompact ℂ) (𝓝 L)) (b : ℂ) :
    F (e.symm ![z, b]) = F L := by
  have h1 : Differentiable ℂ (fun b => F (e.symm ![z, b])) :=
    ((comp_symm_contDiff hF he ht).comp (line_contDiff z)).differentiable (by simp)
  exact h1.apply_eq_of_tendsto_cocompact b
    ((hF.continuous.tendsto L).comp hL)

lemma limC : Tendsto (fun d => (chartB.symm ![0, d] : M.{u})) (cocompact ℂ) (𝓝 (sM 0)) := by
  apply M.tendsto_of
  · simp [sM]
  · simpa [sM] using tendsto_coe_cocompact
  · simp [sM]

lemma limA0 : Tendsto (fun b => (chartA.symm ![0, b] : M.{u})) (cocompact ℂ)
    (𝓝 (chartB.symm ![0, 0])) := by
  apply M.tendsto_of
  · simp
  · simp
  · simpa using tendsto_coe_cocompact

lemma limA {z : ℂ} (hz : z ≠ 0) : Tendsto (fun b => (chartA.symm ![z, b] : M.{u})) (cocompact ℂ)
    (𝓝 (sM z)) := by
  apply M.tendsto_of
  · simp [sM]
  · simp only [A_symm_w, sM, C_symm_w]
    simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, inv_zero]
    exact tendsto_coe_cocompact.comp (Homeomorph.mulRight₀ z hz).isClosedEmbedding.tendsto_cocompact
  · simpa [sM] using tendsto_coe_cocompact

lemma fiber_const {F : M.{u} → ℂ} (hF : ContMDiff 𝓘(ℂ, E2) 𝓘(ℂ, ℂ) ω F) (x : M.{u}) :
    F x = F (sM x.z) := by
  have hB0 : ∀ d, F (chartB.symm ![0, d]) = F (sM 0) :=
    liouville_line hF mem_atlasB rfl 0 _ limC
  obtain ⟨c1, c2⟩ := x.cond
  simp only at c1 c2
  rcases P_cases x.l with hl | ⟨v, hv⟩
  · rcases P_cases x.w with hw | ⟨d, hd⟩
    · congr 1
      apply M.ext' <;> simp [sM, hw, hl]
    · have hz := (c2 d hd).1 hl
      have : x = chartB.symm ![0, d] := by
        apply M.ext' <;> simp [hz, hd, hl]
      rw [this, hB0]
      simp
  · have hx : x = chartA.symm ![x.z, v] := by
      rcases P_cases x.w with hw | ⟨w0, hw⟩
      · exact absurd (c1 hw) (by rw [hv]; exact coe_ne_infty v)
      have := (c2 w0 hw).2 v hv
      apply M.ext' <;> simp [hv, hw, this]
    by_cases hz : x.z = 0
    · rw [hx, liouville_line hF mem_atlasA rfl _ _ (by rw [hz]; exact limA0)]
      rw [hB0, A_symm_z]; simp [hz]
    · rw [hx, liouville_line hF mem_atlasA rfl _ _ (limA hz)]
      simp


abbrev Holo := OMA.S_mo_295221.HolomorphicFunctions 2 T.{u}

def sT (z : ℂ) : T.{u} := ι (sM z)
lemma smooth_sT : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, E2) ω (sT.{u}) := toTop smooth_sM

def πT (x : T.{u}) : ℂ := x.1.z
lemma smooth_πT : ContMDiff 𝓘(ℂ, E2) 𝓘(ℂ, ℂ) ω (πT.{u}) := smooth_z.comp contMDiff_subtype_val

lemma contDiff_deriv_omega {g : ℂ → ℂ} (hg : ContDiff ℂ ω g) : ContDiff ℂ ω (deriv g) := by
  rw [contDiff_omega_iff_analyticOnNhd] at hg ⊢
  exact hg.deriv

lemma phi_contDiff (f : Holo.{u}) : ContDiff ℂ ω (fun z => f (sT z)) :=
  contMDiff_iff_contDiff.1 (f.contMDiff.comp smooth_sT)

lemma phi_diff (f : Holo.{u}) : Differentiable ℂ (fun z => f (sT z)) :=
  (phi_contDiff f).differentiable (by simp)

def Dfun (f : Holo.{u}) : Holo.{u} :=
  ⟨fun x => deriv (fun z => f (sT z)) (πT x),
    (contMDiff_iff_contDiff.2 (contDiff_deriv_omega (phi_contDiff f))).comp smooth_πT⟩

@[simp] lemma Dfun_apply (f : Holo.{u}) (x : T.{u}) :
    Dfun f x = deriv (fun z => f (sT z)) (πT x) := rfl

lemma fiberT (f : Holo.{u}) (x : T.{u}) : f x = f (sT (πT x)) := by
  have := fiber_const (F := fun y => f (ι y)) (f.contMDiff.comp toTopM) x.1
  exact this

def D : Derivation ℂ Holo.{u} Holo.{u} where
  toFun := Dfun
  map_add' f g := by
    ext x
    simp only [Dfun_apply, ContMDiffMap.coe_add, Pi.add_apply]
    exact deriv_add (phi_diff f _) (phi_diff g _)
  map_smul' c f := by
    ext x
    simp only [Dfun_apply, ContMDiffMap.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    exact deriv_const_mul c (phi_diff f _)
  map_one_eq_zero' := by
    ext x
    simp
  leibniz' f g := by
    ext x
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Dfun_apply, smul_eq_mul, ContMDiffMap.coe_mul,
      ContMDiffMap.coe_add, Pi.mul_apply, Pi.add_apply]
    rw [deriv_fun_mul (phi_diff f _) (phi_diff g _)]
    rw [fiberT f x, fiberT g x]
    ring


def πH : Holo.{u} := ⟨πT, smooth_πT⟩

lemma D_πH (x : T.{u}) : (D πH) x = 1 := by
  show deriv (fun z => πT (sT z)) (πT x) = 1
  have : (fun z => πT.{u} (sT z)) = fun z => z := by
    funext z; simp [πT, sT, ι, sM]
  rw [this, deriv_id'']

def q : M.{u} := chartB.symm 0

lemma hasMFDeriv_z_q : HasMFDerivAt 𝓘(ℂ, E2) 𝓘(ℂ, ℂ) (M.z.{u}) q 0 := by
  have hq : chartAt E2 (q : M.{u}) = chartB := chartAt_of_w (by simp [q]) (by simp [q])
  refine ⟨smooth_z.continuous.continuousAt, ?_⟩
  simp only [writtenInExtChartAt, extChartAt, hq, OpenPartialHomeomorph.extend,
    modelWithCornersSelf_coe, range_id]
  have key : HasFDerivAt (fun p : E2 => p 0 * p 1) (0 : E2 →L[ℂ] ℂ) 0 := by
    have h0 : HasFDerivAt (fun p : E2 => p 0)
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 0) (0 : E2) :=
      hasFDerivAt_apply 0 0
    have h1 : HasFDerivAt (fun p : E2 => p 1)
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 1) (0 : E2) :=
      hasFDerivAt_apply 1 0
    refine (h0.mul h1).congr_fderiv ?_
    ext v
    simp
  have e1 : (chartB : M.{u} → E2) q = 0 := chartB.right_inv (mem_univ _)
  have hf : (↑((chartAt ℂ q.z).toPartialEquiv ≫ 𝓘(ℂ, ℂ).toPartialEquiv) ∘
        M.z ∘ ↑(chartB.toPartialEquiv ≫ 𝓘(ℂ, E2).toPartialEquiv).symm) =
      fun p : E2 => p 0 * p 1 := by
    funext p
    simp [chartB, chartAt_self_eq]
  have hp : (chartB.toPartialEquiv ≫ 𝓘(ℂ, E2).toPartialEquiv) q = 0 := e1
  rw [hf, hp]
  exact key.hasFDerivWithinAt

end OMAX
end

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_295221.main) := by
  intro h
  obtain ⟨X, -, hX⟩ := h 2 OMAX.M OMAX.T (by simpa using OMAX.isConnected_univ_M) OMAX.D
  have h1 := hX OMAX.πH (OMAX.ι OMAX.q)
  rw [OMAX.D_πH] at h1
  have hval := ((contMDiff_subtype_val (I := 𝓘(ℂ, OMAX.E2)) (n := ω) (U := OMAX.T)
    (M := OMAX.M)).mdifferentiableAt (x := OMAX.ι OMAX.q) (by simp)).hasMFDerivAt
  have hc := OMAX.hasMFDeriv_z_q.comp (OMAX.ι OMAX.q) hval
  have h2 : mfderiv 𝓘(ℂ, OMAX.E2) 𝓘(ℂ, ℂ) (OMAX.πH : OMAX.T → ℂ) (OMAX.ι OMAX.q) = 0 := by
    have : ((OMAX.πH : OMAX.Holo) : OMAX.T → ℂ) = OMAX.M.z ∘ Subtype.val := rfl
    rw [this, hc.mfderiv]
    rfl
  rw [h2] at h1
  exact one_ne_zero (α := ℂ) h1
