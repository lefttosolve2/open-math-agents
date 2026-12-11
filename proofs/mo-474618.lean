import OMAStatements.S_mo_474618
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Baire.CompleteMetrizable

namespace PruferCounterexample

open CategoryTheory Opposite TopologicalSpace Filter Set
open scoped Topology

/-- The double Prüfer surface: an open upper half-plane `y > 0` glued to one closed lower
half-plane `v ≤ 0` for each `a : ℝ` via the blow-up charts `(u, v) ↦ (a + u * v, v)`. -/
inductive DoublePrufer : Type where
  | upper (x y : ℝ) (hy : 0 < y) : DoublePrufer
  | lower (a u v : ℝ) (hv : v ≤ 0) : DoublePrufer

noncomputable def chartFun (a : ℝ) (p : ℝ × ℝ) : DoublePrufer :=
  if h : 0 < p.2 then
    DoublePrufer.upper (a + p.1 * p.2) p.2 h
  else
    DoublePrufer.lower a p.1 p.2 (not_lt.mp h)

noncomputable def chartInv (a : ℝ) : DoublePrufer → ℝ × ℝ
  | DoublePrufer.upper x y _ => ((x - a) / y, y)
  | DoublePrufer.lower _ u v _ => (u, v)

def inChart (a : ℝ) : DoublePrufer → Prop
  | DoublePrufer.upper _ _ _ => True
  | DoublePrufer.lower b _ _ _ => b = a

def chartTarget (a : ℝ) : Set DoublePrufer := {q | inChart a q}

def isUpper : DoublePrufer → Prop
  | DoublePrufer.upper _ _ _ => True
  | DoublePrufer.lower _ _ _ _ => False

def halfOpen : Set DoublePrufer := {q | isUpper q}

noncomputable def transFun (a b : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 + (a - b) / p.2, p.2)

lemma chartFun_pos {a : ℝ} {p : ℝ × ℝ} (hp : 0 < p.2) :
    chartFun a p = DoublePrufer.upper (a + p.1 * p.2) p.2 hp :=
  dif_pos hp

lemma chartFun_nonpos {a : ℝ} {p : ℝ × ℝ} (hp : p.2 ≤ 0) :
    chartFun a p = DoublePrufer.lower a p.1 p.2 hp :=
  dif_neg (not_lt.mpr hp)

lemma chartFun_mem_target (a : ℝ) (p : ℝ × ℝ) : chartFun a p ∈ chartTarget a := by
  by_cases h : 0 < p.2
  · rw [chartFun_pos h]; trivial
  · rw [chartFun_nonpos (not_lt.mp h)]; rfl

lemma chartInv_chartFun (a : ℝ) (p : ℝ × ℝ) : chartInv a (chartFun a p) = p := by
  by_cases h : 0 < p.2
  · rw [chartFun_pos h]
    dsimp [chartInv]
    ext
    · dsimp
      have hne : p.2 ≠ 0 := ne_of_gt h
      field_simp [hne]
      ring
    · rfl
  · rw [chartFun_nonpos (not_lt.mp h)]
    rfl

lemma chartFun_chartInv {a : ℝ} {q : DoublePrufer} (hq : q ∈ chartTarget a) :
    chartFun a (chartInv a q) = q := by
  cases q with
  | upper x y hy =>
    rw [chartFun_pos (by exact hy)]
    congr 1
    dsimp [chartInv]
    have hne : y ≠ 0 := ne_of_gt hy
    field_simp [hne]
    ring
  | lower b u v hv =>
    have hb : b = a := hq
    subst hb
    rw [chartFun_nonpos (by exact hv)]
    rfl

lemma chartFun_injective (a : ℝ) : Function.Injective (chartFun a) :=
  Function.LeftInverse.injective (chartInv_chartFun a)

lemma chartTarget_inter_of_ne {a b : ℝ} (hab : a ≠ b) :
    chartTarget a ∩ chartTarget b = halfOpen := by
  ext q
  cases q with
  | upper x y hy =>
    constructor
    · intro _; trivial
    · intro _; exact ⟨trivial, trivial⟩
  | lower c u v hv =>
    constructor
    · rintro ⟨h1, h2⟩
      exact hab (h1.symm.trans h2)
    · intro h; exact h.elim

lemma chartInv_chartFun_of_pos (a b : ℝ) {p : ℝ × ℝ} (hp : 0 < p.2) :
    chartInv b (chartFun a p) = transFun a b p := by
  rw [chartFun_pos hp]
  dsimp [chartInv, transFun]
  ext
  · dsimp
    have hne : p.2 ≠ 0 := ne_of_gt hp
    field_simp [hne]
    ring
  · rfl

lemma transFun_self (a : ℝ) (p : ℝ × ℝ) : transFun a a p = p := by
  ext
  · dsimp [transFun]; simp
  · rfl

lemma contDiffOn_transFun (a b : ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (transFun a b) {p : ℝ × ℝ | 0 < p.2} := by
  refine ContDiffOn.prodMk ?_ contDiffOn_snd
  refine contDiffOn_fst.add (contDiffOn_const.div contDiffOn_snd ?_)
  intro p hp
  exact ne_of_gt hp

lemma continuousOn_transFun (a b : ℝ) :
    ContinuousOn (transFun a b) {p : ℝ × ℝ | 0 < p.2} :=
  (contDiffOn_transFun a b).continuousOn

lemma preimage_chartTarget_self (a : ℝ) : chartFun a ⁻¹' chartTarget a = Set.univ := by
  ext p
  exact iff_of_true (chartFun_mem_target a p) trivial

lemma preimage_chartTarget_of_ne {a b : ℝ} (hab : b ≠ a) :
    chartFun b ⁻¹' chartTarget a = {p : ℝ × ℝ | 0 < p.2} := by
  ext p
  by_cases h : 0 < p.2
  · constructor
    · intro _; exact h
    · intro _; change chartFun b p ∈ chartTarget a; rw [chartFun_pos h]; trivial
  · constructor
    · intro hm
      change chartFun b p ∈ chartTarget a at hm
      rw [chartFun_nonpos (not_lt.mp h)] at hm
      exact (hab hm).elim
    · intro hp; exact (h hp).elim

lemma isOpen_posHalf : IsOpen {p : ℝ × ℝ | 0 < p.2} :=
  isOpen_lt continuous_const continuous_snd

local instance doublePruferTopology : TopologicalSpace DoublePrufer where
  IsOpen W := ∀ a : ℝ, IsOpen (chartFun a ⁻¹' W)
  isOpen_univ _ := isOpen_univ
  isOpen_inter s t hs ht a := (hs a).inter (ht a)
  isOpen_sUnion S hS a := by
    rw [preimage_sUnion]
    exact isOpen_biUnion fun s hs => hS s hs a

lemma continuous_chartFun (a : ℝ) : Continuous (chartFun a) :=
  continuous_def.mpr fun _ hW => hW a

lemma isOpen_chartTarget (a : ℝ) : IsOpen (chartTarget a) := by
  intro b
  by_cases h : b = a
  · subst h; rw [preimage_chartTarget_self]; exact isOpen_univ
  · rw [preimage_chartTarget_of_ne h]; exact isOpen_posHalf

lemma isOpenMap_chartFun (a : ℝ) : IsOpenMap (chartFun a) := by
  intro V hV b
  by_cases h : b = a
  · subst h
    rwa [preimage_image_eq V (chartFun_injective b)]
  · have heq : chartFun b ⁻¹' (chartFun a '' V) =
        {p : ℝ × ℝ | 0 < p.2} ∩ transFun b a ⁻¹' V := by
      ext p
      constructor
      · rintro ⟨q, hq, hqp⟩
        have hpos : 0 < p.2 := by
          by_contra hn
          have h1 := chartFun_nonpos (a := b) (not_lt.mp hn)
          by_cases hq2 : 0 < q.2
          · rw [chartFun_pos hq2, h1] at hqp; cases hqp
          · rw [chartFun_nonpos (not_lt.mp hq2), h1] at hqp
            injection hqp with hab_eq
            exact h hab_eq.symm
        refine ⟨hpos, ?_⟩
        have : q = transFun b a p := by
          calc q = chartInv a (chartFun a q) := (chartInv_chartFun a q).symm
            _ = chartInv a (chartFun b p) := by rw [hqp]
            _ = transFun b a p := chartInv_chartFun_of_pos b a hpos
        change transFun b a p ∈ V
        rwa [← this]
      · rintro ⟨hpos, hmem⟩
        refine ⟨transFun b a p, hmem, ?_⟩
        have hpos' : 0 < (transFun b a p).2 := hpos
        rw [chartFun_pos hpos', chartFun_pos hpos]
        congr 1
        dsimp [transFun]
        have hne : p.2 ≠ 0 := ne_of_gt hpos
        field_simp [hne]
        ring
    rw [heq]
    exact (continuousOn_transFun b a).isOpen_inter_preimage isOpen_posHalf hV

lemma continuousOn_chartInv (a : ℝ) : ContinuousOn (chartInv a) (chartTarget a) := by
  intro q hq s hs
  change chartInv a ⁻¹' s ∈ nhdsWithin q (chartTarget a)
  rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
  obtain ⟨V, hVs, hVopen, hmemV⟩ := mem_nhds_iff.mp hs
  refine ⟨chartFun a '' V, ?_, ?_⟩
  · refine (isOpenMap_chartFun a V hVopen).mem_nhds ?_
    exact ⟨chartInv a q, hmemV, chartFun_chartInv hq⟩
  · rintro r ⟨⟨p, hp, rfl⟩, _⟩
    exact hVs (by rwa [chartInv_chartFun])

/-- Linear homeomorphism `ℝ × ℝ ≃L[ℝ] EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def prodEquivE2 : (ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  ((LinearEquiv.finTwoArrow ℝ ℝ).symm.trans
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.toLinearEquiv).toContinuousLinearEquiv

noncomputable def chartE (a : ℝ) :
    OpenPartialHomeomorph DoublePrufer (EuclideanSpace ℝ (Fin 2)) where
  toFun q := prodEquivE2 (chartInv a q)
  invFun v := chartFun a (prodEquivE2.symm v)
  source := chartTarget a
  target := Set.univ
  map_source' _ _ := trivial
  map_target' v _ := chartFun_mem_target a (prodEquivE2.symm v)
  left_inv' _ hq := by simp [chartFun_chartInv hq]
  right_inv' v _ := by simp [chartInv_chartFun]
  open_source := isOpen_chartTarget a
  open_target := isOpen_univ
  continuousOn_toFun := prodEquivE2.continuous.comp_continuousOn (continuousOn_chartInv a)
  continuousOn_invFun := ((continuous_chartFun a).comp prodEquivE2.symm.continuous).continuousOn

noncomputable local instance doublePruferCharted :
    ChartedSpace (EuclideanSpace ℝ (Fin 2)) DoublePrufer where
  atlas := Set.range chartE
  chartAt
    | DoublePrufer.upper _ _ _ => chartE 0
    | DoublePrufer.lower a _ _ _ => chartE a
  mem_chart_source q := by
    cases q with
    | upper _ _ _ => trivial
    | lower a _ _ _ => rfl
  chart_mem_atlas q := by
    cases q with
    | upper _ _ _ => exact ⟨0, rfl⟩
    | lower a _ _ _ => exact ⟨a, rfl⟩

lemma contDiffOn_chart_trans (a b : ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) ((chartE a).symm.trans (chartE b))
      ((chartE a).symm.trans (chartE b)).source := by
  by_cases hab : a = b
  · subst hab
    refine contDiffOn_id.congr ?_
    intro v _
    change prodEquivE2 (chartInv a (chartFun a (prodEquivE2.symm v))) = v
    simp [chartInv_chartFun]
  · have hsrc : ((chartE a).symm.trans (chartE b)).source =
        prodEquivE2.symm ⁻¹' {p : ℝ × ℝ | 0 < p.2} := by
      ext v
      have hiff : chartFun a (prodEquivE2.symm v) ∈ chartTarget b ↔
          0 < (prodEquivE2.symm v).2 :=
        iff_of_eq (congrArg (prodEquivE2.symm v ∈ ·) (preimage_chartTarget_of_ne hab))
      rw [OpenPartialHomeomorph.trans_source]
      exact ⟨fun hv => hiff.mp hv.2, fun hv => ⟨trivial, hiff.mpr hv⟩⟩
    have hfn : EqOn ((chartE a).symm.trans (chartE b))
        (fun v => prodEquivE2 (transFun a b (prodEquivE2.symm v)))
        ((chartE a).symm.trans (chartE b)).source := by
      intro v hv
      rw [hsrc] at hv
      change prodEquivE2 (chartInv b (chartFun a (prodEquivE2.symm v))) = _
      rw [chartInv_chartFun_of_pos a b hv]
    have hcd : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun v => prodEquivE2 (transFun a b (prodEquivE2.symm v)))
        ((chartE a).symm.trans (chartE b)).source := by
      rw [hsrc]
      exact prodEquivE2.contDiff.comp_contDiffOn
        ((contDiffOn_transFun a b).comp prodEquivE2.symm.contDiff.contDiffOn
          (fun _ hv => hv))
    exact hcd.congr hfn

lemma doublePrufer_smooth :
    IsManifold (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 2))) (⊤ : ℕ∞) DoublePrufer := by
  have hg : HasGroupoid DoublePrufer
      (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 2)))) := by
    refine ⟨fun {e₁ e₂} he₁ he₂ => ?_⟩
    rcases he₁ with ⟨a, rfl⟩
    rcases he₂ with ⟨b, rfl⟩
    rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
    exact ⟨by simpa [contDiffPregroupoid] using contDiffOn_chart_trans a b,
      by simpa [contDiffPregroupoid] using contDiffOn_chart_trans b a⟩
  exact IsManifold.mk' _ _ _

lemma doublePrufer_t2 : T2Space DoublePrufer := by
  constructor
  intro q₁ q₂ hne
  cases q₁ with
  | upper x₁ y₁ hy₁ =>
    cases q₂ with
    | upper x₂ y₂ hy₂ =>
      have hinj : chartInv 0 (DoublePrufer.upper x₁ y₁ hy₁) ≠
          chartInv 0 (DoublePrufer.upper x₂ y₂ hy₂) := by
        intro h
        apply hne
        have h' := congrArg (chartFun 0) h
        rwa [chartFun_chartInv (a := 0) (q := DoublePrufer.upper x₁ y₁ hy₁) trivial,
          chartFun_chartInv (a := 0) (q := DoublePrufer.upper x₂ y₂ hy₂) trivial] at h'
      obtain ⟨U, V, hUo, hVo, h1, h2, hdisj⟩ := t2_separation hinj
      refine ⟨chartFun 0 '' U, chartFun 0 '' V, isOpenMap_chartFun 0 U hUo,
        isOpenMap_chartFun 0 V hVo,
        ⟨_, h1, chartFun_chartInv (a := 0) (q := DoublePrufer.upper x₁ y₁ hy₁) trivial⟩,
        ⟨_, h2, chartFun_chartInv (a := 0) (q := DoublePrufer.upper x₂ y₂ hy₂) trivial⟩,
        Set.disjoint_image_of_injective (chartFun_injective 0) hdisj⟩
    | lower a u₂ v₂ hv₂ =>
      let U : Set DoublePrufer := chartFun 0 '' {p : ℝ × ℝ | y₁ / 2 < p.2}
      let V : Set DoublePrufer := chartFun a '' {p : ℝ × ℝ | p.2 < y₁ / 2}
      refine ⟨U, V,
        isOpenMap_chartFun 0 _ (isOpen_lt continuous_const continuous_snd),
        isOpenMap_chartFun a _ (isOpen_lt continuous_snd continuous_const),
        ⟨chartInv 0 (DoublePrufer.upper x₁ y₁ hy₁), by dsimp [chartInv]; linarith,
          chartFun_chartInv (a := 0) (q := DoublePrufer.upper x₁ y₁ hy₁) trivial⟩,
        ⟨(u₂, v₂), by dsimp; linarith, chartFun_nonpos (a := a) (p := (u₂, v₂)) hv₂⟩, ?_⟩
      rw [Set.disjoint_left]
      rintro q ⟨p, hp, rfl⟩ ⟨r, hr, hpr⟩
      have hp0 : 0 < p.2 := by dsimp at hp; linarith
      rw [chartFun_pos hp0] at hpr
      by_cases hr0 : 0 < r.2
      · rw [chartFun_pos hr0] at hpr
        injection hpr with _ hy
        dsimp at hp hr; linarith
      · rw [chartFun_nonpos (not_lt.mp hr0)] at hpr; cases hpr
  | lower a u₁ v₁ hv₁ =>
    cases q₂ with
    | upper x₂ y₂ hy₂ =>
      let U : Set DoublePrufer := chartFun a '' {p : ℝ × ℝ | p.2 < y₂ / 2}
      let V : Set DoublePrufer := chartFun 0 '' {p : ℝ × ℝ | y₂ / 2 < p.2}
      refine ⟨U, V,
        isOpenMap_chartFun a _ (isOpen_lt continuous_snd continuous_const),
        isOpenMap_chartFun 0 _ (isOpen_lt continuous_const continuous_snd),
        ⟨(u₁, v₁), by dsimp; linarith, chartFun_nonpos (a := a) (p := (u₁, v₁)) hv₁⟩,
        ⟨chartInv 0 (DoublePrufer.upper x₂ y₂ hy₂), by dsimp [chartInv]; linarith,
          chartFun_chartInv (a := 0) (q := DoublePrufer.upper x₂ y₂ hy₂) trivial⟩, ?_⟩
      rw [Set.disjoint_left]
      rintro q ⟨r, hr, rfl⟩ ⟨p, hp, hpr⟩
      have hp0 : 0 < p.2 := by dsimp at hp; linarith
      rw [chartFun_pos hp0] at hpr
      by_cases hr0 : 0 < r.2
      · rw [chartFun_pos hr0] at hpr
        injection hpr with _ hy
        dsimp at hp hr; linarith
      · rw [chartFun_nonpos (not_lt.mp hr0)] at hpr; cases hpr
    | lower b u₂ v₂ hv₂ =>
      by_cases hab : a = b
      · subst hab
        have hinj : (u₁, v₁) ≠ (u₂, v₂) := fun h => hne (by
          have h1 := congrArg Prod.fst h
          have h2 := congrArg Prod.snd h
          dsimp at h1 h2; subst h1; subst h2; rfl)
        obtain ⟨U, V, hUo, hVo, h1, h2, hdisj⟩ := t2_separation hinj
        refine ⟨chartFun a '' U, chartFun a '' V,
          isOpenMap_chartFun a U hUo, isOpenMap_chartFun a V hVo,
          ⟨(u₁, v₁), h1, chartFun_nonpos (a := a) (p := (u₁, v₁)) hv₁⟩,
          ⟨(u₂, v₂), h2, chartFun_nonpos (a := a) (p := (u₂, v₂)) hv₂⟩,
          Set.disjoint_image_of_injective (chartFun_injective a) hdisj⟩
      · let M : ℝ := max |u₁| |u₂| + 1
        have hM : 0 < M := by
          have : 0 ≤ max |u₁| |u₂| := le_trans (abs_nonneg u₁) (le_max_left _ _)
          linarith
        let ε : ℝ := |a - b| / (2 * M)
        have hε : 0 < ε := div_pos (abs_pos.mpr (sub_ne_zero.mpr hab)) (by linarith)
        let U : Set DoublePrufer := chartFun a '' (Ioo (u₁ - 1) (u₁ + 1) ×ˢ Iio ε)
        let V : Set DoublePrufer := chartFun b '' (Ioo (u₂ - 1) (u₂ + 1) ×ˢ Iio ε)
        have hv1ε : v₁ < ε := lt_of_le_of_lt hv₁ hε
        have hv2ε : v₂ < ε := lt_of_le_of_lt hv₂ hε
        refine ⟨U, V,
          isOpenMap_chartFun a _ (isOpen_Ioo.prod isOpen_Iio),
          isOpenMap_chartFun b _ (isOpen_Ioo.prod isOpen_Iio),
          ⟨(u₁, v₁), ⟨⟨by linarith, by linarith⟩, hv1ε⟩,
            chartFun_nonpos (a := a) (p := (u₁, v₁)) hv₁⟩,
          ⟨(u₂, v₂), ⟨⟨by linarith, by linarith⟩, hv2ε⟩,
            chartFun_nonpos (a := b) (p := (u₂, v₂)) hv₂⟩, ?_⟩
        rw [Set.disjoint_left]
        rintro q ⟨p, ⟨⟨hp1l, hp1r⟩, hp2⟩, rfl⟩ ⟨r, ⟨⟨hr1l, hr1r⟩, hr2⟩, hpr⟩
        by_cases hp0 : 0 < p.2
        · by_cases hr0 : 0 < r.2
          · rw [chartFun_pos hp0, chartFun_pos hr0] at hpr
            injection hpr with hxy hy
            have hab_eq : a - b = (r.1 - p.1) * p.2 := by rw [hy] at hxy; linarith
            have hp_abs : |p.1| < M := by
              rw [abs_lt]
              have h1 := le_max_left |u₁| |u₂|
              have h2 := neg_abs_le u₁
              have h3 := le_abs_self u₁
              constructor <;> linarith
            have hr_abs : |r.1| < M := by
              rw [abs_lt]
              have h1 := le_max_right |u₁| |u₂|
              have h2 := neg_abs_le u₂
              have h3 := le_abs_self u₂
              constructor <;> linarith
            have hdiff : |r.1 - p.1| < 2 * M := by
              calc |r.1 - p.1| ≤ |r.1| + |p.1| := abs_sub r.1 p.1
                _ < M + M := add_lt_add hr_abs hp_abs
                _ = 2 * M := by ring
            have hp2' : p.2 < ε := hp2
            have hlt : |a - b| < |a - b| := by
              calc |a - b| = |r.1 - p.1| * p.2 := by
                    rw [hab_eq, abs_mul, abs_of_pos hp0]
                _ < (2 * M) * ε := mul_lt_mul'' hdiff hp2' (abs_nonneg _) (le_of_lt hp0)
                _ = |a - b| := by
                    dsimp [ε]
                    have h2M : 2 * M ≠ 0 := by linarith
                    field_simp [h2M]
            exact lt_irrefl _ hlt
          · rw [chartFun_pos hp0, chartFun_nonpos (not_lt.mp hr0)] at hpr; cases hpr
        · by_cases hr0 : 0 < r.2
          · rw [chartFun_nonpos (not_lt.mp hp0), chartFun_pos hr0] at hpr; cases hpr
          · rw [chartFun_nonpos (not_lt.mp hp0), chartFun_nonpos (not_lt.mp hr0)] at hpr
            injection hpr with hab_eq
            exact hab hab_eq.symm

lemma doublePrufer_connected : ConnectedSpace DoublePrufer := by
  let base : DoublePrufer := DoublePrufer.upper 0 1 zero_lt_one
  have hcov : (⋃ a : ℝ, Set.range (chartFun a)) = Set.univ := by
    ext q
    constructor
    · intro _; trivial
    · intro _
      refine mem_iUnion.mpr ?_
      cases q with
      | upper x y hy =>
        exact ⟨0, chartInv 0 (DoublePrufer.upper x y hy),
          chartFun_chartInv (a := 0) (q := DoublePrufer.upper x y hy) trivial⟩
      | lower a u v hv =>
        exact ⟨a, (u, v), chartFun_nonpos (a := a) (p := (u, v)) hv⟩
  have hpre : PreconnectedSpace DoublePrufer := by
    refine ⟨?_⟩
    rw [← hcov]
    refine isPreconnected_iUnion ⟨base, mem_iInter.mpr fun a =>
      ⟨chartInv a base, chartFun_chartInv (a := a) (q := base) trivial⟩⟩ ?_
    intro a
    exact isPreconnected_range (continuous_chartFun a)
  exact ⟨⟨base⟩⟩

lemma not_countable_of_isOpen_nonempty_real {U : Set ℝ} (hUo : IsOpen U) (hUne : U.Nonempty) :
    ¬ U.Countable := by
  intro hc
  have hdense : ∀ x : ℝ, Dense ({x}ᶜ : Set ℝ) := by
    intro x
    rw [dense_iff_inter_open]
    intro V hVo hVne
    obtain ⟨y, hy⟩ := hVne
    by_cases hyx : y = x
    · subst hyx
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hVo y hy
      refine ⟨y + r / 2, hball ?_, by intro h; simp at h; linarith⟩
      rw [Metric.mem_ball, Real.dist_eq]
      simp only [add_sub_cancel_left]
      rw [abs_of_pos (by linarith)]
      linarith
    · exact ⟨y, hy, hyx⟩
  have : Countable U := hc.to_subtype
  have hdi : Dense (⋂ x : U, ({(x : ℝ)}ᶜ : Set ℝ)) :=
    dense_iInter_of_isOpen (fun x => isClosed_singleton.isOpen_compl) (fun x => hdense x.1)
  obtain ⟨z, hzU, hzi⟩ := (dense_iff_inter_open.mp hdi) U hUo hUne
  exact (mem_iInter.mp hzi ⟨z, hzU⟩) rfl

lemma doublePrufer_not_paracompact : ¬ ParacompactSpace DoublePrufer := by
  intro hpara
  obtain ⟨ι, v, hvo, hvcov, hvlf, hvref⟩ :=
    hpara.locallyFinite_refinement ℝ chartTarget isOpen_chartTarget (by
      ext q
      constructor
      · intro _; trivial
      · intro _
        refine mem_iUnion.mpr ?_
        cases q with
        | upper _ _ _ => exact ⟨0, trivial⟩
        | lower a _ _ _ => exact ⟨a, rfl⟩)
  have hpick : ∀ a : ℝ, ∃ i : ι,
      DoublePrufer.lower a 0 0 le_rfl ∈ v i ∧ v i ⊆ chartTarget a := by
    intro a
    have hmem : DoublePrufer.lower a 0 0 le_rfl ∈ ⋃ i, v i := by rw [hvcov]; trivial
    rcases mem_iUnion.mp hmem with ⟨i, hi⟩
    rcases hvref i with ⟨b, hb⟩
    have hba : b = a := (hb hi).symm
    subst hba
    exact ⟨i, hi, hb⟩
  choose idx hidx_mem hidx_sub using hpick
  have hidx_inj : Function.Injective idx := by
    intro a b hab
    exact hidx_sub b (hab ▸ hidx_mem a)
  have hbox : ∀ a : ℝ, ∃ n : ℕ, 0 < n ∧
      Ioo (-(1 / (n : ℝ))) (1 / (n : ℝ)) ×ˢ Ioo (-(1 / (n : ℝ))) (1 / (n : ℝ)) ⊆
        chartFun a ⁻¹' v (idx a) := by
    intro a
    have h0 : (0, 0) ∈ chartFun a ⁻¹' v (idx a) := by
      change chartFun a (0, 0) ∈ v (idx a)
      rw [chartFun_nonpos (a := a) (p := (0, 0)) le_rfl]
      exact hidx_mem a
    have hopen : IsOpen (chartFun a ⁻¹' v (idx a)) := (hvo (idx a)) a
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen (0, 0) h0
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / r)
    have hn_pos : 0 < n := by
      by_contra h0n
      have : n = 0 := Nat.eq_zero_of_not_pos h0n
      subst this; simp at hn; linarith [div_pos zero_lt_one hr]
    refine ⟨n, hn_pos, ?_⟩
    intro p ⟨⟨hp1l, hp1r⟩, ⟨hp2l, hp2r⟩⟩
    apply hball
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    have hinv : 1 / (n : ℝ) < r := by
      have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
      rw [div_lt_iff₀ hn']
      have := (div_lt_iff₀ hr).mp hn
      linarith
    constructor <;> simp only [Real.dist_eq, sub_zero, abs_lt] <;> constructor <;> linarith
  choose rad hrad_pos hrad_sub using hbox
  let bucket : ℝ → ℕ × ℤ := fun a => (rad a, ⌊a⌋)
  have hunc : ¬ Set.Countable (Set.univ : Set ℝ) :=
    not_countable_of_isOpen_nonempty_real isOpen_univ ⟨0, trivial⟩
  have hex_inf : ∃ nm : ℕ × ℤ, (bucket ⁻¹' {nm}).Infinite := by
    by_contra hall
    have hfin : ∀ nm : ℕ × ℤ, (bucket ⁻¹' {nm}).Finite := fun nm =>
      Set.not_infinite.mp fun hi => hall ⟨nm, hi⟩
    have hcov_r : (Set.univ : Set ℝ) = ⋃ nm : ℕ × ℤ, bucket ⁻¹' {nm} := by
      ext a; simp
    apply hunc
    rw [hcov_r]
    exact Set.countable_iUnion fun nm => (hfin nm).countable
  rcases hex_inf with ⟨⟨n, m⟩, hinf⟩
  have hn_pos : 0 < n := by
    obtain ⟨a, ha⟩ := hinf.nonempty
    have : rad a = n := congrArg Prod.fst ha
    rw [← this]; exact hrad_pos a
  let K : ℕ := 2 * n * n + 1
  have hK_pos : 0 < K := Nat.succ_pos _
  let subIdx : ℝ → Fin K := fun a =>
    ⟨min (K - 1) ⌊(a - (m : ℝ)) * (K : ℝ)⌋₊,
      lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt hK_pos Nat.one_pos)⟩
  have hex_k : ∃ k : Fin K, ((bucket ⁻¹' {(n, m)}) ∩ subIdx ⁻¹' {k}).Infinite := by
    by_contra hall
    have hfin : ∀ k : Fin K, ((bucket ⁻¹' {(n, m)}) ∩ subIdx ⁻¹' {k}).Finite := fun k =>
      Set.not_infinite.mp fun hi => hall ⟨k, hi⟩
    have hsub_u : bucket ⁻¹' {(n, m)} ⊆ ⋃ k : Fin K, (bucket ⁻¹' {(n, m)}) ∩ subIdx ⁻¹' {k} := by
      intro a ha
      exact mem_iUnion.mpr ⟨subIdx a, ha, rfl⟩
    exact hinf ((Set.finite_iUnion hfin).subset hsub_u)
  rcases hex_k with ⟨k, hk_inf⟩
  obtain ⟨x₀, hx₀⟩ := hk_inf.nonempty
  have hy₀ : 0 < 1 / (2 * (n : ℝ)) := div_pos zero_lt_one (by positivity)
  let q₀ : DoublePrufer := DoublePrufer.upper x₀ (1 / (2 * (n : ℝ))) hy₀
  obtain ⟨W, hW_nhds, hW_fin⟩ := hvlf q₀
  have hq₀W : q₀ ∈ W := mem_of_mem_nhds hW_nhds
  have hsub_fin : idx '' ((bucket ⁻¹' {(n, m)}) ∩ subIdx ⁻¹' {k}) ⊆ {i | (v i ∩ W).Nonempty} := by
    rintro _ ⟨a, ha, rfl⟩
    refine ⟨q₀, ?_, hq₀W⟩
    have hra : rad a = n := congrArg Prod.fst ha.1
    have hfa : ⌊a⌋ = m := congrArg Prod.snd ha.1
    have hfx₀ : ⌊x₀⌋ = m := congrArg Prod.snd hx₀.1
    have ha_lo : (m : ℝ) ≤ a := by rw [← hfa]; exact Int.floor_le a
    have ha_hi : a < (m : ℝ) + 1 := by rw [← hfa]; exact Int.lt_floor_add_one a
    have hx_lo : (m : ℝ) ≤ x₀ := by rw [← hfx₀]; exact Int.floor_le x₀
    have hx_hi : x₀ < (m : ℝ) + 1 := by rw [← hfx₀]; exact Int.lt_floor_add_one x₀
    have hK_real : (0 : ℝ) < K := Nat.cast_pos.mpr hK_pos
    have hfa_lt : ⌊(a - (m : ℝ)) * (K : ℝ)⌋₊ < K := by
      rw [Nat.floor_lt (by nlinarith)]
      nlinarith
    have hfx_lt : ⌊(x₀ - (m : ℝ)) * (K : ℝ)⌋₊ < K := by
      rw [Nat.floor_lt (by nlinarith)]
      nlinarith
    have heq_fl : ⌊(a - (m : ℝ)) * (K : ℝ)⌋₊ = ⌊(x₀ - (m : ℝ)) * (K : ℝ)⌋₊ := by
      have h1 : (subIdx a).1 = k.1 := congrArg Fin.val ha.2
      have h2 : (subIdx x₀).1 = k.1 := congrArg Fin.val hx₀.2
      dsimp [subIdx] at h1 h2
      rw [min_eq_right (Nat.le_sub_one_of_lt hfa_lt)] at h1
      rw [min_eq_right (Nat.le_sub_one_of_lt hfx_lt)] at h2
      exact h1.trans h2.symm
    have hdiff_mul : |(x₀ - a) * (K : ℝ)| < 1 := by
      set t := ⌊(x₀ - (m : ℝ)) * (K : ℝ)⌋₊
      have ht1 : (t : ℝ) ≤ (x₀ - (m : ℝ)) * (K : ℝ) := Nat.floor_le (by nlinarith)
      have ht2 : (x₀ - (m : ℝ)) * (K : ℝ) < (t : ℝ) + 1 := Nat.lt_floor_add_one _
      have ha1 : (t : ℝ) ≤ (a - (m : ℝ)) * (K : ℝ) := by
        rw [← heq_fl]; exact Nat.floor_le (by nlinarith)
      have ha2 : (a - (m : ℝ)) * (K : ℝ) < (t : ℝ) + 1 := by
        rw [← heq_fl]; exact Nat.lt_floor_add_one _
      rw [abs_lt]; constructor <;> nlinarith
    have hdiff_x : |x₀ - a| < 1 / (K : ℝ) := by
      rw [abs_mul, abs_of_pos hK_real] at hdiff_mul
      exact (lt_div_iff₀ hK_real).mpr hdiff_mul
    have hinv_K : 1 / (K : ℝ) < 1 / (2 * (n : ℝ) * (n : ℝ)) := by
      have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
      have hlt : 2 * (n : ℝ) * (n : ℝ) < (K : ℝ) := by
        dsimp [K]; push_cast; linarith
      exact one_div_lt_one_div_of_lt (by positivity) hlt
    have hdx : |x₀ - a| < 1 / (2 * (n : ℝ) * (n : ℝ)) := hdiff_x.trans hinv_K
    have hq₀_eq : q₀ = chartFun a (chartInv a q₀) :=
      (chartFun_chartInv (a := a) (q := q₀) trivial).symm
    rw [hq₀_eq]
    apply hrad_sub a
    rw [hra]
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
    have h1n : 0 < 1 / (n : ℝ) := div_pos zero_lt_one hn'
    refine ⟨?_, ?_⟩
    · simp only [chartInv, q₀, mem_Ioo]
      have hdiv : |(x₀ - a) / (1 / (2 * (n : ℝ)))| < 1 / (n : ℝ) := by
        rw [abs_div, abs_of_pos hy₀, div_lt_iff₀ hy₀]
        calc |x₀ - a| < 1 / (2 * (n : ℝ) * (n : ℝ)) := hdx
          _ = 1 / (n : ℝ) * (1 / (2 * (n : ℝ))) := by field_simp [ne_of_gt hn']
      exact abs_lt.mp hdiv
    · simp only [chartInv, q₀, mem_Ioo]
      constructor
      · linarith
      · exact one_div_lt_one_div_of_lt hn' (by linarith)
  exact (hk_inf.image hidx_inj.injOn) (hW_fin.subset hsub_fin)

/-- The presheaf of all (not necessarily continuous) real-valued functions on `M`. -/
noncomputable def allRealPresheaf (M : Type) [TopologicalSpace M] :
    TopCat.Presheaf AddCommGrpCat.{0} (TopCat.of M) where
  obj U := AddCommGrpCat.of (U.unop → ℝ)
  map f := AddCommGrpCat.ofHom
    { toFun := fun g x => g (Opens.inclusion f.unop.le x)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

noncomputable def allRealSheaf (M : Type) [TopologicalSpace M] :
    Sheaf (Opens.grothendieckTopology (TopCat.of M)) AddCommGrpCat.{0} :=
  ⟨allRealPresheaf M,
    (TopCat.Presheaf.isSheaf_iff_isSheaf_comp (forget AddCommGrpCat.{0}) _).mpr
      (TopCat.Presheaf.toType_isSheaf (TopCat.of M) ℝ)⟩

noncomputable def inclSheaf (M : Type) [TopologicalSpace M] :
    OMA.S_mo_474618.continuousRealSheaf M ⟶ allRealSheaf M :=
  ⟨{ app := fun _ => AddCommGrpCat.ofHom
        { toFun := fun (g : C(_, ℝ)) => (g : _ → ℝ)
          map_zero' := rfl
          map_add' := fun _ _ => rfl }
     naturality := fun _ _ _ => rfl }⟩

lemma mono_inclSheaf (M : Type) [TopologicalSpace M] : Mono (inclSheaf M) := by
  have h1 : ∀ U : (Opens (TopCat.of M))ᵒᵖ, Mono ((inclSheaf M).hom.app U) := by
    intro U
    rw [AddCommGrpCat.mono_iff_injective]
    intro f g h
    exact ContinuousMap.ext fun x => congrFun h x
  have h2 : Mono (inclSheaf M).hom := NatTrans.mono_of_mono_app _
  exact (sheafToPresheaf _ _).mono_of_mono_map h2

open Limits in
lemma surjective_cokernel_top_of_subsingleton_H1
    (M : Type) [TopologicalSpace M]
    (hH1 : Subsingleton (@Sheaf.H _ _ _ (OMA.S_mo_474618.continuousRealSheaf M) _
      (HasExt.standard _) 1)) :
    Function.Surjective
      ((cokernel.π (inclSheaf M)).hom.app (op (⊤ : Opens (TopCat.of M)))) := by
  let J := Opens.grothendieckTopology (TopCat.of M)
  have hm : Mono (inclSheaf M) := mono_inclSheaf M
  let _instExt : HasExt.{1} (Sheaf J AddCommGrpCat.{0}) := HasExt.standard _
  let S : ShortComplex (Sheaf J AddCommGrpCat.{0}) :=
    ShortComplex.mk (inclSheaf M) (cokernel.π (inclSheaf M)) (cokernel.condition _)
  have hS : S.ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _))
      hm inferInstance
  let Z : Sheaf J AddCommGrpCat.{0} :=
    (constantSheaf J AddCommGrpCat.{0}).obj (AddCommGrpCat.of (ULift ℤ))
  have hex := Abelian.Ext.covariant_sequence_exact₃' Z hS 0 1 rfl
  rw [ShortComplex.ab_exact_iff_function_exact] at hex
  have hT : IsTerminal (⊤ : Opens (TopCat.of M)) :=
    IsTerminal.ofUniqueHom (fun _ => homOfLE le_top) (fun _ _ => Subsingleton.elim _ _)
  intro q
  let q0 : Sheaf.H S.X₃ 0 := (Sheaf.H.equiv₀ S.X₃ hT).symm q
  have hδ : (hS.extClass.postcomp Z rfl) q0 = 0 := Subsingleton.elim _ _
  obtain ⟨f0, hf0⟩ := (hex q0).mp hδ
  refine ⟨Sheaf.H.equiv₀ S.X₂ hT f0, ?_⟩
  rw [Sheaf.H.equiv₀_naturality]
  have hmap : Sheaf.H.map S.g 0 f0 = q0 := hf0
  rw [hmap, AddEquiv.apply_symm_apply]

lemma continuous_of_cokernel_eq_zero
    {M : Type} [TopologicalSpace M] {U : Opens (TopCat.of M)}
    (f : (allRealSheaf M).obj.obj (op U))
    (hf : (Limits.cokernel.π (inclSheaf M)).hom.app (op U) f = 0) :
    Continuous (f : U → ℝ) := by
  have hm : Mono (inclSheaf M) := mono_inclSheaf M
  let S : ShortComplex (Sheaf (Opens.grothendieckTopology (TopCat.of M)) AddCommGrpCat.{0}) :=
    ShortComplex.mk (inclSheaf M) (Limits.cokernel.π (inclSheaf M)) (Limits.cokernel.condition _)
  have hS : S.ShortExact :=
    ShortComplex.ShortExact.mk'
      (ShortComplex.exact_of_g_is_cokernel _ (Limits.cokernelIsCokernel _))
      hm inferInstance
  let G := sheafToPresheaf (Opens.grothendieckTopology (TopCat.of M)) AddCommGrpCat.{0} ⋙
    (evaluation _ _).obj (op U)
  have hker := Limits.KernelFork.mapIsLimit _ hS.fIsKernel G
  have hex : (S.map G).Exact := ShortComplex.exact_of_f_is_kernel _ hker
  rw [ShortComplex.ab_exact_iff_function_exact] at hex
  obtain ⟨g, hg⟩ := (hex f).mp hf
  let g' : C(U, ℝ) := g
  have hgf : (g' : U → ℝ) = (f : U → ℝ) := hg
  rw [← hgf]
  exact g'.continuous

open Classical in
noncomputable def indQ (a : ℝ) : ℝ :=
  if a ∈ Set.range ((↑) : ℚ → ℝ) then 1 else 0

lemma doublePrufer_not_subsingleton_H1 :
    ¬ Subsingleton (@Sheaf.H _ _ _ (OMA.S_mo_474618.continuousRealSheaf DoublePrufer) _
      (HasExt.standard _) 1) := by
  classical
  intro hH1
  have hsurj := surjective_cokernel_top_of_subsingleton_H1 DoublePrufer hH1
  let X := TopCat.of DoublePrufer
  let U : ℝ → Opens X := fun a => ⟨chartTarget a, isOpen_chartTarget a⟩
  let pi := Limits.cokernel.π (inclSheaf DoublePrufer)
  let fa : ∀ a : ℝ, (U a → ℝ) := fun a q =>
    match q.1 with
    | DoublePrufer.upper _ y _ => indQ a * Real.sin (1 / y)
    | DoublePrufer.lower _ _ _ _ => 0
  let qa : ∀ a : ℝ, (Limits.cokernel (inclSheaf DoublePrufer)).obj.obj (op (U a)) :=
    fun a => pi.hom.app (op (U a)) (fa a)
  have hcompat :
      TopCat.Presheaf.IsCompatible (Limits.cokernel (inclSheaf DoublePrufer)).obj U qa := by
    intro a b
    dsimp [qa]
    have hnatL : (Limits.cokernel (inclSheaf DoublePrufer)).obj.map ((U a).infLELeft (U b)).op
        (pi.hom.app (op (U a)) (fa a)) =
        pi.hom.app (op (U a ⊓ U b))
          ((allRealSheaf DoublePrufer).obj.map ((U a).infLELeft (U b)).op (fa a)) := by
      have h := congrArg (fun m => m (fa a)) (pi.hom.naturality ((U a).infLELeft (U b)).op)
      exact h.symm
    have hnatR : (Limits.cokernel (inclSheaf DoublePrufer)).obj.map ((U a).infLERight (U b)).op
        (pi.hom.app (op (U b)) (fa b)) =
        pi.hom.app (op (U a ⊓ U b))
          ((allRealSheaf DoublePrufer).obj.map ((U a).infLERight (U b)).op (fa b)) := by
      have h := congrArg (fun m => m (fa b)) (pi.hom.naturality ((U a).infLERight (U b)).op)
      exact h.symm
    rw [hnatL, hnatR]
    have hdiff_cont : Continuous (fun q : ↑(U a ⊓ U b) =>
        fa a ⟨q.1, q.2.1⟩ - fa b ⟨q.1, q.2.2⟩) := by
      by_cases hab : a = b
      · subst hab
        simp only [sub_self]
        exact continuous_const
      · let projY : ↑(U a ⊓ U b) → ℝ := fun q => (chartInv 0 q.1).2
        have hprojY_cont : Continuous projY := by
          have hsub : ∀ q : ↑(U a ⊓ U b), q.1 ∈ chartTarget 0 := by
            rintro ⟨qval, hqmem⟩
            have hu : qval ∈ halfOpen := by
              rw [← chartTarget_inter_of_ne hab]; exact hqmem
            cases qval with
            | upper _ _ _ => trivial
            | lower _ _ _ _ => exact hu.elim
          exact continuous_snd.comp
            ((continuousOn_chartInv 0).comp_continuous continuous_subtype_val hsub)
        have hprojY_pos : ∀ q : ↑(U a ⊓ U b), 0 < projY q := by
          rintro ⟨qval, hqmem⟩
          have hu : qval ∈ halfOpen := by
            rw [← chartTarget_inter_of_ne hab]; exact hqmem
          cases qval with
          | upper x y hy => exact hy
          | lower _ _ _ _ => exact hu.elim
        have heq : (fun q : ↑(U a ⊓ U b) => fa a ⟨q.1, q.2.1⟩ - fa b ⟨q.1, q.2.2⟩) =
            fun q => (indQ a - indQ b) * Real.sin (1 / projY q) := by
          funext ⟨qval, hqmem⟩
          have hu : qval ∈ halfOpen := by
            rw [← chartTarget_inter_of_ne hab]; exact hqmem
          cases qval with
          | upper x y hy => dsimp [fa, projY, chartInv]; ring
          | lower _ _ _ _ => exact hu.elim
        rw [heq]
        exact continuous_const.mul
          (Real.continuous_sin.comp
            (continuous_const.div hprojY_cont (fun q => ne_of_gt (hprojY_pos q))))
    let g : C(↑(U a ⊓ U b), ℝ) := ⟨_, hdiff_cont⟩
    have hzero : pi.hom.app (op (U a ⊓ U b))
        ((inclSheaf DoublePrufer).hom.app (op (U a ⊓ U b)) g) = 0 := by
      have hc : (inclSheaf DoublePrufer ≫ pi) = 0 := Limits.cokernel.condition _
      exact congrArg (fun m => m.hom.app (op (U a ⊓ U b)) g) hc
    have hsub := map_sub (pi.hom.app (op (U a ⊓ U b))).hom
      ((allRealSheaf DoublePrufer).obj.map ((U a).infLELeft (U b)).op (fa a))
      ((allRealSheaf DoublePrufer).obj.map ((U a).infLERight (U b)).op (fa b))
    exact sub_eq_zero.mp (hsub.symm.trans hzero)
  have hsup : iSup U = ⊤ := by
    apply Opens.ext
    ext q
    constructor
    · intro _; trivial
    · intro _
      rw [Opens.coe_iSup]
      refine mem_iUnion.mpr ?_
      cases q with
      | upper _ _ _ => exact ⟨0, trivial⟩
      | lower a _ _ _ => exact ⟨a, rfl⟩
  let q_sup : (Limits.cokernel (inclSheaf DoublePrufer)).obj.obj (op (iSup U)) :=
    (TopCat.Sheaf.existsUnique_gluing
      (Limits.cokernel (inclSheaf DoublePrufer)) U qa hcompat).choose
  have hq_sup := (TopCat.Sheaf.existsUnique_gluing
    (Limits.cokernel (inclSheaf DoublePrufer)) U qa hcompat).choose_spec.1
  let q_top : (Limits.cokernel (inclSheaf DoublePrufer)).obj.obj (op ⊤) :=
    (Limits.cokernel (inclSheaf DoublePrufer)).obj.map (eqToHom hsup.symm).op q_sup
  obtain ⟨F, hF⟩ := hsurj q_top
  let Ffun : (⊤ : Opens X) → ℝ := F
  have hcont_a : ∀ a : ℝ, Continuous (fun q : U a => fa a q - Ffun ⟨q.1, trivial⟩) := by
    intro a
    let fa_s : (allRealSheaf DoublePrufer).obj.obj (op (U a)) := fa a
    let Fr_s : (allRealSheaf DoublePrufer).obj.obj (op (U a)) :=
      (allRealSheaf DoublePrufer).obj.map (homOfLE (le_top : U a ≤ ⊤)).op F
    have hf0 : pi.hom.app (op (U a)) (fa_s - Fr_s) = 0 := by
      change (pi.hom.app (op (U a))).hom (fa_s - Fr_s) = 0
      rw [map_sub]
      have h1 : (pi.hom.app (op (U a))).hom Fr_s = qa a := by
        have hnat := congrArg (fun m => m F) (pi.hom.naturality (homOfLE (le_top : U a ≤ ⊤)).op)
        have hF' := congrArg (fun s =>
          (Limits.cokernel (inclSheaf DoublePrufer)).obj.map
            (homOfLE (le_top : U a ≤ ⊤)).op s) hF
        calc pi.hom.app (op (U a)) Fr_s
            = (Limits.cokernel (inclSheaf DoublePrufer)).obj.map (homOfLE le_top).op
                (pi.hom.app (op ⊤) F) := hnat
          _ = (Limits.cokernel (inclSheaf DoublePrufer)).obj.map (homOfLE le_top).op q_top := hF'
          _ = (Limits.cokernel (inclSheaf DoublePrufer)).obj.map
                (homOfLE (le_iSup U a)).op q_sup := by
                dsimp [q_top]
                rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp]
                rfl
          _ = qa a := hq_sup a
      rw [h1, sub_self]
    exact continuous_of_cokernel_eq_zero (fa_s - Fr_s) hf0
  obtain ⟨a₀, ha₀⟩ : ∃ a₀ : ℝ, a₀ ∉ Set.range ((↑) : ℚ → ℝ) := by
    by_contra hall
    have hcov : (Set.univ : Set ℝ) ⊆ Set.range ((↑) : ℚ → ℝ) := fun x _ =>
      by_contra fun hx => hall ⟨x, hx⟩
    exact not_countable_of_isOpen_nonempty_real isOpen_univ ⟨0, trivial⟩
      ((Set.countable_range _).mono hcov)
  let G : {p : ℝ × ℝ // 0 < p.2} → ℝ := fun p =>
    -Ffun ⟨DoublePrufer.upper p.1.1 p.1.2 p.2, trivial⟩
  have hG_cont : Continuous G := by
    have hmap : Continuous (fun p : {p : ℝ × ℝ // 0 < p.2} =>
        (⟨DoublePrufer.upper p.1.1 p.1.2 p.2, trivial⟩ : U a₀)) := by
      refine Continuous.subtype_mk ?_ _
      have heq : (fun p : {p : ℝ × ℝ // 0 < p.2} => DoublePrufer.upper p.1.1 p.1.2 p.2) =
          fun p => chartFun 0 (p.1.1 / p.1.2, p.1.2) := by
        funext ⟨⟨x, y⟩, hy⟩
        rw [chartFun_pos (by exact hy)]
        congr 1
        dsimp
        rw [zero_add, div_mul_cancel₀ x (ne_of_gt hy)]
      rw [heq]
      refine (continuous_chartFun 0).comp ?_
      refine Continuous.prodMk ?_ (continuous_snd.comp continuous_subtype_val)
      exact (continuous_fst.comp continuous_subtype_val).div
        (continuous_snd.comp continuous_subtype_val) (fun p => ne_of_gt p.2)
    have hcomp := (hcont_a a₀).comp hmap
    have hind : indQ a₀ = 0 := if_neg ha₀
    refine hcomp.congr fun p => ?_
    dsimp [fa, G]
    rw [hind, zero_mul, zero_sub]
  let vP : ℕ → ℝ := fun k => 1 / (2 * Real.pi * (k + 1 : ℝ) + Real.pi / 2)
  let vM : ℕ → ℝ := fun k => 1 / (2 * Real.pi * (k + 1 : ℝ) - Real.pi / 2)
  have hvP_pos : ∀ k : ℕ, 0 < vP k := fun k => by
    dsimp [vP]
    have hpi : 0 < Real.pi := Real.pi_pos
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    positivity
  have hvM_pos : ∀ k : ℕ, 0 < vM k := fun k => by
    dsimp [vM]
    have hpi : 0 < Real.pi := Real.pi_pos
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    exact div_pos zero_lt_one (by nlinarith)
  have hvP_lim : Tendsto vP atTop (𝓝 0) := by
    have hinf : Tendsto (fun k : ℕ => 2 * Real.pi * (k + 1 : ℝ) + Real.pi / 2) atTop atTop := by
      refine tendsto_atTop_add_const_right _ _ ?_
      refine Tendsto.const_mul_atTop (by positivity) ?_
      exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    exact tendsto_const_nhds.div_atTop hinf
  have hvM_lim : Tendsto vM atTop (𝓝 0) := by
    have hinf : Tendsto (fun k : ℕ => 2 * Real.pi * (k + 1 : ℝ) - Real.pi / 2) atTop atTop := by
      refine tendsto_atTop_add_const_right _ _ ?_
      refine Tendsto.const_mul_atTop (by positivity) ?_
      exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    exact tendsto_const_nhds.div_atTop hinf
  have hsinP : ∀ k : ℕ, Real.sin (1 / vP k) = 1 := by
    intro k
    have hinv : 1 / vP k = Real.pi / 2 + (k + 1 : ℕ) * (2 * Real.pi) := by
      dsimp [vP]; rw [one_div_one_div]; push_cast; ring
    rw [hinv, Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]
  have hsinM : ∀ k : ℕ, Real.sin (1 / vM k) = -1 := by
    intro k
    have hinv : 1 / vM k = -(Real.pi / 2) + (k + 1 : ℕ) * (2 * Real.pi) := by
      dsimp [vM]; rw [one_div_one_div]; push_cast; ring
    rw [hinv, Real.sin_add_nat_mul_two_pi, Real.sin_neg, Real.sin_pi_div_two]
  let d : ℕ → ℝ → ℝ := fun k a =>
    G ⟨(a, vP k), hvP_pos k⟩ - G ⟨(a, vM k), hvM_pos k⟩
  have hd_cont : ∀ k : ℕ, Continuous (d k) := fun k =>
    (hG_cont.comp (Continuous.subtype_mk (continuous_id.prodMk continuous_const) _)).sub
      (hG_cont.comp (Continuous.subtype_mk (continuous_id.prodMk continuous_const) _))
  have hd_lim : ∀ a : ℝ, Tendsto (fun k => d k a) atTop (𝓝 (-2 * indQ a)) := by
    intro a
    let ha : ℝ → ℝ := fun v =>
      fa a ⟨chartFun a (0, v), chartFun_mem_target a _⟩ - Ffun ⟨chartFun a (0, v), trivial⟩
    have hha_cont : Continuous ha :=
      (hcont_a a).comp (Continuous.subtype_mk
        ((continuous_chartFun a).comp (continuous_const.prodMk continuous_id)) _)
    have hha_lim : Tendsto (fun k => ha (vP k) - ha (vM k)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k => ha (vP k)) atTop (𝓝 (ha 0)) :=
        (hha_cont.tendsto 0).comp hvP_lim
      have h2 : Tendsto (fun k => ha (vM k)) atTop (𝓝 (ha 0)) :=
        (hha_cont.tendsto 0).comp hvM_lim
      simpa using h1.sub h2
    have hsub_eq : (fun k => d k a) = fun k => (ha (vP k) - ha (vM k)) + (-2 * indQ a) := by
      funext k
      have hp : chartFun a (0, vP k) = DoublePrufer.upper a (vP k) (hvP_pos k) := by
        rw [chartFun_pos (hvP_pos k)]; simp
      have hm : chartFun a (0, vM k) = DoublePrufer.upper a (vM k) (hvM_pos k) := by
        rw [chartFun_pos (hvM_pos k)]; simp
      dsimp [ha, d, G]
      simp only [hp, hm, fa]
      rw [hsinP k, hsinM k]
      ring
    rw [hsub_eq]
    simpa using hha_lim.add_const (-2 * indQ a)
  let FN : ℕ → Set ℝ := fun N => {a : ℝ | ∀ k, N ≤ k → d k a ≤ -1}
  let GN : ℕ → Set ℝ := fun N => {a : ℝ | ∀ k, N ≤ k → -(1 / 2 : ℝ) ≤ d k a}
  have hFN_closed : ∀ N, IsClosed (FN N) := fun N => by
    have : FN N = ⋂ k : {k : ℕ // N ≤ k}, {a : ℝ | d k.1 a ≤ -1} := by
      ext a; simp [FN]
    rw [this]
    exact isClosed_iInter fun k => isClosed_le (hd_cont k.1) continuous_const
  have hGN_closed : ∀ N, IsClosed (GN N) := fun N => by
    have : GN N = ⋂ k : {k : ℕ // N ≤ k}, {a : ℝ | -(1 / 2 : ℝ) ≤ d k.1 a} := by
      ext a; simp [GN]
    rw [this]
    exact isClosed_iInter fun k => isClosed_le continuous_const (hd_cont k.1)
  have hFN_dense_compl : ∀ N, Dense (FN N)ᶜ := by
    intro N
    rw [dense_iff_inter_open]
    intro W hWo hWne
    obtain ⟨x, hx⟩ := hWne
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hWo x hx
    have hIoo_unc : ¬ (Ioo (x - r) (x + r)).Countable :=
      not_countable_of_isOpen_nonempty_real isOpen_Ioo ⟨x, by linarith, by linarith⟩
    obtain ⟨a, ha_mem, ha_irr⟩ : ∃ a ∈ Ioo (x - r) (x + r), a ∉ Set.range ((↑) : ℚ → ℝ) := by
      by_contra hall
      exact hIoo_unc ((Set.countable_range _).mono fun y hy =>
        by_contra fun hyr => hall ⟨y, hy, hyr⟩)
    have haW : a ∈ W := hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [ha_mem.1, ha_mem.2])
    have hlim0 : Tendsto (fun k => d k a) atTop (𝓝 0) := by
      have := hd_lim a; simp [indQ, ha_irr] at this; exact this
    have hev : ∀ᶠ k in atTop, -1 < d k a := hlim0.eventually (Ioi_mem_nhds (by norm_num))
    obtain ⟨k, hkd, hkN⟩ := (hev.and (eventually_ge_atTop N)).exists
    exact ⟨a, haW, fun h => not_lt_of_ge (h k hkN) hkd⟩
  have hGN_dense_compl : ∀ N, Dense (GN N)ᶜ := by
    intro N
    rw [dense_iff_inter_open]
    intro W hWo hWne
    obtain ⟨x, hx⟩ := hWne
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hWo x hx
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show x - r < x + r by linarith)
    have hqW : (q : ℝ) ∈ W := hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
    have hlim2 : Tendsto (fun k => d k q) atTop (𝓝 (-2)) := by
      have := hd_lim (q : ℝ)
      have hqmem : (q : ℝ) ∈ Set.range ((↑) : ℚ → ℝ) := ⟨q, rfl⟩
      simp [indQ, hqmem] at this
      exact this
    have hev : ∀ᶠ k in atTop, d k q < -(1 / 2 : ℝ) :=
      hlim2.eventually (Iio_mem_nhds (by norm_num))
    obtain ⟨k, hkd, hkN⟩ := (hev.and (eventually_ge_atTop N)).exists
    exact ⟨(q : ℝ), hqW, fun h => not_lt_of_ge (h k hkN) hkd⟩
  let seq : ℕ → Set ℝ := fun n => if n % 2 = 0 then (FN (n / 2))ᶜ else (GN (n / 2))ᶜ
  have hseq_open : ∀ n, IsOpen (seq n) := fun n => by
    dsimp [seq]; split_ifs
    · exact (hFN_closed _).isOpen_compl
    · exact (hGN_closed _).isOpen_compl
  have hseq_dense : ∀ n, Dense (seq n) := fun n => by
    dsimp [seq]; split_ifs
    · exact hFN_dense_compl _
    · exact hGN_dense_compl _
  have hd_inter : Dense (⋂ n, seq n) := dense_iInter_of_isOpen hseq_open hseq_dense
  obtain ⟨a, ha⟩ := hd_inter.nonempty
  rw [mem_iInter] at ha
  by_cases hq : a ∈ Set.range ((↑) : ℚ → ℝ)
  · have hlim2 : Tendsto (fun k => d k a) atTop (𝓝 (-2)) := by
      have := hd_lim a; simp [indQ, hq] at this; exact this
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (hlim2.eventually (Iic_mem_nhds (by norm_num : (-2 : ℝ) < -1)))
    have hmem := ha (2 * N)
    simp [seq, Nat.mul_div_right _ Nat.two_pos] at hmem
    exact hmem hN
  · have hlim0 : Tendsto (fun k => d k a) atTop (𝓝 0) := by
      have := hd_lim a; simp [indQ, hq] at this; exact this
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (hlim0.eventually (Ici_mem_nhds (by norm_num : -(1 / 2 : ℝ) < 0)))
    have hmem := ha (2 * N + 1)
    have hdiv : (2 * N + 1) / 2 = N := by omega
    simp [seq, hdiv] at hmem
    exact hmem hN

end PruferCounterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_474618.main) := by
  intro h
  let _ := PruferCounterexample.doublePruferTopology
  let _ := PruferCounterexample.doublePruferCharted
  have _ := PruferCounterexample.doublePrufer_t2
  have _ := PruferCounterexample.doublePrufer_connected
  have _ := PruferCounterexample.doublePrufer_smooth
  exact PruferCounterexample.doublePrufer_not_subsingleton_H1
    (h 2 PruferCounterexample.DoublePrufer
      PruferCounterexample.doublePrufer_not_paracompact 1 Nat.zero_lt_one)
