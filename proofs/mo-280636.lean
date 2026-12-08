import OMAStatements.S_mo_280636
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Finsupp.Fintype
import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Bases
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Separation.Hausdorff

open scoped BigOperators
open OMA.S_mo_280636 Set Filter Topology

namespace Mo280636

/-! ### Section 1: Product Smooth Manifolds, Corner Calculus, and Facet Permutation -/

noncomputable def vecAppend {p q : ℕ} (u : Fin p → ℝ) (v : Fin q → ℝ) : Fin (p + q) → ℝ :=
  Fin.append u v

def vecLeft {p q : ℕ} (w : Fin (p + q) → ℝ) : Fin p → ℝ :=
  fun i => w (Fin.castAdd q i)

def vecRight {p q : ℕ} (w : Fin (p + q) → ℝ) : Fin q → ℝ :=
  fun j => w (Fin.natAdd p j)

lemma vecLeft_append {p q : ℕ} (u : Fin p → ℝ) (v : Fin q → ℝ) :
    vecLeft (vecAppend u v) = u := by
  ext i; simp [vecLeft, vecAppend]

lemma vecRight_append {p q : ℕ} (u : Fin p → ℝ) (v : Fin q → ℝ) :
    vecRight (vecAppend u v) = v := by
  ext j; simp [vecRight, vecAppend]

lemma vecAppend_split {p q : ℕ} (w : Fin (p + q) → ℝ) :
    vecAppend (vecLeft w) (vecRight w) = w := by
  ext k; obtain ⟨i, rfl⟩ | ⟨j, rfl⟩ := Fin.addCases (m := p) (n := q)
    (motive := fun k => (∃ i, k = Fin.castAdd q i) ∨ (∃ j, k = Fin.natAdd p j))
    (fun i => Or.inl ⟨i, rfl⟩) (fun j => Or.inr ⟨j, rfl⟩) k <;>
    simp [vecAppend, vecLeft, vecRight]

noncomputable def vecSplitHomeo (p q : ℕ) :
    ((Fin p → ℝ) × (Fin q → ℝ)) ≃ₜ (Fin (p + q) → ℝ) where
  toFun uv := vecAppend uv.1 uv.2
  invFun w := (vecLeft w, vecRight w)
  left_inv uv := Prod.ext (vecLeft_append uv.1 uv.2) (vecRight_append uv.1 uv.2)
  right_inv := vecAppend_split
  continuous_toFun := continuous_pi fun k =>
    Fin.addCases (m := p) (n := q)
      (motive := fun k => Continuous fun uv : (Fin p → ℝ) × (Fin q → ℝ) =>
        vecAppend uv.1 uv.2 k)
      (fun i => by
        have : (fun uv : (Fin p → ℝ) × (Fin q → ℝ) => vecAppend uv.1 uv.2 (Fin.castAdd q i)) =
            fun uv => uv.1 i := by ext uv; simp [vecAppend]
        rw [this]; exact (continuous_apply i).comp continuous_fst)
      (fun j => by
        have : (fun uv : (Fin p → ℝ) × (Fin q → ℝ) => vecAppend uv.1 uv.2 (Fin.natAdd p j)) =
            fun uv => uv.2 j := by ext uv; simp [vecAppend]
        rw [this]; exact (continuous_apply j).comp continuous_snd) k
  continuous_invFun := Continuous.prodMk
    (continuous_pi fun i => continuous_apply (Fin.castAdd q i))
    (continuous_pi fun j => continuous_apply (Fin.natAdd p j))

lemma contDiff_vecLeft (p q : ℕ) :
    ContDiff ℝ ⊤ (vecLeft : (Fin (p + q) → ℝ) → (Fin p → ℝ)) :=
  contDiff_pi.mpr fun i => contDiff_apply ℝ ℝ (Fin.castAdd q i)

lemma contDiff_vecRight (p q : ℕ) :
    ContDiff ℝ ⊤ (vecRight : (Fin (p + q) → ℝ) → (Fin q → ℝ)) :=
  contDiff_pi.mpr fun j => contDiff_apply ℝ ℝ (Fin.natAdd p j)

lemma contDiffOn_vecAppend {k p q : ℕ} {W : Set (Fin k → ℝ)}
    {f : (Fin k → ℝ) → (Fin p → ℝ)} {g : (Fin k → ℝ) → (Fin q → ℝ)}
    (hf : ContDiffOn ℝ ⊤ f W) (hg : ContDiffOn ℝ ⊤ g W) :
    ContDiffOn ℝ ⊤ (fun x => vecAppend (f x) (g x)) W :=
  contDiffOn_pi.mpr fun r =>
    Fin.addCases (m := p) (n := q)
      (motive := fun r => ContDiffOn ℝ ⊤ (fun x => vecAppend (f x) (g x) r) W)
      (fun i => by
        have : (fun x => vecAppend (f x) (g x) (Fin.castAdd q i)) = fun x => f x i := by
          ext x; simp [vecAppend]
        rw [this]; exact (contDiff_apply ℝ ℝ i).comp_contDiffOn hf)
      (fun j => by
        have : (fun x => vecAppend (f x) (g x) (Fin.natAdd p j)) = fun x => g x j := by
          ext x; simp [vecAppend]
        rw [this]; exact (contDiff_apply ℝ ℝ j).comp_contDiffOn hg) r

lemma vecAppend_mem_quadrant {p q : ℕ} {u : Fin p → ℝ} {v : Fin q → ℝ}
    (hu : u ∈ Quadrant p) (hv : v ∈ Quadrant q) :
    vecAppend u v ∈ Quadrant (p + q) := fun k =>
  Fin.addCases (m := p) (n := q)
    (motive := fun k => 0 ≤ vecAppend u v k)
    (fun i => by simpa [vecAppend] using hu i)
    (fun j => by simpa [vecAppend] using hv j) k

lemma vecLeft_mem_quadrant {p q : ℕ} {w : Fin (p + q) → ℝ} (hw : w ∈ Quadrant (p + q)) :
    vecLeft w ∈ Quadrant p := fun i => hw (Fin.castAdd q i)

lemma vecRight_mem_quadrant {p q : ℕ} {w : Fin (p + q) → ℝ} (hw : w ∈ Quadrant (p + q)) :
    vecRight w ∈ Quadrant q := fun j => hw (Fin.natAdd p j)

noncomputable def quadSplitHomeo (p q : ℕ) :
    (Quadrant p × Quadrant q) ≃ₜ Quadrant (p + q) where
  toFun uv := ⟨vecAppend uv.1.1 uv.2.1, vecAppend_mem_quadrant uv.1.2 uv.2.2⟩
  invFun w := (⟨vecLeft w.1, vecLeft_mem_quadrant w.2⟩,
    ⟨vecRight w.1, vecRight_mem_quadrant w.2⟩)
  left_inv _ := Prod.ext (Subtype.ext (vecLeft_append _ _)) (Subtype.ext (vecRight_append _ _))
  right_inv w := Subtype.ext (vecAppend_split w.1)
  continuous_toFun := Continuous.subtype_mk
    ((vecSplitHomeo p q).continuous_toFun.comp
      (continuous_subtype_val.prodMap continuous_subtype_val)) _
  continuous_invFun := Continuous.prodMk
    (Continuous.subtype_mk ((contDiff_vecLeft p q).continuous.comp continuous_subtype_val) _)
    (Continuous.subtype_mk ((contDiff_vecRight p q).continuous.comp continuous_subtype_val) _)

noncomputable def smoothProd (X Y : SmoothManifold) : SmoothManifold :=
  letI := X.top; letI := Y.top
  have := X.hausdorff; have := Y.hausdorff
  have := X.secondCountable; have := Y.secondCountable
  { dim := X.dim + Y.dim
    Carrier := X.Carrier × Y.Carrier
    top := instTopologicalSpaceProd
    hausdorff := inferInstance
    secondCountable := inferInstance
    atlas := {θ | ∃ ψ₁ ∈ X.atlas, ∃ ψ₂ ∈ Y.atlas,
      θ = (ψ₁.prod ψ₂).transHomeomorph (vecSplitHomeo X.dim Y.dim)}
    cover := fun ⟨x, y⟩ => by
      obtain ⟨ψ₁, h₁, hx⟩ := X.cover x
      obtain ⟨ψ₂, h₂, hy⟩ := Y.cover y
      exact ⟨_, ⟨ψ₁, h₁, ψ₂, h₂, rfl⟩, hx, hy⟩
    compat := by
      have half : ∀ {θ₁ θ₂ : OpenPartialHomeomorph (X.Carrier × Y.Carrier)
          (Fin (X.dim + Y.dim) → ℝ)},
          (∃ ψ₁ ∈ X.atlas, ∃ ψ₂ ∈ Y.atlas,
            θ₁ = (ψ₁.prod ψ₂).transHomeomorph (vecSplitHomeo X.dim Y.dim)) →
          (∃ η₁ ∈ X.atlas, ∃ η₂ ∈ Y.atlas,
            θ₂ = (η₁.prod η₂).transHomeomorph (vecSplitHomeo X.dim Y.dim)) →
          ContDiffOn ℝ ⊤ (θ₂ ∘ θ₁.symm) (θ₁.target ∩ θ₁.symm ⁻¹' θ₂.source) := by
        rintro _ _ ⟨ψ₁, hψ₁, ψ₂, hψ₂, rfl⟩ ⟨η₁, hη₁, η₂, hη₂, rfl⟩
        have hc₁ := (X.compat ψ₁ hψ₁ η₁ hη₁).1
        have hc₂ := (Y.compat ψ₂ hψ₂ η₂ hη₂).1
        let S := ((ψ₁.prod ψ₂).transHomeomorph (vecSplitHomeo X.dim Y.dim)).target ∩
          ((ψ₁.prod ψ₂).transHomeomorph (vecSplitHomeo X.dim Y.dim)).symm ⁻¹'
            ((η₁.prod η₂).transHomeomorph (vecSplitHomeo X.dim Y.dim)).source
        have h1 : ContDiffOn ℝ ⊤ (fun w => η₁ (ψ₁.symm (vecLeft w))) S :=
          hc₁.comp (contDiff_vecLeft X.dim Y.dim).contDiffOn
            (fun w hw => ⟨hw.1.1, hw.2.1⟩)
        have h2 : ContDiffOn ℝ ⊤ (fun w => η₂ (ψ₂.symm (vecRight w))) S :=
          hc₂.comp (contDiff_vecRight X.dim Y.dim).contDiffOn
            (fun w hw => ⟨hw.1.2, hw.2.2⟩)
        exact contDiffOn_vecAppend h1 h2
      intro θ₁ h₁ θ₂ h₂; exact ⟨half h₁ h₂, half h₂ h₁⟩ }

noncomputable def smoothFst (X Y : SmoothManifold) :
    ManifoldSmoothMap (smoothProd X Y) X where
  toFun := Prod.fst
  continuous_toFun := @continuous_fst _ _ X.top Y.top
  smooth_in_charts := by
    rintro _ ⟨ψ₁, hψ₁, ψ₂, _, rfl⟩ η₁ hη₁
    exact (X.compat ψ₁ hψ₁ η₁ hη₁).1.comp (contDiff_vecLeft X.dim Y.dim).contDiffOn
      (fun w hw => ⟨hw.1.1, hw.2⟩)

noncomputable def smoothSnd (X Y : SmoothManifold) :
    ManifoldSmoothMap (smoothProd X Y) Y where
  toFun := Prod.snd
  continuous_toFun := @continuous_snd _ _ X.top Y.top
  smooth_in_charts := by
    rintro _ ⟨ψ₁, _, ψ₂, hψ₂, rfl⟩ η₂ hη₂
    exact (Y.compat ψ₂ hψ₂ η₂ hη₂).1.comp (contDiff_vecRight X.dim Y.dim).contDiffOn
      (fun w hw => ⟨hw.1.2, hw.2⟩)

noncomputable def smoothPair {W X Y : SmoothManifold}
    (f : ManifoldSmoothMap W X) (g : ManifoldSmoothMap W Y) :
    ManifoldSmoothMap W (smoothProd X Y) where
  toFun w := (f.toFun w, g.toFun w)
  continuous_toFun := @Continuous.prodMk _ _ _ X.top Y.top W.top _ _
    f.continuous_toFun g.continuous_toFun
  smooth_in_charts := by
    rintro ψ hψ _ ⟨η₁, hη₁, η₂, hη₂, rfl⟩
    refine contDiffOn_vecAppend
      ((f.smooth_in_charts ψ hψ η₁ hη₁).mono fun u hu => ⟨hu.1, hu.2.1⟩)
      ((g.smooth_in_charts ψ hψ η₂ hη₂).mono fun u hu => ⟨hu.1, hu.2.2⟩)

noncomputable def smoothComp {X Y Z : SmoothManifold}
    (g : ManifoldSmoothMap Y Z) (f : ManifoldSmoothMap X Y) :
    ManifoldSmoothMap X Z where
  toFun := g.toFun ∘ f.toFun
  continuous_toFun := g.continuous_toFun.comp f.continuous_toFun
  smooth_in_charts := by
    intro ψ₁ h₁ ψ₃ h₃ x hx
    obtain ⟨ψ₂, h₂, hfx⟩ := Y.cover (f.toFun (ψ₁.symm x))
    let U : Set (Fin X.dim → ℝ) :=
      ψ₁.target ∩ ψ₁.symm ⁻¹' (f.toFun ⁻¹' (ψ₂.source ∩ g.toFun ⁻¹' ψ₃.source))
    have hUopen : IsOpen U := by
      have hsub : IsOpen (f.toFun ⁻¹' (ψ₂.source ∩ g.toFun ⁻¹' ψ₃.source)) :=
        (ψ₂.open_source.inter (ψ₃.open_source.preimage g.continuous_toFun)).preimage
          f.continuous_toFun
      exact ψ₁.symm.isOpen_inter_preimage hsub
    have hxU : x ∈ U := ⟨hx.1, hfx, hx.2⟩
    have hcf : ContDiffOn ℝ ⊤ (ψ₂ ∘ f.toFun ∘ ψ₁.symm) U :=
      (f.smooth_in_charts ψ₁ h₁ ψ₂ h₂).mono fun u hu => ⟨hu.1, hu.2.1⟩
    have hcg : ContDiffOn ℝ ⊤ (ψ₃ ∘ g.toFun ∘ ψ₂.symm)
        (ψ₂.target ∩ ψ₂.symm ⁻¹' (g.toFun ⁻¹' ψ₃.source)) :=
      g.smooth_in_charts ψ₂ h₂ ψ₃ h₃
    have hcomp : ContDiffOn ℝ ⊤ ((ψ₃ ∘ g.toFun ∘ ψ₂.symm) ∘ (ψ₂ ∘ f.toFun ∘ ψ₁.symm)) U :=
      hcg.comp hcf fun u hu =>
        ⟨ψ₂.map_source hu.2.1, by change g.toFun (ψ₂.symm (ψ₂ (f.toFun (ψ₁.symm u)))) ∈ ψ₃.source; rw [ψ₂.left_inv hu.2.1]; exact hu.2.2⟩
    have heq : EqOn (ψ₃ ∘ (g.toFun ∘ f.toFun) ∘ ψ₁.symm)
        ((ψ₃ ∘ g.toFun ∘ ψ₂.symm) ∘ (ψ₂ ∘ f.toFun ∘ ψ₁.symm)) U := fun u hu => by
      simp only [Function.comp_apply, ψ₂.left_inv hu.2.1]
    exact ((hcomp.congr heq).contDiffAt (hUopen.mem_nhds hxU)).contDiffWithinAt

noncomputable def smoothId (X : SmoothManifold) : ManifoldSmoothMap X X where
  toFun := id
  continuous_toFun := continuous_id
  smooth_in_charts ψ₁ h₁ ψ₂ h₂ := (X.compat ψ₁ h₁ ψ₂ h₂).1

noncomputable def stdProducts : ManifoldProducts where
  prod := smoothProd
  dim_eq _ _ := rfl
  equiv _ _ := Equiv.refl _
  fst := smoothFst
  fst_spec _ _ _ := rfl
  snd := smoothSnd
  snd_spec _ _ _ := rfl
  pair_smooth f g := ⟨smoothPair f g, fun _ => rfl⟩
  mapProd f g := smoothPair (smoothComp f (smoothFst _ _)) (smoothComp g (smoothSnd _ _))
  mapProd_spec _ _ _ := rfl
  assoc X Y Z := smoothPair
    (smoothComp (smoothFst X Y) (smoothFst (smoothProd X Y) Z))
    (smoothPair
      (smoothComp (smoothSnd X Y) (smoothFst (smoothProd X Y) Z))
      (smoothSnd (smoothProd X Y) Z))
  assoc_spec _ _ _ _ := ⟨rfl, rfl⟩

/-! #### Corner Smoothness & Constructions on `CornerManifold` -/

lemma isCornerSmoothOn_of_contDiffOn {k l : ℕ} {U W : Set (Fin k → ℝ)}
    {g : (Fin k → ℝ) → (Fin l → ℝ)} (hW : IsOpen W) (hUW : U ⊆ W) (hg : ContDiffOn ℝ ⊤ g W) :
    IsCornerSmoothOn U g :=
  fun _ hx => ⟨W, g, hW, hUW hx, hg, fun _ _ => rfl⟩

lemma isCornerSmoothOn_mono {k l : ℕ} {U₁ U₂ : Set (Fin k → ℝ)}
    {f : (Fin k → ℝ) → (Fin l → ℝ)} (h : IsCornerSmoothOn U₂ f) (hsub : U₁ ⊆ U₂) :
    IsCornerSmoothOn U₁ f :=
  fun x hx => by
    obtain ⟨W, g, hW, hxW, hg, heq⟩ := h x (hsub hx)
    exact ⟨W, g, hW, hxW, hg, fun y hy => heq y ⟨hsub hy.1, hy.2⟩⟩

lemma isCornerSmoothOn_congr {k l : ℕ} {U : Set (Fin k → ℝ)}
    {f₁ f₂ : (Fin k → ℝ) → (Fin l → ℝ)} (h : IsCornerSmoothOn U f₁) (heq : EqOn f₁ f₂ U) :
    IsCornerSmoothOn U f₂ :=
  fun x hx => by
    obtain ⟨W, g, hW, hxW, hg, hfg⟩ := h x hx
    exact ⟨W, g, hW, hxW, hg, fun y hy => (heq hy.1).symm.trans (hfg y hy)⟩

lemma isCornerSmoothOn_comp {k₁ k₂ k₃ : ℕ} {U : Set (Fin k₁ → ℝ)} {V : Set (Fin k₂ → ℝ)}
    {f : (Fin k₁ → ℝ) → (Fin k₂ → ℝ)} {g : (Fin k₂ → ℝ) → (Fin k₃ → ℝ)}
    (hg : IsCornerSmoothOn V g) (hf : IsCornerSmoothOn U f) (hmaps : MapsTo f U V) :
    IsCornerSmoothOn U (g ∘ f) := by
  intro x hx
  obtain ⟨W₁, F, hW₁, hxW₁, hF, hFeq⟩ := hf x hx
  obtain ⟨W₂, G, hW₂, hfxW₂, hG, hGeq⟩ := hg (f x) (hmaps hx)
  have hFxW₂ : F x ∈ W₂ := by rwa [← hFeq x ⟨hx, hxW₁⟩]
  let W := W₁ ∩ F ⁻¹' W₂
  have hW : IsOpen W := hF.continuousOn.isOpen_inter_preimage hW₁ hW₂
  refine ⟨W, G ∘ F, hW, ⟨hxW₁, hFxW₂⟩,
    hG.comp (hF.mono inter_subset_left) (fun y hy => hy.2), fun y hy => ?_⟩
  have hfy : f y = F y := hFeq y ⟨hy.1, hy.2.1⟩
  simp only [Function.comp_apply, ← hfy]
  exact hGeq (f y) ⟨hmaps hy.1, hfy.symm ▸ hy.2.2⟩

lemma isCornerSmoothOn_id {k : ℕ} (U : Set (Fin k → ℝ)) : IsCornerSmoothOn U id :=
  isCornerSmoothOn_of_contDiffOn isOpen_univ (subset_univ _) contDiff_id.contDiffOn

lemma isCornerSmoothOn_vecAppend {k p q : ℕ} {U : Set (Fin k → ℝ)}
    {f : (Fin k → ℝ) → (Fin p → ℝ)} {g : (Fin k → ℝ) → (Fin q → ℝ)}
    (hf : IsCornerSmoothOn U f) (hg : IsCornerSmoothOn U g) :
    IsCornerSmoothOn U (fun x => vecAppend (f x) (g x)) := by
  intro x hx
  obtain ⟨W₁, F, hW₁, hx₁, hF, hFeq⟩ := hf x hx
  obtain ⟨W₂, G, hW₂, hx₂, hG, hGeq⟩ := hg x hx
  refine ⟨W₁ ∩ W₂, fun y => vecAppend (F y) (G y), hW₁.inter hW₂, ⟨hx₁, hx₂⟩,
    contDiffOn_vecAppend (hF.mono inter_subset_left) (hG.mono inter_subset_right),
    fun y hy => ?_⟩
  dsimp only; rw [hFeq y ⟨hy.1, hy.2.1⟩, hGeq y ⟨hy.1, hy.2.2⟩]

lemma contDiff_insertNth_zero {k : ℕ} (i : Fin (k + 1)) :
    ContDiff ℝ ⊤ (fun u : Fin k → ℝ => Fin.insertNth (α := fun _ => ℝ) i (0 : ℝ) u) :=
  contDiff_pi.mpr fun j => by
    by_cases hji : j = i
    · subst hji
      have : (fun u : Fin k → ℝ => Fin.insertNth (α := fun _ => ℝ) j (0 : ℝ) u j) = fun _ => 0 := by
        ext u; simp
      rw [this]; exact contDiff_const
    · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hji
      have : (fun u : Fin k → ℝ => Fin.insertNth (α := fun _ => ℝ) i (0 : ℝ) u (i.succAbove r)) =
          fun u => u r := by ext u; simp
      rw [this]; exact contDiff_apply ℝ ℝ r

lemma contDiff_removeNth {k : ℕ} (i : Fin (k + 1)) :
    ContDiff ℝ ⊤ (fun x : Fin (k + 1) → ℝ => i.removeNth x) :=
  contDiff_pi.mpr fun r => contDiff_apply ℝ ℝ (i.succAbove r)

lemma insertNth_zero_mem_quadrant {k : ℕ} (i : Fin (k + 1)) {u : Fin k → ℝ}
    (hu : u ∈ Quadrant k) : i.insertNth (0 : ℝ) u ∈ Quadrant (k + 1) := fun j => by
  by_cases h : j = i
  · subst h; simp
  · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq h; simpa using hu r

lemma removeNth_mem_quadrant {k : ℕ} (i : Fin (k + 1)) {x : Fin (k + 1) → ℝ}
    (hx : x ∈ Quadrant (k + 1)) : i.removeNth x ∈ Quadrant k :=
  fun r => hx (i.succAbove r)

lemma insertNth_zero_removeNth {k : ℕ} (i : Fin (k + 1)) {x : Fin (k + 1) → ℝ}
    (h0 : x i = 0) : i.insertNth (0 : ℝ) (i.removeNth x) = x := by
  simp [h0]

lemma cornerTransitionSmooth_comp {k₁ k₂ k₃ : ℕ} {P₁ P₂ P₃ : Type}
    [TopologicalSpace P₁] [TopologicalSpace P₂] [TopologicalSpace P₃]
    {f : P₁ → P₂} {g : P₂ → P₃} (hf : Continuous f)
    {φ₁ : OpenPartialHomeomorph P₁ (Quadrant k₁)}
    {φ₃ : OpenPartialHomeomorph P₃ (Quadrant k₃)}
    (hloc : ∀ p ∈ φ₁.source, g (f p) ∈ φ₃.source →
      ∃ φ₂ : OpenPartialHomeomorph P₂ (Quadrant k₂), f p ∈ φ₂.source ∧
        CornerTransitionSmooth φ₁ φ₂ f ∧ CornerTransitionSmooth φ₂ φ₃ g) :
    CornerTransitionSmooth φ₁ φ₃ (g ∘ f) := by
  classical
  let D := φ₁.target ∩ φ₁.symm ⁻¹' ((g ∘ f) ⁻¹' φ₃.source)
  let H : (Fin k₁ → ℝ) → (Fin k₃ → ℝ) := fun x =>
    if hx : ∃ y ∈ D, y.1 = x then (φ₃ (g (f (φ₁.symm hx.choose)))).1 else 0
  have hHeq : ∀ y ∈ D, H y.1 = (φ₃ (g (f (φ₁.symm y)))).1 := fun y hy => by
    have hex : ∃ z ∈ D, z.1 = y.1 := ⟨y, hy, rfl⟩
    dsimp only [H]; rw [dif_pos hex, Subtype.ext hex.choose_spec.2]
  refine ⟨H, ?_, hHeq⟩
  rintro _ ⟨y, hy, rfl⟩
  have hp : φ₁.symm y ∈ φ₁.source := φ₁.map_target hy.1
  obtain ⟨φ₂, hfp, ⟨h₁, hh₁, heq₁⟩, ⟨h₂, hh₂, heq₂⟩⟩ := hloc (φ₁.symm y) hp hy.2
  let D₁ := φ₁.target ∩ φ₁.symm ⁻¹' (f ⁻¹' φ₂.source)
  let D₂ := φ₂.target ∩ φ₂.symm ⁻¹' (g ⁻¹' φ₃.source)
  have hy₁ : y ∈ D₁ := ⟨hy.1, hfp⟩
  have hfy₂ : φ₂ (f (φ₁.symm y)) ∈ D₂ :=
    ⟨φ₂.map_source hfp, by simpa [φ₂.left_inv hfp] using hy.2⟩
  obtain ⟨W₁, F₁, hW₁, hyW₁, hF₁, hF₁eq⟩ := hh₁ y.1 ⟨y, hy₁, rfl⟩
  obtain ⟨W₂, F₂, hW₂, hfyW₂, hF₂, hF₂eq⟩ := hh₂ (h₁ y.1)
    ⟨φ₂ (f (φ₁.symm y)), hfy₂, (heq₁ y hy₁).symm⟩
  have hF₁y : F₁ y.1 ∈ W₂ := by rwa [← hF₁eq y.1 ⟨⟨y, hy₁, rfl⟩, hyW₁⟩]
  have hD₁_open : IsOpen D₁ :=
    φ₁.symm.isOpen_inter_preimage (φ₂.open_source.preimage hf)
  obtain ⟨W₀, hW₀, hD₁_eq⟩ := isOpen_induced_iff.mp hD₁_open
  have hyW₀ : y.1 ∈ W₀ := by
    have : y ∈ Subtype.val ⁻¹' W₀ := hD₁_eq ▸ hy₁; exact this
  let W := (W₁ ∩ W₀) ∩ F₁ ⁻¹' W₂
  have hWopen : IsOpen W :=
    (hF₁.mono inter_subset_left).continuousOn.isOpen_inter_preimage (hW₁.inter hW₀) hW₂
  refine ⟨W, F₂ ∘ F₁, hWopen, ⟨⟨hyW₁, hyW₀⟩, hF₁y⟩,
    hF₂.comp (hF₁.mono fun _ h => h.1.1) (fun _ h => h.2), ?_⟩
  rintro _ ⟨⟨z, hz, rfl⟩, ⟨hzW₁, hzW₀⟩, hzF₂⟩
  have hzD₁ : z ∈ D₁ := (Set.ext_iff.mp hD₁_eq z).mp hzW₀
  have hfzD₂ : φ₂ (f (φ₁.symm z)) ∈ D₂ :=
    ⟨φ₂.map_source hzD₁.2, by simpa [φ₂.left_inv hzD₁.2] using hz.2⟩
  have e1 : h₁ z.1 = F₁ z.1 := hF₁eq z.1 ⟨⟨z, hzD₁, rfl⟩, hzW₁⟩
  have e1' : h₁ z.1 = (φ₂ (f (φ₁.symm z))).1 := heq₁ z hzD₁
  have e2 : h₂ (h₁ z.1) = F₂ (F₁ z.1) := by
    rw [← e1]; exact hF₂eq (h₁ z.1) ⟨⟨_, hfzD₂, e1'.symm⟩, e1.symm ▸ hzF₂⟩
  have e2' : h₂ (h₁ z.1) = (φ₃ (g (f (φ₁.symm z)))).1 := by
    rw [e1', heq₂ _ hfzD₂, φ₂.left_inv hzD₁.2]
  rw [hHeq z hz, ← e2', e2]; rfl

lemma isCornerSmoothMap_id {k : ℕ} (M : CornerManifold k) :
    IsCornerSmoothMap M M id :=
  ⟨continuous_id, fun φ₁ h₁ φ₂ h₂ => (M.compat φ₁ h₁ φ₂ h₂).1⟩

lemma isCornerSmoothMap_comp {k₁ k₂ k₃ : ℕ} {M₁ : CornerManifold k₁}
    {M₂ : CornerManifold k₂} {M₃ : CornerManifold k₃}
    {f : M₁.Carrier → M₂.Carrier} {g : M₂.Carrier → M₃.Carrier}
    (hg : IsCornerSmoothMap M₂ M₃ g) (hf : IsCornerSmoothMap M₁ M₂ f) :
    IsCornerSmoothMap M₁ M₃ (g ∘ f) :=
  ⟨hg.1.comp hf.1, fun φ₁ h₁ φ₃ h₃ =>
    cornerTransitionSmooth_comp hf.1 fun p _ _ =>
      let ⟨φ₂, h₂, hfp⟩ := M₂.cover (f p)
      ⟨φ₂, hfp, hf.2 φ₁ h₁ φ₂ h₂, hg.2 φ₂ h₂ φ₃ h₃⟩⟩

def _root_.OMA.S_mo_280636.CornerDiffeo.refl {k : ℕ} (M : CornerManifold k) : CornerDiffeo M M where
  toFun := id
  invFun := id
  left_inv _ := rfl
  right_inv _ := rfl
  smooth_to := isCornerSmoothMap_id M
  smooth_inv := isCornerSmoothMap_id M

def _root_.OMA.S_mo_280636.CornerDiffeo.symm {k : ℕ} {M₁ M₂ : CornerManifold k} (h : CornerDiffeo M₁ M₂) :
    CornerDiffeo M₂ M₁ where
  toFun := h.invFun
  invFun := h.toFun
  left_inv := h.right_inv
  right_inv := h.left_inv
  smooth_to := h.smooth_inv
  smooth_inv := h.smooth_to

def _root_.OMA.S_mo_280636.CornerDiffeo.trans {k : ℕ} {M₁ M₂ M₃ : CornerManifold k}
    (h₁ : CornerDiffeo M₁ M₂) (h₂ : CornerDiffeo M₂ M₃) : CornerDiffeo M₁ M₃ where
  toFun := h₂.toFun ∘ h₁.toFun
  invFun := h₁.invFun ∘ h₂.invFun
  left_inv x := by change h₁.invFun (h₂.invFun (h₂.toFun (h₁.toFun x))) = x; rw [h₂.left_inv, h₁.left_inv]
  right_inv x := by change h₂.toFun (h₁.toFun (h₁.invFun (h₂.invFun x))) = x; rw [h₁.right_inv, h₂.right_inv]
  smooth_to := isCornerSmoothMap_comp h₂.smooth_to h₁.smooth_to
  smooth_inv := isCornerSmoothMap_comp h₁.smooth_inv h₂.smooth_inv

lemma isSmoothFromCorner_precomp {k₁ k₂ : ℕ} {M₁ : CornerManifold k₁}
    {M₂ : CornerManifold k₂} {X : SmoothManifold}
    {f : M₁.Carrier → M₂.Carrier} {σ : M₂.Carrier → X.Carrier}
    (hσ : IsSmoothFromCorner M₂ X σ) (hf : IsCornerSmoothMap M₁ M₂ f) :
    IsSmoothFromCorner M₁ X (σ ∘ f) := by
  refine ⟨hσ.1.comp hf.1, fun φ₁ h₁ ψ hψ => ?_⟩
  classical
  let D := φ₁.target ∩ φ₁.symm ⁻¹' ((σ ∘ f) ⁻¹' ψ.source)
  let H : (Fin k₁ → ℝ) → (Fin X.dim → ℝ) := fun x =>
    if hx : ∃ y ∈ D, y.1 = x then ψ (σ (f (φ₁.symm hx.choose))) else 0
  have hHeq : ∀ y ∈ D, H y.1 = ψ (σ (f (φ₁.symm y))) := fun y hy => by
    have hex : ∃ z ∈ D, z.1 = y.1 := ⟨y, hy, rfl⟩
    dsimp only [H]; rw [dif_pos hex, Subtype.ext hex.choose_spec.2]
  refine ⟨H, ?_, hHeq⟩
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨φ₂, h₂, hfp⟩ := M₂.cover (f (φ₁.symm y))
  obtain ⟨h₁, hh₁, heq₁⟩ := hf.2 φ₁ h₁ φ₂ h₂
  obtain ⟨h₂, hh₂, heq₂⟩ := hσ.2 φ₂ h₂ ψ hψ
  let D₁ := φ₁.target ∩ φ₁.symm ⁻¹' (f ⁻¹' φ₂.source)
  let D₂ := φ₂.target ∩ φ₂.symm ⁻¹' (σ ⁻¹' ψ.source)
  have hy₁ : y ∈ D₁ := ⟨hy.1, hfp⟩
  have hfy₂ : φ₂ (f (φ₁.symm y)) ∈ D₂ :=
    ⟨φ₂.map_source hfp, by simpa [φ₂.left_inv hfp] using hy.2⟩
  obtain ⟨W₁, F₁, hW₁, hyW₁, hF₁, hF₁eq⟩ := hh₁ y.1 ⟨y, hy₁, rfl⟩
  obtain ⟨W₂, F₂, hW₂, _, hF₂, hF₂eq⟩ := hh₂ (h₁ y.1)
    ⟨φ₂ (f (φ₁.symm y)), hfy₂, (heq₁ y hy₁).symm⟩
  have hF₁y : F₁ y.1 ∈ W₂ := by rwa [← hF₁eq y.1 ⟨⟨y, hy₁, rfl⟩, hyW₁⟩]
  obtain ⟨W₀, hW₀, hD₁_eq⟩ := isOpen_induced_iff.mp
    (φ₁.symm.isOpen_inter_preimage (φ₂.open_source.preimage hf.1))
  have hyW₀ : y.1 ∈ W₀ := by have : y ∈ Subtype.val ⁻¹' W₀ := hD₁_eq ▸ hy₁; exact this
  refine ⟨(W₁ ∩ W₀) ∩ F₁ ⁻¹' W₂, F₂ ∘ F₁,
    (hF₁.mono inter_subset_left).continuousOn.isOpen_inter_preimage (hW₁.inter hW₀) hW₂,
    ⟨⟨hyW₁, hyW₀⟩, hF₁y⟩,
    hF₂.comp (hF₁.mono fun _ h => h.1.1) (fun _ h => h.2), ?_⟩
  rintro _ ⟨⟨z, hz, rfl⟩, ⟨hzW₁, hzW₀⟩, hzF₂⟩
  have hzD₁ : z ∈ D₁ := (Set.ext_iff.mp hD₁_eq z).mp hzW₀
  have hfzD₂ : φ₂ (f (φ₁.symm z)) ∈ D₂ :=
    ⟨φ₂.map_source hzD₁.2, by simpa [φ₂.left_inv hzD₁.2] using hz.2⟩
  have e1 : h₁ z.1 = F₁ z.1 := hF₁eq z.1 ⟨⟨z, hzD₁, rfl⟩, hzW₁⟩
  have e1' : h₁ z.1 = (φ₂ (f (φ₁.symm z))).1 := heq₁ z hzD₁
  rw [hHeq z hz, ← φ₂.left_inv hzD₁.2, ← heq₂ _ hfzD₂, ← e1',
    hF₂eq (h₁ z.1) ⟨⟨_, hfzD₂, e1'.symm⟩, e1.symm ▸ hzF₂⟩, e1]; rfl

lemma isSmoothFromCorner_postcomp {k : ℕ} {M : CornerManifold k} {X Y : SmoothManifold}
    (f : ManifoldSmoothMap X Y) {σ : M.Carrier → X.Carrier}
    (hσ : IsSmoothFromCorner M X σ) :
    IsSmoothFromCorner M Y (f.toFun ∘ σ) := by
  refine ⟨f.continuous_toFun.comp hσ.1, fun φ hφ ψ₂ hψ₂ => ?_⟩
  classical
  let D := φ.target ∩ φ.symm ⁻¹' ((f.toFun ∘ σ) ⁻¹' ψ₂.source)
  let H : (Fin k → ℝ) → (Fin Y.dim → ℝ) := fun x =>
    if hx : ∃ y ∈ D, y.1 = x then ψ₂ (f.toFun (σ (φ.symm hx.choose))) else 0
  have hHeq : ∀ y ∈ D, H y.1 = ψ₂ (f.toFun (σ (φ.symm y))) := fun y hy => by
    have hex : ∃ z ∈ D, z.1 = y.1 := ⟨y, hy, rfl⟩
    dsimp only [H]; rw [dif_pos hex, Subtype.ext hex.choose_spec.2]
  refine ⟨H, ?_, hHeq⟩
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨ψ₁, hψ₁, hsx⟩ := X.cover (σ (φ.symm y))
  obtain ⟨h₁, hh₁, heq₁⟩ := hσ.2 φ hφ ψ₁ hψ₁
  let D₁ := φ.target ∩ φ.symm ⁻¹' (σ ⁻¹' (ψ₁.source ∩ f.toFun ⁻¹' ψ₂.source))
  have hy₁ : y ∈ D₁ := ⟨hy.1, hsx, hy.2⟩
  obtain ⟨W₁, F₁, hW₁, hyW₁, hF₁, hF₁eq⟩ := hh₁ y.1 ⟨y, ⟨hy.1, hsx⟩, rfl⟩
  let V₂ := ψ₁.target ∩ ψ₁.symm ⁻¹' (f.toFun ⁻¹' ψ₂.source)
  have hV₂open : IsOpen V₂ :=
    ψ₁.symm.isOpen_inter_preimage (ψ₂.open_source.preimage f.continuous_toFun)
  have hF₁y : F₁ y.1 ∈ V₂ := by
    rw [← hF₁eq y.1 ⟨⟨y, ⟨hy.1, hsx⟩, rfl⟩, hyW₁⟩, heq₁ y ⟨hy.1, hsx⟩]
    exact ⟨ψ₁.map_source hsx, by simpa [ψ₁.left_inv hsx] using hy.2⟩
  obtain ⟨W₀, hW₀, hD₁_eq⟩ := isOpen_induced_iff.mp
    (φ.symm.isOpen_inter_preimage
      ((ψ₁.open_source.inter (ψ₂.open_source.preimage f.continuous_toFun)).preimage hσ.1))
  have hyW₀ : y.1 ∈ W₀ := by have : y ∈ Subtype.val ⁻¹' W₀ := hD₁_eq ▸ hy₁; exact this
  refine ⟨(W₁ ∩ W₀) ∩ F₁ ⁻¹' V₂, (ψ₂ ∘ f.toFun ∘ ψ₁.symm) ∘ F₁,
    (hF₁.mono inter_subset_left).continuousOn.isOpen_inter_preimage (hW₁.inter hW₀) hV₂open,
    ⟨⟨hyW₁, hyW₀⟩, hF₁y⟩,
    (f.smooth_in_charts ψ₁ hψ₁ ψ₂ hψ₂).comp (hF₁.mono fun _ h => h.1.1) (fun _ h => h.2), ?_⟩
  rintro _ ⟨⟨z, hz, rfl⟩, ⟨hzW₁, hzW₀⟩, _⟩
  have hzD₁ : z ∈ D₁ := (Set.ext_iff.mp hD₁_eq z).mp hzW₀
  have e1 : F₁ z.1 = ψ₁ (σ (φ.symm z)) :=
    (hF₁eq z.1 ⟨⟨z, ⟨hz.1, hzD₁.2.1⟩, rfl⟩, hzW₁⟩).symm.trans (heq₁ z ⟨hz.1, hzD₁.2.1⟩)
  simp only [hHeq z hz, Function.comp_apply, e1, ψ₁.left_inv hzD₁.2.1]

lemma isSmoothFromCorner_pair {k : ℕ} {M : CornerManifold k} {X Y : SmoothManifold}
    {f : M.Carrier → X.Carrier} {g : M.Carrier → Y.Carrier}
    (hf : IsSmoothFromCorner M X f) (hg : IsSmoothFromCorner M Y g) :
    IsSmoothFromCorner M (smoothProd X Y) (fun p => (f p, g p)) := by
  refine ⟨@Continuous.prodMk _ _ _ X.top Y.top M.top _ _ hf.1 hg.1, ?_⟩
  rintro φ hφ _ ⟨ψ₁, hψ₁, ψ₂, hψ₂, rfl⟩
  obtain ⟨h₁, hh₁, heq₁⟩ := hf.2 φ hφ ψ₁ hψ₁
  obtain ⟨h₂, hh₂, heq₂⟩ := hg.2 φ hφ ψ₂ hψ₂
  refine ⟨fun x => vecAppend (h₁ x) (h₂ x),
    isCornerSmoothOn_vecAppend
      (isCornerSmoothOn_mono hh₁ (image_mono fun y hy => ⟨hy.1, hy.2.1⟩))
      (isCornerSmoothOn_mono hh₂ (image_mono fun y hy => ⟨hy.1, hy.2.2⟩)),
    fun y hy => ?_⟩
  dsimp only; rw [heq₁ y ⟨hy.1, hy.2.1⟩, heq₂ y ⟨hy.1, hy.2.2⟩]; rfl

lemma chainGenIso_refl {k : ℕ} {X : SmoothManifold} (s : ChainGen k X) : ChainGenIso s s :=
  ⟨CornerDiffeo.refl s.dom, fun _ => rfl⟩

lemma chainGenIso_symm {k : ℕ} {X : SmoothManifold} {s₁ s₂ : ChainGen k X}
    (h : ChainGenIso s₁ s₂) : ChainGenIso s₂ s₁ := by
  obtain ⟨e, he⟩ := h
  exact ⟨e.symm, fun q => (he (e.invFun q)).symm.trans (congr_arg s₂.map (e.right_inv q))⟩

lemma chainGenIso_trans {k : ℕ} {X : SmoothManifold} {s₁ s₂ s₃ : ChainGen k X}
    (h₁ : ChainGenIso s₁ s₂) (h₂ : ChainGenIso s₂ s₃) : ChainGenIso s₁ s₃ := by
  obtain ⟨e₁, he₁⟩ := h₁; obtain ⟨e₂, he₂⟩ := h₂
  exact ⟨e₁.trans e₂, fun p => (he₂ (e₁.toFun p)).trans (he₁ p)⟩

lemma quot_chainGenIso_eq_iff {k : ℕ} {X : SmoothManifold} (s₁ s₂ : ChainGen k X) :
    Quot.mk ChainGenIso s₁ = Quot.mk ChainGenIso s₂ ↔ ChainGenIso s₁ s₂ := by
  have heq : Equivalence (@ChainGenIso k X) :=
    ⟨chainGenIso_refl, chainGenIso_symm, chainGenIso_trans⟩
  refine ⟨fun h => ?_, Quot.sound⟩
  have hP : Quot.lift (fun t => ChainGenIso s₁ t)
      (fun a b hab => propext ⟨fun h1 => heq.trans h1 hab, fun h2 => heq.trans h2 (heq.symm hab)⟩)
      (Quot.mk ChainGenIso s₂) := h ▸ heq.refl s₁
  exact hP

/-- Product `M × N` of smooth manifolds with corners. -/
noncomputable def cornerProd {p q : ℕ} (M : CornerManifold p) (N : CornerManifold q) :
    CornerManifold (p + q) :=
  letI := M.top; letI := N.top
  have := M.hausdorff; have := N.hausdorff
  have := M.secondCountable; have := N.secondCountable
  { Carrier := M.Carrier × N.Carrier
    top := instTopologicalSpaceProd
    hausdorff := inferInstance
    secondCountable := inferInstance
    atlas := {θ | ∃ φ₁ ∈ M.atlas, ∃ φ₂ ∈ N.atlas,
      θ = (φ₁.prod φ₂).transHomeomorph (quadSplitHomeo p q)}
    cover := fun ⟨x, y⟩ => by
      obtain ⟨φ₁, h₁, hx⟩ := M.cover x; obtain ⟨φ₂, h₂, hy⟩ := N.cover y
      exact ⟨_, ⟨φ₁, h₁, φ₂, h₂, rfl⟩, hx, hy⟩
    compat := by
      have half : ∀ {θ₁ θ₂ : OpenPartialHomeomorph (M.Carrier × N.Carrier) (Quadrant (p + q))},
          (∃ φ₁ ∈ M.atlas, ∃ φ₂ ∈ N.atlas,
            θ₁ = (φ₁.prod φ₂).transHomeomorph (quadSplitHomeo p q)) →
          (∃ η₁ ∈ M.atlas, ∃ η₂ ∈ N.atlas,
            θ₂ = (η₁.prod η₂).transHomeomorph (quadSplitHomeo p q)) →
          CornerTransitionSmooth θ₁ θ₂ id := by
        rintro _ _ ⟨φ₁, hφ₁, φ₂, hφ₂, rfl⟩ ⟨η₁, hη₁, η₂, hη₂, rfl⟩
        obtain ⟨g₁, hg₁, heq₁⟩ := (M.compat φ₁ hφ₁ η₁ hη₁).1
        obtain ⟨g₂, hg₂, heq₂⟩ := (N.compat φ₂ hφ₂ η₂ hη₂).1
        refine ⟨fun w => vecAppend (g₁ (vecLeft w)) (g₂ (vecRight w)), ?_, fun y hy => ?_⟩
        · refine isCornerSmoothOn_vecAppend
            (isCornerSmoothOn_comp hg₁
              (isCornerSmoothOn_of_contDiffOn isOpen_univ (subset_univ _)
                (contDiff_vecLeft p q).contDiffOn) ?_)
            (isCornerSmoothOn_comp hg₂
              (isCornerSmoothOn_of_contDiffOn isOpen_univ (subset_univ _)
                (contDiff_vecRight p q).contDiffOn) ?_)
          · rintro _ ⟨y, hy, rfl⟩
            exact ⟨⟨vecLeft y.1, vecLeft_mem_quadrant y.2⟩, ⟨hy.1.1, hy.2.1⟩, rfl⟩
          · rintro _ ⟨y, hy, rfl⟩
            exact ⟨⟨vecRight y.1, vecRight_mem_quadrant y.2⟩, ⟨hy.1.2, hy.2.2⟩, rfl⟩
        · exact congr_arg₂ vecAppend
            (heq₁ ⟨vecLeft y.1, vecLeft_mem_quadrant y.2⟩ ⟨hy.1.1, hy.2.1⟩)
            (heq₂ ⟨vecRight y.1, vecRight_mem_quadrant y.2⟩ ⟨hy.1.2, hy.2.2⟩)
      intro θ₁ h₁ θ₂ h₂; exact ⟨half h₁ h₂, half h₂ h₁⟩ }

lemma isCornerProduct_cornerProd {p q : ℕ} (M : CornerManifold p) (N : CornerManifold q) :
    IsCornerProduct M N (cornerProd M N) (Equiv.refl _) := by
  refine ⟨⟨@continuous_fst _ _ M.top N.top, ?_⟩, ⟨@continuous_snd _ _ M.top N.top, ?_⟩, ?_⟩
  · rintro _ ⟨φ₁, hφ₁, φ₂, _, rfl⟩ η₁ hη₁
    obtain ⟨g₁, hg₁, heq₁⟩ := (M.compat φ₁ hφ₁ η₁ hη₁).1
    refine ⟨g₁ ∘ vecLeft, isCornerSmoothOn_comp hg₁
      (isCornerSmoothOn_of_contDiffOn isOpen_univ (subset_univ _)
        (contDiff_vecLeft p q).contDiffOn) ?_, fun y hy =>
      heq₁ ⟨vecLeft y.1, vecLeft_mem_quadrant y.2⟩ ⟨hy.1.1, hy.2⟩⟩
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨⟨vecLeft y.1, vecLeft_mem_quadrant y.2⟩, ⟨hy.1.1, hy.2⟩, rfl⟩
  · rintro _ ⟨φ₁, _, φ₂, hφ₂, rfl⟩ η₂ hη₂
    obtain ⟨g₂, hg₂, heq₂⟩ := (N.compat φ₂ hφ₂ η₂ hη₂).1
    refine ⟨g₂ ∘ vecRight, isCornerSmoothOn_comp hg₂
      (isCornerSmoothOn_of_contDiffOn isOpen_univ (subset_univ _)
        (contDiff_vecRight p q).contDiffOn) ?_, fun y hy =>
      heq₂ ⟨vecRight y.1, vecRight_mem_quadrant y.2⟩ ⟨hy.1.2, hy.2⟩⟩
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨⟨vecRight y.1, vecRight_mem_quadrant y.2⟩, ⟨hy.1.2, hy.2⟩, rfl⟩
  · intro r L f g hf hg
    refine ⟨@Continuous.prodMk _ _ _ M.top N.top L.top _ _ hf.1 hg.1, ?_⟩
    rintro ψ hψ _ ⟨φ₁, hφ₁, φ₂, hφ₂, rfl⟩
    obtain ⟨g₁, hg₁, heq₁⟩ := hf.2 ψ hψ φ₁ hφ₁
    obtain ⟨g₂, hg₂, heq₂⟩ := hg.2 ψ hψ φ₂ hφ₂
    refine ⟨fun x => vecAppend (g₁ x) (g₂ x),
      isCornerSmoothOn_vecAppend
        (isCornerSmoothOn_mono hg₁ (image_mono fun y hy => ⟨hy.1, hy.2.1⟩))
        (isCornerSmoothOn_mono hg₂ (image_mono fun y hy => ⟨hy.1, hy.2.2⟩)),
      fun y hy => congr_arg₂ vecAppend (heq₁ y ⟨hy.1, hy.2.1⟩) (heq₂ y ⟨hy.1, hy.2.2⟩)⟩

noncomputable def cornerDiffeo_of_isCornerProduct {p q : ℕ} {M : CornerManifold p} {N : CornerManifold q}
    {MN : CornerManifold (p + q)} {e : MN.Carrier ≃ M.Carrier × N.Carrier}
    (h : IsCornerProduct M N MN e) : CornerDiffeo (cornerProd M N) MN :=
  let hstd := isCornerProduct_cornerProd M N
  { toFun := e.symm
    invFun := e
    left_inv := e.right_inv
    right_inv := e.left_inv
    smooth_to := h.2.2 (cornerProd M N) Prod.fst Prod.snd hstd.1 hstd.2.1
    smooth_inv := hstd.2.2 MN (Prod.fst ∘ e) (Prod.snd ∘ e) h.1 h.2.1 }

def cornerDiffeoProd {p q : ℕ} {M₁ M₂ : CornerManifold p} {N₁ N₂ : CornerManifold q}
    (hM : CornerDiffeo M₁ M₂) (hN : CornerDiffeo N₁ N₂) :
    CornerDiffeo (cornerProd M₁ N₁) (cornerProd M₂ N₂) :=
  let p1 := isCornerProduct_cornerProd M₁ N₁
  let p2 := isCornerProduct_cornerProd M₂ N₂
  { toFun z := (hM.toFun z.1, hN.toFun z.2)
    invFun z := (hM.invFun z.1, hN.invFun z.2)
    left_inv z := Prod.ext (hM.left_inv z.1) (hN.left_inv z.2)
    right_inv z := Prod.ext (hM.right_inv z.1) (hN.right_inv z.2)
    smooth_to := p2.2.2 _ _ _
      (isCornerSmoothMap_comp hM.smooth_to p1.1) (isCornerSmoothMap_comp hN.smooth_to p1.2.1)
    smooth_inv := p1.2.2 _ _ _
      (isCornerSmoothMap_comp hM.smooth_inv p2.1) (isCornerSmoothMap_comp hN.smooth_inv p2.2.1) }

def cornerCast {k₁ k₂ : ℕ} (h : k₁ = k₂) (M : CornerManifold k₁) : CornerManifold k₂ :=
  h ▸ M

/-- Standard corner manifold `[0, ∞)^d`. -/
noncomputable def quadrantManifold (d : ℕ) : CornerManifold d where
  Carrier := Quadrant d
  top := inferInstance
  hausdorff := inferInstance
  secondCountable := inferInstance
  atlas := {OpenPartialHomeomorph.refl (Quadrant d)}
  cover _ := ⟨_, rfl, trivial⟩
  compat := by
    rintro _ rfl _ rfl
    have h : CornerTransitionSmooth (OpenPartialHomeomorph.refl (Quadrant d))
        (OpenPartialHomeomorph.refl (Quadrant d)) id :=
      ⟨id, isCornerSmoothOn_id _, fun _ _ => rfl⟩
    exact ⟨h, h⟩

/-- Disjoint union `M₁ ⊔ M₂` of `k`-manifolds with corners. -/
noncomputable def sumInlChart {k : ℕ} {P₁ P₂ : Type}
    [TopologicalSpace P₁] [TopologicalSpace P₂]
    (φ : OpenPartialHomeomorph P₁ (Quadrant k)) :
    OpenPartialHomeomorph (P₁ ⊕ P₂) (Quadrant k) where
  toFun z := match z with | Sum.inl p => φ p | Sum.inr _ => ⟨0, fun _ => le_rfl⟩
  invFun u := Sum.inl (φ.symm u)
  source := {z | (∃ p, Sum.inl p = z) ∧ match z with | Sum.inl p => p ∈ φ.source | Sum.inr _ => False}
  target := {u | u ∈ φ.target ∧ True}
  map_source' := fun z hz => match z, hz with | Sum.inl _, ⟨_, hp⟩ => ⟨φ.map_source hp, trivial⟩ | Sum.inr _, ⟨_, hp⟩ => False.elim hp
  map_target' u hu := ⟨⟨φ.symm u, rfl⟩, φ.map_target hu.1⟩
  left_inv' := fun z hz => match z, hz with | Sum.inl _, ⟨_, hp⟩ => congr_arg Sum.inl (φ.left_inv hp) | Sum.inr _, ⟨_, hp⟩ => False.elim hp
  right_inv' u hu := φ.right_inv hu.1
  open_source := isOpen_sum_iff.mpr ⟨by convert φ.open_source using 1; ext p; simp,
    by convert isOpen_empty using 1; ext q; simp⟩
  open_target := by simpa using φ.open_target
  continuousOn_toFun := by
    rw [continuousOn_open_iff (isOpen_sum_iff.mpr ⟨by convert φ.open_source using 1; ext p; simp,
      by convert isOpen_empty using 1; ext q; simp⟩)]
    intro O hO; refine isOpen_sum_iff.mpr ⟨?_, by convert isOpen_empty using 1; ext q; simp⟩
    convert φ.isOpen_inter_preimage hO using 1; ext p; simp
  continuousOn_invFun := continuous_inl.comp_continuousOn (φ.continuousOn_symm.mono fun _ h => h.1)

noncomputable def sumInrChart {k : ℕ} {P₁ P₂ : Type}
    [TopologicalSpace P₁] [TopologicalSpace P₂]
    (φ : OpenPartialHomeomorph P₂ (Quadrant k)) :
    OpenPartialHomeomorph (P₁ ⊕ P₂) (Quadrant k) where
  toFun z := match z with | Sum.inr q => φ q | Sum.inl _ => ⟨0, fun _ => le_rfl⟩
  invFun u := Sum.inr (φ.symm u)
  source := {z | (∃ q, Sum.inr q = z) ∧ match z with | Sum.inr q => q ∈ φ.source | Sum.inl _ => False}
  target := {u | u ∈ φ.target ∧ True}
  map_source' := fun z hz => match z, hz with | Sum.inl _, ⟨_, hq⟩ => False.elim hq | Sum.inr _, ⟨_, hq⟩ => ⟨φ.map_source hq, trivial⟩
  map_target' u hu := ⟨⟨φ.symm u, rfl⟩, φ.map_target hu.1⟩
  left_inv' := fun z hz => match z, hz with | Sum.inl _, ⟨_, hq⟩ => False.elim hq | Sum.inr _, ⟨_, hq⟩ => congr_arg Sum.inr (φ.left_inv hq)
  right_inv' u hu := φ.right_inv hu.1
  open_source := isOpen_sum_iff.mpr ⟨by convert isOpen_empty using 1; ext p; simp,
    by convert φ.open_source using 1; ext q; simp⟩
  open_target := by simpa using φ.open_target
  continuousOn_toFun := by
    rw [continuousOn_open_iff (isOpen_sum_iff.mpr ⟨by convert isOpen_empty using 1; ext p; simp,
      by convert φ.open_source using 1; ext q; simp⟩)]
    intro O hO; refine isOpen_sum_iff.mpr ⟨by convert isOpen_empty using 1; ext p; simp, ?_⟩
    convert φ.isOpen_inter_preimage hO using 1; ext q; simp
  continuousOn_invFun := continuous_inr.comp_continuousOn (φ.continuousOn_symm.mono fun _ h => h.1)

noncomputable def cornerSum {k : ℕ} (M₁ M₂ : CornerManifold k) : CornerManifold k :=
  letI := M₁.top; letI := M₂.top
  have := M₁.hausdorff; have := M₂.hausdorff
  have := M₁.secondCountable; have := M₂.secondCountable
  { Carrier := M₁.Carrier ⊕ M₂.Carrier
    top := instTopologicalSpaceSum
    hausdorff := inferInstance
    secondCountable := inferInstance
    atlas := (sumInlChart '' M₁.atlas) ∪ (sumInrChart '' M₂.atlas)
    cover := fun z => match z with
      | Sum.inl p => by
          obtain ⟨φ, hφ, hp⟩ := M₁.cover p
          exact ⟨sumInlChart φ, Or.inl ⟨φ, hφ, rfl⟩, ⟨p, rfl⟩, hp⟩
      | Sum.inr q => by
          obtain ⟨φ, hφ, hq⟩ := M₂.cover q
          exact ⟨sumInrChart φ, Or.inr ⟨φ, hφ, rfl⟩, ⟨q, rfl⟩, hq⟩
    compat := by
      have half : ∀ θ₁ ∈ (sumInlChart '' M₁.atlas) ∪ (sumInrChart '' M₂.atlas),
          ∀ θ₂ ∈ (sumInlChart '' M₁.atlas) ∪ (sumInrChart '' M₂.atlas),
          CornerTransitionSmooth θ₁ θ₂ id := by
        rintro _ (⟨φ₁, h₁, rfl⟩ | ⟨φ₁, h₁, rfl⟩) _ (⟨φ₂, h₂, rfl⟩ | ⟨φ₂, h₂, rfl⟩)
        · obtain ⟨g, hg, heq⟩ := (M₁.compat φ₁ h₁ φ₂ h₂).1
          refine ⟨g, isCornerSmoothOn_mono hg (image_mono fun y hy => ⟨hy.1.1, hy.2.2⟩),
            fun y hy => ?_⟩
          simpa [sumInlChart] using heq y ⟨hy.1.1, hy.2.2⟩
        · refine ⟨0, fun x hx => ?_, fun y hy => ?_⟩
          · rcases hx with ⟨y, hy, rfl⟩; rcases hy.2.1 with ⟨q, hq⟩
            simp [sumInlChart] at hq
          · rcases hy.2.1 with ⟨q, hq⟩; simp [sumInlChart] at hq
        · refine ⟨0, fun x hx => ?_, fun y hy => ?_⟩
          · rcases hx with ⟨y, hy, rfl⟩; rcases hy.2.1 with ⟨p, hp⟩
            simp [sumInrChart] at hp
          · rcases hy.2.1 with ⟨p, hp⟩; simp [sumInrChart] at hp
        · obtain ⟨g, hg, heq⟩ := (M₂.compat φ₁ h₁ φ₂ h₂).1
          refine ⟨g, isCornerSmoothOn_mono hg (image_mono fun y hy => ⟨hy.1.1, hy.2.2⟩),
            fun y hy => ?_⟩
          simpa [sumInrChart] using heq y ⟨hy.1.1, hy.2.2⟩
      intro θ₁ h₁ θ₂ h₂; exact ⟨half θ₁ h₁ θ₂ h₂, half θ₂ h₂ θ₁ h₁⟩ }

lemma isSmoothFromCorner_sumElim {k : ℕ} {M₁ M₂ : CornerManifold k} {X : SmoothManifold}
    {f₁ : M₁.Carrier → X.Carrier} {f₂ : M₂.Carrier → X.Carrier}
    (hf₁ : IsSmoothFromCorner M₁ X f₁) (hf₂ : IsSmoothFromCorner M₂ X f₂) :
    IsSmoothFromCorner (cornerSum M₁ M₂) X (Sum.elim f₁ f₂) := by
  refine ⟨hf₁.1.sumElim hf₂.1, ?_⟩
  rintro _ (⟨φ, hφ, rfl⟩ | ⟨φ, hφ, rfl⟩) ψ hψ
  · obtain ⟨h, hh, heq⟩ := hf₁.2 φ hφ ψ hψ
    exact ⟨h, isCornerSmoothOn_mono hh (image_mono fun y hy => ⟨hy.1.1, hy.2⟩),
      fun y hy => heq y ⟨hy.1.1, hy.2⟩⟩
  · obtain ⟨h, hh, heq⟩ := hf₂.2 φ hφ ψ hψ
    exact ⟨h, isCornerSmoothOn_mono hh (image_mono fun y hy => ⟨hy.1.1, hy.2⟩),
      fun y hy => heq y ⟨hy.1.1, hy.2⟩⟩

/-- Open submanifold `{p : M // p ∈ U}` of a `k`-manifold with corners `M`. -/
noncomputable def openSubChart {k : ℕ} {P : Type} [TopologicalSpace P]
    {U : Set P} (hU : IsOpen U) (hne : Nonempty U) (φ : OpenPartialHomeomorph P (Quadrant k)) :
    OpenPartialHomeomorph U (Quadrant k) := by
  classical
  exact
    { toFun := fun x => φ x.1
      invFun := fun u => if hu : φ.symm u ∈ U then ⟨φ.symm u, hu⟩ else hne.some
      source := {x : U | True ∧ x.1 ∈ φ.source}
      target := {u | u ∈ φ.target ∧ φ.symm u ∈ U}
      map_source' := fun x hx => ⟨φ.map_source hx.2, by rw [φ.left_inv hx.2]; exact x.2⟩
      map_target' := fun u hu => by rw [dif_pos hu.2]; exact ⟨trivial, φ.map_target hu.1⟩
      left_inv' := fun x hx => by
        have h1 : φ.symm (φ x.1) ∈ U := by rw [φ.left_inv hx.2]; exact x.2
        rw [dif_pos h1]; exact Subtype.ext (φ.left_inv hx.2)
      right_inv' := fun u hu => by rw [dif_pos hu.2]; exact φ.right_inv hu.1
      open_source := by convert φ.open_source.preimage continuous_subtype_val using 1; ext x; simp
      open_target := φ.symm.isOpen_inter_preimage hU
      continuousOn_toFun := φ.continuousOn.comp continuous_subtype_val.continuousOn fun _ h => h.2
      continuousOn_invFun := fun u hu => tendsto_subtype_rng.mpr
        ((φ.continuousAt_symm hu.1).continuousWithinAt.congr
          (fun _ hv => by rw [dif_pos hv.2]) (by rw [dif_pos hu.2])) }

noncomputable def cornerOpenSub {k : ℕ} (M : CornerManifold k)
    (U : Set M.Carrier) (hU : IsOpen U) : CornerManifold k :=
  letI := M.top; have := M.hausdorff; have := M.secondCountable
  { Carrier := U
    top := inferInstance
    hausdorff := inferInstance
    secondCountable := inferInstance
    atlas := {ψ | ∃ (hne : Nonempty U) (φ : OpenPartialHomeomorph M.Carrier (Quadrant k)), φ ∈ M.atlas ∧ ψ = openSubChart hU hne φ}
    cover := fun ⟨p, hp⟩ => by
      obtain ⟨φ, hφ, hpφ⟩ := M.cover p
      exact ⟨openSubChart hU ⟨⟨p, hp⟩⟩ φ, ⟨⟨⟨p, hp⟩⟩, φ, hφ, rfl⟩, trivial, hpφ⟩
    compat := by
      have half : ∀ {hne₁ hne₂ : Nonempty U} {φ₁ φ₂}, φ₁ ∈ M.atlas → φ₂ ∈ M.atlas →
          CornerTransitionSmooth (openSubChart hU hne₁ φ₁) (openSubChart hU hne₂ φ₂) id := by
        intro hne₁ hne₂ φ₁ φ₂ h₁ h₂
        obtain ⟨g, hg, heq⟩ := (M.compat φ₁ h₁ φ₂ h₂).1
        have hok : ∀ y, y ∈ (openSubChart hU hne₁ φ₁).target ∩
            (openSubChart hU hne₁ φ₁).symm ⁻¹' (id ⁻¹' (openSubChart hU hne₂ φ₂).source) →
            y ∈ φ₁.target ∧ φ₁.symm y ∈ φ₂.source := fun y hy => by
          have hsym : ((openSubChart hU hne₁ φ₁).symm y).1 = φ₁.symm y := by
            classical change (if hu : φ₁.symm y ∈ U then (⟨φ₁.symm y, hu⟩ : U) else hne₁.some).1 = _
            rw [dif_pos hy.1.2]
          exact ⟨hy.1.1, hsym ▸ hy.2.2⟩
        refine ⟨g, isCornerSmoothOn_mono hg (image_mono fun y hy => hok y hy),
          fun y hy => (heq y (hok y hy)).trans ?_⟩
        have hsym : ((openSubChart hU hne₁ φ₁).symm y).1 = φ₁.symm y := by
          classical change (if hu : φ₁.symm y ∈ U then (⟨φ₁.symm y, hu⟩ : U) else hne₁.some).1 = _
          rw [dif_pos hy.1.2]
        exact congr_arg (fun a => (φ₂ a).1) hsym.symm
      rintro _ ⟨_, φ₁, h₁, rfl⟩ _ ⟨_, φ₂, h₂, rfl⟩
      exact ⟨half h₁ h₂, half h₂ h₁⟩ }

lemma isCornerSmoothMap_subtypeVal {k : ℕ} (M : CornerManifold k)
    (U : Set M.Carrier) (hU : IsOpen U) :
    IsCornerSmoothMap (cornerOpenSub M U hU) M Subtype.val := by
  refine ⟨continuous_subtype_val, ?_⟩
  rintro _ ⟨hne, φ₁, h₁, rfl⟩ φ₂ h₂
  obtain ⟨g, hg, heq⟩ := (M.compat φ₁ h₁ φ₂ h₂).1
  have hsym : ∀ y, φ₁.symm y ∈ U → ((openSubChart hU hne φ₁).symm y).1 = φ₁.symm y := fun y hy => by
    classical change (if hu : φ₁.symm y ∈ U then (⟨φ₁.symm y, hu⟩ : U) else hne.some).1 = _
    rw [dif_pos hy]
  have hok : ∀ y (hy : y ∈ (openSubChart hU hne φ₁).target ∩
      (openSubChart hU hne φ₁).symm ⁻¹' (Subtype.val ⁻¹' φ₂.source)),
      y ∈ φ₁.target ∧ φ₁.symm y ∈ φ₂.source := fun y hy =>
    ⟨hy.1.1, hsym y hy.1.2 ▸ hy.2⟩
  refine ⟨g, isCornerSmoothOn_mono hg (image_mono fun y hy => hok y hy),
    fun y hy => (heq y (hok y hy)).trans (congr_arg (fun a => (φ₂ a).1) (hsym y hy.1.2).symm)⟩

lemma isCornerSmoothMap_codRestrict {k₁ k₂ : ℕ} {M₁ : CornerManifold k₁}
    {M₂ : CornerManifold k₂} {U : Set M₂.Carrier} (hU : IsOpen U)
    {f : M₁.Carrier → M₂.Carrier} (hf : IsCornerSmoothMap M₁ M₂ f)
    (hmem : ∀ p, f p ∈ U) :
    IsCornerSmoothMap M₁ (cornerOpenSub M₂ U hU) (fun p => ⟨f p, hmem p⟩) := by
  refine ⟨hf.1.subtype_mk hmem, ?_⟩
  rintro φ₁ h₁ _ ⟨_, φ₂, h₂, rfl⟩
  obtain ⟨g, hg, heq⟩ := hf.2 φ₁ h₁ φ₂ h₂
  exact ⟨g, isCornerSmoothOn_mono hg (image_mono fun y hy => ⟨hy.1, hy.2.2⟩),
    fun y hy => heq y ⟨hy.1, hy.2.2⟩⟩

lemma locallyConnected_quadrant (k : ℕ) : LocallyConnectedSpace (Quadrant k) := by
  refine locallyConnectedSpace_iff_connected_subsets.mpr fun x U hU => ?_
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
  let B : Set (Quadrant k) := Metric.ball x ε
  refine ⟨B, Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε), ?_, hball⟩
  have hconv : Convex ℝ (Quadrant k ∩ Metric.ball x.1 ε) :=
    (show Convex ℝ (Quadrant k) from fun a ha b hb s t hs ht _ i =>
      add_nonneg (mul_nonneg hs (ha i)) (mul_nonneg ht (hb i))).inter (convex_ball x.1 ε)
  let f : (Quadrant k ∩ Metric.ball x.1 ε : Set (Fin k → ℝ)) → Quadrant k :=
    fun z => ⟨z.1, z.2.1⟩
  have hfc : Continuous f := Continuous.subtype_mk continuous_subtype_val _
  have hrange : Set.range f = B := by
    ext y; constructor
    · rintro ⟨z, rfl⟩; exact z.2.2
    · intro hy; exact ⟨⟨y.1, y.2, hy⟩, rfl⟩
  rw [← hrange]
  have : PreconnectedSpace (Quadrant k ∩ Metric.ball x.1 ε : Set (Fin k → ℝ)) :=
    Subtype.preconnectedSpace hconv.isPreconnected
  exact isPreconnected_range hfc

lemma locallyConnected_corner {k : ℕ} (M : CornerManifold k) :
    LocallyConnectedSpace M.Carrier := by
  refine locallyConnectedSpace_iff_connected_subsets.mpr fun p U hU => ?_
  obtain ⟨φ, _, hp⟩ := M.cover p
  obtain ⟨O, hOU, hOo, hpO⟩ := mem_nhds_iff.mp hU
  have hV : φ.target ∩ φ.symm ⁻¹' (O ∩ φ.source) ∈ nhds (φ p) :=
    (φ.symm.isOpen_inter_preimage (hOo.inter φ.open_source)).mem_nhds
      ⟨φ.map_source hp, by simp [φ.left_inv hp, hpO, hp]⟩
  obtain ⟨W, hWnhds, hWconn, hWsub⟩ :=
    (locallyConnectedSpace_iff_connected_subsets.mp (locallyConnected_quadrant k)) (φ p) _ hV
  have hWT : W ⊆ φ.target := fun y hy => (hWsub hy).1
  refine ⟨φ.symm '' W, ?_, hWconn.image φ.symm (φ.continuousOn_invFun.mono hWT), ?_⟩
  · obtain ⟨W₀, hW₀W, hW₀o, hφpW₀⟩ := mem_nhds_iff.mp hWnhds
    refine mem_of_superset ((φ.isOpen_inter_preimage hW₀o).mem_nhds ⟨hp, hφpW₀⟩) ?_
    rintro q ⟨hq, hqW₀⟩; exact ⟨φ q, hW₀W hqW₀, φ.left_inv hq⟩
  · rintro _ ⟨y, hy, rfl⟩; exact hOU (hWsub hy).2.1

/-! #### Boundary Facet Permutation Lemma for Corner Diffeomorphisms -/

lemma quadrant_deriv_nonneg {m : ℕ} {g : (Fin m → ℝ) → ℝ} {x : Fin m → ℝ}
    {L : (Fin m → ℝ) →L[ℝ] ℝ} (hg : HasFDerivAt g L x) (hgx : g x = 0)
    (i : Fin m) (hpos : ∀ᶠ t : ℝ in nhdsWithin 0 (Ioi 0), 0 ≤ g (x + t • Pi.single i 1)) :
    0 ≤ L (Pi.single i 1) := by
  have hlin : HasDerivAt (fun t : ℝ => x + t • Pi.single i (1 : ℝ)) (Pi.single i 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single i (1 : ℝ))).const_add x
  have hd : HasDerivAt (fun t : ℝ => g (x + t • Pi.single i 1)) (L (Pi.single i 1)) 0 := by
    have hg0 : HasFDerivAt g L (x + (0 : ℝ) • Pi.single i (1 : ℝ)) := by simpa using hg
    exact hg0.comp_hasDerivAt 0 hlin
  refine ge_of_tendsto hd.tendsto_slope_zero_right ?_
  filter_upwards [hpos, self_mem_nhdsWithin] with t ht (ht0 : 0 < t)
  simp only [zero_add, zero_smul, add_zero, hgx, sub_zero, smul_eq_mul]
  exact mul_nonneg (inv_nonneg.mpr ht0.le) ht

lemma quadrant_deriv_eq_zero {m : ℕ} {g : (Fin m → ℝ) → ℝ} {x : Fin m → ℝ}
    {L : (Fin m → ℝ) →L[ℝ] ℝ} (hg : HasFDerivAt g L x) (hgx : g x = 0)
    (i : Fin m) (hpos : ∀ᶠ t : ℝ in nhds 0, 0 ≤ g (x + t • Pi.single i 1)) :
    L (Pi.single i 1) = 0 := by
  have h1 : 0 ≤ L (Pi.single i 1) :=
    quadrant_deriv_nonneg hg hgx i (hpos.filter_mono nhdsWithin_le_nhds)
  have hlin : HasDerivAt (fun t : ℝ => x + (-t) • Pi.single i (1 : ℝ))
      (-Pi.single i 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).neg.smul_const (Pi.single i (1 : ℝ))).const_add x
  have hd : HasDerivAt (fun t : ℝ => g (x + (-t) • Pi.single i 1))
      (L (-Pi.single i 1)) 0 := by
    have hg0 : HasFDerivAt g L (x + (-(0 : ℝ)) • Pi.single i (1 : ℝ)) := by simpa using hg
    exact hg0.comp_hasDerivAt 0 hlin
  have hneg : ∀ᶠ t : ℝ in nhdsWithin 0 (Ioi 0), 0 ≤ g (x + (-t) • Pi.single i 1) :=
    ((continuous_neg.tendsto (0 : ℝ)).eventually (by simpa using hpos)).filter_mono
      nhdsWithin_le_nhds
  have h2 : 0 ≤ -L (Pi.single i 1) := by
    rw [← map_neg]
    refine ge_of_tendsto hd.tendsto_slope_zero_right ?_
    filter_upwards [hneg, self_mem_nhdsWithin] with t ht (ht0 : 0 < t)
    simp only [zero_add, neg_zero, zero_smul, add_zero, hgx, sub_zero, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr ht0.le) ht
  linarith

lemma quadrant_comp_fderiv_id {m : ℕ} {F G : (Fin m → ℝ) → (Fin m → ℝ)}
    {x : Fin m → ℝ} {LF LG : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ)}
    (hx : x ∈ Quadrant m) (hF : HasFDerivAt F LF x) (hG : HasFDerivAt G LG (F x))
    {δ : ℝ} (hδ : 0 < δ)
    (hinv : ∀ z ∈ Quadrant m ∩ Metric.ball x δ, G (F z) = z) :
    LG.comp LF = ContinuousLinearMap.id ℝ (Fin m → ℝ) := by
  have hbasis : ∀ i : Fin m, LG (LF (Pi.single i 1)) = Pi.single i 1 := fun i => by
    have hlin : HasDerivAt (fun t : ℝ => x + t • Pi.single i (1 : ℝ)) (Pi.single i 1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single i (1 : ℝ))).const_add x
    have hd : HasDerivAt (fun t : ℝ => G (F (x + t • Pi.single i 1)))
        (LG (LF (Pi.single i 1))) 0 := by
      have hF0 : HasFDerivAt F LF (x + (0 : ℝ) • Pi.single i (1 : ℝ)) := by simpa using hF
      have hG0 : HasFDerivAt G LG (F (x + (0 : ℝ) • Pi.single i (1 : ℝ))) := by simpa using hG
      exact hG0.comp_hasDerivAt 0 (hF0.comp_hasDerivAt 0 hlin)
    have heq : ∀ᶠ t : ℝ in nhdsWithin 0 (Ioi 0),
        t⁻¹ • (G (F (x + (0 + t) • Pi.single i 1)) - G (F (x + (0 : ℝ) • Pi.single i 1))) =
          Pi.single i 1 := by
      filter_upwards [Ioo_mem_nhdsGT hδ] with t ⟨ht0, htδ⟩
      have hzQ : x + t • Pi.single i (1 : ℝ) ∈ Quadrant m := fun r => by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        by_cases hri : r = i
        · subst hri; simp; linarith [hx r]
        · simp [Pi.single_eq_of_ne hri]; exact hx r
      have hzB : x + t • Pi.single i (1 : ℝ) ∈ Metric.ball x δ := by
        rw [Metric.mem_ball, dist_self_add_left, norm_smul, Real.norm_of_nonneg ht0.le]
        have hn : ‖(Pi.single i (1 : ℝ) : Fin m → ℝ)‖ ≤ 1 :=
          (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun r => by
            by_cases hri : r = i <;> simp [hri]
        linarith [mul_le_of_le_one_right ht0.le hn]
      have hx0 : G (F x) = x := hinv x ⟨hx, Metric.mem_ball_self hδ⟩
      simp only [zero_add, zero_smul, add_zero, hinv _ ⟨hzQ, hzB⟩, hx0,
        add_sub_cancel_left, inv_smul_smul₀ ht0.ne']
    exact tendsto_nhds_unique (hd.tendsto_slope_zero_right.congr' heq) tendsto_const_nhds
  ext v r
  have hv : v = ∑ i : Fin m, v i • Pi.single i (1 : ℝ) := by ext s; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  simp only [ContinuousLinearMap.comp_apply, map_sum, map_smul, hbasis]
  rw [← hv]; rfl

lemma corner_diffeo_facet_perm_point {m : ℕ} {F G : (Fin m → ℝ) → (Fin m → ℝ)}
    {x : Fin m → ℝ} (hx : x ∈ Quadrant m) (hFx : F x ∈ Quadrant m)
    {LF LG : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ)}
    (hF : HasFDerivAt F LF x) (hG : HasFDerivAt G LG (F x))
    {δ : ℝ} (hδ : 0 < δ)
    (hFQ : ∀ z ∈ Quadrant m ∩ Metric.ball x δ, F z ∈ Quadrant m)
    (hGQ : ∀ w ∈ Quadrant m ∩ Metric.ball (F x) δ, G w ∈ Quadrant m)
    (hGF : ∀ z ∈ Quadrant m ∩ Metric.ball x δ, G (F z) = z)
    (hFG : ∀ w ∈ Quadrant m ∩ Metric.ball (F x) δ, F (G w) = w) :
    (∀ i, x i = 0 → ∃ j, F x j = 0 ∧ 0 < LF (Pi.single i 1) j ∧ 0 < LG (Pi.single j 1) i ∧
      (∀ j', F x j' = 0 → j' ≠ j → LF (Pi.single i 1) j' = 0)) ∧
    (Finset.univ.filter fun i => x i = 0).card =
      (Finset.univ.filter fun j => F x j = 0).card := by
  have hcompGF := quadrant_comp_fderiv_id hx hF hG hδ hGF
  have hcompFG := quadrant_comp_fderiv_id hFx hG (by rwa [hGF x ⟨hx, Metric.mem_ball_self hδ⟩]) hδ hFG
  have hF_coord : ∀ j, HasFDerivAt (fun z => F z j)
      ((ContinuousLinearMap.proj j).comp LF) x :=
    fun j => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) j).hasFDerivAt.comp x hF
  have hG_coord : ∀ i, HasFDerivAt (fun w => G w i)
      ((ContinuousLinearMap.proj i).comp LG) (F x) :=
    fun i => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) i).hasFDerivAt.comp (F x) hG
  have hF_nonneg : ∀ i j, x i = 0 → F x j = 0 → 0 ≤ LF (Pi.single i 1) j := by
    intro i j _ hxj
    refine quadrant_deriv_nonneg (hF_coord j) hxj i ?_
    filter_upwards [Ioo_mem_nhdsGT hδ] with t ⟨ht0, htδ⟩
    refine hFQ _ ⟨fun r => ?_, ?_⟩ j
    · by_cases hri : r = i
      · subst hri; simp; linarith [hx r]
      · simp [Pi.single_eq_of_ne hri]; exact hx r
    · rw [Metric.mem_ball, dist_self_add_left, norm_smul, Real.norm_of_nonneg ht0.le]
      have hn : ‖(Pi.single i (1 : ℝ) : Fin m → ℝ)‖ ≤ 1 :=
        (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun r => by
          by_cases hri : r = i <;> simp [hri]
      linarith [mul_le_of_le_one_right ht0.le hn]
  have hF_zero : ∀ i j, x i ≠ 0 → F x j = 0 → LF (Pi.single i 1) j = 0 := by
    intro i j hxi hxj
    have hxip : 0 < x i := lt_of_le_of_ne (hx i) (Ne.symm hxi)
    refine quadrant_deriv_eq_zero (hF_coord j) hxj i ?_
    have hε : 0 < min δ (x i) := lt_min hδ hxip
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε] with t ht
    have htabs : |t| < min δ (x i) := by simpa [Real.dist_eq] using ht
    refine hFQ _ ⟨fun r => ?_, ?_⟩ j
    · by_cases hri : r = i
      · subst hri; simp; linarith [(abs_lt.mp (lt_of_lt_of_le htabs (min_le_right _ _))).1]
      · simp [Pi.single_eq_of_ne hri]; exact hx r
    · rw [Metric.mem_ball, dist_self_add_left, norm_smul, Real.norm_eq_abs]
      have hn : ‖(Pi.single i (1 : ℝ) : Fin m → ℝ)‖ ≤ 1 :=
        (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun r => by
          by_cases hri : r = i <;> simp [hri]
      linarith [mul_le_of_le_one_right (abs_nonneg t) hn,
        lt_of_lt_of_le htabs (min_le_left _ _)]
  have hG_nonneg : ∀ j i, F x j = 0 → x i = 0 → 0 ≤ LG (Pi.single j 1) i := by
    intro j i hxj hxi
    have hGFx : G (F x) i = 0 := by rw [hGF x ⟨hx, Metric.mem_ball_self hδ⟩, hxi]
    refine quadrant_deriv_nonneg (hG_coord i) hGFx j ?_
    filter_upwards [Ioo_mem_nhdsGT hδ] with t ⟨ht0, htδ⟩
    refine hGQ _ ⟨fun r => ?_, ?_⟩ i
    · by_cases hrj : r = j
      · subst hrj; simp; linarith [hFx r]
      · simp [Pi.single_eq_of_ne hrj]; exact hFx r
    · rw [Metric.mem_ball, dist_self_add_left, norm_smul, Real.norm_of_nonneg ht0.le]
      have hn : ‖(Pi.single j (1 : ℝ) : Fin m → ℝ)‖ ≤ 1 :=
        (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun r => by
          by_cases hrj : r = j <;> simp [hrj]
      linarith [mul_le_of_le_one_right ht0.le hn]
  have hG_zero : ∀ j i, F x j ≠ 0 → x i = 0 → LG (Pi.single j 1) i = 0 := by
    intro j i hxj hxi
    have hGFx : G (F x) i = 0 := by rw [hGF x ⟨hx, Metric.mem_ball_self hδ⟩, hxi]
    have hxjp : 0 < F x j := lt_of_le_of_ne (hFx j) (Ne.symm hxj)
    refine quadrant_deriv_eq_zero (hG_coord i) hGFx j ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (lt_min hδ hxjp)] with t ht
    have htabs : |t| < min δ (F x j) := by simpa [Real.dist_eq] using ht
    refine hGQ _ ⟨fun r => ?_, ?_⟩ i
    · by_cases hrj : r = j
      · subst hrj; simp; linarith [(abs_lt.mp (lt_of_lt_of_le htabs (min_le_right _ _))).1]
      · simp [Pi.single_eq_of_ne hrj]; exact hFx r
    · rw [Metric.mem_ball, dist_self_add_left, norm_smul, Real.norm_eq_abs]
      have hn : ‖(Pi.single j (1 : ℝ) : Fin m → ℝ)‖ ≤ 1 :=
        (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun r => by
          by_cases hrj : r = j <;> simp [hrj]
      linarith [mul_le_of_le_one_right (abs_nonneg t) hn,
        lt_of_lt_of_le htabs (min_le_left _ _)]
  have hprodGF : ∀ i₁ i₂, x i₁ = 0 →
      (∑ j ∈ Finset.univ.filter (fun j => F x j = 0),
        LG (Pi.single j 1) i₁ * LF (Pi.single i₂ 1) j) = if i₁ = i₂ then 1 else 0 := by
    intro i₁ i₂ hi₁
    have h1 := congr_fun (congr_arg (fun T : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ) =>
      T (Pi.single i₂ 1)) hcompGF) i₁
    have hexp : LF (Pi.single i₂ 1) = ∑ j : Fin m, LF (Pi.single i₂ 1) j • Pi.single j 1 := by
      ext s; simp [Finset.sum_apply, Pi.single_apply]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1
    rw [hexp, map_sum] at h1
    simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Pi.single_apply] at h1

    have h1s : (∑ j : Fin m, LF (Pi.single i₂ 1) j * LG (Pi.single j 1) i₁) = if i₁ = i₂ then 1 else 0 := by rw [h1]
    rw [← h1s, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hxj : F x j = 0
    · simp [hxj, mul_comm]
    · simp [hxj, hG_zero j i₁ hxj hi₁]
  have hprodFG : ∀ j₁ j₂, F x j₁ = 0 →
      (∑ i ∈ Finset.univ.filter (fun i => x i = 0),
        LF (Pi.single i 1) j₁ * LG (Pi.single j₂ 1) i) = if j₁ = j₂ then 1 else 0 := by
    intro j₁ j₂ hj₁
    have h1 := congr_fun (congr_arg (fun T : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ) =>
      T (Pi.single j₂ 1)) hcompFG) j₁
    have hexp : LG (Pi.single j₂ 1) = ∑ i : Fin m, LG (Pi.single j₂ 1) i • Pi.single i 1 := by
      ext s; simp [Finset.sum_apply, Pi.single_apply]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1
    rw [hexp, map_sum] at h1
    simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Pi.single_apply] at h1

    have h1s : (∑ i : Fin m, LG (Pi.single j₂ 1) i * LF (Pi.single i 1) j₁) = if j₁ = j₂ then 1 else 0 := by rw [h1]
    rw [← h1s, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hxi : x i = 0
    · simp [hxi, mul_comm]
    · simp [hxi, hF_zero i j₁ hxi hj₁]
  have hexJ : ∀ i, x i = 0 → ∃ j, F x j = 0 ∧
      0 < LF (Pi.single i 1) j ∧ 0 < LG (Pi.single j 1) i ∧
      ∀ j', F x j' = 0 → j' ≠ j → LF (Pi.single i 1) j' = 0 := by
    intro i hi
    have hsum := hprodGF i i hi
    simp only [↓reduceIte] at hsum
    obtain ⟨j, hjF, hne⟩ : ∃ j ∈ Finset.univ.filter (fun j => F x j = 0),
        LG (Pi.single j 1) i * LF (Pi.single i 1) j ≠ 0 := by
      by_contra hall; push Not at hall
      rw [Finset.sum_eq_zero hall] at hsum; norm_num at hsum
    have hj0 : F x j = 0 := (Finset.mem_filter.mp hjF).2
    have ha : 0 < LF (Pi.single i 1) j :=
      lt_of_le_of_ne (hF_nonneg i j hi hj0) (right_ne_zero_of_mul hne).symm
    have hb : 0 < LG (Pi.single j 1) i :=
      lt_of_le_of_ne (hG_nonneg j i hj0 hi) (left_ne_zero_of_mul hne).symm
    refine ⟨j, hj0, ha, hb, fun j' hj'0 hne' => ?_⟩
    have h0 := hprodFG j' j hj'0
    simp only [if_neg hne'] at h0
    have hterm : LF (Pi.single i 1) j' * LG (Pi.single j 1) i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i' hi' =>
        mul_nonneg (hF_nonneg i' j' (Finset.mem_filter.mp hi').2 hj'0)
          (hG_nonneg j i' hj0 (Finset.mem_filter.mp hi').2)).mp h0 i
        (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
    exact (mul_eq_zero.mp hterm).resolve_right hb.ne'
  refine ⟨hexJ, ?_⟩
  have hle1 : (Finset.univ.filter fun i => x i = 0).card ≤
      (Finset.univ.filter fun j => F x j = 0).card := by
    refine Finset.card_le_card_of_injOn
      (fun i => if hi : x i = 0 then (hexJ i hi).choose else i)
      (fun i hi => by
        have hi0 := (Finset.mem_filter.mp hi).2
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, mem_ofPred_eq, dif_pos hi0]
        exact (hexJ i hi0).choose_spec.1)
      (fun i₁ hi₁ i₂ hi₂ heq => ?_)
    have h1 := (Finset.mem_filter.mp hi₁).2
    have h2 := (Finset.mem_filter.mp hi₂).2
    simp only [dif_pos h1, dif_pos h2] at heq
    by_contra hne
    let j := (hexJ i₁ h1).choose
    have hj0 : F x j = 0 := (hexJ i₁ h1).choose_spec.1
    have hb1 : 0 < LG (Pi.single j 1) i₁ := (hexJ i₁ h1).choose_spec.2.2.1
    have ha2 : 0 < LF (Pi.single i₂ 1) j := by dsimp only [j]; rw [heq]; exact (hexJ i₂ h2).choose_spec.2.1
    have h0 := hprodGF i₁ i₂ h1
    simp only [if_neg hne] at h0
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun j' hj' =>
      mul_nonneg (hG_nonneg j' i₁ (Finset.mem_filter.mp hj').2 h1)
        (hF_nonneg i₂ j' h2 (Finset.mem_filter.mp hj').2)).mp h0 j
      (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj0⟩)
    linarith [mul_pos hb1 ha2]
  have hle2 : (Finset.univ.filter fun j => F x j = 0).card ≤
      (Finset.univ.filter fun i => x i = 0).card := by
    refine Finset.card_le_card_of_surjOn
      (fun i => if hi : x i = 0 then (hexJ i hi).choose else i) ?_
    intro j hj
    have hj0 := (Finset.mem_filter.mp hj).2
    have hsum := hprodFG j j hj0
    simp only [↓reduceIte] at hsum
    obtain ⟨i, hiF, hne⟩ : ∃ i ∈ Finset.univ.filter (fun i => x i = 0),
        LF (Pi.single i 1) j * LG (Pi.single j 1) i ≠ 0 := by
      by_contra hall; push Not at hall
      rw [Finset.sum_eq_zero hall] at hsum; norm_num at hsum
    have hi0 := (Finset.mem_filter.mp hiF).2
    refine ⟨i, hiF, ?_⟩
    simp only [dif_pos hi0]
    by_contra hnej
    exact left_ne_zero_of_mul hne ((hexJ i hi0).choose_spec.2.2.2 j hj0 (Ne.symm hnej))
  exact le_antisymm hle1 hle2

/-- Local facet bijection for compatible corner charts: if `φ₁, φ₂ ∈ M.atlas`, `p ∈ φ₁.source ∩
φ₂.source`, and `(φ₁ p)_i = 0`, there is a unique `j` with `(φ₂ p)_j = 0` and an open
neighborhood `U ⊆ φ₁.source ∩ φ₂.source` of `p` on which `(φ₁ q)_i = 0 ↔ (φ₂ q)_j = 0`. -/
lemma chart_facet_perm {m : ℕ} (M : CornerManifold m)
    {φ₁ φ₂ : OpenPartialHomeomorph M.Carrier (Quadrant m)}
    (hφ₁ : φ₁ ∈ M.atlas) (hφ₂ : φ₂ ∈ M.atlas)
    {p : M.Carrier} (hp₁ : p ∈ φ₁.source) (hp₂ : p ∈ φ₂.source)
    {i : Fin m} (hpi : (φ₁ p).1 i = 0) :
    ∃ j : Fin m, (φ₂ p).1 j = 0 ∧
      ∃ U : Set M.Carrier, IsOpen U ∧ p ∈ U ∧ U ⊆ φ₁.source ∩ φ₂.source ∧
        ∀ q ∈ U, (φ₁ q).1 i = 0 ↔ (φ₂ q).1 j = 0 := by
  let x := (φ₁ p).1; let y := (φ₂ p).1
  have hxQ : x ∈ Quadrant m := (φ₁ p).2
  have hyQ : y ∈ Quadrant m := (φ₂ p).2
  obtain ⟨h₁₂, hh₁₂, heq₁₂⟩ := (M.compat φ₁ hφ₁ φ₂ hφ₂).1
  obtain ⟨h₂₁, hh₂₁, heq₂₁⟩ := (M.compat φ₁ hφ₁ φ₂ hφ₂).2
  let D₁₂ := φ₁.target ∩ φ₁.symm ⁻¹' φ₂.source
  let D₂₁ := φ₂.target ∩ φ₂.symm ⁻¹' φ₁.source
  have hxp : φ₁ p ∈ D₁₂ := ⟨φ₁.map_source hp₁, by simp [φ₁.left_inv hp₁, hp₂]⟩
  have hyp : φ₂ p ∈ D₂₁ := ⟨φ₂.map_source hp₂, by simp [φ₂.left_inv hp₂, hp₁]⟩
  obtain ⟨W₁, F, hW₁, hxW₁, hF, hFeq⟩ := hh₁₂ x ⟨φ₁ p, hxp, rfl⟩
  obtain ⟨W₂, G, hW₂, hyW₂, hG, hGeq⟩ := hh₂₁ y ⟨φ₂ p, hyp, rfl⟩
  have hFx : F x = y := by
    rw [← hFeq x ⟨⟨φ₁ p, hxp, rfl⟩, hxW₁⟩, heq₁₂ (φ₁ p) hxp]; simp [φ₁.left_inv hp₁, y]
  have hGy : G y = x := by
    rw [← hGeq y ⟨⟨φ₂ p, hyp, rfl⟩, hyW₂⟩, heq₂₁ (φ₂ p) hyp]; simp [φ₂.left_inv hp₂, x]
  obtain ⟨O₁, hO₁, hD₁₂_eq⟩ := isOpen_induced_iff.mp (φ₁.symm.isOpen_inter_preimage φ₂.open_source)
  obtain ⟨O₂, hO₂, hD₂₁_eq⟩ := isOpen_induced_iff.mp (φ₂.symm.isOpen_inter_preimage φ₁.open_source)
  have hxO₁ : x ∈ O₁ := by have : φ₁ p ∈ Subtype.val ⁻¹' O₁ := hD₁₂_eq ▸ hxp; exact this
  have hyO₂ : y ∈ O₂ := by have : φ₂ p ∈ Subtype.val ⁻¹' O₂ := hD₂₁_eq ▸ hyp; exact this
  obtain ⟨δ₁, hδ₁, hB₁⟩ := Metric.isOpen_iff.mp (hW₁.inter hO₁) x ⟨hxW₁, hxO₁⟩
  obtain ⟨δ₂, hδ₂, hB₂⟩ := Metric.isOpen_iff.mp (hW₂.inter hO₂) y ⟨hyW₂, hyO₂⟩

  have hF_val : ∀ (z : Fin m → ℝ) (hzQ : z ∈ Quadrant m), z ∈ Metric.ball x δ₁ →
      (⟨z, hzQ⟩ : Quadrant m) ∈ D₁₂ ∧ F z = (φ₂ (φ₁.symm ⟨z, hzQ⟩)).1 := by
    intro z hzQ hzB
    have hzD : (⟨z, hzQ⟩ : Quadrant m) ∈ D₁₂ := (Set.ext_iff.mp hD₁₂_eq ⟨z, hzQ⟩).mp (hB₁ hzB).2
    exact ⟨hzD, (hFeq z ⟨⟨⟨z, hzQ⟩, hzD, rfl⟩, (hB₁ hzB).1⟩).symm.trans (heq₁₂ ⟨z, hzQ⟩ hzD)⟩
  have hG_val : ∀ (w : Fin m → ℝ) (hwQ : w ∈ Quadrant m), w ∈ Metric.ball y δ₂ →
      (⟨w, hwQ⟩ : Quadrant m) ∈ D₂₁ ∧ G w = (φ₁ (φ₂.symm ⟨w, hwQ⟩)).1 := by
    intro w hwQ hwB
    have hwD : (⟨w, hwQ⟩ : Quadrant m) ∈ D₂₁ := (Set.ext_iff.mp hD₂₁_eq ⟨w, hwQ⟩).mp (hB₂ hwB).2
    exact ⟨hwD, (hGeq w ⟨⟨⟨w, hwQ⟩, hwD, rfl⟩, (hB₂ hwB).1⟩).symm.trans (heq₂₁ ⟨w, hwQ⟩ hwD)⟩
  have hFc1 : ContDiffOn ℝ 1 F W₁ := hF.of_le (by simp)
  have hGc1 : ContDiffOn ℝ 1 G W₂ := hG.of_le (by simp)
  have hFdiff : ∀ z ∈ W₁, HasFDerivAt F (fderiv ℝ F z) z := fun z hz =>
    ((hFc1.differentiableOn one_ne_zero).differentiableAt (hW₁.mem_nhds hz)).hasFDerivAt
  have hGdiff : ∀ w ∈ W₂, HasFDerivAt G (fderiv ℝ G w) w := fun w hw =>
    ((hGc1.differentiableOn one_ne_zero).differentiableAt (hW₂.mem_nhds hw)).hasFDerivAt
  have hFcont : ContinuousAt F x := (hFdiff x hxW₁).continuousAt
  have hGcont : ContinuousAt G y := (hGdiff y hyW₂).continuousAt
  obtain ⟨δ₃, hδ₃, hFball⟩ := Metric.mem_nhds_iff.mp
    (hFcont (Metric.ball_mem_nhds (F x) (by linarith : 0 < δ₂ / 2)))
  obtain ⟨δ₄, hδ₄, hGball⟩ := Metric.mem_nhds_iff.mp
    (hGcont (Metric.ball_mem_nhds (G y) (by linarith : 0 < δ₁ / 2)))
  let δ₀ := min (min (δ₁ / 2) (δ₂ / 2)) (min δ₃ δ₄)
  have hδ₀ : 0 < δ₀ := lt_min (lt_min (half_pos hδ₁) (half_pos hδ₂)) (lt_min hδ₃ hδ₄)
  have hGF_loc : ∀ z ∈ Quadrant m ∩ Metric.ball x δ₀, G (F z) = z := by
    rintro z ⟨hzQ, hzB⟩
    have hz1 : z ∈ Metric.ball x δ₁ :=
      Metric.ball_subset_ball (le_trans (min_le_left _ _)
        (le_trans (min_le_left _ _) (half_le_self hδ₁.le))) hzB
    have hFz2 : F z ∈ Metric.ball y δ₂ := by
      have : F z ∈ Metric.ball (F x) (δ₂ / 2) :=
        hFball (Metric.ball_subset_ball (le_trans (min_le_right _ _) (min_le_left _ _)) hzB)
      rw [hFx] at this; exact Metric.ball_subset_ball (half_le_self hδ₂.le) this
    obtain ⟨hzD, hFe⟩ := hF_val z hzQ hz1
    have hFzQ : F z ∈ Quadrant m := hFe.symm ▸ (φ₂ (φ₁.symm ⟨z, hzQ⟩)).2
    obtain ⟨_, hGe⟩ := hG_val (F z) hFzQ hFz2
    have hsym : (⟨F z, hFzQ⟩ : Quadrant m) = φ₂ (φ₁.symm ⟨z, hzQ⟩) := Subtype.ext hFe
    rw [hGe, hsym, φ₂.left_inv hzD.2, φ₁.right_inv hzD.1]
  have hFG_loc : ∀ w ∈ Quadrant m ∩ Metric.ball y δ₀, F (G w) = w := by
    rintro w ⟨hwQ, hwB⟩
    have hw2 : w ∈ Metric.ball y δ₂ :=
      Metric.ball_subset_ball (le_trans (min_le_left _ _)
        (le_trans (min_le_right _ _) (half_le_self hδ₂.le))) hwB
    have hGw1 : G w ∈ Metric.ball x δ₁ := by
      have : G w ∈ Metric.ball (G y) (δ₁ / 2) :=
        hGball (Metric.ball_subset_ball (le_trans (min_le_right _ _) (min_le_right _ _)) hwB)
      rw [hGy] at this; exact Metric.ball_subset_ball (half_le_self hδ₁.le) this
    obtain ⟨hwD, hGe⟩ := hG_val w hwQ hw2
    have hGwQ : G w ∈ Quadrant m := hGe.symm ▸ (φ₁ (φ₂.symm ⟨w, hwQ⟩)).2
    obtain ⟨_, hFe⟩ := hF_val (G w) hGwQ hGw1
    have hsym : (⟨G w, hGwQ⟩ : Quadrant m) = φ₁ (φ₂.symm ⟨w, hwQ⟩) := Subtype.ext hGe
    rw [hFe, hsym, φ₁.left_inv hwD.2, φ₂.right_inv hwD.1]
  have hFQ_loc : ∀ z ∈ Quadrant m ∩ Metric.ball x δ₀, F z ∈ Quadrant m := fun z ⟨hzQ, hzB⟩ => by
    have hz1 : z ∈ Metric.ball x δ₁ := Metric.ball_subset_ball
      (le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (half_le_self hδ₁.le))) hzB
    exact (hF_val z hzQ hz1).2.symm ▸ (φ₂ (φ₁.symm ⟨z, hzQ⟩)).2
  have hGQ_loc : ∀ w ∈ Quadrant m ∩ Metric.ball y δ₀, G w ∈ Quadrant m := fun w ⟨hwQ, hwB⟩ => by
    have hw2 : w ∈ Metric.ball y δ₂ := Metric.ball_subset_ball
      (le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (half_le_self hδ₂.le))) hwB
    exact (hG_val w hwQ hw2).2.symm ▸ (φ₁ (φ₂.symm ⟨w, hwQ⟩)).2
  have hperm := corner_diffeo_facet_perm_point hxQ (hFx.symm ▸ hyQ) (hFdiff x hxW₁)
    (hFx.symm ▸ hGdiff y hyW₂) hδ₀ hFQ_loc (hFx.symm ▸ hGQ_loc) hGF_loc (hFx.symm ▸ hFG_loc)
  obtain ⟨j, hj0, ha_pos, hb_pos, hother⟩ := hperm.1 i hpi
  have hyj : y j = 0 := hFx ▸ hj0
  -- Forward local vanishing: if z ∈ Quadrant m close to x and z i = 0, then F z j = 0.
  have hfwd_vanish : ∀ {F' G' : (Fin m → ℝ) → (Fin m → ℝ)} {W₁' W₂' : Set (Fin m → ℝ)}
      {x' : Fin m → ℝ} {i' j' : Fin m} {η : ℝ},
      IsOpen W₁' → IsOpen W₂' → x' ∈ W₁' → F' x' ∈ W₂' →
      ContDiffOn ℝ 1 F' W₁' → ContDiffOn ℝ 1 G' W₂' →
      x' ∈ Quadrant m → F' x' ∈ Quadrant m → x' i' = 0 → F' x' j' = 0 →
      (∀ j'', F' x' j'' = 0 → j'' ≠ j' → fderiv ℝ F' x' (Pi.single i' 1) j'' = 0) →
      0 < η → Metric.ball x' η ⊆ W₁' → Metric.ball (F' x') η ⊆ W₂' →
      (∀ z ∈ Quadrant m ∩ Metric.ball x' η, F' z ∈ Quadrant m ∧ G' (F' z) = z) →
      (∀ w ∈ Quadrant m ∩ Metric.ball (F' x') η, G' w ∈ Quadrant m ∧ F' (G' w) = w) →
      ∃ ρ > 0, ρ ≤ η ∧ ∀ z ∈ Quadrant m ∩ Metric.ball x' ρ, z i' = 0 → F' z j' = 0 := by
    intro F' G' W₁' W₂' x' i' j' η hW₁' hW₂' hx' hy' hcF hcG hx'Q hy'Q hxi' hyj' hoth
      hη hBW₁ hBW₂ hFG1 hFG2
    have hcontF : ContinuousAt F' x' :=
      ((hcF.differentiableOn one_ne_zero).differentiableAt (hW₁'.mem_nhds hx')).continuousAt
    have hcontDF : ContinuousAt (fderiv ℝ F') x' :=
      ((hcF.continuousOn_fderiv_of_isOpen hW₁' le_rfl).continuousAt (hW₁'.mem_nhds hx'))
    have hcontDG : ContinuousAt (fderiv ℝ G') (F' x') :=
      ((hcG.continuousOn_fderiv_of_isOpen hW₂' le_rfl).continuousAt (hW₂'.mem_nhds hy'))
    have hpos_ev : ∀ᶠ z in nhds x', ∀ j'', F' x' j'' ≠ 0 → F' z j'' ≠ 0 := by
      rw [eventually_all]
      intro j''
      by_cases h0 : F' x' j'' = 0
      · exact Eventually.of_forall fun _ h => absurd h0 h
      · filter_upwards [((continuous_apply j'').continuousAt.comp hcontF).eventually_ne h0] with z hz _; exact hz
    have hsmall_ev : ∀ᶠ z in nhds x', ∀ j'', F' x' j'' = 0 → j'' ≠ j' →
        fderiv ℝ G' (F' z) (Pi.single j'' 1) i' * fderiv ℝ F' z (Pi.single i' 1) j'' < 1 := by
      rw [eventually_all]; intro j''
      by_cases hcond : F' x' j'' = 0 ∧ j'' ≠ j'
      · have hfn : ContinuousAt (fun z =>
            fderiv ℝ G' (F' z) (Pi.single j'' 1) i' *
              fderiv ℝ F' z (Pi.single i' 1) j'') x' :=
          (((continuous_apply i').continuousAt.comp
            ((ContinuousLinearMap.apply ℝ _ (Pi.single j'' 1)).continuous.continuousAt.comp
              (hcontDG.comp hcontF)))).mul
          ((continuous_apply j'').continuousAt.comp
            ((ContinuousLinearMap.apply ℝ _ (Pi.single i' 1)).continuous.continuousAt.comp hcontDF))
        have hval : fderiv ℝ G' (F' x') (Pi.single j'' 1) i' *
            fderiv ℝ F' x' (Pi.single i' 1) j'' = 0 := by
          rw [hoth j'' hcond.1 hcond.2, mul_zero]
        filter_upwards [hfn.eventually (Iio_mem_nhds (by dsimp only; rw [hval]; exact (zero_lt_one : (0 : ℝ) < 1)))] with z hz _ _; exact hz
      · exact Eventually.of_forall fun _ h1 h2 => absurd ⟨h1, h2⟩ hcond
    have hFeta : ∀ᶠ z in nhds x', F' z ∈ Metric.ball (F' x') (η / 2) :=
      hcontF (Metric.ball_mem_nhds (F' x') (half_pos hη))
    obtain ⟨ρ, hρ, hρall⟩ := Metric.mem_nhds_iff.mp
      (Filter.inter_mem (Metric.ball_mem_nhds x' (half_pos hη))
        (Filter.inter_mem hFeta (Filter.inter_mem hpos_ev hsmall_ev)))
    refine ⟨min ρ (η / 2), lt_min hρ (half_pos hη),
      le_trans (min_le_right _ _) (half_le_self hη.le), ?_⟩
    rintro z ⟨hzQ, hzB⟩ hzi
    have hzρ : z ∈ Metric.ball x' ρ := Metric.ball_subset_ball (min_le_left _ _) hzB
    -- Approximate z by depth-1 points z_ε with z_ε i' = 0 and z_ε s = max (z s) ε for s ≠ i'
    have hdist : dist z x' < min ρ (η / 2) := hzB
    let ε₀ := min ρ (η / 2) - dist z x'
    have hε₀ : 0 < ε₀ := sub_pos.mpr hdist
    let zε : ℝ → Fin m → ℝ := fun ε s => if s = i' then 0 else z s + ε
    have hvan : ∀ ε ∈ Ioo (0 : ℝ) ε₀, F' (zε ε) j' = 0 := by
      intro ε ⟨hεp, hεlt⟩
      have hzεQ : zε ε ∈ Quadrant m := fun s => by
        by_cases hs : s = i'
        · simp [zε, hs]
        · simp only [zε, if_neg hs]; linarith [hzQ s]
      have hzε_dist : dist (zε ε) z ≤ ε :=
        (dist_pi_le_iff hεp.le).mpr fun s => by
          by_cases hs : s = i'
          · simp [zε, hs, hzi, hεp.le]
          · simp [zε, if_neg hs, Real.norm_of_nonneg hεp.le]
      have hzεB : zε ε ∈ Metric.ball x' (min ρ (η / 2)) := by
        rw [Metric.mem_ball]
        calc dist (zε ε) x' ≤ dist (zε ε) z + dist z x' := dist_triangle _ _ _
          _ < ε₀ + dist z x' := by linarith
          _ = min ρ (η / 2) := sub_add_cancel _ _
      obtain ⟨hzε_h, hFzε_h, hpos_z, hsmall_z⟩ :=
        hρall (Metric.ball_subset_ball (min_le_left _ _) hzεB)
      have hδz : 0 < η / 2 := half_pos hη
      have hzεW : zε ε ∈ W₁' := hBW₁ (Metric.ball_subset_ball (half_le_self hη.le) hzε_h)
      have hFzεW : F' (zε ε) ∈ W₂' := hBW₂ (Metric.ball_subset_ball (half_le_self hη.le) hFzε_h)
      have hsub1 : Metric.ball (zε ε) (η / 2) ⊆ Metric.ball x' η := fun u hu => by
        rw [Metric.mem_ball] at hu hzε_h ⊢
        linarith [dist_triangle u (zε ε) x']
      have hsub2 : Metric.ball (F' (zε ε)) (η / 2) ⊆ Metric.ball (F' x') η := fun u hu => by
        change dist (F' (zε ε)) (F' x') < η / 2 at hFzε_h; rw [Metric.mem_ball] at hu ⊢
        linarith [dist_triangle u (F' (zε ε)) (F' x')]
      have hFzεQ : F' (zε ε) ∈ Quadrant m :=
        (hFG1 (zε ε) ⟨hzεQ, hsub1 (Metric.mem_ball_self hδz)⟩).1
      have hpz := corner_diffeo_facet_perm_point hzεQ hFzεQ
        ((hcF.differentiableOn one_ne_zero).differentiableAt (hW₁'.mem_nhds hzεW)).hasFDerivAt
        ((hcG.differentiableOn one_ne_zero).differentiableAt (hW₂'.mem_nhds hFzεW)).hasFDerivAt
        hδz
        (fun u ⟨huQ, huB⟩ => (hFG1 u ⟨huQ, hsub1 huB⟩).1)
        (fun w ⟨hwQ, hwB⟩ => (hFG2 w ⟨hwQ, hsub2 hwB⟩).1)
        (fun u ⟨huQ, huB⟩ => (hFG1 u ⟨huQ, hsub1 huB⟩).2)
        (fun w ⟨hwQ, hwB⟩ => (hFG2 w ⟨hwQ, hsub2 hwB⟩).2)
      obtain ⟨j₁, hj₁0, _, _, _⟩ := hpz.1 i' (by simp [zε])
      have hj₁_zero : F' x' j₁ = 0 := by
        by_contra hne; exact hpos_z j₁ hne hj₁0
      by_cases hjj : j₁ = j'
      · rwa [← hjj]
      · -- At depth-1 point zε ε, I_{zε} = {i'} so I_{F'(zε)} = {j₁}, forcing DG_{i',j₁} * DF_{j₁,i'} = 1
        have hcard1 : (Finset.univ.filter fun s => zε ε s = 0) = {i'} := by
          ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          refine ⟨fun hs => ?_, fun hs => by simp [zε, hs]⟩
          by_contra hsi; simp only [zε, if_neg hsi] at hs; linarith [hzQ s]
        have hcardF : (Finset.univ.filter fun r => F' (zε ε) r = 0).card = 1 := by
          rw [← hpz.2, hcard1, Finset.card_singleton]
        have hsetF : (Finset.univ.filter fun r => F' (zε ε) r = 0) = {j₁} :=
          (Finset.card_eq_one.mp hcardF).elim fun r₀ hr₀ => by
            have : j₁ ∈ ({r₀} : Finset (Fin m)) :=
              hr₀ ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ j₁, hj₁0⟩
            exact (Finset.mem_singleton.mp this).symm ▸ hr₀
        have hcomp := quadrant_comp_fderiv_id hzεQ
          ((hcF.differentiableOn one_ne_zero).differentiableAt (hW₁'.mem_nhds hzεW)).hasFDerivAt
          ((hcG.differentiableOn one_ne_zero).differentiableAt (hW₂'.mem_nhds hFzεW)).hasFDerivAt
          hδz (fun u ⟨huQ, huB⟩ => (hFG1 u ⟨huQ, hsub1 huB⟩).2)
        have h1 := congr_fun (congr_arg (fun T : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ) =>
          T (Pi.single i' 1)) hcomp) i'
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
          Pi.single_eq_same] at h1
        have hexp : fderiv ℝ F' (zε ε) (Pi.single i' 1) =
            ∑ r : Fin m, fderiv ℝ F' (zε ε) (Pi.single i' 1) r • Pi.single r 1 := by
          ext s; simp [Finset.sum_apply, Pi.single_apply]
        rw [hexp, map_sum] at h1
        simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h1
        rw [Finset.sum_eq_single j₁] at h1
        · linarith [hsmall_z j₁ hj₁_zero hjj]
        · intro r _ hrj₁
          have hr_ne : F' (zε ε) r ≠ 0 := fun hr0 => hrj₁ <| Finset.mem_singleton.mp
            (hsetF ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr0⟩)
          have hG0 : fderiv ℝ G' (F' (zε ε)) (Pi.single r 1) i' = 0 := by
            have hGi : HasFDerivAt (fun w => G' w i')
                ((ContinuousLinearMap.proj i').comp (fderiv ℝ G' (F' (zε ε)))) (F' (zε ε)) :=
              (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) i').hasFDerivAt.comp _
                ((hcG.differentiableOn one_ne_zero).differentiableAt (hW₂'.mem_nhds hFzεW)).hasFDerivAt
            have hGval : G' (F' (zε ε)) i' = 0 := by
              rw [(hFG1 (zε ε) ⟨hzεQ, hsub1 (Metric.mem_ball_self hδz)⟩).2]; simp [zε]
            have hrp : 0 < F' (zε ε) r := lt_of_le_of_ne (hFzεQ r) hr_ne.symm
            refine quadrant_deriv_eq_zero hGi hGval r ?_
            filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (lt_min hδz hrp)] with t ht
            have hta : |t| < min (η / 2) (F' (zε ε) r) := by simpa [Real.dist_eq] using ht
            refine (hFG2 _ ⟨fun s => ?_, hsub2 ?_⟩).1 i'
            · by_cases hsr : s = r
              · subst hsr; simp
                linarith [(abs_lt.mp (lt_of_lt_of_le hta (min_le_right _ _))).1]
              · simp [Pi.single_eq_of_ne hsr]; exact hFzεQ s
            · rw [Metric.mem_ball, dist_self_add_left, norm_smul, Real.norm_eq_abs]
              have hn : ‖(Pi.single r (1 : ℝ) : Fin m → ℝ)‖ ≤ 1 :=
                (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun s => by
                  by_cases hsr : s = r <;> simp [hsr]
              linarith [mul_le_of_le_one_right (abs_nonneg t) hn,
                lt_of_lt_of_le hta (min_le_left _ _)]
          rw [hG0, mul_zero]
        · intro h; exact absurd (Finset.mem_univ j₁) h
    have htend : Tendsto zε (nhdsWithin 0 (Ioi 0)) (nhds z) := by
      refine tendsto_pi_nhds.mpr fun s => ?_
      by_cases hs : s = i'
      · subst hs; simp [zε, hzi]
      · simp only [zε, if_neg hs]
        have : Tendsto (fun ε : ℝ => z s + ε) (nhds 0) (nhds (z s + 0)) :=
          tendsto_const_nhds.add tendsto_id
        rw [add_zero] at this; exact this.mono_left nhdsWithin_le_nhds
    have hzW : z ∈ W₁' := hBW₁ (Metric.ball_subset_ball
      (le_trans (min_le_right _ _) (half_le_self hη.le)) hzB)
    have hcontFz : ContinuousAt (fun u => F' u j') z :=
      (continuous_apply j').continuousAt.comp
        ((hcF.differentiableOn one_ne_zero).differentiableAt (hW₁'.mem_nhds hzW)).continuousAt
    have hzero_ev : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Ioi 0), F' (zε ε) j' = 0 := by
      filter_upwards [Ioo_mem_nhdsGT hε₀] with ε hε using hvan ε hε
    exact tendsto_nhds_unique ((hcontFz.tendsto.comp htend).congr' hzero_ev) tendsto_const_nhds
  -- Apply forward vanishing to (F, G, x, i, j) and to (G, F, y, j, i)!
  have hBW₁ : Metric.ball x δ₀ ⊆ W₁ := fun u hu => (hB₁ (Metric.ball_subset_ball
    (le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (half_le_self hδ₁.le))) hu)).1
  have hBW₂ : Metric.ball y δ₀ ⊆ W₂ := fun u hu => (hB₂ (Metric.ball_subset_ball
    (le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (half_le_self hδ₂.le))) hu)).1
  obtain ⟨ρ₁, hρ₁, hρ₁le, hvan₁⟩ := hfwd_vanish hW₁ hW₂ hxW₁ (hFx.symm ▸ hyW₂) hFc1 hGc1
    hxQ (hFx.symm ▸ hyQ) hpi hj0 hother hδ₀ hBW₁ (hFx.symm ▸ hBW₂)
    (fun z hz => ⟨hFQ_loc z hz, hGF_loc z hz⟩)
    (hFx.symm ▸ fun w hw => ⟨hGQ_loc w hw, hFG_loc w hw⟩)
  -- Also get backward other-zero property for (G, F) at y and j
  have hpermG := corner_diffeo_facet_perm_point hyQ (hGy.symm ▸ hxQ) (hGdiff y hyW₂)
    (hGy.symm ▸ hFdiff x hxW₁) hδ₀ hGQ_loc (hGy.symm ▸ hFQ_loc) hFG_loc (hGy.symm ▸ hGF_loc)
  obtain ⟨i₂, hi₂0, _, _, hotherG⟩ := hpermG.1 j hyj
  have hi₂_eq : i₂ = i := by
    by_contra hne
    have : fderiv ℝ G y (Pi.single j 1) i = 0 := hotherG i (hGy.symm ▸ hpi) (Ne.symm hne)
    rw [hFx] at hb_pos; linarith
  subst hi₂_eq
  obtain ⟨ρ₂, hρ₂, hρ₂le, hvan₂⟩ := hfwd_vanish hW₂ hW₁ hyW₂ (hGy.symm ▸ hxW₁) hGc1 hFc1
    hyQ (hGy.symm ▸ hxQ) hyj (hGy.symm ▸ hpi) hotherG hδ₀ hBW₂ (hGy.symm ▸ hBW₁)
    (fun w hw => ⟨hGQ_loc w hw, hFG_loc w hw⟩)
    (hGy.symm ▸ fun z hz => ⟨hFQ_loc z hz, hGF_loc z hz⟩)
  let U : Set M.Carrier :=
    (φ₁.source ∩ φ₁ ⁻¹' {u : Quadrant m | u.1 ∈ Metric.ball x ρ₁}) ∩
    (φ₂.source ∩ φ₂ ⁻¹' {v : Quadrant m | v.1 ∈ Metric.ball y ρ₂})
  have hUopen : IsOpen U :=
    (φ₁.isOpen_inter_preimage (Metric.isOpen_ball.preimage continuous_subtype_val)).inter
      (φ₂.isOpen_inter_preimage (Metric.isOpen_ball.preimage continuous_subtype_val))
  refine ⟨j, hyj, U, hUopen,
    ⟨⟨hp₁, Metric.mem_ball_self hρ₁⟩, ⟨hp₂, Metric.mem_ball_self hρ₂⟩⟩,
    fun q hq => ⟨hq.1.1, hq.2.1⟩, fun q hq => ⟨fun hqi => ?_, fun hqj => ?_⟩⟩
  · have hq1 : (φ₁ q).1 ∈ Metric.ball x δ₁ := Metric.ball_subset_ball
      (le_trans hρ₁le (le_trans (min_le_left _ _)
        (le_trans (min_le_left _ _) (half_le_self hδ₁.le)))) hq.1.2
    have hFe := (hF_val (φ₁ q).1 (φ₁ q).2 hq1).2
    simp only [Subtype.coe_eta, φ₁.left_inv hq.1.1] at hFe
    rw [← hFe]; exact hvan₁ (φ₁ q).1 ⟨(φ₁ q).2, hq.1.2⟩ hqi
  · have hq2 : (φ₂ q).1 ∈ Metric.ball y δ₂ := Metric.ball_subset_ball
      (le_trans hρ₂le (le_trans (min_le_left _ _)
        (le_trans (min_le_right _ _) (half_le_self hδ₂.le)))) hq.2.2
    have hGe := (hG_val (φ₂ q).1 (φ₂ q).2 hq2).2
    simp only [Subtype.coe_eta, φ₂.left_inv hq.2.1] at hGe
    rw [← hGe]; exact hvan₂ (φ₂ q).1 ⟨(φ₂ q).2, hq.2.2⟩ hqj

lemma openSubChart_symm_coe {k : ℕ} {P : Type} [TopologicalSpace P] {U : Set P}
    (hU : IsOpen U) (hne : Nonempty U) (φ : OpenPartialHomeomorph P (Quadrant k))
    {u : Quadrant k} (hu : φ.symm u ∈ U) :
    ((openSubChart hU hne φ).symm u).1 = φ.symm u := by
  classical change (if h : φ.symm u ∈ U then (⟨φ.symm u, h⟩ : U) else hne.some).1 = _
  rw [dif_pos hu]

lemma homeomorph_image_connectedComponent {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    (e : α ≃ₜ β) (x : α) : e '' connectedComponent x = connectedComponent (e x) := by
  refine subset_antisymm ?_ ?_
  · exact (isPreconnected_connectedComponent.image e e.continuous.continuousOn).subset_connectedComponent
      ⟨x, mem_connectedComponent, rfl⟩
  · intro y hy
    have h1 : e.symm y ∈ connectedComponent (e.symm (e x)) :=
      (isPreconnected_connectedComponent.image e.symm e.symm.continuous.continuousOn).subset_connectedComponent
        ⟨e x, mem_connectedComponent, rfl⟩ ⟨y, hy, rfl⟩
    rw [e.symm_apply_apply] at h1
    exact ⟨e.symm y, h1, e.apply_symm_apply y⟩
lemma same_chart_facet_eq {k : ℕ} (M : CornerManifold (k + 1))
    {φ : OpenPartialHomeomorph M.Carrier (Quadrant (k + 1))}
    {p : M.Carrier} (hp : p ∈ φ.source) {i₁ i₂ : Fin (k + 1)}
    (hi₁ : (φ p).1 i₁ = 0) {U : Set M.Carrier} (hU : IsOpen U) (hpU : p ∈ U)
    (hiff : ∀ q ∈ U, (φ q).1 i₁ = 0 ↔ (φ q).1 i₂ = 0) :
    i₁ = i₂ := by
  by_contra hne
  have hV : φ.target ∩ φ.symm ⁻¹' U ∈ nhds (φ p) :=
    (φ.symm.isOpen_inter_preimage hU).mem_nhds
      ⟨φ.map_source hp, by simpa [φ.left_inv hp] using hpU⟩
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hV
  let y : Quadrant (k + 1) := ⟨(φ p).1 + (ε / 2) • Pi.single i₂ 1, fun r => by
    by_cases hr : r = i₂
    · subst hr; simp; linarith [(φ p).2 r]
    · simp [Pi.single_eq_of_ne hr]; exact (φ p).2 r⟩
  have hyB : y ∈ Metric.ball (φ p) ε := by
    change ‖y.1 - (φ p).1‖ < ε
    simp only [y, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (half_pos hε).le]
    have hn : ‖(Pi.single i₂ (1 : ℝ) : Fin (k + 1) → ℝ)‖ ≤ 1 :=
      (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun r => by
        by_cases hr : r = i₂ <;> simp [hr]
    linarith [mul_le_of_le_one_right (half_pos hε).le hn]
  obtain ⟨hyT, hqU⟩ := hball hyB
  have hφq : φ (φ.symm y) = y := φ.right_inv hyT
  have h1 : (φ (φ.symm y)).1 i₁ = 0 := by
    rw [hφq]; simp [y, hi₁, Pi.single_eq_of_ne hne]
  have h2 : (φ (φ.symm y)).1 i₂ ≠ 0 := by
    rw [hφq]; simp only [y, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one]
    linarith [(φ p).2 i₂]
  exact h2 ((hiff (φ.symm y) hqU).mp h1)

/-! ### Section 2: Lipyanskiy's Geometric Boundary `∂M`, `∂² = 0`, and Leibniz Rule -/

lemma sameBoundaryBranch_refl {k : ℕ} {M : CornerManifold (k + 1)}
    (t : BoundaryBranch M) : SameBoundaryBranch t t :=
  ⟨rfl, t.1.2.1.source, t.1.2.1.open_source, t.2.2.1,
    fun _ h => ⟨h, h⟩, fun _ _ => Iff.rfl⟩

lemma sameBoundaryBranch_symm {k : ℕ} {M : CornerManifold (k + 1)}
    {t₁ t₂ : BoundaryBranch M} (h : SameBoundaryBranch t₁ t₂) :
    SameBoundaryBranch t₂ t₁ := by
  obtain ⟨hp, U, hU, hpU, hsub, hiff⟩ := h
  exact ⟨hp.symm, U, hU, hp ▸ hpU, fun q hq => (hsub hq).symm, fun q hq => (hiff q hq).symm⟩

lemma sameBoundaryBranch_trans {k : ℕ} {M : CornerManifold (k + 1)}
    {t₁ t₂ t₃ : BoundaryBranch M}
    (h₁ : SameBoundaryBranch t₁ t₂) (h₂ : SameBoundaryBranch t₂ t₃) :
    SameBoundaryBranch t₁ t₃ := by
  obtain ⟨hp₁, U₁, hU₁, hpU₁, hsub₁, hiff₁⟩ := h₁
  obtain ⟨hp₂, U₂, hU₂, hpU₂, hsub₂, hiff₂⟩ := h₂
  exact ⟨hp₁.trans hp₂, U₁ ∩ U₂, hU₁.inter hU₂, ⟨hpU₁, hp₁.symm ▸ hpU₂⟩,
    fun q hq => ⟨(hsub₁ hq.1).1, (hsub₂ hq.2).2⟩,
    fun q hq => (hiff₁ q hq.1).trans (hiff₂ q hq.2)⟩

def bdySetoid {k : ℕ} (M : CornerManifold (k + 1)) : Setoid (BoundaryBranch M) where
  r := SameBoundaryBranch
  iseqv := ⟨sameBoundaryBranch_refl, sameBoundaryBranch_symm, sameBoundaryBranch_trans⟩

def BdyCarrier {k : ℕ} (M : CornerManifold (k + 1)) : Type :=
  Quotient (bdySetoid M)

def bdyMk {k : ℕ} {M : CornerManifold (k + 1)}
    (p : M.Carrier) (φ : OpenPartialHomeomorph M.Carrier (Quadrant (k + 1)))
    (i : Fin (k + 1)) (hφ : φ ∈ M.atlas) (hp : p ∈ φ.source) (h0 : (φ p).1 i = 0) :
    BdyCarrier M :=
  Quotient.mk (bdySetoid M) ⟨(p, φ, i), hφ, hp, h0⟩

def bdyProj {k : ℕ} (M : CornerManifold (k + 1)) : BdyCarrier M → M.Carrier :=
  Quotient.lift (fun t : BoundaryBranch M => t.1.1) fun _ _ h => h.1

lemma bdyMk_same_chart_inj {k : ℕ} {M : CornerManifold (k + 1)}
    {φ : OpenPartialHomeomorph M.Carrier (Quadrant (k + 1))} (hφ : φ ∈ M.atlas)
    {p₁ p₂ : M.Carrier} (hp₁ : p₁ ∈ φ.source) (hp₂ : p₂ ∈ φ.source)
    {i₁ i₂ : Fin (k + 1)} (h₁ : (φ p₁).1 i₁ = 0) (h₂ : (φ p₂).1 i₂ = 0)
    (heq : bdyMk p₁ φ i₁ hφ hp₁ h₁ = bdyMk p₂ φ i₂ hφ hp₂ h₂) :
    p₁ = p₂ ∧ i₁ = i₂ := by
  obtain ⟨hp, U, hU, hpU, _, hiff⟩ := Quotient.exact heq
  subst hp; exact ⟨rfl, same_chart_facet_eq M hp₁ h₁ hU hpU hiff⟩

def bdyFaceEmb {k : ℕ} (i : Fin (k + 1)) (u : Quadrant k) : Quadrant (k + 1) :=
  ⟨Fin.insertNth (α := fun _ => ℝ) i (0 : ℝ) u.1, insertNth_zero_mem_quadrant i u.2⟩

lemma continuous_bdyFaceEmb {k : ℕ} (i : Fin (k + 1)) :
    Continuous (bdyFaceEmb i : Quadrant k → Quadrant (k + 1)) :=
  Continuous.subtype_mk ((contDiff_insertNth_zero i).continuous.comp continuous_subtype_val) _

def bdyFaceProj {k : ℕ} (i : Fin (k + 1)) (x : Quadrant (k + 1)) : Quadrant k :=
  ⟨i.removeNth x.1, removeNth_mem_quadrant i x.2⟩

lemma bdyFaceProj_emb {k : ℕ} (i : Fin (k + 1)) (u : Quadrant k) :
    bdyFaceProj i (bdyFaceEmb i u) = u :=
  Subtype.ext (Fin.removeNth_insertNth (α := fun _ => ℝ) i 0 u.1)

lemma bdyFaceEmb_proj {k : ℕ} (i : Fin (k + 1)) {x : Quadrant (k + 1)} (h0 : x.1 i = 0) :
    bdyFaceEmb i (bdyFaceProj i x) = x :=
  Subtype.ext (insertNth_zero_removeNth i h0)

def bdyChartSrc {k : ℕ} {M : CornerManifold (k + 1)}
    (φ : OpenPartialHomeomorph M.Carrier (Quadrant (k + 1))) (hφ : φ ∈ M.atlas)
    (i : Fin (k + 1)) : Set (BdyCarrier M) :=
  {z | ∃ (q : M.Carrier) (hq : q ∈ φ.source) (h0 : (φ q).1 i = 0),
    z = bdyMk q φ i hφ hq h0}

def bdyChartTgt {k : ℕ} {M : CornerManifold (k + 1)}
    (φ : OpenPartialHomeomorph M.Carrier (Quadrant (k + 1))) (i : Fin (k + 1)) :
    Set (Quadrant k) :=
  bdyFaceEmb i ⁻¹' φ.target

lemma isOpen_bdyChartTgt {k : ℕ} {M : CornerManifold (k + 1)}
    (φ : OpenPartialHomeomorph M.Carrier (Quadrant (k + 1))) (i : Fin (k + 1)) :
    IsOpen (bdyChartTgt φ i) :=
  φ.open_target.preimage (continuous_bdyFaceEmb i)

noncomputable def bdyPtOf {k : ℕ} {M : CornerManifold (k + 1)}
    (φ : OpenPartialHomeomorph M.Carrier (Quadrant (k + 1))) (hφ : φ ∈ M.atlas)
    (i : Fin (k + 1)) (u : Quadrant k) (hu : u ∈ bdyChartTgt φ i) : BdyCarrier M :=
  bdyMk (φ.symm (bdyFaceEmb i u)) φ i hφ (φ.map_target hu)
    (by rw [φ.right_inv hu]; exact Fin.insertNth_apply_same (α := fun _ => ℝ) i 0 u.1)

noncomputable def bdyChartInv {k : ℕ} {M : CornerManifold (k + 1)}
    (φ : OpenPartialHomeomorph M.Carrier (Quadrant (k + 1))) (hφ : φ ∈ M.atlas)
    (i : Fin (k + 1)) (z₀ : BdyCarrier M) (u : Quadrant k) : BdyCarrier M :=
  by classical exact if hu : u ∈ bdyChartTgt φ i then bdyPtOf φ hφ i u hu else z₀

lemma bdyChartInv_eq_ptOf {k : ℕ} {M : CornerManifold (k + 1)}
    {φ : OpenPartialHomeomorph M.Carrier (Quadrant (k + 1))} (hφ : φ ∈ M.atlas)
    (i : Fin (k + 1)) (z₀ : BdyCarrier M) {u : Quadrant k} (hu : u ∈ bdyChartTgt φ i) :
    bdyChartInv φ hφ i z₀ u = bdyPtOf φ hφ i u hu := by unfold bdyChartInv; exact dif_pos hu

noncomputable def bdyChartFun {k : ℕ} {M : CornerManifold (k + 1)}
    (φ : OpenPartialHomeomorph M.Carrier (Quadrant (k + 1))) (hφ : φ ∈ M.atlas)
    (i : Fin (k + 1)) (z : BdyCarrier M) : Quadrant k :=
  by classical exact if hz : z ∈ bdyChartSrc φ hφ i then bdyFaceProj i (φ hz.choose) else ⟨0, fun _ => le_rfl⟩

lemma bdyChartFun_mk {k : ℕ} {M : CornerManifold (k + 1)}
    {φ : OpenPartialHomeomorph M.Carrier (Quadrant (k + 1))} (hφ : φ ∈ M.atlas)
    (i : Fin (k + 1)) {q : M.Carrier} (hq : q ∈ φ.source) (h0 : (φ q).1 i = 0) :
    bdyChartFun φ hφ i (bdyMk q φ i hφ hq h0) = bdyFaceProj i (φ q) := by
  have hz : bdyMk q φ i hφ hq h0 ∈ bdyChartSrc φ hφ i := ⟨q, hq, h0, rfl⟩
  unfold bdyChartFun; rw [dif_pos hz]
  obtain ⟨hq', h0', heq⟩ := hz.choose_spec
  exact congr_arg (fun a => bdyFaceProj i (φ a)) (bdyMk_same_chart_inj hφ hq hq' h0 h0' heq).1.symm

lemma bdyChartInv_mem {k : ℕ} {M : CornerManifold (k + 1)}
    {φ : OpenPartialHomeomorph M.Carrier (Quadrant (k + 1))} (hφ : φ ∈ M.atlas)
    (i : Fin (k + 1)) (z₀ : BdyCarrier M) {u : Quadrant k} (hu : u ∈ bdyChartTgt φ i) :
    bdyChartInv φ hφ i z₀ u ∈ bdyChartSrc φ hφ i := by
  rw [bdyChartInv_eq_ptOf hφ i z₀ hu]
  exact ⟨φ.symm (bdyFaceEmb i u), φ.map_target hu, _, rfl⟩

lemma bdyChart_left_inv {k : ℕ} {M : CornerManifold (k + 1)}
    {φ : OpenPartialHomeomorph M.Carrier (Quadrant (k + 1))} (hφ : φ ∈ M.atlas)
    (i : Fin (k + 1)) (z₀ : BdyCarrier M) {z : BdyCarrier M} (hz : z ∈ bdyChartSrc φ hφ i) :
    bdyChartInv φ hφ i z₀ (bdyChartFun φ hφ i z) = z := by
  obtain ⟨q, hq, h0, rfl⟩ := hz
  rw [bdyChartFun_mk]
  have hu : bdyFaceProj i (φ q) ∈ bdyChartTgt φ i := by
    change bdyFaceEmb i (bdyFaceProj i (φ q)) ∈ φ.target
    rw [bdyFaceEmb_proj i h0]; exact φ.map_source hq
  rw [bdyChartInv_eq_ptOf hφ i z₀ hu]
  have hqs : φ.symm (bdyFaceEmb i (bdyFaceProj i (φ q))) = q := by
    rw [bdyFaceEmb_proj i h0]; exact φ.left_inv hq
  exact Quotient.sound ⟨hqs, φ.source, φ.open_source, by dsimp only; rwa [hqs],
    fun _ h => ⟨h, h⟩, fun _ _ => Iff.rfl⟩

lemma bdyChart_right_inv {k : ℕ} {M : CornerManifold (k + 1)}
    {φ : OpenPartialHomeomorph M.Carrier (Quadrant (k + 1))} (hφ : φ ∈ M.atlas)
    (i : Fin (k + 1)) (z₀ : BdyCarrier M) {u : Quadrant k} (hu : u ∈ bdyChartTgt φ i) :
    bdyChartFun φ hφ i (bdyChartInv φ hφ i z₀ u) = u := by
  simp only [bdyChartInv_eq_ptOf hφ i z₀ hu, bdyPtOf, bdyChartFun_mk,
    φ.right_inv hu, bdyFaceProj_emb]

lemma bdyChart_map_source {k : ℕ} {M : CornerManifold (k + 1)}
    {φ : OpenPartialHomeomorph M.Carrier (Quadrant (k + 1))} (hφ : φ ∈ M.atlas)
    (i : Fin (k + 1)) {z : BdyCarrier M} (hz : z ∈ bdyChartSrc φ hφ i) :
    bdyChartFun φ hφ i z ∈ bdyChartTgt φ i := by
  obtain ⟨q, hq, h0, rfl⟩ := hz
  rw [bdyChartFun_mk]; change bdyFaceEmb i (bdyFaceProj i (φ q)) ∈ φ.target
  rw [bdyFaceEmb_proj i h0]; exact φ.map_source hq

lemma bdyChart_overlap_open {k : ℕ} {M : CornerManifold (k + 1)}
    {φ₁ φ₂ : OpenPartialHomeomorph M.Carrier (Quadrant (k + 1))}
    (hφ₁ : φ₁ ∈ M.atlas) (hφ₂ : φ₂ ∈ M.atlas) (i₁ i₂ : Fin (k + 1)) (z₀ : BdyCarrier M) :
    IsOpen (bdyChartTgt φ₁ i₁ ∩ bdyChartInv φ₁ hφ₁ i₁ z₀ ⁻¹' bdyChartSrc φ₂ hφ₂ i₂) := by
  rw [isOpen_iff_mem_nhds]
  rintro u ⟨huT, q₂, hq₂, h0₂, heq⟩
  rw [bdyChartInv_eq_ptOf hφ₁ i₁ z₀ huT] at heq
  obtain ⟨hp, U, hU, hpU, hsub, hiff⟩ := Quotient.exact heq
  let V : Set (Quadrant k) := bdyFaceEmb i₁ ⁻¹' (φ₁.target ∩ φ₁.symm ⁻¹' U)
  have hVopen : IsOpen V :=
    (φ₁.symm.isOpen_inter_preimage hU).preimage (continuous_bdyFaceEmb i₁)
  refine mem_of_superset (hVopen.mem_nhds ⟨huT, hpU⟩) fun v ⟨hvT, hvU⟩ => ⟨hvT, ?_⟩
  let q := φ₁.symm (bdyFaceEmb i₁ v)
  have hq0₁ : (φ₁ q).1 i₁ = 0 := by rw [φ₁.right_inv hvT]; exact Fin.insertNth_apply_same (α := fun _ => ℝ) i₁ 0 v.1
  have hq0₂ : (φ₂ q).1 i₂ = 0 := (hiff q hvU).mp hq0₁
  refine ⟨q, (hsub hvU).2, hq0₂, ?_⟩
  rw [bdyChartInv_eq_ptOf hφ₁ i₁ z₀ hvT]
  exact Quotient.sound ⟨rfl, U, hU, hvU, hsub, hiff⟩

instance instTopBdy {k : ℕ} (M : CornerManifold (k + 1)) :
    TopologicalSpace (BdyCarrier M) where
  IsOpen S := ∀ (φ : OpenPartialHomeomorph M.Carrier (Quadrant (k + 1))) (hφ : φ ∈ M.atlas)
    (i : Fin (k + 1)),
    IsOpen {u : Quadrant k | ∃ hu : u ∈ bdyChartTgt φ i, bdyPtOf φ hφ i u hu ∈ S}
  isOpen_univ φ _ i := by convert isOpen_bdyChartTgt φ i with u; simp
  isOpen_inter S₁ S₂ h₁ h₂ φ hφ i := by
    convert (h₁ φ hφ i).inter (h₂ φ hφ i) using 1
    ext u; simp only [mem_ofPred_eq, mem_inter_iff]
    exact ⟨fun ⟨hu, a, b⟩ => ⟨⟨hu, a⟩, ⟨hu, b⟩⟩, fun ⟨⟨hu, a⟩, ⟨_, b⟩⟩ => ⟨hu, a, b⟩⟩
  isOpen_sUnion 𝒜 h𝒜 φ hφ i := by
    have heq : {u : Quadrant k | ∃ hu : u ∈ bdyChartTgt φ i, bdyPtOf φ hφ i u hu ∈ ⋃₀ 𝒜} =
        ⋃ S ∈ 𝒜, {u : Quadrant k | ∃ hu : u ∈ bdyChartTgt φ i, bdyPtOf φ hφ i u hu ∈ S} := by
      ext u; simp only [mem_ofPred_eq, mem_sUnion, mem_iUnion]
      exact ⟨fun ⟨hu, S, hS, h⟩ => ⟨S, hS, hu, h⟩, fun ⟨S, hS, hu, h⟩ => ⟨hu, S, hS, h⟩⟩
    rw [heq]; exact isOpen_biUnion fun S hS => h𝒜 S hS φ hφ i

lemma isOpen_bdyChartSrc {k : ℕ} {M : CornerManifold (k + 1)}
    (φ : OpenPartialHomeomorph M.Carrier (Quadrant (k + 1))) (hφ : φ ∈ M.atlas)
    (i : Fin (k + 1)) : IsOpen (bdyChartSrc φ hφ i) := by
  intro φ' hφ' i'
  by_cases hne : Nonempty (BdyCarrier M)
  · obtain ⟨z₀⟩ := hne
    convert bdyChart_overlap_open hφ' hφ i' i z₀ using 1
    ext u; simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage]
    exact ⟨fun ⟨hu, h⟩ => ⟨hu, by rwa [bdyChartInv_eq_ptOf hφ' i' z₀ hu]⟩,
      fun ⟨hu, h⟩ => ⟨hu, by rwa [← bdyChartInv_eq_ptOf hφ' i' z₀ hu]⟩⟩
  · convert isOpen_empty using 1
    ext u; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
    rintro ⟨hu, _⟩; exact hne ⟨bdyPtOf φ' hφ' i' u hu⟩

noncomputable def bdyChart {k : ℕ} {M : CornerManifold (k + 1)}
    (φ : OpenPartialHomeomorph M.Carrier (Quadrant (k + 1))) (hφ : φ ∈ M.atlas)
    (i : Fin (k + 1)) (z₀ : BdyCarrier M) :
    OpenPartialHomeomorph (BdyCarrier M) (Quadrant k) where
  toFun := bdyChartFun φ hφ i
  invFun := bdyChartInv φ hφ i z₀
  source := bdyChartSrc φ hφ i
  target := bdyChartTgt φ i
  map_source' _ hz := bdyChart_map_source hφ i hz
  map_target' _ hu := bdyChartInv_mem hφ i z₀ hu
  left_inv' _ hz := bdyChart_left_inv hφ i z₀ hz
  right_inv' _ hu := bdyChart_right_inv hφ i z₀ hu
  open_source := isOpen_bdyChartSrc φ hφ i
  open_target := isOpen_bdyChartTgt φ i
  continuousOn_toFun := by
    rw [continuousOn_open_iff (isOpen_bdyChartSrc φ hφ i)]
    intro V hV φ' hφ' i'
    let O := bdyChartTgt φ' i' ∩ bdyChartInv φ' hφ' i' z₀ ⁻¹' bdyChartSrc φ hφ i
    have hsub : {u : Quadrant k | ∃ hu : u ∈ bdyChartTgt φ' i',
        bdyPtOf φ' hφ' i' u hu ∈ bdyChartSrc φ hφ i ∩ bdyChartFun φ hφ i ⁻¹' V} =
        O ∩ (fun u => bdyFaceProj i (φ (φ'.symm (bdyFaceEmb i' u)))) ⁻¹' V := by
      ext u; simp only [O, mem_ofPred_eq, mem_inter_iff, mem_preimage]
      constructor
      · rintro ⟨hu, hsrc, hV'⟩
        refine ⟨⟨hu, by rwa [bdyChartInv_eq_ptOf hφ' i' z₀ hu]⟩, ?_⟩
        obtain ⟨q, hq, h0, heq⟩ := hsrc
        rw [heq, bdyChartFun_mk] at hV'; have hpe : φ'.symm (bdyFaceEmb i' u) = q := (Quotient.exact heq).1; rwa [hpe]
      · rintro ⟨⟨hu, hsrc⟩, hV'⟩
        rw [bdyChartInv_eq_ptOf hφ' i' z₀ hu] at hsrc
        refine ⟨hu, hsrc, ?_⟩
        obtain ⟨q, hq, h0, heq⟩ := hsrc
        rw [heq, bdyChartFun_mk]; have hpe : φ'.symm (bdyFaceEmb i' u) = q := (Quotient.exact heq).1; rwa [← hpe]
    rw [hsub]
    have hO : IsOpen O := bdyChart_overlap_open hφ' hφ i' i z₀
    have hcproj : Continuous (bdyFaceProj i) :=
      Continuous.subtype_mk ((contDiff_removeNth i).continuous.comp continuous_subtype_val) _
    have hcont : ContinuousOn (fun u => bdyFaceProj i (φ (φ'.symm (bdyFaceEmb i' u)))) O :=
      hcproj.comp_continuousOn (φ.continuousOn.comp
        (φ'.continuousOn_invFun.comp (continuous_bdyFaceEmb i').continuousOn fun u hu => hu.1)
        fun u hu => by
          obtain ⟨q, hq, _, heq⟩ := hu.2
          rw [bdyChartInv_eq_ptOf hφ' i' z₀ hu.1] at heq
          have hpe : φ'.symm (bdyFaceEmb i' u) = q := (Quotient.exact heq).1; rwa [hpe])
    exact hcont.isOpen_inter_preimage hO hV
  continuousOn_invFun := by
    rw [continuousOn_open_iff (isOpen_bdyChartTgt φ i)]
    intro S hS; convert hS φ hφ i using 1
    ext u; simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq]
    exact ⟨fun ⟨hu, h⟩ => ⟨hu, by rwa [← bdyChartInv_eq_ptOf hφ i z₀ hu]⟩,
      fun ⟨hu, h⟩ => ⟨hu, by rwa [bdyChartInv_eq_ptOf hφ i z₀ hu]⟩⟩

lemma continuous_bdyProj {k : ℕ} (M : CornerManifold (k + 1)) :
    Continuous (bdyProj M) := by
  rw [continuous_def]; intro U hU φ hφ i
  have heq : {u : Quadrant k | ∃ hu : u ∈ bdyChartTgt φ i,
      bdyPtOf φ hφ i u hu ∈ bdyProj M ⁻¹' U} =
      bdyFaceEmb i ⁻¹' (φ.target ∩ φ.symm ⁻¹' U) := by
    ext u; simp only [mem_ofPred_eq, mem_preimage, mem_inter_iff]
    exact ⟨fun ⟨hu, h⟩ => ⟨hu, h⟩, fun ⟨hu, h⟩ => ⟨hu, h⟩⟩
  rw [heq]; exact (φ.symm.isOpen_inter_preimage hU).preimage (continuous_bdyFaceEmb i)

lemma continuous_bdySection {k : ℕ} {M : CornerManifold (k + 1)}
    (φ : OpenPartialHomeomorph M.Carrier (Quadrant (k + 1))) (hφ : φ ∈ M.atlas)
    (i : Fin (k + 1)) :
    Continuous (fun q : {q : M.Carrier // q ∈ φ.source ∧ (φ q).1 i = 0} =>
      bdyMk q.1 φ i hφ q.2.1 q.2.2) := by
  let F := {q : M.Carrier // q ∈ φ.source ∧ (φ q).1 i = 0}
  by_cases hne : Nonempty F
  · obtain ⟨q₀⟩ := hne
    let z₀ := bdyMk q₀.1 φ i hφ q₀.2.1 q₀.2.2
    let ψ := bdyChart φ hφ i z₀
    have hcproj : Continuous (bdyFaceProj i) :=
      Continuous.subtype_mk ((contDiff_removeNth i).continuous.comp continuous_subtype_val) _
    have hg : Continuous (fun q : F => bdyFaceProj i (φ q.1)) :=
      hcproj.comp (φ.continuousOn.comp_continuous continuous_subtype_val fun q => q.2.1)
    have hmem : ∀ q : F, bdyFaceProj i (φ q.1) ∈ ψ.target := fun q => by
      change bdyFaceEmb i (bdyFaceProj i (φ q.1)) ∈ φ.target
      rw [bdyFaceEmb_proj i q.2.2]; exact φ.map_source q.2.1
    have heq : (fun q : F => bdyMk q.1 φ i hφ q.2.1 q.2.2) =
        fun q : F => ψ.symm (bdyFaceProj i (φ q.1)) := by
      ext q; have := bdyChart_left_inv hφ i z₀ ⟨q.1, q.2.1, q.2.2, rfl⟩
      rw [bdyChartFun_mk] at this; exact this.symm
    rw [heq]; exact ψ.continuousOn_invFun.comp_continuous hg hmem
  · have : IsEmpty F := not_nonempty_iff.mp hne
    exact continuous_of_discreteTopology

instance instT2Bdy {k : ℕ} (M : CornerManifold (k + 1)) : T2Space (BdyCarrier M) := by
  have := M.hausdorff
  refine ⟨fun z₁ z₂ hne => ?_⟩
  by_cases hp : bdyProj M z₁ ≠ bdyProj M z₂
  · obtain ⟨U₁, U₂, hU₁, hU₂, hx₁, hx₂, hdisj⟩ := t2_separation hp
    exact ⟨bdyProj M ⁻¹' U₁, bdyProj M ⁻¹' U₂,
      hU₁.preimage (continuous_bdyProj M), hU₂.preimage (continuous_bdyProj M),
      hx₁, hx₂, hdisj.preimage _⟩
  · push Not at hp
    refine Quotient.inductionOn₂ z₁ z₂ (fun t₁ t₂ hne hp => ?_) hne hp
    rcases t₁ with ⟨⟨p₁, φ₁, i₁⟩, hφ₁, hp₁, h0₁⟩
    rcases t₂ with ⟨⟨p₂, φ₂, i₂⟩, hφ₂, hp₂, h0₂⟩
    change p₁ = p₂ at hp; subst hp
    obtain ⟨i₂', h0₂', U, hU, hpU, hsub, hiff⟩ := chart_facet_perm M hφ₂ hφ₁ hp₂ hp₁ h0₂
    have heq₂ : bdyMk p₁ φ₂ i₂ hφ₂ hp₂ h0₂ = bdyMk p₁ φ₁ i₂' hφ₁ hp₁ h0₂' :=
      Quotient.sound ⟨rfl, U, hU, hpU, hsub, hiff⟩
    have hine : i₁ ≠ i₂' := fun h => hne (by subst h; exact heq₂.symm)
    refine ⟨bdyChartSrc φ₁ hφ₁ i₁, bdyChartSrc φ₁ hφ₁ i₂',
      isOpen_bdyChartSrc φ₁ hφ₁ i₁, isOpen_bdyChartSrc φ₁ hφ₁ i₂',
      ⟨p₁, hp₁, h0₁, rfl⟩, ⟨p₁, hp₁, h0₂', heq₂⟩, Set.disjoint_left.mpr ?_⟩
    rintro _ ⟨q₁, hq₁, hq0₁, rfl⟩ ⟨q₂, hq₂, hq0₂, heq⟩
    exact hine (bdyMk_same_chart_inj hφ₁ hq₁ hq₂ hq0₁ hq0₂ heq).2

instance instSecondCountableBdy {k : ℕ} (M : CornerManifold (k + 1)) :
    SecondCountableTopology (BdyCarrier M) := by
  have := M.secondCountable
  by_cases hne : Nonempty (BdyCarrier M)
  · obtain ⟨z₀⟩ := hne
    obtain ⟨A₀, hA₀cnt, hA₀cov⟩ := TopologicalSpace.isOpen_iUnion_countable
      (fun φ : M.atlas => φ.1.source) (fun φ => φ.1.open_source)
    let A := Subtype.val '' A₀
    have hAsub : A ⊆ M.atlas := by rintro _ ⟨φ, _, rfl⟩; exact φ.2
    have hAcnt : A.Countable := hA₀cnt.image _
    have hAcov : (⋃ φ ∈ A, φ.source) = ⋃ φ ∈ M.atlas, φ.source := by
      simpa [A, iUnion_subtype] using hA₀cov
    have huniv : ⋃ φ ∈ M.atlas, φ.source = univ :=
      eq_univ_iff_forall.mpr fun p => let ⟨φ, hφ, hp⟩ := M.cover p; mem_biUnion hφ hp
    rw [huniv] at hAcov
    have : Countable A := hAcnt.to_subtype
    let idx := A × Fin (k + 1)
    let S : idx → Set (BdyCarrier M) := fun a => bdyChartSrc a.1.1 (hAsub a.1.2) a.2
    have hScov : ⋃ a : idx, S a = univ := eq_univ_iff_forall.mpr fun z =>
      Quotient.inductionOn z fun t => by
        rcases t with ⟨⟨p, φ, i⟩, hφ, hp, h0⟩
        obtain ⟨φ', hφ'A, hp'⟩ := mem_iUnion₂.mp (hAcov.symm ▸ mem_univ p)
        obtain ⟨j, hj0, U, hU, hpU, hsub, hiff⟩ := chart_facet_perm M hφ (hAsub hφ'A) hp hp' h0
        exact mem_iUnion.mpr ⟨(⟨φ', hφ'A⟩, j), p, hp', hj0,
          Quotient.sound ⟨rfl, U, hU, hpU, hsub, hiff⟩⟩
    have hSsc : ∀ a : idx, SecondCountableTopology (S a) := fun a =>
      (bdyChart a.1.1 (hAsub a.1.2) a.2 z₀).toHomeomorphSourceTarget.secondCountableTopology
    let ℬ : idx → Set (Set (BdyCarrier M)) := fun a =>
      (fun U : Set (S a) => Subtype.val '' U) '' TopologicalSpace.countableBasis (S a)
    refine @TopologicalSpace.IsTopologicalBasis.secondCountableTopology (BdyCarrier M) (instTopBdy M) (⋃ a : idx, ℬ a)
      (@TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds (BdyCarrier M) (instTopBdy M) _ ?_ ?_)
      (countable_iUnion fun a => (TopologicalSpace.countable_countableBasis (S a)).image _)
    · rintro _ ⟨_, ⟨a, rfl⟩, U, hU, rfl⟩
      exact (isOpen_bdyChartSrc a.1.1 (hAsub a.1.2) a.2).isOpenMap_subtype_val U
        (TopologicalSpace.isOpen_of_mem_countableBasis hU)
    · intro z W hzW hW
      obtain ⟨a, hza⟩ := mem_iUnion.mp (hScov.symm ▸ mem_univ z)
      obtain ⟨U, hUB, hzU, hUW⟩ :=
        (TopologicalSpace.isBasis_countableBasis (S a)).exists_subset_of_mem_open
          (show (⟨z, hza⟩ : S a) ∈ Subtype.val ⁻¹' W from hzW)
          (hW.preimage continuous_subtype_val)
      refine ⟨Subtype.val '' U, mem_iUnion.mpr ⟨a, U, hUB, rfl⟩, ⟨⟨z, hza⟩, hzU, rfl⟩, ?_⟩
      rintro _ ⟨y, hy, rfl⟩; exact hUW hy
  · have : IsEmpty (BdyCarrier M) := not_nonempty_iff.mp hne
    exact @TopologicalSpace.IsTopologicalBasis.secondCountableTopology (BdyCarrier M) (instTopBdy M) ∅
      (@TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds (BdyCarrier M) (instTopBdy M) ∅ (fun _ h => False.elim h) fun z => isEmptyElim z) countable_empty

lemma compactSpace_bdy {k : ℕ} (M : CornerManifold (k + 1)) [CompactSpace M.Carrier] :
    CompactSpace (BdyCarrier M) := by
  have := M.hausdorff; have := M.secondCountable
  have hloc : ∀ p : M.Carrier, ∃ (φ : OpenPartialHomeomorph M.Carrier (Quadrant (k + 1)))
      (hφ : φ ∈ M.atlas) (V : Set M.Carrier),
      IsOpen V ∧ p ∈ V ∧ closure V ⊆ φ.source := fun p => by
    obtain ⟨φ, hφ, hp⟩ := M.cover p
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp φ.open_target (φ p) (φ.map_source hp)
    let V := φ.source ∩ φ ⁻¹' Metric.ball (φ p) (ε / 2)
    have hKsub : Metric.closedBall (φ p) (ε / 2) ⊆ φ.target :=
      (Metric.closedBall_subset_ball (half_lt_self hε)).trans hball
    have hcb : IsCompact (Metric.closedBall (φ p) (ε / 2)) := by
      have hqcl : IsClosed (Quadrant (k + 1)) := by convert isClosed_iInter (fun i : Fin (k + 1) => (isClosed_Ici (a := (0 : ℝ))).preimage (continuous_apply i)) using 1; ext x; simp [Quadrant]
      have hc2 : IsCompact (Quadrant (k + 1) ∩ Metric.closedBall (φ p).1 (ε / 2)) :=
        (isCompact_closedBall (φ p).1 (ε / 2)).inter_left hqcl
      convert hqcl.isClosedEmbedding_subtypeVal.isCompact_preimage hc2 using 1
      ext u; simp [Metric.mem_closedBall]
    have hKcomp : IsCompact (φ.symm '' Metric.closedBall (φ p) (ε / 2)) :=
      hcb.image_of_continuousOn (φ.continuousOn_invFun.mono hKsub)
    have hVK : V ⊆ φ.symm '' Metric.closedBall (φ p) (ε / 2) := fun q ⟨hq, hqB⟩ =>
      ⟨φ q, Metric.ball_subset_closedBall hqB, φ.left_inv hq⟩
    exact ⟨φ, hφ, V, φ.isOpen_inter_preimage Metric.isOpen_ball,
      ⟨hp, Metric.mem_ball_self (half_pos hε)⟩,
      (closure_minimal hVK hKcomp.isClosed).trans fun _ ⟨u, hu, he⟩ => he ▸ φ.map_target (hKsub hu)⟩
  choose Φ hΦ V hVopen hpV hVcl using hloc
  obtain ⟨F, hFcov⟩ := isCompact_univ.elim_finite_subcover V hVopen
    (fun p _ => mem_iUnion.mpr ⟨p, hpV p⟩)
  have hpiece : ∀ (p : M.Carrier) (i : Fin (k + 1)),
      IsCompact {z : BdyCarrier M | ∃ (q : M.Carrier) (hq : q ∈ closure (V p))
        (h0 : (Φ p q).1 i = 0), z = bdyMk q (Φ p) i (hΦ p) (hVcl p hq) h0} := by
    intro p i
    let Dom := {q : M.Carrier // q ∈ (Φ p).source ∧ (Φ p q).1 i = 0}
    have hclS : IsClosed {q : M.Carrier | q ∈ closure (V p) ∧ (Φ p q).1 i = 0} := by
      rw [← closure_subset_iff_isClosed]
      intro q hq
      have hqcl : q ∈ closure (V p) :=
        isClosed_closure.closure_subset (closure_mono (fun _ h => h.1) hq)
      have hcont : ContinuousAt (fun r => (Φ p r).1 i) q :=
        ((continuous_apply i).comp continuous_subtype_val).continuousAt.comp
          ((Φ p).continuousAt (hVcl p hqcl))
      obtain ⟨u, hut, huq⟩ := mem_closure_iff_seq_limit.mp hq
      refine ⟨hqcl, tendsto_nhds_unique (hcont.tendsto.comp huq)
        (tendsto_const_nhds.congr' (Eventually.of_forall fun n => (hut n).2.symm))⟩
    let f : {q : M.Carrier // q ∈ closure (V p) ∧ (Φ p q).1 i = 0} → Dom :=
      fun q => ⟨q.1, hVcl p q.2.1, q.2.2⟩
    have : CompactSpace {q : M.Carrier // q ∈ closure (V p) ∧ (Φ p q).1 i = 0} :=
      isCompact_iff_compactSpace.mp hclS.isCompact
    have hcompS : IsCompact (Set.range f) :=
      isCompact_range (Continuous.subtype_mk continuous_subtype_val _)
    convert hcompS.image (continuous_bdySection (Φ p) (hΦ p) i) using 1
    ext z; constructor
    · rintro ⟨q, hq, h0, rfl⟩; exact ⟨⟨q, hVcl p hq, h0⟩, ⟨⟨q, hq, h0⟩, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨⟨q, hq, h0⟩, rfl⟩, rfl⟩; exact ⟨q, hq, h0, rfl⟩
  refine ⟨?_⟩
  have huniv : (univ : Set (BdyCarrier M)) = ⋃ p ∈ F, ⋃ i : Fin (k + 1),
      {z : BdyCarrier M | ∃ (q : M.Carrier) (hq : q ∈ closure (V p))
        (h0 : (Φ p q).1 i = 0), z = bdyMk q (Φ p) i (hΦ p) (hVcl p hq) h0} := by
    symm; refine eq_univ_iff_forall.mpr fun z => Quotient.inductionOn z fun t => ?_
    rcases t with ⟨⟨q, φ, j⟩, hφ, hq, h0⟩
    obtain ⟨p, hpF, hqV⟩ := mem_iUnion₂.mp (hFcov (mem_univ q))
    have hqcl : q ∈ closure (V p) := subset_closure hqV
    obtain ⟨i, hi0, U, hU, hqU, hsub, hiff⟩ :=
      chart_facet_perm M hφ (hΦ p) hq (hVcl p hqcl) h0
    exact mem_iUnion₂.mpr ⟨p, hpF, mem_iUnion.mpr ⟨i, q, hqcl, hi0,
      Quotient.sound ⟨rfl, U, hU, hqU, hsub, hiff⟩⟩⟩
  rw [huniv]
  exact F.isCompact_biUnion fun p _ => isCompact_iUnion fun i => hpiece p i

lemma bdyChart_compat {k : ℕ} {M : CornerManifold (k + 1)}
    {φ₁ φ₂ : OpenPartialHomeomorph M.Carrier (Quadrant (k + 1))}
    (hφ₁ : φ₁ ∈ M.atlas) (hφ₂ : φ₂ ∈ M.atlas) (i₁ i₂ : Fin (k + 1))
    (z₁ z₂ : BdyCarrier M) :
    CornerTransitionSmooth (bdyChart φ₁ hφ₁ i₁ z₁) (bdyChart φ₂ hφ₂ i₂ z₂) id := by
  obtain ⟨g, hg, heq⟩ := (M.compat φ₁ hφ₁ φ₂ hφ₂).1
  refine ⟨fun u => i₂.removeNth (g (i₁.insertNth 0 u)), ?_, fun u hu => ?_⟩
  · have h1 : IsCornerSmoothOn
        (Subtype.val '' ((bdyChart φ₁ hφ₁ i₁ z₁).target ∩
          (bdyChart φ₁ hφ₁ i₁ z₁).symm ⁻¹' (bdyChart φ₂ hφ₂ i₂ z₂).source))
        (g ∘ fun u => i₁.insertNth 0 u) := by
      refine isCornerSmoothOn_comp hg
        (isCornerSmoothOn_of_contDiffOn isOpen_univ (subset_univ _)
          (contDiff_insertNth_zero i₁).contDiffOn) ?_
      rintro _ ⟨u, hu, rfl⟩
      refine ⟨bdyFaceEmb i₁ u, ⟨hu.1, ?_⟩, rfl⟩
      obtain ⟨q, hq, _, hmk⟩ := hu.2
      change bdyChartInv φ₁ hφ₁ i₁ z₁ u = _ at hmk
      rw [bdyChartInv_eq_ptOf hφ₁ i₁ z₁ hu.1] at hmk
      have he : φ₁.symm (bdyFaceEmb i₁ u) = q := (Quotient.exact hmk).1; change id (φ₁.symm (bdyFaceEmb i₁ u)) ∈ φ₂.source; rwa [he]
    exact isCornerSmoothOn_comp
      (isCornerSmoothOn_of_contDiffOn isOpen_univ (subset_univ _)
        (contDiff_removeNth i₂).contDiffOn) h1 (mapsTo_univ _ _)
  · obtain ⟨q, hq, h0, hmk⟩ := hu.2
    change id (bdyChartInv φ₁ hφ₁ i₁ z₁ u) = _ at hmk
    simp only [id_eq, bdyChartInv_eq_ptOf hφ₁ i₁ z₁ hu.1] at hmk
    have hqp : φ₁.symm (bdyFaceEmb i₁ u) = q := (Quotient.exact hmk).1
    have hge := heq (bdyFaceEmb i₁ u) ⟨hu.1, by simpa [hqp] using hq⟩
    change g (i₁.insertNth 0 u.1) = (φ₂ (φ₁.symm (bdyFaceEmb i₁ u))).1 at hge
    dsimp only; rw [hge, hqp]
    change i₂.removeNth (φ₂ q).1 = (bdyChartFun φ₂ hφ₂ i₂ (bdyChartInv φ₁ hφ₁ i₁ z₁ u)).1
    rw [bdyChartInv_eq_ptOf hφ₁ i₁ z₁ hu.1, hmk, bdyChartFun_mk]; rfl

noncomputable def bdyManifold {k : ℕ} (M : CornerManifold (k + 1)) : CornerManifold k where
  Carrier := BdyCarrier M
  top := instTopBdy M
  hausdorff := instT2Bdy M
  secondCountable := instSecondCountableBdy M
  atlas := {ψ | ∃ (φ : OpenPartialHomeomorph M.Carrier (Quadrant (k + 1)))
    (hφ : φ ∈ M.atlas) (i : Fin (k + 1)) (z₀ : BdyCarrier M), ψ = bdyChart φ hφ i z₀}
  cover z := Quotient.inductionOn z fun t =>
    ⟨bdyChart t.1.2.1 t.2.1 t.1.2.2 z, ⟨t.1.2.1, t.2.1, t.1.2.2, z, rfl⟩,
      t.1.1, t.2.2.1, t.2.2.2, rfl⟩
  compat := by
    rintro _ ⟨φ₁, h₁, i₁, z₁, rfl⟩ _ ⟨φ₂, h₂, i₂, z₂, rfl⟩
    exact ⟨bdyChart_compat h₁ h₂ i₁ i₂ z₁ z₂, bdyChart_compat h₂ h₁ i₂ i₁ z₂ z₁⟩

lemma isCornerSmoothMap_bdyProj {k : ℕ} (M : CornerManifold (k + 1)) :
    IsCornerSmoothMap (bdyManifold M) M (bdyProj M) := by
  refine ⟨continuous_bdyProj M, ?_⟩
  rintro _ ⟨φ₁, h₁, i₁, z₁, rfl⟩ φ₂ h₂
  obtain ⟨g, hg, heq⟩ := (M.compat φ₁ h₁ φ₂ h₂).1
  refine ⟨fun u => g (i₁.insertNth 0 u), ?_, fun u hu => ?_⟩
  · refine isCornerSmoothOn_comp hg
      (isCornerSmoothOn_of_contDiffOn isOpen_univ (subset_univ _)
        (contDiff_insertNth_zero i₁).contDiffOn) ?_
    rintro _ ⟨u, hu, rfl⟩
    refine ⟨bdyFaceEmb i₁ u, ⟨hu.1, ?_⟩, rfl⟩
    have : bdyProj M (bdyChartInv φ₁ h₁ i₁ z₁ u) ∈ φ₂.source := hu.2
    rwa [bdyChartInv_eq_ptOf h₁ i₁ z₁ hu.1] at this
  · have hd : bdyFaceEmb i₁ u ∈ φ₁.target ∩ φ₁.symm ⁻¹' (id ⁻¹' φ₂.source) := by
      refine ⟨hu.1, ?_⟩
      have : bdyProj M (bdyChartInv φ₁ h₁ i₁ z₁ u) ∈ φ₂.source := hu.2
      rwa [bdyChartInv_eq_ptOf h₁ i₁ z₁ hu.1] at this
    exact (heq (bdyFaceEmb i₁ u) hd).trans (by
      change (φ₂ _).1 = (φ₂ (bdyProj M (bdyChartInv φ₁ h₁ i₁ z₁ u))).1
      rw [bdyChartInv_eq_ptOf h₁ i₁ z₁ hu.1]; rfl)

lemma bdyDiffeo_rel {k : ℕ} {M₁ M₂ : CornerManifold (k + 1)} (h : CornerDiffeo M₁ M₂)
    (t : BoundaryBranch M₁) :
    ∃ (φ₂ : OpenPartialHomeomorph M₂.Carrier (Quadrant (k + 1))) (_ : φ₂ ∈ M₂.atlas)
      (_ : h.toFun t.1.1 ∈ φ₂.source) (j : Fin (k + 1)) (_ : (φ₂ (h.toFun t.1.1)).1 j = 0)
      (U : Set M₁.Carrier),
      IsOpen U ∧ t.1.1 ∈ U ∧ U ⊆ t.1.2.1.source ∩ h.toFun ⁻¹' φ₂.source ∧
      ∀ q ∈ U, (t.1.2.1 q).1 t.1.2.2 = 0 ↔ (φ₂ (h.toFun q)).1 j = 0 := by
  rcases t with ⟨⟨p, φ₁, i⟩, hφ₁, hp₁, h0₁⟩
  obtain ⟨φ₂, hφ₂, hp₂⟩ := M₂.cover (h.toFun p)
  let hHomeo : M₁.Carrier ≃ₜ M₂.Carrier :=
    ⟨⟨h.toFun, h.invFun, h.left_inv, h.right_inv⟩, h.smooth_to.1, h.smooth_inv.1⟩
  let φ₂' : OpenPartialHomeomorph M₁.Carrier (Quadrant (k + 1)) :=
    hHomeo.toOpenPartialHomeomorph.trans φ₂
  have h12 : CornerTransitionSmooth φ₁ φ₂' id := by
    obtain ⟨g, hg, heq⟩ := h.smooth_to.2 φ₁ hφ₁ φ₂ hφ₂
    exact ⟨g, isCornerSmoothOn_mono hg (image_mono fun u hu => ⟨hu.1, hu.2.2⟩),
      fun u hu => heq u ⟨hu.1, hu.2.2⟩⟩
  have h21 : CornerTransitionSmooth φ₂' φ₁ id := by
    obtain ⟨g, hg, heq⟩ := h.smooth_inv.2 φ₂ hφ₂ φ₁ hφ₁
    exact ⟨g, isCornerSmoothOn_mono hg (image_mono fun u hu => ⟨hu.1.1, hu.2⟩),
      fun u hu => heq u ⟨hu.1.1, hu.2⟩⟩
  let Mopen : CornerManifold (k + 1) :=
    letI := M₁.top; have := M₁.hausdorff; have := M₁.secondCountable
    { Carrier := φ₁.source
      top := inferInstance
      hausdorff := inferInstance
      secondCountable := inferInstance
      atlas := {openSubChart φ₁.open_source ⟨⟨p, hp₁⟩⟩ φ₁, openSubChart φ₁.open_source ⟨⟨p, hp₁⟩⟩ φ₂'}
      cover q := ⟨openSubChart φ₁.open_source ⟨⟨p, hp₁⟩⟩ φ₁, Or.inl rfl, trivial, q.2⟩
      compat := by
        have liftC : ∀ {a b : OpenPartialHomeomorph M₁.Carrier (Quadrant (k + 1))},
            CornerTransitionSmooth a b id →
            CornerTransitionSmooth (openSubChart φ₁.open_source ⟨⟨p, hp₁⟩⟩ a)
              (openSubChart φ₁.open_source ⟨⟨p, hp₁⟩⟩ b) id := fun {a b} ⟨g, hg, heq⟩ =>
          ⟨g, isCornerSmoothOn_mono hg (image_mono fun u hu =>
              ⟨hu.1.1, by change id _ ∈ b.source; rw [← openSubChart_symm_coe φ₁.open_source ⟨⟨p, hp₁⟩⟩ a hu.1.2]; exact hu.2.2⟩),
            fun u hu => (heq u ⟨hu.1.1, by change id _ ∈ b.source; rw [← openSubChart_symm_coe φ₁.open_source ⟨⟨p, hp₁⟩⟩ a hu.1.2]; exact hu.2.2⟩).trans
              (congr_arg (fun z => (b z).1) (openSubChart_symm_coe φ₁.open_source ⟨⟨p, hp₁⟩⟩ a hu.1.2).symm)⟩
        have hs2 : CornerTransitionSmooth φ₂' φ₂' id :=
          ⟨id, isCornerSmoothOn_id _, fun u hu => by
            change u.1 = (φ₂ (h.toFun (h.invFun (φ₂.symm u)))).1
            rw [h.right_inv, φ₂.right_inv hu.1.1]⟩
        rintro _ (rfl | rfl) _ (rfl | rfl)
        · exact ⟨liftC (M₁.compat φ₁ hφ₁ φ₁ hφ₁).1, liftC (M₁.compat φ₁ hφ₁ φ₁ hφ₁).2⟩
        · exact ⟨liftC h12, liftC h21⟩
        · exact ⟨liftC h21, liftC h12⟩
        · exact ⟨liftC hs2, liftC hs2⟩ }
  obtain ⟨j, hj0, U₀, hU₀, hpU₀, hsub₀, hiff₀⟩ :=
    chart_facet_perm Mopen (Or.inl rfl) (Or.inr rfl)
      (p := ⟨p, hp₁⟩) ⟨trivial, hp₁⟩ ⟨trivial, trivial, hp₂⟩ h0₁
  refine ⟨φ₂, hφ₂, hp₂, j, hj0, Subtype.val '' U₀,
    φ₁.open_source.isOpenMap_subtype_val U₀ hU₀, ⟨⟨p, hp₁⟩, hpU₀, rfl⟩, ?_, ?_⟩
  · rintro _ ⟨q, hq, rfl⟩; exact ⟨q.2, (hsub₀ hq).2.2.2⟩
  · rintro _ ⟨q, hq, rfl⟩; exact hiff₀ q hq

noncomputable def bdyDiffeoFun {k : ℕ} {M₁ M₂ : CornerManifold (k + 1)}
    (h : CornerDiffeo M₁ M₂) : BdyCarrier M₁ → BdyCarrier M₂ :=
  Quotient.lift (fun t : BoundaryBranch M₁ =>
    let r := bdyDiffeo_rel h t
    bdyMk (h.toFun t.1.1) r.choose r.choose_spec.choose_spec.choose_spec.choose
      r.choose_spec.choose r.choose_spec.choose_spec.choose
      r.choose_spec.choose_spec.choose_spec.choose_spec.choose) fun t₁ t₂ hsame => by
    let j₁ := (bdyDiffeo_rel h t₁).choose_spec.2.2.choose
    obtain ⟨hj₁, U₁, hU₁, hpU₁, hsub₁, hiff₁⟩ := (bdyDiffeo_rel h t₁).choose_spec.2.2.choose_spec
    let j₂ := (bdyDiffeo_rel h t₂).choose_spec.2.2.choose
    obtain ⟨hj₂, U₂, hU₂, hpU₂, hsub₂, hiff₂⟩ := (bdyDiffeo_rel h t₂).choose_spec.2.2.choose_spec
    obtain ⟨hpt, U₀, hU₀, hpU₀, _, hiff₀⟩ := hsame
    let U := U₀ ∩ U₁ ∩ U₂
    refine Quotient.sound ⟨congr_arg h.toFun hpt, h.invFun ⁻¹' U,
      ((hU₀.inter hU₁).inter hU₂).preimage h.smooth_inv.1,
      ⟨⟨by change h.invFun (h.toFun t₁.1.1) ∈ U₀; rwa [h.left_inv], by change h.invFun (h.toFun t₁.1.1) ∈ U₁; rwa [h.left_inv]⟩, by change h.invFun (h.toFun t₁.1.1) ∈ U₂; rw [h.left_inv, hpt]; exact hpU₂⟩, fun y hy => ?_, fun y hy => ?_⟩
    · have h1 := (hsub₁ hy.1.2).2; have h2 := (hsub₂ hy.2).2
      rw [mem_preimage, h.right_inv] at h1 h2; exact ⟨h1, h2⟩
    · have e1 := hiff₁ (h.invFun y) hy.1.2
      have e0 := hiff₀ (h.invFun y) hy.1.1
      have e2 := hiff₂ (h.invFun y) hy.2
      have h12 := e1.symm.trans (e0.trans e2)
      have hrw := h.right_inv y
      have e1' : ((bdyDiffeo_rel h t₁).choose y).1 j₁ = 0 ↔ (t₁.1.2.1 (h.invFun y)).1 t₁.1.2.2 = 0 := by
        simpa only [hrw] using e1.symm
      have e2' : (t₂.1.2.1 (h.invFun y)).1 t₂.1.2.2 = 0 ↔ ((bdyDiffeo_rel h t₂).choose y).1 j₂ = 0 := by
        simpa only [hrw] using e2
      show ((bdyDiffeo_rel h t₁).choose y).1 j₁ = 0 ↔ ((bdyDiffeo_rel h t₂).choose y).1 j₂ = 0
      exact e1'.trans (e0.trans e2')

lemma bdyDiffeoFun_spec {k : ℕ} {M₁ M₂ : CornerManifold (k + 1)} (h : CornerDiffeo M₁ M₂)
    {p : M₁.Carrier} {φ₁ : OpenPartialHomeomorph M₁.Carrier (Quadrant (k + 1))}
    {φ₂ : OpenPartialHomeomorph M₂.Carrier (Quadrant (k + 1))}
    (hφ₁ : φ₁ ∈ M₁.atlas) (hφ₂ : φ₂ ∈ M₂.atlas)
    (hp₁ : p ∈ φ₁.source) (hp₂ : h.toFun p ∈ φ₂.source)
    {i j : Fin (k + 1)} (hi : (φ₁ p).1 i = 0) (hj : (φ₂ (h.toFun p)).1 j = 0)
    (U : Set M₁.Carrier) (hU : IsOpen U) (hpU : p ∈ U)
    (hsub : U ⊆ φ₁.source ∩ h.toFun ⁻¹' φ₂.source)
    (hiff : ∀ q ∈ U, (φ₁ q).1 i = 0 ↔ (φ₂ (h.toFun q)).1 j = 0) :
    bdyDiffeoFun h (bdyMk p φ₁ i hφ₁ hp₁ hi) = bdyMk (h.toFun p) φ₂ j hφ₂ hp₂ hj := by
  let t : BoundaryBranch M₁ := ⟨(p, φ₁, i), hφ₁, hp₁, hi⟩
  let j' := (bdyDiffeo_rel h t).choose_spec.2.2.choose
  obtain ⟨hj', U', hU', hpU', hsub', hiff'⟩ := (bdyDiffeo_rel h t).choose_spec.2.2.choose_spec
  refine Quotient.sound ⟨rfl, h.invFun ⁻¹' (U' ∩ U), (hU'.inter hU).preimage h.smooth_inv.1,
    ⟨by change h.invFun (h.toFun p) ∈ U'; rwa [h.left_inv], by change h.invFun (h.toFun p) ∈ U; rwa [h.left_inv]⟩, fun y hy => ?_, fun y hy => ?_⟩
  · have a := (hsub' hy.1).2; have b := (hsub hy.2).2
    simp only [mem_preimage] at a b; rw [h.right_inv y] at a b; exact ⟨a, b⟩
  · have a := hiff' (h.invFun y) hy.1; have b := hiff (h.invFun y) hy.2
    have h12 := a.symm.trans b
    have hrw := h.right_inv y
    have a' : ((bdyDiffeo_rel h t).choose y).1 j' = 0 ↔ (φ₁ (h.invFun y)).1 i = 0 := by
      simpa only [hrw] using a.symm
    have b' : (φ₁ (h.invFun y)).1 i = 0 ↔ (φ₂ y).1 j = 0 := by
      simpa only [hrw] using b
    show ((bdyDiffeo_rel h t).choose y).1 j' = 0 ↔ (φ₂ y).1 j = 0
    exact a'.trans b'

lemma bdyProj_bdyDiffeoFun {k : ℕ} {M₁ M₂ : CornerManifold (k + 1)}
    (h : CornerDiffeo M₁ M₂) (z : BdyCarrier M₁) :
    bdyProj M₂ (bdyDiffeoFun h z) = h.toFun (bdyProj M₁ z) :=
  Quotient.inductionOn z fun _ => rfl

lemma bdyDiffeoFun_left_inv {k : ℕ} {M₁ M₂ : CornerManifold (k + 1)}
    (h : CornerDiffeo M₁ M₂) (z : BdyCarrier M₁) :
    bdyDiffeoFun h.symm (bdyDiffeoFun h z) = z := by
  refine Quotient.inductionOn z fun t => ?_
  let sp := (bdyDiffeo_rel h t).choose_spec
  let j := sp.2.2.choose
  obtain ⟨U, hU, hpU, hsub, hiff⟩ := sp.2.2.choose_spec.2
  have hsp := bdyDiffeoFun_spec h.symm sp.1 t.2.1 sp.2.1
    (by change h.invFun (h.toFun t.1.1) ∈ _; rw [h.left_inv]; exact t.2.2.1)
    sp.2.2.choose_spec.1
    (by change (t.1.2.1 (h.invFun (h.toFun t.1.1))).1 t.1.2.2 = 0; rw [h.left_inv]; exact t.2.2.2)
    (h.invFun ⁻¹' U) (hU.preimage h.smooth_inv.1)
    (by change h.invFun (h.toFun t.1.1) ∈ U; rw [h.left_inv]; exact hpU)
    (fun y hy => ⟨by have hm := (hsub hy).2; simp only [mem_preimage] at hm; rwa [h.right_inv y] at hm, (hsub hy).1⟩)
    (fun y hy => by have := (hiff (h.invFun y) hy).symm; rw [h.right_inv y] at this; exact this)
  have hmk : bdyMk (h.symm.toFun (h.toFun t.1.1)) t.1.2.1 t.1.2.2 t.2.1
      (by change h.invFun (h.toFun t.1.1) ∈ _; rw [h.left_inv]; exact t.2.2.1)
      (by change (t.1.2.1 (h.invFun (h.toFun t.1.1))).1 t.1.2.2 = 0; rw [h.left_inv]; exact t.2.2.2) =
      Quotient.mk (bdySetoid M₁) t :=
    Quotient.sound ⟨h.left_inv t.1.1, t.1.2.1.source, t.1.2.1.open_source,
      by change h.invFun (h.toFun t.1.1) ∈ t.1.2.1.source; rw [h.left_inv]; exact t.2.2.1,
      fun _ hq => ⟨hq, hq⟩, fun _ _ => Iff.rfl⟩
  exact hsp.trans hmk

lemma isCornerSmoothMap_bdyDiffeoFun {k : ℕ} {M₁ M₂ : CornerManifold (k + 1)}
    (h : CornerDiffeo M₁ M₂) :
    IsCornerSmoothMap (bdyManifold M₁) (bdyManifold M₂) (bdyDiffeoFun h) := by
  have hcont : Continuous (bdyDiffeoFun h) := by
    rw [continuous_def]; intro S hS φ₁ hφ₁ i
    rw [isOpen_iff_mem_nhds]; rintro u ⟨huT, huS⟩
    let p := φ₁.symm (bdyFaceEmb i u)
    have h0₁ : (φ₁ p).1 i = 0 := by rw [φ₁.right_inv huT]; exact Fin.insertNth_apply_same (α := fun _ => ℝ) i 0 u.1
    let t : BoundaryBranch M₁ := ⟨(p, φ₁, i), hφ₁, φ₁.map_target huT, h0₁⟩
    let φ₂ := (bdyDiffeo_rel h t).choose
    obtain ⟨hφ₂, _, j, _, U, hU, hpU, hsub, hiff⟩ := (bdyDiffeo_rel h t).choose_spec
    let O : Set (Quadrant k) := bdyFaceEmb i ⁻¹' (φ₁.target ∩ φ₁.symm ⁻¹' U)
    have hO : IsOpen O := (φ₁.symm.isOpen_inter_preimage hU).preimage (continuous_bdyFaceEmb i)
    let f : Quadrant k → Quadrant k :=
      fun v => bdyFaceProj j (φ₂ (h.toFun (φ₁.symm (bdyFaceEmb i v))))
    have hcproj : Continuous (bdyFaceProj j) :=
      Continuous.subtype_mk ((contDiff_removeNth j).continuous.comp continuous_subtype_val) _
    have hfc : ContinuousOn f O :=
      hcproj.comp_continuousOn (φ₂.continuousOn.comp
        (h.smooth_to.1.comp_continuousOn (φ₁.continuousOn_invFun.comp
          (continuous_bdyFaceEmb i).continuousOn fun v hv => hv.1))
        fun v hv => (hsub hv.2).2)
    have hspec : ∀ v (hv : v ∈ O), ∃ hfv : f v ∈ bdyChartTgt φ₂ j,
        bdyDiffeoFun h (bdyPtOf φ₁ hφ₁ i v hv.1) = bdyPtOf φ₂ hφ₂ j (f v) hfv := fun v hv => by
      let q := φ₁.symm (bdyFaceEmb i v)
      have hq0₁ : (φ₁ q).1 i = 0 := by rw [φ₁.right_inv hv.1]; exact Fin.insertNth_apply_same (α := fun _ => ℝ) i 0 v.1
      have hq0₂ : (φ₂ (h.toFun q)).1 j = 0 := (hiff q hv.2).mp hq0₁
      have hfv : f v ∈ bdyChartTgt φ₂ j := by
        change bdyFaceEmb j (bdyFaceProj j (φ₂ (h.toFun q))) ∈ φ₂.target
        rw [bdyFaceEmb_proj j hq0₂]; exact φ₂.map_source (hsub hv.2).2
      refine ⟨hfv, ?_⟩
      refine (bdyDiffeoFun_spec h hφ₁ hφ₂ (φ₁.map_target hv.1) (hsub hv.2).2
        hq0₁ hq0₂ U hU hv.2 hsub hiff).trans ?_
      have hsym : φ₂.symm (bdyFaceEmb j (f v)) = h.toFun q := by
        change φ₂.symm (bdyFaceEmb j (bdyFaceProj j (φ₂ (h.toFun q)))) = h.toFun q
        rw [bdyFaceEmb_proj j hq0₂]; exact φ₂.left_inv (hsub hv.2).2
      exact Quotient.sound ⟨hsym.symm, φ₂.source, φ₂.open_source, (hsub hv.2).2,
        fun _ hq' => ⟨hq', hq'⟩, fun _ _ => Iff.rfl⟩
    let S₂ := {w : Quadrant k | ∃ hw : w ∈ bdyChartTgt φ₂ j, bdyPtOf φ₂ hφ₂ j w hw ∈ S}
    have huO : u ∈ O := ⟨huT, hpU⟩
    obtain ⟨hfu, hequ⟩ := hspec u huO
    refine mem_of_superset ((hfc.isOpen_inter_preimage hO (hS φ₂ hφ₂ j)).mem_nhds
      ⟨huO, hfu, hequ ▸ huS⟩) fun v ⟨hvO, _, hvS⟩ => ?_
    obtain ⟨_, heqv⟩ := hspec v hvO
    exact ⟨hvO.1, by change bdyDiffeoFun h _ ∈ S; rwa [heqv]⟩
  refine ⟨hcont, ?_⟩
  rintro _ ⟨φ₁, hφ₁, i₁, z₁, rfl⟩ _ ⟨φ₂, hφ₂, i₂, z₂, rfl⟩
  obtain ⟨g, hg, heq⟩ := h.smooth_to.2 φ₁ hφ₁ φ₂ hφ₂
  refine ⟨fun u => i₂.removeNth (g (i₁.insertNth 0 u)), ?_, fun u hu => ?_⟩
  · refine isCornerSmoothOn_comp
      (isCornerSmoothOn_of_contDiffOn isOpen_univ (subset_univ _)
        (contDiff_removeNth i₂).contDiffOn)
      (isCornerSmoothOn_comp hg
        (isCornerSmoothOn_of_contDiffOn isOpen_univ (subset_univ _)
          (contDiff_insertNth_zero i₁).contDiffOn) ?_) (mapsTo_univ _ _)
    rintro _ ⟨u, hu, rfl⟩
    refine ⟨bdyFaceEmb i₁ u, ⟨hu.1, ?_⟩, rfl⟩
    obtain ⟨q₂, hq₂, _, hmk⟩ := hu.2
    have hpr := congr_arg (bdyProj M₂) hmk
    change bdyProj M₂ (bdyDiffeoFun h (bdyChartInv φ₁ hφ₁ i₁ z₁ u)) = _ at hpr
    rw [bdyProj_bdyDiffeoFun] at hpr
    change h.toFun (bdyProj M₁ (bdyChartInv φ₁ hφ₁ i₁ z₁ u)) = q₂ at hpr
    rw [bdyChartInv_eq_ptOf hφ₁ i₁ z₁ hu.1] at hpr
    change h.toFun (bdyProj M₁ (bdyPtOf φ₁ hφ₁ i₁ u hu.1)) ∈ φ₂.source; rwa [hpr]
  · obtain ⟨q₂, hq₂, h0₂, hmk⟩ := hu.2
    change bdyDiffeoFun h (bdyChartInv φ₁ hφ₁ i₁ z₁ u) = _ at hmk
    have hpr : h.toFun (φ₁.symm (bdyFaceEmb i₁ u)) = q₂ := by
      have := congr_arg (bdyProj M₂) hmk
      rwa [bdyProj_bdyDiffeoFun, bdyChartInv_eq_ptOf hφ₁ i₁ z₁ hu.1] at this
    have hge := heq (bdyFaceEmb i₁ u) ⟨hu.1, by change h.toFun _ ∈ φ₂.source; rwa [hpr]⟩
    change g (i₁.insertNth 0 u.1) = (φ₂ (h.toFun (φ₁.symm (bdyFaceEmb i₁ u)))).1 at hge
    dsimp only; rw [hge, hpr]
    change i₂.removeNth (φ₂ q₂).1 =
      (bdyChartFun φ₂ hφ₂ i₂ (bdyDiffeoFun h (bdyChartInv φ₁ hφ₁ i₁ z₁ u))).1
    rw [hmk, bdyChartFun_mk]; rfl

noncomputable def bdyDiffeo {k : ℕ} {M₁ M₂ : CornerManifold (k + 1)}
    (h : CornerDiffeo M₁ M₂) : CornerDiffeo (bdyManifold M₁) (bdyManifold M₂) where
  toFun := bdyDiffeoFun h
  invFun := bdyDiffeoFun h.symm
  left_inv := bdyDiffeoFun_left_inv h
  right_inv := bdyDiffeoFun_left_inv h.symm
  smooth_to := isCornerSmoothMap_bdyDiffeoFun h
  smooth_inv := isCornerSmoothMap_bdyDiffeoFun h.symm

/-! #### Connected-Component Sum on Compact Corner Manifolds -/

lemma finite_connectedComponents_corner {k : ℕ} (M : CornerManifold k) [CompactSpace M.Carrier] :
    (Set.range (connectedComponent : M.Carrier → Set M.Carrier)).Finite := by
  have := locallyConnected_corner M
  obtain ⟨F, hFsub, hFfin, hFcov⟩ := isCompact_univ.elim_finite_subcover_image
    (b := Set.range (connectedComponent : M.Carrier → Set M.Carrier)) (c := id)
    (fun _ ⟨p, hp⟩ => hp ▸ isOpen_connectedComponent)
    (fun p _ => mem_iUnion₂.mpr ⟨connectedComponent p, ⟨p, rfl⟩, mem_connectedComponent⟩)
  refine hFfin.subset fun C ⟨p, hp⟩ => ?_
  subst hp
  obtain ⟨D, hDF, hpD⟩ := mem_iUnion₂.mp (hFcov (mem_univ p))
  obtain ⟨q, rfl⟩ := hFsub hDF
  rwa [← connectedComponent_eq hpD]

noncomputable def compGen {k : ℕ} {X : SmoothManifold} (M : CornerManifold k)
    [CompactSpace M.Carrier] (σ : M.Carrier → X.Carrier) (hσ : IsSmoothFromCorner M X σ)
    (C : Set M.Carrier) (hC : C ∈ Set.range (connectedComponent : M.Carrier → Set M.Carrier)) :
    ChainGen k X := by
  have := locallyConnected_corner M
  have hopen : IsOpen C := by obtain ⟨p, rfl⟩ := hC; exact isOpen_connectedComponent
  have hclosed : IsClosed C := by obtain ⟨p, rfl⟩ := hC; exact isClosed_connectedComponent
  have hconn : IsConnected C := by obtain ⟨p, rfl⟩ := hC; exact isConnected_connectedComponent
  exact
    { dom := cornerOpenSub M C hopen
      compact_dom := isCompact_iff_compactSpace.mp hclosed.isCompact
      connected_dom := Subtype.connectedSpace hconn
      map := σ ∘ Subtype.val
      smooth_map := isSmoothFromCorner_precomp hσ (isCornerSmoothMap_subtypeVal M C hopen) }

noncomputable def compSum {k : ℕ} {X : SmoothManifold} (M : CornerManifold k)
    [CompactSpace M.Carrier] (σ : M.Carrier → X.Carrier) (hσ : IsSmoothFromCorner M X σ) :
    FreeGC k X :=
  ∑ C : (finite_connectedComponents_corner M).toFinset,
    singleGen (compGen M σ hσ C.1 ((finite_connectedComponents_corner M).mem_toFinset.mp C.2))

lemma compGen_iso_of_diffeo {k : ℕ} {X : SmoothManifold}
    {M₁ M₂ : CornerManifold k} [CompactSpace M₁.Carrier] [CompactSpace M₂.Carrier]
    {σ₁ : M₁.Carrier → X.Carrier} {σ₂ : M₂.Carrier → X.Carrier}
    (hσ₁ : IsSmoothFromCorner M₁ X σ₁) (hσ₂ : IsSmoothFromCorner M₂ X σ₂)
    (h : CornerDiffeo M₁ M₂) (hmap : ∀ p, σ₂ (h.toFun p) = σ₁ p)
    (C : Set M₁.Carrier)
    (hC : C ∈ Set.range (connectedComponent : M₁.Carrier → Set M₁.Carrier)) :
    ∃ hC₂ : (h.toFun '' C) ∈ Set.range (connectedComponent : M₂.Carrier → Set M₂.Carrier),
      ChainGenIso (compGen M₁ σ₁ hσ₁ C hC) (compGen M₂ σ₂ hσ₂ (h.toFun '' C) hC₂) := by
  have := locallyConnected_corner M₁; have := locallyConnected_corner M₂
  let hH : M₁.Carrier ≃ₜ M₂.Carrier :=
    ⟨⟨h.toFun, h.invFun, h.left_inv, h.right_inv⟩, h.smooth_to.1, h.smooth_inv.1⟩
  have hC₂ : h.toFun '' C ∈ Set.range (connectedComponent : M₂.Carrier → Set M₂.Carrier) := by
    obtain ⟨p, rfl⟩ := hC; exact ⟨h.toFun p, (homeomorph_image_connectedComponent hH p).symm⟩
  have ho₁ : IsOpen C := by obtain ⟨p, rfl⟩ := hC; exact isOpen_connectedComponent
  have ho₂ : IsOpen (h.toFun '' C) := by obtain ⟨q, hq⟩ := hC₂; rw [← hq]; exact isOpen_connectedComponent
  have hmem₁ : ∀ x : C, h.toFun x.1 ∈ h.toFun '' C := fun x => ⟨x.1, x.2, rfl⟩
  have hmem₂ : ∀ y : (h.toFun '' C : Set M₂.Carrier), h.invFun y.1 ∈ C := fun y => by
    rcases y.2 with ⟨x, hx, heq⟩; rw [← heq, h.left_inv]; exact hx
  exact ⟨hC₂, ⟨{
    toFun := fun x => ⟨h.toFun x.1, hmem₁ x⟩
    invFun := fun y => ⟨h.invFun y.1, hmem₂ y⟩
    left_inv := fun x => Subtype.ext (h.left_inv x.1)
    right_inv := fun y => Subtype.ext (h.right_inv y.1)
    smooth_to := isCornerSmoothMap_codRestrict ho₂
      (isCornerSmoothMap_comp h.smooth_to (isCornerSmoothMap_subtypeVal M₁ C ho₁)) hmem₁
    smooth_inv := isCornerSmoothMap_codRestrict ho₁
      (isCornerSmoothMap_comp h.smooth_inv (isCornerSmoothMap_subtypeVal M₂ _ ho₂)) hmem₂
  }, fun x => hmap x.1⟩⟩

lemma compSum_eq_of_diffeo {k : ℕ} {X : SmoothManifold}
    {M₁ M₂ : CornerManifold k} [CompactSpace M₁.Carrier] [CompactSpace M₂.Carrier]
    {σ₁ : M₁.Carrier → X.Carrier} {σ₂ : M₂.Carrier → X.Carrier}
    (hσ₁ : IsSmoothFromCorner M₁ X σ₁) (hσ₂ : IsSmoothFromCorner M₂ X σ₂)
    (h : CornerDiffeo M₁ M₂) (hmap : ∀ p, σ₂ (h.toFun p) = σ₁ p) :
    compSum M₁ σ₁ hσ₁ = compSum M₂ σ₂ hσ₂ := by
  let F₁ := (finite_connectedComponents_corner M₁).toFinset
  let F₂ := (finite_connectedComponents_corner M₂).toFinset
  let hH : M₁.Carrier ≃ₜ M₂.Carrier :=
    ⟨⟨h.toFun, h.invFun, h.left_inv, h.right_inv⟩, h.smooth_to.1, h.smooth_inv.1⟩
  let e : F₁ ≃ F₂ :=
    { toFun C := ⟨h.toFun '' C.1, by
        obtain ⟨p, hp⟩ := (finite_connectedComponents_corner M₁).mem_toFinset.mp C.2
        rw [(finite_connectedComponents_corner M₂).mem_toFinset, ← hp]
        exact ⟨h.toFun p, (homeomorph_image_connectedComponent hH p).symm⟩⟩
      invFun D := ⟨h.invFun '' D.1, by
        obtain ⟨q, hq⟩ := (finite_connectedComponents_corner M₂).mem_toFinset.mp D.2
        rw [(finite_connectedComponents_corner M₁).mem_toFinset, ← hq]
        exact ⟨h.invFun q, (homeomorph_image_connectedComponent hH.symm q).symm⟩⟩
      left_inv C := Subtype.ext (by ext x; simp only [mem_image]; exact ⟨fun ⟨_, ⟨z, hz, rfl⟩, he⟩ => by rw [← he, h.left_inv]; exact hz, fun hx => ⟨h.toFun x, ⟨x, hx, rfl⟩, h.left_inv x⟩⟩)
      right_inv D := Subtype.ext (by ext y; simp only [mem_image]; exact ⟨fun ⟨_, ⟨z, hz, rfl⟩, he⟩ => by rw [← he, h.right_inv]; exact hz, fun hy => ⟨h.invFun y, ⟨y, hy, rfl⟩, h.right_inv y⟩⟩) }
  refine Fintype.sum_equiv e _ _ fun C => ?_
  obtain ⟨_, hiso⟩ := compGen_iso_of_diffeo hσ₁ hσ₂ h hmap C.1
    ((finite_connectedComponents_corner M₁).mem_toFinset.mp C.2)
  exact congr_arg (Finsupp.single · (1 : ZMod 2)) (Quot.sound hiso)

lemma compSum_empty {k : ℕ} {X : SmoothManifold} (M : CornerManifold k)
    [CompactSpace M.Carrier] [IsEmpty M.Carrier]
    (σ : M.Carrier → X.Carrier) (hσ : IsSmoothFromCorner M X σ) :
    compSum M σ hσ = 0 :=
  Finset.sum_eq_zero fun C _ => by
    obtain ⟨p, _⟩ := (finite_connectedComponents_corner M).mem_toFinset.mp C.2
    exact isEmptyElim p

lemma zmod2_add_self {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] (x : E) : x + x = 0 := by
  have h : ((1 : ZMod 2) + 1) • x = 0 := by
    rw [show (1 : ZMod 2) + 1 = 0 from rfl, zero_smul]
  rwa [add_smul, one_smul] at h

lemma compSum_mem_triv_of_free_invol {k : ℕ} {X : SmoothManifold}
    (M : CornerManifold k) [CompactSpace M.Carrier]
    (σ : M.Carrier → X.Carrier) (hσ : IsSmoothFromCorner M X σ)
    (ρ : CornerDiffeo M M) (hfree : ∀ p, ρ.toFun p ≠ p)
    (hinvol : ∀ p, ρ.toFun (ρ.toFun p) = p) (hmap : ∀ p, σ (ρ.toFun p) = σ p) :
    compSum M σ hσ ∈ TrivSub k X := by
  have := locallyConnected_corner M
  let F := (finite_connectedComponents_corner M).toFinset
  let ρH : M.Carrier ≃ₜ M.Carrier :=
    ⟨⟨ρ.toFun, ρ.toFun, hinvol, hinvol⟩, ρ.smooth_to.1, ρ.smooth_to.1⟩
  have hρF : ∀ C ∈ F, ρ.toFun '' C ∈ F := fun C hC => by
    obtain ⟨p, rfl⟩ := (finite_connectedComponents_corner M).mem_toFinset.mp hC
    rw [(finite_connectedComponents_corner M).mem_toFinset]
    exact ⟨ρ.toFun p, (homeomorph_image_connectedComponent ρH p).symm⟩
  have hρ2 : ∀ C : Set M.Carrier, ρ.toFun '' (ρ.toFun '' C) = C := fun C => by
    ext x; exact ⟨fun ⟨_, ⟨y, hy, he1⟩, he2⟩ => by rw [← he2, ← he1, hinvol]; exact hy,
      fun hx => ⟨ρ.toFun x, ⟨x, hx, rfl⟩, hinvol x⟩⟩
  let term : ∀ C, C ∈ F → FreeGC k X := fun C hC =>
    singleGen (compGen M σ hσ C ((finite_connectedComponents_corner M).mem_toFinset.mp hC))
  have hterm_eq : ∀ C (hC : C ∈ F), term (ρ.toFun '' C) (hρF C hC) = term C hC := fun C hC => by
    obtain ⟨_, hiso⟩ := compGen_iso_of_diffeo hσ hσ ρ hmap C
      ((finite_connectedComponents_corner M).mem_toFinset.mp hC)
    exact (congr_arg (Finsupp.single · (1 : ZMod 2)) (Quot.sound hiso)).symm
  have hfix : ∀ C (hC : C ∈ F), ρ.toFun '' C = C → term C hC ∈ TrivSub k X := by
    intro C hC hfixC
    have hCr := (finite_connectedComponents_corner M).mem_toFinset.mp hC
    have ho : IsOpen C := by obtain ⟨p, rfl⟩ := hCr; exact isOpen_connectedComponent
    have hmem : ∀ x : C, ρ.toFun x.1 ∈ C := fun x => hfixC.subset ⟨x.1, x.2, rfl⟩
    let s := compGen M σ hσ C hCr
    let sm := isCornerSmoothMap_codRestrict ho
      (isCornerSmoothMap_comp ρ.smooth_to (isCornerSmoothMap_subtypeVal M C ho)) hmem
    let ρC : CornerDiffeo s.dom s.dom :=
      ⟨fun x => ⟨ρ.toFun x.1, hmem x⟩, fun x => ⟨ρ.toFun x.1, hmem x⟩,
       fun x => Subtype.ext (hinvol x.1), fun x => Subtype.ext (hinvol x.1), sm, sm⟩
    exact Submodule.subset_span ⟨s, ρC,
      fun x hx => hfree x.1 (congr_arg Subtype.val hx),
      fun x => Subtype.ext (hinvol x.1), fun x => hmap x.1, rfl⟩
  let τ : {C // C ∈ F} → {C // C ∈ F} := fun C => ⟨ρ.toFun '' C.1, hρF C.1 C.2⟩
  have hτ2 : ∀ x, τ (τ x) = x := fun x => Subtype.ext (hρ2 x.1)
  have hind : ∀ (n : ℕ) (G : Finset {C // C ∈ F}), G.card ≤ n →
      (∀ x ∈ G, τ x ∈ G) → G.sum (fun C => term C.1 C.2) ∈ TrivSub k X := by
    intro n; induction n with
    | zero =>
      intro G hG _; rw [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hG), Finset.sum_empty]
      exact Submodule.zero_mem _
    | succ m ih =>
      intro G hG hinv
      rcases G.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
      · simp
      · by_cases htx : τ x = x
        · rw [← Finset.add_sum_erase G _ hx]
          refine Submodule.add_mem _ (hfix x.1 x.2 (congr_arg Subtype.val htx))
            (ih (G.erase x) (by have := Finset.card_erase_lt_of_mem hx; omega) fun y hy => ?_)
          obtain ⟨hyx, hyG⟩ := Finset.mem_erase.mp hy
          exact Finset.mem_erase.mpr ⟨fun h => hyx (by rw [← hτ2 y, h, htx]), hinv y hyG⟩
        · have htxG : τ x ∈ G.erase x := Finset.mem_erase.mpr ⟨htx, hinv x hx⟩
          rw [← Finset.add_sum_erase G _ hx,
            ← Finset.add_sum_erase (G.erase x) _ htxG, ← add_assoc]
          have hcancel : term x.1 x.2 + term (τ x).1 (τ x).2 = 0 := by
            change term x.1 x.2 + term (ρ.toFun '' x.1) (hρF x.1 x.2) = 0
            rw [hterm_eq x.1 x.2]; exact zmod2_add_self _
          rw [hcancel, zero_add]
          refine ih ((G.erase x).erase (τ x))
            (by have h1 := Finset.card_erase_lt_of_mem hx
                have h2 := Finset.card_erase_lt_of_mem htxG; omega) fun y hy => ?_
          obtain ⟨hytx, hy1⟩ := Finset.mem_erase.mp hy
          obtain ⟨hyx, hyG⟩ := Finset.mem_erase.mp hy1
          exact Finset.mem_erase.mpr ⟨fun h => hyx (by rw [← hτ2 y, h, hτ2]),
            Finset.mem_erase.mpr ⟨fun h => hytx (by rw [← hτ2 y, h]), hinv y hyG⟩⟩
  exact hind F.attach.card F.attach le_rfl fun _ _ => Finset.mem_attach _ _

lemma compSum_sum {k : ℕ} {X : SmoothManifold}
    (M₁ M₂ : CornerManifold k) [CompactSpace M₁.Carrier] [CompactSpace M₂.Carrier]
    (f₁ : M₁.Carrier → X.Carrier) (f₂ : M₂.Carrier → X.Carrier)
    (hf₁ : IsSmoothFromCorner M₁ X f₁) (hf₂ : IsSmoothFromCorner M₂ X f₂) :
    @compSum k X (cornerSum M₁ M₂) (@instCompactSpaceSum M₁.Carrier M₂.Carrier M₁.top M₂.top ‹_› ‹_›) (Sum.elim f₁ f₂) (isSmoothFromCorner_sumElim hf₁ hf₂) =
      compSum M₁ f₁ hf₁ + compSum M₂ f₂ hf₂ := by
  have := locallyConnected_corner M₁; have := locallyConnected_corner M₂
  let M := cornerSum M₁ M₂
  let F₁ := (finite_connectedComponents_corner M₁).toFinset
  let F₂ := (finite_connectedComponents_corner M₂).toFinset
  have : CompactSpace M.Carrier := (@instCompactSpaceSum M₁.Carrier M₂.Carrier M₁.top M₂.top ‹_› ‹_›)
  let F := (finite_connectedComponents_corner M).toFinset
  have hinl_cc : ∀ p : M₁.Carrier,
      connectedComponent (Sum.inl p : M.Carrier) = Sum.inl '' connectedComponent p := fun p =>
    Subset.antisymm
      (IsClopen.connectedComponent_subset
        ⟨IsClosedEmbedding.inl.isClosedMap _ isClosed_connectedComponent,
         isOpenMap_inl _ isOpen_connectedComponent⟩
        ⟨p, mem_connectedComponent, rfl⟩)
      ((isPreconnected_connectedComponent.image Sum.inl
        continuous_inl.continuousOn).subset_connectedComponent ⟨p, mem_connectedComponent, rfl⟩)
  have hinr_cc : ∀ q : M₂.Carrier,
      connectedComponent (Sum.inr q : M.Carrier) = Sum.inr '' connectedComponent q := fun q =>
    Subset.antisymm
      (IsClopen.connectedComponent_subset
        ⟨IsClosedEmbedding.inr.isClosedMap _ isClosed_connectedComponent,
         isOpenMap_inr _ isOpen_connectedComponent⟩
        ⟨q, mem_connectedComponent, rfl⟩)
      ((isPreconnected_connectedComponent.image Sum.inr
        continuous_inr.continuousOn).subset_connectedComponent ⟨q, mem_connectedComponent, rfl⟩)
  let he : F₁ ⊕ F₂ → F := fun s => match s with
    | Sum.inl C => ⟨Sum.inl '' C.1, by
        obtain ⟨p, hp⟩ := (finite_connectedComponents_corner M₁).mem_toFinset.mp C.2
        exact (finite_connectedComponents_corner M).mem_toFinset.mpr ⟨Sum.inl p, (hinl_cc p).trans (congr_arg (Set.image Sum.inl) hp)⟩⟩
    | Sum.inr D => ⟨Sum.inr '' D.1, by
        obtain ⟨q, hq⟩ := (finite_connectedComponents_corner M₂).mem_toFinset.mp D.2
        exact (finite_connectedComponents_corner M).mem_toFinset.mpr ⟨Sum.inr q, (hinr_cc q).trans (congr_arg (Set.image Sum.inr) hq)⟩⟩
  have he_bij : Function.Bijective he := by
    refine ⟨?_, ?_⟩
    · rintro (C₁ | D₁) (C₂ | D₂) h
      · exact congr_arg Sum.inl (Subtype.ext
          (Set.image_injective.mpr Sum.inl_injective (congr_arg Subtype.val h)))
      · obtain ⟨p, hp⟩ := (finite_connectedComponents_corner M₁).mem_toFinset.mp C₁.2
        have : (Sum.inl p : M.Carrier) ∈ Sum.inr '' D₂.1 :=
          (congr_arg Subtype.val h).subset ⟨p, hp.subset mem_connectedComponent, rfl⟩
        rcases this with ⟨_, _, hq⟩; cases hq
      · obtain ⟨q, hq⟩ := (finite_connectedComponents_corner M₂).mem_toFinset.mp D₁.2
        have hval : (Sum.inr '' D₁.1 : Set M.Carrier) = Sum.inl '' C₂.1 := congr_arg Subtype.val h
        have : (Sum.inr q : M.Carrier) ∈ Sum.inl '' C₂.1 :=
          hval ▸ ⟨q, hq.subset mem_connectedComponent, rfl⟩
        rcases this with ⟨_, _, hp⟩; cases hp
      · exact congr_arg Sum.inr (Subtype.ext
          (Set.image_injective.mpr Sum.inr_injective (congr_arg Subtype.val h)))
    · intro E
      obtain ⟨p | q, hpq⟩ := (finite_connectedComponents_corner M).mem_toFinset.mp E.2
      · exact ⟨Sum.inl ⟨connectedComponent p,
          (finite_connectedComponents_corner M₁).mem_toFinset.mpr ⟨p, rfl⟩⟩,
          Subtype.ext ((hinl_cc p).symm.trans hpq)⟩
      · exact ⟨Sum.inr ⟨connectedComponent q,
          (finite_connectedComponents_corner M₂).mem_toFinset.mpr ⟨q, rfl⟩⟩,
          Subtype.ext ((hinr_cc q).symm.trans hpq)⟩
  let eqv := Equiv.ofBijective he he_bij
  refine (Fintype.sum_equiv eqv (fun s : F₁ ⊕ F₂ => singleGen (compGen M _ _ (eqv s).1 ((finite_connectedComponents_corner M).mem_toFinset.mp (eqv s).2))) (fun C : F => singleGen (compGen M _ _ C.1 ((finite_connectedComponents_corner M).mem_toFinset.mp C.2))) fun _ => rfl).symm.trans ?_
  rw [Fintype.sum_sum_type]
  have hinl_sm : IsCornerSmoothMap M₁ M Sum.inl := ⟨continuous_inl, fun φ₁ h₁ _ hθ => by
    rcases hθ with ⟨φ₂, h₂, rfl⟩ | ⟨φ₂, h₂, rfl⟩
    · obtain ⟨g, hg, heq⟩ := (M₁.compat φ₁ h₁ φ₂ h₂).1
      exact ⟨g, isCornerSmoothOn_mono hg (image_mono fun u hu => ⟨hu.1, hu.2.2⟩),
        fun u hu => heq u ⟨hu.1, hu.2.2⟩⟩
    · refine ⟨0, fun _ ⟨u, hu, _⟩ => ?_, fun u hu => ?_⟩ <;>
        (rcases hu.2.1 with ⟨_, hq⟩; cases hq)⟩
  have hinr_sm : IsCornerSmoothMap M₂ M Sum.inr := ⟨continuous_inr, fun φ₁ h₁ _ hθ => by
    rcases hθ with ⟨φ₂, h₂, rfl⟩ | ⟨φ₂, h₂, rfl⟩
    · refine ⟨0, fun _ ⟨u, hu, _⟩ => ?_, fun u hu => ?_⟩ <;>
        (rcases hu.2.1 with ⟨_, hp⟩; cases hp)
    · obtain ⟨g, hg, heq⟩ := (M₂.compat φ₁ h₁ φ₂ h₂).1
      exact ⟨g, isCornerSmoothOn_mono hg (image_mono fun u hu => ⟨hu.1, hu.2.2⟩),
        fun u hu => heq u ⟨hu.1, hu.2.2⟩⟩⟩
  congr 1
  · refine Finset.sum_congr rfl fun C _ => ?_
    have hCr := (finite_connectedComponents_corner M₁).mem_toFinset.mp C.2
    have hoC : IsOpen C.1 := by obtain ⟨p, hp⟩ := hCr; rw [← hp]; exact isOpen_connectedComponent
    have hoE : IsOpen (Sum.inl '' C.1 : Set M.Carrier) := isOpenMap_inl _ hoC
    let invL : (Sum.inl '' C.1 : Set M.Carrier) → C.1 := fun z => match z with
      | ⟨Sum.inl p, hz⟩ => ⟨p, by rcases hz with ⟨_, hp', h⟩; cases h; exact hp'⟩
      | ⟨Sum.inr _, hz⟩ => False.elim (by rcases hz with ⟨_, _, h⟩; cases h)
    refine congr_arg (Finsupp.single · (1 : ZMod 2)) (Quot.sound (chainGenIso_symm ⟨{
      toFun := fun x => ⟨Sum.inl x.1, x.1, x.2, rfl⟩
      invFun := invL
      left_inv := fun _ => rfl
      right_inv := fun z => match z with | ⟨Sum.inl _, _⟩ => rfl | ⟨Sum.inr _, hz⟩ => False.elim (by rcases hz with ⟨_, _, h⟩; cases h)
      smooth_to := isCornerSmoothMap_codRestrict hoE
        (isCornerSmoothMap_comp hinl_sm (isCornerSmoothMap_subtypeVal M₁ C.1 hoC))
        (fun x => ⟨x.1, x.2, rfl⟩)
      smooth_inv := isCornerSmoothMap_codRestrict (M₁ := cornerOpenSub M (Sum.inl '' C.1) hoE) (M₂ := M₁) hoC ⟨by
        rw [continuous_def]; intro U hU
        have hpre : (fun z : (Sum.inl '' C.1 : Set M.Carrier) => (invL z).1) ⁻¹' U =
            Subtype.val ⁻¹' (Sum.inl '' U) := by
          ext ⟨p | q, hz⟩
          · exact ⟨fun hp => ⟨p, hp, rfl⟩, fun ⟨_, hp, he⟩ => Sum.inl.inj he ▸ hp⟩
          · exact False.elim (by rcases hz with ⟨_, _, h⟩; cases h)
        have hopU : @IsOpen (Sum.inl '' C.1 : Set M.Carrier) (@instTopologicalSpaceSubtype M.Carrier _ M.top) (Subtype.val ⁻¹' (Sum.inl '' U)) := @IsOpen.preimage _ _ (@instTopologicalSpaceSubtype M.Carrier _ M.top) M.top _ continuous_subtype_val _ (isOpenMap_inl U hU)
        exact hpre.symm ▸ hopU,
        by
          rintro _ ⟨hne, _, ⟨φ₁, h₁, rfl⟩ | ⟨φ₁, h₁, rfl⟩, rfl⟩ φ₂ h₂
          · obtain ⟨g, hg, heq⟩ := (M₁.compat φ₁ h₁ φ₂ h₂).1
            exact ⟨g, isCornerSmoothOn_mono hg (image_mono fun u hu => by
                have hs := openSubChart_symm_coe hoE hne (sumInlChart φ₁) hu.1.2
                have h2 : (invL ((openSubChart hoE hne (sumInlChart φ₁)).symm u)).1 ∈ φ₂.source := hu.2
                have he : (invL ((openSubChart hoE hne (sumInlChart φ₁)).symm u)).1 = φ₁.symm u := by
                  generalize (openSubChart hoE hne (sumInlChart φ₁)).symm u = z at hs
                  rcases z with ⟨p | q, hz⟩
                  · exact Sum.inl.inj hs
                  · cases hs
                exact ⟨(by simpa [sumInlChart] using hu.1.1), show φ₁.symm u ∈ φ₂.source from he ▸ h2⟩),
              fun u hu => by
                have hs := openSubChart_symm_coe hoE hne (sumInlChart φ₁) hu.1.2
                have he : (invL ((openSubChart hoE hne (sumInlChart φ₁)).symm u)).1 = φ₁.symm u := by
                  generalize (openSubChart hoE hne (sumInlChart φ₁)).symm u = z at hs
                  rcases z with ⟨p | q, hz⟩
                  · exact Sum.inl.inj hs
                  · cases hs
                have h2 : (invL ((openSubChart hoE hne (sumInlChart φ₁)).symm u)).1 ∈ φ₂.source := hu.2
                exact (heq u ⟨(by simpa [sumInlChart] using hu.1.1), show φ₁.symm u ∈ φ₂.source from he ▸ h2⟩).trans (congr_arg (fun q => (φ₂ q).1) he.symm)⟩
          · refine ⟨0, fun _ ⟨u, hu, _⟩ => ?_, fun u hu => ?_⟩ <;>
              (rcases hu.1.2 with ⟨_, _, h⟩; cases h)⟩ (fun z => (invL z).2)
    }, fun _ => rfl⟩))
  · refine Finset.sum_congr rfl fun D _ => ?_
    have hDr := (finite_connectedComponents_corner M₂).mem_toFinset.mp D.2
    have hoD : IsOpen D.1 := by obtain ⟨q, hq⟩ := hDr; rw [← hq]; exact isOpen_connectedComponent
    have hoE : IsOpen (Sum.inr '' D.1 : Set M.Carrier) := isOpenMap_inr _ hoD
    let invR : (Sum.inr '' D.1 : Set M.Carrier) → D.1 := fun z => match z with
      | ⟨Sum.inr q, hz⟩ => ⟨q, by rcases hz with ⟨_, hq', h⟩; cases h; exact hq'⟩
      | ⟨Sum.inl _, hz⟩ => False.elim (by rcases hz with ⟨_, _, h⟩; cases h)
    refine congr_arg (Finsupp.single · (1 : ZMod 2)) (Quot.sound (chainGenIso_symm ⟨{
      toFun := fun y => ⟨Sum.inr y.1, y.1, y.2, rfl⟩
      invFun := invR
      left_inv := fun _ => rfl
      right_inv := fun z => match z with | ⟨Sum.inl _, hz⟩ => False.elim (by rcases hz with ⟨_, _, h⟩; cases h) | ⟨Sum.inr _, _⟩ => rfl
      smooth_to := isCornerSmoothMap_codRestrict hoE
        (isCornerSmoothMap_comp hinr_sm (isCornerSmoothMap_subtypeVal M₂ D.1 hoD))
        (fun y => ⟨y.1, y.2, rfl⟩)
      smooth_inv := isCornerSmoothMap_codRestrict (M₁ := cornerOpenSub M (Sum.inr '' D.1) hoE) (M₂ := M₂) hoD ⟨by
        rw [continuous_def]; intro U hU
        have hpre : (fun z : (Sum.inr '' D.1 : Set M.Carrier) => (invR z).1) ⁻¹' U =
            Subtype.val ⁻¹' (Sum.inr '' U) := by
          ext ⟨p | q, hz⟩
          · exact False.elim (by rcases hz with ⟨_, _, h⟩; cases h)
          · exact ⟨fun hq => ⟨q, hq, rfl⟩, fun ⟨_, hq, he⟩ => Sum.inr.inj he ▸ hq⟩
        have hopU : @IsOpen (Sum.inr '' D.1 : Set M.Carrier) (@instTopologicalSpaceSubtype M.Carrier _ M.top) (Subtype.val ⁻¹' (Sum.inr '' U)) := @IsOpen.preimage _ _ (@instTopologicalSpaceSubtype M.Carrier _ M.top) M.top _ continuous_subtype_val _ (isOpenMap_inr U hU)
        exact hpre.symm ▸ hopU,
        by
          rintro _ ⟨hne, _, ⟨φ₁, h₁, rfl⟩ | ⟨φ₁, h₁, rfl⟩, rfl⟩ φ₂ h₂
          · refine ⟨0, fun _ ⟨u, hu, _⟩ => ?_, fun u hu => ?_⟩ <;>
              (rcases hu.1.2 with ⟨_, _, h⟩; cases h)
          · obtain ⟨g, hg, heq⟩ := (M₂.compat φ₁ h₁ φ₂ h₂).1
            exact ⟨g, isCornerSmoothOn_mono hg (image_mono fun u hu => by
                have hs := openSubChart_symm_coe hoE hne (sumInrChart φ₁) hu.1.2
                have h2 : (invR ((openSubChart hoE hne (sumInrChart φ₁)).symm u)).1 ∈ φ₂.source := hu.2
                have he : (invR ((openSubChart hoE hne (sumInrChart φ₁)).symm u)).1 = φ₁.symm u := by
                  generalize (openSubChart hoE hne (sumInrChart φ₁)).symm u = z at hs
                  rcases z with ⟨p | q, hz⟩
                  · cases hs
                  · exact Sum.inr.inj hs
                exact ⟨(by simpa [sumInrChart] using hu.1.1), show φ₁.symm u ∈ φ₂.source from he ▸ h2⟩),
              fun u hu => by
                have hs := openSubChart_symm_coe hoE hne (sumInrChart φ₁) hu.1.2
                have he : (invR ((openSubChart hoE hne (sumInrChart φ₁)).symm u)).1 = φ₁.symm u := by
                  generalize (openSubChart hoE hne (sumInrChart φ₁)).symm u = z at hs
                  rcases z with ⟨p | q, hz⟩
                  · cases hs
                  · exact Sum.inr.inj hs
                have h2 : (invR ((openSubChart hoE hne (sumInrChart φ₁)).symm u)).1 ∈ φ₂.source := hu.2
                exact (heq u ⟨(by simpa [sumInrChart] using hu.1.1), show φ₁.symm u ∈ φ₂.source from he ▸ h2⟩).trans (congr_arg (fun q => (φ₂ q).1) he.symm)⟩⟩ (fun z => (invR z).2)
    }, fun _ => rfl⟩))

/-! #### Free Boundary Operator `stdBdyFree` and `IsBoundaryFreeOp` -/

noncomputable def stdBdyGen {k : ℕ} {X : SmoothManifold} (s : ChainGen (k + 1) X) :
    FreeGC k X :=
  have := s.compact_dom
  have : CompactSpace (bdyManifold s.dom).Carrier := compactSpace_bdy s.dom
  compSum (bdyManifold s.dom) (s.map ∘ bdyProj s.dom)
    (isSmoothFromCorner_precomp s.smooth_map (isCornerSmoothMap_bdyProj s.dom))

lemma stdBdyGen_congr {k : ℕ} {X : SmoothManifold} {s₁ s₂ : ChainGen (k + 1) X}
    (h : ChainGenIso s₁ s₂) : stdBdyGen s₁ = stdBdyGen s₂ := by
  obtain ⟨e, he⟩ := h
  have := s₁.compact_dom; have := s₂.compact_dom
  have : CompactSpace (bdyManifold s₁.dom).Carrier := compactSpace_bdy s₁.dom; have : CompactSpace (bdyManifold s₂.dom).Carrier := compactSpace_bdy s₂.dom
  exact compSum_eq_of_diffeo _ _ (bdyDiffeo e) fun z => by
    exact (congr_arg s₂.map (bdyProj_bdyDiffeoFun e z)).trans (he _)

noncomputable def stdBdyFree (k : ℕ) (X : SmoothManifold) :
    FreeGC (k + 1) X →ₗ[ZMod 2] FreeGC k X :=
  Finsupp.linearCombination (ZMod 2) (Quot.lift stdBdyGen fun _ _ => stdBdyGen_congr)

lemma stdBdyFree_single {k : ℕ} {X : SmoothManifold} (s : ChainGen (k + 1) X) :
    stdBdyFree k X (singleGen s) = stdBdyGen s := by
  simp [stdBdyFree, singleGen]

lemma isBoundaryFreeOp_std : IsBoundaryFreeOp stdBdyFree := by
  intro k X s
  have := s.compact_dom
  have : CompactSpace (bdyManifold s.dom).Carrier := compactSpace_bdy s.dom
  have := locallyConnected_corner (bdyManifold s.dom)
  let F := (finite_connectedComponents_corner (bdyManifold s.dom)).toFinset
  let e : Fin F.card ≃ F := F.equivFin.symm
  have hsm : IsSmoothFromCorner (bdyManifold s.dom) X (s.map ∘ bdyProj s.dom) :=
    isSmoothFromCorner_precomp s.smooth_map (isCornerSmoothMap_bdyProj s.dom)
  let C : Fin F.card → ChainGen k X := fun r =>
    compGen (bdyManifold s.dom) (s.map ∘ bdyProj s.dom) hsm (e r).1
      ((finite_connectedComponents_corner (bdyManifold s.dom)).mem_toFinset.mp (e r).2)
  let ι : ∀ r : Fin F.card, (C r).dom.Carrier → BoundaryBranch s.dom :=
    fun _ x => Quotient.out x.1
  refine ⟨F.card, C, ι, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro r x
    change s.map (bdyProj s.dom x.1) = s.map (Quotient.out x.1).1.1
    exact congr_arg s.map (congr_arg (bdyProj s.dom) (Quotient.out_eq x.1)).symm
  · intro r₁ r₂ x₁ x₂ hsame
    have hzx : x₁.1 = x₂.1 := by
      rw [← Quotient.out_eq x₁.1, ← Quotient.out_eq x₂.1]; exact Quotient.sound hsame
    obtain ⟨z₁, hz₁⟩ := (finite_connectedComponents_corner _).mem_toFinset.mp (e r₁).2
    obtain ⟨z₂, hz₂⟩ := (finite_connectedComponents_corner _).mem_toFinset.mp (e r₂).2
    have h1 : x₁.1 ∈ connectedComponent z₁ := hz₁.symm.subset x₁.2
    have h2 : x₁.1 ∈ connectedComponent z₂ := hz₂.symm.subset (hzx ▸ x₂.2)
    have hr : r₁ = r₂ := e.injective (Subtype.ext
      (by rw [← hz₁, ← hz₂, connectedComponent_eq h1, connectedComponent_eq h2]))
    subst hr; exact ⟨rfl, Subtype.ext hzx⟩
  · intro t
    let z : BdyCarrier s.dom := Quotient.mk (bdySetoid s.dom) t
    have hzF : connectedComponent z ∈ F :=
      (finite_connectedComponents_corner _).mem_toFinset.mpr ⟨z, rfl⟩
    let r := e.symm ⟨connectedComponent z, hzF⟩
    exact ⟨r, ⟨z, by change z ∈ (e r).1; rw [e.apply_symm_apply]; exact mem_connectedComponent⟩, Quotient.exact (Quotient.out_eq z)⟩
  · intro r x
    let t := ι r x
    have ht_eq : bdyMk t.1.1 t.1.2.1 t.1.2.2 t.2.1 t.2.2.1 t.2.2.2 = x.1 := Quotient.out_eq x.1
    have ho : IsOpen (e r).1 := by
      obtain ⟨z, hz⟩ := (finite_connectedComponents_corner _).mem_toFinset.mp (e r).2
      exact hz ▸ isOpen_connectedComponent
    let θ := bdyChart t.1.2.1 t.2.1 t.1.2.2 x.1
    refine ⟨openSubChart ho ⟨x⟩ θ, ⟨⟨x⟩, θ, ⟨t.1.2.1, t.2.1, t.1.2.2, x.1, rfl⟩, rfl⟩,
      ⟨trivial, t.1.1, t.2.2.1, t.2.2.2, ht_eq.symm⟩, ?_, ?_⟩
    · rintro y ⟨_, q, hq, h0, hyq⟩
      refine ⟨q, hq, h0, Quotient.exact ((Quotient.out_eq y.1).trans hyq), ?_⟩
      change (bdyChartFun t.1.2.1 t.2.1 t.1.2.2 y.1).1 = _
      rw [hyq, bdyChartFun_mk]; rfl
    · intro q hq h0 hut
      let u : Quadrant k := bdyFaceProj t.1.2.2 (t.1.2.1 q)
      obtain ⟨_, hyr⟩ := hut u rfl
      let z := bdyChartInv t.1.2.1 t.2.1 t.1.2.2 x.1 u
      have hzq : z = bdyMk q t.1.2.1 t.1.2.2 t.2.1 hq h0 := by
        have := bdyChart_left_inv t.2.1 t.1.2.2 x.1 ⟨q, hq, h0, rfl⟩
        rwa [bdyChartFun_mk] at this
      exact ⟨⟨z, hyr⟩, ⟨trivial, q, hq, h0, hzq⟩,
        Quotient.exact ((Quotient.out_eq z).trans hzq)⟩
  · rw [stdBdyFree_single]; exact (Fintype.sum_equiv e _ _ fun _ => rfl).symm
/-! #### Corner-Swap Fixed-Point-Free Involution on `∂(∂M)` (`∂² = 0`) -/

noncomputable def corner2Idx {k : ℕ} (i j : Fin (k + 2)) (hne : i ≠ j) : Fin (k + 1) :=
  (Fin.exists_succAbove_eq hne.symm).choose

lemma succAbove_corner2Idx {k : ℕ} (i j : Fin (k + 2)) (hne : i ≠ j) :
    i.succAbove (corner2Idx i j hne) = j :=
  (Fin.exists_succAbove_eq hne.symm).choose_spec

lemma insertNth_insertNth_comm {k : ℕ} (i j : Fin (k + 2)) (hne : i ≠ j) (u : Fin k → ℝ) :
    Fin.insertNth (α := fun _ => ℝ) i (0 : ℝ) ((corner2Idx i j hne).insertNth (0 : ℝ) u) =
      j.insertNth (0 : ℝ) ((corner2Idx j i hne.symm).insertNth (0 : ℝ) u) := by
  have hrange : ∀ (a b : Fin (k + 2)) (hab : a ≠ b),
      Set.range (fun r : Fin k => a.succAbove ((corner2Idx a b hab).succAbove r)) =
        ({a, b} : Set (Fin (k + 2)))ᶜ := fun a b hab => by
    ext s; simp only [mem_range, mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or]
    constructor
    · rintro ⟨r, rfl⟩
      exact ⟨Fin.succAbove_ne a _, fun h => Fin.succAbove_ne (corner2Idx a b hab) r
        (Fin.succAbove_right_injective (h.trans (succAbove_corner2Idx a b hab).symm))⟩
    · rintro ⟨hsa, hsb⟩
      obtain ⟨t, rfl⟩ := Fin.exists_succAbove_eq hsa
      obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq
        (fun h : t = corner2Idx a b hab => hsb (h ▸ succAbove_corner2Idx a b hab))
      exact ⟨r, rfl⟩
  have hfun : (fun r : Fin k => i.succAbove ((corner2Idx i j hne).succAbove r)) =
      fun r : Fin k => j.succAbove ((corner2Idx j i hne.symm).succAbove r) :=
    (StrictMono.range_inj
      ((Fin.strictMono_succAbove i).comp (Fin.strictMono_succAbove _))
      ((Fin.strictMono_succAbove j).comp (Fin.strictMono_succAbove _))).mp
      ((hrange i j hne).trans (by rw [Set.pair_comm]; exact (hrange j i hne.symm).symm))
  ext s
  by_cases hsi : s = i
  · subst hsi; simp only [Fin.insertNth_apply_same]
    have heq := Fin.insertNth_apply_succAbove (α := fun _ => ℝ) j (0 : ℝ)
      (Fin.insertNth (α := fun _ => ℝ) (corner2Idx j s hne.symm) 0 u) (corner2Idx j s hne.symm)
    rw [succAbove_corner2Idx, Fin.insertNth_apply_same] at heq; exact heq.symm
  · by_cases hsj : s = j
    · subst hsj; simp only [Fin.insertNth_apply_same]
      have heq := Fin.insertNth_apply_succAbove (α := fun _ => ℝ) i (0 : ℝ)
        (Fin.insertNth (α := fun _ => ℝ) (corner2Idx i s hne) 0 u) (corner2Idx i s hne)
      rw [succAbove_corner2Idx, Fin.insertNth_apply_same] at heq; exact heq
    · have hs : s ∈ Set.range (fun r : Fin k => i.succAbove ((corner2Idx i j hne).succAbove r)) := by
        rw [hrange]; simp [hsi, hsj]
      obtain ⟨r, hr⟩ := hs
      have hr' : j.succAbove ((corner2Idx j i hne.symm).succAbove r) = s :=
        (congr_fun hfun r).symm.trans hr
      conv_lhs => rw [← hr]; simp only [Fin.insertNth_apply_succAbove]
      conv_rhs => rw [← hr']; simp only [Fin.insertNth_apply_succAbove]

structure Corner2Rep {k : ℕ} (M : CornerManifold (k + 2)) where
  p : M.Carrier
  φ : OpenPartialHomeomorph M.Carrier (Quadrant (k + 2))
  i : Fin (k + 2)
  j : Fin (k + 2)
  hφ : φ ∈ M.atlas
  hp : p ∈ φ.source
  hne : i ≠ j
  hi : (φ p).1 i = 0
  hj : (φ p).1 j = 0

def Corner2Rep.swap {k : ℕ} {M : CornerManifold (k + 2)} (r : Corner2Rep M) : Corner2Rep M :=
  ⟨r.p, r.φ, r.j, r.i, r.hφ, r.hp, r.hne.symm, r.hj, r.hi⟩

noncomputable def corner2ToBdy2 {k : ℕ} {M : CornerManifold (k + 2)}
    (r : Corner2Rep M) : BdyCarrier (bdyManifold M) :=
  let z : BdyCarrier M := bdyMk r.p r.φ r.i r.hφ r.hp r.hi
  bdyMk z (bdyChart r.φ r.hφ r.i z) (corner2Idx r.i r.j r.hne)
    ⟨r.φ, r.hφ, r.i, z, rfl⟩ ⟨r.p, r.hp, r.hi, rfl⟩
    (by change (bdyChartFun r.φ r.hφ r.i z).1 (corner2Idx r.i r.j r.hne) = 0
        rw [bdyChartFun_mk]
        change (r.φ r.p).1 (r.i.succAbove (corner2Idx r.i r.j r.hne)) = 0
        rw [succAbove_corner2Idx]; exact r.hj)

lemma corner2ToBdy2_eq_iff {k : ℕ} {M : CornerManifold (k + 2)} (r₁ r₂ : Corner2Rep M) :
    corner2ToBdy2 r₁ = corner2ToBdy2 r₂ ↔
      SameBoundaryBranch ⟨(r₁.p, r₁.φ, r₁.i), r₁.hφ, r₁.hp, r₁.hi⟩
        ⟨(r₂.p, r₂.φ, r₂.i), r₂.hφ, r₂.hp, r₂.hi⟩ ∧
      SameBoundaryBranch ⟨(r₁.p, r₁.φ, r₁.j), r₁.hφ, r₁.hp, r₁.hj⟩
        ⟨(r₂.p, r₂.φ, r₂.j), r₂.hφ, r₂.hp, r₂.hj⟩ := by
  constructor
  · intro heq
    obtain ⟨hz, W, hW, hzW, _, hWiff⟩ := Quotient.exact heq
    have hs₁ : SameBoundaryBranch ⟨(r₁.p, r₁.φ, r₁.i), r₁.hφ, r₁.hp, r₁.hi⟩
        ⟨(r₂.p, r₂.φ, r₂.i), r₂.hφ, r₂.hp, r₂.hi⟩ := Quotient.exact hz
    refine ⟨hs₁, ?_⟩
    obtain ⟨hp, U₁, hU₁, hpU₁, hU₁sub, hU₁iff⟩ := hs₁
    obtain ⟨j₂', _, U₂, hU₂, hpU₂, hU₂sub, hU₂iff⟩ :=
      chart_facet_perm M r₁.hφ r₂.hφ r₁.hp (by have hp' : r₁.p = r₂.p := hp; exact hp' ▸ r₂.hp) r₁.hj
    suffices hjj : j₂' = r₂.j by subst hjj; exact ⟨hp, U₂, hU₂, hpU₂, hU₂sub, hU₂iff⟩
    have hback_all : ∀ᶠ q in nhds r₁.p, (r₁.φ q).1 r₁.i = 0 → (r₁.φ q).1 r₁.j = 0 →
        (∀ a, a ≠ r₁.i → a ≠ r₁.j → (r₁.φ q).1 a ≠ 0) →
        (r₂.φ q).1 r₂.j = 0 → j₂' = r₂.j := by
      by_cases hjj : j₂' = r₂.j
      · exact Eventually.of_forall fun _ _ _ _ _ => hjj
      · by_cases hs0 : (r₂.φ r₁.p).1 r₂.j = 0
        · obtain ⟨a, _, U₃, hU₃, hpU₃, _, hU₃iff⟩ :=
            chart_facet_perm M r₂.hφ r₁.hφ (by have hp' : r₁.p = r₂.p := hp; exact hp' ▸ r₂.hp) r₁.hp hs0
          have hai : a ≠ r₁.i := fun ha => r₂.hne.symm <| by
            subst ha
            exact same_chart_facet_eq M (by have hp' : r₁.p = r₂.p := hp; exact hp' ▸ r₂.hp) hs0 (hU₃.inter hU₁) ⟨hpU₃, hpU₁⟩
              fun q hq => (hU₃iff q hq.1).trans (hU₁iff q hq.2)
          have haj : a ≠ r₁.j := fun ha => (Ne.symm hjj) <| by
            subst ha
            exact same_chart_facet_eq M (by have hp' : r₁.p = r₂.p := hp; exact hp' ▸ r₂.hp) hs0 (hU₃.inter hU₂) ⟨hpU₃, hpU₂⟩
              fun q hq => (hU₃iff q hq.1).trans (hU₂iff q hq.2)
          filter_upwards [hU₃.mem_nhds hpU₃] with q hq _ _ hall hrj
          exact absurd ((hU₃iff q hq).mp hrj) (hall a hai haj)
        · have hc : ContinuousAt (fun q => (r₂.φ q).1 r₂.j) r₁.p :=
            ((continuous_apply r₂.j).comp continuous_subtype_val).continuousAt.comp
              (r₂.φ.continuousAt (by have hp' : r₁.p = r₂.p := hp; exact hp' ▸ r₂.hp))
          filter_upwards [hc.eventually_ne hs0] with q hq _ _ _ hrj using absurd hrj hq
    obtain ⟨U₄, hU₄sub, hU₄open, hpU₄⟩ := mem_nhds_iff.mp hback_all
    let u₀ : Quadrant (k + 1) := bdyFaceProj r₁.i (r₁.φ r₁.p)
    have hu₀ : u₀ ∈ bdyChartTgt r₁.φ r₁.i := by
      change bdyFaceEmb r₁.i u₀ ∈ r₁.φ.target
      rw [bdyFaceEmb_proj r₁.i r₁.hi]; exact r₁.φ.map_source r₁.hp
    have hsym₀ : r₁.φ.symm (bdyFaceEmb r₁.i u₀) = r₁.p := by
      rw [bdyFaceEmb_proj r₁.i r₁.hi]; exact r₁.φ.left_inv r₁.hp
    have hpt₀ : bdyPtOf r₁.φ r₁.hφ r₁.i u₀ hu₀ = bdyMk r₁.p r₁.φ r₁.i r₁.hφ r₁.hp r₁.hi :=
      Quotient.sound ⟨hsym₀, r₁.φ.source, r₁.φ.open_source, by dsimp only; rw [hsym₀]; exact r₁.hp,
        fun _ h => ⟨h, h⟩, fun _ _ => Iff.rfl⟩
    let O : Set (Quadrant (k + 1)) :=
      {u | ∃ hu : u ∈ bdyChartTgt r₁.φ r₁.i, bdyPtOf r₁.φ r₁.hφ r₁.i u hu ∈ W} ∩
      bdyFaceEmb r₁.i ⁻¹' (r₁.φ.target ∩ r₁.φ.symm ⁻¹' ((U₁ ∩ U₂) ∩ U₄))
    have hO : IsOpen O := (hW r₁.φ r₁.hφ r₁.i).inter
      ((r₁.φ.symm.isOpen_inter_preimage ((hU₁.inter hU₂).inter hU₄open)).preimage
        (continuous_bdyFaceEmb r₁.i))
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hO u₀
      ⟨⟨hu₀, hpt₀.symm ▸ hzW⟩, hu₀, by simp [hsym₀, hpU₁, hpU₂, hpU₄]⟩
    let j₁' := corner2Idx r₁.i r₁.j r₁.hne
    let u : Quadrant (k + 1) := ⟨fun t => if t = j₁' then 0 else u₀.1 t + ε / 2, fun t => by
      by_cases ht : t = j₁'
      · dsimp only; rw [if_pos ht]
      · dsimp only; rw [if_neg ht]; have h0t : 0 ≤ u₀.1 t := u₀.2 t; linarith⟩
    have hu₀j : u₀.1 j₁' = 0 := by
      change (r₁.φ r₁.p).1 (r₁.i.succAbove j₁') = 0; rw [succAbove_corner2Idx]; exact r₁.hj
    have huB : u ∈ Metric.ball u₀ ε := by
      rw [Metric.mem_ball, Subtype.dist_eq, dist_pi_lt_iff hε]; intro t
      by_cases ht : t = j₁'
      · subst ht; simp [u, hu₀j, hε]
      · dsimp only [u]; rw [if_neg ht, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hε)]; exact half_lt_self hε
    obtain ⟨⟨huT, hz'W⟩, _, ⟨hqU1, _⟩, hqU4⟩ := hball huB
    let q := r₁.φ.symm (bdyFaceEmb r₁.i u)
    have hφq : r₁.φ q = bdyFaceEmb r₁.i u := r₁.φ.right_inv huT
    have hqi : (r₁.φ q).1 r₁.i = 0 := by rw [hφq]; exact Fin.insertNth_apply_same (α := fun _ => ℝ) r₁.i 0 u.1
    have hqj : (r₁.φ q).1 r₁.j = 0 := by
      rw [hφq, ← succAbove_corner2Idx r₁.i r₁.j r₁.hne]
      change (Fin.insertNth (α := fun _ => ℝ) r₁.i 0 u.1) (r₁.i.succAbove j₁') = 0; simp [u]
    have hqall : ∀ a, a ≠ r₁.i → a ≠ r₁.j → (r₁.φ q).1 a ≠ 0 := fun a hai haj => by
      obtain ⟨t, rfl⟩ := Fin.exists_succAbove_eq hai
      have htj : t ≠ j₁' := fun h => haj (h ▸ succAbove_corner2Idx r₁.i r₁.j r₁.hne)
      rw [hφq]; change (Fin.insertNth (α := fun _ => ℝ) r₁.i 0 u.1) (r₁.i.succAbove t) ≠ 0
      simp only [Fin.insertNth_apply_succAbove, u, if_neg htj]; linarith [u₀.2 t]
    have hz_eq2 : bdyPtOf r₁.φ r₁.hφ r₁.i u huT =
        bdyMk q r₂.φ r₂.i r₂.hφ (hU₁sub hqU1).2 ((hU₁iff q hqU1).mp hqi) :=
      Quotient.sound ⟨rfl, U₁, hU₁, hqU1, hU₁sub, hU₁iff⟩
    have hlhs : (bdyChartFun r₁.φ r₁.hφ r₁.i (bdyPtOf r₁.φ r₁.hφ r₁.i u huT)).1 j₁' = 0 := by
      rw [bdyPtOf, bdyChartFun_mk]; change (r₁.φ q).1 (r₁.i.succAbove j₁') = 0
      rwa [succAbove_corner2Idx]
    have hrhs : (bdyChartFun r₂.φ r₂.hφ r₂.i (bdyPtOf r₁.φ r₁.hφ r₁.i u huT)).1
        (corner2Idx r₂.i r₂.j r₂.hne) = 0 := (hWiff _ hz'W).mp hlhs
    rw [hz_eq2, bdyChartFun_mk] at hrhs
    change (r₂.φ q).1 (r₂.i.succAbove (corner2Idx r₂.i r₂.j r₂.hne)) = 0 at hrhs
    rw [succAbove_corner2Idx] at hrhs
    exact hU₄sub hqU4 hqi hqj hqall hrhs
  · rintro ⟨⟨hp, U₁, hU₁, hpU₁, hsub₁, hiff₁⟩, ⟨_, U₂, hU₂, hpU₂, _, hiff₂⟩⟩
    have hz : bdyMk r₁.p r₁.φ r₁.i r₁.hφ r₁.hp r₁.hi =
        bdyMk r₂.p r₂.φ r₂.i r₂.hφ r₂.hp r₂.hi :=
      Quotient.sound ⟨hp, U₁, hU₁, hpU₁, hsub₁, hiff₁⟩
    let W : Set (BdyCarrier M) :=
      bdyChartSrc r₁.φ r₁.hφ r₁.i ∩ bdyChartSrc r₂.φ r₂.hφ r₂.i ∩ bdyProj M ⁻¹' (U₁ ∩ U₂)
    refine Quotient.sound ⟨hz, W,
      ((isOpen_bdyChartSrc r₁.φ r₁.hφ r₁.i).inter (isOpen_bdyChartSrc r₂.φ r₂.hφ r₂.i)).inter
        ((hU₁.inter hU₂).preimage (continuous_bdyProj M)),
      ⟨⟨⟨r₁.p, r₁.hp, r₁.hi, rfl⟩, ⟨r₂.p, r₂.hp, r₂.hi, hz⟩⟩, hpU₁, hpU₂⟩,
      fun _ hw => ⟨hw.1.1, hw.1.2⟩, ?_⟩
    rintro _ ⟨⟨⟨q₁, hq₁, h0₁, rfl⟩, ⟨q₂, hq₂, h0₂, hze⟩⟩, _, hqU₂⟩
    cases (Quotient.exact hze).1
    change (bdyChartFun r₁.φ r₁.hφ r₁.i (bdyMk q₁ r₁.φ r₁.i r₁.hφ hq₁ h0₁)).1 _ = 0 ↔
      (bdyChartFun r₂.φ r₂.hφ r₂.i (bdyMk q₁ r₁.φ r₁.i r₁.hφ hq₁ h0₁)).1 _ = 0
    rw [bdyChartFun_mk, hze, bdyChartFun_mk]
    change (r₁.φ q₁).1 (r₁.i.succAbove _) = 0 ↔ (r₂.φ q₁).1 (r₂.i.succAbove _) = 0
    rw [succAbove_corner2Idx, succAbove_corner2Idx]; exact hiff₂ q₁ hqU₂

lemma corner2_surj {k : ℕ} {M : CornerManifold (k + 2)} (w : BdyCarrier (bdyManifold M)) :
    ∃ r : Corner2Rep M, corner2ToBdy2 r = w :=
  Quotient.inductionOn w fun t => by
    rcases t with ⟨⟨z, θ, a⟩, hθ, hz, ha0⟩
    obtain ⟨φ, hφ, i, z₀, hθe⟩ := hθ
    have hθe' : θ = bdyChart φ hφ i z₀ := hθe
    have hz' : z ∈ bdyChartSrc φ hφ i := by rw [hθe'] at hz; exact hz
    obtain ⟨p, hp, hi, rfl⟩ := hz'
    have ha0' : ((bdyChart φ hφ i z₀) (bdyMk p φ i hφ hp hi)).1 a = 0 := by rw [← hθe']; exact ha0
    have hj0 : (φ p).1 (i.succAbove a) = 0 := by
      change (bdyChartFun φ hφ i (bdyMk p φ i hφ hp hi)).1 a = 0 at ha0'
      rw [bdyChartFun_mk hφ i hp hi] at ha0'; exact ha0'
    have hne : i ≠ i.succAbove a := (Fin.succAbove_ne i a).symm
    have ha_eq : corner2Idx i (i.succAbove a) hne = a :=
      Fin.succAbove_right_injective (succAbove_corner2Idx i (i.succAbove a) hne)
    refine ⟨⟨p, φ, i, i.succAbove a, hφ, hp, hne, hi, hj0⟩,
      Quotient.sound ⟨rfl, bdyChartSrc φ hφ i, isOpen_bdyChartSrc φ hφ i,
        ⟨p, hp, hi, rfl⟩, fun _ h => ⟨h, by dsimp only; rwa [hθe']⟩, fun w _ => ?_⟩⟩
    dsimp only; rw [hθe']
    change (bdyChartFun φ hφ i w).1 (corner2Idx i (i.succAbove a) hne) = 0 ↔
      (bdyChartFun φ hφ i w).1 a = 0
    rw [ha_eq]

noncomputable def bdy2SwapFun {k : ℕ} (M : CornerManifold (k + 2))
    (w : BdyCarrier (bdyManifold M)) : BdyCarrier (bdyManifold M) :=
  corner2ToBdy2 (corner2_surj w).choose.swap

lemma bdy2SwapFun_apply {k : ℕ} {M : CornerManifold (k + 2)} (r : Corner2Rep M) :
    bdy2SwapFun M (corner2ToBdy2 r) = corner2ToBdy2 r.swap :=
  (corner2ToBdy2_eq_iff _ _).mpr
    (((corner2ToBdy2_eq_iff _ _).mp (corner2_surj (corner2ToBdy2 r)).choose_spec).symm)

lemma bdy2SwapFun_invol {k : ℕ} (M : CornerManifold (k + 2))
    (w : BdyCarrier (bdyManifold M)) : bdy2SwapFun M (bdy2SwapFun M w) = w := by
  obtain ⟨r, rfl⟩ := corner2_surj w; rw [bdy2SwapFun_apply, bdy2SwapFun_apply]; rfl

lemma bdy2SwapFun_free {k : ℕ} (M : CornerManifold (k + 2))
    (w : BdyCarrier (bdyManifold M)) : bdy2SwapFun M w ≠ w := by
  obtain ⟨r, rfl⟩ := corner2_surj w
  rw [bdy2SwapFun_apply, ne_eq, corner2ToBdy2_eq_iff]
  rintro ⟨⟨_, U, hU, hpU, _, hiff⟩, _⟩
  exact r.hne.symm (same_chart_facet_eq M r.hp r.hj hU hpU hiff)

lemma bdy2SwapFun_proj {k : ℕ} (M : CornerManifold (k + 2))
    (w : BdyCarrier (bdyManifold M)) :
    bdyProj M (bdyProj (bdyManifold M) (bdy2SwapFun M w)) =
      bdyProj M (bdyProj (bdyManifold M) w) := by
  obtain ⟨r, rfl⟩ := corner2_surj w; rw [bdy2SwapFun_apply]; rfl

lemma bdy2PtOf_eq_corner2 {k : ℕ} {M : CornerManifold (k + 2)}
    {φ : OpenPartialHomeomorph M.Carrier (Quadrant (k + 2))} (hφ : φ ∈ M.atlas)
    (i : Fin (k + 2)) (z₀ : BdyCarrier M) (a : Fin (k + 1)) (u : Quadrant k)
    (hu : u ∈ @bdyChartTgt k (bdyManifold M) (bdyChart φ hφ i z₀) a) :
    @bdyPtOf k (bdyManifold M) (bdyChart φ hφ i z₀) ⟨φ, hφ, i, z₀, rfl⟩ a u hu =
      corner2ToBdy2 ⟨φ.symm (bdyFaceEmb i (bdyFaceEmb a u)), φ, i, i.succAbove a,
        hφ, φ.map_target (show bdyFaceEmb i (bdyFaceEmb a u) ∈ φ.target from hu), (Fin.succAbove_ne i a).symm,
        by rw [φ.right_inv (show bdyFaceEmb i (bdyFaceEmb a u) ∈ φ.target from hu)]
           exact Fin.insertNth_apply_same (α := fun _ => ℝ) i 0 _,
        by rw [φ.right_inv (show bdyFaceEmb i (bdyFaceEmb a u) ∈ φ.target from hu)]
           change (Fin.insertNth (α := fun _ => ℝ) i 0 (Fin.insertNth (α := fun _ => ℝ) a 0 u.1)) (i.succAbove a) = 0; simp⟩ := by
  have hu' : bdyFaceEmb a u ∈ bdyChartTgt φ i := hu
  have ha_eq : corner2Idx i (i.succAbove a) (Fin.succAbove_ne i a).symm = a :=
    Fin.succAbove_right_injective (succAbove_corner2Idx i (i.succAbove a) _)
  refine Quotient.sound ⟨dif_pos hu', bdyChartSrc φ hφ i, isOpen_bdyChartSrc φ hφ i,
    bdyChartInv_mem hφ i z₀ hu', fun _ h => ⟨h, h⟩, fun _ _ => ?_⟩
  change (bdyChartFun φ hφ i _).1 a = 0 ↔
    (bdyChartFun φ hφ i _).1 (corner2Idx i (i.succAbove a) (Fin.succAbove_ne i a).symm) = 0
  rw [ha_eq]

noncomputable def bdy2Swap {k : ℕ} (M : CornerManifold (k + 2)) :
    CornerDiffeo (bdyManifold (bdyManifold M)) (bdyManifold (bdyManifold M)) := by
  have hsm : IsCornerSmoothMap (bdyManifold (bdyManifold M))
      (bdyManifold (bdyManifold M)) (bdy2SwapFun M) := by
    refine ⟨?_, ?_⟩
    · refine continuous_def.mpr fun S hS => ?_; rintro _ ⟨φ, hφ, i, z₀, rfl⟩ a
      let j := i.succAbove a
      have hne : i ≠ j := (Fin.succAbove_ne i a).symm
      have ha_eq : corner2Idx i j hne = a :=
        Fin.succAbove_right_injective (succAbove_corner2Idx i j hne)
      let a' := corner2Idx j i hne.symm
      have hemb : ∀ u : Quadrant k,
          bdyFaceEmb i (bdyFaceEmb a u) = bdyFaceEmb j (bdyFaceEmb a' u) :=
        fun u => Subtype.ext (by rw [← ha_eq]; exact insertNth_insertNth_comm i j hne u.1)
      have hswap_pt : ∀ (u : Quadrant k) (hu : u ∈ @bdyChartTgt k (bdyManifold M) (bdyChart φ hφ i z₀) a)
          (hu' : u ∈ @bdyChartTgt k (bdyManifold M) (bdyChart φ hφ j z₀) a'),
          bdy2SwapFun M (@bdyPtOf k (bdyManifold M) (bdyChart φ hφ i z₀) ⟨φ, hφ, i, z₀, rfl⟩ a u hu) =
            @bdyPtOf k (bdyManifold M) (bdyChart φ hφ j z₀) ⟨φ, hφ, j, z₀, rfl⟩ a' u hu' := fun u hu hu' => by
        rw [bdy2PtOf_eq_corner2 hφ i z₀ a u hu, bdy2SwapFun_apply,
          bdy2PtOf_eq_corner2 hφ j z₀ a' u hu', corner2ToBdy2_eq_iff]
        have hq : φ.symm (bdyFaceEmb i (bdyFaceEmb a u)) =
            φ.symm (bdyFaceEmb j (bdyFaceEmb a' u)) := congr_arg φ.symm (hemb u)
        have hja : j.succAbove a' = i := succAbove_corner2Idx j i hne.symm
        exact ⟨⟨hq, φ.source, φ.open_source, φ.map_target (show bdyFaceEmb i (bdyFaceEmb a u) ∈ φ.target from hu),
            fun _ h => ⟨h, h⟩, fun _ _ => Iff.rfl⟩,
          ⟨hq, φ.source, φ.open_source, φ.map_target (show bdyFaceEmb i (bdyFaceEmb a u) ∈ φ.target from hu),
            fun _ h => ⟨h, h⟩, fun q _ => by change (φ q).1 i = 0 ↔ (φ q).1 (j.succAbove a') = 0; rw [hja]⟩⟩
      convert hS (bdyChart φ hφ j z₀) ⟨φ, hφ, j, z₀, rfl⟩ a' using 1
      ext u; simp only [mem_ofPred_eq]
      have hT : u ∈ @bdyChartTgt k (bdyManifold M) (bdyChart φ hφ i z₀) a ↔
          u ∈ @bdyChartTgt k (bdyManifold M) (bdyChart φ hφ j z₀) a' := by
        change bdyFaceEmb i (bdyFaceEmb a u) ∈ φ.target ↔
          bdyFaceEmb j (bdyFaceEmb a' u) ∈ φ.target; rw [hemb u]
      exact ⟨fun ⟨hu, h⟩ => ⟨hT.mp hu, by rwa [← hswap_pt u hu (hT.mp hu)]⟩,
        fun ⟨hu', h⟩ => ⟨hT.mpr hu', by change bdy2SwapFun M _ ∈ S; rwa [hswap_pt u (hT.mpr hu') hu']⟩⟩
    · rintro _ ⟨_, ⟨φ₁, hφ₁, i₁, z₁, rfl⟩, a₁, w₁, rfl⟩
        _ ⟨_, ⟨φ₂, hφ₂, i₂, z₂, rfl⟩, a₂, w₂, rfl⟩
      obtain ⟨g, hg, heq⟩ := (M.compat φ₁ hφ₁ φ₂ hφ₂).1
      refine ⟨fun u => a₂.removeNth (i₂.removeNth (g (i₁.insertNth 0 (a₁.insertNth 0 u)))),
        ?_, fun u hu => ?_⟩
      · refine isCornerSmoothOn_comp
          (isCornerSmoothOn_of_contDiffOn isOpen_univ (subset_univ _)
            ((contDiff_removeNth a₂).comp (contDiff_removeNth i₂)).contDiffOn)
          (isCornerSmoothOn_comp hg
            (isCornerSmoothOn_of_contDiffOn isOpen_univ (subset_univ _)
              ((contDiff_insertNth_zero i₁).comp (contDiff_insertNth_zero a₁)).contDiffOn) ?_)
          (mapsTo_univ _ _)
        rintro _ ⟨u, hu, rfl⟩
        refine ⟨bdyFaceEmb i₁ (bdyFaceEmb a₁ u), ⟨hu.1, ?_⟩, rfl⟩
        obtain ⟨_, ⟨q₂, hq₂, _, rfl⟩, _, hmk⟩ := hu.2
        have hpr := congr_arg (fun w => bdyProj M (bdyProj (bdyManifold M) w)) hmk
        change bdyProj M (bdyProj (bdyManifold M) (bdy2SwapFun M
          (bdyChartInv (bdyChart φ₁ hφ₁ i₁ z₁) _ a₁ w₁ u))) = q₂ at hpr
        rw [bdy2SwapFun_proj, bdyChartInv_eq_ptOf (M := bdyManifold M) ⟨φ₁, hφ₁, i₁, z₁, rfl⟩ a₁ w₁ hu.1,
          bdy2PtOf_eq_corner2 hφ₁ i₁ z₁ a₁ u hu.1] at hpr
        change φ₁.symm (bdyFaceEmb i₁ (bdyFaceEmb a₁ u)) = q₂ at hpr
        show φ₁.symm (bdyFaceEmb i₁ (bdyFaceEmb a₁ u)) ∈ φ₂.source
        rw [hpr]; exact hq₂
      · obtain ⟨_, ⟨q₂, hq₂, h0₂, rfl⟩, h0₂', hmk⟩ := hu.2
        change bdy2SwapFun M (bdyChartInv (bdyChart φ₁ hφ₁ i₁ z₁) _ a₁ w₁ u) = _ at hmk
        have hpr : φ₁.symm (bdyFaceEmb i₁ (bdyFaceEmb a₁ u)) = q₂ := by
          have := congr_arg (fun w => bdyProj M (bdyProj (bdyManifold M) w)) hmk
          rwa [bdy2SwapFun_proj, bdyChartInv_eq_ptOf (M := bdyManifold M) ⟨φ₁, hφ₁, i₁, z₁, rfl⟩ a₁ w₁ hu.1,
            bdy2PtOf_eq_corner2 hφ₁ i₁ z₁ a₁ u hu.1] at this
        have hge := heq (bdyFaceEmb i₁ (bdyFaceEmb a₁ u)) ⟨hu.1, show φ₁.symm (bdyFaceEmb i₁ (bdyFaceEmb a₁ u)) ∈ φ₂.source by rw [hpr]; exact hq₂⟩
        change g (i₁.insertNth 0 (a₁.insertNth 0 u.1)) =
          (φ₂ (φ₁.symm (bdyFaceEmb i₁ (bdyFaceEmb a₁ u)))).1 at hge
        have hge' : a₂.removeNth (i₂.removeNth (g (Fin.insertNth (α := fun _ => ℝ) i₁ 0 (Fin.insertNth (α := fun _ => ℝ) a₁ 0 u.1)))) = a₂.removeNth (i₂.removeNth (φ₂ q₂).1) := congr_arg (fun v => a₂.removeNth (i₂.removeNth v)) (hge.trans (congr_arg (fun q => (φ₂ q).1) hpr)); refine hge'.trans ?_
        change a₂.removeNth (i₂.removeNth (φ₂ q₂).1) =
          (bdyChartFun (bdyChart φ₂ hφ₂ i₂ z₂) _ a₂
            (bdy2SwapFun M (bdyChartInv (bdyChart φ₁ hφ₁ i₁ z₁) _ a₁ w₁ u))).1
        rw [hmk]
        have hmk1 := congr_arg Subtype.val (bdyChartFun_mk (M := bdyManifold M) ⟨φ₂, hφ₂, i₂, z₂, rfl⟩ a₂ ⟨q₂, hq₂, h0₂, rfl⟩ h0₂')
        have hmk2 := congr_arg (fun q : Quadrant (k + 1) => a₂.removeNth q.1) (bdyChartFun_mk hφ₂ i₂ hq₂ h0₂)
        exact (hmk1.trans hmk2).symm
  exact ⟨bdy2SwapFun M, bdy2SwapFun M, bdy2SwapFun_invol M, bdy2SwapFun_invol M, hsm, hsm⟩

lemma openSub_bdy_diffeo {k : ℕ} (M : CornerManifold (k + 1))
    {C : Set M.Carrier} (hoC : IsOpen C) :
    Nonempty (∃ d : CornerDiffeo (bdyManifold (cornerOpenSub M C hoC))
        (cornerOpenSub (bdyManifold M) (bdyProj M ⁻¹' C) (hoC.preimage (continuous_bdyProj M))),
      ∀ z, bdyProj M (d.toFun z).1 = (bdyProj (cornerOpenSub M C hoC) z).1) := by
  let S := cornerOpenSub M C hoC
  let W : Set (BdyCarrier M) := bdyProj M ⁻¹' C
  have hoW : IsOpen W := hoC.preimage (continuous_bdyProj M)
  by_cases hneC : Nonempty C
  · have hchart_eq : ∀ {θ : OpenPartialHomeomorph S.Carrier (Quadrant (k + 1))}
        (hθ : θ ∈ S.atlas) {hne : Nonempty C}
        {φ : OpenPartialHomeomorph M.Carrier (Quadrant (k + 1))}
        (hφ : openSubChart hoC hne φ = θ) (q : S.Carrier) (i : Fin (k + 1)),
        (hθ.choose_spec.choose q.1).1 i = (φ q.1).1 i := fun {θ} hθ {hne φ} hφ q i =>
      congr_arg (fun ψ => (ψ q).1 i) (hθ.choose_spec.choose_spec.2.symm.trans hφ.symm)
    let toF : BdyCarrier S → W := Quotient.lift
      (fun t : BoundaryBranch S =>
        let φ := t.2.1.choose_spec.choose
        have hφ : φ ∈ M.atlas := t.2.1.choose_spec.choose_spec.1
        have hφeq : openSubChart hoC t.2.1.choose φ = t.1.2.1 :=
          t.2.1.choose_spec.choose_spec.2.symm
        have hp : t.1.1.1 ∈ φ.source := (hφeq ▸ t.2.2.1).2
        have h0 : (φ t.1.1.1).1 t.1.2.2 = 0 := by
          have := t.2.2.2; rw [← hφeq] at this; exact this
        ⟨bdyMk t.1.1.1 φ t.1.2.2 hφ hp h0, t.1.1.2⟩)
      (fun t₁ t₂ ⟨hpt, U, hU, hpU, hsub, hiff⟩ => Subtype.ext <| Quotient.sound
        ⟨congr_arg Subtype.val hpt, Subtype.val '' U, hoC.isOpenMap_subtype_val U hU,
          ⟨t₁.1.1, hpU, rfl⟩,
          fun _ ⟨q, hq, hqe⟩ => by subst hqe; exact ⟨(t₁.2.1.choose_spec.choose_spec.2 ▸ (hsub hq).1).2, (t₂.2.1.choose_spec.choose_spec.2 ▸ (hsub hq).2).2⟩,
          fun _ ⟨q, hq, hqe⟩ => by
            subst hqe; have := hiff q hq
            rw [t₁.2.1.choose_spec.choose_spec.2, t₂.2.1.choose_spec.choose_spec.2] at this
            exact this⟩)
    have htoF_mk : ∀ (hne : Nonempty C) (q : S.Carrier)
        (φ : OpenPartialHomeomorph M.Carrier (Quadrant (k + 1)))
        (hφ : φ ∈ M.atlas) (i : Fin (k + 1)) (hq : q.1 ∈ φ.source) (h0 : (φ q.1).1 i = 0),
        (toF (bdyMk (M := S) q (openSubChart hoC hne φ) i ⟨hne, φ, hφ, rfl⟩ ⟨trivial, hq⟩ h0)).1 =
          bdyMk q.1 φ i hφ hq h0 := fun hne q φ hφ i hq h0 => by
      have hspec : openSubChart hoC hne φ ∈ S.atlas := ⟨hne, φ, hφ, rfl⟩
      exact Quotient.sound ⟨rfl, C ∩ φ.source, hoC.inter φ.open_source, ⟨q.2, hq⟩,
        fun r hr => ⟨(hspec.choose_spec.choose_spec.2 ▸ (show (⟨r, hr.1⟩ : S.Carrier) ∈
          (openSubChart hoC hne φ).source from ⟨trivial, hr.2⟩)).2, hr.2⟩,
        fun r hr => by simp only [hchart_eq hspec rfl ⟨r, hr.1⟩ i]⟩
    classical
    let invOpt : BdyCarrier M → Option (BdyCarrier S) := Quotient.lift
      (fun t : BoundaryBranch M => if hz : t.1.1 ∈ C then
        some (bdyMk (M := S) ⟨t.1.1, hz⟩ (openSubChart hoC hneC t.1.2.1) t.1.2.2
          ⟨hneC, t.1.2.1, t.2.1, rfl⟩ ⟨trivial, t.2.2.1⟩ t.2.2.2) else none)
      (fun t₁ t₂ ⟨hpt, U, hU, hpU, hsub, hiff⟩ => by
        by_cases hz₁ : t₁.1.1 ∈ C
        · have hz₂ : t₂.1.1 ∈ C := hpt ▸ hz₁
          rw [dif_pos hz₁, dif_pos hz₂]; congr 1
          exact Quotient.sound ⟨Subtype.ext hpt, Subtype.val ⁻¹' U,
            hU.preimage continuous_subtype_val, hpU,
            fun q hq => ⟨⟨trivial, (hsub hq).1⟩, ⟨trivial, (hsub hq).2⟩⟩,
            fun q hq => hiff q.1 hq⟩
        · have hz₂ : t₂.1.1 ∉ C := fun h => hz₁ (hpt.symm ▸ h)
          rw [dif_neg hz₁, dif_neg hz₂])
    have hinvOpt_isSome : ∀ z : W, (invOpt z.1).isSome := fun ⟨z, hz⟩ =>
      Quotient.inductionOn z (fun t (hz : t.1.1 ∈ C) => by dsimp only [invOpt, Quotient.lift_mk]; rw [dif_pos hz]; rfl) hz
    let invF : W → BdyCarrier S := fun z => (invOpt z.1).get (hinvOpt_isSome z)
    have hinvF_mk : ∀ (t : BoundaryBranch M) (hz : t.1.1 ∈ C),
        invF ⟨Quotient.mk (bdySetoid M) t, hz⟩ =
          bdyMk (M := S) ⟨t.1.1, hz⟩ (openSubChart hoC hneC t.1.2.1) t.1.2.2
            ⟨hneC, t.1.2.1, t.2.1, rfl⟩ ⟨trivial, t.2.2.1⟩ t.2.2.2 := fun t hz => by
      dsimp only [invF, invOpt, Quotient.lift_mk]; simp only [dif_pos hz, Option.get_some]
    have hli : Function.LeftInverse invF toF := fun z => Quotient.inductionOn z fun t => by
      have hne0 := t.2.1.choose
      let φ0 := t.2.1.choose_spec.choose
      have hφ0 := t.2.1.choose_spec.choose_spec.1
      have h2 : t.1.2.1 = openSubChart hoC hne0 φ0 := t.2.1.choose_spec.choose_spec.2
      have hq0 : t.1.1.1 ∈ φ0.source := (h2 ▸ t.2.2.1).2
      have h00 : (φ0 t.1.1.1).1 t.1.2.2 = 0 := by
        have := t.2.2.2; rw [h2] at this; exact this
      let t' : BoundaryBranch M := ⟨(t.1.1.1, φ0, t.1.2.2), hφ0, hq0, h00⟩
      have hto : toF (Quotient.mk (bdySetoid S) t) = ⟨Quotient.mk (bdySetoid M) t', t.1.1.2⟩ := rfl
      rw [hto, hinvF_mk t' t.1.1.2]
      exact Quotient.sound ⟨rfl, (openSubChart hoC hne0 φ0).source,
        (openSubChart hoC hne0 φ0).open_source, ⟨trivial, hq0⟩,
        fun r hr => ⟨⟨trivial, hr.2⟩, h2.symm ▸ hr⟩,
        fun r _ => by dsimp only; rw [h2]⟩
    have hri : Function.RightInverse invF toF := fun ⟨z, hz⟩ => Subtype.ext <|
      Quotient.inductionOn z (fun t (hz : t.1.1 ∈ C) => by
        rw [hinvF_mk t hz]; exact htoF_mk hneC ⟨t.1.1, hz⟩ t.1.2.1 t.2.1 t.1.2.2 t.2.2.1 t.2.2.2) hz
    have hto_sm : IsCornerSmoothMap (bdyManifold S) (cornerOpenSub (bdyManifold M) W hoW) toF := by
      refine isCornerSmoothMap_codRestrict (M₁ := bdyManifold S) (M₂ := bdyManifold M) hoW (f := fun z => (toF z).1) ⟨?_, ?_⟩ (fun z => (toF z).2)
      · refine continuous_def.mpr fun A hA => ?_
        rintro _ ⟨hne, φ, hφ, rfl⟩ i
        have hsymm_eq : ∀ u (hu : u ∈ (@bdyChartTgt k S (openSubChart hoC hne φ) i)),
            ((openSubChart hoC hne φ).symm (bdyFaceEmb i u)).1 = φ.symm (bdyFaceEmb i u) :=
          fun u hu => openSubChart_symm_coe hoC hne φ (hu : bdyFaceEmb i u ∈ φ.target ∧ _).2
        have heq : {u : Quadrant k | ∃ hu : u ∈ (@bdyChartTgt k S (openSubChart hoC hne φ) i),
            @bdyPtOf k S (openSubChart hoC hne φ) ⟨hne, φ, hφ, rfl⟩ i u hu ∈
              (Subtype.val ∘ toF) ⁻¹' A} =
            (@bdyChartTgt k S (openSubChart hoC hne φ) i) ∩
              {u : Quadrant k | ∃ hu : u ∈ bdyChartTgt φ i, bdyPtOf φ hφ i u hu ∈ A} := by
          ext u; simp only [mem_ofPred_eq, mem_inter_iff]
          have hpt : ∀ hu : u ∈ (@bdyChartTgt k S (openSubChart hoC hne φ) i),
              (toF (@bdyPtOf k S (openSubChart hoC hne φ) ⟨hne, φ, hφ, rfl⟩ i u hu)).1 =
                bdyPtOf φ hφ i u hu.1 := fun hu => by
            have hqm : ((openSubChart hoC hne φ).symm (bdyFaceEmb i u)).1 ∈ φ.source :=
              (hsymm_eq u hu).symm ▸ φ.map_target hu.1
            have hq0 : (φ ((openSubChart hoC hne φ).symm (bdyFaceEmb i u)).1).1 i = 0 := by
              rw [hsymm_eq u hu, φ.right_inv hu.1]; exact Fin.insertNth_apply_same (α := fun _ => ℝ) i 0 u.1
            refine (htoF_mk hne _ φ hφ i hqm hq0).trans ?_
            exact Quotient.sound ⟨hsymm_eq u hu, φ.source, φ.open_source, hqm,
              fun _ hr => ⟨hr, hr⟩, fun _ _ => Iff.rfl⟩
          exact ⟨fun ⟨hu, h⟩ => ⟨hu, hu.1, by change (toF _).1 ∈ A at h; rwa [← hpt hu]⟩,
            fun ⟨hu, _, h⟩ => ⟨hu, by show (toF _).1 ∈ A; rwa [hpt hu]⟩⟩
        exact heq.symm ▸ (isOpen_bdyChartTgt (M := S) (openSubChart hoC hne φ) i).inter (hA φ hφ i)
      · rintro _ ⟨_, ⟨hne, φ₁, h₁, rfl⟩, i₁, z₁, rfl⟩ _ ⟨φ₂, h₂, i₂, z₂, rfl⟩
        obtain ⟨g, hg, heq⟩ := bdyChart_compat h₁ h₂ i₁ i₂ (toF z₁).1 z₂
        have hpt : ∀ (u : Quadrant k) (hu : u ∈ @bdyChartTgt k S (openSubChart hoC hne φ₁) i₁),
            (toF (bdyChartInv (openSubChart hoC hne φ₁) ⟨hne, φ₁, h₁, rfl⟩ i₁ z₁ u)).1 =
              bdyChartInv φ₁ h₁ i₁ (toF z₁).1 u := fun u hu => by
          have hs := openSubChart_symm_coe hoC hne φ₁ hu.2
          rw [bdyChartInv_eq_ptOf (M := S) ⟨hne, φ₁, h₁, rfl⟩ i₁ z₁ hu,
            bdyChartInv_eq_ptOf h₁ i₁ _ hu.1]
          have hqm : ((openSubChart hoC hne φ₁).symm (bdyFaceEmb i₁ u)).1 ∈ φ₁.source := hs.symm ▸ φ₁.map_target hu.1
          have hq0 : (φ₁ ((openSubChart hoC hne φ₁).symm (bdyFaceEmb i₁ u)).1).1 i₁ = 0 := by
            rw [hs, φ₁.right_inv hu.1]; exact Fin.insertNth_apply_same (α := fun _ => ℝ) i₁ 0 u.1
          exact (htoF_mk hne _ φ₁ h₁ i₁ hqm hq0).trans
            (Quotient.sound ⟨hs, φ₁.source, φ₁.open_source, hqm,
              fun _ hr => ⟨hr, hr⟩, fun _ _ => Iff.rfl⟩)
        have hm2 : ∀ u (hu : u ∈ (@bdyChartTgt k S (openSubChart hoC hne φ₁) i₁) ∧
            (toF (bdyChartInv (openSubChart hoC hne φ₁) ⟨hne, φ₁, h₁, rfl⟩ i₁ z₁ u)).1 ∈
              (bdyChart φ₂ h₂ i₂ z₂).source),
            u ∈ bdyChartTgt φ₁ i₁ ∧ bdyChartInv φ₁ h₁ i₁ (toF z₁).1 u ∈ (bdyChart φ₂ h₂ i₂ z₂).source :=
          fun u hu => ⟨hu.1.1, hpt u hu.1 ▸ hu.2⟩
        exact ⟨g, isCornerSmoothOn_mono hg (image_mono fun u hu => hm2 u hu),
          fun u hu => (heq u (hm2 u hu)).trans (by congr 2; exact (hpt u hu.1).symm)⟩
    have hinv_sm : IsCornerSmoothMap (cornerOpenSub (bdyManifold M) W hoW) (bdyManifold S) invF := by
      refine ⟨?_, ?_⟩
      · refine continuous_def.mpr ?_
        intro A hA
        have hop : IsOpen (Subtype.val '' (toF '' A) : Set (BdyCarrier M)) := by
          intro φ hφ i
          convert hA (openSubChart hoC hneC φ) ⟨hneC, φ, hφ, rfl⟩ i using 1
          ext u; simp only [mem_ofPred_eq, mem_image]
          constructor
          · rintro ⟨hu, _, ⟨w, hwA, rfl⟩, hweq⟩
            have hC' : φ.symm (bdyFaceEmb i u) ∈ C := by have := (toF w).2; change bdyProj M (toF w).1 ∈ C at this; rw [hweq] at this; exact this
            have hs := openSubChart_symm_coe hoC hneC φ hC'
            refine ⟨⟨hu, hC'⟩, ?_⟩
            have hpt : (toF (@bdyPtOf k S (openSubChart hoC hneC φ) ⟨hneC, φ, hφ, rfl⟩ i u
                ⟨hu, hC'⟩)).1 = bdyPtOf φ hφ i u hu :=
              (htoF_mk hneC ((openSubChart hoC hneC φ).symm (bdyFaceEmb i u)) φ hφ i (hs.symm ▸ φ.map_target hu) (by rw [hs, φ.right_inv hu]; exact Fin.insertNth_apply_same (α := fun _ => ℝ) i 0 u.1)).trans
                (Quotient.sound ⟨hs, φ.source, φ.open_source, hs.symm ▸ φ.map_target hu,
                  fun _ hr => ⟨hr, hr⟩, fun _ _ => Iff.rfl⟩)
            have hw : w = @bdyPtOf k S (openSubChart hoC hneC φ) ⟨hneC, φ, hφ, rfl⟩ i u ⟨hu, hC'⟩ :=
              hli.injective (Subtype.ext (hweq.trans hpt.symm))
            rwa [← hw]
          · rintro ⟨hu', hwA⟩
            have hs := openSubChart_symm_coe hoC hneC φ hu'.2
            exact ⟨hu'.1, _, ⟨_, hwA, rfl⟩,
              (htoF_mk hneC ((openSubChart hoC hneC φ).symm (bdyFaceEmb i u)) φ hφ i (hs.symm ▸ φ.map_target hu'.1) (by rw [hs, φ.right_inv hu'.1]; exact Fin.insertNth_apply_same (α := fun _ => ℝ) i 0 u.1)).trans
                (Quotient.sound ⟨hs, φ.source, φ.open_source, hs.symm ▸ φ.map_target hu'.1,
                  fun _ hr => ⟨hr, hr⟩, fun _ _ => Iff.rfl⟩)⟩
        exact isOpen_induced_iff.mpr ⟨Subtype.val '' (toF '' A), hop, by
          ext z
          exact ⟨fun ⟨_, ⟨w, hw, rfl⟩, he⟩ => by
              have hze : toF w = z := Subtype.ext he
              show invF z ∈ A; rw [← hze, hli w]; exact hw,
            fun hz => ⟨toF (invF z), ⟨invF z, hz, rfl⟩, congr_arg Subtype.val (hri z)⟩⟩⟩
      · rintro _ ⟨hneW, _, ⟨φ₁, h₁, i₁, z₁, rfl⟩, rfl⟩ _ ⟨_, ⟨hne2, φ₂, h₂, rfl⟩, i₂, z₂, rfl⟩
        obtain ⟨g, hg, heq⟩ := bdyChart_compat h₁ h₂ i₁ i₂ z₁ (toF z₂).1
        have hsrc : ∀ (u : Quadrant k)
            (hu : u ∈ (openSubChart hoW hneW (bdyChart φ₁ h₁ i₁ z₁)).target),
            invF ((openSubChart hoW hneW (bdyChart φ₁ h₁ i₁ z₁)).symm u) ∈
              @bdyChartSrc k S (openSubChart hoC hne2 φ₂) ⟨hne2, φ₂, h₂, rfl⟩ i₂ →
            bdyChartInv φ₁ h₁ i₁ z₁ u ∈ bdyChartSrc φ₂ h₂ i₂ := fun u hu ⟨q, hq, h0, hmk⟩ =>
          ⟨q.1, hq.2, h0, by
            have h1 := congr_arg (Subtype.val ∘ toF) hmk
            change (toF (invF _)).1 = _ at h1; rw [hri] at h1
            have h2 := openSubChart_symm_coe hoW hneW (bdyChart φ₁ h₁ i₁ z₁) hu.2
            exact (h2.symm.trans h1).trans (htoF_mk hne2 q φ₂ h₂ i₂ hq.2 h0)⟩
        refine ⟨g, isCornerSmoothOn_mono hg (image_mono fun u hu => ⟨hu.1.1, hsrc u hu.1 hu.2⟩),
          fun u hu => (heq u ⟨hu.1.1, hsrc u hu.1 hu.2⟩).trans ?_⟩
        obtain ⟨q, hq, h0, hmk⟩ := hu.2
        have hmk' : bdyChartInv φ₁ h₁ i₁ z₁ u = bdyMk q.1 φ₂ i₂ h₂ hq.2 h0 := by
          let wsub := (openSubChart hoW hneW (bdyChart φ₁ h₁ i₁ z₁)).symm u
          have h1 : (toF (invF wsub)).1 = (toF (bdyMk (M := S) q (openSubChart hoC hne2 φ₂) i₂ ⟨hne2, φ₂, h₂, rfl⟩ hq h0)).1 :=
            congr_arg (fun x => (toF x).1) hmk
          rw [hri wsub] at h1
          exact ((openSubChart_symm_coe hoW hneW (bdyChart φ₁ h₁ i₁ z₁) hu.1.2).symm.trans
            h1).trans (htoF_mk hne2 q φ₂ h₂ i₂ hq.2 h0)
        change (bdyChartFun φ₂ h₂ i₂ (bdyChartInv φ₁ h₁ i₁ z₁ u)).1 =
          (@bdyChartFun k S (openSubChart hoC hne2 φ₂) ⟨hne2, φ₂, h₂, rfl⟩ i₂ _).1
        rw [hmk', bdyChartFun_mk h₂ i₂ hq.2 h0, hmk, @bdyChartFun_mk k S (openSubChart hoC hne2 φ₂) ⟨hne2, φ₂, h₂, rfl⟩ i₂ q hq h0]; rfl
    exact ⟨⟨⟨toF, invF, hli, hri, hto_sm, hinv_sm⟩, fun z => Quotient.inductionOn z fun _ => rfl⟩⟩
  · have hE1 : ∀ z : (bdyManifold S).Carrier, False :=
      fun z => @Quotient.inductionOn _ _ (fun _ => False) z (fun t => hneC ⟨t.1.1⟩)
    have hE2 : ∀ w : (cornerOpenSub (bdyManifold M) W hoW).Carrier, False :=
      fun w => hneC ⟨bdyProj M w.1, w.2⟩
    exact ⟨⟨{
      toFun := fun z => (hE1 z).elim, invFun := fun w => (hE2 w).elim
      left_inv := fun z => (hE1 z).elim, right_inv := fun w => (hE2 w).elim
      smooth_to := ⟨continuous_def.mpr fun A _ => by have : (fun z : (bdyManifold S).Carrier => (hE1 z).elim) ⁻¹' A = ∅ := eq_empty_iff_forall_notMem.mpr fun z _ => hE1 z; exact this.symm ▸ @isOpen_empty (bdyManifold S).Carrier (bdyManifold S).top,
        fun _ _ _ ⟨hneW, _⟩ => (hE2 hneW.some).elim⟩
      smooth_inv := ⟨continuous_def.mpr fun A _ => by have : (fun w : (cornerOpenSub (bdyManifold M) W hoW).Carrier => (hE2 w).elim) ⁻¹' A = ∅ := eq_empty_iff_forall_notMem.mpr fun w _ => hE2 w; exact this.symm ▸ @isOpen_empty W (cornerOpenSub (bdyManifold M) W hoW).top,
        fun _ ⟨hneW, _⟩ _ _ => (hE2 hneW.some).elim⟩
    }, fun z => (hE1 z).elim⟩⟩

lemma bdyFree_compSum {k : ℕ} {X : SmoothManifold}
    (M : CornerManifold (k + 1)) [CompactSpace M.Carrier]
    (σ : M.Carrier → X.Carrier) (hσ : IsSmoothFromCorner M X σ) :
    stdBdyFree k X (compSum M σ hσ) =
      @compSum k X (bdyManifold M) (compactSpace_bdy M) (σ ∘ bdyProj M)
        (isSmoothFromCorner_precomp hσ (isCornerSmoothMap_bdyProj M)) := by
  have := locallyConnected_corner M
  classical
  have : CompactSpace (BdyCarrier M) := compactSpace_bdy M
  have : CompactSpace (bdyManifold M).Carrier := compactSpace_bdy M
  have := locallyConnected_corner (bdyManifold M)
  simp only [compSum, map_sum, stdBdyFree_single, stdBdyGen]
  let F := (finite_connectedComponents_corner M).toFinset
  let FB := (finite_connectedComponents_corner (bdyManifold M)).toFinset
  let σB := σ ∘ bdyProj M
  have hσB : IsSmoothFromCorner (bdyManifold M) X σB :=
    isSmoothFromCorner_precomp hσ (isCornerSmoothMap_bdyProj M)
  have hfib : ∀ C : F,
      let s := compGen M σ hσ C.1 ((finite_connectedComponents_corner M).mem_toFinset.mp C.2)
      @compSum k X (bdyManifold s.dom) (@compactSpace_bdy k s.dom s.compact_dom)
        (s.map ∘ bdyProj s.dom)
        (isSmoothFromCorner_precomp s.smooth_map (isCornerSmoothMap_bdyProj s.dom)) =
      ∑ D ∈ FB.attach.filter (fun D => bdyProj M '' D.1 ⊆ C.1),
        singleGen (compGen (bdyManifold M) σB hσB D.1
          ((finite_connectedComponents_corner (bdyManifold M)).mem_toFinset.mp D.2)) := by
    intro C
    have hCr := (finite_connectedComponents_corner M).mem_toFinset.mp C.2
    have hoC : IsOpen C.1 := by obtain ⟨p, hp⟩ := hCr; rw [← hp]; exact isOpen_connectedComponent
    have hclC : IsClosed C.1 := by obtain ⟨p, hp⟩ := hCr; rw [← hp]; exact isClosed_connectedComponent
    let s := compGen M σ hσ C.1 hCr
    have := s.compact_dom; have : CompactSpace (bdyManifold s.dom).Carrier := compactSpace_bdy s.dom
    let W : Set (bdyManifold M).Carrier := bdyProj M ⁻¹' C.1
    have hoW : IsOpen W := hoC.preimage (continuous_bdyProj M)
    have hclW : IsClosed W := hclC.preimage (continuous_bdyProj M)
    have : CompactSpace W := isCompact_iff_compactSpace.mp hclW.isCompact
    have : LocallyConnectedSpace (cornerOpenSub (bdyManifold M) W hoW).Carrier :=
      locallyConnected_corner (cornerOpenSub (bdyManifold M) W hoW)
    have : CompactSpace (cornerOpenSub (bdyManifold M) W hoW).Carrier := ‹_›
    have : CompactSpace (cornerOpenSub M C.1 hoC).Carrier := isCompact_iff_compactSpace.mp hclC.isCompact
    have : CompactSpace (bdyManifold (cornerOpenSub M C.1 hoC)).Carrier := compactSpace_bdy (cornerOpenSub M C.1 hoC)
    obtain ⟨dif, hdif⟩ := (openSub_bdy_diffeo M hoC).some
    have hsmC : IsSmoothFromCorner (cornerOpenSub M C.1 hoC) X (fun q => σ q.1) :=
      isSmoothFromCorner_precomp hσ (isCornerSmoothMap_subtypeVal M C.1 hoC)
    have hsmSC : IsSmoothFromCorner (bdyManifold (cornerOpenSub M C.1 hoC)) X
        (fun z => σ (bdyProj (cornerOpenSub M C.1 hoC) z).1) :=
      isSmoothFromCorner_precomp (σ := fun q : (cornerOpenSub M C.1 hoC).Carrier => σ q.1) hsmC
        (isCornerSmoothMap_bdyProj (cornerOpenSub M C.1 hoC))
    have hsmW : IsSmoothFromCorner (cornerOpenSub (bdyManifold M) W hoW) X
        (fun z => σ (bdyProj M z.1)) :=
      isSmoothFromCorner_precomp (σ := σB) hσB
        (isCornerSmoothMap_subtypeVal (bdyManifold M) W hoW)
    change compSum (bdyManifold (cornerOpenSub M C.1 hoC)) _ hsmSC = _
    rw [compSum_eq_of_diffeo hsmSC hsmW dif (fun z => congr_arg σ (hdif z))]
    let FW := (finite_connectedComponents_corner (cornerOpenSub (bdyManifold M) W hoW)).toFinset
    let G := FB.attach.filter (fun D => bdyProj M '' D.1 ⊆ C.1)
    have hccW : ∀ z : W, Subtype.val '' connectedComponent z = connectedComponent z.1 := fun z => by
      refine Subset.antisymm
        ((isPreconnected_connectedComponent.image _ continuous_subtype_val.continuousOn).subset_connectedComponent ⟨z, mem_connectedComponent, rfl⟩) ?_
      have hsub : connectedComponent z.1 ⊆ W :=
        IsClopen.connectedComponent_subset ⟨hclW, hoW⟩ z.2
      intro y hy
      refine ⟨⟨y, hsub hy⟩, ?_, rfl⟩
      have hpre : IsPreconnected ((Subtype.val : W → BdyCarrier M) ⁻¹' connectedComponent z.1) := by
        intro U₁ U₂ hU₁ hU₂ hcov ⟨a, ha, ha1⟩ ⟨b, hb, hb2⟩
        obtain ⟨c, hc, ⟨c₁, hc₁, rfl⟩, ⟨c₂, hc₂, heq⟩⟩ := isPreconnected_connectedComponent _ _
          (hoW.isOpenMap_subtype_val _ hU₁) (hoW.isOpenMap_subtype_val _ hU₂)
          (fun w hw => (hcov (show (⟨w, hsub hw⟩ : W) ∈ _ from hw)).imp
            (fun h => ⟨⟨w, hsub hw⟩, h, rfl⟩) (fun h => ⟨⟨w, hsub hw⟩, h, rfl⟩))
          ⟨a.1, ha, a, ha1, rfl⟩ ⟨b.1, hb, b, hb2, rfl⟩
        cases Subtype.ext heq; exact ⟨c₁, hc, hc₁, hc₂⟩
      exact hpre.subset_connectedComponent
        (show z.1 ∈ connectedComponent z.1 from mem_connectedComponent) hy
    let toG : FW → G := fun E => ⟨⟨Subtype.val '' E.1, by
      obtain ⟨z, hz⟩ := (finite_connectedComponents_corner _).mem_toFinset.mp E.2
      rw [(finite_connectedComponents_corner (bdyManifold M)).mem_toFinset, ← hz]
      exact ⟨z.1, (hccW z).symm⟩⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _,
      by rintro _ ⟨_, ⟨z, _, rfl⟩, rfl⟩; exact z.2⟩⟩
    have hbij : Function.Bijective toG :=
      ⟨fun _ _ h => Subtype.ext (Set.image_injective.mpr Subtype.val_injective
        (congr_arg (fun x : G => x.1.1) h)), fun ⟨D, hDG⟩ => by
        obtain ⟨z, hz⟩ := (finite_connectedComponents_corner (bdyManifold M)).mem_toFinset.mp D.2
        have hzW : z ∈ W := (Finset.mem_filter.mp hDG).2 ⟨z, hz ▸ mem_connectedComponent, rfl⟩
        exact ⟨⟨connectedComponent ⟨z, hzW⟩,
          (finite_connectedComponents_corner _).mem_toFinset.mpr ⟨⟨z, hzW⟩, rfl⟩⟩,
          Subtype.ext (Subtype.ext ((hccW ⟨z, hzW⟩).trans hz))⟩⟩
    let eqG := Equiv.ofBijective toG hbij
    rw [show compSum (cornerOpenSub (bdyManifold M) W hoW) _ _ = _ from rfl,
      ← Finset.sum_coe_sort G]
    refine Fintype.sum_equiv eqG _ _ fun E => ?_
    have hoE : IsOpen E.1 := by
      obtain ⟨z, hz⟩ := (finite_connectedComponents_corner _).mem_toFinset.mp E.2
      rw [← hz]; exact isOpen_connectedComponent
    have hoD : IsOpen (eqG E).1.1 := by
      obtain ⟨z, hz⟩ := (finite_connectedComponents_corner (bdyManifold M)).mem_toFinset.mp
        (eqG E).1.2
      rw [← hz]; exact isOpen_connectedComponent
    have hsubD : (eqG E).1.1 ⊆ W := by
      change (toG E).1.1 ⊆ W; rintro _ ⟨z, _, rfl⟩; exact z.2
    have hmemE : ∀ y : (eqG E).1.1, (⟨y.1, hsubD y.2⟩ : W) ∈ E.1 := fun y => by
      have hy : y.1 ∈ Subtype.val '' E.1 := y.2
      rcases hy with ⟨z, hz, heq⟩
      have hzy : (z : (cornerOpenSub (bdyManifold M) W hoW).Carrier) = ⟨y.1, hsubD y.2⟩ :=
        Subtype.ext heq
      exact hzy ▸ hz
    exact congr_arg (Finsupp.single · (1 : ZMod 2)) (Quot.sound ⟨{
      toFun := fun x => ⟨x.1.1, x.1, x.2, rfl⟩
      invFun := fun y => ⟨⟨y.1, hsubD y.2⟩, hmemE y⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      smooth_to := isCornerSmoothMap_codRestrict hoD
        (isCornerSmoothMap_comp (isCornerSmoothMap_subtypeVal (bdyManifold M) W hoW)
          (isCornerSmoothMap_subtypeVal _ E.1 hoE)) (fun x => ⟨x.1, x.2, rfl⟩)
      smooth_inv := isCornerSmoothMap_codRestrict hoE
        (isCornerSmoothMap_codRestrict hoW
          (isCornerSmoothMap_subtypeVal (bdyManifold M) _ hoD) (fun y => hsubD y.2)) hmemE
    }, fun _ => rfl⟩)
  refine (Finset.sum_congr rfl fun C _ => hfib C).trans ?_
  rw [← Finset.sum_biUnion]
  · congr 1; ext D
    simp only [Finset.mem_biUnion, Finset.mem_attach, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    obtain ⟨z, hz⟩ := (finite_connectedComponents_corner (bdyManifold M)).mem_toFinset.mp D.2
    refine ⟨⟨connectedComponent (bdyProj M z),
      (finite_connectedComponents_corner M).mem_toFinset.mpr ⟨bdyProj M z, rfl⟩⟩, ?_⟩
    rw [← hz]
    exact (isPreconnected_connectedComponent.image _
      (continuous_bdyProj M).continuousOn).subset_connectedComponent ⟨z, mem_connectedComponent, rfl⟩
  · intro C₁ _ C₂ _ hne
    refine Finset.disjoint_left.mpr fun D h1 h2 => hne ?_
    obtain ⟨z, hz⟩ := (finite_connectedComponents_corner (bdyManifold M)).mem_toFinset.mp D.2
    have h1' := (Finset.mem_filter.mp h1).2 ⟨z, hz ▸ mem_connectedComponent, rfl⟩
    have h2' := (Finset.mem_filter.mp h2).2 ⟨z, hz ▸ mem_connectedComponent, rfl⟩
    obtain ⟨p₁, hp₁⟩ := (finite_connectedComponents_corner M).mem_toFinset.mp C₁.2
    obtain ⟨p₂, hp₂⟩ := (finite_connectedComponents_corner M).mem_toFinset.mp C₂.2
    exact Subtype.ext (by
      rw [← hp₁] at h1'; rw [← hp₂] at h2'
      rw [← hp₁, ← hp₂, connectedComponent_eq h1', connectedComponent_eq h2'])

lemma stdBdyFree_stdBdyFree_mem_triv (k : ℕ) (X : SmoothManifold) (c : FreeGC (k + 2) X) :
    stdBdyFree k X (stdBdyFree (k + 1) X c) ∈ TrivSub k X := by
  refine Finsupp.induction c (by simp) fun a coeff _ _ _ ih => ?_
  rw [map_add, map_add]; refine Submodule.add_mem _ ?_ ih
  rw [show Finsupp.single a coeff = coeff • Finsupp.single a 1 from by simp, map_smul, map_smul]
  refine Submodule.smul_mem _ coeff (Quot.inductionOn a fun s => ?_)
  change stdBdyFree k X (stdBdyFree (k + 1) X (singleGen s)) ∈ TrivSub k X
  have := s.compact_dom
  have : CompactSpace (bdyManifold s.dom).Carrier := compactSpace_bdy s.dom
  have : CompactSpace (bdyManifold (bdyManifold s.dom)).Carrier := compactSpace_bdy (bdyManifold s.dom)
  have : CompactSpace (bdyManifold s.dom).Carrier := @compactSpace_bdy (k + 1) s.dom s.compact_dom
  rw [stdBdyFree_single, stdBdyGen, @bdyFree_compSum k X (bdyManifold s.dom) (@compactSpace_bdy (k + 1) s.dom s.compact_dom)]
  exact compSum_mem_triv_of_free_invol (bdyManifold (bdyManifold s.dom)) _ _
    (bdy2Swap s.dom) (bdy2SwapFun_free s.dom) (bdy2SwapFun_invol s.dom)
    (fun w => congr_arg s.map (bdy2SwapFun_proj s.dom w))
/-! #### Leibniz Rule for `∂(M × N)` and Section 3: `stdSystem` -/

noncomputable def prodChartCorner {p q : ℕ} {P Q : Type}
    [TopologicalSpace P] [TopologicalSpace Q]
    (φ₁ : OpenPartialHomeomorph P (Quadrant p))
    (φ₂ : OpenPartialHomeomorph Q (Quadrant q)) :
    OpenPartialHomeomorph (P × Q) (Quadrant (p + q)) :=
  (φ₁.prod φ₂).transHomeomorph (quadSplitHomeo p q)

lemma castAdd_insertNth_append {p q : ℕ} (i : Fin (p + 1)) (u : Fin p → ℝ) (v : Fin q → ℝ)
    (h : p + 1 + q = p + q + 1) :
    (Fin.cast h (Fin.castAdd q i)).insertNth (0 : ℝ) (vecAppend u v) =
      vecAppend (Fin.insertNth (α := fun _ => ℝ) i (0 : ℝ) u) v ∘ Fin.cast h.symm := by
  ext r
  by_cases hlt : r.1 < p + 1
  · let r' : Fin (p + 1) := ⟨r.1, hlt⟩
    have hr_eq : r = Fin.cast h (Fin.castAdd q r') := Fin.ext rfl
    have hcast : Fin.cast h.symm r = Fin.castAdd q r' := Fin.ext rfl
    simp only [Function.comp_apply, hcast, vecAppend, Fin.append_left]
    by_cases hri : r' = i
    · rw [hr_eq, hri, Fin.insertNth_apply_same, Fin.insertNth_apply_same]
    · obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq hri; rw [← ha]
      have hsa : r = (Fin.cast h (Fin.castAdd q i)).succAbove (Fin.castAdd q a) := by
        apply Fin.ext
        have hrv : r.1 = (i.succAbove a).1 := ha.symm ▸ rfl
        rw [hrv]
        by_cases hai : a.castSucc < i
        · rw [Fin.succAbove_of_castSucc_lt _ _ hai,
              Fin.succAbove_of_castSucc_lt _ _ (show (Fin.castAdd q a).castSucc < Fin.cast h (Fin.castAdd q i) from hai)]
          rfl
        · rw [Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt hai),
              Fin.succAbove_of_le_castSucc _ _ (show Fin.cast h (Fin.castAdd q i) ≤ (Fin.castAdd q a).castSucc from le_of_not_gt hai)]
          rfl
      rw [hsa, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]; exact Fin.append_left u v a
  · push Not at hlt
    let b : Fin q := ⟨r.1 - (p + 1), by omega⟩
    have hcast : Fin.cast h.symm r = Fin.natAdd (p + 1) b := Fin.ext (by simp [b]; omega)
    simp only [Function.comp_apply, hcast, vecAppend, Fin.append_right]
    have hsa : r = (Fin.cast h (Fin.castAdd q i)).succAbove (Fin.natAdd p b) := by
      ext; simp only [Fin.succAbove]
      have h1 : ¬ ((Fin.natAdd p b).castSucc < Fin.cast h (Fin.castAdd q i)) := by
        change ¬ (p + b.1 < i.1); omega
      simp only [h1, ↓reduceIte, Fin.val_succ, Fin.val_natAdd, b]; omega
    rw [hsa, Fin.insertNth_apply_succAbove]; exact Fin.append_right u v b

noncomputable def quadCastHomeo {k₁ k₂ : ℕ} (h : k₁ = k₂) : Quadrant k₁ ≃ₜ Quadrant k₂ where
  toFun u := ⟨u.1 ∘ Fin.cast h.symm, fun _ => u.2 _⟩
  invFun v := ⟨v.1 ∘ Fin.cast h, fun _ => v.2 _⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl
  continuous_toFun := by subst h; exact continuous_id
  continuous_invFun := by subst h; exact continuous_id

noncomputable def cornerReindex {k₁ k₂ : ℕ} (h : k₁ = k₂) (M : CornerManifold k₁) :
    CornerManifold k₂ where
  Carrier := M.Carrier
  top := M.top
  hausdorff := M.hausdorff
  secondCountable := M.secondCountable
  atlas := (fun φ => φ.transHomeomorph (quadCastHomeo h)) '' M.atlas
  cover p := let ⟨φ, hφ, hp⟩ := M.cover p; ⟨_, ⟨φ, hφ, rfl⟩, hp⟩
  compat := by
    subst h
    rintro _ ⟨φ₁, h₁, rfl⟩ _ ⟨φ₂, h₂, rfl⟩
    exact ⟨by obtain ⟨g, hg, he⟩ := (M.compat φ₁ h₁ φ₂ h₂).1; exact ⟨g, hg, he⟩, by obtain ⟨g, hg, he⟩ := (M.compat φ₁ h₁ φ₂ h₂).2; exact ⟨g, hg, he⟩⟩

lemma isCornerSmoothMap_reindexTo {k₁ k₂ : ℕ} (h : k₁ = k₂) (M : CornerManifold k₁) :
    IsCornerSmoothMap (cornerReindex h M) M id := by
  subst h; refine ⟨continuous_id, ?_⟩; rintro _ ⟨φ₁, h₁, rfl⟩ φ₂ h₂
  exact (M.compat φ₁ h₁ φ₂ h₂).1

lemma isCornerSmoothMap_reindexFrom {k₁ k₂ : ℕ} (h : k₁ = k₂) (M : CornerManifold k₁) :
    IsCornerSmoothMap M (cornerReindex h M) id := by
  subst h; refine ⟨continuous_id, ?_⟩; rintro φ₁ h₁ _ ⟨φ₂, h₂, rfl⟩
  exact (M.compat φ₁ h₁ φ₂ h₂).1
def cornerReindexSelf {k : ℕ} (M : CornerManifold k) :
    CornerDiffeo M (cornerReindex rfl M) :=
  ⟨id, id, fun _ => rfl, fun _ => rfl,
   isCornerSmoothMap_reindexFrom rfl M, isCornerSmoothMap_reindexTo rfl M⟩

def cornerSwapDiffeo {p q : ℕ} (M : CornerManifold p) (N : CornerManifold q) :
    CornerDiffeo (cornerReindex (Nat.add_comm p q) (cornerProd M N)) (cornerProd N M) :=
  let pMN := isCornerProduct_cornerProd M N
  let pNM := isCornerProduct_cornerProd N M
  let h := Nat.add_comm p q
  { toFun := Prod.swap
    invFun := Prod.swap
    left_inv := Prod.swap_swap
    right_inv := Prod.swap_swap
    smooth_to := pNM.2.2 (cornerReindex h (cornerProd M N)) Prod.snd Prod.fst
      (isCornerSmoothMap_comp (M₁ := cornerReindex h (cornerProd M N)) (M₂ := cornerProd M N) (f := id) (g := Prod.snd) pMN.2.1 (isCornerSmoothMap_reindexTo h _))
      (isCornerSmoothMap_comp (M₁ := cornerReindex h (cornerProd M N)) (M₂ := cornerProd M N) (f := id) (g := Prod.fst) pMN.1 (isCornerSmoothMap_reindexTo h _))
    smooth_inv := isCornerSmoothMap_comp (isCornerSmoothMap_reindexFrom h _)
      (pMN.2.2 (cornerProd N M) (Prod.snd ∘ Equiv.refl _) (Prod.fst ∘ Equiv.refl _) pNM.2.1 pNM.1) }

lemma isLeftBdy_wellDef {p q k : ℕ} {M : CornerManifold p} {N : CornerManifold q}
    (h : p + q = k + 1) {t₁ t₂ : BoundaryBranch (cornerReindex h (cornerProd M N))}
    (hs : SameBoundaryBranch t₁ t₂) : t₁.1.2.2.1 < p ↔ t₂.1.2.2.1 < p := by
  suffices one : ∀ {a b : BoundaryBranch (cornerReindex h (cornerProd M N))},
      SameBoundaryBranch a b → a.1.2.2.1 < p → b.1.2.2.1 < p from
    ⟨one hs, one (sameBoundaryBranch_symm hs)⟩
  intro a b ⟨_, U, hU, hpU, hsub, hiff⟩ hlt
  by_contra hge; push Not at hge
  obtain ⟨_, ⟨φ₁, _, φ₂, _, rfl⟩, haeq⟩ := a.2.1
  obtain ⟨_, ⟨η₁, _, η₂, _, rfl⟩, hbeq⟩ := b.2.1
  have hyb : a.1.1.2 ∈ η₂.source := (hbeq ▸ (hsub hpU).2).2
  have hai : (φ₁ a.1.1.1).1 ⟨a.1.2.2.1, hlt⟩ = 0 := by
    have h0 := a.2.2.2; rw [← haeq] at h0
    have hca : Fin.cast h.symm a.1.2.2 = Fin.castAdd q ⟨a.1.2.2.1, hlt⟩ := Fin.ext rfl
    dsimp only [prodChartCorner, quadCastHomeo, quadSplitHomeo, OpenPartialHomeomorph.transHomeomorph_apply, OpenPartialHomeomorph.prod_apply, Function.comp_apply] at h0; change vecAppend (φ₁ a.1.1.1).1 (φ₂ a.1.1.2).1 (Fin.cast h.symm a.1.2.2) = 0 at h0; rw [hca] at h0
    simpa only [vecAppend, Fin.append_left] using h0
  let j : Fin q := ⟨b.1.2.2.1 - p, by omega⟩
  have hbj_eq : Fin.cast h.symm b.1.2.2 = Fin.natAdd p j := Fin.ext (by simp [j]; omega)
  have hU2 : IsOpen ((fun y => (a.1.1.1, y)) ⁻¹' U) :=
    hU.preimage (@Continuous.prodMk_right _ _ M.top N.top a.1.1.1)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp
    ((η₂.symm.isOpen_inter_preimage hU2).mem_nhds
      ⟨η₂.map_source hyb, by change (a.1.1.1, η₂.symm (η₂ a.1.1.2)) ∈ U; rwa [η₂.left_inv hyb]⟩)
  let v : Quadrant q := ⟨(η₂ a.1.1.2).1 + (ε / 2) • Pi.single j 1, fun s => by
    by_cases hs : s = j
    · subst hs; simp; linarith [(η₂ a.1.1.2).2 j]
    · simp [Pi.single_eq_of_ne hs]; exact (η₂ a.1.1.2).2 s⟩
  have hvB : v ∈ Metric.ball (η₂ a.1.1.2) ε := by
    change ‖v.1 - (η₂ a.1.1.2).1‖ < ε
    simp only [v, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (half_pos hε).le]
    have hn : ‖(Pi.single j (1 : ℝ) : Fin q → ℝ)‖ ≤ 1 :=
      (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun s => by by_cases hs : s = j <;> simp [hs]
    linarith [mul_le_of_le_one_right (half_pos hε).le hn]
  obtain ⟨hvT, hqU⟩ := hball hvB
  have h1 : (a.1.2.1 (a.1.1.1, η₂.symm v)).1 a.1.2.2 = 0 := by
    rw [← haeq]
    dsimp only [prodChartCorner, quadCastHomeo, quadSplitHomeo, OpenPartialHomeomorph.transHomeomorph_apply, OpenPartialHomeomorph.prod_apply, Function.comp_apply]; change vecAppend (φ₁ a.1.1.1).1 (φ₂ (η₂.symm v)).1 (Fin.cast h.symm a.1.2.2) = 0
    rw [show Fin.cast h.symm a.1.2.2 = Fin.castAdd q ⟨a.1.2.2.1, hlt⟩ from Fin.ext rfl, vecAppend, Fin.append_left, hai]
  have h2 : (b.1.2.1 (a.1.1.1, η₂.symm v)).1 b.1.2.2 ≠ 0 := by
    rw [← hbeq]
    intro h0; dsimp only [prodChartCorner, quadCastHomeo, quadSplitHomeo, OpenPartialHomeomorph.transHomeomorph_apply, OpenPartialHomeomorph.prod_apply, Function.comp_apply] at h0; change vecAppend (η₁ a.1.1.1).1 (η₂ (η₂.symm v)).1 (Fin.cast h.symm b.1.2.2) = 0 at h0; revert h0
    rw [hbj_eq, η₂.right_inv hvT, vecAppend, Fin.append_right]
    simp only [v, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one]
    intro h0; linarith [(η₂ a.1.1.2).2 j, hε]
  exact h2 ((hiff _ hqU).mp h1)

def bdyProdLeftSet {p q k : ℕ} (M : CornerManifold p) (N : CornerManifold q)
    (h : p + q = k + 1) : Set (BdyCarrier (cornerReindex h (cornerProd M N))) :=
  {w | Quotient.lift (fun t : BoundaryBranch _ => t.1.2.2.1 < p)
    (fun _ _ hs => propext (isLeftBdy_wellDef h hs)) w}

lemma isClopen_bdyProdLeftSet {p q k : ℕ} (M : CornerManifold p) (N : CornerManifold q)
    (h : p + q = k + 1) : IsClopen (bdyProdLeftSet M N h) := by
  refine ⟨isOpen_compl_iff.mp fun θ _ r => ?_, fun θ _ r => ?_⟩
  · by_cases hr : r.1 < p
    · convert @isOpen_empty (Quadrant k) _ using 1; ext u; exact iff_of_false (fun ⟨_, h⟩ => h hr) False.elim
    · convert isOpen_bdyChartTgt θ r using 1; ext u; exact ⟨fun ⟨hu, _⟩ => hu, fun hu => ⟨hu, hr⟩⟩
  · by_cases hr : r.1 < p
    · convert isOpen_bdyChartTgt θ r using 1; ext u; exact ⟨fun ⟨hu, _⟩ => hu, fun hu => ⟨hu, hr⟩⟩
    · convert @isOpen_empty (Quadrant k) _ using 1; ext u; exact iff_of_false (fun ⟨_, h⟩ => hr h) False.elim

noncomputable def bdyProdLeftMap {p q k : ℕ} (M : CornerManifold (p + 1)) (N : CornerManifold q)
    (h : p + 1 + q = k + 1) :
    BdyCarrier M × N.Carrier → BdyCarrier (cornerReindex h (cornerProd M N)) :=
  fun ⟨z, y⟩ => Quotient.liftOn z
    (fun t : BoundaryBranch M =>
      let cN := N.cover y
      bdyMk (M := cornerReindex h (cornerProd M N)) (t.1.1, y)
        ((prodChartCorner t.1.2.1 cN.choose).transHomeomorph (quadCastHomeo h))
        (Fin.cast h (Fin.castAdd q t.1.2.2))
        ⟨prodChartCorner t.1.2.1 cN.choose,
          ⟨t.1.2.1, t.2.1, cN.choose, cN.choose_spec.1, rfl⟩, rfl⟩
        ⟨t.2.2.1, cN.choose_spec.2⟩
        (by dsimp only [prodChartCorner, quadCastHomeo, quadSplitHomeo, OpenPartialHomeomorph.transHomeomorph_apply, OpenPartialHomeomorph.prod_apply, Function.comp_apply]; change vecAppend (t.1.2.1 t.1.1).1 (cN.choose y).1 (Fin.cast h.symm (Fin.cast h (Fin.castAdd q t.1.2.2))) = 0
            simp [vecAppend, t.2.2.2]))
    (fun t₁ t₂ ⟨hpt, U, hU, hpU, hsub, hiff⟩ => by
      let cN := N.cover y
      refine Quotient.sound ⟨Prod.ext hpt rfl, U ×ˢ cN.choose.source,
        @IsOpen.prod _ _ M.top N.top _ _ hU cN.choose.open_source, ⟨hpU, cN.choose_spec.2⟩,
        fun r hr => ⟨⟨(hsub hr.1).1, hr.2⟩, ⟨(hsub hr.1).2, hr.2⟩⟩, fun r hr => ?_⟩
      dsimp only [prodChartCorner, quadCastHomeo, quadSplitHomeo, OpenPartialHomeomorph.transHomeomorph_apply, OpenPartialHomeomorph.prod_apply, Function.comp_apply]; change vecAppend (t₁.1.2.1 r.1).1 _ (Fin.castAdd q t₁.1.2.2) = 0 ↔
        vecAppend (t₂.1.2.1 r.1).1 _ (Fin.castAdd q t₂.1.2.2) = 0
      simp [vecAppend, hiff r.1 hr.1])

lemma bdyProdLeftMap_mk {p q k : ℕ} {M : CornerManifold (p + 1)} {N : CornerManifold q}
    (h : p + 1 + q = k + 1) {x : M.Carrier} {y : N.Carrier}
    {φ₁ : OpenPartialHomeomorph M.Carrier (Quadrant (p + 1))}
    {φ₂ : OpenPartialHomeomorph N.Carrier (Quadrant q)}
    (hφ₁ : φ₁ ∈ M.atlas) (hφ₂ : φ₂ ∈ N.atlas) (hx : x ∈ φ₁.source) (hy : y ∈ φ₂.source)
    (i : Fin (p + 1)) (hi : (φ₁ x).1 i = 0) :
    bdyProdLeftMap M N h (bdyMk x φ₁ i hφ₁ hx hi, y) =
      bdyMk (M := cornerReindex h (cornerProd M N)) (x, y)
        ((prodChartCorner φ₁ φ₂).transHomeomorph (quadCastHomeo h))
        (Fin.cast h (Fin.castAdd q i))
        ⟨prodChartCorner φ₁ φ₂, ⟨φ₁, hφ₁, φ₂, hφ₂, rfl⟩, rfl⟩ ⟨hx, hy⟩
        (by dsimp only [prodChartCorner, quadCastHomeo, quadSplitHomeo, OpenPartialHomeomorph.transHomeomorph_apply, OpenPartialHomeomorph.prod_apply, Function.comp_apply]; change vecAppend (φ₁ x).1 (φ₂ y).1 (Fin.cast h.symm (Fin.cast h (Fin.castAdd q i))) = 0; simp [vecAppend, hi]) := by
  let cN := N.cover y
  refine Quotient.sound ⟨rfl, φ₁.source ×ˢ (cN.choose.source ∩ φ₂.source),
    @IsOpen.prod _ _ M.top N.top _ _ φ₁.open_source
      (cN.choose.open_source.inter φ₂.open_source),
    ⟨hx, cN.choose_spec.2, hy⟩,
    fun r hr => ⟨⟨hr.1, hr.2.1⟩, ⟨hr.1, hr.2.2⟩⟩, fun r _ => ?_⟩
  dsimp only [prodChartCorner, quadCastHomeo, quadSplitHomeo, OpenPartialHomeomorph.transHomeomorph_apply, OpenPartialHomeomorph.prod_apply, Function.comp_apply]; change vecAppend (φ₁ r.1).1 _ (Fin.castAdd q i) = 0 ↔
    vecAppend (φ₁ r.1).1 _ (Fin.castAdd q i) = 0
  simp [vecAppend]

noncomputable def bdyProdLeftInvOpt {p q : ℕ} (M : CornerManifold (p + 1)) (N : CornerManifold q) :
    BdyCarrier (cornerReindex (Nat.succ_add p q) (cornerProd M N)) →
      Option (BdyCarrier M × N.Carrier) := by
  let h : p + 1 + q = p + q + 1 := Nat.succ_add p q
  let MN := cornerReindex h (cornerProd M N)
  classical
  exact Quotient.lift
    (fun t : BoundaryBranch MN => if hw : t.1.2.2.1 < p + 1 then
      let h1 := t.2.1.choose_spec
      let φ₁ := h1.1.choose
      let φ₂ := h1.1.choose_spec.2.choose
      have hθ : prodChartCorner φ₁ φ₂ = t.2.1.choose := h1.1.choose_spec.2.choose_spec.2.symm
      have hx : t.1.1.1 ∈ φ₁.source := (show t.1.1 ∈ φ₁.source ×ˢ φ₂.source by have ht0 := t.2.2.1; rw [← h1.2, ← hθ] at ht0; exact ht0).1
      let i : Fin (p + 1) := ⟨t.1.2.2.1, hw⟩
      have hi : (φ₁ t.1.1.1).1 i = 0 := by
        have h0 := t.2.2.2; rw [← h1.2, ← hθ] at h0
        change vecAppend (φ₁ t.1.1.1).1 (φ₂ t.1.1.2).1 (Fin.cast h.symm t.1.2.2) = 0 at h0
        rw [show Fin.cast h.symm t.1.2.2 = Fin.castAdd q i from Fin.ext rfl] at h0
        simpa only [vecAppend, Fin.append_left] using h0
      some (bdyMk t.1.1.1 φ₁ i h1.1.choose_spec.1 hx hi, t.1.1.2) else none)
    (fun t₁ t₂ hs => by
      by_cases hw₂ : t₂.1.2.2.1 < p + 1
      · have hw₁ : t₁.1.2.2.1 < p + 1 := (isLeftBdy_wellDef h hs).mpr hw₂
        rw [dif_pos hw₁, dif_pos hw₂]
        obtain ⟨hpt, U, hU, hpU, hsub, hiff⟩ := hs
        have hmk0 : ∀ (t : BoundaryBranch MN) (hw : t.1.2.2.1 < p + 1),
            (t.2.1.choose_spec.1.choose t.1.1.1).1 ⟨t.1.2.2.1, hw⟩ = 0 := fun t hw => by
          have h1 := t.2.1.choose_spec
          have hθ : prodChartCorner h1.1.choose h1.1.choose_spec.2.choose = t.2.1.choose :=
            h1.1.choose_spec.2.choose_spec.2.symm
          have h0 := t.2.2.2; rw [← h1.2, ← hθ] at h0
          change vecAppend (h1.1.choose t.1.1.1).1 (h1.1.choose_spec.2.choose t.1.1.2).1
            (Fin.cast h.symm t.1.2.2) = 0 at h0
          rw [show Fin.cast h.symm t.1.2.2 = Fin.castAdd q ⟨t.1.2.2.1, hw⟩ from Fin.ext rfl] at h0
          simpa only [vecAppend, Fin.append_left] using h0
        have hmkS : ∀ (t : BoundaryBranch MN), t.1.1.1 ∈ t.2.1.choose_spec.1.choose.source :=
          fun t => (show t.1.1 ∈ t.2.1.choose_spec.1.choose.source ×ˢ
              t.2.1.choose_spec.1.choose_spec.2.choose.source by
            have ht0 := t.2.2.1
            rw [← t.2.1.choose_spec.2, ← t.2.1.choose_spec.1.choose_spec.2.choose_spec.2.symm] at ht0
            exact ht0).1
        let b₁ : BoundaryBranch M := ⟨(t₁.1.1.1, t₁.2.1.choose_spec.1.choose, ⟨t₁.1.2.2.1, hw₁⟩),
          t₁.2.1.choose_spec.1.choose_spec.1, hmkS t₁, hmk0 t₁ hw₁⟩
        let b₂ : BoundaryBranch M := ⟨(t₂.1.1.1, t₂.2.1.choose_spec.1.choose, ⟨t₂.1.2.2.1, hw₂⟩),
          t₂.2.1.choose_spec.1.choose_spec.1, hmkS t₂, hmk0 t₂ hw₂⟩
        have hrel : SameBoundaryBranch b₁ b₂ := by
          refine ⟨congr_arg (fun z : M.Carrier × N.Carrier => z.1) hpt,
            (fun x => (x, t₁.1.1.2)) ⁻¹' U,
            hU.preimage (@Continuous.prodMk_left _ _ M.top N.top t₁.1.1.2),
            (show (t₁.1.1.1, t₁.1.1.2) ∈ U from hpU),
            fun x hx => ?_, fun x hx => ?_⟩
          · have h1 := t₁.2.1.choose_spec; have h2 := t₂.2.1.choose_spec
            have hs1 : (x, t₁.1.1.2) ∈ h1.1.choose.source ×ˢ h1.1.choose_spec.2.choose.source := by
              have hm := (hsub hx).1
              rw [← h1.2, ← h1.1.choose_spec.2.choose_spec.2.symm] at hm; exact hm
            have hs2 : (x, t₁.1.1.2) ∈ h2.1.choose.source ×ˢ h2.1.choose_spec.2.choose.source := by
              have hm := (hsub hx).2
              rw [← h2.2, ← h2.1.choose_spec.2.choose_spec.2.symm] at hm; exact hm
            exact ⟨hs1.1, hs2.1⟩
          · have h0 := hiff (x, t₁.1.1.2) hx
            have h1 := t₁.2.1.choose_spec; have h2 := t₂.2.1.choose_spec
            have heval : ∀ (t : BoundaryBranch MN) (hw : t.1.2.2.1 < p + 1),
                (t.1.2.1 (x, t₁.1.1.2)).1 t.1.2.2 =
                  (t.2.1.choose_spec.1.choose x).1 ⟨t.1.2.2.1, hw⟩ := fun t hw => by
              let ht := t.2.1.choose_spec
              let φa := ht.1.choose
              let φb := ht.1.choose_spec.2.choose
              have hstep1 : (t.1.2.1 (x, t₁.1.1.2)).1 t.1.2.2 =
                  ((t.2.1.choose.transHomeomorph (quadCastHomeo h)) (x, t₁.1.1.2)).1 t.1.2.2 :=
                congr_arg (fun ψ : OpenPartialHomeomorph MN.Carrier (Quadrant (p + q + 1)) =>
                  (ψ (x, t₁.1.1.2)).1 t.1.2.2) ht.2.symm
              have hstep2 : ((t.2.1.choose.transHomeomorph (quadCastHomeo h)) (x, t₁.1.1.2)).1
                  t.1.2.2 = (t.2.1.choose (x, t₁.1.1.2)).1 (Fin.cast h.symm t.1.2.2) := rfl
              have hstep3 : (t.2.1.choose (x, t₁.1.1.2)).1 (Fin.cast h.symm t.1.2.2) =
                  (prodChartCorner φa φb (x, t₁.1.1.2)).1 (Fin.cast h.symm t.1.2.2) :=
                congr_arg (fun ψ : OpenPartialHomeomorph (M.Carrier × N.Carrier)
                    (Quadrant (p + 1 + q)) =>
                  (ψ (x, t₁.1.1.2)).1 (Fin.cast h.symm t.1.2.2)) ht.1.choose_spec.2.choose_spec.2
              rw [hstep1, hstep2, hstep3]
              change vecAppend (φa x).1 (φb t₁.1.1.2).1 (Fin.cast h.symm t.1.2.2) = _
              rw [show Fin.cast h.symm t.1.2.2 = Fin.castAdd q ⟨t.1.2.2.1, hw⟩ from Fin.ext rfl]
              simp only [vecAppend, Fin.append_left]; rfl
            have he1 := heval t₁ hw₁
            have he2 := heval t₂ hw₂
            change (h1.1.choose x).1 ⟨t₁.1.2.2.1, hw₁⟩ = 0 ↔
              (h2.1.choose x).1 ⟨t₂.1.2.2.1, hw₂⟩ = 0
            rwa [he1, he2] at h0
        exact congr_arg some (Prod.ext (Quotient.sound hrel)
          (congr_arg (fun z : M.Carrier × N.Carrier => z.2) hpt))
      · have hw₁ : ¬ t₁.1.2.2.1 < p + 1 := fun h1 => hw₂ ((isLeftBdy_wellDef h hs).mp h1)
        rw [dif_neg hw₁, dif_neg hw₂])

lemma bdyProdLeftInvOpt_isSome {p q : ℕ} (M : CornerManifold (p + 1)) (N : CornerManifold q)
    (w : bdyProdLeftSet M N (Nat.succ_add p q)) :
    (bdyProdLeftInvOpt M N w.1).isSome :=
  Quotient.inductionOn w.1 (fun t (hw : t.1.2.2.1 < p + 1) => by
    unfold bdyProdLeftInvOpt; dsimp only [Quotient.lift_mk]; rw [dif_pos hw]; rfl) w.2

noncomputable def bdyProdLeftInvFun {p q : ℕ} (M : CornerManifold (p + 1)) (N : CornerManifold q)
    (w : bdyProdLeftSet M N (Nat.succ_add p q)) : BdyCarrier M × N.Carrier :=
  (bdyProdLeftInvOpt M N w.1).get (bdyProdLeftInvOpt_isSome M N w)

noncomputable def bdyProdLeftToFun {p q : ℕ} (M : CornerManifold (p + 1)) (N : CornerManifold q) :
    BdyCarrier M × N.Carrier → bdyProdLeftSet M N (Nat.succ_add p q)
  | (z, y) => ⟨bdyProdLeftMap M N (Nat.succ_add p q) (z, y),
      Quotient.inductionOn z fun t => t.1.2.2.2⟩

lemma bdyProdLeftInvFun_spec {p q : ℕ} (M : CornerManifold (p + 1)) (N : CornerManifold q)
    (t : BoundaryBranch (cornerReindex (Nat.succ_add p q) (cornerProd M N)))
    (hw : t.1.2.2.1 < p + 1)
    (φ₁ : OpenPartialHomeomorph M.Carrier (Quadrant (p + 1))) (hφ₁ : φ₁ ∈ M.atlas)
    (φ₂ : OpenPartialHomeomorph N.Carrier (Quadrant q))
    (hteq : (prodChartCorner φ₁ φ₂).transHomeomorph (quadCastHomeo (Nat.succ_add p q)) = t.1.2.1)
    (hx : t.1.1.1 ∈ φ₁.source)
    (hi : (φ₁ t.1.1.1).1 ⟨t.1.2.2.1, hw⟩ = 0) :
    bdyProdLeftInvFun M N
      ⟨Quotient.mk (bdySetoid (cornerReindex (Nat.succ_add p q) (cornerProd M N))) t, hw⟩ =
      (bdyMk t.1.1.1 φ₁ ⟨t.1.2.2.1, hw⟩ hφ₁ hx hi, t.1.1.2) := by
  let h := Nat.succ_add p q
  let MN := cornerReindex h (cornerProd M N)
  have h1 := t.2.1.choose_spec
  let ψ₁ := h1.1.choose; have hψ₁ := h1.1.choose_spec.1
  let ψ₂ := h1.1.choose_spec.2.choose
  have hψ : prodChartCorner ψ₁ ψ₂ = t.2.1.choose := h1.1.choose_spec.2.choose_spec.2.symm
  have hxy' : t.1.1 ∈ ψ₁.source ×ˢ ψ₂.source := by
    have ht0 := t.2.2.1; rw [← h1.2, ← hψ] at ht0; exact ht0
  let i : Fin (p + 1) := ⟨t.1.2.2.1, hw⟩
  have hi' : (ψ₁ t.1.1.1).1 i = 0 := by
    have h0 := t.2.2.2; rw [← h1.2, ← hψ] at h0
    change vecAppend (ψ₁ t.1.1.1).1 (ψ₂ t.1.1.2).1 (Fin.cast h.symm t.1.2.2) = 0 at h0
    rw [show Fin.cast h.symm t.1.2.2 = Fin.castAdd q i from Fin.ext rfl] at h0
    simpa only [vecAppend, Fin.append_left] using h0
  have hopt : bdyProdLeftInvOpt M N (Quotient.mk (bdySetoid MN) t) =
      some (bdyMk t.1.1.1 ψ₁ i hψ₁ hxy'.1 hi', t.1.1.2) := by
    unfold bdyProdLeftInvOpt; dsimp only [Quotient.lift_mk]; exact dif_pos hw
  have hinv : bdyProdLeftInvFun M N ⟨Quotient.mk (bdySetoid MN) t, hw⟩ =
      (bdyMk t.1.1.1 ψ₁ i hψ₁ hxy'.1 hi', t.1.1.2) :=
    Option.some_injective _ ((Option.some_get _).trans hopt)
  refine hinv.trans (Prod.ext (Quotient.sound ⟨rfl, ψ₁.source ∩ φ₁.source,
    ψ₁.open_source.inter φ₁.open_source, ⟨hxy'.1, hx⟩, fun _ hx' => hx', fun x' _ => ?_⟩) rfl)
  have hv := congr_arg (fun η => (η (x', t.1.1.2)).1 t.1.2.2) (h1.2.trans hteq.symm)
  rw [← hψ] at hv
  change vecAppend (ψ₁ x').1 (ψ₂ t.1.1.2).1 (Fin.cast h.symm t.1.2.2) =
    vecAppend (φ₁ x').1 (φ₂ t.1.1.2).1 (Fin.cast h.symm t.1.2.2) at hv
  rw [show Fin.cast h.symm t.1.2.2 = Fin.castAdd q i from Fin.ext rfl] at hv
  simp only [vecAppend, Fin.append_left] at hv
  exact (congr_arg (· = 0) hv).to_iff

lemma bdyProdLeft_rightInv {p q : ℕ} (M : CornerManifold (p + 1)) (N : CornerManifold q) :
    Function.RightInverse (bdyProdLeftInvFun M N) (bdyProdLeftToFun M N) :=
  fun ⟨w, hw⟩ => Subtype.ext <|
    Quotient.inductionOn w (fun t (hw : t.1.2.2.1 < p + 1) => by
      let h := Nat.succ_add p q
      let MN := cornerReindex h (cornerProd M N)
      obtain ⟨_, ⟨φ₁, hφ₁, φ₂, hφ₂, rfl⟩, hteq⟩ := t.2.1
      have hxy : t.1.1 ∈ φ₁.source ×ˢ φ₂.source := by
        have ht0 := t.2.2.1; rw [← hteq] at ht0; exact ht0
      let i : Fin (p + 1) := ⟨t.1.2.2.1, hw⟩
      have hi : (φ₁ t.1.1.1).1 i = 0 := by
        have h0 := t.2.2.2; rw [← hteq] at h0
        change vecAppend (φ₁ t.1.1.1).1 (φ₂ t.1.1.2).1 (Fin.cast h.symm t.1.2.2) = 0 at h0
        rw [show Fin.cast h.symm t.1.2.2 = Fin.castAdd q i from Fin.ext rfl] at h0
        simpa only [vecAppend, Fin.append_left] using h0
      have hinv := bdyProdLeftInvFun_spec M N t hw φ₁ hφ₁ φ₂ hteq hxy.1 hi
      change (bdyProdLeftToFun M N (bdyProdLeftInvFun M N ⟨Quotient.mk (bdySetoid MN) t, hw⟩)).1 = _
      rw [hinv]
      change bdyProdLeftMap M N h (bdyMk t.1.1.1 φ₁ i hφ₁ hxy.1 hi, t.1.1.2) = _
      rw [bdyProdLeftMap_mk h hφ₁ hφ₂ hxy.1 hxy.2 i hi]
      refine Quotient.sound ⟨rfl, φ₁.source ×ˢ φ₂.source,
        @IsOpen.prod _ _ M.top N.top _ _ φ₁.open_source φ₂.open_source,
        hxy, fun r hr => ⟨hr, hteq ▸ hr⟩, fun r _ => ?_⟩
      have hv := congr_arg (fun ψ => (ψ r).1 t.1.2.2) hteq
      have hci : Fin.cast h (Fin.castAdd q i) = t.1.2.2 := Fin.ext rfl
      dsimp only; rw [hci]; exact (congr_arg (· = 0) hv).to_iff) hw

lemma bdyProdLeft_leftInv {p q : ℕ} (M : CornerManifold (p + 1)) (N : CornerManifold q) :
    Function.LeftInverse (bdyProdLeftInvFun M N) (bdyProdLeftToFun M N) :=
  fun ⟨z, y⟩ => Quotient.inductionOn z fun t => by
    let h : p + 1 + q = p + q + 1 := Nat.succ_add p q
    let MN := cornerReindex h (cornerProd M N)
    rcases t with ⟨⟨x, φ₁, i⟩, hφ₁, hx, hi⟩
    let cN := N.cover y
    let θ := (prodChartCorner φ₁ cN.choose).transHomeomorph (quadCastHomeo h)
    have hθ : θ ∈ MN.atlas :=
      ⟨prodChartCorner φ₁ cN.choose, ⟨φ₁, hφ₁, cN.choose, cN.choose_spec.1, rfl⟩, rfl⟩
    let r := Fin.cast h (Fin.castAdd q i)
    have hr0 : (θ (x, y)).1 r = 0 := by
      change vecAppend (φ₁ x).1 (cN.choose y).1 (Fin.cast h.symm r) = 0
      simpa [r, vecAppend] using hi
    let tb : BoundaryBranch MN := ⟨((x, y), θ, r), hθ, ⟨hx, cN.choose_spec.2⟩, hr0⟩
    have hw : tb.1.2.2.1 < p + 1 := i.2
    have hto : bdyProdLeftToFun M N (bdyMk x φ₁ i hφ₁ hx hi, y) =
        ⟨Quotient.mk (bdySetoid MN) tb, hw⟩ :=
      Subtype.ext (bdyProdLeftMap_mk h hφ₁ cN.choose_spec.1 hx cN.choose_spec.2 i hi)
    change bdyProdLeftInvFun M N (bdyProdLeftToFun M N (bdyMk x φ₁ i hφ₁ hx hi, y)) =
      (bdyMk x φ₁ i hφ₁ hx hi, y)
    rw [hto]
    exact bdyProdLeftInvFun_spec M N tb hw φ₁ hφ₁ cN.choose rfl hx hi

lemma bdyProdLeft_chart {p q : ℕ} (M : CornerManifold (p + 1)) (N : CornerManifold q)
    (φ₁ : OpenPartialHomeomorph M.Carrier (Quadrant (p + 1))) (hφ₁ : φ₁ ∈ M.atlas)
    (φ₂ : OpenPartialHomeomorph N.Carrier (Quadrant q)) (hφ₂ : φ₂ ∈ N.atlas)
    (i : Fin (p + 1)) (u : Quadrant (p + q)) :
    let h := Nat.succ_add p q
    let MN := cornerReindex h (cornerProd M N)
    let r := Fin.cast h (Fin.castAdd q i)
    let θ := (prodChartCorner φ₁ φ₂).transHomeomorph (quadCastHomeo h)
    let hθ : θ ∈ MN.atlas := ⟨prodChartCorner φ₁ φ₂, ⟨φ₁, hφ₁, φ₂, hφ₂, rfl⟩, rfl⟩
    let uL : Quadrant p := ⟨vecLeft u.1, vecLeft_mem_quadrant u.2⟩
    let uR : Quadrant q := ⟨vecRight u.1, vecRight_mem_quadrant u.2⟩
    (u ∈ @bdyChartTgt (p + q) MN θ r ↔ uL ∈ bdyChartTgt φ₁ i ∧ uR ∈ φ₂.target) ∧
    ∀ (hu : u ∈ @bdyChartTgt (p + q) MN θ r) (hu1 : uL ∈ bdyChartTgt φ₁ i),
      bdyProdLeftMap M N h (bdyPtOf φ₁ hφ₁ i uL hu1, φ₂.symm uR) =
        @bdyPtOf (p + q) MN θ hθ r u hu := by
  intro h MN r θ hθ uL uR
  have hins := castAdd_insertNth_append i uL.1 uR.1 h
  rw [vecAppend_split] at hins
  have hemb : (bdyFaceEmb r u).1 ∘ Fin.cast h =
      vecAppend (Fin.insertNth (α := fun _ => ℝ) i 0 uL.1) uR.1 := by
    ext s; simpa [bdyFaceEmb, r] using congr_fun hins (Fin.cast h s)
  have hTiff : u ∈ @bdyChartTgt (p + q) MN θ r ↔ uL ∈ bdyChartTgt φ₁ i ∧ uR ∈ φ₂.target := by
    change (⟨vecLeft ((bdyFaceEmb r u).1 ∘ Fin.cast h), _⟩ : Quadrant (p + 1)) ∈ φ₁.target ∧
      (⟨vecRight ((bdyFaceEmb r u).1 ∘ Fin.cast h), _⟩ : Quadrant q) ∈ φ₂.target ↔ _
    simp only [hemb, vecLeft_append, vecRight_append]; rfl
  refine ⟨hTiff, fun hu hu1 => ?_⟩
  have hu2 : uR ∈ φ₂.target := (hTiff.mp hu).2
  have hsym : θ.symm (bdyFaceEmb r u) = (φ₁.symm (bdyFaceEmb i uL), φ₂.symm uR) := by
    change (φ₁.symm ⟨vecLeft ((bdyFaceEmb r u).1 ∘ Fin.cast h), _⟩,
      φ₂.symm ⟨vecRight ((bdyFaceEmb r u).1 ∘ Fin.cast h), _⟩) = _
    simp only [hemb, vecLeft_append, vecRight_append]; rfl
  have hi0 : (φ₁ (φ₁.symm (bdyFaceEmb i uL))).1 i = 0 := by
    rw [φ₁.right_inv hu1]; exact Fin.insertNth_apply_same (α := fun _ => ℝ) i 0 uL.1
  refine (bdyProdLeftMap_mk h hφ₁ hφ₂ (φ₁.map_target hu1) (φ₂.map_target hu2) i hi0).trans ?_
  exact Quotient.sound ⟨hsym.symm, θ.source, θ.open_source,
    ⟨φ₁.map_target hu1, φ₂.map_target hu2⟩,
    fun _ hx => ⟨hx, hx⟩, fun _ _ => Iff.rfl⟩

noncomputable def bdyProdLeftDiffeo {p q : ℕ} (M : CornerManifold (p + 1)) (N : CornerManifold q) :
    CornerDiffeo (cornerProd (bdyManifold M) N)
      (cornerOpenSub (bdyManifold (cornerReindex (Nat.succ_add p q) (cornerProd M N)))
        (bdyProdLeftSet M N (Nat.succ_add p q))
        (isClopen_bdyProdLeftSet M N (Nat.succ_add p q)).2) := by
  let h : p + 1 + q = p + q + 1 := Nat.succ_add p q
  let MN := cornerReindex h (cornerProd M N)
  let L := bdyProdLeftSet M N h
  have hoL : IsOpen L := (isClopen_bdyProdLeftSet M N h).2
  let toF := bdyProdLeftToFun M N
  let invF := bdyProdLeftInvFun M N
  have hli := bdyProdLeft_leftInv M N
  have hri := bdyProdLeft_rightInv M N
  have hmemL : ∀ zy : BdyCarrier M × N.Carrier, bdyProdLeftMap M N h zy ∈ L :=
    fun zy => (toF zy).2
  have hchart := bdyProdLeft_chart M N
  have hto_cont : @Continuous _ _ (cornerProd (bdyManifold M) N).top (bdyManifold MN).top
      (Subtype.val ∘ toF) := by
    rw [continuous_def]; intro S hS; rw [isOpen_iff_mem_nhds]
    rintro ⟨z, y⟩ hzy
    obtain ⟨φ₂, hφ₂, hy⟩ := N.cover y
    refine Quotient.inductionOn z (fun t hzy => ?_) hzy
    rcases t with ⟨⟨x, φ₁, i⟩, hφ₁, hx, hi⟩
    let z₀ := bdyMk x φ₁ i hφ₁ hx hi
    let r := Fin.cast h (Fin.castAdd q i)
    let θ := (prodChartCorner φ₁ φ₂).transHomeomorph (quadCastHomeo h)
    have hθ : θ ∈ MN.atlas := ⟨prodChartCorner φ₁ φ₂, ⟨φ₁, hφ₁, φ₂, hφ₂, rfl⟩, rfl⟩

    let ψ := prodChartCorner (bdyChart φ₁ hφ₁ i z₀) φ₂
    have hback : ∀ (z' : BdyCarrier M) (y' : N.Carrier)
        (hz' : z' ∈ bdyChartSrc φ₁ hφ₁ i) (hy' : y' ∈ φ₂.source)
        (hu : ψ (z', y') ∈ @bdyChartTgt (p + q) MN θ r),
        bdyProdLeftMap M N h (z', y') = bdyPtOf θ hθ r (ψ (z', y')) hu := by
      intro z' y' hz' hy' hu
      have hu1 := ((hchart φ₁ hφ₁ φ₂ hφ₂ i (ψ (z', y'))).1.mp hu).1
      have hfeq := (hchart φ₁ hφ₁ φ₂ hφ₂ i (ψ (z', y'))).2 hu hu1
      have hL_eq : (⟨vecLeft (ψ (z', y')).1, vecLeft_mem_quadrant (ψ (z', y')).2⟩ : Quadrant p) =
          (bdyChart φ₁ hφ₁ i z₀) z' := Subtype.ext (vecLeft_append _ _)
      have hR_eq : (⟨vecRight (ψ (z', y')).1, vecRight_mem_quadrant (ψ (z', y')).2⟩ : Quadrant q) =
          φ₂ y' := Subtype.ext (vecRight_append _ _)
      have hz'eq : bdyPtOf φ₁ hφ₁ i ⟨vecLeft (ψ (z', y')).1, vecLeft_mem_quadrant (ψ (z', y')).2⟩ hu1 = z' := by
        have hl := bdyChart_left_inv hφ₁ i z₀ hz'
        rw [bdyChartInv_eq_ptOf hφ₁ i z₀ (bdyChart_map_source hφ₁ i hz')] at hl
        have hcon : ∀ (v : Quadrant p) (hv : v ∈ bdyChartTgt φ₁ i),
            v = (bdyChart φ₁ hφ₁ i z₀) z' → bdyPtOf φ₁ hφ₁ i v hv = z' := by
          rintro _ hv rfl; exact hl
        exact hcon _ hu1 hL_eq
      have hy'eq : φ₂.symm ⟨vecRight (ψ (z', y')).1, vecRight_mem_quadrant (ψ (z', y')).2⟩ = y' := by
        rw [hR_eq]; exact φ₂.left_inv hy'
      rwa [hz'eq, hy'eq] at hfeq
    have hz₀ : z₀ ∈ bdyChartSrc φ₁ hφ₁ i := ⟨x, hx, hi, rfl⟩
    have hu₀ : ψ (z₀, y) ∈ @bdyChartTgt (p + q) MN θ r := (hchart φ₁ hφ₁ φ₂ hφ₂ i _).1.mpr (by
      have h1 : (⟨vecLeft (ψ (z₀, y)).1, vecLeft_mem_quadrant (ψ (z₀, y)).2⟩ : Quadrant p) =
          (bdyChart φ₁ hφ₁ i z₀) z₀ := Subtype.ext (vecLeft_append _ _)
      have h2 : (⟨vecRight (ψ (z₀, y)).1, vecRight_mem_quadrant (ψ (z₀, y)).2⟩ : Quadrant q) =
          φ₂ y := Subtype.ext (vecRight_append _ _)
      exact ⟨h1.symm ▸ bdyChart_map_source hφ₁ i hz₀, h2.symm ▸ φ₂.map_source hy⟩)
    refine mem_of_superset ((ψ.isOpen_inter_preimage (hS θ hθ r)).mem_nhds
      ⟨⟨hz₀, hy⟩, hu₀, hback z₀ y hz₀ hy hu₀ ▸ hzy⟩) ?_
    rintro ⟨z', y'⟩ ⟨⟨hz', hy'⟩, hu, huS⟩
    change bdyProdLeftMap M N h (z', y') ∈ S; rwa [hback z' y' hz' hy' hu]
  have hinv_cont : Continuous invF := by
    rw [continuous_def]; intro S hS
    suffices IsOpen (Subtype.val '' (toF '' S) : Set (BdyCarrier MN)) by
      rw [isOpen_induced_iff]
      refine ⟨Subtype.val '' (toF '' S), this, ?_⟩
      ext w; simp only [mem_preimage, mem_image, Subtype.val_inj, exists_exists_and_eq_and]
      exact ⟨fun ⟨a, ha, he⟩ => by have := hli a; dsimp only [toF, invF] at he ⊢; rwa [← he, this], fun hw => ⟨invF w, hw, hri w⟩⟩
    rintro _ ⟨_, ⟨φ₁, hφ₁, φ₂, hφ₂, rfl⟩, rfl⟩ r
    by_cases hr : r.1 < p + 1
    · let i : Fin (p + 1) := ⟨r.1, hr⟩
      have hri_eq : r = Fin.cast h (Fin.castAdd q i) := Fin.ext rfl
      rw [hri_eq]
      rw [isOpen_iff_mem_nhds]; rintro u ⟨hu, _, ⟨⟨z, y⟩, hzyS, rfl⟩, hweq⟩
      obtain ⟨hu1, hu2⟩ := (hchart φ₁ hφ₁ φ₂ hφ₂ i u).1.mp hu
      let z₀ := bdyPtOf φ₁ hφ₁ i ⟨vecLeft u.1, vecLeft_mem_quadrant u.2⟩ hu1
      let ψ := prodChartCorner (bdyChart φ₁ hφ₁ i z₀) φ₂
      refine mem_of_superset ((ψ.symm.isOpen_inter_preimage hS).mem_nhds ⟨⟨hu1, hu2⟩, ?_⟩)
        fun v ⟨⟨hv1, hv2⟩, hvS⟩ => ?_
      · have hfeq := (hchart φ₁ hφ₁ φ₂ hφ₂ i u).2 hu hu1
        have hinj : (z₀, φ₂.symm ⟨vecRight u.1, _⟩) = (z, y) :=
          hli.injective (Subtype.ext (hfeq.trans hweq.symm))
        have hsym : ψ.symm u = (z₀, φ₂.symm ⟨vecRight u.1, _⟩) := Prod.ext (dif_pos hu1) rfl
        show ψ.symm u ∈ S; rwa [hsym, hinj]
      · have hv := (hchart φ₁ hφ₁ φ₂ hφ₂ i v).1.mpr ⟨hv1, hv2⟩
        have hsym : ψ.symm v = (bdyPtOf φ₁ hφ₁ i _ hv1, φ₂.symm ⟨vecRight v.1, _⟩) :=
          Prod.ext (dif_pos hv1) rfl
        change ψ.symm v ∈ S at hvS; rw [hsym] at hvS
        let pt : BdyCarrier M × N.Carrier := (bdyPtOf φ₁ hφ₁ i ⟨vecLeft v.1, vecLeft_mem_quadrant v.2⟩ hv1, φ₂.symm ⟨vecRight v.1, vecRight_mem_quadrant v.2⟩)
        exact ⟨hv, toF pt, mem_image_of_mem toF hvS, (hchart φ₁ hφ₁ φ₂ hφ₂ i v).2 hv hv1⟩
    · convert isOpen_empty using 1; ext u
      simp only [mem_ofPred_eq, mem_image, mem_empty_iff_false, iff_false]
      rintro ⟨hu, _, ⟨z, _, rfl⟩, hweq⟩
      have hwL : (toF z).1 ∈ L := (toF z).2
      change (toF z).1 = _ at hweq; rw [hweq] at hwL; exact hr hwL
  refine ⟨toF, invF, hli, hri,
    isCornerSmoothMap_codRestrict hoL ⟨hto_cont, ?_⟩ hmemL, ⟨hinv_cont, ?_⟩⟩
  · rintro _ ⟨_, ⟨φ₁, hφ₁, i, z₀, rfl⟩, φ₂, hφ₂, rfl⟩ _ ⟨θ₂', hθ₂', r₂, w₂, rfl⟩
    by_cases hneN : Nonempty N.Carrier
    · obtain ⟨y₀⟩ := hneN
      let r := Fin.cast h (Fin.castAdd q i)
      let θ₁ := (prodChartCorner φ₁ φ₂).transHomeomorph (quadCastHomeo h)
      have hθ₁ : θ₁ ∈ MN.atlas := ⟨prodChartCorner φ₁ φ₂, ⟨φ₁, hφ₁, φ₂, hφ₂, rfl⟩, rfl⟩
      let w₀ := bdyProdLeftMap M N h (z₀, y₀)
      obtain ⟨g, hg, heq⟩ := bdyChart_compat hθ₁ hθ₂' r r₂ w₀ w₂
      have hpt : ∀ (u : Quadrant (p + q))
          (hu : u ∈ (prodChartCorner (bdyChart φ₁ hφ₁ i z₀) φ₂).target),
          bdyProdLeftMap M N h ((prodChartCorner (bdyChart φ₁ hφ₁ i z₀) φ₂).symm u) =
            bdyChartInv θ₁ hθ₁ r w₀ u := fun u hu => by
        have huT := (hchart φ₁ hφ₁ φ₂ hφ₂ i u).1.mpr hu
        rw [bdyChartInv_eq_ptOf hθ₁ r w₀ huT]
        convert (hchart φ₁ hφ₁ φ₂ hφ₂ i u).2 huT hu.1 using 2
        exact Prod.ext (dif_pos hu.1) rfl
      have hmem2 : ∀ u (hu : u ∈ (prodChartCorner (bdyChart φ₁ hφ₁ i z₀) φ₂).target ∧
          bdyProdLeftMap M N h ((prodChartCorner (bdyChart φ₁ hφ₁ i z₀) φ₂).symm u) ∈
            (bdyChart θ₂' hθ₂' r₂ w₂).source),
          u ∈ @bdyChartTgt (p + q) MN θ₁ r ∧
            bdyChartInv θ₁ hθ₁ r w₀ u ∈ (bdyChart θ₂' hθ₂' r₂ w₂).source :=
        fun u hu => ⟨(hchart φ₁ hφ₁ φ₂ hφ₂ i u).1.mpr hu.1, hpt u hu.1 ▸ hu.2⟩
      exact ⟨g, isCornerSmoothOn_mono hg (image_mono fun u hu => hmem2 u hu),
        fun u hu => (heq u (hmem2 u hu)).trans (by congr 2; exact (hpt u hu.1).symm)⟩
    · have : IsEmpty N.Carrier := not_nonempty_iff.mp hneN
      exact ⟨0, fun _ ⟨u, hu, _⟩ =>
          isEmptyElim (φ₂.symm ⟨vecRight u.1, vecRight_mem_quadrant u.2⟩),
        fun u _ => isEmptyElim (φ₂.symm ⟨vecRight u.1, vecRight_mem_quadrant u.2⟩)⟩
  · rintro _ ⟨hneL, _, ⟨_, ⟨_, ⟨φ₁, hφ₁, φ₂, hφ₂, rfl⟩, rfl⟩, r, w₁, rfl⟩, rfl⟩
      _ ⟨_, ⟨η₁, hη₁, i₂, z₂, rfl⟩, η₂, hη₂, rfl⟩
    let θ₁ := (prodChartCorner φ₁ φ₂).transHomeomorph (quadCastHomeo h)
    have hθ₁ : θ₁ ∈ MN.atlas := ⟨_, ⟨φ₁, hφ₁, φ₂, hφ₂, rfl⟩, rfl⟩
    by_cases hr : r.1 < p + 1
    · let i : Fin (p + 1) := ⟨r.1, hr⟩
      let r' := Fin.cast h (Fin.castAdd q i)
      have hri_eq : r = r' := Fin.ext rfl
      revert w₁; rw [hri_eq]; intro w₁
      let A := prodChartCorner (bdyChart φ₁ hφ₁ i z₂) φ₂
      let B := prodChartCorner (bdyChart η₁ hη₁ i₂ z₂) η₂
      obtain ⟨g, hg, heq⟩ := ((cornerProd (bdyManifold M) N).compat A
        ⟨_, ⟨φ₁, hφ₁, i, z₂, rfl⟩, φ₂, hφ₂, rfl⟩ B
        ⟨_, ⟨η₁, hη₁, i₂, z₂, rfl⟩, η₂, hη₂, rfl⟩).1
      have hrel : ∀ u (hu : u ∈ @bdyChartTgt (p + q) MN θ₁ r')
          (huL : @bdyPtOf (p + q) MN θ₁ hθ₁ r' u hu ∈ L),
          u ∈ A.target ∧ invF ⟨@bdyPtOf (p + q) MN θ₁ hθ₁ r' u hu, huL⟩ = A.symm u :=
        fun u hu huL => by
          have huA : u ∈ A.target := (hchart φ₁ hφ₁ φ₂ hφ₂ i u).1.mp hu
          have hsym : A.symm u = (bdyPtOf φ₁ hφ₁ i _ huA.1, φ₂.symm _) :=
            Prod.ext (dif_pos huA.1) rfl
          have hto : toF (A.symm u) = ⟨@bdyPtOf (p + q) MN θ₁ hθ₁ r' u hu, huL⟩ :=
            Subtype.ext (by rw [hsym]; exact (hchart φ₁ hφ₁ φ₂ hφ₂ i u).2 hu huA.1)
          exact ⟨huA, by rw [← hto]; exact hli (A.symm u)⟩
      refine ⟨g, isCornerSmoothOn_mono hg (image_mono fun u hu => ?_), fun u hu => ?_⟩
      · have hs := openSubChart_symm_coe hoL hneL (bdyChart θ₁ hθ₁ r' w₁) hu.1.2
        have hpe := bdyChartInv_eq_ptOf hθ₁ r' w₁ hu.1.1
        have h1 : @bdyPtOf (p + q) MN θ₁ hθ₁ r' u hu.1.1 ∈ L := hpe ▸ hu.1.2
        obtain ⟨huA, hinv⟩ := hrel u hu.1.1 h1
        have hsub_eq : ((openSubChart hoL hneL (bdyChart θ₁ hθ₁ r' w₁)).symm u) =
            ⟨@bdyPtOf (p + q) MN θ₁ hθ₁ r' u hu.1.1, h1⟩ := Subtype.ext (hs.trans hpe)
        have h2 : invF ((openSubChart hoL hneL (bdyChart θ₁ hθ₁ r' w₁)).symm u) ∈ B.source := hu.2
        rw [hsub_eq, hinv] at h2; exact ⟨huA, h2⟩
      · have hs := openSubChart_symm_coe hoL hneL (bdyChart θ₁ hθ₁ r' w₁) hu.1.2
        have hpe := bdyChartInv_eq_ptOf hθ₁ r' w₁ hu.1.1
        have h1 : @bdyPtOf (p + q) MN θ₁ hθ₁ r' u hu.1.1 ∈ L := hpe ▸ hu.1.2
        obtain ⟨huA, hinv⟩ := hrel u hu.1.1 h1
        have hsub_eq : ((openSubChart hoL hneL (bdyChart θ₁ hθ₁ r' w₁)).symm u) =
            ⟨@bdyPtOf (p + q) MN θ₁ hθ₁ r' u hu.1.1, h1⟩ := Subtype.ext (hs.trans hpe)
        have h2 : invF ((openSubChart hoL hneL (bdyChart θ₁ hθ₁ r' w₁)).symm u) ∈ B.source := hu.2
        rw [hsub_eq, hinv] at h2
        refine (heq u ⟨huA, h2⟩).trans ?_
        change (B (A.symm u)).1 = (B (invF ((openSubChart hoL hneL (bdyChart θ₁ hθ₁ r' w₁)).symm u))).1
        rw [hsub_eq, hinv]
    · refine ⟨0, fun _ ⟨u, hu, _⟩ => ?_, fun u hu => ?_⟩ <;>
        (have : @bdyPtOf (p + q) MN θ₁ hθ₁ r u hu.1.1 ∈ L :=
           (bdyChartInv_eq_ptOf hθ₁ r w₁ hu.1.1) ▸ hu.1.2
         exact absurd this hr)

lemma clopenSum_diffeo {k : ℕ} (M : CornerManifold k) {U : Set M.Carrier} (hU : IsClopen U) :
    Nonempty (∃ d : CornerDiffeo (cornerSum (cornerOpenSub M U hU.2)
        (cornerOpenSub M Uᶜ hU.1.isOpen_compl)) M,
      ∀ z, d.toFun z = Sum.elim Subtype.val Subtype.val z) := by
  let L := cornerOpenSub M U hU.2
  let R := cornerOpenSub M Uᶜ hU.1.isOpen_compl
  let toF : L.Carrier ⊕ R.Carrier → M.Carrier := Sum.elim Subtype.val Subtype.val
  classical
  let invF : M.Carrier → L.Carrier ⊕ R.Carrier := fun p =>
    if hp : p ∈ U then Sum.inl ⟨p, hp⟩ else Sum.inr ⟨p, hp⟩
  refine ⟨⟨{
    toFun := toF, invFun := invF
    left_inv := fun z => match z with
      | Sum.inl x => by dsimp only [toF, invF, Sum.elim_inl]; exact dif_pos x.2
      | Sum.inr y => by dsimp only [toF, invF, Sum.elim_inr]; exact dif_neg y.2
    right_inv := fun p => by dsimp only [toF, invF]; split_ifs <;> rfl
    smooth_to := ⟨continuous_subtype_val.sumElim continuous_subtype_val, by
      rintro _ (⟨_, ⟨hne, φ₁, h₁, rfl⟩, rfl⟩ | ⟨_, ⟨hne, φ₁, h₁, rfl⟩, rfl⟩) φ₂ h₂
      · obtain ⟨g, hg, heq⟩ := (M.compat φ₁ h₁ φ₂ h₂).1
        refine ⟨g, isCornerSmoothOn_mono hg (image_mono fun u hu =>
            ⟨hu.1.1.1, by change id _ ∈ φ₂.source; rw [← openSubChart_symm_coe hU.2 hne φ₁ hu.1.1.2]; exact hu.2⟩),
          fun u hu => (heq u ⟨hu.1.1.1, by change id _ ∈ φ₂.source; rw [← openSubChart_symm_coe hU.2 hne φ₁ hu.1.1.2]; exact hu.2⟩).trans
            (congr_arg (fun z => (φ₂ z).1) (openSubChart_symm_coe hU.2 hne φ₁ hu.1.1.2).symm)⟩
      · obtain ⟨g, hg, heq⟩ := (M.compat φ₁ h₁ φ₂ h₂).1
        refine ⟨g, isCornerSmoothOn_mono hg (image_mono fun u hu =>
            ⟨hu.1.1.1, by change id _ ∈ φ₂.source; rw [← openSubChart_symm_coe hU.1.isOpen_compl hne φ₁ hu.1.1.2]; exact hu.2⟩),
          fun u hu => (heq u ⟨hu.1.1.1, by change id _ ∈ φ₂.source; rw [← openSubChart_symm_coe hU.1.isOpen_compl hne φ₁ hu.1.1.2]; exact hu.2⟩).trans
            (congr_arg (fun z => (φ₂ z).1) (openSubChart_symm_coe hU.1.isOpen_compl hne φ₁ hu.1.1.2).symm)⟩⟩
    smooth_inv := ⟨by
      refine continuous_def.mpr fun S hS => ?_
      have heq : invF ⁻¹' S = (Subtype.val '' (Sum.inl ⁻¹' S : Set L.Carrier)) ∪
          (Subtype.val '' (Sum.inr ⁻¹' S : Set R.Carrier)) := by
        ext p; by_cases hp : p ∈ U
        · have hi : invF p = Sum.inl ⟨p, hp⟩ := dif_pos hp
          change invF p ∈ S ↔ _; rw [hi]
          exact ⟨fun h => Or.inl ⟨⟨p, hp⟩, h, rfl⟩, fun h => h.elim (fun ⟨x, hx, he⟩ => (show x = ⟨p, hp⟩ from Subtype.ext he) ▸ hx) (fun ⟨y, _, he⟩ => absurd (he ▸ hp) y.2)⟩
        · have hi : invF p = Sum.inr ⟨p, hp⟩ := dif_neg hp
          change invF p ∈ S ↔ _; rw [hi]
          exact ⟨fun h => Or.inr ⟨⟨p, hp⟩, h, rfl⟩, fun h => h.elim (fun ⟨x, _, he⟩ => absurd (he.symm ▸ x.2) hp) (fun ⟨y, hy, he⟩ => (show y = ⟨p, hp⟩ from Subtype.ext he) ▸ hy)⟩
      change IsOpen (invF ⁻¹' S); rw [heq]
      exact (hU.2.isOpenMap_subtype_val _ (hS.preimage continuous_inl)).union
        (hU.1.isOpen_compl.isOpenMap_subtype_val _ (hS.preimage continuous_inr)), by
      rintro φ₁ h₁ _ (⟨_, ⟨hne, φ₂, h₂, rfl⟩, rfl⟩ | ⟨_, ⟨hne, φ₂, h₂, rfl⟩, rfl⟩)
      · obtain ⟨g, hg, heq⟩ := (M.compat φ₁ h₁ φ₂ h₂).1
        have hok : ∀ u (hu : u ∈ φ₁.target ∩ φ₁.symm ⁻¹' (invF ⁻¹' (sumInlChart
            (openSubChart hU.2 hne φ₂)).source)), φ₁.symm u ∈ U ∧ φ₁.symm u ∈ φ₂.source := fun u hu => by
          by_cases hp : φ₁.symm u ∈ U
          · exact ⟨hp, by simpa [invF, hp, sumInlChart, openSubChart] using hu.2.2⟩
          · rcases hu.2.1 with ⟨_, h⟩; simp [invF, hp] at h
        exact ⟨g, isCornerSmoothOn_mono hg (image_mono fun u hu => ⟨hu.1, (hok u hu).2⟩),
          fun u hu => (heq u ⟨hu.1, (hok u hu).2⟩).trans (by
            dsimp only [Function.comp_apply, invF]; rw [dif_pos (hok u hu).1]; rfl)⟩
      · obtain ⟨g, hg, heq⟩ := (M.compat φ₁ h₁ φ₂ h₂).1
        have hok : ∀ u (hu : u ∈ φ₁.target ∩ φ₁.symm ⁻¹' (invF ⁻¹' (sumInrChart
            (openSubChart hU.1.isOpen_compl hne φ₂)).source)),
            φ₁.symm u ∉ U ∧ φ₁.symm u ∈ φ₂.source := fun u hu => by
          by_cases hp : φ₁.symm u ∈ U
          · rcases hu.2.1 with ⟨_, h⟩; simp [invF, hp] at h
          · exact ⟨hp, by simpa [invF, hp, sumInrChart, openSubChart] using hu.2.2⟩
        exact ⟨g, isCornerSmoothOn_mono hg (image_mono fun u hu => ⟨hu.1, (hok u hu).2⟩),
          fun u hu => (heq u ⟨hu.1, (hok u hu).2⟩).trans (by
            dsimp only [Function.comp_apply, invF]; rw [dif_neg (hok u hu).1]; rfl)⟩⟩
  }, fun _ => rfl⟩⟩

lemma bdyProdRightDiffeo_exists {p q : ℕ} (M : CornerManifold p)
    (N : CornerManifold (q + 1)) :
    Nonempty (∃ d : CornerDiffeo (cornerProd M (bdyManifold N))
        (cornerOpenSub (bdyManifold (cornerReindex (Nat.add_succ p q) (cornerProd M N)))
          (bdyProdLeftSet M N (Nat.add_succ p q))ᶜ
          (isClopen_bdyProdLeftSet M N (Nat.add_succ p q)).1.isOpen_compl),
      ∀ xy : M.Carrier × BdyCarrier N,
        bdyProj (cornerReindex (Nat.add_succ p q) (cornerProd M N)) (d.toFun xy).1 =
          (xy.1, bdyProj N xy.2)) := by
  have hcm : q + 1 + p = p + (q + 1) := Nat.add_comm (q + 1) p
  let sw0 := cornerSwapDiffeo N M
  have gen : ∀ (r : ℕ) (hA : p + (q + 1) = r + 1) (hB : q + 1 + p = r + 1)
      (hC : p + q = r) (hD : q + p = r),
      Nonempty (∃ d : CornerDiffeo (cornerReindex hC (cornerProd M (bdyManifold N)))
          (cornerOpenSub (bdyManifold (cornerReindex hA (cornerProd M N)))
            (bdyProdLeftSet M N hA)ᶜ (isClopen_bdyProdLeftSet M N hA).1.isOpen_compl),
        ∀ xy : M.Carrier × BdyCarrier N,
          bdyProj (cornerReindex hA (cornerProd M N)) (d.toFun xy).1 =
            (xy.1, bdyProj N xy.2)) := by
    intro r hA hB hC hD
    let sw : CornerDiffeo (cornerReindex hB (cornerProd N M))
        (cornerReindex hA (cornerProd M N)) :=
      ⟨Prod.swap, Prod.swap, Prod.swap_swap, Prod.swap_swap,
       by
         have t1 : IsCornerSmoothMap (cornerReindex hB (cornerProd N M)) (cornerProd N M) id := isCornerSmoothMap_reindexTo hB _
         have t2 : IsCornerSmoothMap (cornerProd N M) (cornerReindex hcm (cornerProd N M)) id := isCornerSmoothMap_reindexFrom hcm _
         have t3 : IsCornerSmoothMap (cornerReindex hcm (cornerProd N M)) (cornerProd M N) Prod.swap := sw0.smooth_to
         have t4 : IsCornerSmoothMap (cornerProd M N) (cornerReindex hA (cornerProd M N)) id := isCornerSmoothMap_reindexFrom hA _
         exact isCornerSmoothMap_comp t4 (isCornerSmoothMap_comp t3 (isCornerSmoothMap_comp t2 t1)),
       by
         have s1 : IsCornerSmoothMap (cornerReindex hA (cornerProd M N)) (cornerProd M N) id := isCornerSmoothMap_reindexTo hA _
         have s2 : IsCornerSmoothMap (cornerProd M N) (cornerReindex hcm (cornerProd N M)) Prod.swap := sw0.smooth_inv
         have s3 : IsCornerSmoothMap (cornerReindex hcm (cornerProd N M)) (cornerProd N M) id := isCornerSmoothMap_reindexTo hcm _
         have s4 : IsCornerSmoothMap (cornerProd N M) (cornerReindex hB (cornerProd N M)) id := isCornerSmoothMap_reindexFrom hB _
         exact isCornerSmoothMap_comp s4 (isCornerSmoothMap_comp s3 (isCornerSmoothMap_comp s2 s1))⟩
    let bsw := bdyDiffeo sw
    have hLR : ∀ w ∈ bdyProdLeftSet N M hB, bsw.toFun w ∈ (bdyProdLeftSet M N hA)ᶜ :=
      fun w hw => Quotient.inductionOn w (fun t (hw : t.1.2.2.1 < q + 1) => by
        obtain ⟨_, ⟨φ₂, hφ₂, φ₁, hφ₁, rfl⟩, hteq⟩ := t.2.1
        have hyx : t.1.1 ∈ φ₂.source ×ˢ φ₁.source := by have := t.2.2.1; rw [← hteq] at this; exact this
        let j : Fin (q + 1) := ⟨t.1.2.2.1, hw⟩
        have hj : (φ₂ t.1.1.1).1 j = 0 := by
          have h0 := t.2.2.2; rw [← hteq] at h0
          dsimp only [prodChartCorner, quadCastHomeo, quadSplitHomeo, OpenPartialHomeomorph.transHomeomorph_apply, OpenPartialHomeomorph.prod_apply, Function.comp_apply] at h0; change vecAppend (φ₂ t.1.1.1).1 (φ₁ t.1.1.2).1 (Fin.cast hB.symm t.1.2.2) = 0 at h0
          rw [show Fin.cast hB.symm t.1.2.2 = Fin.castAdd p j from Fin.ext rfl] at h0
          simpa only [vecAppend, Fin.append_left] using h0
        have hr'0 : (((prodChartCorner φ₁ φ₂).transHomeomorph (quadCastHomeo hA)) (sw.toFun t.1.1)).1 (Fin.cast hA (Fin.natAdd p j)) = 0 := by
          change vecAppend (φ₁ t.1.1.2).1 (φ₂ t.1.1.1).1 (Fin.cast hA.symm (Fin.cast hA (Fin.natAdd p j))) = 0; simp [vecAppend, hj]
        have hsp := bdyDiffeoFun_spec sw t.2.1
          ⟨prodChartCorner φ₁ φ₂, ⟨φ₁, hφ₁, φ₂, hφ₂, rfl⟩, rfl⟩
          t.2.2.1 ⟨hyx.2, hyx.1⟩ t.2.2.2 hr'0 (φ₂.source ×ˢ φ₁.source)
          (@IsOpen.prod _ _ N.top M.top _ _ φ₂.open_source φ₁.open_source) hyx
          (fun u hu => ⟨hteq ▸ hu, hu.2, hu.1⟩) (fun u _ => by
            rw [← hteq]
            dsimp only [prodChartCorner, quadCastHomeo, quadSplitHomeo, OpenPartialHomeomorph.transHomeomorph_apply, OpenPartialHomeomorph.prod_apply, Function.comp_apply]; change vecAppend (φ₂ u.1).1 (φ₁ u.2).1 (Fin.castAdd p j) = 0 ↔
              vecAppend (φ₁ u.2).1 (φ₂ u.1).1 (Fin.natAdd p j) = 0; simp [vecAppend])
        change bdyDiffeoFun sw (bdyMk t.1.1 t.1.2.1 t.1.2.2 t.2.1 t.2.2.1 t.2.2.2) ∉ bdyProdLeftSet M N hA
        rw [hsp]; change ¬ (p + j.1 < p); omega) hw
    have hRL : ∀ w ∈ (bdyProdLeftSet M N hA)ᶜ, bsw.invFun w ∈ bdyProdLeftSet N M hB :=
      fun w hw => Quotient.inductionOn w (fun t (hw : ¬ t.1.2.2.1 < p) => by
        obtain ⟨_, ⟨φ₁, hφ₁, φ₂, hφ₂, rfl⟩, hteq⟩ := t.2.1
        have hxy : t.1.1 ∈ φ₁.source ×ˢ φ₂.source := by have := t.2.2.1; rw [← hteq] at this; exact this
        let j : Fin (q + 1) := ⟨t.1.2.2.1 - p, by omega⟩
        have hcj : Fin.cast hA.symm t.1.2.2 = Fin.natAdd p j := Fin.ext (by simp [j]; omega)
        have hj : (φ₂ t.1.1.2).1 j = 0 := by
          have h0 := t.2.2.2; rw [← hteq] at h0
          dsimp only [prodChartCorner, quadCastHomeo, quadSplitHomeo, OpenPartialHomeomorph.transHomeomorph_apply, OpenPartialHomeomorph.prod_apply, Function.comp_apply] at h0; change vecAppend (φ₁ t.1.1.1).1 (φ₂ t.1.1.2).1 (Fin.cast hA.symm t.1.2.2) = 0 at h0
          rw [hcj] at h0; simpa [vecAppend] using h0
        have hr'0 : (((prodChartCorner φ₂ φ₁).transHomeomorph (quadCastHomeo hB)) (sw.symm.toFun t.1.1)).1 (Fin.cast hB (Fin.castAdd p j)) = 0 := by
          change vecAppend (φ₂ t.1.1.2).1 (φ₁ t.1.1.1).1 (Fin.cast hB.symm (Fin.cast hB (Fin.castAdd p j))) = 0; simp [vecAppend, hj]
        have hsp := bdyDiffeoFun_spec sw.symm t.2.1
          ⟨prodChartCorner φ₂ φ₁, ⟨φ₂, hφ₂, φ₁, hφ₁, rfl⟩, rfl⟩
          t.2.2.1 ⟨hxy.2, hxy.1⟩ t.2.2.2 hr'0 (φ₁.source ×ˢ φ₂.source)
          (@IsOpen.prod _ _ M.top N.top _ _ φ₁.open_source φ₂.open_source) hxy
          (fun u hu => ⟨hteq ▸ hu, hu.2, hu.1⟩) (fun u _ => by
            rw [← hteq]
            dsimp only [prodChartCorner, quadCastHomeo, quadSplitHomeo, OpenPartialHomeomorph.transHomeomorph_apply, OpenPartialHomeomorph.prod_apply, Function.comp_apply]; change vecAppend (φ₁ u.1).1 (φ₂ u.2).1 (Fin.cast hA.symm t.1.2.2) = 0 ↔
              vecAppend (φ₂ u.2).1 (φ₁ u.1).1 (Fin.castAdd p j) = 0; rw [hcj]; simp [vecAppend])
        change bdyDiffeoFun sw.symm (bdyMk t.1.1 t.1.2.1 t.1.2.2 t.2.1 t.2.2.1 t.2.2.2) ∈ bdyProdLeftSet N M hB
        rw [hsp]; exact j.2) hw
    have ho1 := (isClopen_bdyProdLeftSet N M hB).2
    have ho2 := (isClopen_bdyProdLeftSet M N hA).1.isOpen_compl
    let subD : CornerDiffeo
        (cornerOpenSub (bdyManifold (cornerReindex hB (cornerProd N M))) _ ho1)
        (cornerOpenSub (bdyManifold (cornerReindex hA (cornerProd M N))) _ ho2) :=
      ⟨fun w => ⟨bsw.toFun w.1, hLR w.1 w.2⟩, fun w => ⟨bsw.invFun w.1, hRL w.1 w.2⟩,
       fun w => Subtype.ext (bsw.left_inv w.1), fun w => Subtype.ext (bsw.right_inv w.1),
       isCornerSmoothMap_codRestrict ho2
         (isCornerSmoothMap_comp bsw.smooth_to (isCornerSmoothMap_subtypeVal _ _ ho1)) _,
       isCornerSmoothMap_codRestrict ho1
         (isCornerSmoothMap_comp bsw.smooth_inv (isCornerSmoothMap_subtypeVal _ _ ho2)) _⟩
    subst hD
    let dL := bdyProdLeftDiffeo N M
    let swB := cornerSwapDiffeo M (bdyManifold N)
    have hCeq : hC = Nat.add_comm p q := Subsingleton.elim _ _
    subst hCeq
    have hBeq : hB = Nat.succ_add q p := Subsingleton.elim _ _
    subst hBeq
    refine ⟨⟨(swB.trans dL).trans subD, fun ⟨x, z⟩ => ?_⟩⟩
    have h2 : ∀ zy, (dL.toFun zy).1 = bdyProdLeftMap N M (Nat.succ_add q p) zy := fun _ => rfl
    have h3 : ∀ w, (subD.toFun w).1 = bdyDiffeoFun sw w.1 := fun _ => rfl
    change bdyProj _ (subD.toFun (dL.toFun (swB.toFun (x, z)))).1 = (x, bdyProj N z)
    rw [h3, h2]
    change bdyProj _ (bdyDiffeoFun sw (bdyProdLeftMap N M (Nat.succ_add q p) (z, x))) = (x, bdyProj N z)
    rw [bdyProj_bdyDiffeoFun]; exact Quotient.inductionOn z fun _ => rfl
  obtain ⟨d, hd⟩ := (gen (p + q) (Nat.add_succ p q) (by omega) rfl (Nat.add_comm q p)).some
  exact ⟨⟨(cornerReindexSelf _).trans d, hd⟩⟩
lemma freeGC_add_self {k : ℕ} {X : SmoothManifold} (c : FreeGC k X) : c + c = 0 := by
  ext a; exact CharTwo.add_self_eq_zero (c a)

/-! ### Section 3: Assembly of `stdSystem : GeometricChainSystem stdProducts` & Leibniz -/

noncomputable def prodGen {p q n : ℕ} (h : p + q = n) {X Y : SmoothManifold}
    (s : ChainGen p X) (t : ChainGen q Y) : ChainGen n (smoothProd X Y) :=
  let hpr := isCornerProduct_cornerProd s.dom t.dom
  { dom := cornerReindex h (cornerProd s.dom t.dom)
    compact_dom := @instCompactSpaceProd _ _ s.dom.top t.dom.top s.compact_dom t.compact_dom
    connected_dom := @instConnectedSpaceProd _ _ s.dom.top t.dom.top s.connected_dom t.connected_dom
    map := fun z => (s.map z.1, t.map z.2)
    smooth_map := isSmoothFromCorner_precomp
      (isSmoothFromCorner_pair (isSmoothFromCorner_precomp s.smooth_map hpr.1)
        (isSmoothFromCorner_precomp t.smooth_map hpr.2.1))
      (isCornerSmoothMap_reindexTo h _) }

lemma prodGen_congr {p q n : ℕ} (h : p + q = n) {X Y : SmoothManifold}
    {s₁ s₂ : ChainGen p X} {t₁ t₂ : ChainGen q Y}
    (hs : ChainGenIso s₁ s₂) (ht : ChainGenIso t₁ t₂) :
    ChainGenIso (prodGen h s₁ t₁) (prodGen h s₂ t₂) := by
  subst h; obtain ⟨es, hes⟩ := hs; obtain ⟨et, het⟩ := ht
  exact ⟨((cornerReindexSelf _).symm.trans (cornerDiffeoProd es et)).trans (cornerReindexSelf _),
    fun z => Prod.ext (hes z.1) (het z.2)⟩

noncomputable def prodFree {p q n : ℕ} (h : p + q = n) (X Y : SmoothManifold) :
    FreeGC p X →ₗ[ZMod 2] FreeGC q Y →ₗ[ZMod 2] FreeGC n (smoothProd X Y) :=
  Finsupp.linearCombination (ZMod 2) fun a =>
    Finsupp.linearCombination (ZMod 2) fun b =>
      Quot.liftOn₂ a b (fun s t => singleGen (prodGen h s t))
        (fun _ _ _ hbt => congr_arg (fun q => Finsupp.single q (1 : ZMod 2))
          (Quot.sound (prodGen_congr h (chainGenIso_refl _) hbt)))
        (fun _ _ _ has => congr_arg (fun q => Finsupp.single q (1 : ZMod 2))
          (Quot.sound (prodGen_congr h has (chainGenIso_refl _))))

lemma prodFree_single {p q n : ℕ} (h : p + q = n) {X Y : SmoothManifold}
    (s : ChainGen p X) (t : ChainGen q Y) :
    prodFree h X Y (singleGen s) (singleGen t) = singleGen (prodGen h s t) := by
  simp [prodFree, singleGen]

lemma prodFree_compSum_left {p q n : ℕ} (h : p + q = n) {X Y : SmoothManifold}
    (M : CornerManifold p) [CompactSpace M.Carrier]
    (σ : M.Carrier → X.Carrier) (hσ : IsSmoothFromCorner M X σ) (t : ChainGen q Y) :
    prodFree h X Y (compSum M σ hσ) (singleGen t) =
      @compSum n (smoothProd X Y) (cornerReindex h (cornerProd M t.dom))
        (@instCompactSpaceProd _ _ M.top t.dom.top ‹_› t.compact_dom)
        (fun z => (σ z.1, t.map z.2))
        (isSmoothFromCorner_precomp
          (isSmoothFromCorner_pair
            (isSmoothFromCorner_precomp hσ (isCornerProduct_cornerProd M t.dom).1)
            (isSmoothFromCorner_precomp t.smooth_map (isCornerProduct_cornerProd M t.dom).2.1))
          (isCornerSmoothMap_reindexTo h _)) := by
  subst h
  have := t.compact_dom; have := t.connected_dom
  have := locallyConnected_corner M; have := locallyConnected_corner t.dom
  simp only [compSum, map_sum, LinearMap.sum_apply, prodFree_single]
  let FM := (finite_connectedComponents_corner M).toFinset
  let MN := cornerReindex (rfl : p + q = p + q) (cornerProd M t.dom)
  have : CompactSpace MN.Carrier := @instCompactSpaceProd _ _ M.top t.dom.top ‹_› t.compact_dom
  let FMN := (finite_connectedComponents_corner MN).toFinset
  have hcc : ∀ (x : M.Carrier) (y : t.dom.Carrier),
      @connectedComponent MN.Carrier MN.top (x, y) = connectedComponent x ×ˢ univ := fun x y => by
    have := @connectedComponent_prod _ _ M.top t.dom.top x y
    rw [PreconnectedSpace.connectedComponent_eq_univ y] at this; exact this
  obtain ⟨y₀⟩ := (inferInstance : Nonempty t.dom.Carrier)
  let toE : FM → FMN := fun C => ⟨C.1 ×ˢ univ, by
    obtain ⟨x, hx⟩ := (finite_connectedComponents_corner M).mem_toFinset.mp C.2
    exact (finite_connectedComponents_corner MN).mem_toFinset.mpr ⟨(x, y₀), (hcc x y₀).trans (hx ▸ rfl)⟩⟩
  have hbij : Function.Bijective toE :=
    ⟨fun a b he => Subtype.ext (Set.ext fun x => by have h1 := Set.ext_iff.mp (congr_arg Subtype.val he) (x, y₀); exact ⟨fun h => (h1.mp ⟨h, trivial⟩).1, fun h => (h1.mpr ⟨h, trivial⟩).1⟩), fun E => by
      obtain ⟨⟨x, y⟩, hxy⟩ := (finite_connectedComponents_corner MN).mem_toFinset.mp E.2
      exact ⟨⟨connectedComponent x, (finite_connectedComponents_corner M).mem_toFinset.mpr ⟨x, rfl⟩⟩,
        Subtype.ext ((hcc x y).symm.trans hxy)⟩⟩
  refine Fintype.sum_equiv (Equiv.ofBijective toE hbij) _ _ fun C => ?_
  have hCr := (finite_connectedComponents_corner M).mem_toFinset.mp C.2
  have hoC : IsOpen C.1 := by obtain ⟨x, hx⟩ := hCr; rw [← hx]; exact isOpen_connectedComponent
  have hoE : @IsOpen MN.Carrier MN.top (C.1 ×ˢ univ) :=
    @IsOpen.prod _ _ M.top t.dom.top _ _ hoC isOpen_univ
  let sC := compGen M σ hσ C.1 hCr
  have p1 := isCornerProduct_cornerProd sC.dom t.dom
  have p2 := isCornerProduct_cornerProd M t.dom
  have hsub := isCornerSmoothMap_comp (isCornerSmoothMap_reindexTo rfl (cornerProd M t.dom))
    (isCornerSmoothMap_subtypeVal MN _ hoE)
  exact congr_arg (Finsupp.single · (1 : ZMod 2)) (Quot.sound ⟨{
    toFun := fun z => ⟨(z.1.1, z.2), z.1.2, trivial⟩
    invFun := fun w => (⟨w.1.1, w.2.1⟩, w.1.2)
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    smooth_to := by
      have b0 : IsCornerSmoothMap (cornerReindex (rfl : p + q = p + q) (cornerProd sC.dom t.dom)) (cornerProd sC.dom t.dom) id := isCornerSmoothMap_reindexTo rfl _
      have p1a : IsCornerSmoothMap (cornerProd sC.dom t.dom) sC.dom Prod.fst := p1.1
      have p1b : IsCornerSmoothMap (cornerProd sC.dom t.dom) t.dom Prod.snd := p1.2.1
      have b1 : IsCornerSmoothMap (cornerReindex (rfl : p + q = p + q) (cornerProd sC.dom t.dom)) M (fun z => z.1.1) :=
        isCornerSmoothMap_comp (isCornerSmoothMap_subtypeVal M C.1 hoC) (isCornerSmoothMap_comp (M₁ := cornerReindex (rfl : p + q = p + q) (cornerProd sC.dom t.dom)) (M₂ := cornerProd sC.dom t.dom) (g := Prod.fst) (f := id) p1a b0)
      have b2 : IsCornerSmoothMap (cornerReindex (rfl : p + q = p + q) (cornerProd sC.dom t.dom)) t.dom (fun z => z.2) :=
        isCornerSmoothMap_comp (M₁ := cornerReindex (rfl : p + q = p + q) (cornerProd sC.dom t.dom)) (M₂ := cornerProd sC.dom t.dom) (g := Prod.snd) (f := id) p1b b0
      have b3 : IsCornerSmoothMap (cornerReindex (rfl : p + q = p + q) (cornerProd sC.dom t.dom)) MN (fun z => (z.1.1, z.2)) :=
        isCornerSmoothMap_comp (isCornerSmoothMap_reindexFrom (rfl : p + q = p + q) _) (p2.2.2 _ _ _ b1 b2)
      exact isCornerSmoothMap_codRestrict (M₁ := cornerReindex (rfl : p + q = p + q) (cornerProd sC.dom t.dom)) (M₂ := MN) hoE b3 (fun z => (⟨z.1.2, trivial⟩ : z.1.1 ∈ C.1 ∧ z.2 ∈ (univ : Set t.dom.Carrier)))
    smooth_inv := by
      have hsub0 : IsCornerSmoothMap (cornerOpenSub MN (C.1 ×ˢ univ) hoE) (cornerProd M t.dom) (fun w => w.1) := hsub
      have p2a : IsCornerSmoothMap (cornerProd M t.dom) M Prod.fst := p2.1
      have p2b : IsCornerSmoothMap (cornerProd M t.dom) t.dom Prod.snd := p2.2.1
      have a1 : IsCornerSmoothMap (cornerOpenSub MN (C.1 ×ˢ univ) hoE) sC.dom (fun w => ⟨w.1.1, w.2.1⟩) :=
        isCornerSmoothMap_codRestrict hoC (isCornerSmoothMap_comp (M₁ := cornerOpenSub MN (C.1 ×ˢ univ) hoE) (M₂ := cornerProd M t.dom) (M₃ := M) (g := Prod.fst) (f := fun w => w.1) p2a hsub0) (fun w => w.2.1)
      have a2 : IsCornerSmoothMap (cornerOpenSub MN (C.1 ×ˢ univ) hoE) t.dom (fun w => w.1.2) :=
        isCornerSmoothMap_comp (M₁ := cornerOpenSub MN (C.1 ×ˢ univ) hoE) (M₂ := cornerProd M t.dom) (g := Prod.snd) (f := fun w => w.1) p2b hsub0
      exact isCornerSmoothMap_comp (isCornerSmoothMap_reindexFrom (rfl : p + q = p + q) _) (p1.2.2 _ _ _ a1 a2)
  }, fun _ => rfl⟩)

lemma prodFree_compSum_right {p q n : ℕ} (h : p + q = n) {X Y : SmoothManifold}
    (s : ChainGen p X) (N : CornerManifold q) [CompactSpace N.Carrier]
    (τ : N.Carrier → Y.Carrier) (hτ : IsSmoothFromCorner N Y τ) :
    prodFree h X Y (singleGen s) (compSum N τ hτ) =
      @compSum n (smoothProd X Y) (cornerReindex h (cornerProd s.dom N))
        (@instCompactSpaceProd _ _ s.dom.top N.top s.compact_dom ‹_›)
        (fun z => (s.map z.1, τ z.2))
        (isSmoothFromCorner_precomp
          (isSmoothFromCorner_pair
            (isSmoothFromCorner_precomp s.smooth_map (isCornerProduct_cornerProd s.dom N).1)
            (isSmoothFromCorner_precomp hτ (isCornerProduct_cornerProd s.dom N).2.1))
          (isCornerSmoothMap_reindexTo h _)) := by
  subst h
  have := s.compact_dom; have := s.connected_dom
  have := locallyConnected_corner s.dom; have := locallyConnected_corner N
  simp only [compSum, map_sum, prodFree_single]
  let FN := (finite_connectedComponents_corner N).toFinset
  let MN := cornerReindex (rfl : p + q = p + q) (cornerProd s.dom N)
  have : CompactSpace MN.Carrier := @instCompactSpaceProd _ _ s.dom.top N.top s.compact_dom ‹_›
  let FMN := (finite_connectedComponents_corner MN).toFinset
  have hcc : ∀ (x : s.dom.Carrier) (y : N.Carrier),
      @connectedComponent MN.Carrier MN.top (x, y) = univ ×ˢ connectedComponent y := fun x y => by
    have := @connectedComponent_prod _ _ s.dom.top N.top x y
    rw [PreconnectedSpace.connectedComponent_eq_univ x] at this; exact this
  obtain ⟨x₀⟩ := (inferInstance : Nonempty s.dom.Carrier)
  let toE : FN → FMN := fun D => ⟨univ ×ˢ D.1, by
    obtain ⟨y, hy⟩ := (finite_connectedComponents_corner N).mem_toFinset.mp D.2
    exact (finite_connectedComponents_corner MN).mem_toFinset.mpr ⟨(x₀, y), (hcc x₀ y).trans (hy ▸ rfl)⟩⟩
  have hbij : Function.Bijective toE :=
    ⟨fun a b he => Subtype.ext (Set.ext fun y => by have h1 := Set.ext_iff.mp (congr_arg Subtype.val he) (x₀, y); exact ⟨fun h => (h1.mp ⟨trivial, h⟩).2, fun h => (h1.mpr ⟨trivial, h⟩).2⟩), fun E => by
      obtain ⟨⟨x, y⟩, hxy⟩ := (finite_connectedComponents_corner MN).mem_toFinset.mp E.2
      exact ⟨⟨connectedComponent y, (finite_connectedComponents_corner N).mem_toFinset.mpr ⟨y, rfl⟩⟩,
        Subtype.ext ((hcc x y).symm.trans hxy)⟩⟩
  refine Fintype.sum_equiv (Equiv.ofBijective toE hbij) _ _ fun D => ?_
  have hDr := (finite_connectedComponents_corner N).mem_toFinset.mp D.2
  have hoD : IsOpen D.1 := by obtain ⟨y, hy⟩ := hDr; rw [← hy]; exact isOpen_connectedComponent
  have hoE : @IsOpen MN.Carrier MN.top (univ ×ˢ D.1) :=
    @IsOpen.prod _ _ s.dom.top N.top _ _ isOpen_univ hoD
  let tD := compGen N τ hτ D.1 hDr
  have p1 := isCornerProduct_cornerProd s.dom tD.dom
  have p2 := isCornerProduct_cornerProd s.dom N
  have hsub := isCornerSmoothMap_comp (isCornerSmoothMap_reindexTo rfl (cornerProd s.dom N))
    (isCornerSmoothMap_subtypeVal MN _ hoE)
  exact congr_arg (Finsupp.single · (1 : ZMod 2)) (Quot.sound ⟨{
    toFun := fun z => ⟨(z.1, z.2.1), trivial, z.2.2⟩
    invFun := fun w => (w.1.1, ⟨w.1.2, w.2.2⟩)
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    smooth_to := by
      have b0 : IsCornerSmoothMap (cornerReindex (rfl : p + q = p + q) (cornerProd s.dom tD.dom)) (cornerProd s.dom tD.dom) id := isCornerSmoothMap_reindexTo rfl _
      have p1a : IsCornerSmoothMap (cornerProd s.dom tD.dom) s.dom Prod.fst := p1.1
      have p1b : IsCornerSmoothMap (cornerProd s.dom tD.dom) tD.dom Prod.snd := p1.2.1
      have b1 : IsCornerSmoothMap (cornerReindex (rfl : p + q = p + q) (cornerProd s.dom tD.dom)) s.dom (fun z => z.1) :=
        isCornerSmoothMap_comp (M₁ := cornerReindex (rfl : p + q = p + q) (cornerProd s.dom tD.dom)) (M₂ := cornerProd s.dom tD.dom) (g := Prod.fst) (f := id) p1a b0
      have b2 : IsCornerSmoothMap (cornerReindex (rfl : p + q = p + q) (cornerProd s.dom tD.dom)) N (fun z => z.2.1) :=
        isCornerSmoothMap_comp (isCornerSmoothMap_subtypeVal N D.1 hoD) (isCornerSmoothMap_comp (M₁ := cornerReindex (rfl : p + q = p + q) (cornerProd s.dom tD.dom)) (M₂ := cornerProd s.dom tD.dom) (g := Prod.snd) (f := id) p1b b0)
      have b3 : IsCornerSmoothMap (cornerReindex (rfl : p + q = p + q) (cornerProd s.dom tD.dom)) MN (fun z => (z.1, z.2.1)) :=
        isCornerSmoothMap_comp (isCornerSmoothMap_reindexFrom (rfl : p + q = p + q) _) (p2.2.2 _ _ _ b1 b2)
      exact isCornerSmoothMap_codRestrict (M₁ := cornerReindex (rfl : p + q = p + q) (cornerProd s.dom tD.dom)) (M₂ := MN) hoE b3 (fun z => (⟨trivial, z.2.2⟩ : z.1 ∈ (univ : Set s.dom.Carrier) ∧ z.2.1 ∈ D.1))
    smooth_inv := by
      have hsub0 : IsCornerSmoothMap (cornerOpenSub MN (univ ×ˢ D.1) hoE) (cornerProd s.dom N) (fun w => w.1) := hsub
      have p2a : IsCornerSmoothMap (cornerProd s.dom N) s.dom Prod.fst := p2.1
      have p2b : IsCornerSmoothMap (cornerProd s.dom N) N Prod.snd := p2.2.1
      have a1 : IsCornerSmoothMap (cornerOpenSub MN (univ ×ˢ D.1) hoE) s.dom (fun w => w.1.1) :=
        isCornerSmoothMap_comp (M₁ := cornerOpenSub MN (univ ×ˢ D.1) hoE) (M₂ := cornerProd s.dom N) (g := Prod.fst) (f := fun w => w.1) p2a hsub0
      have a2 : IsCornerSmoothMap (cornerOpenSub MN (univ ×ˢ D.1) hoE) tD.dom (fun w => ⟨w.1.2, w.2.2⟩) :=
        isCornerSmoothMap_codRestrict hoD (isCornerSmoothMap_comp (M₁ := cornerOpenSub MN (univ ×ˢ D.1) hoE) (M₂ := cornerProd s.dom N) (g := Prod.snd) (f := fun w => w.1) p2b hsub0) (fun w => w.2.2)
      exact isCornerSmoothMap_comp (isCornerSmoothMap_reindexFrom (rfl : p + q = p + q) _) (p1.2.2 _ _ _ a1 a2)
  }, fun _ => rfl⟩)

noncomputable def leibnizLeft : ∀ (p q k : ℕ), p + q = k + 1 → ∀ {X Y : SmoothManifold},
    FreeGC p X → FreeGC q Y → FreeGC k (smoothProd X Y)
  | 0, _, _, _, _, _, _, _ => 0
  | p + 1, q, k, _, X, Y, a, b =>
      prodFree (by omega : p + q = k) X Y (stdBdyFree p X a) b

noncomputable def leibnizRight : ∀ (p q k : ℕ), p + q = k + 1 → ∀ {X Y : SmoothManifold},
    FreeGC p X → FreeGC q Y → FreeGC k (smoothProd X Y)
  | _, 0, _, _, _, _, _, _ => 0
  | p, q + 1, k, _, X, Y, a, b =>
      prodFree (by omega : p + q = k) X Y a (stdBdyFree q Y b)

lemma stdBdyFree_prodFree {p q k : ℕ} (h : p + q = k + 1) {X Y : SmoothManifold}
    (a : FreeGC p X) (b : FreeGC q Y) :
    stdBdyFree k (smoothProd X Y) (prodFree h X Y a b) =
      leibnizLeft p q k h a b + leibnizRight p q k h a b := by
  have hgen : ∀ (s : ChainGen p X) (t : ChainGen q Y),
      stdBdyFree k (smoothProd X Y) (singleGen (prodGen h s t)) =
        leibnizLeft p q k h (singleGen s) (singleGen t) +
          leibnizRight p q k h (singleGen s) (singleGen t) := fun s t => by
    let pg := prodGen h s t
    have hKpg : CompactSpace pg.dom.Carrier := pg.compact_dom
    have hKbdy : @CompactSpace (bdyManifold pg.dom).Carrier (bdyManifold pg.dom).top :=
      @compactSpace_bdy k pg.dom hKpg
    have hcl := isClopen_bdyProdLeftSet s.dom t.dom h
    obtain ⟨dsum, hdsum⟩ := (clopenSum_diffeo (bdyManifold pg.dom) hcl).some
    let ML := cornerOpenSub (bdyManifold pg.dom) (bdyProdLeftSet s.dom t.dom h) hcl.2
    let MR := cornerOpenSub (bdyManifold pg.dom) (bdyProdLeftSet s.dom t.dom h)ᶜ hcl.1.isOpen_compl
    have hKL : CompactSpace ML.Carrier :=
      (@isCompact_iff_compactSpace _ (bdyManifold pg.dom).top _).mp
        (@IsClosed.isCompact _ (bdyManifold pg.dom).top _ hKbdy hcl.1)
    have hKR : CompactSpace MR.Carrier :=
      (@isCompact_iff_compactSpace _ (bdyManifold pg.dom).top _).mp
        (@IsClosed.isCompact _ (bdyManifold pg.dom).top _ hKbdy hcl.2.isClosed_compl)
    have : CompactSpace (cornerSum ML MR).Carrier :=
      @instCompactSpaceSum _ _ ML.top MR.top hKL hKR
    rw [stdBdyFree_single, stdBdyGen]
    have hsmB := isSmoothFromCorner_precomp pg.smooth_map (isCornerSmoothMap_bdyProj pg.dom)
    have hsmL := isSmoothFromCorner_precomp hsmB
      (isCornerSmoothMap_subtypeVal (bdyManifold pg.dom) _ hcl.2)
    have hsmR := isSmoothFromCorner_precomp hsmB
      (isCornerSmoothMap_subtypeVal (bdyManifold pg.dom) _ hcl.1.isOpen_compl)
    rw [← @compSum_eq_of_diffeo k (smoothProd X Y) (cornerSum ML MR) (bdyManifold pg.dom) ‹_› hKbdy _ _ (isSmoothFromCorner_sumElim hsmL hsmR) hsmB dsum
      (fun z => by rw [hdsum z]; cases z <;> rfl),
      @compSum_sum k (smoothProd X Y) ML MR hKL hKR _ _ hsmL hsmR]
    congr 1
    · cases p with
      | zero =>
        have : IsEmpty ML.Carrier :=
          ⟨fun ⟨w, hw⟩ => Quotient.inductionOn w (fun u (hu : u.1.2.2.1 < 0) => Nat.not_lt_zero _ hu) hw⟩
        simpa [leibnizLeft] using compSum_empty ML _ hsmL
      | succ p' =>
        have hk : p' + q = k := by omega
        subst hk
        have := s.compact_dom; have := t.compact_dom
        have : CompactSpace (bdyManifold s.dom).Carrier := compactSpace_bdy s.dom
        have : CompactSpace (cornerReindex (rfl : p' + q = p' + q) (cornerProd (bdyManifold s.dom) t.dom)).Carrier :=
          @instCompactSpaceProd _ _ (bdyManifold s.dom).top t.dom.top ‹_› t.compact_dom
        have heq_h : h = Nat.succ_add p' q := Subsingleton.elim _ _
        subst heq_h
        dsimp only [leibnizLeft]
        rw [stdBdyFree_single, stdBdyGen, @prodFree_compSum_left p' q (p' + q) rfl X Y (bdyManifold s.dom) ‹_› _ _ t]
        exact (@compSum_eq_of_diffeo (p' + q) (smoothProd X Y)
          (cornerReindex (rfl : p' + q = p' + q) (cornerProd (bdyManifold s.dom) t.dom)) ML ‹_› hKL
          (fun zy => (s.map (bdyProj s.dom zy.1), t.map zy.2)) _ _ hsmL
          ((cornerReindexSelf (cornerProd (bdyManifold s.dom) t.dom)).symm.trans (bdyProdLeftDiffeo s.dom t.dom))
          (fun ⟨z, y⟩ => Quotient.inductionOn z fun _ => rfl)).symm
    · cases q with
      | zero =>
        have : IsEmpty MR.Carrier :=
          ⟨fun ⟨w, hw⟩ => hw (Quotient.inductionOn w fun u => show u.1.2.2.1 < p by have := u.1.2.2.2; omega)⟩
        simpa [leibnizRight] using compSum_empty MR _ hsmR
      | succ q' =>
        have hk : p + q' = k := by omega
        subst hk
        have := s.compact_dom; have := t.compact_dom
        have : CompactSpace (bdyManifold t.dom).Carrier := compactSpace_bdy t.dom
        have : CompactSpace (cornerReindex (rfl : p + q' = p + q') (cornerProd s.dom (bdyManifold t.dom))).Carrier :=
          @instCompactSpaceProd _ _ s.dom.top (bdyManifold t.dom).top s.compact_dom ‹_›
        have heq_h : h = Nat.add_succ p q' := Subsingleton.elim _ _
        subst heq_h
        obtain ⟨dR, hdR⟩ := (bdyProdRightDiffeo_exists s.dom t.dom).some
        dsimp only [leibnizRight]
        rw [stdBdyFree_single, stdBdyGen, @prodFree_compSum_right p q' (p + q') rfl X Y s (bdyManifold t.dom) ‹_› _ _]
        exact (@compSum_eq_of_diffeo (p + q') (smoothProd X Y)
          (cornerReindex (rfl : p + q' = p + q') (cornerProd s.dom (bdyManifold t.dom))) MR ‹_› hKR
          (fun xy => (s.map xy.1, t.map (bdyProj t.dom xy.2))) _ _ hsmR
          ((cornerReindexSelf (cornerProd s.dom (bdyManifold t.dom))).symm.trans dR)
          (fun xy => congr_arg pg.map (hdR xy))).symm
  have hl_a : ∀ (x₁ x₂ : FreeGC p X) (y : FreeGC q Y), leibnizLeft p q k h (x₁ + x₂) y =
      leibnizLeft p q k h x₁ y + leibnizLeft p q k h x₂ y := by
    cases p <;> intro x₁ x₂ y <;> simp [leibnizLeft]
  have hr_a : ∀ (x₁ x₂ : FreeGC p X) (y : FreeGC q Y), leibnizRight p q k h (x₁ + x₂) y =
      leibnizRight p q k h x₁ y + leibnizRight p q k h x₂ y := by
    cases q <;> intro x₁ x₂ y <;> simp [leibnizRight]
  have hl_s : ∀ (r : ZMod 2) (x : FreeGC p X) (y : FreeGC q Y), leibnizLeft p q k h (r • x) y =
      r • leibnizLeft p q k h x y := by cases p <;> intro r x y <;> simp [leibnizLeft]
  have hr_s : ∀ (r : ZMod 2) (x : FreeGC p X) (y : FreeGC q Y), leibnizRight p q k h (r • x) y =
      r • leibnizRight p q k h x y := by cases q <;> intro r x y <;> simp [leibnizRight]
  have hl_a2 : ∀ (x : FreeGC p X) (y₁ y₂ : FreeGC q Y), leibnizLeft p q k h x (y₁ + y₂) =
      leibnizLeft p q k h x y₁ + leibnizLeft p q k h x y₂ := by
    cases p <;> intro x y₁ y₂ <;> simp [leibnizLeft]
  have hr_a2 : ∀ (x : FreeGC p X) (y₁ y₂ : FreeGC q Y), leibnizRight p q k h x (y₁ + y₂) =
      leibnizRight p q k h x y₁ + leibnizRight p q k h x y₂ := by
    cases q <;> intro x y₁ y₂ <;> simp [leibnizRight]
  have hl_s2 : ∀ (r : ZMod 2) (x : FreeGC p X) (y : FreeGC q Y), leibnizLeft p q k h x (r • y) =
      r • leibnizLeft p q k h x y := by cases p <;> intro r x y <;> simp [leibnizLeft]
  have hr_s2 : ∀ (r : ZMod 2) (x : FreeGC p X) (y : FreeGC q Y), leibnizRight p q k h x (r • y) =
      r • leibnizRight p q k h x y := by cases q <;> intro r x y <;> simp [leibnizRight]
  refine Finsupp.induction a (by cases p <;> cases q <;> simp [leibnizLeft, leibnizRight])
    fun ca ra _ _ _ iha => ?_
  simp only [map_add, LinearMap.add_apply, hl_a, hr_a, iha]
  rw [show Finsupp.single ca ra = ra • Finsupp.single ca 1 from by simp]
  simp only [map_smul, LinearMap.smul_apply, hl_s, hr_s]
  suffices h1 : stdBdyFree k (smoothProd X Y) (prodFree h X Y (Finsupp.single ca 1) b) =
      leibnizLeft p q k h (Finsupp.single ca 1) b +
        leibnizRight p q k h (Finsupp.single ca 1) b by rw [h1, smul_add]; abel
  refine Quot.inductionOn ca fun s =>
    Finsupp.induction b (by cases p <;> cases q <;> simp [leibnizLeft, leibnizRight])
      fun cb rb _ _ _ ihb => ?_
  simp only [map_add, hl_a2, hr_a2, ihb]
  rw [show Finsupp.single cb rb = rb • Finsupp.single cb 1 from by simp]
  simp only [map_smul, hl_s2, hr_s2]
  refine Quot.inductionOn cb fun t => ?_
  change rb • stdBdyFree k _ (prodFree h X Y (singleGen s) (singleGen t)) + _ =
    (rb • leibnizLeft p q k h (singleGen s) (singleGen t) + _) +
    (rb • leibnizRight p q k h (singleGen s) (singleGen t) + _)
  rw [prodFree_single, hgen s t, smul_add]; abel

lemma hasSmallImage_zero {k : ℕ} {X : SmoothManifold} :
    HasSmallImage (0 : FreeGC k X) := Or.inl rfl

lemma hasSmallImage_add {k : ℕ} {X : SmoothManifold} {c₁ c₂ : FreeGC k X}
    (h₁ : HasSmallImage c₁) (h₂ : HasSmallImage c₂) : HasSmallImage (c₁ + c₂) := by
  rcases h₁ with rfl | ⟨j₁, N₁, g₁, hj₁, hg₁, hcov₁⟩; · simpa using h₂
  rcases h₂ with rfl | ⟨j₂, N₂, g₂, hj₂, hg₂, hcov₂⟩
  · rw [add_zero]; exact Or.inr ⟨j₁, N₁, g₁, hj₁, hg₁, hcov₁⟩
  have pad : ∀ {a b : ℕ} (hle : a ≤ b) (N : CornerManifold a) {g : N.Carrier → X.Carrier},
      IsSmoothFromCorner N X g → ∃ (N' : CornerManifold b) (g' : N'.Carrier → X.Carrier),
        IsSmoothFromCorner N' X g' ∧ Set.range g ⊆ Set.range g' := fun {a b} hle N {g} hg =>
    ⟨cornerReindex (Nat.add_sub_of_le hle) (cornerProd N (quadrantManifold (b - a))),
     fun z : N.Carrier × Quadrant (b - a) => g z.1, by
       have hp1 : IsCornerSmoothMap (cornerProd N (quadrantManifold (b - a))) N Prod.fst :=
         (isCornerProduct_cornerProd N (quadrantManifold (b - a))).1
       have hrt : IsCornerSmoothMap (cornerReindex (Nat.add_sub_of_le hle)
           (cornerProd N (quadrantManifold (b - a))))
           (cornerProd N (quadrantManifold (b - a))) id :=
         isCornerSmoothMap_reindexTo (Nat.add_sub_of_le hle) _
       let Q := quadrantManifold (b - a)
       let PQ := cornerProd N Q
       let RPQ := cornerReindex (Nat.add_sub_of_le hle) PQ
       exact isSmoothFromCorner_precomp (M₁ := RPQ) (M₂ := N) (f := fun z : N.Carrier × Quadrant (b - a) => z.1) hg
         (isCornerSmoothMap_comp (M₁ := RPQ) (M₂ := PQ) (M₃ := N) (g := Prod.fst) (f := id) hp1 hrt),
     by
       rintro _ ⟨p, rfl⟩
       exact ⟨((p, (⟨0, fun _ => le_rfl⟩ : Quadrant (b - a))) : N.Carrier × Quadrant (b - a)), rfl⟩⟩
  obtain ⟨N₁', g₁', hg₁', hr₁⟩ := pad (le_max_left j₁ j₂) N₁ hg₁
  obtain ⟨N₂', g₂', hg₂', hr₂⟩ := pad (le_max_right j₁ j₂) N₂ hg₂
  refine Or.inr ⟨max j₁ j₂, cornerSum N₁' N₂', Sum.elim g₁' g₂', max_lt hj₁ hj₂,
    isSmoothFromCorner_sumElim hg₁' hg₂', fun a ha s hs => ?_⟩
  rcases by classical exact Finset.mem_union.mp (Finsupp.support_add ha) with ha1 | ha2
  · exact (hcov₁ a ha1 s hs).trans (hr₁.trans (by rintro _ ⟨p, rfl⟩; exact ⟨Sum.inl p, rfl⟩))
  · exact (hcov₂ a ha2 s hs).trans (hr₂.trans (by rintro _ ⟨q, rfl⟩; exact ⟨Sum.inr q, rfl⟩))

lemma hasSmallImage_smul {k : ℕ} {X : SmoothManifold} (r : ZMod 2) {c : FreeGC k X}
    (hc : HasSmallImage c) : HasSmallImage (r • c) := by
  rcases hc with rfl | ⟨j, N, g, hj, hg, hcov⟩
  · simp [hasSmallImage_zero]
  · exact Or.inr ⟨j, N, g, hj, hg, fun a ha => hcov a (Finsupp.support_smul ha)⟩

lemma stdBdyFree_triv_le (k : ℕ) (X : SmoothManifold) :
    TrivSub (k + 1) X ≤ (TrivSub k X).comap (stdBdyFree k X) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨s, ρ, hfree, hinvol, hmap, rfl⟩
  change stdBdyFree k X (singleGen s) ∈ TrivSub k X
  have := s.compact_dom; have : CompactSpace (bdyManifold s.dom).Carrier := compactSpace_bdy s.dom
  rw [stdBdyFree_single, stdBdyGen]
  exact compSum_mem_triv_of_free_invol (bdyManifold s.dom) _ _ (bdyDiffeo ρ)
    (fun z hz => hfree (bdyProj s.dom z)
      ((bdyProj_bdyDiffeoFun ρ z).symm.trans (congr_arg (bdyProj s.dom) hz)))
    (fun z => by
      have hsym : ρ.symm = ρ := by
        have hfun : ρ.invFun = ρ.toFun := funext fun p => by
          exact (congr_arg ρ.invFun (hinvol p)).symm.trans (ρ.left_inv (ρ.toFun p))
        cases ρ; dsimp only [CornerDiffeo.symm] at hfun ⊢; subst hfun; rfl
      have := bdyDiffeoFun_left_inv ρ z; rwa [hsym] at this)
    (fun z => (congr_arg s.map (bdyProj_bdyDiffeoFun ρ z)).trans (hmap _))

lemma stdBdyFree_negl_le (k : ℕ) (X : SmoothManifold) :
    NeglSub stdBdyFree (k + 1) X ≤ (NeglSub stdBdyFree k X).comap (stdBdyFree k X) := by
  refine sup_le ((stdBdyFree_triv_le k X).trans (Submodule.comap_mono le_sup_left))
    (Submodule.span_le.mpr ?_)
  rintro c ⟨_, t, ht, d, hd, hbd⟩
  change stdBdyFree k X c ∈ NeglSub stdBdyFree k X; rw [hbd]
  refine Submodule.add_mem _ (Submodule.mem_sup_left ht)
    (Submodule.mem_sup_right (Submodule.subset_span ?_))
  cases k with
  | zero => exact hd
  | succ m =>
    have hd_eq : d = stdBdyFree (m + 1) X c + t := by
      rw [hbd, add_comm t d, add_assoc, freeGC_add_self, add_zero]
    exact ⟨hd, stdBdyFree m X d, hd_eq ▸ (map_add (stdBdyFree m X) _ _).symm ▸
      Submodule.add_mem _ (stdBdyFree_stdBdyFree_mem_triv m X c) (stdBdyFree_triv_le m X ht),
      0, hasSmallImage_zero, (add_zero _).symm⟩

noncomputable def stdBdy (k : ℕ) (X : SmoothManifold) :
    GC stdBdyFree (k + 1) X →ₗ[ZMod 2] GC stdBdyFree k X :=
  Submodule.mapQ _ _ (stdBdyFree k X) (stdBdyFree_negl_le k X)

noncomputable def pushGen {k : ℕ} {X Y : SmoothManifold}
    (f : ManifoldSmoothMap X Y) (s : ChainGen k X) : ChainGen k Y :=
  ⟨s.dom, s.compact_dom, s.connected_dom, f.toFun ∘ s.map,
    isSmoothFromCorner_postcomp f s.smooth_map⟩

noncomputable def pushFree (k : ℕ) {X Y : SmoothManifold}
    (f : ManifoldSmoothMap X Y) : FreeGC k X →ₗ[ZMod 2] FreeGC k Y :=
  Finsupp.linearCombination (ZMod 2) (Quot.lift (fun s => singleGen (pushGen f s))
    fun _ _ ⟨e, he⟩ => congr_arg (Finsupp.single · (1 : ZMod 2))
      (Quot.sound ⟨e, fun p => congr_arg f.toFun (he p)⟩))

lemma pushFree_single {k : ℕ} {X Y : SmoothManifold}
    (f : ManifoldSmoothMap X Y) (s : ChainGen k X) :
    pushFree k f (singleGen s) = singleGen (pushGen f s) := by simp [pushFree, singleGen]

lemma pushFree_bdyFree (k : ℕ) {X Y : SmoothManifold}
    (f : ManifoldSmoothMap X Y) (c : FreeGC (k + 1) X) :
    pushFree k f (stdBdyFree k X c) = stdBdyFree k Y (pushFree (k + 1) f c) := by
  refine Finsupp.induction c (by simp) fun a r _ _ _ ih => ?_
  rw [map_add, map_add, map_add, map_add, ih]; congr 1
  rw [show Finsupp.single a r = r • Finsupp.single a 1 from by simp, map_smul, map_smul, map_smul, map_smul]
  refine congr_arg (fun v : FreeGC k Y => r • v) (Quot.inductionOn a fun s => ?_)
  change pushFree k f (stdBdyFree k X (singleGen s)) =
    stdBdyFree k Y (pushFree (k + 1) f (singleGen s))
  rw [pushFree_single, stdBdyFree_single, stdBdyFree_single]
  simp only [stdBdyGen, compSum, map_sum, pushFree_single]; rfl

lemma pushFree_triv_le (k : ℕ) {X Y : SmoothManifold} (f : ManifoldSmoothMap X Y) :
    TrivSub k X ≤ (TrivSub k Y).comap (pushFree k f) :=
  Submodule.span_le.mpr fun _ ⟨s, ρ, hfree, hinvol, hmap, he⟩ => by
    subst he; change pushFree k f (singleGen s) ∈ TrivSub k Y; rw [pushFree_single]
    exact Submodule.subset_span ⟨pushGen f s, ρ, hfree, hinvol,
      fun p => congr_arg f.toFun (hmap p), rfl⟩

lemma pushFree_smallImage {k : ℕ} {X Y : SmoothManifold} (f : ManifoldSmoothMap X Y)
    {c : FreeGC k X} (hc : HasSmallImage c) : HasSmallImage (pushFree k f c) := by
  rcases hc with rfl | ⟨j, N, g, hj, hg, hcov⟩; · simp [hasSmallImage_zero]
  refine Or.inr ⟨j, N, f.toFun ∘ g, hj, isSmoothFromCorner_postcomp f hg, fun b hb t ht => ?_⟩
  have hsum : pushFree k f c = ∑ a ∈ c.support, c a • pushFree k f (Finsupp.single a 1) := by
    conv_lhs => rw [← Finsupp.sum_single c]; simp only [Finsupp.sum, map_sum]
    exact Finset.sum_congr rfl fun a _ => by
      rw [show Finsupp.single a (c a) = c a • Finsupp.single a 1 from by simp, map_smul]
  rw [hsum] at hb
  classical
  obtain ⟨a, ha, hba⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hb)
  obtain ⟨s, rfl⟩ := Quot.exists_rep a
  have hba' : b ∈ (c (Quot.mk ChainGenIso s) • pushFree k f (singleGen s)).support := hba; clear hba; rename' hba' => hba
  rw [pushFree_single] at hba
  have hbeq : Quot.mk ChainGenIso (pushGen f s) = b :=
    (Finset.mem_singleton.mp
      (Finsupp.support_single_subset (Finsupp.support_smul (b := c (Quot.mk ChainGenIso s)) hba))).symm
  obtain ⟨e, he⟩ := (quot_chainGenIso_eq_iff t (pushGen f s)).mp (ht.trans hbeq.symm)
  rintro _ ⟨p, rfl⟩; rw [← he p]
  obtain ⟨q, hq⟩ := hcov _ ha s rfl ⟨e.toFun p, rfl⟩
  exact ⟨q, congr_arg f.toFun hq⟩

lemma pushFree_negl_le (k : ℕ) {X Y : SmoothManifold} (f : ManifoldSmoothMap X Y) :
    NeglSub stdBdyFree k X ≤ (NeglSub stdBdyFree k Y).comap (pushFree k f) := by
  refine sup_le ((pushFree_triv_le k f).trans (Submodule.comap_mono le_sup_left))
    (Submodule.span_le.mpr fun c hc => Submodule.mem_sup_right (Submodule.subset_span ?_))
  cases k with
  | zero => exact pushFree_smallImage f hc
  | succ m =>
    obtain ⟨hsm, t, ht, d, hd, hbd⟩ := hc
    exact ⟨pushFree_smallImage f hsm, pushFree m f t, pushFree_triv_le m f ht,
      pushFree m f d, pushFree_smallImage f hd, by rw [← pushFree_bdyFree, hbd, map_add]⟩

noncomputable def stdPush (k : ℕ) {X Y : SmoothManifold} (f : ManifoldSmoothMap X Y) :
    GC stdBdyFree k X →ₗ[ZMod 2] GC stdBdyFree k Y :=
  Submodule.mapQ _ _ (pushFree k f) (pushFree_negl_le k f)

lemma prodFree_triv_left {p q n : ℕ} (h : p + q = n) {X Y : SmoothManifold}
    {a : FreeGC p X} (ha : a ∈ TrivSub p X) (b : FreeGC q Y) :
    prodFree h X Y a b ∈ TrivSub n (smoothProd X Y) := by
  subst h
  refine Submodule.span_induction ?_ (by simp)
    (fun _ _ _ _ h₁ h₂ => by simp only [map_add, LinearMap.add_apply]; exact Submodule.add_mem _ h₁ h₂)
    (fun r _ _ hx => by simp only [map_smul, LinearMap.smul_apply]; exact Submodule.smul_mem _ r hx) ha
  rintro _ ⟨s, ρ, hfree, hinvol, hmap, rfl⟩
  refine Finsupp.induction b (by simp) fun cb rb _ _ _ ih => ?_
  rw [map_add]; refine Submodule.add_mem _ ?_ ih
  rw [show Finsupp.single cb rb = rb • Finsupp.single cb 1 from by simp, map_smul]
  refine Submodule.smul_mem _ rb (Quot.inductionOn cb fun t => ?_)
  change prodFree rfl X Y (singleGen s) (singleGen t) ∈ TrivSub (p + q) (smoothProd X Y)
  rw [prodFree_single]
  let ρ' := ((cornerReindexSelf _).symm.trans
    (cornerDiffeoProd ρ (CornerDiffeo.refl t.dom))).trans (cornerReindexSelf _)
  exact Submodule.subset_span ⟨prodGen rfl s t, ρ',
    fun z hz => hfree z.1 (congr_arg Prod.fst hz),
    fun z => Prod.ext (hinvol z.1) rfl, fun z => Prod.ext (hmap z.1) rfl, rfl⟩

lemma prodFree_triv_right {p q n : ℕ} (h : p + q = n) {X Y : SmoothManifold}
    (a : FreeGC p X) {b : FreeGC q Y} (hb : b ∈ TrivSub q Y) :
    prodFree h X Y a b ∈ TrivSub n (smoothProd X Y) := by
  subst h
  refine Submodule.span_induction ?_ (by simp)
    (fun _ _ _ _ h₁ h₂ => by rw [map_add]; exact Submodule.add_mem _ h₁ h₂)
    (fun r _ _ hy => by rw [map_smul]; exact Submodule.smul_mem _ r hy) hb
  rintro _ ⟨t, ρ, hfree, hinvol, hmap, rfl⟩
  refine Finsupp.induction a (by simp) fun ca ra _ _ _ ih => ?_
  simp only [map_add, LinearMap.add_apply]; refine Submodule.add_mem _ ?_ ih
  rw [show Finsupp.single ca ra = ra • Finsupp.single ca 1 from by simp,
    map_smul, LinearMap.smul_apply]
  refine Submodule.smul_mem _ ra (Quot.inductionOn ca fun s => ?_)
  change prodFree rfl X Y (singleGen s) (singleGen t) ∈ TrivSub (p + q) (smoothProd X Y)
  rw [prodFree_single]
  let ρ' := ((cornerReindexSelf _).symm.trans
    (cornerDiffeoProd (CornerDiffeo.refl s.dom) ρ)).trans (cornerReindexSelf _)
  exact Submodule.subset_span ⟨prodGen rfl s t, ρ',
    fun z hz => hfree z.2 (congr_arg Prod.snd hz),
    fun z => Prod.ext rfl (hinvol z.2), fun z => Prod.ext rfl (hmap z.2), rfl⟩

lemma prodFree_smallImage_left {p q n : ℕ} (h : p + q = n) {X Y : SmoothManifold}
    {a : FreeGC p X} (ha : HasSmallImage a) (b : FreeGC q Y) :
    HasSmallImage (prodFree h X Y a b) := by
  subst h
  rcases ha with rfl | ⟨j, N, g, hj, hg, hcov⟩; · simp [hasSmallImage_zero]
  refine Finsupp.induction b (by simp [hasSmallImage_zero]) fun cb rb _ _ _ ih => ?_
  rw [map_add]; refine hasSmallImage_add ?_ ih
  rw [show Finsupp.single cb rb = rb • Finsupp.single cb 1 from by simp, map_smul]
  refine hasSmallImage_smul rb (Quot.inductionOn cb fun t => ?_)
  change HasSmallImage (prodFree rfl X Y a (singleGen t))
  have hpr := isCornerProduct_cornerProd N t.dom
  refine Or.inr ⟨j + q, cornerProd N t.dom, fun z => (g z.1, t.map z.2),
    Nat.add_lt_add_right hj q,
    isSmoothFromCorner_pair (isSmoothFromCorner_precomp hg hpr.1)
      (isSmoothFromCorner_precomp t.smooth_map hpr.2.1), fun c hc u hu => ?_⟩
  have hsum : prodFree rfl X Y a (singleGen t) =
      ∑ ca ∈ a.support, a ca • prodFree rfl X Y (Finsupp.single ca 1) (singleGen t) := by
    conv_lhs => rw [← Finsupp.sum_single a]
    simp only [Finsupp.sum, map_sum, LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun ca _ => by
      rw [show Finsupp.single ca (a ca) = a ca • Finsupp.single ca 1 from by simp, map_smul, LinearMap.smul_apply]
  rw [hsum] at hc
  classical
  obtain ⟨ca, hca, hcc⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hc)
  obtain ⟨s, rfl⟩ := Quot.exists_rep ca
  have hcc' : c ∈ (a (Quot.mk ChainGenIso s) • prodFree rfl X Y (singleGen s) (singleGen t)).support := hcc; clear hcc; rename' hcc' => hcc
  rw [prodFree_single] at hcc
  have hceq : Quot.mk ChainGenIso (prodGen rfl s t) = c :=
    (Finset.mem_singleton.mp
      (Finsupp.support_single_subset (Finsupp.support_smul hcc))).symm
  obtain ⟨e, he⟩ := (quot_chainGenIso_eq_iff u (prodGen rfl s t)).mp (hu.trans hceq.symm)
  rintro _ ⟨w, rfl⟩; rw [← he w]
  obtain ⟨x, hx⟩ := hcov _ hca s rfl ⟨(e.toFun w).1, rfl⟩
  exact ⟨(x, (e.toFun w).2), Prod.ext hx rfl⟩

lemma prodFree_smallImage_right {p q n : ℕ} (h : p + q = n) {X Y : SmoothManifold}
    (a : FreeGC p X) {b : FreeGC q Y} (hb : HasSmallImage b) :
    HasSmallImage (prodFree h X Y a b) := by
  subst h
  rcases hb with rfl | ⟨j, N, g, hj, hg, hcov⟩; · simp [hasSmallImage_zero]
  refine Finsupp.induction a (by simp [hasSmallImage_zero]) fun ca ra _ _ _ ih => ?_
  simp only [map_add, LinearMap.add_apply]; refine hasSmallImage_add ?_ ih
  rw [show Finsupp.single ca ra = ra • Finsupp.single ca 1 from by simp,
    map_smul, LinearMap.smul_apply]
  refine hasSmallImage_smul ra (Quot.inductionOn ca fun s => ?_)
  change HasSmallImage (prodFree rfl X Y (singleGen s) b)
  have hpr := isCornerProduct_cornerProd s.dom N
  refine Or.inr ⟨p + j, cornerProd s.dom N, fun z => (s.map z.1, g z.2),
    Nat.add_lt_add_left hj p,
    isSmoothFromCorner_pair (isSmoothFromCorner_precomp s.smooth_map hpr.1)
      (isSmoothFromCorner_precomp hg hpr.2.1), fun c hc u hu => ?_⟩
  have hsum : prodFree rfl X Y (singleGen s) b =
      ∑ cb ∈ b.support, b cb • prodFree rfl X Y (singleGen s) (Finsupp.single cb 1) := by
    conv_lhs => rw [← Finsupp.sum_single b]; simp only [Finsupp.sum, map_sum]
    exact Finset.sum_congr rfl fun cb _ => by
      rw [show Finsupp.single cb (b cb) = b cb • Finsupp.single cb 1 from by simp, map_smul]
  rw [hsum] at hc
  classical
  obtain ⟨cb, hcb, hcc⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hc)
  obtain ⟨t, rfl⟩ := Quot.exists_rep cb
  have hcc' : c ∈ (b (Quot.mk ChainGenIso t) • prodFree rfl X Y (singleGen s) (singleGen t)).support := hcc; clear hcc; rename' hcc' => hcc
  rw [prodFree_single] at hcc
  have hceq : Quot.mk ChainGenIso (prodGen rfl s t) = c :=
    (Finset.mem_singleton.mp
      (Finsupp.support_single_subset (Finsupp.support_smul hcc))).symm
  obtain ⟨e, he⟩ := (quot_chainGenIso_eq_iff u (prodGen rfl s t)).mp (hu.trans hceq.symm)
  rintro _ ⟨w, rfl⟩; rw [← he w]
  obtain ⟨y, hy⟩ := hcov _ hcb t rfl ⟨(e.toFun w).2, rfl⟩
  exact ⟨((e.toFun w).1, y), Prod.ext rfl hy⟩

lemma prodFree_negl_left {p q n : ℕ} (h : p + q = n) {X Y : SmoothManifold}
    {a : FreeGC p X} (ha : a ∈ NeglSub stdBdyFree p X) (b : FreeGC q Y) :
    prodFree h X Y a b ∈ NeglSub stdBdyFree n (smoothProd X Y) := by
  obtain ⟨a₁, ha₁, a₂, ha₂, rfl⟩ := Submodule.mem_sup.mp ha
  simp only [map_add, LinearMap.add_apply]
  refine Submodule.add_mem _ (Submodule.mem_sup_left (prodFree_triv_left h ha₁ b)) ?_
  refine Submodule.span_induction ?_ (by simp)
    (fun _ _ _ _ h₁ h₂ => by simp only [map_add, LinearMap.add_apply]; exact Submodule.add_mem _ h₁ h₂)
    (fun r _ _ hx => by simp only [map_smul, LinearMap.smul_apply]; exact Submodule.smul_mem _ r hx) ha₂
  intro c hc; refine Submodule.mem_sup_right (Submodule.subset_span ?_)
  cases p with
  | zero =>
    rcases hc with rfl | ⟨j, _, _, hj, _⟩
    · simp only [map_zero, LinearMap.zero_apply]; cases n with
      | zero => exact hasSmallImage_zero
      | succ m => exact ⟨hasSmallImage_zero, 0, Submodule.zero_mem _, 0, hasSmallImage_zero, by simp⟩
    · exact (Nat.not_lt_zero j hj).elim
  | succ p' =>
    obtain ⟨hsm, t, ht, d, hd, hbd⟩ := hc
    cases n with
    | zero => omega
    | succ k =>
      refine ⟨prodFree_smallImage_left h hsm b, prodFree (by omega) X Y t b,
        prodFree_triv_left _ ht b,
        prodFree (by omega) X Y d b + leibnizRight (p' + 1) q k h c b,
        hasSmallImage_add (prodFree_smallImage_left _ hd b)
          (by cases q with | zero => exact hasSmallImage_zero | succ q' => exact prodFree_smallImage_left _ hsm _), ?_⟩
      rw [stdBdyFree_prodFree h c b]
      simp only [leibnizLeft, hbd, map_add, LinearMap.add_apply, add_assoc]

lemma prodFree_negl_right {p q n : ℕ} (h : p + q = n) {X Y : SmoothManifold}
    (a : FreeGC p X) {b : FreeGC q Y} (hb : b ∈ NeglSub stdBdyFree q Y) :
    prodFree h X Y a b ∈ NeglSub stdBdyFree n (smoothProd X Y) := by
  obtain ⟨b₁, hb₁, b₂, hb₂, rfl⟩ := Submodule.mem_sup.mp hb
  rw [map_add]; refine Submodule.add_mem _ (Submodule.mem_sup_left (prodFree_triv_right h a hb₁)) ?_
  refine Submodule.span_induction ?_ (by simp)
    (fun _ _ _ _ h₁ h₂ => by rw [map_add]; exact Submodule.add_mem _ h₁ h₂)
    (fun r _ _ hy => by rw [map_smul]; exact Submodule.smul_mem _ r hy) hb₂
  intro c hc; refine Submodule.mem_sup_right (Submodule.subset_span ?_)
  cases q with
  | zero =>
    rcases hc with rfl | ⟨j, _, _, hj, _⟩
    · rw [map_zero]; cases n with
      | zero => exact hasSmallImage_zero
      | succ m => exact ⟨hasSmallImage_zero, 0, Submodule.zero_mem _, 0, hasSmallImage_zero, by simp⟩
    · exact (Nat.not_lt_zero j hj).elim
  | succ q' =>
    obtain ⟨hsm, t, ht, d, hd, hbd⟩ := hc
    cases n with
    | zero => omega
    | succ k =>
      refine ⟨prodFree_smallImage_right h a hsm, prodFree (by omega) X Y a t,
        prodFree_triv_right _ a ht,
        leibnizLeft p (q' + 1) k h a c + prodFree (by omega) X Y a d,
        hasSmallImage_add
          (by cases p with | zero => exact hasSmallImage_zero | succ p' => exact prodFree_smallImage_right _ _ hsm)
          (prodFree_smallImage_right _ a hd), ?_⟩
      rw [stdBdyFree_prodFree h a c]; simp only [leibnizRight, hbd, map_add]; abel

noncomputable def stdProd (p q n : ℕ) (h : p + q = n) (X Y : SmoothManifold) :
    TensorProduct (ZMod 2) (GC stdBdyFree p X) (GC stdBdyFree q Y) →ₗ[ZMod 2]
      GC stdBdyFree n (smoothProd X Y) :=
  TensorProduct.lift <| Submodule.liftQ (NeglSub stdBdyFree p X)
    { toFun := fun a => Submodule.mapQ (NeglSub stdBdyFree q Y)
        (NeglSub stdBdyFree n (smoothProd X Y)) (prodFree h X Y a)
        (fun _ hb => prodFree_negl_right h a hb)
      map_add' := fun _ _ => LinearMap.ext fun qb =>
        Submodule.Quotient.induction_on _ qb fun _ => by
          simp [Submodule.mapQ_apply, ← Submodule.Quotient.mk_add]
      map_smul' := fun _ _ => LinearMap.ext fun qb =>
        Submodule.Quotient.induction_on _ qb fun _ => by
          simp [Submodule.mapQ_apply, ← Submodule.Quotient.mk_smul] }
    (fun a ha => LinearMap.ext fun qb => Submodule.Quotient.induction_on _ qb fun b =>
      (Submodule.Quotient.mk_eq_zero _).mpr (prodFree_negl_left h ha b))

lemma prodFree_push {p q : ℕ} {X X' Y Y' : SmoothManifold}
    (f : ManifoldSmoothMap X X') (g : ManifoldSmoothMap Y Y')
    (a : FreeGC p X) (b : FreeGC q Y) :
    pushFree (p + q) (stdProducts.mapProd f g) (prodFree rfl X Y a b) =
      prodFree rfl X' Y' (pushFree p f a) (pushFree q g b) := by
  let pf : FreeGC (p + q) (smoothProd X Y) →ₗ[ZMod 2] FreeGC (p + q) (smoothProd X' Y') :=
    pushFree (p + q) (stdProducts.mapProd f g)
  change pf (prodFree rfl X Y a b) = prodFree rfl X' Y' (pushFree p f a) (pushFree q g b)
  refine Finsupp.induction a (by
      simp only [map_zero, LinearMap.zero_apply])
    fun ca ra _ _ _ iha => ?_
  simp only [map_add, LinearMap.add_apply]; rw [iha]; congr 1
  rw [show Finsupp.single ca ra = ra • Finsupp.single ca 1 from by simp]
  simp only [map_smul, LinearMap.smul_apply]; congr 1
  refine Quot.inductionOn ca fun s =>
    Finsupp.induction b (by simp only [map_zero]) fun cb rb _ _ _ ihb => ?_
  rw [map_add, map_add, map_add, map_add, ihb]; congr 1
  rw [show Finsupp.single cb rb = rb • Finsupp.single cb 1 from by simp,
      map_smul, map_smul, map_smul, map_smul]; congr 1
  refine Quot.inductionOn cb fun t => ?_
  change pushFree (p + q) (stdProducts.mapProd f g) (prodFree rfl X Y (singleGen s) (singleGen t)) =
    prodFree rfl X' Y' (pushFree p f (singleGen s)) (pushFree q g (singleGen t))
  rw [prodFree_single, pushFree_single, pushFree_single, prodFree_single]
  exact pushFree_single (stdProducts.mapProd f g) (prodGen rfl s t)

lemma stdProd_nat {p q n : ℕ} (h : p + q = n) {X X' Y Y' : SmoothManifold}
    (f : ManifoldSmoothMap X X') (g : ManifoldSmoothMap Y Y')
    (u : TensorProduct (ZMod 2) (GC stdBdyFree p X) (GC stdBdyFree q Y)) :
    stdPush n (stdProducts.mapProd f g) (stdProd p q n h X Y u) =
      stdProd p q n h X' Y' (TensorProduct.map (stdPush p f) (stdPush q g) u) := by
  subst h
  let sp : GC stdBdyFree (p + q) (smoothProd X Y) →ₗ[ZMod 2] GC stdBdyFree (p + q) (smoothProd X' Y') :=
    stdPush (p + q) (stdProducts.mapProd f g)
  change sp (stdProd p q (p + q) rfl X Y u) =
    stdProd p q (p + q) rfl X' Y' (TensorProduct.map (stdPush p f) (stdPush q g) u)
  refine TensorProduct.induction_on u (by
      simp only [map_zero])
    (fun qa qb => Submodule.Quotient.induction_on _ qa fun a =>
      Submodule.Quotient.induction_on _ qb fun b =>
        congr_arg Submodule.Quotient.mk (prodFree_push f g a b))
    (fun _ _ h₁ h₂ => by simp only [map_add, h₁, h₂])

noncomputable def stdSystem : GeometricChainSystem stdProducts where
  bdyFree := stdBdyFree
  bdyFree_spec := isBoundaryFreeOp_std
  bdy := stdBdy
  bdy_mk _ _ _ := rfl
  bdy_bdy k X x := Submodule.Quotient.induction_on _ x fun c =>
    (Submodule.Quotient.mk_eq_zero _).mpr
      (Submodule.mem_sup_left (stdBdyFree_stdBdyFree_mem_triv k X c))
  push := stdPush
  push_gen k {_ _} f s hs := by
    change Submodule.Quotient.mk (pushFree k f (singleGen s)) = Submodule.Quotient.mk _
    rw [pushFree_single]; rfl
  push_bdy k {X Y} f x := Submodule.Quotient.induction_on _ x fun c =>
    congr_arg Submodule.Quotient.mk (pushFree_bdyFree k f c)
  prod := stdProd
  prod_gen _ _ X Y s t st e he hmap := by
    change Submodule.Quotient.mk (prodFree rfl X Y (singleGen s) (singleGen t)) =
      Submodule.Quotient.mk (singleGen st)
    rw [prodFree_single]
    exact congr_arg Submodule.Quotient.mk (congr_arg (Finsupp.single · (1 : ZMod 2))
      (Quot.sound ⟨(cornerReindexSelf _).symm.trans (cornerDiffeo_of_isCornerProduct he),
        fun z => by
          have hz := hmap (e.symm z)
          have hzz : e (e.symm z) = z := e.apply_symm_apply z
          dsimp only [CornerDiffeo.trans, CornerDiffeo.symm, cornerReindexSelf,
            cornerDiffeo_of_isCornerProduct, prodGen]
          exact hz.trans (by rw [hzz])⟩))
  prod_eq {_ _ _} h₁ h₂ _ _ := by cases Subsingleton.elim h₁ h₂; rfl
  prod_nat {_ _ _} h {_ _ _ _} f g u := stdProd_nat h f g u
  prod_assoc {p q r _ _ _} hpq hqr h₁ h₂ X Y Z qa qb qc := by
    subst hpq; subst hqr; subst h₁
    refine Submodule.Quotient.induction_on _ qa fun a =>
      Submodule.Quotient.induction_on _ qb fun b =>
      Submodule.Quotient.induction_on _ qc fun c => congr_arg Submodule.Quotient.mk ?_
    let pXY := prodFree (rfl : p + q = p + q) X Y
    let pYZ := prodFree (rfl : q + r = q + r) Y Z
    let pL := prodFree (rfl : (p + q) + r = (p + q) + r) (smoothProd X Y) Z
    let pR := prodFree h₂ X (smoothProd Y Z)
    let af : FreeGC (p + q + r) (smoothProd (smoothProd X Y) Z) →ₗ[ZMod 2]
        FreeGC (p + q + r) (smoothProd X (smoothProd Y Z)) :=
      pushFree (p + q + r) (stdProducts.assoc X Y Z)
    change af (pL (pXY a b) c) = pR a (pYZ b c)
    refine Finsupp.induction a (by simp only [map_zero, LinearMap.zero_apply])
      fun ca ra _ _ _ iha => ?_
    rw [map_add, LinearMap.add_apply, map_add, LinearMap.add_apply, map_add, map_add, LinearMap.add_apply, iha]; congr 1
    rw [show Finsupp.single ca ra = ra • Finsupp.single ca 1 from by simp,
        map_smul, LinearMap.smul_apply, map_smul, LinearMap.smul_apply, map_smul, map_smul, LinearMap.smul_apply]; congr 1
    refine Quot.inductionOn ca fun s =>
      Finsupp.induction b (by simp only [map_zero, LinearMap.zero_apply])
        fun cb rb _ _ _ ihb => ?_
    rw [map_add, map_add, LinearMap.add_apply, map_add, map_add, LinearMap.add_apply, map_add, ihb]; congr 1
    rw [show Finsupp.single cb rb = rb • Finsupp.single cb 1 from by simp,
        map_smul, map_smul, LinearMap.smul_apply, map_smul, map_smul, LinearMap.smul_apply, map_smul]; congr 1
    refine Quot.inductionOn cb fun t =>
      Finsupp.induction c (by simp only [map_zero]) fun cc rc _ _ _ ihc => ?_
    simp only [map_add]; rw [ihc]; congr 1
    rw [show Finsupp.single cc rc = rc • Finsupp.single cc 1 from by simp,
        map_smul, map_smul, map_smul, map_smul]; congr 1
    refine Quot.inductionOn cc fun u => ?_
    dsimp only [af, pL, pXY, pR, pYZ]
    rw [show Finsupp.single (Quot.mk _ s) (1 : ZMod 2) = singleGen s from rfl,
        show Finsupp.single (Quot.mk _ t) (1 : ZMod 2) = singleGen t from rfl,
        show Finsupp.single (Quot.mk _ u) (1 : ZMod 2) = singleGen u from rfl,
        prodFree_single, prodFree_single, prodFree_single, prodFree_single]
    refine (pushFree_single (stdProducts.assoc X Y Z) _).trans
      (congr_arg (Finsupp.single · (1 : ZMod 2)) (Quot.sound ?_))
    have pST := isCornerProduct_cornerProd s.dom t.dom
    have pTU := isCornerProduct_cornerProd t.dom u.dom
    have pL := isCornerProduct_cornerProd (cornerReindex rfl (cornerProd s.dom t.dom)) u.dom
    have pR := isCornerProduct_cornerProd s.dom (cornerReindex rfl (cornerProd t.dom u.dom))
    let domL := cornerReindex (rfl : (p + q) + r = p + q + r)
      (cornerProd (cornerReindex (rfl : p + q = p + q) (cornerProd s.dom t.dom)) u.dom)
    let domR := cornerReindex h₂
      (cornerProd s.dom (cornerReindex (rfl : q + r = q + r) (cornerProd t.dom u.dom)))
    let pST0 := cornerProd s.dom t.dom
    let pTU0 := cornerProd t.dom u.dom
    let rST := cornerReindex (rfl : p + q = p + q) pST0
    let rTU := cornerReindex (rfl : q + r = q + r) pTU0
    let domL := cornerReindex (rfl : (p + q) + r = p + q + r) (cornerProd rST u.dom)
    let domR := cornerReindex h₂ (cornerProd s.dom rTU)
    have hL : IsCornerSmoothMap domL (cornerProd rST u.dom) id :=
      isCornerSmoothMap_reindexTo rfl (cornerProd rST u.dom)
    have hLfst : IsCornerSmoothMap domL rST (fun w => w.1) :=
      isCornerSmoothMap_comp (M₂ := cornerProd rST u.dom) pL.1 hL
    have hST : IsCornerSmoothMap domL pST0 (fun w => w.1) :=
      isCornerSmoothMap_comp (M₂ := rST) (isCornerSmoothMap_reindexTo rfl pST0) hLfst
    have hR : IsCornerSmoothMap domR (cornerProd s.dom rTU) id :=
      isCornerSmoothMap_reindexTo h₂ (cornerProd s.dom rTU)
    have hRsnd : IsCornerSmoothMap domR rTU (fun w => w.2) :=
      isCornerSmoothMap_comp (M₂ := cornerProd s.dom rTU) pR.2.1 hR
    have hTU : IsCornerSmoothMap domR pTU0 (fun w => w.2) :=
      isCornerSmoothMap_comp (M₂ := rTU) (isCornerSmoothMap_reindexTo rfl pTU0) hRsnd
    exact ⟨{
      toFun := fun w => (w.1.1, (w.1.2, w.2))
      invFun := fun w => ((w.1, w.2.1), w.2.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      smooth_to := by
        have h1 : IsCornerSmoothMap domL s.dom (fun w => w.1.1) :=
          isCornerSmoothMap_comp (M₂ := pST0) pST.1 hST
        have h2a : IsCornerSmoothMap domL t.dom (fun w => w.1.2) :=
          isCornerSmoothMap_comp (M₂ := pST0) pST.2.1 hST
        have h2b : IsCornerSmoothMap domL u.dom (fun w => w.2) :=
          isCornerSmoothMap_comp (M₂ := cornerProd rST u.dom) pL.2.1 hL
        have h2 : IsCornerSmoothMap domL rTU (fun w => (w.1.2, w.2)) :=
          isCornerSmoothMap_comp (M₂ := pTU0) (isCornerSmoothMap_reindexFrom rfl pTU0)
            (pTU.2.2 domL _ _ h2a h2b)
        exact isCornerSmoothMap_comp (M₂ := cornerProd s.dom rTU)
          (isCornerSmoothMap_reindexFrom h₂ (cornerProd s.dom rTU)) (pR.2.2 domL _ _ h1 h2)
      smooth_inv := by
        have h1a : IsCornerSmoothMap domR s.dom (fun w => w.1) :=
          isCornerSmoothMap_comp (M₂ := cornerProd s.dom rTU) pR.1 hR
        have h1b : IsCornerSmoothMap domR t.dom (fun w => w.2.1) :=
          isCornerSmoothMap_comp (M₂ := pTU0) pTU.1 hTU
        have h2 : IsCornerSmoothMap domR u.dom (fun w => w.2.2) :=
          isCornerSmoothMap_comp (M₂ := pTU0) pTU.2.1 hTU
        have h1 : IsCornerSmoothMap domR rST (fun w => (w.1, w.2.1)) :=
          isCornerSmoothMap_comp (M₂ := pST0) (isCornerSmoothMap_reindexFrom rfl pST0)
            (pST.2.2 domR _ _ h1a h1b)
        exact isCornerSmoothMap_comp (M₂ := cornerProd rST u.dom)
          (isCornerSmoothMap_reindexFrom rfl (cornerProd rST u.dom)) (pL.2.2 domR _ _ h1 h2)
    }, fun _ => rfl⟩

lemma castTensor_proj {X Y : SmoothManifold} {m : ℕ}
    {pq₁ pq₂ : {ab : ℕ × ℕ // ab.1 + ab.2 = m}} (h : pq₁ = pq₂)
    (u : ∀ pq : {ab : ℕ × ℕ // ab.1 + ab.2 = m},
      TensorProduct (ZMod 2) (GC stdBdyFree pq.1.1 X) (GC stdBdyFree pq.1.2 Y))
    {R : Type 1}
    (F : ∀ pq : {ab : ℕ × ℕ // ab.1 + ab.2 = m},
      TensorProduct (ZMod 2) (GC stdBdyFree pq.1.1 X) (GC stdBdyFree pq.1.2 Y) → R) :
    F pq₁ (u pq₁) = F pq₂ (u pq₂) := by subst h; rfl

noncomputable def stdProdLeftStep (X Y : SmoothManifold) (n : ℕ) :
    ∀ (p q : ℕ), p + q = n + 1 →
      TensorProduct (ZMod 2) (GC stdBdyFree p X) (GC stdBdyFree q Y) →ₗ[ZMod 2]
        GC stdBdyFree n (smoothProd X Y)
  | 0, _, _ => 0
  | p' + 1, q, h =>
    (stdProd p' q n (by omega) X Y).comp (TensorProduct.map (stdBdy p' X) LinearMap.id)

noncomputable def stdProdRightStep (X Y : SmoothManifold) (n : ℕ) :
    ∀ (p q : ℕ), p + q = n + 1 →
      TensorProduct (ZMod 2) (GC stdBdyFree p X) (GC stdBdyFree q Y) →ₗ[ZMod 2]
        GC stdBdyFree n (smoothProd X Y)
  | _, 0, _ => 0
  | p, q' + 1, h =>
    (stdProd p q' n (by omega) X Y).comp (TensorProduct.map LinearMap.id (stdBdy q' Y))

lemma stdBdy_stdProd_step (X Y : SmoothManifold) (n : ℕ) :
    ∀ (p q : ℕ) (h : p + q = n + 1)
      (v : TensorProduct (ZMod 2) (GC stdBdyFree p X) (GC stdBdyFree q Y)),
      stdBdy n (smoothProd X Y) (stdProd p q (n + 1) h X Y v) =
        stdProdLeftStep X Y n p q h v + stdProdRightStep X Y n p q h v := by
  intro p q h v
  refine TensorProduct.induction_on v (by simp only [map_zero, add_zero])
    (fun qa qb => Submodule.Quotient.induction_on _ qa fun a =>
      Submodule.Quotient.induction_on _ qb fun b => ?_)
    (fun w₁ w₂ h₁ h₂ => by simp only [map_add, h₁, h₂]; abel)
  change Submodule.Quotient.mk (stdBdyFree n (smoothProd X Y) (prodFree h X Y a b)) = _
  rw [stdBdyFree_prodFree h a b, Submodule.Quotient.mk_add]
  congr 1
  · cases p with
    | zero => simp [leibnizLeft, stdProdLeftStep]
    | succ p' => rfl
  · cases q with
    | zero => simp [leibnizRight, stdProdRightStep]
    | succ q' => rfl

lemma stdProduct_isChainMap : ProductIsChainMap stdSystem := by
  intro X Y n u0
  let u : ∀ pq : {ab : ℕ × ℕ // ab.1 + ab.2 = n + 1},
      TensorProduct (ZMod 2) (GC stdBdyFree pq.1.1 X) (GC stdBdyFree pq.1.2 Y) := u0
  simp only [totalProd, tensorBdy, tensorBdyLeft, tensorBdyRight, LinearMap.sum_apply,
    LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.add_apply]
  change stdBdy n (smoothProd X Y)
      (∑ i : Fin (n + 2), stdProd (splitIndex (n + 1) i).1.1 (splitIndex (n + 1) i).1.2
        (n + 1) (splitIndex (n + 1) i).2 X Y (u (splitIndex (n + 1) i))) =
    ∑ j : Fin (n + 1), stdProd (splitIndex n j).1.1 (splitIndex n j).1.2
      n (splitIndex n j).2 X Y
        (TensorProduct.map (stdBdy (splitIndex n j).1.1 X) LinearMap.id
          (u ⟨((splitIndex n j).1.1 + 1, (splitIndex n j).1.2),
            (Nat.succ_add _ _).trans (congrArg Nat.succ (splitIndex n j).2)⟩) +
         TensorProduct.map LinearMap.id (stdBdy (splitIndex n j).1.2 Y)
          (u ⟨((splitIndex n j).1.1, (splitIndex n j).1.2 + 1),
            (Nat.add_succ _ _).trans (congrArg Nat.succ (splitIndex n j).2)⟩))
  rw [map_sum]
  simp_rw [stdBdy_stdProd_step, map_add, Finset.sum_add_distrib]
  congr 1
  · rw [Fin.sum_univ_succ]
    have hz : stdProdLeftStep X Y n (splitIndex (n + 1) 0).1.1 (splitIndex (n + 1) 0).1.2
        (splitIndex (n + 1) 0).2 (u (splitIndex (n + 1) 0)) = 0 := rfl
    rw [hz, zero_add]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hidx : splitIndex (n + 1) j.succ =
        ⟨((splitIndex n j).1.1 + 1, (splitIndex n j).1.2),
          (Nat.succ_add _ _).trans (congrArg Nat.succ (splitIndex n j).2)⟩ :=
      Subtype.ext (Prod.ext rfl (by dsimp [splitIndex]; omega))
    exact castTensor_proj hidx u (fun pq v => stdProdLeftStep X Y n pq.1.1 pq.1.2 pq.2 v)
  · rw [Fin.sum_univ_castSucc]
    have hl : stdProdRightStep X Y n (splitIndex (n + 1) (Fin.last (n + 1))).1.1
        (splitIndex (n + 1) (Fin.last (n + 1))).1.2
        (splitIndex (n + 1) (Fin.last (n + 1))).2
        (u (splitIndex (n + 1) (Fin.last (n + 1)))) = 0 := by
      have hq0 : (splitIndex (n + 1) (Fin.last (n + 1))).1.2 = 0 := Nat.sub_self (n + 1)
      generalize splitIndex (n + 1) (Fin.last (n + 1)) = pq at hq0
      rcases pq with ⟨⟨p, q⟩, hpq⟩; dsimp only at hq0; subst hq0; rfl
    rw [hl, add_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hidx : splitIndex (n + 1) j.castSucc =
        ⟨((splitIndex n j).1.1, (splitIndex n j).1.2 + 1),
          (Nat.add_succ _ _).trans (congrArg Nat.succ (splitIndex n j).2)⟩ :=
      Subtype.ext (Prod.ext rfl (by dsimp [splitIndex]; omega))
    exact castTensor_proj hidx u (fun pq v => stdProdRightStep X Y n pq.1.1 pq.1.2 pq.2 v)
/-! ### Section 4: 1D & 2D Sard, Regular-Fiber Charts, and Compact 1-Manifold Boundary Parity -/

lemma sard_1d_Icc {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hd : ∀ t ∈ Icc a b, DifferentiableAt ℝ f t) (hc : ContinuousOn (deriv f) (Icc a b)) :
    MeasureTheory.volume (f '' {t ∈ Icc a b | deriv f t = 0}) = 0 := by
  let S := {t ∈ Icc a b | deriv f t = 0}
  rcases eq_or_lt_of_le hab with rfl | hlt
  · refine Set.Subsingleton.measure_zero ?_ _
    rintro _ ⟨t₁, ht₁, rfl⟩ _ ⟨t₂, ht₂, rfl⟩
    rw [show t₁ = a from le_antisymm ht₁.1.2 ht₁.1.1, show t₂ = a from le_antisymm ht₂.1.2 ht₂.1.1]
  · refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε₀ hε₀ _ => ?_) (bot_le)
    rw [zero_add]
    let ε : ℝ := (min (ε₀ : ℝ) 1) / (4 * (b - a))
    have hε : 0 < ε := by
      refine div_pos (lt_min ?_ one_pos) (by linarith)
      exact NNReal.coe_pos.mpr hε₀
    obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuousOn_iff.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous hc) ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt ((b - a) / δ)
    have hNpos : 0 < N := Nat.pos_of_ne_zero fun h0 => by
      simp [h0] at hN; linarith [div_pos (sub_pos.mpr hlt) hδ]
    have hNreal : (0 : ℝ) < N := Nat.cast_pos.mpr hNpos
    let h : ℝ := (b - a) / N
    have hh : 0 < h := div_pos (sub_pos.mpr hlt) hNreal
    have hhδ : h < δ := by
      rw [div_lt_iff₀ hNreal]; have := (div_lt_iff₀ hδ).mp hN; nlinarith
    let J : Fin N → Set ℝ := fun k => Icc (a + k.1 * h) (a + (k.1 + 1 : ℝ) * h)
    have hJsub : ∀ k : Fin N, J k ⊆ Icc a b := fun k t ht => by
      have hk1 : (k.1 + 1 : ℝ) ≤ N := by exact_mod_cast Nat.succ_le_of_lt k.2
      have hkh : (k.1 + 1 : ℝ) * h ≤ b - a := by
        calc (k.1 + 1 : ℝ) * h ≤ N * ((b - a) / N) :=
              mul_le_mul_of_nonneg_right hk1 hh.le
          _ = b - a := mul_div_cancel₀ _ hNreal.ne'
      exact ⟨by linarith [ht.1, mul_nonneg (Nat.cast_nonneg k.1) hh.le], by linarith [ht.2]⟩
    have hcov : S ⊆ ⋃ k : Fin N, J k ∩ S := fun t ht => by
      let m : ℕ := min (N - 1) ⌊(t - a) / h⌋₊
      have hm : m < N := lt_of_le_of_lt (Nat.min_le_left _ _) (Nat.sub_lt hNpos Nat.one_pos)
      refine mem_iUnion.mpr ⟨⟨m, hm⟩, ⟨?_, ?_⟩, ht⟩
      · have h1 : (m : ℝ) ≤ (t - a) / h :=
          (Nat.cast_le.mpr (Nat.min_le_right _ _)).trans
            (Nat.floor_le (div_nonneg (sub_nonneg.mpr ht.1.1) hh.le))
        have := (le_div_iff₀ hh).mp h1; linarith
      · rcases le_total (N - 1) ⌊(t - a) / h⌋₊ with hle | hle
        · have hmeq : m = N - 1 := Nat.min_eq_left hle
          have : (m : ℝ) + 1 = N := by
            rw [hmeq]; exact_mod_cast Nat.sub_add_cancel (Nat.succ_le_of_lt hNpos)
          rw [this]; have : (N : ℝ) * h = b - a := mul_div_cancel₀ _ hNreal.ne'
          linarith [ht.1.2]
        · have hmeq : m = ⌊(t - a) / h⌋₊ := Nat.min_eq_right hle
          have h1 : (t - a) / h < (m : ℝ) + 1 := by rw [hmeq]; exact Nat.lt_floor_add_one _
          have := (div_lt_iff₀ hh).mp h1; linarith
    have hstep : ∀ k : Fin N,
        MeasureTheory.volume (f '' (J k ∩ S)) ≤ ENNReal.ofReal (2 * ε * h) := fun k => by
      by_cases hne : (J k ∩ S).Nonempty
      · obtain ⟨t₀, ht₀J, ht₀S⟩ := hne
        have hsub : f '' (J k ∩ S) ⊆ Icc (f t₀ - ε * h) (f t₀ + ε * h) := by
          rintro _ ⟨t, ⟨htJ, _⟩, rfl⟩
          have hbd : ∀ s ∈ J k, ‖deriv f s‖ ≤ ε := fun s hs => by
            have hd1 : dist s t₀ < δ := by
              rw [Real.dist_eq, abs_lt]
              exact ⟨by linarith [hs.1, ht₀J.2], by linarith [hs.2, ht₀J.1]⟩
            have := huc s (hJsub k hs) t₀ (hJsub k ht₀J) hd1
            rw [ht₀S.2, dist_zero_right] at this; exact this.le
          have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le
            (fun s hs => hd s (hJsub k hs)) hbd (convex_Icc _ _) ht₀J htJ
          rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
          have htd : |t - t₀| ≤ h := abs_le.mpr
            ⟨by linarith [htJ.1, ht₀J.2], by linarith [htJ.2, ht₀J.1]⟩
          have hle : |f t - f t₀| ≤ ε * h :=
            hmvt.trans (mul_le_mul_of_nonneg_left htd hε.le)
          exact ⟨by linarith [(abs_le.mp hle).1], by linarith [(abs_le.mp hle).2]⟩
        refine (MeasureTheory.measure_mono hsub).trans ?_
        rw [Real.volume_Icc]; exact ENNReal.ofReal_le_ofReal (by linarith)
      · rw [Set.not_nonempty_iff_eq_empty.mp hne, image_empty, MeasureTheory.measure_empty]
        exact bot_le
    calc MeasureTheory.volume (f '' S)
        ≤ MeasureTheory.volume (⋃ k : Fin N, f '' (J k ∩ S)) :=
          MeasureTheory.measure_mono ((image_mono hcov).trans (image_iUnion.subset))
      _ ≤ ∑ k : Fin N, MeasureTheory.volume (f '' (J k ∩ S)) := MeasureTheory.measure_iUnion_fintype_le _ _
      _ ≤ ∑ _k : Fin N, ENNReal.ofReal (2 * ε * h) := Finset.sum_le_sum fun k _ => hstep k
      _ = ENNReal.ofReal ((N : ℝ) * (2 * ε * h)) := by
          simp [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg N)]
      _ ≤ ↑ε₀ := by
          have heq : (N : ℝ) * (2 * ε * h) = (min (ε₀ : ℝ) 1) / 2 := by
            simp only [h, ε]; field_simp; ring
          rw [heq]
          have h1 : (min (ε₀ : ℝ) 1) / 2 ≤ (ε₀ : ℝ) := by
            linarith [min_le_left (ε₀ : ℝ) 1, min_le_right (ε₀ : ℝ) 1,
              show (0 : ℝ) ≤ (ε₀ : ℝ) from NNReal.coe_nonneg ε₀]
          exact (ENNReal.ofReal_le_ofReal h1).trans (by simp [ENNReal.ofReal_coe_nnreal])

lemma sard_1d_open {f : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U) (hf : ContDiffOn ℝ ⊤ f U) :
    MeasureTheory.volume (f '' {t ∈ U | deriv f t = 0}) = 0 := by
  let Idx := {q : ℚ × ℚ // (q.1 : ℝ) ≤ q.2 ∧ Icc (q.1 : ℝ) q.2 ⊆ U}
  have hcov : f '' {t ∈ U | deriv f t = 0} ⊆
      ⋃ q : Idx, f '' {t ∈ Icc (q.1.1 : ℝ) q.1.2 | deriv f t = 0} := by
    rintro _ ⟨t, ⟨htU, hdt⟩, rfl⟩
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU t htU
    obtain ⟨q₁, hq₁a, hq₁b⟩ := exists_rat_btwn (sub_lt_self t hr)
    obtain ⟨q₂, hq₂a, hq₂b⟩ := exists_rat_btwn (lt_add_of_pos_right t hr)
    have hsub : Icc (q₁ : ℝ) q₂ ⊆ U := fun s hs => hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [hs.1], by linarith [hs.2]⟩)
    exact mem_iUnion.mpr ⟨⟨(q₁, q₂), by linarith, hsub⟩, t, ⟨⟨hq₁b.le, hq₂a.le⟩, hdt⟩, rfl⟩
  refine MeasureTheory.measure_mono_null hcov (MeasureTheory.measure_iUnion_null fun q => ?_)
  have hca : ∀ t ∈ Icc (q.1.1 : ℝ) q.1.2, ContDiffAt ℝ ⊤ f t := fun t ht =>
    (hf t (q.2.2 ht)).contDiffAt (hU.mem_nhds (q.2.2 ht))
  exact sard_1d_Icc q.2.1 (fun t ht => (hca t ht).differentiableAt (by simp))
    (fun t ht => by
      have hc1 : ContinuousAt (fun s => fderiv ℝ f s 1) t :=
        (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).continuous.continuousAt.comp
          (((hca t ht).fderiv_right (m := ⊤) le_top).continuousAt)
      have hev : (fun s => fderiv ℝ f s 1) =ᶠ[𝓝 t] deriv f := by
        filter_upwards [hU.mem_nhds (q.2.2 ht)] with s hs
        have hds := (((hf s hs).contDiffAt (hU.mem_nhds hs)).differentiableAt (by simp)).hasDerivAt
        rw [hds.hasFDerivAt.fderiv]; exact one_smul ℝ (deriv f s)
      exact (hc1.congr hev).continuousWithinAt)

lemma sard_2d_c2 {f : (Fin 2 → ℝ) → ℝ} {U : Set (Fin 2 → ℝ)} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ⊤ f U) :
    MeasureTheory.volume
      (f '' {x ∈ U | fderiv ℝ f x = 0 ∧ fderiv ℝ (fderiv ℝ f) x = 0}) = 0 := by
  let g₁ := fderiv ℝ f
  let g₂ := fderiv ℝ g₁
  let C₂ := {x ∈ U | g₁ x = 0 ∧ g₂ x = 0}
  have hca : ∀ x ∈ U, ContDiffAt ℝ ⊤ f x := fun x hx => (hf x hx).contDiffAt (hU.mem_nhds hx)
  have hg₁ : ContDiffOn ℝ ⊤ g₁ U := fun x hx =>
    ((hca x hx).fderiv_right (m := ⊤) le_top).contDiffWithinAt
  have hg₂ : ContDiffOn ℝ ⊤ g₂ U := fun x hx =>
    (((hg₁ x hx).contDiffAt (hU.mem_nhds hx)).fderiv_right (m := ⊤) le_top).contDiffWithinAt
  let entry : Fin 2 × Fin 2 → (Fin 2 → ℝ) → ℝ :=
    fun ab x => g₂ x (Pi.single ab.1 1) (Pi.single ab.2 1)
  have hentry_cd : ∀ ab, ContDiffOn ℝ ⊤ (entry ab) U := fun ab x hx => by
    let ev1 : ((Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) →L[ℝ] ℝ) →L[ℝ] ((Fin 2 → ℝ) →L[ℝ] ℝ) :=
      ContinuousLinearMap.apply ℝ ((Fin 2 → ℝ) →L[ℝ] ℝ) (Pi.single ab.1 1)
    let ev2 : ((Fin 2 → ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ ℝ (Pi.single ab.2 1)
    have h1 : ContDiffAt ℝ ⊤ (ev1 ∘ g₂) x :=
      ev1.contDiff.contDiffAt.comp x ((hg₂ x hx).contDiffAt (hU.mem_nhds hx))
    exact (ev2.contDiff.contDiffAt.comp x h1).contDiffWithinAt
  have hg₃_cont : ∀ ab, ContinuousOn (fun x => ‖fderiv ℝ (entry ab) x‖) U := fun ab x hx =>
    ((((hentry_cd ab x hx).contDiffAt (hU.mem_nhds hx)).fderiv_right (m := ⊤) le_top).continuousAt.norm).continuousWithinAt
  let qpt : (Fin 2 → ℚ) → (Fin 2 → ℝ) := fun c i => (c i : ℝ)
  let Idx := {cr : (Fin 2 → ℚ) × ℚ // (0 : ℝ) < cr.2 ∧ Metric.closedBall (qpt cr.1) cr.2 ⊆ U}
  have hcov : f '' C₂ ⊆ ⋃ cr : Idx, f '' (Metric.closedBall (qpt cr.1.1) cr.1.2 ∩ C₂) := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨R, hR, hB⟩ := Metric.isOpen_iff.mp hU x hx.1
    obtain ⟨r, hr0, hrR⟩ := exists_rat_btwn (half_pos hR)
    have hrx : ∀ i : Fin 2, ∃ q : ℚ, |(x i) - (q : ℝ)| < (r : ℝ) := fun i => by
      obtain ⟨q, h1, h2⟩ := exists_rat_btwn (show x i - r < x i + r by linarith)
      exact ⟨q, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
    let c : Fin 2 → ℚ := fun i => (hrx i).choose
    have hxc : x ∈ Metric.closedBall (qpt c) r := by
      rw [Metric.mem_closedBall, dist_pi_le_iff (by positivity)]
      intro i; exact ((hrx i).choose_spec).le
    have hsub : Metric.closedBall (qpt c) r ⊆ U := fun y hy => hB (by
      calc dist y x ≤ dist y (qpt c) + dist x (qpt c) := dist_triangle_right _ _ _
        _ ≤ r + r := add_le_add hy hxc
        _ < R := by linarith)
    exact mem_iUnion.mpr ⟨⟨(c, r), by linarith, hsub⟩, x, ⟨hxc, hx⟩, rfl⟩
  refine MeasureTheory.measure_mono_null hcov (MeasureTheory.measure_iUnion_null fun cr => ?_)
  let c := qpt cr.1.1
  let r : ℝ := cr.1.2
  have hr : 0 < r := cr.2.1
  let Q := Metric.closedBall c r
  have hQU : Q ⊆ U := cr.2.2
  have hbd : ∀ ab : Fin 2 × Fin 2, ∃ B : ℝ, 0 ≤ B ∧ ∀ z ∈ Q, ‖fderiv ℝ (entry ab) z‖ ≤ B := fun ab => by
    obtain ⟨B₀, hB₀⟩ := (isCompact_closedBall c r).exists_bound_of_continuousOn ((hg₃_cont ab).mono hQU)
    exact ⟨max B₀ 0, le_max_right _ _, fun z hz =>
      ((Real.le_norm_self _).trans (hB₀ z hz)).trans (le_max_left _ _)⟩
  let K : ℝ := ∑ ab : Fin 2 × Fin 2, (hbd ab).choose
  let M : ℝ := 4 * K
  have hM : 0 ≤ M := mul_nonneg (by norm_num) (Finset.sum_nonneg fun ab _ => (hbd ab).choose_spec.1)
  have hcubic : ∀ x₀ ∈ Q ∩ C₂, ∀ x ∈ Q, |f x - f x₀| ≤ M * ‖x - x₀‖ ^ 3 := by
    intro x₀ ⟨hx₀Q, hx₀C⟩ x hxQ
    have hdg₁ : ∀ y ∈ Q, DifferentiableAt ℝ g₁ y := fun y hy =>
      ((hg₁ y (hQU hy)).contDiffAt (hU.mem_nhds (hQU hy))).differentiableAt (by simp)
    have hdf : ∀ y ∈ Q, DifferentiableAt ℝ f y := fun y hy =>
      (hca y (hQU hy)).differentiableAt (by simp)
    have hb_ent : ∀ ab, ∀ y ∈ Q, |entry ab y| ≤ K * ‖y - x₀‖ := fun ab y hy => by
      have hde : ∀ z ∈ Q, DifferentiableAt ℝ (entry ab) z := fun z hz =>
        ((hentry_cd ab z (hQU hz)).contDiffAt (hU.mem_nhds (hQU hz))).differentiableAt (by simp)
      have hBK : (hbd ab).choose ≤ K :=
        Finset.single_le_sum (fun i _ => (hbd i).choose_spec.1) (Finset.mem_univ ab)
      have := Convex.norm_image_sub_le_of_norm_fderiv_le hde
        (fun z hz => ((hbd ab).choose_spec.2 z hz).trans hBK) (convex_closedBall c r) hx₀Q hy
      simpa [entry, hx₀C.2.2, Real.norm_eq_abs] using this
    have hb₂ : ∀ y ∈ Q, ‖g₂ y‖ ≤ M * ‖y - x₀‖ := fun y hy =>
      ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hM (norm_nonneg _)) fun u =>
        ContinuousLinearMap.opNorm_le_bound _
          (mul_nonneg (mul_nonneg hM (norm_nonneg _)) (norm_nonneg _)) fun v => by
            rw [Real.norm_eq_abs]
            have hu : u = ∑ a : Fin 2, u a • Pi.single a (1 : ℝ) := by
              ext s; simp [Finset.sum_apply, Pi.single_apply]
            have hv : v = ∑ b : Fin 2, v b • Pi.single b (1 : ℝ) := by
              ext s; simp [Finset.sum_apply, Pi.single_apply]
            have hexp : g₂ y u v = ∑ a : Fin 2, ∑ b : Fin 2, u a * v b * entry (a, b) y := by
              conv_lhs => rw [hu, hv]
              simp only [Fin.sum_univ_two, entry, map_add, map_smul, add_apply,
                FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
              ring
            rw [hexp]
            refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
            have hterm : ∀ a : Fin 2,
                |∑ b : Fin 2, u a * v b * entry (a, b) y| ≤ 2 * (K * ‖y - x₀‖ * ‖u‖ * ‖v‖) := fun a => by
              refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
              have hbt : ∀ b : Fin 2,
                  |u a * v b * entry (a, b) y| ≤ K * ‖y - x₀‖ * ‖u‖ * ‖v‖ := fun b => by
                rw [abs_mul, abs_mul]
                have hua : |u a| ≤ ‖u‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm u a
                have hvb : |v b| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm v b
                calc |u a| * |v b| * |entry (a, b) y|
                    ≤ ‖u‖ * ‖v‖ * (K * ‖y - x₀‖) :=
                      mul_le_mul (mul_le_mul hua hvb (abs_nonneg _) (norm_nonneg _))
                        (hb_ent (a, b) y hy) (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
                  _ = K * ‖y - x₀‖ * ‖u‖ * ‖v‖ := by ring
              calc ∑ b : Fin 2, |u a * v b * entry (a, b) y|
                  ≤ ∑ _b : Fin 2, (K * ‖y - x₀‖ * ‖u‖ * ‖v‖) := Finset.sum_le_sum fun b _ => hbt b
                _ = 2 * (K * ‖y - x₀‖ * ‖u‖ * ‖v‖) := by simp [two_mul]
            calc ∑ a : Fin 2, |∑ b : Fin 2, u a * v b * entry (a, b) y|
                ≤ ∑ _a : Fin 2, (2 * (K * ‖y - x₀‖ * ‖u‖ * ‖v‖)) := Finset.sum_le_sum fun a _ => hterm a
              _ = M * ‖y - x₀‖ * ‖u‖ * ‖v‖ := by simp [M]; ring
    have hb₁ : ∀ z ∈ Q, ‖g₁ z‖ ≤ M * ‖z - x₀‖ ^ 2 := fun z hz => by
      let S := Metric.closedBall x₀ ‖z - x₀‖ ∩ Q
      have hconv : Convex ℝ S := (convex_closedBall _ _).inter (convex_closedBall _ _)
      have := Convex.norm_image_sub_le_of_norm_fderiv_le
        (fun y hy => hdg₁ y hy.2)
        (fun y hy => (hb₂ y hy.2).trans (mul_le_mul_of_nonneg_left
          (by simpa [dist_eq_norm] using hy.1) hM))
        hconv ⟨Metric.mem_closedBall_self (norm_nonneg _), hx₀Q⟩
        ⟨by simp [dist_eq_norm], hz⟩
      simpa [hx₀C.2.1, sq, mul_assoc] using this
    let S := Metric.closedBall x₀ ‖x - x₀‖ ∩ Q
    have hconv : Convex ℝ S := (convex_closedBall _ _).inter (convex_closedBall _ _)
    have := Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => hdf z hz.2)
      (fun z hz => (hb₁ z hz.2).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (by simpa [dist_eq_norm] using hz.1) 2) hM))
      hconv ⟨Metric.mem_closedBall_self (norm_nonneg _), hx₀Q⟩
      ⟨by simp [dist_eq_norm], hxQ⟩
    rw [Real.norm_eq_abs] at this
    exact this.trans (by ring_nf; rfl)
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε₀ hε₀ _ => ?_) (bot_le)
  rw [zero_add]
  have hεr : (0 : ℝ) < (ε₀ : ℝ) := NNReal.coe_pos.mpr hε₀
  obtain ⟨N, hN⟩ := exists_nat_gt ((16 * M * r ^ 3 + 1) / ε₀)
  have hNpos : 0 < N := Nat.pos_of_ne_zero fun h0 => by
    simp [h0] at hN; linarith [div_pos (by positivity : 0 < 16 * M * r ^ 3 + 1) hεr]
  have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hNpos
  let δ : ℝ := r / N
  have hδ : 0 < δ := div_pos hr hNr
  let ctr : Fin N × Fin N → (Fin 2 → ℝ) := fun ab =>
    ![c 0 - r + (2 * (ab.1.1 : ℝ) + 1) * δ, c 1 - r + (2 * (ab.2.1 : ℝ) + 1) * δ]
  let B : Fin N × Fin N → Set (Fin 2 → ℝ) := fun ab => Metric.closedBall (ctr ab) δ ∩ Q
  have h1d : ∀ (c₀ x₀ : ℝ), |x₀ - c₀| ≤ r →
      ∃ k : Fin N, |x₀ - (c₀ - r + (2 * (k.1 : ℝ) + 1) * δ)| ≤ δ := fun c₀ x₀ hx₀ => by
    let m : ℕ := min (N - 1) ⌊(x₀ - (c₀ - r)) / (2 * δ)⌋₊
    have hm : m < N := lt_of_le_of_lt (Nat.min_le_left _ _) (Nat.sub_lt hNpos Nat.one_pos)
    refine ⟨⟨m, hm⟩, abs_le.mpr ⟨?_, ?_⟩⟩
    · have h1 : (m : ℝ) ≤ (x₀ - (c₀ - r)) / (2 * δ) :=
        (Nat.cast_le.mpr (Nat.min_le_right _ _)).trans
          (Nat.floor_le (div_nonneg (by linarith [(abs_le.mp hx₀).1]) (by linarith)))
      have := (le_div_iff₀ (show 0 < 2 * δ by linarith)).mp h1; linarith
    · rcases le_total (N - 1) ⌊(x₀ - (c₀ - r)) / (2 * δ)⌋₊ with hle | hle
      · have hmeq : (m : ℝ) + 1 = N := by
          rw [show m = N - 1 from Nat.min_eq_left hle]
          exact_mod_cast Nat.sub_add_cancel (Nat.succ_le_of_lt hNpos)
        have hNδ : (N : ℝ) * δ = r := mul_div_cancel₀ _ hNr.ne'
        have : (2 * (m : ℝ) + 1) * δ + δ = 2 * r := by nlinarith
        linarith [(abs_le.mp hx₀).2]
      · have h1 : (x₀ - (c₀ - r)) / (2 * δ) < (m : ℝ) + 1 := by
          rw [show m = ⌊(x₀ - (c₀ - r)) / (2 * δ)⌋₊ from Nat.min_eq_right hle]
          exact Nat.lt_floor_add_one _
        have := (div_lt_iff₀ (show 0 < 2 * δ by linarith)).mp h1; linarith
  have hQcov : Q ∩ C₂ ⊆ ⋃ ab : Fin N × Fin N, B ab ∩ C₂ := fun x ⟨hxQ, hxC⟩ => by
    have hpi := (dist_pi_le_iff hr.le).mp hxQ
    obtain ⟨k₀, hk₀⟩ := h1d (c 0) (x 0) (by simpa [Real.dist_eq] using hpi 0)
    obtain ⟨k₁, hk₁⟩ := h1d (c 1) (x 1) (by simpa [Real.dist_eq] using hpi 1)
    refine mem_iUnion.mpr ⟨(k₀, k₁), ⟨?_, hxQ⟩, hxC⟩
    rw [Metric.mem_closedBall, dist_pi_le_iff hδ.le]
    intro i; fin_cases i <;> simpa [ctr, Real.dist_eq]
  have hBvol : ∀ ab : Fin N × Fin N,
      MeasureTheory.volume (f '' (B ab ∩ C₂)) ≤ ENNReal.ofReal (16 * M * δ ^ 3) := fun ab => by
    by_cases hne : (B ab ∩ C₂).Nonempty
    · obtain ⟨x₀, ⟨hx₀B, hx₀Q⟩, hx₀C⟩ := hne
      have hsub : f '' (B ab ∩ C₂) ⊆ Icc (f x₀ - 8 * M * δ ^ 3) (f x₀ + 8 * M * δ ^ 3) := by
        rintro _ ⟨x, ⟨⟨hxB, hxQ⟩, _⟩, rfl⟩
        have hd : ‖x - x₀‖ ≤ 2 * δ := by
          rw [← dist_eq_norm]
          calc dist x x₀ ≤ dist x (ctr ab) + dist x₀ (ctr ab) := dist_triangle_right _ _ _
            _ ≤ δ + δ := add_le_add hxB hx₀B
            _ = 2 * δ := by ring
        have hc3 : |f x - f x₀| ≤ 8 * M * δ ^ 3 :=
          (hcubic x₀ ⟨hx₀Q, hx₀C⟩ x hxQ).trans (by
            have := pow_le_pow_left₀ (norm_nonneg (x - x₀)) hd 3
            have := mul_le_mul_of_nonneg_left this hM; linarith)
        exact ⟨by linarith [(abs_le.mp hc3).1], by linarith [(abs_le.mp hc3).2]⟩
      refine (MeasureTheory.measure_mono hsub).trans ?_
      rw [Real.volume_Icc]; exact ENNReal.ofReal_le_ofReal (by linarith)
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, image_empty, MeasureTheory.measure_empty]
      exact bot_le
  calc MeasureTheory.volume (f '' (Q ∩ C₂))
      ≤ MeasureTheory.volume (⋃ ab : Fin N × Fin N, f '' (B ab ∩ C₂)) :=
        MeasureTheory.measure_mono ((image_mono hQcov).trans image_iUnion.subset)
    _ ≤ ∑ ab : Fin N × Fin N, MeasureTheory.volume (f '' (B ab ∩ C₂)) :=
        MeasureTheory.measure_iUnion_fintype_le _ _
    _ ≤ ∑ _ab : Fin N × Fin N, ENNReal.ofReal (16 * M * δ ^ 3) :=
        Finset.sum_le_sum fun ab _ => hBvol ab
    _ = ENNReal.ofReal ((N : ℝ) * (N : ℝ) * (16 * M * δ ^ 3)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_mul,
          ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg N) (Nat.cast_nonneg N)),
          ENNReal.ofReal_mul (Nat.cast_nonneg N), ENNReal.ofReal_natCast]
    _ ≤ ↑ε₀ := by
        have heq : (N : ℝ) * (N : ℝ) * (16 * M * δ ^ 3) = 16 * M * r ^ 3 / N := by
          simp only [δ]; field_simp
        rw [heq]
        have hlt : 16 * M * r ^ 3 / N ≤ (ε₀ : ℝ) := by
          rw [div_le_iff₀ hNr]
          have := (div_lt_iff₀ hεr).mp hN; nlinarith
        exact (ENNReal.ofReal_le_ofReal hlt).trans (by simp [ENNReal.ofReal_coe_nnreal])

noncomputable def chart2Equiv (i : Fin 2) (L : (Fin 2 → ℝ) →L[ℝ] ℝ)
    (hL : L (Pi.single i 1) ≠ 0) : (Fin 2 → ℝ) ≃L[ℝ] (Fin 2 → ℝ) :=
  let j : Fin 2 := 1 - i
  let α : ℝ := L (Pi.single i 1)
  let β : ℝ := L (Pi.single j 1)
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v => ![L v, v j]
      map_add' := fun u v => by ext k; fin_cases k <;> simp
      map_smul' := fun c v => by ext k; fin_cases k <;> simp
      invFun := fun w => w 1 • Pi.single j (1 : ℝ) + ((w 0 - β * w 1) / α) • Pi.single i (1 : ℝ)
      left_inv := fun v => by
        have hv : v = v i • Pi.single i (1 : ℝ) + v j • Pi.single j (1 : ℝ) := by
          fin_cases i <;> (ext k; fin_cases k <;> simp [j])
        have hLv : L v = v i * α + v j * β := by
          conv_lhs => rw [hv]
          simp [map_add, map_smul, α, β]
        have hdiv : (L v - β * v j) / α = v i := by
          rw [hLv]; field_simp [show α ≠ 0 from hL]; ring
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hdiv]
        conv_rhs => rw [hv]
        exact add_comm _ _
      right_inv := fun w => by
        have hji : (Pi.single j (1 : ℝ) : Fin 2 → ℝ) j = 1 ∧
            (Pi.single i (1 : ℝ) : Fin 2 → ℝ) j = 0 := by fin_cases i <;> simp [j]
        ext k; fin_cases k
        · simp only [map_add, map_smul, smul_eq_mul]
          change w 1 * β + (w 0 - β * w 1) / α * α = w 0
          rw [div_mul_cancel₀ _ hL]; ring
        · simp [hji.2] }

lemma hasStrictFDerivAt_pair2 {g : (Fin 2 → ℝ) → ℝ} {x₀ : Fin 2 → ℝ} (i : Fin 2)
    (hg : ContDiffAt ℝ ⊤ g x₀) (hL : fderiv ℝ g x₀ (Pi.single i 1) ≠ 0) :
    HasStrictFDerivAt (fun z : Fin 2 → ℝ => ![g z, z (1 - i)])
      (chart2Equiv i (fderiv ℝ g x₀) hL : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) x₀ := by
  have hg' : HasStrictFDerivAt g (fderiv ℝ g x₀) x₀ := hg.hasStrictFDerivAt (by simp)
  have hp' : HasStrictFDerivAt (fun z : Fin 2 → ℝ => z (1 - i))
      (ContinuousLinearMap.proj (R := ℝ) (1 - i)) x₀ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) (1 - i)).hasStrictFDerivAt
  have hpi : ∀ k : Fin 2, HasStrictFDerivAt (fun y : Fin 2 → ℝ => (![g y, y (1 - i)] : Fin 2 → ℝ) k)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) k).comp
        (chart2Equiv i (fderiv ℝ g x₀) hL : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ))) x₀ := fun k => by
    fin_cases k
    · exact hg'
    · exact hp'
  exact hasStrictFDerivAt_pi.mpr hpi

lemma sard_2d_open {f : (Fin 2 → ℝ) → ℝ} {U : Set (Fin 2 → ℝ)} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ⊤ f U) :
    MeasureTheory.volume (f '' {x ∈ U | fderiv ℝ f x = 0}) = 0 := by
  let C₂ := {x ∈ U | fderiv ℝ f x = 0 ∧ fderiv ℝ (fderiv ℝ f) x = 0}
  let C₁ := {x ∈ U | fderiv ℝ f x = 0 ∧ fderiv ℝ (fderiv ℝ f) x ≠ 0}
  have hsplit : f '' {x ∈ U | fderiv ℝ f x = 0} ⊆ f '' C₂ ∪ f '' C₁ := by
    rintro _ ⟨x, ⟨hxU, hdx⟩, rfl⟩
    by_cases h2 : fderiv ℝ (fderiv ℝ f) x = 0
    · exact Or.inl ⟨x, ⟨hxU, hdx, h2⟩, rfl⟩
    · exact Or.inr ⟨x, ⟨hxU, hdx, h2⟩, rfl⟩
  refine MeasureTheory.measure_mono_null hsplit
    (MeasureTheory.measure_union_null (sard_2d_c2 hU hf) ?_)
  have hca : ∀ x ∈ U, ContDiffAt ℝ ⊤ f x := fun x hx => (hf x hx).contDiffAt (hU.mem_nhds hx)
  have hloc : ∀ x₀ ∈ C₁, ∃ V : Set (Fin 2 → ℝ), IsOpen V ∧ x₀ ∈ V ∧
      MeasureTheory.volume (f '' (V ∩ C₁)) = 0 := by
    rintro x₀ ⟨hx₀U, _, h2ne⟩
    have hex : ∃ i j : Fin 2,
        fderiv ℝ (fun z => fderiv ℝ f z (Pi.single j 1)) x₀ (Pi.single i 1) ≠ 0 := by
      by_contra hall; push Not at hall; apply h2ne
      ext v w
      have hvw : ∀ (u : Fin 2 → ℝ), u = u 0 • Pi.single 0 1 + u 1 • Pi.single 1 1 := fun u => by
        ext k; fin_cases k <;> simp
      have hclm : ∀ j : Fin 2, fderiv ℝ (fun z => fderiv ℝ f z (Pi.single j 1)) x₀ =
          (ContinuousLinearMap.apply ℝ ℝ (Pi.single j (1 : ℝ)) : ((Fin 2 → ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ).comp
            (fderiv ℝ (fderiv ℝ f) x₀) := fun j =>
        ((ContinuousLinearMap.apply ℝ ℝ (Pi.single j (1 : ℝ)) : ((Fin 2 → ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ).hasFDerivAt.comp x₀
          (((hca x₀ hx₀U).fderiv_right (m := ⊤) le_top).differentiableAt
            (by simp)).hasFDerivAt).fderiv
      have h00 : ∀ i j : Fin 2, fderiv ℝ (fderiv ℝ f) x₀ (Pi.single i 1) (Pi.single j 1) = 0 :=
        fun i j => by simpa [hclm j] using hall i j
      rw [hvw v, hvw w]
      simp [map_add, map_smul, h00]
    obtain ⟨i, j, hij⟩ := hex
    let g : (Fin 2 → ℝ) → ℝ := fun z => fderiv ℝ f z (Pi.single j 1)
    have hga : ∀ z ∈ U, ContDiffAt ℝ ⊤ g z := fun z hz =>
      (ContinuousLinearMap.apply ℝ ℝ (Pi.single j (1 : ℝ)) : ((Fin 2 → ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ).contDiff.contDiffAt.comp z
        ((hca z hz).fderiv_right (m := ⊤) le_top)
    let Ψ : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun z => ![g z, z (1 - i)]
    have hΨa : ∀ z ∈ U, ContDiffAt ℝ ⊤ Ψ z := fun z hz =>
      contDiffAt_pi.mpr fun k => by
        fin_cases k
        · simpa [Ψ] using hga z hz
        · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) (1 - i)).contDiff.contDiffAt
    have hst₀ := hasStrictFDerivAt_pair2 i (hga x₀ hx₀U) hij
    let e := hst₀.toOpenPartialHomeomorph Ψ
    have hx₀e : x₀ ∈ e.source := hst₀.mem_toOpenPartialHomeomorph_source
    have hcoe : (e : (Fin 2 → ℝ) → (Fin 2 → ℝ)) = Ψ := rfl
    let A : Set (Fin 2 → ℝ) := {z ∈ U | fderiv ℝ g z (Pi.single i 1) ≠ 0}
    have hAopen : IsOpen A := by
      rw [isOpen_iff_mem_nhds]; rintro z ⟨hzU, hzne⟩
      have hcont : ContinuousAt (fun y => fderiv ℝ g y (Pi.single i 1)) z :=
        ((ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ)) : ((Fin 2 → ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ).continuous.continuousAt.comp
          (((hga z hzU).fderiv_right (m := ⊤) le_top).continuousAt))
      exact Filter.inter_mem (hU.mem_nhds hzU) (hcont.preimage_mem_nhds (isOpen_ne.mem_nhds hzne))
    let V : Set (Fin 2 → ℝ) := e.source ∩ A
    have hVopen : IsOpen V := e.open_source.inter hAopen
    have hx₀V : x₀ ∈ V := ⟨hx₀e, hx₀U, hij⟩
    let W' : Set (Fin 2 → ℝ) := e.target ∩ e.symm ⁻¹' V
    have hW'open : IsOpen W' := e.symm.isOpen_inter_preimage hVopen
    have hsymm_cd : ∀ w ∈ W', ContDiffAt ℝ ⊤ e.symm w := by
      rintro w ⟨hwT, hwV⟩
      let z := e.symm w
      have hzst := hasStrictFDerivAt_pair2 i (hga z hwV.2.1) hwV.2.2
      have hloc_inv : e.symm =ᶠ[𝓝 (Ψ z)] hzst.localInverse Ψ _ z := by
        have h1 : ∀ᶠ y in 𝓝 (Ψ z), y ∈ e.target := e.open_target.mem_nhds (by
          change Ψ (e.symm w) ∈ e.target; rwa [← hcoe, e.right_inv hwT])
        have h2 := hzst.eventually_left_inverse
        have hsym_eq : e.symm (Ψ z) = z := e.left_inv hwV.1
        have h2' : ∀ᶠ x in 𝓝 (e.symm (Ψ z)), (hzst.localInverse Ψ _ z) (Ψ x) = x := by rwa [hsym_eq]
        filter_upwards [h1, (e.continuousAt_symm (by change Ψ (e.symm w) ∈ e.target; rwa [← hcoe, e.right_inv hwT])).tendsto.eventually h2']
          with y hy1 hy2
        have : Ψ (e.symm y) = y := by rw [← hcoe]; exact e.right_inv hy1
        conv_rhs => rw [← this]
        exact hy2.symm
      have hΨz0 : ContDiffAt ℝ ⊤ Ψ z := hΨa z hwV.2.1
      have hcd : ContDiffAt ℝ ⊤ e.symm (Ψ z) :=
        (hΨz0.to_localInverse hzst.hasFDerivAt (by simp)).congr_of_eventuallyEq hloc_inv
      have hΨz : Ψ z = w := by change e (e.symm w) = w; exact e.right_inv hwT
      rwa [hΨz] at hcd
    let emb : ℝ → (Fin 2 → ℝ) := fun t => ![0, t]
    have hemb : ContDiff ℝ ⊤ emb := contDiff_pi.mpr fun k => by
      fin_cases k
      · exact contDiff_const
      · exact contDiff_id
    let W : Set ℝ := emb ⁻¹' W'
    have hWopen : IsOpen W := hW'open.preimage hemb.continuous
    let h : ℝ → ℝ := fun t => f (e.symm (emb t))
    have hh : ContDiffOn ℝ ⊤ h W := fun t ht =>
      ((hca _ ht.2.2.1).comp t ((hsymm_cd _ ht).comp t hemb.contDiffAt)).contDiffWithinAt
    have himg : f '' (V ∩ C₁) ⊆ h '' {t ∈ W | deriv h t = 0} := by
      rintro _ ⟨z, ⟨hzV, hzC⟩, rfl⟩
      let t : ℝ := z (1 - i)
      have hez : e z = emb t := by
        change ![g z, z (1 - i)] = ![0, t]; simp [g, hzC.2.1, t]
      have htW : t ∈ W := ⟨hez ▸ e.map_source hzV.1, by change e.symm (emb t) ∈ V; rw [← hez, e.left_inv hzV.1]; exact hzV⟩
      have hsz : e.symm (emb t) = z := by rw [← hez]; exact e.left_inv hzV.1
      refine ⟨t, ⟨htW, ?_⟩, by simp [h, hsz]⟩
      have hcurve : DifferentiableAt ℝ (fun s => e.symm (emb s)) t :=
        ((hsymm_cd _ htW).comp t hemb.contDiffAt).differentiableAt (by simp)
      have hdfz : HasFDerivAt f (fderiv ℝ f z) (e.symm (emb t)) := by
        rw [hsz]; exact ((hca z hzC.1).differentiableAt (by simp)).hasFDerivAt
      have hd1 : HasDerivAt h ((fderiv ℝ f z) (deriv (fun s => e.symm (emb s)) t)) t := hdfz.comp_hasDerivAt t hcurve.hasDerivAt
      rw [hd1.deriv, hzC.2.1]; rfl
    exact ⟨V, hVopen, hx₀V, MeasureTheory.measure_mono_null himg (sard_1d_open hWopen hh)⟩
  choose V hVo hxV hVnull using fun x : C₁ => hloc x.1 x.2
  obtain ⟨S, hSc, hSeq⟩ := TopologicalSpace.isOpen_iUnion_countable V hVo
  have hCcov : f '' C₁ ⊆ ⋃ x ∈ S, f '' (V x ∩ C₁) := by
    rintro _ ⟨z, hz, rfl⟩
    have : z ∈ ⋃ x ∈ S, V x := by rw [hSeq]; exact mem_iUnion.mpr ⟨⟨z, hz⟩, hxV ⟨z, hz⟩⟩
    obtain ⟨x, hxS, hzx⟩ := mem_iUnion₂.mp this
    exact mem_iUnion₂.mpr ⟨x, hxS, z, ⟨hzx, hz⟩, rfl⟩
  exact MeasureTheory.measure_mono_null hCcov
    ((MeasureTheory.measure_biUnion_null_iff hSc).mpr fun x _ => hVnull x)

/-! #### Compact Hausdorff topological 1-manifolds with boundary have evenly many boundary points -/

structure IntChart1D (Z : Type*) [TopologicalSpace Z] where
  U : Set Z
  open_U : IsOpen U
  toFun : Ioo (-1 : ℝ) 1 → Z
  mem_U : ∀ t, toFun t ∈ U
  cont_to : Continuous toFun
  invFun : U → Ioo (-1 : ℝ) 1
  cont_inv : Continuous invFun
  left_inv : ∀ t, invFun ⟨toFun t, mem_U t⟩ = t
  right_inv : ∀ z, toFun (invFun z) = z.1

structure BdyChart1D (Z : Type*) [TopologicalSpace Z] where
  U : Set Z
  open_U : IsOpen U
  toFun : Ico (0 : ℝ) 1 → Z
  mem_U : ∀ t, toFun t ∈ U
  cont_to : Continuous toFun
  invFun : U → Ico (0 : ℝ) 1
  cont_inv : Continuous invFun
  left_inv : ∀ t, invFun ⟨toFun t, mem_U t⟩ = t
  right_inv : ∀ z, toFun (invFun z) = z.1

lemma no_inj_cont_zero_min {r : ℝ} (hr : 0 < r) {β : ℝ → ℝ}
    (hc : ContinuousOn β (Icc (-r) r)) (hinj : InjOn β (Icc (-r) r))
    (h0 : β 0 = 0) (hnn : ∀ s ∈ Icc (-r) r, 0 ≤ β s) : False := by
  have hneg : 0 < β (-r) := lt_of_le_of_ne (hnn (-r) ⟨le_rfl, by linarith⟩) fun he =>
    (by linarith : (-r : ℝ) ≠ 0) (hinj ⟨le_rfl, by linarith⟩ ⟨by linarith, hr.le⟩ (he.symm.trans h0.symm))
  have hpos : 0 < β r := lt_of_le_of_ne (hnn r ⟨by linarith, le_rfl⟩) fun he =>
    hr.ne' (hinj ⟨by linarith, le_rfl⟩ ⟨by linarith, hr.le⟩ (he.symm.trans h0.symm))
  let y : ℝ := min (β (-r)) (β r) / 2
  obtain ⟨s₁, hs₁, hβ₁⟩ := intermediate_value_Icc' (by linarith : -r ≤ 0)
    (hc.mono fun _ h => ⟨h.1, h.2.trans hr.le⟩)
    ⟨by rw [h0]; positivity, (half_le_self (lt_min hneg hpos).le).trans (min_le_left _ _)⟩
  obtain ⟨s₂, hs₂, hβ₂⟩ := intermediate_value_Icc hr.le
    (hc.mono fun _ h => ⟨(by linarith : -r ≤ 0).trans h.1, h.2⟩)
    ⟨by rw [h0]; positivity, (half_le_self (lt_min hneg hpos).le).trans (min_le_right _ _)⟩
  have heq : s₁ = s₂ := hinj ⟨hs₁.1, hs₁.2.trans hr.le⟩
    ⟨(by linarith : -r ≤ 0).trans hs₂.1, hs₂.2⟩ (hβ₁.trans hβ₂.symm)
  have hs₁0 : s₁ ≠ 0 := fun h => by subst h; linarith [lt_min hneg hpos]
  linarith [hs₁.2, hs₂.1, lt_of_le_of_ne hs₁.2 hs₁0]

lemma intChart1D_isOpen_image {Z : Type*} [TopologicalSpace Z] (c : IntChart1D Z)
    {S : Set (Ioo (-1 : ℝ) 1)} (hS : IsOpen S) : IsOpen (c.toFun '' S) := by
  have heq : c.toFun '' S = Subtype.val '' (c.invFun ⁻¹' S) := by
    ext z; constructor
    · rintro ⟨t, ht, rfl⟩; exact ⟨⟨c.toFun t, c.mem_U t⟩, by change c.invFun _ ∈ S; rwa [c.left_inv], rfl⟩
    · rintro ⟨⟨z, hz⟩, hinv, rfl⟩; exact ⟨c.invFun ⟨z, hz⟩, hinv, c.right_inv ⟨z, hz⟩⟩
  rw [heq]; exact c.open_U.isOpenMap_subtype_val _ (hS.preimage c.cont_inv)

lemma bdyChart1D_isOpen_image {Z : Type*} [TopologicalSpace Z] (c : BdyChart1D Z)
    {S : Set (Ico (0 : ℝ) 1)} (hS : IsOpen S) : IsOpen (c.toFun '' S) := by
  have heq : c.toFun '' S = Subtype.val '' (c.invFun ⁻¹' S) := by
    ext z; constructor
    · rintro ⟨t, ht, rfl⟩; exact ⟨⟨c.toFun t, c.mem_U t⟩, by change c.invFun _ ∈ S; rwa [c.left_inv], rfl⟩
    · rintro ⟨⟨z, hz⟩, hinv, rfl⟩; exact ⟨c.invFun ⟨z, hz⟩, hinv, c.right_inv ⟨z, hz⟩⟩
  rw [heq]; exact c.open_U.isOpenMap_subtype_val _ (hS.preimage c.cont_inv)

lemma intChart1D_disjoint_bdy0 {Z : Type*} [TopologicalSpace Z]
    (ci : IntChart1D Z) (cb : BdyChart1D Z) (t : Ioo (-1 : ℝ) 1) :
    ci.toFun t ≠ cb.toFun ⟨0, by norm_num⟩ := by
  intro heq
  have hmem : ci.toFun t ∈ cb.U := heq ▸ cb.mem_U ⟨0, by norm_num⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (cb.open_U.preimage ci.cont_to) t hmem
  let r : ℝ := min (δ / 2) (min ((t.1 + 1) / 2) ((1 - t.1) / 2))
  have hr : 0 < r := lt_min (half_pos hδ)
    (lt_min (by linarith [t.2.1]) (by linarith [t.2.2]))
  have hin : ∀ s ∈ Icc (-r) r, t.1 + s ∈ Ioo (-1 : ℝ) 1 := fun s hs => by
    have h1 : r ≤ (t.1 + 1) / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have h2 : r ≤ (1 - t.1) / 2 := (min_le_right _ _).trans (min_le_right _ _)
    exact ⟨by linarith [hs.1, t.2.1], by linarith [hs.2, t.2.2]⟩
  have hU : ∀ s (hts : t.1 + s ∈ Ioo (-1 : ℝ) 1), s ∈ Icc (-r) r →
      ci.toFun ⟨t.1 + s, hts⟩ ∈ cb.U := fun s _ hs => by
    apply hball
    change |t.1 + s - t.1| < δ
    have : r ≤ δ / 2 := min_le_left _ _
    rw [add_sub_cancel_left, abs_lt]; exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  let β : ℝ → ℝ := fun s =>
    if hs : s ∈ Icc (-r) r then (cb.invFun ⟨ci.toFun ⟨t.1 + s, hin s hs⟩, hU s _ hs⟩).1 else 0
  have hc : ContinuousOn β (Icc (-r) r) := by
    let f : Icc (-r) r → ℝ := fun s =>
      (cb.invFun ⟨ci.toFun ⟨t.1 + s.1, hin s.1 s.2⟩, hU s.1 _ s.2⟩).1
    have hf : Continuous f := continuous_subtype_val.comp (cb.cont_inv.comp
      (Continuous.subtype_mk (ci.cont_to.comp (Continuous.subtype_mk
        (continuous_const.add continuous_subtype_val) _)) _))
    rw [continuousOn_iff_continuous_domRestrict]
    exact hf.congr fun s => (show β s.1 = f s from dif_pos s.2).symm
  have hinj : InjOn β (Icc (-r) r) := fun s₁ hs₁ s₂ hs₂ hβ => by
    simp only [β, dif_pos hs₁, dif_pos hs₂] at hβ
    have h1 := congr_arg cb.toFun (Subtype.ext hβ)
    simp only [cb.right_inv] at h1
    have h2 := congr_arg (fun x : Ioo (-1 : ℝ) 1 => x.1)
      (by
        have he12 : (⟨ci.toFun ⟨t.1 + s₁, hin s₁ hs₁⟩, ci.mem_U _⟩ : ci.U) =
            ⟨ci.toFun ⟨t.1 + s₂, hin s₂ hs₂⟩, ci.mem_U _⟩ := Subtype.ext h1
        exact (ci.left_inv ⟨t.1 + s₁, hin s₁ hs₁⟩).symm.trans
          ((congr_arg ci.invFun he12).trans (ci.left_inv ⟨t.1 + s₂, hin s₂ hs₂⟩)))
    linarith
  have h0 : β 0 = 0 := by
    have h0m : (0 : ℝ) ∈ Icc (-r) r := ⟨by linarith, hr.le⟩
    simp only [β, dif_pos h0m, add_zero, Subtype.coe_eta]
    have : (⟨ci.toFun t, by have h0 := hU 0 (by simp [t.2]) h0m; simpa only [add_zero, Subtype.coe_eta] using h0⟩ : cb.U) = ⟨cb.toFun ⟨0, by norm_num⟩, cb.mem_U _⟩ :=
      Subtype.ext heq
    rw [this, cb.left_inv]
  exact no_inj_cont_zero_min hr hc hinj h0 fun s hs => by
    simp only [β, dif_pos hs]; exact (cb.invFun _).2.1

lemma bdyChart1D_pos_not_bdy0 {Z : Type*} [TopologicalSpace Z]
    (c cb : BdyChart1D Z) (t : Ico (0 : ℝ) 1) (ht : 0 < t.1) :
    c.toFun t ≠ cb.toFun ⟨0, by norm_num⟩ := by
  let a : ℝ := min (t.1 / 2) ((1 - t.1) / 2)
  have ha : 0 < a := lt_min (half_pos ht) (by linarith [t.2.2])
  have hin : ∀ s : Ioo (-1 : ℝ) 1, t.1 + a * s.1 ∈ Ico (0 : ℝ) 1 := fun s =>
    ⟨by nlinarith [s.2.1, min_le_left (t.1 / 2) ((1 - t.1) / 2)],
     by nlinarith [s.2.2, min_le_right (t.1 / 2) ((1 - t.1) / 2)]⟩
  have hback : ∀ u : Ico (0 : ℝ) 1, u.1 ∈ Ioo (t.1 - a) (t.1 + a) →
      (u.1 - t.1) / a ∈ Ioo (-1 : ℝ) 1 := fun u hu =>
    ⟨(lt_div_iff₀ ha).mpr (by linarith [hu.1]), (div_lt_iff₀ ha).mpr (by linarith [hu.2])⟩
  let S : Set (Ico (0 : ℝ) 1) := {u | u.1 ∈ Ioo (t.1 - a) (t.1 + a)}
  let ci : IntChart1D Z :=
    { U := c.toFun '' S
      open_U := bdyChart1D_isOpen_image c (isOpen_Ioo.preimage continuous_subtype_val)
      toFun := fun s => c.toFun ⟨t.1 + a * s.1, hin s⟩
      mem_U := fun s => ⟨⟨t.1 + a * s.1, hin s⟩,
        ⟨by nlinarith [s.2.1], by nlinarith [s.2.2]⟩, rfl⟩
      cont_to := c.cont_to.comp (Continuous.subtype_mk
        (continuous_const.add (continuous_const.mul continuous_subtype_val)) _)
      invFun := fun z => ⟨((c.invFun ⟨z.1, by obtain ⟨u, _, he⟩ := z.2; exact he ▸ c.mem_U u⟩).1 - t.1) / a,
        hback _ (by obtain ⟨u, hu, he⟩ := z.2
                    have : (⟨z.1, he.symm ▸ c.mem_U u⟩ : c.U) = ⟨c.toFun u, c.mem_U u⟩ := Subtype.ext he.symm
                    rw [this, c.left_inv]; exact hu)⟩
      cont_inv := Continuous.subtype_mk
        (((continuous_subtype_val.comp (c.cont_inv.comp
          (Continuous.subtype_mk continuous_subtype_val (fun z => by obtain ⟨u, _, hu⟩ := z.2; rw [← hu]; exact c.mem_U u)))).sub continuous_const).div_const a)
        (fun z => by
          obtain ⟨u, huS, hu⟩ := z.2
          have hinv : ∀ hmem, (c.invFun ⟨z.1, hmem⟩).1 = u.1 := fun _ =>
            congr_arg Subtype.val ((congr_arg c.invFun (Subtype.ext hu.symm)).trans (c.left_inv u))
          dsimp only [Function.comp_apply, Pi.sub_apply]; rw [hinv]
          exact ⟨(lt_div_iff₀ ha).mpr (by linarith [huS.1]), (div_lt_iff₀ ha).mpr (by linarith [huS.2])⟩)
      left_inv := fun s => Subtype.ext (by simp only [c.left_inv]; field_simp; ring)
      right_inv := fun z => by
        simp only [mul_div_cancel₀ _ ha.ne', add_sub_cancel, Subtype.coe_eta, c.right_inv] }
  have := intChart1D_disjoint_bdy0 ci cb ⟨0, by norm_num⟩
  simpa [ci] using this

lemma arc_interior_not_bdy {Z : Type*} [TopologicalSpace Z] {B : Set Z}
    (hBdy : ∀ b ∈ B, ∃ c : BdyChart1D Z, c.toFun ⟨0, by norm_num⟩ = b)
    {γ : Icc (0 : ℝ) 1 → Z} (hc : Continuous γ) (hinj : Function.Injective γ)
    {t : Icc (0 : ℝ) 1} (ht : t.1 ∈ Ioo 0 1) : γ t ∉ B := by
  intro hB
  obtain ⟨cb, hcb⟩ := hBdy (γ t) hB
  have hmem : γ t ∈ cb.U := hcb ▸ cb.mem_U ⟨0, by norm_num⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (cb.open_U.preimage hc) t hmem
  let r : ℝ := min (δ / 2) (min (t.1 / 2) ((1 - t.1) / 2))
  have hr : 0 < r := lt_min (half_pos hδ) (lt_min (half_pos ht.1) (by linarith [ht.2]))
  have hin : ∀ s ∈ Icc (-r) r, t.1 + s ∈ Icc (0 : ℝ) 1 := fun s hs =>
    ⟨by linarith [hs.1, (min_le_right (δ / 2) _).trans (min_le_left (t.1 / 2) ((1 - t.1) / 2))],
     by linarith [hs.2, (min_le_right (δ / 2) _).trans (min_le_right (t.1 / 2) ((1 - t.1) / 2))]⟩
  have hU : ∀ s (hs : s ∈ Icc (-r) r), γ ⟨t.1 + s, hin s hs⟩ ∈ cb.U := fun s hs =>
    hball (by change |t.1 + s - t.1| < δ; rw [add_sub_cancel_left, abs_lt]
              have := min_le_left (δ / 2) (min (t.1 / 2) ((1 - t.1) / 2))
              exact ⟨by linarith [hs.1], by linarith [hs.2]⟩)
  let β : ℝ → ℝ := fun s =>
    if hs : s ∈ Icc (-r) r then (cb.invFun ⟨γ ⟨t.1 + s, hin s hs⟩, hU s hs⟩).1 else 0
  have hcont : ContinuousOn β (Icc (-r) r) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp (cb.cont_inv.comp (Continuous.subtype_mk
      (hc.comp (Continuous.subtype_mk (continuous_const.add continuous_subtype_val) _)) _))).congr
      fun s => Eq.symm (dif_pos s.2)
  have hβinj : InjOn β (Icc (-r) r) := fun s₁ hs₁ s₂ hs₂ he => by
    simp only [β, dif_pos hs₁, dif_pos hs₂] at he
    have h1 := congr_arg cb.toFun (Subtype.ext he); simp only [cb.right_inv] at h1
    have h2 := congr_arg Subtype.val (hinj h1); linarith
  have h0 : β 0 = 0 := by
    have h0m : (0 : ℝ) ∈ Icc (-r) r := ⟨by linarith, hr.le⟩
    simp only [β, dif_pos h0m, add_zero, Subtype.coe_eta]
    rw [show (⟨γ t, by convert hU 0 h0m; simp⟩ : cb.U) = ⟨cb.toFun ⟨0, by norm_num⟩, cb.mem_U _⟩ from
      Subtype.ext hcb.symm, cb.left_inv]
  exact no_inj_cont_zero_min hr hcont hβinj h0 fun s hs => by
    simp only [β, dif_pos hs]; exact (cb.invFun _).2.1

lemma arc_nhds_interior {Z : Type*} [TopologicalSpace Z] {B : Set Z}
    (hInt : ∀ z ∈ Bᶜ, ∃ c : IntChart1D Z, c.toFun ⟨0, by norm_num⟩ = z)
    (hBdy : ∀ b ∈ B, ∃ c : BdyChart1D Z, c.toFun ⟨0, by norm_num⟩ = b)
    {γ : Icc (0 : ℝ) 1 → Z} (hc : Continuous γ) (hinj : Function.Injective γ)
    {t : Icc (0 : ℝ) 1} (ht : t.1 ∈ Ioo 0 1) :
    γ '' {s : Icc (0 : ℝ) 1 | s.1 ∈ Ioo 0 1} ∈ 𝓝 (γ t) := by
  obtain ⟨ci, hci⟩ := hInt (γ t) (arc_interior_not_bdy hBdy hc hinj ht)
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (ci.open_U.preimage hc) t
    (by change γ t ∈ ci.U; rw [← hci]; exact ci.mem_U _)
  let r : ℝ := min (δ / 2) (min (t.1 / 2) ((1 - t.1) / 2))
  have hr : 0 < r := lt_min (half_pos hδ) (lt_min (half_pos ht.1) (by linarith [ht.2]))
  have hin : ∀ s ∈ Icc (-r) r, t.1 + s ∈ Ioo (0 : ℝ) 1 := fun s hs =>
    ⟨by linarith [hs.1, (min_le_right (δ / 2) _).trans (min_le_left (t.1 / 2) ((1 - t.1) / 2))],
     by linarith [hs.2, (min_le_right (δ / 2) _).trans (min_le_right (t.1 / 2) ((1 - t.1) / 2))]⟩
  have hinC : ∀ s (hs : s ∈ Icc (-r) r), t.1 + s ∈ Icc (0 : ℝ) 1 := fun s hs =>
    ⟨(hin s hs).1.le, (hin s hs).2.le⟩
  have hU : ∀ s (hs : s ∈ Icc (-r) r), γ ⟨t.1 + s, hinC s hs⟩ ∈ ci.U := fun s hs =>
    hball (by change |t.1 + s - t.1| < δ; rw [add_sub_cancel_left, abs_lt]
              have := min_le_left (δ / 2) (min (t.1 / 2) ((1 - t.1) / 2))
              exact ⟨by linarith [hs.1], by linarith [hs.2]⟩)
  let β : ℝ → ℝ := fun s =>
    if hs : s ∈ Icc (-r) r then (ci.invFun ⟨γ ⟨t.1 + s, hinC s hs⟩, hU s hs⟩).1 else 0
  have hcont : ContinuousOn β (Icc (-r) r) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp (ci.cont_inv.comp (Continuous.subtype_mk
      (hc.comp (Continuous.subtype_mk (continuous_const.add continuous_subtype_val) _)) _))).congr
      fun s => Eq.symm (dif_pos s.2)
  have hβinj : InjOn β (Icc (-r) r) := fun s₁ hs₁ s₂ hs₂ he => by
    simp only [β, dif_pos hs₁, dif_pos hs₂] at he
    have h1 := congr_arg ci.toFun (Subtype.ext he); simp only [ci.right_inv] at h1
    have h2 := congr_arg Subtype.val (hinj h1); linarith
  have h0m : (0 : ℝ) ∈ Icc (-r) r := ⟨by linarith, hr.le⟩
  have h0 : β 0 = 0 := by
    simp only [β, dif_pos h0m, add_zero, Subtype.coe_eta]
    rw [show (⟨γ t, by convert hU 0 h0m; simp⟩ : ci.U) = ⟨ci.toFun ⟨0, by norm_num⟩, ci.mem_U _⟩ from
      Subtype.ext hci.symm, ci.left_inv]
  have hrm : (-r : ℝ) ∈ Icc (-r) r := ⟨le_rfl, by linarith⟩
  have hrp : r ∈ Icc (-r) r := ⟨by linarith, le_rfl⟩
  have hne1 : β (-r) ≠ 0 := fun h => (by linarith : -r ≠ (0 : ℝ)) (hβinj hrm h0m (h.trans h0.symm))
  have hne2 : β r ≠ 0 := fun h => hr.ne' (hβinj hrp h0m (h.trans h0.symm))
  have hnot0 : ∀ s ∈ Icc (-r) r, s ≠ 0 → β s ≠ 0 := fun s hs hne h =>
    hne (hβinj hs h0m (h.trans h0.symm))
  have hopp : min (β (-r)) (β r) < 0 ∧ 0 < max (β (-r)) (β r) := by
    rcases lt_or_gt_of_ne hne1 with h1 | h1 <;> rcases lt_or_gt_of_ne hne2 with h2 | h2
    · exfalso; refine no_inj_cont_zero_min hr hcont.neg (fun a ha b hb h => hβinj ha hb (neg_inj.mp h))
        (by simp [h0]) fun s hs => ?_
      by_cases hs0 : s = 0; · simp [hs0, h0]
      rcases lt_or_gt_of_ne hs0 with hsl | hsg
      · by_contra hpos; push Not at hpos
        have h0s : 0 ≤ β s := le_of_not_gt fun hlt => hpos.not_gt (neg_pos.mpr hlt)
        obtain ⟨u, hu, hu0⟩ := intermediate_value_Icc (hs.1 : -r ≤ s)
          (hcont.mono fun _ h => ⟨h.1, h.2.trans hs.2⟩) ⟨h1.le, h0s⟩
        exact hnot0 u ⟨hu.1, hu.2.trans hs.2⟩ (by linarith [hu.2]) hu0
      · by_contra hpos; push Not at hpos
        have h0s : 0 ≤ β s := le_of_not_gt fun hlt => hpos.not_gt (neg_pos.mpr hlt)
        obtain ⟨u, hu, hu0⟩ := intermediate_value_Icc' (hs.2 : s ≤ r)
          (hcont.mono fun _ h => ⟨hs.1.trans h.1, h.2⟩) ⟨h2.le, h0s⟩
        exact hnot0 u ⟨hs.1.trans hu.1, hu.2⟩ (by linarith [hu.1]) hu0
    · exact ⟨lt_of_le_of_lt (min_le_left _ _) h1, lt_of_lt_of_le h2 (le_max_right _ _)⟩
    · exact ⟨lt_of_le_of_lt (min_le_right _ _) h2, lt_of_lt_of_le h1 (le_max_left _ _)⟩
    · exfalso; refine no_inj_cont_zero_min hr hcont hβinj h0 fun s hs => ?_
      by_cases hs0 : s = 0; · simp [hs0, h0]
      rcases lt_or_gt_of_ne hs0 with hsl | hsg
      · by_contra hneg; push Not at hneg
        obtain ⟨u, hu, hu0⟩ := intermediate_value_Icc' (hs.1 : -r ≤ s)
          (hcont.mono fun _ h => ⟨h.1, h.2.trans hs.2⟩) ⟨hneg.le, h1.le⟩
        exact hnot0 u ⟨hu.1, hu.2.trans hs.2⟩ (by linarith [hu.2]) hu0
      · by_contra hneg; push Not at hneg
        obtain ⟨u, hu, hu0⟩ := intermediate_value_Icc (hs.2 : s ≤ r)
          (hcont.mono fun _ h => ⟨hs.1.trans h.1, h.2⟩) ⟨hneg.le, h2.le⟩
        exact hnot0 u ⟨hs.1.trans hu.1, hu.2⟩ (by linarith [hu.1]) hu0
  let lo := min (β (-r)) (β r)
  let hi := max (β (-r)) (β r)
  let O := ci.toFun '' {u : Ioo (-1 : ℝ) 1 | u.1 ∈ Ioo lo hi}
  have hOo : IsOpen O := intChart1D_isOpen_image ci (isOpen_Ioo.preimage continuous_subtype_val)
  refine Filter.mem_of_superset (hOo.mem_nhds ⟨⟨0, by norm_num⟩, hopp, hci⟩) ?_
  rintro _ ⟨u, hu, rfl⟩
  have hivt : Icc lo hi ⊆ β '' Icc (-r) r := by
    rcases le_total (β (-r)) (β r) with hle | hle
    · simpa [lo, hi, min_eq_left hle, max_eq_right hle] using
        intermediate_value_Icc (by linarith : -r ≤ r) hcont
    · simpa [lo, hi, min_eq_right hle, max_eq_left hle] using
        intermediate_value_Icc' (by linarith : -r ≤ r) hcont
  obtain ⟨s, hs, hβs⟩ := hivt ⟨hu.1.le, hu.2.le⟩
  simp only [β, dif_pos hs] at hβs
  refine ⟨⟨t.1 + s, hinC s hs⟩, hin s hs, ?_⟩
  have := congr_arg ci.toFun (show ci.invFun ⟨γ ⟨t.1 + s, hinC s hs⟩, hU s hs⟩ = u from
    Subtype.ext hβs)
  simpa [ci.right_inv] using this

lemma arc_nhds_zero {Z : Type*} [TopologicalSpace Z] {B : Set Z}
    (hBdy : ∀ b ∈ B, ∃ c : BdyChart1D Z, c.toFun ⟨0, by norm_num⟩ = b)
    {γ : Icc (0 : ℝ) 1 → Z} (hc : Continuous γ) (hinj : Function.Injective γ)
    (h0B : γ ⟨0, by norm_num⟩ ∈ B) :
    γ '' {s : Icc (0 : ℝ) 1 | s.1 < 1} ∈ 𝓝 (γ ⟨0, by norm_num⟩) := by
  let z0 : Icc (0 : ℝ) 1 := ⟨0, by norm_num⟩
  obtain ⟨cb, hcb⟩ := hBdy (γ z0) h0B
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (cb.open_U.preimage hc) z0
    (by change γ _ ∈ cb.U; rw [← hcb]; exact cb.mem_U _)
  let r : ℝ := min (δ / 2) (1 / 2)
  have hr : 0 < r := lt_min (half_pos hδ) (by norm_num)
  have hr1 : r < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hU : ∀ s (hs : s ∈ Icc (0 : ℝ) r), γ ⟨s, ⟨hs.1, hs.2.trans hr1.le⟩⟩ ∈ cb.U := fun s hs =>
    hball (by change |s - 0| < δ; rw [sub_zero, abs_of_nonneg hs.1]
              exact lt_of_le_of_lt hs.2 (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)))
  let β : ℝ → ℝ := fun s =>
    if hs : s ∈ Icc 0 r then (cb.invFun ⟨γ ⟨s, ⟨hs.1, hs.2.trans hr1.le⟩⟩, hU s hs⟩).1 else 0
  have hcont : ContinuousOn β (Icc 0 r) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp (cb.cont_inv.comp (Continuous.subtype_mk
      (hc.comp (Continuous.subtype_mk continuous_subtype_val _)) _))).congr
      fun s => Eq.symm (dif_pos s.2)
  have h0 : β 0 = 0 := by
    have hm : (0 : ℝ) ∈ Icc 0 r := ⟨le_rfl, hr.le⟩
    simp only [β, dif_pos hm]
    rw [show (⟨γ z0, hU 0 hm⟩ : cb.U) = ⟨cb.toFun ⟨0, by norm_num⟩, cb.mem_U _⟩ from
      Subtype.ext hcb.symm, cb.left_inv]
  have hpos : 0 < β r := by
    have hm : r ∈ Icc 0 r := ⟨hr.le, le_rfl⟩
    refine lt_of_le_of_ne (by simp only [β, dif_pos hm]; exact (cb.invFun _).2.1) fun he => ?_
    simp only [β, dif_pos hm] at he
    have h1 := congr_arg cb.toFun (show cb.invFun ⟨γ ⟨r, _⟩, hU r hm⟩ = ⟨0, by norm_num⟩ from
      Subtype.ext he.symm)
    simp only [cb.right_inv, hcb] at h1
    exact hr.ne' (congr_arg Subtype.val (hinj h1))
  let O := cb.toFun '' {u : Ico (0 : ℝ) 1 | u.1 < β r}
  have hOo : IsOpen O := bdyChart1D_isOpen_image cb (isOpen_Iio.preimage continuous_subtype_val)
  refine Filter.mem_of_superset (hOo.mem_nhds ⟨⟨0, by norm_num⟩, hpos, hcb⟩) ?_
  rintro _ ⟨u, hu, rfl⟩
  obtain ⟨s, hs, hβs⟩ := intermediate_value_Icc hr.le hcont ⟨by rw [h0]; exact u.2.1, hu.le⟩
  simp only [β, dif_pos hs] at hβs
  refine ⟨⟨s, ⟨hs.1, hs.2.trans hr1.le⟩⟩, lt_of_le_of_lt hs.2 hr1, ?_⟩
  have := congr_arg cb.toFun (show cb.invFun ⟨γ ⟨s, _⟩, hU s hs⟩ = u from Subtype.ext hβs)
  simpa [cb.right_inv] using this

lemma arc_extend_disjoint {Z : Type*} [TopologicalSpace Z] [T2Space Z] {B : Set Z}
    (hInt : ∀ z ∈ Bᶜ, ∃ c : IntChart1D Z, c.toFun ⟨0, by norm_num⟩ = z)
    (hBdy : ∀ b ∈ B, ∃ c : BdyChart1D Z, c.toFun ⟨0, by norm_num⟩ = b)
    {γ σ : Icc (0 : ℝ) 1 → Z} (hγc : Continuous γ) (hγi : Function.Injective γ)
    (h0B : γ ⟨0, by norm_num⟩ ∈ B) (hσc : Continuous σ) (hσi : Function.Injective σ)
    (hjoin : σ ⟨0, by norm_num⟩ = γ ⟨1, by norm_num⟩)
    (hloc : ∃ t₀ : ℝ, t₀ < 1 ∧ ∀ t : Icc (0 : ℝ) 1, t₀ ≤ t.1 → t.1 < 1 →
      ∀ u : Icc (0 : ℝ) 1, 0 < u.1 → σ u ≠ γ t) :
    ∀ u : Icc (0 : ℝ) 1, 0 < u.1 → σ u ∉ Set.range γ := by
  let H : Set ℝ := {u | ∃ hu : u ∈ Icc (0 : ℝ) 1, 0 < u ∧ σ ⟨u, hu⟩ ∈ Set.range γ}
  by_contra hex; push Not at hex
  obtain ⟨u₁, hu₁pos, hu₁mem⟩ := hex
  have hHne : H.Nonempty := ⟨u₁.1, u₁.2, hu₁pos, hu₁mem⟩
  have hHbdd : BddBelow H := ⟨0, fun _ ⟨hu, _⟩ => hu.1⟩
  let ustar : ℝ := sInf H
  have hustar : ustar ∈ Icc (0 : ℝ) 1 :=
    ⟨le_csInf hHne fun _ ⟨hu, _⟩ => hu.1, (csInf_le hHbdd ⟨u₁.2, hu₁pos, hu₁mem⟩).trans u₁.2.2⟩
  have hseq : ∀ n : ℕ, ∃ u ∈ H, u < ustar + 1 / ((n : ℝ) + 1) := fun n =>
    exists_lt_of_csInf_lt hHne (lt_add_of_pos_right _ (by positivity))
  choose un hun hunlt using hseq
  have huntend : Tendsto un atTop (𝓝 ustar) := tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds
    (by simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
    (Eventually.of_forall fun n => csInf_le hHbdd (hun n))
    (Eventually.of_forall fun n => (hunlt n).le)
  have huns : Tendsto (fun n => (⟨un n, (hun n).choose⟩ : Icc (0 : ℝ) 1)) atTop
      (𝓝 ⟨ustar, hustar⟩) := tendsto_subtype_rng.mpr huntend
  have hclosed : IsClosed (Set.range γ) := (isCompact_range hγc).isClosed
  have hmem : σ ⟨ustar, hustar⟩ ∈ Set.range γ :=
    hclosed.mem_of_tendsto (hσc.continuousAt.tendsto.comp huns)
      (Eventually.of_forall fun n => (hun n).choose_spec.2)
  obtain ⟨tstar, htstar⟩ := hmem
  by_cases ht1 : tstar = ⟨1, by norm_num⟩
  · subst ht1
    have hu0 : ustar = 0 := congr_arg Subtype.val (hσi (htstar.symm.trans hjoin.symm))
    choose tn htn using fun n => (hun n).choose_spec.2
    obtain ⟨t₀, ht₀1, hdisj⟩ := hloc
    let hhe : Icc (0 : ℝ) 1 ≃ₜ Set.range γ :=
      { toEquiv := Equiv.ofInjective γ hγi
        continuous_toFun := hγc.rangeFactorization
        continuous_invFun := by
          rw [continuous_iff_isClosed]; intro K hK
          have hKc : IsClosed (Subtype.val '' ((Equiv.ofInjective γ hγi) '' K)) := by
            convert hγc.isClosedMap K hK using 1
            ext z; simp only [mem_image, exists_exists_and_eq_and]; rfl
          convert hKc.preimage continuous_subtype_val using 1
          ext y
          exact ⟨fun hy => ⟨Equiv.ofInjective γ hγi ((Equiv.ofInjective γ hγi).symm y),
              ⟨(Equiv.ofInjective γ hγi).symm y, hy, rfl⟩,
              congr_arg Subtype.val (Equiv.apply_symm_apply _ y)⟩,
            fun ⟨_, ⟨a, ha, rfl⟩, hye⟩ => by
              have : (Equiv.ofInjective γ hγi) a = y := Subtype.ext hye
              show (Equiv.ofInjective γ hγi).symm y ∈ K
              rwa [← this, Equiv.symm_apply_apply]⟩ }
    have htntend : Tendsto tn atTop (𝓝 ⟨1, by norm_num⟩) := by
      have hgt : Tendsto (fun n => (⟨γ (tn n), tn n, rfl⟩ : Set.range γ)) atTop
          (𝓝 ⟨γ ⟨1, by norm_num⟩, ⟨1, by norm_num⟩, rfl⟩) :=
        tendsto_subtype_rng.mpr (by
          have : (fun n => γ (tn n)) = fun n => σ ⟨un n, (hun n).choose⟩ := funext htn
          have hpt' : γ ⟨1, by norm_num⟩ = σ ⟨ustar, hustar⟩ :=
            hjoin.symm.trans (congr_arg σ (Subtype.ext hu0.symm))
          change Tendsto (fun n => γ (tn n)) atTop (𝓝 (γ ⟨1, by norm_num⟩))
          rw [this, hpt']
          exact hσc.continuousAt.tendsto.comp huns)
      have hcomp := hhe.symm.continuous.continuousAt.tendsto.comp hgt
      have hfn : (hhe.symm ∘ fun n => (⟨γ (tn n), tn n, rfl⟩ : Set.range γ)) = tn :=
        funext fun n => hhe.left_inv (tn n)
      have hpt : hhe.symm ⟨γ ⟨1, by norm_num⟩, ⟨1, by norm_num⟩, rfl⟩ = ⟨1, by norm_num⟩ :=
        hhe.left_inv ⟨1, by norm_num⟩
      rwa [hfn, hpt] at hcomp
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (htntend.eventually ((isOpen_Ioi.preimage continuous_subtype_val).mem_nhds ht₀1))
    have hlt1 : (tn N).1 < 1 := lt_of_le_of_ne (tn N).2.2 fun he =>
      (hun N).choose_spec.1.ne' (congr_arg Subtype.val (hσi
        ((htn N).symm.trans ((congr_arg γ (Subtype.ext he)).trans hjoin.symm))))
    exact hdisj (tn N) (le_of_lt (hN N le_rfl)) hlt1 ⟨un N, (hun N).choose⟩
      (hun N).choose_spec.1 (htn N).symm
  · have htlt : tstar.1 < 1 := lt_of_le_of_ne tstar.2.2 fun h => ht1 (Subtype.ext h)
    have hupos : 0 < ustar := lt_of_le_of_ne hustar.1 fun h => ht1 (hγi
      (htstar.trans ((congr_arg σ (show (⟨ustar, hustar⟩ : Icc (0 : ℝ) 1) = ⟨0, by norm_num⟩ from Subtype.ext h.symm)).trans hjoin)))
    have hnhd : γ '' {s : Icc (0 : ℝ) 1 | s.1 < 1} ∈ 𝓝 (σ ⟨ustar, hustar⟩) := by
      rw [← htstar]
      by_cases ht0 : tstar.1 = 0
      · rw [show tstar = ⟨0, by norm_num⟩ from Subtype.ext ht0]
        exact arc_nhds_zero hBdy hγc hγi h0B
      · exact Filter.mem_of_superset
          (arc_nhds_interior hInt hBdy hγc hγi ⟨lt_of_le_of_ne tstar.2.1 (Ne.symm ht0), htlt⟩)
          (image_mono fun _ h => h.2)
    obtain ⟨r, hr, hrsub⟩ := Metric.mem_nhds_iff.mp (hσc.continuousAt.preimage_mem_nhds hnhd)
    let u' : ℝ := ustar - min (r / 2) (ustar / 2)
    have hu' : u' ∈ Icc (0 : ℝ) 1 :=
      ⟨by linarith [min_le_right (r / 2) (ustar / 2)],
       by linarith [hustar.2, lt_min (half_pos hr) (half_pos hupos)]⟩
    have hu'pos : 0 < u' := by linarith [min_le_right (r / 2) (ustar / 2)]
    have hu'lt : u' < ustar := sub_lt_self _ (lt_min (half_pos hr) (half_pos hupos))
    have hu'ball : (⟨u', hu'⟩ : Icc (0 : ℝ) 1) ∈ Metric.ball ⟨ustar, hustar⟩ r := by
      change |u' - ustar| < r
      rw [abs_of_neg (sub_neg.mpr hu'lt)]
      linarith [min_le_left (r / 2) (ustar / 2)]
    obtain ⟨s, _, hs⟩ := hrsub hu'ball
    exact not_lt_of_ge (csInf_le hHbdd ⟨hu', hu'pos, s, hs⟩) hu'lt

noncomputable def arcConcat {Z : Type*} (γ σ : Icc (0 : ℝ) 1 → Z) : Icc (0 : ℝ) 1 → Z :=
  fun t => if h : t.1 ≤ 1 / 2 then γ ⟨2 * t.1, ⟨by linarith [t.2.1], by linarith⟩⟩
           else σ ⟨2 * t.1 - 1, ⟨by linarith, by linarith [t.2.2]⟩⟩

lemma arcConcat_spec {Z : Type*} [TopologicalSpace Z] {γ σ : Icc (0 : ℝ) 1 → Z}
    (hγc : Continuous γ) (hγi : Function.Injective γ)
    (hσc : Continuous σ) (hσi : Function.Injective σ)
    (hjoin : σ ⟨0, by norm_num⟩ = γ ⟨1, by norm_num⟩)
    (hdisj : ∀ u : Icc (0 : ℝ) 1, 0 < u.1 → σ u ∉ Set.range γ) :
    Continuous (arcConcat γ σ) ∧ Function.Injective (arcConcat γ σ) ∧
    arcConcat γ σ ⟨0, by norm_num⟩ = γ ⟨0, by norm_num⟩ ∧
    arcConcat γ σ ⟨1, by norm_num⟩ = σ ⟨1, by norm_num⟩ ∧
    Set.range γ ∪ σ '' {u : Icc (0 : ℝ) 1 | u.1 < 1} ⊆
      arcConcat γ σ '' {t : Icc (0 : ℝ) 1 | t.1 < 1} := by
  have hcont : Continuous (arcConcat γ σ) := by
    have h1 : IsClosed {t : Icc (0 : ℝ) 1 | t.1 ≤ 1 / 2} :=
      isClosed_Iic.preimage continuous_subtype_val
    have h2 : IsClosed {t : Icc (0 : ℝ) 1 | 1 / 2 ≤ t.1} :=
      isClosed_Ici.preimage continuous_subtype_val
    rw [continuous_iff_isClosed]; intro K hK
    have heq : arcConcat γ σ ⁻¹' K =
        ({t : Icc (0 : ℝ) 1 | t.1 ≤ 1 / 2} ∩
          (fun t : Icc (0 : ℝ) 1 => γ ⟨min (2 * t.1) 1,
            ⟨by positivity [t.2.1], min_le_right _ _⟩⟩) ⁻¹' K) ∪
        ({t : Icc (0 : ℝ) 1 | 1 / 2 ≤ t.1} ∩
          (fun t : Icc (0 : ℝ) 1 => σ ⟨max (2 * t.1 - 1) 0,
            ⟨le_max_right _ _, max_le (by linarith [t.2.2]) zero_le_one⟩⟩) ⁻¹' K) := by
      ext t; simp only [mem_preimage, mem_union, mem_inter_iff, mem_ofPred_eq, arcConcat]
      by_cases h : t.1 ≤ 1 / 2
      · simp only [dif_pos h]
        have hm : min (2 * t.1) 1 = 2 * t.1 := min_eq_left (by linarith)
        simp only [hm]; constructor
        · intro hk; exact Or.inl ⟨h, hk⟩
        · rintro (⟨_, hk⟩ | ⟨hge, hk⟩); · exact hk
          have ht : t.1 = 1 / 2 := le_antisymm h hge
          have h1 : (⟨2 * t.1, ⟨by linarith [t.2.1], by linarith⟩⟩ : Icc (0 : ℝ) 1) =
              ⟨1, by norm_num⟩ := Subtype.ext (by linarith)
          have h2' : (⟨max (2 * t.1 - 1) 0, ⟨le_max_right _ _, max_le (by linarith [t.2.2]) zero_le_one⟩⟩ : Icc (0 : ℝ) 1) = ⟨0, by norm_num⟩ :=
            Subtype.ext (max_eq_right (by linarith))
          rw [h2', hjoin] at hk; rwa [h1]
      · simp only [dif_neg h]
        have hlt : 1 / 2 < t.1 := not_le.mp h
        have hm : max (2 * t.1 - 1) 0 = 2 * t.1 - 1 := max_eq_left (by linarith)
        simp only [hm]; exact ⟨fun hk => Or.inr ⟨hlt.le, hk⟩,
          fun hr => hr.elim (fun ⟨hle, _⟩ => absurd hle h) And.right⟩
    rw [heq]
    have hc1 : Continuous (fun t : Icc (0 : ℝ) 1 => γ ⟨min (2 * t.1) 1,
        ⟨le_min (mul_nonneg zero_le_two t.2.1) zero_le_one, min_le_right _ _⟩⟩) :=
      hγc.comp (Continuous.subtype_mk
        ((continuous_const.mul continuous_subtype_val).min continuous_const) _)
    have hc2 : Continuous (fun t : Icc (0 : ℝ) 1 => σ ⟨max (2 * t.1 - 1) 0,
        ⟨le_max_right _ _, max_le (by linarith [t.2.2]) zero_le_one⟩⟩) :=
      hσc.comp (Continuous.subtype_mk
        (((continuous_const.mul continuous_subtype_val).sub continuous_const).max
          continuous_const) _)
    exact (h1.inter (hK.preimage hc1)).union (h2.inter (hK.preimage hc2))
  refine ⟨hcont, ?_, ?_, ?_, ?_⟩
  · intro t₁ t₂ he
    simp only [arcConcat] at he
    split_ifs at he with h₁ h₂ h₂
    · exact Subtype.ext (by linarith [congr_arg Subtype.val (hγi he)])
    · exact (hdisj _ (by change 0 < 2 * t₂.1 - 1; linarith) ⟨_, he⟩).elim
    · exact (hdisj _ (by change 0 < 2 * t₁.1 - 1; linarith) ⟨_, he.symm⟩).elim
    · exact Subtype.ext (by linarith [congr_arg Subtype.val (hσi he)])
  · simp only [arcConcat, show (0 : ℝ) ≤ 1 / 2 by norm_num, ↓reduceDIte]; congr 1; apply Subtype.ext; norm_num
  · simp only [arcConcat, show ¬ ((1 : ℝ) ≤ 1 / 2) by norm_num, ↓reduceDIte]; congr 1; apply Subtype.ext; norm_num
  · rintro _ (⟨s, rfl⟩ | ⟨u, hu, rfl⟩)
    · refine ⟨⟨s.1 / 2, ⟨by linarith [s.2.1], by linarith [s.2.2]⟩⟩, show s.1 / 2 < 1 by linarith [s.2.2], ?_⟩
      simp only [arcConcat, show s.1 / 2 ≤ 1 / 2 by linarith [s.2.2], ↓reduceDIte]
      congr 1; apply Subtype.ext; dsimp only; ring
    · by_cases hu0 : u.1 = 0
      · rw [show u = ⟨0, by norm_num⟩ from Subtype.ext hu0, hjoin]
        refine ⟨⟨1 / 2, by norm_num⟩, show (1 / 2 : ℝ) < 1 by norm_num, ?_⟩
        simp only [arcConcat, le_rfl, ↓reduceDIte]; congr 1; apply Subtype.ext; norm_num
      · have hup : 0 < u.1 := lt_of_le_of_ne u.2.1 (Ne.symm hu0)
        refine ⟨⟨(u.1 + 1) / 2, ⟨by linarith, by linarith [u.2.2]⟩⟩, show (u.1 + 1) / 2 < 1 by linarith [show u.1 < 1 from hu], ?_⟩
        simp only [arcConcat, show ¬ ((u.1 + 1) / 2 ≤ 1 / 2) by linarith, ↓reduceDIte]
        congr 1; apply Subtype.ext; dsimp only; ring

lemma chart_ray_covered {Z : Type*} [TopologicalSpace Z] [T2Space Z]
    {U : Set Z} (hUo : IsOpen U) {dom : Set ℝ} [OrdConnected dom]
    (toF : dom → Z) (hcont_to : Continuous toF) (hmem_U : ∀ s, toF s ∈ U)
    (invF : U → dom) (hcont_inv : Continuous invF)
    (hright : ∀ z, toF (invF z) = z.1)
    {γ : Icc (0 : ℝ) 1 → Z} (hγc : Continuous γ) (hγi : Function.Injective γ)
    (h1U : γ ⟨1, by norm_num⟩ ∈ U)
    {t₀ : Icc (0 : ℝ) 1} (ht₀1 : t₀.1 < 1) (ht₀sub : ∀ t : Icc (0 : ℝ) 1, t₀.1 ≤ t.1 → γ t ∈ U)
    (h0not : γ ⟨0, by norm_num⟩ ∉ U) :
    let s₀ := (invF ⟨γ ⟨1, by norm_num⟩, h1U⟩).1
    let s₁ := (invF ⟨γ t₀, ht₀sub t₀ le_rfl⟩).1
    (s₁ < s₀ → ∀ y (hy : y ∈ dom), y ≤ s₀ → toF ⟨y, hy⟩ ∈ Set.range γ) ∧
    (s₀ < s₁ → ∀ y (hy : y ∈ dom), s₀ ≤ y → toF ⟨y, hy⟩ ∈ Set.range γ) := by
  let A : Set ℝ := {a | a ∈ Icc (0 : ℝ) 1 ∧ ∀ t : Icc (0 : ℝ) 1, a ≤ t.1 → γ t ∈ U}
  have hAne : A.Nonempty := ⟨t₀.1, t₀.2, ht₀sub⟩
  have hAbdd : BddBelow A := ⟨0, fun _ h => h.1.1⟩
  let astar : ℝ := sInf A
  have hastar_le : astar ≤ t₀.1 := csInf_le hAbdd ⟨t₀.2, ht₀sub⟩
  have hastar : astar ∈ Icc (0 : ℝ) 1 :=
    ⟨le_csInf hAne fun _ h => h.1.1, hastar_le.trans t₀.2.2⟩
  have hanot : γ ⟨astar, hastar⟩ ∉ U := fun haU => by
    have ha_in : ∀ t : Icc (0 : ℝ) 1, astar < t.1 → γ t ∈ U := fun t ht => by
      obtain ⟨a, haA, halt⟩ := exists_lt_of_csInf_lt hAne ht
      exact haA.2 t halt.le
    have ha0 : 0 < astar := lt_of_le_of_ne hastar.1 fun h0 =>
      h0not (by rwa [show (⟨0, by norm_num⟩ : Icc (0 : ℝ) 1) = ⟨astar, hastar⟩ from Subtype.ext h0])
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (hUo.preimage hγc) ⟨astar, hastar⟩ haU
    let a' : ℝ := max 0 (astar - δ / 2)
    have ha'lt : a' < astar := max_lt ha0 (by linarith)
    have ha'A : a' ∈ A := ⟨⟨le_max_left _ _, ha'lt.le.trans hastar.2⟩, fun t ht => by
      rcases lt_or_ge astar t.1 with hlt | hle
      · exact ha_in t hlt
      · exact hball (by change |t.1 - astar| < δ; rw [abs_lt]
                        have : astar - δ / 2 ≤ t.1 := (le_max_right _ _).trans ht
                        exact ⟨by linarith, by linarith⟩)⟩
    exact not_lt_of_ge (csInf_le hAbdd ha'A) ha'lt
  have ha_sub : ∀ t : Icc (0 : ℝ) 1, astar < t.1 → γ t ∈ U := fun t ht => by
    obtain ⟨a, haA, halt⟩ := exists_lt_of_csInf_lt hAne ht
    exact haA.2 t halt.le
  let g : ℝ → ℝ := fun s =>
    if hs : s ∈ Ioc astar 1 then (invF ⟨γ ⟨s, ⟨hastar.1.trans hs.1.le, hs.2⟩⟩, ha_sub _ hs.1⟩).1
    else 0
  have hgc : ∀ b ∈ Ioo astar 1, ContinuousOn g (Icc b 1) := fun b hb => by
    have hsub : ∀ s : Icc b 1, s.1 ∈ Ioc astar 1 := fun s => ⟨hb.1.trans_le s.2.1, s.2.2⟩
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp (hcont_inv.comp (Continuous.subtype_mk
      (hγc.comp (Continuous.subtype_mk continuous_subtype_val _)) _))).congr
      fun s => Eq.symm (dif_pos (hsub s))
  have hg1 : g 1 = (invF ⟨γ ⟨1, by norm_num⟩, h1U⟩).1 :=
    dif_pos ⟨hastar_le.trans_lt ht₀1, le_rfl⟩
  have hgne : ∀ s (hs : s ∈ Ioo astar 1), g s ≠ g 1 := fun s hs he => by
    have hgs : g s = (invF ⟨γ ⟨s, ⟨hastar.1.trans hs.1.le, hs.2.le⟩⟩, ha_sub ⟨s, ⟨hastar.1.trans hs.1.le, hs.2.le⟩⟩ hs.1⟩).1 := dif_pos ⟨hs.1, hs.2.le⟩
    rw [hgs, hg1] at he
    have := congr_arg toF (Subtype.ext he); simp only [hright] at this
    exact hs.2.ne (congr_arg Subtype.val (hγi this))
  have hgt₀ : g t₀.1 = (invF ⟨γ t₀, ht₀sub t₀ le_rfl⟩).1 := by
    by_cases h : astar < t₀.1
    · exact dif_pos ⟨h, t₀.2.2⟩
    · exact False.elim (hanot (by
        have heq0 : (⟨astar, hastar⟩ : Icc (0 : ℝ) 1) = t₀ :=
          Subtype.ext (le_antisymm hastar_le (not_lt.mp h))
        rw [heq0]; exact ht₀sub t₀ le_rfl))
  have ht₀a : astar < t₀.1 := lt_of_le_of_ne hastar_le fun he =>
    hanot (by have := ht₀sub t₀ le_rfl; rwa [show t₀ = ⟨astar, hastar⟩ from Subtype.ext he.symm] at this)
  have hsign_lt : g t₀.1 < g 1 → ∀ s ∈ Ioo astar 1, g s < g 1 := fun hlt s hs => by
    refine lt_of_le_of_ne ?_ (hgne s hs); by_contra hgt; push Not at hgt
    rcases le_total s t₀.1 with hst | hts
    · obtain ⟨u, hu, hu1⟩ := intermediate_value_Icc' hst
        ((hgc s hs).mono fun _ h => ⟨h.1, h.2.trans t₀.2.2⟩) ⟨hlt.le, hgt.le⟩
      exact hgne u ⟨lt_of_lt_of_le hs.1 hu.1, lt_of_le_of_lt hu.2 ht₀1⟩ hu1
    · obtain ⟨u, hu, hu1⟩ := intermediate_value_Icc hts
        ((hgc t₀.1 ⟨ht₀a, ht₀1⟩).mono fun _ h => ⟨h.1, h.2.trans hs.2.le⟩) ⟨hlt.le, hgt.le⟩
      exact hgne u ⟨lt_of_lt_of_le ht₀a hu.1, lt_of_le_of_lt hu.2 hs.2⟩ hu1
  have hsign_gt : g 1 < g t₀.1 → ∀ s ∈ Ioo astar 1, g 1 < g s := fun hgt s hs => by
    refine lt_of_le_of_ne ?_ (hgne s hs).symm; by_contra hlt; push Not at hlt
    rcases le_total s t₀.1 with hst | hts
    · obtain ⟨u, hu, hu1⟩ := intermediate_value_Icc hst
        ((hgc s hs).mono fun _ h => ⟨h.1, h.2.trans t₀.2.2⟩) ⟨hlt.le, hgt.le⟩
      exact hgne u ⟨lt_of_lt_of_le hs.1 hu.1, lt_of_le_of_lt hu.2 ht₀1⟩ hu1
    · obtain ⟨u, hu, hu1⟩ := intermediate_value_Icc' hts
        ((hgc t₀.1 ⟨ht₀a, ht₀1⟩).mono fun _ h => ⟨h.1, h.2.trans hs.2.le⟩) ⟨hlt.le, hgt.le⟩
      exact hgne u ⟨lt_of_lt_of_le ht₀a hu.1, lt_of_le_of_lt hu.2 hs.2⟩ hu1
  have hdom_conv : ∀ a b, a ∈ dom → b ∈ dom → Icc a b ⊆ dom →
      IsClosed (toF '' {u : dom | u.1 ∈ Icc a b}) := fun a b _ _ hsub => by
    have hK : IsCompact {u : dom | u.1 ∈ Icc a b} := by
      have : {u : dom | u.1 ∈ Icc a b} =
          (fun x : Icc a b => (⟨x.1, hsub x.2⟩ : dom)) '' univ := by
        ext u; exact ⟨fun hu => ⟨⟨u.1, hu⟩, trivial, rfl⟩, fun ⟨x, _, hx⟩ => hx ▸ x.2⟩
      rw [this]; exact isCompact_univ.image (Continuous.subtype_mk continuous_subtype_val _)
    exact (hK.image hcont_to).isClosed
  intro s₀ s₁; constructor
  · intro hlt y hy hys₀
    rcases eq_or_lt_of_le hys₀ with hye | hylt
    · exact ⟨⟨1, by norm_num⟩, by
        have he := congr_arg toF (show invF ⟨γ ⟨1, by norm_num⟩, h1U⟩ = ⟨y, hy⟩ from Subtype.ext hye.symm)
        rwa [hright] at he⟩
    · have hconv : Icc y s₀ ⊆ dom := OrdConnected.out inferInstance hy (invF ⟨γ ⟨1, by norm_num⟩, h1U⟩).2
      by_cases htriv : True
      · by_contra hnot
        have hge : ∀ s ∈ Ioo astar 1, y ≤ g s := fun s hs => by
          by_contra hlt'; push Not at hlt'
          obtain ⟨u, hu, huy⟩ := intermediate_value_Icc hs.2.le (hgc s hs) ⟨hlt'.le, hg1 ▸ hylt.le⟩
          have huo : u ∈ Ioc astar 1 := ⟨hs.1.trans_le hu.1, hu.2⟩
          have hgu : g u = _ := dif_pos huo; rw [hgu] at huy
          apply hnot ⟨⟨u, ⟨hastar.1.trans huo.1.le, huo.2⟩⟩, ?_⟩
          have := congr_arg toF (show invF ⟨γ ⟨u, _⟩, ha_sub _ huo.1⟩ = ⟨y, hy⟩ from
            Subtype.ext huy)
          exact (hright _).symm.trans this
        let K := toF '' {u : dom | u.1 ∈ Icc y s₀}
        have hKc := hdom_conv y s₀ hy (invF ⟨γ ⟨1, by norm_num⟩, h1U⟩).2 hconv
        let sn : ℕ → Icc (0 : ℝ) 1 := fun n =>
          ⟨astar + (t₀.1 - astar) / ((n : ℝ) + 2),
           ⟨by have hdp : 0 < (t₀.1 - astar) / ((n : ℝ) + 2) := div_pos (sub_pos.mpr ht₀a) (by positivity); linarith [hastar.1],
            by have : (t₀.1 - astar) / ((n : ℝ) + 2) ≤ t₀.1 - astar :=
                 div_le_self (sub_pos.mpr ht₀a).le (by have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n; linarith)
               linarith [t₀.2.2]⟩⟩
        have hsnt : Tendsto sn atTop (𝓝 ⟨astar, hastar⟩) := tendsto_subtype_rng.mpr (by
          have h0 : Tendsto (fun n : ℕ => (t₀.1 - astar) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
            have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
              (tendsto_add_atTop_nat 1)
            simpa [div_eq_mul_inv, add_assoc, one_add_one_eq_two] using
              tendsto_const_nhds.mul this
          simpa using tendsto_const_nhds.add h0)
        have hmemK : ∀ n, γ (sn n) ∈ K := fun n => by
          have hso : (sn n).1 ∈ Ioo astar 1 :=
            ⟨lt_add_of_pos_right _ (div_pos (sub_pos.mpr ht₀a) (by positivity)),
             by have : (t₀.1 - astar) / ((n : ℝ) + 2) < t₀.1 - astar :=
                  div_lt_self (sub_pos.mpr ht₀a) (by have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n; linarith)
                linarith⟩
          refine ⟨invF ⟨γ (sn n), ha_sub _ hso.1⟩, ?_, hright _⟩
          have hgs : (invF ⟨γ (sn n), ha_sub _ hso.1⟩).1 = g (sn n).1 :=
            (show g (sn n).1 = _ from dif_pos (⟨hso.1, hso.2.le⟩ : (sn n).1 ∈ Ioc astar 1)).symm
          show (invF _).1 ∈ Icc y s₀; rw [hgs]; exact ⟨hge _ hso, by have := (hsign_lt (by rwa [hgt₀, hg1]) _ hso).le; rwa [hg1] at this⟩
        obtain ⟨u, _, hu⟩ := hKc.mem_of_tendsto (hγc.continuousAt.tendsto.comp hsnt)
          (Eventually.of_forall hmemK)
        exact hanot (hu ▸ hmem_U u)
      · exact (htriv trivial).elim
  · intro hgt y hy hys₀
    rcases eq_or_lt_of_le hys₀ with hye | hylt
    · exact ⟨⟨1, by norm_num⟩, by
        have he := congr_arg toF (show invF ⟨γ ⟨1, by norm_num⟩, h1U⟩ = ⟨y, hy⟩ from Subtype.ext hye)
        rwa [hright] at he⟩
    · have hconv : Icc s₀ y ⊆ dom := OrdConnected.out inferInstance (invF ⟨γ ⟨1, by norm_num⟩, h1U⟩).2 hy
      by_cases htriv : True
      · by_contra hnot
        have hle : ∀ s ∈ Ioo astar 1, g s ≤ y := fun s hs => by
          by_contra hgt'; push Not at hgt'
          obtain ⟨u, hu, huy⟩ := intermediate_value_Icc' hs.2.le (hgc s hs) ⟨hg1 ▸ hylt.le, hgt'.le⟩
          have huo : u ∈ Ioc astar 1 := ⟨hs.1.trans_le hu.1, hu.2⟩
          have hgu : g u = _ := dif_pos huo; rw [hgu] at huy
          apply hnot ⟨⟨u, ⟨hastar.1.trans huo.1.le, huo.2⟩⟩, ?_⟩
          have := congr_arg toF (show invF ⟨γ ⟨u, _⟩, ha_sub _ huo.1⟩ = ⟨y, hy⟩ from
            Subtype.ext huy)
          exact (hright _).symm.trans this
        let K := toF '' {u : dom | u.1 ∈ Icc s₀ y}
        have hKc := hdom_conv s₀ y (invF ⟨γ ⟨1, by norm_num⟩, h1U⟩).2 hy hconv
        let sn : ℕ → Icc (0 : ℝ) 1 := fun n =>
          ⟨astar + (t₀.1 - astar) / ((n : ℝ) + 2),
           ⟨by have hdp : 0 < (t₀.1 - astar) / ((n : ℝ) + 2) := div_pos (sub_pos.mpr ht₀a) (by positivity); linarith [hastar.1],
            by have : (t₀.1 - astar) / ((n : ℝ) + 2) ≤ t₀.1 - astar :=
                 div_le_self (sub_pos.mpr ht₀a).le (by have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n; linarith)
               linarith [t₀.2.2]⟩⟩
        have hsnt : Tendsto sn atTop (𝓝 ⟨astar, hastar⟩) := tendsto_subtype_rng.mpr (by
          have h0 : Tendsto (fun n : ℕ => (t₀.1 - astar) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
            have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
              (tendsto_add_atTop_nat 1)
            simpa [div_eq_mul_inv, add_assoc, one_add_one_eq_two] using
              tendsto_const_nhds.mul this
          simpa using tendsto_const_nhds.add h0)
        have hmemK : ∀ n, γ (sn n) ∈ K := fun n => by
          have hso : (sn n).1 ∈ Ioo astar 1 :=
            ⟨lt_add_of_pos_right _ (div_pos (sub_pos.mpr ht₀a) (by positivity)),
             by have : (t₀.1 - astar) / ((n : ℝ) + 2) < t₀.1 - astar :=
                  div_lt_self (sub_pos.mpr ht₀a) (by have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n; linarith)
                linarith⟩
          refine ⟨invF ⟨γ (sn n), ha_sub _ hso.1⟩, ?_, hright _⟩
          have hgs : (invF ⟨γ (sn n), ha_sub _ hso.1⟩).1 = g (sn n).1 :=
            (show g (sn n).1 = _ from dif_pos (⟨hso.1, hso.2.le⟩ : (sn n).1 ∈ Ioc astar 1)).symm
          show (invF _).1 ∈ Icc s₀ y; rw [hgs]; exact ⟨by have := (hsign_gt (by rwa [hgt₀, hg1]) _ hso).le; rwa [hg1] at this, hle _ hso⟩
        obtain ⟨u, _, hu⟩ := hKc.mem_of_tendsto (hγc.continuousAt.tendsto.comp hsnt)
          (Eventually.of_forall hmemK)
        exact hanot (hu ▸ hmem_U u)
      · exact (htriv trivial).elim

lemma compact_1manifold_arc_exists {Z : Type*} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
    {B : Set Z}
    (hInt : ∀ z ∈ Bᶜ, ∃ c : IntChart1D Z, c.toFun ⟨0, by norm_num⟩ = z)
    (hBdy : ∀ b ∈ B, ∃ c : BdyChart1D Z, c.toFun ⟨0, by norm_num⟩ = b)
    (b : Z) (hb : b ∈ B) :
    ∃ γ : Icc (0 : ℝ) 1 → Z, Continuous γ ∧ Function.Injective γ ∧
      γ ⟨0, by norm_num⟩ = b ∧ γ ⟨1, by norm_num⟩ ∈ B := by
  have hint_notB : ∀ (ci : IntChart1D Z) (t : Ioo (-1 : ℝ) 1), ci.toFun t ∉ B := fun ci t hB => by
    obtain ⟨cb, hcb⟩ := hBdy _ hB; exact intChart1D_disjoint_bdy0 ci cb t hcb.symm
  have hbdy_notB : ∀ (cb : BdyChart1D Z) (t : Ico (0 : ℝ) 1), 0 < t.1 → cb.toFun t ∉ B :=
    fun cb t ht hB => by obtain ⟨cb', hcb'⟩ := hBdy _ hB; exact bdyChart1D_pos_not_bdy0 cb cb' t ht hcb'.symm
  classical
  let ch : Z → IntChart1D Z ⊕ BdyChart1D Z := fun z =>
    if hz : z ∈ B then Sum.inr (hBdy z hz).choose else Sum.inl (hInt z hz).choose
  have hchB : ∀ z, ∀ cb, ch z = Sum.inr cb → cb.toFun ⟨0, by norm_num⟩ ∈ B := fun z cb he => by
    by_cases hz : z ∈ B
    · simp only [ch, dif_pos hz, Sum.inr.injEq] at he
      rw [← he, (hBdy z hz).choose_spec]; exact hz
    · simp [ch, dif_neg hz] at he
  let half : Z → Set Z := fun z => match ch z with
    | Sum.inl ci => ci.toFun '' {u : Ioo (-1 : ℝ) 1 | u.1 ∈ Ioo (-1 / 2) (1 / 2)}
    | Sum.inr cb => cb.toFun '' {u : Ico (0 : ℝ) 1 | u.1 < 1 / 2}
  have hhalf_open : ∀ z, IsOpen (half z) := fun z => by
    dsimp only [half]; cases ch z with
    | inl ci => exact intChart1D_isOpen_image ci (isOpen_Ioo.preimage continuous_subtype_val)
    | inr cb => exact bdyChart1D_isOpen_image cb (isOpen_Iio.preimage continuous_subtype_val)
  have hhalf_mem : ∀ z, z ∈ half z := fun z => by
    by_cases hz : z ∈ B
    · simp only [half, ch, dif_pos hz]
      exact ⟨⟨0, by norm_num⟩, by norm_num, (hBdy z hz).choose_spec⟩
    · simp only [half, ch, dif_neg hz]
      exact ⟨⟨0, by norm_num⟩, by norm_num, (hInt z hz).choose_spec⟩
  obtain ⟨F, hFcov⟩ := isCompact_univ.elim_finite_subcover half hhalf_open
    fun z _ => mem_iUnion.mpr ⟨z, hhalf_mem z⟩
  have step : ∀ (k : ℕ) (S : Finset Z), S ⊆ F → S.card = k →
      ∀ γ : Icc (0 : ℝ) 1 → Z, Continuous γ → Function.Injective γ →
      γ ⟨0, by norm_num⟩ = b → γ ⟨1, by norm_num⟩ ∉ B →
      (∀ z ∈ F, z ∉ S → half z ⊆ γ '' {t : Icc (0 : ℝ) 1 | t.1 < 1}) →
      ∃ η : Icc (0 : ℝ) 1 → Z, Continuous η ∧ Function.Injective η ∧
        η ⟨0, by norm_num⟩ = b ∧ η ⟨1, by norm_num⟩ ∈ B := by
    intro k; induction k with
    | zero =>
      intro S _ hk γ _ hγi _ _ hdone
      rw [Finset.card_eq_zero.mp hk] at hdone
      obtain ⟨z, hzF, h1z⟩ := mem_iUnion₂.mp (hFcov (mem_univ (γ ⟨1, by norm_num⟩)))
      obtain ⟨t, ht, hteq⟩ := hdone z hzF (Finset.notMem_empty z) h1z
      exact absurd (congr_arg Subtype.val (hγi hteq)) ht.ne
    | succ k ih =>
      intro S hSF hk γ hγc hγi hγ0 hγ1 hdone
      obtain ⟨z, hzF, h1z⟩ := mem_iUnion₂.mp (hFcov (mem_univ (γ ⟨1, by norm_num⟩)))
      have hzS : z ∈ S := by
        by_contra hnot
        obtain ⟨t, ht, hteq⟩ := hdone z hzF hnot h1z
        exact ht.ne (congr_arg Subtype.val (hγi hteq))
      have hcard : (S.erase z).card = k := by rw [Finset.card_erase_of_mem hzS, hk]; rfl
      have h0B : γ ⟨0, by norm_num⟩ ∈ B := hγ0.symm ▸ hb
      cases hcz : ch z with
      | inl ci =>
        have h1z' : γ ⟨1, by norm_num⟩ ∈
            ci.toFun '' {u : Ioo (-1 : ℝ) 1 | u.1 ∈ Ioo (-1 / 2) (1 / 2)} := by
          simpa [half, hcz] using h1z
        obtain ⟨u₀, hu₀, hu₀eq⟩ := h1z'
        have h1U : γ ⟨1, by norm_num⟩ ∈ ci.U := hu₀eq ▸ ci.mem_U u₀
        have hinv1 : ci.invFun ⟨γ ⟨1, by norm_num⟩, h1U⟩ = u₀ := by
          rw [show (⟨γ ⟨1, by norm_num⟩, h1U⟩ : ci.U) = ⟨ci.toFun u₀, ci.mem_U u₀⟩ from
            Subtype.ext hu₀eq.symm, ci.left_inv]
        obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (ci.open_U.preimage hγc)
          ⟨1, by norm_num⟩ h1U
        let t₀ : Icc (0 : ℝ) 1 := ⟨1 - min (δ / 2) (1 / 2),
          ⟨by linarith [min_le_right (δ / 2) (1 / 2)],
           by linarith [lt_min (half_pos hδ) (by norm_num : (0 : ℝ) < 1 / 2)]⟩⟩
        have ht₀1 : t₀.1 < 1 := sub_lt_self 1 (lt_min (half_pos hδ) (by norm_num))
        have ht₀sub : ∀ t : Icc (0 : ℝ) 1, t₀.1 ≤ t.1 → γ t ∈ ci.U := fun t ht =>
          hball (by change |t.1 - 1| < δ; rw [abs_of_nonpos (by linarith [t.2.2])]
                    linarith [min_le_left (δ / 2) (1 / 2)])
        let s₀ : ℝ := u₀.1
        let s₁ : ℝ := (ci.invFun ⟨γ t₀, ht₀sub t₀ le_rfl⟩).1
        have hsne : s₁ ≠ s₀ := fun he => ht₀1.ne (congr_arg Subtype.val (hγi (by
          have := congr_arg ci.toFun (show ci.invFun ⟨γ t₀, ht₀sub t₀ le_rfl⟩ = u₀ from
            Subtype.ext he)
          exact (ci.right_inv _).symm.trans (this.trans hu₀eq))))
        have h0not : γ ⟨0, by norm_num⟩ ∉ ci.U := fun h0U =>
          hint_notB ci (ci.invFun ⟨_, h0U⟩) (by rw [ci.right_inv]; exact h0B)
        have hray := chart_ray_covered ci.open_U ci.toFun ci.cont_to ci.mem_U ci.invFun
          ci.cont_inv ci.right_inv hγc hγi h1U ht₀1 ht₀sub h0not
        have hsign : ∀ (t : Icc (0 : ℝ) 1) (ht : t₀.1 ≤ t.1), t.1 < 1 →
            (s₁ < s₀ → (ci.invFun ⟨γ t, ht₀sub t ht⟩).1 < s₀) ∧
            (s₀ < s₁ → s₀ < (ci.invFun ⟨γ t, ht₀sub t ht⟩).1) := fun t ht htl => by
          let g : ℝ → ℝ := fun r => if hr : r ∈ Icc t₀.1 1 then
            (ci.invFun ⟨γ ⟨r, ⟨t₀.2.1.trans hr.1, hr.2⟩⟩, ht₀sub _ hr.1⟩).1 else 0
          have hgc : ContinuousOn g
              (Icc t₀.1 t.1) := by
            rw [continuousOn_iff_continuous_domRestrict]
            exact (continuous_subtype_val.comp (ci.cont_inv.comp (Continuous.subtype_mk
              (hγc.comp (Continuous.subtype_mk continuous_subtype_val _)) _))).congr
              fun r => Eq.symm (dif_pos (⟨r.2.1, r.2.2.trans t.2.2⟩ : r.1 ∈ Icc t₀.1 1))
          have hnot0 : ∀ r (hr : r ∈ Icc t₀.1 t.1), g r ≠ s₀ :=
            fun r hr he => (lt_of_le_of_lt hr.2 htl).ne (congr_arg Subtype.val (hγi (by
              have her : g r = _ := dif_pos (⟨hr.1, hr.2.trans t.2.2⟩ : r ∈ Icc t₀.1 1); have he' := her.symm.trans he; have hc0 := congr_arg ci.toFun (Subtype.ext he'); exact (ci.right_inv _).symm.trans (hc0.trans hu₀eq))))
          have he0 : g t₀.1 = s₁ := dif_pos ⟨le_rfl, ht₀1.le⟩
          have het : g t.1 = _ := dif_pos (⟨ht, t.2.2⟩ : t.1 ∈ Icc t₀.1 1)
          rw [← het]
          refine ⟨fun h1 => lt_of_le_of_ne ?_ (hnot0 t.1 ⟨ht, le_rfl⟩),
                  fun h1 => lt_of_le_of_ne ?_ (hnot0 t.1 ⟨ht, le_rfl⟩).symm⟩
          · by_contra hg'; push Not at hg'
            obtain ⟨r, hr, hgr⟩ := intermediate_value_Icc ht hgc ⟨he0.symm ▸ h1.le, hg'.le⟩
            exact hnot0 r hr hgr
          · by_contra hg'; push Not at hg'
            obtain ⟨r, hr, hgr⟩ := intermediate_value_Icc' ht hgc ⟨hg'.le, he0.symm ▸ h1.le⟩
            exact hnot0 r hr hgr
        let tgt : ℝ := if s₁ < s₀ then 1 / 2 else -1 / 2
        have htgt_in : ∀ u : Icc (0 : ℝ) 1, s₀ + u.1 * (tgt - s₀) ∈ Ioo (-1 : ℝ) 1 := fun u => by
          by_cases h : s₁ < s₀ <;> simp only [tgt, h, ↓reduceIte] <;>
            exact ⟨by nlinarith [u.2.1, u.2.2, hu₀.1, hu₀.2],
                   by nlinarith [u.2.1, u.2.2, hu₀.1, hu₀.2]⟩
        let σ : Icc (0 : ℝ) 1 → Z := fun u => ci.toFun ⟨s₀ + u.1 * (tgt - s₀), htgt_in u⟩
        have hσc : Continuous σ := ci.cont_to.comp (Continuous.subtype_mk
          (continuous_const.add (continuous_subtype_val.mul continuous_const)) _)
        have htgt_ne : tgt ≠ s₀ := by
          by_cases h : s₁ < s₀ <;> simp only [tgt, h, ↓reduceIte] <;> linarith [hu₀.1, hu₀.2]
        have hσi : Function.Injective σ := fun u₁ u₂ he => Subtype.ext (by
          have he12 : (⟨σ u₁, ci.mem_U _⟩ : ci.U) = ⟨σ u₂, ci.mem_U _⟩ := Subtype.ext he
          have h1 := congr_arg Subtype.val ((ci.left_inv _).symm.trans
            ((congr_arg ci.invFun he12).trans (ci.left_inv _)))
          exact mul_right_cancel₀ (sub_ne_zero.mpr htgt_ne) (by linarith))
        have hjoin : σ ⟨0, by norm_num⟩ = γ ⟨1, by norm_num⟩ := by
          simpa [σ, s₀] using hu₀eq
        have hdisj := arc_extend_disjoint hInt hBdy hγc hγi h0B hσc hσi hjoin
          ⟨t₀.1, ht₀1, fun t ht htl u hup he => by
            have h1 := congr_arg Subtype.val ((ci.left_inv _).symm.trans
              (show ci.invFun ⟨σ u, ci.mem_U _⟩ = ci.invFun ⟨γ t, ht₀sub t ht⟩ from
                congr_arg ci.invFun (Subtype.ext he)))
            simp only at h1
            rcases lt_or_gt_of_ne hsne with hlt | hgt
            · have := (hsign t ht htl).1 hlt
              simp only [tgt, if_pos hlt] at h1; nlinarith [hu₀.2]
            · have := (hsign t ht htl).2 hgt
              simp only [tgt, if_neg (not_lt.mpr hgt.le)] at h1; nlinarith [hu₀.1]⟩
        obtain ⟨hcc, hci', hc0, hc1, hcsub⟩ := arcConcat_spec hγc hγi hσc hσi hjoin hdisj
        refine ih (S.erase z) ((Finset.erase_subset z S).trans hSF) hcard (arcConcat γ σ)
          hcc hci' (hc0.trans hγ0) (by rw [hc1]; exact hint_notB ci _) fun w hwF hwS => ?_
        by_cases hwz : w = z
        · subst hwz; simp only [half, hcz]
          rintro _ ⟨v, hv, rfl⟩; apply hcsub
          rcases lt_or_gt_of_ne hsne with hlt | hgt
          · rcases le_or_gt v.1 s₀ with hle | hgt'
            · exact Or.inl (let ⟨r, hr⟩ := hray.1 (by rwa [hinv1]) v.1 v.2 (by rwa [hinv1]); ⟨r, hr⟩)
            · refine Or.inr ⟨⟨(v.1 - s₀) / (1 / 2 - s₀),
                ⟨div_nonneg (by linarith) (by linarith [show s₀ < 1 / 2 from hu₀.2]),
                 (div_le_one (by linarith [show s₀ < 1 / 2 from hu₀.2])).mpr (by linarith [show v.1 < 1 / 2 from hv.2])⟩⟩,
                show (v.1 - s₀) / (1 / 2 - s₀) < 1 from (div_lt_one (by linarith [show s₀ < 1 / 2 from hu₀.2])).mpr (by linarith [show v.1 < 1 / 2 from hv.2]), ?_⟩
              simp only [σ, tgt, if_pos hlt, div_mul_cancel₀ _ (by linarith [hu₀.2] : (1 : ℝ) / 2 - s₀ ≠ 0),
                add_sub_cancel, Subtype.coe_eta]
          · rcases le_or_gt s₀ v.1 with hle | hlt'
            · exact Or.inl (let ⟨r, hr⟩ := hray.2 (by rwa [hinv1]) v.1 v.2 (by rwa [hinv1]); ⟨r, hr⟩)
            · refine Or.inr ⟨⟨(v.1 - s₀) / (-1 / 2 - s₀),
                ⟨div_nonneg_of_nonpos (by linarith) (by linarith [show (-1 / 2 : ℝ) < s₀ from hu₀.1]),
                 (div_le_one_of_neg (by linarith [show (-1 / 2 : ℝ) < s₀ from hu₀.1])).mpr (by linarith [show (-1 / 2 : ℝ) < v.1 from hv.1])⟩⟩,
                show (v.1 - s₀) / (-1 / 2 - s₀) < 1 from (div_lt_one_of_neg (by linarith [show (-1 / 2 : ℝ) < s₀ from hu₀.1])).mpr (by linarith [show (-1 / 2 : ℝ) < v.1 from hv.1]), ?_⟩
              simp only [σ, tgt, if_neg (not_lt.mpr hgt.le),
                div_mul_cancel₀ _ (by linarith [hu₀.1] : (-1 : ℝ) / 2 - s₀ ≠ 0),
                add_sub_cancel, Subtype.coe_eta]
        · exact (hdone w hwF fun h => hwS (Finset.mem_erase.mpr ⟨hwz, h⟩)).trans
            (fun _ ⟨t, _, ht⟩ => hcsub (Or.inl ⟨t, ht⟩))
      | inr cb =>
        have hcb0B : cb.toFun ⟨0, by norm_num⟩ ∈ B := hchB z cb hcz
        have h1z' : γ ⟨1, by norm_num⟩ ∈ cb.toFun '' {u : Ico (0 : ℝ) 1 | u.1 < 1 / 2} := by
          simpa [half, hcz] using h1z
        obtain ⟨u₀, hu₀, hu₀eq⟩ := h1z'
        have hu₀pos : 0 < u₀.1 := lt_of_le_of_ne u₀.2.1 fun h0 =>
          hγ1 (by rw [← hu₀eq, show u₀ = ⟨0, by norm_num⟩ from Subtype.ext h0.symm]; exact hcb0B)
        have h1U : γ ⟨1, by norm_num⟩ ∈ cb.U := hu₀eq ▸ cb.mem_U u₀
        have hinv1 : cb.invFun ⟨γ ⟨1, by norm_num⟩, h1U⟩ = u₀ := by
          rw [show (⟨γ ⟨1, by norm_num⟩, h1U⟩ : cb.U) = ⟨cb.toFun u₀, cb.mem_U u₀⟩ from
            Subtype.ext hu₀eq.symm, cb.left_inv]
        obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (cb.open_U.preimage hγc)
          ⟨1, by norm_num⟩ h1U
        let t₀ : Icc (0 : ℝ) 1 := ⟨1 - min (δ / 2) (1 / 2),
          ⟨by linarith [min_le_right (δ / 2) (1 / 2)],
           by linarith [lt_min (half_pos hδ) (by norm_num : (0 : ℝ) < 1 / 2)]⟩⟩
        have ht₀1 : t₀.1 < 1 := sub_lt_self 1 (lt_min (half_pos hδ) (by norm_num))
        have ht₀sub : ∀ t : Icc (0 : ℝ) 1, t₀.1 ≤ t.1 → γ t ∈ cb.U := fun t ht =>
          hball (by change |t.1 - 1| < δ; rw [abs_of_nonpos (by linarith [t.2.2])]
                    linarith [min_le_left (δ / 2) (1 / 2)])
        let s₀ : ℝ := u₀.1
        let s₁ : ℝ := (cb.invFun ⟨γ t₀, ht₀sub t₀ le_rfl⟩).1
        have hsne : s₁ ≠ s₀ := fun he => ht₀1.ne (congr_arg Subtype.val (hγi (by
          have := congr_arg cb.toFun (show cb.invFun ⟨γ t₀, ht₀sub t₀ le_rfl⟩ = u₀ from
            Subtype.ext he)
          exact (cb.right_inv _).symm.trans (this.trans hu₀eq))))
        have hsign : ∀ (t : Icc (0 : ℝ) 1) (ht : t₀.1 ≤ t.1), t.1 < 1 →
            (s₁ < s₀ → (cb.invFun ⟨γ t, ht₀sub t ht⟩).1 < s₀) ∧
            (s₀ < s₁ → s₀ < (cb.invFun ⟨γ t, ht₀sub t ht⟩).1) := fun t ht htl => by
          let g : ℝ → ℝ := fun r => if hr : r ∈ Icc t₀.1 1 then
            (cb.invFun ⟨γ ⟨r, ⟨t₀.2.1.trans hr.1, hr.2⟩⟩, ht₀sub _ hr.1⟩).1 else 0
          have hgc : ContinuousOn g
              (Icc t₀.1 t.1) := by
            rw [continuousOn_iff_continuous_domRestrict]
            exact (continuous_subtype_val.comp (cb.cont_inv.comp (Continuous.subtype_mk
              (hγc.comp (Continuous.subtype_mk continuous_subtype_val _)) _))).congr
              fun r => Eq.symm (dif_pos (⟨r.2.1, r.2.2.trans t.2.2⟩ : r.1 ∈ Icc t₀.1 1))
          have hnot0 : ∀ r (hr : r ∈ Icc t₀.1 t.1), g r ≠ s₀ :=
            fun r hr he => (lt_of_le_of_lt hr.2 htl).ne (congr_arg Subtype.val (hγi (by
              have her : g r = _ := dif_pos (⟨hr.1, hr.2.trans t.2.2⟩ : r ∈ Icc t₀.1 1); have he' := her.symm.trans he; have hc0 := congr_arg cb.toFun (Subtype.ext he'); exact (cb.right_inv _).symm.trans (hc0.trans hu₀eq))))
          have he0 : g t₀.1 = s₁ := dif_pos ⟨le_rfl, ht₀1.le⟩
          have het : g t.1 = _ := dif_pos (⟨ht, t.2.2⟩ : t.1 ∈ Icc t₀.1 1)
          rw [← het]
          refine ⟨fun h1 => lt_of_le_of_ne ?_ (hnot0 t.1 ⟨ht, le_rfl⟩),
                  fun h1 => lt_of_le_of_ne ?_ (hnot0 t.1 ⟨ht, le_rfl⟩).symm⟩
          · by_contra hg'; push Not at hg'
            obtain ⟨r, hr, hgr⟩ := intermediate_value_Icc ht hgc ⟨he0.symm ▸ h1.le, hg'.le⟩
            exact hnot0 r hr hgr
          · by_contra hg'; push Not at hg'
            obtain ⟨r, hr, hgr⟩ := intermediate_value_Icc' ht hgc ⟨hg'.le, he0.symm ▸ h1.le⟩
            exact hnot0 r hr hgr
        rcases lt_or_gt_of_ne hsne with hlt | hgt
        · let σ : Icc (0 : ℝ) 1 → Z := fun u =>
            cb.toFun ⟨s₀ + u.1 * (1 / 2 - s₀),
              ⟨by change u₀.1 < 1 / 2 at hu₀; change 0 < s₀ at hu₀pos; nlinarith [u.2.1, u.2.2], by change u₀.1 < 1 / 2 at hu₀; nlinarith [u.2.1, u.2.2, show s₀ = u₀.1 from rfl]⟩⟩
          have hσc : Continuous σ := cb.cont_to.comp (Continuous.subtype_mk
            (continuous_const.add (continuous_subtype_val.mul continuous_const)) _)
          have hσi : Function.Injective σ := fun u₁ u₂ he => Subtype.ext (by
            have he12 : (⟨σ u₁, cb.mem_U _⟩ : cb.U) = ⟨σ u₂, cb.mem_U _⟩ := Subtype.ext he
            have h1 := congr_arg Subtype.val ((cb.left_inv _).symm.trans
              ((congr_arg cb.invFun he12).trans (cb.left_inv _)))
            exact mul_right_cancel₀ (by linarith [show s₀ < 1 / 2 from hu₀] : (1 : ℝ) / 2 - s₀ ≠ 0) (by linarith))
          have hjoin : σ ⟨0, by norm_num⟩ = γ ⟨1, by norm_num⟩ := by simpa [σ, s₀] using hu₀eq
          have hdisj := arc_extend_disjoint hInt hBdy hγc hγi h0B hσc hσi hjoin
            ⟨t₀.1, ht₀1, fun t ht htl u hup he => by
              have h1 := congr_arg Subtype.val ((cb.left_inv _).symm.trans
                (show cb.invFun ⟨σ u, cb.mem_U _⟩ = cb.invFun ⟨γ t, ht₀sub t ht⟩ from
                  congr_arg cb.invFun (Subtype.ext he)))
              simp only at h1; nlinarith [(hsign t ht htl).1 hlt, show s₀ < 1 / 2 from hu₀]⟩
          obtain ⟨hcc, hci', hc0, hc1, hcsub⟩ := arcConcat_spec hγc hγi hσc hσi hjoin hdisj
          have hcov_low : ∀ v : Ico (0 : ℝ) 1, v.1 ≤ s₀ → cb.toFun v ∈ Set.range γ := fun v hv => by
            by_cases h0U : γ ⟨0, by norm_num⟩ ∈ cb.U
            · have hall : ∀ t : Icc (0 : ℝ) 1, γ t ∈ cb.U := by
                by_contra hnot; push Not at hnot; obtain ⟨t₁, ht₁⟩ := hnot
                let A : Set ℝ := {a | a ∈ Icc (0 : ℝ) 1 ∧ ∀ t : Icc (0 : ℝ) 1, a ≤ t.1 → γ t ∈ cb.U}
                let astar := sInf A
                have hAne : A.Nonempty := ⟨t₀.1, t₀.2, ht₀sub⟩
                have hAbdd : BddBelow A := ⟨0, fun _ h => h.1.1⟩
                have h1 : t₁.1 ≤ astar := le_csInf hAne fun a ha => by
                  by_contra hlt'; exact ht₁ (ha.2 t₁ (not_le.mp hlt').le)
                have hastar : astar ∈ Icc (0 : ℝ) 1 :=
                  ⟨t₁.2.1.trans h1, (csInf_le hAbdd ⟨t₀.2, ht₀sub⟩).trans t₀.2.2⟩
                have h0eq : cb.invFun ⟨γ ⟨0, by norm_num⟩, h0U⟩ = ⟨0, by norm_num⟩ := by
                  by_contra hne
                  have hp : 0 < (cb.invFun ⟨γ ⟨0, by norm_num⟩, h0U⟩).1 :=
                    lt_of_le_of_ne (cb.invFun _).2.1 fun h => hne (Subtype.ext h.symm)
                  exact hbdy_notB cb _ hp (by rw [cb.right_inv]; exact h0B)
                have h0_cb : cb.toFun ⟨0, by norm_num⟩ = γ ⟨0, by norm_num⟩ := by
                  rw [← h0eq, cb.right_inv]
                have hγ' : ∀ s : Icc (0 : ℝ) 1, t₁.1 ≤ s.1 → γ s ≠ cb.toFun ⟨0, by norm_num⟩ :=
                  fun s hs he => by
                    have h0s : s = ⟨0, by norm_num⟩ := hγi (he.trans h0_cb)
                    have ht10 : t₁ = ⟨0, by norm_num⟩ := Subtype.ext (le_antisymm (h0s ▸ hs) t₁.2.1)
                    exact ht₁ (ht10 ▸ h0U)
                have ht1lt : t₁.1 < 1 := lt_of_le_of_ne t₁.2.2 fun h =>
                  ht₁ (by rwa [show t₁ = ⟨1, by norm_num⟩ from Subtype.ext h])
                let γ₂ : Icc (0 : ℝ) 1 → Z := fun s =>
                  γ ⟨t₁.1 + s.1 * (1 - t₁.1),
                    ⟨by nlinarith [s.2.1, t₁.2.1], by nlinarith [s.2.2, t₁.2.1]⟩⟩
                let s₂ : Icc (0 : ℝ) 1 := ⟨max 0 ((t₀.1 - t₁.1) / (1 - t₁.1)),
                  ⟨le_max_left _ _, max_le zero_le_one
                    ((div_le_one (sub_pos.mpr ht1lt)).mpr (by linarith))⟩⟩
                have hs₂1 : s₂.1 < 1 := max_lt zero_lt_one
                  ((div_lt_one (sub_pos.mpr ht1lt)).mpr (by linarith))
                have hs₂sub : ∀ s : Icc (0 : ℝ) 1, s₂.1 ≤ s.1 → γ₂ s ∈ cb.U := fun s hs =>
                  ht₀sub _ (by
                    have : (t₀.1 - t₁.1) / (1 - t₁.1) ≤ s.1 := (le_max_right _ _).trans hs
                    have := (div_le_iff₀ (sub_pos.mpr ht1lt)).mp this; linarith)
                have h2lt : (cb.invFun ⟨γ₂ s₂, hs₂sub s₂ le_rfl⟩).1 <
                    (cb.invFun ⟨γ₂ ⟨1, by norm_num⟩, hs₂sub _ hs₂1.le⟩).1 := by
                  have h1eq : γ₂ ⟨1, by norm_num⟩ = γ ⟨1, by norm_num⟩ := by
                    dsimp only [γ₂]; congr 1; apply Subtype.ext; dsimp only; ring
                  have hts2 : t₀.1 ≤ t₁.1 + s₂.1 * (1 - t₁.1) := by
                    have : (t₀.1 - t₁.1) / (1 - t₁.1) ≤ s₂.1 := le_max_right _ _
                    have := (div_le_iff₀ (sub_pos.mpr ht1lt)).mp this; linarith
                  have hts2lt : t₁.1 + s₂.1 * (1 - t₁.1) < 1 := by nlinarith
                  have := (hsign ⟨t₁.1 + s₂.1 * (1 - t₁.1),
                    ⟨by nlinarith [t₁.2.1, s₂.2.1], hts2lt.le⟩⟩ hts2 hts2lt).1 hlt
                  have hrhs : (cb.invFun ⟨γ₂ ⟨1, by norm_num⟩, hs₂sub _ hs₂1.le⟩).1 = s₀ := by
                    rw [show (⟨γ₂ ⟨1, by norm_num⟩, _⟩ : cb.U) = ⟨γ ⟨1, by norm_num⟩, h1U⟩ from
                      Subtype.ext h1eq, hinv1]
                  rwa [hrhs]
                have hγ₂c : Continuous γ₂ := hγc.comp (Continuous.subtype_mk
                  (continuous_const.add (continuous_subtype_val.mul continuous_const)) _)
                have hγ₂i : Function.Injective γ₂ := fun a b he => Subtype.ext (by
                  have hab := congr_arg Subtype.val (hγi he)
                  dsimp only at hab
                  have hpos1 : 0 < 1 - t₁.1 := sub_pos.mpr ht1lt
                  nlinarith)
                have hrc := chart_ray_covered cb.open_U cb.toFun cb.cont_to cb.mem_U
                  cb.invFun cb.cont_inv cb.right_inv hγ₂c hγ₂i
                  (hs₂sub ⟨1, by norm_num⟩ hs₂1.le) hs₂1 hs₂sub
                  (by intro h02; apply ht₁; convert h02 using 1; dsimp only [γ₂]; congr 1; apply Subtype.ext; dsimp only; ring)
                obtain ⟨s, hs⟩ := hrc.1 h2lt 0 ⟨le_rfl, zero_lt_one⟩ (cb.invFun _).2.1
                exact hγ' ⟨t₁.1 + s.1 * (1 - t₁.1), _⟩ (by nlinarith [s.2.1, ht1lt, t₁.2.1]) hs
              have h0eq : (cb.invFun ⟨γ ⟨0, by norm_num⟩, hall _⟩).1 = 0 := by
                by_contra hne
                exact hbdy_notB cb _ (lt_of_le_of_ne (cb.invFun _).2.1 (Ne.symm hne))
                  (by rw [cb.right_inv]; exact h0B)
              let g : ℝ → ℝ := fun r =>
                if hr : r ∈ Icc (0 : ℝ) 1 then (cb.invFun ⟨γ ⟨r, hr⟩, hall _⟩).1 else 0
              have hgc : ContinuousOn g (Icc 0 1) := by
                rw [continuousOn_iff_continuous_domRestrict]
                exact (continuous_subtype_val.comp (cb.cont_inv.comp (Continuous.subtype_mk
                  (hγc.comp (Continuous.subtype_mk continuous_subtype_val _)) _))).congr
                  fun r => Eq.symm (dif_pos r.2)
              obtain ⟨r, hr, hgr⟩ := intermediate_value_Icc zero_le_one hgc
                (show v.1 ∈ Icc (g 0) (g 1) from ⟨by rw [show g 0 = _ from dif_pos (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Icc 0 1), h0eq]; exact v.2.1, by rw [show g 1 = _ from dif_pos (⟨zero_le_one, le_rfl⟩ : (1 : ℝ) ∈ Icc 0 1), hinv1]; linarith [hv]⟩)
              have hgr' : (cb.invFun ⟨γ ⟨r, hr⟩, hall ⟨r, hr⟩⟩).1 = v.1 := (show g r = _ from dif_pos hr).symm.trans hgr
              exact ⟨⟨r, hr⟩, by
                have := congr_arg cb.toFun (Subtype.ext hgr'); simpa [cb.right_inv] using this⟩
            · have hlt' : (cb.invFun ⟨γ t₀, ht₀sub t₀ le_rfl⟩).1 < (cb.invFun ⟨γ ⟨1, by norm_num⟩, h1U⟩).1 := by
                rwa [hinv1]
              obtain ⟨r, hr⟩ := (chart_ray_covered cb.open_U cb.toFun cb.cont_to cb.mem_U cb.invFun
                cb.cont_inv cb.right_inv hγc hγi h1U ht₀1 ht₀sub h0U).1 hlt' v.1 v.2 (by rwa [hinv1])
              exact ⟨r, hr⟩
          refine ih (S.erase z) ((Finset.erase_subset z S).trans hSF) hcard (arcConcat γ σ)
            hcc hci' (hc0.trans hγ0) (by rw [hc1]; exact hbdy_notB cb _ (by norm_num))
            fun w hwF hwS => ?_
          by_cases hwz : w = z
          · subst hwz; simp only [half, hcz]
            rintro _ ⟨v, hv, rfl⟩; apply hcsub
            rcases le_or_gt v.1 s₀ with hle | hgt'
            · exact Or.inl (hcov_low v hle)
            · refine Or.inr ⟨⟨(v.1 - s₀) / (1 / 2 - s₀),
                ⟨div_nonneg (by linarith) (by linarith [show s₀ < 1 / 2 from hu₀]),
                 (div_le_one (by linarith [show s₀ < 1 / 2 from hu₀])).mpr (by linarith [show v.1 < 1 / 2 from hv])⟩⟩,
                show (v.1 - s₀) / (1 / 2 - s₀) < 1 from (div_lt_one (by linarith [show s₀ < 1 / 2 from hu₀])).mpr (by linarith [show v.1 < 1 / 2 from hv]), ?_⟩
              simp only [σ, div_mul_cancel₀ _ (by linarith [show s₀ < 1 / 2 from hu₀] : (1 : ℝ) / 2 - s₀ ≠ 0),
                add_sub_cancel, Subtype.coe_eta]
          · exact (hdone w hwF fun h => hwS (Finset.mem_erase.mpr ⟨hwz, h⟩)).trans
              (fun _ ⟨t, _, ht⟩ => hcsub (Or.inl ⟨t, ht⟩))
        · let σ : Icc (0 : ℝ) 1 → Z := fun u =>
            cb.toFun ⟨s₀ * (1 - u.1),
              ⟨mul_nonneg hu₀pos.le (sub_nonneg.mpr u.2.2),
               by nlinarith [u.2.1, u.2.2, hu₀pos, show s₀ < 1 / 2 from hu₀]⟩⟩
          have hσc : Continuous σ := cb.cont_to.comp (Continuous.subtype_mk
            (continuous_const.mul (continuous_const.sub continuous_subtype_val)) _)
          have hσi : Function.Injective σ := fun u₁ u₂ he => Subtype.ext (by
            have he12 : (⟨σ u₁, cb.mem_U _⟩ : cb.U) = ⟨σ u₂, cb.mem_U _⟩ := Subtype.ext he
            have h1 := congr_arg Subtype.val ((cb.left_inv _).symm.trans
              ((congr_arg cb.invFun he12).trans (cb.left_inv _)))
            have := mul_left_cancel₀ hu₀pos.ne' h1; linarith)
          have hjoin : σ ⟨0, by norm_num⟩ = γ ⟨1, by norm_num⟩ := by simpa [σ, s₀] using hu₀eq
          have hdisj := arc_extend_disjoint hInt hBdy hγc hγi h0B hσc hσi hjoin
            ⟨t₀.1, ht₀1, fun t ht htl u hup he => by
              have h1 := congr_arg Subtype.val ((cb.left_inv _).symm.trans
                (show cb.invFun ⟨σ u, cb.mem_U _⟩ = cb.invFun ⟨γ t, ht₀sub t ht⟩ from
                  congr_arg cb.invFun (Subtype.ext he)))
              simp only at h1; nlinarith [(hsign t ht htl).2 hgt, hu₀pos]⟩
          obtain ⟨hcc, hci', hc0, hc1, _⟩ := arcConcat_spec hγc hγi hσc hσi hjoin hdisj
          exact ⟨arcConcat γ σ, hcc, hci', hc0.trans hγ0, by
            rw [hc1]
            have hσ1 : σ ⟨1, by norm_num⟩ = cb.toFun ⟨0, by norm_num⟩ := by
              dsimp only [σ]; congr 1; apply Subtype.ext; dsimp only; ring
            rwa [hσ1]⟩
  obtain ⟨cb₀, hcb₀⟩ := hBdy b hb
  let γ₀ : Icc (0 : ℝ) 1 → Z := fun t =>
    cb₀.toFun ⟨t.1 / 2, ⟨by linarith [t.2.1], by linarith [t.2.2]⟩⟩
  refine step F.card F (Finset.Subset.refl F) rfl γ₀
    (cb₀.cont_to.comp (Continuous.subtype_mk (continuous_subtype_val.div_const 2) _))
    (fun t₁ t₂ he => Subtype.ext (by
      have he12 : (⟨γ₀ t₁, cb₀.mem_U _⟩ : cb₀.U) = ⟨γ₀ t₂, cb₀.mem_U _⟩ := Subtype.ext he
      have := congr_arg Subtype.val ((cb₀.left_inv _).symm.trans
        ((congr_arg cb₀.invFun he12).trans (cb₀.left_inv _)))
      linarith))
    (by simpa [γ₀] using hcb₀)
    (hbdy_notB cb₀ ⟨1 / 2, by norm_num⟩ (by norm_num))
    fun _ h1 h2 => absurd h1 h2

lemma compact_1manifold_arc_unique {Z : Type*} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
    {B : Set Z}
    (hInt : ∀ z ∈ Bᶜ, ∃ c : IntChart1D Z, c.toFun ⟨0, by norm_num⟩ = z)
    (hBdy : ∀ b ∈ B, ∃ c : BdyChart1D Z, c.toFun ⟨0, by norm_num⟩ = b)
    {γ₁ γ₂ : Icc (0 : ℝ) 1 → Z}
    (hc₁ : Continuous γ₁) (hi₁ : Function.Injective γ₁)
    (hc₂ : Continuous γ₂) (hi₂ : Function.Injective γ₂)
    (h0 : γ₁ ⟨0, by norm_num⟩ = γ₂ ⟨0, by norm_num⟩)
    (h0B : γ₁ ⟨0, by norm_num⟩ ∈ B)
    (h1₁ : γ₁ ⟨1, by norm_num⟩ ∈ B) (h1₂ : γ₂ ⟨1, by norm_num⟩ ∈ B) :
    γ₁ ⟨1, by norm_num⟩ = γ₂ ⟨1, by norm_num⟩ := by
  let K : Set ℝ := {t | ∃ ht : t ∈ Icc (0 : ℝ) 1, γ₁ ⟨t, ht⟩ ∈ Set.range γ₂}
  have hKne : K.Nonempty := ⟨0, ⟨le_rfl, zero_le_one⟩, ⟨0, by norm_num⟩, h0.symm⟩
  have hKbdd : BddAbove K := ⟨1, fun _ ⟨ht, _⟩ => ht.2⟩
  let tstar : ℝ := sSup K
  have htstar : tstar ∈ Icc (0 : ℝ) 1 :=
    ⟨le_csSup hKbdd ⟨⟨le_rfl, zero_le_one⟩, ⟨0, by norm_num⟩, h0.symm⟩,
     csSup_le hKne fun _ ⟨ht, _⟩ => ht.2⟩
  have hmem : tstar ∈ K := by
    refine ⟨htstar, ?_⟩
    have hcl : IsClosed (γ₁ ⁻¹' Set.range γ₂) := (isCompact_range hc₂).isClosed.preimage hc₁
    obtain ⟨tn, htnK, htnt⟩ : ∃ tn : ℕ → ℝ, (∀ n, tn n ∈ K) ∧ Tendsto tn atTop (𝓝 tstar) := by
      have hex : ∀ n : ℕ, ∃ t ∈ K, tstar - 1 / ((n : ℝ) + 1) < t := fun n =>
        exists_lt_of_lt_csSup hKne (sub_lt_self _ (by positivity))
      choose tn htn hlt using hex
      exact ⟨tn, htn, tendsto_of_tendsto_of_tendsto_of_le_of_le'
        (by simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
        tendsto_const_nhds (Eventually.of_forall fun n => (hlt n).le)
        (Eventually.of_forall fun n => le_csSup hKbdd (htn n))⟩
    exact hcl.mem_of_tendsto (tendsto_subtype_rng.mpr htnt)
      (Eventually.of_forall fun n => (htnK n).choose_spec)
  obtain ⟨_, sstar, hsstar⟩ := hmem
  by_cases ht1 : tstar = 1
  · have h1eq : γ₂ sstar = γ₁ ⟨1, by norm_num⟩ := by
      rw [hsstar]; congr 1; exact Subtype.ext ht1
    by_cases hs0 : sstar.1 = 0
    · exfalso; apply (show (⟨1, by norm_num⟩ : Icc (0 : ℝ) 1) ≠ ⟨0, by norm_num⟩ by
        intro h; norm_num at h)
      refine hi₁ (h1eq.symm.trans ?_)
      rw [show sstar = ⟨0, by norm_num⟩ from Subtype.ext hs0, h0]
    · by_cases hs1 : sstar.1 = 1
      · rw [← h1eq]; congr 1; exact Subtype.ext hs1
      · exact absurd (h1eq.symm ▸ h1₁) (arc_interior_not_bdy hBdy hc₂ hi₂
          ⟨lt_of_le_of_ne sstar.2.1 (Ne.symm hs0), lt_of_le_of_ne sstar.2.2 hs1⟩)
  · exfalso
    have htlt : tstar < 1 := lt_of_le_of_ne htstar.2 ht1
    have hnhd : Set.range γ₂ ∈ 𝓝 (γ₁ ⟨tstar, htstar⟩) := by
      rw [← hsstar]
      by_cases ht0 : tstar = 0
      · have hs0 : sstar = ⟨0, by norm_num⟩ := hi₂ (by
          rw [hsstar, show (⟨tstar, htstar⟩ : Icc (0 : ℝ) 1) = ⟨0, by norm_num⟩ from
            Subtype.ext ht0, h0])
        rw [hs0]; exact Filter.mem_of_superset (arc_nhds_zero hBdy hc₂ hi₂ (h0 ▸ h0B))
          (image_subset_range _ _)
      · have htpos : 0 < tstar := lt_of_le_of_ne htstar.1 (Ne.symm ht0)
        have hnotB := arc_interior_not_bdy hBdy hc₁ hi₁ (t := ⟨tstar, htstar⟩) ⟨htpos, htlt⟩
        have hs0 : sstar.1 ≠ 0 := fun h => hnotB (by
          rw [← hsstar, show sstar = ⟨0, by norm_num⟩ from Subtype.ext h, ← h0]; exact h0B)
        have hs1 : sstar.1 ≠ 1 := fun h => hnotB (by
          rw [← hsstar, show sstar = ⟨1, by norm_num⟩ from Subtype.ext h]; exact h1₂)
        exact Filter.mem_of_superset (arc_nhds_interior hInt hBdy hc₂ hi₂
          ⟨lt_of_le_of_ne sstar.2.1 (Ne.symm hs0), lt_of_le_of_ne sstar.2.2 hs1⟩)
          (image_subset_range _ _)
    obtain ⟨r, hr, hrsub⟩ := Metric.mem_nhds_iff.mp (hc₁.continuousAt.preimage_mem_nhds hnhd)
    let t' : ℝ := tstar + min (r / 2) ((1 - tstar) / 2)
    have ht' : t' ∈ Icc (0 : ℝ) 1 :=
      ⟨by linarith [htstar.1, lt_min (half_pos hr) (half_pos (sub_pos.mpr htlt))],
       by linarith [min_le_right (r / 2) ((1 - tstar) / 2)]⟩
    have ht'gt : tstar < t' := lt_add_of_pos_right _ (lt_min (half_pos hr) (by linarith))
    have hmem' : γ₁ ⟨t', ht'⟩ ∈ Set.range γ₂ := hrsub (by
      change |t' - tstar| < r; rw [abs_of_pos (sub_pos.mpr ht'gt)]
      linarith [min_le_left (r / 2) ((1 - tstar) / 2)])
    exact not_lt_of_ge (le_csSup hKbdd ⟨ht', hmem'⟩) ht'gt

lemma even_card_of_free_invol {α : Type*} (hfin : Finite α) (f : α → α)
    (hinvol : ∀ x, f (f x) = x) (hfree : ∀ x, f x ≠ x) : Even (Nat.card α) := by
  classical
  cases nonempty_fintype α
  rw [Nat.card_eq_fintype_card]
  suffices ∀ (k : ℕ) (s : Finset α), s.card = k → (∀ x ∈ s, f x ∈ s) → Even k from
    this Finset.univ.card Finset.univ rfl fun _ _ => Finset.mem_univ _
  intro k; induction k using Nat.strong_induction_on with
  | h k ih =>
    intro s hk hcl
    by_cases hne : s.Nonempty
    · obtain ⟨x, hx⟩ := hne
      have hfx : f x ∈ s.erase x := Finset.mem_erase.mpr ⟨hfree x, hcl x hx⟩
      let s' := (s.erase x).erase (f x)
      have hc1 : (s.erase x).card = k - 1 := by rw [Finset.card_erase_of_mem hx, hk]
      have hc2 : s'.card = k - 2 := by rw [Finset.card_erase_of_mem hfx, hc1]; omega
      have hk2 : 2 ≤ k := by
        have := Finset.card_pos.mpr ⟨f x, hfx⟩; omega
      have hev := ih (k - 2) (by omega) s' hc2 fun y hy => by
        have hy1 : y ≠ f x := (Finset.mem_erase.mp hy).1
        have hy2 : y ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).1
        have hys : y ∈ s := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy)
        refine Finset.mem_erase.mpr ⟨fun h => hy2 (by rw [← hinvol y, h, hinvol]),
          Finset.mem_erase.mpr ⟨fun h => hy1 (by rw [← hinvol y, h]), hcl y hys⟩⟩
      rw [show k = k - 2 + 2 by omega]; exact hev.add even_two
    · rw [← hk, Finset.not_nonempty_iff_eq_empty.mp hne]; exact Even.zero

lemma compact_1manifold_even_bdy {Z : Type*} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
    (B : Set Z)
    (hInt : ∀ z ∈ Bᶜ, ∃ c : IntChart1D Z, c.toFun ⟨0, by norm_num⟩ = z)
    (hBdy : ∀ b ∈ B, ∃ c : BdyChart1D Z, c.toFun ⟨0, by norm_num⟩ = b) :
    B.Finite ∧ Even (Nat.card B) := by
  have hfin : B.Finite := by
    classical
    let U : Z → Set Z := fun z =>
      if hz : z ∈ B then (hBdy z hz).choose.U else (hInt z hz).choose.U
    have hUo : ∀ z, IsOpen (U z) := fun z => by
      by_cases hz : z ∈ B <;> simp only [U, hz, ↓reduceDIte]
      · exact (hBdy z hz).choose.open_U
      · exact (hInt z hz).choose.open_U
    obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover U hUo fun z _ => mem_iUnion.mpr ⟨z, by
      by_cases hz : z ∈ B <;> simp only [U, hz, ↓reduceDIte]
      · have hm := (hBdy z hz).choose.mem_U ⟨0, by norm_num⟩; rwa [(hBdy z hz).choose_spec] at hm
      · have hm := (hInt z hz).choose.mem_U ⟨0, by norm_num⟩; rwa [(hInt z hz).choose_spec] at hm⟩
    refine (F.finite_toSet.biUnion (t := fun z => U z ∩ B) fun z _ => ?_).subset fun b hb => by
      obtain ⟨z, hzF, hbz⟩ := mem_iUnion₂.mp (hF (mem_univ b))
      exact Set.mem_iUnion₂.mpr ⟨z, hzF, hbz, hb⟩
    by_cases hz : z ∈ B
    · refine (Set.finite_singleton z).subset fun b ⟨hbU, hbB⟩ => ?_
      simp only [U, hz, ↓reduceDIte] at hbU
      let cb := (hBdy z hz).choose
      have h0 : (cb.invFun ⟨b, hbU⟩).1 = 0 := by
        by_contra hne
        obtain ⟨cb', hcb'⟩ := hBdy b hbB
        exact bdyChart1D_pos_not_bdy0 cb cb' _
          (lt_of_le_of_ne (cb.invFun _).2.1 (Ne.symm hne)) (by rw [cb.right_inv]; exact hcb'.symm)
      have := congr_arg cb.toFun (show cb.invFun ⟨b, hbU⟩ = ⟨0, by norm_num⟩ from Subtype.ext h0)
      rw [cb.right_inv, (hBdy z hz).choose_spec] at this; exact this
    · refine Set.finite_empty.subset fun b ⟨hbU, hbB⟩ => ?_
      simp only [U, hz, ↓reduceDIte] at hbU
      let ci := (hInt z hz).choose
      obtain ⟨cb', hcb'⟩ := hBdy b hbB
      exact intChart1D_disjoint_bdy0 ci cb' (ci.invFun ⟨b, hbU⟩)
        (by rw [ci.right_inv]; exact hcb'.symm)
  have hex := fun b : B => compact_1manifold_arc_exists hInt hBdy b.1 b.2
  let pair : B → B := fun b => ⟨(hex b).choose ⟨1, by norm_num⟩, (hex b).choose_spec.2.2.2⟩
  refine ⟨hfin, even_card_of_free_invol hfin.to_subtype pair (fun b => Subtype.ext ?_) fun b h => ?_⟩
  · have h1 := (hex b).choose_spec
    have h2 := (hex (pair b)).choose_spec
    let rev : Icc (0 : ℝ) 1 → Z := fun t => (hex b).choose ⟨1 - t.1, ⟨by linarith [t.2.2], by linarith [t.2.1]⟩⟩
    have hrc : Continuous rev := h1.1.comp (Continuous.subtype_mk
      (continuous_const.sub continuous_subtype_val) _)
    have hri : Function.Injective rev := fun a c he => Subtype.ext (by
      linarith [congr_arg Subtype.val (h1.2.1 he)])
    have hrev0 : rev ⟨0, by norm_num⟩ = (pair b).1 :=
      congr_arg (hex b).choose (Subtype.ext (by norm_num))
    have hrev1 : rev ⟨1, by norm_num⟩ = b.1 :=
      (congr_arg (hex b).choose (Subtype.ext (by norm_num))).trans h1.2.2.1
    have hu1 := compact_1manifold_arc_unique hInt hBdy h2.1 h2.2.1 hrc hri
      (h2.2.2.1.trans hrev0.symm) (by rw [h2.2.2.1]; exact (pair b).2) h2.2.2.2
      (by rw [hrev1]; exact b.2)
    exact hu1.trans hrev1
  · have h1 := (hex b).choose_spec
    have heq : (hex b).choose ⟨1, by norm_num⟩ = (hex b).choose ⟨0, by norm_num⟩ :=
      (congr_arg Subtype.val h).trans h1.2.2.1.symm
    exact one_ne_zero (congr_arg Subtype.val (h1.2.1 heq))
/-! ### Section 5: The Circle `S¹`, Mod-2 Regular Fiber Degree, `GC_0(X)`, and Disproof -/

lemma s1_period_pos : 0 < 2 * Real.pi := by linarith [Real.pi_pos]

lemma s1_coe_eq_iff (x y : ℝ) :
    (x : Real.Angle) = (y : Real.Angle) ↔ ∃ k : ℤ, x - y = (k : ℝ) * (2 * Real.pi) := by
  rw [Real.Angle.angle_eq_iff_two_pi_dvd_sub]
  exact ⟨fun ⟨k, hk⟩ => ⟨k, by linarith⟩, fun ⟨k, hk⟩ => ⟨k, by linarith⟩⟩

lemma s1_coe_injOn (a : ℝ) : InjOn (fun t : ℝ => (t : Real.Angle)) (Ioo (a - 1) (a + 1)) := by
  intro x hx y hy hxy
  obtain ⟨k, hk⟩ := (s1_coe_eq_iff x y).mp hxy
  have hpi : 2 ≤ Real.pi := Real.two_le_pi
  have habs : |(k : ℝ)| * (2 * Real.pi) < 2 := by
    rw [← abs_of_pos s1_period_pos, ← abs_mul, ← hk, abs_lt]
    exact ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
  have hk1 : |(k : ℝ)| < 1 := by nlinarith
  have hk0 : k = 0 := by
    have : |k| < 1 := by exact_mod_cast hk1
    have h1 := abs_lt.mp this; omega
  simp [hk0] at hk; linarith

lemma s1_isOpenMap_coe : IsOpenMap (fun t : ℝ => (t : Real.Angle)) :=
  QuotientAddGroup.isOpenMap_coe

noncomputable def s1Chart (a : ℝ) : OpenPartialHomeomorph Real.Angle (Fin 1 → ℝ) := by
  let S : Set Real.Angle := (fun t : ℝ => (t : Real.Angle)) '' Ioo (a - 1) (a + 1)
  let T : Set (Fin 1 → ℝ) := {v | v 0 ∈ Ioo (a - 1) (a + 1)}
  classical
  refine
    { toFun := fun x => if hx : x ∈ S then fun _ => hx.choose else fun _ => a
      invFun := fun v => (v 0 : Real.Angle)
      source := S
      target := T
      map_source' := fun x hx => by simp only [T, mem_ofPred_eq, dif_pos hx]; exact hx.choose_spec.1
      map_target' := fun v hv => ⟨v 0, hv, rfl⟩
      left_inv' := fun x hx => by simp only [dif_pos hx]; exact hx.choose_spec.2
      right_inv' := fun v hv => by
        have hx : (v 0 : Real.Angle) ∈ S := ⟨v 0, hv, rfl⟩
        ext i; rw [Subsingleton.elim i 0]; simp only [dif_pos hx]
        exact s1_coe_injOn a hx.choose_spec.1 hv hx.choose_spec.2
      open_source := s1_isOpenMap_coe _ isOpen_Ioo
      open_target := isOpen_Ioo.preimage (continuous_apply 0)
      continuousOn_toFun := by
        rw [continuousOn_open_iff (s1_isOpenMap_coe _ isOpen_Ioo)]
        intro O hO
        have heq : S ∩ (fun x => if hx : x ∈ S then fun _ : Fin 1 => hx.choose else fun _ => a) ⁻¹' O =
            (fun t : ℝ => (t : Real.Angle)) ''
              (Ioo (a - 1) (a + 1) ∩ (fun t : ℝ => (fun _ : Fin 1 => t)) ⁻¹' O) := by
          ext x; constructor
          · rintro ⟨hx, hO'⟩
            simp only [mem_preimage, dif_pos hx] at hO'
            exact ⟨hx.choose, ⟨hx.choose_spec.1, hO'⟩, hx.choose_spec.2⟩
          · rintro ⟨t, ⟨ht, htO⟩, rfl⟩
            have hx : (t : Real.Angle) ∈ S := ⟨t, ht, rfl⟩
            refine ⟨hx, ?_⟩
            simp only [mem_preimage, dif_pos hx]
            rwa [s1_coe_injOn a hx.choose_spec.1 ht hx.choose_spec.2]
        rw [heq]; exact s1_isOpenMap_coe _
          (isOpen_Ioo.inter (hO.preimage (continuous_pi fun _ => continuous_id)))
      continuousOn_invFun := (Real.Angle.continuous_coe.comp (continuous_apply 0)).continuousOn }

lemma s1Chart_compat (a b : ℝ) :
    ContDiffOn ℝ ⊤ ((s1Chart b) ∘ (s1Chart a).symm)
      ((s1Chart a).target ∩ (s1Chart a).symm ⁻¹' (s1Chart b).source) := by
  let D := (s1Chart a).target ∩ (s1Chart a).symm ⁻¹' (s1Chart b).source
  have hDo : IsOpen D := (s1Chart a).symm.isOpen_inter_preimage (s1Chart b).open_source
  intro v hv
  have h1 : (((s1Chart b) ((s1Chart a).symm v)) 0 : Real.Angle) = (v 0 : Real.Angle) :=
    (s1Chart b).left_inv hv.2
  obtain ⟨k, hk⟩ := (s1_coe_eq_iff _ _).mp h1
  let g : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun w _ => w 0 + (k : ℝ) * (2 * Real.pi)
  have hg : ContDiff ℝ ⊤ g := contDiff_pi.mpr fun _ => (contDiff_apply ℝ ℝ 0).add contDiff_const
  let U : Set (Fin 1 → ℝ) := D ∩ {w | w 0 + (k : ℝ) * (2 * Real.pi) ∈ Ioo (b - 1) (b + 1)}
  have hUo : IsOpen U := hDo.inter (isOpen_Ioo.preimage ((continuous_apply 0).add continuous_const))
  have hvU : v ∈ U := by
    refine ⟨hv, ?_⟩
    have hvb : ((s1Chart b) ((s1Chart a).symm v)) 0 ∈ Ioo (b - 1) (b + 1) :=
      (s1Chart b).map_source hv.2
    show v 0 + (k : ℝ) * (2 * Real.pi) ∈ Ioo (b - 1) (b + 1)
    rwa [show v 0 + (k : ℝ) * (2 * Real.pi) = ((s1Chart b) ((s1Chart a).symm v)) 0 by linarith]
  refine (hg.contDiffAt.congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [hUo.mem_nhds hvU] with w ⟨_, hw⟩
  have hgw : g w ∈ (s1Chart b).target := hw
  have hsym : (s1Chart b).symm (g w) = (s1Chart a).symm w := by
    change ((w 0 + (k : ℝ) * (2 * Real.pi) : ℝ) : Real.Angle) = (w 0 : Real.Angle)
    exact (s1_coe_eq_iff _ _).mpr ⟨k, by ring⟩
  exact (congr_arg (s1Chart b) hsym.symm).trans ((s1Chart b).right_inv hgw)

lemma secondCountable_s1 : SecondCountableTopology Real.Angle := by
  let B := TopologicalSpace.countableBasis ℝ
  have hbas : TopologicalSpace.IsTopologicalBasis
      ((fun s => (fun t : ℝ => (t : Real.Angle)) '' s) '' B) :=
    TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
  · exact hbas.secondCountableTopology ((TopologicalSpace.countable_countableBasis ℝ).image _)
  · rintro _ ⟨s, hs, rfl⟩
    exact s1_isOpenMap_coe s (TopologicalSpace.isOpen_of_mem_countableBasis hs)
  · intro x U hx hU
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
    obtain ⟨s, hsB, hts, hsU⟩ := (TopologicalSpace.isBasis_countableBasis ℝ).exists_subset_of_mem_open
      hx (hU.preimage Real.Angle.continuous_coe)
    exact ⟨_, ⟨s, hsB, rfl⟩, ⟨t, hts, rfl⟩, image_subset_iff.mpr hsU⟩

noncomputable def S1Man : SmoothManifold where
  dim := 1
  Carrier := Real.Angle
  top := inferInstance
  hausdorff := inferInstance
  secondCountable := secondCountable_s1
  atlas := Set.range s1Chart
  cover x := by
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective x
    exact ⟨s1Chart a, ⟨a, rfl⟩, a, ⟨by linarith, by linarith⟩, rfl⟩
  compat := by rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩; exact ⟨s1Chart_compat a b, s1Chart_compat b a⟩

noncomputable def rotMan (φ : Real.Angle) : ManifoldSmoothMap S1Man S1Man where
  toFun := fun x : Real.Angle => x + φ
  continuous_toFun := @continuous_add_const Real.Angle _ _ _ φ
  smooth_in_charts := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    obtain ⟨c, rfl⟩ := QuotientAddGroup.mk_surjective φ
    let D := (s1Chart a).target ∩ (s1Chart a).symm ⁻¹' ((fun x : Real.Angle => x + (c : Real.Angle)) ⁻¹' (s1Chart b).source)
    have hDo : IsOpen D := (s1Chart a).symm.isOpen_inter_preimage
      ((s1Chart b).open_source.preimage (@continuous_add_const Real.Angle _ _ _ _))
    intro v hv
    have h1 : (((s1Chart b) ((v (0 : Fin 1) : Real.Angle) + (c : Real.Angle))) (0 : Fin 1) : Real.Angle) =
        ((v (0 : Fin 1) + c : ℝ) : Real.Angle) := by
      have hl := (s1Chart b).left_inv hv.2
      change (((s1Chart b) ((v (0 : Fin 1) : Real.Angle) + (c : Real.Angle))) (0 : Fin 1) : Real.Angle) = (v (0 : Fin 1) : Real.Angle) + (c : Real.Angle) at hl
      exact hl.trans (Real.Angle.coe_add _ _).symm
    obtain ⟨k, hk⟩ := (s1_coe_eq_iff _ _).mp h1
    let g : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun w _ => w 0 + c + (k : ℝ) * (2 * Real.pi)
    have hg : ContDiff ℝ ⊤ g := contDiff_pi.mpr fun _ =>
      ((contDiff_apply ℝ ℝ 0).add contDiff_const).add contDiff_const
    let U := D ∩ {w | w 0 + c + (k : ℝ) * (2 * Real.pi) ∈ Ioo (b - 1) (b + 1)}
    have hUo : IsOpen U := hDo.inter
      (isOpen_Ioo.preimage (((continuous_apply 0).add continuous_const).add continuous_const))
    have hvU : v ∈ U := ⟨hv, by
      have hvb : ((s1Chart b) ((v (0 : Fin 1) : Real.Angle) + (c : Real.Angle))) (0 : Fin 1) ∈ Ioo (b - 1) (b + 1) :=
        (s1Chart b).map_source hv.2
      show v (0 : Fin 1) + c + (k : ℝ) * (2 * Real.pi) ∈ Ioo (b - 1) (b + 1)
      rwa [show v (0 : Fin 1) + c + (k : ℝ) * (2 * Real.pi) =
        ((s1Chart b) ((v (0 : Fin 1) : Real.Angle) + (c : Real.Angle))) (0 : Fin 1) by linarith]⟩
    refine (hg.contDiffAt.congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [hUo.mem_nhds hvU] with w ⟨_, hw⟩
    have hgw : g w ∈ (s1Chart b).target := hw
    have hsym : (s1Chart b).symm (g w) = (w 0 : Real.Angle) + (c : Real.Angle) := by
      rw [← Real.Angle.coe_add]
      exact (s1_coe_eq_iff _ _).mpr ⟨k, by ring⟩
    exact (congr_arg (s1Chart b) hsym.symm).trans ((s1Chart b).right_inv hgw)

noncomputable def s1CornerChart (a : ℝ) : OpenPartialHomeomorph Real.Angle (Quadrant 1) :=
  let sh : OpenPartialHomeomorph (Fin 1 → ℝ) (Quadrant 1) :=
    { toFun := fun v => ⟨fun _ => max 0 (v 0 - a + 2), fun _ => le_max_left _ _⟩
      invFun := fun u => fun _ => u.1 0 + a - 2
      source := {v | v 0 ∈ Ioo (a - 1) (a + 1)}
      target := {u | u.1 0 ∈ Ioo 1 3}
      map_source' := fun v hv => by
        change max 0 (v 0 - a + 2) ∈ Ioo 1 3
        rw [max_eq_right (by linarith [hv.1])]
        exact ⟨by linarith [hv.1], by linarith [hv.2]⟩
      map_target' := fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩
      left_inv' := fun v hv => by
        ext i; rw [Subsingleton.elim i 0]
        change max 0 (v 0 - a + 2) + a - 2 = v 0
        rw [max_eq_right (by linarith [hv.1])]; ring
      right_inv' := fun u hu => Subtype.ext (by
        ext i; rw [Subsingleton.elim i 0]
        change max 0 (u.1 0 + a - 2 - a + 2) = u.1 0
        have : u.1 0 + a - 2 - a + 2 = u.1 0 := by ring
        rw [this, max_eq_right (by linarith [hu.1])])
      open_source := isOpen_Ioo.preimage (continuous_apply 0)
      open_target := isOpen_Ioo.preimage ((continuous_apply 0).comp continuous_subtype_val)
      continuousOn_toFun := (Continuous.subtype_mk (continuous_pi fun _ =>
        continuous_const.max (((continuous_apply 0).sub continuous_const).add continuous_const))
        _).continuousOn
      continuousOn_invFun := (continuous_pi fun _ =>
        (((continuous_apply 0).comp continuous_subtype_val).add continuous_const).sub
          continuous_const).continuousOn }
  (s1Chart a).trans sh

lemma s1CornerChart_target (a : ℝ) :
    (s1CornerChart a).target = {u : Quadrant 1 | u.1 0 ∈ Ioo 1 3} := by
  ext u; simp only [s1CornerChart, OpenPartialHomeomorph.trans_target, mem_inter_iff,
    mem_preimage]
  exact ⟨fun h => h.1, fun hu => ⟨hu, by change u.1 0 + a - 2 ∈ Ioo (a - 1) (a + 1); constructor <;> linarith [hu.1, hu.2]⟩⟩

lemma s1CornerChart_symm (a : ℝ) (u : Quadrant 1) :
    (s1CornerChart a).symm u = ((u.1 0 + a - 2 : ℝ) : Real.Angle) := rfl

noncomputable def S1Corner : CornerManifold 1 where
  Carrier := Real.Angle
  top := inferInstance
  hausdorff := inferInstance
  secondCountable := secondCountable_s1
  atlas := Set.range s1CornerChart
  cover x := by
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective x
    refine ⟨s1CornerChart a, ⟨a, rfl⟩, ?_⟩
    exact ⟨⟨a, ⟨by linarith, by linarith⟩, rfl⟩, by
      have hx : (a : Real.Angle) ∈ (s1Chart a).source := ⟨a, ⟨by linarith, by linarith⟩, rfl⟩
      exact (s1Chart a).map_source hx⟩
  compat := by
    have hdir : ∀ a b : ℝ, @CornerTransitionSmooth 1 1 Real.Angle Real.Angle _ _ (s1CornerChart a) (s1CornerChart b) id := by
      intro a b
      let sh1 : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun w _ => w 0 + a - 2
      let sh2 : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun w _ => w 0 - b + 2
      let g : (Fin 1 → ℝ) → (Fin 1 → ℝ) := sh2 ∘ (s1Chart b) ∘ (s1Chart a).symm ∘ sh1
      let D := (s1CornerChart a).target ∩ (s1CornerChart a).symm ⁻¹' (s1CornerChart b).source
      let W : Set (Fin 1 → ℝ) := sh1 ⁻¹' ((s1Chart a).target ∩ (s1Chart a).symm ⁻¹' (s1Chart b).source)
      have hsh1 : ContDiff ℝ ⊤ sh1 := contDiff_pi.mpr fun _ =>
        ((contDiff_apply ℝ ℝ 0).add contDiff_const).sub contDiff_const
      have hsh2 : ContDiff ℝ ⊤ sh2 := contDiff_pi.mpr fun _ =>
        ((contDiff_apply ℝ ℝ 0).sub contDiff_const).add contDiff_const
      have hWo : IsOpen W := ((s1Chart a).symm.isOpen_inter_preimage
        (s1Chart b).open_source).preimage hsh1.continuous
      have hsub : Subtype.val '' D ⊆ W := by
        rintro _ ⟨u, ⟨huT, huS⟩, rfl⟩
        rw [s1CornerChart_target] at huT
        exact ⟨⟨by linarith [huT.1], by linarith [huT.2]⟩, huS.1⟩
      have hgW : ContDiffOn ℝ ⊤ g W := hsh2.comp_contDiffOn
        ((s1Chart_compat a b).comp hsh1.contDiffOn fun _ h => h)
      refine ⟨g, fun x hx => ⟨W, g, hWo, hsub hx, hgW, fun _ _ => rfl⟩, fun u hu => ?_⟩
      ext i; rw [Subsingleton.elim i 0]
      have hb1 : ((s1Chart b) ((s1CornerChart a).symm u)) 0 ∈ Ioo (b - 1) (b + 1) :=
        (s1Chart b).map_source hu.2.1
      change ((s1Chart b) ((s1CornerChart a).symm u)) 0 - b + 2 =
        max 0 (((s1Chart b) ((s1CornerChart a).symm u)) 0 - b + 2)
      exact (max_eq_right (by linarith [hb1.1])).symm
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩; exact ⟨hdir a b, hdir b a⟩

lemma compactSpace_s1 : CompactSpace Real.Angle :=
  ⟨by
    have hcov : (univ : Set Real.Angle) = (fun t : ℝ => (t : Real.Angle)) '' Icc 0 (2 * Real.pi) := by
      ext x; refine ⟨fun _ => ?_, fun _ => trivial⟩
      obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
      let k : ℤ := ⌊t / (2 * Real.pi)⌋
      refine ⟨t - (k : ℝ) * (2 * Real.pi), ⟨?_, ?_⟩,
        (s1_coe_eq_iff _ _).mpr ⟨-k, by push_cast; ring⟩⟩
      · have hfl := (le_div_iff₀ s1_period_pos).mp (Int.floor_le (t / (2 * Real.pi))); change (k : ℝ) * (2 * Real.pi) ≤ t at hfl; linarith
      · have hfl := (div_lt_iff₀ s1_period_pos).mp (Int.lt_floor_add_one (t / (2 * Real.pi))); change t < ((k : ℝ) + 1) * (2 * Real.pi) at hfl; linarith
    rw [hcov]; exact isCompact_Icc.image Real.Angle.continuous_coe⟩

lemma connectedSpace_s1 : ConnectedSpace Real.Angle :=
  QuotientAddGroup.mk_surjective.connectedSpace Real.Angle.continuous_coe

lemma isSmoothFromCorner_s1_id : IsSmoothFromCorner S1Corner S1Man id :=
  ⟨continuous_id, by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    let sh1 : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun w _ => w 0 + a - 2
    have hsh1 : ContDiff ℝ ⊤ sh1 := contDiff_pi.mpr fun _ =>
      ((contDiff_apply ℝ ℝ 0).add contDiff_const).sub contDiff_const
    let W := sh1 ⁻¹' ((s1Chart a).target ∩ (s1Chart a).symm ⁻¹' (s1Chart b).source)
    have hWo : IsOpen W := ((s1Chart a).symm.isOpen_inter_preimage
      (s1Chart b).open_source).preimage hsh1.continuous
    let g := (s1Chart b) ∘ (s1Chart a).symm ∘ sh1
    have hg : ContDiffOn ℝ ⊤ g W := (s1Chart_compat a b).comp hsh1.contDiffOn fun _ h => h
    refine ⟨g, fun x ⟨u, hu, he⟩ => ⟨W, g, hWo, ?_, hg, fun _ _ => rfl⟩, fun _ _ => rfl⟩
    subst he; have huT := (s1CornerChart_target a).subset hu.1
    exact ⟨⟨by linarith [huT.1], by linarith [huT.2]⟩, hu.2⟩⟩

lemma isCornerSmoothMap_s1_rot (φ : Real.Angle) :
    IsCornerSmoothMap S1Corner S1Corner (fun x : Real.Angle => x + φ) :=
  ⟨continuous_add_const φ, by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    let sh1 : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun w _ => w 0 + a - 2
    let sh2 : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun w _ => w 0 - b + 2
    have hsh1 : ContDiff ℝ ⊤ sh1 := contDiff_pi.mpr fun _ =>
      ((contDiff_apply ℝ ℝ 0).add contDiff_const).sub contDiff_const
    have hsh2 : ContDiff ℝ ⊤ sh2 := contDiff_pi.mpr fun _ =>
      ((contDiff_apply ℝ ℝ 0).sub contDiff_const).add contDiff_const
    let R := (rotMan φ).smooth_in_charts (s1Chart a) ⟨a, rfl⟩ (s1Chart b) ⟨b, rfl⟩
    let W := sh1 ⁻¹' ((s1Chart a).target ∩
      (s1Chart a).symm ⁻¹' ((· + φ) ⁻¹' (s1Chart b).source))
    have hWo : IsOpen W := ((s1Chart a).symm.isOpen_inter_preimage
      ((s1Chart b).open_source.preimage (@continuous_add_const Real.Angle _ _ _ φ))).preimage hsh1.continuous
    let g := sh2 ∘ (s1Chart b) ∘ (fun x : Real.Angle => x + φ) ∘ (s1Chart a).symm ∘ sh1
    have hg : ContDiffOn ℝ ⊤ g W := hsh2.comp_contDiffOn (R.comp hsh1.contDiffOn (fun _ h => h))
    refine ⟨g, fun x ⟨u, hu, he⟩ => ⟨W, g, hWo, ?_, hg, fun _ _ => rfl⟩, fun u hu => ?_⟩
    · subst he; have huT := (s1CornerChart_target a).subset hu.1
      exact ⟨⟨by linarith [huT.1], by linarith [huT.2]⟩, hu.2.1⟩
    · ext i; rw [Subsingleton.elim i 0]
      have hb1 : ((s1Chart b) ((s1CornerChart a).symm u + φ)) 0 ∈ Ioo (b - 1) (b + 1) :=
        (s1Chart b).map_source hu.2.1
      change ((s1Chart b) ((s1CornerChart a).symm u + φ)) 0 - b + 2 =
        max 0 (((s1Chart b) ((s1CornerChart a).symm u + φ)) 0 - b + 2)
      exact (max_eq_right (by linarith [hb1.1])).symm⟩

noncomputable def rotCorner (φ : Real.Angle) : CornerDiffeo S1Corner S1Corner where
  toFun := fun x : Real.Angle => x + φ
  invFun := fun x : Real.Angle => x + (-φ)
  left_inv := fun x : Real.Angle => add_neg_cancel_right x φ
  right_inv := fun x : Real.Angle => neg_add_cancel_right x φ
  smooth_to := isCornerSmoothMap_s1_rot φ
  smooth_inv := isCornerSmoothMap_s1_rot (-φ)

lemma isEmpty_bdyS1 : IsEmpty (BdyCarrier S1Corner) :=
  ⟨fun w => Quotient.inductionOn w (fun t => by
    obtain ⟨a, ha⟩ := t.2.1
    have hmem : t.1.2.1 t.1.1 ∈ (s1CornerChart a).target := ha ▸ t.1.2.1.map_source t.2.2.1
    rw [s1CornerChart_target] at hmem
    have h0 : (t.1.2.1 t.1.1).1 (0 : Fin 1) = 0 := by rw [← Fin.eq_zero t.1.2.2]; exact t.2.2.2
    linarith [hmem.1]) w⟩

noncomputable def idS1Gen : ChainGen 1 S1Man where
  dom := S1Corner
  compact_dom := compactSpace_s1
  connected_dom := connectedSpace_s1
  map := id
  smooth_map := isSmoothFromCorner_s1_id

noncomputable def fundS1 : GC stdBdyFree 1 S1Man := classOf stdBdyFree idS1Gen

noncomputable def diagGen : ChainGen 1 (smoothProd S1Man S1Man) where
  dom := S1Corner
  compact_dom := compactSpace_s1
  connected_dom := connectedSpace_s1
  map x := (x, x)
  smooth_map := isSmoothFromCorner_pair isSmoothFromCorner_s1_id isSmoothFromCorner_s1_id

noncomputable def diagClass : GC stdBdyFree 1 (smoothProd S1Man S1Man) :=
  classOf stdBdyFree diagGen

lemma stdBdy_diagClass : stdBdy 0 (smoothProd S1Man S1Man) diagClass = 0 := by
  change Submodule.Quotient.mk (stdBdyFree 0 _ (singleGen diagGen)) = 0
  rw [stdBdyFree_single, stdBdyGen]
  have := isEmpty_bdyS1
  have hK1 : CompactSpace S1Corner.Carrier := compactSpace_s1
  have hKb : CompactSpace (bdyManifold S1Corner).Carrier := @compactSpace_bdy 0 S1Corner hK1
  have : IsEmpty (bdyManifold S1Corner).Carrier := isEmpty_bdyS1
  have hKb' : CompactSpace (bdyManifold diagGen.dom).Carrier := hKb
  have hE' : IsEmpty (bdyManifold diagGen.dom).Carrier := isEmpty_bdyS1
  have hemp : @compSum 0 (smoothProd S1Man S1Man) (bdyManifold diagGen.dom) hKb'
      (diagGen.map ∘ bdyProj diagGen.dom)
      (isSmoothFromCorner_precomp diagGen.smooth_map (isCornerSmoothMap_bdyProj diagGen.dom)) = 0 :=
    @compSum_empty 0 (smoothProd S1Man S1Man) (bdyManifold diagGen.dom) hKb' hE' _ _
  exact (congr_arg Submodule.Quotient.mk hemp).trans (Submodule.Quotient.mk_zero _)

lemma diagClass_rot_inv (φ : Real.Angle) :
    stdPush 1 (stdProducts.mapProd (rotMan φ) (rotMan φ)) diagClass = diagClass := by
  refine (congr_arg Submodule.Quotient.mk
    (pushFree_single (stdProducts.mapProd (rotMan φ) (rotMan φ)) diagGen)).trans ?_
  exact congr_arg Submodule.Quotient.mk (congr_arg (Finsupp.single · (1 : ZMod 2))
    (Quot.sound ⟨rotCorner φ, fun _ => rfl⟩))

lemma fst_diagClass : stdPush 1 (stdProducts.fst S1Man S1Man) diagClass = fundS1 := by
  exact congr_arg Submodule.Quotient.mk (pushFree_single (stdProducts.fst S1Man S1Man) diagGen)

/-! #### Mod-2 regular-fiber functional on `FreeGC 1 S1Man` and `fundS1 ∉ im ∂` -/

noncomputable def fiberMod2 (y : Real.Angle) : FreeGC 1 S1Man →ₗ[ZMod 2] ZMod 2 :=
  Finsupp.linearCombination (ZMod 2) <| Quot.lift
    (fun s : ChainGen 1 S1Man => (Nat.card {p : s.dom.Carrier // s.map p = y} : ZMod 2))
    (fun s₁ s₂ ⟨e, he⟩ => congr_arg (Nat.cast : ℕ → ZMod 2) <| Nat.card_congr
      { toFun := fun p => ⟨e.toFun p.1, (he p.1).trans p.2⟩
        invFun := fun q => ⟨e.invFun q.1, by rw [← he (e.invFun q.1), e.right_inv]; exact q.2⟩
        left_inv := fun p => Subtype.ext (e.left_inv p.1)
        right_inv := fun q => Subtype.ext (e.right_inv q.1) })

lemma fiberMod2_idS1 (y : Real.Angle) : fiberMod2 y (singleGen idS1Gen) = 1 := by
  unfold fiberMod2 singleGen; rw [Finsupp.linearCombination_single, one_smul]
  change (Nat.card {p : Real.Angle // p = y} : ZMod 2) = 1
  simp

lemma fiberMod2_triv (y : Real.Angle) {t : FreeGC 1 S1Man} (ht : t ∈ TrivSub 1 S1Man) :
    fiberMod2 y t = 0 := by
  refine Submodule.span_induction ?_ (by simp)
    (fun _ _ _ _ h₁ h₂ => by simp [map_add, h₁, h₂])
    (fun r _ _ hx => by simp [map_smul, hx]) ht
  rintro _ ⟨s, ρ, hfree, hinvol, hmap, rfl⟩
  unfold fiberMod2 singleGen; rw [Finsupp.linearCombination_single, one_smul]
  change (Nat.card {p : s.dom.Carrier // s.map p = y} : ZMod 2) = 0
  by_cases hfin : Finite {p : s.dom.Carrier // s.map p = y}
  · obtain ⟨m, hm⟩ := even_card_of_free_invol hfin
      (fun p => ⟨ρ.toFun p.1, (hmap p.1).trans p.2⟩)
      (fun p => Subtype.ext (hinvol p.1))
      (fun p h => hfree p.1 (congr_arg Subtype.val h))
    rw [hm, ← two_mul, Nat.cast_mul, show ((2 : ℕ) : ZMod 2) = 0 from rfl, zero_mul]
  · have : Infinite {p : s.dom.Carrier // s.map p = y} := not_finite_iff_infinite.mp hfin
    simp [Nat.card_eq_zero_of_infinite]

lemma discrete_corner0 (N : CornerManifold 0) : DiscreteTopology N.Carrier := by
  rw [discreteTopology_iff_isOpen_singleton]; intro p
  obtain ⟨φ, _, hp⟩ := N.cover p
  have hset : ({p} : Set N.Carrier) = φ.source := by
    ext q; refine ⟨fun h => (mem_singleton_iff.mp h).symm ▸ hp, fun hq => mem_singleton_iff.mpr ?_⟩
    have hqp : φ q = φ p := Subtype.ext (funext fun i => Fin.elim0 i)
    exact (φ.left_inv hq).symm.trans ((congr_arg φ.symm hqp).trans (φ.left_inv hp))
  exact hset.symm ▸ φ.open_source

lemma countable_corner0 (N : CornerManifold 0) : Countable N.Carrier := by
  have := discrete_corner0 N
  have := N.secondCountable
  let B := TopologicalSpace.countableBasis N.Carrier
  have hB := TopologicalSpace.isBasis_countableBasis N.Carrier
  have hch : ∀ p : N.Carrier, ∃ b ∈ B, p ∈ b ∧ b ⊆ ({p} : Set N.Carrier) := fun p =>
    hB.exists_subset_of_mem_open (mem_singleton p) (isOpen_discrete _)
  have : Countable B := (TopologicalSpace.countable_countableBasis N.Carrier).to_subtype
  exact Function.Injective.countable (f := fun p : N.Carrier => (⟨(hch p).choose, (hch p).choose_spec.1⟩ : B))
    fun p₁ p₂ he => mem_singleton_iff.mp
      ((hch p₂).choose_spec.2.2 (by have h1 := (hch p₁).choose_spec.2.1; rwa [show (hch p₁).choose = (hch p₂).choose from congr_arg Subtype.val he] at h1))

lemma hasSmallImage_deg1_countable {d : FreeGC 1 S1Man}
    (hd : d ∈ Submodule.span (ZMod 2) {e : FreeGC 1 S1Man | IsDegenerateChain stdBdyFree e}) :
    ∃ C : Set Real.Angle, C.Countable ∧ ∀ y ∉ C, fiberMod2 y d = 0 := by
  have hsm : HasSmallImage d := Submodule.span_induction (fun _ h => h.1) hasSmallImage_zero
    (fun _ _ _ _ => hasSmallImage_add) (fun r _ _ => hasSmallImage_smul r) hd
  rcases hsm with rfl | ⟨j, N, g, hj, _, hcov⟩
  · exact ⟨∅, Set.countable_empty, fun _ _ => by simp⟩
  · have hj0 : j = 0 := by omega
    subst hj0
    have := countable_corner0 N
    refine ⟨Set.range g, Set.countable_range g, fun y hy => ?_⟩
    conv_lhs => rw [← Finsupp.sum_single d]
    simp only [Finsupp.sum, map_sum]
    refine Finset.sum_eq_zero fun a ha => ?_
    rw [show Finsupp.single a (d a) = d a • Finsupp.single a 1 from by simp, map_smul]
    obtain ⟨s, rfl⟩ := Quot.exists_rep a
    have h0 : fiberMod2 y (singleGen s) = 0 := by
      unfold fiberMod2 singleGen; rw [Finsupp.linearCombination_single, one_smul]
      change (Nat.card {p : s.dom.Carrier // s.map p = y} : ZMod 2) = 0
      have : IsEmpty {p : s.dom.Carrier // s.map p = y} :=
        ⟨fun p => hy (hcov _ ha s rfl ⟨p.1, p.2⟩)⟩
      simp
    rw [show Finsupp.single (Quot.mk ChainGenIso s) (1 : ZMod 2) = singleGen s from rfl,
      h0, smul_zero]

def IsRegVal2 (s : ChainGen 2 S1Man) (y : Real.Angle) : Prop :=
  ∀ p : s.dom.Carrier, s.map p = y →
    ∃ φ ∈ s.dom.atlas, p ∈ φ.source ∧ ∃ a : ℝ, y ∈ (s1Chart a).source ∧
      ∃ (W : Set (Fin 2 → ℝ)) (g : (Fin 2 → ℝ) → ℝ),
        IsOpen W ∧ (φ p).1 ∈ W ∧ ContDiffOn ℝ ⊤ g W ∧
        (∀ u : Quadrant 2, u ∈ φ.target → u.1 ∈ W →
          s.map (φ.symm u) ∈ (s1Chart a).source →
          g u.1 = (s1Chart a (s.map (φ.symm u))) 0) ∧
        fderiv ℝ g (φ p).1 ≠ 0 ∧
        ¬ ((φ p).1 0 = 0 ∧ (φ p).1 1 = 0) ∧
        (∀ i : Fin 2, (φ p).1 i = 0 → fderiv ℝ g (φ p).1 (Pi.single (1 - i) 1) ≠ 0)

lemma not_isRegVal2_null (s : ChainGen 2 S1Man) :
    MeasureTheory.volume {θ : ℝ | ¬ IsRegVal2 s (θ : Real.Angle)} = 0 := by
  have hloc : ∀ p : s.dom.Carrier, ∃ (Vp : Set s.dom.Carrier) (Bp : Set Real.Angle),
      IsOpen Vp ∧ p ∈ Vp ∧
      MeasureTheory.volume ((fun θ : ℝ => (θ : Real.Angle)) ⁻¹' Bp) = 0 ∧
      ∀ q ∈ Vp, s.map q ∉ Bp →
        ∃ φ ∈ s.dom.atlas, q ∈ φ.source ∧ ∃ a : ℝ, s.map q ∈ (s1Chart a).source ∧
          ∃ (W : Set (Fin 2 → ℝ)) (g : (Fin 2 → ℝ) → ℝ),
            IsOpen W ∧ (φ q).1 ∈ W ∧ ContDiffOn ℝ ⊤ g W ∧
            (∀ u : Quadrant 2, u ∈ φ.target → u.1 ∈ W →
              s.map (φ.symm u) ∈ (s1Chart a).source →
              g u.1 = (s1Chart a (s.map (φ.symm u))) 0) ∧
            fderiv ℝ g (φ q).1 ≠ 0 ∧
            ¬ ((φ q).1 0 = 0 ∧ (φ q).1 1 = 0) ∧
            (∀ i : Fin 2, (φ q).1 i = 0 → fderiv ℝ g (φ q).1 (Pi.single (1 - i) 1) ≠ 0) := by
    intro p
    obtain ⟨φ, hφ, hp⟩ := s.dom.cover p

    obtain ⟨a₀, ha₀⟩ := QuotientAddGroup.mk_surjective (s.map p)
    have hpa₀ : s.map p ∈ (s1Chart a₀).source := ⟨a₀, ⟨by linarith, by linarith⟩, ha₀⟩
    obtain ⟨f₀, hf₀sm, hf₀eq⟩ := s.smooth_map.2 φ hφ (s1Chart a₀) ⟨a₀, rfl⟩
    have hmemD : φ p ∈ φ.target ∩ φ.symm ⁻¹' (s.map ⁻¹' (s1Chart a₀).source) :=
      ⟨φ.map_source hp, show s.map (φ.symm (φ p)) ∈ (s1Chart a₀).source by rwa [φ.left_inv hp]⟩
    obtain ⟨W, G, hWo, hxpW, hGcd, hGeq⟩ := hf₀sm (φ p).1 ⟨φ p, hmemD, rfl⟩
    let g : (Fin 2 → ℝ) → ℝ := fun z => G z (0 : Fin 1)
    have hgcd : ContDiffOn ℝ ⊤ g W := (contDiff_apply ℝ ℝ 0).comp_contDiffOn hGcd
    have hgval : ∀ u : Quadrant 2, u ∈ φ.target → u.1 ∈ W →
        s.map (φ.symm u) ∈ (s1Chart a₀).source →
        g u.1 = (s1Chart a₀ (s.map (φ.symm u))) 0 := fun u huT huW huS => by
      have h1 := hGeq u.1 ⟨⟨u, ⟨huT, huS⟩, rfl⟩, huW⟩
      have h2 := hf₀eq u ⟨huT, huS⟩
      exact congr_fun (h1.symm.trans h2) (0 : Fin 1)
    let Vp : Set s.dom.Carrier :=
      (φ.source ∩ s.map ⁻¹' (s1Chart a₀).source) ∩ φ ⁻¹' {u : Quadrant 2 | u.1 ∈ W}
    have hVpo : IsOpen Vp := by
      have h1 : IsOpen (φ.source ∩ φ ⁻¹' {u : Quadrant 2 | u.1 ∈ W}) :=
        φ.isOpen_inter_preimage (hWo.preimage continuous_subtype_val)
      have h2 : IsOpen (s.map ⁻¹' (s1Chart a₀).source) :=
        (s1Chart a₀).open_source.preimage s.smooth_map.1
      convert h1.inter h2 using 1; ext q
      exact ⟨fun ⟨⟨ha, hb⟩, hc⟩ => ⟨⟨ha, hc⟩, hb⟩, fun ⟨⟨ha, hc⟩, hb⟩ => ⟨⟨ha, hb⟩, hc⟩⟩
    have hpVp : p ∈ Vp := ⟨⟨hp, hpa₀⟩, hxpW⟩
    let R0 : Set ℝ := g '' {x ∈ W | fderiv ℝ g x = 0}
    let R1 : Fin 2 → Set ℝ := fun i =>
      let emb : ℝ → (Fin 2 → ℝ) := fun t => if i = 0 then ![0, t] else ![t, 0]
      (g ∘ emb) '' {t ∈ emb ⁻¹' W | deriv (g ∘ emb) t = 0}
    classical
    let Rc : Set ℝ := if (0 : Fin 2 → ℝ) ∈ W then {g 0} else ∅
    let Rall : Set ℝ := R0 ∪ R1 0 ∪ R1 1 ∪ Rc
    have hR0 : MeasureTheory.volume R0 = 0 := sard_2d_open hWo hgcd
    have hR1 : ∀ i : Fin 2, MeasureTheory.volume (R1 i) = 0 := fun i => by
      let emb : ℝ → (Fin 2 → ℝ) := fun t => if i = 0 then ![0, t] else ![t, 0]
      have hemb : ContDiff ℝ ⊤ emb := by
        fin_cases i
        · refine contDiff_pi.mpr fun k => ?_; fin_cases k
          · exact contDiff_const
          · exact contDiff_id
        · refine contDiff_pi.mpr fun k => ?_; fin_cases k
          · exact contDiff_id
          · exact contDiff_const
      exact sard_1d_open (hWo.preimage hemb.continuous)
        (hgcd.comp hemb.contDiffOn fun _ h => h)
    have hRc : MeasureTheory.volume Rc = 0 := by
      dsimp only [Rc]; split_ifs <;> simp
    have hRnull : MeasureTheory.volume Rall = 0 :=
      MeasureTheory.measure_union_null
        (MeasureTheory.measure_union_null (MeasureTheory.measure_union_null hR0 (hR1 0)) (hR1 1))
        hRc
    let Bp : Set Real.Angle := (fun t : ℝ => (t : Real.Angle)) '' Rall
    have hBpnull : MeasureTheory.volume ((fun θ : ℝ => (θ : Real.Angle)) ⁻¹' Bp) = 0 := by
      have hsub : (fun θ : ℝ => (θ : Real.Angle)) ⁻¹' Bp ⊆
          ⋃ k : ℤ, (fun t : ℝ => t + (k : ℝ) * (2 * Real.pi)) '' Rall := by
        intro θ ⟨t, ht, he⟩
        obtain ⟨k, hk⟩ := (s1_coe_eq_iff θ t).mp he.symm
        exact mem_iUnion.mpr ⟨k, t, ht, by linarith⟩
      refine MeasureTheory.measure_mono_null hsub (MeasureTheory.measure_iUnion_null fun k => ?_)
      have : (fun t : ℝ => t + (k : ℝ) * (2 * Real.pi)) '' Rall =
          (fun t : ℝ => t + -((k : ℝ) * (2 * Real.pi))) ⁻¹' Rall := by
        ext x; simp only [mem_image, mem_preimage]
        exact ⟨fun ⟨t, ht, h⟩ => by convert ht using 1; linarith,
               fun h => ⟨x - (k : ℝ) * (2 * Real.pi), by simpa [sub_eq_add_neg] using h, by ring⟩⟩
      rw [this, MeasureTheory.measure_preimage_add_right]; exact hRnull
    refine ⟨Vp, Bp, hVpo, hpVp, hBpnull, fun q ⟨⟨hqS, hqa⟩, hqW⟩ hnot => ?_⟩
    have hgsq : ((g (φ q).1 : ℝ) : Real.Angle) = s.map q := by
      rw [hgval (φ q) (φ.map_source hqS) hqW (show s.map (φ.symm (φ q)) ∈ (s1Chart a₀).source by rw [φ.left_inv hqS]; exact hqa)]
      rw [φ.left_inv hqS]
      exact (s1Chart a₀).left_inv hqa
    have hgnot : g (φ q).1 ∉ Rall := fun h => hnot ⟨g (φ q).1, h, hgsq⟩
    refine ⟨φ, hφ, hqS, a₀, hqa, W, g, hWo, hqW, hgcd, hgval, ?_, ?_, ?_⟩
    · intro hd; exact hgnot (Or.inl (Or.inl (Or.inl ⟨(φ q).1, ⟨hqW, hd⟩, rfl⟩)))
    · rintro ⟨h0, h1⟩
      have heq0 : (φ q).1 = 0 := by ext k; fin_cases k <;> assumption
      exact hgnot (Or.inr (by have h0W : (0 : Fin 2 → ℝ) ∈ W := heq0 ▸ hqW; simp only [Rc, if_pos h0W, mem_singleton_iff, heq0]))
    · intro i hi hd
      let emb : ℝ → (Fin 2 → ℝ) := fun t => if i = 0 then ![0, t] else ![t, 0]
      let t : ℝ := (φ q).1 (1 - i)
      have het : emb t = (φ q).1 := by
        fin_cases i <;> (ext k; fin_cases k <;> simp [emb, t, ← hi])
      have hder : HasDerivAt emb (Pi.single (1 - i) (1 : ℝ)) t := by
        let vec : Fin 2 → ℝ := Pi.single (1 - i) (1 : ℝ)
        have hk : ∀ k : Fin 2, HasDerivAt (fun u => emb u k) (vec k) t := fun k => by
          fin_cases i <;> fin_cases k
          · simpa [emb, vec, Pi.single_apply] using hasDerivAt_const t (0 : ℝ)
          · simpa [emb, vec, Pi.single_apply] using hasDerivAt_id' t
          · simpa [emb, vec, Pi.single_apply] using hasDerivAt_id' t
          · simpa [emb, vec, Pi.single_apply] using hasDerivAt_const t (0 : ℝ)
        rw [hasDerivAt_iff_hasFDerivAt]
        have hclm : ContinuousLinearMap.toSpanSingleton ℝ vec =
            ContinuousLinearMap.pi (fun k => ContinuousLinearMap.toSpanSingleton ℝ (vec k)) := by
          ext k; simp [vec]
        rw [hclm]
        exact hasFDerivAt_pi.mpr fun k => (hk k).hasFDerivAt
      have hdg : HasFDerivAt g (fderiv ℝ g (φ q).1) (emb t) := by
        rw [het]
        exact (((hgcd _ hqW).contDiffAt (hWo.mem_nhds hqW)).differentiableAt (by simp)).hasFDerivAt
      have hd0 : deriv (g ∘ emb) t = 0 := by
        simpa [hd] using (hdg.comp_hasDerivAt t hder).deriv
      have hmem1 : g (φ q).1 ∈ R1 i := ⟨t, ⟨by change emb t ∈ W; rwa [het], hd0⟩, congr_arg g het⟩
      fin_cases i
      · exact hgnot (Or.inl (Or.inl (Or.inr hmem1)))
      · exact hgnot (Or.inl (Or.inr hmem1))
  choose Vp Bp hVpo hpVp hBpnull hspec using hloc
  have := s.dom.secondCountable
  obtain ⟨C, hCc, hCeq⟩ := TopologicalSpace.isOpen_iUnion_countable Vp hVpo
  have hsub : {θ : ℝ | ¬ IsRegVal2 s (θ : Real.Angle)} ⊆
      ⋃ p ∈ C, (fun θ : ℝ => (θ : Real.Angle)) ⁻¹' Bp p := by
    intro θ hnot; simp only [IsRegVal2, not_forall] at hnot
    obtain ⟨q, hq, hfail⟩ := hnot
    have hqU : q ∈ ⋃ p ∈ C, Vp p := by rw [hCeq]; exact mem_iUnion.mpr ⟨q, hpVp q⟩
    obtain ⟨p, hpC, hqp⟩ := mem_iUnion₂.mp hqU
    refine mem_iUnion₂.mpr ⟨p, hpC, ?_⟩
    by_contra hnotB
    exact hfail (hq ▸ hspec p q hqp (fun hb => hnotB (show (θ : Real.Angle) ∈ Bp p by rwa [← hq])))
  exact MeasureTheory.measure_mono_null hsub
    ((MeasureTheory.measure_biUnion_null_iff hCc).mpr fun p _ => hBpnull p)

lemma regVal2_even_bdyFiber (s : ChainGen 2 S1Man) {y : Real.Angle} (hreg : IsRegVal2 s y) :
    fiberMod2 y (stdBdyFree 1 S1Man (singleGen s)) = 0 := by
  let _ := s.dom.top; have := s.dom.hausdorff; have := s.compact_dom
  have : T2Space S1Man.Carrier := S1Man.hausdorff
  let Z := {p : s.dom.Carrier // s.map p = y}
  have hZcl : IsClosed {p : s.dom.Carrier | s.map p = y} :=
    isClosed_singleton.preimage s.smooth_map.1
  have : CompactSpace Z := isCompact_iff_compactSpace.mp hZcl.isCompact
  have : T2Space Z := inferInstance
  let B : Set Z := {z | ∃ w : BdyCarrier s.dom, bdyProj s.dom w = z.1}
  have hInt : ∀ z ∈ Bᶜ, ∃ c : IntChart1D Z, c.toFun ⟨0, by norm_num⟩ = z := by
    intro z hzB
    obtain ⟨φ, hφ, hp, a, hya, W, g, hWo, hxpW, hgcd, hgval, hdf, _, _⟩ := hreg z.1 z.2
    have hpos : ∀ i : Fin 2, 0 < (φ z.1).1 i := fun i =>
      lt_of_le_of_ne ((φ z.1).2 i) fun h0 =>
        hzB ⟨bdyMk z.1 φ i hφ hp h0.symm, rfl⟩
    let x₀ := (φ z.1).1
    let y₀ : ℝ := (s1Chart a y) 0
    have hgx₀ : g x₀ = y₀ := by
      have := hgval (φ z.1) (φ.map_source hp) hxpW (show s.map (φ.symm (φ z.1)) ∈ (s1Chart a).source by rw [φ.left_inv hp, z.2]; exact hya)
      simpa [φ.left_inv hp, z.2] using this
    have hexj : ∃ j : Fin 2, fderiv ℝ g x₀ (Pi.single j 1) ≠ 0 := by
      by_contra hall; push Not at hall; apply hdf; ext v
      rw [show v = v 0 • Pi.single 0 1 + v 1 • Pi.single 1 1 by ext k; fin_cases k <;> simp]
      change fderiv ℝ g x₀ (v 0 • Pi.single 0 1 + v 1 • Pi.single 1 1) = 0
      rw [map_add, map_smul, map_smul, hall 0, hall 1, smul_zero, smul_zero, add_zero]
    obtain ⟨j, hj⟩ := hexj
    let g' : (Fin 2 → ℝ) → ℝ := fun x => g x - y₀
    have hg'a : ContDiffAt ℝ ⊤ g' x₀ :=
      ((hgcd x₀ hxpW).contDiffAt (hWo.mem_nhds hxpW)).sub contDiffAt_const
    have hfg' : fderiv ℝ g' x₀ = fderiv ℝ g x₀ := by
      have hd := ((hgcd x₀ hxpW).contDiffAt (hWo.mem_nhds hxpW)).differentiableAt (by simp)
      exact (hd.hasFDerivAt.sub_const y₀).fderiv
    have hj' : fderiv ℝ g' x₀ (Pi.single j 1) ≠ 0 := by rwa [hfg']
    have hst := hasStrictFDerivAt_pair2 j hg'a hj'
    let Ψ : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x => ![g' x, x (1 - j)]
    let e := hst.toOpenPartialHomeomorph Ψ
    have hx₀e : x₀ ∈ e.source := hst.mem_toOpenPartialHomeomorph_source
    have hex₀ : e x₀ = ![0, x₀ (1 - j)] := by
      change ![g x₀ - y₀, x₀ (1 - j)] = _; simp [hgx₀]
    let Pos : Set (Fin 2 → ℝ) := {x | 0 < x 0 ∧ 0 < x 1}
    have hPoso : IsOpen Pos := (isOpen_Ioi.preimage (continuous_apply 0)).inter
      (isOpen_Ioi.preimage (continuous_apply 1))
    let Good : Set (Fin 2 → ℝ) :=
      {x | ∃ hx : x ∈ Pos, (⟨x, fun k => by fin_cases k; exact hx.1.le; exact hx.2.le⟩ :
        Quadrant 2) ∈ φ.target ∩ φ.symm ⁻¹' (s.map ⁻¹' (s1Chart a).source)}
    have hGoodo : IsOpen Good := by
      let D := φ.target ∩ φ.symm ⁻¹' (s.map ⁻¹' (s1Chart a).source)
      have hDo : IsOpen D := φ.symm.isOpen_inter_preimage
        ((s1Chart a).open_source.preimage s.smooth_map.1)
      obtain ⟨O, hOo, hOeq⟩ := isOpen_induced_iff.mp hDo
      convert hPoso.inter hOo using 1; ext x; constructor
      · rintro ⟨hx, hD⟩
        have hmem : (⟨x, fun k => by fin_cases k; exact hx.1.le; exact hx.2.le⟩ :
            Quadrant 2) ∈ Subtype.val ⁻¹' O := by rwa [hOeq]
        exact ⟨hx, hmem⟩
      · rintro ⟨hx, hO⟩
        have hmem : (⟨x, fun k => by fin_cases k; exact hx.1.le; exact hx.2.le⟩ :
            Quadrant 2) ∈ D := by rw [← hOeq]; exact hO
        exact ⟨hx, hmem⟩
    let S0 : Set (Fin 2 → ℝ) := e.source ∩ W ∩ Good
    have hS0o : IsOpen S0 := (e.open_source.inter hWo).inter hGoodo
    have hx₀S0 : x₀ ∈ S0 := ⟨⟨hx₀e, hxpW⟩, ⟨hpos 0, hpos 1⟩,
      φ.map_source hp, show s.map (φ.symm (φ z.1)) ∈ (s1Chart a).source by rw [φ.left_inv hp, z.2]; exact hya⟩
    let T0 : Set (Fin 2 → ℝ) := e.target ∩ e.symm ⁻¹' S0
    have hT0o : IsOpen T0 := e.symm.isOpen_inter_preimage hS0o
    have hw₀T0 : ![0, x₀ (1 - j)] ∈ T0 :=
      ⟨by rw [← hex₀]; exact e.map_source hx₀e, by change e.symm _ ∈ S0; rw [← hex₀, e.left_inv hx₀e]; exact hx₀S0⟩
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hT0o _ hw₀T0
    let r : ℝ := δ / 2
    have hr : 0 < r := half_pos hδ
    let Box : Set (Fin 2 → ℝ) := {w | |w 0| < r ∧ |w 1 - x₀ (1 - j)| < r}
    have hBoxo : IsOpen Box := (isOpen_Iio.preimage (continuous_abs.comp (continuous_apply 0))).inter
      (isOpen_Iio.preimage (continuous_abs.comp ((continuous_apply 1).sub continuous_const)))
    have hBoxT : Box ⊆ T0 := fun w hw => hball (by
      rw [Metric.mem_ball, dist_pi_lt_iff hδ]; intro k; fin_cases k
      · simpa [Real.dist_eq] using lt_trans hw.1 (half_lt_self hδ)
      · simpa [Real.dist_eq] using lt_trans hw.2 (half_lt_self hδ))
    let S1 : Set (Fin 2 → ℝ) := S0 ∩ e ⁻¹' Box
    have hS1o : IsOpen S1 := by
      have heqS : S1 = (e.source ∩ e ⁻¹' Box) ∩ (W ∩ Good) := Set.ext fun x =>
        ⟨fun ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ => ⟨⟨h1, h4⟩, h2, h3⟩,
         fun ⟨⟨h1, h4⟩, h2, h3⟩ => ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩⟩
      rw [heqS]; exact (e.isOpen_inter_preimage hBoxo).inter (hWo.inter hGoodo)
    let UZ : Set Z := {q | q.1 ∈ φ.source ∧ (φ q.1).1 ∈ S1}
    have hUZo : IsOpen UZ :=
      (φ.isOpen_inter_preimage (hS1o.preimage continuous_subtype_val)).preimage
        continuous_subtype_val
    have hwBox : ∀ t : Ioo (-1 : ℝ) 1, (![0, x₀ (1 - j) + r * t.1] : Fin 2 → ℝ) ∈ Box :=
      fun t => ⟨by show |(0 : ℝ)| < r; simpa using hr, by
        show |x₀ (1 - j) + r * t.1 - x₀ (1 - j)| < r
        rw [add_sub_cancel_left, abs_mul, abs_of_pos hr]
        exact mul_lt_of_lt_one_right hr (abs_lt.mpr t.2)⟩
    have hto : ∀ t : Ioo (-1 : ℝ) 1,
        let w : Fin 2 → ℝ := ![0, x₀ (1 - j) + r * t.1]
        have hwB : w ∈ Box := hwBox t
        have hwT : w ∈ T0 := hBoxT hwB
        let q2 : Quadrant 2 := ⟨e.symm w, fun k => by
          fin_cases k; exact hwT.2.2.choose.1.le; exact hwT.2.2.choose.2.le⟩
        s.map (φ.symm q2) = y ∧ φ.symm q2 ∈ φ.source ∧ (φ (φ.symm q2)).1 ∈ S1 := by
      intro t w hwB hwT q2
      have hq2D := hwT.2.2.choose_spec
      have hew : e (e.symm w) = w := e.right_inv hwT.1
      have hg0 : g (e.symm w) = y₀ := by
        have := congr_fun hew 0; simp only [Matrix.cons_val_zero, w] at this
        change g (e.symm w) - y₀ = 0 at this; linarith
      have hch : s1Chart a (s.map (φ.symm q2)) = s1Chart a y := by
        ext k; rw [Subsingleton.elim k 0]
        rw [← hgval q2 hq2D.1 hwT.2.1.2 hq2D.2]; exact hg0
      have hsy : s.map (φ.symm q2) = y := by
        have := congr_arg (s1Chart a).symm hch
        rwa [(s1Chart a).left_inv hq2D.2, (s1Chart a).left_inv hya] at this
      exact ⟨hsy, φ.map_target hq2D.1, by
        rw [φ.right_inv hq2D.1]; exact ⟨hwT.2, show e (e.symm w) ∈ Box by rwa [hew]⟩⟩
    refine ⟨{
      U := UZ
      open_U := hUZo
      toFun := fun t =>
        let w : Fin 2 → ℝ := ![0, x₀ (1 - j) + r * t.1]
        have hwT : w ∈ T0 := hBoxT (hwBox t)
        ⟨φ.symm ⟨e.symm w, fun k => by
          fin_cases k; exact hwT.2.2.choose.1.le; exact hwT.2.2.choose.2.le⟩, (hto t).1⟩
      mem_U := fun t => ⟨(hto t).2.1, (hto t).2.2⟩
      cont_to := by
        have hwc : Continuous (fun t : Ioo (-1 : ℝ) 1 =>
            (![0, x₀ (1 - j) + r * t.1] : Fin 2 → ℝ)) :=
          continuous_pi fun k => by
            fin_cases k
            · exact continuous_const
            · exact continuous_const.add (continuous_const.mul continuous_subtype_val)
        have hec : Continuous (fun t : Ioo (-1 : ℝ) 1 =>
            e.symm ![0, x₀ (1 - j) + r * t.1]) :=
          e.continuousOn_symm.comp_continuous hwc fun t => (hBoxT (hwBox t)).1
        exact Continuous.subtype_mk (φ.continuousOn_symm.comp_continuous
          (Continuous.subtype_mk hec _) fun t => (hBoxT (hwBox t)).2.2.choose_spec.1) _
      invFun := fun q => ⟨((φ q.1.1).1 (1 - j) - x₀ (1 - j)) / r,
        abs_lt.mp (by
          rw [abs_div, abs_of_pos hr, div_lt_one hr]
          exact q.2.2.2.2)⟩
      cont_inv := Continuous.subtype_mk
        (((((continuous_apply (1 - j)).comp continuous_subtype_val).comp
          (φ.continuousOn.comp_continuous (continuous_subtype_val.comp continuous_subtype_val)
            fun q => q.2.1)).sub continuous_const).div_const r) _
      left_inv := fun t => Subtype.ext (by
        let w : Fin 2 → ℝ := ![0, x₀ (1 - j) + r * t.1]
        have hwT : w ∈ T0 := hBoxT (hwBox t)
        have hq2T := hwT.2.2.choose_spec.1
        dsimp only
        rw [φ.right_inv hq2T]
        have h1 : (e.symm w) (1 - j) = x₀ (1 - j) + r * t.1 := by
          have h0 := congr_fun (e.right_inv hwT.1) 1
          change (e (e.symm w)) 1 = x₀ (1 - j) + r * t.1 at h0; exact h0
        change ((e.symm w) (1 - j) - x₀ (1 - j)) / r = t.1
        rw [h1]; field_simp; ring)
      right_inv := fun q => Subtype.ext (by
        simp only [mul_div_cancel₀ _ hr.ne', add_sub_cancel]
        have hqS1 := q.2.2
        have hgq : g (φ q.1.1).1 = y₀ := by
          rw [hgval (φ q.1.1) (φ.map_source q.2.1) hqS1.1.1.2
            (show s.map (φ.symm (φ q.1.1)) ∈ (s1Chart a).source by rw [φ.left_inv q.2.1, q.1.2]; exact hya), φ.left_inv q.2.1, q.1.2]
        have heq : e (φ q.1.1).1 = ![0, (φ q.1.1).1 (1 - j)] := by
          change ![g (φ q.1.1).1 - y₀, _] = _; simp [hgq]
        have hsym : e.symm ![0, (φ q.1.1).1 (1 - j)] = (φ q.1.1).1 := by
          rw [← heq]; exact e.left_inv hqS1.1.1.1
        simp only [hsym, Subtype.coe_eta, φ.left_inv q.2.1])
    }, Subtype.ext (by
      dsimp only
      have h0e : (![0, x₀ (1 - j) + r * (0 : ℝ)] : Fin 2 → ℝ) = ![0, x₀ (1 - j)] := by simp
      have hsym : e.symm ![0, x₀ (1 - j)] = x₀ := by rw [← hex₀]; exact e.left_inv hx₀e
      have hqeq : (⟨e.symm ![0, x₀ (1 - j) + r * (0 : ℝ)],
          fun k => by
            fin_cases k
            · exact (hBoxT (hwBox ⟨0, by norm_num⟩)).2.2.choose.1.le
            · exact (hBoxT (hwBox ⟨0, by norm_num⟩)).2.2.choose.2.le⟩ : Quadrant 2) = φ z.1 :=
        Subtype.ext (by change e.symm ![0, x₀ (1 - j) + r * 0] = x₀; rw [h0e, hsym])
      rw [hqeq, φ.left_inv hp])⟩
  have hBdy : ∀ b ∈ B, ∃ c : BdyChart1D Z, c.toFun ⟨0, by norm_num⟩ = b := by
    rintro b ⟨wb, hwb⟩
    obtain ⟨φ, hφ, hp, a, hya, W, g, hWo, hxpW, hgcd, hgval, _, hnc, hface⟩ := hreg b.1 b.2
    have hexi : ∃ i : Fin 2, (φ b.1).1 i = 0 := by
      refine Quotient.inductionOn wb (fun t ht => ?_) hwb
      rcases t with ⟨⟨p', ψ, i'⟩, hψ, hp', hi'⟩; dsimp [bdyProj] at ht; subst ht
      obtain ⟨i, hi, _⟩ := chart_facet_perm s.dom hψ hφ hp' hp hi'
      exact ⟨i, hi⟩
    obtain ⟨i, hi⟩ := hexi
    let j : Fin 2 := 1 - i
    have hj_pos : 0 < (φ b.1).1 j := lt_of_le_of_ne ((φ b.1).2 j) fun h0 =>
      hnc (by
        fin_cases i
        · exact ⟨hi, by simpa [j] using h0.symm⟩
        · exact ⟨by simpa [j] using h0.symm, hi⟩)
    have hji : 1 - j = i := by fin_cases i <;> rfl
    let x₀ := (φ b.1).1
    let y₀ : ℝ := (s1Chart a y) 0
    have hgx₀ : g x₀ = y₀ := by
      have := hgval (φ b.1) (φ.map_source hp) hxpW (show s.map (φ.symm (φ b.1)) ∈ (s1Chart a).source by rw [φ.left_inv hp, b.2]; exact hya)
      simpa [φ.left_inv hp, b.2] using this
    let g' : (Fin 2 → ℝ) → ℝ := fun x => g x - y₀
    have hg'a : ContDiffAt ℝ ⊤ g' x₀ :=
      ((hgcd x₀ hxpW).contDiffAt (hWo.mem_nhds hxpW)).sub contDiffAt_const
    have hfg' : fderiv ℝ g' x₀ = fderiv ℝ g x₀ := by
      have hd := ((hgcd x₀ hxpW).contDiffAt (hWo.mem_nhds hxpW)).differentiableAt (by simp)
      exact (hd.hasFDerivAt.sub_const y₀).fderiv
    have hj' : fderiv ℝ g' x₀ (Pi.single j 1) ≠ 0 := by rw [hfg']; exact hface i hi
    have hst := hasStrictFDerivAt_pair2 j hg'a hj'
    let Ψ : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x => ![g' x, x (1 - j)]
    let e := hst.toOpenPartialHomeomorph Ψ
    have hx₀e : x₀ ∈ e.source := hst.mem_toOpenPartialHomeomorph_source
    have hex₀ : e x₀ = 0 := by
      ext k; fin_cases k
      · show g x₀ - y₀ = 0; rw [hgx₀, sub_self]
      · show x₀ (1 - j) = 0; rw [hji]; exact hi
    let D := φ.target ∩ φ.symm ⁻¹' (s.map ⁻¹' (s1Chart a).source)
    have hDo : IsOpen D := φ.symm.isOpen_inter_preimage
      ((s1Chart a).open_source.preimage s.smooth_map.1)
    obtain ⟨OD, hODo, hODeq⟩ := isOpen_induced_iff.mp hDo
    let S0 : Set (Fin 2 → ℝ) := e.source ∩ W ∩ ({x | 0 < x j} ∩ OD)
    have hS0o : IsOpen S0 := (e.open_source.inter hWo).inter
      ((isOpen_Ioi.preimage (continuous_apply j)).inter hODo)
    have hx₀D : φ b.1 ∈ D := ⟨φ.map_source hp, show s.map (φ.symm (φ b.1)) ∈ (s1Chart a).source by rw [φ.left_inv hp, b.2]; exact hya⟩
    have hx₀S0 : x₀ ∈ S0 := ⟨⟨hx₀e, hxpW⟩, hj_pos, by rw [← hODeq] at hx₀D; exact hx₀D⟩
    let T0 : Set (Fin 2 → ℝ) := e.target ∩ e.symm ⁻¹' S0
    have hT0o : IsOpen T0 := e.symm.isOpen_inter_preimage hS0o
    have h0T0 : (0 : Fin 2 → ℝ) ∈ T0 :=
      ⟨by rw [← hex₀]; exact e.map_source hx₀e, by change e.symm _ ∈ S0; rw [← hex₀, e.left_inv hx₀e]; exact hx₀S0⟩
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hT0o 0 h0T0
    let r : ℝ := δ / 2
    have hr : 0 < r := half_pos hδ
    let Box : Set (Fin 2 → ℝ) := {w | |w 0| < r ∧ |w 1| < r}
    have hBoxo : IsOpen Box := (isOpen_Iio.preimage (continuous_abs.comp (continuous_apply 0))).inter
      (isOpen_Iio.preimage (continuous_abs.comp (continuous_apply 1)))
    have hBoxT : Box ⊆ T0 := fun w hw => hball (by
      rw [Metric.mem_ball, dist_pi_lt_iff hδ]; intro k; fin_cases k <;>
        simpa [Real.dist_eq] using lt_trans (by first | exact hw.1 | exact hw.2) (half_lt_self hδ))
    let S1 : Set (Fin 2 → ℝ) := (e.source ∩ e ⁻¹' Box) ∩ (W ∩ ({x | 0 < x j} ∩ OD))
    have hS1o : IsOpen S1 := (e.isOpen_inter_preimage hBoxo).inter
      (hWo.inter ((isOpen_Ioi.preimage (continuous_apply j)).inter hODo))
    let UZ : Set Z := {q | q.1 ∈ φ.source ∧ (φ q.1).1 ∈ S1}
    have hUZo : IsOpen UZ :=
      (φ.isOpen_inter_preimage (hS1o.preimage continuous_subtype_val)).preimage
        continuous_subtype_val
    have hquad : ∀ t : Ico (0 : ℝ) 1, ∀ k : Fin 2, 0 ≤ (e.symm ![0, r * t.1]) k := fun t k => by
      have hwT : (![0, r * t.1] : Fin 2 → ℝ) ∈ T0 := hBoxT ⟨by simp [hr], by
        change |r * t.1| < r; rw [abs_of_nonneg (mul_nonneg hr.le t.2.1)]; exact mul_lt_of_lt_one_right hr t.2.2⟩
      have h1 : (e.symm ![0, r * t.1]) i = r * t.1 := by
        have h1 := congr_fun (e.right_inv hwT.1) 1; change (e.symm ![0, r * t.1]) (1 - j) = r * t.1 at h1; rwa [hji] at h1
      have h2 : 0 < (e.symm ![0, r * t.1]) j := hwT.2.2.1
      by_cases hki : k = i
      · subst hki; exact h1.symm ▸ mul_nonneg hr.le t.2.1
      · have hkj : k = j := by fin_cases i <;> fin_cases k <;> simp_all [j]
        subst hkj; exact h2.le
    have hto : ∀ t : Ico (0 : ℝ) 1,
        let q2 : Quadrant 2 := ⟨e.symm ![0, r * t.1], hquad t⟩
        q2 ∈ D ∧ s.map (φ.symm q2) = y ∧ φ.symm q2 ∈ φ.source ∧ (φ (φ.symm q2)).1 ∈ S1 := by
      intro t q2
      have hwB : (![0, r * t.1] : Fin 2 → ℝ) ∈ Box := ⟨by simp [hr], by
        change |r * t.1| < r; rw [abs_of_nonneg (mul_nonneg hr.le t.2.1)]; exact mul_lt_of_lt_one_right hr t.2.2⟩
      have hwT : (![0, r * t.1] : Fin 2 → ℝ) ∈ T0 := hBoxT hwB
      have hq2D : q2 ∈ D := by rw [← hODeq]; exact hwT.2.2.2
      have hew := e.right_inv hwT.1
      have hg0 : g q2.1 = y₀ := by
        have := congr_fun hew 0; change g q2.1 - y₀ = 0 at this; linarith
      have hch : s1Chart a (s.map (φ.symm q2)) = s1Chart a y := by
        ext k; rw [Subsingleton.elim k 0]
        rw [← hgval q2 hq2D.1 hwT.2.1.2 hq2D.2]; exact hg0
      have hsy : s.map (φ.symm q2) = y := by
        have := congr_arg (s1Chart a).symm hch
        rwa [(s1Chart a).left_inv hq2D.2, (s1Chart a).left_inv hya] at this
      exact ⟨hq2D, hsy, φ.map_target hq2D.1, by
        rw [φ.right_inv hq2D.1]
        exact ⟨⟨hwT.2.1.1, show e (e.symm ![0, r * t.1]) ∈ Box by rwa [hew]⟩, hwT.2.1.2, hwT.2.2⟩⟩
    refine ⟨{
      U := UZ
      open_U := hUZo
      toFun := fun t => ⟨φ.symm ⟨e.symm ![0, r * t.1], hquad t⟩, (hto t).2.1⟩
      mem_U := fun t => ⟨(hto t).2.2.1, (hto t).2.2.2⟩
      cont_to := by
        have hwc : Continuous (fun t : Ico (0 : ℝ) 1 => (![0, r * t.1] : Fin 2 → ℝ)) :=
          continuous_pi fun k => by
            fin_cases k
            · exact continuous_const
            · exact continuous_const.mul continuous_subtype_val
        have hec : Continuous (fun t : Ico (0 : ℝ) 1 => e.symm ![0, r * t.1]) :=
          e.continuousOn_symm.comp_continuous hwc fun t => (hBoxT ⟨by simp [hr], by
            change |r * t.1| < r; rw [abs_of_nonneg (mul_nonneg hr.le t.2.1)]; exact mul_lt_of_lt_one_right hr t.2.2⟩).1
        exact Continuous.subtype_mk (φ.continuousOn_symm.comp_continuous
          (Continuous.subtype_mk hec _) fun t => (hto t).1.1) _
      invFun := fun q => ⟨(φ q.1.1).1 i / r,
        ⟨div_nonneg ((φ q.1.1).2 i) hr.le, (div_lt_one hr).mpr (by
          have := q.2.2.1.2.2; change |(φ q.1.1).1 (1 - j)| < r at this
          rw [hji, abs_of_nonneg ((φ q.1.1).2 i)] at this; exact this)⟩⟩
      cont_inv := Continuous.subtype_mk
        ((((continuous_apply i).comp continuous_subtype_val).comp
          (φ.continuousOn.comp_continuous (continuous_subtype_val.comp continuous_subtype_val)
            fun q => q.2.1)).div_const r) _
      left_inv := fun t => Subtype.ext (by
        simp only [φ.right_inv (hto t).1.1]
        have hwT : (![0, r * t.1] : Fin 2 → ℝ) ∈ T0 := hBoxT ⟨by simp [hr], by
          change |r * t.1| < r; rw [abs_of_nonneg (mul_nonneg hr.le t.2.1)]; exact mul_lt_of_lt_one_right hr t.2.2⟩
        have h1 : (e.symm ![0, r * t.1]) i = r * t.1 := by
          have h1 := congr_fun (e.right_inv hwT.1) 1; change (e.symm ![0, r * t.1]) (1 - j) = r * t.1 at h1; rwa [hji] at h1
        rw [h1, mul_div_cancel_left₀ _ hr.ne'])
      right_inv := fun q => Subtype.ext (by
        simp only [mul_div_cancel₀ _ hr.ne']
        have hqS := q.2.2
        have hgq : g (φ q.1.1).1 = y₀ := by
          rw [hgval (φ q.1.1) (φ.map_source q.2.1) hqS.2.1
            (show s.map (φ.symm (φ q.1.1)) ∈ (s1Chart a).source by rw [φ.left_inv q.2.1, q.1.2]; exact hya), φ.left_inv q.2.1, q.1.2]
        have heq : e (φ q.1.1).1 = ![0, (φ q.1.1).1 i] := by
          change ![g (φ q.1.1).1 - y₀, (φ q.1.1).1 (1 - j)] = _; simp [hgq, hji]
        have hsym : e.symm ![0, (φ q.1.1).1 i] = (φ q.1.1).1 := by
          rw [← heq]; exact e.left_inv hqS.1.1
        simp only [hsym, Subtype.coe_eta, φ.left_inv q.2.1])
    }, Subtype.ext (by
      dsimp only
      have h0eq : (![0, r * (0 : ℝ)] : Fin 2 → ℝ) = 0 := by ext k; fin_cases k <;> simp
      have hsym : e.symm 0 = x₀ := by rw [← hex₀]; exact e.left_inv hx₀e
      have hqeq : (⟨e.symm ![0, r * (0 : ℝ)], hquad ⟨0, by norm_num⟩⟩ : Quadrant 2) = φ b.1 :=
        Subtype.ext (by change e.symm ![0, r * 0] = x₀; rw [h0eq, hsym])
      rw [hqeq, φ.left_inv hp])⟩
  obtain ⟨hBfin, hBeven⟩ := compact_1manifold_even_bdy B hInt hBdy
  let BF := {w : (bdyManifold s.dom).Carrier // s.map (bdyProj s.dom w) = y}
  have hbij : Function.Bijective (fun w : BF => (⟨⟨bdyProj s.dom w.1, w.2⟩, w.1, rfl⟩ : B)) := by
    refine ⟨fun w₁ w₂ he => Subtype.ext ?_, fun ⟨z, w, hw⟩ => ⟨⟨w, hw.symm ▸ z.2⟩, Subtype.ext (Subtype.ext hw)⟩⟩
    have hpeq : bdyProj s.dom w₁.1 = bdyProj s.dom w₂.1 :=
      congr_arg (fun x : B => x.1.1) he
    refine Quotient.inductionOn₂ w₁.1 w₂.1 (fun t₁ t₂ (hpt : t₁.1.1 = t₂.1.1)
        (hy₁ : s.map t₁.1.1 = y) => ?_) hpeq w₁.2
    obtain ⟨φ, hφ, hp, _, _, _, _, _, _, _, _, _, hnc, _⟩ := hreg t₁.1.1 hy₁
    have h1 : ∃ (i₁ : Fin 2) (hi₁ : (φ t₁.1.1).1 i₁ = 0),
        bdyMk t₁.1.1 t₁.1.2.1 t₁.1.2.2 t₁.2.1 t₁.2.2.1 t₁.2.2.2 =
          bdyMk t₁.1.1 φ i₁ hφ hp hi₁ := by
      obtain ⟨i₁, hi₁, U, hU, hpU, hsub, hiff⟩ :=
        chart_facet_perm s.dom t₁.2.1 hφ t₁.2.2.1 hp t₁.2.2.2
      exact ⟨i₁, hi₁, Quotient.sound ⟨rfl, U, hU, hpU, hsub, hiff⟩⟩
    have h2 : ∃ (i₂ : Fin 2) (hi₂ : (φ t₁.1.1).1 i₂ = 0),
        bdyMk t₂.1.1 t₂.1.2.1 t₂.1.2.2 t₂.2.1 t₂.2.2.1 t₂.2.2.2 =
          bdyMk t₁.1.1 φ i₂ hφ hp hi₂ := by
      obtain ⟨i₂, hi₂, U, hU, hpU, hsub, hiff⟩ :=
        chart_facet_perm s.dom t₂.2.1 hφ t₂.2.2.1 (hpt ▸ hp) t₂.2.2.2
      exact ⟨i₂, hpt.symm ▸ hi₂, Quotient.sound ⟨hpt.symm, U, hU, hpU, hsub, hiff⟩⟩
    obtain ⟨i₁, hi₁, he₁⟩ := h1
    obtain ⟨i₂, hi₂, he₂⟩ := h2
    have hii : i₁ = i₂ := by
      fin_cases i₁ <;> fin_cases i₂ <;> first | rfl | exact absurd ⟨by assumption, by assumption⟩ hnc
    subst hii; exact he₁.trans he₂.symm
  have hcard_eq : Nat.card BF = Nat.card B := Nat.card_congr (Equiv.ofBijective _ hbij)
  have : Finite B := hBfin.to_subtype
  have : Finite BF := Finite.of_equiv B (Equiv.ofBijective _ hbij).symm
  classical
  cases nonempty_fintype BF
  have : CompactSpace (bdyManifold s.dom).Carrier := compactSpace_bdy s.dom
  have := locallyConnected_corner (bdyManifold s.dom)
  rw [stdBdyFree_single, stdBdyGen]
  simp only [compSum, map_sum]
  let FC := (finite_connectedComponents_corner (bdyManifold s.dom)).toFinset
  have htot : (∑ C ∈ FC, Fintype.card {w : BF // w.1 ∈ C}) = Fintype.card BF := by
    have hpart : ∑ C ∈ FC, (Finset.univ.filter fun w : BF => w.1 ∈ C).card =
        (Finset.univ : Finset BF).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext w; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
          true_and, iff_true]
        exact ⟨connectedComponent w.1,
          (finite_connectedComponents_corner _).mem_toFinset.mpr ⟨w.1, rfl⟩,
          mem_connectedComponent⟩
      · intro C₁ hC₁ C₂ hC₂ hne
        refine Finset.disjoint_left.mpr fun w hw₁ hw₂ => ?_
        obtain ⟨x₁, hx₁⟩ := (finite_connectedComponents_corner _).mem_toFinset.mp hC₁
        obtain ⟨x₂, hx₂⟩ := (finite_connectedComponents_corner _).mem_toFinset.mp hC₂
        have hm₁ : w.1 ∈ connectedComponent x₁ := hx₁.symm ▸ (Finset.mem_filter.mp hw₁).2
        have hm₂ : w.1 ∈ connectedComponent x₂ := hx₂.symm ▸ (Finset.mem_filter.mp hw₂).2
        exact hne (hx₁.symm.trans ((connectedComponent_eq hm₁).trans
          ((connectedComponent_eq hm₂).symm.trans hx₂)))
    exact (Finset.sum_congr rfl fun C _ => Fintype.card_subtype _).trans hpart
  change (∑ C : FC, fiberMod2 y (singleGen (compGen (bdyManifold s.dom) _ _ C.1
      ((finite_connectedComponents_corner _).mem_toFinset.mp C.2)))) = 0
  let hσb := isSmoothFromCorner_precomp s.smooth_map (isCornerSmoothMap_bdyProj s.dom)
  let gC : Set (bdyManifold s.dom).Carrier → ZMod 2 :=
    fun C => ((Fintype.card {w : BF // w.1 ∈ C} : ℕ) : ZMod 2)
  have hstep : ∀ C : FC, fiberMod2 y (singleGen (compGen (bdyManifold s.dom)
      (s.map ∘ bdyProj s.dom) hσb C.1
      ((finite_connectedComponents_corner (bdyManifold s.dom)).mem_toFinset.mp C.2))) =
      gC C.1 := fun C => by
    have hf0 : fiberMod2 y (singleGen (compGen (bdyManifold s.dom)
        (s.map ∘ bdyProj s.dom) hσb C.1
        ((finite_connectedComponents_corner (bdyManifold s.dom)).mem_toFinset.mp C.2))) =
        ((Nat.card {w : C.1 // s.map (bdyProj s.dom w.1) = y} : ℕ) : ZMod 2) := by
      unfold fiberMod2 singleGen
      rw [Finsupp.linearCombination_single, one_smul]; rfl
    exact hf0.trans (congr_arg (fun n : ℕ => (n : ZMod 2))
      ((Nat.card_congr
        { toFun := fun (w : {w : C.1 // s.map (bdyProj s.dom w.1) = y}) =>
            (⟨⟨w.1.1, w.2⟩, w.1.2⟩ : {w : BF // w.1 ∈ C.1})
          invFun := fun (w : {w : BF // w.1 ∈ C.1}) =>
            (⟨⟨w.1.1, w.2⟩, w.1.2⟩ : {w : C.1 // s.map (bdyProj s.dom w.1) = y})
          left_inv := fun _ => rfl, right_inv := fun _ => rfl }).trans
        (Nat.card_eq_fintype_card (α := {w : BF // w.1 ∈ C.1}))))
  have hattach : (∑ C : FC, fiberMod2 y (singleGen (compGen (bdyManifold s.dom)
      (s.map ∘ bdyProj s.dom) hσb C.1
      ((finite_connectedComponents_corner (bdyManifold s.dom)).mem_toFinset.mp C.2)))) =
      (((∑ C ∈ FC, Fintype.card {w : BF // w.1 ∈ C}) : ℕ) : ZMod 2) :=
    (Finset.sum_congr rfl fun C _ => hstep C).trans
      ((Finset.sum_coe_sort FC gC).trans
        (Nat.cast_sum FC fun C => Fintype.card {w : BF // w.1 ∈ C}).symm)
  refine hattach.trans ((congr_arg (fun n : ℕ => (n : ZMod 2)) htot).trans ?_)
  have hc : Fintype.card BF = Nat.card B := (Nat.card_eq_fintype_card (α := BF)).symm.trans hcard_eq
  rw [hc]
  obtain ⟨m, hm⟩ := hBeven
  rw [hm, ← two_mul, Nat.cast_mul, show ((2 : ℕ) : ZMod 2) = 0 from rfl, zero_mul]

lemma fundS1_not_boundary : ∀ w : GC stdBdyFree 2 S1Man, stdBdy 1 S1Man w ≠ fundS1 := by
  intro w; refine Submodule.Quotient.induction_on _ w fun c heq => ?_
  have hmem : stdBdyFree 1 S1Man c - singleGen idS1Gen ∈ NeglSub stdBdyFree 1 S1Man :=
    (Submodule.Quotient.eq _).mp heq
  obtain ⟨t, ht, d, hd, htd⟩ := Submodule.mem_sup.mp hmem
  obtain ⟨Cd, hCdc, hCd0⟩ := hasSmallImage_deg1_countable hd
  have hCd_null : MeasureTheory.volume ((fun θ : ℝ => (θ : Real.Angle)) ⁻¹' Cd) = 0 := by
    have hsub : (fun θ : ℝ => (θ : Real.Angle)) ⁻¹' Cd ⊆
        ⋃ y ∈ Cd, ⋃ k : ℤ, {(QuotientAddGroup.mk_surjective y).choose + (k : ℝ) * (2 * Real.pi)} := by
      intro θ hθ
      obtain ⟨k, hk⟩ := (s1_coe_eq_iff θ (QuotientAddGroup.mk_surjective (θ : Real.Angle)).choose).mp
        (QuotientAddGroup.mk_surjective (θ : Real.Angle)).choose_spec.symm
      exact mem_iUnion₂.mpr ⟨(θ : Real.Angle), hθ, mem_iUnion.mpr ⟨k, by
        simp only [mem_singleton_iff]; linarith⟩⟩
    exact MeasureTheory.measure_mono_null hsub ((MeasureTheory.measure_biUnion_null_iff hCdc).mpr
      fun _ _ => MeasureTheory.measure_iUnion_null fun _ => MeasureTheory.measure_singleton _)
  let rep : Quot (@ChainGenIso 2 S1Man) → ChainGen 2 S1Man := fun a => (Quot.exists_rep a).choose
  have hrep : ∀ a, Quot.mk ChainGenIso (rep a) = a := fun a => (Quot.exists_rep a).choose_spec
  let Bad : Set ℝ := ((fun θ : ℝ => (θ : Real.Angle)) ⁻¹' Cd) ∪
    ⋃ a ∈ c.support, {θ : ℝ | ¬ IsRegVal2 (rep a) (θ : Real.Angle)}
  have hBad_null : MeasureTheory.volume Bad = 0 :=
    MeasureTheory.measure_union_null hCd_null
      ((MeasureTheory.measure_biUnion_null_iff c.support.countable_toSet).mpr
        fun a _ => not_isRegVal2_null (rep a))
  have hexθ : ∃ θ : ℝ, θ ∉ Bad := by
    by_contra hall; push Not at hall
    have h1 : MeasureTheory.volume (Ioo (0 : ℝ) 1) = 0 :=
      MeasureTheory.measure_mono_null (fun θ _ => hall θ) hBad_null
    rw [Real.volume_Ioo] at h1; norm_num at h1
  obtain ⟨θ, hθ⟩ := hexθ
  let y : Real.Angle := (θ : Real.Angle)
  have hyCd : y ∉ Cd := fun h => hθ (Or.inl h)
  have hyreg : ∀ a ∈ c.support, IsRegVal2 (rep a) y := fun a ha => by
    by_contra h; exact hθ (Or.inr (mem_iUnion₂.mpr ⟨a, ha, h⟩))
  have hbc0 : fiberMod2 y (stdBdyFree 1 S1Man c) = 0 := by
    conv_lhs => rw [← Finsupp.sum_single c]
    simp only [Finsupp.sum, map_sum]
    refine Finset.sum_eq_zero fun a ha => ?_
    rw [show Finsupp.single a (c a) = c a • Finsupp.single a 1 from by simp,
      map_smul, map_smul, ← hrep a]
    rw [show Finsupp.single (Quot.mk ChainGenIso (rep a)) (1 : ZMod 2) = singleGen (rep a) from rfl,
      regVal2_even_bdyFiber (rep a) (hyreg a ha), smul_zero]
  have happ := congr_arg (fiberMod2 y) htd
  rw [map_add, map_sub, hbc0, fiberMod2_idS1, fiberMod2_triv y ht, hCd0 y hyCd] at happ
  exact one_ne_zero (by simpa using happ.symm : (1 : ZMod 2) = 0)

/-! #### `GC_0(X) ≅ 𝔽₂^{(X)}`, translation vanishing of `AW([Δ])`, and final disproof -/

lemma subsingleton_chainGen0 {X : SmoothManifold} (s : ChainGen 0 X) :
    Subsingleton s.dom.Carrier := by
  let _ := s.dom.top; have := s.connected_dom; have := discrete_corner0 s.dom
  refine ⟨fun p q => ?_⟩
  have hcl : IsClopen ({p} : Set s.dom.Carrier) := ⟨isClosed_discrete _, isOpen_discrete _⟩
  have heq : ({p} : Set s.dom.Carrier) = univ :=
    (isClopen_iff.mp hcl).resolve_left (Set.singleton_nonempty p).ne_empty
  have hq : q ∈ ({p} : Set s.dom.Carrier) := by rw [heq]; trivial
  exact (mem_singleton_iff.mp hq).symm

noncomputable def chainGen0Val {X : SmoothManifold} (s : ChainGen 0 X) : X.Carrier :=
  s.map (@ConnectedSpace.toNonempty s.dom.Carrier s.dom.top s.connected_dom).some

lemma chainGen0_iso_iff {X : SmoothManifold} (s₁ s₂ : ChainGen 0 X) :
    ChainGenIso s₁ s₂ ↔ chainGen0Val s₁ = chainGen0Val s₂ := by
  have := subsingleton_chainGen0 s₁; have := subsingleton_chainGen0 s₂
  let p₁ := (@ConnectedSpace.toNonempty s₁.dom.Carrier s₁.dom.top s₁.connected_dom).some
  let p₂ := (@ConnectedSpace.toNonempty s₂.dom.Carrier s₂.dom.top s₂.connected_dom).some
  refine ⟨fun ⟨e, he⟩ => show s₁.map p₁ = s₂.map p₂ from
    (he p₁).symm.trans (congr_arg s₂.map (Subsingleton.elim (e.toFun p₁) p₂)), fun h => ?_⟩
  have hsm : ∀ (A B : CornerManifold 0) (f : A.Carrier → B.Carrier), IsCornerSmoothMap A B f :=
    fun A B f => by
      have := discrete_corner0 A
      exact ⟨continuous_of_discreteTopology, fun _ _ _ _ =>
        ⟨0, fun _ _ => ⟨univ, 0, isOpen_univ, trivial, contDiffOn_const, fun _ _ => rfl⟩,
         fun _ _ => funext fun i => Fin.elim0 i⟩⟩
  exact ⟨{
    toFun := fun _ => p₂, invFun := fun _ => p₁
    left_inv := fun x => Subsingleton.elim _ x
    right_inv := fun y => Subsingleton.elim _ y
    smooth_to := hsm _ _ _, smooth_inv := hsm _ _ _
  }, fun x => show s₂.map p₂ = s₁.map x from h.symm.trans (congr_arg s₁.map (Subsingleton.elim p₁ x))⟩

noncomputable def ptGen (X : SmoothManifold) (x : X.Carrier) : ChainGen 0 X where
  dom := quadrantManifold 0
  compact_dom := by
    let _ := (quadrantManifold 0).top
    have : Subsingleton (quadrantManifold 0).Carrier :=
      ⟨fun a b => Subtype.ext (funext fun i => Fin.elim0 i)⟩
    exact Finite.compactSpace
  connected_dom := by
    let _ := (quadrantManifold 0).top
    have : Subsingleton (quadrantManifold 0).Carrier :=
      ⟨fun a b => Subtype.ext (funext fun i => Fin.elim0 i)⟩
    have : Nonempty (quadrantManifold 0).Carrier := ⟨⟨0, fun i => Fin.elim0 i⟩⟩
    exact { isPreconnected_univ := Set.subsingleton_of_subsingleton.isPreconnected
            toNonempty := inferInstance }
  map _ := x
  smooth_map := ⟨continuous_const, fun _ _ ψ _ => by
    by_cases hx : x ∈ ψ.source
    · exact ⟨fun _ => ψ x,
        fun _ _ => ⟨univ, _, isOpen_univ, trivial, contDiffOn_const, fun _ _ => rfl⟩,
        fun _ _ => rfl⟩
    · exact ⟨0, fun _ ⟨_, hu, _⟩ => absurd hu.2 hx, fun _ hu => absurd hu.2 hx⟩⟩

lemma neglSub_zero_eq_bot (X : SmoothManifold) : NeglSub stdBdyFree 0 X = ⊥ := by
  refine sup_eq_bot_iff.mpr ⟨(Submodule.eq_bot_iff _).mpr fun c hc => ?_,
    (Submodule.eq_bot_iff _).mpr fun c hc => ?_⟩
  · refine Submodule.span_induction (fun _ h => ?_) rfl
      (fun _ _ _ _ h₁ h₂ => by simp [h₁, h₂]) (fun r _ _ h => by simp [h]) hc
    obtain ⟨s, ρ, hfree, _, _, _⟩ := h
    have := subsingleton_chainGen0 s
    have p := (@ConnectedSpace.toNonempty s.dom.Carrier s.dom.top s.connected_dom).some
    exact absurd (Subsingleton.elim (ρ.toFun p) p) (hfree p)
  · refine Submodule.span_induction (fun x hx => ?_) rfl
      (fun _ _ _ _ h₁ h₂ => by simp [h₁, h₂]) (fun r _ _ h => by simp [h]) hc
    exact hx.resolve_right fun ⟨j, _, _, hj, _⟩ => Nat.not_lt_zero j hj

noncomputable def gc0ToFinsupp (X : SmoothManifold) :
    GC stdBdyFree 0 X →ₗ[ZMod 2] (X.Carrier →₀ ZMod 2) :=
  Submodule.liftQ (NeglSub stdBdyFree 0 X)
    (Finsupp.linearCombination (ZMod 2) (Quot.lift
      (fun s : ChainGen 0 X => Finsupp.single (chainGen0Val s) (1 : ZMod 2))
      (fun _ _ h => by rw [(chainGen0_iso_iff _ _).mp h])))
    (fun c hc => by rw [neglSub_zero_eq_bot, Submodule.mem_bot] at hc; simp [hc])

lemma gc0ToFinsupp_injective (X : SmoothManifold) : Function.Injective (gc0ToFinsupp X) := by
  let inv : (X.Carrier →₀ ZMod 2) →ₗ[ZMod 2] GC stdBdyFree 0 X :=
    Finsupp.linearCombination (ZMod 2) fun x => classOf stdBdyFree (ptGen X x)
  have hli : Function.LeftInverse inv (gc0ToFinsupp X) := fun q =>
    Submodule.Quotient.induction_on _ q fun c =>
      Finsupp.induction c (by simp [gc0ToFinsupp, inv]) fun a r _ _ _ ih => by
        rw [Submodule.Quotient.mk_add, map_add, map_add, ih]; congr 1
        rw [show Finsupp.single a r = r • Finsupp.single a 1 from by simp,
          Submodule.Quotient.mk_smul, map_smul, map_smul]
        refine congr_arg (fun z : GC stdBdyFree 0 X => r • z) (Quot.inductionOn a fun s => ?_)
        simp only [gc0ToFinsupp, Submodule.liftQ_apply, Finsupp.linearCombination_single,
          one_smul, inv, classOf, singleGen]
        exact congr_arg Submodule.Quotient.mk (congr_arg (Finsupp.single · (1 : ZMod 2))
          (Quot.sound ((chainGen0_iso_iff _ _).mpr rfl)))
  exact hli.injective

lemma gc0ToFinsupp_push {X Y : SmoothManifold} (f : ManifoldSmoothMap X Y)
    (q : GC stdBdyFree 0 X) :
    gc0ToFinsupp Y (stdPush 0 f q) = Finsupp.lmapDomain (ZMod 2) (ZMod 2) f.toFun
      (gc0ToFinsupp X q) := by
  refine Submodule.Quotient.induction_on _ q fun c =>
    Finsupp.induction c (by simp) fun a r _ _ _ ih => ?_
  rw [Submodule.Quotient.mk_add, map_add, map_add, map_add, map_add, ih]; congr 1
  rw [show Finsupp.single a r = r • Finsupp.single a 1 from by simp,
    Submodule.Quotient.mk_smul, map_smul, map_smul, map_smul, map_smul]
  refine congr_arg (fun z : Y.Carrier →₀ ZMod 2 => r • z) (Quot.inductionOn a fun s => ?_)
  simp [gc0ToFinsupp, stdPush, pushFree, singleGen, chainGen0Val, pushGen]

noncomputable def finsuppTensorTo {α M : Type*} [AddCommMonoid M] [Module (ZMod 2) M] :
    TensorProduct (ZMod 2) (α →₀ ZMod 2) M →ₗ[ZMod 2] (α →₀ M) :=
  TensorProduct.lift (Finsupp.linearCombination (ZMod 2) fun a => Finsupp.lsingle a)

lemma finsuppTensorTo_injective {α M : Type*} [AddCommMonoid M] [Module (ZMod 2) M] :
    Function.Injective (finsuppTensorTo (α := α) (M := M)) := by
  let inv : (α →₀ M) →ₗ[ZMod 2] TensorProduct (ZMod 2) (α →₀ ZMod 2) M :=
    Finsupp.lsum (ZMod 2) fun a => TensorProduct.mk (ZMod 2) (α →₀ ZMod 2) M (Finsupp.single a 1)
  have hli : Function.LeftInverse inv finsuppTensorTo := fun u =>
    TensorProduct.induction_on u (by simp)
      (fun f m => Finsupp.induction f (by simp) fun a r _ _ _ ih => by
        rw [TensorProduct.add_tmul, map_add, map_add, ih]; congr 1
        rw [show Finsupp.single a r = r • Finsupp.single a 1 from by simp,
          ← TensorProduct.smul_tmul', map_smul, map_smul]
        simp [finsuppTensorTo, inv])
      (fun _ _ h₁ h₂ => by simp [map_add, h₁, h₂])
  exact hli.injective

lemma finsuppTensorTo_map {α M : Type*} [AddCommMonoid M] [Module (ZMod 2) M]
    (e : α ≃ α) (T : M →ₗ[ZMod 2] M) (u : TensorProduct (ZMod 2) (α →₀ ZMod 2) M) (a : α) :
    finsuppTensorTo (TensorProduct.map (Finsupp.lmapDomain (ZMod 2) (ZMod 2) e) T u) (e a) =
      T (finsuppTensorTo u a) := by
  classical
  refine TensorProduct.induction_on u (by simp)
    (fun f m => Finsupp.induction f (by simp) fun b r _ _ _ ih => ?_)
    (fun _ _ h₁ h₂ => by simp [map_add, h₁, h₂])
  rw [TensorProduct.add_tmul, map_add, map_add, Finsupp.add_apply, map_add,
    Finsupp.add_apply, map_add, ih]; congr 1
  rw [show Finsupp.single b r = r • Finsupp.single b 1 from by simp,
    ← TensorProduct.smul_tmul', map_smul, map_smul, Finsupp.smul_apply,
    map_smul, Finsupp.smul_apply, map_smul]
  congr 1
  simp only [TensorProduct.map_tmul, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
    finsuppTensorTo, TensorProduct.lift.tmul, Finsupp.linearCombination_single, one_smul,
    Finsupp.lsingle_apply, Finsupp.single_apply, e.injective.eq_iff, apply_ite T, map_zero]

lemma stdPush_rot_inv (k : ℕ) (φ : Real.Angle) (v : GC stdBdyFree k S1Man) :
    stdPush k (rotMan (-φ)) (stdPush k (rotMan φ) v) = v := by
  refine Submodule.Quotient.induction_on _ v fun c => congr_arg Submodule.Quotient.mk ?_
  refine Finsupp.induction c (by simp) fun a r _ _ _ ih => ?_
  rw [map_add, map_add, ih]; congr 1
  rw [show Finsupp.single a r = r • Finsupp.single a 1 from by simp, map_smul, map_smul]
  refine congr_arg (fun z : FreeGC k S1Man => r • z) (Quot.inductionOn a fun s => ?_)
  change pushFree k (rotMan (-φ)) (pushFree k (rotMan φ) (singleGen s)) = singleGen s
  rw [pushFree_single, pushFree_single]
  refine congr_arg (Finsupp.single · (1 : ZMod 2))
    (Quot.sound ⟨CornerDiffeo.refl s.dom, fun p => ?_⟩)
  let θ : Real.Angle := s.map p
  show θ = θ + φ + (-φ)
  simp

lemma infinite_s1 : Infinite Real.Angle := by
  refine Infinite.of_injective (fun n : ℕ => ((1 / ((n : ℝ) + 2) : ℝ) : Real.Angle)) fun m n h => ?_
  have hin : ∀ k : ℕ, (1 / ((k : ℝ) + 2) : ℝ) ∈ Ioo (0 : ℝ) 2 := fun k =>
    ⟨by positivity, lt_trans ((div_lt_one (by positivity)).mpr
      (by linarith [show (0 : ℝ) ≤ (k : ℝ) from Nat.cast_nonneg k])) one_lt_two⟩
  have hmem : ∀ k : ℕ, (1 / ((k : ℝ) + 2) : ℝ) ∈ Ioo (1 - 1 : ℝ) (1 + 1) := fun k =>
    ⟨by linarith [(hin k).1], by linarith [(hin k).2]⟩
  have heq := s1_coe_injOn 1 (hmem m) (hmem n) h
  have h1 : ((m : ℝ) + 2) = ((n : ℝ) + 2) := by
    have hm : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    field_simp at heq; linarith
  exact_mod_cast (by linarith : (m : ℝ) = (n : ℝ))

lemma rot_inv_tensor01_eq_zero
    (u : TensorProduct (ZMod 2) (GC stdBdyFree 0 S1Man) (GC stdBdyFree 1 S1Man))
    (hinv : ∀ φ : Real.Angle,
      TensorProduct.map (stdPush 0 (rotMan φ)) (stdPush 1 (rotMan φ)) u = u) : u = 0 := by
  let F : Real.Angle →₀ GC stdBdyFree 1 S1Man :=
    finsuppTensorTo (TensorProduct.map (gc0ToFinsupp S1Man) LinearMap.id u)
  have : Infinite Real.Angle := infinite_s1
  have hFinv : ∀ (φ a : Real.Angle), F (a + φ) = stdPush 1 (rotMan φ) (F a) := fun φ a => by
    let eφ : S1Man.Carrier ≃ S1Man.Carrier :=
      { toFun := fun x : Real.Angle => x + φ
        invFun := fun x : Real.Angle => x - φ
        left_inv := fun x : Real.Angle => add_sub_cancel_right x φ
        right_inv := fun x : Real.Angle => sub_add_cancel x φ }
    let id1 : GC stdBdyFree 1 S1Man →ₗ[ZMod 2] GC stdBdyFree 1 S1Man := LinearMap.id
    have h1 : TensorProduct.map (gc0ToFinsupp S1Man) id1
        (TensorProduct.map (stdPush 0 (rotMan φ)) (stdPush 1 (rotMan φ)) u) =
        TensorProduct.map (Finsupp.lmapDomain (ZMod 2) (ZMod 2) eφ)
          (stdPush 1 (rotMan φ)) (TensorProduct.map (gc0ToFinsupp S1Man) id1 u) := by
      rw [← LinearMap.comp_apply, ← LinearMap.comp_apply,
        ← TensorProduct.map_comp, ← TensorProduct.map_comp]
      have hcomp : (gc0ToFinsupp S1Man).comp (stdPush 0 (rotMan φ)) =
          (Finsupp.lmapDomain (ZMod 2) (ZMod 2) eφ).comp (gc0ToFinsupp S1Man) :=
        LinearMap.ext fun x => gc0ToFinsupp_push (rotMan φ) x
      rw [hcomp]; rfl
    have h2 : F (a + φ) = stdPush 1 (rotMan φ) (F a) := by
      have h2' := finsuppTensorTo_map eφ (stdPush 1 (rotMan φ))
        (TensorProduct.map (gc0ToFinsupp S1Man) id1 u) a
      rw [← h1, hinv φ] at h2'; exact h2'
    exact h2
  have hF0 : F = 0 := by
    by_contra hne
    obtain ⟨a₀, ha₀⟩ : ∃ a₀, F a₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hne (Finsupp.ext hall)
    have hall : ∀ x : Real.Angle, x ∈ F.support := fun x => Finsupp.mem_support_iff.mpr fun hx =>
      ha₀ (by
        have := congr_arg (stdPush 1 (rotMan (-(x - a₀)))) (hFinv (x - a₀) a₀)
        rw [add_sub_cancel, hx, map_zero, stdPush_rot_inv] at this; exact this.symm)
    exact Set.infinite_univ.not_finite (F.support.finite_toSet.subset fun x _ => hall x)
  have hinj_map : Function.Injective
      (TensorProduct.map (gc0ToFinsupp S1Man)
        (LinearMap.id : GC stdBdyFree 1 S1Man →ₗ[ZMod 2] GC stdBdyFree 1 S1Man)) := by
    let r0 : (S1Man.Carrier →₀ ZMod 2) →ₗ[ZMod 2] GC stdBdyFree 0 S1Man :=
      Finsupp.linearCombination (ZMod 2) fun x => classOf stdBdyFree (ptGen S1Man x)
    have hr0 : r0.comp (gc0ToFinsupp S1Man) = LinearMap.id :=
      LinearMap.ext fun q => Submodule.Quotient.induction_on _ q fun c =>
        Finsupp.induction c (by simp [r0, gc0ToFinsupp]) fun a r _ _ _ ih => by
          rw [Submodule.Quotient.mk_add, map_add, LinearMap.id_apply, ih]; congr 1
          rw [show Finsupp.single a r = r • Finsupp.single a 1 from by simp,
            Submodule.Quotient.mk_smul, map_smul]
          refine congr_arg (fun z : GC stdBdyFree 0 S1Man => r • z) (Quot.inductionOn a fun s => ?_)
          simp only [LinearMap.comp_apply, gc0ToFinsupp, Submodule.liftQ_apply,
            Finsupp.linearCombination_single, one_smul, r0, classOf, singleGen]
          exact congr_arg Submodule.Quotient.mk (congr_arg (Finsupp.single · (1 : ZMod 2))
            (Quot.sound ((chainGen0_iso_iff _ _).mpr rfl)))
    have hli : Function.LeftInverse
        (TensorProduct.map r0 (LinearMap.id : GC stdBdyFree 1 S1Man →ₗ[ZMod 2] GC stdBdyFree 1 S1Man))
        (TensorProduct.map (gc0ToFinsupp S1Man) LinearMap.id) := fun w => by
      rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, hr0, LinearMap.id_comp,
        TensorProduct.map_id, LinearMap.id_apply]
    exact hli.injective
  have hF0' : finsuppTensorTo (TensorProduct.map (gc0ToFinsupp S1Man)
      (LinearMap.id : GC stdBdyFree 1 S1Man →ₗ[ZMod 2] GC stdBdyFree 1 S1Man) u) =
      finsuppTensorTo 0 := hF0.trans (map_zero _).symm
  exact hinj_map ((finsuppTensorTo_injective hF0').trans (map_zero _).symm)

lemma no_alexanderWhitneyMap (AW : AlexanderWhitneyMap stdSystem) : False := by
  have := infinite_s1
  have haw0 : AW.aw S1Man S1Man 1 diagClass = 0 := by
    funext pq
    have hnat : ∀ φ : Real.Angle,
        TensorProduct.map (stdPush pq.1.1 (rotMan φ)) (stdPush pq.1.2 (rotMan φ))
          (AW.aw S1Man S1Man 1 diagClass pq) = AW.aw S1Man S1Man 1 diagClass pq := fun φ => by
      have h0 := congr_fun (AW.natural (rotMan φ) (rotMan φ) 1 diagClass) pq
      change TensorProduct.map (stdPush pq.1.1 (rotMan φ)) (stdPush pq.1.2 (rotMan φ))
          (AW.aw S1Man S1Man 1 diagClass pq) =
        AW.aw S1Man S1Man 1
          (stdPush 1 (stdProducts.mapProd (rotMan φ) (rotMan φ)) diagClass) pq at h0
      rwa [diagClass_rot_inv φ] at h0
    rcases pq with ⟨⟨p, q⟩, hpq⟩
    have hcases : (p = 0 ∧ q = 1) ∨ (p = 1 ∧ q = 0) := by omega
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact rot_inv_tensor01_eq_zero _ hnat
    · let sw := TensorProduct.comm (ZMod 2) (GC stdBdyFree 1 S1Man) (GC stdBdyFree 0 S1Man)
      apply sw.injective; change sw _ = sw 0; rw [map_zero]
      refine rot_inv_tensor01_eq_zero _ fun φ => ?_
      have hcomm : ∀ w, TensorProduct.map (stdPush 0 (rotMan φ)) (stdPush 1 (rotMan φ)) (sw w) =
          sw (TensorProduct.map (stdPush 1 (rotMan φ)) (stdPush 0 (rotMan φ)) w) := fun w =>
        TensorProduct.induction_on w (by simp) (fun _ _ => rfl)
          (fun _ _ h₁ h₂ => by simp [map_add, h₁, h₂])
      exact (hcomm _).trans (congr_arg sw (hnat φ))
  obtain ⟨H, _, hH⟩ := AW.right_homotopy_inv S1Man S1Man
  let z2 : GC stdBdyFree 2 (smoothProd S1Man S1Man) := H 1 diagClass
  let w1 : GC stdBdyFree 1 (smoothProd S1Man S1Man) := stdBdy 1 (smoothProd S1Man S1Man) z2
  let w0 : GC stdBdyFree 1 (smoothProd S1Man S1Man) :=
    H 0 (stdBdy 0 (smoothProd S1Man S1Man) diagClass)
  let rhs : GC stdBdyFree 1 (smoothProd S1Man S1Man) :=
    totalProd stdSystem S1Man S1Man 1 (AW.aw S1Man S1Man 1 diagClass)
  have h0b : w0 = 0 := by show H 0 _ = 0; rw [stdBdy_diagClass]; exact map_zero (H 0)
  have hrhs : rhs = 0 := by show totalProd stdSystem S1Man S1Man 1 _ = 0; rw [haw0, map_zero]
  have h1 : diagClass + (w1 + w0) = rhs := LinearMap.congr_fun (hH 0) diagClass
  rw [h0b, add_zero, hrhs] at h1
  have hdiag : stdBdy 1 (smoothProd S1Man S1Man) z2 = diagClass := by
    have h2 := congr_arg (diagClass + ·) h1
    have hself : diagClass + diagClass = 0 := by
      rw [← two_smul (ZMod 2) diagClass, show (2 : ZMod 2) = 0 from rfl, zero_smul]
    rw [← add_assoc, hself, zero_add, add_zero] at h2
    exact h2
  have hfund : stdBdy 1 S1Man (stdPush 2 (stdProducts.fst S1Man S1Man) z2) = fundS1 := by
    refine (stdSystem.push_bdy 1 (stdProducts.fst S1Man S1Man) z2).symm.trans ?_
    change stdPush 1 (stdProducts.fst S1Man S1Man)
      (stdBdy 1 (smoothProd S1Man S1Man) z2) = fundS1
    rw [hdiag, fst_diagClass]
  exact fundS1_not_boundary _ hfund

end Mo280636

/-- There is no associative natural Alexander-Whitney chain-homotopy inverse
`GC_*(X × Y) → GC_*(X) ⊗ GC_*(Y)` on Lipyanskiy's geometric chain complex `GC_*(X)`. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_280636.main) := fun h =>
  Mo280636.no_alexanderWhitneyMap
    (h Mo280636.stdProducts Mo280636.stdSystem Mo280636.stdProduct_isChainMap).some
