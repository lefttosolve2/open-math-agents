import OMAStatements.S_mo_504144
import Mathlib

/-!
# Disproof of MO 504144: Finite type subcomplex which is homology equivalent to the given one

Source: https://mathoverflow.net/questions/504144
-/

open CategoryTheory Simplicial Limits Opposite

namespace MO504144Proof

open OMA.S_mo_504144

/-! ### Part 1: Simplicial set `CascSSet K v₀ hasAlpha` -/

/-- Helper: constant `m`-simplex over a `0`-simplex `v₀ : K _⦋0⦌`. -/
def constSimplex {K : SSet.{0}} (v₀ : K _⦋0⦌) (m : ℕ) : K _⦋m⦌ :=
  K.map (SimplexCategory.const ⦋m⦌ ⦋0⦌ 0).op v₀

lemma map_constSimplex {K : SSet.{0}} (v₀ : K _⦋0⦌) {k m : ℕ} (g : ⦋k⦌ ⟶ ⦋m⦌) :
    K.map g.op (constSimplex v₀ m) = constSimplex v₀ k := by
  unfold constSimplex
  rw [← Functor.map_comp_apply, ← op_comp]
  congr 2

/-- Order-preserving projection from a monotone map `h : ⦋k⦌ ⟶ ⦋2⦌` onto `⦋1⦌`
sending elements `≤ a` to `0` and elements `> a` to `1`. -/
def projTwoToOne {k : ℕ} (h : ⦋k⦌ ⟶ ⦋2⦌) (a : Fin 3) : ⦋k⦌ ⟶ ⦋1⦌ :=
  SimplexCategory.Hom.mk
    ⟨fun i => if h.toOrderHom i ≤ a then 0 else 1, by
      intro i j hij
      dsimp
      by_cases h1 : h.toOrderHom i ≤ a <;> by_cases h2 : h.toOrderHom j ≤ a
      · simp [h1, h2]
      · simp [h1, h2]
      · exact (h1 (le_trans (h.toOrderHom.monotone hij) h2)).elim
      · simp [h1, h2]⟩

lemma projTwoToOne_apply {k : ℕ} (h : ⦋k⦌ ⟶ ⦋2⦌) (a : Fin 3) (i : Fin (k + 1)) :
    (projTwoToOne h a).toOrderHom i = if h.toOrderHom i ≤ a then 0 else 1 := rfl

lemma projTwoToOne_comp {j k : ℕ} (g : ⦋j⦌ ⟶ ⦋k⦌) (h : ⦋k⦌ ⟶ ⦋2⦌) (a : Fin 3) :
    g ≫ projTwoToOne h a = projTwoToOne (g ≫ h) a := by
  ext i
  rfl

lemma projTwoToOne_surj_of_miss0 {k : ℕ} (h : ⦋k⦌ ⟶ ⦋2⦌)
    (h1 : (1 : Fin 3) ∈ Set.range h.toOrderHom)
    (h2 : (2 : Fin 3) ∈ Set.range h.toOrderHom) :
    Function.Surjective (projTwoToOne h 1).toOrderHom := by
  intro y
  fin_cases y
  · obtain ⟨i, hi⟩ := h1
    exact ⟨i, by rw [projTwoToOne_apply, hi]; decide⟩
  · obtain ⟨i, hi⟩ := h2
    exact ⟨i, by rw [projTwoToOne_apply, hi]; decide⟩

lemma projTwoToOne_surj_of_miss1 {k : ℕ} (h : ⦋k⦌ ⟶ ⦋2⦌)
    (h0 : (0 : Fin 3) ∈ Set.range h.toOrderHom)
    (h2 : (2 : Fin 3) ∈ Set.range h.toOrderHom) :
    Function.Surjective (projTwoToOne h 0).toOrderHom := by
  intro y
  fin_cases y
  · obtain ⟨i, hi⟩ := h0
    exact ⟨i, by rw [projTwoToOne_apply, hi]; decide⟩
  · obtain ⟨i, hi⟩ := h2
    exact ⟨i, by rw [projTwoToOne_apply, hi]; decide⟩

lemma projTwoToOne_surj_of_miss2 {k : ℕ} (h : ⦋k⦌ ⟶ ⦋2⦌)
    (h0 : (0 : Fin 3) ∈ Set.range h.toOrderHom)
    (h1 : (1 : Fin 3) ∈ Set.range h.toOrderHom) :
    Function.Surjective (projTwoToOne h 0).toOrderHom := by
  intro y
  fin_cases y
  · obtain ⟨i, hi⟩ := h0
    exact ⟨i, by rw [projTwoToOne_apply, hi]; decide⟩
  · obtain ⟨i, hi⟩ := h1
    exact ⟨i, by rw [projTwoToOne_apply, hi]; decide⟩

lemma projTwoToOne_comp_delta0 {k : ℕ} (h : ⦋k⦌ ⟶ ⦋2⦌)
    (h0 : (0 : Fin 3) ∉ Set.range h.toOrderHom) :
    projTwoToOne h 1 ≫ SimplexCategory.δ (0 : Fin 3) = h := by
  apply SimplexCategory.Hom.ext
  ext i
  have hi : h.toOrderHom i ≠ 0 := fun heq => h0 ⟨i, heq⟩
  change ((SimplexCategory.δ (0 : Fin 3)).toOrderHom ((projTwoToOne h 1).toOrderHom i)).val =
    (h.toOrderHom i).val
  rw [projTwoToOne_apply]
  generalize hx : h.toOrderHom i = x at hi ⊢
  fin_cases x
  · exact (hi rfl).elim
  · decide
  · decide

lemma projTwoToOne_comp_delta1 {k : ℕ} (h : ⦋k⦌ ⟶ ⦋2⦌)
    (h1 : (1 : Fin 3) ∉ Set.range h.toOrderHom) :
    projTwoToOne h 0 ≫ SimplexCategory.δ (1 : Fin 3) = h := by
  apply SimplexCategory.Hom.ext
  ext i
  have hi : h.toOrderHom i ≠ 1 := fun heq => h1 ⟨i, heq⟩
  change ((SimplexCategory.δ (1 : Fin 3)).toOrderHom ((projTwoToOne h 0).toOrderHom i)).val =
    (h.toOrderHom i).val
  rw [projTwoToOne_apply]
  generalize hx : h.toOrderHom i = x at hi ⊢
  fin_cases x
  · decide
  · exact (hi rfl).elim
  · decide

lemma projTwoToOne_comp_delta2 {k : ℕ} (h : ⦋k⦌ ⟶ ⦋2⦌)
    (h2 : (2 : Fin 3) ∉ Set.range h.toOrderHom) :
    projTwoToOne h 0 ≫ SimplexCategory.δ (2 : Fin 3) = h := by
  apply SimplexCategory.Hom.ext
  ext i
  have hi : h.toOrderHom i ≠ 2 := fun heq => h2 ⟨i, heq⟩
  change ((SimplexCategory.δ (2 : Fin 3)).toOrderHom ((projTwoToOne h 0).toOrderHom i)).val =
    (h.toOrderHom i).val
  rw [projTwoToOne_apply]
  generalize hx : h.toOrderHom i = x at hi ⊢
  fin_cases x
  · decide
  · decide
  · exact (hi rfl).elim

lemma surj_fin3_iff {k : ℕ} (h : ⦋k⦌ ⟶ ⦋2⦌) :
    Function.Surjective h.toOrderHom ↔
      (0 : Fin 3) ∈ Set.range h.toOrderHom ∧
      (1 : Fin 3) ∈ Set.range h.toOrderHom ∧
      (2 : Fin 3) ∈ Set.range h.toOrderHom := by
  constructor
  · intro hs; exact ⟨hs 0, hs 1, hs 2⟩
  · rintro ⟨h0, h1, h2⟩ y
    fin_cases y
    · exact h0
    · exact h1
    · exact h2

/-- Simplices of `K ∨ X_tiny` (when `hasAlpha = false`) or `X_{S²}` (when `K = Δ[0]`,
`hasAlpha = true`). -/
inductive CascSimplex (K : SSet.{0}) (hasAlpha : Bool) (m : ℕ) : Type where
  | inl (x : K _⦋m⦌)
  | edge (n : ℕ) (f : ⦋m⦌ ⟶ ⦋1⦌) (hf : Function.Surjective f.toOrderHom)
  | tri (n : ℕ) (f : ⦋m⦌ ⟶ ⦋2⦌) (hf : Function.Surjective f.toOrderHom)
  | alpha (ha : hasAlpha = true) (f : ⦋m⦌ ⟶ ⦋2⦌) (hf : Function.Surjective f.toOrderHom)

/-- Map a `tri n` (with faces `d_0 = γ_{n+1}, d_1 = γ_{n+1}, d_2 = γ_n`) along `h : ⦋k⦌ ⟶ ⦋2⦌`. -/
noncomputable def mapTri {K : SSet.{0}} (v₀ : K _⦋0⦌) (hasAlpha : Bool)
    (n : ℕ) {k : ℕ} (h : ⦋k⦌ ⟶ ⦋2⦌) : CascSimplex K hasAlpha k := by
  classical
  exact
    if h0 : (0 : Fin 3) ∈ Set.range h.toOrderHom then
      if h1 : (1 : Fin 3) ∈ Set.range h.toOrderHom then
        if h2 : (2 : Fin 3) ∈ Set.range h.toOrderHom then
          CascSimplex.tri n h ((surj_fin3_iff h).2 ⟨h0, h1, h2⟩)
        else
          CascSimplex.edge n (projTwoToOne h 0) (projTwoToOne_surj_of_miss2 h h0 h1)
      else
        if h2 : (2 : Fin 3) ∈ Set.range h.toOrderHom then
          CascSimplex.edge (n + 1) (projTwoToOne h 0) (projTwoToOne_surj_of_miss1 h h0 h2)
        else
          CascSimplex.inl (constSimplex v₀ k)
    else
      if h1 : (1 : Fin 3) ∈ Set.range h.toOrderHom then
        if h2 : (2 : Fin 3) ∈ Set.range h.toOrderHom then
          CascSimplex.edge (n + 1) (projTwoToOne h 1) (projTwoToOne_surj_of_miss0 h h1 h2)
        else
          CascSimplex.inl (constSimplex v₀ k)
      else
        CascSimplex.inl (constSimplex v₀ k)

/-- Map `alpha` (with faces `d_0 = γ_0, d_1 = γ_0, d_2 = const v₀`) along `h : ⦋k⦌ ⟶ ⦋2⦌`. -/
noncomputable def mapAlpha {K : SSet.{0}} (v₀ : K _⦋0⦌) {hasAlpha : Bool}
    (ha : hasAlpha = true) {k : ℕ} (h : ⦋k⦌ ⟶ ⦋2⦌) : CascSimplex K hasAlpha k := by
  classical
  exact
    if h0 : (0 : Fin 3) ∈ Set.range h.toOrderHom then
      if h1 : (1 : Fin 3) ∈ Set.range h.toOrderHom then
        if h2 : (2 : Fin 3) ∈ Set.range h.toOrderHom then
          CascSimplex.alpha ha h ((surj_fin3_iff h).2 ⟨h0, h1, h2⟩)
        else
          CascSimplex.inl (constSimplex v₀ k)
      else
        if h2 : (2 : Fin 3) ∈ Set.range h.toOrderHom then
          CascSimplex.edge 0 (projTwoToOne h 0) (projTwoToOne_surj_of_miss1 h h0 h2)
        else
          CascSimplex.inl (constSimplex v₀ k)
    else
      if h1 : (1 : Fin 3) ∈ Set.range h.toOrderHom then
        if h2 : (2 : Fin 3) ∈ Set.range h.toOrderHom then
          CascSimplex.edge 0 (projTwoToOne h 1) (projTwoToOne_surj_of_miss0 h h1 h2)
        else
          CascSimplex.inl (constSimplex v₀ k)
      else
        CascSimplex.inl (constSimplex v₀ k)

/-- Map an `edge n` along `h : ⦋k⦌ ⟶ ⦋1⦌`. -/
noncomputable def mapEdge {K : SSet.{0}} (v₀ : K _⦋0⦌) (hasAlpha : Bool)
    (n : ℕ) {k : ℕ} (h : ⦋k⦌ ⟶ ⦋1⦌) : CascSimplex K hasAlpha k := by
  classical
  exact
    if hs : Function.Surjective h.toOrderHom then
      CascSimplex.edge n h hs
    else
      CascSimplex.inl (constSimplex v₀ k)

/-- Functorial action on `CascSimplex`. -/
noncomputable def cascMap {K : SSet.{0}} (v₀ : K _⦋0⦌) (hasAlpha : Bool)
    {k m : ℕ} (g : ⦋k⦌ ⟶ ⦋m⦌) (x : CascSimplex K hasAlpha m) : CascSimplex K hasAlpha k :=
  match x with
  | .inl y => .inl (K.map g.op y)
  | .edge n f _ => mapEdge v₀ hasAlpha n (g ≫ f)
  | .tri n f _ => mapTri v₀ hasAlpha n (g ≫ f)
  | .alpha ha f _ => mapAlpha v₀ ha (g ≫ f)

lemma cascMap_mapEdge {K : SSet.{0}} (v₀ : K _⦋0⦌) (hasAlpha : Bool)
    (n : ℕ) {j k : ℕ} (g : ⦋j⦌ ⟶ ⦋k⦌) (h : ⦋k⦌ ⟶ ⦋1⦌) :
    cascMap v₀ hasAlpha g (mapEdge v₀ hasAlpha n h) = mapEdge v₀ hasAlpha n (g ≫ h) := by
  classical
  by_cases hs : Function.Surjective h.toOrderHom
  · simp only [mapEdge, hs, ↓reduceDIte, cascMap]
  · have hns : ¬ Function.Surjective (g ≫ h).toOrderHom := by
      intro hcomp
      apply hs
      intro y
      obtain ⟨i, hi⟩ := hcomp y
      exact ⟨g.toOrderHom i, hi⟩
    simp only [mapEdge, hs, hns, ↓reduceDIte, cascMap, map_constSimplex]

lemma mem_range_comp_of_miss {j k : ℕ} (g : ⦋j⦌ ⟶ ⦋k⦌) (h : ⦋k⦌ ⟶ ⦋2⦌) (y : Fin 3)
    (hy : y ∉ Set.range h.toOrderHom) :
    y ∉ Set.range (g ≫ h).toOrderHom := by
  rintro ⟨i, hi⟩
  exact hy ⟨g.toOrderHom i, hi⟩

lemma surj_proj_miss2_iff {j k : ℕ} (g : ⦋j⦌ ⟶ ⦋k⦌) (h : ⦋k⦌ ⟶ ⦋2⦌)
    (h2 : (2 : Fin 3) ∉ Set.range h.toOrderHom) :
    Function.Surjective (g ≫ projTwoToOne h 0).toOrderHom ↔
      (0 : Fin 3) ∈ Set.range (g ≫ h).toOrderHom ∧
      (1 : Fin 3) ∈ Set.range (g ≫ h).toOrderHom := by
  rw [projTwoToOne_comp]
  constructor
  · intro hs
    obtain ⟨i0, hi0⟩ := hs 0
    obtain ⟨i1, hi1⟩ := hs 1
    rw [projTwoToOne_apply] at hi0 hi1
    constructor
    · refine ⟨i0, ?_⟩
      generalize hx : (g ≫ h).toOrderHom i0 = x at hi0 ⊢
      fin_cases x
      · rfl
      · exact absurd hi0 (by decide)
      · exact absurd hi0 (by decide)
    · refine ⟨i1, ?_⟩
      have hne2 : (g ≫ h).toOrderHom i1 ≠ 2 := fun heq => h2 ⟨g.toOrderHom i1, heq⟩
      generalize hx : (g ≫ h).toOrderHom i1 = x at hi1 hne2 ⊢
      fin_cases x
      · exact absurd hi1 (by decide)
      · rfl
      · exact (hne2 rfl).elim
  · rintro ⟨h0, h1⟩
    exact projTwoToOne_surj_of_miss2 (g ≫ h) h0 h1

lemma surj_proj_miss1_iff {j k : ℕ} (g : ⦋j⦌ ⟶ ⦋k⦌) (h : ⦋k⦌ ⟶ ⦋2⦌)
    (h1 : (1 : Fin 3) ∉ Set.range h.toOrderHom) :
    Function.Surjective (g ≫ projTwoToOne h 0).toOrderHom ↔
      (0 : Fin 3) ∈ Set.range (g ≫ h).toOrderHom ∧
      (2 : Fin 3) ∈ Set.range (g ≫ h).toOrderHom := by
  rw [projTwoToOne_comp]
  constructor
  · intro hs
    obtain ⟨i0, hi0⟩ := hs 0
    obtain ⟨i2, hi2⟩ := hs 1
    rw [projTwoToOne_apply] at hi0 hi2
    constructor
    · refine ⟨i0, ?_⟩
      generalize hx : (g ≫ h).toOrderHom i0 = x at hi0 ⊢
      fin_cases x
      · rfl
      · exact absurd hi0 (by decide)
      · exact absurd hi0 (by decide)
    · refine ⟨i2, ?_⟩
      have hne1 : (g ≫ h).toOrderHom i2 ≠ 1 := fun heq => h1 ⟨g.toOrderHom i2, heq⟩
      generalize hx : (g ≫ h).toOrderHom i2 = x at hi2 hne1 ⊢
      fin_cases x
      · exact absurd hi2 (by decide)
      · exact (hne1 rfl).elim
      · rfl
  · rintro ⟨h0, h2⟩
    exact projTwoToOne_surj_of_miss1 (g ≫ h) h0 h2

lemma surj_proj_miss0_iff {j k : ℕ} (g : ⦋j⦌ ⟶ ⦋k⦌) (h : ⦋k⦌ ⟶ ⦋2⦌)
    (h0 : (0 : Fin 3) ∉ Set.range h.toOrderHom) :
    Function.Surjective (g ≫ projTwoToOne h 1).toOrderHom ↔
      (1 : Fin 3) ∈ Set.range (g ≫ h).toOrderHom ∧
      (2 : Fin 3) ∈ Set.range (g ≫ h).toOrderHom := by
  rw [projTwoToOne_comp]
  constructor
  · intro hs
    obtain ⟨i1, hi1⟩ := hs 0
    obtain ⟨i2, hi2⟩ := hs 1
    rw [projTwoToOne_apply] at hi1 hi2
    constructor
    · refine ⟨i1, ?_⟩
      have hne0 : (g ≫ h).toOrderHom i1 ≠ 0 := fun heq => h0 ⟨g.toOrderHom i1, heq⟩
      generalize hx : (g ≫ h).toOrderHom i1 = x at hi1 hne0 ⊢
      fin_cases x
      · exact (hne0 rfl).elim
      · rfl
      · exact absurd hi1 (by decide)
    · refine ⟨i2, ?_⟩
      generalize hx : (g ≫ h).toOrderHom i2 = x at hi2 ⊢
      fin_cases x
      · exact absurd hi2 (by decide)
      · exact absurd hi2 (by decide)
      · rfl
  · rintro ⟨h1, h2⟩
    exact projTwoToOne_surj_of_miss0 (g ≫ h) h1 h2

lemma cascMap_mapTri {K : SSet.{0}} (v₀ : K _⦋0⦌) (hasAlpha : Bool)
    (n : ℕ) {j k : ℕ} (g : ⦋j⦌ ⟶ ⦋k⦌) (h : ⦋k⦌ ⟶ ⦋2⦌) :
    cascMap v₀ hasAlpha g (mapTri v₀ hasAlpha n h) = mapTri v₀ hasAlpha n (g ≫ h) := by
  classical
  by_cases h0 : (0 : Fin 3) ∈ Set.range h.toOrderHom <;>
    by_cases h1 : (1 : Fin 3) ∈ Set.range h.toOrderHom <;>
    by_cases h2 : (2 : Fin 3) ∈ Set.range h.toOrderHom
  · simp only [mapTri, h0, h1, h2, ↓reduceDIte, cascMap]
  · have h2c := mem_range_comp_of_miss g h 2 h2
    rw [show mapTri v₀ hasAlpha n h =
        CascSimplex.edge n (projTwoToOne h 0) (projTwoToOne_surj_of_miss2 h h0 h1) by
      simp only [mapTri, h0, h1, h2, ↓reduceDIte]]
    dsimp only [cascMap, mapEdge]
    have hs := surj_proj_miss2_iff g h h2
    rw [projTwoToOne_comp] at hs ⊢
    by_cases g0 : (0 : Fin 3) ∈ Set.range (g ≫ h).toOrderHom <;>
      by_cases g1 : (1 : Fin 3) ∈ Set.range (g ≫ h).toOrderHom <;>
      simp only [mapTri, g0, g1, h2c, hs, and_self, and_false, false_and, ↓reduceDIte]
  · have h1c := mem_range_comp_of_miss g h 1 h1
    rw [show mapTri v₀ hasAlpha n h =
        CascSimplex.edge (n + 1) (projTwoToOne h 0) (projTwoToOne_surj_of_miss1 h h0 h2) by
      simp only [mapTri, h0, h1, h2, ↓reduceDIte]]
    dsimp only [cascMap, mapEdge]
    have hs := surj_proj_miss1_iff g h h1
    rw [projTwoToOne_comp] at hs ⊢
    by_cases g0 : (0 : Fin 3) ∈ Set.range (g ≫ h).toOrderHom <;>
      by_cases g2 : (2 : Fin 3) ∈ Set.range (g ≫ h).toOrderHom <;>
      simp only [mapTri, g0, h1c, g2, hs, and_self, and_false, false_and, ↓reduceDIte]
  · have h1c := mem_range_comp_of_miss g h 1 h1
    have h2c := mem_range_comp_of_miss g h 2 h2
    rw [show mapTri v₀ hasAlpha n h = CascSimplex.inl (constSimplex v₀ k) by
      simp only [mapTri, h0, h1, h2, ↓reduceDIte]]
    by_cases g0 : (0 : Fin 3) ∈ Set.range (g ≫ h).toOrderHom <;>
      simp only [cascMap, map_constSimplex, mapTri, g0, h1c, h2c, ↓reduceDIte]
  · have h0c := mem_range_comp_of_miss g h 0 h0
    rw [show mapTri v₀ hasAlpha n h =
        CascSimplex.edge (n + 1) (projTwoToOne h 1) (projTwoToOne_surj_of_miss0 h h1 h2) by
      simp only [mapTri, h0, h1, h2, ↓reduceDIte]]
    dsimp only [cascMap, mapEdge]
    have hs := surj_proj_miss0_iff g h h0
    rw [projTwoToOne_comp] at hs ⊢
    by_cases g1 : (1 : Fin 3) ∈ Set.range (g ≫ h).toOrderHom <;>
      by_cases g2 : (2 : Fin 3) ∈ Set.range (g ≫ h).toOrderHom <;>
      simp only [mapTri, h0c, g1, g2, hs, and_self, and_false, false_and, ↓reduceDIte]
  · have h0c := mem_range_comp_of_miss g h 0 h0
    have h2c := mem_range_comp_of_miss g h 2 h2
    rw [show mapTri v₀ hasAlpha n h = CascSimplex.inl (constSimplex v₀ k) by
      simp only [mapTri, h0, h1, h2, ↓reduceDIte]]
    by_cases g1 : (1 : Fin 3) ∈ Set.range (g ≫ h).toOrderHom <;>
      simp only [cascMap, map_constSimplex, mapTri, h0c, g1, h2c, ↓reduceDIte]
  · have h0c := mem_range_comp_of_miss g h 0 h0
    have h1c := mem_range_comp_of_miss g h 1 h1
    rw [show mapTri v₀ hasAlpha n h = CascSimplex.inl (constSimplex v₀ k) by
      simp only [mapTri, h0, h1, ↓reduceDIte]]
    simp only [cascMap, map_constSimplex, mapTri, h0c, h1c, ↓reduceDIte]
  · have h0c := mem_range_comp_of_miss g h 0 h0
    have h1c := mem_range_comp_of_miss g h 1 h1
    rw [show mapTri v₀ hasAlpha n h = CascSimplex.inl (constSimplex v₀ k) by
      simp only [mapTri, h0, h1, ↓reduceDIte]]
    simp only [cascMap, map_constSimplex, mapTri, h0c, h1c, ↓reduceDIte]

lemma cascMap_mapAlpha {K : SSet.{0}} (v₀ : K _⦋0⦌) {hasAlpha : Bool}
    (ha : hasAlpha = true) {j k : ℕ} (g : ⦋j⦌ ⟶ ⦋k⦌) (h : ⦋k⦌ ⟶ ⦋2⦌) :
    cascMap v₀ hasAlpha g (mapAlpha v₀ ha h) = mapAlpha v₀ ha (g ≫ h) := by
  classical
  by_cases h0 : (0 : Fin 3) ∈ Set.range h.toOrderHom <;>
    by_cases h1 : (1 : Fin 3) ∈ Set.range h.toOrderHom <;>
    by_cases h2 : (2 : Fin 3) ∈ Set.range h.toOrderHom
  · simp only [mapAlpha, h0, h1, h2, ↓reduceDIte, cascMap]
  · have h2c := mem_range_comp_of_miss g h 2 h2
    rw [show mapAlpha v₀ ha h = CascSimplex.inl (constSimplex v₀ k) by
      simp only [mapAlpha, h0, h1, h2, ↓reduceDIte]]
    by_cases g0 : (0 : Fin 3) ∈ Set.range (g ≫ h).toOrderHom <;>
      by_cases g1 : (1 : Fin 3) ∈ Set.range (g ≫ h).toOrderHom <;>
      simp only [cascMap, map_constSimplex, mapAlpha, g0, g1, h2c, ↓reduceDIte]
  · have h1c := mem_range_comp_of_miss g h 1 h1
    rw [show mapAlpha v₀ ha h =
        CascSimplex.edge 0 (projTwoToOne h 0) (projTwoToOne_surj_of_miss1 h h0 h2) by
      simp only [mapAlpha, h0, h1, h2, ↓reduceDIte]]
    dsimp only [cascMap, mapEdge]
    have hs := surj_proj_miss1_iff g h h1
    rw [projTwoToOne_comp] at hs ⊢
    by_cases g0 : (0 : Fin 3) ∈ Set.range (g ≫ h).toOrderHom <;>
      by_cases g2 : (2 : Fin 3) ∈ Set.range (g ≫ h).toOrderHom <;>
      simp only [mapAlpha, g0, h1c, g2, hs, and_self, and_false, false_and, ↓reduceDIte]
  · have h1c := mem_range_comp_of_miss g h 1 h1
    have h2c := mem_range_comp_of_miss g h 2 h2
    rw [show mapAlpha v₀ ha h = CascSimplex.inl (constSimplex v₀ k) by
      simp only [mapAlpha, h0, h1, h2, ↓reduceDIte]]
    by_cases g0 : (0 : Fin 3) ∈ Set.range (g ≫ h).toOrderHom <;>
      simp only [cascMap, map_constSimplex, mapAlpha, g0, h1c, h2c, ↓reduceDIte]
  · have h0c := mem_range_comp_of_miss g h 0 h0
    rw [show mapAlpha v₀ ha h =
        CascSimplex.edge 0 (projTwoToOne h 1) (projTwoToOne_surj_of_miss0 h h1 h2) by
      simp only [mapAlpha, h0, h1, h2, ↓reduceDIte]]
    dsimp only [cascMap, mapEdge]
    have hs := surj_proj_miss0_iff g h h0
    rw [projTwoToOne_comp] at hs ⊢
    by_cases g1 : (1 : Fin 3) ∈ Set.range (g ≫ h).toOrderHom <;>
      by_cases g2 : (2 : Fin 3) ∈ Set.range (g ≫ h).toOrderHom <;>
      simp only [mapAlpha, h0c, g1, g2, hs, and_self, and_false, false_and, ↓reduceDIte]
  · have h0c := mem_range_comp_of_miss g h 0 h0
    have h2c := mem_range_comp_of_miss g h 2 h2
    rw [show mapAlpha v₀ ha h = CascSimplex.inl (constSimplex v₀ k) by
      simp only [mapAlpha, h0, h1, h2, ↓reduceDIte]]
    by_cases g1 : (1 : Fin 3) ∈ Set.range (g ≫ h).toOrderHom <;>
      simp only [cascMap, map_constSimplex, mapAlpha, h0c, g1, h2c, ↓reduceDIte]
  · have h0c := mem_range_comp_of_miss g h 0 h0
    have h1c := mem_range_comp_of_miss g h 1 h1
    rw [show mapAlpha v₀ ha h = CascSimplex.inl (constSimplex v₀ k) by
      simp only [mapAlpha, h0, h1, ↓reduceDIte]]
    simp only [cascMap, map_constSimplex, mapAlpha, h0c, h1c, ↓reduceDIte]
  · have h0c := mem_range_comp_of_miss g h 0 h0
    have h1c := mem_range_comp_of_miss g h 1 h1
    rw [show mapAlpha v₀ ha h = CascSimplex.inl (constSimplex v₀ k) by
      simp only [mapAlpha, h0, h1, ↓reduceDIte]]
    simp only [cascMap, map_constSimplex, mapAlpha, h0c, h1c, ↓reduceDIte]

/-- The simplicial set `CascSSet K v₀ hasAlpha`. -/
noncomputable def CascSSet (K : SSet.{0}) (v₀ : K _⦋0⦌) (hasAlpha : Bool) : SSet.{0} where
  obj n := CascSimplex K hasAlpha n.unop.len
  map {m k} g := TypeCat.ofHom (cascMap v₀ hasAlpha g.unop)
  map_id n := by
    ext x
    change cascMap v₀ hasAlpha (𝟙 n.unop) x = x
    cases x with
    | inl y => simp [cascMap]
    | edge r f hf =>
      simp [cascMap, mapEdge, hf]
    | tri r f hf =>
      have ⟨h0, h1, h2⟩ := (surj_fin3_iff f).1 hf
      simp [cascMap, mapTri, h0, h1, h2]
    | alpha ha f hf =>
      have ⟨h0, h1, h2⟩ := (surj_fin3_iff f).1 hf
      simp [cascMap, mapAlpha, h0, h1, h2]
  map_comp {m k j} g₁ g₂ := by
    ext x
    change cascMap v₀ hasAlpha (g₂.unop ≫ g₁.unop) x =
      cascMap v₀ hasAlpha g₂.unop (cascMap v₀ hasAlpha g₁.unop x)
    cases x with
    | inl y => simp [cascMap]
    | edge r f _ =>
      rw [cascMap, cascMap, cascMap_mapEdge, Category.assoc]
    | tri r f _ =>
      rw [cascMap, cascMap, cascMap_mapTri, Category.assoc]
    | alpha ha f _ =>
      rw [cascMap, cascMap, cascMap_mapAlpha, Category.assoc]

/-- Canonical non-degenerate `1`-simplex `γ_n`. -/
def gammaSimplex {K : SSet.{0}} (v₀ : K _⦋0⦌) (hasAlpha : Bool) (n : ℕ) :
    (CascSSet K v₀ hasAlpha) _⦋1⦌ :=
  CascSimplex.edge n (𝟙 ⦋1⦌) (fun y => ⟨y, rfl⟩)

/-- Canonical non-degenerate `2`-simplex `σ_n`. -/
def sigmaSimplex {K : SSet.{0}} (v₀ : K _⦋0⦌) (hasAlpha : Bool) (n : ℕ) :
    (CascSSet K v₀ hasAlpha) _⦋2⦌ :=
  CascSimplex.tri n (𝟙 ⦋2⦌) (fun y => ⟨y, rfl⟩)

/-- Canonical non-degenerate `2`-simplex `α` (when `hasAlpha = true`). -/
def alphaSimplex {K : SSet.{0}} (v₀ : K _⦋0⦌) : (CascSSet K v₀ true) _⦋2⦌ :=
  CascSimplex.alpha rfl (𝟙 ⦋2⦌) (fun y => ⟨y, rfl⟩)

lemma cascSSet_countable (K : SSet.{0}) [K.Finite] (v₀ : K _⦋0⦌) (hasAlpha : Bool) :
    IsCountable (CascSSet K v₀ hasAlpha) := by
  intro m
  let enc (x : (CascSSet K v₀ hasAlpha) _⦋m⦌) :
      K _⦋m⦌ ⊕ (ℕ × (⦋m⦌ ⟶ ⦋1⦌)) ⊕ (ℕ × (⦋m⦌ ⟶ ⦋2⦌)) ⊕ (⦋m⦌ ⟶ ⦋2⦌) :=
    match (x : CascSimplex K hasAlpha m) with
    | .inl y => Sum.inl y
    | .edge n f _ => Sum.inr (Sum.inl (n, f))
    | .tri n f _ => Sum.inr (Sum.inr (Sum.inl (n, f)))
    | .alpha _ f _ => Sum.inr (Sum.inr (Sum.inr f))
  have hinj : Function.Injective enc := by
    intro a b h
    cases a <;> cases b <;> simp [enc] at h
    · exact congrArg CascSimplex.inl h
    · rcases h with ⟨rfl, rfl⟩; rfl
    · rcases h with ⟨rfl, rfl⟩; rfl
    · subst h; rfl
  have : Finite (⦋m⦌ ⟶ ⦋1⦌) := Finite.of_injective
    (fun f => (f.toOrderHom : Fin (m + 1) → Fin 2))
    (fun f g h => SimplexCategory.Hom.ext f g (OrderHom.ext _ _ h))
  have : Finite (⦋m⦌ ⟶ ⦋2⦌) := Finite.of_injective
    (fun f => (f.toOrderHom : Fin (m + 1) → Fin 3))
    (fun f g h => SimplexCategory.Hom.ext f g (OrderHom.ext _ _ h))
  exact Function.Injective.countable hinj

/-! ### Part 2: Face computations and the 1-cocycle / 2-cocycle obstructions -/

lemma delta_gamma {K : SSet.{0}} (v₀ : K _⦋0⦌) (hasAlpha : Bool) (n : ℕ) (i : Fin 2) :
    (CascSSet K v₀ hasAlpha).δ i (gammaSimplex v₀ hasAlpha n) =
      (CascSimplex.inl (constSimplex v₀ 0) : (CascSSet K v₀ hasAlpha) _⦋0⦌) := by
  dsimp only [SimplicialObject.δ, CascSSet, gammaSimplex]
  change mapEdge v₀ hasAlpha n (SimplexCategory.δ i ≫ 𝟙 ⦋1⦌) = _
  rw [Category.comp_id]
  unfold mapEdge
  have hns : ¬ Function.Surjective (SimplexCategory.δ i).toOrderHom := by
    intro hs
    obtain ⟨j, hj⟩ := hs i
    fin_cases j
    fin_cases i <;> simp [SimplexCategory.δ] at hj
  simp [hns]

lemma delta0_sigma {K : SSet.{0}} (v₀ : K _⦋0⦌) (hasAlpha : Bool) (n : ℕ) :
    (CascSSet K v₀ hasAlpha).δ 0 (sigmaSimplex v₀ hasAlpha n) =
      gammaSimplex v₀ hasAlpha (n + 1) := by
  dsimp only [SimplicialObject.δ, CascSSet, sigmaSimplex]
  change mapTri v₀ hasAlpha n (SimplexCategory.δ (0 : Fin 3) ≫ 𝟙 ⦋2⦌) = _
  rw [Category.comp_id]
  have h0 : (0 : Fin 3) ∉ Set.range (SimplexCategory.δ (0 : Fin 3)).toOrderHom := by
    rintro ⟨i, hi⟩; fin_cases i <;> simp [SimplexCategory.δ] at hi
  have h1 : (1 : Fin 3) ∈ Set.range (SimplexCategory.δ (0 : Fin 3)).toOrderHom :=
    ⟨0, by simp [SimplexCategory.δ]⟩
  have h2 : (2 : Fin 3) ∈ Set.range (SimplexCategory.δ (0 : Fin 3)).toOrderHom :=
    ⟨1, by simp [SimplexCategory.δ]⟩
  have hp : projTwoToOne (SimplexCategory.δ (0 : Fin 3)) 1 = 𝟙 ⦋1⦌ := by
    apply SimplexCategory.Hom.ext; ext i
    change ((projTwoToOne (SimplexCategory.δ (0 : Fin 3)) 1).toOrderHom i).val = i.val
    rw [projTwoToOne_apply]; fin_cases i <;> decide
  simp [mapTri, h0, h1, h2, hp, gammaSimplex]

lemma delta1_sigma {K : SSet.{0}} (v₀ : K _⦋0⦌) (hasAlpha : Bool) (n : ℕ) :
    (CascSSet K v₀ hasAlpha).δ 1 (sigmaSimplex v₀ hasAlpha n) =
      gammaSimplex v₀ hasAlpha (n + 1) := by
  dsimp only [SimplicialObject.δ, CascSSet, sigmaSimplex]
  change mapTri v₀ hasAlpha n (SimplexCategory.δ (1 : Fin 3) ≫ 𝟙 ⦋2⦌) = _
  rw [Category.comp_id]
  have h0 : (0 : Fin 3) ∈ Set.range (SimplexCategory.δ (1 : Fin 3)).toOrderHom :=
    ⟨0, by simp [SimplexCategory.δ]⟩
  have h1 : (1 : Fin 3) ∉ Set.range (SimplexCategory.δ (1 : Fin 3)).toOrderHom := by
    rintro ⟨i, hi⟩; fin_cases i <;> simp [SimplexCategory.δ] at hi
  have h2 : (2 : Fin 3) ∈ Set.range (SimplexCategory.δ (1 : Fin 3)).toOrderHom :=
    ⟨1, by simp [SimplexCategory.δ]⟩
  have hp : projTwoToOne (SimplexCategory.δ (1 : Fin 3)) 0 = 𝟙 ⦋1⦌ := by
    apply SimplexCategory.Hom.ext; ext i
    change ((projTwoToOne (SimplexCategory.δ (1 : Fin 3)) 0).toOrderHom i).val = i.val
    rw [projTwoToOne_apply]; fin_cases i <;> decide
  simp [mapTri, h0, h1, h2, hp, gammaSimplex]

lemma delta2_sigma {K : SSet.{0}} (v₀ : K _⦋0⦌) (hasAlpha : Bool) (n : ℕ) :
    (CascSSet K v₀ hasAlpha).δ 2 (sigmaSimplex v₀ hasAlpha n) =
      gammaSimplex v₀ hasAlpha n := by
  dsimp only [SimplicialObject.δ, CascSSet, sigmaSimplex]
  change mapTri v₀ hasAlpha n (SimplexCategory.δ (2 : Fin 3) ≫ 𝟙 ⦋2⦌) = _
  rw [Category.comp_id]
  have h0 : (0 : Fin 3) ∈ Set.range (SimplexCategory.δ (2 : Fin 3)).toOrderHom :=
    ⟨0, by simp [SimplexCategory.δ]⟩
  have h1 : (1 : Fin 3) ∈ Set.range (SimplexCategory.δ (2 : Fin 3)).toOrderHom :=
    ⟨1, by decide⟩
  have h2 : (2 : Fin 3) ∉ Set.range (SimplexCategory.δ (2 : Fin 3)).toOrderHom := by
    rintro ⟨i, hi⟩; fin_cases i <;> simp [SimplexCategory.δ] at hi
  have hp : projTwoToOne (SimplexCategory.δ (2 : Fin 3)) 0 = 𝟙 ⦋1⦌ := by
    apply SimplexCategory.Hom.ext; ext i
    change ((projTwoToOne (SimplexCategory.δ (2 : Fin 3)) 0).toOrderHom i).val = i.val
    rw [projTwoToOne_apply]; fin_cases i <;> decide
  simp [mapTri, h0, h1, h2, hp, gammaSimplex]

lemma delta0_alpha {K : SSet.{0}} (v₀ : K _⦋0⦌) :
    (CascSSet K v₀ true).δ 0 (alphaSimplex v₀) = gammaSimplex v₀ true 0 := by
  dsimp only [SimplicialObject.δ, CascSSet, alphaSimplex]
  change mapAlpha v₀ rfl (SimplexCategory.δ (0 : Fin 3) ≫ 𝟙 ⦋2⦌) = _
  rw [Category.comp_id]
  have h0 : (0 : Fin 3) ∉ Set.range (SimplexCategory.δ (0 : Fin 3)).toOrderHom := by
    rintro ⟨i, hi⟩; fin_cases i <;> simp [SimplexCategory.δ] at hi
  have h1 : (1 : Fin 3) ∈ Set.range (SimplexCategory.δ (0 : Fin 3)).toOrderHom :=
    ⟨0, by simp [SimplexCategory.δ]⟩
  have h2 : (2 : Fin 3) ∈ Set.range (SimplexCategory.δ (0 : Fin 3)).toOrderHom :=
    ⟨1, by simp [SimplexCategory.δ]⟩
  have hp : projTwoToOne (SimplexCategory.δ (0 : Fin 3)) 1 = 𝟙 ⦋1⦌ := by
    apply SimplexCategory.Hom.ext; ext i
    change ((projTwoToOne (SimplexCategory.δ (0 : Fin 3)) 1).toOrderHom i).val = i.val
    rw [projTwoToOne_apply]; fin_cases i <;> decide
  simp [mapAlpha, h0, h1, h2, hp, gammaSimplex]

lemma delta1_alpha {K : SSet.{0}} (v₀ : K _⦋0⦌) :
    (CascSSet K v₀ true).δ 1 (alphaSimplex v₀) = gammaSimplex v₀ true 0 := by
  dsimp only [SimplicialObject.δ, CascSSet, alphaSimplex]
  change mapAlpha v₀ rfl (SimplexCategory.δ (1 : Fin 3) ≫ 𝟙 ⦋2⦌) = _
  rw [Category.comp_id]
  have h0 : (0 : Fin 3) ∈ Set.range (SimplexCategory.δ (1 : Fin 3)).toOrderHom :=
    ⟨0, by simp [SimplexCategory.δ]⟩
  have h1 : (1 : Fin 3) ∉ Set.range (SimplexCategory.δ (1 : Fin 3)).toOrderHom := by
    rintro ⟨i, hi⟩; fin_cases i <;> simp [SimplexCategory.δ] at hi
  have h2 : (2 : Fin 3) ∈ Set.range (SimplexCategory.δ (1 : Fin 3)).toOrderHom :=
    ⟨1, by simp [SimplexCategory.δ]⟩
  have hp : projTwoToOne (SimplexCategory.δ (1 : Fin 3)) 0 = 𝟙 ⦋1⦌ := by
    apply SimplexCategory.Hom.ext; ext i
    change ((projTwoToOne (SimplexCategory.δ (1 : Fin 3)) 0).toOrderHom i).val = i.val
    rw [projTwoToOne_apply]; fin_cases i <;> decide
  simp [mapAlpha, h0, h1, h2, hp, gammaSimplex]

lemma delta2_alpha {K : SSet.{0}} (v₀ : K _⦋0⦌) :
    (CascSSet K v₀ true).δ 2 (alphaSimplex v₀) =
      (CascSimplex.inl (constSimplex v₀ 1) : (CascSSet K v₀ true) _⦋1⦌) := by
  dsimp only [SimplicialObject.δ, CascSSet, alphaSimplex]
  change mapAlpha v₀ rfl (SimplexCategory.δ (2 : Fin 3) ≫ 𝟙 ⦋2⦌) = _
  rw [Category.comp_id]
  have h0 : (0 : Fin 3) ∈ Set.range (SimplexCategory.δ (2 : Fin 3)).toOrderHom :=
    ⟨0, by simp [SimplexCategory.δ]⟩
  have h1 : (1 : Fin 3) ∈ Set.range (SimplexCategory.δ (2 : Fin 3)).toOrderHom :=
    ⟨1, by decide⟩
  have h2 : (2 : Fin 3) ∉ Set.range (SimplexCategory.δ (2 : Fin 3)).toOrderHom := by
    rintro ⟨i, hi⟩; fin_cases i <;> simp [SimplexCategory.δ] at hi
  simp [mapAlpha, h0, h1, h2]

lemma surj_hom_eq_id {m : ℕ} (f : ⦋m⦌ ⟶ ⦋m⦌) (hf : Function.Surjective f.toOrderHom) :
    f = 𝟙 ⦋m⦌ := by
  have hbij : Function.Bijective f.toOrderHom :=
    ⟨Finite.injective_iff_surjective.mpr hf, hf⟩
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  funext i
  change f.toOrderHom i = i
  have hmono : StrictMono f.toOrderHom := f.toOrderHom.monotone.strictMono_of_injective hbij.1
  have hge : ∀ k : Fin (m + 1), k ≤ f.toOrderHom k := by
    intro k
    induction k using Fin.induction with
    | zero => exact Fin.zero_le _
    | succ k ih =>
      have hlt : f.toOrderHom k.castSucc < f.toOrderHom k.succ := hmono k.castSucc_lt_succ
      exact Fin.mk_le_mk.mpr (Nat.succ_le_of_lt (lt_of_le_of_lt ih hlt))
  have hle : ∀ k : Fin (m + 1), f.toOrderHom k ≤ k := by
    intro k
    by_contra hnot
    have hgt : k < f.toOrderHom k := lt_of_not_ge hnot
    have hcard : Fintype.card {j : Fin (m + 1) // k ≤ j} ≤
        Fintype.card {y : Fin (m + 1) // k < y} := by
      refine Fintype.card_le_of_injective
        (fun j => ⟨f.toOrderHom j.1, lt_of_lt_of_le hgt (f.toOrderHom.monotone j.2)⟩) ?_
      intro a b hab
      exact Subtype.ext (hbij.1 (congrArg Subtype.val hab))
    have h1 : Fintype.card {j : Fin (m + 1) // k ≤ j} = m + 1 - k.val := by
      rw [Fintype.card_subtype]
      have : (Finset.univ.filter (fun j : Fin (m + 1) => k ≤ j)).card = m + 1 - k.val := by
        rw [show Finset.univ.filter (fun j : Fin (m + 1) => k ≤ j) = Finset.Ici k by ext; simp]
        simp [Fin.card_Ici]
      exact this
    have h2 : Fintype.card {y : Fin (m + 1) // k < y} = m - k.val := by
      rw [Fintype.card_subtype]
      have : (Finset.univ.filter (fun y : Fin (m + 1) => k < y)).card = m - k.val := by
        rw [show Finset.univ.filter (fun y : Fin (m + 1) => k < y) = Finset.Ioi k by ext; simp]
        simp [Fin.card_Ioi]
      exact this
    have hklt : k.val < m + 1 := k.isLt
    omega
  exact le_antisymm (hle i) (hge i)

/-- The 1-cochain `φ_n : (X.chainComplex ℤ).X 1 ⟶ ℤ` evaluating to `1` on `γ_n`
and `0` elsewhere. -/
noncomputable def phiCochain {K : SSet.{0}} (v₀ : K _⦋0⦌) (hasAlpha : Bool) (n : ℕ) :
    ((CascSSet K v₀ hasAlpha).chainComplex (AddCommGrpCat.of ℤ)).X 1 ⟶ AddCommGrpCat.of ℤ :=
  Sigma.desc fun (x : (CascSSet K v₀ hasAlpha) _⦋1⦌) =>
    match (x : CascSimplex K hasAlpha 1) with
    | .edge k _ _ => if k = n then 𝟙 (AddCommGrpCat.of ℤ) else 0
    | _ => 0

lemma phiCochain_eval {K : SSet.{0}} (v₀ : K _⦋0⦌) (hasAlpha : Bool) (n : ℕ)
    (x : (CascSSet K v₀ hasAlpha) _⦋1⦌) :
    (CascSSet K v₀ hasAlpha).ιChainComplex x ≫ phiCochain v₀ hasAlpha n =
      match (x : CascSimplex K hasAlpha 1) with
      | .edge k _ _ => if k = n then 𝟙 (AddCommGrpCat.of ℤ) else 0
      | _ => 0 := by
  unfold SSet.ιChainComplex phiCochain
  exact Limits.colimit.ι_desc _ _

lemma phiCochain_inl {K : SSet.{0}} (v₀ : K _⦋0⦌) (hasAlpha : Bool) (n : ℕ) (y : K _⦋1⦌) :
    (CascSSet K v₀ hasAlpha).ιChainComplex
      (CascSimplex.inl y : (CascSSet K v₀ hasAlpha) _⦋1⦌) ≫ phiCochain v₀ hasAlpha n = 0 :=
  phiCochain_eval v₀ hasAlpha n (CascSimplex.inl y)

lemma phiCochain_edge {K : SSet.{0}} (v₀ : K _⦋0⦌) (hasAlpha : Bool) (n k : ℕ)
    (f : ⦋1⦌ ⟶ ⦋1⦌) (hf : Function.Surjective f.toOrderHom) :
    (CascSSet K v₀ hasAlpha).ιChainComplex
      (CascSimplex.edge k f hf : (CascSSet K v₀ hasAlpha) _⦋1⦌) ≫ phiCochain v₀ hasAlpha n =
      if k = n then 𝟙 (AddCommGrpCat.of ℤ) else 0 :=
  phiCochain_eval v₀ hasAlpha n (CascSimplex.edge k f hf)

lemma phiCochain_gamma {K : SSet.{0}} (v₀ : K _⦋0⦌) (hasAlpha : Bool) (n k : ℕ) :
    (CascSSet K v₀ hasAlpha).ιChainComplex (gammaSimplex v₀ hasAlpha k) ≫
      phiCochain v₀ hasAlpha n = if k = n then 𝟙 (AddCommGrpCat.of ℤ) else 0 :=
  phiCochain_edge v₀ hasAlpha n k (𝟙 ⦋1⦌) _

lemma phiCochain_d2_eq_zero_of_ne {K : SSet.{0}} (v₀ : K _⦋0⦌) (hasAlpha : Bool) (n : ℕ)
    (τ : (CascSSet K v₀ hasAlpha) _⦋2⦌) (hτ : τ ≠ sigmaSimplex v₀ hasAlpha n) :
    (CascSSet K v₀ hasAlpha).ιChainComplex τ ≫
      ((CascSSet K v₀ hasAlpha).chainComplex (AddCommGrpCat.of ℤ)).d 2 1 ≫
      phiCochain v₀ hasAlpha n = 0 := by
  rw [SSet.ιChainComplex_d_assoc, Preadditive.sum_comp, Fin.sum_univ_three]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul,
    Fin.val_two, even_two, Even.neg_pow, one_pow, Preadditive.neg_comp]
  cases τ with
  | inl y =>
    have hd : ∀ i : Fin 3, (CascSSet K v₀ hasAlpha).δ i (CascSimplex.inl y) =
        (CascSimplex.inl (K.δ i y) : (CascSSet K v₀ hasAlpha) _⦋1⦌) := fun _ => rfl
    rw [hd 0, hd 1, hd 2, phiCochain_inl, phiCochain_inl, phiCochain_inl]
    simp
  | edge k f hf =>
    have hf0 : f.toOrderHom 0 = 0 := by
      obtain ⟨j, hj⟩ := hf 0
      exact le_antisymm (le_trans (f.toOrderHom.monotone (Fin.zero_le j)) (le_of_eq hj))
        (Fin.zero_le _)
    have hf2 : f.toOrderHom 2 = 1 := by
      obtain ⟨j, hj⟩ := hf 1
      have hle : j ≤ 2 := Fin.le_last j
      exact le_antisymm (Fin.le_last _) (le_trans (le_of_eq hj.symm) (f.toOrderHom.monotone hle))
    have hf1 : f.toOrderHom 1 = 0 ∨ f.toOrderHom 1 = 1 := by
      generalize hx : f.toOrderHom 1 = x
      fin_cases x
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases hf1 with h10 | h11
    · have hs0 : Function.Surjective (SimplexCategory.δ (0 : Fin 3) ≫ f).toOrderHom := by
        intro y; fin_cases y
        · exact ⟨0, by change f.toOrderHom 1 = 0; exact h10⟩
        · exact ⟨1, by change f.toOrderHom 2 = 1; exact hf2⟩
      have hs1 : Function.Surjective (SimplexCategory.δ (1 : Fin 3) ≫ f).toOrderHom := by
        intro y; fin_cases y
        · exact ⟨0, by change f.toOrderHom 0 = 0; exact hf0⟩
        · exact ⟨1, by change f.toOrderHom 2 = 1; exact hf2⟩
      have hns2 : ¬ Function.Surjective (SimplexCategory.δ (2 : Fin 3) ≫ f).toOrderHom := by
        intro hs; obtain ⟨j, hj⟩ := hs 1
        fin_cases j
        · change f.toOrderHom 0 = 1 at hj; rw [hf0] at hj; exact absurd hj (by decide)
        · change f.toOrderHom 1 = 1 at hj; rw [h10] at hj; exact absurd hj (by decide)
      have hd0 : (CascSSet K v₀ hasAlpha).δ 0 (CascSimplex.edge k f hf) =
          (CascSimplex.edge k (SimplexCategory.δ 0 ≫ f) hs0 : (CascSSet K v₀ hasAlpha) _⦋1⦌) := by
        change mapEdge v₀ hasAlpha k (SimplexCategory.δ 0 ≫ f) = _
        simp only [mapEdge, hs0, ↓reduceDIte]
      have hd1 : (CascSSet K v₀ hasAlpha).δ 1 (CascSimplex.edge k f hf) =
          (CascSimplex.edge k (SimplexCategory.δ 1 ≫ f) hs1 : (CascSSet K v₀ hasAlpha) _⦋1⦌) := by
        change mapEdge v₀ hasAlpha k (SimplexCategory.δ 1 ≫ f) = _
        simp only [mapEdge, hs1, ↓reduceDIte]
      have hd2 : (CascSSet K v₀ hasAlpha).δ 2 (CascSimplex.edge k f hf) =
          (CascSimplex.inl (constSimplex v₀ 1) : (CascSSet K v₀ hasAlpha) _⦋1⦌) := by
        change mapEdge v₀ hasAlpha k (SimplexCategory.δ 2 ≫ f) = _
        simp only [mapEdge, hns2, ↓reduceDIte]
      rw [hd0, hd1, hd2, phiCochain_edge, phiCochain_edge, phiCochain_inl]
      simp
    · have hns0 : ¬ Function.Surjective (SimplexCategory.δ (0 : Fin 3) ≫ f).toOrderHom := by
        intro hs; obtain ⟨j, hj⟩ := hs 0
        fin_cases j
        · change f.toOrderHom 1 = 0 at hj; rw [h11] at hj; exact absurd hj (by decide)
        · change f.toOrderHom 2 = 0 at hj; rw [hf2] at hj; exact absurd hj (by decide)
      have hs1 : Function.Surjective (SimplexCategory.δ (1 : Fin 3) ≫ f).toOrderHom := by
        intro y; fin_cases y
        · exact ⟨0, by change f.toOrderHom 0 = 0; exact hf0⟩
        · exact ⟨1, by change f.toOrderHom 2 = 1; exact hf2⟩
      have hs2 : Function.Surjective (SimplexCategory.δ (2 : Fin 3) ≫ f).toOrderHom := by
        intro y; fin_cases y
        · exact ⟨0, by change f.toOrderHom 0 = 0; exact hf0⟩
        · exact ⟨1, by change f.toOrderHom 1 = 1; exact h11⟩
      have hd0 : (CascSSet K v₀ hasAlpha).δ 0 (CascSimplex.edge k f hf) =
          (CascSimplex.inl (constSimplex v₀ 1) : (CascSSet K v₀ hasAlpha) _⦋1⦌) := by
        change mapEdge v₀ hasAlpha k (SimplexCategory.δ 0 ≫ f) = _
        simp only [mapEdge, hns0, ↓reduceDIte]
      have hd1 : (CascSSet K v₀ hasAlpha).δ 1 (CascSimplex.edge k f hf) =
          (CascSimplex.edge k (SimplexCategory.δ 1 ≫ f) hs1 : (CascSSet K v₀ hasAlpha) _⦋1⦌) := by
        change mapEdge v₀ hasAlpha k (SimplexCategory.δ 1 ≫ f) = _
        simp only [mapEdge, hs1, ↓reduceDIte]
      have hd2 : (CascSSet K v₀ hasAlpha).δ 2 (CascSimplex.edge k f hf) =
          (CascSimplex.edge k (SimplexCategory.δ 2 ≫ f) hs2 : (CascSSet K v₀ hasAlpha) _⦋1⦌) := by
        change mapEdge v₀ hasAlpha k (SimplexCategory.δ 2 ≫ f) = _
        simp only [mapEdge, hs2, ↓reduceDIte]
      rw [hd0, hd1, hd2, phiCochain_inl, phiCochain_edge, phiCochain_edge]
      simp
  | tri k f hf =>
    have hfid : f = 𝟙 ⦋2⦌ := surj_hom_eq_id f hf
    subst hfid
    have hne : k ≠ n := fun hkn => hτ (by subst hkn; rfl)
    have hEq : (CascSimplex.tri k (𝟙 ⦋2⦌) hf : (CascSSet K v₀ hasAlpha) _⦋2⦌) =
        sigmaSimplex v₀ hasAlpha k := rfl
    rw [hEq, delta0_sigma, delta1_sigma, delta2_sigma, phiCochain_gamma, phiCochain_gamma]
    simp [hne]
  | alpha ha f hf =>
    have hfid : f = 𝟙 ⦋2⦌ := surj_hom_eq_id f hf
    subst hfid
    cases ha
    have hEq : (CascSimplex.alpha rfl (𝟙 ⦋2⦌) hf : (CascSSet K v₀ true) _⦋2⦌) =
        alphaSimplex v₀ := rfl
    rw [hEq, delta0_alpha, delta1_alpha, delta2_alpha, phiCochain_gamma, phiCochain_inl]
    simp

/-- Key cascade lemma: if a subcomplex `Y` of `CascSSet K v₀ hasAlpha` is a homology equivalence
and contains `γ_n`, then `Y` contains `σ_n` and hence `γ_{n+1}`. -/
lemma mem_sigma_of_mem_gamma {K : SSet.{0}} (v₀ : K _⦋0⦌) (hasAlpha : Bool)
    (Y : (CascSSet K v₀ hasAlpha).Subcomplex) (hY : IsIntegralHomologyEquiv Y)
    (n : ℕ) (hγ : gammaSimplex v₀ hasAlpha n ∈ Y.obj (op ⦋1⦌)) :
    sigmaSimplex v₀ hasAlpha n ∈ Y.obj (op ⦋2⦌) := by
  let X := CascSSet K v₀ hasAlpha
  let R := AddCommGrpCat.of ℤ
  let KY := (Y : SSet.{0}).chainComplex R
  let KX := X.chainComplex R
  let f : KY ⟶ KX := SSet.chainComplexMap Y.ι R
  have hY1 : IsIso (SSet.homologyMap Y.ι R 1) := hY 1
  let gY : (Y : SSet.{0}) _⦋1⦌ := ⟨gammaSimplex v₀ hasAlpha n, hγ⟩
  have hdY : (Y : SSet.{0}).ιChainComplex gY ≫ KY.d 1 0 = 0 := by
    rw [SSet.ιChainComplex_d, Fin.sum_univ_two]
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul]
    have h01 : (Y : SSet.{0}).δ 0 gY = (Y : SSet.{0}).δ 1 gY := by
      apply Subtype.ext
      change X.δ 0 (gammaSimplex v₀ hasAlpha n) = X.δ 1 (gammaSimplex v₀ hasAlpha n)
      rw [delta_gamma, delta_gamma]
    rw [h01, add_neg_cancel]
  let zY : R ⟶ KY.cycles 1 :=
    KY.liftCycles' ((Y : SSet.{0}).ιChainComplex gY) 0 rfl hdY
  have hdX : X.ιChainComplex (sigmaSimplex v₀ hasAlpha n) ≫ KX.d 2 1 =
      X.ιChainComplex (gammaSimplex v₀ hasAlpha n) := by
    rw [SSet.ιChainComplex_d, Fin.sum_univ_three]
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul,
      Fin.val_two, even_two, Even.neg_pow, one_pow]
    rw [delta0_sigma, delta1_sigma, delta2_sigma]
    simp
  have hzero_X : zY ≫ KY.homologyπ 1 ≫ SSet.homologyMap Y.ι R 1 = 0 := by
    have hnat : KY.homologyπ 1 ≫ SSet.homologyMap Y.ι R 1 =
        HomologicalComplex.cyclesMap f 1 ≫ KX.homologyπ 1 :=
      HomologicalComplex.homologyπ_naturality f 1
    rw [hnat]
    have hlift : zY ≫ HomologicalComplex.cyclesMap f 1 =
        X.ιChainComplex (sigmaSimplex v₀ hasAlpha n) ≫ KX.toCycles 2 1 := by
      rw [← cancel_mono (KX.iCycles 1)]
      simp only [Category.assoc, HomologicalComplex.cyclesMap_i,
        HomologicalComplex.toCycles_i, zY, HomologicalComplex.liftCycles_i_assoc,
        SSet.ι_chainComplexMap_f, f]
      exact hdX.symm
    rw [reassoc_of% hlift, HomologicalComplex.toCycles_comp_homologyπ, comp_zero]
  have hzero_Y : zY ≫ KY.homologyπ 1 = 0 := by
    rwa [← cancel_mono (SSet.homologyMap Y.ι R 1), zero_comp]
  by_contra hnot
  have hdesc : (KY.sc 1).toCycles ≫ KY.iCycles 1 ≫ f.f 1 ≫ phiCochain v₀ hasAlpha n = 0 := by
    change (KY.sc 1).toCycles ≫ (KY.sc 1).iCycles ≫ f.f 1 ≫ phiCochain v₀ hasAlpha n = 0
    rw [ShortComplex.toCycles_i_assoc]
    have hprev : (ComplexShape.down ℕ).prev 1 = 2 :=
      (ComplexShape.down ℕ).prev_eq' (show (ComplexShape.down ℕ).Rel 2 1 from rfl)
    have haux : ∀ j, j = 2 → KY.d j 1 ≫ f.f 1 ≫ phiCochain v₀ hasAlpha n = 0 := by
      rintro _ rfl
      apply SSet.chainComplex_hom_ext
      intro τ
      rw [comp_zero, ← Category.assoc, Category.assoc, ← f.comm_assoc 2 1,
        SSet.ι_chainComplexMap_f_assoc]
      exact phiCochain_d2_eq_zero_of_ne v₀ hasAlpha n τ.1 (fun heq => hnot (heq ▸ τ.2))
    exact haux _ hprev
  let ψ : KY.homology 1 ⟶ R :=
    (KY.sc 1).descHomology (KY.iCycles 1 ≫ f.f 1 ≫ phiCochain v₀ hasAlpha n) hdesc
  have hone : 𝟙 R = 0 := by
    calc 𝟙 R
        = X.ιChainComplex (gammaSimplex v₀ hasAlpha n) ≫ phiCochain v₀ hasAlpha n := by
          exact (by simpa using phiCochain_gamma v₀ hasAlpha n n : _ = 𝟙 R).symm
      _ = (Y : SSet.{0}).ιChainComplex gY ≫ f.f 1 ≫ phiCochain v₀ hasAlpha n := by
          rw [SSet.ι_chainComplexMap_f_assoc]; rfl
      _ = zY ≫ KY.iCycles 1 ≫ f.f 1 ≫ phiCochain v₀ hasAlpha n := by
          simp only [zY, HomologicalComplex.liftCycles_i_assoc]
      _ = (zY ≫ KY.homologyπ 1) ≫ ψ := by
          rw [Category.assoc]
          exact congrArg (zY ≫ ·) ((KY.sc 1).π_descHomology _ hdesc).symm
      _ = 0 := by rw [hzero_Y, zero_comp]
  have h10 : (1 : ℤ) = 0 := congrArg (fun (h : R ⟶ R) => h (1 : ℤ)) hone
  norm_num at h10

lemma not_finiteType_of_mem_gamma0 {K : SSet.{0}} (v₀ : K _⦋0⦌) (hasAlpha : Bool)
    (Y : (CascSSet K v₀ hasAlpha).Subcomplex) (hY : IsIntegralHomologyEquiv Y)
    (h0 : gammaSimplex v₀ hasAlpha 0 ∈ Y.obj (op ⦋1⦌)) :
    ¬ IsFiniteType (Y : SSet.{0}) := by
  have hall : ∀ n : ℕ, gammaSimplex v₀ hasAlpha n ∈ Y.obj (op ⦋1⦌) := by
    intro n
    induction n with
    | zero => exact h0
    | succ n ih =>
      have hσ := mem_sigma_of_mem_gamma v₀ hasAlpha Y hY n ih
      have hmem : (CascSSet K v₀ hasAlpha).δ 0 (sigmaSimplex v₀ hasAlpha n) ∈ Y.obj (op ⦋1⦌) :=
        Y.map (SimplexCategory.δ (0 : Fin 3)).op hσ
      rwa [delta0_sigma] at hmem
  intro hfin
  have hfin1 : Finite ((Y : SSet.{0}) _⦋1⦌) := hfin 1
  have hinj : Function.Injective (fun n : ℕ => (⟨gammaSimplex v₀ hasAlpha n, hall n⟩ :
      (Y : SSet.{0}) _⦋1⦌)) := by
    intro a b hab
    have h := congrArg Subtype.val hab
    change CascSimplex.edge a (𝟙 ⦋1⦌) _ = CascSimplex.edge b (𝟙 ⦋1⦌) _ at h
    exact (CascSimplex.edge.inj h).1
  have hinf : Infinite ((Y : SSet.{0}) _⦋1⦌) := Infinite.of_injective _ hinj
  exact @not_finite _ hinf hfin1

/-- The 2-cochain `ψ_α : (X_{S²}.chainComplex ℤ).X 2 ⟶ ℤ` evaluating to `1` on `α`
and `0` elsewhere. -/
noncomputable def alphaCochain {K : SSet.{0}} (v₀ : K _⦋0⦌) :
    ((CascSSet K v₀ true).chainComplex (AddCommGrpCat.of ℤ)).X 2 ⟶ AddCommGrpCat.of ℤ :=
  Sigma.desc fun (x : (CascSSet K v₀ true) _⦋2⦌) =>
    match (x : CascSimplex K true 2) with
    | .alpha _ _ _ => 𝟙 (AddCommGrpCat.of ℤ)
    | _ => 0

lemma alphaCochain_eval {K : SSet.{0}} (v₀ : K _⦋0⦌) (x : (CascSSet K v₀ true) _⦋2⦌) :
    (CascSSet K v₀ true).ιChainComplex x ≫ alphaCochain v₀ =
      match (x : CascSimplex K true 2) with
      | .alpha _ _ _ => 𝟙 (AddCommGrpCat.of ℤ)
      | _ => 0 := by
  unfold SSet.ιChainComplex alphaCochain
  exact Limits.colimit.ι_desc _ _

lemma alphaCochain_inl {K : SSet.{0}} (v₀ : K _⦋0⦌) (y : K _⦋2⦌) :
    (CascSSet K v₀ true).ιChainComplex (CascSimplex.inl y : (CascSSet K v₀ true) _⦋2⦌) ≫
      alphaCochain v₀ = 0 :=
  alphaCochain_eval v₀ (CascSimplex.inl y)

lemma alphaCochain_edge {K : SSet.{0}} (v₀ : K _⦋0⦌) (k : ℕ)
    (f : ⦋2⦌ ⟶ ⦋1⦌) (hf : Function.Surjective f.toOrderHom) :
    (CascSSet K v₀ true).ιChainComplex (CascSimplex.edge k f hf : (CascSSet K v₀ true) _⦋2⦌) ≫
      alphaCochain v₀ = 0 :=
  alphaCochain_eval v₀ (CascSimplex.edge k f hf)

lemma alphaCochain_tri {K : SSet.{0}} (v₀ : K _⦋0⦌) (k : ℕ)
    (f : ⦋2⦌ ⟶ ⦋2⦌) (hf : Function.Surjective f.toOrderHom) :
    (CascSSet K v₀ true).ιChainComplex (CascSimplex.tri k f hf : (CascSSet K v₀ true) _⦋2⦌) ≫
      alphaCochain v₀ = 0 :=
  alphaCochain_eval v₀ (CascSimplex.tri k f hf)

lemma alphaCochain_alpha {K : SSet.{0}} (v₀ : K _⦋0⦌) (ha : true = true)
    (f : ⦋2⦌ ⟶ ⦋2⦌) (hf : Function.Surjective f.toOrderHom) :
    (CascSSet K v₀ true).ιChainComplex (CascSimplex.alpha ha f hf : (CascSSet K v₀ true) _⦋2⦌) ≫
      alphaCochain v₀ = 𝟙 (AddCommGrpCat.of ℤ) :=
  alphaCochain_eval v₀ (CascSimplex.alpha ha f hf)

lemma alphaCochain_d3 {K : SSet.{0}} (v₀ : K _⦋0⦌) :
    ((CascSSet K v₀ true).chainComplex (AddCommGrpCat.of ℤ)).d 3 2 ≫ alphaCochain v₀ = 0 := by
  apply SSet.chainComplex_hom_ext
  intro τ
  rw [comp_zero, SSet.ιChainComplex_d_assoc, Preadditive.sum_comp, Fin.sum_univ_four]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul,
    Fin.val_two, even_two, Even.neg_pow, one_pow, show (3 : Fin 4).val = 3 from rfl,
    show (-1 : ℤ) ^ 3 = -1 by norm_num, Preadditive.neg_comp]
  cases τ with
  | inl y =>
    have hd : ∀ i : Fin 4, (CascSSet K v₀ true).δ i (CascSimplex.inl y) =
        (CascSimplex.inl (K.δ i y) : (CascSSet K v₀ true) _⦋2⦌) := fun _ => rfl
    rw [hd 0, hd 1, hd 2, hd 3, alphaCochain_inl, alphaCochain_inl, alphaCochain_inl,
      alphaCochain_inl]
    simp
  | edge k f _ =>
    have hme : ∀ (h : ⦋2⦌ ⟶ ⦋1⦌),
        (CascSSet K v₀ true).ιChainComplex (mapEdge v₀ true k h : (CascSSet K v₀ true) _⦋2⦌) ≫
          alphaCochain v₀ = 0 := by
      intro h; by_cases hs : Function.Surjective h.toOrderHom
      · rw [show (mapEdge v₀ true k h : (CascSSet K v₀ true) _⦋2⦌) = CascSimplex.edge k h hs by
          simp only [mapEdge, hs, ↓reduceDIte]]
        exact alphaCochain_edge v₀ k h hs
      · rw [show (mapEdge v₀ true k h : (CascSSet K v₀ true) _⦋2⦌) =
            CascSimplex.inl (constSimplex v₀ 2) by simp only [mapEdge, hs, ↓reduceDIte]]
        exact alphaCochain_inl v₀ _
    have hd : ∀ i : Fin 4, (CascSSet K v₀ true).δ i (CascSimplex.edge k f ‹_›) =
        (mapEdge v₀ true k (SimplexCategory.δ i ≫ f) : (CascSSet K v₀ true) _⦋2⦌) := fun _ => rfl
    rw [hd 0, hd 1, hd 2, hd 3, hme, hme, hme, hme]
    simp
  | tri k f _ =>
    have hmt : ∀ (h : ⦋2⦌ ⟶ ⦋2⦌),
        (CascSSet K v₀ true).ιChainComplex (mapTri v₀ true k h : (CascSSet K v₀ true) _⦋2⦌) ≫
          alphaCochain v₀ = 0 := by
      intro h
      by_cases c0 : (0 : Fin 3) ∈ Set.range h.toOrderHom <;>
        by_cases c1 : (1 : Fin 3) ∈ Set.range h.toOrderHom <;>
        by_cases c2 : (2 : Fin 3) ∈ Set.range h.toOrderHom <;>
        simp only [mapTri, c0, c1, c2, ↓reduceDIte]
      · exact alphaCochain_tri v₀ k h _
      · exact alphaCochain_edge v₀ k _ _
      · exact alphaCochain_edge v₀ (k + 1) _ _
      · exact alphaCochain_inl v₀ _
      · exact alphaCochain_edge v₀ (k + 1) _ _
      · exact alphaCochain_inl v₀ _
      · exact alphaCochain_inl v₀ _
      · exact alphaCochain_inl v₀ _
    have hd : ∀ i : Fin 4, (CascSSet K v₀ true).δ i (CascSimplex.tri k f ‹_›) =
        (mapTri v₀ true k (SimplexCategory.δ i ≫ f) : (CascSSet K v₀ true) _⦋2⦌) := fun _ => rfl
    rw [hd 0, hd 1, hd 2, hd 3, hmt, hmt, hmt, hmt]
    simp
  | alpha ha f hf =>
    have hf0 : f.toOrderHom 0 = 0 := by
      obtain ⟨j, hj⟩ := hf 0
      exact le_antisymm (le_trans (f.toOrderHom.monotone (Fin.zero_le j)) (le_of_eq hj))
        (Fin.zero_le _)
    have hf3 : f.toOrderHom 3 = 2 := by
      obtain ⟨j, hj⟩ := hf 2
      have hle : j ≤ 3 := Fin.le_last j
      exact le_antisymm (Fin.le_last _) (le_trans (le_of_eq hj.symm) (f.toOrderHom.monotone hle))
    have hmid : (f.toOrderHom 1 = 0 ∧ f.toOrderHom 2 = 1) ∨
        (f.toOrderHom 1 = 1 ∧ f.toOrderHom 2 = 1) ∨
        (f.toOrderHom 1 = 1 ∧ f.toOrderHom 2 = 2) := by
      obtain ⟨j, hj⟩ := hf 1
      have h12 : f.toOrderHom 1 ≤ f.toOrderHom 2 := f.toOrderHom.monotone (by decide)
      fin_cases j
      · change f.toOrderHom 0 = 1 at hj; rw [hf0] at hj; exact absurd hj (by decide)
      · change f.toOrderHom 1 = 1 at hj
        have h2ge : (1 : Fin 3) ≤ f.toOrderHom 2 := hj ▸ h12
        generalize hx2 : f.toOrderHom 2 = x2 at h2ge ⊢
        fin_cases x2
        · exact absurd h2ge (by decide)
        · exact Or.inr (Or.inl ⟨hj, rfl⟩)
        · exact Or.inr (Or.inr ⟨hj, rfl⟩)
      · change f.toOrderHom 2 = 1 at hj
        have h1le : f.toOrderHom 1 ≤ (1 : Fin 3) := hj ▸ h12
        generalize hx1 : f.toOrderHom 1 = x1 at h1le ⊢
        fin_cases x1
        · exact Or.inl ⟨rfl, hj⟩
        · exact Or.inr (Or.inl ⟨rfl, hj⟩)
        · exact absurd h1le (by decide)
      · change f.toOrderHom 3 = 1 at hj; rw [hf3] at hj; exact absurd hj (by decide)
    have hma : ∀ (h : ⦋2⦌ ⟶ ⦋2⦌),
        (CascSSet K v₀ true).ιChainComplex (mapAlpha v₀ ha h : (CascSSet K v₀ true) _⦋2⦌) ≫
          alphaCochain v₀ =
          if Function.Surjective h.toOrderHom then 𝟙 (AddCommGrpCat.of ℤ) else 0 := by
      intro h
      simp only [surj_fin3_iff]
      by_cases c0 : (0 : Fin 3) ∈ Set.range h.toOrderHom <;>
        by_cases c1 : (1 : Fin 3) ∈ Set.range h.toOrderHom <;>
        by_cases c2 : (2 : Fin 3) ∈ Set.range h.toOrderHom <;>
        simp only [mapAlpha, c0, c1, c2, and_self, and_false, false_and, ↓reduceDIte, ↓reduceIte]
      · exact alphaCochain_alpha v₀ ha h _
      · exact alphaCochain_inl v₀ _
      · exact alphaCochain_edge v₀ 0 _ _
      · exact alphaCochain_inl v₀ _
      · exact alphaCochain_edge v₀ 0 _ _
      · exact alphaCochain_inl v₀ _
      · exact alphaCochain_inl v₀ _
      · exact alphaCochain_inl v₀ _
    have hd : ∀ i : Fin 4, (CascSSet K v₀ true).δ i (CascSimplex.alpha ha f hf) =
        (mapAlpha v₀ ha (SimplexCategory.δ i ≫ f) : (CascSSet K v₀ true) _⦋2⦌) := fun _ => rfl
    rw [hd 0, hd 1, hd 2, hd 3, hma, hma, hma, hma]
    simp only [surj_fin3_iff]
    rcases hmid with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have s0 : (0 : Fin 3) ∈ Set.range (SimplexCategory.δ (0 : Fin 4) ≫ f).toOrderHom ∧
          (1 : Fin 3) ∈ Set.range (SimplexCategory.δ (0 : Fin 4) ≫ f).toOrderHom ∧
          (2 : Fin 3) ∈ Set.range (SimplexCategory.δ (0 : Fin 4) ≫ f).toOrderHom :=
        ⟨⟨0, by change f.toOrderHom 1 = 0; exact h1⟩,
         ⟨1, by change f.toOrderHom 2 = 1; exact h2⟩,
         ⟨2, by change f.toOrderHom 3 = 2; exact hf3⟩⟩
      have s1 : (0 : Fin 3) ∈ Set.range (SimplexCategory.δ (1 : Fin 4) ≫ f).toOrderHom ∧
          (1 : Fin 3) ∈ Set.range (SimplexCategory.δ (1 : Fin 4) ≫ f).toOrderHom ∧
          (2 : Fin 3) ∈ Set.range (SimplexCategory.δ (1 : Fin 4) ≫ f).toOrderHom :=
        ⟨⟨0, by change f.toOrderHom 0 = 0; exact hf0⟩,
         ⟨1, by change f.toOrderHom 2 = 1; exact h2⟩,
         ⟨2, by change f.toOrderHom 3 = 2; exact hf3⟩⟩
      have ns2 : ¬ ((1 : Fin 3) ∈ Set.range (SimplexCategory.δ (2 : Fin 4) ≫ f).toOrderHom) := by
        rintro ⟨i, hi⟩
        fin_cases i
        · change f.toOrderHom 0 = 1 at hi; rw [hf0] at hi; exact absurd hi (by decide)
        · change f.toOrderHom 1 = 1 at hi; rw [h1] at hi; exact absurd hi (by decide)
        · change f.toOrderHom 3 = 1 at hi; rw [hf3] at hi; exact absurd hi (by decide)
      have ns3 : ¬ ((2 : Fin 3) ∈ Set.range (SimplexCategory.δ (3 : Fin 4) ≫ f).toOrderHom) := by
        rintro ⟨i, hi⟩
        fin_cases i
        · change f.toOrderHom 0 = 2 at hi; rw [hf0] at hi; exact absurd hi (by decide)
        · change f.toOrderHom 1 = 2 at hi; rw [h1] at hi; exact absurd hi (by decide)
        · change f.toOrderHom 2 = 2 at hi; rw [h2] at hi; exact absurd hi (by decide)
      simp only [s0, s1, ns2, ns3, and_false, false_and, ↓reduceIte, add_neg_cancel, zero_add,
        neg_zero]
    · have ns0 : ¬ ((0 : Fin 3) ∈ Set.range (SimplexCategory.δ (0 : Fin 4) ≫ f).toOrderHom) := by
        rintro ⟨i, hi⟩
        fin_cases i
        · change f.toOrderHom 1 = 0 at hi; rw [h1] at hi; exact absurd hi (by decide)
        · change f.toOrderHom 2 = 0 at hi; rw [h2] at hi; exact absurd hi (by decide)
        · change f.toOrderHom 3 = 0 at hi; rw [hf3] at hi; exact absurd hi (by decide)
      have s1 : (0 : Fin 3) ∈ Set.range (SimplexCategory.δ (1 : Fin 4) ≫ f).toOrderHom ∧
          (1 : Fin 3) ∈ Set.range (SimplexCategory.δ (1 : Fin 4) ≫ f).toOrderHom ∧
          (2 : Fin 3) ∈ Set.range (SimplexCategory.δ (1 : Fin 4) ≫ f).toOrderHom :=
        ⟨⟨0, by change f.toOrderHom 0 = 0; exact hf0⟩,
         ⟨1, by change f.toOrderHom 2 = 1; exact h2⟩,
         ⟨2, by change f.toOrderHom 3 = 2; exact hf3⟩⟩
      have s2 : (0 : Fin 3) ∈ Set.range (SimplexCategory.δ (2 : Fin 4) ≫ f).toOrderHom ∧
          (1 : Fin 3) ∈ Set.range (SimplexCategory.δ (2 : Fin 4) ≫ f).toOrderHom ∧
          (2 : Fin 3) ∈ Set.range (SimplexCategory.δ (2 : Fin 4) ≫ f).toOrderHom :=
        ⟨⟨0, by change f.toOrderHom 0 = 0; exact hf0⟩,
         ⟨1, by change f.toOrderHom 1 = 1; exact h1⟩,
         ⟨2, by change f.toOrderHom 3 = 2; exact hf3⟩⟩
      have ns3 : ¬ ((2 : Fin 3) ∈ Set.range (SimplexCategory.δ (3 : Fin 4) ≫ f).toOrderHom) := by
        rintro ⟨i, hi⟩
        fin_cases i
        · change f.toOrderHom 0 = 2 at hi; rw [hf0] at hi; exact absurd hi (by decide)
        · change f.toOrderHom 1 = 2 at hi; rw [h1] at hi; exact absurd hi (by decide)
        · change f.toOrderHom 2 = 2 at hi; rw [h2] at hi; exact absurd hi (by decide)
      simp only [ns0, s1, s2, ns3, and_false, false_and, ↓reduceIte, zero_add, neg_add_cancel,
        neg_zero, add_zero]
    · have ns0 : ¬ ((0 : Fin 3) ∈ Set.range (SimplexCategory.δ (0 : Fin 4) ≫ f).toOrderHom) := by
        rintro ⟨i, hi⟩
        fin_cases i
        · change f.toOrderHom 1 = 0 at hi; rw [h1] at hi; exact absurd hi (by decide)
        · change f.toOrderHom 2 = 0 at hi; rw [h2] at hi; exact absurd hi (by decide)
        · change f.toOrderHom 3 = 0 at hi; rw [hf3] at hi; exact absurd hi (by decide)
      have ns1 : ¬ ((1 : Fin 3) ∈ Set.range (SimplexCategory.δ (1 : Fin 4) ≫ f).toOrderHom) := by
        rintro ⟨i, hi⟩
        fin_cases i
        · change f.toOrderHom 0 = 1 at hi; rw [hf0] at hi; exact absurd hi (by decide)
        · change f.toOrderHom 2 = 1 at hi; rw [h2] at hi; exact absurd hi (by decide)
        · change f.toOrderHom 3 = 1 at hi; rw [hf3] at hi; exact absurd hi (by decide)
      have s2 : (0 : Fin 3) ∈ Set.range (SimplexCategory.δ (2 : Fin 4) ≫ f).toOrderHom ∧
          (1 : Fin 3) ∈ Set.range (SimplexCategory.δ (2 : Fin 4) ≫ f).toOrderHom ∧
          (2 : Fin 3) ∈ Set.range (SimplexCategory.δ (2 : Fin 4) ≫ f).toOrderHom :=
        ⟨⟨0, by change f.toOrderHom 0 = 0; exact hf0⟩,
         ⟨1, by change f.toOrderHom 1 = 1; exact h1⟩,
         ⟨2, by change f.toOrderHom 3 = 2; exact hf3⟩⟩
      have s3 : (0 : Fin 3) ∈ Set.range (SimplexCategory.δ (3 : Fin 4) ≫ f).toOrderHom ∧
          (1 : Fin 3) ∈ Set.range (SimplexCategory.δ (3 : Fin 4) ≫ f).toOrderHom ∧
          (2 : Fin 3) ∈ Set.range (SimplexCategory.δ (3 : Fin 4) ≫ f).toOrderHom :=
        ⟨⟨0, by change f.toOrderHom 0 = 0; exact hf0⟩,
         ⟨1, by change f.toOrderHom 1 = 1; exact h1⟩,
         ⟨2, by change f.toOrderHom 2 = 2; exact h2⟩⟩
      simp only [ns0, ns1, s2, s3, and_false, false_and, ↓reduceIte, neg_zero, zero_add,
        add_neg_cancel]

lemma mem_alpha_of_homologyEquiv {K : SSet.{0}} (v₀ : K _⦋0⦌)
    (Y : (CascSSet K v₀ true).Subcomplex) (hY : IsIntegralHomologyEquiv Y) :
    alphaSimplex v₀ ∈ Y.obj (op ⦋2⦌) := by
  let X := CascSSet K v₀ true
  let R := AddCommGrpCat.of ℤ
  let KY := (Y : SSet.{0}).chainComplex R
  let KX := X.chainComplex R
  let f : KY ⟶ KX := SSet.chainComplexMap Y.ι R
  have hY2 : IsIso (SSet.homologyMap Y.ι R 2) := hY 2
  let c2 : X _⦋2⦌ := CascSimplex.inl (constSimplex v₀ 2)
  have hdc2 : X.ιChainComplex c2 ≫ KX.d 2 1 =
      X.ιChainComplex (CascSimplex.inl (constSimplex v₀ 1) : X _⦋1⦌) := by
    rw [SSet.ιChainComplex_d, Fin.sum_univ_three]
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul,
      Fin.val_two, even_two, Even.neg_pow, one_pow, c2]
    have hδ : ∀ i : Fin 3, X.δ i (CascSimplex.inl (constSimplex v₀ 2) : X _⦋2⦌) =
        (CascSimplex.inl (constSimplex v₀ 1) : X _⦋1⦌) := by
      intro i
      change CascSimplex.inl (K.map _ (constSimplex v₀ 2)) = _
      rw [map_constSimplex]
    simp [hδ]
  have hdα : (X.ιChainComplex (alphaSimplex v₀) - X.ιChainComplex c2) ≫ KX.d 2 1 = 0 := by
    rw [Preadditive.sub_comp, hdc2, SSet.ιChainComplex_d, Fin.sum_univ_three]
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul,
      Fin.val_two, even_two, Even.neg_pow, one_pow]
    rw [delta0_alpha, delta1_alpha, delta2_alpha]
    simp
  let zX : R ⟶ KX.cycles 2 :=
    KX.liftCycles' (X.ιChainComplex (alphaSimplex v₀) - X.ιChainComplex c2) 1 rfl hdα
  have hdesc : (KX.sc 2).toCycles ≫ KX.iCycles 2 ≫ alphaCochain v₀ = 0 := by
    have hprev : (ComplexShape.down ℕ).prev 2 = 3 :=
      (ComplexShape.down ℕ).prev_eq' (show (ComplexShape.down ℕ).Rel 3 2 from rfl)
    have haux : ∀ j, j = 3 → KX.d j 2 ≫ alphaCochain v₀ = 0 := by
      rintro _ rfl
      exact alphaCochain_d3 v₀
    have hf0 : (KX.sc 2).f ≫ alphaCochain v₀ = 0 := haux _ hprev
    calc (KX.sc 2).toCycles ≫ KX.iCycles 2 ≫ alphaCochain v₀
        = ((KX.sc 2).toCycles ≫ (KX.sc 2).iCycles) ≫ alphaCochain v₀ :=
          (Category.assoc _ _ _).symm
      _ = (KX.sc 2).f ≫ alphaCochain v₀ := by rw [ShortComplex.toCycles_i]
      _ = 0 := hf0
  let ψH : KX.homology 2 ⟶ R := (KX.sc 2).descHomology (KX.iCycles 2 ≫ alphaCochain v₀) hdesc
  have hzX_eval : zX ≫ KX.homologyπ 2 ≫ ψH = 𝟙 R := by
    have hπ : KX.homologyπ 2 ≫ ψH = KX.iCycles 2 ≫ alphaCochain v₀ :=
      (KX.sc 2).π_descHomology _ hdesc
    rw [hπ]
    rw [show zX ≫ KX.iCycles 2 ≫ alphaCochain v₀ =
        (X.ιChainComplex (alphaSimplex v₀) - X.ιChainComplex c2) ≫ alphaCochain v₀ by
      simp only [zX, HomologicalComplex.liftCycles_i_assoc]]
    rw [Preadditive.sub_comp]
    have ha1 : X.ιChainComplex (alphaSimplex v₀) ≫ alphaCochain v₀ = 𝟙 R :=
      alphaCochain_alpha v₀ rfl (𝟙 ⦋2⦌) _
    have hc0 : X.ιChainComplex c2 ≫ alphaCochain v₀ = 0 :=
      alphaCochain_inl v₀ (constSimplex v₀ 2)
    rw [ha1, hc0, sub_zero]
  by_contra hnot
  have hzero_f : f.f 2 ≫ alphaCochain v₀ = 0 := by
    apply SSet.chainComplex_hom_ext
    intro τ
    rw [comp_zero, SSet.ι_chainComplexMap_f_assoc]
    rcases τ with ⟨val, hval⟩
    cases val with
    | inl y => exact alphaCochain_inl v₀ y
    | edge k g hg => exact alphaCochain_edge v₀ k g hg
    | tri k g hg => exact alphaCochain_tri v₀ k g hg
    | alpha ha g hg =>
      have hgid : g = 𝟙 ⦋2⦌ := surj_hom_eq_id g hg
      subst hgid
      exact (hnot hval).elim
  have hzero_H : SSet.homologyMap Y.ι R 2 ≫ ψH = 0 := by
    rw [← cancel_epi (KY.homologyπ 2)]
    rw [comp_zero, ← Category.assoc]
    have hnat : KY.homologyπ 2 ≫ SSet.homologyMap Y.ι R 2 =
        HomologicalComplex.cyclesMap f 2 ≫ KX.homologyπ 2 :=
      HomologicalComplex.homologyπ_naturality f 2
    rw [hnat, Category.assoc]
    have hπ : KX.homologyπ 2 ≫ ψH = KX.iCycles 2 ≫ alphaCochain v₀ :=
      (KX.sc 2).π_descHomology _ hdesc
    rw [hπ, ← Category.assoc, HomologicalComplex.cyclesMap_i, Category.assoc, hzero_f, comp_zero]
  have hψ0 : ψH = 0 := by
    rwa [← cancel_epi (SSet.homologyMap Y.ι R 2), comp_zero]
  have hone : 𝟙 R = 0 := by rw [← hzX_eval, hψ0, comp_zero, comp_zero]
  have h10 : (1 : ℤ) = 0 := congrArg (fun (h : R ⟶ R) => h (1 : ℤ)) hone
  norm_num at h10

/-! ### Part 3: Geometric realization homotopies via `sSetTopAdj` -/

/-- Characteristic map of a simplex `s : X _⦋m⦌` into the geometric realization `|X|`. -/
noncomputable def simplexTop {X : SSet.{0}} {m : ℕ} (s : X _⦋m⦌) :
    C(stdSimplex ℝ (Fin (m + 1)), |X|) :=
  ⟨fun b => SSet.toTop.map (SSet.yonedaEquiv.symm s) (⦋m⦌.toTopHomeo.symm b),
    (SSet.toTop.map (SSet.yonedaEquiv.symm s)).hom.continuous.comp
      ⦋m⦌.toTopHomeo.symm.continuous⟩

lemma yonedaEquiv_symm_map_apply {X : SSet.{0}} {k m : ℕ} (g : ⦋k⦌ ⟶ ⦋m⦌) (s : X _⦋m⦌) :
    SSet.yonedaEquiv.symm (X.map g.op s) = SSet.stdSimplex.map g ≫ SSet.yonedaEquiv.symm s := by
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_map,
    SSet.yonedaEquiv_symm_app_objEquiv_symm]

lemma yonedaEquiv_symm_comp_apply {X Y : SSet.{0}} (p : X ⟶ Y) {m : ℕ} (s : X _⦋m⦌) :
    SSet.yonedaEquiv.symm (p.app (op ⦋m⦌) s) = SSet.yonedaEquiv.symm s ≫ p := by
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]

lemma simplexTop_map {X : SSet.{0}} {k m : ℕ} (g : ⦋k⦌ ⟶ ⦋m⦌) (s : X _⦋m⦌)
    (b : stdSimplex ℝ (Fin (k + 1))) :
    simplexTop (X.map g.op s) b = simplexTop s (stdSimplex.map g b) := by
  dsimp only [simplexTop, ContinuousMap.coe_mk]
  rw [SimplexCategory.toTopHomeo_symm_naturality_apply]
  change SSet.toTop.map (SSet.yonedaEquiv.symm (X.map g.op s)) _ =
    (SSet.toTop.map (SSet.stdSimplex.map g) ≫ SSet.toTop.map (SSet.yonedaEquiv.symm s)) _
  rw [← SSet.toTop.map_comp, yonedaEquiv_symm_map_apply]

lemma simplexTop_sSetMap {X Y : SSet.{0}} (p : X ⟶ Y) {m : ℕ} (s : X _⦋m⦌)
    (b : stdSimplex ℝ (Fin (m + 1))) :
    SSet.toTop.map p (simplexTop s b) = simplexTop (p.app (op ⦋m⦌) s) b := by
  dsimp only [simplexTop, ContinuousMap.coe_mk]
  change (SSet.toTop.map (SSet.yonedaEquiv.symm s) ≫ SSet.toTop.map p) _ = _
  rw [← SSet.toTop.map_comp, yonedaEquiv_symm_comp_apply]

lemma toSSetObjEquiv_homEquiv {X : SSet.{0}} {W : TopCat.{0}} (F : |X| ⟶ W)
    {m : ℕ} (s : X _⦋m⦌) (b : stdSimplex ℝ (Fin (m + 1))) :
    W.toSSetObjEquiv (op ⦋m⦌) ((sSetTopAdj.homEquiv X W F).app (op ⦋m⦌) s) b =
      F (simplexTop s b) := by
  have hunit := sSetTopAdj_unit_app_app_down X (op ⦋m⦌) s
  have heq : (((sSetTopAdj.homEquiv X W F).app (op ⦋m⦌) s).down :
      SimplexCategory.toTop.obj ⦋m⦌ ⟶ W) =
      SSet.toTopSimplex.inv.app ⦋m⦌ ≫ SSet.toTop.map (SSet.yonedaEquiv.symm s) ≫ F := by
    rw [sSetTopAdj.homEquiv_unit]
    change (((sSetTopAdj.unit.app X).app (op ⦋m⦌) s).down ≫ F) = _
    rw [hunit, Category.assoc]
  exact congrArg (fun (G : SimplexCategory.toTop.obj ⦋m⦌ ⟶ W) => G (ULift.up b)) heq

lemma toTop_hom_ext_simplexTop {X : SSet.{0}} {W : TopCat.{0}} {F G : |X| ⟶ W}
    (h : ∀ (m : ℕ) (s : X _⦋m⦌) (b : stdSimplex ℝ (Fin (m + 1))),
      F (simplexTop s b) = G (simplexTop s b)) : F = G := by
  apply (sSetTopAdj.homEquiv X W).injective
  apply NatTrans.ext
  funext n
  obtain ⟨n⟩ := n
  induction n using SimplexCategory.rec with | _ m =>
  ext s
  apply (W.toSSetObjEquiv (op ⦋m⦌)).injective
  ext b
  change W.toSSetObjEquiv (op ⦋m⦌) ((sSetTopAdj.homEquiv X W F).app (op ⦋m⦌) s) b =
    W.toSSetObjEquiv (op ⦋m⦌) ((sSetTopAdj.homEquiv X W G).app (op ⦋m⦌) s) b
  rw [toSSetObjEquiv_homEquiv, toSSetObjEquiv_homEquiv]
  exact h m s b

/-- Construct a `TopCat` morphism `|X| ⟶ W` from a compatible family of continuous maps
on simplices. -/
noncomputable def mkToTopHom {X : SSet.{0}} {W : TopCat.{0}}
    (φ : ∀ (m : ℕ), X _⦋m⦌ → C(stdSimplex ℝ (Fin (m + 1)), W))
    (hnat : ∀ {k m : ℕ} (g : ⦋k⦌ ⟶ ⦋m⦌) (s : X _⦋m⦌) (b : stdSimplex ℝ (Fin (k + 1))),
      φ k (X.map g.op s) b = φ m s (stdSimplex.map g b)) : |X| ⟶ W :=
  (sSetTopAdj.homEquiv X W).symm
    { app := fun n => TypeCat.ofHom fun s => (W.toSSetObjEquiv n).symm (φ n.unop.len s)
      naturality := fun {m k} g => by
        obtain ⟨m⟩ := m; obtain ⟨k⟩ := k
        induction m using SimplexCategory.rec with | _ m =>
        induction k using SimplexCategory.rec with | _ k =>
        ext s
        apply (W.toSSetObjEquiv (op ⦋k⦌)).injective
        ext b
        change φ k (X.map g.unop.op s) b =
          W.toSSetObjEquiv (op ⦋k⦌)
            ((TopCat.toSSet.obj W).map g.unop.op ((W.toSSetObjEquiv (op ⦋m⦌)).symm (φ m s))) b
        rw [TopCat.toSSetObjEquiv_naturality_apply, Equiv.apply_symm_apply]
        exact hnat g.unop s b }

lemma mkToTopHom_simplexTop {X : SSet.{0}} {W : TopCat.{0}}
    (φ : ∀ (m : ℕ), X _⦋m⦌ → C(stdSimplex ℝ (Fin (m + 1)), W))
    (hnat : ∀ {k m : ℕ} (g : ⦋k⦌ ⟶ ⦋m⦌) (s : X _⦋m⦌) (b : stdSimplex ℝ (Fin (k + 1))),
      φ k (X.map g.op s) b = φ m s (stdSimplex.map g b))
    {m : ℕ} (s : X _⦋m⦌) (b : stdSimplex ℝ (Fin (m + 1))) :
    mkToTopHom φ hnat (simplexTop s b) = φ m s b := by
  rw [← toSSetObjEquiv_homEquiv]
  unfold mkToTopHom
  rw [Equiv.apply_symm_apply]
  change (W.toSSetObjEquiv (op ⦋m⦌)) ((W.toSSetObjEquiv (op ⦋m⦌)).symm (φ m s)) b = _
  simp

/-- Clamp a real number into `unitInterval`. -/
def clampI (x : ℝ) : unitInterval :=
  ⟨max 0 (min 1 x), le_max_left 0 _, max_le zero_le_one (min_le_left 1 x)⟩

lemma clampI_continuous : Continuous clampI :=
  Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _

lemma clampI_val_of_mem {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : (clampI x : ℝ) = x := by
  change max 0 (min 1 x) = x
  rw [min_eq_right h1, max_eq_right h0]

/-- Build a point of `stdSimplex ℝ (Fin 2)` from `s : unitInterval`. -/
def mkSimp1 (s : unitInterval) : stdSimplex ℝ (Fin 2) :=
  ⟨![1 - (s : ℝ), (s : ℝ)], by
    refine ⟨fun i => ?_, ?_⟩
    · fin_cases i
      · simp; linarith [unitInterval.le_one s]
      · simp; exact unitInterval.nonneg s
    · simp [Fin.sum_univ_two]⟩

lemma mkSimp1_continuous : Continuous mkSimp1 := by
  refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
  fin_cases i
  · exact continuous_const.sub continuous_subtype_val
  · exact continuous_subtype_val

/-- Extract coordinate `1` from `stdSimplex ℝ (Fin 2)` as a point of `unitInterval`. -/
def simp1Coord (u : stdSimplex ℝ (Fin 2)) : unitInterval :=
  ⟨u.1 1, u.2.1 1, by
    have h0 : 0 ≤ u.1 0 := u.2.1 0
    have hsum : u.1 0 + u.1 1 = 1 := by simpa [Fin.sum_univ_two] using u.2.2
    linarith⟩

lemma simp1Coord_continuous : Continuous simp1Coord :=
  Continuous.subtype_mk ((continuous_apply 1).comp continuous_subtype_val) _

lemma mkSimp1_simp1Coord (u : stdSimplex ℝ (Fin 2)) : mkSimp1 (simp1Coord u) = u := by
  ext i
  have hsum : u.1 0 + u.1 1 = 1 := by simpa [Fin.sum_univ_two] using u.2.2
  fin_cases i
  · change 1 - u.1 1 = u.1 0; linarith
  · rfl

/-- Build a point of `stdSimplex ℝ (Fin 3)` from three nonnegative reals summing to `1`. -/
def mkSimp2 (b0 b1 b2 : ℝ) (h0 : 0 ≤ b0) (h1 : 0 ≤ b1) (h2 : 0 ≤ b2)
    (hs : b0 + b1 + b2 = 1) : stdSimplex ℝ (Fin 3) :=
  ⟨![b0, b1, b2], by
    refine ⟨fun i => ?_, ?_⟩
    · fin_cases i <;> simp [h0, h1, h2]
    · simp [Fin.sum_univ_three, hs]⟩

lemma stdSimplex_map_comp {k m r : ℕ} (g : ⦋k⦌ ⟶ ⦋m⦌) (f : ⦋m⦌ ⟶ ⦋r⦌)
    (b : stdSimplex ℝ (Fin (k + 1))) :
    stdSimplex.map (g ≫ f) b = stdSimplex.map f (stdSimplex.map g b) :=
  (stdSimplex.map_comp_apply (f := (g : Fin (k + 1) → Fin (m + 1)))
    (g := (f : Fin (m + 1) → Fin (r + 1))) b).symm

lemma stdSimplex_map_delta0 (s : unitInterval) :
    stdSimplex.map (SimplexCategory.δ (0 : Fin 3)) (mkSimp1 s) =
      mkSimp2 0 (1 - s) s le_rfl (by linarith [unitInterval.le_one s])
        (unitInterval.nonneg s) (by ring) := by
  ext i
  simp only [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Finset.sum_filter]
  change (∑ a : Fin 2, if (SimplexCategory.δ (0 : Fin 3)).toOrderHom a = i then
    (mkSimp1 s).1 a else 0) = _
  rw [Fin.sum_univ_two]
  fin_cases i <;> simp [mkSimp1, mkSimp2, SimplexCategory.δ, Fin.succAbove] <;> rfl

lemma stdSimplex_map_delta1 (s : unitInterval) :
    stdSimplex.map (SimplexCategory.δ (1 : Fin 3)) (mkSimp1 s) =
      mkSimp2 (1 - s) 0 s (by linarith [unitInterval.le_one s]) le_rfl
        (unitInterval.nonneg s) (by ring) := by
  ext i
  simp only [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Finset.sum_filter]
  change (∑ a : Fin 2, if (SimplexCategory.δ (1 : Fin 3)).toOrderHom a = i then
    (mkSimp1 s).1 a else 0) = _
  rw [Fin.sum_univ_two]
  fin_cases i <;> simp [mkSimp1, mkSimp2, SimplexCategory.δ, Fin.succAbove] <;> rfl

lemma stdSimplex_map_delta2 (s : unitInterval) :
    stdSimplex.map (SimplexCategory.δ (2 : Fin 3)) (mkSimp1 s) =
      mkSimp2 (1 - s) s 0 (by linarith [unitInterval.le_one s])
        (unitInterval.nonneg s) le_rfl (by ring) := by
  ext i
  simp only [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Finset.sum_filter]
  change (∑ a : Fin 2, if (SimplexCategory.δ (2 : Fin 3)).toOrderHom a = i then
    (mkSimp1 s).1 a else 0) = _
  rw [Fin.sum_univ_two]
  fin_cases i <;> simp [mkSimp1, mkSimp2, SimplexCategory.δ, Fin.succAbove] <;> rfl

lemma stdSimplex_vertex_zero_eq :
    stdSimplex.vertex (0 : Fin 3) =
      stdSimplex.map (SimplexCategory.δ (2 : Fin 3)) (mkSimp1 0) := by
  rw [stdSimplex_map_delta2]
  ext i; fin_cases i <;> simp [mkSimp2, stdSimplex.vertex] <;> rfl

lemma stdSimplex_vertex_one_eq :
    stdSimplex.vertex (1 : Fin 3) =
      stdSimplex.map (SimplexCategory.δ (2 : Fin 3)) (mkSimp1 1) := by
  rw [stdSimplex_map_delta2]
  ext i; fin_cases i <;> simp [mkSimp2, stdSimplex.vertex] <;> rfl

lemma stdSimplex_vertex_two_eq :
    stdSimplex.vertex (2 : Fin 3) =
      stdSimplex.map (SimplexCategory.δ (0 : Fin 3)) (mkSimp1 1) := by
  rw [stdSimplex_map_delta0]
  ext i; fin_cases i <;> simp [mkSimp2, stdSimplex.vertex] <;> rfl

section HomotopyConstruction

variable {K : SSet.{0}} (v₀ : K _⦋0⦌) (hasAlpha : Bool)

/-- Basepoint in `|CascSSet K v₀ hasAlpha|`. -/
noncomputable def basePt : |CascSSet K v₀ hasAlpha| :=
  simplexTop (CascSimplex.inl v₀ : (CascSSet K v₀ hasAlpha) _⦋0⦌) default

lemma simplexTop_const (m : ℕ) (b : stdSimplex ℝ (Fin (m + 1))) :
    simplexTop (CascSimplex.inl (constSimplex v₀ m) : (CascSSet K v₀ hasAlpha) _⦋m⦌) b =
      basePt v₀ hasAlpha := by
  have h := simplexTop_map (X := CascSSet K v₀ hasAlpha) (SimplexCategory.const ⦋m⦌ ⦋0⦌ 0)
    (CascSimplex.inl v₀ : (CascSSet K v₀ hasAlpha) _⦋0⦌) b
  have hsub : stdSimplex.map (SimplexCategory.const ⦋m⦌ ⦋0⦌ 0) b = default :=
    Subsingleton.elim _ _
  rw [hsub] at h
  exact h

/-- Continuous map `|γ_n| : I → |X|`. -/
noncomputable def gammaTop (n : ℕ) : C(unitInterval, |CascSSet K v₀ hasAlpha|) :=
  (simplexTop (gammaSimplex v₀ hasAlpha n)).comp ⟨mkSimp1, mkSimp1_continuous⟩

/-- Continuous map `|σ_n| : Δ² → |X|`. -/
noncomputable def sigmaTop (n : ℕ) : C(stdSimplex ℝ (Fin 3), |CascSSet K v₀ hasAlpha|) :=
  simplexTop (sigmaSimplex v₀ hasAlpha n)

lemma gammaTop_zero (n : ℕ) : gammaTop v₀ hasAlpha n 0 = basePt v₀ hasAlpha := by
  have h0 : mkSimp1 0 = stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) default := by
    ext i
    simp only [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Finset.sum_filter]
    change (mkSimp1 0).1 i = ∑ a : Fin 1,
      if (SimplexCategory.δ (1 : Fin 2)).toOrderHom a = i then
        (default : stdSimplex ℝ (Fin 1)).1 a else 0
    rw [Fin.sum_univ_one]
    have hd : (default : stdSimplex ℝ (Fin 1)).1 0 = 1 := by
      simpa [Fin.sum_univ_one] using (default : stdSimplex ℝ (Fin 1)).2.2
    fin_cases i <;> simp [mkSimp1, SimplexCategory.δ, Fin.succAbove, hd]
  change simplexTop (gammaSimplex v₀ hasAlpha n) (mkSimp1 0) = _
  rw [h0, ← simplexTop_map]
  change simplexTop ((CascSSet K v₀ hasAlpha).δ 1 (gammaSimplex v₀ hasAlpha n)) default = _
  rw [delta_gamma]
  exact simplexTop_const v₀ hasAlpha 0 default

lemma gammaTop_one (n : ℕ) : gammaTop v₀ hasAlpha n 1 = basePt v₀ hasAlpha := by
  have h1 : mkSimp1 1 = stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) default := by
    ext i
    simp only [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Finset.sum_filter]
    change (mkSimp1 1).1 i = ∑ a : Fin 1,
      if (SimplexCategory.δ (0 : Fin 2)).toOrderHom a = i then
        (default : stdSimplex ℝ (Fin 1)).1 a else 0
    rw [Fin.sum_univ_one]
    have hd : (default : stdSimplex ℝ (Fin 1)).1 0 = 1 := by
      simpa [Fin.sum_univ_one] using (default : stdSimplex ℝ (Fin 1)).2.2
    fin_cases i <;> simp [mkSimp1, SimplexCategory.δ, Fin.succAbove, hd]
  change simplexTop (gammaSimplex v₀ hasAlpha n) (mkSimp1 1) = _
  rw [h1, ← simplexTop_map]
  change simplexTop ((CascSSet K v₀ hasAlpha).δ 0 (gammaSimplex v₀ hasAlpha n)) default = _
  rw [delta_gamma]
  exact simplexTop_const v₀ hasAlpha 0 default

lemma sigmaTop_delta0 (n : ℕ) (s : unitInterval) :
    sigmaTop v₀ hasAlpha n (mkSimp2 0 (1 - s) s le_rfl
      (by linarith [unitInterval.le_one s]) (unitInterval.nonneg s) (by ring)) =
      gammaTop v₀ hasAlpha (n + 1) s := by
  rw [← stdSimplex_map_delta0]
  change simplexTop (sigmaSimplex v₀ hasAlpha n) _ = _
  rw [← simplexTop_map]
  change simplexTop ((CascSSet K v₀ hasAlpha).δ 0 (sigmaSimplex v₀ hasAlpha n)) (mkSimp1 s) = _
  rw [delta0_sigma]; rfl

lemma sigmaTop_delta1 (n : ℕ) (s : unitInterval) :
    sigmaTop v₀ hasAlpha n (mkSimp2 (1 - s) 0 s
      (by linarith [unitInterval.le_one s]) le_rfl (unitInterval.nonneg s) (by ring)) =
      gammaTop v₀ hasAlpha (n + 1) s := by
  rw [← stdSimplex_map_delta1]
  change simplexTop (sigmaSimplex v₀ hasAlpha n) _ = _
  rw [← simplexTop_map]
  change simplexTop ((CascSSet K v₀ hasAlpha).δ 1 (sigmaSimplex v₀ hasAlpha n)) (mkSimp1 s) = _
  rw [delta1_sigma]; rfl

lemma sigmaTop_delta2 (n : ℕ) (s : unitInterval) :
    sigmaTop v₀ hasAlpha n (mkSimp2 (1 - s) s 0
      (by linarith [unitInterval.le_one s]) (unitInterval.nonneg s) le_rfl (by ring)) =
      gammaTop v₀ hasAlpha n s := by
  rw [← stdSimplex_map_delta2]
  change simplexTop (sigmaSimplex v₀ hasAlpha n) _ = _
  rw [← simplexTop_map]
  change simplexTop ((CascSSet K v₀ hasAlpha).δ 2 (sigmaSimplex v₀ hasAlpha n)) (mkSimp1 s) = _
  rw [delta2_sigma]; rfl

/-- Retraction helper on `Δ²`: slides `(b0, b1, b2)` by `τ = min t (min b0 b1)` toward
vertex `2`. -/
def slideSimp2 (b : stdSimplex ℝ (Fin 3)) (t : unitInterval) : stdSimplex ℝ (Fin 3) :=
  let m := min (b.1 0) (b.1 1)
  let τ := min (t : ℝ) m
  mkSimp2 (b.1 0 - τ) (b.1 1 - τ) (b.1 2 + 2 * τ)
    (by have : τ ≤ b.1 0 := le_trans (min_le_right _ _) (min_le_left _ _); linarith)
    (by have : τ ≤ b.1 1 := le_trans (min_le_right _ _) (min_le_right _ _); linarith)
    (by
      have : 0 ≤ τ := le_min (unitInterval.nonneg t) (le_min (b.2.1 0) (b.2.1 1))
      linarith [b.2.1 2])
    (by have h := b.2.2; rw [Fin.sum_univ_three] at h; linarith)

lemma slideSimp2_continuous : Continuous (fun p : stdSimplex ℝ (Fin 3) × unitInterval =>
    slideSimp2 p.1 p.2) := by
  refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
  have hb0 : Continuous (fun p : stdSimplex ℝ (Fin 3) × unitInterval => p.1.1 0) :=
    (continuous_apply 0).comp (continuous_subtype_val.comp continuous_fst)
  have hb1 : Continuous (fun p : stdSimplex ℝ (Fin 3) × unitInterval => p.1.1 1) :=
    (continuous_apply 1).comp (continuous_subtype_val.comp continuous_fst)
  have hb2 : Continuous (fun p : stdSimplex ℝ (Fin 3) × unitInterval => p.1.1 2) :=
    (continuous_apply 2).comp (continuous_subtype_val.comp continuous_fst)
  have ht : Continuous (fun p : stdSimplex ℝ (Fin 3) × unitInterval => (p.2 : ℝ)) :=
    continuous_subtype_val.comp continuous_snd
  have hτ : Continuous (fun p : stdSimplex ℝ (Fin 3) × unitInterval =>
      min (p.2 : ℝ) (min (p.1.1 0) (p.1.1 1))) := ht.min (hb0.min hb1)
  fin_cases i
  · exact hb0.sub hτ
  · exact hb1.sub hτ
  · exact hb2.add (continuous_const.mul hτ)

lemma sigmaTop_slideSimp2_at_m (n : ℕ) (b : stdSimplex ℝ (Fin 3)) (t : unitInterval)
    (ht : min (b.1 0) (b.1 1) ≤ (t : ℝ)) :
    sigmaTop v₀ hasAlpha n (slideSimp2 b t) =
      gammaTop v₀ hasAlpha (n + 1) (clampI (b.1 2 + 2 * min (b.1 0) (b.1 1))) := by
  have hsum : b.1 0 + b.1 1 + b.1 2 = 1 := by simpa [Fin.sum_univ_three] using b.2.2
  have hm0 : 0 ≤ min (b.1 0) (b.1 1) := le_min (b.2.1 0) (b.2.1 1)
  have hw0 : 0 ≤ b.1 2 + 2 * min (b.1 0) (b.1 1) := by linarith [b.2.1 2]
  have hw1 : b.1 2 + 2 * min (b.1 0) (b.1 1) ≤ 1 := by
    have h1 := min_le_left (b.1 0) (b.1 1)
    have h2 := min_le_right (b.1 0) (b.1 1)
    linarith
  set w := clampI (b.1 2 + 2 * min (b.1 0) (b.1 1))
  have hwv : (w : ℝ) = b.1 2 + 2 * min (b.1 0) (b.1 1) := clampI_val_of_mem hw0 hw1
  have hτ : min (t : ℝ) (min (b.1 0) (b.1 1)) = min (b.1 0) (b.1 1) := min_eq_right ht
  rcases le_total (b.1 0) (b.1 1) with hle | hle
  · have hmin : min (b.1 0) (b.1 1) = b.1 0 := min_eq_left hle
    have hEq : slideSimp2 b t =
        mkSimp2 0 (1 - (w : ℝ)) (w : ℝ) le_rfl (by linarith [unitInterval.le_one w])
          (unitInterval.nonneg w) (by ring) := by
      ext i; fin_cases i
      · change b.1 0 - min (t : ℝ) (min (b.1 0) (b.1 1)) = 0; rw [hτ, hmin]; ring
      · change b.1 1 - min (t : ℝ) (min (b.1 0) (b.1 1)) = 1 - (w : ℝ); rw [hτ, hwv, hmin]; linarith
      · change b.1 2 + 2 * min (t : ℝ) (min (b.1 0) (b.1 1)) = (w : ℝ); rw [hτ, hwv]
    rw [hEq, sigmaTop_delta0]
  · have hmin : min (b.1 0) (b.1 1) = b.1 1 := min_eq_right hle
    have hEq : slideSimp2 b t =
        mkSimp2 (1 - (w : ℝ)) 0 (w : ℝ) (by linarith [unitInterval.le_one w]) le_rfl
          (unitInterval.nonneg w) (by ring) := by
      ext i; fin_cases i
      · change b.1 0 - min (t : ℝ) (min (b.1 0) (b.1 1)) = 1 - (w : ℝ); rw [hτ, hwv, hmin]; linarith
      · change b.1 1 - min (t : ℝ) (min (b.1 0) (b.1 1)) = 0; rw [hτ, hmin]; ring
      · change b.1 2 + 2 * min (t : ℝ) (min (b.1 0) (b.1 1)) = (w : ℝ); rw [hτ, hwv]
    rw [hEq, sigmaTop_delta1]

/-- Explicit contracting homotopy `Φ₁(γ_n) : I × I → |X|` of `γ_n` to `basePt`. -/
noncomputable def phi1 (n : ℕ) : C(unitInterval × unitInterval, |CascSSet K v₀ hasAlpha|) :=
  ⟨fun p =>
    let s := p.1
    let t := p.2
    let m := min (1 - (s : ℝ)) (s : ℝ)
    if (t : ℝ) ≤ m then
      sigmaTop v₀ hasAlpha n (slideSimp2 (mkSimp2 (1 - s) s 0
        (by linarith [unitInterval.le_one s]) (unitInterval.nonneg s) le_rfl (by ring)) t)
    else
      gammaTop v₀ hasAlpha (n + 1) (clampI ((1 - (t : ℝ)) / (1 - m) * (2 * m))), by
    have hs : Continuous (fun p : unitInterval × unitInterval => (p.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    have ht : Continuous (fun p : unitInterval × unitInterval => (p.2 : ℝ)) :=
      continuous_subtype_val.comp continuous_snd
    have hm : Continuous (fun p : unitInterval × unitInterval =>
        min (1 - (p.1 : ℝ)) (p.1 : ℝ)) := (continuous_const.sub hs).min hs
    have hbr1 : Continuous (fun p : unitInterval × unitInterval =>
        sigmaTop v₀ hasAlpha n (slideSimp2 (mkSimp2 (1 - (p.1 : ℝ)) (p.1 : ℝ) 0
          (by linarith [unitInterval.le_one p.1]) (unitInterval.nonneg p.1) le_rfl
          (by ring)) p.2)) := by
      have hfst : Continuous (fun p : unitInterval × unitInterval =>
          mkSimp2 (1 - (p.1 : ℝ)) (p.1 : ℝ) 0
            (by linarith [unitInterval.le_one p.1]) (unitInterval.nonneg p.1) le_rfl
            (by ring)) := by
        refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
        fin_cases i
        · exact continuous_const.sub hs
        · exact hs
        · exact continuous_const
      exact (sigmaTop v₀ hasAlpha n).continuous.comp
        (slideSimp2_continuous.comp (hfst.prodMk continuous_snd))
    have hbr2 : Continuous (fun p : unitInterval × unitInterval =>
        gammaTop v₀ hasAlpha (n + 1) (clampI ((1 - (p.2 : ℝ)) /
          (1 - min (1 - (p.1 : ℝ)) (p.1 : ℝ)) * (2 * min (1 - (p.1 : ℝ)) (p.1 : ℝ))))) := by
      refine (gammaTop v₀ hasAlpha (n + 1)).continuous.comp (clampI_continuous.comp ?_)
      refine Continuous.mul (Continuous.div (continuous_const.sub ht) (continuous_const.sub hm) ?_)
        (continuous_const.mul hm)
      intro p
      have hle : min (1 - (p.1 : ℝ)) (p.1 : ℝ) ≤ 1 / 2 := by
        rcases le_total (p.1 : ℝ) (1 / 2) with h | h
        · exact le_trans (min_le_right _ _) h
        · exact le_trans (min_le_left _ _) (by linarith)
      linarith
    refine Continuous.if_le hbr1 hbr2 ht hm (fun p hp => ?_)
    have hEq := sigmaTop_slideSimp2_at_m v₀ hasAlpha n
      (mkSimp2 (1 - (p.1 : ℝ)) (p.1 : ℝ) 0 (by linarith [unitInterval.le_one p.1])
        (unitInterval.nonneg p.1) le_rfl (by ring)) p.2
      (by change min (1 - (p.1 : ℝ)) (p.1 : ℝ) ≤ (p.2 : ℝ); linarith)
    have hsimp : (mkSimp2 (1 - (p.1 : ℝ)) (p.1 : ℝ) 0 (by linarith [unitInterval.le_one p.1])
        (unitInterval.nonneg p.1) le_rfl (by ring)).1 2 +
        2 * min ((mkSimp2 (1 - (p.1 : ℝ)) (p.1 : ℝ) 0 (by linarith [unitInterval.le_one p.1])
          (unitInterval.nonneg p.1) le_rfl (by ring)).1 0)
        ((mkSimp2 (1 - (p.1 : ℝ)) (p.1 : ℝ) 0 (by linarith [unitInterval.le_one p.1])
          (unitInterval.nonneg p.1) le_rfl (by ring)).1 1) =
        2 * min (1 - (p.1 : ℝ)) (p.1 : ℝ) := by
      change 0 + 2 * min (1 - (p.1 : ℝ)) (p.1 : ℝ) = _; ring
    rw [hsimp] at hEq
    rw [hEq]
    congr 2
    have hle : min (1 - (p.1 : ℝ)) (p.1 : ℝ) ≤ 1 / 2 := by
      rcases le_total (p.1 : ℝ) (1 / 2) with h | h
      · exact le_trans (min_le_right _ _) h
      · exact le_trans (min_le_left _ _) (by linarith)
    have hne : 1 - min (1 - (p.1 : ℝ)) (p.1 : ℝ) ≠ 0 := by linarith
    rw [hp, div_self hne, one_mul]⟩

lemma phi1_t0 (n : ℕ) (s : unitInterval) :
    phi1 v₀ hasAlpha n (s, 0) = gammaTop v₀ hasAlpha n s := by
  have hm0 : ((0 : unitInterval) : ℝ) ≤ min (1 - (s : ℝ)) (s : ℝ) := by
    change (0 : ℝ) ≤ min (1 - (s : ℝ)) (s : ℝ)
    exact le_min (by linarith [unitInterval.le_one s]) (unitInterval.nonneg s)
  dsimp only [phi1, ContinuousMap.coe_mk]
  rw [if_pos hm0]
  have hτ : min ((0 : unitInterval) : ℝ) (min (1 - (s : ℝ)) (s : ℝ)) = 0 :=
    min_eq_left hm0
  have hEq : slideSimp2 (mkSimp2 (1 - s) s 0 (by linarith [unitInterval.le_one s])
      (unitInterval.nonneg s) le_rfl (by ring)) 0 =
      mkSimp2 (1 - s) s 0 (by linarith [unitInterval.le_one s])
        (unitInterval.nonneg s) le_rfl (by ring) := by
    ext i; fin_cases i
    · change (1 - (s : ℝ)) - min ((0 : unitInterval) : ℝ) (min (1 - (s : ℝ)) (s : ℝ)) = 1 - s
      rw [hτ, sub_zero]
    · change (s : ℝ) - min ((0 : unitInterval) : ℝ) (min (1 - (s : ℝ)) (s : ℝ)) = s
      rw [hτ, sub_zero]
    · change 0 + 2 * min ((0 : unitInterval) : ℝ) (min (1 - (s : ℝ)) (s : ℝ)) = 0
      rw [hτ]; ring
  rw [hEq, sigmaTop_delta2]

lemma phi1_t1 (n : ℕ) (s : unitInterval) :
    phi1 v₀ hasAlpha n (s, 1) = basePt v₀ hasAlpha := by
  have hm : min (1 - (s : ℝ)) (s : ℝ) ≤ 1 / 2 := by
    rcases le_total (s : ℝ) (1 / 2) with h | h
    · exact le_trans (min_le_right _ _) h
    · exact le_trans (min_le_left _ _) (by linarith)
  dsimp only [phi1, ContinuousMap.coe_mk]
  rw [if_neg (show ¬ (((1 : unitInterval) : ℝ) ≤ min (1 - (s : ℝ)) (s : ℝ)) by
    change ¬ ((1 : ℝ) ≤ min (1 - (s : ℝ)) (s : ℝ)); linarith)]
  have h0 : clampI ((1 - ((1 : unitInterval) : ℝ)) / (1 - min (1 - (s : ℝ)) (s : ℝ)) *
      (2 * min (1 - (s : ℝ)) (s : ℝ))) = 0 := by
    ext; simp [clampI]
  rw [h0, gammaTop_zero]

lemma phi1_s0 (n : ℕ) (t : unitInterval) :
    phi1 v₀ hasAlpha n (0, t) = basePt v₀ hasAlpha := by
  dsimp only [phi1, ContinuousMap.coe_mk]
  have hm : min (1 - ((0 : unitInterval) : ℝ)) ((0 : unitInterval) : ℝ) = 0 := by simp
  rw [hm]
  by_cases ht : (t : ℝ) ≤ 0
  · rw [if_pos ht]
    have ht0 : t = 0 := Subtype.ext (le_antisymm ht (unitInterval.nonneg t))
    subst ht0
    have hEq : slideSimp2 (mkSimp2 (1 - ((0 : unitInterval) : ℝ)) ((0 : unitInterval) : ℝ) 0
        (by linarith [unitInterval.le_one (0 : unitInterval)]) (unitInterval.nonneg 0) le_rfl
        (by ring)) 0 = mkSimp2 (1 - ((0 : unitInterval) : ℝ)) ((0 : unitInterval) : ℝ) 0
        (by linarith [unitInterval.le_one (0 : unitInterval)]) (unitInterval.nonneg 0) le_rfl
        (by ring) := by
      ext i; fin_cases i <;> simp [slideSimp2, mkSimp2]
    rw [hEq, sigmaTop_delta2, gammaTop_zero]
  · rw [if_neg ht]
    have h0 : clampI ((1 - (t : ℝ)) / (1 - 0) * (2 * 0)) = 0 := by ext; simp [clampI]
    rw [h0, gammaTop_zero]

lemma phi1_s1 (n : ℕ) (t : unitInterval) :
    phi1 v₀ hasAlpha n (1, t) = basePt v₀ hasAlpha := by
  dsimp only [phi1, ContinuousMap.coe_mk]
  have hm : min (1 - ((1 : unitInterval) : ℝ)) ((1 : unitInterval) : ℝ) = 0 := by simp
  rw [hm]
  by_cases ht : (t : ℝ) ≤ 0
  · rw [if_pos ht]
    have ht0 : t = 0 := Subtype.ext (le_antisymm ht (unitInterval.nonneg t))
    subst ht0
    have hEq : slideSimp2 (mkSimp2 (1 - ((1 : unitInterval) : ℝ)) ((1 : unitInterval) : ℝ) 0
        (by linarith [unitInterval.le_one (1 : unitInterval)]) (unitInterval.nonneg 1) le_rfl
        (by ring)) 0 = mkSimp2 (1 - ((1 : unitInterval) : ℝ)) ((1 : unitInterval) : ℝ) 0
        (by linarith [unitInterval.le_one (1 : unitInterval)]) (unitInterval.nonneg 1) le_rfl
        (by ring) := by
      ext i; fin_cases i <;> simp [slideSimp2, mkSimp2]
    rw [hEq, sigmaTop_delta2, gammaTop_one]
  · rw [if_neg ht]
    have h0 : clampI ((1 - (t : ℝ)) / (1 - 0) * (2 * 0)) = 0 := by ext; simp [clampI]
    rw [h0, gammaTop_zero]

/-- Auxiliary second branch of `Φ₂(σ_n)` on `Δ² × I`, proved continuous everywhere via compactness
of `unitInterval` (tube lemma at `w = 0`). -/
noncomputable def phi2Branch2Fun (n : ℕ) (p : stdSimplex ℝ (Fin 3) × unitInterval) :
    |CascSSet K v₀ hasAlpha| :=
  let b := p.1
  let t := p.2
  let m := min (b.1 0) (b.1 1)
  let w := b.1 2 + 2 * m
  let t' := (clampI (((t : ℝ) - m) / (1 - m)) : ℝ)
  let lam := if w = 0 then 0 else (2 * m) / w
  let sArg := clampI ((1 - t') * w + t' * max 0 (1 - 2 * lam) * w)
  let uArg := clampI (t' * min 1 (2 - 2 * lam))
  phi1 v₀ hasAlpha (n + 1) (sArg, uArg)

lemma phi2Branch2_continuous (n : ℕ) : Continuous (phi2Branch2Fun v₀ hasAlpha n) := by
  rw [continuous_iff_continuousAt]
  intro p
  have hb0 : Continuous (fun q : stdSimplex ℝ (Fin 3) × unitInterval => q.1.1 0) :=
    (continuous_apply 0).comp (continuous_subtype_val.comp continuous_fst)
  have hb1 : Continuous (fun q : stdSimplex ℝ (Fin 3) × unitInterval => q.1.1 1) :=
    (continuous_apply 1).comp (continuous_subtype_val.comp continuous_fst)
  have hb2 : Continuous (fun q : stdSimplex ℝ (Fin 3) × unitInterval => q.1.1 2) :=
    (continuous_apply 2).comp (continuous_subtype_val.comp continuous_fst)
  have ht : Continuous (fun q : stdSimplex ℝ (Fin 3) × unitInterval => (q.2 : ℝ)) :=
    continuous_subtype_val.comp continuous_snd
  have hm : Continuous (fun q : stdSimplex ℝ (Fin 3) × unitInterval =>
      min (q.1.1 0) (q.1.1 1)) := hb0.min hb1
  have hw : Continuous (fun q : stdSimplex ℝ (Fin 3) × unitInterval =>
      q.1.1 2 + 2 * min (q.1.1 0) (q.1.1 1)) := hb2.add (continuous_const.mul hm)
  have h1m : ∀ q : stdSimplex ℝ (Fin 3) × unitInterval,
      1 - min (q.1.1 0) (q.1.1 1) ≠ 0 := by
    intro q
    have hsum : q.1.1 0 + q.1.1 1 + q.1.1 2 = 1 := by simpa [Fin.sum_univ_three] using q.1.2.2
    have hle : min (q.1.1 0) (q.1.1 1) ≤ 1 / 2 := by
      have h1 := min_le_left (q.1.1 0) (q.1.1 1)
      have h2 := min_le_right (q.1.1 0) (q.1.1 1)
      linarith [q.1.2.1 2]
    linarith
  have ht' : Continuous (fun q : stdSimplex ℝ (Fin 3) × unitInterval =>
      (clampI (((q.2 : ℝ) - min (q.1.1 0) (q.1.1 1)) / (1 - min (q.1.1 0) (q.1.1 1))) : ℝ)) :=
    continuous_subtype_val.comp (clampI_continuous.comp
      ((ht.sub hm).div (continuous_const.sub hm) h1m))
  by_cases hwp : p.1.1 2 + 2 * min (p.1.1 0) (p.1.1 1) = 0
  · -- Tube lemma at w = 0
    have hpval : phi2Branch2Fun v₀ hasAlpha n p = basePt v₀ hasAlpha := by
      dsimp only [phi2Branch2Fun]
      have hs0 : clampI ((1 - (clampI (((p.2 : ℝ) - min (p.1.1 0) (p.1.1 1)) /
          (1 - min (p.1.1 0) (p.1.1 1))) : ℝ)) * (p.1.1 2 + 2 * min (p.1.1 0) (p.1.1 1)) +
          (clampI (((p.2 : ℝ) - min (p.1.1 0) (p.1.1 1)) /
            (1 - min (p.1.1 0) (p.1.1 1))) : ℝ) *
            max 0 (1 - 2 * if p.1.1 2 + 2 * min (p.1.1 0) (p.1.1 1) = 0 then 0
              else 2 * min (p.1.1 0) (p.1.1 1) / (p.1.1 2 + 2 * min (p.1.1 0) (p.1.1 1))) *
            (p.1.1 2 + 2 * min (p.1.1 0) (p.1.1 1))) = 0 := by
        rw [hwp]; ext; simp [clampI]
      rw [hs0, phi1_s0]
    rw [ContinuousAt, hpval]
    intro U hU
    rw [Filter.mem_map]
    -- Use compactness of unitInterval: {0} × univ ⊆ (phi1 (n+1))⁻¹' U
    have hpre : IsOpen ((phi1 v₀ hasAlpha (n + 1)) ⁻¹' (interior U)) :=
      isOpen_interior.preimage (phi1 v₀ hasAlpha (n + 1)).continuous
    have hsub : ({(0 : unitInterval)} : Set unitInterval) ×ˢ (Set.univ : Set unitInterval) ⊆
        (phi1 v₀ hasAlpha (n + 1)) ⁻¹' (interior U) := by
      rintro ⟨s, u⟩ ⟨hs0, _⟩
      simp only [Set.mem_singleton_iff] at hs0
      subst hs0
      simp only [Set.mem_preimage, phi1_s0]
      exact mem_interior_iff_mem_nhds.mpr hU
    obtain ⟨V, W, hVo, _, h0V, hWu, hVW⟩ :=
      generalized_tube_lemma isCompact_singleton isCompact_univ hpre hsub
    have hV0 : (0 : unitInterval) ∈ V := h0V rfl
    have hVnhds : V ∈ nhds (0 : unitInterval) := hVo.mem_nhds hV0
    rw [Metric.mem_nhds_iff] at hVnhds
    obtain ⟨δ, hδpos, hδball⟩ := hVnhds
    have hw_nhds : (Set.ofPred fun q : stdSimplex ℝ (Fin 3) × unitInterval =>
        q.1.1 2 + 2 * min (q.1.1 0) (q.1.1 1) < δ) ∈ nhds p := by
      have hopen : IsOpen (Set.ofPred fun q : stdSimplex ℝ (Fin 3) × unitInterval =>
          q.1.1 2 + 2 * min (q.1.1 0) (q.1.1 1) < δ) :=
        isOpen_lt hw continuous_const
      exact hopen.mem_nhds (by
        change p.1.1 2 + 2 * min (p.1.1 0) (p.1.1 1) < δ
        rw [hwp]; exact hδpos)
    refine Filter.mem_of_superset hw_nhds fun q hq => ?_
    change phi2Branch2Fun v₀ hasAlpha n q ∈ U
    dsimp only [phi2Branch2Fun]
    set m := min (q.1.1 0) (q.1.1 1)
    set w := q.1.1 2 + 2 * m
    set t' := (clampI (((q.2 : ℝ) - m) / (1 - m)) : ℝ)
    set lam := if w = 0 then 0 else (2 * m) / w
    set sArg := clampI ((1 - t') * w + t' * max 0 (1 - 2 * lam) * w)
    set uArg := clampI (t' * min 1 (2 - 2 * lam))
    have hm0 : 0 ≤ m := le_min (q.1.2.1 0) (q.1.2.1 1)
    have hw0 : 0 ≤ w := by linarith [q.1.2.1 2]
    have hlam0 : 0 ≤ lam := by
      dsimp only [lam]; split_ifs
      · exact le_rfl
      · exact div_nonneg (by linarith) hw0
    have hmax1 : max 0 (1 - 2 * lam) ≤ 1 := max_le zero_le_one (by linarith)
    have ht'0 : 0 ≤ t' := unitInterval.nonneg _
    have ht'1 : t' ≤ 1 := unitInterval.le_one _
    have hsle : (sArg : ℝ) ≤ w := by
      change max 0 (min 1 ((1 - t') * w + t' * max 0 (1 - 2 * lam) * w)) ≤ w
      refine max_le hw0 (le_trans (min_le_right _ _) ?_)
      have : t' * max 0 (1 - 2 * lam) * w ≤ t' * 1 * w := by
        have h1 : t' * max 0 (1 - 2 * lam) ≤ t' * 1 := mul_le_mul_of_nonneg_left hmax1 ht'0
        exact mul_le_mul_of_nonneg_right h1 hw0
      linarith
    have hsV : sArg ∈ V := by
      apply hδball
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
      change abs ((sArg : ℝ) - 0) < δ
      rw [sub_zero, abs_of_nonneg (unitInterval.nonneg sArg)]
      exact lt_of_le_of_lt hsle hq
    exact interior_subset (hVW ⟨hsV, hWu (Set.mem_univ uArg)⟩)
  · -- Near w > 0, lam = (2*m)/w is continuous
    have hopen : IsOpen (Set.ofPred fun q : stdSimplex ℝ (Fin 3) × unitInterval =>
        q.1.1 2 + 2 * min (q.1.1 0) (q.1.1 1) ≠ 0) :=
      isOpen_ne.preimage hw
    have hev : (Set.ofPred fun q : stdSimplex ℝ (Fin 3) × unitInterval =>
        q.1.1 2 + 2 * min (q.1.1 0) (q.1.1 1) ≠ 0) ∈ nhds p := hopen.mem_nhds hwp
    have hcont_at : ContinuousAt (fun q : stdSimplex ℝ (Fin 3) × unitInterval =>
        let m := min (q.1.1 0) (q.1.1 1)
        let w := q.1.1 2 + 2 * m
        let t' := (clampI (((q.2 : ℝ) - m) / (1 - m)) : ℝ)
        let lam := (2 * m) / w
        phi1 v₀ hasAlpha (n + 1)
          (clampI ((1 - t') * w + t' * max 0 (1 - 2 * lam) * w),
           clampI (t' * min 1 (2 - 2 * lam)))) p := by
      have hlam : ContinuousAt (fun q : stdSimplex ℝ (Fin 3) × unitInterval =>
          (2 * min (q.1.1 0) (q.1.1 1)) / (q.1.1 2 + 2 * min (q.1.1 0) (q.1.1 1))) p :=
        (continuous_const.mul hm).continuousAt.div hw.continuousAt hwp
      have hsArg : ContinuousAt (fun q : stdSimplex ℝ (Fin 3) × unitInterval =>
          let m := min (q.1.1 0) (q.1.1 1)
          let w := q.1.1 2 + 2 * m
          let t' := (clampI (((q.2 : ℝ) - m) / (1 - m)) : ℝ)
          let lam := (2 * m) / w
          clampI ((1 - t') * w + t' * max 0 (1 - 2 * lam) * w)) p :=
        clampI_continuous.continuousAt.comp
          (((continuous_const.sub ht').continuousAt.mul hw.continuousAt).add
            ((ht'.continuousAt.mul (continuousAt_const.max
              (continuousAt_const.sub (continuousAt_const.mul hlam)))).mul hw.continuousAt))
      have huArg : ContinuousAt (fun q : stdSimplex ℝ (Fin 3) × unitInterval =>
          let m := min (q.1.1 0) (q.1.1 1)
          let w := q.1.1 2 + 2 * m
          let t' := (clampI (((q.2 : ℝ) - m) / (1 - m)) : ℝ)
          let lam := (2 * m) / w
          clampI (t' * min 1 (2 - 2 * lam))) p :=
        clampI_continuous.continuousAt.comp
          (ht'.continuousAt.mul (continuousAt_const.min
            (continuousAt_const.sub (continuousAt_const.mul hlam))))
      exact (phi1 v₀ hasAlpha (n + 1)).continuous.continuousAt.comp (hsArg.prodMk huArg)
    refine hcont_at.congr (Filter.mem_of_superset hev fun q hq => ?_)
    change q.1.1 2 + 2 * min (q.1.1 0) (q.1.1 1) ≠ 0 at hq
    change _ = phi2Branch2Fun v₀ hasAlpha n q
    simp only [phi2Branch2Fun, hq, ↓reduceIte]

/-- Explicit contracting homotopy `Φ₂(σ_n) : Δ² × I → |X|` of `σ_n` to `basePt`. -/
noncomputable def phi2 (n : ℕ) :
    C(stdSimplex ℝ (Fin 3) × unitInterval, |CascSSet K v₀ hasAlpha|) :=
  ⟨fun p =>
    if (p.2 : ℝ) ≤ min (p.1.1 0) (p.1.1 1) then
      sigmaTop v₀ hasAlpha n (slideSimp2 p.1 p.2)
    else
      phi2Branch2Fun v₀ hasAlpha n p, by
    have hb0 : Continuous (fun q : stdSimplex ℝ (Fin 3) × unitInterval => q.1.1 0) :=
      (continuous_apply 0).comp (continuous_subtype_val.comp continuous_fst)
    have hb1 : Continuous (fun q : stdSimplex ℝ (Fin 3) × unitInterval => q.1.1 1) :=
      (continuous_apply 1).comp (continuous_subtype_val.comp continuous_fst)
    have ht : Continuous (fun q : stdSimplex ℝ (Fin 3) × unitInterval => (q.2 : ℝ)) :=
      continuous_subtype_val.comp continuous_snd
    have hm : Continuous (fun q : stdSimplex ℝ (Fin 3) × unitInterval =>
        min (q.1.1 0) (q.1.1 1)) := hb0.min hb1
    refine Continuous.if_le ((sigmaTop v₀ hasAlpha n).continuous.comp slideSimp2_continuous)
      (phi2Branch2_continuous v₀ hasAlpha n) ht hm (fun p hp => ?_)
    rw [sigmaTop_slideSimp2_at_m v₀ hasAlpha n p.1 p.2 (le_of_eq hp.symm)]
    dsimp only [phi2Branch2Fun]
    have ht0 : clampI (((p.2 : ℝ) - min (p.1.1 0) (p.1.1 1)) /
        (1 - min (p.1.1 0) (p.1.1 1))) = 0 := by
      rw [hp, sub_self, zero_div]; ext; simp [clampI]
    rw [ht0]
    change _ = phi1 v₀ hasAlpha (n + 1)
      (clampI ((1 - 0) * _ + 0 * _ * _), clampI (0 * _))
    simp only [sub_zero, one_mul, zero_mul, add_zero]
    have hu0 : clampI (0 : ℝ) = 0 := by ext; simp [clampI]
    rw [hu0, phi1_t0]⟩

lemma phi2_t0 (n : ℕ) (b : stdSimplex ℝ (Fin 3)) :
    phi2 v₀ hasAlpha n (b, 0) = sigmaTop v₀ hasAlpha n b := by
  have hm0 : ((0 : unitInterval) : ℝ) ≤ min (b.1 0) (b.1 1) := le_min (b.2.1 0) (b.2.1 1)
  dsimp only [phi2, ContinuousMap.coe_mk]
  rw [if_pos hm0]
  have hτ : min ((0 : unitInterval) : ℝ) (min (b.1 0) (b.1 1)) = 0 := min_eq_left hm0
  have hEq : slideSimp2 b 0 = b := by
    ext i; fin_cases i
    · change b.1 0 - min ((0 : unitInterval) : ℝ) (min (b.1 0) (b.1 1)) = b.1 0; rw [hτ, sub_zero]
    · change b.1 1 - min ((0 : unitInterval) : ℝ) (min (b.1 0) (b.1 1)) = b.1 1; rw [hτ, sub_zero]
    · change b.1 2 + 2 * min ((0 : unitInterval) : ℝ) (min (b.1 0) (b.1 1)) = b.1 2; rw [hτ]; ring
  rw [hEq]

lemma phi2_t1 (n : ℕ) (b : stdSimplex ℝ (Fin 3)) :
    phi2 v₀ hasAlpha n (b, 1) = basePt v₀ hasAlpha := by
  have hsum : b.1 0 + b.1 1 + b.1 2 = 1 := by simpa [Fin.sum_univ_three] using b.2.2
  have hmle : min (b.1 0) (b.1 1) ≤ 1 / 2 := by
    have h1 := min_le_left (b.1 0) (b.1 1)
    have h2 := min_le_right (b.1 0) (b.1 1)
    linarith [b.2.1 2]
  dsimp only [phi2, ContinuousMap.coe_mk]
  rw [if_neg (show ¬ (((1 : unitInterval) : ℝ) ≤ min (b.1 0) (b.1 1)) by
    change ¬ ((1 : ℝ) ≤ min (b.1 0) (b.1 1)); linarith)]
  dsimp only [phi2Branch2Fun]
  have hne : 1 - min (b.1 0) (b.1 1) ≠ 0 := by linarith
  have ht1 : clampI ((((1 : unitInterval) : ℝ) - min (b.1 0) (b.1 1)) /
      (1 - min (b.1 0) (b.1 1))) = 1 := by
    change clampI ((1 - min (b.1 0) (b.1 1)) / (1 - min (b.1 0) (b.1 1))) = 1
    rw [div_self hne]; ext; simp [clampI]
  rw [ht1]
  change phi1 v₀ hasAlpha (n + 1)
    (clampI ((1 - 1) * _ + 1 * max 0 (1 - 2 * _) * _), clampI (1 * min 1 (2 - 2 * _))) = _
  set m := min (b.1 0) (b.1 1)
  set w := b.1 2 + 2 * m
  set lam := if w = 0 then 0 else (2 * m) / w
  by_cases hlam : lam ≤ 1 / 2
  · have hu1 : clampI (1 * min 1 (2 - 2 * lam)) = 1 := by
      have : min 1 (2 - 2 * lam) = 1 := min_eq_left (by linarith)
      rw [one_mul, this]; ext; simp [clampI]
    rw [hu1, phi1_t1]
  · have hs0 : clampI ((1 - 1) * w + 1 * max 0 (1 - 2 * lam) * w) = 0 := by
      have : max 0 (1 - 2 * lam) = 0 := max_eq_left (by linarith)
      rw [sub_self, zero_mul, zero_add, one_mul, this, zero_mul]; ext; simp [clampI]
    rw [hs0, phi1_s0]

lemma phi2_delta0 (n : ℕ) (s t : unitInterval) :
    phi2 v₀ hasAlpha n (stdSimplex.map (SimplexCategory.δ (0 : Fin 3)) (mkSimp1 s), t) =
      phi1 v₀ hasAlpha (n + 1) (s, t) := by
  rw [stdSimplex_map_delta0]
  set b := mkSimp2 0 (1 - (s : ℝ)) (s : ℝ) le_rfl (by linarith [unitInterval.le_one s])
    (unitInterval.nonneg s) (by ring)
  have hm : min (b.1 0) (b.1 1) = 0 := by
    change min (0 : ℝ) (1 - (s : ℝ)) = 0
    exact min_eq_left (by linarith [unitInterval.le_one s])
  dsimp only [phi2, ContinuousMap.coe_mk]
  rw [hm]
  by_cases ht : (t : ℝ) ≤ 0
  · rw [if_pos ht]
    have ht0 : t = 0 := Subtype.ext (le_antisymm ht (unitInterval.nonneg t))
    subst ht0
    have hEq : slideSimp2 b 0 = b := by
      ext i; fin_cases i
      · change b.1 0 - min (0 : ℝ) (min (b.1 0) (b.1 1)) = b.1 0; rw [hm, min_self, sub_zero]
      · change b.1 1 - min (0 : ℝ) (min (b.1 0) (b.1 1)) = b.1 1; rw [hm, min_self, sub_zero]
      · change b.1 2 + 2 * min (0 : ℝ) (min (b.1 0) (b.1 1)) = b.1 2; rw [hm, min_self]; ring
    rw [hEq, sigmaTop_delta0, phi1_t0]
  · rw [if_neg ht]
    dsimp only [phi2Branch2Fun]
    rw [hm, show b.1 2 + 2 * (0 : ℝ) = (s : ℝ) by change (s : ℝ) + 2 * 0 = (s : ℝ); ring]
    have ht' : clampI (((t : ℝ) - 0) / (1 - 0)) = t := by
      rw [sub_zero, sub_zero, div_one]
      ext; exact clampI_val_of_mem (unitInterval.nonneg t) (unitInterval.le_one t)
    have hlam : (if (s : ℝ) = 0 then (0 : ℝ) else 2 * 0 / (s : ℝ)) = 0 := by
      split_ifs <;> simp
    rw [ht', hlam]
    have hsEq : clampI ((1 - (t : ℝ)) * (s : ℝ) + (t : ℝ) * max 0 (1 - 2 * 0) * (s : ℝ)) = s := by
      have : (1 - (t : ℝ)) * (s : ℝ) + (t : ℝ) * max (0 : ℝ) (1 - 2 * 0) * (s : ℝ) = (s : ℝ) := by
        rw [mul_zero, sub_zero, max_eq_right zero_le_one]; ring
      rw [this]; ext; exact clampI_val_of_mem (unitInterval.nonneg s) (unitInterval.le_one s)
    have huEq : clampI ((t : ℝ) * min 1 (2 - 2 * 0)) = t := by
      have : (t : ℝ) * min (1 : ℝ) (2 - 2 * 0) = (t : ℝ) := by
        rw [mul_zero, sub_zero, min_eq_left (by norm_num)]; ring
      rw [this]; ext; exact clampI_val_of_mem (unitInterval.nonneg t) (unitInterval.le_one t)
    rw [hsEq, huEq]

lemma phi2_delta1 (n : ℕ) (s t : unitInterval) :
    phi2 v₀ hasAlpha n (stdSimplex.map (SimplexCategory.δ (1 : Fin 3)) (mkSimp1 s), t) =
      phi1 v₀ hasAlpha (n + 1) (s, t) := by
  rw [stdSimplex_map_delta1]
  set b := mkSimp2 (1 - (s : ℝ)) 0 (s : ℝ) (by linarith [unitInterval.le_one s]) le_rfl
    (unitInterval.nonneg s) (by ring)
  have hm : min (b.1 0) (b.1 1) = 0 := by
    change min (1 - (s : ℝ)) (0 : ℝ) = 0
    exact min_eq_right (by linarith [unitInterval.le_one s])
  dsimp only [phi2, ContinuousMap.coe_mk]
  rw [hm]
  by_cases ht : (t : ℝ) ≤ 0
  · rw [if_pos ht]
    have ht0 : t = 0 := Subtype.ext (le_antisymm ht (unitInterval.nonneg t))
    subst ht0
    have hEq : slideSimp2 b 0 = b := by
      ext i; fin_cases i
      · change b.1 0 - min (0 : ℝ) (min (b.1 0) (b.1 1)) = b.1 0; rw [hm, min_self, sub_zero]
      · change b.1 1 - min (0 : ℝ) (min (b.1 0) (b.1 1)) = b.1 1; rw [hm, min_self, sub_zero]
      · change b.1 2 + 2 * min (0 : ℝ) (min (b.1 0) (b.1 1)) = b.1 2; rw [hm, min_self]; ring
    rw [hEq, sigmaTop_delta1, phi1_t0]
  · rw [if_neg ht]
    dsimp only [phi2Branch2Fun]
    rw [hm, show b.1 2 + 2 * (0 : ℝ) = (s : ℝ) by change (s : ℝ) + 2 * 0 = (s : ℝ); ring]
    have ht' : clampI (((t : ℝ) - 0) / (1 - 0)) = t := by
      rw [sub_zero, sub_zero, div_one]
      ext; exact clampI_val_of_mem (unitInterval.nonneg t) (unitInterval.le_one t)
    have hlam : (if (s : ℝ) = 0 then (0 : ℝ) else 2 * 0 / (s : ℝ)) = 0 := by
      split_ifs <;> simp
    rw [ht', hlam]
    have hsEq : clampI ((1 - (t : ℝ)) * (s : ℝ) + (t : ℝ) * max 0 (1 - 2 * 0) * (s : ℝ)) = s := by
      have : (1 - (t : ℝ)) * (s : ℝ) + (t : ℝ) * max (0 : ℝ) (1 - 2 * 0) * (s : ℝ) = (s : ℝ) := by
        rw [mul_zero, sub_zero, max_eq_right zero_le_one]; ring
      rw [this]; ext; exact clampI_val_of_mem (unitInterval.nonneg s) (unitInterval.le_one s)
    have huEq : clampI ((t : ℝ) * min 1 (2 - 2 * 0)) = t := by
      have : (t : ℝ) * min (1 : ℝ) (2 - 2 * 0) = (t : ℝ) := by
        rw [mul_zero, sub_zero, min_eq_left (by norm_num)]; ring
      rw [this]; ext; exact clampI_val_of_mem (unitInterval.nonneg t) (unitInterval.le_one t)
    rw [hsEq, huEq]

lemma phi2_delta2 (n : ℕ) (s t : unitInterval) :
    phi2 v₀ hasAlpha n (stdSimplex.map (SimplexCategory.δ (2 : Fin 3)) (mkSimp1 s), t) =
      phi1 v₀ hasAlpha n (s, t) := by
  rw [stdSimplex_map_delta2]
  set b := mkSimp2 (1 - (s : ℝ)) (s : ℝ) 0 (by linarith [unitInterval.le_one s])
    (unitInterval.nonneg s) le_rfl (by ring)
  have hm : min (b.1 0) (b.1 1) = min (1 - (s : ℝ)) (s : ℝ) := rfl
  have hb2 : b.1 2 = 0 := rfl
  dsimp only [phi2, phi1, ContinuousMap.coe_mk]
  rw [hm]
  by_cases ht : (t : ℝ) ≤ min (1 - (s : ℝ)) (s : ℝ)
  · rw [if_pos ht, if_pos ht]
  · rw [if_neg ht, if_neg ht]
    dsimp only [phi2Branch2Fun]
    rw [hm, hb2, zero_add]
    set m := min (1 - (s : ℝ)) (s : ℝ)
    by_cases hm0 : m = 0
    · have h2m0 : 2 * m = 0 := by rw [hm0]; ring
      rw [h2m0]
      have hs0 : clampI ((1 - (clampI (((t : ℝ) - m) / (1 - m)) : ℝ)) * 0 +
          (clampI (((t : ℝ) - m) / (1 - m)) : ℝ) *
            max 0 (1 - 2 * if (0 : ℝ) = 0 then 0 else 0 / 0) * 0) = 0 := by
        ext; simp [clampI]
      have hr0 : clampI ((1 - (t : ℝ)) / (1 - m) * 0) = 0 := by ext; simp [clampI]
      rw [hs0, hr0, phi1_s0, gammaTop_zero]
    · have h2m : 2 * m ≠ 0 := mul_ne_zero (by norm_num) hm0
      have hlam : (if 2 * m = 0 then (0 : ℝ) else 2 * m / (2 * m)) = 1 := by
        rw [if_neg h2m, div_self h2m]
      rw [hlam]
      have hmax0 : max (0 : ℝ) (1 - 2 * 1) = 0 := by norm_num
      have hmin0 : min (1 : ℝ) (2 - 2 * 1) = 0 := by norm_num
      rw [hmax0, hmin0, mul_zero, zero_mul, add_zero]
      have hu0 : clampI (0 : ℝ) = 0 := by ext; simp [clampI]
      rw [hu0, phi1_t0]
      congr 1
      have hle : m ≤ 1 / 2 := by
        rcases le_total (s : ℝ) (1 / 2) with h | h
        · exact le_trans (min_le_right _ _) h
        · exact le_trans (min_le_left _ _) (by linarith)
      have h1m : 0 < 1 - m := by linarith
      have ht'0 : 0 ≤ ((t : ℝ) - m) / (1 - m) := div_nonneg (by linarith) (le_of_lt h1m)
      have ht'1 : ((t : ℝ) - m) / (1 - m) ≤ 1 := by
        rw [div_le_one h1m]; linarith [unitInterval.le_one t]
      rw [clampI_val_of_mem ht'0 ht'1]
      congr 1
      have hne : 1 - m ≠ 0 := ne_of_gt h1m
      field_simp [hne]
      ring

lemma phi2_vertex (n : ℕ) (j : Fin 3) (t : unitInterval) :
    phi2 v₀ hasAlpha n (stdSimplex.vertex j, t) = basePt v₀ hasAlpha := by
  fin_cases j
  · change phi2 v₀ hasAlpha n (stdSimplex.vertex (0 : Fin 3), t) = _
    rw [stdSimplex_vertex_zero_eq, phi2_delta2, phi1_s0]
  · change phi2 v₀ hasAlpha n (stdSimplex.vertex (1 : Fin 3), t) = _
    rw [stdSimplex_vertex_one_eq, phi2_delta2, phi1_s1]
  · change phi2 v₀ hasAlpha n (stdSimplex.vertex (2 : Fin 3), t) = _
    rw [stdSimplex_vertex_two_eq, phi2_delta0, phi1_s1]

lemma stdSimplex_map_const_eq_vertex {k m : ℕ} (h : ⦋k⦌ ⟶ ⦋m⦌) (j : Fin (m + 1))
    (hc : ∀ i, h.toOrderHom i = j) (b : stdSimplex ℝ (Fin (k + 1))) :
    stdSimplex.map h b = stdSimplex.vertex j := by
  ext r
  simp only [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Finset.sum_filter,
    stdSimplex.vertex]
  have hsum : ∑ i : Fin (k + 1), (if h.toOrderHom i = r then b.1 i else 0) =
      if j = r then ∑ i : Fin (k + 1), b.1 i else 0 := by
    by_cases hjr : j = r
    · subst hjr; simp [hc]
    · simp [hc, hjr]
  change (∑ i : Fin (k + 1), if h.toOrderHom i = r then b.1 i else 0) = _
  rw [hsum, b.2.2]
  by_cases hjr : j = r
  · subst hjr; simp
  · simp [hjr, Ne.symm hjr]

lemma not_surj_fin2_const {k : ℕ} (h : ⦋k⦌ ⟶ ⦋1⦌) (hns : ¬ Function.Surjective h.toOrderHom) :
    (∀ i, h.toOrderHom i = 0) ∨ (∀ i, h.toOrderHom i = 1) := by
  by_cases h0 : (0 : Fin 2) ∈ Set.range h.toOrderHom
  · left
    have h1 : (1 : Fin 2) ∉ Set.range h.toOrderHom := by
      intro h1; apply hns; intro y; fin_cases y <;> assumption
    intro i; generalize hx : h.toOrderHom i = x
    fin_cases x
    · rfl
    · exact (h1 ⟨i, hx⟩).elim
  · right
    intro i; generalize hx : h.toOrderHom i = x
    fin_cases x
    · exact (h0 ⟨i, hx⟩).elim
    · rfl

lemma phi1_pullback_eq_basePt {k : ℕ} (n : ℕ) (h : ⦋k⦌ ⟶ ⦋1⦌)
    (hns : ¬ Function.Surjective h.toOrderHom) (b : stdSimplex ℝ (Fin (k + 1)))
    (t : unitInterval) :
    phi1 v₀ hasAlpha n (simp1Coord (stdSimplex.map h b), t) = basePt v₀ hasAlpha := by
  rcases not_surj_fin2_const h hns with hc0 | hc1
  · have hv := stdSimplex_map_const_eq_vertex h 0 hc0 b
    have h0 : simp1Coord (stdSimplex.map h b) = 0 := by
      ext; rw [hv]; simp [simp1Coord]
    rw [h0, phi1_s0]
  · have hv := stdSimplex_map_const_eq_vertex h 1 hc1 b
    have h1 : simp1Coord (stdSimplex.map h b) = 1 := by
      ext; rw [hv]; simp [simp1Coord]
    rw [h1, phi1_s1]

lemma not_two_mem_fin3_const {k : ℕ} (h : ⦋k⦌ ⟶ ⦋2⦌)
    (a b : Fin 3) (hab : a ≠ b)
    (ha : a ∉ Set.range h.toOrderHom) (hb : b ∉ Set.range h.toOrderHom) :
    ∃ c : Fin 3, ∀ i, h.toOrderHom i = c := by
  have hc : ∃ c : Fin 3, c ≠ a ∧ c ≠ b := by
    fin_cases a <;> fin_cases b
    · exact (hab rfl).elim
    · exact ⟨2, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨2, by decide⟩
    · exact (hab rfl).elim
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨0, by decide⟩
    · exact (hab rfl).elim
  obtain ⟨c, hca, hcb⟩ := hc
  refine ⟨c, fun i => ?_⟩
  have hia : h.toOrderHom i ≠ a := fun heq => ha ⟨i, heq⟩
  have hib : h.toOrderHom i ≠ b := fun heq => hb ⟨i, heq⟩
  generalize hx : h.toOrderHom i = x at hia hib
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases x <;>
    simp_all

/-- Continuous map `Δ¹ × I → |X|` for `edge n` (reparametrized on `stdSimplex ℝ (Fin 2)`). -/
noncomputable def phi1Simp (n : ℕ) :
    C(stdSimplex ℝ (Fin 2), C(unitInterval, |CascSSet K v₀ hasAlpha|)) :=
  ContinuousMap.curry
    ((phi1 v₀ hasAlpha n).comp
      (ContinuousMap.prodMap ⟨simp1Coord, simp1Coord_continuous⟩ (ContinuousMap.id unitInterval)))

/-- Continuous map `Δ² → C(I, |X|)` for `tri n`. -/
noncomputable def phi2Simp (n : ℕ) :
    C(stdSimplex ℝ (Fin 3), C(unitInterval, |CascSSet K v₀ hasAlpha|)) :=
  ContinuousMap.curry (phi2 v₀ hasAlpha n)

/-! ### Part 4: Disproof of Q2 for every non-empty finite simplicial set `K` -/

/-- Canonical inclusion `K ⟶ CascSSet K v₀ false`. -/
noncomputable def wedgeInl (K : SSet.{0}) (v₀ : K _⦋0⦌) : K ⟶ CascSSet K v₀ false where
  app _ := TypeCat.ofHom CascSimplex.inl
  naturality _ _ _ := by ext x; rfl

/-- Underlying degree-`m` map of `wedgeRetr`. -/
def wedgeRetrFun {K : SSet.{0}} (v₀ : K _⦋0⦌) (m : ℕ) (x : CascSimplex K false m) : K _⦋m⦌ :=
  match x with
  | .inl y => y
  | .edge _ _ _ => constSimplex v₀ m
  | .tri _ _ _ => constSimplex v₀ m

/-- Canonical retraction `CascSSet K v₀ false ⟶ K` collapsing the cascade to `v₀`. -/
noncomputable def wedgeRetr (K : SSet.{0}) (v₀ : K _⦋0⦌) : CascSSet K v₀ false ⟶ K where
  app n := TypeCat.ofHom (wedgeRetrFun v₀ n.unop.len)
  naturality {m k} g := by
    obtain ⟨m⟩ := m; obtain ⟨k⟩ := k
    induction m using SimplexCategory.rec with | _ m =>
    induction k using SimplexCategory.rec with | _ k =>
    ext x
    cases x with
    | inl y => rfl
    | edge r f _ =>
      change wedgeRetrFun v₀ k (mapEdge v₀ false r (g.unop ≫ f)) =
        K.map g.unop.op (constSimplex v₀ m)
      rw [map_constSimplex]
      by_cases hs : Function.Surjective (g.unop ≫ f).toOrderHom <;>
        simp only [mapEdge, hs, ↓reduceDIte, wedgeRetrFun]
    | tri r f _ =>
      change wedgeRetrFun v₀ k (mapTri v₀ false r (g.unop ≫ f)) =
        K.map g.unop.op (constSimplex v₀ m)
      rw [map_constSimplex]
      by_cases h0 : (0 : Fin 3) ∈ Set.range (g.unop ≫ f).toOrderHom <;>
        by_cases h1 : (1 : Fin 3) ∈ Set.range (g.unop ≫ f).toOrderHom <;>
        by_cases h2 : (2 : Fin 3) ∈ Set.range (g.unop ≫ f).toOrderHom <;>
        simp only [mapTri, h0, h1, h2, ↓reduceDIte, wedgeRetrFun]
    | alpha ha _ _ => exact absurd ha (by decide)

lemma wedgeInl_comp_wedgeRetr (K : SSet.{0}) (v₀ : K _⦋0⦌) :
    wedgeInl K v₀ ≫ wedgeRetr K v₀ = 𝟙 K := rfl

/-- Explicit strong deformation retraction `|CascSSet K v₀ false| ≃ₕ |K|`. -/
noncomputable def wedgeHomotopyEquiv (K : SSet.{0}) (v₀ : K _⦋0⦌) :
    ContinuousMap.HomotopyEquiv |CascSSet K v₀ false| |K| := by
  let X := CascSSet K v₀ false
  let iTop : |K| ⟶ |X| := SSet.toTop.map (wedgeInl K v₀)
  let pTop : |X| ⟶ |K| := SSet.toTop.map (wedgeRetr K v₀)
  let φ : ∀ (m : ℕ), X _⦋m⦌ → C(stdSimplex ℝ (Fin (m + 1)), C(unitInterval, |X|)) :=
    fun m s =>
      match (s : CascSimplex K false m) with
      | .inl y =>
        ContinuousMap.curry
          ((simplexTop (CascSimplex.inl y : X _⦋m⦌)).comp ContinuousMap.fst)
      | .edge n f _ =>
        (phi1Simp v₀ false n).comp ⟨stdSimplex.map f, stdSimplex.continuous_map f⟩
      | .tri n f _ =>
        (phi2Simp v₀ false n).comp ⟨stdSimplex.map f, stdSimplex.continuous_map f⟩
  have hnat : ∀ {k m : ℕ} (g : ⦋k⦌ ⟶ ⦋m⦌) (s : X _⦋m⦌) (b : stdSimplex ℝ (Fin (k + 1))),
      φ k (X.map g.op s) b = φ m s (stdSimplex.map g b) := by
    intro k m g s b
    ext t
    cases s with
    | inl y =>
      change simplexTop (X.map g.op (CascSimplex.inl y : X _⦋m⦌)) b =
        simplexTop (CascSimplex.inl y : X _⦋m⦌) (stdSimplex.map g b)
      exact simplexTop_map g _ b
    | edge n f _ =>
      change φ k (mapEdge v₀ false n (g ≫ f) : X _⦋k⦌) b t =
        phi1Simp v₀ false n (stdSimplex.map f (stdSimplex.map g b)) t
      rw [← stdSimplex_map_comp g f b]
      by_cases hs : Function.Surjective (g ≫ f).toOrderHom
      · simp only [mapEdge, hs, ↓reduceDIte, φ, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
      · simp only [mapEdge, hs, ↓reduceDIte, φ, ContinuousMap.curry_apply,
          ContinuousMap.comp_apply, ContinuousMap.fst_apply]
        rw [simplexTop_const v₀ false k b]
        exact (phi1_pullback_eq_basePt v₀ false n (g ≫ f) hs b t).symm
    | tri n f _ =>
      change φ k (mapTri v₀ false n (g ≫ f) : X _⦋k⦌) b t =
        phi2 v₀ false n (stdSimplex.map f (stdSimplex.map g b), t)
      rw [← stdSimplex_map_comp g f b]
      set h := g ≫ f
      by_cases h0 : (0 : Fin 3) ∈ Set.range h.toOrderHom <;>
        by_cases h1 : (1 : Fin 3) ∈ Set.range h.toOrderHom <;>
        by_cases h2 : (2 : Fin 3) ∈ Set.range h.toOrderHom
      · simp only [mapTri, h0, h1, h2, ↓reduceDIte, φ, phi2Simp, ContinuousMap.comp_apply,
          ContinuousMap.coe_mk, ContinuousMap.curry_apply]
      · simp only [mapTri, h0, h1, h2, ↓reduceDIte, φ, phi1Simp, ContinuousMap.comp_apply,
          ContinuousMap.coe_mk, ContinuousMap.curry_apply, ContinuousMap.prodMap_apply,
          Prod.map_apply, ContinuousMap.id_apply]
        conv_rhs => rw [← projTwoToOne_comp_delta2 h h2, stdSimplex_map_comp]
        have hmk := mkSimp1_simp1Coord (stdSimplex.map (projTwoToOne h 0) b)
        conv_rhs => rw [← hmk]
        exact (phi2_delta2 v₀ false n _ t).symm
      · simp only [mapTri, h0, h1, h2, ↓reduceDIte, φ, phi1Simp, ContinuousMap.comp_apply,
          ContinuousMap.coe_mk, ContinuousMap.curry_apply, ContinuousMap.prodMap_apply,
          Prod.map_apply, ContinuousMap.id_apply]
        conv_rhs => rw [← projTwoToOne_comp_delta1 h h1, stdSimplex_map_comp]
        have hmk := mkSimp1_simp1Coord (stdSimplex.map (projTwoToOne h 0) b)
        conv_rhs => rw [← hmk]
        exact (phi2_delta1 v₀ false n _ t).symm
      · simp only [mapTri, h0, h1, h2, ↓reduceDIte, φ, ContinuousMap.curry_apply,
          ContinuousMap.comp_apply, ContinuousMap.fst_apply]
        rw [simplexTop_const]
        obtain ⟨c, hc⟩ := not_two_mem_fin3_const h 1 2 (by decide) h1 h2
        rw [stdSimplex_map_const_eq_vertex h c hc b, phi2_vertex]
      · simp only [mapTri, h0, h1, h2, ↓reduceDIte, φ, phi1Simp, ContinuousMap.comp_apply,
          ContinuousMap.coe_mk, ContinuousMap.curry_apply, ContinuousMap.prodMap_apply,
          Prod.map_apply, ContinuousMap.id_apply]
        conv_rhs => rw [← projTwoToOne_comp_delta0 h h0, stdSimplex_map_comp]
        have hmk := mkSimp1_simp1Coord (stdSimplex.map (projTwoToOne h 1) b)
        conv_rhs => rw [← hmk]
        exact (phi2_delta0 v₀ false n _ t).symm
      · simp only [mapTri, h0, h1, h2, ↓reduceDIte, φ, ContinuousMap.curry_apply,
          ContinuousMap.comp_apply, ContinuousMap.fst_apply]
        rw [simplexTop_const]
        obtain ⟨c, hc⟩ := not_two_mem_fin3_const h 0 2 (by decide) h0 h2
        rw [stdSimplex_map_const_eq_vertex h c hc b, phi2_vertex]
      · simp only [mapTri, h0, h1, ↓reduceDIte, φ, ContinuousMap.curry_apply,
          ContinuousMap.comp_apply, ContinuousMap.fst_apply]
        rw [simplexTop_const]
        obtain ⟨c, hc⟩ := not_two_mem_fin3_const h 0 1 (by decide) h0 h1
        rw [stdSimplex_map_const_eq_vertex h c hc b, phi2_vertex]
      · simp only [mapTri, h0, h1, ↓reduceDIte, φ, ContinuousMap.curry_apply,
          ContinuousMap.comp_apply, ContinuousMap.fst_apply]
        rw [simplexTop_const]
        obtain ⟨c, hc⟩ := not_two_mem_fin3_const h 0 1 (by decide) h0 h1
        rw [stdSimplex_map_const_eq_vertex h c hc b, phi2_vertex]
    | alpha ha _ _ => exact absurd ha (by decide)
  let Hcurry : |X| ⟶ TopCat.of C(unitInterval, |X|) := mkToTopHom φ hnat
  let Hmap : C(unitInterval × |X|, |X|) :=
    (ContinuousMap.uncurry Hcurry.hom).comp ContinuousMap.prodSwap
  have hH0 : ∀ x : |X|, Hmap (0, x) = x := by
    have heq : TopCat.ofHom (Hmap.comp (ContinuousMap.prodMk
        (ContinuousMap.const |X| (0 : unitInterval)) (ContinuousMap.id |X|))) = 𝟙 |X| := by
      apply toTop_hom_ext_simplexTop
      intro m s b
      change Hcurry (simplexTop s b) 0 = simplexTop s b
      rw [mkToTopHom_simplexTop]
      cases s with
      | inl y => rfl
      | edge n f hf =>
        change phi1 v₀ false n (simp1Coord (stdSimplex.map f b), 0) = _
        rw [phi1_t0]
        change simplexTop (gammaSimplex v₀ false n) (mkSimp1 (simp1Coord (stdSimplex.map f b))) = _
        rw [mkSimp1_simp1Coord, ← simplexTop_map]
        have hEq : X.map f.op (gammaSimplex v₀ false n) =
            (CascSimplex.edge n f hf : X _⦋m⦌) := by
          change mapEdge v₀ false n (f ≫ 𝟙 ⦋1⦌) = _
          rw [Category.comp_id]; simp only [mapEdge, hf, ↓reduceDIte]
        rw [hEq]
      | tri n f hf =>
        change phi2 v₀ false n (stdSimplex.map f b, 0) = _
        rw [phi2_t0]
        change simplexTop (sigmaSimplex v₀ false n) (stdSimplex.map f b) = _
        rw [← simplexTop_map]
        have hEq : X.map f.op (sigmaSimplex v₀ false n) =
            (CascSimplex.tri n f hf : X _⦋m⦌) := by
          change mapTri v₀ false n (f ≫ 𝟙 ⦋2⦌) = _
          rw [Category.comp_id]
          have ⟨h0, h1, h2⟩ := (surj_fin3_iff f).1 hf
          simp only [mapTri, h0, h1, h2, ↓reduceDIte]
        rw [hEq]
      | alpha ha _ _ => exact absurd ha (by decide)
    intro x
    exact congrArg (fun (F : |X| ⟶ |X|) => F x) heq
  have hH1 : ∀ x : |X|, Hmap (1, x) = iTop (pTop x) := by
    have heq : TopCat.ofHom (Hmap.comp (ContinuousMap.prodMk
        (ContinuousMap.const |X| (1 : unitInterval)) (ContinuousMap.id |X|))) = pTop ≫ iTop := by
      apply toTop_hom_ext_simplexTop
      intro m s b
      change Hcurry (simplexTop s b) 1 = iTop (pTop (simplexTop s b))
      rw [mkToTopHom_simplexTop, simplexTop_sSetMap, simplexTop_sSetMap]
      cases s with
      | inl y => rfl
      | edge n f _ =>
        change phi1 v₀ false n (_, 1) = _
        rw [phi1_t1]
        exact (simplexTop_const v₀ false m b).symm
      | tri n f _ =>
        change phi2 v₀ false n (stdSimplex.map f b, 1) = _
        rw [phi2_t1]
        exact (simplexTop_const v₀ false m b).symm
      | alpha ha _ _ => exact absurd ha (by decide)
    intro x
    exact congrArg (fun (F : |X| ⟶ |X|) => F x) heq
  refine
    { toFun := pTop.hom
      invFun := iTop.hom
      left_inv := ⟨⟨Hmap.comp (ContinuousMap.prodMap
        ⟨fun t => unitInterval.symm t, unitInterval.continuous_symm⟩ (ContinuousMap.id |X|)),
        fun x => by
          change Hmap (unitInterval.symm 0, x) = iTop (pTop x)
          rw [unitInterval.symm_zero]; exact hH1 x,
        fun x => by
          change Hmap (unitInterval.symm 1, x) = x
          rw [unitInterval.symm_one]; exact hH0 x⟩⟩
      right_inv := by
        have hcomp : pTop.hom.comp iTop.hom = ContinuousMap.id |K| := by
          have : iTop ≫ pTop = 𝟙 |K| := by
            rw [← SSet.toTop.map_comp, wedgeInl_comp_wedgeRetr, SSet.toTop.map_id]
          ext x; exact congrArg (fun (F : |K| ⟶ |K|) => F x) this
        rw [hcomp] }

/-- Every non-empty finite simplicial set `K` fails Question 2 of MO 504144. -/
theorem not_Q2HoldsFor (K : SSet.{0}) [K.Finite] (v₀ : K _⦋0⦌) : ¬ Q2HoldsFor K := by
  intro hQ2
  let X := CascSSet K v₀ false
  let Z : X.Subcomplex := SSet.Subcomplex.range (SSet.yonedaEquiv.symm (gammaSimplex v₀ false 0))
  have hZfin : IsFiniteType (Z : SSet.{0}) := by
    have : SSet.Finite (Z : SSet.{0}) := inferInstance
    intro n
    infer_instance
  obtain ⟨Y, hZY, hYfin, hYeq⟩ :=
    hQ2 X (cascSSet_countable K v₀ false) ⟨wedgeHomotopyEquiv K v₀⟩ Z hZfin
  have hγ0Z : gammaSimplex v₀ false 0 ∈ Z.obj (op ⦋1⦌) :=
    ⟨SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌), by
      change (SSet.yonedaEquiv.symm (gammaSimplex v₀ false 0)).app (op ⦋1⦌) _ = _
      rw [SSet.yonedaEquiv_symm_app_objEquiv_symm]
      simp⟩
  have hγ0 : gammaSimplex v₀ false 0 ∈ Y.obj (op ⦋1⦌) := hZY (op ⦋1⦌) hγ0Z
  exact not_finiteType_of_mem_gamma0 v₀ false Y hYeq hγ0 hYfin

end HomotopyConstruction

/-! ### Part 5: Disproof of Q1 for `S2Model` (`|S2Model| ≅ S²`) -/

section S2Disproof

lemma fin_zero_len_eq (a b : Fin (⦋0⦌.len + 1)) : a = b :=
  @Subsingleton.elim (Fin 1) inferInstance a b

/-- Canonical `0`-simplex of `Δ[0]`. -/
def pt0 : (Δ[0] : SSet.{0}) _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm 0

/-- Our countable 2-dimensional simplicial set homotopy equivalent to `S²`. -/
noncomputable abbrev XS2 : SSet.{0} := CascSSet (Δ[0] : SSet.{0}) pt0 true

/-- Left pushout leg `Δ[2] ⟶ S2Model`. -/
noncomputable abbrev s2Inl : (Δ[2] : SSet.{0}) ⟶ S2Model :=
  Limits.pushout.inl (SSet.boundary 2).ι (Limits.terminal.from (SSet.boundary 2 : SSet.{0}))

/-- Right pushout leg `⊤_ SSet ⟶ S2Model`. -/
noncomputable abbrev s2Inr : (⊤_ SSet.{0}) ⟶ S2Model :=
  Limits.pushout.inr (SSet.boundary 2).ι (Limits.terminal.from (SSet.boundary 2 : SSet.{0}))

lemma s2_pushout_cond :
    (SSet.boundary 2).ι ≫ s2Inl = Limits.terminal.from (SSet.boundary 2 : SSet.{0}) ≫ s2Inr :=
  Limits.pushout.condition

/-- `Δ[0]` is terminal in `SSet.{0}`. -/
noncomputable def deltaZeroIsoTerminal : (Δ[0] : SSet.{0}) ≅ ⊤_ SSet.{0} :=
  IsTerminal.uniqueUpToIso
    (IsTerminal.ofUniqueHom
      (fun S => {
        app := fun n => TypeCat.ofHom fun _ =>
          SSet.stdSimplex.objEquiv.symm (SimplexCategory.const n.unop ⦋0⦌ 0)
        naturality := fun {m k} g => by
          ext x
          apply SSet.stdSimplex.objEquiv.injective
          apply SimplexCategory.Hom.ext
          apply OrderHom.ext
          funext i
          exact fin_zero_len_eq _ _ })
      (fun S f => by
        apply NatTrans.ext
        funext n
        ext x
        apply SSet.stdSimplex.objEquiv.injective
        apply SimplexCategory.Hom.ext
        apply OrderHom.ext
        funext i
        exact fin_zero_len_eq _ _))
    terminalIsTerminal

/-- Basepoint `0`-simplex of `S2Model`. -/
noncomputable def s2Star : S2Model _⦋0⦌ :=
  (deltaZeroIsoTerminal.hom ≫ s2Inr).app (op ⦋0⦌) pt0

/-- Fundamental `2`-simplex of `S2Model`. -/
noncomputable def s2ABar : S2Model _⦋2⦌ :=
  SSet.yonedaEquiv s2Inl

/-- Basepoint of `|S2Model|`. -/
noncomputable def s2BasePt : |S2Model| :=
  simplexTop s2Star default

lemma map_s2ABar_of_not_surj {k : ℕ} (h : ⦋k⦌ ⟶ ⦋2⦌)
    (hns : ¬ Function.Surjective h.toOrderHom) :
    S2Model.map h.op s2ABar = constSimplex s2Star k := by
  have hmem : SSet.stdSimplex.objEquiv.symm h ∈ (SSet.boundary 2).obj (op ⦋k⦌) := by
    rw [SSet.mem_boundary_iff_notMem_range]
    by_contra hall
    push Not at hall
    exact hns (fun y => hall y)
  let u : Δ[k] ⟶ (SSet.boundary 2 : SSet.{0}) :=
    SSet.yonedaEquiv.symm
      (⟨SSet.stdSimplex.objEquiv.symm h, hmem⟩ : (SSet.boundary 2 : SSet.{0}) _⦋k⦌)
  have hu : u ≫ (SSet.boundary 2).ι = SSet.stdSimplex.map h := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_map]
    exact congrArg ((SSet.boundary 2).ι.app (op ⦋k⦌)) (SSet.yonedaEquiv.apply_symm_apply _)
  have hcond : SSet.stdSimplex.map h ≫ s2Inl =
      SSet.stdSimplex.map (SimplexCategory.const ⦋k⦌ ⦋0⦌ 0) ≫
        deltaZeroIsoTerminal.hom ≫ s2Inr := by
    rw [← hu, Category.assoc, s2_pushout_cond]
    have hterm : u ≫ Limits.terminal.from (SSet.boundary 2 : SSet.{0}) =
        SSet.stdSimplex.map (SimplexCategory.const ⦋k⦌ ⦋0⦌ 0) ≫ deltaZeroIsoTerminal.hom :=
      Limits.terminal.hom_ext _ _
    rw [reassoc_of% hterm]
  have h1 := congrArg SSet.yonedaEquiv hcond
  have hlhs : SSet.yonedaEquiv (SSet.stdSimplex.map h ≫ s2Inl) =
      S2Model.map h.op s2ABar := by
    have hs : s2Inl = SSet.yonedaEquiv.symm s2ABar :=
      (SSet.yonedaEquiv.symm_apply_apply s2Inl).symm
    rw [hs, ← yonedaEquiv_symm_map_apply, Equiv.apply_symm_apply]
  have hrhs : SSet.yonedaEquiv (SSet.stdSimplex.map (SimplexCategory.const ⦋k⦌ ⦋0⦌ 0) ≫
      deltaZeroIsoTerminal.hom ≫ s2Inr) = constSimplex s2Star k := by
    have hpt : SSet.yonedaEquiv.symm s2Star = deltaZeroIsoTerminal.hom ≫ s2Inr := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply]
      change (deltaZeroIsoTerminal.hom ≫ s2Inr).app (op ⦋0⦌) pt0 =
        (deltaZeroIsoTerminal.hom ≫ s2Inr).app (op ⦋0⦌) _
      congr 1
      apply SSet.stdSimplex.objEquiv.injective
      apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i; exact fin_zero_len_eq _ _
    rw [← hpt, ← yonedaEquiv_symm_map_apply, Equiv.apply_symm_apply]
    rfl
  rw [← hlhs, ← hrhs, h1]

/-- Underlying degree-`m` map of `s2Collapse`. -/
noncomputable def s2CollapseFun (m : ℕ) (x : CascSimplex (Δ[0] : SSet.{0}) true m) :
    S2Model _⦋m⦌ :=
  match x with
  | .inl _ => constSimplex s2Star m
  | .edge _ _ _ => constSimplex s2Star m
  | .tri _ _ _ => constSimplex s2Star m
  | .alpha _ f _ => S2Model.map f.op s2ABar

/-- Simplicial collapse map `p : XS2 ⟶ S2Model` sending `α ↦ s2ABar` and the cascade to `s2Star`. -/
noncomputable def s2Collapse : XS2 ⟶ S2Model where
  app n := TypeCat.ofHom (s2CollapseFun n.unop.len)
  naturality {m k} g := by
    obtain ⟨m⟩ := m; obtain ⟨k⟩ := k
    induction m using SimplexCategory.rec with | _ m =>
    induction k using SimplexCategory.rec with | _ k =>
    ext x
    cases x with
    | inl y =>
      change constSimplex s2Star k = S2Model.map g.unop.op (constSimplex s2Star m)
      exact (map_constSimplex s2Star g.unop).symm
    | edge r f _ =>
      change s2CollapseFun k (mapEdge pt0 true r (g.unop ≫ f)) =
        S2Model.map g.unop.op (constSimplex s2Star m)
      rw [map_constSimplex]
      by_cases hs : Function.Surjective (g.unop ≫ f).toOrderHom <;>
        simp only [mapEdge, hs, ↓reduceDIte, s2CollapseFun]
    | tri r f _ =>
      change s2CollapseFun k (mapTri pt0 true r (g.unop ≫ f)) =
        S2Model.map g.unop.op (constSimplex s2Star m)
      rw [map_constSimplex]
      by_cases h0 : (0 : Fin 3) ∈ Set.range (g.unop ≫ f).toOrderHom <;>
        by_cases h1 : (1 : Fin 3) ∈ Set.range (g.unop ≫ f).toOrderHom <;>
        by_cases h2 : (2 : Fin 3) ∈ Set.range (g.unop ≫ f).toOrderHom <;>
        simp only [mapTri, h0, h1, h2, ↓reduceDIte, s2CollapseFun]
    | alpha ha f _ =>
      change s2CollapseFun k (mapAlpha pt0 ha (g.unop ≫ f)) =
        S2Model.map g.unop.op (S2Model.map f.op s2ABar)
      rw [← Functor.map_comp_apply, ← op_comp]
      by_cases h0 : (0 : Fin 3) ∈ Set.range (g.unop ≫ f).toOrderHom <;>
        by_cases h1 : (1 : Fin 3) ∈ Set.range (g.unop ≫ f).toOrderHom <;>
        by_cases h2 : (2 : Fin 3) ∈ Set.range (g.unop ≫ f).toOrderHom
      · simp only [mapAlpha, h0, h1, h2, ↓reduceDIte, s2CollapseFun]
      · simp only [mapAlpha, h0, h1, h2, ↓reduceDIte, s2CollapseFun]
        exact (map_s2ABar_of_not_surj (g.unop ≫ f) (fun hs => h2 (hs 2))).symm
      · simp only [mapAlpha, h0, h1, h2, ↓reduceDIte, s2CollapseFun]
        exact (map_s2ABar_of_not_surj (g.unop ≫ f) (fun hs => h1 (hs 1))).symm
      · simp only [mapAlpha, h0, h1, h2, ↓reduceDIte, s2CollapseFun]
        exact (map_s2ABar_of_not_surj (g.unop ≫ f) (fun hs => h1 (hs 1))).symm
      · simp only [mapAlpha, h0, h1, h2, ↓reduceDIte, s2CollapseFun]
        exact (map_s2ABar_of_not_surj (g.unop ≫ f) (fun hs => h0 (hs 0))).symm
      · simp only [mapAlpha, h0, h1, h2, ↓reduceDIte, s2CollapseFun]
        exact (map_s2ABar_of_not_surj (g.unop ≫ f) (fun hs => h0 (hs 0))).symm
      · simp only [mapAlpha, h0, h1, ↓reduceDIte, s2CollapseFun]
        exact (map_s2ABar_of_not_surj (g.unop ≫ f) (fun hs => h0 (hs 0))).symm
      · simp only [mapAlpha, h0, h1, ↓reduceDIte, s2CollapseFun]
        exact (map_s2ABar_of_not_surj (g.unop ≫ f) (fun hs => h0 (hs 0))).symm

/-- `|S2Model|` is the pushout of `|∂Δ[2]| ⟶ |Δ[2]|` and `|∂Δ[2]| ⟶ |⊤_ SSet|` in `TopCat`. -/
noncomputable def s2TopPushoutIsColimit :
    IsColimit (PushoutCocone.mk (SSet.toTop.map s2Inl) (SSet.toTop.map s2Inr)
      (show SSet.toTop.map (SSet.boundary 2).ι ≫ SSet.toTop.map s2Inl =
        SSet.toTop.map (Limits.terminal.from (SSet.boundary 2 : SSet.{0})) ≫
          SSet.toTop.map s2Inr by
        simp only [← SSet.toTop.map_comp, s2_pushout_cond])) :=
  isColimitPushoutCoconeMapOfIsColimit SSet.toTop _
    (pushoutIsPushout (SSet.boundary 2).ι (Limits.terminal.from (SSet.boundary 2 : SSet.{0})))

lemma mkS2ToTopHom_comm {W : TopCat.{0}}
    (g : C(stdSimplex ℝ (Fin 3), W)) (w₀ : W)
    (hbdy : ∀ b : stdSimplex ℝ (Fin 3), (b.1 0 = 0 ∨ b.1 1 = 0 ∨ b.1 2 = 0) → g b = w₀) :
    SSet.toTop.map (SSet.boundary 2).ι ≫
        TopCat.ofHom (g.comp ⟨⦋2⦌.toTopHomeo, ⦋2⦌.toTopHomeo.continuous⟩) =
      SSet.toTop.map (Limits.terminal.from (SSet.boundary 2 : SSet.{0})) ≫
        TopCat.ofHom (ContinuousMap.const _ w₀) := by
  apply toTop_hom_ext_simplexTop
  intro m s b
  change g (⦋2⦌.toTopHomeo (SSet.toTop.map (SSet.boundary 2).ι (simplexTop s b))) = w₀
  rw [simplexTop_sSetMap]
  let h : ⦋m⦌ ⟶ ⦋2⦌ := SSet.stdSimplex.objEquiv s.1
  have hns : ¬ Function.Surjective h.toOrderHom := by
    have hmem := s.2
    rw [SSet.mem_boundary_iff_notMem_range] at hmem
    obtain ⟨j, hj⟩ := hmem
    intro hs
    exact hj (hs j)
  have hmap : ⦋2⦌.toTopHomeo (simplexTop ((SSet.boundary 2).ι.app (op ⦋m⦌) s) b) =
      stdSimplex.map h b := by
    change ⦋2⦌.toTopHomeo (SSet.toTop.map (SSet.yonedaEquiv.symm s.1) (⦋m⦌.toTopHomeo.symm b)) = _
    have hy : SSet.yonedaEquiv.symm s.1 = SSet.stdSimplex.map h := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_map]
      simp [h]
    rw [hy, SimplexCategory.toTopHomeo_naturality_apply, Homeomorph.apply_symm_apply]
  rw [hmap]
  apply hbdy
  have hmiss : (0 : Fin 3) ∉ Set.range h.toOrderHom ∨
      (1 : Fin 3) ∉ Set.range h.toOrderHom ∨
      (2 : Fin 3) ∉ Set.range h.toOrderHom := by
    by_contra hall
    push Not at hall
    exact hns ((surj_fin3_iff h).2 hall)
  have hzero : ∀ j : Fin 3, j ∉ Set.range h.toOrderHom → (stdSimplex.map h b).1 j = 0 := by
    intro j hj
    change (stdSimplex.map h b) j = 0
    rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Finset.sum_filter]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hne : h.toOrderHom i ≠ j := fun heq => hj ⟨i, heq⟩
    simp only [ite_eq_right_iff]
    intro heq
    exact (hne heq).elim
  rcases hmiss with h0 | h1 | h2
  · exact Or.inl (hzero 0 h0)
  · exact Or.inr (Or.inl (hzero 1 h1))
  · exact Or.inr (Or.inr (hzero 2 h2))

/-- Universal property of `|S2Model|` as a pushout in `TopCat`:
construct a morphism `|S2Model| ⟶ W` from `g : C(Δ², W)` constant on `∂Δ²`. -/
noncomputable def mkS2ToTopHom {W : TopCat.{0}}
    (g : C(stdSimplex ℝ (Fin 3), W)) (w₀ : W)
    (hbdy : ∀ b : stdSimplex ℝ (Fin 3), (b.1 0 = 0 ∨ b.1 1 = 0 ∨ b.1 2 = 0) → g b = w₀) :
    |S2Model| ⟶ W :=
  s2TopPushoutIsColimit.desc
    (PushoutCocone.mk
      (TopCat.ofHom (g.comp ⟨⦋2⦌.toTopHomeo, ⦋2⦌.toTopHomeo.continuous⟩))
      (TopCat.ofHom (ContinuousMap.const _ w₀))
      (mkS2ToTopHom_comm g w₀ hbdy))

lemma mkS2ToTopHom_aBar {W : TopCat.{0}}
    (g : C(stdSimplex ℝ (Fin 3), W)) (w₀ : W)
    (hbdy : ∀ b : stdSimplex ℝ (Fin 3), (b.1 0 = 0 ∨ b.1 1 = 0 ∨ b.1 2 = 0) → g b = w₀)
    (b : stdSimplex ℝ (Fin 3)) :
    mkS2ToTopHom g w₀ hbdy (simplexTop s2ABar b) = g b := by
  have hfac : SSet.toTop.map s2Inl ≫ mkS2ToTopHom g w₀ hbdy =
      TopCat.ofHom (g.comp ⟨⦋2⦌.toTopHomeo, ⦋2⦌.toTopHomeo.continuous⟩) :=
    s2TopPushoutIsColimit.fac (PushoutCocone.mk
      (TopCat.ofHom (g.comp ⟨⦋2⦌.toTopHomeo, ⦋2⦌.toTopHomeo.continuous⟩))
      (TopCat.ofHom (ContinuousMap.const _ w₀))
      (mkS2ToTopHom_comm g w₀ hbdy)) WalkingSpan.left
  have hval := congrArg (fun (F : |Δ[2]| ⟶ W) => F (⦋2⦌.toTopHomeo.symm b)) hfac
  have hs : SSet.yonedaEquiv.symm s2ABar = s2Inl := SSet.yonedaEquiv.symm_apply_apply s2Inl
  dsimp only [simplexTop, ContinuousMap.coe_mk]
  rw [hs]
  change (SSet.toTop.map s2Inl ≫ mkS2ToTopHom g w₀ hbdy) (⦋2⦌.toTopHomeo.symm b) = g b
  rw [hval]
  simp

lemma mkS2ToTopHom_basePt {W : TopCat.{0}}
    (g : C(stdSimplex ℝ (Fin 3), W)) (w₀ : W)
    (hbdy : ∀ b : stdSimplex ℝ (Fin 3), (b.1 0 = 0 ∨ b.1 1 = 0 ∨ b.1 2 = 0) → g b = w₀) :
    mkS2ToTopHom g w₀ hbdy s2BasePt = w₀ := by
  have hfac : SSet.toTop.map s2Inr ≫ mkS2ToTopHom g w₀ hbdy =
      TopCat.ofHom (ContinuousMap.const _ w₀) :=
    s2TopPushoutIsColimit.fac (PushoutCocone.mk
      (TopCat.ofHom (g.comp ⟨⦋2⦌.toTopHomeo, ⦋2⦌.toTopHomeo.continuous⟩))
      (TopCat.ofHom (ContinuousMap.const _ w₀))
      (mkS2ToTopHom_comm g w₀ hbdy)) WalkingSpan.right
  have hbase : s2BasePt = SSet.toTop.map s2Inr
      (SSet.toTop.map deltaZeroIsoTerminal.hom (⦋0⦌.toTopHomeo.symm default)) := by
    have hy : SSet.yonedaEquiv.symm s2Star = deltaZeroIsoTerminal.hom ≫ s2Inr := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply]
      change (deltaZeroIsoTerminal.hom ≫ s2Inr).app (op ⦋0⦌) pt0 =
        (deltaZeroIsoTerminal.hom ≫ s2Inr).app (op ⦋0⦌) _
      congr 1
      apply SSet.stdSimplex.objEquiv.injective
      apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i; exact fin_zero_len_eq _ _
    unfold s2BasePt simplexTop
    dsimp only [ContinuousMap.coe_mk]
    rw [hy, SSet.toTop.map_comp]
    rfl
  rw [hbase]
  have hval := congrArg (fun (F : |⊤_ SSet.{0}| ⟶ W) =>
      F (SSet.toTop.map deltaZeroIsoTerminal.hom (⦋0⦌.toTopHomeo.symm default))) hfac
  exact hval

lemma s2ToTop_hom_ext {W : TopCat.{0}} {F G : |S2Model| ⟶ W}
    (ha : ∀ b : stdSimplex ℝ (Fin 3), F (simplexTop s2ABar b) = G (simplexTop s2ABar b))
    (h0 : F s2BasePt = G s2BasePt) : F = G := by
  refine PushoutCocone.IsColimit.hom_ext s2TopPushoutIsColimit ?_ ?_
  · ext x
    change F (SSet.toTop.map s2Inl x) = G (SSet.toTop.map s2Inl x)
    have hx := ha (⦋2⦌.toTopHomeo x)
    have hs : SSet.yonedaEquiv.symm s2ABar = s2Inl := SSet.yonedaEquiv.symm_apply_apply s2Inl
    dsimp only [simplexTop, ContinuousMap.coe_mk] at hx
    rw [hs, Homeomorph.symm_apply_apply] at hx
    exact hx
  · have huniq : Subsingleton |⊤_ SSet.{0}| :=
      (TopCat.homeoOfIso (SSet.toTop.mapIso deltaZeroIsoTerminal)).symm.injective.subsingleton
    ext x
    have hbase : s2BasePt = SSet.toTop.map s2Inr x := by
      unfold s2BasePt simplexTop s2Star
      change SSet.toTop.map (SSet.yonedaEquiv.symm _) _ = _
      have hy : SSet.yonedaEquiv.symm ((deltaZeroIsoTerminal.hom ≫ s2Inr).app (op ⦋0⦌) pt0) =
          deltaZeroIsoTerminal.hom ≫ s2Inr := by
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply]
        change _ = (deltaZeroIsoTerminal.hom ≫ s2Inr).app (op ⦋0⦌) _
        congr 1
        apply SSet.stdSimplex.objEquiv.injective
        apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i; exact fin_zero_len_eq _ _
      rw [hy, SSet.toTop.map_comp]
      change SSet.toTop.map s2Inr _ = SSet.toTop.map s2Inr x
      congr 1
      exact Subsingleton.elim _ _
    change F (SSet.toTop.map s2Inr x) = G (SSet.toTop.map s2Inr x)
    rw [← hbase, h0]

/-- Continuous map `|α| : Δ² → |XS2|`. -/
noncomputable def alphaTop : C(stdSimplex ℝ (Fin 3), |XS2|) :=
  simplexTop (alphaSimplex pt0)

lemma alphaTop_delta0 (s : unitInterval) :
    alphaTop (mkSimp2 0 (1 - s) s le_rfl
      (by linarith [unitInterval.le_one s]) (unitInterval.nonneg s) (by ring)) =
      gammaTop pt0 true 0 s := by
  rw [← stdSimplex_map_delta0]
  change simplexTop (alphaSimplex pt0) _ = _
  rw [← simplexTop_map]
  change simplexTop (XS2.δ 0 (alphaSimplex pt0)) (mkSimp1 s) = _
  rw [delta0_alpha]; rfl

lemma alphaTop_delta1 (s : unitInterval) :
    alphaTop (mkSimp2 (1 - s) 0 s
      (by linarith [unitInterval.le_one s]) le_rfl (unitInterval.nonneg s) (by ring)) =
      gammaTop pt0 true 0 s := by
  rw [← stdSimplex_map_delta1]
  change simplexTop (alphaSimplex pt0) _ = _
  rw [← simplexTop_map]
  change simplexTop (XS2.δ 1 (alphaSimplex pt0)) (mkSimp1 s) = _
  rw [delta1_alpha]; rfl

lemma alphaTop_delta2 (s : unitInterval) :
    alphaTop (mkSimp2 (1 - s) s 0
      (by linarith [unitInterval.le_one s]) (unitInterval.nonneg s) le_rfl (by ring)) =
      basePt pt0 true := by
  rw [← stdSimplex_map_delta2]
  change simplexTop (alphaSimplex pt0) _ = _
  rw [← simplexTop_map]
  change simplexTop (XS2.δ 2 (alphaSimplex pt0)) (mkSimp1 s) = _
  rw [delta2_alpha]
  exact simplexTop_const pt0 true 1 (mkSimp1 s)

/-- Rescale `b ∈ Δ²` inward by `e = min (t/4) (min b0 b1) ∈ [0, 1/4]`. -/
noncomputable def alphaScale (b : stdSimplex ℝ (Fin 3)) (t : unitInterval) :
    stdSimplex ℝ (Fin 3) :=
  let e := min ((t : ℝ) / 4) (min (b.1 0) (b.1 1))
  have he1 : e ≤ 1 / 4 := le_trans (min_le_left _ _) (by linarith [unitInterval.le_one t])
  have hden : 0 < 1 - 2 * e := by linarith
  mkSimp2 ((b.1 0 - e) / (1 - 2 * e)) ((b.1 1 - e) / (1 - 2 * e)) (b.1 2 / (1 - 2 * e))
    (div_nonneg (by
      have : e ≤ b.1 0 := le_trans (min_le_right ((t : ℝ) / 4) _) (min_le_left _ _)
      linarith) (le_of_lt hden))
    (div_nonneg (by
      have : e ≤ b.1 1 := le_trans (min_le_right ((t : ℝ) / 4) _) (min_le_right _ _)
      linarith) (le_of_lt hden))
    (div_nonneg (b.2.1 2) (le_of_lt hden))
    (by
      have hsum : b.1 0 + b.1 1 + b.1 2 = 1 := by simpa [Fin.sum_univ_three] using b.2.2
      have hne : 1 - 2 * e ≠ 0 := ne_of_gt hden
      rw [← add_div, ← add_div, div_eq_one_iff_eq hne]
      linarith)

lemma alphaScale_continuous : Continuous (fun p : stdSimplex ℝ (Fin 3) × unitInterval =>
    alphaScale p.1 p.2) := by
  refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
  have hb0 : Continuous (fun p : stdSimplex ℝ (Fin 3) × unitInterval => p.1.1 0) :=
    (continuous_apply 0).comp (continuous_subtype_val.comp continuous_fst)
  have hb1 : Continuous (fun p : stdSimplex ℝ (Fin 3) × unitInterval => p.1.1 1) :=
    (continuous_apply 1).comp (continuous_subtype_val.comp continuous_fst)
  have hb2 : Continuous (fun p : stdSimplex ℝ (Fin 3) × unitInterval => p.1.1 2) :=
    (continuous_apply 2).comp (continuous_subtype_val.comp continuous_fst)
  have ht : Continuous (fun p : stdSimplex ℝ (Fin 3) × unitInterval => (p.2 : ℝ)) :=
    continuous_subtype_val.comp continuous_snd
  have he : Continuous (fun p : stdSimplex ℝ (Fin 3) × unitInterval =>
      min ((p.2 : ℝ) / 4) (min (p.1.1 0) (p.1.1 1))) := (ht.div_const 4).min (hb0.min hb1)
  have hden : ∀ p : stdSimplex ℝ (Fin 3) × unitInterval,
      1 - 2 * min ((p.2 : ℝ) / 4) (min (p.1.1 0) (p.1.1 1)) ≠ 0 := by
    intro p
    have : min ((p.2 : ℝ) / 4) (min (p.1.1 0) (p.1.1 1)) ≤ 1 / 4 :=
      le_trans (min_le_left _ _) (by linarith [unitInterval.le_one p.2])
    linarith
  fin_cases i
  · exact (hb0.sub he).div (continuous_const.sub (continuous_const.mul he)) hden
  · exact (hb1.sub he).div (continuous_const.sub (continuous_const.mul he)) hden
  · exact hb2.div (continuous_const.sub (continuous_const.mul he)) hden

lemma alphaTop_alphaScale_at_m (b : stdSimplex ℝ (Fin 3)) (t : unitInterval)
    (hm : min (b.1 0) (b.1 1) = (t : ℝ) / 4) :
    alphaTop (alphaScale b t) =
      gammaTop pt0 true 0 (clampI (b.1 2 / (1 - 2 * min (min (b.1 0) (b.1 1)) (1 / 4)))) := by
  have hsum : b.1 0 + b.1 1 + b.1 2 = 1 := by simpa [Fin.sum_univ_three] using b.2.2
  have hmle : min (b.1 0) (b.1 1) ≤ 1 / 4 := by linarith [unitInterval.le_one t]
  have hmeff : min (min (b.1 0) (b.1 1)) (1 / 4) = min (b.1 0) (b.1 1) := min_eq_left hmle
  have he : min ((t : ℝ) / 4) (min (b.1 0) (b.1 1)) = min (b.1 0) (b.1 1) := by rw [hm, min_self]
  have hden : 0 < 1 - 2 * min (b.1 0) (b.1 1) := by linarith
  have hu0 : 0 ≤ b.1 2 / (1 - 2 * min (b.1 0) (b.1 1)) := div_nonneg (b.2.1 2) (le_of_lt hden)
  have hu1 : b.1 2 / (1 - 2 * min (b.1 0) (b.1 1)) ≤ 1 := by
    rw [div_le_one hden]
    have h1 := min_le_left (b.1 0) (b.1 1)
    have h2 := min_le_right (b.1 0) (b.1 1)
    linarith
  set u := clampI (b.1 2 / (1 - 2 * min (b.1 0) (b.1 1)))
  have huv : (u : ℝ) = b.1 2 / (1 - 2 * min (b.1 0) (b.1 1)) := clampI_val_of_mem hu0 hu1
  rw [hmeff]
  rcases le_total (b.1 0) (b.1 1) with hle | hle
  · have hmin : min (b.1 0) (b.1 1) = b.1 0 := min_eq_left hle
    have hEq : alphaScale b t =
        mkSimp2 0 (1 - (u : ℝ)) (u : ℝ) le_rfl (by linarith [unitInterval.le_one u])
          (unitInterval.nonneg u) (by ring) := by
      ext i; fin_cases i
      · change (b.1 0 - _) / (1 - 2 * _) = 0; rw [he, hmin, sub_self, zero_div]
      · change (b.1 1 - _) / (1 - 2 * _) = 1 - (u : ℝ)
        rw [he, huv, hmin]
        have hne : 1 - 2 * b.1 0 ≠ 0 := by linarith
        rw [eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq hne]; linarith
      · change b.1 2 / (1 - 2 * _) = (u : ℝ); rw [he, huv]
    rw [hEq, alphaTop_delta0]
  · have hmin : min (b.1 0) (b.1 1) = b.1 1 := min_eq_right hle
    have hEq : alphaScale b t =
        mkSimp2 (1 - (u : ℝ)) 0 (u : ℝ) (by linarith [unitInterval.le_one u]) le_rfl
          (unitInterval.nonneg u) (by ring) := by
      ext i; fin_cases i
      · change (b.1 0 - _) / (1 - 2 * _) = 1 - (u : ℝ)
        rw [he, huv, hmin]
        have hne : 1 - 2 * b.1 1 ≠ 0 := by linarith
        rw [eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq hne]; linarith
      · change (b.1 1 - _) / (1 - 2 * _) = 0; rw [he, hmin, sub_self, zero_div]
      · change b.1 2 / (1 - 2 * _) = (u : ℝ); rw [he, huv]
    rw [hEq, alphaTop_delta1]

/-- Explicit collar homotopy `H_α : Δ² × I → |XS2|` from `|α|` (at `t = 0`) to `g` (at `t = 1`),
matching `Φ₁(γ_0)` on `d_0, d_1` and `basePt` on `d_2`. -/
noncomputable def hAlpha : C(stdSimplex ℝ (Fin 3) × unitInterval, |XS2|) :=
  ⟨fun p =>
    let b := p.1
    let t := p.2
    let m := min (b.1 0) (b.1 1)
    if (t : ℝ) / 4 ≤ m then
      alphaTop (alphaScale b t)
    else
      phi1 pt0 true 0 (clampI (b.1 2 / (1 - 2 * min m (1 / 4))), clampI ((t : ℝ) - 4 * m)), by
    have hb0 : Continuous (fun p : stdSimplex ℝ (Fin 3) × unitInterval => p.1.1 0) :=
      (continuous_apply 0).comp (continuous_subtype_val.comp continuous_fst)
    have hb1 : Continuous (fun p : stdSimplex ℝ (Fin 3) × unitInterval => p.1.1 1) :=
      (continuous_apply 1).comp (continuous_subtype_val.comp continuous_fst)
    have hb2 : Continuous (fun p : stdSimplex ℝ (Fin 3) × unitInterval => p.1.1 2) :=
      (continuous_apply 2).comp (continuous_subtype_val.comp continuous_fst)
    have ht : Continuous (fun p : stdSimplex ℝ (Fin 3) × unitInterval => (p.2 : ℝ)) :=
      continuous_subtype_val.comp continuous_snd
    have hm : Continuous (fun p : stdSimplex ℝ (Fin 3) × unitInterval =>
        min (p.1.1 0) (p.1.1 1)) := hb0.min hb1
    have hbr2 : Continuous (fun p : stdSimplex ℝ (Fin 3) × unitInterval =>
        phi1 pt0 true 0
          (clampI (p.1.1 2 / (1 - 2 * min (min (p.1.1 0) (p.1.1 1)) (1 / 4))),
           clampI ((p.2 : ℝ) - 4 * min (p.1.1 0) (p.1.1 1)))) := by
      refine (phi1 pt0 true 0).continuous.comp (Continuous.prodMk ?_ ?_)
      · refine clampI_continuous.comp (hb2.div
          (continuous_const.sub (continuous_const.mul (hm.min continuous_const))) fun p => ?_)
        have : min (min (p.1.1 0) (p.1.1 1)) (1 / 4) ≤ 1 / 4 := min_le_right _ _
        linarith
      · exact clampI_continuous.comp (ht.sub (continuous_const.mul hm))
    refine Continuous.if_le (alphaTop.continuous.comp alphaScale_continuous) hbr2
      (ht.div_const 4) hm (fun p hp => ?_)
    rw [alphaTop_alphaScale_at_m p.1 p.2 hp.symm]
    have ht0 : clampI ((p.2 : ℝ) - 4 * min (p.1.1 0) (p.1.1 1)) = 0 := by
      rw [← hp]; ring_nf; ext; simp [clampI]
    rw [ht0, phi1_t0]⟩

/-- Continuous map `g : Δ² → |XS2|` sending `∂Δ²` to `basePt`, inducing `i : |S2Model| ⟶ |XS2|`. -/
noncomputable def gAlpha : C(stdSimplex ℝ (Fin 3), |XS2|) :=
  hAlpha.comp (ContinuousMap.prodMk (ContinuousMap.id _) (ContinuousMap.const _ 1))

lemma hAlpha_t0 (b : stdSimplex ℝ (Fin 3)) : hAlpha (b, 0) = alphaTop b := by
  have hm0 : ((0 : unitInterval) : ℝ) / 4 ≤ min (b.1 0) (b.1 1) := by
    change (0 : ℝ) / 4 ≤ _; rw [zero_div]; exact le_min (b.2.1 0) (b.2.1 1)
  dsimp only [hAlpha, ContinuousMap.coe_mk]
  rw [if_pos hm0]
  have he : min (((0 : unitInterval) : ℝ) / 4) (min (b.1 0) (b.1 1)) = 0 := by
    change min ((0 : ℝ) / 4) _ = 0; rw [zero_div]; exact min_eq_left (le_min (b.2.1 0) (b.2.1 1))
  have hEq : alphaScale b 0 = b := by
    ext i; fin_cases i
    · change (b.1 0 - _) / (1 - 2 * _) = b.1 0; rw [he]; ring
    · change (b.1 1 - _) / (1 - 2 * _) = b.1 1; rw [he]; ring
    · change b.1 2 / (1 - 2 * _) = b.1 2; rw [he]; ring
  rw [hEq]

lemma hAlpha_delta0 (s t : unitInterval) :
    hAlpha (stdSimplex.map (SimplexCategory.δ (0 : Fin 3)) (mkSimp1 s), t) =
      phi1 pt0 true 0 (s, t) := by
  rw [stdSimplex_map_delta0]
  set b := mkSimp2 0 (1 - (s : ℝ)) (s : ℝ) le_rfl (by linarith [unitInterval.le_one s])
    (unitInterval.nonneg s) (by ring)
  have hm : min (b.1 0) (b.1 1) = 0 := by
    change min (0 : ℝ) (1 - (s : ℝ)) = 0
    exact min_eq_left (by linarith [unitInterval.le_one s])
  dsimp only [hAlpha, ContinuousMap.coe_mk]
  rw [hm]
  by_cases ht : (t : ℝ) / 4 ≤ 0
  · rw [if_pos ht]
    have ht0 : t = 0 := Subtype.ext (by change (t : ℝ) = 0; linarith [unitInterval.nonneg t])
    subst ht0
    have h0 := hAlpha_t0 b
    dsimp only [hAlpha, ContinuousMap.coe_mk] at h0
    rw [hm, if_pos (by change (0 : ℝ) / 4 ≤ 0; norm_num)] at h0
    rw [h0, alphaTop_delta0, phi1_t0]
  · rw [if_neg ht]
    have hmeff : min (0 : ℝ) (1 / 4) = 0 := min_eq_left (by norm_num)
    have hsEq : clampI (b.1 2 / (1 - 2 * min (0 : ℝ) (1 / 4))) = s := by
      rw [hmeff]; change clampI ((s : ℝ) / (1 - 2 * 0)) = s
      rw [mul_zero, sub_zero, div_one]
      ext; exact clampI_val_of_mem (unitInterval.nonneg s) (unitInterval.le_one s)
    have htEq : clampI ((t : ℝ) - 4 * 0) = t := by
      rw [mul_zero, sub_zero]
      ext; exact clampI_val_of_mem (unitInterval.nonneg t) (unitInterval.le_one t)
    rw [hsEq, htEq]

lemma hAlpha_delta1 (s t : unitInterval) :
    hAlpha (stdSimplex.map (SimplexCategory.δ (1 : Fin 3)) (mkSimp1 s), t) =
      phi1 pt0 true 0 (s, t) := by
  rw [stdSimplex_map_delta1]
  set b := mkSimp2 (1 - (s : ℝ)) 0 (s : ℝ) (by linarith [unitInterval.le_one s]) le_rfl
    (unitInterval.nonneg s) (by ring)
  have hm : min (b.1 0) (b.1 1) = 0 := by
    change min (1 - (s : ℝ)) (0 : ℝ) = 0
    exact min_eq_right (by linarith [unitInterval.le_one s])
  dsimp only [hAlpha, ContinuousMap.coe_mk]
  rw [hm]
  by_cases ht : (t : ℝ) / 4 ≤ 0
  · rw [if_pos ht]
    have ht0 : t = 0 := Subtype.ext (by change (t : ℝ) = 0; linarith [unitInterval.nonneg t])
    subst ht0
    have h0 := hAlpha_t0 b
    dsimp only [hAlpha, ContinuousMap.coe_mk] at h0
    rw [hm, if_pos (by change (0 : ℝ) / 4 ≤ 0; norm_num)] at h0
    rw [h0, alphaTop_delta1, phi1_t0]
  · rw [if_neg ht]
    have hmeff : min (0 : ℝ) (1 / 4) = 0 := min_eq_left (by norm_num)
    have hsEq : clampI (b.1 2 / (1 - 2 * min (0 : ℝ) (1 / 4))) = s := by
      rw [hmeff]; change clampI ((s : ℝ) / (1 - 2 * 0)) = s
      rw [mul_zero, sub_zero, div_one]
      ext; exact clampI_val_of_mem (unitInterval.nonneg s) (unitInterval.le_one s)
    have htEq : clampI ((t : ℝ) - 4 * 0) = t := by
      rw [mul_zero, sub_zero]
      ext; exact clampI_val_of_mem (unitInterval.nonneg t) (unitInterval.le_one t)
    rw [hsEq, htEq]

lemma hAlpha_delta2 (s t : unitInterval) :
    hAlpha (stdSimplex.map (SimplexCategory.δ (2 : Fin 3)) (mkSimp1 s), t) =
      basePt pt0 true := by
  rw [stdSimplex_map_delta2]
  set b := mkSimp2 (1 - (s : ℝ)) (s : ℝ) 0 (by linarith [unitInterval.le_one s])
    (unitInterval.nonneg s) le_rfl (by ring)
  dsimp only [hAlpha, ContinuousMap.coe_mk]
  by_cases ht : (t : ℝ) / 4 ≤ min (b.1 0) (b.1 1)
  · rw [if_pos ht]
    -- alphaScale b t has 2nd coordinate 0, so lies on d_2!
    set u : unitInterval := ⟨(alphaScale b t).1 1, (alphaScale b t).2.1 1, by
      have h0 := (alphaScale b t).2.1 0
      have h2 := (alphaScale b t).2.1 2
      have hs : (alphaScale b t).1 0 + (alphaScale b t).1 1 + (alphaScale b t).1 2 = 1 := by
        simpa [Fin.sum_univ_three] using (alphaScale b t).2.2
      linarith⟩
    have hb2z : (alphaScale b t).1 2 = 0 := by
      change (0 : ℝ) / _ = 0; exact zero_div _
    have hEq : alphaScale b t =
        mkSimp2 (1 - (u : ℝ)) (u : ℝ) 0 (by linarith [unitInterval.le_one u])
          (unitInterval.nonneg u) le_rfl (by ring) := by
      have hs : (alphaScale b t).1 0 + (alphaScale b t).1 1 + (alphaScale b t).1 2 = 1 := by
        simpa [Fin.sum_univ_three] using (alphaScale b t).2.2
      ext i; fin_cases i
      · change (alphaScale b t).1 0 = 1 - (alphaScale b t).1 1; linarith
      · rfl
      · exact hb2z
    rw [hEq, alphaTop_delta2]
  · rw [if_neg ht]
    have hs0 : clampI (b.1 2 / (1 - 2 * min (min (b.1 0) (b.1 1)) (1 / 4))) = 0 := by
      change clampI ((0 : ℝ) / _) = 0; rw [zero_div]; ext; simp [clampI]
    rw [hs0, phi1_s0]

lemma hAlpha_vertex (j : Fin 3) (t : unitInterval) :
    hAlpha (stdSimplex.vertex j, t) = basePt pt0 true := by
  fin_cases j
  · change hAlpha (stdSimplex.vertex (0 : Fin 3), t) = _
    rw [stdSimplex_vertex_zero_eq, hAlpha_delta2]
  · change hAlpha (stdSimplex.vertex (1 : Fin 3), t) = _
    rw [stdSimplex_vertex_one_eq, hAlpha_delta2]
  · change hAlpha (stdSimplex.vertex (2 : Fin 3), t) = _
    rw [stdSimplex_vertex_two_eq, hAlpha_delta0, phi1_s1]

lemma gAlpha_bdy (b : stdSimplex ℝ (Fin 3))
    (hb : b.1 0 = 0 ∨ b.1 1 = 0 ∨ b.1 2 = 0) : gAlpha b = basePt pt0 true := by
  have hsum : b.1 0 + b.1 1 + b.1 2 = 1 := by simpa [Fin.sum_univ_three] using b.2.2
  rcases hb with h0 | h1 | h2
  · set s : unitInterval := ⟨b.1 2, b.2.1 2, by linarith [b.2.1 1]⟩
    have hbEq : b = stdSimplex.map (SimplexCategory.δ (0 : Fin 3)) (mkSimp1 s) := by
      rw [stdSimplex_map_delta0]; ext i; fin_cases i
      · exact h0
      · change b.1 1 = 1 - b.1 2; linarith
      · rfl
    change hAlpha (b, 1) = _
    rw [hbEq, hAlpha_delta0, phi1_t1]
  · set s : unitInterval := ⟨b.1 2, b.2.1 2, by linarith [b.2.1 0]⟩
    have hbEq : b = stdSimplex.map (SimplexCategory.δ (1 : Fin 3)) (mkSimp1 s) := by
      rw [stdSimplex_map_delta1]; ext i; fin_cases i
      · change b.1 0 = 1 - b.1 2; linarith
      · exact h1
      · rfl
    change hAlpha (b, 1) = _
    rw [hbEq, hAlpha_delta1, phi1_t1]
  · set s : unitInterval := ⟨b.1 1, b.2.1 1, by linarith [b.2.1 0]⟩
    have hbEq : b = stdSimplex.map (SimplexCategory.δ (2 : Fin 3)) (mkSimp1 s) := by
      rw [stdSimplex_map_delta2]; ext i; fin_cases i
      · change b.1 0 = 1 - b.1 1; linarith
      · rfl
      · exact h2
    change hAlpha (b, 1) = _
    rw [hbEq, hAlpha_delta2]

/-- Explicit homotopy equivalence `|XS2| ≃ₕ |S2Model|`. -/
noncomputable def s2HomotopyEquiv : ContinuousMap.HomotopyEquiv |XS2| |S2Model| := by
  let pTop : |XS2| ⟶ |S2Model| := SSet.toTop.map s2Collapse
  let iTop : |S2Model| ⟶ |XS2| := mkS2ToTopHom gAlpha (basePt pt0 true) gAlpha_bdy
  -- First: left_inv : iTop ∘ pTop ≃ id_|XS2|
  let φ : ∀ (m : ℕ), XS2 _⦋m⦌ → C(stdSimplex ℝ (Fin (m + 1)), C(unitInterval, |XS2|)) :=
    fun m s =>
      match (s : CascSimplex (Δ[0] : SSet.{0}) true m) with
      | .inl y =>
        ContinuousMap.curry ((simplexTop (CascSimplex.inl y : XS2 _⦋m⦌)).comp ContinuousMap.fst)
      | .edge n f _ =>
        (phi1Simp pt0 true n).comp ⟨stdSimplex.map f, stdSimplex.continuous_map f⟩
      | .tri n f _ =>
        (phi2Simp pt0 true n).comp ⟨stdSimplex.map f, stdSimplex.continuous_map f⟩
      | .alpha _ f _ =>
        (ContinuousMap.curry hAlpha).comp ⟨stdSimplex.map f, stdSimplex.continuous_map f⟩
  have hnat : ∀ {k m : ℕ} (g : ⦋k⦌ ⟶ ⦋m⦌) (s : XS2 _⦋m⦌) (b : stdSimplex ℝ (Fin (k + 1))),
      φ k (XS2.map g.op s) b = φ m s (stdSimplex.map g b) := by
    intro k m g s b
    ext t
    cases s with
    | inl y =>
      change simplexTop (XS2.map g.op (CascSimplex.inl y : XS2 _⦋m⦌)) b =
        simplexTop (CascSimplex.inl y : XS2 _⦋m⦌) (stdSimplex.map g b)
      exact simplexTop_map g _ b
    | edge n f _ =>
      change φ k (mapEdge pt0 true n (g ≫ f) : XS2 _⦋k⦌) b t =
        phi1Simp pt0 true n (stdSimplex.map f (stdSimplex.map g b)) t
      rw [← stdSimplex_map_comp g f b]
      by_cases hs : Function.Surjective (g ≫ f).toOrderHom
      · simp only [mapEdge, hs, ↓reduceDIte, φ, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
      · simp only [mapEdge, hs, ↓reduceDIte, φ, ContinuousMap.curry_apply,
          ContinuousMap.comp_apply, ContinuousMap.fst_apply]
        rw [simplexTop_const pt0 true k b]
        exact (phi1_pullback_eq_basePt pt0 true n (g ≫ f) hs b t).symm
    | tri n f _ =>
      change φ k (mapTri pt0 true n (g ≫ f) : XS2 _⦋k⦌) b t =
        phi2 pt0 true n (stdSimplex.map f (stdSimplex.map g b), t)
      rw [← stdSimplex_map_comp g f b]
      set h := g ≫ f
      by_cases h0 : (0 : Fin 3) ∈ Set.range h.toOrderHom <;>
        by_cases h1 : (1 : Fin 3) ∈ Set.range h.toOrderHom <;>
        by_cases h2 : (2 : Fin 3) ∈ Set.range h.toOrderHom
      · simp only [mapTri, h0, h1, h2, ↓reduceDIte, φ, phi2Simp, ContinuousMap.comp_apply,
          ContinuousMap.coe_mk, ContinuousMap.curry_apply]
      · simp only [mapTri, h0, h1, h2, ↓reduceDIte, φ, phi1Simp, ContinuousMap.comp_apply,
          ContinuousMap.coe_mk, ContinuousMap.curry_apply, ContinuousMap.prodMap_apply,
          Prod.map_apply, ContinuousMap.id_apply]
        conv_rhs => rw [← projTwoToOne_comp_delta2 h h2, stdSimplex_map_comp]
        have hmk := mkSimp1_simp1Coord (stdSimplex.map (projTwoToOne h 0) b)
        conv_rhs => rw [← hmk]
        exact (phi2_delta2 pt0 true n _ t).symm
      · simp only [mapTri, h0, h1, h2, ↓reduceDIte, φ, phi1Simp, ContinuousMap.comp_apply,
          ContinuousMap.coe_mk, ContinuousMap.curry_apply, ContinuousMap.prodMap_apply,
          Prod.map_apply, ContinuousMap.id_apply]
        conv_rhs => rw [← projTwoToOne_comp_delta1 h h1, stdSimplex_map_comp]
        have hmk := mkSimp1_simp1Coord (stdSimplex.map (projTwoToOne h 0) b)
        conv_rhs => rw [← hmk]
        exact (phi2_delta1 pt0 true n _ t).symm
      · simp only [mapTri, h0, h1, h2, ↓reduceDIte, φ, ContinuousMap.curry_apply,
          ContinuousMap.comp_apply, ContinuousMap.fst_apply]
        rw [simplexTop_const]
        obtain ⟨c, hc⟩ := not_two_mem_fin3_const h 1 2 (by decide) h1 h2
        rw [stdSimplex_map_const_eq_vertex h c hc b, phi2_vertex]
      · simp only [mapTri, h0, h1, h2, ↓reduceDIte, φ, phi1Simp, ContinuousMap.comp_apply,
          ContinuousMap.coe_mk, ContinuousMap.curry_apply, ContinuousMap.prodMap_apply,
          Prod.map_apply, ContinuousMap.id_apply]
        conv_rhs => rw [← projTwoToOne_comp_delta0 h h0, stdSimplex_map_comp]
        have hmk := mkSimp1_simp1Coord (stdSimplex.map (projTwoToOne h 1) b)
        conv_rhs => rw [← hmk]
        exact (phi2_delta0 pt0 true n _ t).symm
      · simp only [mapTri, h0, h1, h2, ↓reduceDIte, φ, ContinuousMap.curry_apply,
          ContinuousMap.comp_apply, ContinuousMap.fst_apply]
        rw [simplexTop_const]
        obtain ⟨c, hc⟩ := not_two_mem_fin3_const h 0 2 (by decide) h0 h2
        rw [stdSimplex_map_const_eq_vertex h c hc b, phi2_vertex]
      · simp only [mapTri, h0, h1, ↓reduceDIte, φ, ContinuousMap.curry_apply,
          ContinuousMap.comp_apply, ContinuousMap.fst_apply]
        rw [simplexTop_const]
        obtain ⟨c, hc⟩ := not_two_mem_fin3_const h 0 1 (by decide) h0 h1
        rw [stdSimplex_map_const_eq_vertex h c hc b, phi2_vertex]
      · simp only [mapTri, h0, h1, ↓reduceDIte, φ, ContinuousMap.curry_apply,
          ContinuousMap.comp_apply, ContinuousMap.fst_apply]
        rw [simplexTop_const]
        obtain ⟨c, hc⟩ := not_two_mem_fin3_const h 0 1 (by decide) h0 h1
        rw [stdSimplex_map_const_eq_vertex h c hc b, phi2_vertex]
    | alpha ha f _ =>
      change φ k (mapAlpha pt0 ha (g ≫ f) : XS2 _⦋k⦌) b t =
        hAlpha (stdSimplex.map f (stdSimplex.map g b), t)
      rw [← stdSimplex_map_comp g f b]
      set h := g ≫ f
      by_cases h0 : (0 : Fin 3) ∈ Set.range h.toOrderHom <;>
        by_cases h1 : (1 : Fin 3) ∈ Set.range h.toOrderHom <;>
        by_cases h2 : (2 : Fin 3) ∈ Set.range h.toOrderHom
      · simp only [mapAlpha, h0, h1, h2, ↓reduceDIte, φ, ContinuousMap.comp_apply,
          ContinuousMap.coe_mk, ContinuousMap.curry_apply]
      · simp only [mapAlpha, h0, h1, h2, ↓reduceDIte, φ, ContinuousMap.curry_apply,
          ContinuousMap.comp_apply, ContinuousMap.fst_apply]
        rw [simplexTop_const]
        conv_rhs => rw [← projTwoToOne_comp_delta2 h h2, stdSimplex_map_comp]
        have hmk := mkSimp1_simp1Coord (stdSimplex.map (projTwoToOne h 0) b)
        conv_rhs => rw [← hmk]
        exact (hAlpha_delta2 _ t).symm
      · simp only [mapAlpha, h0, h1, h2, ↓reduceDIte, φ, phi1Simp, ContinuousMap.comp_apply,
          ContinuousMap.coe_mk, ContinuousMap.curry_apply, ContinuousMap.prodMap_apply,
          Prod.map_apply, ContinuousMap.id_apply]
        conv_rhs => rw [← projTwoToOne_comp_delta1 h h1, stdSimplex_map_comp]
        have hmk := mkSimp1_simp1Coord (stdSimplex.map (projTwoToOne h 0) b)
        conv_rhs => rw [← hmk]
        exact (hAlpha_delta1 _ t).symm
      · simp only [mapAlpha, h0, h1, h2, ↓reduceDIte, φ, ContinuousMap.curry_apply,
          ContinuousMap.comp_apply, ContinuousMap.fst_apply]
        rw [simplexTop_const]
        obtain ⟨c, hc⟩ := not_two_mem_fin3_const h 1 2 (by decide) h1 h2
        rw [stdSimplex_map_const_eq_vertex h c hc b, hAlpha_vertex]
      · simp only [mapAlpha, h0, h1, h2, ↓reduceDIte, φ, phi1Simp, ContinuousMap.comp_apply,
          ContinuousMap.coe_mk, ContinuousMap.curry_apply, ContinuousMap.prodMap_apply,
          Prod.map_apply, ContinuousMap.id_apply]
        conv_rhs => rw [← projTwoToOne_comp_delta0 h h0, stdSimplex_map_comp]
        have hmk := mkSimp1_simp1Coord (stdSimplex.map (projTwoToOne h 1) b)
        conv_rhs => rw [← hmk]
        exact (hAlpha_delta0 _ t).symm
      · simp only [mapAlpha, h0, h1, h2, ↓reduceDIte, φ, ContinuousMap.curry_apply,
          ContinuousMap.comp_apply, ContinuousMap.fst_apply]
        rw [simplexTop_const]
        obtain ⟨c, hc⟩ := not_two_mem_fin3_const h 0 2 (by decide) h0 h2
        rw [stdSimplex_map_const_eq_vertex h c hc b, hAlpha_vertex]
      · simp only [mapAlpha, h0, h1, ↓reduceDIte, φ, ContinuousMap.curry_apply,
          ContinuousMap.comp_apply, ContinuousMap.fst_apply]
        rw [simplexTop_const]
        obtain ⟨c, hc⟩ := not_two_mem_fin3_const h 0 1 (by decide) h0 h1
        rw [stdSimplex_map_const_eq_vertex h c hc b, hAlpha_vertex]
      · simp only [mapAlpha, h0, h1, ↓reduceDIte, φ, ContinuousMap.curry_apply,
          ContinuousMap.comp_apply, ContinuousMap.fst_apply]
        rw [simplexTop_const]
        obtain ⟨c, hc⟩ := not_two_mem_fin3_const h 0 1 (by decide) h0 h1
        rw [stdSimplex_map_const_eq_vertex h c hc b, hAlpha_vertex]
  let Hcurry : |XS2| ⟶ TopCat.of C(unitInterval, |XS2|) := mkToTopHom φ hnat
  let Hmap : C(unitInterval × |XS2|, |XS2|) :=
    (ContinuousMap.uncurry Hcurry.hom).comp ContinuousMap.prodSwap
  have hH0 : ∀ x : |XS2|, Hmap (0, x) = x := by
    have heq : TopCat.ofHom (Hmap.comp (ContinuousMap.prodMk
        (ContinuousMap.const |XS2| (0 : unitInterval)) (ContinuousMap.id |XS2|))) = 𝟙 |XS2| := by
      apply toTop_hom_ext_simplexTop
      intro m s b
      change Hcurry (simplexTop s b) 0 = simplexTop s b
      rw [mkToTopHom_simplexTop]
      cases s with
      | inl y => rfl
      | edge n f hf =>
        change phi1 pt0 true n (simp1Coord (stdSimplex.map f b), 0) = _
        rw [phi1_t0]
        change simplexTop (gammaSimplex pt0 true n) (mkSimp1 (simp1Coord (stdSimplex.map f b))) = _
        rw [mkSimp1_simp1Coord, ← simplexTop_map]
        have hEq : XS2.map f.op (gammaSimplex pt0 true n) =
            (CascSimplex.edge n f hf : XS2 _⦋m⦌) := by
          change mapEdge pt0 true n (f ≫ 𝟙 ⦋1⦌) = _
          rw [Category.comp_id]; simp only [mapEdge, hf, ↓reduceDIte]
        rw [hEq]
      | tri n f hf =>
        change phi2 pt0 true n (stdSimplex.map f b, 0) = _
        rw [phi2_t0]
        change simplexTop (sigmaSimplex pt0 true n) (stdSimplex.map f b) = _
        rw [← simplexTop_map]
        have hEq : XS2.map f.op (sigmaSimplex pt0 true n) =
            (CascSimplex.tri n f hf : XS2 _⦋m⦌) := by
          change mapTri pt0 true n (f ≫ 𝟙 ⦋2⦌) = _
          rw [Category.comp_id]
          have ⟨h0, h1, h2⟩ := (surj_fin3_iff f).1 hf
          simp only [mapTri, h0, h1, h2, ↓reduceDIte]
        rw [hEq]
      | alpha ha f hf =>
        change hAlpha (stdSimplex.map f b, 0) = _
        rw [hAlpha_t0]
        change simplexTop (alphaSimplex pt0) (stdSimplex.map f b) = _
        rw [← simplexTop_map]
        have hEq : XS2.map f.op (alphaSimplex pt0) = (CascSimplex.alpha ha f hf : XS2 _⦋m⦌) := by
          change mapAlpha pt0 rfl (f ≫ 𝟙 ⦋2⦌) = _
          rw [Category.comp_id]
          have ⟨h0, h1, h2⟩ := (surj_fin3_iff f).1 hf
          simp only [mapAlpha, h0, h1, h2, ↓reduceDIte]
        rw [hEq]
    intro x; exact congrArg (fun (F : |XS2| ⟶ |XS2|) => F x) heq
  have hiConst : ∀ (m : ℕ) (b : stdSimplex ℝ (Fin (m + 1))),
      iTop (simplexTop (constSimplex s2Star m) b) = basePt pt0 true := by
    intro m b
    unfold constSimplex
    rw [simplexTop_map]
    have hEq : stdSimplex.map (SimplexCategory.const ⦋m⦌ ⦋0⦌ 0) b = default := Subsingleton.elim _ _
    rw [hEq]
    exact mkS2ToTopHom_basePt gAlpha (basePt pt0 true) gAlpha_bdy
  have hH1 : ∀ x : |XS2|, Hmap (1, x) = iTop (pTop x) := by
    have heq : TopCat.ofHom (Hmap.comp (ContinuousMap.prodMk
        (ContinuousMap.const |XS2| (1 : unitInterval)) (ContinuousMap.id |XS2|))) =
        pTop ≫ iTop := by
      apply toTop_hom_ext_simplexTop
      intro m s b
      change Hcurry (simplexTop s b) 1 = iTop (pTop (simplexTop s b))
      rw [mkToTopHom_simplexTop, simplexTop_sSetMap]
      cases s with
      | inl y =>
        change simplexTop (CascSimplex.inl y : XS2 _⦋m⦌) b =
          iTop (simplexTop (constSimplex s2Star m) b)
        rw [hiConst]
        have hy : y = constSimplex pt0 m := by
          apply SSet.stdSimplex.objEquiv.injective
          apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i; exact fin_zero_len_eq _ _
        rw [hy, simplexTop_const]
      | edge n f _ =>
        change phi1 pt0 true n (_, 1) = iTop (simplexTop (constSimplex s2Star m) b)
        rw [phi1_t1, hiConst]
      | tri n f _ =>
        change phi2 pt0 true n (stdSimplex.map f b, 1) = iTop (simplexTop (constSimplex s2Star m) b)
        rw [phi2_t1, hiConst]
      | alpha ha f _ =>
        change hAlpha (stdSimplex.map f b, 1) = iTop (simplexTop (S2Model.map f.op s2ABar) b)
        rw [simplexTop_map]
        exact (mkS2ToTopHom_aBar gAlpha (basePt pt0 true) gAlpha_bdy (stdSimplex.map f b)).symm
    intro x; exact congrArg (fun (F : |XS2| ⟶ |XS2|) => F x) heq
  -- Second: right_inv : pTop ∘ iTop ≃ id_|S2Model|
  let hS2 : C(stdSimplex ℝ (Fin 3) × unitInterval, |S2Model|) :=
    ⟨fun p => pTop (hAlpha p), pTop.hom.continuous.comp hAlpha.continuous⟩
  have hp_phi1 : ∀ (s t : unitInterval), pTop (phi1 pt0 true 0 (s, t)) = s2BasePt := by
    intro s t
    have hp_sigma : ∀ b, pTop (sigmaTop pt0 true 0 b) = s2BasePt := by
      intro b; unfold sigmaTop; rw [simplexTop_sSetMap]
      change simplexTop (constSimplex s2Star 2) b = s2BasePt
      unfold constSimplex; rw [simplexTop_map]; unfold s2BasePt; congr 1
      exact Subsingleton.elim _ _
    have hp_gamma : ∀ (k : ℕ) u, pTop (gammaTop pt0 true k u) = s2BasePt := by
      intro k u; unfold gammaTop; change pTop (simplexTop _ _) = _; rw [simplexTop_sSetMap]
      change simplexTop (constSimplex s2Star 1) _ = s2BasePt
      unfold constSimplex; rw [simplexTop_map]; unfold s2BasePt; congr 1
      exact Subsingleton.elim _ _
    dsimp only [phi1, ContinuousMap.coe_mk]
    split_ifs
    · exact hp_sigma _
    · exact hp_gamma _ _
  have hp_base : pTop (basePt pt0 true) = s2BasePt := by
    have h1 := simplexTop_sSetMap s2Collapse (CascSimplex.inl pt0 : XS2 _⦋0⦌) default
    change SSet.toTop.map s2Collapse (basePt pt0 true) =
      simplexTop (constSimplex s2Star 0) default at h1
    rw [show pTop (basePt pt0 true) = SSet.toTop.map s2Collapse (basePt pt0 true) from rfl, h1]
    unfold constSimplex s2BasePt
    rw [simplexTop_map]
    congr 1
    exact Subsingleton.elim _ _
  have hS2_bdy : ∀ b : stdSimplex ℝ (Fin 3), (b.1 0 = 0 ∨ b.1 1 = 0 ∨ b.1 2 = 0) →
      ContinuousMap.curry hS2 b = ContinuousMap.const unitInterval s2BasePt := by
    intro b hb
    ext t
    change pTop (hAlpha (b, t)) = s2BasePt
    have hsum : b.1 0 + b.1 1 + b.1 2 = 1 := by simpa [Fin.sum_univ_three] using b.2.2
    rcases hb with h0 | h1 | h2
    · set s : unitInterval := ⟨b.1 2, b.2.1 2, by linarith [b.2.1 1]⟩
      have hbEq : b = stdSimplex.map (SimplexCategory.δ (0 : Fin 3)) (mkSimp1 s) := by
        rw [stdSimplex_map_delta0]; ext i; fin_cases i
        · exact h0
        · change b.1 1 = 1 - b.1 2; linarith
        · rfl
      rw [hbEq, hAlpha_delta0, hp_phi1]
    · set s : unitInterval := ⟨b.1 2, b.2.1 2, by linarith [b.2.1 0]⟩
      have hbEq : b = stdSimplex.map (SimplexCategory.δ (1 : Fin 3)) (mkSimp1 s) := by
        rw [stdSimplex_map_delta1]; ext i; fin_cases i
        · change b.1 0 = 1 - b.1 2; linarith
        · exact h1
        · rfl
      rw [hbEq, hAlpha_delta1, hp_phi1]
    · set s : unitInterval := ⟨b.1 1, b.2.1 1, by linarith [b.2.1 0]⟩
      have hbEq : b = stdSimplex.map (SimplexCategory.δ (2 : Fin 3)) (mkSimp1 s) := by
        rw [stdSimplex_map_delta2]; ext i; fin_cases i
        · change b.1 0 = 1 - b.1 1; linarith
        · rfl
        · exact h2
      rw [hbEq, hAlpha_delta2, hp_base]
  let H2curry : |S2Model| ⟶ TopCat.of C(unitInterval, |S2Model|) :=
    mkS2ToTopHom (ContinuousMap.curry hS2) (ContinuousMap.const unitInterval s2BasePt) hS2_bdy
  let H2map : C(unitInterval × |S2Model|, |S2Model|) :=
    (ContinuousMap.uncurry H2curry.hom).comp ContinuousMap.prodSwap
  have hH20 : ∀ y : |S2Model|, H2map (0, y) = y := by
    have heq : TopCat.ofHom (H2map.comp (ContinuousMap.prodMk
        (ContinuousMap.const |S2Model| (0 : unitInterval)) (ContinuousMap.id |S2Model|))) =
        𝟙 |S2Model| := by
      apply s2ToTop_hom_ext
      · intro b
        change H2curry (simplexTop s2ABar b) 0 = simplexTop s2ABar b
        rw [mkS2ToTopHom_aBar]
        change pTop (hAlpha (b, 0)) = _
        rw [hAlpha_t0]
        unfold alphaTop; rw [simplexTop_sSetMap]
        change simplexTop (S2Model.map (𝟙 ⦋2⦌).op s2ABar) b = _
        simp
      · change H2curry s2BasePt 0 = s2BasePt
        rw [mkS2ToTopHom_basePt]; rfl
    intro y; exact congrArg (fun (F : |S2Model| ⟶ |S2Model|) => F y) heq
  have hH21 : ∀ y : |S2Model|, H2map (1, y) = pTop (iTop y) := by
    have heq : TopCat.ofHom (H2map.comp (ContinuousMap.prodMk
        (ContinuousMap.const |S2Model| (1 : unitInterval)) (ContinuousMap.id |S2Model|))) =
        iTop ≫ pTop := by
      apply s2ToTop_hom_ext
      · intro b
        change H2curry (simplexTop s2ABar b) 1 = pTop (iTop (simplexTop s2ABar b))
        rw [mkS2ToTopHom_aBar, mkS2ToTopHom_aBar]; rfl
      · change H2curry s2BasePt 1 = pTop (iTop s2BasePt)
        rw [mkS2ToTopHom_basePt, mkS2ToTopHom_basePt]
        exact hp_base.symm
    intro y; exact congrArg (fun (F : |S2Model| ⟶ |S2Model|) => F y) heq
  exact
    { toFun := pTop.hom
      invFun := iTop.hom
      left_inv := ⟨⟨Hmap.comp (ContinuousMap.prodMap
        ⟨fun t => unitInterval.symm t, unitInterval.continuous_symm⟩ (ContinuousMap.id |XS2|)),
        fun x => by
          change Hmap (unitInterval.symm 0, x) = iTop (pTop x)
          rw [unitInterval.symm_zero]; exact hH1 x,
        fun x => by
          change Hmap (unitInterval.symm 1, x) = x
          rw [unitInterval.symm_one]; exact hH0 x⟩⟩
      right_inv := ⟨⟨H2map.comp (ContinuousMap.prodMap
        ⟨fun t => unitInterval.symm t, unitInterval.continuous_symm⟩ (ContinuousMap.id |S2Model|)),
        fun y => by
          change H2map (unitInterval.symm 0, y) = pTop (iTop y)
          rw [unitInterval.symm_zero]; exact hH21 y,
        fun y => by
          change H2map (unitInterval.symm 1, y) = y
          rw [unitInterval.symm_one]; exact hH20 y⟩⟩ }

/-- `S2Model` fails Question 1 of MO 504144. -/
theorem not_Q1HoldsFor_S2Model : ¬ Q1HoldsFor S2Model := by
  intro hQ1
  obtain ⟨Y, hYfin, hYeq⟩ :=
    hQ1 XS2 (cascSSet_countable (Δ[0] : SSet.{0}) pt0 true) ⟨s2HomotopyEquiv⟩
  have hα : alphaSimplex pt0 ∈ Y.obj (op ⦋2⦌) :=
    mem_alpha_of_homologyEquiv pt0 Y hYeq
  have hγ0 : gammaSimplex pt0 true 0 ∈ Y.obj (op ⦋1⦌) := by
    have hmem : XS2.δ 0 (alphaSimplex pt0) ∈ Y.obj (op ⦋1⦌) :=
      Y.map (SimplexCategory.δ (0 : Fin 3)).op hα
    rwa [delta0_alpha] at hmem
  exact not_finiteType_of_mem_gamma0 pt0 true Y hYeq hγ0 hYfin

end S2Disproof

end MO504144Proof

/-- Complete disproof of MO 504144 (both Q2 for every non-empty finite simplicial set `K`
and Q1 for the simply connected finite CW complex `|S2Model| ≅ S²`). -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_504144.main) := by
  rintro (⟨K, hK, ⟨v₀⟩, hQ2⟩ | hQ1)
  · have := hK
    exact MO504144Proof.not_Q2HoldsFor K v₀ hQ2
  · exact MO504144Proof.not_Q1HoldsFor_S2Model hQ1
