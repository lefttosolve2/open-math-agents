import OMAStatements.S_mo_281760
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.FreeGroup.Basic

open OMA.S_mo_281760 Topology

noncomputable section

namespace Mathoverflow281760

/-! ### Section 1: Equivariant 1-dimensional Cayley CW complex on two generators -/

/-- Points of the 1-dimensional topological Cayley graph of a group `M` with respect to two
elements `s : Fin 2 -> M`: a 0-cell `vert g` for each `g : M` and an open 1-cell `edge g b t` with
`-1 < t < 1` connecting `vert g` (at `-1`) to `vert (g * s b)` (at `1`). -/
inductive CayleyGraph (M : Type) (_s : Fin 2 → M) : Type
  | vert (g : M) : CayleyGraph M _s
  | edge (g : M) (b : Fin 2) (t : {r : ℝ // -1 < r ∧ r < 1}) : CayleyGraph M _s

section GeneralCayley

variable {M : Type} [Group M]

/-- Characteristic map on `R` of the 1-cell `(g, b)`, mapping `(-1, 1)` homeomorphically onto the
open edge `(g, b)`, `(-infty, -1]` to `vert g`, and `[1, infty)` to `vert (g * s b)`. -/
def edgeCurve (s : Fin 2 → M) (g : M) (b : Fin 2) (r : ℝ) : CayleyGraph M s :=
  if h : -1 < r ∧ r < 1 then
    CayleyGraph.edge g b ⟨r, h⟩
  else if r ≤ -1 then
    CayleyGraph.vert g
  else
    CayleyGraph.vert (g * s b)

private lemma edgeCurve_neg_one (s : Fin 2 → M) (g : M) (b : Fin 2) :
    edgeCurve s g b (-1) = CayleyGraph.vert g := by
  simp [edgeCurve]

private lemma edgeCurve_one (s : Fin 2 → M) (g : M) (b : Fin 2) :
    edgeCurve s g b 1 = CayleyGraph.vert (g * s b) := by
  have h2 : ¬ ((1 : ℝ) ≤ -1) := by norm_num
  simp [edgeCurve, h2]

private lemma edgeCurve_interior (s : Fin 2 → M) (g : M) (b : Fin 2) {r : ℝ}
    (hr : -1 < r ∧ r < 1) :
    edgeCurve s g b r = CayleyGraph.edge g b ⟨r, hr⟩ :=
  dif_pos hr

/-- The closed interval `[-1, 1]` as a subtype of `R`. -/
abbrev Seg : Type := Set.Icc (-1 : ℝ) 1

/-- Restriction of `edgeCurve s g b` to the closed interval `[-1, 1]`. -/
def edgeSeg (s : Fin 2 → M) (g : M) (b : Fin 2) (u : Seg) : CayleyGraph M s :=
  edgeCurve s g b u.1

private lemma edgeSeg_cases (u : Seg) : u.1 = -1 ∨ u.1 = 1 ∨ (-1 < u.1 ∧ u.1 < 1) := by
  rcases eq_or_lt_of_le u.2.1 with h1 | h1
  · exact Or.inl h1.symm
  · rcases eq_or_lt_of_le u.2.2 with h2 | h2
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr ⟨h1, h2⟩)

/-- CW weak topology on `CayleyGraph M s`: the supremum (coinduced topology) over all closed 1-cell
characteristic maps `edgeSeg s g b : [-1, 1] -> CayleyGraph M s`. -/
instance cayleyTopologicalSpace (s : Fin 2 → M) : TopologicalSpace (CayleyGraph M s) where
  IsOpen U := ∀ (g : M) (b : Fin 2), IsOpen (edgeSeg s g b ⁻¹' U)
  isOpen_univ _ _ := isOpen_univ
  isOpen_inter _ _ hU hV g b := (hU g b).inter (hV g b)
  isOpen_sUnion _ hS g b := by
    rw [Set.preimage_sUnion]
    exact isOpen_biUnion fun U hU => hS U hU g b

private lemma isClosed_cayley_iff (s : Fin 2 → M) (A : Set (CayleyGraph M s)) :
    IsClosed A ↔ ∀ (g : M) (b : Fin 2), IsClosed (edgeSeg s g b ⁻¹' A) := by
  simp only [← isOpen_compl_iff]
  rfl

private lemma continuous_edgeSeg (s : Fin 2 → M) (g : M) (b : Fin 2) :
    Continuous (edgeSeg s g b) :=
  continuous_def.mpr fun _ hU => hU g b

private lemma continuous_of_comp_edgeSeg {s : Fin 2 → M} {Y : Type*} [TopologicalSpace Y]
    {f : CayleyGraph M s → Y} (hf : ∀ (g : M) (b : Fin 2), Continuous (f ∘ edgeSeg s g b)) :
    Continuous f :=
  continuous_def.mpr fun _ hU g b => (hf g b).isOpen_preimage _ hU

/-- Continuous star function centered at `vert g0`: takes value `0` at `vert g0`, `1` at all other
vertices and non-incident edges, and strictly positive tent values on incident open edges. -/
def starFun (s : Fin 2 → M) (g₀ : M) : CayleyGraph M s → ℝ
  | CayleyGraph.vert g =>
      open scoped Classical in
      if g = g₀ then 0 else 1
  | CayleyGraph.edge g b t =>
      open scoped Classical in
      min (if g = g₀ then (t.1 + 1) / 2 else 1) (if g * s b = g₀ then (1 - t.1) / 2 else 1)

private lemma starFun_comp_edgeSeg (s : Fin 2 → M) (g₀ g : M) (b : Fin 2) (u : Seg) :
    starFun s g₀ (edgeSeg s g b u) =
      (open scoped Classical in
        min (if g = g₀ then (u.1 + 1) / 2 else 1)
          (if g * s b = g₀ then (1 - u.1) / 2 else 1)) := by
  classical
  rcases edgeSeg_cases u with hu | hu | hu
  · simp only [edgeSeg, hu, edgeCurve_neg_one, starFun]
    by_cases h1 : g = g₀ <;> by_cases h2 : g * s b = g₀ <;>
      simp only [if_pos, if_neg, h1, h2, not_false_eq_true] <;> norm_num
  · simp only [edgeSeg, hu, edgeCurve_one, starFun]
    by_cases h1 : g = g₀ <;> by_cases h2 : g * s b = g₀
    · rw [if_pos h2, if_pos h1, if_pos h2]; norm_num
    · rw [if_neg h2, if_pos h1, if_neg h2]; norm_num
    · rw [if_pos h2, if_neg h1, if_pos h2]; norm_num
    · rw [if_neg h2, if_neg h1, if_neg h2]; norm_num
  · simp only [edgeSeg, edgeCurve_interior s g b hu, starFun]

private lemma continuous_starFun (s : Fin 2 → M) (g₀ : M) : Continuous (starFun s g₀) := by
  classical
  refine continuous_of_comp_edgeSeg fun g b => ?_
  have heq : starFun s g₀ ∘ edgeSeg s g b = fun u : Seg =>
      min (if g = g₀ then (u.1 + 1) / 2 else 1)
        (if g * s b = g₀ then (1 - u.1) / 2 else 1) :=
    funext (starFun_comp_edgeSeg s g₀ g b)
  rw [heq]
  have hL : Continuous fun u : Seg => if g = g₀ then (u.1 + 1) / 2 else (1 : ℝ) := by
    by_cases h : g = g₀
    · simp only [if_pos h]
      exact (continuous_subtype_val.add continuous_const).div_const 2
    · simp only [if_neg h]; exact continuous_const
  have hR : Continuous fun u : Seg => if g * s b = g₀ then (1 - u.1) / 2 else (1 : ℝ) := by
    by_cases h : g * s b = g₀
    · simp only [if_pos h]
      exact (continuous_const.sub continuous_subtype_val).div_const 2
    · simp only [if_neg h]; exact continuous_const
  exact hL.min hR

private lemma starFun_edge_pos (s : Fin 2 → M) (g₀ g : M) (b : Fin 2)
    (t : {r : ℝ // -1 < r ∧ r < 1}) : 0 < starFun s g₀ (CayleyGraph.edge g b t) := by
  classical
  simp only [starFun, lt_min_iff]
  constructor
  · by_cases h : g = g₀
    · rw [if_pos h]; linarith [t.2.1]
    · rw [if_neg h]; norm_num
  · by_cases h : g * s b = g₀
    · rw [if_pos h]; linarith [t.2.2]
    · rw [if_neg h]; norm_num

/-- Continuous bump function supported on a single open edge `(g0, b0)` for any continuous
`phi : R -> R` vanishing at `-1` and `1`. -/
def edgeBump (s : Fin 2 → M) (g₀ : M) (b₀ : Fin 2) (φ : ℝ → ℝ) : CayleyGraph M s → ℝ
  | CayleyGraph.vert _ => 0
  | CayleyGraph.edge g b t =>
      open scoped Classical in
      if g = g₀ ∧ b = b₀ then φ t.1 else 0

private lemma continuous_edgeBump (s : Fin 2 → M) (g₀ : M) (b₀ : Fin 2) {φ : ℝ → ℝ}
    (hφ : Continuous φ) (hm : φ (-1) = 0) (hp : φ 1 = 0) :
    Continuous (edgeBump s g₀ b₀ φ) := by
  classical
  refine continuous_of_comp_edgeSeg fun g b => ?_
  by_cases h : g = g₀ ∧ b = b₀
  · have heq : edgeBump s g₀ b₀ φ ∘ edgeSeg s g b = fun u : Seg => φ u.1 := by
      funext u
      rcases edgeSeg_cases u with hu | hu | hu
      · simp [edgeSeg, hu, edgeCurve_neg_one, edgeBump, hm]
      · simp [edgeSeg, hu, edgeCurve_one, edgeBump, hp]
      · rw [Function.comp_apply, edgeSeg, edgeCurve_interior s g b hu]
        simp [edgeBump, h]
    rw [heq]; exact hφ.comp continuous_subtype_val
  · have heq : edgeBump s g₀ b₀ φ ∘ edgeSeg s g b = fun _ : Seg => (0 : ℝ) := by
      funext u
      rcases edgeSeg_cases u with hu | hu | hu
      · simp [edgeSeg, hu, edgeCurve_neg_one, edgeBump]
      · simp [edgeSeg, hu, edgeCurve_one, edgeBump]
      · rw [Function.comp_apply, edgeSeg, edgeCurve_interior s g b hu]
        simp [edgeBump, h]
    rw [heq]; exact continuous_const

private lemma t2_of_real_sep {X : Type*} [TopologicalSpace X] {x y : X} (f : X → ℝ)
    (hf : Continuous f) (hxy : f x ≠ f y) :
    ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ x ∈ U ∧ y ∈ V ∧ Disjoint U V := by
  obtain ⟨U, V, hU, hV, hx, hy, hd⟩ := t2_separation hxy
  exact ⟨f ⁻¹' U, f ⁻¹' V, hU.preimage hf, hV.preimage hf, hx, hy, hd.preimage f⟩

instance cayleyT2Space (s : Fin 2 → M) : T2Space (CayleyGraph M s) := by
  classical
  refine ⟨fun x y hxy => ?_⟩
  cases x with
  | vert g₁ =>
    cases y with
    | vert g₂ =>
      have hg : g₁ ≠ g₂ := fun h => hxy (congrArg CayleyGraph.vert h)
      refine t2_of_real_sep (starFun s g₁) (continuous_starFun s g₁) ?_
      simp [starFun, hg.symm]
    | edge g₂ b₂ t₂ =>
      refine t2_of_real_sep (starFun s g₁) (continuous_starFun s g₁) ?_
      have hp := starFun_edge_pos s g₁ g₂ b₂ t₂
      have hz : starFun s g₁ (CayleyGraph.vert g₁) = 0 := by simp [starFun]
      rw [hz]; exact ne_of_lt hp
  | edge g₁ b₁ t₁ =>
    cases y with
    | vert g₂ =>
      refine t2_of_real_sep (starFun s g₂) (continuous_starFun s g₂) ?_
      have hp := starFun_edge_pos s g₂ g₁ b₁ t₁
      have hz : starFun s g₂ (CayleyGraph.vert g₂) = 0 := by simp [starFun]
      rw [hz]; exact ne_of_gt hp
    | edge g₂ b₂ t₂ =>
      by_cases hgb : g₁ = g₂ ∧ b₁ = b₂
      · rcases hgb with ⟨rfl, rfl⟩
        have ht : t₁.1 ≠ t₂.1 := fun h => hxy (congrArg (CayleyGraph.edge g₁ b₁) (Subtype.ext h))
        let φ : ℝ → ℝ := fun r => (1 - r ^ 2) * (r - t₂.1)
        have hφ : Continuous φ :=
          (continuous_const.sub (continuous_pow 2)).mul (continuous_id.sub continuous_const)
        refine t2_of_real_sep (edgeBump s g₁ b₁ φ)
          (continuous_edgeBump s g₁ b₁ hφ (by simp [φ]) (by simp [φ])) ?_
        simp only [edgeBump, and_self, if_true, φ, sub_self, mul_zero]
        refine mul_ne_zero ?_ (sub_ne_zero.mpr ht)
        have hsq : t₁.1 ^ 2 < 1 := by nlinarith [t₁.2.1, t₁.2.2]
        linarith
      · let φ : ℝ → ℝ := fun r => 1 - r ^ 2
        have hφ : Continuous φ := continuous_const.sub (continuous_pow 2)
        refine t2_of_real_sep (edgeBump s g₁ b₁ φ)
          (continuous_edgeBump s g₁ b₁ hφ (by simp [φ]) (by simp [φ])) ?_
        have hne : ¬ (g₂ = g₁ ∧ b₂ = b₁) := fun ⟨h1, h2⟩ => hgb ⟨h1.symm, h2.symm⟩
        simp only [edgeBump, and_self, if_true, hne, if_false, φ]
        have hsq : t₁.1 ^ 2 < 1 := by nlinarith [t₁.2.1, t₁.2.2]
        linarith

/-- Cell index types of `CayleyGraph M s`: `M` in degree `0`, `M x Fin 2` in degree `1`, empty
in degrees `>= 2`. -/
abbrev cayleyCell (M : Type) : ℕ → Type
  | 0 => M
  | 1 => M × Fin 2
  | _ + 2 => PEmpty

private lemma mem_ball_fin1_iff (v : Fin 1 → ℝ) :
    v ∈ Metric.ball (0 : Fin 1 → ℝ) 1 ↔ -1 < v 0 ∧ v 0 < 1 := by
  rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff zero_lt_one]
  simp only [Fin.forall_fin_one, Real.norm_eq_abs, abs_lt]

private lemma mem_closedBall_fin1_iff (v : Fin 1 → ℝ) :
    v ∈ Metric.closedBall (0 : Fin 1 → ℝ) 1 ↔ -1 ≤ v 0 ∧ v 0 ≤ 1 := by
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
  simp only [Fin.forall_fin_one, Real.norm_eq_abs, abs_le]

private lemma mem_sphere_fin1_iff (v : Fin 1 → ℝ) :
    v ∈ Metric.sphere (0 : Fin 1 → ℝ) 1 ↔ v 0 = -1 ∨ v 0 = 1 := by
  rw [Metric.mem_sphere, dist_zero_right]
  have hn : ‖v‖ = |v 0| := by
    simp [Pi.norm_def, Finset.univ_unique, Fin.default_eq_zero, Real.norm_eq_abs]
  rw [hn, abs_eq zero_le_one]
  exact or_comm

/-- Characteristic `PartialEquiv` of each cell of `CayleyGraph M s`. -/
abbrev cayleyMap (s : Fin 2 → M) : (n : ℕ) → cayleyCell M n →
    PartialEquiv (Fin n → ℝ) (CayleyGraph M s)
  | 0, g =>
    { toFun := fun _ => CayleyGraph.vert g
      invFun := fun _ => Fin.elim0
      source := Metric.ball 0 1
      target := {CayleyGraph.vert g}
      map_source' := fun _ _ => Set.mem_singleton _
      map_target' := fun _ _ => by rw [Metric.mem_ball, Subsingleton.elim Fin.elim0 0, dist_self]; exact zero_lt_one
      left_inv' := fun v _ => funext fun j => Fin.elim0 j
      right_inv' := fun _ hx => hx.symm }
  | 1, (g, b) =>
    { toFun := fun v => edgeCurve s g b (v 0)
      invFun := fun x =>
        match x with
        | CayleyGraph.edge _ _ t => fun _ => t.1
        | CayleyGraph.vert _ => 0
      source := Metric.ball 0 1
      target := Set.range (CayleyGraph.edge g b)
      map_source' := fun v hv => by
        have hr := (mem_ball_fin1_iff v).mp hv
        exact ⟨⟨v 0, hr⟩, (edgeCurve_interior s g b hr).symm⟩
      map_target' := fun _ ⟨t, ht⟩ => by
        subst ht; exact (mem_ball_fin1_iff _).mpr t.2
      left_inv' := fun v hv => by
        have hr := (mem_ball_fin1_iff v).mp hv
        funext j; rw [Fin.eq_zero j, edgeCurve_interior s g b hr]
      right_inv' := fun _ ⟨t, ht⟩ => by
        subst ht; exact edgeCurve_interior s g b t.2 }
  | _ + 2, e => PEmpty.elim e

private lemma isOpen_edge_image (s : Fin 2 → M) (g : M) (b : Fin 2) {V : Set ℝ} (hV : IsOpen V) :
    IsOpen {x : CayleyGraph M s | ∃ t : {r : ℝ // -1 < r ∧ r < 1},
      t.1 ∈ V ∧ x = CayleyGraph.edge g b t} := by
  classical
  intro g' b'
  by_cases h : g' = g ∧ b' = b
  · rcases h with ⟨rfl, rfl⟩
    have hpre : edgeSeg s g' b' ⁻¹'
        {x | ∃ t : {r : ℝ // -1 < r ∧ r < 1}, t.1 ∈ V ∧ x = CayleyGraph.edge g' b' t} =
        (Subtype.val : Seg → ℝ) ⁻¹' (V ∩ Set.Ioo (-1 : ℝ) 1) := by
      ext u
      rcases edgeSeg_cases u with hu | hu | hu
      · simp [edgeSeg, hu, edgeCurve_neg_one]
      · simp [edgeSeg, hu, edgeCurve_one]
      · simp only [Set.mem_preimage, Set.mem_ofPred, edgeSeg, edgeCurve_interior s g' b' hu,
          CayleyGraph.edge.injEq, true_and, Set.mem_inter_iff, Set.mem_Ioo, hu, and_true]
        exact ⟨fun ⟨t, ht, he⟩ => (congrArg Subtype.val he).symm ▸ ht, fun hv => ⟨⟨u.1, hu⟩, hv, rfl⟩⟩
    rw [hpre]
    exact (hV.inter isOpen_Ioo).preimage continuous_subtype_val
  · have hpre : edgeSeg s g' b' ⁻¹'
        {x | ∃ t : {r : ℝ // -1 < r ∧ r < 1}, t.1 ∈ V ∧ x = CayleyGraph.edge g b t} = ∅ := by
      ext u
      rcases edgeSeg_cases u with hu | hu | hu
      · simp [edgeSeg, hu, edgeCurve_neg_one]
      · simp [edgeSeg, hu, edgeCurve_one]
      · simp only [Set.mem_preimage, Set.mem_ofPred, edgeSeg, edgeCurve_interior s g' b' hu,
          CayleyGraph.edge.injEq, Set.mem_empty_iff_false, iff_false, not_exists]
        rintro t ⟨_, h1, h2, _⟩
        exact h ⟨h1, h2⟩
    rw [hpre]; exact isOpen_empty

/-- Genuine Whitehead `CWComplex` structure on `CayleyGraph M s`. -/
instance cayleyCWComplex (s : Fin 2 → M) : CWComplex (Set.univ : Set (CayleyGraph M s)) where
  cell := cayleyCell M
  map := cayleyMap s
  source_eq n i := by
    cases n with
    | zero => rfl
    | succ m => cases m with | zero => rfl | succ _ => exact PEmpty.elim i
  continuousOn n i := by
    cases n with
    | zero => exact continuousOn_const
    | succ m =>
      cases m with
      | zero =>
        rcases i with ⟨g, b⟩
        let toSeg : Metric.closedBall (0 : Fin 1 → ℝ) 1 → Seg := fun v =>
          ⟨v.1 0, (mem_closedBall_fin1_iff v.1).mp v.2⟩
        have hto : Continuous toSeg :=
          Continuous.subtype_mk ((continuous_apply 0).comp continuous_subtype_val) _
        rw [continuousOn_iff_continuous_domRestrict]
        exact (continuous_edgeSeg s g b).comp hto
      | succ _ => exact PEmpty.elim i
  continuousOn_symm n i := by
    cases n with
    | zero => exact continuousOn_const
    | succ m =>
      cases m with
      | zero =>
        rcases i with ⟨g, b⟩
        have htOpen : IsOpen (cayleyMap s 1 (g, b)).target := by
          have heq : (cayleyMap s 1 (g, b)).target =
              {x | ∃ t : {r : ℝ // -1 < r ∧ r < 1},
                t.1 ∈ (Set.univ : Set ℝ) ∧ x = CayleyGraph.edge g b t} := by
            ext x; simp [eq_comm]
          rw [heq]; exact isOpen_edge_image s g b isOpen_univ
        refine htOpen.continuousOn_iff.mpr fun x ⟨t, ht⟩ => continuousAt_pi.mpr fun j => ?_
        refine Metric.tendsto_nhds.mpr fun ε hε => ?_
        let U : Set (CayleyGraph M s) :=
          {y | ∃ u : {r : ℝ // -1 < r ∧ r < 1},
            u.1 ∈ Metric.ball t.1 ε ∧ y = CayleyGraph.edge g b u}
        have hUo : IsOpen U := isOpen_edge_image s g b Metric.isOpen_ball
        have hxU : x ∈ U := ⟨t, Metric.mem_ball_self hε, ht.symm⟩
        refine Filter.mem_of_superset (hUo.mem_nhds hxU) ?_
        rintro _ ⟨u, hu, rfl⟩
        subst ht
        exact hu
      | succ _ => exact PEmpty.elim i
  pairwiseDisjoint' := by
    rintro ⟨n₁, i₁⟩ _ ⟨n₂, i₂⟩ _ hne
    refine Set.disjoint_left.mpr fun x hx₁ hx₂ => hne ?_
    match n₁, i₁, n₂, i₂ with
    | 0, g₁, 0, g₂ =>
      rcases hx₁ with ⟨_, _, h₁⟩; rcases hx₂ with ⟨_, _, h₂⟩
      cases h₁.trans h₂.symm; rfl
    | 0, _, 1, (g₂, b₂) =>
      rcases hx₁ with ⟨_, _, h₁⟩; rcases hx₂ with ⟨v₂, hv₂, h₂⟩
      rw [cayleyMap] at h₂
      dsimp only at h₁ h₂
      rw [edgeCurve_interior s g₂ b₂ ((mem_ball_fin1_iff v₂).mp hv₂)] at h₂
      cases h₁.trans h₂.symm
    | 1, (g₁, b₁), 0, _ =>
      rcases hx₁ with ⟨v₁, hv₁, h₁⟩; rcases hx₂ with ⟨_, _, h₂⟩
      dsimp only [cayleyMap] at h₁ h₂
      rw [edgeCurve_interior s g₁ b₁ ((mem_ball_fin1_iff v₁).mp hv₁)] at h₁
      cases h₁.trans h₂.symm
    | 1, (g₁, b₁), 1, (g₂, b₂) =>
      rcases hx₁ with ⟨v₁, hv₁, h₁⟩; rcases hx₂ with ⟨v₂, hv₂, h₂⟩
      dsimp only [cayleyMap] at h₁ h₂
      rw [edgeCurve_interior s g₁ b₁ ((mem_ball_fin1_iff v₁).mp hv₁)] at h₁
      rw [edgeCurve_interior s g₂ b₂ ((mem_ball_fin1_iff v₂).mp hv₂)] at h₂
      injection h₁.trans h₂.symm with hg hb _
      subst hg; subst hb; rfl
    | _ + 2, e, _, _ => exact PEmpty.elim e
    | _, _, _ + 2, e => exact PEmpty.elim e
  mapsTo' n i := by
    classical
    cases n with
    | zero =>
      refine ⟨fun _ => ∅, fun v hv => ?_⟩
      rw [Metric.mem_sphere, Subsingleton.elim v 0, dist_self] at hv; norm_num at hv
    | succ m =>
      cases m with
      | zero =>
        rcases i with ⟨g, b⟩
        refine ⟨fun k =>
          match k with
          | 0 => {g, g * s b}
          | _ + 1 => ∅, fun v hv => ?_⟩
        rcases (mem_sphere_fin1_iff v).mp hv with h0 | h0
        · refine Set.mem_iUnion₂.mpr ⟨0, Nat.zero_lt_one, Set.mem_iUnion₂.mpr
            ⟨g, Finset.mem_insert_self g _, ⟨0, Metric.mem_closedBall_self zero_le_one, ?_⟩⟩⟩
          dsimp only [cayleyMap]; rw [h0, edgeCurve_neg_one]
        · refine Set.mem_iUnion₂.mpr ⟨0, Nat.zero_lt_one, Set.mem_iUnion₂.mpr
            ⟨g * s b, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), ⟨0, Metric.mem_closedBall_self zero_le_one, ?_⟩⟩⟩
          dsimp only [cayleyMap]; rw [h0, edgeCurve_one]
      | succ _ => exact PEmpty.elim i
  closed' A _ hA := by
    rw [isClosed_cayley_iff]
    intro g b
    have h1 : IsClosed (A ∩ cayleyMap s 1 (g, b) '' Metric.closedBall 0 1) := hA 1 (g, b)
    have hpre : edgeSeg s g b ⁻¹' A =
        edgeSeg s g b ⁻¹' (A ∩ cayleyMap s 1 (g, b) '' Metric.closedBall 0 1) := by
      ext u
      refine ⟨fun hu => ⟨hu, ⟨fun _ => u.1, (mem_closedBall_fin1_iff _).mpr u.2, rfl⟩⟩,
        fun hu => hu.1⟩
    rw [hpre]
    exact h1.preimage (continuous_edgeSeg s g b)
  union' := by
    refine Set.eq_univ_of_forall fun x => ?_
    cases x with
    | vert g =>
      exact Set.mem_iUnion.mpr ⟨0, Set.mem_iUnion.mpr
        ⟨g, ⟨0, Metric.mem_closedBall_self zero_le_one, rfl⟩⟩⟩
    | edge g b t =>
      refine Set.mem_iUnion.mpr ⟨1, Set.mem_iUnion.mpr
        ⟨(g, b), ⟨fun _ => t.1, (mem_closedBall_fin1_iff _).mpr ⟨t.2.1.le, t.2.2.le⟩, ?_⟩⟩⟩
      exact edgeCurve_interior s g b t.2

/-- Left multiplication action of `M` on `CayleyGraph M s`. -/
instance cayleyMulAction (s : Fin 2 → M) : MulAction M (CayleyGraph M s) where
  smul k x :=
    match x with
    | CayleyGraph.vert g => CayleyGraph.vert (k * g)
    | CayleyGraph.edge g b t => CayleyGraph.edge (k * g) b t
  one_smul x := by
    cases x with
    | vert g => exact congrArg CayleyGraph.vert (one_mul g)
    | edge g b t => exact congrArg (fun h => CayleyGraph.edge h b t) (one_mul g)
  mul_smul k₁ k₂ x := by
    cases x with
    | vert g => exact congrArg CayleyGraph.vert (mul_assoc k₁ k₂ g)
    | edge g b t => exact congrArg (fun h => CayleyGraph.edge h b t) (mul_assoc k₁ k₂ g)

private lemma smul_edgeCurve (s : Fin 2 → M) (k g : M) (b : Fin 2) (r : ℝ) :
    k • edgeCurve s g b r = edgeCurve s (k * g) b r := by
  by_cases h : -1 < r ∧ r < 1
  · simp [edgeCurve, h, HSMul.hSMul, SMul.smul]
  · by_cases h2 : r ≤ -1
    · simp [edgeCurve, h, h2, HSMul.hSMul, SMul.smul]
    · simp [edgeCurve, h, h2, HSMul.hSMul, SMul.smul, mul_assoc]

private lemma continuous_const_smul_cayley (s : Fin 2 → M) (k : M) :
    Continuous fun x : CayleyGraph M s => k • x := by
  refine continuous_of_comp_edgeSeg fun g b => ?_
  have heq : (fun x : CayleyGraph M s => k • x) ∘ edgeSeg s g b = edgeSeg s (k * g) b :=
    funext fun u => smul_edgeCurve s k g b u.1
  rw [heq]; exact continuous_edgeSeg s (k * g) b

/-- Left action of `M` on the `n`-cells of `CayleyGraph M s`. -/
abbrev cayleyCellAction (M : Type) [Group M] (n : ℕ) : MulAction M (cayleyCell M n) :=
  match n with
  | 0 =>
    { smul := fun k g => k * g
      one_smul := one_mul
      mul_smul := mul_assoc }
  | 1 =>
    { smul := fun k p => (k * p.1, p.2)
      one_smul := fun p => Prod.ext (one_mul p.1) rfl
      mul_smul := fun k₁ k₂ p => Prod.ext (mul_assoc k₁ k₂ p.1) rfl }
  | _ + 2 =>
    { smul := fun _ e => PEmpty.elim e
      one_smul := fun e => PEmpty.elim e
      mul_smul := fun _ _ e => PEmpty.elim e }

/-- Open star neighborhood `{x | starFun s g0 x < 1}` of `vert g0`. -/
def openStar (s : Fin 2 → M) (g₀ : M) : Set (CayleyGraph M s) :=
  starFun s g₀ ⁻¹' Set.Iio 1

private lemma isOpen_openStar (s : Fin 2 → M) (g₀ : M) : IsOpen (openStar s g₀) :=
  isOpen_Iio.preimage (continuous_starFun s g₀)

private lemma mem_openStar_iff (s : Fin 2 → M) (g₀ : M) (x : CayleyGraph M s) :
    x ∈ openStar s g₀ ↔
      match x with
      | CayleyGraph.vert g => g = g₀
      | CayleyGraph.edge g b _ => g = g₀ ∨ g * s b = g₀ := by
  classical
  cases x with
  | vert g =>
    simp only [openStar, Set.mem_preimage, Set.mem_Iio, starFun]
    by_cases h : g = g₀ <;> simp [h]
  | edge g b t =>
    simp only [openStar, Set.mem_preimage, Set.mem_Iio, starFun, min_lt_iff]
    constructor
    · rintro (h | h)
      · by_cases hg : g = g₀
        · exact Or.inl hg
        · rw [if_neg hg] at h; exact absurd h (lt_irrefl 1)
      · by_cases hg : g * s b = g₀
        · exact Or.inr hg
        · rw [if_neg hg] at h; exact absurd h (lt_irrefl 1)
    · rintro (hg | hg)
      · left; rw [if_pos hg]; linarith [t.2.2]
      · right; rw [if_pos hg]; linarith [t.2.1]

private lemma exists_mem_openStar (s : Fin 2 → M) (x : CayleyGraph M s) :
    ∃ g₀ : M, x ∈ openStar s g₀ := by
  cases x with
  | vert g => exact ⟨g, (mem_openStar_iff s g _).mpr rfl⟩
  | edge g _ _ => exact ⟨g, (mem_openStar_iff s g _).mpr (Or.inl rfl)⟩

private lemma finite_openStar_trans (s : Fin 2 → M) (g₁ g₂ : M) :
    {k : M | ∃ z ∈ openStar s g₁, k • z ∈ openStar s g₂}.Finite := by
  classical
  let F : Finset M :=
    {g₂ * g₁⁻¹,
     g₂ * (s 0)⁻¹ * g₁⁻¹, g₂ * (s 1)⁻¹ * g₁⁻¹,
     g₂ * s 0 * g₁⁻¹, g₂ * s 1 * g₁⁻¹,
     g₂ * (s 0)⁻¹ * s 0 * g₁⁻¹, g₂ * (s 1)⁻¹ * s 1 * g₁⁻¹}
  refine F.finite_toSet.subset fun k ⟨z, hz₁, hz₂⟩ => ?_
  rw [mem_openStar_iff] at hz₁ hz₂
  cases z with
  | vert g =>
    subst hz₁
    have hk : k = g₂ * g⁻¹ := eq_mul_inv_of_mul_eq hz₂
    simp [F, hk]
  | edge g b _ =>
    fin_cases b
    · rcases hz₁ with rfl | h1 <;> rcases hz₂ with h2 | h2
      · have hk : k = g₂ * g⁻¹ := eq_mul_inv_of_mul_eq h2; simp [F, hk]
      · have hk : k = g₂ * (s 0)⁻¹ * g⁻¹ :=
          eq_mul_inv_of_mul_eq (eq_mul_inv_of_mul_eq (by simpa [mul_assoc] using h2))
        simp [F, hk]
      · subst h1
        have hk : k = g₂ * s 0 * (g * s 0)⁻¹ := by rw [← h2]; group
        simp [F, hk]
      · subst h1
        have hk : k = g₂ * (g * s 0)⁻¹ := by
          have : k * g = g₂ * (s 0)⁻¹ := eq_mul_inv_of_mul_eq (by simpa [mul_assoc] using h2)
          rw [mul_inv_rev, ← mul_assoc, ← this]; group
        simp [F, hk]
    · rcases hz₁ with rfl | h1 <;> rcases hz₂ with h2 | h2
      · have hk : k = g₂ * g⁻¹ := eq_mul_inv_of_mul_eq h2; simp [F, hk]
      · have hk : k = g₂ * (s 1)⁻¹ * g⁻¹ :=
          eq_mul_inv_of_mul_eq (eq_mul_inv_of_mul_eq (by simpa [mul_assoc] using h2))
        simp [F, hk]
      · subst h1
        have hk : k = g₂ * s 1 * (g * s 1)⁻¹ := by rw [← h2]; group
        simp [F, hk]
      · subst h1
        have hk : k = g₂ * (g * s 1)⁻¹ := by
          have : k * g = g₂ * (s 1)⁻¹ := eq_mul_inv_of_mul_eq (by simpa [mul_assoc] using h2)
          rw [mul_inv_rev, ← mul_assoc, ← this]; group
        simp [F, hk]

private lemma cayley_locallyFinite (s : Fin 2 → M) :
    IsLocallyFiniteCW (CayleyGraph M s) := by
  classical
  intro x
  obtain ⟨g₀, hx⟩ := exists_mem_openStar s x
  refine ⟨openStar s g₀, (isOpen_openStar s g₀).mem_nhds hx, ?_⟩
  let F : Finset (Σ n : ℕ, cayleyCell M n) :=
    {⟨0, g₀⟩,
     ⟨1, (g₀, 0)⟩, ⟨1, (g₀, 1)⟩,
     ⟨1, (g₀ * (s 0)⁻¹, 0)⟩, ⟨1, (g₀ * (s 1)⁻¹, 1)⟩}
  refine F.finite_toSet.subset ?_
  rintro ⟨n, i⟩ ⟨y, hyU, hyC⟩
  cases n with
  | zero =>
    rcases hyC with ⟨_, _, rfl⟩
    have hi : i = g₀ := (mem_openStar_iff s g₀ (CayleyGraph.vert i)).mp hyU
    subst hi; simp [F]
  | succ m =>
    cases m with
    | zero =>
      rcases i with ⟨g, b⟩
      rcases hyC with ⟨v, hv, rfl⟩
      let u : Seg := ⟨v 0, (mem_closedBall_fin1_iff v).mp hv⟩
      have hg : g = g₀ ∨ g * s b = g₀ := by
        rcases edgeSeg_cases u with hu | hu | hu
        · change edgeCurve s g b u.1 ∈ openStar s g₀ at hyU
          rw [hu, edgeCurve_neg_one, mem_openStar_iff] at hyU
          exact Or.inl hyU
        · change edgeCurve s g b u.1 ∈ openStar s g₀ at hyU
          rw [hu, edgeCurve_one, mem_openStar_iff] at hyU
          exact Or.inr hyU
        · change edgeCurve s g b u.1 ∈ openStar s g₀ at hyU
          rw [edgeCurve_interior s g b hu, mem_openStar_iff] at hyU
          exact hyU
      fin_cases b
      · rcases hg with rfl | hg
        · simp [F]
        · have : g = g₀ * (s 0)⁻¹ := eq_mul_inv_of_mul_eq hg
          subst this; simp [F]
      · rcases hg with rfl | hg
        · simp [F]
        · have : g = g₀ * (s 1)⁻¹ := eq_mul_inv_of_mul_eq hg
          subst this; simp [F]
    | succ _ => exact PEmpty.elim i

private lemma cayley_properSMul [TopologicalSpace M] [DiscreteTopology M] (s : Fin 2 → M) :
    ProperSMul M (CayleyGraph M s) := by
  refine ⟨isProperMap_iff_ultrafilter.mpr ⟨?_, fun ℱ p hp => ?_⟩⟩
  · have hcs : Continuous fun gx : M × CayleyGraph M s => gx.1 • gx.2 :=
      continuous_prod_of_discrete_left.mpr (continuous_const_smul_cayley s)
    exact hcs.prodMk continuous_snd
  · rcases p with ⟨y, x⟩
    obtain ⟨gx, hx⟩ := exists_mem_openStar s x
    obtain ⟨gy, hy⟩ := exists_mem_openStar s y
    have hprod : openStar s gy ×ˢ openStar s gx ∈ nhds (y, x) :=
      ((isOpen_openStar s gy).prod (isOpen_openStar s gx)).mem_nhds ⟨hy, hx⟩
    have hmem : (fun p : M × CayleyGraph M s => (p.1 • p.2, p.2)) ⁻¹'
        (openStar s gy ×ˢ openStar s gx) ∈ ℱ := hp hprod
    let S : Set M := {k : M | ∃ z ∈ openStar s gx, k • z ∈ openStar s gy}
    have hSfin : S.Finite := finite_openStar_trans s gx gy
    have hSmem : Prod.fst ⁻¹' S ∈ (ℱ : Filter (M × CayleyGraph M s)) :=
      Filter.mem_of_superset hmem fun ⟨k, z⟩ ⟨hkz, hz⟩ => ⟨z, hz, hkz⟩
    have hSmap : S ∈ (ℱ.map Prod.fst : Filter M) := hSmem
    obtain ⟨k₀, _, hk₀⟩ : ∃ k₀ ∈ S, {k₀} ∈ (ℱ.map Prod.fst : Filter M) := by
      by_contra hno
      push Not at hno
      have hnot : ∀ k ∈ S, {k}ᶜ ∈ (ℱ.map Prod.fst : Filter M) := fun k hk =>
        (Ultrafilter.mem_or_compl_mem (ℱ.map Prod.fst) {k}).resolve_left (hno k hk)
      have hinter : (⋂ k ∈ S, ({k}ᶜ : Set M)) ∈ (ℱ.map Prod.fst : Filter M) :=
        (Filter.biInter_mem hSfin).mpr hnot
      have hemp : (∅ : Set M) ∈ (ℱ.map Prod.fst : Filter M) := by
        refine Filter.mem_of_superset (Filter.inter_mem hSmap hinter) ?_
        rintro k ⟨hkS, hkI⟩
        exact (Set.mem_iInter₂.mp hkI k hkS) rfl
      exact absurd hemp (Filter.empty_notMem _)
    have hfst : (ℱ.map Prod.fst : Filter M) ≤ nhds k₀ := by
      rw [nhds_discrete, Filter.le_pure_iff]; exact hk₀
    have hsnd : (ℱ.map Prod.snd : Filter (CayleyGraph M s)) ≤ nhds x :=
      (Filter.map_mono hp).trans (continuous_snd.tendsto (y, x))
    have hlim : (ℱ : Filter (M × CayleyGraph M s)) ≤ nhds (k₀, x) := by
      rw [nhds_prod_eq, Filter.le_prod]; exact ⟨hfst, hsnd⟩
    have hcont : Continuous (fun q : M × CayleyGraph M s => (q.1 • q.2, q.2)) :=
      (continuous_prod_of_discrete_left.mpr (continuous_const_smul_cayley s)).prodMk continuous_snd
    have hmap2 : (ℱ.map (fun q : M × CayleyGraph M s => (q.1 • q.2, q.2)) : Filter _) ≤
        nhds (k₀ • x, x) :=
      (Filter.map_mono hlim).trans (hcont.tendsto (k₀, x))
    have heq : (k₀ • x, x) = (y, x) := tendsto_nhds_unique hmap2 hp
    exact ⟨(k₀, x), heq, hlim⟩

/-- The finite, free, proper, locally finite `M`-CW structure on `CayleyGraph M s`. -/
def cayleyGCW [TopologicalSpace M] [DiscreteTopology M] (s : Fin 2 → M) :
    FiniteFreeProperGCW M (CayleyGraph M s) where
  cellAction := cayleyCellAction M
  map_smul k n i v _ := by
    cases n with
    | zero =>
      change CayleyGraph.vert (k * i) = CayleyGraph.vert (k * i)
      rfl
    | succ m =>
      cases m with
      | zero =>
        rcases i with ⟨g, b⟩
        exact (smul_edgeCurve s k g b (v 0)).symm
      | succ _ => exact PEmpty.elim i
  free k x hkx := by
    cases x with
    | vert g =>
      injection hkx with h
      exact mul_right_cancel (h.trans (one_mul g).symm)
    | edge g _ _ =>
      injection hkx with h
      exact mul_right_cancel (h.trans (one_mul g).symm)
  proper := cayley_properSMul s
  finite_orbits := by
    let s0 := @MulAction.orbitRel M (cayleyCell M 0) _ (cayleyCellAction M 0)
    let s1 := @MulAction.orbitRel M (cayleyCell M 1) _ (cayleyCellAction M 1)
    let f : Fin 3 → Σ n : ℕ, @MulAction.orbitRel.Quotient M _ _ (cayleyCellAction M n)
      | 0 => ⟨0, Quotient.mk s0 (1 : M)⟩
      | 1 => ⟨1, Quotient.mk s1 ((1 : M), 0)⟩
      | 2 => ⟨1, Quotient.mk s1 ((1 : M), 1)⟩
    refine Finite.of_surjective f ?_
    rintro ⟨n, q⟩
    cases n with
    | zero =>
      refine Quotient.inductionOn' q fun g => ⟨0, Sigma.ext rfl (heq_of_eq ?_)⟩
      exact @Quotient.sound _ s0 (1 : M) g ⟨g⁻¹, inv_mul_cancel g⟩
    | succ m =>
      cases m with
      | zero =>
        refine Quotient.inductionOn' q fun ⟨g, b⟩ => ?_
        fin_cases b
        · refine ⟨1, Sigma.ext rfl (heq_of_eq ?_)⟩
          exact @Quotient.sound _ s1 ((1 : M), 0) (g, 0) ⟨g⁻¹, Prod.ext (show g⁻¹ * g = 1 from inv_mul_cancel g) rfl⟩
        · refine ⟨2, Sigma.ext rfl (heq_of_eq ?_)⟩
          exact @Quotient.sound _ s1 ((1 : M), 1) (g, 1) ⟨g⁻¹, Prod.ext (show g⁻¹ * g = 1 from inv_mul_cancel g) rfl⟩
      | succ _ => exact Quotient.inductionOn' q fun e => PEmpty.elim e
  locallyFinite := cayley_locallyFinite s

/-- Cellular boundary operators of `CayleyGraph M s`: `d_0(g, b) = g * s b - g`, and `d_n = 0` for
`n >= 1`. -/
def cayleyBoundary (s : Fin 2 → M) :
    (n : ℕ) → CellularChain (CayleyGraph M s) (n + 1) →ₗ[ℤ] CellularChain (CayleyGraph M s) n
  | 0 =>
    Finsupp.linearCombination ℤ fun p : M × Fin 2 =>
      Finsupp.single (p.1 * s p.2) (1 : ℤ) - Finsupp.single p.1 (1 : ℤ)
  | _ + 1 => 0

private lemma stdSimplex_fin1_val (t : stdSimplex ℝ (Fin 1)) : t.1 0 = 1 := by
  have h := t.2.2
  simpa [Finset.univ_unique, Fin.default_eq_zero] using h

private lemma singBoundary_zero_cellFundChain (s : Fin 2 → M) (p : M × Fin 2) :
    singBoundary (CayleyGraph M s) 0 (cellFundChain (CayleyGraph M s) 1 p) =
      cellChainMap (CayleyGraph M s) 0 (cayleyBoundary s 0 (Finsupp.single p 1)) := by
  rcases p with ⟨g, b⟩
  have hfund1 : cellFundChain (CayleyGraph M s) 1 (g, b) =
      Finsupp.single (cellSimplex (CayleyGraph M s) 1 (g, b) 1) 1 := by
    simp [cellFundChain, Finset.univ_unique]
  have hfund0 : ∀ x : M, cellFundChain (CayleyGraph M s) 0 x =
      Finsupp.single (cellSimplex (CayleyGraph M s) 0 x 1) 1 := fun x => by
    simp [cellFundChain, Finset.univ_unique]
  have hlhs : singBoundary (CayleyGraph M s) 0 (cellFundChain (CayleyGraph M s) 1 (g, b)) =
      Finsupp.single ((cellSimplex (CayleyGraph M s) 1 (g, b) 1).comp (simplexFace 0)) 1 -
        Finsupp.single ((cellSimplex (CayleyGraph M s) 1 (g, b) 1).comp (simplexFace 1)) 1 := by
    rw [hfund1, singBoundary, Finsupp.linearCombination_single, one_smul, Fin.sum_univ_two]
    simp [sub_eq_add_neg]
  have hrhs : cellChainMap (CayleyGraph M s) 0 (cayleyBoundary s 0 (Finsupp.single (g, b) 1)) =
      Finsupp.single (cellSimplex (CayleyGraph M s) 0 (g * s b) 1) 1 -
        Finsupp.single (cellSimplex (CayleyGraph M s) 0 g 1) 1 := by
    have hb : cayleyBoundary s 0 (Finsupp.single ((g, b) : cayleyCell M 1) 1) =
        Finsupp.single (g * s b) 1 - Finsupp.single g 1 := by
      unfold cayleyBoundary
      exact (Finsupp.linearCombination_single _ _ _).trans (one_smul _ _)
    exact (congrArg (cellChainMap (CayleyGraph M s) 0) hb).trans
      ((map_sub (cellChainMap (CayleyGraph M s) 0) _ _).trans
        (congrArg₂ Sub.sub
          ((Finsupp.linearCombination_single _ _ _).trans ((one_smul _ _).trans (hfund0 _)))
          ((Finsupp.linearCombination_single _ _ _).trans ((one_smul _ _).trans (hfund0 _)))))
  have hf0 : (cellSimplex (CayleyGraph M s) 1 (g, b) 1).comp (simplexFace 0) =
      cellSimplex (CayleyGraph M s) 0 (g * s b) 1 := by
    ext t
    have ht : t.1 0 = 1 := stdSimplex_fin1_val t
    have hcp : cubePoint (1 : Equiv.Perm (Fin 1)) (simplexFace 0 t) 0 = 1 := by
      simp [cubePoint, cubeVertex, simplexFace, Fin.sum_univ_two, ht]
    change edgeCurve s g b (cubePoint (1 : Equiv.Perm (Fin 1)) (simplexFace 0 t) 0) =
      CayleyGraph.vert (g * s b)
    rw [hcp, edgeCurve_one]
  have hf1 : (cellSimplex (CayleyGraph M s) 1 (g, b) 1).comp (simplexFace 1) =
      cellSimplex (CayleyGraph M s) 0 g 1 := by
    ext t
    have ht : t.1 0 = 1 := stdSimplex_fin1_val t
    have h10 : @Fin.insertNth 1 (fun _ => ℝ) 1 0 t.1 0 = t.1 0 :=
      @Fin.insertNth_apply_succAbove 1 (fun _ => ℝ) 1 0 t.1 0
    have h11 : @Fin.insertNth 1 (fun _ => ℝ) 1 0 t.1 1 = 0 :=
      @Fin.insertNth_apply_same 1 (fun _ => ℝ) 1 0 t.1
    have hcp : cubePoint (1 : Equiv.Perm (Fin 1)) (simplexFace 1 t) 0 = -1 := by
      simp [cubePoint, cubeVertex, simplexFace, Fin.sum_univ_two, h10, ht]
    change edgeCurve s g b (cubePoint (1 : Equiv.Perm (Fin 1)) (simplexFace 1 t) 0) =
      CayleyGraph.vert g
    rw [hcp, edgeCurve_neg_one]
  rw [hlhs, hrhs, hf0, hf1]

/-- The induced `Z[M]`-cellular complex of `CayleyGraph M s`. -/
def cayleyComplex [TopologicalSpace M] [DiscreteTopology M] (s : Fin 2 → M) :
    CellularComplex (cayleyGCW s) where
  d := cayleyBoundary s
  d_equivariant n k c := by
    cases n with
    | zero =>
      refine Finsupp.induction_linear c (by simp) (fun _ _ h₁ h₂ => by simp [h₁, h₂]) fun p a => ?_
      rcases p with ⟨g, b⟩
      have hl : cellularChainRep (cayleyGCW s) 1 k (Finsupp.single (g, b) a) =
          Finsupp.single (k * g, b) a := Finsupp.mapDomain_single
      have hb1 : cayleyBoundary s 0 (Finsupp.single (k * g, b) a) =
          a • (Finsupp.single (k * g * s b) 1 - Finsupp.single (k * g) 1) :=
        Finsupp.linearCombination_single _ _ _
      have hb2 : cayleyBoundary s 0 (Finsupp.single (g, b) a) =
          a • (Finsupp.single (g * s b) 1 - Finsupp.single g 1) :=
        Finsupp.linearCombination_single _ _ _
      refine (congrArg (cayleyBoundary s 0) hl).trans (hb1.trans ?_)
      refine ((congrArg (cellularChainRep (cayleyGCW s) 0 k) hb2).trans ?_).symm
      rw [map_smul, map_sub]
      have hm1 : cellularChainRep (cayleyGCW s) 0 k (Finsupp.single (g * s b) 1) =
          Finsupp.single (k * (g * s b)) 1 := Finsupp.mapDomain_single
      have hm2 : cellularChainRep (cayleyGCW s) 0 k (Finsupp.single g 1) =
          Finsupp.single (k * g) 1 := Finsupp.mapDomain_single
      rw [hm1, hm2, mul_assoc]
    | succ _ => simp [cayleyBoundary]
  d_comp_d n c := by
    cases n <;> simp [cayleyBoundary]
  d_cellular n i := by
    cases n with
    | zero =>
      rw [singBoundary_zero_cellFundChain s i, sub_self]
      exact Submodule.zero_mem _
    | succ _ => exact PEmpty.elim i

end GeneralCayley

/-! ### Section 2: Transport of the `G / H`-CW structure to `OrbitQuotient H X` -/

/-- The free group `G = F_2` on two generators `0, 1`, endowed with the discrete topology. -/
abbrev F2 : Type := FreeGroup (Fin 2)

instance : TopologicalSpace F2 := ⊥
instance : DiscreteTopology F2 := ⟨rfl⟩

/-- Exponent-sum homomorphism `F_2 ->* Multiplicative Z` counting occurrences of generator `i`. -/
def expHom (i : Fin 2) : F2 →* Multiplicative ℤ :=
  FreeGroup.lift fun j => if j = i then Multiplicative.ofAdd 1 else 1

instance : Infinite F2 :=
  Infinite.of_injective (fun m : ℕ => (FreeGroup.of (0 : Fin 2)) ^ m) fun m₁ m₂ h => by
    have he := congrArg (fun g : F2 => Multiplicative.toAdd (expHom 0 g)) h
    simp [expHom] at he
    exact he

/-- The two free generators of `F_2`. -/
def genF : Fin 2 → F2 := FreeGroup.of

/-- Parity homomorphism `eps : F_2 ->* Multiplicative (ZMod 2)` sending generator `0` to `1` and
generator `1` to `0`. -/
def epsHom : F2 →* Multiplicative (ZMod 2) :=
  FreeGroup.lift fun j => if j = 0 then Multiplicative.ofAdd 1 else 1

/-- Index-2 normal subgroup `H = ker(eps)` of `F_2`, which contains generator `1`. -/
def subH : Subgroup F2 := epsHom.ker

instance : subH.Normal := epsHom.normal_ker
instance : subH.FiniteIndex :=
  let _ : Finite (Multiplicative (ZMod 2)) := Finite.of_equiv (ZMod 2) Multiplicative.ofAdd
  let _ : Finite epsHom.range := Subtype.finite
  Subgroup.finiteIndex_ker epsHom

private lemma gen1_mem_subH : FreeGroup.of (1 : Fin 2) ∈ subH := by
  change epsHom (FreeGroup.of 1) = 1
  simp [epsHom]

/-- Quotient group `Q = F_2 / H` and image generators `genQ b = mk (of b)`. -/
abbrev QGrp : Type := F2 ⧸ subH

def genQ : Fin 2 → QGrp := fun b => QuotientGroup.mk (genF b)

abbrev TreeX : Type := CayleyGraph F2 genF
abbrev GraphY : Type := CayleyGraph QGrp genQ
abbrev QuotX : Type := OrbitQuotient subH TreeX

private lemma quot_mul_of_mem {h : F2} (hh : h ∈ subH) (g : F2) :
    (QuotientGroup.mk (h * g) : QGrp) = QuotientGroup.mk g := by
  rw [QuotientGroup.eq]
  have h1 : (h * g)⁻¹ * g = g⁻¹ * h⁻¹ * g := by group
  rw [h1]
  exact (inferInstance : subH.Normal).conj_mem' _ (subH.inv_mem hh) g

/-- `(F_2 / H)`-equivariant homeomorphism between `X / H = OrbitQuotient subH TreeX` and
`CayleyGraph (F_2 / H) genQ`. -/
def quotHomeo : QuotX ≃ₜ GraphY where
  toFun z := Quotient.liftOn' z
    (fun x : TreeX =>
      match x with
      | CayleyGraph.vert g => CayleyGraph.vert (QuotientGroup.mk g)
      | CayleyGraph.edge g b t => CayleyGraph.edge (QuotientGroup.mk g) b t)
    (fun a b ⟨h, hh⟩ => by
      subst hh
      cases b with
      | vert g => exact congrArg CayleyGraph.vert (quot_mul_of_mem h.2 g)
      | edge g c t =>
        exact congrArg (fun q => CayleyGraph.edge q c t) (quot_mul_of_mem h.2 g))
  invFun y :=
    match y with
    | CayleyGraph.vert q =>
      Quotient.liftOn' q (fun g : F2 => orbitProj subH TreeX (CayleyGraph.vert g))
        (fun g₁ g₂ hrel => (@Quotient.sound TreeX (MulAction.orbitRel subH TreeX) _ _
          ⟨⟨g₂ * g₁⁻¹, by
              have h12 : g₁⁻¹ * g₂ ∈ subH := QuotientGroup.leftRel_apply.mp hrel
              have hc : g₂ * g₁⁻¹ = g₁ * (g₁⁻¹ * g₂) * g₁⁻¹ := by group
              rw [hc]; exact Subgroup.Normal.conj_mem inferInstance _ h12 g₁⟩,
            congrArg CayleyGraph.vert (inv_mul_cancel_right g₂ g₁)⟩).symm)
    | CayleyGraph.edge q b t =>
      Quotient.liftOn' q (fun g : F2 => orbitProj subH TreeX (CayleyGraph.edge g b t))
        (fun g₁ g₂ hrel => (@Quotient.sound TreeX (MulAction.orbitRel subH TreeX) _ _
          ⟨⟨g₂ * g₁⁻¹, by
              have h12 : g₁⁻¹ * g₂ ∈ subH := QuotientGroup.leftRel_apply.mp hrel
              have hc : g₂ * g₁⁻¹ = g₁ * (g₁⁻¹ * g₂) * g₁⁻¹ := by group
              rw [hc]; exact Subgroup.Normal.conj_mem inferInstance _ h12 g₁⟩,
            congrArg (fun k => CayleyGraph.edge k b t) (inv_mul_cancel_right g₂ g₁)⟩).symm)
  left_inv z := Quotient.inductionOn' z fun x => by cases x <;> rfl
  right_inv y := by
    cases y with
    | vert q => exact Quotient.inductionOn' q fun _ => rfl
    | edge q _ _ => exact Quotient.inductionOn' q fun _ => rfl
  continuous_toFun := by
    refine continuous_quot_lift _ (continuous_of_comp_edgeSeg fun g b => ?_)
    have heq : (fun x : TreeX =>
        match x with
        | CayleyGraph.vert g => CayleyGraph.vert (QuotientGroup.mk g : QGrp)
        | CayleyGraph.edge g b t => CayleyGraph.edge (QuotientGroup.mk g : QGrp) b t) ∘
        edgeSeg genF g b = edgeSeg genQ (QuotientGroup.mk g) b := by
      funext u
      rcases edgeSeg_cases u with hu | hu | hu
      · simp [edgeSeg, hu, edgeCurve_neg_one]
      · dsimp only [Function.comp_apply, edgeSeg]
        rw [hu, edgeCurve_one, edgeCurve_one]; rfl
      · simp [edgeSeg, edgeCurve_interior _ _ _ hu]
    rw [heq]; exact continuous_edgeSeg genQ (QuotientGroup.mk g) b
  continuous_invFun := by
    refine continuous_of_comp_edgeSeg fun q b => ?_
    refine Quotient.inductionOn' q fun g => ?_
    let invF : GraphY → QuotX := fun y =>
      match y with
      | CayleyGraph.vert q =>
        Quotient.liftOn' q (fun g : F2 => orbitProj subH TreeX (CayleyGraph.vert g))
          (fun g₁ g₂ hrel => (@Quotient.sound TreeX (MulAction.orbitRel subH TreeX) _ _
            ⟨⟨g₂ * g₁⁻¹, by
                have h12 : g₁⁻¹ * g₂ ∈ subH := QuotientGroup.leftRel_apply.mp hrel
                have hc : g₂ * g₁⁻¹ = g₁ * (g₁⁻¹ * g₂) * g₁⁻¹ := by group
                rw [hc]; exact Subgroup.Normal.conj_mem inferInstance _ h12 g₁⟩,
              congrArg CayleyGraph.vert (inv_mul_cancel_right g₂ g₁)⟩).symm)
      | CayleyGraph.edge q b t =>
        Quotient.liftOn' q (fun g : F2 => orbitProj subH TreeX (CayleyGraph.edge g b t))
          (fun g₁ g₂ hrel => (@Quotient.sound TreeX (MulAction.orbitRel subH TreeX) _ _
            ⟨⟨g₂ * g₁⁻¹, by
                have h12 : g₁⁻¹ * g₂ ∈ subH := QuotientGroup.leftRel_apply.mp hrel
                have hc : g₂ * g₁⁻¹ = g₁ * (g₁⁻¹ * g₂) * g₁⁻¹ := by group
                rw [hc]; exact Subgroup.Normal.conj_mem inferInstance _ h12 g₁⟩,
              congrArg (fun k => CayleyGraph.edge k b t) (inv_mul_cancel_right g₂ g₁)⟩).symm)
    have heq : invF ∘ edgeSeg genQ (QuotientGroup.mk g) b =
        orbitProj subH TreeX ∘ edgeSeg genF g b := by
      funext u
      rcases edgeSeg_cases u with hu | hu | hu
      · dsimp only [Function.comp_apply, edgeSeg]
        rw [hu, edgeCurve_neg_one, edgeCurve_neg_one]; rfl
      · dsimp only [Function.comp_apply, edgeSeg]
        rw [hu, edgeCurve_one, edgeCurve_one]; rfl
      · dsimp only [Function.comp_apply, edgeSeg]
        rw [edgeCurve_interior _ _ _ hu, edgeCurve_interior _ _ _ hu]; rfl
    rw [heq]
    exact continuous_quot_mk.comp (continuous_edgeSeg genF g b)

private lemma quotHomeo_smul (q : QGrp) (z : QuotX) :
    quotHomeo (q • z) = q • quotHomeo z :=
  Quotient.inductionOn₂' q z fun g x => by
    cases x with
    | vert h => rfl
    | edge h b t => rfl

private lemma quotHomeo_symm_smul (q : QGrp) (y : GraphY) :
    quotHomeo.symm (q • y) = q • quotHomeo.symm y :=
  quotHomeo.injective (by rw [quotHomeo.apply_symm_apply, quotHomeo_smul,
    quotHomeo.apply_symm_apply])

private lemma quotT2 : T2Space QuotX :=
  ⟨fun _ _ hxy =>
    let ⟨U, V, hU, hV, hx, hy, hd⟩ := t2_separation (quotHomeo.injective.ne hxy)
    ⟨quotHomeo ⁻¹' U, quotHomeo ⁻¹' V, hU.preimage quotHomeo.continuous,
      hV.preimage quotHomeo.continuous, hx, hy, hd.preimage quotHomeo⟩⟩

/-- Transported Whitehead `CWComplex` structure on `X / H = OrbitQuotient subH TreeX`. -/
abbrev quotCW : CWComplex (Set.univ : Set QuotX) where
  cell := cayleyCell QGrp
  map n i := (cayleyMap genQ n i).transEquiv quotHomeo.symm.toEquiv
  source_eq n i := RelCWComplex.source_eq (C := (Set.univ : Set GraphY)) n i
  continuousOn n i :=
    quotHomeo.symm.continuous.comp_continuousOn
      (RelCWComplex.continuousOn (C := (Set.univ : Set GraphY)) n i)
  continuousOn_symm n i := by
    change ContinuousOn ((cayleyMap genQ n i).symm ∘ quotHomeo)
      (quotHomeo.symm.toEquiv.symm ⁻¹' (cayleyMap genQ n i).target)
    exact (RelCWComplex.continuousOn_symm (C := (Set.univ : Set GraphY)) n i).comp
      quotHomeo.continuous.continuousOn fun _ hz => hz
  pairwiseDisjoint' := by
    intro a ha b hb hab
    have hd := CWComplex.pairwiseDisjoint' (C := (Set.univ : Set GraphY)) ha hb hab
    refine Set.disjoint_left.mpr fun z hz₁ hz₂ => ?_
    rcases hz₁ with ⟨v₁, hv₁, rfl⟩
    rcases hz₂ with ⟨v₂, hv₂, he⟩
    exact Set.disjoint_left.mp hd ⟨v₁, hv₁, rfl⟩ ⟨v₂, hv₂, quotHomeo.symm.injective he⟩
  mapsTo' n i := by
    obtain ⟨I, hI⟩ := CWComplex.mapsTo' (C := (Set.univ : Set GraphY)) n i
    refine ⟨I, fun v hv => ?_⟩
    have hm := hI hv
    simp only [Set.mem_iUnion] at hm ⊢
    rcases hm with ⟨m, hm1, j, hj, w, hw, he⟩
    exact ⟨m, hm1, j, hj, w, hw, congrArg quotHomeo.symm he⟩
  closed' A _ hA := by
    have hAY : IsClosed (quotHomeo.symm ⁻¹' A) := by
      refine CWComplex.closed' (C := (Set.univ : Set GraphY)) _ (Set.subset_univ _) fun n j => ?_
      have hpre : quotHomeo.symm ⁻¹' A ∩
            RelCWComplex.map (C := (Set.univ : Set GraphY)) n j '' Metric.closedBall 0 1 =
          quotHomeo.symm ⁻¹'
            (A ∩ (quotHomeo.symm ∘ RelCWComplex.map (C := (Set.univ : Set GraphY)) n j) ''
              Metric.closedBall 0 1) := by
        ext y
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_image, Function.comp_apply]
        exact ⟨fun ⟨h1, v, hv, h2⟩ => ⟨h1, v, hv, congrArg quotHomeo.symm h2⟩,
          fun ⟨h1, v, hv, h2⟩ => ⟨h1, v, hv, quotHomeo.symm.injective h2⟩⟩
      exact (hA n j).preimage quotHomeo.symm.continuous |> fun h => hpre.symm ▸ h

    have heq : A = quotHomeo ⁻¹' (quotHomeo.symm ⁻¹' A) := by
      ext z; simp
    rw [heq]
    exact hAY.preimage quotHomeo.continuous
  union' := by
    refine Set.eq_univ_of_forall fun z => ?_
    have hz : quotHomeo z ∈ ⋃ (n : ℕ) (j : RelCWComplex.cell (Set.univ : Set GraphY) n),
        RelCWComplex.closedCell (C := (Set.univ : Set GraphY)) n j := by
      rw [CWComplex.union (C := (Set.univ : Set GraphY))]; trivial
    simp only [Set.mem_iUnion, Set.mem_image] at hz ⊢
    rcases hz with ⟨n, j, v, hv, he⟩
    exact ⟨n, j, v, hv, (congrArg quotHomeo.symm he).trans (quotHomeo.symm_apply_apply z)⟩

private lemma quotProper : ProperSMul QGrp QuotX := by
  have : DiscreteTopology QGrp := inferInstance
  have hY : IsProperMap (fun qy : QGrp × GraphY => (qy.1 • qy.2, qy.2)) :=
    (cayley_properSMul genQ).isProperMap_smul_pair
  let e1 : QGrp × QuotX ≃ₜ QGrp × GraphY := (Homeomorph.refl QGrp).prodCongr quotHomeo
  let e2 : GraphY × GraphY ≃ₜ QuotX × QuotX := quotHomeo.symm.prodCongr quotHomeo.symm
  have hfac : (fun qz : QGrp × QuotX => (qz.1 • qz.2, qz.2)) =
      e2 ∘ (fun qy : QGrp × GraphY => (qy.1 • qy.2, qy.2)) ∘ e1 := by
    funext ⟨q, z⟩
    simp [e1, e2, ← quotHomeo_smul]
  rw [properSMul_iff, hfac]
  exact e2.isProperMap.comp (hY.comp e1.isProperMap)

/-- Transported finite, free, proper, locally finite `(F_2 / H)`-CW structure on `X / H`. -/
def quotGCW : @FiniteFreeProperGCW QGrp QuotX _ _ _ quotT2 _ quotCW :=
  let _ : T2Space QuotX := quotT2
  let _ : CWComplex (Set.univ : Set QuotX) := quotCW
  { cellAction := cayleyCellAction QGrp
    map_smul := fun q n i v hv => by
      have hmap : ∀ (m : ℕ) (j : cayleyCell QGrp m) (w : Fin m → ℝ),
          RelCWComplex.map (C := (Set.univ : Set QuotX)) m j w =
            quotHomeo.symm (RelCWComplex.map (C := (Set.univ : Set GraphY)) m j w) :=
        fun _ _ _ => rfl
      rw [hmap, hmap, ← quotHomeo_symm_smul]
      exact congrArg quotHomeo.symm ((cayleyGCW genQ).map_smul q n i v hv)
    free := fun q z hqz =>
      (cayleyGCW genQ).free q (quotHomeo z) (by rw [← quotHomeo_smul, hqz])
    proper := quotProper
    finite_orbits := (cayleyGCW genQ).finite_orbits
    locallyFinite := fun z => by
      obtain ⟨U, hU, hfin⟩ := cayley_locallyFinite genQ (quotHomeo z)
      refine ⟨quotHomeo ⁻¹' U, quotHomeo.continuous.continuousAt.preimage_mem_nhds hU,
        hfin.subset ?_⟩
      rintro ⟨n, i⟩ ⟨w, hwU, v, hv, rfl⟩
      refine ⟨cayleyMap genQ n i v, ?_, v, hv, rfl⟩
      have hm : RelCWComplex.map (C := (Set.univ : Set QuotX)) n i v =
          quotHomeo.symm (cayleyMap genQ n i v) := rfl
      change quotHomeo (RelCWComplex.map (C := (Set.univ : Set QuotX)) n i v) ∈ U at hwU
      rwa [hm, quotHomeo.apply_symm_apply] at hwU }

/-- Transported cellular complex of `X / H`. -/
def quotComplex : @CellularComplex QGrp QuotX _ _ _ quotT2 _ quotCW quotGCW :=
  let _ : T2Space QuotX := quotT2
  let _ : CWComplex (Set.univ : Set QuotX) := quotCW
  { d := cayleyBoundary genQ
    d_equivariant := (cayleyComplex genQ).d_equivariant
    d_comp_d := (cayleyComplex genQ).d_comp_d
    d_cellular := fun n i => by
      cases n with
      | zero =>
        let push : SingChain GraphY 0 →ₗ[ℤ] SingChain QuotX 0 :=
          Finsupp.lmapDomain ℤ ℤ fun σ : SingSimplex GraphY 0 =>
            (⟨quotHomeo.symm, quotHomeo.symm.continuous⟩ : C(GraphY, QuotX)).comp σ
        have hbd : singBoundary QuotX 0 (cellFundChain QuotX 1 i) =
            push (singBoundary GraphY 0 (cellFundChain GraphY 1 i)) := by
          have hfQ : cellFundChain QuotX 1 i =
              Finsupp.single (cellSimplex QuotX 1 i 1) 1 := by
            simp [cellFundChain, Finset.univ_unique]
          have hfY : cellFundChain GraphY 1 i =
              Finsupp.single (cellSimplex GraphY 1 i 1) 1 := by
            simp [cellFundChain, Finset.univ_unique]
          rw [hfQ, hfY, singBoundary, singBoundary, Finsupp.linearCombination_single,
            Finsupp.linearCombination_single, one_smul, one_smul, Fin.sum_univ_two,
            Fin.sum_univ_two]
          simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_one_smul,
            map_add, map_neg, push, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
          have h0 : (cellSimplex QuotX 1 i 1).comp (simplexFace 0) =
              (⟨quotHomeo.symm, quotHomeo.symm.continuous⟩ : C(GraphY, QuotX)).comp
                ((cellSimplex GraphY 1 i 1).comp (simplexFace 0)) :=
            ContinuousMap.ext fun _ => rfl
          have h1 : (cellSimplex QuotX 1 i 1).comp (simplexFace 1) =
              (⟨quotHomeo.symm, quotHomeo.symm.continuous⟩ : C(GraphY, QuotX)).comp
                ((cellSimplex GraphY 1 i 1).comp (simplexFace 1)) :=
            ContinuousMap.ext fun _ => rfl
          rw [h0, h1]
        have hcm : cellChainMap QuotX 0 (cayleyBoundary genQ 0 (Finsupp.single i 1)) =
            push (cellChainMap GraphY 0 (cayleyBoundary genQ 0 (Finsupp.single i 1))) := by
          rcases i with ⟨q, b⟩
          have hfQ0 : ∀ x : QGrp, cellFundChain QuotX 0 x =
              Finsupp.single (cellSimplex QuotX 0 x 1) 1 := fun x => by
            simp [cellFundChain, Finset.univ_unique]
          have hfY0 : ∀ x : QGrp, cellFundChain GraphY 0 x =
              Finsupp.single (cellSimplex GraphY 0 x 1) 1 := fun x => by
            simp [cellFundChain, Finset.univ_unique]
          have hb : cayleyBoundary genQ 0 (Finsupp.single (q, b) 1) =
              Finsupp.single (q * genQ b) 1 - Finsupp.single q 1 :=
            (Finsupp.linearCombination_single _ _ _).trans (one_smul _ _)
          have hL : cellChainMap QuotX 0 (cayleyBoundary genQ 0 (Finsupp.single (q, b) 1)) =
              Finsupp.single (cellSimplex QuotX 0 (q * genQ b) 1) 1 -
                Finsupp.single (cellSimplex QuotX 0 q 1) 1 :=
            (congrArg (cellChainMap QuotX 0) hb).trans
              ((map_sub (cellChainMap QuotX 0) _ _).trans
                (congrArg₂ Sub.sub
                  ((Finsupp.linearCombination_single _ _ _).trans
                    ((one_smul _ _).trans (hfQ0 _)))
                  ((Finsupp.linearCombination_single _ _ _).trans
                    ((one_smul _ _).trans (hfQ0 _)))))
          have hR : cellChainMap GraphY 0 (cayleyBoundary genQ 0 (Finsupp.single (q, b) 1)) =
              Finsupp.single (cellSimplex GraphY 0 (q * genQ b) 1) 1 -
                Finsupp.single (cellSimplex GraphY 0 q 1) 1 :=
            (congrArg (cellChainMap GraphY 0) hb).trans
              ((map_sub (cellChainMap GraphY 0) _ _).trans
                (congrArg₂ Sub.sub
                  ((Finsupp.linearCombination_single _ _ _).trans
                    ((one_smul _ _).trans (hfY0 _)))
                  ((Finsupp.linearCombination_single _ _ _).trans
                    ((one_smul _ _).trans (hfY0 _)))))
          refine hL.trans ((congrArg push hR).trans ?_).symm
          simp only [map_sub, push, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
          have hs0 : ∀ x : QGrp,
              (⟨quotHomeo.symm, quotHomeo.symm.continuous⟩ : C(GraphY, QuotX)).comp
                (cellSimplex GraphY 0 x 1) = cellSimplex QuotX 0 x 1 :=
            fun _ => ContinuousMap.ext fun _ => rfl
          rw [hs0, hs0]
        rw [hbd, hcm, ← map_sub,
          show singBoundary GraphY 0 (cellFundChain GraphY 1 i) =
            cellChainMap GraphY 0 (cayleyBoundary genQ 0 (Finsupp.single i 1)) from
            singBoundary_zero_cellFundChain genQ i,
          sub_self, map_zero]
        exact Submodule.zero_mem _
      | succ _ => exact PEmpty.elim i }

/-- Cell projection from cells of `TreeX` to cells of `QuotX = TreeX / H`. -/
abbrev treeCellProj : (n : ℕ) → cayleyCell F2 n → cayleyCell QGrp n
  | 0, g => QuotientGroup.mk g
  | 1, (g, b) => (QuotientGroup.mk g, b)
  | _ + 2, e => PEmpty.elim e

private lemma mk_eq_iff_subH_mul (g₁ g₂ : F2) :
    (QuotientGroup.mk g₁ : QGrp) = QuotientGroup.mk g₂ ↔ ∃ h : subH, h.1 * g₁ = g₂ := by
  rw [QuotientGroup.eq]
  constructor
  · intro h12
    refine ⟨⟨g₂ * g₁⁻¹, ?_⟩, inv_mul_cancel_right g₂ g₁⟩
    have hc : g₂ * g₁⁻¹ = g₁ * (g₁⁻¹ * g₂) * g₁⁻¹ := by group
    rw [hc]; exact Subgroup.Normal.conj_mem inferInstance _ h12 g₁
  · rintro ⟨⟨h, hh⟩, rfl⟩
    have hc : g₁⁻¹ * (h * g₁) = g₁⁻¹ * h * (g₁⁻¹)⁻¹ := by group
    rw [hc]; exact Subgroup.Normal.conj_mem inferInstance _ hh g₁⁻¹

/-- Complete induced quotient `(F_2 / H)`-CW package for `TreeX -> TreeX / H`. -/
def treeQuot : InducedQuotientGCW (cayleyComplex genF) subH where
  t2 := quotT2
  cw := quotCW
  gcw := quotGCW
  complex := quotComplex
  cellProj := treeCellProj
  cellProj_surjective n := by
    cases n with
    | zero => exact QuotientGroup.mk_surjective (s := subH)
    | succ m =>
      cases m with
      | zero => rintro ⟨q, b⟩; exact Quotient.inductionOn' q fun g => ⟨(g, b), rfl⟩
      | succ _ => intro e; exact PEmpty.elim e
  cellProj_eq_iff n i j := by
    cases n with
    | zero => exact mk_eq_iff_subH_mul i j
    | succ m =>
      cases m with
      | zero =>
        rcases i with ⟨g₁, b₁⟩; rcases j with ⟨g₂, b₂⟩
        have hl : treeCellProj 1 (g₁, b₁) = treeCellProj 1 (g₂, b₂) ↔
            (QuotientGroup.mk g₁ : QGrp) = QuotientGroup.mk g₂ ∧ b₁ = b₂ := Prod.ext_iff
        rw [hl, mk_eq_iff_subH_mul]
        exact ⟨fun ⟨⟨h, hh⟩, hb⟩ => ⟨h, Prod.ext hh hb⟩,
          fun ⟨h, hp⟩ => ⟨⟨h, congrArg Prod.fst hp⟩, congrArg Prod.snd hp⟩⟩
      | succ _ => exact PEmpty.elim i
  cellProj_smul n g i := by
    cases n with
    | zero => rfl
    | succ m =>
      cases m with
      | zero => rfl
      | succ _ => exact PEmpty.elim i
  map_cellProj n i v hv := by
    let _ : CWComplex (Set.univ : Set QuotX) := quotCW
    have hmap : ∀ (m : ℕ) (j : cayleyCell QGrp m) (w : Fin m → ℝ),
        RelCWComplex.map (C := (Set.univ : Set QuotX)) m j w =
          quotHomeo.symm (cayleyMap genQ m j w) := fun _ _ _ => rfl
    cases n with
    | zero =>
      rw [hmap]; rfl
    | succ m =>
      cases m with
      | zero =>
        rcases i with ⟨g, b⟩
        rw [hmap]
        let u : Seg := ⟨v 0, (mem_closedBall_fin1_iff v).mp hv⟩
        have hgoal : ∀ r : ℝ, -1 ≤ r ∧ r ≤ 1 →
            quotHomeo.symm (edgeCurve genQ (QuotientGroup.mk g) b r) =
              orbitProj subH TreeX (edgeCurve genF g b r) := fun r hr => by
          rcases edgeSeg_cases ⟨r, hr⟩ with hu | hu | hu
          · dsimp only at hu; rw [hu, edgeCurve_neg_one, edgeCurve_neg_one]; rfl
          · dsimp only at hu; rw [hu, edgeCurve_one, edgeCurve_one]; rfl
          · dsimp only at hu; rw [edgeCurve_interior _ _ _ hu, edgeCurve_interior _ _ _ hu]; rfl
        exact hgoal (v 0) u.2
      | succ _ => exact PEmpty.elim i
  d_cellProj n c := by
    cases n with
    | zero =>
      change cayleyBoundary genQ 0 (Finsupp.mapDomain (treeCellProj 1) c) =
        Finsupp.mapDomain (treeCellProj 0) (cayleyBoundary genF 0 c)
      refine Finsupp.induction_linear c (by simp)
        (fun _ _ h₁ h₂ => by simp [Finsupp.mapDomain_add, h₁, h₂]) fun p a => ?_
      rcases p with ⟨g, b⟩
      rw [Finsupp.mapDomain_single]
      change cayleyBoundary genQ 0 (Finsupp.single (QuotientGroup.mk g, b) a) =
        Finsupp.mapDomain (QuotientGroup.mk : F2 → QGrp)
          (cayleyBoundary genF 0 (Finsupp.single (g, b) a))
      simp only [cayleyBoundary, Finsupp.linearCombination_single, Finsupp.mapDomain_smul,
        Finsupp.mapDomain_sub, Finsupp.mapDomain_single]
      rfl
    | succ _ => rfl

/-! ### Section 3: Explicit compactly supported 1-cocycle killed by `T` -/

/-- No nonzero element of `Z[F_2]` is left-annihilated by `of i - 1`. -/
private lemma sub_one_mul_eq_zero (i : Fin 2) {r : MonoidAlgebra ℤ F2}
    (hr : (MonoidAlgebra.single (FreeGroup.of i) (1 : ℤ) - 1) * r = 0) : r = 0 := by
  classical
  by_contra hne
  have hrc : r.coeff ≠ 0 := fun h => hne (MonoidAlgebra.coeff_inj.mp h)
  have hsupp : r.coeff.support.Nonempty := Finsupp.support_nonempty_iff.mpr hrc
  let deg : F2 → ℤ := fun g => Multiplicative.toAdd (expHom i g)
  obtain ⟨g₀, hg₀, hmax⟩ := Finset.exists_max_image r.coeff.support deg hsupp
  have hdeg_step : deg (FreeGroup.of i * g₀) = deg g₀ + 1 := by
    have h1 : deg (FreeGroup.of i * g₀) = deg (FreeGroup.of i) + deg g₀ := by
      simp [deg]
    have h2 : deg (FreeGroup.of i) = 1 := by simp [deg, expHom]
    omega
  have hnot : FreeGroup.of i * g₀ ∉ r.coeff.support := fun hm => by
    have hle := hmax (FreeGroup.of i * g₀) hm
    omega
  have hrg1 : r.coeff (FreeGroup.of i * g₀) = 0 := Finsupp.notMem_support_iff.mp hnot
  have hmul_coeff : ((MonoidAlgebra.single (FreeGroup.of i) (1 : ℤ) * r).coeff
      (FreeGroup.of i * g₀)) = r.coeff g₀ := by
    have h1 : (MonoidAlgebra.single (FreeGroup.of i) (1 : ℤ) * r).coeff =
        r.coeff.mapDomain (FreeGroup.of i * ·) := by
      refine MonoidAlgebra.induction_linear r (by simp)
        (fun _ _ h₁ h₂ => by simp [mul_add, Finsupp.mapDomain_add, h₁, h₂]) fun g a => ?_
      simp [MonoidAlgebra.single_mul_single]
    rw [h1]
    exact Finsupp.mapDomain_apply (mul_right_injective (FreeGroup.of i)) r.coeff g₀
  have heval : ((MonoidAlgebra.single (FreeGroup.of i) (1 : ℤ) - 1) * r).coeff
      (FreeGroup.of i * g₀) = 0 := by rw [hr]; rfl
  have hsub : ((MonoidAlgebra.single (FreeGroup.of i) (1 : ℤ) - 1) * r).coeff
      (FreeGroup.of i * g₀) =
      (MonoidAlgebra.single (FreeGroup.of i) (1 : ℤ) * r).coeff (FreeGroup.of i * g₀) -
        r.coeff (FreeGroup.of i * g₀) := by
    rw [sub_mul, one_mul]; rfl
  rw [hsub, hmul_coeff, hrg1, sub_zero] at heval
  exact (Finsupp.mem_support_iff.mp hg₀) heval

/-- Anti-involution `sum c_g g |-> sum c_g g^{-1}` on `Z[F_2]`. -/
def invRing (r : MonoidAlgebra ℤ F2) : MonoidAlgebra ℤ F2 :=
  MonoidAlgebra.ofCoeff (Finsupp.mapDomain Inv.inv r.coeff)

private lemma invRing_injective : Function.Injective invRing := fun r₁ r₂ h => by
  apply MonoidAlgebra.coeff_inj.mp
  have h2 := congrArg (fun x => (invRing x).coeff) h
  have hinv : (Inv.inv ∘ Inv.inv : F2 → F2) = id := funext inv_inv
  simp only [invRing, MonoidAlgebra.coeff_ofCoeff, ← Finsupp.mapDomain_comp, hinv,
    Finsupp.mapDomain_id] at h2
  exact h2

private lemma smul_compactCochain_apply (n : ℕ) (r : MonoidAlgebra ℤ F2)
    (α : CompactCochain (cayleyGCW genF) n) (c : CellularChain TreeX n) :
    let _ : Module (MonoidAlgebra ℤ F2) (CellularChain TreeX n) :=
      cellularChainModule (cayleyGCW genF) n
    (r • α) c = α c * invRing r := by
  refine MonoidAlgebra.induction_linear r ?_ ?_ ?_
  · simp [invRing]
  · intro r₁ r₂ h₁ h₂
    have hinv : invRing (r₁ + r₂) = invRing r₁ + invRing r₂ := by
      simp [invRing, Finsupp.mapDomain_add]
    rw [add_smul, hinv, mul_add]
    exact congrArg₂ (· + ·) h₁ h₂
  · intro g a
    have hsg : MonoidAlgebra.single g a • α = a • compactCochainRep (cayleyGCW genF) n g α :=
      congrArg (fun φ : Module.End ℤ _ => φ α)
        (MonoidAlgebra.lift_single (R := ℤ) (compactCochainRep (cayleyGCW genF) n) g a)
    have hinv : invRing (MonoidAlgebra.single g a) = MonoidAlgebra.single g⁻¹ a := by
      simp [invRing]
    have hma : MonoidAlgebra.single g⁻¹ a = a • MonoidAlgebra.single g⁻¹ (1 : ℤ) := by
      apply MonoidAlgebra.coeff_inj.mp; simp
    rw [hsg, hinv, hma, mul_smul_comm]
    rfl

private lemma chain_smul_single_one (k : F2) (a : ℤ) (g : F2) (b : Fin 2) :
    @SMul.smul _ _ (cellularChainModule (cayleyGCW genF) 1).toSMul (MonoidAlgebra.single k a)
      (Finsupp.single (g, b) (1 : ℤ)) =
    Finsupp.single (k * g, b) a := by
  have hsg := congrArg (fun φ : Module.End ℤ _ => φ (Finsupp.single (g, b) (1 : ℤ)))
    (MonoidAlgebra.lift_single (R := ℤ) (cellularChainRep (cayleyGCW genF) 1) k a)
  refine hsg.trans ?_
  have hm : (a • cellularChainRep (cayleyGCW genF) 1 k) (Finsupp.single (g, b) (1 : ℤ)) =
      a • Finsupp.mapDomain (fun p : F2 × Fin 2 => (k * p.1, p.2))
        (Finsupp.single (g, b) (1 : ℤ)) := rfl
  rw [hm, Finsupp.mapDomain_single, Finsupp.smul_single, smul_eq_mul, mul_one]

/-- The witness compactly supported 1-cochain `f_0 in Hom_{Z[F_2]}(C_1(X, F_2), Z[F_2])` sending
`(1, 0) |-> 0` and `(1, 1) |-> 1 - of 1`. -/
def witnessCochain : CompactCochain (cayleyGCW genF) 1 :=
  let _ : Module (MonoidAlgebra ℤ F2) (CellularChain TreeX 1) :=
    cellularChainModule (cayleyGCW genF) 1
  let base : CellularChain TreeX 1 →ₗ[ℤ] MonoidAlgebra ℤ F2 :=
    Finsupp.linearCombination ℤ fun p : F2 × Fin 2 =>
      if p.2 = 1 then
        MonoidAlgebra.single p.1 (1 : ℤ) *
          (1 - MonoidAlgebra.single (FreeGroup.of (1 : Fin 2)) (1 : ℤ))
      else 0
  { toFun := base
    map_add' := base.map_add
    map_smul' := fun r c => by
      refine Finsupp.induction_linear c ?_ ?_ ?_
      · simp
      · intro c₁ c₂ h₁ h₂
        rw [smul_add, map_add, map_add, h₁, h₂, ← smul_add]
      · intro ⟨g, b⟩ m
        have hmz : (Finsupp.single (g, b) m : CellularChain TreeX 1) =
            m • Finsupp.single (g, b) (1 : ℤ) := by
          rw [Finsupp.smul_single, smul_eq_mul, mul_one]
        have hsmz : r • (m • Finsupp.single (g, b) (1 : ℤ)) =
            m • (r • Finsupp.single (g, b) (1 : ℤ)) := by
          refine MonoidAlgebra.induction_linear r (by simp)
            (fun r₁ r₂ h₁ h₂ => by rw [add_smul, add_smul, smul_add, h₁, h₂]) fun k a => ?_
          change (MonoidAlgebra.lift (R := ℤ) (A := Module.End ℤ _) (M := F2)
            (cellularChainRep (cayleyGCW genF) 1)
            (MonoidAlgebra.single k a)) (m • Finsupp.single (g, b) 1) = _
          exact map_zsmul _ m _
        rw [hmz, hsmz, map_zsmul, map_zsmul]
        change m • base (r • Finsupp.single (g, b) 1) = r * (m • base (Finsupp.single (g, b) 1))
        rw [mul_smul_comm]
        congr 1
        refine MonoidAlgebra.induction_linear r (by simp)
          (fun r₁ r₂ h₁ h₂ => by rw [add_smul, map_add, add_mul, h₁, h₂]) fun k a => ?_
        change base (@SMul.smul _ _ (cellularChainModule (cayleyGCW genF) 1).toSMul
          (MonoidAlgebra.single k a) (Finsupp.single (g, b) 1)) = _
        rw [chain_smul_single_one]
        simp only [base, Finsupp.linearCombination_single]
        by_cases hb : b = 1
        · simp only [if_pos hb]
          rw [one_smul, ← mul_assoc, MonoidAlgebra.single_mul_single, mul_one, ← smul_mul_assoc]
          congr 1
          apply MonoidAlgebra.coeff_inj.mp; simp
        · simp [if_neg hb] }

private lemma witnessCochain_mem_cocycles :
    witnessCochain ∈ compactCocycles (cayleyComplex genF) 1 := by
  refine Submodule.subset_span ?_
  let _ : Module (MonoidAlgebra ℤ F2) (CellularChain TreeX 2) :=
    cellularChainModule (cayleyGCW genF) 2
  refine LinearMap.ext fun c => ?_
  change witnessCochain (cayleyBoundary genF 1 c) = 0
  simp [cayleyBoundary]

/-- The cohomology class `alpha = [f_0] in H^1_c(X, F_2)`. -/
def witnessClass : CompactCohomology (cayleyComplex genF) 1 :=
  Submodule.Quotient.mk ⟨witnessCochain, witnessCochain_mem_cocycles⟩

private lemma compactCoboundaries_one_eq_range :
    (compactCoboundaries (cayleyComplex genF) 1 : Set (CompactCochain (cayleyGCW genF) 1)) =
      Set.range (compactCoboundaryFun (cayleyComplex genF) 0) := by
  let sub : Submodule (MonoidAlgebra ℤ F2) (CompactCochain (cayleyGCW genF) 1) :=
    { carrier := Set.range (compactCoboundaryFun (cayleyComplex genF) 0)
      zero_mem' := ⟨0, by
        let _ : Module (MonoidAlgebra ℤ F2) (CellularChain TreeX 1) :=
          cellularChainModule (cayleyGCW genF) 1
        exact LinearMap.ext fun _ => rfl⟩
      add_mem' := by
        rintro _ _ ⟨u₁, rfl⟩ ⟨u₂, rfl⟩
        refine ⟨u₁ + u₂, ?_⟩
        let _ : Module (MonoidAlgebra ℤ F2) (CellularChain TreeX 1) :=
          cellularChainModule (cayleyGCW genF) 1
        exact LinearMap.ext fun _ => rfl
      smul_mem' := by
        rintro r _ ⟨u, rfl⟩
        refine ⟨r • u, ?_⟩
        let _ : Module (MonoidAlgebra ℤ F2) (CellularChain TreeX 1) :=
          cellularChainModule (cayleyGCW genF) 1
        refine LinearMap.ext fun c => ?_
        have h1 := smul_compactCochain_apply 0 r u (cayleyBoundary genF 0 c)
        have h2 := smul_compactCochain_apply 1 r (compactCoboundaryFun (cayleyComplex genF) 0 u) c
        exact h1.trans h2.symm }
  exact congrArg SetLike.coe (Submodule.span_eq sub)

private lemma smul_witnessClass_eq_zero {r : MonoidAlgebra ℤ F2}
    (hr : r • witnessClass = 0) : r = 0 := by
  let _ : Module (MonoidAlgebra ℤ F2) (CellularChain TreeX 0) :=
    cellularChainModule (cayleyGCW genF) 0
  let _ : Module (MonoidAlgebra ℤ F2) (CellularChain TreeX 1) :=
    cellularChainModule (cayleyGCW genF) 1
  have hmem : r • witnessCochain ∈ compactCoboundaries (cayleyComplex genF) 1 := by
    change Submodule.Quotient.mk
      (r • (⟨witnessCochain, witnessCochain_mem_cocycles⟩ :
        compactCocycles (cayleyComplex genF) 1)) = 0 at hr
    rw [Submodule.Quotient.mk_eq_zero] at hr
    exact hr
  have hrng : r • witnessCochain ∈ Set.range (compactCoboundaryFun (cayleyComplex genF) 0) := by
    rw [← compactCoboundaries_one_eq_range]; exact hmem
  have hrng' : ∃ u, compactCoboundaryFun (cayleyComplex genF) 0 u = r • witnessCochain := hrng
  obtain ⟨u, hu⟩ := hrng'
  let w : MonoidAlgebra ℤ F2 := u (Finsupp.single (1 : F2) 1)
  have hu_single : ∀ g : F2, u (Finsupp.single g 1) = MonoidAlgebra.single g (1 : ℤ) * w := by
    intro g
    have hsm : (MonoidAlgebra.single g (1 : ℤ)) • (Finsupp.single (1 : F2) (1 : ℤ)) =
        Finsupp.single g (1 : ℤ) := by
      have hsg := (MonoidAlgebra.lift_single (R := ℤ) (cellularChainRep (cayleyGCW genF) 0) g (1 : ℤ)) |>
        fun h => congrArg (fun φ : Module.End ℤ _ => φ (Finsupp.single (1 : F2) (1 : ℤ))) h
      refine hsg.trans ?_
      rw [one_smul]
      exact (Finsupp.mapDomain_single :
        Finsupp.mapDomain (g * ·) (Finsupp.single (1 : F2) (1 : ℤ)) = _).trans
        (by rw [mul_one])
    rw [← hsm, u.map_smul]
    rfl
  have he0 : (r • witnessCochain) (Finsupp.single ((1 : F2), (0 : Fin 2)) 1) =
      u (cayleyBoundary genF 0 (Finsupp.single ((1 : F2), (0 : Fin 2)) 1)) := by
    rw [← hu]; rfl
  have hwc_apply : ∀ (g : F2) (b : Fin 2), witnessCochain (Finsupp.single (g, b) (1 : ℤ)) =
      if b = 1 then MonoidAlgebra.single g (1 : ℤ) *
        (1 - MonoidAlgebra.single (FreeGroup.of (1 : Fin 2)) (1 : ℤ)) else 0 := fun g b => by
    simp [witnessCochain]
  have hbd_apply : ∀ (g : F2) (b : Fin 2),
      cayleyBoundary genF 0 (Finsupp.single (g, b) (1 : ℤ)) =
        Finsupp.single (g * FreeGroup.of b) 1 - Finsupp.single g 1 := fun g b => by
    simp [cayleyBoundary, genF]
  have hl0 : (r • witnessCochain) (Finsupp.single ((1 : F2), (0 : Fin 2)) 1) = 0 := by
    rw [smul_compactCochain_apply, hwc_apply, if_neg (by norm_num : (0 : Fin 2) ≠ 1), zero_mul]
  have hr0 : u (cayleyBoundary genF 0 (Finsupp.single ((1 : F2), (0 : Fin 2)) 1)) =
      (MonoidAlgebra.single (FreeGroup.of 0) (1 : ℤ) - 1) * w := by
    rw [hbd_apply, one_mul, map_sub, hu_single, hu_single, sub_mul,
      show MonoidAlgebra.single (1 : F2) (1 : ℤ) = 1 from MonoidAlgebra.one_def.symm]
  have hw0 : w = 0 := sub_one_mul_eq_zero 0 (by rw [← hr0, ← he0, hl0])
  have he1 : (r • witnessCochain) (Finsupp.single ((1 : F2), (1 : Fin 2)) 1) =
      u (cayleyBoundary genF 0 (Finsupp.single ((1 : F2), (1 : Fin 2)) 1)) := by
    rw [← hu]; rfl
  have hr1 : u (cayleyBoundary genF 0 (Finsupp.single ((1 : F2), (1 : Fin 2)) 1)) = 0 := by
    rw [hbd_apply, map_sub, hu_single, hu_single, hw0, mul_zero, mul_zero, sub_self]
  have hl1 : (r • witnessCochain) (Finsupp.single ((1 : F2), (1 : Fin 2)) 1) =
      -(MonoidAlgebra.single (FreeGroup.of 1) (1 : ℤ) - 1) * invRing r := by
    rw [smul_compactCochain_apply, hwc_apply, if_pos rfl,
      show MonoidAlgebra.single (1 : F2) (1 : ℤ) = 1 from rfl, one_mul, neg_sub]
  have hinv0 : invRing r = 0 := by
    apply sub_one_mul_eq_zero 1
    have hneg : -((MonoidAlgebra.single (FreeGroup.of 1) (1 : ℤ) - 1) * invRing r) = 0 := by
      rw [← neg_mul, ← hl1, he1, hr1]
    exact neg_eq_zero.mp hneg
  exact invRing_injective (hinv0.trans (by simp [invRing]))

/-- The `Z[F_2]`-span of `alpha` in `H^1_c(X, F_2)` is `Z[F_2]`-linearly isomorphic to `Z[F_2]`. -/
lemma witnessClass_span_iso :
    Nonempty
      ((Submodule.span (MonoidAlgebra ℤ F2) {witnessClass} :
          Submodule (MonoidAlgebra ℤ F2) (CompactCohomology (cayleyComplex genF) 1))
        ≃ₗ[MonoidAlgebra ℤ F2] MonoidAlgebra ℤ F2) := by
  let φ : MonoidAlgebra ℤ F2 →ₗ[MonoidAlgebra ℤ F2]
      Submodule.span (MonoidAlgebra ℤ F2) {witnessClass} :=
    { toFun := fun r => ⟨r • witnessClass, Submodule.mem_span_singleton.mpr ⟨r, rfl⟩⟩
      map_add' := fun r₁ r₂ => Subtype.ext (add_smul r₁ r₂ witnessClass)
      map_smul' := fun r₁ r₂ => Subtype.ext (mul_smul r₁ r₂ witnessClass) }
  have hbij : Function.Bijective φ := by
    refine ⟨fun r₁ r₂ h => ?_, fun ⟨y, hy⟩ => ?_⟩
    · have hsub : (r₁ - r₂) • witnessClass = 0 := by
        rw [sub_smul, sub_eq_zero]
        exact congrArg Subtype.val h
      exact sub_eq_zero.mp (smul_witnessClass_eq_zero hsub)
    · rcases Submodule.mem_span_singleton.mp hy with ⟨r, rfl⟩
      exact ⟨r, rfl⟩
  exact ⟨(LinearEquiv.ofBijective φ hbij).symm⟩

private lemma of1_inv_ne_one : (FreeGroup.of (1 : Fin 2))⁻¹ ≠ (1 : F2) := by
  intro h
  have he := congrArg (fun g : F2 => Multiplicative.toAdd (expHom 1 g)) h
  simp [expHom] at he

private lemma toInt_witness (p : F2 × Fin 2) :
    toIntCochain (cayleyGCW genF) 1 witnessCochain (Finsupp.single p 1) =
      (open scoped Classical in
        if p = (1, 1) then 1 else if p = ((FreeGroup.of 1)⁻¹, 1) then -1 else 0) := by
  classical
  rcases p with ⟨g, b⟩
  by_cases hb : b = 1
  · subst hb
    have hv : toIntCochain (cayleyGCW genF) 1 witnessCochain (Finsupp.single (g, 1) 1) =
        (MonoidAlgebra.single g (1 : ℤ) -
          MonoidAlgebra.single (g * FreeGroup.of 1) (1 : ℤ)).coeff 1 := by
      have hw : witnessCochain (Finsupp.single (g, (1 : Fin 2)) (1 : ℤ)) =
          MonoidAlgebra.single g (1 : ℤ) *
            (1 - MonoidAlgebra.single (FreeGroup.of (1 : Fin 2)) (1 : ℤ)) := by
        simp [witnessCochain]
      refine congrArg (fun x : MonoidAlgebra ℤ F2 => x.coeff 1) (hw.trans ?_)
      rw [mul_sub, mul_one, MonoidAlgebra.single_mul_single, one_mul]
    rw [hv]
    change (MonoidAlgebra.single g (1 : ℤ)).coeff 1 -
      (MonoidAlgebra.single (g * FreeGroup.of 1) (1 : ℤ)).coeff 1 = _
    simp only [MonoidAlgebra.coeff_single, Finsupp.single_apply]
    have hof1 : FreeGroup.of (1 : Fin 2) ≠ 1 := fun h => of1_inv_ne_one (inv_eq_one.mpr h)
    by_cases hg1 : g = 1
    · subst hg1
      simp [hof1]
    · by_cases hg2 : g = (FreeGroup.of 1)⁻¹
      · subst hg2
        simp [hof1]
      · have hne2 : g * FreeGroup.of 1 ≠ 1 := fun h => hg2 (eq_inv_of_mul_eq_one_left h)
        simp [hg1, hg2, hne2]
  · have hv : toIntCochain (cayleyGCW genF) 1 witnessCochain
        (Finsupp.single (g, b) (1 : ℤ)) = 0 := by
      have hw : witnessCochain (Finsupp.single (g, b) (1 : ℤ)) = 0 := by
        simp [witnessCochain, hb]
      exact congrArg (fun x : MonoidAlgebra ℤ F2 => x.coeff 1) hw
    simp [hv, hb]

/-- The transfer map `T` annihilates `f_0` identically on cochains because `of 1 in H` identifies
the two supporting edges `(1, 1)` and `((of 1)^{-1}, 1)` with opposite signs `+1` and `-1`. -/
private lemma transfer_witnessCochain_eq_zero :
    transferCochain treeQuot 1 witnessCochain = 0 := by
  classical
  let _ : T2Space QuotX := quotT2
  let _ : CWComplex (Set.univ : Set QuotX) := quotCW
  refine LinearMap.ext fun c => ?_
  refine Finsupp.induction_linear c (by simp)
    (fun _ _ h₁ h₂ => by simp [map_add, h₁, h₂]) fun j a => ?_
  suffices hj : (∑ᶠ i ∈ {i : F2 × Fin 2 | treeCellProj 1 i = j},
      toIntCochain (cayleyGCW genF) 1 witnessCochain (Finsupp.single i (1 : ℤ))) = 0 by
    simp only [transferCochain, Finsupp.linearCombination_single]
    exact (congrArg (a • ·) hj).trans (smul_zero a)
  let p₁ : F2 × Fin 2 := (1, 1)
  let p₂ : F2 × Fin 2 := ((FreeGroup.of 1)⁻¹, 1)
  have hp12 : p₁ ≠ p₂ := fun h => of1_inv_ne_one (congrArg Prod.fst h).symm
  have hproj_eq : treeCellProj 1 p₂ = treeCellProj 1 p₁ := by
    refine Prod.ext ?_ rfl
    simpa [treeCellProj, p₁, p₂] using quot_mul_of_mem (subH.inv_mem gen1_mem_subH) 1
  by_cases hj1 : treeCellProj 1 p₁ = j
  · let F : Finset (F2 × Fin 2) := {p₁, p₂}
    have hfeq := finsum_mem_eq_sum_of_inter_support_eq
      (fun i : F2 × Fin 2 => toIntCochain (cayleyGCW genF) 1 witnessCochain (Finsupp.single i 1))
      (s := {i : F2 × Fin 2 | treeCellProj 1 i = j}) (t := F) (by
        ext p
        simp only [Set.mem_inter_iff, Set.mem_ofPred, Function.mem_support, Finset.mem_coe, F,
          Finset.mem_insert, Finset.mem_singleton, toInt_witness p]
        constructor
        · rintro ⟨_, hnz⟩
          by_cases h1 : p = p₁
          · exact ⟨Or.inl h1, hnz⟩
          · by_cases h2 : p = p₂
            · exact ⟨Or.inr h2, hnz⟩
            · simp [p₁, p₂, h1, h2] at hnz
        · rintro ⟨rfl | rfl, hnz⟩
          · exact ⟨hj1, hnz⟩
          · exact ⟨hproj_eq.trans hj1, hnz⟩)
    refine hfeq.trans ?_
    rw [Finset.sum_pair hp12, toInt_witness p₁, toInt_witness p₂]
    simp [p₁, p₂, hp12.symm]

  · refine finsum_mem_eq_zero_of_forall_eq_zero fun p hp => ?_
    rw [toInt_witness p]
    have h1 : p ≠ p₁ := fun h => hj1 (h ▸ hp)
    have h2 : p ≠ p₂ := fun h => hj1 (hproj_eq ▸ h ▸ hp)
    simp [p₁, p₂, h1, h2]

private lemma isTransferClass_witness_zero :
    IsTransferClass treeQuot 1 witnessClass 0 := by
  let _ : T2Space QuotX := quotT2
  let _ : CWComplex (Set.univ : Set QuotX) := quotCW
  refine ⟨witnessCochain, witnessCochain_mem_cocycles, ?_, rfl, ?_⟩
  · rw [transfer_witnessCochain_eq_zero]; exact Submodule.zero_mem _
  · exact (Submodule.Quotient.mk_eq_zero _).mpr (by
      change transferCochain treeQuot 1 witnessCochain ∈ ordinaryCoboundaries quotComplex 1
      rw [transfer_witnessCochain_eq_zero]
      exact Submodule.zero_mem _)

private lemma not_zero_span_iso :
    ¬ Nonempty
      ((@Submodule.span (MonoidAlgebra ℤ QGrp) _ _ _
          (@ordinaryCohomologyModule QGrp QuotX _ _ _ treeQuot.t2 _ treeQuot.cw treeQuot.gcw
            treeQuot.complex 1) {0}) ≃ₗ[MonoidAlgebra ℤ QGrp]
        MonoidAlgebra ℤ QGrp) := by
  let _ : T2Space QuotX := quotT2
  let _ : CWComplex (Set.univ : Set QuotX) := quotCW
  rintro ⟨e⟩
  let v := e.symm 1
  have hv0 : v = 0 := by
    apply Subtype.ext
    rcases Submodule.mem_span_singleton.mp v.2 with ⟨r, hr⟩
    rw [smul_zero] at hr
    exact hr.symm
  have h10 : (1 : MonoidAlgebra ℤ QGrp) = 0 := by
    calc (1 : MonoidAlgebra ℤ QGrp) = e v := (e.apply_symm_apply 1).symm
      _ = e 0 := congrArg e hv0
      _ = 0 := e.map_zero
  have hc := congrArg (fun r : MonoidAlgebra ℤ QGrp => r.coeff 1) h10
  simp [MonoidAlgebra.one_def] at hc

end Mathoverflow281760

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_281760.main) := by
  intro h
  have : Countable Mathoverflow281760.F2 :=
    (show Function.Surjective FreeGroup.mk from fun g => Quot.inductionOn g fun l => ⟨l, rfl⟩).countable
  exact Mathoverflow281760.not_zero_span_iso
    (h Mathoverflow281760.F2 Mathoverflow281760.TreeX
      (Mathoverflow281760.cayleyGCW Mathoverflow281760.genF)
      (Mathoverflow281760.cayleyComplex Mathoverflow281760.genF)
      Mathoverflow281760.subH Mathoverflow281760.treeQuot 1
      Mathoverflow281760.witnessClass 0
      Mathoverflow281760.isTransferClass_witness_zero
      Mathoverflow281760.witnessClass_span_iso)

end
