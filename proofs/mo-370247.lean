import OMAStatements.S_mo_370247

/-!
# Disproof of MathOverflow 370247, Question 1

We construct a countable Hausdorff topological space `Base` covered by two open sets
`cover false` and `cover true`, and consider the trivial circle bundle
`proj = Prod.fst : Base × Circle → Base` (which is a Hurewicz fibration, hence also a Serre
fibration).

On `cover false` and on `cover true` (and therefore on `Base`), the closures of any open
neighborhoods of the two poles `pole false` and `pole true` intersect along the midpoint sequence
`mid n chart`, so every continuous map into `Circle` agrees at `pole false` and `pole true`. On the
overlap `cover false ∩ cover true`, however, all midpoints are omitted and the two poles are
separated by a clopen partition `poleRegion false ⊔ poleRegion true`. Using the adjunction
`sSetTopAdj : SSet.toTop ⊣ TopCat.toSSet`, we build an explicit element `twistHolim` of the
Bousfield-Kan homotopy limit `holim_Δ Γ(E)_𝒰` whose relative phase between `pole false` and
`pole true` winds once around `Circle` across the two fundamental edges of `|N(Over [1])|`. Lifting
along `Circle.isCoveringMap_exp` shows that no path in `holim_Δ Γ(E)_𝒰` joins `twistHolim` to any
global section in the image of `sectionHolimComparison`, so the induced map on `π₀` is not
surjective and the comparison map is not a weak homotopy equivalence.
-/

namespace Mo370247Disproof

open CategoryTheory TopologicalSpace Opposite
open OMA.S_mo_370247

inductive Base : Type
  | pole : Bool → Base
  | mid : ℕ → Bool → Base
  | bridge : ℕ → ℕ → Bool → Bool → Base
  deriving DecidableEq

def baseIsOpen (S : Set Base) : Prop :=
  (∀ s : Bool, Base.pole s ∈ S →
    ∃ N : ℕ, ∀ n ≥ N, ∀ (k : ℕ) (c : Bool), Base.bridge n k s c ∈ S) ∧
  (∀ (n : ℕ) (c : Bool), Base.mid n c ∈ S →
    ∃ K : ℕ, ∀ k ≥ K, ∀ s : Bool, Base.bridge n k s c ∈ S)

instance instTopologicalSpaceBase : TopologicalSpace Base where
  IsOpen := baseIsOpen
  isOpen_univ := ⟨fun _ _ => ⟨0, fun _ _ _ _ => trivial⟩,
    fun _ _ _ => ⟨0, fun _ _ _ => trivial⟩⟩
  isOpen_inter S T hS hT := by
    refine ⟨fun s hs => ?_, fun n c hm => ?_⟩
    · obtain ⟨N₁, hN₁⟩ := hS.1 s hs.1
      obtain ⟨N₂, hN₂⟩ := hT.1 s hs.2
      exact ⟨max N₁ N₂, fun n hn k c =>
        ⟨hN₁ n (le_of_max_le_left hn) k c, hN₂ n (le_of_max_le_right hn) k c⟩⟩
    · obtain ⟨K₁, hK₁⟩ := hS.2 n c hm.1
      obtain ⟨K₂, hK₂⟩ := hT.2 n c hm.2
      exact ⟨max K₁ K₂, fun k hk s =>
        ⟨hK₁ k (le_of_max_le_left hk) s, hK₂ k (le_of_max_le_right hk) s⟩⟩
  isOpen_sUnion ℱ hℱ := by
    refine ⟨fun s ⟨S, hSℱ, hsS⟩ => ?_, fun n c ⟨S, hSℱ, hmS⟩ => ?_⟩
    · obtain ⟨N, hN⟩ := (hℱ S hSℱ).1 s hsS
      exact ⟨N, fun n hn k c => ⟨S, hSℱ, hN n hn k c⟩⟩
    · obtain ⟨K, hK⟩ := (hℱ S hSℱ).2 n c hmS
      exact ⟨K, fun k hk s => ⟨S, hSℱ, hK k hk s⟩⟩

def poleRegion (side : Bool) : Set Base :=
  { x | x = Base.pole side ∨ ∃ (n k : ℕ) (c : Bool), x = Base.bridge n k side c }

lemma isOpen_poleRegion (side : Bool) : IsOpen (poleRegion side) := by
  refine ⟨fun s hs => ?_, fun n c hm => ?_⟩
  · rcases hs with h | ⟨_, _, _, h⟩
    · cases Base.pole.inj h
      exact ⟨0, fun n _ k c => Or.inr ⟨n, k, c, rfl⟩⟩
    · cases h
  · rcases hm with h | ⟨_, _, _, h⟩ <;> cases h

def midSlice (n : ℕ) (c : Bool) : Set Base :=
  { x | x = Base.mid n c ∨ ∃ (k : ℕ) (s : Bool), x = Base.bridge n k s c }

lemma isOpen_midSlice (n : ℕ) (c : Bool) : IsOpen (midSlice n c) := by
  refine ⟨fun s hs => ?_, fun n' c' hm => ?_⟩
  · rcases hs with h | ⟨_, _, h⟩ <;> cases h
  · rcases hm with h | ⟨_, _, h⟩
    · injection h with hn hc
      subst hn; subst hc
      exact ⟨0, fun k _ s => Or.inr ⟨k, s, rfl⟩⟩
    · cases h

def poleTail (side : Bool) (N : ℕ) : Set Base :=
  { x | x = Base.pole side ∨ ∃ n ≥ N, ∃ (k : ℕ) (c : Bool), x = Base.bridge n k side c }

lemma isOpen_poleTail (side : Bool) (N : ℕ) : IsOpen (poleTail side N) := by
  refine ⟨fun s hs => ?_, fun n c hm => ?_⟩
  · rcases hs with h | ⟨_, _, _, _, h⟩
    · cases Base.pole.inj h
      exact ⟨N, fun n hn k c => Or.inr ⟨n, hn, k, c, rfl⟩⟩
    · cases h
  · rcases hm with h | ⟨_, _, _, _, h⟩ <;> cases h

lemma isOpen_singleton_bridge (n k : ℕ) (s c : Bool) :
    IsOpen ({Base.bridge n k s c} : Set Base) := by
  refine ⟨fun _ h => ?_, fun _ _ h => ?_⟩
  · have h' := Set.mem_singleton_iff.1 h; cases h'
  · have h' := Set.mem_singleton_iff.1 h; cases h'

lemma isOpen_compl_bridge (n k : ℕ) (s c : Bool) :
    IsOpen ({Base.bridge n k s c}ᶜ : Set Base) :=
  ⟨fun _ _ => ⟨n + 1, fun m hm _ _ h => by injection Set.mem_singleton_iff.1 h; omega⟩,
    fun _ _ _ => ⟨k + 1, fun l hl _ h => by injection Set.mem_singleton_iff.1 h; omega⟩⟩

/-- `Base` is a Hausdorff topological space. -/
instance instT2SpaceBase : T2Space Base := by
  refine ⟨fun x y hxy => ?_⟩
  cases x with
  | bridge n k s c =>
    exact ⟨{Base.bridge n k s c}, {Base.bridge n k s c}ᶜ,
      isOpen_singleton_bridge n k s c, isOpen_compl_bridge n k s c,
      rfl, fun h => hxy (Set.mem_singleton_iff.1 h).symm, disjoint_compl_right⟩
  | pole s =>
    cases y with
    | pole s' =>
      refine ⟨poleRegion s, poleRegion s', isOpen_poleRegion s, isOpen_poleRegion s',
        Or.inl rfl, Or.inl rfl, Set.disjoint_left.2 ?_⟩
      rintro z (rfl | ⟨n, k, c, rfl⟩) (h | ⟨n', k', c', h⟩)
      · exact hxy h
      · cases h
      · cases h
      · injection h with _ _ hs _; exact hxy (by rw [hs])
    | mid n c =>
      refine ⟨poleTail s (n + 1), midSlice n c, isOpen_poleTail s (n + 1), isOpen_midSlice n c,
        Or.inl rfl, Or.inl rfl, Set.disjoint_left.2 ?_⟩
      rintro z (rfl | ⟨m, hm, k, c', rfl⟩) (h | ⟨k', s', h⟩)
      · cases h
      · cases h
      · cases h
      · injection h; omega
    | bridge n k s' c =>
      exact ⟨{Base.bridge n k s' c}ᶜ, {Base.bridge n k s' c},
        isOpen_compl_bridge n k s' c, isOpen_singleton_bridge n k s' c,
        fun h => hxy (Set.mem_singleton_iff.1 h), rfl, disjoint_compl_left⟩
  | mid n c =>
    cases y with
    | pole s =>
      refine ⟨midSlice n c, poleTail s (n + 1), isOpen_midSlice n c, isOpen_poleTail s (n + 1),
        Or.inl rfl, Or.inl rfl, Set.disjoint_left.2 ?_⟩
      rintro z (rfl | ⟨k, s', rfl⟩) (h | ⟨m, hm, k', c', h⟩)
      · cases h
      · cases h
      · cases h
      · injection h; omega
    | mid n' c' =>
      refine ⟨midSlice n c, midSlice n' c', isOpen_midSlice n c, isOpen_midSlice n' c',
        Or.inl rfl, Or.inl rfl, Set.disjoint_left.2 ?_⟩
      rintro z (rfl | ⟨k, s, rfl⟩) (h | ⟨k', s', h⟩)
      · exact hxy h
      · cases h
      · cases h
      · injection h with hn _ _ hc; exact hxy (by rw [hn, hc])
    | bridge n' k s c' =>
      exact ⟨{Base.bridge n' k s c'}ᶜ, {Base.bridge n' k s c'},
        isOpen_compl_bridge n' k s c', isOpen_singleton_bridge n' k s c',
        fun h => hxy (Set.mem_singleton_iff.1 h), rfl, disjoint_compl_left⟩

/-- The two-element open cover `cover : Bool → Opens Base`. -/
def cover (chart : Bool) : Opens Base where
  carrier := { x | ∀ n : ℕ, x ≠ Base.mid n (!chart) }
  is_open' := ⟨fun _ _ => ⟨0, fun _ _ _ _ _ h => by cases h⟩,
    fun _ _ _ => ⟨0, fun _ _ _ _ h => by cases h⟩⟩

lemma mem_cover_pole (chart side : Bool) : Base.pole side ∈ cover chart :=
  fun _ h => by cases h

lemma mem_cover_mid (chart : Bool) (n : ℕ) : Base.mid n chart ∈ cover chart :=
  fun _ h => by injection h with _ hc; cases chart <;> cases hc

lemma mem_cover_bridge (chart : Bool) (n k : ℕ) (s c : Bool) :
    Base.bridge n k s c ∈ cover chart :=
  fun _ h => by cases h

lemma cover_covers (b : Base) : ∃ i : Bool, b ∈ cover i := by
  cases b with
  | pole s => exact ⟨false, mem_cover_pole false s⟩
  | mid n c => exact ⟨c, mem_cover_mid c n⟩
  | bridge n k s c => exact ⟨false, mem_cover_bridge false n k s c⟩

lemma mem_cechOpen_iff {B ι : Type} [TopologicalSpace B] {U : ι → Opens B}
    {n : SimplexCategory} {α : Fin (n.len + 1) → ι} {x : B} :
    x ∈ cechOpen U n α ↔ ∀ j : Fin (n.len + 1), x ∈ U (α j) := by
  change x ∈ (⨅ j : Fin (n.len + 1), U (α j) : Opens B) ↔ _
  rw [← SetLike.mem_coe, Opens.coe_iInf, Set.mem_iInter]
  rfl

/-- On any open set `V` containing `cover chart`, every continuous map into a metric space agrees
at `pole false` and `pole true`. -/
lemma eq_at_poles_of_cover_le {M : Type} [MetricSpace M] {V : Opens Base} {chart : Bool}
    (hV : cover chart ≤ V) (g : C(V, M)) :
    g ⟨Base.pole false, hV (mem_cover_pole chart false)⟩ =
      g ⟨Base.pole true, hV (mem_cover_pole chart true)⟩ := by
  by_contra hne
  let p₀ : V := ⟨Base.pole false, hV (mem_cover_pole chart false)⟩
  let p₁ : V := ⟨Base.pole true, hV (mem_cover_pole chart true)⟩
  let ε : ℝ := dist (g p₀) (g p₁) / 4
  have hε : 0 < ε := div_pos (dist_pos.2 hne) (by norm_num)
  have openPull : ∀ (y : M) (r : ℝ),
      IsOpen { x : Base | ∃ hx : x ∈ V, g ⟨x, hx⟩ ∈ Metric.ball y r } := by
    intro y r
    obtain ⟨W, hW, hWpre⟩ := isOpen_induced_iff.1 (Metric.isOpen_ball.preimage g.continuous)
    convert hW.inter V.2 using 1
    ext x
    refine ⟨fun ⟨hx, hgx⟩ => ⟨?_, hx⟩, fun ⟨hxW, hxV⟩ => ⟨hxV, ?_⟩⟩
    · have : (⟨x, hx⟩ : V) ∈ Subtype.val ⁻¹' W := by rw [hWpre]; exact hgx
      exact this
    · have : (⟨x, hxV⟩ : V) ∈ g ⁻¹' Metric.ball y r := by rw [← hWpre]; exact hxW
      exact this
  obtain ⟨N₀, hN₀⟩ := (openPull (g p₀) ε).1 false ⟨p₀.2, Metric.mem_ball_self hε⟩
  obtain ⟨N₁, hN₁⟩ := (openPull (g p₁) ε).1 true ⟨p₁.2, Metric.mem_ball_self hε⟩
  let n : ℕ := max N₀ N₁
  let m : V := ⟨Base.mid n chart, hV (mem_cover_mid chart n)⟩
  obtain ⟨K, hK⟩ := (openPull (g m) ε).2 n chart ⟨m.2, Metric.mem_ball_self hε⟩
  let b₀ : V := ⟨Base.bridge n K false chart, hV (mem_cover_bridge chart n K false chart)⟩
  let b₁ : V := ⟨Base.bridge n K true chart, hV (mem_cover_bridge chart n K true chart)⟩
  obtain ⟨_, hd₀⟩ := hN₀ n (le_max_left _ _) K chart
  obtain ⟨_, hd₁⟩ := hN₁ n (le_max_right _ _) K chart
  obtain ⟨_, hdm₀⟩ := hK K le_rfl false
  obtain ⟨_, hdm₁⟩ := hK K le_rfl true
  have hd₀' : dist (g p₀) (g b₀) < ε := by rw [dist_comm]; exact Metric.mem_ball.1 hd₀
  have hd₁' : dist (g b₁) (g p₁) < ε := Metric.mem_ball.1 hd₁
  have hdm₀' : dist (g b₀) (g m) < ε := Metric.mem_ball.1 hdm₀
  have hdm₁' : dist (g m) (g b₁) < ε := by rw [dist_comm]; exact Metric.mem_ball.1 hdm₁
  have htri : dist (g p₀) (g p₁) ≤
      (dist (g p₀) (g b₀) + dist (g b₀) (g m)) +
      (dist (g m) (g b₁) + dist (g b₁) (g p₁)) :=
    (dist_triangle (g p₀) (g m) (g p₁)).trans
      (add_le_add (dist_triangle _ _ _) (dist_triangle _ _ _))
  have h4 : 4 * ε = dist (g p₀) (g p₁) := by dsimp [ε]; ring
  linarith

lemma mem_poleRegion_of_mem_both {x : Base} (h₀ : x ∈ cover false) (h₁ : x ∈ cover true) :
    x ∈ poleRegion false ∨ x ∈ poleRegion true := by
  cases x with
  | pole s => cases s <;> [exact Or.inl (Or.inl rfl); exact Or.inr (Or.inl rfl)]
  | mid n c => cases c <;> [exact absurd rfl (h₁ n); exact absurd rfl (h₀ n)]
  | bridge n k s c =>
    cases s
    · exact Or.inl (Or.inr ⟨n, k, c, rfl⟩)
    · exact Or.inr (Or.inr ⟨n, k, c, rfl⟩)

lemma disjoint_poleRegions : Disjoint (poleRegion false) (poleRegion true) := by
  refine Set.disjoint_left.2 ?_
  rintro x (rfl | ⟨n, k, c, rfl⟩) (h | ⟨n', k', c', h⟩) <;> cases h

abbrev Total : Type := Base × Circle

def proj : Total → Base := Prod.fst

lemma isHurewiczFibration_proj : IsHurewiczFibration proj :=
  ⟨continuous_fst, fun _ _ f H hH =>
    ⟨⟨fun zt => (H zt, (f zt.1).2),
        H.continuous.prodMk (continuous_snd.comp (f.continuous.comp continuous_fst))⟩,
      fun z => Prod.ext (hH z) rfl, fun _ _ => rfl⟩⟩

noncomputable def tupleWeight {m : ℕ} (β : Fin (m + 1) → Bool) : ℝ :=
  if (∀ i, β i = false) then 0
  else if (∀ i, β i = true) then 1
  else (1 / 2 : ℝ)

noncomputable def overVertexWeight {n : SimplexCategory} (α : Fin (n.len + 1) → Bool)
    (u : Over n) : ℝ :=
  tupleWeight (fun i : Fin (u.left.len + 1) => α (u.hom.toOrderHom i))

noncomputable def phaseSimplexHom {n : SimplexCategory} (α : Fin (n.len + 1) → Bool)
    {k : SimplexCategory} (x : (nerve (Over n)).obj (op k)) :
    SimplexCategory.toTop.{0}.obj k ⟶ TopCat.of ℝ :=
  TopCat.ofHom
    ⟨fun t : ULift (stdSimplex ℝ (Fin (k.len + 1))) =>
        ∑ r : Fin (k.len + 1), t.down.1 r * overVertexWeight α (x.obj r),
      continuous_finsetSum Finset.univ (fun r _ =>
        ((continuous_apply r).comp (continuous_subtype_val.comp continuous_uliftDown)).mul
          continuous_const)⟩

noncomputable def phaseSSetMap (n : SimplexCategory) (α : Fin (n.len + 1) → Bool) :
    nerve (Over n) ⟶ TopCat.toSSet.{0}.obj (TopCat.of ℝ) where
  app k := TypeCat.ofHom (fun x => ULift.up (phaseSimplexHom α x))
  naturality {k l} φ := by
    ext x
    apply ULift.ext
    apply TopCat.ext
    intro t
    have hlhs : ((phaseSimplexHom α ((nerve (Over n)).map φ x)).hom t) =
        ∑ i : Fin (l.unop.len + 1),
          t.down.1 i * overVertexWeight α (x.obj (φ.unop.toOrderHom i)) := rfl
    have hrhs : (((SimplexCategory.toTop.{0}.map φ.unop) ≫ phaseSimplexHom α x).hom t) =
        ∑ j : Fin (k.unop.len + 1),
          (∑ i ∈ Finset.univ.filter (fun i => φ.unop.toOrderHom i = j), t.down.1 i) *
            overVertexWeight α (x.obj j) := by
      change (∑ j : Fin (k.unop.len + 1),
          (stdSimplex.map φ.unop.toOrderHom t.down).1 j * overVertexWeight α (x.obj j)) = _
      simp only [stdSimplex.map, FunOnFinite.linearMap_apply_apply]
      rfl
    change (phaseSimplexHom α ((nerve (Over n)).map φ x)).hom t =
      ((SimplexCategory.toTop.{0}.map φ.unop) ≫ phaseSimplexHom α x).hom t
    rw [hlhs, hrhs]
    have hfib := (Finset.sum_fiberwise_of_maps_to
      (s := Finset.univ) (t := Finset.univ)
      (g := fun i : Fin (l.unop.len + 1) => φ.unop.toOrderHom i)
      (fun _ _ => Finset.mem_univ _)
      (fun i => t.down.1 i * overVertexWeight α (x.obj (φ.unop.toOrderHom i)))).symm
    rw [hfib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl (fun i hi => by rw [(Finset.mem_filter.1 hi).2])

noncomputable def phaseMap (n : SimplexCategory) (α : Fin (n.len + 1) → Bool) :
    C(overNerveRealization n, ℝ) :=
  ((sSetTopAdj.{0}.homEquiv (nerve (Over n)) (TopCat.of ℝ)).symm (phaseSSetMap n α)).hom

lemma phaseMap_naturality {m n : SimplexCategory} (θ : m ⟶ n)
    (α : Fin (n.len + 1) → Bool) (z : overNerveRealization m) :
    phaseMap n α (overNerveRealizationMap θ z) =
      phaseMap m (fun i => α (θ.toOrderHom i)) z := by
  have hsset : nerveMap (Over.map θ) ≫ phaseSSetMap n α =
      phaseSSetMap m (fun i => α (θ.toOrderHom i)) := by
    apply NatTrans.ext
    funext k
    ext x
    apply ULift.ext
    apply TopCat.ext
    intro t
    rfl
  have hadj := sSetTopAdj.{0}.homEquiv_naturality_left_symm
    (nerveMap (Over.map θ)) (phaseSSetMap n α)
  rw [hsset] at hadj
  exact ConcreteCategory.congr_hom hadj.symm z

lemma phaseMap_of_const_false (n : SimplexCategory) (α : Fin (n.len + 1) → Bool)
    (hα : ∀ j, α j = false) (z : overNerveRealization n) :
    phaseMap n α z = 0 := by
  have hEq : phaseSSetMap n α =
      (sSetTopAdj.{0}.homEquiv (nerve (Over n)) (TopCat.of ℝ))
        (TopCat.ofHom (ContinuousMap.const (overNerveRealization n) (0 : ℝ))) := by
    apply NatTrans.ext
    funext k
    ext x
    apply ULift.ext
    apply TopCat.ext
    intro t
    have hw : ∀ r : Fin (k.unop.len + 1), overVertexWeight α (x.obj r) = 0 := by
      intro r; simp [overVertexWeight, tupleWeight, hα]
    change (∑ r : Fin (k.unop.len + 1), t.down.1 r * overVertexWeight α (x.obj r)) = 0
    simp [hw]
  change ((sSetTopAdj.{0}.homEquiv _ _).symm (phaseSSetMap n α)).hom z = 0
  rw [hEq, Equiv.symm_apply_apply]
  rfl

lemma phaseMap_of_const_true (n : SimplexCategory) (α : Fin (n.len + 1) → Bool)
    (hα : ∀ j, α j = true) (z : overNerveRealization n) :
    phaseMap n α z = 1 := by
  have hEq : phaseSSetMap n α =
      (sSetTopAdj.{0}.homEquiv (nerve (Over n)) (TopCat.of ℝ))
        (TopCat.ofHom (ContinuousMap.const (overNerveRealization n) (1 : ℝ))) := by
    apply NatTrans.ext
    funext k
    ext x
    apply ULift.ext
    apply TopCat.ext
    intro t
    have hw : ∀ r : Fin (k.unop.len + 1), overVertexWeight α (x.obj r) = 1 := by
      intro r
      simp [overVertexWeight, tupleWeight, hα]
    change (∑ r : Fin (k.unop.len + 1), t.down.1 r * overVertexWeight α (x.obj r)) = 1
    simp [hw, t.down.2.2]
  change ((sSetTopAdj.{0}.homEquiv _ _).symm (phaseSSetMap n α)).hom z = 1
  rw [hEq, Equiv.symm_apply_apply]
  rfl

noncomputable def twistFiber (n : SimplexCategory) (α : Fin (n.len + 1) → Bool)
    (z : overNerveRealization n) (x : Base) : Circle :=
  by
    classical
    exact if x ∈ poleRegion false then Circle.exp (2 * Real.pi * phaseMap n α z) else 1

lemma twistFiber_of_const_false (n : SimplexCategory) (α : Fin (n.len + 1) → Bool)
    (hα : ∀ j, α j = false) (z : overNerveRealization n) (x : Base) :
    twistFiber n α z x = 1 := by
  classical
  simp [twistFiber, phaseMap_of_const_false n α hα z]

lemma twistFiber_of_const_true (n : SimplexCategory) (α : Fin (n.len + 1) → Bool)
    (hα : ∀ j, α j = true) (z : overNerveRealization n) (x : Base) :
    twistFiber n α z x = 1 := by
  classical
  simp [twistFiber, phaseMap_of_const_true n α hα z, Circle.exp_two_pi]

lemma continuous_twistFiber_uncurry (n : SimplexCategory) (α : Fin (n.len + 1) → Bool) :
    Continuous (fun p : overNerveRealization n × cechOpen cover n α =>
      twistFiber n α p.1 p.2.1) := by
  by_cases hfalse : ∀ j, α j = false
  · have hfn : (fun p : overNerveRealization n × cechOpen cover n α =>
        twistFiber n α p.1 p.2.1) = fun _ => (1 : Circle) :=
      funext (fun p => twistFiber_of_const_false n α hfalse p.1 p.2.1)
    rw [hfn]; exact continuous_const
  · by_cases htrue : ∀ j, α j = true
    · have hfn : (fun p : overNerveRealization n × cechOpen cover n α =>
          twistFiber n α p.1 p.2.1) = fun _ => (1 : Circle) :=
        funext (fun p => twistFiber_of_const_true n α htrue p.1 p.2.1)
      rw [hfn]; exact continuous_const
    · have hex0 : ∃ j, α j ≠ false := not_forall.1 hfalse
      have hex1 : ∃ j, α j ≠ true := not_forall.1 htrue
      obtain ⟨j₀, hj₀⟩ := hex0
      obtain ⟨j₁, hj₁⟩ := hex1
      have hj₀' : α j₀ = true := by generalize α j₀ = b at hj₀; cases b <;> simp_all
      have hj₁' : α j₁ = false := by generalize α j₁ = b at hj₁; cases b <;> simp_all
      rw [continuous_iff_continuousAt]
      intro ⟨z, x⟩
      have hx₀ : x.1 ∈ cover false := by
        have := (mem_cechOpen_iff.1 x.2) j₁; rwa [hj₁'] at this
      have hx₁ : x.1 ∈ cover true := by
        have := (mem_cechOpen_iff.1 x.2) j₀; rwa [hj₀'] at this
      rcases mem_poleRegion_of_mem_both hx₀ hx₁ with hL | hR
      · have hopen : IsOpen ((Set.univ : Set (overNerveRealization n)) ×ˢ
            ((Subtype.val : cechOpen cover n α → Base) ⁻¹' poleRegion false)) :=
          isOpen_univ.prod ((isOpen_poleRegion false).preimage continuous_subtype_val)
        have hcont : Continuous (fun p : overNerveRealization n × cechOpen cover n α =>
            Circle.exp (2 * Real.pi * phaseMap n α p.1)) :=
          Circle.exp.continuous.comp
            (continuous_const.mul ((phaseMap n α).continuous.comp continuous_fst))
        refine hcont.continuousAt.congr_of_eventuallyEq ?_
        filter_upwards [hopen.mem_nhds ⟨trivial, hL⟩] with q hq
        have hqL : q.2.1 ∈ poleRegion false := hq.2
        unfold twistFiber
        exact if_pos hqL
      · have hopen : IsOpen ((Set.univ : Set (overNerveRealization n)) ×ˢ
            ((Subtype.val : cechOpen cover n α → Base) ⁻¹' poleRegion true)) :=
          isOpen_univ.prod ((isOpen_poleRegion true).preimage continuous_subtype_val)
        have hconst1 : Continuous (fun _ : overNerveRealization n × cechOpen cover n α =>
            (1 : Circle)) := continuous_const
        refine hconst1.continuousAt.congr_of_eventuallyEq ?_
        filter_upwards [hopen.mem_nhds ⟨trivial, hR⟩] with q hq
        have hnotL : q.2.1 ∉ poleRegion false :=
          Set.disjoint_right.1 disjoint_poleRegions hq.2
        unfold twistFiber
        exact if_neg hnotL

noncomputable def twistHolim :
    CosimplicialHolim (cechSectionCosimplicial proj cover) :=
  ⟨fun n =>
    ⟨fun z α =>
      ⟨⟨fun x => (x.1, twistFiber n α z x.1),
        continuous_subtype_val.prodMk
          ((continuous_twistFiber_uncurry n α).comp (Continuous.prodMk_right z))⟩,
        fun _ => rfl⟩,
      continuous_pi (fun α =>
        Continuous.subtype_mk
          (ContinuousMap.continuous_of_continuous_uncurry _
            ((continuous_subtype_val.comp continuous_snd).prodMk
              (continuous_twistFiber_uncurry n α))) _)⟩,
    fun m n θ z => by
      funext α
      apply Subtype.ext
      apply ContinuousMap.ext
      intro x
      refine Prod.ext rfl ?_
      change twistFiber m (fun i => α (θ.toOrderHom i)) z x.1 =
        twistFiber n α (overNerveRealizationMap θ z) x.1
      unfold twistFiber
      rw [phaseMap_naturality]⟩

/-! ### Simplex inclusions into `|N(Over n)|` and winding-number obstruction on `π₀` -/

abbrev mkS (k : ℕ) : SimplexCategory := SimplexCategory.mk k

noncomputable def nerveSimplexMap {n : SimplexCategory} {k : ℕ}
    (x : (nerve (Over n)).obj (op (mkS k))) :
    C(stdSimplex ℝ (Fin (k + 1)), overNerveRealization n) :=
  (((sSetTopAdj.{0}.unit.app (nerve (Over n))).app (op (mkS k)) x).down).hom.comp
    ⟨ULift.up, continuous_uliftUp⟩

lemma phaseMap_nerveSimplexMap {n : SimplexCategory} (α : Fin (n.len + 1) → Bool)
    {k : ℕ} (x : (nerve (Over n)).obj (op (mkS k))) (t : stdSimplex ℝ (Fin (k + 1))) :
    phaseMap n α (nerveSimplexMap x t) =
      ∑ r : Fin (k + 1), t.1 r * overVertexWeight α (x.obj r) := by
  have hunit : sSetTopAdj.{0}.unit.app (nerve (Over n)) ≫
      TopCat.toSSet.{0}.map ((sSetTopAdj.{0}.homEquiv _ _).symm (phaseSSetMap n α)) =
      phaseSSetMap n α := by
    have h1 := (sSetTopAdj.{0}.homEquiv (nerve (Over n)) (TopCat.of ℝ)).apply_symm_apply
      (phaseSSetMap n α)
    rwa [Adjunction.homEquiv_unit] at h1
  have happ := congr_arg ULift.down
    (ConcreteCategory.congr_hom (NatTrans.congr_app hunit (op (mkS k))) x)
  exact ConcreteCategory.congr_hom happ (ULift.up t)

lemma nerveSimplexMap_face {n : SimplexCategory} {l k : ℕ} (φ : mkS l ⟶ mkS k)
    (x : (nerve (Over n)).obj (op (mkS k))) (t : stdSimplex ℝ (Fin (l + 1))) :
    nerveSimplexMap ((nerve (Over n)).map φ.op x) t =
      nerveSimplexMap x (stdSimplex.map φ.toOrderHom t) := by
  have hnat := congr_arg ULift.down (ConcreteCategory.congr_hom
    ((sSetTopAdj.{0}.unit.app (nerve (Over n))).naturality φ.op) x)
  exact ConcreteCategory.congr_hom hnat (ULift.up t)

lemma overNerveRealizationMap_nerveSimplexMap {m n : SimplexCategory} (θ : m ⟶ n)
    {k : ℕ} (x : (nerve (Over m)).obj (op (mkS k))) (t : stdSimplex ℝ (Fin (k + 1))) :
    overNerveRealizationMap θ (nerveSimplexMap x t) =
      nerveSimplexMap ((nerveMap (Over.map θ)).app (op (mkS k)) x) t := by
  have hnat := congr_arg ULift.down (ConcreteCategory.congr_hom
    (NatTrans.congr_app (sSetTopAdj.{0}.unit.naturality (nerveMap (Over.map θ))) (op (mkS k))) x)
  exact (ConcreteCategory.congr_hom hnat (ULift.up t)).symm

def intervalToSimplex : C(unitInterval, stdSimplex ℝ (Fin 2)) :=
  ⟨fun u => ⟨![1 - (u : ℝ), (u : ℝ)],
    fun i => by
      fin_cases i
      · exact sub_nonneg.2 u.2.2
      · exact u.2.1,
    by simp [Fin.sum_univ_two]⟩,
    Continuous.subtype_mk
      (continuous_pi (fun i => by
        fin_cases i
        · exact continuous_const.sub continuous_subtype_val
        · exact continuous_subtype_val)) _⟩

def ptSimplex : stdSimplex ℝ (Fin 1) :=
  ⟨fun _ => 1, fun _ => zero_le_one, by simp⟩

lemma stdSimplex_map_δ1_pt :
    stdSimplex.map (SimplexCategory.δ (n := 0) (1 : Fin 2)).toOrderHom ptSimplex =
      intervalToSimplex 0 := by
  apply Subtype.ext
  funext i
  fin_cases i
  · simp [stdSimplex.map, FunOnFinite.linearMap_apply_apply, ptSimplex, intervalToSimplex,
      SimplexCategory.δ]
    rfl
  · simp [stdSimplex.map, FunOnFinite.linearMap_apply_apply, ptSimplex, intervalToSimplex,
      SimplexCategory.δ]

lemma stdSimplex_map_δ0_pt :
    stdSimplex.map (SimplexCategory.δ (n := 0) (0 : Fin 2)).toOrderHom ptSimplex =
      intervalToSimplex 1 := by
  apply Subtype.ext
  funext i
  fin_cases i
  · simp [stdSimplex.map, FunOnFinite.linearMap_apply_apply, ptSimplex, intervalToSimplex,
      SimplexCategory.δ]
  · simp [stdSimplex.map, FunOnFinite.linearMap_apply_apply, ptSimplex, intervalToSimplex,
      SimplexCategory.δ]
    rfl

def vtxId0 : (nerve (Over (mkS 0))).obj (op (mkS 0)) :=
  ComposableArrows.mk₀ (Over.mk (𝟙 (mkS 0)))

def edgeOver1 (i : Fin 2) : (nerve (Over (mkS 1))).obj (op (mkS 1)) :=
  ComposableArrows.mk₁
    (@Over.homMk _ _ (mkS 1) (Over.mk (SimplexCategory.δ (n := 0) i)) (Over.mk (𝟙 (mkS 1)))
      (SimplexCategory.δ (n := 0) i) (Category.comp_id _))

noncomputable def pathEdge0 : C(unitInterval, overNerveRealization (mkS 1)) :=
  (nerveSimplexMap (edgeOver1 1)).comp intervalToSimplex

noncomputable def pathEdge1 : C(unitInterval, overNerveRealization (mkS 1)) :=
  (nerveSimplexMap (edgeOver1 0)).comp intervalToSimplex

lemma pathEdge0_one_eq_pathEdge1_one : pathEdge0 1 = pathEdge1 1 := by
  change nerveSimplexMap (edgeOver1 1) (intervalToSimplex 1) =
    nerveSimplexMap (edgeOver1 0) (intervalToSimplex 1)
  rw [← stdSimplex_map_δ0_pt,
    ← nerveSimplexMap_face (SimplexCategory.δ (n := 0) (0 : Fin 2)) (edgeOver1 1) ptSimplex,
    ← nerveSimplexMap_face (SimplexCategory.δ (n := 0) (0 : Fin 2)) (edgeOver1 0) ptSimplex]
  exact congr_arg (fun y => nerveSimplexMap y ptSimplex) (ComposableArrows.ext₀ rfl)

lemma pathEdge0_zero :
    pathEdge0 0 =
      overNerveRealizationMap (SimplexCategory.δ (n := 0) (1 : Fin 2))
        (nerveSimplexMap vtxId0 ptSimplex) := by
  change nerveSimplexMap (edgeOver1 1) (intervalToSimplex 0) = _
  rw [← stdSimplex_map_δ1_pt,
    ← nerveSimplexMap_face (SimplexCategory.δ (n := 0) (1 : Fin 2)) (edgeOver1 1) ptSimplex,
    overNerveRealizationMap_nerveSimplexMap]
  refine congr_arg (fun y => nerveSimplexMap y ptSimplex) (ComposableArrows.ext₀ ?_)
  change Over.mk (SimplexCategory.δ (n := 0) (1 : Fin 2)) =
    Over.mk (𝟙 (mkS 0) ≫ SimplexCategory.δ (n := 0) (1 : Fin 2))
  rw [Category.id_comp]

lemma pathEdge1_zero :
    pathEdge1 0 =
      overNerveRealizationMap (SimplexCategory.δ (n := 0) (0 : Fin 2))
        (nerveSimplexMap vtxId0 ptSimplex) := by
  change nerveSimplexMap (edgeOver1 0) (intervalToSimplex 0) = _
  rw [← stdSimplex_map_δ1_pt,
    ← nerveSimplexMap_face (SimplexCategory.δ (n := 0) (1 : Fin 2)) (edgeOver1 0) ptSimplex,
    overNerveRealizationMap_nerveSimplexMap]
  refine congr_arg (fun y => nerveSimplexMap y ptSimplex) (ComposableArrows.ext₀ ?_)
  change Over.mk (SimplexCategory.δ (n := 0) (0 : Fin 2)) =
    Over.mk (𝟙 (mkS 0) ≫ SimplexCategory.δ (n := 0) (0 : Fin 2))
  rw [Category.id_comp]

def α01 : Fin 2 → Bool
  | ⟨0, _⟩ => false
  | ⟨1, _⟩ => true

lemma mem_cechOpen_α01_pole (side : Bool) : Base.pole side ∈ cechOpen cover (mkS 1) α01 :=
  mem_cechOpen_iff.2 (fun j => mem_cover_pole (α01 j) side)

noncomputable def poleRatio
    (Ψ : CosimplicialHolim (cechSectionCosimplicial proj cover))
    (z : overNerveRealization (mkS 1)) : Circle :=
  (((Ψ.1 (mkS 1) z α01).1 ⟨Base.pole false, mem_cechOpen_α01_pole false⟩).2) *
    (((Ψ.1 (mkS 1) z α01).1 ⟨Base.pole true, mem_cechOpen_α01_pole true⟩).2)⁻¹

lemma continuous_poleRatio_along_path
    (P : C(unitInterval, CosimplicialHolim (cechSectionCosimplicial proj cover)))
    (γ : C(unitInterval, overNerveRealization (mkS 1))) :
    Continuous (fun ru : unitInterval × unitInterval => poleRatio (P ru.1) (γ ru.2)) := by
  have evalPole : ∀ side : Bool, Continuous
      (fun ru : unitInterval × unitInterval =>
        (((P ru.1).1 (mkS 1) (γ ru.2) α01).1
          ⟨Base.pole side, mem_cechOpen_α01_pole side⟩).2) := by
    intro side
    have hpull : Continuous (fun r : unitInterval => ((P r).1 (mkS 1)).comp γ) :=
      (ContinuousMap.continuous_precomp γ).comp
        ((continuous_apply (mkS 1)).comp (continuous_subtype_val.comp P.continuous))
    have hev : Continuous (fun ru : unitInterval × unitInterval =>
        (((P ru.1).1 (mkS 1)).comp γ) ru.2) :=
      continuous_eval.comp (hpull.prodMap continuous_id)
    have hsec : Continuous (fun ru : unitInterval × unitInterval =>
        ((P ru.1).1 (mkS 1) (γ ru.2) α01).1) :=
      continuous_subtype_val.comp ((continuous_apply α01).comp hev)
    exact continuous_snd.comp
      ((continuous_eval_const (⟨Base.pole side, mem_cechOpen_α01_pole side⟩ :
        cechOpen cover (mkS 1) α01)).comp hsec)
  exact (evalPole false).mul (evalPole true).inv

lemma poleRatio_at_edge0_zero
    (Ψ : CosimplicialHolim (cechSectionCosimplicial proj cover)) :
    poleRatio Ψ (pathEdge0 0) = 1 := by
  rw [pathEdge0_zero]
  have hnat := Ψ.2 (SimplexCategory.δ (n := 0) (1 : Fin 2)) (nerveSimplexMap vtxId0 ptSimplex)
  let β : Fin 1 → Bool := fun i => α01 ((SimplexCategory.δ (n := 0) (1 : Fin 2)).toOrderHom i)
  have hβ0 : β 0 = false := rfl
  have hcov : cover false ≤ cechOpen cover (mkS 0) β :=
    le_iInf (fun i => by fin_cases i; change cover false ≤ cover (β 0); rw [hβ0])
  let sec := Ψ.1 (mkS 0) (nerveSimplexMap vtxId0 ptSimplex) β
  let g : C(cechOpen cover (mkS 0) β, Circle) :=
    ⟨fun x => (sec.1 x).2, continuous_snd.comp sec.1.continuous⟩
  have heq := eq_at_poles_of_cover_le hcov g
  unfold poleRatio
  rw [← hnat]
  change g ⟨Base.pole false, hcov (mem_cover_pole false false)⟩ *
    (g ⟨Base.pole true, hcov (mem_cover_pole false true)⟩)⁻¹ = 1
  rw [heq, mul_inv_cancel]

lemma poleRatio_at_edge1_zero
    (Ψ : CosimplicialHolim (cechSectionCosimplicial proj cover)) :
    poleRatio Ψ (pathEdge1 0) = 1 := by
  rw [pathEdge1_zero]
  have hnat := Ψ.2 (SimplexCategory.δ (n := 0) (0 : Fin 2)) (nerveSimplexMap vtxId0 ptSimplex)
  let β : Fin 1 → Bool := fun i => α01 ((SimplexCategory.δ (n := 0) (0 : Fin 2)).toOrderHom i)
  have hβ0 : β 0 = true := rfl
  have hcov : cover true ≤ cechOpen cover (mkS 0) β :=
    le_iInf (fun i => by fin_cases i; change cover true ≤ cover (β 0); rw [hβ0])
  let sec := Ψ.1 (mkS 0) (nerveSimplexMap vtxId0 ptSimplex) β
  let g : C(cechOpen cover (mkS 0) β, Circle) :=
    ⟨fun x => (sec.1 x).2, continuous_snd.comp sec.1.continuous⟩
  have heq := eq_at_poles_of_cover_le hcov g
  unfold poleRatio
  rw [← hnat]
  change g ⟨Base.pole false, hcov (mem_cover_pole true false)⟩ *
    (g ⟨Base.pole true, hcov (mem_cover_pole true true)⟩)⁻¹ = 1
  rw [heq, mul_inv_cancel]

lemma poleRatio_comparison (s : GlobalSectionSpace proj) (z : overNerveRealization (mkS 1)) :
    poleRatio (sectionHolimComparison proj cover s) z = 1 := by
  let g : C((⊤ : Opens Base), Circle) :=
    ⟨fun x => (s.1 x.1).2, continuous_snd.comp (s.1.continuous.comp continuous_subtype_val)⟩
  have hcov : cover false ≤ (⊤ : Opens Base) := fun _ _ => trivial
  have heq : (s.1 (Base.pole false)).2 = (s.1 (Base.pole true)).2 :=
    eq_at_poles_of_cover_le hcov g
  change (s.1 (Base.pole false)).2 * ((s.1 (Base.pole true)).2)⁻¹ = 1
  rw [heq, mul_inv_cancel]

lemma poleRatio_twistHolim (z : overNerveRealization (mkS 1)) :
    poleRatio twistHolim z = Circle.exp (2 * Real.pi * phaseMap (mkS 1) α01 z) := by
  have hL : Base.pole false ∈ poleRegion false := Or.inl rfl
  have hR : Base.pole true ∉ poleRegion false :=
    Set.disjoint_right.1 disjoint_poleRegions (Or.inl rfl)
  change twistFiber (mkS 1) α01 z (Base.pole false) *
    (twistFiber (mkS 1) α01 z (Base.pole true))⁻¹ = _
  unfold twistFiber
  rw [if_pos hL, if_neg hR, inv_one, mul_one]

lemma phaseMap_pathEdge0 (u : unitInterval) :
    phaseMap (mkS 1) α01 (pathEdge0 u) = (u : ℝ) / 2 := by
  change phaseMap (mkS 1) α01 (nerveSimplexMap (edgeOver1 1) (intervalToSimplex u)) = (u : ℝ) / 2
  rw [phaseMap_nerveSimplexMap, Fin.sum_univ_two]
  have hw0 : overVertexWeight α01 ((edgeOver1 1).obj 0) = 0 := by
    have hf : ∀ i : Fin (((edgeOver1 1).obj 0).left.len + 1),
        α01 (((edgeOver1 1).obj 0).hom.toOrderHom i) = false := by
      intro i; fin_cases i; rfl
    unfold overVertexWeight tupleWeight
    rw [if_pos hf]
  have hw1 : overVertexWeight α01 ((edgeOver1 1).obj 1) = (1 / 2 : ℝ) := by
    have hnf : ¬ ∀ i : Fin (((edgeOver1 1).obj 1).left.len + 1),
        α01 (((edgeOver1 1).obj 1).hom.toOrderHom i) = false := fun h => by
      have : α01 1 = false := h 1; cases this
    have hnt : ¬ ∀ i : Fin (((edgeOver1 1).obj 1).left.len + 1),
        α01 (((edgeOver1 1).obj 1).hom.toOrderHom i) = true := fun h => by
      have : α01 0 = true := h 0; cases this
    unfold overVertexWeight tupleWeight
    rw [if_neg hnf, if_neg hnt]
  have ht0 : (intervalToSimplex u).1 0 = 1 - (u : ℝ) := rfl
  have ht1 : (intervalToSimplex u).1 1 = (u : ℝ) := rfl
  rw [ht0, ht1, hw0, hw1]; ring

lemma phaseMap_pathEdge1 (u : unitInterval) :
    phaseMap (mkS 1) α01 (pathEdge1 u) = 1 - (u : ℝ) / 2 := by
  change phaseMap (mkS 1) α01 (nerveSimplexMap (edgeOver1 0) (intervalToSimplex u)) =
    1 - (u : ℝ) / 2
  rw [phaseMap_nerveSimplexMap, Fin.sum_univ_two]
  have hw0 : overVertexWeight α01 ((edgeOver1 0).obj 0) = 1 := by
    have ht : ∀ i : Fin (((edgeOver1 0).obj 0).left.len + 1),
        α01 (((edgeOver1 0).obj 0).hom.toOrderHom i) = true := by
      intro i; fin_cases i; rfl
    have hnf : ¬ ∀ i : Fin (((edgeOver1 0).obj 0).left.len + 1),
        α01 (((edgeOver1 0).obj 0).hom.toOrderHom i) = false := fun h => by
      have := h 0; rw [ht 0] at this; cases this
    unfold overVertexWeight tupleWeight
    rw [if_neg hnf, if_pos ht]
  have hw1 : overVertexWeight α01 ((edgeOver1 0).obj 1) = (1 / 2 : ℝ) := by
    have hnf : ¬ ∀ i : Fin (((edgeOver1 0).obj 1).left.len + 1),
        α01 (((edgeOver1 0).obj 1).hom.toOrderHom i) = false := fun h => by
      have : α01 1 = false := h 1; cases this
    have hnt : ¬ ∀ i : Fin (((edgeOver1 0).obj 1).left.len + 1),
        α01 (((edgeOver1 0).obj 1).hom.toOrderHom i) = true := fun h => by
      have : α01 0 = true := h 0; cases this
    unfold overVertexWeight tupleWeight
    rw [if_neg hnf, if_neg hnt]
  have ht0 : (intervalToSimplex u).1 0 = 1 - (u : ℝ) := rfl
  have ht1 : (intervalToSimplex u).1 1 = (u : ℝ) := rfl
  rw [ht0, ht1, hw0, hw1]; ring

noncomputable def double0Clamp (u : unitInterval) : unitInterval :=
  ⟨min (2 * (u : ℝ)) 1, le_min (by have := u.2.1; linarith) zero_le_one, min_le_right _ _⟩

noncomputable def double1Clamp (u : unitInterval) : unitInterval :=
  ⟨min (2 - 2 * (u : ℝ)) 1, le_min (by have := u.2.2; linarith) zero_le_one, min_le_right _ _⟩

lemma continuous_double0Clamp : Continuous double0Clamp :=
  Continuous.subtype_mk ((continuous_const.mul continuous_subtype_val).min continuous_const) _

lemma continuous_double1Clamp : Continuous double1Clamp :=
  Continuous.subtype_mk
    ((continuous_const.sub (continuous_const.mul continuous_subtype_val)).min continuous_const) _

noncomputable def loopHomotopy
    (P : C(unitInterval, CosimplicialHolim (cechSectionCosimplicial proj cover))) :
    C(unitInterval × unitInterval, Circle) :=
  ⟨fun p =>
      if (p.2 : ℝ) ≤ (1 / 2 : ℝ) then
        poleRatio (P p.1) (pathEdge0 (double0Clamp p.2))
      else
        poleRatio (P p.1) (pathEdge1 (double1Clamp p.2)),
    by
      have hf₀ : Continuous (fun p : unitInterval × unitInterval =>
          poleRatio (P p.1) (pathEdge0 (double0Clamp p.2))) :=
        (continuous_poleRatio_along_path P pathEdge0).comp
          (continuous_fst.prodMk (continuous_double0Clamp.comp continuous_snd))
      have hf₁ : Continuous (fun p : unitInterval × unitInterval =>
          poleRatio (P p.1) (pathEdge1 (double1Clamp p.2))) :=
        (continuous_poleRatio_along_path P pathEdge1).comp
          (continuous_fst.prodMk (continuous_double1Clamp.comp continuous_snd))
      refine Continuous.if_le hf₀ hf₁ (continuous_subtype_val.comp continuous_snd)
        continuous_const (fun p hp => ?_)
      have he0 : double0Clamp p.2 = 1 :=
        Subtype.ext (by change min (2 * (p.2 : ℝ)) 1 = 1; rw [hp]; norm_num)
      have he1 : double1Clamp p.2 = 1 :=
        Subtype.ext (by change min (2 - 2 * (p.2 : ℝ)) 1 = 1; rw [hp]; norm_num)
      rw [he0, he1, pathEdge0_one_eq_pathEdge1_one]⟩

lemma eq_of_continuous_exp_one (φ : C(unitInterval, ℝ))
    (hφ : ∀ r : unitInterval, Circle.exp (φ r) = 1) : φ 1 = φ 0 := by
  let ψ : unitInterval → ℝ := fun r => φ r / (2 * Real.pi)
  have hψ : Continuous ψ := φ.continuous.div_const _
  have hint : ∀ r : unitInterval, ∃ m : ℤ, ψ r = (m : ℝ) := by
    intro r
    obtain ⟨m, hm⟩ := Circle.exp_eq_one.1 (hφ r)
    exact ⟨m, by dsimp [ψ]; rw [hm, mul_div_cancel_right₀ _ (by positivity)]⟩
  obtain ⟨m₀, hm₀⟩ := hint 0
  obtain ⟨m₁, hm₁⟩ := hint 1
  have hm_eq : m₁ = m₀ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : (m₁ : ℝ) + 1 ≤ (m₀ : ℝ) := by exact_mod_cast Int.add_one_le_iff.2 hlt
      have hmid : ((m₁ : ℝ) + (1 / 2 : ℝ)) ∈ Set.Icc (ψ 1) (ψ 0) := by
        rw [hm₁, hm₀]; constructor <;> linarith
      obtain ⟨c, _, hc⟩ := isPreconnected_univ.intermediate_value
        (Set.mem_univ (1 : unitInterval)) (Set.mem_univ (0 : unitInterval))
        hψ.continuousOn hmid
      obtain ⟨mc, hmc⟩ := hint c
      have h2 : (2 * mc : ℤ) = 2 * m₁ + 1 := by
        exact_mod_cast (by linarith : (2 * (mc : ℝ)) = 2 * (m₁ : ℝ) + 1)
      omega
    · have hle : (m₀ : ℝ) + 1 ≤ (m₁ : ℝ) := by exact_mod_cast Int.add_one_le_iff.2 hgt
      have hmid : ((m₀ : ℝ) + (1 / 2 : ℝ)) ∈ Set.Icc (ψ 0) (ψ 1) := by
        rw [hm₁, hm₀]; constructor <;> linarith
      obtain ⟨c, _, hc⟩ := isPreconnected_univ.intermediate_value
        (Set.mem_univ (0 : unitInterval)) (Set.mem_univ (1 : unitInterval))
        hψ.continuousOn hmid
      obtain ⟨mc, hmc⟩ := hint c
      have h2 : (2 * mc : ℤ) = 2 * m₀ + 1 := by
        exact_mod_cast (by linarith : (2 * (mc : ℝ)) = 2 * (m₀ : ℝ) + 1)
      omega
  have hψeq : ψ 1 = ψ 0 := by rw [hm₁, hm₀, hm_eq]
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  exact (div_left_inj' hpi).1 hψeq

lemma not_joined_comparison_twistHolim (s : GlobalSectionSpace proj) :
    ¬ Joined (sectionHolimComparison proj cover s) twistHolim := by
  rintro ⟨γ⟩
  let H : C(unitInterval × unitInterval, Circle) := loopHomotopy γ.toContinuousMap
  have hH_zero_left : ∀ u : unitInterval, H (0, u) = 1 := by
    intro u
    change (if (u : ℝ) ≤ (1 / 2 : ℝ) then
        poleRatio (γ 0) (pathEdge0 (double0Clamp u))
      else
        poleRatio (γ 0) (pathEdge1 (double1Clamp u))) = 1
    split_ifs with h <;> rw [γ.source, poleRatio_comparison]
  have hH_one_left : ∀ u : unitInterval, H (1, u) = Circle.exp (2 * Real.pi * (u : ℝ)) := by
    intro u
    change (if (u : ℝ) ≤ (1 / 2 : ℝ) then
        poleRatio (γ 1) (pathEdge0 (double0Clamp u))
      else
        poleRatio (γ 1) (pathEdge1 (double1Clamp u))) = _
    split_ifs with h
    · rw [γ.target, poleRatio_twistHolim, phaseMap_pathEdge0]
      have hd : (double0Clamp u : ℝ) = 2 * (u : ℝ) := min_eq_left (by linarith)
      rw [hd]; congr 1; ring
    · rw [γ.target, poleRatio_twistHolim, phaseMap_pathEdge1]
      have hd : (double1Clamp u : ℝ) = 2 - 2 * (u : ℝ) := min_eq_left (by linarith)
      rw [hd]; congr 1; ring
  have hH_zero_right : ∀ r : unitInterval, H (r, 0) = 1 := by
    intro r
    have hle : ((0 : unitInterval) : ℝ) ≤ (1 / 2 : ℝ) := by norm_num
    change (if ((0 : unitInterval) : ℝ) ≤ (1 / 2 : ℝ) then _ else _) = 1
    rw [if_pos hle]
    have hd : double0Clamp 0 = 0 := Subtype.ext (by change min (2 * (0 : ℝ)) 1 = 0; norm_num)
    rw [hd, poleRatio_at_edge0_zero]
  have hH_one_right : ∀ r : unitInterval, H (r, 1) = 1 := by
    intro r
    have hnle : ¬ ((1 : unitInterval) : ℝ) ≤ (1 / 2 : ℝ) := by norm_num
    change (if ((1 : unitInterval) : ℝ) ≤ (1 / 2 : ℝ) then _ else _) = 1
    rw [if_neg hnle]
    have hd : double1Clamp 1 = 0 := Subtype.ext (by change min (2 - 2 * (1 : ℝ)) 1 = 0; norm_num)
    rw [hd, poleRatio_at_edge1_zero]
  let f₀ : C(unitInterval, ℝ) := ContinuousMap.const unitInterval 0
  have hf₀ : ∀ u : unitInterval, H (0, u) = Circle.exp (f₀ u) := by
    intro u; simp [f₀, hH_zero_left]
  let Htilde : C(unitInterval × unitInterval, ℝ) :=
    Circle.isCoveringMap_exp.liftHomotopy H f₀ hf₀
  have hcomp : ∀ p, Circle.exp (Htilde p) = H p :=
    congr_fun (Circle.isCoveringMap_exp.liftHomotopy_lifts H f₀ hf₀)
  have hinit : ∀ u, Htilde (0, u) = 0 :=
    Circle.isCoveringMap_exp.liftHomotopy_zero H f₀ hf₀
  have hedge0 : Htilde (1, 0) = 0 := by
    let φ : C(unitInterval, ℝ) :=
      ⟨fun r => Htilde (r, 0), Htilde.continuous.comp (Continuous.prodMk_left 0)⟩
    have h10 := eq_of_continuous_exp_one φ (fun r => by dsimp [φ]; rw [hcomp, hH_zero_right])
    simpa [φ, hinit 0] using h10
  have hedge1 : Htilde (1, 1) = 0 := by
    let φ : C(unitInterval, ℝ) :=
      ⟨fun r => Htilde (r, 1), Htilde.continuous.comp (Continuous.prodMk_left 1)⟩
    have h10 := eq_of_continuous_exp_one φ (fun r => by dsimp [φ]; rw [hcomp, hH_one_right])
    simpa [φ, hinit 1] using h10
  have htop : (fun u : unitInterval => Htilde (1, u)) =
      (fun u : unitInterval => 2 * Real.pi * (u : ℝ)) := by
    refine Circle.isCoveringMap_exp.eq_of_comp_eq
      (Htilde.continuous.comp (Continuous.prodMk_right 1))
      (continuous_const.mul continuous_subtype_val) ?_ (0 : unitInterval) ?_
    · funext u; change Circle.exp (Htilde (1, u)) = Circle.exp (2 * Real.pi * (u : ℝ))
      rw [hcomp, hH_one_left]
    · simp [hedge0]
  have h1 := congr_fun htop 1
  simp only [hedge1, Set.Icc.coe_one, mul_one] at h1
  linarith [Real.pi_pos]

end Mo370247Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_370247.main) := by
  intro hmain
  have hweq := hmain Mo370247Disproof.Base Mo370247Disproof.Total Bool
    Mo370247Disproof.proj Mo370247Disproof.cover
    Mo370247Disproof.isHurewiczFibration_proj Mo370247Disproof.cover_covers
  let target : ZerothHomotopy
      (OMA.S_mo_370247.CosimplicialHolim
        (OMA.S_mo_370247.cechSectionCosimplicial Mo370247Disproof.proj Mo370247Disproof.cover)) :=
    @Quotient.mk _ (pathSetoid _) Mo370247Disproof.twistHolim
  obtain ⟨q, hq⟩ := hweq.1.2 target
  obtain ⟨s, rfl⟩ := @Quotient.exists_rep _ (pathSetoid _) q
  exact Mo370247Disproof.not_joined_comparison_twistHolim s
    (@Quotient.exact _ (pathSetoid _) _ _ hq)
