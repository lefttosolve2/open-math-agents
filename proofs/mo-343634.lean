import OMAStatements.S_mo_343634

open OMA.S_mo_343634

namespace OMA.Mo343634Proof

universe u v w

def pointDomain : ConvexDomain 0 where
  carrier := Set.univ
  convex := convex_univ
  interior_nonempty := by simp

def pointPlot {X : Type u} (S : ChenStructure X) (x : X) : Plot S where
  dim := 0
  domain := pointDomain
  map := fun _ => x
  isPlot := S.constant pointDomain x

def point {X : Type u} (S : ChenStructure X) (x : X) : PlotPoints S :=
  ⟨pointPlot S x, ⟨0, Set.mem_univ 0⟩⟩

theorem point_related {X : Type u} {S : ChenStructure X} (a : PlotPoints S) :
    PlotRelation (point S (evaluate a)) a := by
  let f : (point S (evaluate a)).1.domain.carrier → a.1.domain.carrier :=
    fun _ => a.2
  refine ⟨f, ?_, ?_, ?_⟩
  · refine ⟨fun _ => a.2.1, contDiffOn_const, ?_⟩
    intro z
    rfl
  · funext z
    rfl
  · rfl

theorem evaluate_of_relation {X : Type u} {S : ChenStructure X} {a b : PlotPoints S}
    (hab : PlotRelation a b) : evaluate a = evaluate b := by
  obtain ⟨f, _, commutes, mapsPoint⟩ := hab
  exact (congrFun commutes a.2).symm.trans (congrArg b.1.map mapsPoint)

def quotientEval {X : Type u} {S : ChenStructure X} : PlotColimit S → X :=
  Quot.lift (evaluate (S := S)) (fun _ _ h => evaluate_of_relation h)

def pointQuotient {X : Type u} (S : ChenStructure X) (x : X) : PlotColimit S :=
  Quot.mk (PlotRelation (S := S)) (point S x)

noncomputable def colimitHomeomorph {X : Type u} [TopologicalSpace X]
    (S : ChenStructure X) : PlotColimit S ≃ₜ PlotTopology S where
  toFun := quotientEval
  invFun := pointQuotient S
  left_inv q := by
    refine Quot.inductionOn q ?_
    intro a
    exact Quot.sound (point_related a)
  right_inv x := rfl
  continuous_toFun := by
    exact continuous_quot_lift (fun _ _ hab => evaluate_of_relation hab)
      continuous_coinduced_rng
  continuous_invFun := by
    apply continuous_coinduced_dom.2
    refine Continuous.congr
      (f := fun a : PlotPoints S => Quot.mk (PlotRelation (S := S)) a)
      continuous_quot_mk ?_
    intro a
    exact (Quot.sound (point_related a)).symm

theorem mapComponents_id {X : Type u} [TopologicalSpace X] :
    mapComponents (ContinuousMap.id X) = id := by
  funext q
  induction q using Quotient.inductionOn
  rfl

theorem mapComponents_comp {X : Type u} {Y : Type v} {Z : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (f : C(X, Y)) (g : C(Y, Z)) :
    mapComponents (g.comp f) = mapComponents g ∘ mapComponents f := by
  funext q
  induction q using Quotient.inductionOn
  rfl

theorem mapComponents_comp_apply {X : Type u} {Y : Type v} {Z : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (f : C(X, Y)) (g : C(Y, Z)) (q : ZerothHomotopy X) :
    mapComponents (g.comp f) q = mapComponents g (mapComponents f q) :=
  congrFun (mapComponents_comp f g) q

def homeomorphMap {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) : C(X, Y) :=
  ⟨e, e.continuous_toFun⟩

noncomputable def homeomorphComponents {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) :
    ZerothHomotopy X ≃ ZerothHomotopy Y where
  toFun := mapComponents (homeomorphMap e)
  invFun := mapComponents (homeomorphMap e.symm)
  left_inv q := by
    rw [← mapComponents_comp_apply]
    have he :
        (homeomorphMap e.symm).comp (homeomorphMap e) = ContinuousMap.id X := by
      apply ContinuousMap.ext
      intro x
      exact e.symm_apply_apply x
    rw [he, mapComponents_id]
    rfl
  right_inv q := by
    rw [← mapComponents_comp_apply]
    have he :
        (homeomorphMap e).comp (homeomorphMap e.symm) = ContinuousMap.id Y := by
      apply ContinuousMap.ext
      intro y
      exact e.apply_symm_apply y
    rw [he, mapComponents_id]
    rfl

theorem mapHomotopyGroup_id {X : Type u} [TopologicalSpace X] (n : ℕ) (x : X) :
    mapHomotopyGroup (ContinuousMap.id X) n x = id := by
  funext q
  induction q using Quotient.inductionOn
  rfl

theorem mapHomotopyGroup_comp {X : Type u} {Y : Type v} {Z : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (f : C(X, Y)) (g : C(Y, Z)) (n : ℕ) (x : X) :
    mapHomotopyGroup (g.comp f) n x =
      mapHomotopyGroup g n (f x) ∘ mapHomotopyGroup f n x := by
  funext q
  induction q using Quotient.inductionOn
  rfl

theorem mapHomotopyGroup_comp_apply {X : Type u} {Y : Type v} {Z : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (f : C(X, Y)) (g : C(Y, Z)) (n : ℕ) (x : X)
    (q : HomotopyGroup.Pi n X x) :
    mapHomotopyGroup (g.comp f) n x q =
      mapHomotopyGroup g n (f x) (mapHomotopyGroup f n x q) :=
  congrFun (mapHomotopyGroup_comp f g n x) q

def piCast {X : Type u} [TopologicalSpace X] {n : ℕ} {x y : X} (h : x = y) :
    HomotopyGroup.Pi n X x → HomotopyGroup.Pi n X y :=
  cast (congrArg (fun z => HomotopyGroup.Pi n X z) h)

theorem piCast_map_eq_id {X : Type u} [TopologicalSpace X]
    {f : C(X, X)} {n : ℕ} {x : X} (h : f x = x)
    (hf : f = ContinuousMap.id X) (q : HomotopyGroup.Pi n X x) :
    piCast h (mapHomotopyGroup f n x q) = q := by
  cases hf
  rw [mapHomotopyGroup_id]
  rfl

theorem mapHomotopyGroup_piCast {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) (n : ℕ)
    {x y : X} (h : x = y) (q : HomotopyGroup.Pi n X x) :
    mapHomotopyGroup f n y (piCast h q) =
      piCast (congrArg (fun z => f z) h) (mapHomotopyGroup f n x q) := by
  cases h
  rfl

theorem homeomorphMap_symm_apply_apply {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) (x : X) :
    (homeomorphMap e.symm) ((homeomorphMap e) x) = x :=
  e.symm_apply_apply x

noncomputable def homeomorphPi {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) (n : ℕ) (x : X) :
    HomotopyGroup.Pi n X x ≃ HomotopyGroup.Pi n Y ((homeomorphMap e) x) where
  toFun := mapHomotopyGroup (homeomorphMap e) n x
  invFun q :=
    piCast (homeomorphMap_symm_apply_apply e x)
      (mapHomotopyGroup (homeomorphMap e.symm) n ((homeomorphMap e) x) q)
  left_inv q := by
    change piCast (homeomorphMap_symm_apply_apply e x)
      (mapHomotopyGroup (homeomorphMap e.symm) n ((homeomorphMap e) x)
        (mapHomotopyGroup (homeomorphMap e) n x q)) = q
    rw [← mapHomotopyGroup_comp_apply]
    refine piCast_map_eq_id (f := (homeomorphMap e.symm).comp (homeomorphMap e))
      (x := x) (homeomorphMap_symm_apply_apply e x) ?_ q
    apply ContinuousMap.ext
    intro y
    exact e.symm_apply_apply y
  right_inv q := by
    change mapHomotopyGroup (homeomorphMap e) n x
      (piCast (homeomorphMap_symm_apply_apply e x)
        (mapHomotopyGroup (homeomorphMap e.symm) n ((homeomorphMap e) x) q)) = q
    rw [mapHomotopyGroup_piCast]
    rw [← mapHomotopyGroup_comp_apply]
    refine piCast_map_eq_id (X := Y)
      (f := (homeomorphMap e).comp (homeomorphMap e.symm))
      (x := (homeomorphMap e) x)
      (congrArg (fun z => (homeomorphMap e) z) (homeomorphMap_symm_apply_apply e x)) ?_ q
    apply ContinuousMap.ext
    intro y
    exact e.apply_symm_apply y

theorem weak_homeomorph {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) :
    IsWeakHomotopyEquivalence (homeomorphMap e) := by
  refine ⟨(homeomorphComponents e).bijective, ?_⟩
  intro x n _
  exact (homeomorphPi e n x).bijective

theorem weak_comp {X : Type u} {Y : Type v} {Z : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (f : C(X, Y)) (g : C(Y, Z))
    (hf : IsWeakHomotopyEquivalence f) (hg : IsWeakHomotopyEquivalence g) :
    IsWeakHomotopyEquivalence (g.comp f) := by
  refine ⟨?_, ?_⟩
  · rw [mapComponents_comp]
    exact hg.1.comp hf.1
  · intro x n hn
    rw [mapHomotopyGroup_comp]
    exact (hg.2 (f x) n hn).comp (hf.2 x n hn)

end OMA.Mo343634Proof

theorem OMA.solution : type_of% @OMA.S_mo_343634.main := by
  intro X inst S h hf
  let e : PlotColimit S ≃ₜ PlotTopology S := OMA.Mo343634Proof.colimitHomeomorph (S := S)
  have heq :
      colimitComparison S h =
        (topologyComparison S h).comp (OMA.Mo343634Proof.homeomorphMap e) := by
    apply ContinuousMap.ext
    intro q
    induction q using Quot.inductionOn
    rfl
  rw [heq]
  exact OMA.Mo343634Proof.weak_comp (OMA.Mo343634Proof.homeomorphMap e)
    (topologyComparison S h) (OMA.Mo343634Proof.weak_homeomorph e) hf
