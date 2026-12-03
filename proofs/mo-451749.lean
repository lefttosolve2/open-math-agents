import OMAStatements.S_mo_451749
import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp

open OMA.S_mo_451749

universe u v

private theorem hom_edist_le {V : Type u} {W : Type v} {G : SimpleGraph V}
    {H : SimpleGraph W} (f : G →g H) (a b : V) :
    H.edist (f a) (f b) ≤ G.edist a b := by
  change _ ≤ ⨅ p : G.Walk a b, (p.length : ℕ∞)
  exact le_iInf fun p => by simpa only [SimpleGraph.Walk.length_map] using (p.map f).edist_le

private theorem iso_edist {V : Type u} {W : Type v} {G : SimpleGraph V}
    {H : SimpleGraph W} (f : G ≃g H) (a b : V) :
    H.edist (f a) (f b) = G.edist a b := by
  refine le_antisymm (hom_edist_le f.toHom a b) ?_
  simpa using hom_edist_le f.symm.toHom (f a) (f b)

private theorem sameBall_trans {G H I : RootedGraph.{u}} {r : ℕ}
    (h₁ : SameBall r G H) (h₂ : SameBall r H I) : SameBall r G I := by
  obtain ⟨f, hf⟩ := h₁
  obtain ⟨g, hg⟩ := h₂
  exact ⟨f.trans g, by change g (f _) = _; rw [hf, hg]⟩

private theorem sameBall_of_class_eq {G H : RootedGraph.{u}} (h : rootedClass G = rootedClass H)
    (r : ℕ) : SameBall r G H := by
  obtain ⟨f, hf⟩ := Quotient.exact h
  have preserves (x : G.V) : f x ∈ H.ball r ↔ x ∈ G.ball r := by
    change H.graph.edist H.root (f x) ≤ (r : ℕ∞) ↔
      G.graph.edist G.root x ≤ (r : ℕ∞)
    rw [← hf, iso_edist]
  have bij : Set.BijOn f (G.ball r) (H.ball r) := by
    refine ⟨fun x hx => (preserves x).2 hx, f.injective.injOn, ?_⟩
    intro y hy
    refine ⟨f.symm y, (preserves _).1 ?_, f.apply_symm_apply y⟩
    rwa [f.apply_symm_apply]
  exact ⟨f.induce bij, Subtype.ext hf⟩

/-- A walk of length at most `r` starting within `k` of the root stays within `k + r`. -/
private theorem ball_edist_le_iff (G : RootedGraph.{u}) {R k r : ℕ}
    (a b : G.ball R) (ha : G.graph.edist G.root a ≤ (k : ℕ∞)) (hR : k + r ≤ R) :
    (G.graph.induce (G.ball R)).edist a b ≤ (r : ℕ∞) ↔
      G.graph.edist a b ≤ (r : ℕ∞) := by
  classical
  constructor
  · exact fun h => (hom_edist_le (SimpleGraph.Embedding.induce _).toHom a b).trans h
  · intro hab
    obtain ⟨p, hp⟩ := G.connected.exists_walk_length_eq_edist a.val b.val
    have contained : ∀ z ∈ p.support, z ∈ G.ball R := by
      intro z hz
      have hlength : ((p.takeUntil z hz).length : ℕ∞) ≤ (p.length : ℕ∞) :=
        ENat.natCast_le_natCast.mpr (p.length_takeUntil_le_length hz)
      have hdist : G.graph.edist a z ≤ (r : ℕ∞) :=
        (p.takeUntil z hz).edist_le.trans (hlength.trans (hp.symm ▸ hab))
      change G.graph.edist G.root z ≤ (R : ℕ∞)
      calc
        _ ≤ G.graph.edist G.root a + G.graph.edist a z := G.graph.edist_triangle
        _ ≤ (k : ℕ∞) + (r : ℕ∞) := add_le_add ha hdist
        _ ≤ (R : ℕ∞) := by rw [← Nat.cast_add]; exact ENat.natCast_le_natCast.mpr hR
    have length_eq : (p.induce (G.ball R) contained).length = p.length := by
      rw [← SimpleGraph.Walk.length_map (SimpleGraph.Embedding.induce _).toHom,
        SimpleGraph.Walk.map_induce]; rfl
    exact (p.induce (G.ball R) contained).edist_le.trans (by rw [length_eq, hp]; exact hab)

/-- Regard a ball contained in a larger ball as an induced subgraph of the latter. -/
private def nestedBallIso (G : RootedGraph.{u}) (w : G.V) {r R : ℕ}
    (h : (G.reroot w).ball r ⊆ G.ball R) :
    G.graph.induce ((G.reroot w).ball r) ≃g
      (G.graph.induce (G.ball R)).induce {x : G.ball R | x.val ∈ (G.reroot w).ball r} where
  toFun x := ⟨⟨x.val, h x.property⟩, x.property⟩
  invFun x := ⟨x.val.val, x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

private theorem reroot_ball_subset (G : RootedGraph.{u}) (w : G.V) {k r : ℕ}
    (hw : G.graph.edist G.root w ≤ (k : ℕ∞)) :
    (G.reroot w).ball r ⊆ G.ball (k + r) := by
  intro x hx
  change G.graph.edist w x ≤ (r : ℕ∞) at hx
  change G.graph.edist G.root x ≤ ((k + r : ℕ) : ℕ∞)
  rw [Nat.cast_add]
  exact G.graph.edist_triangle.trans (add_le_add hw hx)

/-- A rooted isomorphism of a large ball transports smaller balls about nearby vertices. -/
private theorem sameBall_reroot {G H : RootedGraph.{u}} {k r : ℕ} (w : G.V)
    (hw : G.graph.edist G.root w ≤ (k : ℕ∞)) (h : SameBall (k + r) G H) :
    ∃ z : H.V, SameBall r (G.reroot w) (H.reroot z) := by
  obtain ⟨f, hf⟩ := h
  let a : G.ball (k + r) := ⟨w, hw.trans (ENat.natCast_le_natCast.mpr (Nat.le_add_right k r))⟩
  let z : H.V := (f a).val
  have ha : (G.graph.induce (G.ball (k + r))).edist (G.ballRoot (k + r)) a ≤ (k : ℕ∞) :=
    (ball_edist_le_iff G (G.ballRoot _) a (k := 0) (r := k) (by simp [RootedGraph.ballRoot])
      (by simpa only [zero_add] using Nat.le_add_right k r)).2 hw
  have hz : H.graph.edist H.root z ≤ (k : ℕ∞) := by
    have hfa : (H.graph.induce (H.ball (k + r))).edist (H.ballRoot (k + r)) (f a) ≤ (k : ℕ∞) := by
      rw [← hf, iso_edist]
      exact ha
    exact (hom_edist_le (SimpleGraph.Embedding.induce _).toHom _ _).trans hfa
  let S : Set (G.ball (k + r)) := {x | x.val ∈ (G.reroot w).ball r}
  let T : Set (H.ball (k + r)) := {x | x.val ∈ (H.reroot z).ball r}
  have preserves (x : G.ball (k + r)) : f x ∈ T ↔ x ∈ S := by
    change H.graph.edist z (f x).val ≤ (r : ℕ∞) ↔ G.graph.edist w x.val ≤ (r : ℕ∞)
    rw [← ball_edist_le_iff H (f a) (f x) hz le_rfl,
      ← ball_edist_le_iff G a x hw le_rfl, iso_edist]
  have bij : Set.BijOn f S T := by
    refine ⟨fun x hx => (preserves x).2 hx, f.injective.injOn, ?_⟩
    intro y hy
    refine ⟨f.symm y, (preserves _).1 ?_, f.apply_symm_apply y⟩
    rwa [f.apply_symm_apply]
  let eG := nestedBallIso G w (reroot_ball_subset G w hw (r := r))
  let eH := nestedBallIso H z (reroot_ball_subset H z hz (r := r))
  refine ⟨z, (eG.trans (f.induce bij)).trans eH.symm, ?_⟩
  change eH.symm (f.induce bij (eG _)) = _
  apply eH.injective
  rw [eH.apply_symm_apply]
  exact Subtype.ext (Subtype.ext rfl)

private theorem mem_localClosure {A : Set RootedClass.{u}} {G : RootedGraph.{u}} :
    rootedClass G ∈ LocalClosure A ↔
      ∀ r : ℕ, ∃ H : RootedGraph.{u}, rootedClass H ∈ A ∧ SameBall r G H := by
  constructor
  · rintro ⟨K, hKG, hK⟩ r
    obtain ⟨H, hH, hKH⟩ := hK r
    exact ⟨H, hH, sameBall_trans (sameBall_of_class_eq hKG.symm r) hKH⟩
  · exact fun h => ⟨G, rfl, h⟩

private theorem subset_localClosure (A : Set RootedClass.{u}) : A ⊆ LocalClosure A := by
  intro x hx
  obtain ⟨G, rfl⟩ := Quotient.exists_rep x
  exact mem_localClosure.2 fun r => ⟨G, hx, sameBall_of_class_eq rfl r⟩

private theorem localClosure_closed (A : Set RootedClass.{u}) : LocalClosed (LocalClosure A) := by
  rintro x ⟨G, rfl, hG⟩
  refine mem_localClosure.2 fun r => ?_
  obtain ⟨H, hH, hGH⟩ := hG r
  obtain ⟨K, hK, hHK⟩ := mem_localClosure.1 hH r
  exact ⟨K, hK, sameBall_trans hGH hHK⟩

private theorem orbit_invariant (G : RootedGraph.{u}) : RerootInvariant (rerootingOrbit G) := by
  rintro H ⟨v, hv⟩ _ ⟨w, rfl⟩
  obtain ⟨f, _⟩ := Quotient.exact hv
  exact ⟨f.symm w, Quotient.sound ⟨f, f.apply_symm_apply w⟩⟩

private theorem localClosure_invariant {A : Set RootedClass.{u}} (hA : RerootInvariant A) :
    RerootInvariant (LocalClosure A) := by
  rintro G hG _ ⟨w, rfl⟩
  obtain ⟨p, hp⟩ := G.connected.exists_walk_length_eq_edist G.root w
  refine mem_localClosure.2 fun r => ?_
  obtain ⟨H, hH, hball⟩ := mem_localClosure.1 hG (p.length + r)
  obtain ⟨z, hz⟩ := sameBall_reroot w hp.ge hball
  exact ⟨H.reroot z, hA H hH ⟨z, rfl⟩, hz⟩

/-- A minimal nonempty closed union of re-rooting classes has each class dense. -/
theorem OMA.solution : type_of% @OMA.S_mo_451749.main := by
  intro A
  constructor
  · rintro ⟨hA, hClosed, hInvariant, hMinimal⟩
    refine ⟨hA, hClosed, hInvariant, ?_⟩
    intro G H hG hH r
    have hOrbit := hInvariant G hG
    have hHull : LocalClosure (rerootingOrbit G) ⊆ A := by
      rintro x ⟨K, rfl, hK⟩
      exact hClosed (mem_localClosure.2 fun s => by
        obtain ⟨J, hJ, hKJ⟩ := hK s
        exact ⟨J, hOrbit hJ, hKJ⟩)
    have hHullEq : LocalClosure (rerootingOrbit G) = A :=
      hMinimal _ hHull ⟨rootedClass G, subset_localClosure _ ⟨G.root, rfl⟩⟩
        (localClosure_closed _) (localClosure_invariant (orbit_invariant G))
    have hH' : rootedClass H ∈ LocalClosure (rerootingOrbit G) := hHullEq.symm ▸ hH
    obtain ⟨K, ⟨w, hw⟩, hHK⟩ := mem_localClosure.1 hH' r
    exact ⟨w, sameBall_trans hHK (sameBall_of_class_eq hw.symm r)⟩
  · rintro ⟨hA, hClosed, hInvariant, hDense⟩
    refine ⟨hA, hClosed, hInvariant, ?_⟩
    rintro B hBA ⟨x, hx⟩ hBClosed hBInvariant
    obtain ⟨G, rfl⟩ := Quotient.exists_rep x
    refine Set.Subset.antisymm hBA (fun y hy => ?_)
    obtain ⟨H, rfl⟩ := Quotient.exists_rep y
    apply hBClosed
    refine mem_localClosure.2 fun r => ?_
    obtain ⟨w, hw⟩ := hDense G H (hBA hx) hy r
    exact ⟨G.reroot w, hBInvariant G hx ⟨w, rfl⟩, hw⟩
