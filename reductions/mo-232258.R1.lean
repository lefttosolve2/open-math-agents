import OMAStatements.S_mo_232258

/-!
A positive dilation clears the denominators of the finitely many rational edge
lengths. It preserves full dimension and the edge graph. This leaves the separate
rational realization problems for simplicial and nonsimplicial polyhedra.
-/

namespace OMA.R_mo_232258_R1

open OMA.S_mo_232258 Set
open scoped BigOperators

private abbrev Space := EuclideanSpace ℝ (Fin 3)

private lemma exposed_image (e : Space ≃L[ℝ] Space) {A F : Set Space}
    (h : IsExposed ℝ A F) : IsExposed ℝ (e '' A) (e '' F) := by
  rintro ⟨_, x, hx, rfl⟩
  obtain ⟨l, hl⟩ := h ⟨x, hx⟩
  refine ⟨l.comp e.symm.toContinuousLinearMap, ?_⟩
  ext z
  obtain ⟨y, rfl⟩ := e.surjective z
  rw [e.injective.mem_set_image, hl]
  constructor
  · rintro ⟨hy, hmax⟩
    refine ⟨⟨y, hy, rfl⟩, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    simpa using hmax w hw
  · rintro ⟨hy, hmax⟩
    refine ⟨e.injective.mem_set_image.mp hy, ?_⟩
    intro w hw
    simpa using hmax (e w) ⟨w, hw, rfl⟩

private lemma exposed_image_iff (e : Space ≃L[ℝ] Space) (A F : Set Space) :
    IsExposed ℝ (e '' A) (e '' F) ↔ IsExposed ℝ A F := by
  constructor
  · intro h
    simpa [Set.image_image, Function.comp_def] using exposed_image e.symm h
  · exact exposed_image e

private lemma edgeGraph_image (e : Space ≃L[ℝ] Space) (S : Set Space) :
    ∃ g : edgeGraph S ≃g edgeGraph (e '' S),
      ∀ v, (g v : Space) = e (v : Space) := by
  have hHull : e '' convexHull ℝ S = convexHull ℝ (e '' S) :=
    e.toLinearEquiv.toLinearMap.image_convexHull S
  have hVert := image_extremePoints (𝕜 := ℝ) e (convexHull ℝ S)
  rw [hHull] at hVert
  let vmap : (extremePoints ℝ (convexHull ℝ S)) ≃
      (extremePoints ℝ (convexHull ℝ (e '' S))) :=
    e.toEquiv.subtypeEquiv fun x => by
      change x ∈ extremePoints ℝ (convexHull ℝ S) ↔
        e x ∈ extremePoints ℝ (convexHull ℝ (e '' S))
      rw [← hVert, e.injective.mem_set_image]
  refine ⟨{ toEquiv := vmap, map_rel_iff' := ?_ }, fun _ => rfl⟩
  intro u v
  change (vmap u ≠ vmap v ∧
      IsExposed ℝ (convexHull ℝ (e '' S)) (segment ℝ (e u) (e v))) ↔
    (u ≠ v ∧ IsExposed ℝ (convexHull ℝ S) (segment ℝ (u : Space) (v : Space)))
  have hSeg : e '' segment ℝ (u : Space) (v : Space) = segment ℝ (e u) (e v) :=
    image_segment ℝ e.toLinearEquiv.toLinearMap.toAffineMap _ _
  rw [vmap.injective.ne_iff, ← hHull, ← hSeg, exposed_image_iff]

private lemma integral_dilation {S : Set Space} (hS : IsPolytope3 S)
    (hRat : ∀ u v, (edgeGraph S).Adj u v →
      ∃ q : ℚ, dist (u : Space) v = (q : ℝ)) :
    ∃ T : Set Space, IsPolytope3 T ∧ Nonempty (edgeGraph S ≃g edgeGraph T) ∧
      ∀ u v, (edgeGraph T).Adj u v → ∃ k : ℤ, dist (u : Space) v = (k : ℝ) := by
  classical
  let V := ↥(extremePoints ℝ (convexHull ℝ S))
  let _ : Fintype V := (hS.1.subset extremePoints_convexHull_subset).fintype
  have hChoose (p : V × V) : ∃ q : ℚ, (edgeGraph S).Adj p.1 p.2 →
      dist (p.1 : Space) (p.2 : Space) = (q : ℝ) := by
    by_cases hp : (edgeGraph S).Adj p.1 p.2
    · obtain ⟨q, hq⟩ := hRat _ _ hp
      exact ⟨q, fun _ => hq⟩
    · exact ⟨0, fun h => (hp h).elim⟩
  choose q hq using hChoose
  let D : ℕ := ∏ p : V × V, (q p).den
  have hD : 0 < (D : ℝ) := by
    exact_mod_cast (show 0 < D from Finset.prod_pos fun p _ => Rat.pos (q p))
  let e : Space ≃L[ℝ] Space :=
    (LinearEquiv.smulOfNeZero ℝ Space (D : ℝ) hD.ne').toContinuousLinearEquiv
  have he (x : Space) : e x = (D : ℝ) • x := by
    simp only [e, LinearEquiv.coe_toContinuousLinearEquiv', LinearEquiv.smulOfNeZero_apply]
  obtain ⟨g, hg⟩ := edgeGraph_image e S
  have hSpan : affineSpan ℝ (e '' S) = ⊤ :=
    AffineMap.span_eq_top_of_surjective e.toLinearEquiv.toLinearMap.toAffineMap
      e.surjective hS.2
  refine ⟨e '' S, ⟨hS.1.image e, hSpan⟩, ⟨g⟩, ?_⟩
  intro u v huv
  let p : V × V := (g.symm u, g.symm v)
  have hAdj : (edgeGraph S).Adj p.1 p.2 := g.symm.map_rel_iff.mpr huv
  have hu : (u : Space) = (D : ℝ) • (p.1 : Space) := by
    simpa only [p, g.apply_symm_apply, he] using hg (g.symm u)
  have hv : (v : Space) = (D : ℝ) • (p.2 : Space) := by
    simpa only [p, g.apply_symm_apply, he] using hg (g.symm v)
  obtain ⟨m, hm⟩ : (q p).den ∣ D := Finset.dvd_prod_of_mem (fun w => (q w).den) (Finset.mem_univ p)
  have hqReal : ((q p : ℚ) : ℝ) = ((q p).num : ℝ) / ((q p).den : ℝ) := by
    exact_mod_cast (Rat.num_div_den (q p)).symm
  have hd : ((q p).den : ℝ) ≠ 0 := by exact_mod_cast Rat.den_nz (q p)
  refine ⟨(m : ℤ) * (q p).num, ?_⟩
  rw [hu, hv, dist_smul₀, Real.norm_of_nonneg hD.le, hq p hAdj, hqReal, hm]
  push_cast
  field_simp [hd]

/-- Rational edge lengths for polyhedra with triangular two-dimensional exposed faces.
See the Alexandrov embedding argument at https://mathoverflow.net/a/282950. -/
def H1 : Prop :=
  ∀ S : Set Space, IsPolytope3 S →
    (∀ F : Set Space, IsExposed ℝ (convexHull ℝ S) F →
      Module.finrank ℝ (vectorSpan ℝ F) = 2 → (extremePoints ℝ F).ncard = 3) →
    ∃ T : Set Space, IsPolytope3 T ∧ Nonempty (edgeGraph S ≃g edgeGraph T) ∧
      ∀ u v, (edgeGraph T).Adj u v → ∃ q : ℚ, dist (u : Space) v = (q : ℝ)

/-- Rational edge lengths for polyhedra with a nontriangular two-dimensional exposed face. -/
def H2 : Prop :=
  ∀ S : Set Space, IsPolytope3 S →
    (∃ F : Set Space, IsExposed ℝ (convexHull ℝ S) F ∧
      Module.finrank ℝ (vectorSpan ℝ F) = 2 ∧ (extremePoints ℝ F).ncard ≠ 3) →
    ∃ T : Set Space, IsPolytope3 T ∧ Nonempty (edgeGraph S ≃g edgeGraph T) ∧
      ∀ u v, (edgeGraph T).Adj u v → ∃ q : ℚ, dist (u : Space) v = (q : ℝ)

theorem main : H1 → H2 → type_of% @OMA.S_mo_232258.main := by
  classical
  intro h1 h2 S hS
  have hRat : ∃ T : Set Space, IsPolytope3 T ∧ Nonempty (edgeGraph S ≃g edgeGraph T) ∧
      ∀ u v, (edgeGraph T).Adj u v → ∃ q : ℚ, dist (u : Space) v = (q : ℝ) := by
    by_cases h : ∀ F : Set Space, IsExposed ℝ (convexHull ℝ S) F →
        Module.finrank ℝ (vectorSpan ℝ F) = 2 → (extremePoints ℝ F).ncard = 3
    · exact h1 S hS h
    · push Not at h
      exact h2 S hS h
  obtain ⟨T, hT, ⟨g⟩, hdist⟩ := hRat
  obtain ⟨U, hU, ⟨g'⟩, hIntegral⟩ := integral_dilation hT hdist
  exact ⟨U, hU, ⟨g.trans g'⟩, hIntegral⟩

end OMA.R_mo_232258_R1
