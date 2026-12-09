import DissectionRefinement
import RealMarkedLatticeTable
import JunctionRayTargets

/-! Refining a smallest tile preserves every marked sixfold point in both dissections. -/

open Fig8 Set OMA.S_oeis_a290653 TriLower.LatticeTable TriLower.DissectionEdges
namespace TriLower

private noncomputable def markPlane {n k : ℕ} (A : MarkedTable n k) : Fin k ↪ Plane where
  toFun i := Pt (A.points i).1 (A.points i).2
  inj' := by
    intro i j eq
    apply A.points.injective
    apply Prod.ext
    · exact_mod_cast (show ((A.points i).1:ℝ) = (A.points j).1 by simpa using congrArg U eq)
    · exact_mod_cast (show ((A.points i).2:ℝ) = (A.points j).2 by simpa using congrArg V eq)

private theorem marked_hits {n k : ℕ} (B : MarkedTable n k) (i : Fin k) :
    ∃ J : Fin 6 ↪ Fin n, ∀ j, markPlane B i ∈ (tileRegion (B.tiles (J j))).extremePoints ℝ := by
  obtain ⟨J,v⟩ := B.six i
  exact ⟨J,fun j => vertex_extreme _ (B.valid.nonzero _) _ _ (v j)⟩

private theorem marked_open {n k : ℕ} (B : MarkedTable n k) (i : Fin k) :
    markPlane B i ∈ interior (reg 0 0 B.scale) := by
  obtain ⟨J,v⟩ := B.six i
  obtain ⟨a,b,s⟩ := JunctionRay.marked_interior B.valid J v
  have cu : Continuous U := by unfold U V; fun_prop
  have cv : Continuous V := by unfold V; fun_prop
  let A : Set Plane := {q | 0 < U q} ∩ {q | 0 < V q} ∩ {q | U q + V q < B.scale}
  have op : IsOpen A :=
    ((isOpen_lt continuous_const cu).inter (isOpen_lt continuous_const cv)).inter
      (isOpen_lt (cu.add cv) continuous_const)
  have hit : markPlane B i ∈ A := by
    change (0 < U (Pt _ _) ∧ 0 < V (Pt _ _)) ∧ U (Pt _ _) + V (Pt _ _) < _
    simp only [U_Pt,V_Pt]
    exact ⟨⟨by exact_mod_cast a,by exact_mod_cast b⟩,by exact_mod_cast s⟩
  apply mem_interior_iff_mem_nhds.mpr
  apply Filter.mem_of_superset (op.mem_nhds hit)
  rintro q ⟨⟨x,y⟩,sum⟩
  simpa [reg] using And.intro x.le (And.intro y.le sum.le)

private theorem mapped_extreme (F : Plane ≃ᵃ[ℝ] Plane) {X : Set Plane} {p : Plane}
    (hp : p ∈ X.extremePoints ℝ) : F p ∈ (F '' X).extremePoints ℝ := by
  refine ⟨⟨_,hp.1,rfl⟩,?_⟩
  rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩ hs
  have seg : F.toAffineMap '' openSegment ℝ a b = openSegment ℝ (F a) (F b) :=
    image_openSegment ℝ _ _ _
  rw [←seg] at hs
  obtain ⟨q,hq,h⟩ := hs
  have qp : q=p := F.injective h
  exact congrArg F (hp.2 ha hb (qp ▸ hq))

private theorem retained_mark {m n : ℕ} (hn : 0<n) (p : Fin (m+1))
    {X : Fin (m+1) → Set Plane} {Z : Fin (m+n) → Set Plane} {x : Plane}
    (ret : ∀ i, Z (Fin.castAdd n i) = X (p.succAbove i))
    (fill : (⋃ i, Z (Fin.natAdd m i)) = X p)
    (hit : ∃ J : Fin 6 ↪ Fin (m+1), ∀ i, x ∈ (X (J i)).extremePoints ℝ) :
    ∃ J : Fin 6 ↪ Fin (m+n), ∀ i, x ∈ (Z (J i)).extremePoints ℝ := by
  classical
  obtain ⟨J,six⟩ := hit
  have room : ∃ j : Fin n, x ∈ (X p).extremePoints ℝ → x ∈ (Z (Fin.natAdd m j)).extremePoints ℝ := by
    by_cases hx : x ∈ (X p).extremePoints ℝ
    · obtain ⟨j,hj⟩ := Set.mem_iUnion.mp (fill ▸ hx.1)
      refine ⟨j,fun e => inter_extremePoints_subset_extremePoints_of_subset ?_ ⟨hj,e⟩⟩
      rw [←fill]; exact subset_iUnion (fun i => Z (Fin.natAdd m i)) j
    · exact ⟨⟨0,hn⟩,fun h => (hx h).elim⟩
  obtain ⟨q,repl⟩ := room
  let f : Fin (m+1) → Fin (m+n) := p.insertNth (Fin.natAdd m q) (Fin.castAdd n)
  have inj : Function.Injective f := by
    intro i j eq
    rcases Fin.eq_self_or_eq_succAbove p i with h|⟨i',h⟩ <;>
      rcases Fin.eq_self_or_eq_succAbove p j with h'|⟨j',h'⟩ <;> subst i <;> subst j
    · rfl
    · have hv := congrArg Fin.val eq
      simp [f] at hv
      omega
    · have hv := congrArg Fin.val eq
      simp [f] at hv
      omega
    · simpa [f] using congrArg p.succAbove (show i'=j' by simpa [f] using eq)
  have keep (i : Fin (m+1)) (he : x ∈ (X i).extremePoints ℝ) : x ∈ (Z (f i)).extremePoints ℝ := by
    rcases Fin.eq_self_or_eq_succAbove p i with rfl|⟨j,rfl⟩
    · simpa [f] using repl he
    · simpa [f,ret] using he
  exact ⟨J.trans ⟨f,inj⟩,fun i => keep _ (six i)⟩

/-- The two geometric mark sets are disjoint. An inserted sixfold point is
strictly inside the slot, whereas an old one lies on a retained triangle. -/
private theorem old_mark_outside {m a : ℕ} (A : MarkedTable (m+1) a)
    (x : Fin a) (p : Fin (m+1)) : markPlane A x ∉ interior (tileRegion (A.tiles p)) := by
  obtain ⟨J,hit⟩ := marked_hits A x
  obtain ⟨j,ne⟩ : ∃ j, J j ≠ p := by
    by_contra! h
    exact (by decide : (0:Fin 6) ≠ 1) (J.injective ((h 0).trans (h 1).symm))
  obtain ⟨_,sh,_,dis,_⟩ := A.valid.physical A.pos
  have closure := (dis _ p ne).closure_left isOpen_interior
  have eq : _ := sh (J j)
  obtain ⟨_,l,r,t,_,_,_,hull⟩ := eq
  have cv : Convex ℝ (tileRegion (A.tiles (J j))) := hull ▸ convex_convexHull _ _
  rw [cv.closure_interior_eq_closure_of_nonempty_interior
    (equilateral_interior_nonempty (sh (J j)))] at closure
  exact fun h => Set.disjoint_left.mp closure (subset_closure (hit j).1) h

/-- A smallest tile of either orientation can be substituted without losing
any sixfold point. The total order is the sum of the two orders minus one. -/
theorem marked_table_glue {m n a b : ℕ} (hn : 2≤n)
    (A : MarkedTable (m+1) a) (B : MarkedTable n b) : Nonempty (MarkedTable (m+n) (a+b)) := by
  classical
  obtain ⟨out,sh,cov,dis,per⟩ := A.valid.physical A.pos
  obtain ⟨outB,shB,covB,disB,perB⟩ := B.valid.physical B.pos
  obtain ⟨p,_,hp⟩ := Finset.exists_min_image Finset.univ
    (fun i => ((A.tiles i).d.natAbs:ℝ)) Finset.univ_nonempty
  obtain ⟨F,u,Z,mapped,ret,inserted,shape,cover,apart,perfect⟩ := refine_real_at_with_images
    hn outB shB covB disB perB sh cov dis p (fun i => hp i (Finset.mem_univ _))
    (fun i j ne => per _ _ (Fin.succAbove_right_injective.ne ne))
  let g (j : Fin b) := F (markPlane B j)
  have gi : Function.Injective g := F.injective.comp (markPlane B).injective
  have distinct (i : Fin a) (j : Fin b) : markPlane A i ≠ g j := by
    intro eq
    apply old_mark_outside A i p
    let home := (AffineEquiv.toContinuousAffineEquiv F).toHomeomorph
    have inner : markPlane B j ∈ interior (reg 0 0 B.scale) := marked_open B j
    rw [←mapped,eq]
    change home (markPlane B j) ∈ interior (home '' _)
    rw [←home.image_interior]
    exact ⟨_,inner,rfl⟩
  let q : Fin (a+b) ↪ Plane := ⟨Fin.append (markPlane A) g,
    Fin.append_injective_iff.mpr ⟨(markPlane A).injective,gi,distinct⟩⟩
  refine real_marked_table (by omega : 2 ≤ m+n) out shape cover apart perfect q ?_
  rw [Fin.forall_fin_add]
  constructor
  · intro i
    have fill : (⋃ j, Z (Fin.natAdd m j)) = tileRegion (A.tiles p) := by
      simp_rw [inserted]; rw [←image_iUnion,covB,mapped]
    simpa [q] using retained_mark (X := fun v => tileRegion (A.tiles v)) (Z := Z)
      (by omega : 0<n) p ret fill (marked_hits A i)
  · intro i
    obtain ⟨J,hit⟩ := marked_hits B i
    refine ⟨J.trans (Fin.natAddEmb m),fun j => ?_⟩
    simpa [q,g,inserted] using mapped_extreme F (hit j)

end TriLower
#print axioms TriLower.marked_table_glue
