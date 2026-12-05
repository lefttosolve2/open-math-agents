import OMAStatements.S_mo_331587

noncomputable section
open Set TopologicalSpace Metric MeasureTheory
open scoped RealInnerProductSpace
namespace OMA.S_mo_331587

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

def orbitSet (A : Body E) : Set (Body E) := Set.range (fun g : E ≃ₗᵢ[ℝ] E => rotate g A)

theorem rotate_id (A : Body E) : rotate (LinearIsometryEquiv.refl ℝ E) A = A := by
  exact NonemptyCompacts.map_id A

theorem rotate_comp (h g : E ≃ₗᵢ[ℝ] E) (A : Body E) :
    rotate h (rotate g A) = rotate (g.trans h) A := by
  apply NonemptyCompacts.ext
  exact Set.image_image h g A

theorem rotate_dist (g : E ≃ₗᵢ[ℝ] E) (A B : Body E) :
    dist (rotate g A) (rotate g B) = dist A B := Metric.hausdorffDist_image g.isometry

theorem mem_orbit_self (A : Body E) : A ∈ orbitSet A := ⟨_,rotate_id A⟩

theorem rotate_inverse (g : E ≃ₗᵢ[ℝ] E) (A : Body E) : rotate g.symm (rotate g A) = A := by
  rw [rotate_comp]
  simpa using rotate_id A

theorem orbit_rotate (g : E ≃ₗᵢ[ℝ] E) (A : Body E) : orbitSet (rotate g A) = orbitSet A := by
  ext B
  constructor
  · rintro ⟨h,rfl⟩
    exact ⟨_,(rotate_comp h g A).symm⟩
  · rintro ⟨h,rfl⟩
    refine ⟨g.symm.trans h,?_⟩
    change rotate (g.symm.trans h) (rotate g A) = rotate h A
    rw [← rotate_comp,rotate_inverse]

theorem orbit_compact (A : Body E) : IsCompact (orbitSet A) := by
  let O : Set (E →L[ℝ] E) := {T | ∀ x, ‖T x‖ = ‖x‖}
  have hc : IsClosed O := by
    change IsClosed {T : E →L[ℝ] E | ∀ x, ‖T x‖ = ‖x‖}
    simp only [ofPred_forall]
    exact isClosed_iInter fun x => isClosed_eq (by fun_prop) continuous_const
  have hb : O ⊆ Metric.closedBall 0 1 := by
    intro T hT
    rw [Metric.mem_closedBall,dist_zero_right]
    apply T.opNorm_le_bound zero_le_one
    intro x
    simpa only [one_mul] using (hT x).le
  have hk := (isCompact_closedBall (0 : E →L[ℝ] E) 1).of_isClosed_subset hc hb
  let F := fun T : E →L[ℝ] E => A.map T T.continuous
  have hF : Continuous F := by
    apply Continuous.nonemptyCompacts_map' (g := fun (T : E →L[ℝ] E) x => T x) continuous_const
    unfold Function.uncurry
    fun_prop
  have he : orbitSet A = F '' O := by
    ext B
    constructor
    · rintro ⟨g,rfl⟩
      exact ⟨g.toContinuousLinearEquiv.toContinuousLinearMap,fun x => g.norm_map x,rfl⟩
    · rintro ⟨T,hT,rfl⟩
      let f : E →ₗᵢ[ℝ] E := ⟨T.toLinearMap,hT⟩
      have hs : Function.Surjective T.toLinearMap := LinearMap.surjective_of_injective f.injective
      exact ⟨LinearIsometryEquiv.ofSurjective f hs,rfl⟩
  rw [he]
  exact hk.image hF

def shape (A : Body E) : NonemptyCompacts (Body E) :=
  ⟨⟨orbitSet A,orbit_compact A⟩,⟨A,mem_orbit_self A⟩⟩

theorem shape_rotate (g : E ≃ₗᵢ[ℝ] E) (A : Body E) : shape (rotate g A) = shape A :=
  NonemptyCompacts.ext (orbit_rotate g A)

theorem shape_eq_iff (A B : Body E) : shape A = shape B ↔ ∃ g, rotate g B = A := by
  constructor
  · intro h
    have ha : A ∈ shape A := mem_orbit_self A
    rwa [h] at ha
  · rintro ⟨g,rfl⟩
    exact shape_rotate g B

theorem shape_nonexpanding (A B : Body E) : dist (shape A) (shape B) ≤ dist A B := by
  apply hausdorffDist_le_of_mem_dist dist_nonneg
  · rintro _ ⟨g,rfl⟩
    exact ⟨_,⟨g,rfl⟩,(rotate_dist g A B).le⟩
  · rintro _ ⟨g,rfl⟩
    exact ⟨_,⟨g,rfl⟩,(rotate_dist g B A).le.trans_eq (dist_comm B A)⟩

theorem best_alignment (A B : Body E) :
    ∃ g : E ≃ₗᵢ[ℝ] E, dist (shape A) (shape B) = dist A (rotate g B) := by
  obtain ⟨X,hX,hmin⟩ := (shape B).isCompact.exists_infDist_eq_dist (shape B).nonempty A
  obtain ⟨g,rfl⟩ := (show X ∈ orbitSet B from hX)
  refine ⟨g,le_antisymm ?_ ?_⟩
  · simpa only [shape_rotate] using shape_nonexpanding A (rotate g B)
  · rw [← hmin]
    exact infDist_le_hausdorffDist_of_mem (show A ∈ shape A from mem_orbit_self A)
      (edist_ne_top (shape A) (shape B))

theorem isotropic_rotate {n : ℕ} {A : Body (Space n)} (hA : IsIsotropic A)
    (g : Space n ≃ₗᵢ[ℝ] Space n) : IsIsotropic (rotate g A) := by
  rcases hA with ⟨hconv,hint,hvol,hfirst,c,hc,hsecond⟩
  have emb : MeasurableEmbedding g := g.toMeasurableEquiv.measurableEmbedding
  refine ⟨hconv.linear_image g.toLinearEquiv.toLinearMap,?_,?_,?_,c,hc,?_⟩
  · exact (hint.image g).mono (g.toHomeomorph.isOpenMap.image_interior_subset _)
  · change volume (g.toEquiv '' (A : Set (Space n))) = 1
    rw [g.toEquiv.image_eq_preimage_symm]
    exact (g.symm.measurePreserving.measure_preimage A.isCompact.measurableSet.nullMeasurableSet).trans hvol
  · intro u
    obtain ⟨v,rfl⟩ := g.surjective u
    change (∫ x in g '' (A : Set (Space n)), ⟪g v,x⟫) = 0
    rw [g.measurePreserving.setIntegral_image_emb emb]
    simpa only [g.inner_map_map] using hfirst v
  · intro u
    obtain ⟨v,rfl⟩ := g.surjective u
    change (∫ x in g '' (A : Set (Space n)), ⟪g v,x⟫ ^ 2) = c * ‖g v‖^2
    rw [g.measurePreserving.setIntegral_image_emb emb]
    simpa only [g.inner_map_map,g.norm_map] using hsecond v

theorem full : ∀ n : ℕ, ∃ (Q : Type) (_ : MetricSpace Q) (q : Normalized n → Q),
    Topology.IsQuotientMap q ∧ IsOpenMap q ∧
    (∀ A B, q A = q B ↔ ∃ g : Space n ≃ₗᵢ[ℝ] Space n, rotate g B.val = A.val) ∧
    (∀ A B, ∃ g : Space n ≃ₗᵢ[ℝ] Space n, dist (q A) (q B) = dist A.val (rotate g B.val)) ∧
    (∀ A B (g : Space n ≃ₗᵢ[ℝ] Space n), dist (q A) (q B) ≤ dist A.val (rotate g B.val)) := by
  intro n
  let Q := Set.range fun A : Normalized n => shape A.val
  let q : Normalized n → Q := fun A => ⟨shape A.val,A,rfl⟩
  have surj : Function.Surjective q := by
    rintro ⟨z,A,rfl⟩
    exact ⟨A,rfl⟩
  have lip : LipschitzWith 1 q := LipschitzWith.of_dist_le_mul fun A B => by
    change dist (shape A.val) (shape B.val) ≤ (↑(1 : NNReal) : ℝ) * dist A.val B.val
    simpa only [NNReal.coe_one,one_mul] using shape_nonexpanding A.val B.val
  have op : IsOpenMap q := by
    intro U hU
    apply Metric.isOpen_iff.mpr
    rintro _ ⟨A,hA,rfl⟩
    obtain ⟨r,hr,hsub⟩ := Metric.isOpen_iff.mp hU A hA
    refine ⟨r,hr,?_⟩
    intro y hy
    obtain ⟨B,rfl⟩ := surj y
    obtain ⟨g,hg⟩ := best_alignment A.val B.val
    let B' : Normalized n := ⟨rotate g B.val,isotropic_rotate B.property g⟩
    refine ⟨B',hsub ?_,Subtype.ext (shape_rotate g B.val)⟩
    change dist B'.val A.val < r
    rw [dist_comm]
    change dist A.val (rotate g B.val) < r
    rw [← hg]
    exact (dist_comm (q B) (q A)) ▸ hy
  refine ⟨↑Q,inferInstance,q,op.isQuotientMap lip.continuous surj,op,?_,?_,?_⟩
  · intro A B
    exact Subtype.ext_iff.trans (shape_eq_iff A.val B.val)
  · intro A B
    exact best_alignment A.val B.val
  · intro A B g
    change dist (shape A.val) (shape B.val) ≤ dist A.val (rotate g B.val)
    simpa only [shape_rotate] using shape_nonexpanding A.val (rotate g B.val)

end OMA.S_mo_331587

theorem OMA.solution : type_of% @OMA.S_mo_331587.main := by
  exact OMA.S_mo_331587.full
