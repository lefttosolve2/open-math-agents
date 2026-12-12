import OMAReductions.R_mo_155196_R3

-- Credit: @bravehon8690
-- Adapted the sign argument and the ray estimate of @bigdegenenergy.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-155196.R3.H1.lean
open OMA.S_mo_155196 Set
namespace OMA.R_mo_155196_R3_H2_R1

/-- Local incidence lemma. A corner cannot have only one active line. -/
def H1 : Prop := ∀ L : Set (AffineSubspace ℝ Plane), L.Finite →
    (∀ l ∈ L, IsLine l) → ∀ x ∈ S_mo_155196.Complement L,
    ∀ y ∈ (closure (connectedComponentIn (S_mo_155196.Complement L) x)).extremePoints ℝ,
    ∃ l ∈ L, ∃ m ∈ L, l ≠ m ∧ y ∈ l ∧ y ∈ m

/-- Extension using only signs, directions and pairwise intersections.
If the signed inequalities have no free ray, all feasible intersections
of two distinct lines must belong to a list of at most three points. -/
def H2 : Prop := ∀ lines : Set (AffineSubspace ℝ Plane),
    lines.Finite → 5 ≤ lines.ncard →
    (∀ l ∈ lines, IsLine l) →
    (∃ l ∈ lines, ∃ m ∈ lines, l.direction ≠ m.direction) →
    ∃ L : Set (AffineSubspace ℝ Plane),
      L.Finite ∧ lines ⊆ L ∧ (∀ l ∈ L, IsLine l) ∧
      ∃ f : AffineSubspace ℝ Plane → (Plane →ᵃ[ℝ] ℝ),
        (∀ l ∈ L, ∀ x, x ∈ l ↔ f l x = 0) ∧
        ∀ x : Plane, (∀ l ∈ L, f l x ≠ 0) →
          (∀ v : Plane, (∀ l ∈ L, 0 ≤ f l x * (f l).linear v) → v = 0) →
          ∃ w : Fin 3 → Plane, ∀ y : Plane, (∀ l ∈ L, 0 ≤ f l x * f l y) →
            (∃ l ∈ L, ∃ m ∈ L, l ≠ m ∧ y ∈ l ∧ y ∈ m) → y ∈ range w

theorem triangle {C : Set Plane} (op : IsOpen C) (cv : Convex ℝ C)
    (ne : C.Nonempty) (bd : Bornology.IsBounded C) (w : Fin 3 → Plane)
    (hw : (closure C).extremePoints ℝ ⊆ range w) :
    ∃ v : Fin 3 → Plane, AffineIndependent ℝ v ∧ C = interior (convexHull ℝ (range v)) := by
  classical
  have cp : IsCompact (closure C) := bd.isCompact_closure
  let E := (closure C).extremePoints ℝ
  obtain ⟨p,hp⟩ := cp.extremePoints_nonempty (ne.mono subset_closure)
  let v (i : Fin 3) := if w i ∈ E then w i else p
  have hv : range v = E := by
    ext x
    constructor
    · rintro ⟨i,rfl⟩
      unfold v
      split
      · assumption
      · exact hp
    · intro hx
      obtain ⟨i,rfl⟩ := hw hx
      exact ⟨i,if_pos hx⟩
  have he : convexHull ℝ (range v) = closure C := by
    have hh := closure_convexHull_extremePoints cp cv.closure
    rw [← show range v = (closure C).extremePoints ℝ from hv,
      ((finite_range v).isCompact_convexHull ℝ).isClosed.closure_eq] at hh
    exact hh
  have eq : C = interior (convexHull ℝ (range v)) := by
    rw [he, cv.interior_closure_eq_interior_of_nonempty_interior (by rwa [op.interior_eq]),
      op.interior_eq]
  refine ⟨v,?_,eq⟩
  have ht := interior_convexHull_nonempty_iff_affineSpan_eq_top.mp
    (show (interior (convexHull ℝ (range v))).Nonempty by rwa [← eq])
  rw [affineIndependent_iff_finrank_vectorSpan_eq ℝ v (n:=2) (by decide),
    ← direction_affineSpan, ht]
  rw [AffineSubspace.direction_top, finrank_top]
  simp [Plane]

theorem main : H1 → H2 → OMA.R_mo_155196_R3.H2 := by
  classical
  intro corner extend lines hf hn hl hdir
  obtain ⟨L,fin,sub,good,f,zero,vertices⟩ := extend lines hf hn hl hdir
  refine ⟨L,fin,sub,good,?_⟩
  intro x hx bd
  let D := S_mo_155196.Complement L
  let C := connectedComponentIn D x
  have avoid (y : Plane) : y ∈ D ↔ ∀ l ∈ L, f l y ≠ 0 := by
    simp only [D,S_mo_155196.Complement, mem_compl_iff, mem_iUnion, SetLike.mem_coe,
      not_exists, not_and]
    exact forall_congr' fun l => forall_congr' fun h => not_congr (zero l h y)
  have nx := (avoid x).mp hx
  let U := ⋂ l ∈ L, (f l x • f l : Plane →ᵃ[ℝ] ℝ) ⁻¹' Ioi 0
  have hu (y : Plane) : y ∈ U ↔ ∀ l ∈ L, 0 < f l x * f l y := by simp [U]
  have cv : Convex ℝ U :=
    convex_iInter fun l => convex_iInter fun _ => (convex_Ioi _).affine_preimage _
  have he : C = U := by
    apply Subset.antisymm
    · intro y hy
      apply (hu y).mpr
      intro l hl
      let g := (f l x • f l : Plane →ᵃ[ℝ] ℝ)
      by_contra! bad
      obtain ⟨z,hz,ez⟩ := isPreconnected_connectedComponentIn.intermediate_value hy
        (mem_connectedComponentIn hx) g.continuous_of_finiteDimensional.continuousOn
        (show (0:ℝ) ∈ Icc (g y) (g x) from ⟨bad,mul_self_nonneg _⟩)
      exact mul_ne_zero (nx l hl) ((avoid z).mp (connectedComponentIn_subset _ _ hz) l hl) ez
    · apply cv.isPreconnected.subset_connectedComponentIn
        ((hu x).mpr fun l h => mul_self_pos.mpr (nx l h))
      intro y hy
      exact (avoid y).mpr fun l h e => by
        have := (hu y).mp hy l h
        simp [e] at this
  have nr : ∀ v : Plane, (∀ l ∈ L, 0 ≤ f l x * (f l).linear v) → v = 0 := by
    intro v hv
    by_contra nv
    obtain ⟨M,hM⟩ := isBounded_iff_forall_norm_le.mp bd
    let t := (max M 0 + ‖x‖ + 1) / ‖v‖
    have ht : 0 ≤ t := by unfold t; positivity
    have hm : t • v + x ∈ C := by
      rw [he,hu]
      intro l h
      have shift : f l (t • v + x) = t * (f l).linear v + f l x := by
        simpa [vadd_eq_add] using (f l).map_vadd x (t • v)
      rw [shift,mul_add,mul_left_comm]
      exact add_pos_of_nonneg_of_pos (mul_nonneg ht (hv l h)) (mul_self_pos.mpr (nx l h))
    have ha := hM _ hm
    have hb := norm_sub_le (t • v + x) x
    rw [add_sub_cancel_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht,
      show t * ‖v‖ = _ from div_mul_cancel₀ _ (norm_ne_zero_iff.mpr nv)] at hb
    linarith [le_max_left M 0]
  obtain ⟨w,hw⟩ := vertices x nx nr
  have op : IsOpen D := (fin.isClosed_biUnion (fun l _ => l.closed_of_finiteDimensional)).isOpen_compl
  apply triangle op.connectedComponentIn (by rw [← he] at cv; exact cv)
    ⟨x, mem_connectedComponentIn hx⟩ bd w
  intro y hy
  apply hw y _ (corner L fin good x hx y hy)
  intro l h
  have cl : IsClosed {p : Plane | 0 ≤ f l x * f l p} :=
    isClosed_le continuous_const (continuous_const.mul (f l).continuous_of_finiteDimensional)
  exact closure_minimal (show C ⊆ {p : Plane | 0 ≤ f l x * f l p} from
    fun z hz => ((hu z).mp (he ▸ hz) l h).le) cl (extremePoints_subset hy)

end OMA.R_mo_155196_R3_H2_R1
