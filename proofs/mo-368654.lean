import OMAStatements.S_mo_368654
import Mathlib

open OMA.S_mo_368654
open Set

universe u v w

namespace OMA

lemma generator_mem_closedGraph
    {G H I : Type*} [Group G] [Group H]
    [TopologicalSpace G] [TopologicalSpace H]
    [IsTopologicalGroup G] [IsTopologicalGroup H]
    (s : I → G) (A : I → H) (i : I) :
    (s i, A i) ∈ closedGraph s A := by
  apply Subgroup.le_topologicalClosure
  apply Subgroup.subset_closure
  exact Set.mem_range_self i

lemma closedGraph_graph
    {G : Type u} {I : Type v} {k : Type w}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Field k] [TopologicalSpace k] [IsTopologicalRing k] [T2Space k]
    {n : ℕ} (s : I → G) (ρ : G →* MatrixUnits n k)
    (hρ : Continuous ρ) (z : G × MatrixUnits n k)
    (hz : z ∈ closedGraph s (fun i => ρ (s i))) :
    z.2 = ρ z.1 := by
  let Q : Subgroup (G × MatrixUnits n k) :=
    { carrier := {z | z.2 = ρ z.1}
      one_mem' := by
        change (1 : MatrixUnits n k) = ρ 1
        simp
      mul_mem' := by
        intro a b ha hb
        change a.2 = ρ a.1 at ha
        change b.2 = ρ b.1 at hb
        change a.2 * b.2 = ρ (a.1 * b.1)
        rw [map_mul, ha, hb]
      inv_mem' := by
        intro a ha
        change a.2 = ρ a.1 at ha
        change a.2⁻¹ = ρ a.1⁻¹
        rw [map_inv, ha] }
  have hQclosed : IsClosed (Q : Set (G × MatrixUnits n k)) := by
    change IsClosed {z : G × MatrixUnits n k | z.2 = ρ z.1}
    exact isClosed_eq continuous_snd (hρ.comp continuous_fst)
  have hclosure :
      Subgroup.closure (range (fun i => (s i, ρ (s i)))) ≤ Q := by
    apply (Subgroup.closure_le Q).2
    rintro x ⟨i, rfl⟩
    change ρ (s i) = ρ (s i)
    rfl
  change z ∈ closure
    (Subgroup.closure (range (fun i => (s i, ρ (s i)))) :
      Set (G × MatrixUnits n k)) at hz
  exact closure_minimal (fun _ hx => hclosure hx) hQclosed hz

lemma graph_mem_closedGraph
    {G : Type u} {I : Type v} {k : Type w}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Field k] [TopologicalSpace k] [IsTopologicalRing k] [T2Space k]
    {n : ℕ} (s : I → G) (ρ : G →* MatrixUnits n k)
    (hρ : Continuous ρ)
    (hgen : (Subgroup.closure (range s)).topologicalClosure = ⊤)
    (g : G) :
    (g, ρ g) ∈ closedGraph s (fun i => ρ (s i)) := by
  let C := closedGraph s (fun i => ρ (s i))
  let K : Subgroup G :=
    { carrier := {g | (g, ρ g) ∈ C}
      one_mem' := by
        change (1, ρ 1) ∈ C
        rw [map_one]
        exact C.one_mem
      mul_mem' := by
        intro a b ha hb
        change (a, ρ a) ∈ C at ha
        change (b, ρ b) ∈ C at hb
        change (a * b, ρ (a * b)) ∈ C
        simpa using C.mul_mem ha hb
      inv_mem' := by
        intro a ha
        change (a, ρ a) ∈ C at ha
        change (a⁻¹, ρ a⁻¹) ∈ C
        simpa using C.inv_mem ha }
  have hCclosed : IsClosed (C : Set (G × MatrixUnits n k)) := by
    change IsClosed (closure _)
    exact isClosed_closure
  have hKclosed : IsClosed (K : Set G) := by
    change IsClosed {g : G | (g, ρ g) ∈ C}
    exact hCclosed.preimage (continuous_id.prodMk hρ)
  have hclosure : Subgroup.closure (range s) ≤ K := by
    apply (Subgroup.closure_le K).2
    rintro x ⟨i, rfl⟩
    change (s i, ρ (s i)) ∈ C
    exact generator_mem_closedGraph s (fun i => ρ (s i)) i
  have hg : g ∈ (Subgroup.closure (range s)).topologicalClosure := by
    rw [hgen]
    trivial
  change g ∈ closure (Subgroup.closure (range s) : Set G) at hg
  exact closure_minimal (fun _ hx => hclosure hx) hKclosed hg

def representationTuple
    {G : Type u} {I : Type v} {k : Type w}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Field k] [TopologicalSpace k] [IsTopologicalRing k] [T2Space k]
    {n : ℕ} {s : I → G} {p : I → Polynomial k}
    (hgen : (Subgroup.closure (range s)).topologicalClosure = ⊤)
    (ρ : Reps n s p) : Tuples n s p := by
  let graph : G → closedGraph s (fun i => ρ.val (s i)) := fun g =>
    ⟨(g, ρ.val g), graph_mem_closedGraph s ρ.val ρ.property.1 hgen g⟩
  have hspec (z : closedGraph s (fun i => ρ.val (s i))) :
      z.val.2 = ρ.val z.val.1 :=
    closedGraph_graph s ρ.val ρ.property.1 z z.property
  let e : closedGraph s (fun i => ρ.val (s i)) ≃ₜ G :=
    { toFun := first s (fun i => ρ.val (s i))
      invFun := graph
      left_inv := by
        intro z
        apply Subtype.ext
        apply Prod.ext
        · rfl
        · exact (hspec z).symm
      right_inv := by
        intro g
        rfl
      continuous_toFun := by
        exact continuous_fst.comp continuous_subtype_val
      continuous_invFun := by
        apply Continuous.subtype_mk
        exact continuous_id.prodMk ρ.property.1 }
  exact ⟨fun i => ρ.val (s i), ρ.property.2, e.isHomeomorph⟩

noncomputable def tupleHom
    {G : Type u} {I : Type v} {k : Type w}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Field k] [TopologicalSpace k] [IsTopologicalRing k] [T2Space k]
    {n : ℕ} {s : I → G} {p : I → Polynomial k}
    (τ : Tuples n s p) : G →* MatrixUnits n k := by
  classical
  let h := τ.property.2
  let E := h.homeomorph
  let F : G →* closedGraph s τ.val :=
    { toFun := fun g => E.symm g
      map_one' := by
        apply h.injective
        change E (E.symm 1) = 1
        exact E.apply_symm_apply 1
      map_mul' := by
        intro a b
        apply h.injective
        change E (E.symm (a * b)) = E (E.symm a) * E (E.symm b)
        simp }
  exact (second s τ.val).comp F

lemma continuous_tupleHom
    {G : Type u} {I : Type v} {k : Type w}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Field k] [TopologicalSpace k] [IsTopologicalRing k] [T2Space k]
    {n : ℕ} {s : I → G} {p : I → Polynomial k}
    (τ : Tuples n s p) : Continuous (tupleHom τ) := by
  change Continuous (fun g => (τ.property.2.homeomorph.symm g).val.2)
  exact (continuous_snd.comp continuous_subtype_val).comp
    τ.property.2.homeomorph.symm.continuous

lemma tupleHom_apply_generator
    {G : Type u} {I : Type v} {k : Type w}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Field k] [TopologicalSpace k] [IsTopologicalRing k] [T2Space k]
    {n : ℕ} {s : I → G} {p : I → Polynomial k}
    (τ : Tuples n s p) (i : I) :
    tupleHom τ (s i) = τ.val i := by
  classical
  let E := τ.property.2.homeomorph
  have hFi : E.symm (s i) =
      (⟨(s i, τ.val i), generator_mem_closedGraph s τ.val i⟩ :
        closedGraph s τ.val) := by
    apply τ.property.2.injective
    change E (E.symm (s i)) = s i
    exact E.apply_symm_apply (s i)
  change (E.symm (s i)).val.2 = τ.val i
  rw [hFi]

noncomputable def tupleRepresentation
    {G : Type u} {I : Type v} {k : Type w}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Field k] [TopologicalSpace k] [IsTopologicalRing k] [T2Space k]
    {n : ℕ} {s : I → G} {p : I → Polynomial k}
    (τ : Tuples n s p) : Reps n s p :=
  ⟨tupleHom τ, continuous_tupleHom τ, by
    intro i
    rw [tupleHom_apply_generator]
    exact τ.property.1 i⟩

lemma conjugate_eq_of_generator
    {G : Type u} {I : Type v} {k : Type w}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Field k] [TopologicalSpace k] [IsTopologicalRing k] [T2Space k]
    {n : ℕ} {s : I → G}
    (hgen : (Subgroup.closure (range s)).topologicalClosure = ⊤)
    (ρ τ : G →* MatrixUnits n k)
    (hρ : Continuous ρ) (hτ : Continuous τ)
    (U : MatrixUnits n k)
    (h : ∀ i, U * ρ (s i) * U⁻¹ = τ (s i)) (g : G) :
    U * ρ g * U⁻¹ = τ g := by
  let K : Subgroup G :=
    { carrier := {g | U * ρ g * U⁻¹ = τ g}
      one_mem' := by simp
      mul_mem' := by
        intro a b ha hb
        change U * ρ a * U⁻¹ = τ a at ha
        change U * ρ b * U⁻¹ = τ b at hb
        change U * ρ (a * b) * U⁻¹ = τ (a * b)
        simp only [map_mul]
        calc
          U * (ρ a * ρ b) * U⁻¹ =
              (U * ρ a * U⁻¹) * (U * ρ b * U⁻¹) := by group
          _ = τ a * τ b := by rw [ha, hb]
      inv_mem' := by
        intro a ha
        change U * ρ a * U⁻¹ = τ a at ha
        change U * ρ a⁻¹ * U⁻¹ = τ a⁻¹
        calc
          U * ρ a⁻¹ * U⁻¹ = (U * ρ a * U⁻¹)⁻¹ := by
            simp only [map_inv]
            group
          _ = (τ a)⁻¹ := by rw [ha]
          _ = τ a⁻¹ := by rw [map_inv] }
  have hKclosed : IsClosed (K : Set G) := by
    change IsClosed {g : G | U * ρ g * U⁻¹ = τ g}
    exact isClosed_eq ((continuous_const.mul hρ).mul continuous_const) hτ
  have hclosure : Subgroup.closure (range s) ≤ K := by
    apply (Subgroup.closure_le K).2
    rintro x ⟨i, rfl⟩
    exact h i
  have hg : g ∈ (Subgroup.closure (range s)).topologicalClosure := by
    rw [hgen]
    trivial
  change g ∈ closure (Subgroup.closure (range s) : Set G) at hg
  exact closure_minimal (fun _ hx => hclosure hx) hKclosed hg

lemma reps_ext
    {G : Type u} {I : Type v} {k : Type w}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Field k] [TopologicalSpace k] [IsTopologicalRing k] [T2Space k]
    {n : ℕ} {s : I → G} {p : I → Polynomial k}
    (hgen : (Subgroup.closure (range s)).topologicalClosure = ⊤)
    {ρ τ : Reps n s p}
    (h : ∀ i, ρ.val (s i) = τ.val (s i)) : ρ = τ := by
  apply Subtype.ext
  apply MonoidHom.ext
  intro g
  have hg := conjugate_eq_of_generator hgen ρ.val τ.val
    ρ.property.1 τ.property.1 1 (fun i => by simpa using h i) g
  simpa using hg

lemma presentation_iff
    {k : Type w} [Field k] (d r n : ℕ)
    (R : Fin r → FreeGroup (Fin d)) (p : Fin d → Polynomial k) :
    (∃ ρ : WordGroup R →* MatrixUnits n k,
      ∀ i, (ρ (generator R i)).val.charpoly = p i) ↔
    ∃ A : Fin d → MatrixUnits n k,
      (∀ i, (A i).val.charpoly = p i) ∧
      ∀ j, FreeGroup.lift A (R j) = 1 := by
  constructor
  · rintro ⟨ρ, hρ⟩
    refine ⟨fun i => ρ (generator R i), hρ, ?_⟩
    let φ : FreeGroup (Fin d) →* MatrixUnits n k :=
      ρ.comp (QuotientGroup.mk' (Subgroup.normalClosure (range R)))
    have hφ : FreeGroup.lift (fun i => ρ (generator R i)) = φ := by
      ext i
      simp [φ, generator]
    intro j
    have hR : (QuotientGroup.mk (R j) : WordGroup R) = 1 := by
      apply (QuotientGroup.eq_one_iff (R j)).2
      exact Subgroup.subset_normalClosure (Set.mem_range_self j)
    rw [hφ]
    change ρ (QuotientGroup.mk (R j) : WordGroup R) = 1
    rw [hR, map_one]
  · rintro ⟨A, hA, hrel⟩
    let L := FreeGroup.lift A
    have hker : Subgroup.normalClosure (range R) ≤ L.ker := by
      apply Subgroup.normalClosure_le_normal
      rintro x ⟨j, rfl⟩
      change L (R j) = 1
      exact hrel j
    let ρ : WordGroup R →* MatrixUnits n k := QuotientGroup.lift _ L hker
    refine ⟨ρ, ?_⟩
    intro i
    simpa [ρ, L, generator] using hA i

private def familyA (t : ℂ) : MatrixUnits 2 ℂ where
  val := !![1, t; 0, -1]
  inv := !![1, t; 0, -1]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]

private def familyB : MatrixUnits 2 ℂ where
  val := !![1, 0; 1, -1]
  inv := !![1, 0; 1, -1]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma familyA_charpoly (t : ℂ) :
    (familyA t).val.charpoly = Polynomial.X ^ 2 - 1 := by
  simp [familyA, Matrix.charpoly_fin_two, Matrix.det_fin_two,
    Matrix.trace, Fin.sum_univ_two, sub_eq_add_neg]

private lemma familyB_charpoly :
    familyB.val.charpoly = Polynomial.X ^ 2 - 1 := by
  simp [familyB, Matrix.charpoly_fin_two, Matrix.det_fin_two,
    Matrix.trace, Fin.sum_univ_two, sub_eq_add_neg]

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_368654.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro G I k _ _ _ _ _ _ _ n s p hgen
    constructor
    · let e : Reps n s p ≃ Tuples n s p :=
        { toFun := representationTuple hgen
          invFun := tupleRepresentation
          left_inv := by
            intro ρ
            apply reps_ext hgen
            intro i
            change tupleHom (representationTuple hgen ρ) (s i) = ρ.val (s i)
            rw [tupleHom_apply_generator]
            rfl
          right_inv := by
            intro τ
            apply Subtype.ext
            funext i
            change tupleHom τ (s i) = τ.val i
            exact tupleHom_apply_generator τ i }
      refine ⟨e, ?_⟩
      intro ρ i
      rfl
    · intro ρ τ U
      constructor
      · intro h i
        exact h (s i)
      · intro h g
        exact conjugate_eq_of_generator hgen ρ.val τ.val
          ρ.property.1 τ.property.1 U h g
  · intro k _ d r n R p
    exact presentation_iff d r n R p
  · let f : ℂ → FreeGroup Bool →* MatrixUnits 2 ℂ := fun t =>
      FreeGroup.lift (fun i : Bool => cond i (familyA t) familyB)
    refine ⟨f, ?_, ?_⟩
    · intro t i
      cases i <;> simp [f, familyA_charpoly, familyB_charpoly]
    · intro s t U h
      have hB := h false
      have hA := h true
      simp [f] at hB hA
      have hBcomm : U * familyB = familyB * U := by
        calc
          U * familyB = (U * familyB * U⁻¹) * U := by simp [mul_assoc]
          _ = familyB * U := by rw [hB]
      have hAcomm : U * familyA s = familyA t * U := by
        calc
          U * familyA s = (U * familyA s * U⁻¹) * U := by simp [mul_assoc]
          _ = familyA t * U := by rw [hA]
      have hBval : U.val * familyB.val = familyB.val * U.val := by
        exact congrArg (fun z : MatrixUnits 2 ℂ => z.val) hBcomm
      have hAval : U.val * (familyA s).val = (familyA t).val * U.val := by
        exact congrArg (fun z : MatrixUnits 2 ℂ => z.val) hAcomm
      have hB00 := congrFun (congrFun hBval (0 : Fin 2)) (0 : Fin 2)
      have hB10 := congrFun (congrFun hBval (1 : Fin 2)) (0 : Fin 2)
      have hA00 := congrFun (congrFun hAval (0 : Fin 2)) (0 : Fin 2)
      have hA01 := congrFun (congrFun hAval (0 : Fin 2)) (1 : Fin 2)
      have hA11 := congrFun (congrFun hAval (1 : Fin 2)) (1 : Fin 2)
      simp [familyB, Matrix.mul_apply, Fin.sum_univ_two] at hB00 hB10
      simp [familyA, Matrix.mul_apply, Fin.sum_univ_two] at hA00 hA01 hA11
      have hb : U.val 0 1 = 0 := hB00
      have ha : U.val 0 0 ≠ 0 := by
        intro ha0
        have hValInv : U.val * U.inv = 1 := U.val_inv
        have he := congrFun (congrFun hValInv (0 : Fin 2)) (0 : Fin 2)
        simp [Matrix.mul_apply, Fin.sum_univ_two, ha0, hb] at he
      by_cases hc : U.val 1 0 = 0
      · have hd : U.val 1 1 = U.val 0 0 := by
          rw [hc] at hB10
          linear_combination hB10
        rw [hb, hd] at hA01
        apply mul_left_cancel₀ ha
        linear_combination hA01
      · have ht : t = 0 := hA00.resolve_right hc
        have hs : s = 0 := hA11.resolve_left hc
        rw [hs, ht]
