import RationalProfile
open Set Matrix
namespace TriLower.PartitionProfile

private theorem width_in_row_span {n : ℕ} (P : PartitionProfile n) :
    P.p ∈ Submodule.span ℝ (range (incidence P.tag)) := by
  let A := incidence P.tag
  have mem (x : Fin 3 × Option (Fin n) → ℝ) : Aᵀ *ᵥ x ∈ Submodule.span ℝ (range A) := by
    change Aᵀ.mulVecLin x ∈ Submodule.span ℝ (range Aᵀ.col)
    rw [←Matrix.range_mulVecLin]
    exact LinearMap.mem_range_self _ _
  let unit (row : Fin 3 × Option (Fin n)) : ℝ := if row.1=0 then 1 else 0
  have one : Aᵀ *ᵥ unit = fun _ => 1 := by
    funext v
    change (∑ row : Fin 3 × Option (Fin n), (if P.tag row.1 v=row.2 then (1:ℝ) else 0)*unit row)=1
    rw [Fintype.sum_prod_type]
    simp [unit]
  have h := P.tile_matrix
  change P.p + Aᵀ *ᵥ _ = _ at h
  rw [←one] at h
  rw [eq_sub_of_add_eq h]
  exact Submodule.sub_mem _ (mem _) (mem _)

theorem gram_rows {n : ℕ} (P : PartitionProfile n) :
    ∃ r : ℕ, r≤n ∧ ∃ (B : Matrix (Fin r) (Fin n) ℤ),
      (∀ i j,B i j=0 ∨ B i j=1) ∧ (∀ v, ∑ i, B i v ≤ 3) ∧
      ∃ (w : Fin r → ℤ) (C : Matrix (Fin r) (Fin n) ℝ),
        B.map (fun z : ℤ => (z : ℝ))=C ∧ (C *ᵥ P.p=fun i=>(w i : ℝ)) ∧
        P.p∈Submodule.span ℝ (range C.row) ∧ LinearIndependent ℝ C.row := by
  classical
  let A := incidence P.tag
  obtain ⟨κ,a,inj,span,ind⟩ := exists_linearIndependent' ℝ A
  let := Finite.of_injective a inj
  let := Fintype.ofFinite κ
  let r := Fintype.card κ
  let e := (Fintype.equivFin κ).symm
  let B : Matrix (Fin r) (Fin n) ℤ := fun u v => if P.tag (a (e u)).1 v = (a (e u)).2 then 1 else 0
  let C : Matrix (Fin r) (Fin n) ℝ := fun u => A (a (e u))
  have key : B.map (fun z : ℤ => (z : ℝ))=C := by
    ext u v
    change ((if P.tag (a (e u)).1 v = (a (e u)).2 then 1 else 0 : ℤ) : ℝ)=_
    by_cases h : P.tag (a (e u)).1 v=(a (e u)).2 <;> simp [C,A,incidence,h]
  have ci : LinearIndependent ℝ C.row := ind.comp e e.injective
  have cr : range C.row=range (A ∘ a) := e.surjective.range_comp (A ∘ a)
  have sp : P.p ∈ Submodule.span ℝ (range C.row) := by rw [cr,span]; exact width_in_row_span P
  let w (u : Fin r) : ℤ := if (a (e u)).2=none then 1 else 0
  have bal : C *ᵥ P.p=fun u=>(w u : ℝ) := by
    funext u
    change (A *ᵥ P.p) (a (e u))=_
    rw [show A *ᵥ P.p=rhs from P.balance_matrix]
    simp [w,rhs,apply_ite (fun z : ℤ => (z : ℝ))]
  refine ⟨r,by simpa [r,Module.finrank_pi] using ind.fintype_card_le_finrank,B,?_,?_,w,C,key,bal,sp,ci⟩
  · intro u v
    dsimp [B]
    split <;> simp
  · intro v
    let F (h : Fin 3 × Option (Fin n)) : ℤ := if P.tag h.1 v=h.2 then 1 else 0
    calc
      ∑ u,B u v = ∑ h ∈ Finset.univ.image (a ∘ e),F h :=
        (Finset.sum_image (g:=a ∘ e) (f:=F) (fun i _ j _ h => e.injective (inj h))).symm
      _ ≤ ∑ h,F h := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun h _ _ => by dsimp [F]; split <;> norm_num)
      _ = 3 := by rw [Fintype.sum_prod_type]; simp [F]

end TriLower.PartitionProfile
