import OMAStatements.S_mo_420966

open CategoryTheory CategoryTheory.Limits
open OMA.S_mo_420966
open scoped DirectSum

private noncomputable def component (i : ℤ) (j : ℤ × ℤ) : Submodule ℚ ℚ :=
  if i = j.1 then ⊤ else ⊥

private noncomputable def row (i : ℤ) : Bi :=
  fun j => ModuleCat.of ℚ (component i j)

private def source : Bi := fun _ => ModuleCat.of ℚ ℚ

private noncomputable def projection (i : ℤ) : source ⟶ row i :=
  fun j => if h : i = j.1 then
    ModuleCat.ofHom (LinearMap.codRestrict (component i j) LinearMap.id
      (by intro x; simp [component, h]))
  else 0

private def val {i : ℤ} {j : ℤ × ℤ} (x : row i j) : ℚ :=
  (show component i j from x).val

private theorem projection_top (i : ℤ) (j : ℤ × ℤ) (h : i = j.1) (x : ℚ) :
    val ((projection i j) x) = x := by
  simp [projection, h, val]
  rfl

private theorem component_zero (i : ℤ) (j : ℤ × ℤ) (h : i ≠ j.1)
    (x : row i j) : x = 0 := by
  apply Subtype.ext
  change val x = 0
  have hx := (show component i j from x).property
  simpa [component, h, val] using hx

private noncomputable def rowProduct : Fan row := Fan.mk source projection

private noncomputable def rowProductLimit : IsLimit rowProduct := by
  refine Fan.IsLimit.mk rowProduct
    (fun s j => s.proj j.1 j ≫ ModuleCat.ofHom (component j.1 j).subtype) ?_ ?_
  · intro s i
    ext j v
    by_cases h : i = j.1
    · subst i
      apply Subtype.ext
      change val ((projection j.1 j) (val ((s.proj j.1 j) v))) = _
      rw [projection_top _ _ rfl]
      rfl
    · exact (component_zero _ _ h _).trans (component_zero _ _ h _).symm
  · intro s f hf
    ext j v
    have h := congrArg (fun g : s.pt ⟶ row j.1 => val ((g j) v)) (hf j.1)
    change val ((projection j.1 j) ((f j) v)) = val ((s.proj j.1 j) v) at h
    exact (projection_top j.1 j rfl ((f j) v)).symm.trans h

private noncomputable def unitVector (i z : ℤ) :
    row i (i, z - i) := ⟨1, by simp [component]⟩

private def test : Gr := fun _ => ModuleCat.of ℚ ℚ

private noncomputable def allOnes (i : ℤ) : test ⟶ totalDegree.obj (row i) :=
  fun z => ModuleCat.ofHom
    ((DirectSum.lof ℚ ℤ (fun j => row i (j, z - j)) i).comp
      ((LinearMap.id : ℚ →ₗ[ℚ] ℚ).smulRight (unitVector i z)))

theorem OMA.solution : type_of% @OMA.S_mo_420966.main := by
  intro hadj
  letI := hadj
  let h := isLimitFanMkObjOfIsLimit totalDegree row projection rowProductLimit
  let lift := h.lift (Fan.mk test allOnes)
  let x : ⨁ j : ℤ, source (j, (0 : ℤ) - j) := (lift 0) (1 : ℚ)
  have hx (i : ℤ) : x i = (1 : ℚ) := by
    have hi := h.fac (Fan.mk test allOnes) ⟨i⟩
    have hc := congrArg (fun f : test ⟶ totalDegree.obj (row i) =>
      let y : ⨁ j : ℤ, row i (j, (0 : ℤ) - j) := (f 0) (1 : ℚ)
      val (y i)) hi
    change val ((DirectSum.lmap
      (fun j : ℤ => (projection i (j, (0 : ℤ) - j)).hom) x) i) =
        val (((DirectSum.lof ℚ ℤ (fun j => row i (j, (0 : ℤ) - j)) i)
          (1 • unitVector i 0)) i) at hc
    rw [DirectSum.lmap_apply, one_smul, DirectSum.lof_eq_of, DirectSum.of_apply, dif_pos rfl] at hc
    exact (projection_top i (i, (0 : ℤ) - i) rfl (x i)).symm.trans hc
  have hInf : (Set.univ : Set ℤ).Finite := by
    refine (DFinsupp.finite_support x).subset ?_
    intro i _
    change x i ≠ 0
    rw [hx i]
    exact (one_ne_zero : (1 : ℚ) ≠ 0)
  exact Set.infinite_univ hInf
