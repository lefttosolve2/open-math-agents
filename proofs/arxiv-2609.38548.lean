import OMAStatements.S_arxiv_2609_38548
open scoped TensorProduct
open PiTensorProduct LinearMap Function OMA.S_arxiv_2609_38548

private lemma inner_inv {V : Type*} [AddCommGroup V] [Module ℂ V] (f : V →ₗ[ℂ] V) :
    ∃ g : V →ₗ[ℂ] V, ∀ v, f (g (f v)) = f v := by
  obtain ⟨s,hs⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨g,hg⟩ := s.exists_extend
  refine ⟨g,fun v => ?_⟩
  have h1 := LinearMap.congr_fun hg (f.rangeRestrict v)
  have h2 := congrArg Subtype.val (LinearMap.congr_fun hs (f.rangeRestrict v))
  change g (f v) = s (f.rangeRestrict v) at h1
  change f (s (f.rangeRestrict v)) = f v at h2
  rwa [h1]

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_38548.main := by
  classical
  intro ι _ V _ _ A
  choose g hg using fun i => inner_inv (A i)
  let I (j : ι) := (LinearMap.id : V j →ₗ[ℂ] V j)
  let P (j : ι) := I j - g j ∘ₗ A j
  let K (j : ι) : V j →ₗ[ℂ] LinearMap.ker (A j) := (P j).codRestrict _ (fun v => by
    change A j (v - g j (A j v)) = 0; rw [map_sub,hg,sub_self])
  ext x
  constructor
  · intro hx
    have hzero (i : ι) : coordinate A i x = 0 := congrFun (LinearMap.mem_ker.mp hx) i
    let F (s : Finset ι) (j : ι) := if j ∈ s then P j else I j
    have step (s : Finset ι) : PiTensorProduct.map (F s) x = x := by
      induction s using Finset.induction_on with
      | empty => simp [F,I]
      | @insert i s hi ih =>
        have hcomp : PiTensorProduct.map (update (F s) i (g i ∘ₗ A i)) =
            PiTensorProduct.map (update (F s) i (g i)) ∘ₗ coordinate A i := by
          unfold coordinate
          rw [← PiTensorProduct.map_comp]
          congr 1
          funext j
          by_cases hj : j = i
          · subst j; simp
          · simp [update_of_ne hj]
        have hz : PiTensorProduct.map (update (F s) i (g i ∘ₗ A i)) x = 0 := by
          rw [hcomp,LinearMap.comp_apply,hzero,map_zero]
        have he := PiTensorProduct.map_update_add (F s) i (P i) (g i ∘ₗ A i)
        have hfull : update (F s) i (P i + g i ∘ₗ A i) = F s := by
          funext j; by_cases hj : j = i
          · subst j; simp [F,P,hi]
          · simp [update_of_ne hj]
        have hins : F (insert i s) = update (F s) i (P i) := by
          funext j; by_cases hj : j = i
          · subst j; simp [F]
          · simp [F,update_of_ne hj,hj]
        rw [hfull] at he
        have hval := LinearMap.congr_fun he x
        rw [LinearMap.add_apply,hz,add_zero,ih] at hval
        rw [hins]; exact hval.symm
    refine ⟨PiTensorProduct.map K x,?_⟩
    change (PiTensorProduct.map (fun i => (ker (A i)).subtype) ∘ₗ PiTensorProduct.map K) x = x
    rw [← PiTensorProduct.map_comp]
    simpa [F,K] using step Finset.univ
  · rintro ⟨y,rfl⟩
    apply LinearMap.mem_ker.mpr
    funext i
    change (PiTensorProduct.map (update I i (A i)) ∘ₗ PiTensorProduct.map (fun j => (ker (A j)).subtype)) y = 0
    rw [← PiTensorProduct.map_comp]
    have hz := (PiTensorProduct.mapMultilinear ℂ (fun j => ker (A j)) V).map_coord_zero
      (m := fun j => update I i (A i) j ∘ₗ (ker (A j)).subtype) i (by
        ext t; simpa using t.property)
    change PiTensorProduct.map _ = 0 at hz
    rw [hz]; rfl

