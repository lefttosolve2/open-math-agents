import OMAStatements.S_arxiv_2609_38548

open scoped TensorProduct
open PiTensorProduct

namespace OMA.Aux

lemma factor {W : Type*} [AddCommGroup W] [Module ℂ W] (A f : W →ₗ[ℂ] W)
    (h : LinearMap.ker A ≤ LinearMap.ker f) :
    ∃ B : W →ₗ[ℂ] W, B ∘ₗ A = f := by
  obtain ⟨g, hg⟩ := LinearMap.exists_extend
    ((A.ker.liftQ f h) ∘ₗ (A.quotKerEquivRange.symm : LinearMap.range A →ₗ[ℂ] _))
  refine ⟨g, LinearMap.ext fun x => ?_⟩
  have := LinearMap.congr_fun hg ⟨A x, LinearMap.mem_range_self A x⟩
  simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype,
    LinearEquiv.coe_coe] at this
  rw [LinearMap.quotKerEquivRange_symm_apply_image] at this
  simpa using this

end OMA.Aux

open OMA.Aux in
theorem OMA.solution : type_of% @OMA.S_arxiv_2609_38548.main := by
  intro ι _ V _ _ A
  classical
  apply le_antisymm
  · intro x hx
    have hk : ∀ k, OMA.S_arxiv_2609_38548.coordinate A k x = 0 := by
      intro k
      have := congr_fun (LinearMap.mem_ker.mp hx) k
      simpa using this
    have hW : ∀ i, ∃ W : Submodule ℂ (V i), IsCompl (LinearMap.ker (A i)) W :=
      fun i => Submodule.exists_isCompl _
    choose W hW using hW
    let pr : ∀ i, V i →ₗ[ℂ] LinearMap.ker (A i) := fun i =>
      Submodule.linearProjOfIsCompl _ (W i) (hW i)
    let q : ∀ i, V i →ₗ[ℂ] V i := fun i => (LinearMap.ker (A i)).subtype ∘ₗ pr i
    have hB : ∀ i, ∃ B : V i →ₗ[ℂ] V i, B ∘ₗ A i = LinearMap.id - q i := by
      intro i
      apply factor
      intro v hv
      have : pr i v = ⟨v, hv⟩ := Submodule.linearProjOfIsCompl_apply_left (hW i) ⟨v, hv⟩
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply]
      show v - ((pr i v : LinearMap.ker (A i)) : V i) = 0
      rw [this, sub_self]
    choose B hB using hB
    have hupd : ∀ k, PiTensorProduct.map (Function.update (fun j => (LinearMap.id : V j →ₗ[ℂ] V j)) k (q k)) x = x := by
      intro k
      have h1 := PiTensorProduct.map_update_add (f := fun j => (LinearMap.id : V j →ₗ[ℂ] V j)) k (q k) (LinearMap.id - q k)
      have h2 : Function.update (fun j => (LinearMap.id : V j →ₗ[ℂ] V j)) k (LinearMap.id - q k)
          = fun j => Function.update (fun j => (LinearMap.id : V j →ₗ[ℂ] V j)) k (B k) j ∘ₗ
              Function.update (fun j => (LinearMap.id : V j →ₗ[ℂ] V j)) k (A k) j := by
        funext j
        by_cases hj : j = k
        · subst hj; simp [hB]
        · simp [hj]
      rw [h2, PiTensorProduct.map_comp] at h1
      have h3 : q k + (LinearMap.id - q k) = LinearMap.id := by abel
      rw [h3, Function.update_eq_self_iff.mpr rfl, PiTensorProduct.map_id] at h1
      have h4 := LinearMap.congr_fun h1 x
      have h5 := hk k
      unfold OMA.S_arxiv_2609_38548.coordinate at h5
      simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply] at h4
      rw [h5, map_zero, add_zero] at h4
      exact h4.symm
    have hs : ∀ s : Finset ι, PiTensorProduct.map (fun j => if j ∈ s then q j else LinearMap.id) x = x := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [PiTensorProduct.map_id]
      | insert a s ha ih =>
        have : (fun j => if j ∈ insert a s then q j else LinearMap.id) =
            fun j => (fun j => if j ∈ s then q j else LinearMap.id) j ∘ₗ
              Function.update (fun j => (LinearMap.id : V j →ₗ[ℂ] V j)) a (q a) j := by
          funext j
          by_cases hj : j = a
          · subst hj; simp [ha]
          · simp [hj]
        rw [this, PiTensorProduct.map_comp, LinearMap.comp_apply, hupd, ih]
    have := hs Finset.univ
    simp only [Finset.mem_univ, if_true] at this
    refine ⟨PiTensorProduct.map pr x, ?_⟩
    refine Eq.trans ?_ this
    show (PiTensorProduct.map (fun i => (LinearMap.ker (A i)).subtype) ∘ₗ PiTensorProduct.map pr) x = _
    rw [← PiTensorProduct.map_comp]
  · rintro _ ⟨y, rfl⟩
    rw [LinearMap.mem_ker]
    funext k
    simp only [LinearMap.pi_apply, Pi.zero_apply]
    unfold OMA.S_arxiv_2609_38548.coordinate
    show (PiTensorProduct.map _ ∘ₗ PiTensorProduct.mapIncl _) y = 0
    unfold PiTensorProduct.mapIncl
    rw [← PiTensorProduct.map_comp]
    have : PiTensorProduct.map (fun i => Function.update (fun j => (LinearMap.id : V j →ₗ[ℂ] V j)) k (A k) i ∘ₗ (LinearMap.ker (A i)).subtype) = 0 := by
      ext m
      simp only [LinearMap.compMultilinearMap_apply, PiTensorProduct.map_tprod, LinearMap.zero_apply]
      apply MultilinearMap.map_coord_zero _ k
      simp
    rw [this]; rfl
