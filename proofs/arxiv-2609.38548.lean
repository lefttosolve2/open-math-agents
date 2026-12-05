import OMAStatements.S_arxiv_2609_38548
import Mathlib

open scoped TensorProduct
open OMA.S_arxiv_2609_38548

namespace H1Aux2609

lemma regular {W : Type*} [AddCommGroup W] [Module ℂ W] (A : W →ₗ[ℂ] W) :
    ∃ B : W →ₗ[ℂ] W, ∀ v, A (B (A v)) = A v := by
  have hf : LinearMap.ker ((LinearMap.ker A).liftQ A le_rfl) = ⊥ :=
    Submodule.ker_liftQ_eq_bot' (LinearMap.ker A) A rfl
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective _ hf
  obtain ⟨σ, hσ⟩ := LinearMap.exists_rightInverse_of_surjective (LinearMap.ker A).mkQ
    (Submodule.range_mkQ _)
  have h3 : ∀ x, (LinearMap.ker A).liftQ A le_rfl ((LinearMap.ker A).mkQ x) = A x :=
    fun x => Submodule.liftQ_apply _ _ x
  refine ⟨σ ∘ₗ g, fun v => ?_⟩
  have h1 : g (A v) = (LinearMap.ker A).mkQ v := by
    have := LinearMap.congr_fun hg ((LinearMap.ker A).mkQ v)
    rw [LinearMap.comp_apply, h3] at this
    exact this
  have h2 : (LinearMap.ker A).mkQ (σ ((LinearMap.ker A).mkQ v)) = (LinearMap.ker A).mkQ v :=
    LinearMap.congr_fun hσ ((LinearMap.ker A).mkQ v)
  rw [LinearMap.comp_apply, h1, ← h3 (σ _), h2, h3]

variable {ι : Type*} [DecidableEq ι] {V : ι → Type*} [∀ i, AddCommGroup (V i)]
  [∀ i, Module ℂ (V i)]

noncomputable def T (i : ι) (f : V i →ₗ[ℂ] V i) : (⨂[ℂ] j, V j) →ₗ[ℂ] (⨂[ℂ] j, V j) :=
  PiTensorProduct.map (Function.update (fun j => (LinearMap.id : V j →ₗ[ℂ] V j)) i f)

lemma T_comp (i : ι) (f g : V i →ₗ[ℂ] V i) : T i (f ∘ₗ g) = T i f ∘ₗ T i g := by
  unfold T
  rw [← PiTensorProduct.map_comp]
  congr 1
  funext j
  by_cases h : j = i
  · subst h; simp
  · simp [Function.update_of_ne h]

lemma T_id (i : ι) : T i (LinearMap.id : V i →ₗ[ℂ] V i) = LinearMap.id := by
  unfold T
  have e : Function.update (fun j => (LinearMap.id : V j →ₗ[ℂ] V j)) i LinearMap.id =
      fun j => LinearMap.id := by
    funext j
    by_cases h : j = i
    · subst h; simp
    · simp [Function.update_of_ne h]
  rw [e]
  exact PiTensorProduct.map_id

lemma T_sub (i : ι) (f g : V i →ₗ[ℂ] V i) : T i (f - g) = T i f - T i g := by
  unfold T
  have := PiTensorProduct.map_update_add (fun j => (LinearMap.id : V j →ₗ[ℂ] V j)) i (f - g) g
  rw [sub_add_cancel] at this
  exact eq_sub_of_add_eq this.symm

end H1Aux2609

open H1Aux2609 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2609_38548.main := by
  intro ι _ V _ _ A
  classical
  choose B hB using fun i => regular (A i)
  have hcoord : ∀ i, coordinate A i = T i (A i) := fun i => rfl
  have hAP : ∀ i v, A i ((LinearMap.id - B i ∘ₗ A i : V i →ₗ[ℂ] V i) v) = 0 := by
    intro i v
    rw [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply, map_sub, hB i v, sub_self]
  apply le_antisymm
  · intro x hx
    rw [LinearMap.mem_ker] at hx
    have hx' : ∀ i, T i (A i) x = 0 := by
      intro i
      have := congr_fun hx i
      rw [← hcoord]
      exact this
    have hT : ∀ i, T i (LinearMap.id - B i ∘ₗ A i : V i →ₗ[ℂ] V i) x = x := by
      intro i
      have h1 : T i (B i ∘ₗ A i) x = 0 := by
        rw [T_comp, LinearMap.comp_apply, hx' i, map_zero]
      rw [T_sub, T_id, LinearMap.sub_apply, h1, sub_zero, LinearMap.id_apply]
    have hS : ∀ s : Finset ι, PiTensorProduct.map
        (fun j => if j ∈ s then (LinearMap.id - B j ∘ₗ A j : V j →ₗ[ℂ] V j) else (LinearMap.id : V j →ₗ[ℂ] V j)) x
          = x := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        have e : (fun j => if j ∈ (∅ : Finset ι) then (LinearMap.id - B j ∘ₗ A j : V j →ₗ[ℂ] V j)
            else (LinearMap.id : V j →ₗ[ℂ] V j)) = fun j => LinearMap.id := by
          funext j; simp
        rw [e, PiTensorProduct.map_id, LinearMap.id_apply]
      | insert a s ha ih =>
        have e : (fun j => if j ∈ insert a s then (LinearMap.id - B j ∘ₗ A j : V j →ₗ[ℂ] V j)
            else (LinearMap.id : V j →ₗ[ℂ] V j)) =
            fun j => (Function.update (fun j => (LinearMap.id : V j →ₗ[ℂ] V j)) a
              (LinearMap.id - B a ∘ₗ A a : V a →ₗ[ℂ] V a) j) ∘ₗ
              (if j ∈ s then (LinearMap.id - B j ∘ₗ A j : V j →ₗ[ℂ] V j) else LinearMap.id) := by
          funext j
          by_cases h : j = a
          · subst h; simp [ha]
          · simp [Function.update_of_ne h, h]
        rw [e, PiTensorProduct.map_comp, LinearMap.comp_apply, ih]
        exact hT a
    have hU : PiTensorProduct.map (fun j => (LinearMap.id - B j ∘ₗ A j : V j →ₗ[ℂ] V j)) x = x := by
      have := hS Finset.univ
      simpa using this
    refine ⟨PiTensorProduct.map (fun j => LinearMap.codRestrict (LinearMap.ker (A j))
      (LinearMap.id - B j ∘ₗ A j : V j →ₗ[ℂ] V j) (fun v => hAP j v)) x, ?_⟩
    unfold PiTensorProduct.mapIncl
    rw [← LinearMap.comp_apply, ← PiTensorProduct.map_comp]
    have e : (fun j => (LinearMap.ker (A j)).subtype ∘ₗ LinearMap.codRestrict (LinearMap.ker (A j))
        (LinearMap.id - B j ∘ₗ A j : V j →ₗ[ℂ] V j) (fun v => hAP j v)) = fun j => (LinearMap.id - B j ∘ₗ A j : V j →ₗ[ℂ] V j) := by
      funext j
      exact LinearMap.subtype_comp_codRestrict _ _ _
    rw [e]
    exact hU
  · rintro _ ⟨z, rfl⟩
    rw [LinearMap.mem_ker]
    funext i
    show coordinate A i (PiTensorProduct.mapIncl (fun j => LinearMap.ker (A j)) z) = 0
    rw [hcoord]
    induction z using PiTensorProduct.induction_on with
    | smul_tprod r f =>
      have h1 : PiTensorProduct.mapIncl (fun j => LinearMap.ker (A j)) (PiTensorProduct.tprod ℂ f)
          = PiTensorProduct.tprod ℂ (fun j => (f j : V j)) := PiTensorProduct.map_tprod _ _
      have h2 : T i (A i) (PiTensorProduct.tprod ℂ (fun j => (f j : V j))) =
          PiTensorProduct.tprod ℂ (fun j => Function.update
            (fun j => (LinearMap.id : V j →ₗ[ℂ] V j)) i (A i) j (f j : V j)) :=
        PiTensorProduct.map_tprod _ _
      have h3 : PiTensorProduct.tprod ℂ (fun j => Function.update
            (fun j => (LinearMap.id : V j →ₗ[ℂ] V j)) i (A i) j (f j : V j)) = 0 :=
        (PiTensorProduct.tprod ℂ).map_coord_zero i (by simp)
      rw [map_smul, map_smul, h1, h2, h3, smul_zero]
    | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
