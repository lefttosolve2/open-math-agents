import OMAStatements.S_arxiv_2609_38548

namespace OMA.P_arxiv_2609_38548

open OMA.S_arxiv_2609_38548
open scoped TensorProduct

private lemma map_update_comp {ι : Type*} [DecidableEq ι] {V : ι → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    (i : ι) (f g : V i →ₗ[ℂ] V i) :
    (PiTensorProduct.map (Function.update (fun _ => LinearMap.id) i f)).comp
      (PiTensorProduct.map (Function.update (fun _ => LinearMap.id) i g)) =
    PiTensorProduct.map (Function.update (fun _ => LinearMap.id) i (f.comp g)) := by
  rw [← PiTensorProduct.map_comp]
  congr 1
  funext j
  by_cases hji : j = i
  · subst hji; simp
  · simp [hji]

private lemma map_update_sub {ι : Type*} [DecidableEq ι] {V : ι → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    (i : ι) (f g : V i →ₗ[ℂ] V i) :
    PiTensorProduct.map (Function.update (fun _ => LinearMap.id) i (f - g)) =
    PiTensorProduct.map (Function.update (fun _ => LinearMap.id) i f) -
    PiTensorProduct.map (Function.update (fun _ => LinearMap.id) i g) := by
  apply PiTensorProduct.ext
  ext x
  simp only [LinearMap.compMultilinearMap_apply, PiTensorProduct.map_tprod,
    LinearMap.sub_apply]
  have h1 : (fun j => Function.update (fun _ => LinearMap.id) i (f - g) j (x j)) =
      Function.update x i (f (x i) - g (x i)) := by
    funext j
    by_cases h : j = i
    · subst h; simp
    · simp [h]
  have h2 : (fun j => Function.update (fun _ => LinearMap.id) i f j (x j)) =
      Function.update x i (f (x i)) := by
    funext j
    by_cases h : j = i
    · subst h; simp
    · simp [h]
  have h3 : (fun j => Function.update (fun _ => LinearMap.id) i g j (x j)) =
      Function.update x i (g (x i)) := by
    funext j
    by_cases h : j = i
    · subst h; simp
    · simp [h]
  rw [h1, h2, h3, MultilinearMap.map_update_sub]

private lemma exists_proj_and_retract {V : Type*} [AddCommGroup V] [Module ℂ V]
    (A : V →ₗ[ℂ] V) :
    ∃ (p : V →ₗ[ℂ] LinearMap.ker A) (S : V →ₗ[ℂ] V),
      (∀ x : LinearMap.ker A, p x.val = x) ∧
      S.comp A = LinearMap.id - (LinearMap.ker A).subtype.comp p := by
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl (LinearMap.ker A)
  let p : V →ₗ[ℂ] LinearMap.ker A := Submodule.projectionOnto (LinearMap.ker A) W hW
  have hAW_ker : LinearMap.ker (A.comp W.subtype) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro w hw
    have hmem : w.val ∈ LinearMap.ker A ⊓ W := ⟨LinearMap.mem_ker.mp hw, w.property⟩
    rw [hW.inf_eq_bot] at hmem
    exact Subtype.ext hmem
  obtain ⟨L, hL⟩ := (A.comp W.subtype).exists_leftInverse_of_injective hAW_ker
  refine ⟨p, W.subtype.comp L, fun x => Submodule.projectionOnto_apply_left hW x, ?_⟩
  ext v
  have hmem : v ∈ LinearMap.ker A ⊔ W := by rw [hW.sup_eq_top]; trivial
  obtain ⟨k, hk, w, hw, hkw⟩ := Submodule.mem_sup.mp hmem
  have hpv : p v = ⟨k, hk⟩ := by
    rw [← hkw, map_add, Submodule.projectionOnto_apply_left hW ⟨k, hk⟩,
      Submodule.projectionOnto_apply_right hW ⟨w, hw⟩, add_zero]
  have hAv : A v = (A.comp W.subtype) ⟨w, hw⟩ := by
    rw [← hkw, map_add, LinearMap.mem_ker.mp hk, zero_add]
    rfl
  have hLval : L (A (W.subtype ⟨w, hw⟩)) = ⟨w, hw⟩ := LinearMap.congr_fun hL ⟨w, hw⟩
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply, hAv, hpv, hLval]
  change w = v - k
  exact eq_sub_of_add_eq' hkw

theorem solution : type_of% @OMA.S_arxiv_2609_38548.main := by
  intro ι _ V _ _ A
  classical
  apply le_antisymm
  · intro z hz
    have hcoord : ∀ i : ι, coordinate A i z = 0 := fun i =>
      congrFun (LinearMap.mem_ker.mp hz) i
    choose p S hp hSA using fun i => exists_proj_and_retract (A i)
    let q : ∀ i, V i →ₗ[ℂ] V i := fun i => (LinearMap.ker (A i)).subtype.comp (p i)
    let Q : ι → (⨂[ℂ] j, V j) →ₗ[ℂ] (⨂[ℂ] j, V j) := fun i =>
      PiTensorProduct.map (Function.update (fun _ => LinearMap.id) i (q i))
    have hQz : ∀ i : ι, Q i z = z := by
      intro i
      have h0 : PiTensorProduct.map (Function.update (fun _ => LinearMap.id) i (S i))
          (coordinate A i z) = 0 := by rw [hcoord i, map_zero]
      have h1 : (PiTensorProduct.map (Function.update (fun _ => LinearMap.id) i (S i))).comp
          (coordinate A i) =
          PiTensorProduct.map (Function.update (fun _ => LinearMap.id) i (LinearMap.id - q i)) := by
        unfold coordinate
        rw [map_update_comp, hSA i]
      have h2 := LinearMap.congr_fun h1 z
      rw [LinearMap.comp_apply, h0, map_update_sub, LinearMap.sub_apply] at h2
      have hid : PiTensorProduct.map (Function.update (fun _ : ι => LinearMap.id) i
          (LinearMap.id : V i →ₗ[ℂ] V i)) = LinearMap.id := by
        have hfun : Function.update (fun _ : ι => LinearMap.id) i (LinearMap.id : V i →ₗ[ℂ] V i) =
            fun _ => LinearMap.id := by
          funext j
          by_cases h : j = i
          · subst h; simp
          · simp [h]
        rw [hfun]
        apply PiTensorProduct.ext; ext x; simp
      rw [hid, LinearMap.id_apply] at h2
      exact (sub_eq_zero.mp h2.symm).symm
    -- For any finset s, applying q on s and id off s fixes z
    have hfinset : ∀ s : Finset ι,
        PiTensorProduct.map (fun j => if j ∈ s then q j else LinearMap.id) z = z := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        have hid : PiTensorProduct.map (fun j : ι => (LinearMap.id : V j →ₗ[ℂ] V j)) =
            LinearMap.id := by
          apply PiTensorProduct.ext; ext x; simp
        have h1 : PiTensorProduct.map (fun j : ι => (LinearMap.id : V j →ₗ[ℂ] V j)) z = z :=
          LinearMap.congr_fun hid z
        simpa only [Finset.notMem_empty, ↓reduceIte] using h1
      | insert a s ha ih =>
        have hcomp : PiTensorProduct.map (fun j => if j ∈ insert a s then q j else LinearMap.id) =
            (PiTensorProduct.map (fun j => if j ∈ s then q j else LinearMap.id)).comp (Q a) := by
          rw [← PiTensorProduct.map_comp]
          congr 1
          funext j
          by_cases hja : j = a
          · subst hja; simp [ha]
          · simp [hja]
        rw [hcomp, LinearMap.comp_apply, hQz a, ih]
    have hall := hfinset Finset.univ
    have hmap_eq : PiTensorProduct.map (fun j => if j ∈ (Finset.univ : Finset ι) then q j else LinearMap.id) =
        (PiTensorProduct.mapIncl (fun i => LinearMap.ker (A i))).comp (PiTensorProduct.map p) := by
      unfold PiTensorProduct.mapIncl
      rw [← PiTensorProduct.map_comp]
      congr 1
      funext j
      simp [q]
    rw [hmap_eq, LinearMap.comp_apply] at hall
    exact ⟨PiTensorProduct.map p z, hall⟩
  · rintro _ ⟨w, rfl⟩
    rw [LinearMap.mem_ker]
    funext i
    simp only [LinearMap.pi_apply, Pi.zero_apply]
    induction w using PiTensorProduct.induction_on with
    | smul_tprod c x =>
      simp only [map_smul, PiTensorProduct.mapIncl, PiTensorProduct.map_tprod, coordinate]
      have hzero : (fun j => Function.update (fun _ => LinearMap.id) i (A i) j ((x j).val)) i = 0 := by
        simp [LinearMap.mem_ker.mp (x i).property]
      rw [MultilinearMap.map_coord_zero _ i hzero, smul_zero]
    | add x y hx hy =>
      rw [map_add, map_add, hx, hy, add_zero]

end OMA.P_arxiv_2609_38548

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_38548.main :=
  OMA.P_arxiv_2609_38548.solution
