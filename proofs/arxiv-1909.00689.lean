import OMAStatements.S_arxiv_1909_00689

open Filter Set OMA.S_arxiv_1909_00689
open scoped Topology
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1909_00689.main) := by
  rintro ⟨V,B,iV,iV',iB,iB',D,X,Y,Z,p,q,r,hfin,approx,proj,ran,_,_,_,_,_,_,comm⟩
  letI := iV
  letI := iV'
  letI := iB
  letI := iB'
  have zero (n : ℕ) (u : D.domain) (hu : u ∈ X n) : D.trace u=0 := by
    let S := (X n).map D.domain.subtype
    let e : X n ≃ₗ[ℂ] S := Submodule.equivMapOfInjective D.domain.subtype Subtype.val_injective (X n)
    letI := hfin n
    letI : Module.Finite ℂ S := Module.Finite.equiv e
    let g : S →ₗ[ℂ] B := (D.trace.comp (X n).subtype).comp e.symm.toLinearMap
    let f (w : V) : S := ⟨p n w, by change p n w ∈ (X n).map D.domain.subtype; rw [←ran n]; exact ⟨w,rfl⟩⟩
    have fcont : Continuous f := (p n).continuous.subtype_mk _
    have point (w : V) : (((e.symm (f w) : X n) : D.domain) : V)=p n w :=
      congrArg Subtype.val (e.apply_symm_apply (f w))
    have van : EqOn (g ∘ f) (fun _ => 0) ((↑) '' (LinearMap.ker D.trace : Set D.domain) : Set V) := by
      rintro _ ⟨v,hv,rfl⟩
      obtain ⟨z,hz,_,ht⟩ := comm n v
      have eq : ((e.symm (f v) : X n) : D.domain)=z := Subtype.ext ((point v).trans hz.symm)
      change D.trace ((e.symm (f v) : X n) : D.domain)=0
      rw [eq,ht,show D.trace v=0 from hv,map_zero]
    have all := van.closure (g.continuous_of_finiteDimensional.comp fcont) continuous_const
    have hu' : (u:V) ∈ LinearMap.range (p n).toLinearMap := by rw [ran n]; exact ⟨u,hu,rfl⟩
    obtain ⟨w,hw⟩ := hu'
    change p n w=u.val at hw
    have eq : ((e.symm (f w) : X n) : D.domain)=u := Subtype.ext ((point w).trans hw)
    have out := all (D.denseZeroTrace w)
    change D.trace ((e.symm (f w) : X n) : D.domain)=0 at out
    rwa [eq] at out
  apply D.nonzeroTrace
  apply LinearMap.ext
  intro u
  change D.trace u=0
  by_contra hu
  obtain ⟨n,v,hv,hclose⟩ := (approx u ‖D.trace u‖ (norm_pos_iff.mpr hu)).exists
  rw [zero n v hv,sub_zero] at hclose
  nlinarith only [hclose,sq_nonneg ‖(u:V)-(v:V)‖,sq_nonneg ‖D.curl u-D.curl v‖]
