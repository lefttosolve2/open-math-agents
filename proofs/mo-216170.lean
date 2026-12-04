import OMAStatements.S_mo_216170

open OMA.S_mo_216170 Set Topology ContinuousMap
open scoped unitInterval
namespace OMA.X216170
theorem closed {X : Type} [TopologicalSpace X] [T2Space X] (s : Set X) (hc : IsCofibration s) : IsClosed s := by
  obtain ⟨r,fix,im⟩ := hc
  have he : s={x | r (1,x)=(1,x)} := by
    ext x
    constructor
    · exact fun hx => fix _ (Or.inr hx)
    · intro hx
      have h := im (1,x)
      rw [show r (1,x)=(1,x) from hx] at h
      simpa using h
  rw [he]; exact isClosed_eq (r.continuous.comp (continuous_const.prodMk continuous_id)) (continuous_const.prodMk continuous_id)
theorem combine {X Y J : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X,Y)) (S : J → Set X) (op : ∀ j,IsOpen (S j)) (cov : ∀ x,∃! i,x∈S i)
    (fib : ∀ j,IsFibration (restrictTo f (S j))) : IsFibration f := by
  classical
  intro Z _ u H start
  let T (j : J) := u ⁻¹' S j
  let U (j : J) : C(T j,S j) := ⟨fun z => ⟨u z.val,z.property⟩,(u.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let HH (j : J) : C(I × T j,Y) := ⟨fun z => H (z.1,z.2.val),H.continuous.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))⟩
  choose L L0 LH using (fun j => fib j (T j) (U j) (HH j) (fun z => start z.val))
  let B (j : J) := (fun p : I × Z => p.2) ⁻¹' T j
  let piece (j : J) : C(B j,X) := ⟨fun p => (L j (p.val.1,⟨p.val.2,p.property⟩)).val,by
    apply continuous_subtype_val.comp
    apply (L j).continuous.comp
    exact (continuous_fst.comp continuous_subtype_val).prodMk ((continuous_snd.comp continuous_subtype_val).subtype_mk _)⟩
  have compat (i j) (p : I × Z) (hi : p∈B i) (hj : p∈B j) : piece i ⟨p,hi⟩=piece j ⟨p,hj⟩ := by
    have e := (cov (u p.2)).unique hi hj; subst j; rfl
  have cover (p : I × Z) : ∃ j,B j∈𝓝 p := by
    obtain ⟨i,hi,_⟩ := cov (u p.2)
    exact ⟨i,((op i).preimage (u.continuous.comp continuous_snd)).mem_nhds hi⟩
  let F := ContinuousMap.liftCover B piece compat cover
  have same (j) (p : I × Z) (hp : p∈B j) : F p=(L j (p.1,⟨p.2,hp⟩)).val := ContinuousMap.liftCover_coe (⟨p,hp⟩ : B j)
  refine ⟨F,?_,?_⟩
  · intro z; obtain ⟨j,hj,_⟩ := cov (u z)
    rw [same j (0,z) hj,L0]; rfl
  · intro p; obtain ⟨j,hj,_⟩ := cov (u p.2)
    rw [same j p hj]; exact LH j _
theorem equivalent {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X,Y)) (fib : IsFibration f) (y : Y) :
    ∃ r : C(HomotopyFiber f y,Fiber f y),(r.comp (comparison f y)).Homotopic (.id _) ∧ ((comparison f y).comp r).Homotopic (.id _) := by
  let Z := HomotopyFiber f y
  let u : C(Z,X) := ⟨fun p => p.val.1,continuous_fst.comp continuous_subtype_val⟩
  have cp : Continuous (fun p : Z => p.val.2) := continuous_snd.comp continuous_subtype_val
  let H : C(I × Z,Y) := ⟨fun z => z.2.val.2 z.1,continuous_eval.comp ((cp.comp continuous_snd).prodMk continuous_fst)⟩
  obtain ⟨L,L0,LH⟩ := fib Z u H (fun p => p.property.1)
  let r : C(Z,Fiber f y) := ⟨fun p => ⟨L (1,p),(LH _).trans p.property.2⟩,(L.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  refine ⟨r,⟨?_⟩,⟨?_⟩⟩
  · refine {toFun := fun p => ⟨L (unitInterval.symm p.1,comparison f y p.2),LH _⟩
            continuous_toFun := (L.continuous.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk ((comparison f y).continuous.comp continuous_snd))).subtype_mk _
            map_zero_left := ?_
            map_one_left := ?_}
    · intro x; apply Subtype.ext; simp [r]
    · intro x; apply Subtype.ext; simp [L0,u,comparison]
  · let path (p : I × Z) : C(I,Y) := ⟨fun t => p.2.val.2 (unitInterval.symm (p.1*unitInterval.symm t)),by fun_prop⟩
    have cpath : Continuous path := by
      apply ContinuousMap.continuous_of_continuous_uncurry
      exact continuous_eval.comp ((cp.comp (continuous_snd.comp continuous_fst)).prodMk (unitInterval.continuous_symm.comp ((continuous_fst.comp continuous_fst).mul (unitInterval.continuous_symm.comp continuous_snd))))
    refine {toFun := fun p => ⟨(L (unitInterval.symm p.1,p.2),path p),?_,?_⟩
            continuous_toFun := ((L.continuous.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd)).prodMk cpath).subtype_mk _
            map_zero_left := ?_
            map_one_left := ?_}
    · change p.2.val.2 (unitInterval.symm (p.1*unitInterval.symm 0))=f (L _)
      rw [LH]; simp [H]
    · change p.2.val.2 (unitInterval.symm (p.1*unitInterval.symm 1))=y
      simpa using p.2.property.2
    · intro z; apply Subtype.ext; apply Prod.ext
      · simp [r,comparison]
      · ext t; simpa [path,r,comparison] using z.property.2
    · intro z; apply Subtype.ext; apply Prod.ext
      · simp [L0,u]
      · ext t; simp [path]
end OMA.X216170
theorem OMA.solution : type_of% @OMA.S_mo_216170.main := by
  classical
  intro X Y J _ _ _ f S lf cov cof fib y
  have hc (j : J) := OMA.X216170.closed (S j) (cof j)
  have op (j : J) : IsOpen (S j) := by
    have he : (S j)ᶜ=⋃ i : {i : J // i≠j},S i.val := by
      ext x; constructor
      · intro hx; obtain ⟨i,hi,_⟩ := cov x
        exact mem_iUnion.mpr ⟨⟨i,fun e => hx (e ▸ hi)⟩,hi⟩
      · intro h; obtain ⟨i,hi⟩ := mem_iUnion.mp h
        exact fun hj => i.property ((cov x).unique hi hj)
    exact isClosed_compl_iff.mp (he ▸ (lf.comp_injective Subtype.val_injective).isClosed_iUnion (fun i => hc i.val))
  exact OMA.X216170.equivalent f (OMA.X216170.combine f S op cov fib) y
