import OMAStatements.S_mo_342523

/-- Two proper coordinate inclusions of elementary abelian two-groups are crossed modules.
The second coordinate of an element outside the smaller subgroup survives every allowed product. -/
theorem OMA.solution : type_of% @OMA.S_mo_342523.main := by
  intro all
  let C := Multiplicative (ZMod 2)
  let H := C × C
  let G := H × C
  let τ : H →* G := MonoidHom.inl H C
  let τ' : C →* H := MonoidHom.inl C C
  have cancelConj {A : Type} [CommGroup A] (a b : A) : a * b * a⁻¹ = b := by
    rw [mul_comm a b, mul_assoc, mul_inv_cancel, mul_one]
  have kernelTrivial (x : H) (hx : x ∈ τ.ker) : x = 1 :=
    congrArg Prod.fst (MonoidHom.mem_ker.mp hx)
  have answer := all G H C τ 1 τ' 1
    (fun g h => by simpa using (cancelConj g (τ h)).symm)
    (fun h k => by simpa using (cancelConj h k).symm)
    (fun h j => by simpa using (cancelConj h (τ' j)).symm)
    (fun j k => by simpa using (cancelConj j k).symm)
    (fun x hx _ => kernelTrivial x hx)
  let nonidentity : C := Multiplicative.ofAdd (1 : ZMod 2)
  obtain ⟨j, hj⟩ := answer (1, nonidentity)
  have he : τ' j * (1, nonidentity) = (1 : H) := kernelTrivial _ hj
  have hs := congrArg Prod.snd he
  change (1 : C) * nonidentity = 1 at hs
  rw [one_mul] at hs
  exact (by decide : (1 : ZMod 2) ≠ 0) (congrArg Multiplicative.toAdd hs)
