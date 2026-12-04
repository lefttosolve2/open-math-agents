import OMAStatements.S_mo_255902

private abbrev F := ZMod 3
private abbrev SL := Matrix.SpecialLinearGroup (Fin 2) F

private def inQuaternion (a b c d : F) : Bool :=
  decide (a + d = 0 ∨ (b = 0 ∧ c = 0 ∧ a = d))

-- The three cosets are distinguished by right multiplication by the transvection.
private def coset (a b c d : F) : F :=
  if inQuaternion a b c d then 0
  else if inQuaternion a (a + b) c (c + d) then 2
  else 1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem coset_mul :
    ∀ a b c d e f g h : Fin 3,
      let toF := ZMod.finEquiv 3
      let a := toF a
      let b := toF b
      let c := toF c
      let d := toF d
      let e := toF e
      let f := toF f
      let g := toF g
      let h := toF h
      a * d - b * c = 1 → e * h - f * g = 1 →
      coset (a * e + b * g) (a * f + b * h) (c * e + d * g) (c * f + d * h) =
        coset a b c d + coset e f g h := by
  decide

private def cosetHom : SL →* Multiplicative F where
  toFun x := Multiplicative.ofAdd (coset (x.val 0 0) (x.val 0 1) (x.val 1 0) (x.val 1 1))
  map_one' := by
    change Multiplicative.ofAdd (coset (1 : F) 0 0 1) = 1
    rfl
  map_mul' x y := by
    have hx := x.property
    have hy := y.property
    rw [Matrix.det_fin_two] at hx hy
    have hm := coset_mul
      ((ZMod.finEquiv 3).symm (x.val 0 0)) ((ZMod.finEquiv 3).symm (x.val 0 1))
      ((ZMod.finEquiv 3).symm (x.val 1 0)) ((ZMod.finEquiv 3).symm (x.val 1 1))
      ((ZMod.finEquiv 3).symm (y.val 0 0)) ((ZMod.finEquiv 3).symm (y.val 0 1))
      ((ZMod.finEquiv 3).symm (y.val 1 0)) ((ZMod.finEquiv 3).symm (y.val 1 1))
    simp only [RingEquiv.apply_symm_apply] at hm
    change Multiplicative.ofAdd
        (coset ((x.val * y.val) 0 0) ((x.val * y.val) 0 1)
          ((x.val * y.val) 1 0) ((x.val * y.val) 1 1)) =
      Multiplicative.ofAdd
        (coset (x.val 0 0) (x.val 0 1) (x.val 1 0) (x.val 1 1) +
          coset (y.val 0 0) (y.val 0 1) (y.val 1 0) (y.val 1 1))
    simpa only [Matrix.mul_apply, Fin.sum_univ_two] using congrArg Multiplicative.ofAdd (hm hx hy)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_255902.main) := by
  intro h
  have htop : commutator SL = ⊤ := h 3 1 (by decide) (by decide) (by decide)
  have hker : commutator SL ≤ cosetHom.ker := by
    apply Subgroup.commutator_le.mpr
    intro x _ y _
    change cosetHom (x * y * x⁻¹ * y⁻¹) = 1
    simp only [map_mul, map_inv]
    calc
      _ = (cosetHom x * (cosetHom x)⁻¹) * (cosetHom y * (cosetHom y)⁻¹) := by ac_rfl
      _ = 1 := by simp
  let u : SL := ⟨!![1, 1; 0, 1], by rw [Matrix.det_fin_two_of]; decide⟩
  have hu : u ∈ cosetHom.ker := hker (by rw [htop]; exact Subgroup.mem_top u)
  change Multiplicative.ofAdd (coset 1 1 0 1) = 1 at hu
  exact (by decide : ¬ (Multiplicative.ofAdd (coset 1 1 0 1) = 1)) hu
