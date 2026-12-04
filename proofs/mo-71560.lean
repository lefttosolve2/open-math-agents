import OMAStatements.S_mo_71560

open OMA.S_mo_71560

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_71560.main) := by
  intro h
  let H := Equiv.Perm (Fin 3)
  let left : H →* Equiv.Perm H :=
    { toFun := Equiv.mulLeft
      map_one' := by apply Equiv.ext; intro p; change 1 * p = p; simp
      map_mul' := by intro g k; apply Equiv.ext; intro p; change (g * k) * p = g * (k * p); exact mul_assoc _ _ _ }
  let right : Hᵐᵒᵖ →* Equiv.Perm H :=
    { toFun := fun g => Equiv.mulRight (MulOpposite.unop g)
      map_one' := by apply Equiv.ext; intro p; change p * 1 = p; simp
      map_mul' := by
        intro g k
        apply Equiv.ext
        intro p
        change p * (k.unop * g.unop) = (p * k.unop) * g.unop
        exact (mul_assoc _ _ _).symm }
  have hv (v w : PointTangent) : v = w := by
    funext j
    exact Fin.elim0 j
  let e : associatedTangent right ≃ PointTangent :=
    { toFun := fun _ => 0
      invFun := fun _ => Quot.mk _ (1, 0)
      left_inv := by
        intro q
        refine Quot.inductionOn q ?_
        intro a
        apply Quot.sound
        refine ⟨a.1, ?_, hv _ _⟩
        change 1 * a.1 = a.1
        simp
      right_inv := fun _ => hv _ _ }
  let s : EquivariantPointStructure H H H :=
    { left := left
      right := right
      torsor := by
        refine ⟨⟨1⟩, ?_⟩
        intro p q
        refine ⟨p⁻¹ * q, ?_, ?_⟩
        · change p * (p⁻¹ * q) = q
          exact mul_inv_cancel_left p q
        · intro y hy
          change p * y = q at hy
          rw [← hy]
          exact (inv_mul_cancel_left p y).symm
      commutes := fun g k p => mul_assoc g p k |>.symm
      tangentIso := e
      tangentEquivariant := fun _ _ _ => hv _ _ }
  obtain ⟨ρ, hρ⟩ := h H H H s
  let g : H := Equiv.swap 0 1
  let k : H := Equiv.swap 1 2
  have he := hρ g 1
  change g * 1 = 1 * (ρ g : H) at he
  have he' : g = (ρ g : H) := by simpa using he
  have hc : g ∈ Subgroup.center H := he'.symm ▸ (ρ g).property
  have hn : k * g ≠ g * k := by decide
  exact hn (Subgroup.mem_center_iff.mp hc k)
