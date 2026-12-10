import OMAStatements.S_mo_390804
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_390804.main := by
  have key : ∀ (m : Nat) (R : Fin m → FreeGroup (Fin 2)) (u v : FreeGroup (Fin 2)),
      (∃ g : FreeGroup (Fin (2 + m)), OMA.S_mo_390804.mikhailovaHom R g = (u, v)) ↔
        u⁻¹ * v ∈ Subgroup.normalClosure (Set.range R) := by
    intro m R u v
    have hnorm : (Subgroup.normalClosure (Set.range R)).Normal := Subgroup.normalClosure_normal
    have hgen : ∀ i : Fin 2, ((FreeGroup.of i, FreeGroup.of i) :
        FreeGroup (Fin 2) × FreeGroup (Fin 2)) ∈ (OMA.S_mo_390804.mikhailovaHom R).range := by
      intro i
      have h2 := i.isLt
      refine ⟨FreeGroup.of ⟨i.val, by omega⟩, ?_⟩
      simp [OMA.S_mo_390804.mikhailovaHom, OMA.S_mo_390804.mikhailovaGen] <;> omega
    have hdiag : ∀ w : FreeGroup (Fin 2),
        (w, w) ∈ (OMA.S_mo_390804.mikhailovaHom R).range := by
      intro w
      refine FreeGroup.induction_on w ?_ ?_ ?_ ?_
      · exact Subgroup.one_mem _
      · intro i; exact hgen i
      · intro i ih; exact Subgroup.inv_mem _ ih
      · intro x y hx hy; exact Subgroup.mul_mem _ hx hy
    have hone : ∀ n ∈ Subgroup.normalClosure (Set.range R),
        ((1 : FreeGroup (Fin 2)), n) ∈ (OMA.S_mo_390804.mikhailovaHom R).range := by
      intro n hn
      let T : Subgroup (FreeGroup (Fin 2)) :=
        { carrier := {n | ((1 : FreeGroup (Fin 2)), n) ∈ (OMA.S_mo_390804.mikhailovaHom R).range}
          mul_mem' := fun {a b} ha hb => by
            have := Subgroup.mul_mem (OMA.S_mo_390804.mikhailovaHom R).range (show ((1 : FreeGroup (Fin 2)), a) ∈ (OMA.S_mo_390804.mikhailovaHom R).range from ha)
              (show ((1 : FreeGroup (Fin 2)), b) ∈ (OMA.S_mo_390804.mikhailovaHom R).range from hb)
            simpa using this
          one_mem' := Subgroup.one_mem (OMA.S_mo_390804.mikhailovaHom R).range
          inv_mem' := fun {a} ha => by
            have := Subgroup.inv_mem (OMA.S_mo_390804.mikhailovaHom R).range (show ((1 : FreeGroup (Fin 2)), a) ∈ (OMA.S_mo_390804.mikhailovaHom R).range from ha)
            simpa using this }
      have hTn : T.Normal := ⟨fun n hn g => by
          have h1 := Subgroup.mul_mem _ (Subgroup.mul_mem _ (hdiag g) hn)
            (Subgroup.inv_mem _ (hdiag g))
          change ((1 : FreeGroup (Fin 2)), g * n * g⁻¹) ∈ (OMA.S_mo_390804.mikhailovaHom R).range
          simpa using h1⟩
      have hR : Set.range R ⊆ T := by
        rintro _ ⟨i, rfl⟩
        refine ⟨FreeGroup.of ⟨2 + i.val, by omega⟩, ?_⟩
        simp [OMA.S_mo_390804.mikhailovaHom, OMA.S_mo_390804.mikhailovaGen] <;> omega
      exact Subgroup.normalClosure_le_normal hR hn
    let S : Subgroup (FreeGroup (Fin 2) × FreeGroup (Fin 2)) :=
      { carrier := {p | p.1⁻¹ * p.2 ∈ Subgroup.normalClosure (Set.range R)}
        mul_mem' := fun {a b} ha hb => by
          have h1 := hnorm.conj_mem _ ha b.1⁻¹
          have h2 := Subgroup.mul_mem _ h1 hb
          have e : b.1⁻¹ * (a.1⁻¹ * a.2) * b.1⁻¹⁻¹ * (b.1⁻¹ * b.2) =
              (a.1 * b.1)⁻¹ * (a.2 * b.2) := by group
          rw [e] at h2
          exact h2
        one_mem' := by
          simp
        inv_mem' := fun {a} ha => by
          have h1 := hnorm.conj_mem _ (Subgroup.inv_mem _ ha) a.1
          have e : a.1 * (a.1⁻¹ * a.2)⁻¹ * a.1⁻¹ = (a.1⁻¹)⁻¹ * a.2⁻¹ := by group
          rw [e] at h1
          exact h1 }
    have hKS : (OMA.S_mo_390804.mikhailovaHom R).range ≤ S := by
      rintro _ ⟨g, rfl⟩
      refine FreeGroup.induction_on g ?_ ?_ ?_ ?_
      · simpa using Subgroup.one_mem S
      · intro i
        show (OMA.S_mo_390804.mikhailovaHom R (FreeGroup.of i)) ∈ S
        simp only [OMA.S_mo_390804.mikhailovaHom, FreeGroup.lift_apply_of]
        unfold OMA.S_mo_390804.mikhailovaGen
        split_ifs with h
        · change (FreeGroup.of (⟨i.val, h⟩ : Fin 2))⁻¹ * FreeGroup.of (⟨i.val, h⟩ : Fin 2) ∈ Subgroup.normalClosure (Set.range R)
          simp
        · change (1 : FreeGroup (Fin 2))⁻¹ * R ⟨i.val - 2, by omega⟩ ∈ Subgroup.normalClosure (Set.range R)
          simpa using Subgroup.subset_normalClosure (G := FreeGroup (Fin 2)) (s := Set.range R) ⟨_, rfl⟩
      · intro i ih; simpa using Subgroup.inv_mem S ih
      · intro x y hx hy; simpa using Subgroup.mul_mem S hx hy
    rw [← MonoidHom.mem_range]
    constructor
    · intro h
      exact hKS h
    · intro h
      have h1 := Subgroup.mul_mem _ (hdiag u) (hone _ h)
      simpa using h1
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m
    exact ⟨⟨inferInstance⟩, ⟨inferInstance⟩⟩
  · exact key
  · intro m R
    refine ⟨?_, ?_, ?_⟩
    · intro w
      have := key m R 1 w
      simpa using this
    · intro u v
      rw [key, key]
      simp
    · constructor
      · rintro ⟨dec, hdec⟩
        refine ⟨fun w => dec (1, w), fun w => ?_⟩
        rw [hdec]
        have := key m R 1 w
        simpa using this
      · rintro ⟨decW, hdecW⟩
        refine ⟨fun h => decW (h.1⁻¹ * h.2), fun h => ?_⟩
        rw [hdecW, key]
  · have hc : (FreeGroup.of (0 : Fin 2) * FreeGroup.of 1 * (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹)
        ∈ Subgroup.normalClosure (Set.range OMA.S_mo_390804.commRelator) :=
      Subgroup.subset_normalClosure ⟨0, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · refine (key 1 OMA.S_mo_390804.commRelator _ _).mpr ?_
      simpa using hc
    · refine (key 1 OMA.S_mo_390804.commRelator _ _).mpr ?_
      have h1 := (Subgroup.normalClosure_normal (s := Set.range OMA.S_mo_390804.commRelator)).conj_mem
        _ (Subgroup.inv_mem _ hc) (FreeGroup.of 0)⁻¹
      convert h1 using 1
      group
    · intro h
      replace h := (key 1 OMA.S_mo_390804.commRelator _ _).mp h
      let φ : FreeGroup (Fin 2) →* Multiplicative ℤ :=
        FreeGroup.lift (fun _ => Multiplicative.ofAdd (1 : ℤ))
      have hle : Subgroup.normalClosure (Set.range OMA.S_mo_390804.commRelator) ≤ φ.ker := by
        apply Subgroup.normalClosure_le_normal
        rintro _ ⟨i, rfl⟩
        simp [φ, OMA.S_mo_390804.commRelator, MonoidHom.mem_ker]
      have := hle h
      simp [φ, MonoidHom.mem_ker] at this