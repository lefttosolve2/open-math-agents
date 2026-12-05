import OMAStatements.S_mo_308706
open OMA.S_mo_308706
namespace OMAAux_S_mo_308706

theorem main_aux :
    ¬ ∃ H : Subgroup (Equiv.Perm (Fin 4)),
      (H : Set (Equiv.Perm (Fin 4))) = nilpotentizer (Equiv.swap 0 1 * Equiv.swap 2 3)  := by
  rintro ⟨H, hH⟩
  obtain ⟨x, hx⟩ : ∃ x : Equiv.Perm (Fin 4), x = Equiv.swap 0 1 * Equiv.swap 2 3 := ⟨_, rfl⟩
  rw [← hx] at hH
  have hnil : ∀ g y : Equiv.Perm (Fin 4), Nat.card (Subgroup.centralizer ({y} : Set (Equiv.Perm (Fin 4)))) = 2 ^ 3 →
      x * y = y * x → g * y = y * g → g ∈ nilpotentizer x := by
    intro g y hcard hxy hg
    have hle : Subgroup.closure ({x, g} : Set (Equiv.Perm (Fin 4))) ≤ Subgroup.centralizer ({y} : Set (Equiv.Perm (Fin 4))) := by
      rw [Subgroup.closure_le]
      intro a ha
      refine Subgroup.mem_centralizer_iff.mpr (fun h hh => ?_)
      rw [Set.mem_singleton_iff.mp hh]
      rcases ha with ha | ha
      · rw [ha]; exact hxy.symm
      · rw [Set.mem_singleton_iff.mp ha]; exact hg.symm
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hp : IsPGroup 2 (Subgroup.closure ({x, g} : Set (Equiv.Perm (Fin 4)))) := (IsPGroup.of_card hcard).to_le hle
    exact hp.isNilpotent
  have hc : ∀ y : Equiv.Perm (Fin 4), Nat.card (Subgroup.centralizer ({y} : Set (Equiv.Perm (Fin 4))))
      = Fintype.card {g : Equiv.Perm (Fin 4) // y * g = g * y} := by
    intro y
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_congr (Equiv.subtypeEquivRight (fun g => by rw [Subgroup.mem_centralizer_iff]; simp))
  have h1 : (Equiv.swap 0 1 : Equiv.Perm (Fin 4)) ∈ H := by
    rw [← SetLike.mem_coe, hH]
    refine hnil _ x ?_ rfl ?_
    · rw [hx, hc]; decide
    · rw [hx]; decide
  have h2 : (Equiv.swap 1 2 : Equiv.Perm (Fin 4)) ∈ H := by
    rw [← SetLike.mem_coe, hH]
    refine hnil _ (Equiv.swap 0 3 * Equiv.swap 1 2) ?_ ?_ ?_
    · rw [hc]; decide
    · rw [hx]; decide
    · decide
  have h3 := H.mul_mem h1 h2
  rw [← SetLike.mem_coe, hH] at h3
  obtain ⟨p, hp⟩ : ∃ p : Equiv.Perm (Fin 4), p = Equiv.swap 0 1 * Equiv.swap 1 2 := ⟨_, rfl⟩
  rw [← hp] at h3
  have h4 : Group.IsNilpotent (Subgroup.closure ({x, p} : Set (Equiv.Perm (Fin 4)))) := h3
  have hstep : ∀ v ∈ ({Equiv.swap 0 1 * Equiv.swap 2 3, Equiv.swap 0 2 * Equiv.swap 1 3, Equiv.swap 0 3 * Equiv.swap 1 2} : Finset (Equiv.Perm (Fin 4))),
      v * (Equiv.swap 0 1 * Equiv.swap 1 2) * v⁻¹ * (Equiv.swap 0 1 * Equiv.swap 1 2)⁻¹ ∈
        ({Equiv.swap 0 1 * Equiv.swap 2 3, Equiv.swap 0 2 * Equiv.swap 1 3, Equiv.swap 0 3 * Equiv.swap 1 2} : Finset (Equiv.Perm (Fin 4))) := by
    decide
  rw [← hp] at hstep
  have hxm : x ∈ Subgroup.closure ({x, p} : Set (Equiv.Perm (Fin 4))) := Subgroup.subset_closure (Set.mem_insert _ _)
  have hpm : p ∈ Subgroup.closure ({x, p} : Set (Equiv.Perm (Fin 4))) :=
    Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)
  have key : ∀ m : ℕ, ∃ v : Subgroup.closure ({x, p} : Set (Equiv.Perm (Fin 4))),
      (v : Equiv.Perm (Fin 4)) ∈ ({Equiv.swap 0 1 * Equiv.swap 2 3, Equiv.swap 0 2 * Equiv.swap 1 3, Equiv.swap 0 3 * Equiv.swap 1 2} : Finset (Equiv.Perm (Fin 4))) ∧
      v ∈ (⊤ : Subgroup (Subgroup.closure ({x, p} : Set (Equiv.Perm (Fin 4))))).lowerCentralSeries m := by
    intro m
    induction m with
    | zero => exact ⟨⟨x, hxm⟩, Finset.mem_insert.mpr (Or.inl hx), Subgroup.mem_top _⟩
    | succ m ih =>
      obtain ⟨v, hv, hm⟩ := ih
      obtain ⟨P, hP⟩ : ∃ P : Subgroup.closure ({x, p} : Set (Equiv.Perm (Fin 4))), P = ⟨p, hpm⟩ := ⟨_, rfl⟩
      have hPv : (P : Equiv.Perm (Fin 4)) = p := by rw [hP]
      refine ⟨v * P * v⁻¹ * P⁻¹, ?_, Subgroup.commutator_mem_commutator hm (Subgroup.mem_top P)⟩
      rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_inv, hPv]
      exact hstep _ hv
  obtain ⟨m, hm⟩ := Subgroup.nilpotent_iff_lowerCentralSeries.mp h4
  obtain ⟨v, hv, hvm⟩ := key m
  rw [hm, Subgroup.mem_bot] at hvm
  rw [hvm] at hv
  revert hv
  show (1 : Equiv.Perm (Fin 4)) ∈ _ → False
  decide
end OMAAux_S_mo_308706

theorem OMA.solution : type_of% @OMA.S_mo_308706.main := by exact @OMAAux_S_mo_308706.main_aux
