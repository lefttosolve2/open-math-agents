import OMAStatements.S_mo_308706
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.GroupTheory.Nilpotent

open scoped commutatorElement

private lemma commutator_in_lcs {G : Type*} [Group G] (g h : G) (n : ℕ)
    (hg : g ∈ Subgroup.lowerCentralSeries (⊤ : Subgroup G) n) :
    ⁅g, h⁆ ∈ Subgroup.lowerCentralSeries (⊤ : Subgroup G) (n + 1) := by
  rw [Subgroup.lowerCentralSeries_succ]
  exact Subgroup.commutator_mem_commutator hg (Subgroup.mem_top h)

theorem OMA.solution : type_of% @OMA.S_mo_308706.main := by
  rintro ⟨H, hH⟩
  let x : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3
  let g₁ : Equiv.Perm (Fin 4) := Equiv.swap 0 1
  let g₂ : Equiv.Perm (Fin 4) := Equiv.swap 0 2
  -- Show g₁ ∈ nilpotentizer x (since x and g₁ commute, ⟨x, g₁⟩ is abelian)
  have hg₁ : g₁ ∈ OMA.S_mo_308706.nilpotentizer x := by
    show Group.IsNilpotent (Subgroup.closure ({x, g₁} : Set (Equiv.Perm (Fin 4))))
    have hcomm : Commute x g₁ := by
      show x * g₁ = g₁ * x
      decide
    let K1 := Subgroup.closure ({x, g₁} : Set (Equiv.Perm (Fin 4)))
    have hmem : ∀ u ∈ K1, ∀ v ∈ K1, Commute u v := by
      intro u hu
      refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hu
      · rintro u (rfl | rfl) v hv
        · refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hv
          · rintro v (rfl | rfl); exact Commute.refl x; exact hcomm
          · exact Commute.one_right x
          · intro _ _ _ _ h1 h2; exact h1.mul_right h2
          · intro _ _ h1; exact h1.inv_right
        · refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hv
          · rintro v (rfl | rfl); exact hcomm.symm; exact Commute.refl g₁
          · exact Commute.one_right g₁
          · intro _ _ _ _ h1 h2; exact h1.mul_right h2
          · intro _ _ h1; exact h1.inv_right
      · intro v _; exact Commute.one_left v
      · intro _ _ _ _ h1 h2 v hv; exact (h1 v hv).mul_left (h2 v hv)
      · intro _ _ h1 v hv; exact (h1 v hv).inv_left
    rw [Subgroup.nilpotent_iff_lowerCentralSeries]
    refine ⟨1, ?_⟩
    rw [eq_bot_iff, Subgroup.lowerCentralSeries_succ, Subgroup.lowerCentralSeries_zero,
      Subgroup.commutator_le]
    intro a _ b _
    rw [Subgroup.mem_bot, commutatorElement_eq_one_iff_commute]
    exact Subtype.ext (hmem a.1 a.2 b.1 b.2)
  -- Show g₂ ∈ nilpotentizer x (since ⟨x, g₂⟩ ≅ D₈ has nilpotency class 2: every commutator lies in Z)
  have hg₂ : g₂ ∈ OMA.S_mo_308706.nilpotentizer x := by
    show Group.IsNilpotent (Subgroup.closure ({x, g₂} : Set (Equiv.Perm (Fin 4))))
    let K := Subgroup.closure ({x, g₂} : Set (Equiv.Perm (Fin 4)))
    -- Every element of K lies in the 8-element dihedral group stabilizing {{0,2},{1,3}}
    let c : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3
    have hc_comm_x : Commute c x := by show c * x = x * c; decide
    have hc_comm_g2 : Commute c g₂ := by show c * g₂ = g₂ * c; decide
    have hK_comm_c : ∀ u : K, Commute c u.1 := by
      rintro ⟨u, hu⟩
      refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hu
      · rintro u (rfl | rfl); exact hc_comm_x; exact hc_comm_g2
      · exact Commute.one_right c
      · intro _ _ _ _ h1 h2; exact h1.mul_right h2
      · intro _ _ h1; exact h1.inv_right
    -- Notice: {1, c} is a central normal subgroup of K and K/{1, c} is abelian!
    -- Equivalently: every commutator ⁅a, b⁆ in K is either 1 or c!
    have hK_elems : ∀ u ∈ K, u = 1 ∨ u = x ∨ u = g₂ ∨ u = c ∨ u = x * g₂ ∨
        u = g₂ * x ∨ u = c * x ∨ u = c * g₂ := by
      intro u hu
      refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hu
      · rintro u (rfl | rfl)
        · right; left; rfl
        · right; right; left; rfl
      · left; rfl
      · intro a b _ _ ha hb
        rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      · intro a _ ha
        rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hcomm_in_center : ∀ a b : K, ⁅a, b⁆ ∈ Subgroup.center K := by
      intro a b
      rw [Subgroup.mem_center_iff]
      intro d
      apply Subtype.ext
      have ha := hK_elems a.1 a.2
      have hb := hK_elems b.1 b.2
      have hd := hK_elems d.1 d.2
      have hab_c : (⁅a, b⁆ : K).1 = 1 ∨ (⁅a, b⁆ : K).1 = c := by
        change a.1 * b.1 * a.1⁻¹ * b.1⁻¹ = 1 ∨ a.1 * b.1 * a.1⁻¹ * b.1⁻¹ = c
        rcases ha with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;>
          rcases hb with h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 <;>
          rw [h1, h2] <;> decide
      change d.1 * (⁅a, b⁆ : K).1 = (⁅a, b⁆ : K).1 * d.1
      rcases hab_c with h0 | h0
      · rw [h0, mul_one, one_mul]
      · rw [h0]; exact (hK_comm_c d).symm
    -- Hence lowerCentralSeries (⊤ : Subgroup ↥K) 2 = ⊥
    rw [Subgroup.nilpotent_iff_lowerCentralSeries]
    refine ⟨2, ?_⟩
    rw [eq_bot_iff, Subgroup.lowerCentralSeries_succ, Subgroup.commutator_le]
    intro u hu v _
    have hu_center : u ∈ Subgroup.center ↥K := by
      have hle : Subgroup.lowerCentralSeries (⊤ : Subgroup ↥K) 1 ≤ Subgroup.center ↥K := by
        rw [Subgroup.lowerCentralSeries_succ, Subgroup.lowerCentralSeries_zero, Subgroup.commutator_le]
        intro a _ b _
        exact hcomm_in_center a b
      exact hle hu
    rw [Subgroup.mem_bot, commutatorElement_eq_one_iff_commute]
    exact (Subgroup.mem_center_iff.mp hu_center v).symm
  -- Since H = nilpotentizer x is a subgroup, g₁ * g₂ ∈ nilpotentizer x
  have hg₁H : g₁ ∈ H := by
    change g₁ ∈ (H : Set (Equiv.Perm (Fin 4)))
    rw [hH]; exact hg₁
  have hg₂H : g₂ ∈ H := by
    change g₂ ∈ (H : Set (Equiv.Perm (Fin 4)))
    rw [hH]; exact hg₂
  have hprod : g₁ * g₂ ∈ OMA.S_mo_308706.nilpotentizer x := by
    rw [← hH]
    exact H.mul_mem hg₁H hg₂H
  -- Contradiction: ⟨x, g₁ * g₂⟩ is NOT nilpotent (3-cycle of commutators!)
  let M := Subgroup.closure ({x, g₁ * g₂} : Set (Equiv.Perm (Fin 4)))
  have hMnilp : Group.IsNilpotent ↥M := hprod
  let xm : ↥M := ⟨x, Subgroup.subset_closure (by simp)⟩
  let cm : ↥M := ⟨g₁ * g₂, Subgroup.subset_closure (by simp)⟩
  have hcycle : ⁅⁅⁅xm, cm⁆, cm⁆, cm⁆ = xm := by
    apply Subtype.ext
    have h1 : (⁅xm, cm⁆ : ↥M).1 = Equiv.swap 0 3 * Equiv.swap 1 2 := by
      change x * (g₁ * g₂) * x⁻¹ * (g₁ * g₂)⁻¹ = _; decide
    have h2 : (⁅⁅xm, cm⁆, cm⁆ : ↥M).1 = Equiv.swap 0 2 * Equiv.swap 1 3 := by
      change (⁅xm, cm⁆ : ↥M).1 * (g₁ * g₂) * (⁅xm, cm⁆ : ↥M).1⁻¹ * (g₁ * g₂)⁻¹ = _
      rw [h1]; decide
    change (⁅⁅xm, cm⁆, cm⁆ : ↥M).1 * (g₁ * g₂) * (⁅⁅xm, cm⁆, cm⁆ : ↥M).1⁻¹ * (g₁ * g₂)⁻¹ = x
    rw [h2]; decide
  have hmem_lcs : ∀ n : ℕ, xm ∈ Subgroup.lowerCentralSeries (⊤ : Subgroup ↥M) (3 * n) := by
    intro n
    induction n with
    | zero =>
      rw [Nat.mul_zero, Subgroup.lowerCentralSeries_zero]
      exact Subgroup.mem_top xm
    | succ n ih =>
      have h1 := commutator_in_lcs xm cm (3 * n) ih
      have h2 := commutator_in_lcs ⁅xm, cm⁆ cm (3 * n + 1) h1
      have h3 := commutator_in_lcs ⁅⁅xm, cm⁆, cm⁆ cm (3 * n + 2) h2
      rw [hcycle] at h3
      simpa [Nat.mul_succ, add_assoc] using h3
  obtain ⟨k, hk⟩ := Subgroup.nilpotent_iff_lowerCentralSeries.mp hMnilp
  have hle : Subgroup.lowerCentralSeries (⊤ : Subgroup ↥M) (3 * k) ≤
      Subgroup.lowerCentralSeries (⊤ : Subgroup ↥M) k :=
    Subgroup.lowerCentralSeries_antitone (⊤ : Subgroup ↥M) (by omega : k ≤ 3 * k)
  have hxm_bot : xm ∈ (⊥ : Subgroup ↥M) := hk ▸ hle (hmem_lcs k)
  rw [Subgroup.mem_bot] at hxm_bot
  have hx1 : x = 1 := congrArg Subtype.val hxm_bot
  exact absurd hx1 (by decide)
