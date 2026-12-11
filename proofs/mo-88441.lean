import OMAStatements.S_mo_88441
import Mathlib.GroupTheory.SpecificGroups.Alternating

namespace OMA.S_mo_88441.Proof

private lemma centralizer_antitone {Γ : Type*} [Group Γ] {s t : Set Γ} (h : s ⊆ t) :
    Subgroup.centralizer t ≤ Subgroup.centralizer s := by
  intro x hx
  rw [Subgroup.mem_centralizer_iff] at hx ⊢
  exact fun y hy => hx y (h hy)

private lemma le_double_centralizer {Γ : Type*} [Group Γ] (H : Subgroup Γ) :
    H ≤ Subgroup.centralizer (Subgroup.centralizer (H : Set Γ) : Set Γ) := by
  intro x hx
  rw [Subgroup.mem_centralizer_iff]
  intro y hy
  rw [SetLike.mem_coe, Subgroup.mem_centralizer_iff] at hy
  exact (hy x hx).symm

private lemma triple_centralizer {Γ : Type*} [Group Γ] (H : Subgroup Γ) :
    Subgroup.centralizer
      (Subgroup.centralizer (Subgroup.centralizer (H : Set Γ) : Set Γ) : Set Γ) =
      Subgroup.centralizer (H : Set Γ) :=
  le_antisymm (centralizer_antitone (le_double_centralizer H))
    (le_double_centralizer (Subgroup.centralizer (H : Set Γ)))

private lemma part1 {Γ : Type} [Group Γ] (H : Subgroup Γ) :
    H ≤ Subgroup.centralizer (Subgroup.centralizer (H : Set Γ) : Set Γ) ∧
    Subgroup.centralizer
      (Subgroup.centralizer (Subgroup.centralizer (H : Set Γ) : Set Γ) : Set Γ) =
      Subgroup.centralizer (H : Set Γ) ∧
    (Subgroup.centralizer (Subgroup.centralizer (H : Set Γ) : Set Γ) = H ↔
      ∃ K : Subgroup Γ, H = Subgroup.centralizer (K : Set Γ)) := by
  refine ⟨le_double_centralizer H, triple_centralizer H, ?_⟩
  constructor
  · intro h
    exact ⟨Subgroup.centralizer (H : Set Γ), h.symm⟩
  · rintro ⟨K, rfl⟩
    exact triple_centralizer K

private lemma leftMulHom_injective {G : Type} [Group G] :
    Function.Injective (OMA.S_mo_88441.leftMulHom G) := by
  intro g h hgh
  have h1 := congr_arg (fun σ => σ 1) hgh
  simpa [OMA.S_mo_88441.leftMulHom] using h1

private lemma centralizer_leftMulHom_range {G : Type} [Group G] :
    Subgroup.centralizer ((OMA.S_mo_88441.leftMulHom G).range : Set (Equiv.Perm G)) =
      OMA.S_mo_88441.rightMulSubgroup G := by
  ext σ
  rw [Subgroup.mem_centralizer_iff]
  constructor
  · intro h
    refine ⟨σ 1, ?_⟩
    ext x
    have hx := h (OMA.S_mo_88441.leftMulHom G x) ⟨x, rfl⟩
    have hx1 := congr_arg (fun τ : Equiv.Perm G => τ 1) hx
    simpa [OMA.S_mo_88441.leftMulHom] using hx1.symm
  · rintro ⟨g, rfl⟩ τ ⟨x, rfl⟩
    ext y
    simp [OMA.S_mo_88441.leftMulHom, mul_assoc]

private lemma centralizer_rightMulSubgroup {G : Type} [Group G] :
    Subgroup.centralizer (OMA.S_mo_88441.rightMulSubgroup G : Set (Equiv.Perm G)) =
      (OMA.S_mo_88441.leftMulHom G).range := by
  ext σ
  rw [Subgroup.mem_centralizer_iff]
  constructor
  · intro h
    refine ⟨σ 1, ?_⟩
    ext x
    have hx := h (Equiv.mulRight x) ⟨x, rfl⟩
    have hx1 := congr_arg (fun τ : Equiv.Perm G => τ 1) hx
    simpa [OMA.S_mo_88441.leftMulHom] using hx1
  · rintro ⟨g, rfl⟩ τ ⟨x, rfl⟩
    ext y
    simp [OMA.S_mo_88441.leftMulHom, mul_assoc]

private lemma part2 {G : Type} [Group G] :
    Function.Injective (OMA.S_mo_88441.leftMulHom G) ∧
    Subgroup.centralizer ((OMA.S_mo_88441.leftMulHom G).range : Set (Equiv.Perm G)) =
      OMA.S_mo_88441.rightMulSubgroup G ∧
    Subgroup.centralizer (OMA.S_mo_88441.rightMulSubgroup G : Set (Equiv.Perm G)) =
      (OMA.S_mo_88441.leftMulHom G).range ∧
    Subgroup.centralizer
      (Subgroup.centralizer ((OMA.S_mo_88441.leftMulHom G).range : Set (Equiv.Perm G)) :
        Set (Equiv.Perm G)) =
      (OMA.S_mo_88441.leftMulHom G).range ∧
    ∀ Aut : Subgroup (Equiv.Perm G),
      (OMA.S_mo_88441.leftMulHom G).range ≤ Aut →
      OMA.S_mo_88441.rightMulSubgroup G ≤ Aut →
      Aut ⊓ Subgroup.centralizer ((OMA.S_mo_88441.leftMulHom G).range : Set (Equiv.Perm G)) =
        OMA.S_mo_88441.rightMulSubgroup G ∧
      Aut ⊓ Subgroup.centralizer
        ((Aut ⊓ Subgroup.centralizer ((OMA.S_mo_88441.leftMulHom G).range : Set (Equiv.Perm G)) :
          Subgroup (Equiv.Perm G)) : Set (Equiv.Perm G)) =
        (OMA.S_mo_88441.leftMulHom G).range := by
  refine ⟨leftMulHom_injective, centralizer_leftMulHom_range, centralizer_rightMulSubgroup, ?_, ?_⟩
  · rw [centralizer_leftMulHom_range, centralizer_rightMulSubgroup]
  · intro Aut hL hR
    rw [centralizer_leftMulHom_range, inf_eq_right.mpr hR, centralizer_rightMulSubgroup,
      inf_eq_right.mpr hL]
    exact ⟨rfl, rfl⟩

private lemma centralizer_map_mulEquiv {Γ₁ Γ₂ : Type*} [Group Γ₁] [Group Γ₂]
    (Ψ : Γ₁ ≃* Γ₂) (H : Subgroup Γ₁) :
    Subgroup.centralizer (Subgroup.map Ψ.toMonoidHom H : Set Γ₂) =
      Subgroup.map Ψ.toMonoidHom (Subgroup.centralizer (H : Set Γ₁)) := by
  ext y
  rw [Subgroup.mem_centralizer_iff, Subgroup.mem_map]
  constructor
  · intro hy
    refine ⟨Ψ.symm y, ?_, Ψ.apply_symm_apply y⟩
    rw [Subgroup.mem_centralizer_iff]
    intro x hx
    apply Ψ.injective
    rw [map_mul, map_mul, Ψ.apply_symm_apply]
    exact hy (Ψ x) (Subgroup.mem_map_of_mem _ hx)
  · rintro ⟨x, hx, rfl⟩ z hz
    rw [SetLike.mem_coe, Subgroup.mem_map] at hz
    rcases hz with ⟨w, hw, rfl⟩
    rw [Subgroup.mem_centralizer_iff] at hx
    simpa [map_mul] using congr_arg Ψ (hx w hw)

private lemma part3 {G X : Type} [Group G] (hX : Nonempty X) (φ : G →* Equiv.Perm X)
    (hst : ∀ x y : X, ∃! g : G, φ g x = y) :
    Function.Injective φ ∧
    Subgroup.centralizer (Subgroup.centralizer (φ.range : Set (Equiv.Perm X)) :
      Set (Equiv.Perm X)) = φ.range := by
  obtain ⟨x₀⟩ := hX
  constructor
  · intro g h hgh
    exact (hst x₀ (φ h x₀)).unique (congr_arg (fun σ => σ x₀) hgh) rfl
  · let e : G ≃ X :=
      { toFun := fun g => φ g x₀
        invFun := fun y => Classical.choose (hst x₀ y).exists
        left_inv := fun g => (hst x₀ (φ g x₀)).unique
          (Classical.choose_spec (hst x₀ (φ g x₀)).exists) rfl
        right_inv := fun y => Classical.choose_spec (hst x₀ y).exists }
    let Ψ : Equiv.Perm G ≃* Equiv.Perm X := Equiv.permCongrHom e
    have hΨ : ∀ g : G, Ψ (OMA.S_mo_88441.leftMulHom G g) = φ g := by
      intro g
      ext y
      change φ (g * e.symm y) x₀ = φ g y
      rw [map_mul, Equiv.Perm.mul_apply]
      change φ g (e (e.symm y)) = φ g y
      rw [e.apply_symm_apply]
    have hrange : φ.range = Subgroup.map Ψ.toMonoidHom (OMA.S_mo_88441.leftMulHom G).range := by
      ext σ
      simp only [MonoidHom.mem_range, Subgroup.mem_map]
      constructor
      · rintro ⟨g, rfl⟩
        exact ⟨OMA.S_mo_88441.leftMulHom G g, ⟨g, rfl⟩, hΨ g⟩
      · rintro ⟨τ, ⟨g, rfl⟩, rfl⟩
        exact ⟨g, (hΨ g).symm⟩
    rw [hrange, centralizer_map_mulEquiv, centralizer_map_mulEquiv,
      centralizer_leftMulHom_range, centralizer_rightMulSubgroup]

private lemma centralizer_alternating_fin4 :
    Subgroup.centralizer (alternatingGroup (Fin 4) : Set (Equiv.Perm (Fin 4))) = ⊥ := by
  ext σ
  rw [Subgroup.mem_centralizer_iff, Subgroup.mem_bot]
  constructor
  · intro h
    have hpt (τ : Equiv.Perm (Fin 4)) (hτ : τ ∈ alternatingGroup (Fin 4)) (d : Fin 4)
        (hd : τ d = d) (huniq : ∀ y : Fin 4, τ y = y → y = d) : σ d = d := by
      apply huniq
      have hcomm := congr_arg (fun π : Equiv.Perm (Fin 4) => π d) (h τ hτ)
      simpa [Equiv.Perm.mul_apply, hd] using hcomm
    apply Equiv.Perm.ext
    intro x
    fin_cases x
    · exact hpt (Equiv.swap 1 2 * Equiv.swap 2 3)
        (by rw [Equiv.Perm.mem_alternatingGroup]; decide) 0 (by decide) (by decide)
    · exact hpt (Equiv.swap 0 2 * Equiv.swap 2 3)
        (by rw [Equiv.Perm.mem_alternatingGroup]; decide) 1 (by decide) (by decide)
    · exact hpt (Equiv.swap 0 1 * Equiv.swap 1 3)
        (by rw [Equiv.Perm.mem_alternatingGroup]; decide) 2 (by decide) (by decide)
    · exact hpt (Equiv.swap 0 1 * Equiv.swap 1 2)
        (by rw [Equiv.Perm.mem_alternatingGroup]; decide) 3 (by decide) (by decide)
  · rintro rfl τ _
    simp

private lemma part5 :
    ∃ H₂ : Subgroup (Equiv.Perm (Fin 4)),
      (∀ x y : Fin 4, ∃ σ ∈ H₂, σ x = y) ∧
      Subgroup.centralizer (H₂ : Set (Equiv.Perm (Fin 4))) = ⊥ ∧
      Subgroup.centralizer (Subgroup.centralizer (H₂ : Set (Equiv.Perm (Fin 4))) :
        Set (Equiv.Perm (Fin 4))) = ⊤ ∧
      H₂ ≠ ⊤ := by
  refine ⟨alternatingGroup (Fin 4), ?_, centralizer_alternating_fin4, ?_, ?_⟩
  · intro x y
    by_cases hxy : x = y
    · subst hxy; exact ⟨1, one_mem _, rfl⟩
    · have hex : ∃ z : Fin 4, z ≠ x ∧ z ≠ y := by
        fin_cases x <;> fin_cases y <;> decide
      rcases hex with ⟨z, hzx, hzy⟩
      refine ⟨Equiv.swap x y * Equiv.swap y z, ?_, ?_⟩
      · rw [Equiv.Perm.mem_alternatingGroup, map_mul,
          Equiv.Perm.sign_swap hxy, Equiv.Perm.sign_swap hzy.symm]
        norm_num
      · simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hxy hzx.symm]
  · rw [centralizer_alternating_fin4]
    ext σ
    simp [Subgroup.mem_centralizer_iff]
  · intro htop
    have hmem : Equiv.swap (0 : Fin 4) 1 ∈ alternatingGroup (Fin 4) := by
      rw [htop]; trivial
    rw [Equiv.Perm.mem_alternatingGroup] at hmem
    revert hmem
    decide

end OMA.S_mo_88441.Proof

theorem OMA.solution : type_of% @OMA.S_mo_88441.main := by
  refine ⟨OMA.S_mo_88441.Proof.part1, OMA.S_mo_88441.Proof.part2,
    fun hX φ hst => OMA.S_mo_88441.Proof.part3 hX φ hst, ?_, OMA.S_mo_88441.Proof.part5⟩
  obtain ⟨H₂, -, -, hcc, hne⟩ := OMA.S_mo_88441.Proof.part5
  exact ⟨H₂, hcc ▸ lt_top_iff_ne_top.mpr hne⟩
