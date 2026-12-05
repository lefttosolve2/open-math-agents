import OMAStatements.S_mo_173610
open OMA.S_mo_173610
namespace OMAAux_S_mo_173610

theorem main_aux : ∀ {K V W : Type*} [RCLike K] [NormedAddCommGroup V] [InnerProductSpace K V]
    [FiniteDimensional K V] [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    [Nontrivial W] (G : Subgroup (V ≃ₗᵢ[K] V)) [Fintype G] (S : Finset G),
    Subgroup.closure (↑S : Set G) = ⊤ →
    ∀ (ρ : Representation K (V ≃ₗᵢ[K] V) W),
    (∀ U : Submodule K W, (∀ g x, x ∈ U → ρ g x ∈ U) → U = ⊥ ∨ U = ⊤) →
    ((∀ U : Submodule K W, (∀ (g : G) x, x ∈ U → ρ g.val x ∈ U) → U = ⊥ ∨ U = ⊤) ↔
      ∀ A : W →ₗ[K] W, (∀ s ∈ S, Commute A (ρ s.val)) → A ≠ 0 → LinearMap.det A ≠ 0)  := by
  intro K V W _ _ _ _ _ _ _ _ G _ S hS ρ _
  have commAll : ∀ A : W →ₗ[K] W, (∀ s ∈ S, Commute A (ρ s.val)) → ∀ g : G, Commute A (ρ g.val) := by
    intro A hA g
    let σ : G →* Module.End K W := ρ.comp G.subtype
    have hg : g ∈ Subgroup.closure (↑S : Set G) := by rw [hS]; trivial
    show Commute A (σ g)
    induction hg using Subgroup.closure_induction with
    | mem x hx => exact hA x hx
    | one => rw [map_one]; exact Commute.one_right A
    | mul x y _ _ hx hy => rw [map_mul]; exact hx.mul_right hy
    | inv x _ hx =>
      have a : σ x * σ x⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
      have b : σ x⁻¹ * σ x = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
      exact Commute.units_inv_right (u := ⟨σ x, σ x⁻¹, a, b⟩) hx
  constructor
  · intro irr A hA h0 hd
    have com := commAll A hA
    have : LinearMap.ker A = ⊥ ∨ LinearMap.ker A = ⊤ := by
      refine irr _ fun g x hx => ?_
      rw [LinearMap.mem_ker] at hx ⊢
      have := LinearMap.congr_fun (com g).eq x
      rw [Module.End.mul_apply, Module.End.mul_apply, hx, map_zero] at this
      exact this
    rcases this with h | h
    · exact (((LinearMap.isUnit_iff_ker_eq_bot A).mpr h).map LinearMap.det).ne_zero hd
    · exact h0 (LinearMap.ker_eq_top.mp h)
  · intro h U hU
    by_contra hc
    rw [not_or] at hc
    obtain ⟨hb, ht⟩ := hc
    obtain ⟨p, hp⟩ := LinearMap.exists_leftInverse_of_injective U.subtype U.ker_subtype
    let q : W →ₗ[K] W := U.subtype ∘ₗ p
    have qU : ∀ x ∈ U, q x = x := fun x hx => by
      have := LinearMap.congr_fun hp ⟨x, hx⟩
      exact congrArg Subtype.val this
    have qm : ∀ x, q x ∈ U := fun x => (p x).2
    let σ : G →* Module.End K W := ρ.comp G.subtype
    have inv1 : ∀ g : G, ∀ x, σ g (σ g⁻¹ x) = x := fun g x => by
      rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
    let T : Module.End K W := ∑ g : G, σ g * q * σ g⁻¹
    have Tc : ∀ a : G, σ a * T = T * σ a := by
      intro a
      simp only [T, Finset.mul_sum, Finset.sum_mul]
      refine Fintype.sum_equiv (Equiv.mulLeft a) _ _ fun g => ?_
      have e : σ (a * g)⁻¹ * σ a = σ g⁻¹ := by
        rw [← map_mul]
        congr 1
        group
      show σ a * (σ g * q * σ g⁻¹) = σ (a * g) * q * σ (a * g)⁻¹ * σ a
      rw [mul_assoc (σ (a * g) * q), e, map_mul]
      simp only [mul_assoc]
    have TU : ∀ x ∈ U, T x = (Fintype.card G : K) • x := by
      intro x hx
      have : ∀ g : G, (σ g * q * σ g⁻¹) x = x := by
        intro g
        have e : q (σ g⁻¹ x) = σ g⁻¹ x := qU _ (hU g⁻¹ x hx)
        rw [Module.End.mul_apply, Module.End.mul_apply, e, inv1]
      simp only [T, LinearMap.sum_apply, this, Finset.sum_const, Finset.card_univ, Nat.cast_smul_eq_nsmul]
    have Tm : ∀ x, T x ∈ U := by
      intro x
      simp only [T, LinearMap.sum_apply]
      refine Submodule.sum_mem _ fun g _ => ?_
      rw [Module.End.mul_apply, Module.End.mul_apply]
      exact hU g _ (qm _)
    have card : (Fintype.card G : K) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have T0 : T ≠ 0 := by
      intro h0
      obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff U).mp hb
      have := TU x hx
      rw [h0, LinearMap.zero_apply] at this
      exact smul_ne_zero card hx0 this.symm
    have det := h T (fun s _ => (Tc s).symm) T0
    have u : IsUnit T := (LinearMap.isUnit_iff_isUnit_det T).mpr (isUnit_iff_ne_zero.mpr det)
    have surj := (Module.End.isUnit_iff T).mp u
    apply ht
    refine Submodule.eq_top_iff'.mpr fun y => ?_
    obtain ⟨x, rfl⟩ := surj.2 y
    exact Tm x
end OMAAux_S_mo_173610

theorem OMA.solution : type_of% @OMA.S_mo_173610.main := by exact @OMAAux_S_mo_173610.main_aux
