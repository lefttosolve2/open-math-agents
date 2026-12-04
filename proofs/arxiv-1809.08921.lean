import OMAStatements.S_arxiv_1809_08921
import Mathlib

namespace OMA.S_arxiv_1809_08921

theorem mainP : ∀ (G H V W : Type*) [Group G] [Group H]
    [TopologicalSpace G] [TopologicalSpace H] [IsTopologicalGroup G] [IsTopologicalGroup H]
    [CompactSpace G] [CompactSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (ρ : G →* (V ≃ₗᵢ[ℝ] V)) (τ : H →* (W ≃ₗᵢ[ℝ] W)),
    Function.Injective ρ → Function.Injective τ →
    Continuous (fun p : G × V => ρ p.1 p.2) →
    Continuous (fun p : H × W => τ p.1 p.2) →
    (IsomorphicInD ρ τ ↔ ∃ (u : G ≃ₜ* H) (f : V ≃ₗᵢ[ℝ] W),
      ∀ g v, f (ρ g v) = τ (u g) (f v)) := by
  intro G H V W _ _ _ _ _ _ _ _ _ _ _ _ ρ τ _ _ _ _
  constructor
  · rintro ⟨f, f', u, u', h1, h2, h3, h4, hf, _⟩
    let m : G ≃* H :=
      { toFun := u', invFun := u, left_inv := h3, right_inv := h4, map_mul' := map_mul u' }
    let e : G ≃ₜ* H :=
      { toMulEquiv := m, continuous_toFun := u'.continuous, continuous_invFun := u.continuous }
    let F : V ≃ₗᵢ[ℝ] W :=
      { toLinearEquiv := { f.toLinearMap with invFun := f', left_inv := h1, right_inv := h2 },
        norm_map' := f.norm_map }
    refine ⟨e, F, fun g v => ?_⟩
    have := hf (u' g) v
    rw [h3 g] at this
    exact this
  · rintro ⟨e, F, hF⟩
    let uH : H →ₜ* G := ⟨e.symm.toMulEquiv.toMonoidHom, e.symm.continuous⟩
    let uG : G →ₜ* H := ⟨e.toMulEquiv.toMonoidHom, e.continuous⟩
    have huH : ∀ h, uH h = e.symm h := fun h => rfl
    have huG : ∀ g, uG g = e g := fun g => rfl
    refine ⟨F.toLinearIsometry, F.symm.toLinearIsometry, uH, uG, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro v; simp
    · intro w; simp
    · intro g; rw [huG, huH]; simp
    · intro h; rw [huH, huG]; simp
    · intro h v
      rw [huH]
      have := hF (e.symm h) v
      simpa using this
    · intro g w
      rw [huG]
      have := hF g (F.symm w)
      simp only [LinearIsometryEquiv.apply_symm_apply] at this
      simp only [LinearIsometryEquiv.coe_toLinearIsometry]
      rw [← this]
      simp


end OMA.S_arxiv_1809_08921

theorem OMA.solution : type_of% @OMA.S_arxiv_1809_08921.main :=
  @OMA.S_arxiv_1809_08921.mainP
