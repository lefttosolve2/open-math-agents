import OMAStatements.S_arxiv_2611_27331

namespace OMA.P_arxiv_2611_27331

open OMA.S_arxiv_2611_27331

theorem solution : ∀ {E W V : Type*} [AddCommGroup W] [Module ℂ W]
    [AddCommGroup V] [Module ℂ V] (B : E → V →ₗ[ℂ] V) (A : W →ₗ[ℂ] V)
    (Adual : V →ₗ[ℂ] W),
    Submodule.span ℂ (Set.range fun wu : List E × W =>
      wordAction (fun e => B e) wu.1 (A wu.2)) = ⊤ →
    (∀ g : V ≃ₗ[ℂ] V, g.toLinearMap.comp A = A →
      (∀ e, g.toLinearMap.comp (B e) = (B e).comp g.toLinearMap) →
      Adual.comp g.toLinearMap = Adual → g = LinearEquiv.refl ℂ V) ∧
    (∀ z : V →ₗ[ℂ] V, z.comp A = 0 →
      (∀ e, z.comp (B e) = (B e).comp z) →
      Adual.comp z = 0 → z = 0) := by
  intro E W V _ _ _ _ B A Adual hspan
  refine ⟨?_, ?_⟩
  · intro g hgA hgB _
    have hfix : ∀ (w : List E) (u : W),
        g (wordAction (fun e => B e) w (A u)) = wordAction (fun e => B e) w (A u) := by
      intro w
      induction w with
      | nil =>
        intro u
        simpa [wordAction] using LinearMap.congr_fun hgA u
      | cons e w ih =>
        intro u
        simp only [wordAction, List.foldr_cons]
        have hcomm := LinearMap.congr_fun (hgB e) (wordAction (fun e => B e) w (A u))
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hcomm
        change g (B e (wordAction (fun e => B e) w (A u))) = B e (wordAction (fun e => B e) w (A u))
        rw [hcomm, ih u]
    ext v
    have hv : v ∈ Submodule.span ℂ (Set.range fun wu : List E × W =>
        wordAction (fun e => B e) wu.1 (A wu.2)) := by
      rw [hspan]; trivial
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨⟨w, u⟩, rfl⟩
      exact hfix w u
    · simp
    · intro x y _ _ hx hy
      simp [hx, hy]
    · intro c x _ hx
      simp [hx]
  · intro z hzA hzB _
    have hzero : ∀ (w : List E) (u : W),
        z (wordAction (fun e => B e) w (A u)) = 0 := by
      intro w
      induction w with
      | nil =>
        intro u
        simpa [wordAction] using LinearMap.congr_fun hzA u
      | cons e w ih =>
        intro u
        simp only [wordAction, List.foldr_cons]
        have hcomm := LinearMap.congr_fun (hzB e) (wordAction (fun e => B e) w (A u))
        simp only [LinearMap.comp_apply] at hcomm
        change z (B e (wordAction (fun e => B e) w (A u))) = 0
        rw [hcomm, ih u, map_zero]
    ext v
    have hv : v ∈ Submodule.span ℂ (Set.range fun wu : List E × W =>
        wordAction (fun e => B e) wu.1 (A wu.2)) := by
      rw [hspan]; trivial
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨⟨w, u⟩, rfl⟩
      exact hzero w u
    · simp
    · intro x y _ _ hx hy
      simp [hx, hy]
    · intro c x _ hx
      simp [hx]

end OMA.P_arxiv_2611_27331

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_27331.main := OMA.P_arxiv_2611_27331.solution
