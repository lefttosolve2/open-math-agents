import OMAStatements.S_arxiv_2611_27331
import Mathlib

/-!
A map z commuting with every B e and killing the image of A commutes with every word
action, hence kills every spanning vector, hence is zero. For an automorphism g fixing A
and commuting with every B e, apply this to g - id.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_27331.main := by
  intro E W V _ _ _ _ B A Adual hspan
  have key : ∀ z : V →ₗ[ℂ] V, z.comp A = 0 → (∀ e, z.comp (B e) = (B e).comp z) →
      z = 0 := by
    intro z hA hB
    have hcomm : ∀ (w : List E) (v : V),
        z (OMA.S_arxiv_2611_27331.wordAction (fun e => B e) w v)
          = OMA.S_arxiv_2611_27331.wordAction (fun e => B e) w (z v) := by
      intro w
      induction w with
      | nil => intro v; rfl
      | cons e w ih =>
        intro v
        simp only [OMA.S_arxiv_2611_27331.wordAction, List.foldr_cons] at ih ⊢
        rw [← ih]
        exact LinearMap.congr_fun (hB e) _
    have hzero : ∀ w : List E,
        OMA.S_arxiv_2611_27331.wordAction (fun e => B e) w (0 : V) = 0 := by
      intro w
      induction w with
      | nil => rfl
      | cons e w ih =>
        simp only [OMA.S_arxiv_2611_27331.wordAction, List.foldr_cons] at ih ⊢
        rw [ih, map_zero]
    have hle : Submodule.span ℂ (Set.range fun wu : List E × W =>
        OMA.S_arxiv_2611_27331.wordAction (fun e => B e) wu.1 (A wu.2)) ≤ LinearMap.ker z := by
      rw [Submodule.span_le]
      rintro _ ⟨⟨w, u⟩, rfl⟩
      have h1 : z (A u) = 0 := LinearMap.congr_fun hA u
      show z (OMA.S_arxiv_2611_27331.wordAction (fun e => B e) w (A u)) = 0
      rw [hcomm, h1, hzero]
    rw [hspan] at hle
    ext v
    exact LinearMap.mem_ker.mp (hle Submodule.mem_top)
  refine ⟨fun g hA hB _ => ?_, fun z hA hB _ => key z hA hB⟩
  have h := key (g.toLinearMap - LinearMap.id)
    (by rw [LinearMap.sub_comp, hA, LinearMap.id_comp, sub_self])
    (fun e => by
      rw [LinearMap.sub_comp, LinearMap.comp_sub, hB e, LinearMap.id_comp, LinearMap.comp_id])
  apply LinearEquiv.toLinearMap_injective
  rw [LinearEquiv.refl_toLinearMap]
  exact sub_eq_zero.mp h
