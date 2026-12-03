import OMAStatements.S_arxiv_2611_27331
import Mathlib

open OMA.S_arxiv_2611_27331 in
lemma OMA.S2611.kill {E W V : Type*} [AddCommGroup W] [Module ℂ W]
    [AddCommGroup V] [Module ℂ V] (B : E → V →ₗ[ℂ] V) (A : W →ₗ[ℂ] V)
    (hspan : Submodule.span ℂ (Set.range fun wu : List E × W =>
      wordAction (fun e => B e) wu.1 (A wu.2)) = ⊤)
    (z : V →ₗ[ℂ] V) (hA : z.comp A = 0) (hB : ∀ e, z.comp (B e) = (B e).comp z) : z = 0 := by
  have hw : ∀ (w : List E) (u : W), z (wordAction (fun e => B e) w (A u)) = 0 := by
    intro w u
    induction w with
    | nil =>
      simp only [wordAction, List.foldr_nil]
      exact LinearMap.congr_fun hA u
    | cons e w ih =>
      simp only [wordAction, List.foldr_cons] at ih ⊢
      have := LinearMap.congr_fun (hB e) (List.foldr (fun e x => (B e) x) (A u) w)
      simp only [LinearMap.comp_apply] at this
      rw [this, ih, map_zero]
  have hle : Submodule.span ℂ (Set.range fun wu : List E × W =>
      wordAction (fun e => B e) wu.1 (A wu.2)) ≤ LinearMap.ker z := by
    rw [Submodule.span_le]
    rintro _ ⟨⟨w, u⟩, rfl⟩
    exact hw w u
  rw [hspan, top_le_iff, LinearMap.ker_eq_top] at hle
  exact hle

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_27331.main := by
  intro E W V _ _ _ _ B A Adual hspan
  refine ⟨fun g hgA hgB _ => ?_, fun z hzA hzB _ => OMA.S2611.kill B A hspan z hzA hzB⟩
  have h0 := OMA.S2611.kill B A hspan (g.toLinearMap - LinearMap.id)
    (by rw [LinearMap.sub_comp, hgA, LinearMap.id_comp, sub_self])
    (fun e => by rw [LinearMap.sub_comp, LinearMap.comp_sub, hgB e, LinearMap.id_comp,
      LinearMap.comp_id])
  ext v
  have := LinearMap.congr_fun h0 v
  simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.zero_apply, sub_eq_zero,
    LinearEquiv.coe_coe] at this
  simpa using this
