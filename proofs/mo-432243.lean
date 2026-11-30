import OMAStatements.S_mo_432243
import Mathlib

open OMA.S_mo_432243

open CategoryTheory Limits

/-- Following the comments of Peter Scholze and R. van Dobben de Bruyn: a single projection
`p_j` is injective on the (finite) supports, so the images in `ℤ[S_j]` already differ. -/
theorem OMA.solution : type_of% @OMA.S_mo_432243.main := by
  intro I _ _ F c hc v w hvw
  classical
  have hcomp : ∀ i, Finsupp.mapDomain (c.π.app i) v = Finsupp.mapDomain (c.π.app i) w := by
    intro i
    have := congrArg (fun z : limFree (F ⋙ FintypeCat.toProfinite) => z.1 i) hvw
    simpa [iota] using this
  -- points of a profinite set are separated by discrete quotients
  have hsep : ∀ x y : c.pt, x ≠ y → ∃ Q : DiscreteQuotient c.pt, Q.proj x ≠ Q.proj y := by
    intro x y hxy
    by_contra hne
    push Not at hne
    exact hxy (DiscreteQuotient.eq_of_forall_proj_eq hne)
  let Qf : c.pt → c.pt → DiscreteQuotient c.pt := fun x y =>
    if h : x = y then ⊤ else Classical.choose (hsep x y h)
  let s : Finset c.pt := v.support ∪ w.support
  -- one discrete quotient separating all points of the finite set `s`
  let Q : DiscreteQuotient c.pt := (s ×ˢ s).inf (fun p => Qf p.1 p.2)
  let f : LocallyConstant c.pt Q := ⟨Q.proj, Q.proj_isLocallyConstant⟩
  -- it factors through some `S_j` since `I` is cofiltered
  obtain ⟨j, g, hg⟩ := Profinite.exists_locallyConstant c hc f
  have hinj : Set.InjOn (c.π.app j) (s : Set c.pt) := by
    intro x hx y hy hxy
    by_contra hne
    have h1 : Q.proj x = Q.proj y := by
      have ex := LocallyConstant.congr_fun hg x
      have ey := LocallyConstant.congr_fun hg y
      change f x = f y
      rw [ex, ey]
      simp only [LocallyConstant.coe_comap, Function.comp_apply]
      exact congrArg g hxy
    have hle : Q ≤ Qf x y :=
      Finset.inf_le (f := fun p : c.pt × c.pt => Qf p.1 p.2) (b := (x, y))
        (Finset.mem_product.mpr ⟨hx, hy⟩)
    have h2 : (Qf x y).proj x = (Qf x y).proj y := by
      rw [← DiscreteQuotient.ofLE_proj hle x, ← DiscreteQuotient.ofLE_proj hle y, h1]
    have hQ : Qf x y = Classical.choose (hsep x y hne) := dif_neg hne
    rw [hQ] at h2
    exact Classical.choose_spec (hsep x y hne) h2
  apply Finsupp.mapDomain_injOn (s : Set c.pt) hinj
  · intro x hx; exact Finset.mem_union_left _ hx
  · intro x hx; exact Finset.mem_union_right _ hx
  · exact hcomp j
