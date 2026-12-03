import OMAStatements.S_arxiv_2611_27331

open OMA.S_arxiv_2611_27331 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2611_27331.main := by
  intro E W V _ _ _ _ B A Adual hspan
  have kill : ∀ z : V →ₗ[ℂ] V, z.comp A = 0 → (∀ e, z.comp (B e) = (B e).comp z) → z = 0 := by
    intro z hzA hzB
    have hcomm : ∀ (w : List E) (v : V),
        z (wordAction (fun e => B e) w v) = wordAction (fun e => B e) w (z v) := by
      intro w v
      induction w with
      | nil => rfl
      | cons e w ih =>
        show z (B e (wordAction (fun e => B e) w v)) = B e (wordAction (fun e => B e) w (z v))
        rw [← ih]
        exact LinearMap.congr_fun (hzB e) _
    have hzero : ∀ (w : List E), wordAction (fun e => B e) w (0 : V) = 0 := by
      intro w
      induction w with
      | nil => rfl
      | cons e w ih =>
        show B e (wordAction (fun e => B e) w 0) = 0
        rw [ih, map_zero]
    apply LinearMap.ext_on_range hspan
    rintro ⟨w, u⟩
    simp only [LinearMap.zero_apply]
    rw [hcomm]
    have : z (A u) = 0 := LinearMap.congr_fun hzA u
    rw [this, hzero]
  refine ⟨fun g hgA hgB _ => ?_, fun z hzA hzB _ => kill z hzA hzB⟩
  have h := kill (g.toLinearMap - LinearMap.id)
    (by rw [LinearMap.sub_comp, hgA, LinearMap.id_comp, sub_self])
    (fun e => by rw [LinearMap.sub_comp, LinearMap.comp_sub, hgB e, LinearMap.id_comp,
      LinearMap.comp_id])
  ext v
  have := LinearMap.congr_fun h v
  simp only [LinearMap.sub_apply, LinearEquiv.coe_coe, LinearMap.id_apply,
    LinearMap.zero_apply, sub_eq_zero] at this
  simpa using this
