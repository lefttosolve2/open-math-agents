import OMAStatements.S_arxiv_2611_27331

open OMA.S_arxiv_2611_27331

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_27331.main := by
  intro E W V _ _ _ _ B A _ hspan
  constructor
  · intro g hgA hgB _
    have hfix_word : ∀ (w : List E) (u : W),
        g (wordAction (fun e => B e) w (A u)) = wordAction (fun e => B e) w (A u) := by
      intro w u
      induction w with
      | nil =>
        exact LinearMap.congr_fun hgA u
      | cons e t ih =>
        change g (B e (wordAction (fun e => B e) t (A u))) =
          B e (wordAction (fun e => B e) t (A u))
        have hcomm := LinearMap.congr_fun (hgB e) (wordAction (fun e => B e) t (A u))
        change g (B e (wordAction (fun e => B e) t (A u))) =
          B e (g (wordAction (fun e => B e) t (A u))) at hcomm
        rw [hcomm, ih]
    have hEq : g.toLinearMap = LinearMap.id := by
      apply LinearMap.ext_on_range
      · exact hspan
      · rintro ⟨w, u⟩
        exact hfix_word w u
    ext v
    exact LinearMap.congr_fun hEq v
  · intro z hzA hzB _
    have hzero_word : ∀ (w : List E) (u : W),
        z (wordAction (fun e => B e) w (A u)) = 0 := by
      intro w u
      induction w with
      | nil =>
        exact LinearMap.congr_fun hzA u
      | cons e t ih =>
        change z (B e (wordAction (fun e => B e) t (A u))) = 0
        have hcomm := LinearMap.congr_fun (hzB e) (wordAction (fun e => B e) t (A u))
        change z (B e (wordAction (fun e => B e) t (A u))) =
          B e (z (wordAction (fun e => B e) t (A u))) at hcomm
        rw [hcomm, ih, map_zero]
    apply LinearMap.ext_on_range
    · exact hspan
    · rintro ⟨w, u⟩
      exact hzero_word w u
