import OMAReductions.R_mo_188657_R1

open Set Function

theorem OMA.solution : OMA.R_mo_188657_R1.H2 := by
  intro X _ _ geo f hf period
  obtain ⟨x⟩ := ‹Nonempty X›
  have hf₂ : f (f x) = x := congrFun period x
  obtain ⟨γ, ⟨hγ, hstart, hend⟩, unique⟩ := geo x (f x)
  let d := dist x (f x)
  have hd : 0 ≤ d := dist_nonneg
  let reverse (t : Icc (0 : ℝ) d) : Icc (0 : ℝ) d :=
    ⟨d - (t : ℝ), sub_nonneg.mpr t.property.2, sub_le_self d t.property.1⟩
  have hreverse : Isometry reverse := by
    apply Isometry.of_dist_eq
    intro s t
    change dist (d - (s : ℝ)) (d - (t : ℝ)) = dist (s : ℝ) (t : ℝ)
    simp only [Real.dist_eq]
    rw [show d - (s : ℝ) - (d - (t : ℝ)) = (t : ℝ) - (s : ℝ) by ring]
    exact abs_sub_comm _ _
  have reverse_start : reverse ⟨0, le_rfl, hd⟩ = ⟨d, hd, le_rfl⟩ :=
    Subtype.ext (sub_zero d)
  have reverse_end : reverse ⟨d, hd, le_rfl⟩ = ⟨0, le_rfl, hd⟩ :=
    Subtype.ext (sub_self d)
  have same : f ∘ γ ∘ reverse = γ := by
    refine unique _ ⟨hf.comp (hγ.comp hreverse), ?_, ?_⟩
    · change f (γ (reverse ⟨0, le_rfl, hd⟩)) = x
      rw [reverse_start, hend, hf₂]
    · change f (γ (reverse ⟨d, hd, le_rfl⟩)) = f x
      rw [reverse_end, hstart]
  let m : Icc (0 : ℝ) d := ⟨d / 2, by linarith, by linarith⟩
  have reverse_midpoint : reverse m = m := by
    apply Subtype.ext
    change d - d / 2 = d / 2
    ring
  refine ⟨γ m, ?_⟩
  have hm : f (γ (reverse m)) = γ m := congrFun same m
  simpa only [reverse_midpoint] using hm
