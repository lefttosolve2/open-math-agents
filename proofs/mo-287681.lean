import OMAStatements.S_mo_287681

/-!
# Proof of OMA.S_mo_287681.main

1. Taking `D = Set.univ` and `f z = z ^ 2` gives a domain of holomorphy mapped onto
   itself (`Set.univ`), since every `w : ℂ` has a square root via `Complex.exp` and
   `hull Set.univ {g | DifferentiableOn ℂ g Set.univ} K` is a closed subset of a
   compact ball containing `K`, while `f 1 = f (-1)`.
2. For any homeomorphism `e : ℂ ≃ₜ ℂ` with `F = (fun g => g ∘ e) '' G`, we have
   `hull (e '' D) G K' = e '' hull D F (e.symm '' K')`, so `convexFor D F` transfers
   to `convexFor (e '' D) G`.
-/

namespace OMA.P_mo_287681

open Set OMA.S_mo_287681

private lemma holDomain_univ : holDomain (Set.univ : Set ℂ) := by
  refine ⟨isOpen_univ, isConnected_univ, fun K _ hK => ?_⟩
  let F : Set (ℂ → ℂ) := {g | DifferentiableOn ℂ g Set.univ}
  have hclosed : IsClosed (hull Set.univ F K) := by
    have heq : hull Set.univ F K =
        ⋂ g ∈ F, ⋂ r : ℝ, ⋂ (_ : ∀ w ∈ K, ‖g w‖ ≤ r), {z : ℂ | ‖g z‖ ≤ r} := by
      ext z
      simp [hull]
    rw [heq]
    refine isClosed_biInter fun g hg => isClosed_iInter fun r => isClosed_iInter fun _ => ?_
    have hg_cont : Continuous g := continuousOn_univ.mp hg.continuousOn
    exact isClosed_le hg_cont.norm continuous_const
  obtain ⟨R, hKR⟩ := hK.isBounded.subset_closedBall 0
  have hsub : hull Set.univ F K ⊆ Metric.closedBall (0 : ℂ) R := by
    intro z hz
    have hid : (id : ℂ → ℂ) ∈ F := differentiableOn_id
    have hbd : ∀ w ∈ K, ‖(id : ℂ → ℂ) w‖ ≤ R := fun w hw => by
      simpa [Metric.mem_closedBall, dist_zero_right] using hKR hw
    have hzR := hz.2 id hid R hbd
    simpa [Metric.mem_closedBall, dist_zero_right] using hzR
  exact (isCompact_closedBall (0 : ℂ) R).of_isClosed_subset hclosed hsub

private lemma sq_image_univ : (fun z : ℂ => z ^ 2) '' Set.univ = Set.univ := by
  ext w
  simp only [Set.mem_image, Set.mem_univ, true_and, iff_true]
  by_cases hw : w = 0
  · subst hw
    exact ⟨0, by norm_num⟩
  · refine ⟨Complex.exp (Complex.log w / 2), ?_⟩
    rw [← Complex.exp_nat_mul]
    have hmul : (2 : ℂ) * (Complex.log w / 2) = Complex.log w := by ring
    norm_cast at *
    rw [hmul, Complex.exp_log hw]

end OMA.P_mo_287681

open Set OMA.S_mo_287681 OMA.P_mo_287681 in
theorem OMA.solution : type_of% @OMA.S_mo_287681.main := by
  constructor
  · refine ⟨Set.univ, fun z : ℂ => z ^ 2, holDomain_univ,
      (differentiable_id.pow 2).differentiableOn, ?_, ?_⟩
    · rw [sq_image_univ]
      exact holDomain_univ
    · intro hinj
      have h1 : (1 : ℂ) = (-1 : ℂ) := hinj (mem_univ _) (mem_univ _) (by norm_num)
      norm_num at h1
  · intro D F G e hFG hconv K' hK'D hK'_comp
    let K : Set ℂ := e.symm '' K'
    have hK_sub : K ⊆ D := by
      rintro _ ⟨w', hw', rfl⟩
      obtain ⟨d, hd, hde⟩ := hK'D hw'
      rw [← hde, e.symm_apply_apply]
      exact hd
    have hK_comp : IsCompact K := hK'_comp.image e.symm.continuous
    have heq : hull (e '' D) G K' = e '' hull D F K := by
      ext z'
      constructor
      · intro hz'
        rcases hz'.1 with ⟨z, hzD, rfl⟩
        refine ⟨z, ⟨hzD, fun f hf r hfr => ?_⟩, rfl⟩
        rw [hFG] at hf
        rcases hf with ⟨g, hg, rfl⟩
        refine hz'.2 g hg r fun w' hw' => ?_
        have hwK : e.symm w' ∈ K := ⟨w', hw', rfl⟩
        simpa [Function.comp_apply] using hfr (e.symm w') hwK
      · rintro ⟨z, hz, rfl⟩
        refine ⟨⟨z, hz.1, rfl⟩, fun g hg r hgr => ?_⟩
        have hge : g ∘ e ∈ F := by
          rw [hFG]
          exact ⟨g, hg, rfl⟩
        refine hz.2 (g ∘ e) hge r fun w hw => ?_
        rcases hw with ⟨w', hw', rfl⟩
        simpa [Function.comp_apply] using hgr w' hw'
    rw [heq]
    exact (hconv K hK_sub hK_comp).image e.continuous
