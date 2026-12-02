import OMAStatements.S_mo_401587

namespace BarycenterExtensionProof
open Set Metric Filter Topology
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma retract (C : Set E) (hc : IsClosed C) (hn : C.Nonempty) (hv : Convex ℝ C) :
    ∃ r : E → C, Continuous r ∧ (∀ x : C, r x = x) ∧
      ∀ (y : E) (x : C), dist (r y : E) x ≤ 3 * dist y x := by
  classical
  let S := Cᶜ
  let t (x : S) := C ∩ ball (x:E) (2 * infDist (x:E) C)
  have hloc (x : S) : ∃ z : E, ∀ᶠ y in 𝓝 x, z ∈ t y := by
    have hx := (hc.notMem_iff_infDist_pos hn).mp x.prop
    obtain ⟨z,hz,hd⟩ := (infDist_lt_iff hn).mp (show infDist (x:E) C < 2*infDist (x:E) C by linarith)
    have h₁ : ContinuousAt (fun y : S => dist z (y:E)) x :=
      continuousAt_const.dist continuous_subtype_val.continuousAt
    have h₂ : ContinuousAt (fun y : S => 2 * infDist (y:E) C) x :=
      continuousAt_const.mul ((continuous_infDist_pt C).comp continuous_subtype_val).continuousAt
    exact ⟨z,(h₁.eventually_lt h₂ (by simpa [dist_comm] using hd)).mono fun _ hy => ⟨hz,hy⟩⟩
  obtain ⟨f,hf⟩ := exists_continuous_forall_mem_convex_of_local_const
    (fun x : S => hv.inter (convex_ball (x:E) (2*infDist (x:E) C))) hloc
  let r (x : E) : C := if h : x ∈ C then ⟨x,h⟩ else ⟨f ⟨x,h⟩,(hf ⟨x,h⟩).1⟩
  have fix (x : C) : r x = x := by simp [r,x.prop]
  have bound (y : E) (x : C) : dist (r y : E) x ≤ 3 * dist y x := by
    by_cases h : y ∈ C
    · simp [r,h]; linarith [(dist_nonneg : 0 ≤ dist y (x:E))]
    · have hg : dist (f ⟨y,h⟩) y < 2*infDist y C := (hf ⟨y,h⟩).2
      simp only [r, h, ↓reduceDIte]
      linarith [dist_triangle (f ⟨y,h⟩) y (x:E), infDist_le_dist_of_mem (x := y) x.prop]
  refine ⟨r,continuous_iff_continuousAt.mpr (fun x => ?_),fix,bound⟩
  by_cases h : x ∈ C
  · apply Metric.continuousAt_iff.mpr
    intro ε hε
    refine ⟨ε/3, by positivity, fun y hy => ?_⟩
    have he : r x = ⟨x,h⟩ := fix ⟨x,h⟩
    rw [he]
    change dist (r y : E) x < ε
    linarith [bound y ⟨x,h⟩]
  · have hr : ContinuousOn r S := by
      rw [continuousOn_iff_continuous_domRestrict]
      have he : S.domRestrict r = fun y : S => (⟨f y,(hf y).1⟩ : C) := by
        funext y
        change r y = _
        simp [r,show (y:E) ∉ C from y.prop]
      rw [he]
      exact f.continuous.subtype_mk _
    exact hr.continuousAt (hc.isOpen_compl.mem_nhds h)

end BarycenterExtensionProof

open OMA.S_mo_401587 BarycenterExtensionProof Set in
theorem OMA.solution : type_of% @OMA.S_mo_401587.main := by
  intro X E _ _ _ _ _ o δ hδ b hb hdirac
  obtain ⟨r,hr,hfix,hbound⟩ := retract (Probabilities δ) isClosed_closure
    ⟨δ o,(dirac δ o).prop⟩ (convex_convexHull ℝ (range δ)).closure
  refine ⟨b ∘ r, hb.comp hr,fun μ => congrArg b (hfix μ),fun x => ?_,fun L hL v μ => ?_⟩
  · exact (congrArg b (hfix (dirac δ x))).trans (hdirac x)
  · calc
      dist (b (r v)) (b μ) ≤ L * dist (r v) μ := hL.dist_le_mul ..
      _ ≤ L * (3 * dist v μ) := mul_le_mul_of_nonneg_left (hbound v μ) L.coe_nonneg
      _ = _ := by ring
