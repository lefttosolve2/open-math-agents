import OMAStatements.S_mo_323127
import Mathlib

private noncomputable def coinLaw : PMF ℝ :=
  PMF.uniformOfFinset ({1, 2} : Finset ℝ) (by simp)

private noncomputable def buildLaw : OMA.S_mo_323127.Parameter → PMF ℝ
  | .coin => coinLaw
  | .add p q => (buildLaw p).bind (fun x => (buildLaw q).map (fun y => x + y))
  | .mul p q => (buildLaw p).bind (fun x => (buildLaw q).map (fun y => x * y))

private lemma buildLaw_props : ∀ p : OMA.S_mo_323127.Parameter,
    (buildLaw p).support.Finite ∧
    (∀ x ∈ (buildLaw p).support, 0 < x) ∧
    ∃ x y : ℝ, x ∈ (buildLaw p).support ∧ y ∈ (buildLaw p).support ∧ x < y
  | .coin => by
    have hsupp : (buildLaw .coin).support = ({1, 2} : Set ℝ) := by
      simp [buildLaw, coinLaw, PMF.support_uniformOfFinset]
    rw [hsupp]
    refine ⟨Set.toFinite _, ?_, 1, 2, by simp, by simp, by norm_num⟩
    intro x hx
    rcases hx with rfl | rfl <;> norm_num
  | .add p q => by
    obtain ⟨hfp, hposp, x₁, x₂, hx₁, hx₂, hxl⟩ := buildLaw_props p
    obtain ⟨hfq, hposq, y₁, y₂, hy₁, hy₂, hyl⟩ := buildLaw_props q
    have hsupp : (buildLaw (.add p q)).support =
        ⋃ x ∈ (buildLaw p).support, (fun y => x + y) '' (buildLaw q).support := by
      simp [buildLaw, PMF.support_bind, PMF.support_map]
    rw [hsupp]
    refine ⟨hfp.biUnion fun x _ => hfq.image _, ?_, x₁ + y₁, x₂ + y₂, ?_, ?_, add_lt_add hxl hyl⟩
    · intro z hz
      simp only [Set.mem_iUnion, Set.mem_image] at hz
      rcases hz with ⟨x, hx, y, hy, rfl⟩
      exact add_pos (hposp x hx) (hposq y hy)
    · exact Set.mem_biUnion hx₁ ⟨y₁, hy₁, rfl⟩
    · exact Set.mem_biUnion hx₂ ⟨y₂, hy₂, rfl⟩
  | .mul p q => by
    obtain ⟨hfp, hposp, x₁, x₂, hx₁, hx₂, hxl⟩ := buildLaw_props p
    obtain ⟨hfq, hposq, y₁, y₂, hy₁, hy₂, hyl⟩ := buildLaw_props q
    have hsupp : (buildLaw (.mul p q)).support =
        ⋃ x ∈ (buildLaw p).support, (fun y => x * y) '' (buildLaw q).support := by
      simp [buildLaw, PMF.support_bind, PMF.support_map]
    rw [hsupp]
    refine ⟨hfp.biUnion fun x _ => hfq.image _, ?_, x₁ * y₁, x₂ * y₂, ?_, ?_,
      mul_lt_mul'' hxl hyl (le_of_lt (hposp x₁ hx₁)) (le_of_lt (hposq y₁ hy₁))⟩
    · intro z hz
      simp only [Set.mem_iUnion, Set.mem_image] at hz
      rcases hz with ⟨x, hx, y, hy, rfl⟩
      exact mul_pos (hposp x hx) (hposq y hy)
    · exact Set.mem_biUnion hx₁ ⟨y₁, hy₁, rfl⟩
    · exact Set.mem_biUnion hx₂ ⟨y₂, hy₂, rfl⟩

theorem OMA.solution : type_of% @OMA.S_mo_323127.main := by
  refine ⟨buildLaw, ?_, fun _ _ => rfl, fun _ _ => rfl⟩
  intro p
  obtain ⟨hf, _, x, y, hx, hy, hlt⟩ := buildLaw_props p
  exact ⟨hf, x, y, hx, hy, ne_of_lt hlt⟩
