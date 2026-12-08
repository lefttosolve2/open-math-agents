import OMAStatements.S_mo_385762
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_385762.main := by
  classical
  intro X H _ _ _ feature _ R κ δ η hR hκ S hS Q hQ
  have hbound : ∀ (f : {f : H // ‖f‖ ≤ R}) (s : S),
      |OMA.S_mo_385762.value feature f.1 s.1| ≤ κ * R := by
    intro f s
    unfold OMA.S_mo_385762.value
    calc |inner ℝ (feature s.1) f.1| ≤ ‖feature s.1‖ * ‖f.1‖ := abs_real_inner_le_norm _ _
      _ ≤ κ * R := mul_le_mul (hκ s.1) f.2 (norm_nonneg _) ((norm_nonneg (feature s.1)).trans (hκ s.1))
  let code : {f : H // ‖f‖ ≤ R} → (S → Q) := fun f s =>
    ⟨(hQ _ (hbound f s)).choose, (hQ _ (hbound f s)).choose_spec.1⟩
  have hcode : ∀ f s, |OMA.S_mo_385762.value feature f.1 s.1 - (code f s : ℝ)| ≤ η :=
    fun f s => (hQ _ (hbound f s)).choose_spec.2
  let pick : (S → Q) → H := fun c =>
    if h : ∃ f : {f : H // ‖f‖ ≤ R}, code f = c then (h.choose : H) else 0
  refine ⟨Finset.univ.image pick, ?_, ?_, fun f hf => ?_⟩
  · refine (Finset.card_image_le).trans ?_
    simp
  · intro g hg
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hg
    simp only [pick]
    split_ifs with h
    · exact h.choose.2
    · simpa using hR
  · let F : {f : H // ‖f‖ ≤ R} := ⟨f, hf⟩
    have hex : ∃ f' : {f : H // ‖f‖ ≤ R}, code f' = code F := ⟨F, rfl⟩
    refine ⟨pick (code F), Finset.mem_image.2 ⟨code F, Finset.mem_univ _, rfl⟩, fun x => ?_⟩
    have hp : pick (code F) = (hex.choose : H) := by simp only [pick, dif_pos hex]
    rw [hp]
    set G := hex.choose with hG
    have hGc : code G = code F := hex.choose_spec
    obtain ⟨s, hsS, hs⟩ := hS x
    have e1 := hcode F ⟨s, hsS⟩
    have e2 := hcode G ⟨s, hsS⟩
    rw [hGc] at e2
    have lip : ∀ g : {f : H // ‖f‖ ≤ R}, |OMA.S_mo_385762.value feature g.1 x -
        OMA.S_mo_385762.value feature g.1 s| ≤ R * δ := by
      intro g
      unfold OMA.S_mo_385762.value
      rw [← inner_sub_left]
      calc |inner ℝ (feature x - feature s) g.1| ≤ ‖feature x - feature s‖ * ‖g.1‖ :=
            abs_real_inner_le_norm _ _
        _ ≤ δ * R := mul_le_mul hs g.2 (norm_nonneg _) ((norm_nonneg _).trans hs)
        _ = R * δ := mul_comm _ _
    have l1 := lip F
    have l2 := lip G
    simp only [F] at l1 e1
    rw [abs_le] at l1 l2 e1 e2 ⊢
    constructor <;> linarith [l1.1, l1.2, l2.1, l2.2, e1.1, e1.2, e2.1, e2.2]
