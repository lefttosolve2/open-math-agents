import OMAStatements.S_mo_385762

open OMA.S_mo_385762

theorem OMA.solution : type_of% @OMA.S_mo_385762.main := by
  classical
  intro X H _ _ _ feature _ R κ δ η hR hκ S hS Q hQ
  have hnet : ∀ (f : H), ‖f‖ ≤ R → ∀ s : S, ∃ q : Q, |inner ℝ (feature s) f - (q : ℝ)| ≤ η := by
    intro f hf s
    have : |inner ℝ (feature s) f| ≤ κ * R := by
      calc |inner ℝ (feature s) f| ≤ ‖feature s‖ * ‖f‖ := abs_real_inner_le_norm _ _
        _ ≤ κ * R := mul_le_mul (hκ s) hf (norm_nonneg _) ((norm_nonneg _).trans (hκ s))
    obtain ⟨q, hq, h⟩ := hQ _ this
    exact ⟨⟨q, hq⟩, h⟩
  obtain ⟨g, hg⟩ : ∃ g : (S → Q) → H, ∀ τ, ‖g τ‖ ≤ R ∧
      ((∃ f, ‖f‖ ≤ R ∧ ∀ s : S, |inner ℝ (feature s) f - ((τ s : Q) : ℝ)| ≤ η) →
        ∀ s : S, |inner ℝ (feature s) (g τ) - ((τ s : Q) : ℝ)| ≤ η) := by
    refine ⟨fun τ => if h : ∃ f, ‖f‖ ≤ R ∧ ∀ s : S, |inner ℝ (feature s) f - ((τ s : Q) : ℝ)| ≤ η
      then h.choose else 0, fun τ => ?_⟩
    by_cases h : ∃ f, ‖f‖ ≤ R ∧ ∀ s : S, |inner ℝ (feature s) f - ((τ s : Q) : ℝ)| ≤ η
    · simp only [dif_pos h]
      exact ⟨h.choose_spec.1, fun _ => h.choose_spec.2⟩
    · simp only [dif_neg h]
      exact ⟨by simpa using hR, fun h' => absurd h' h⟩
  refine ⟨Finset.univ.image g, ?_, ?_, ?_⟩
  · calc (Finset.univ.image g).card ≤ (Finset.univ : Finset (S → Q)).card := Finset.card_image_le
      _ = Q.card ^ S.card := by simp [Fintype.card_fun]
  · intro c hc
    obtain ⟨τ, _, rfl⟩ := Finset.mem_image.mp hc
    exact (hg τ).1
  · intro f hf
    choose τ hτ using hnet f hf
    refine ⟨g τ, Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
    have h := (hg τ).2 ⟨f, hf, hτ⟩
    intro x
    obtain ⟨s, hs, hxs⟩ := hS x
    have hδ : 0 ≤ δ := (norm_nonneg _).trans hxs
    have hgR := (hg τ).1
    have hs' := h ⟨s, hs⟩
    have hs'' := hτ ⟨s, hs⟩
    have e : inner ℝ (feature x) f - inner ℝ (feature x) (g τ) =
        inner ℝ (feature x - feature s) (f - g τ) +
          (inner ℝ (feature s) f - inner ℝ (feature s) (g τ)) := by
      simp only [inner_sub_left, inner_sub_right]; ring
    have b1 : |inner ℝ (feature x - feature s) (f - g τ)| ≤ δ * (2 * R) := by
      calc _ ≤ ‖feature x - feature s‖ * ‖f - g τ‖ := abs_real_inner_le_norm _ _
        _ ≤ δ * (2 * R) :=
          mul_le_mul hxs (by linarith [norm_sub_le f (g τ)]) (norm_nonneg _) hδ
    have b2 : |inner ℝ (feature s) f - inner ℝ (feature s) (g τ)| ≤ 2 * η := by
      have := abs_sub_le (inner ℝ (feature s) f) (((τ ⟨s, hs⟩ : Q) : ℝ))
        (inner ℝ (feature s) (g τ))
      rw [abs_sub_comm (((τ ⟨s, hs⟩ : Q) : ℝ))] at this
      linarith
    simp only [value]
    rw [e]
    calc _ ≤ |inner ℝ (feature x - feature s) (f - g τ)| +
          |inner ℝ (feature s) f - inner ℝ (feature s) (g τ)| := abs_add_le _ _
      _ ≤ _ := by linarith
