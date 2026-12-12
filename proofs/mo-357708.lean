import OMAStatements.S_mo_357708
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_357708.main) := by
  intro h
  let bA : LinearMap.BilinForm ℝ ℝ :=
    LinearMap.mk₂ ℝ (fun x y : ℝ => x * y) (fun _ _ _ => by ring) (fun _ _ _ => by simp; ring)
      (fun _ _ _ => by ring) (fun _ _ _ => by simp; ring)
  let b : LinearMap.BilinForm ℝ (ℝ × ℝ) :=
    LinearMap.mk₂ ℝ (fun x y : ℝ × ℝ => x.1 * y.1 + 2 * (x.2 * y.2))
      (fun _ _ _ => by simp; ring) (fun _ _ _ => by simp; ring)
      (fun _ _ _ => by simp; ring) (fun _ _ _ => by simp; ring)
  have hsimp : OMA.S_mo_357708.IsSimpleAlg ℝ := by
    refine ⟨inferInstance, fun I hI => ?_⟩
    by_cases hb : I = ⊥
    · exact Or.inl hb
    · right
      obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff I).mp hb
      rw [eq_top_iff]
      intro y _
      have := hI (y / x) x hx
      rwa [div_mul_cancel₀ y hx0] at this
  have hass : OMA.S_mo_357708.IsAssocInner (fun x y : ℝ => x * y) bA := by
    refine ⟨fun x y => ?_, fun x hx => ?_, fun x y z => ?_⟩
    · simp [bA]; ring
    · simp only [bA, LinearMap.mk₂_apply]; exact mul_self_pos.mpr hx
    · simp [bA]; ring
  have hbass : OMA.S_mo_357708.IsAssocInner
      (fun x y : ℝ × ℝ => (x.1 * y.1, x.2 * y.2)) b := by
    refine ⟨fun x y => ?_, fun x hx => ?_, fun x y z => ?_⟩
    · simp [b]; ring
    · simp only [b, LinearMap.mk₂_apply]
      have : x.1 ≠ 0 ∨ x.2 ≠ 0 := by
        by_contra hc
        rw [not_or, not_not, not_not] at hc
        exact hx (Prod.ext hc.1 hc.2)
      rcases this with h1 | h2
      · have := mul_self_pos.mpr h1
        nlinarith [mul_self_nonneg x.2]
      · have := mul_self_pos.mpr h2
        nlinarith [mul_self_nonneg x.1]
    · simp [b]; ring
  obtain ⟨c, _, hc⟩ := h ℝ ℝ bA bA hsimp hsimp hass hass b hbass
  have e1 := hc (1, 0) (1, 0)
  have e2 := hc (0, 1) (0, 1)
  simp [b, bA] at e1 e2
  linarith
