import OMAStatements.S_mo_408019
import Mathlib

/-!
Forward: given a lift, take d h := lift h * (t h)⁻¹ in the kernel of β; the factor-set identity is
then a group identity after expanding lift (u * v). Backward: build a set-theoretic section t
extending f (possible since f is constant on fibres of α), take the correction d from the
hypothesis, and check that h ↦ d h * t h is a homomorphism lifting the square.
-/

theorem OMA.solution : type_of% @OMA.S_mo_408019.main := by
  intro W H X Y _ _ _ _ α β f b hcomm
  classical
  have hc : ∀ w, β (f w) = b (α w) := fun w => DFunLike.congr_fun hcomm w
  constructor
  · rintro ⟨lift, hl1, hl2⟩
    have hα : ∀ w, lift (α w) = f w := fun w => DFunLike.congr_fun hl1 w
    have hβ : ∀ h, β (lift h) = b h := fun h => DFunLike.congr_fun hl2 h
    refine ⟨fun h => ⟨lift h, hβ h⟩, fun w hw => ?_, fun t ht1 ht2 => ?_⟩
    · rw [← hα, hw, map_one]
    · refine ⟨fun h => ⟨lift h * (t h)⁻¹, by
        rw [MonoidHom.mem_ker, map_mul, map_inv, hβ, ht1, mul_inv_cancel]⟩, fun w => ?_,
        fun u v => ?_⟩
      · apply Subtype.ext
        show lift (α w) * (t (α w))⁻¹ = 1
        rw [hα, ht2, mul_inv_cancel]
      · show (lift u * (t u)⁻¹) * (t u * (lift v * (t v)⁻¹) * (t u)⁻¹) *
            (t u * t v * (t (u * v))⁻¹) = lift (u * v) * (t (u * v))⁻¹
        rw [map_mul]
        group
  · rintro ⟨h1, h2, h3⟩
    have hf : ∀ w w', α w = α w' → f w = f w' := by
      intro w w' h
      have : f (w * w'⁻¹) = 1 := h2 _ (by rw [map_mul, map_inv, h, mul_inv_cancel])
      rw [map_mul, map_inv, mul_inv_eq_one] at this
      exact this
    have hex : ∀ h, ∃ x, β x = b h ∧ ∀ w, α w = h → x = f w := by
      intro h
      by_cases hw : ∃ w₀, α w₀ = h
      · obtain ⟨w₀, rfl⟩ := hw
        exact ⟨f w₀, hc w₀, fun w hw => hf _ _ hw.symm⟩
      · obtain ⟨x, hx⟩ := h1 h
        exact ⟨x, hx, fun w hw' => absurd ⟨w, hw'⟩ hw⟩
    choose t ht using hex
    obtain ⟨d, hd1, hd2⟩ := h3 t (fun h => (ht h).1) (fun w => (ht (α w)).2 w rfl)
    refine ⟨MonoidHom.mk' (fun h => (d h : X) * t h) ?_, ?_, ?_⟩
    · intro u v
      show (d (u * v) : X) * t (u * v) = (d u * t u) * (d v * t v)
      rw [← hd2 u v]
      group
    · ext w
      show (d (α w) : X) * t (α w) = f w
      rw [hd1, (ht (α w)).2 w rfl]
      exact one_mul (f w)
    · ext h
      show β ((d h : X) * t h) = b h
      rw [map_mul, MonoidHom.mem_ker.mp (d h).2, (ht h).1, one_mul]
