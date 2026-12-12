import OMAReductions.R_mse_3099983_R1

open Finset

theorem OMA.solution : OMA.R_mse_3099983_R1.H2 := by
  intro A B hA _ H
  let m := A.min' hA
  let U := A.image (· - m)
  let V := B.image (· + m)
  let d := ∏ x ∈ U ∪ V, x.den
  let f (x : ℚ) := d * (d / x.den) * x.num.toNat
  have hf {x} (hx : x ∈ U ∪ V) : (f x : ℚ) = d ^ 2 * x := by
    have h0 : 0 ≤ x := by
      rcases mem_union.mp hx with h | h <;> obtain ⟨a, ha, rfl⟩ := mem_image.mp h
      · exact sub_nonneg.mpr (min'_le _ _ ha)
      · simpa [add_comm] using (H _ (min'_mem _ hA) _ ha).nonneg
    push_cast [f]
    rw [Nat.cast_div (show x.den ∣ d from dvd_prod_of_mem _ hx) (by positivity),
      ← Int.cast_natCast x.num.toNat, Int.toNat_of_nonneg (Rat.num_nonneg.mpr h0), ← x.mul_den_eq_num]
    field_simp
  have inj : Set.InjOn f ↑(U ∪ V) := fun x hx y hy e =>
    mul_left_cancel₀ (by positivity : (d : ℚ) ^ 2 ≠ 0) (by rw [← hf hx, ← hf hy, e])
  refine ⟨U.image f, V.image f,
    (card_image_of_injOn (inj.mono (by simp))).trans (card_image_of_injective _ sub_left_injective),
    (card_image_of_injOn (inj.mono (by simp))).trans (card_image_of_injective _ (add_left_injective _)), ?_⟩
  intro _ hu _ hv
  obtain ⟨_, hx, rfl⟩ := mem_image.mp hu
  obtain ⟨_, hy, rfl⟩ := mem_image.mp hv
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
  obtain ⟨b, hb, rfl⟩ := mem_image.mp hy
  refine Rat.isSquare_natCast_iff.mp ?_
  rw [Nat.cast_add, hf (mem_union_left _ hx), hf (mem_union_right _ hy), ← mul_add, sub_add_add_cancel]
  exact (IsSquare.sq _).mul (H _ ha _ hb)
