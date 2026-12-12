import OMAReductions.R_Erdos142_erdos_142_variants_lower_R11_H2_R3_H1_R2_H1_R1

-- Credit: @chaselario
open Finset

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R11_H2_R3_H1_R2_H1_R1.H2 := by
  intro k m a d S hd hS
  let I := (range (2 ^ m)).filter (fun i => a + d * i ∈ S)
  let T := I.image (fun i => 2 ^ m + i)
  have locate : ∀ x ∈ T, 2 ^ m ≤ x ∧ x < 2 ^ (m + 1) ∧ a + d * (x - 2 ^ m) ∈ S := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    obtain ⟨hi, hs⟩ := mem_filter.mp hi
    rw [pow_succ, Nat.add_sub_cancel_left]
    exact ⟨Nat.le_add_right _ _, by have := mem_range.mp hi; omega, hs⟩
  refine ⟨T, ?_, ?_⟩
  · rintro P hP ⟨b, e, hcard, heq⟩
    by_cases hk : k = 0
    · simp [hk]
    -- On the translated slab, subtraction is exact. Consequently the
    -- affine map sends the whole progression injectively back into S.
    let f (x : ℕ) := a + d * (x - 2 ^ m)
    have hb : 2 ^ m ≤ b := by
      refine (locate b ?_).1
      apply hP
      rw [heq]
      exact ⟨0, by simp [Nat.pos_of_ne_zero hk], by simp⟩
    have hinj : Set.InjOn f P := by
      intro x hx y hy hxy
      have hx' := (locate x (hP hx)).1
      have hy' := (locate y (hP hy)).1
      have : x - 2 ^ m = y - 2 ^ m :=
        Nat.eq_of_mul_eq_mul_left hd (Nat.add_left_cancel hxy)
      omega
    have step (i : ℕ) : f (b + i • e) = f b + i • (d * e) := by
      simp only [f, smul_eq_mul]
      rw [show b + i * e - 2 ^ m = b - 2 ^ m + i * e by omega]
      ring
    apply hS (f '' P)
    · rintro _ ⟨x, hx, rfl⟩
      exact (locate x (hP hx)).2.2
    refine ⟨f b, d * e, ?_, ?_⟩
    · rw [ENat.card_coe_set_eq, hinj.encard_image, ← ENat.card_coe_set_eq]
      exact hcard
    · rw [heq]
      ext x
      constructor
      · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
        exact ⟨i, hi, (step i).symm⟩
      · rintro ⟨i, hi, rfl⟩
        exact ⟨_, ⟨i, hi, rfl⟩, step i⟩
  · have hfilter : T.filter (fun x => 2 ^ m ≤ x ∧ x < 2 ^ (m + 1)) = T :=
      filter_true_of_mem (fun x hx => ⟨(locate x hx).1, (locate x hx).2.1⟩)
    rw [hfilter]
    exact (card_image_of_injective (f := fun i => 2 ^ m + i) I (fun _ _ h => Nat.add_left_cancel h)).symm
