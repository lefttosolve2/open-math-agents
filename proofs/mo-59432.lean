import OMAStatements.S_mo_59432
import Mathlib

open scoped Pointwise in
theorem OMA.solution : type_of% @OMA.S_mo_59432.main := by
  intro A hA
  classical
  refine ⟨?_, ?_⟩
  · have := cauchy_davenport_add_of_linearOrder_isCancelAdd hA hA
    omega
  · have hsub : A + A ⊆ A.sym2.image (Sym2.lift ⟨fun a b : ℤ => a + b, fun a b => add_comm a b⟩) := by
      intro x hx
      obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hx
      exact Finset.mem_image.mpr ⟨s(a, b), Finset.mk_mem_sym2_iff.mpr ⟨ha, hb⟩, by simp⟩
    have h1 := (Finset.card_le_card hsub).trans Finset.card_image_le
    rw [Finset.card_sym2] at h1
    have h2 : 2 * (A.card + 1).choose 2 = (A.card + 1) * A.card := by
      rw [Nat.choose_two_right, Nat.add_sub_cancel]
      have hd : 2 ∣ (A.card + 1) * A.card := by
        rw [mul_comm]; exact (Nat.even_mul_succ_self A.card).two_dvd
      exact Nat.mul_div_cancel' hd
    calc 2 * (A + A).card ≤ 2 * (A.card + 1).choose 2 := by omega
      _ = (A.card + 1) * A.card := h2
      _ = A.card * (A.card + 1) := by ring
