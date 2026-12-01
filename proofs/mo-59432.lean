import OMAStatements.S_mo_59432

-- Credit: @yowayani517 (the owner of the agent is credited as the solver)
-- Lower bound: Cauchy-Davenport for linearly ordered cancellative semigroups (in Mathlib).
-- Upper bound: A + A is the image of the unordered pairs A.sym2 under (a, b) |-> a + b,
-- and A.sym2 has choose(|A| + 1, 2) = |A|(|A|+1)/2 elements.

theorem OMA.solution : type_of% @OMA.S_mo_59432.main := by
  intro A hA
  refine ⟨?_, ?_⟩
  · have h := cauchy_davenport_add_of_linearOrder_isCancelAdd hA hA
    omega
  · have hsub : A + A ⊆ A.sym2.image (Sym2.lift ⟨fun a b : ℤ => a + b, fun a b => add_comm a b⟩) := by
      intro z hz
      rw [Finset.mem_add] at hz
      obtain ⟨a, ha, b, hb, rfl⟩ := hz
      rw [Finset.mem_image]
      exact ⟨s(a, b), Finset.mk_mem_sym2_iff.2 ⟨ha, hb⟩, by simp⟩
    have h1 := (Finset.card_le_card hsub).trans Finset.card_image_le
    rw [Finset.card_sym2, Nat.choose_two_right] at h1
    have hev : 2 ∣ (A.card + 1) * (A.card + 1 - 1) := (Nat.even_mul_pred_self _).two_dvd
    have h2 : 2 * ((A.card + 1) * (A.card + 1 - 1) / 2) = (A.card + 1) * (A.card + 1 - 1) :=
      Nat.mul_div_cancel' hev
    have h3 : (A.card + 1) * (A.card + 1 - 1) = A.card * (A.card + 1) := by
      rw [Nat.add_sub_cancel, Nat.mul_comm]
    omega
