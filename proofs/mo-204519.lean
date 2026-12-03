import OMAStatements.S_mo_204519
import Mathlib

/-!
Write the Walsh coefficient as the full character sum minus twice the sum over the support T.
The full sum is 2^n at 0 and vanishes at every nonzero frequency (translate by a basis vector
on which the frequency is nonzero: every sign flips). This gives (1) and (2). For (3), a
pigeonhole argument on the at most s - 1 differences x - x0 (x in T) gives a nonzero frequency
on which the dot product is constant over T, so all signs on T agree and the bound is attained.
-/

theorem OMA.solution : type_of% @OMA.S_mo_204519.main := by
  intro n f
  dsimp only
  set T := Finset.univ.filter fun x => f x = true with hTdef
  have hI : ∀ γ, OMA.S_mo_204519.walsh f γ =
      (∑ x, OMA.S_mo_204519.sign (OMA.S_mo_204519.dot x γ))
        - 2 * ∑ x ∈ T, OMA.S_mo_204519.sign (OMA.S_mo_204519.dot x γ) := by
    intro γ
    rw [hTdef, Finset.sum_filter, Finset.mul_sum, ← Finset.sum_sub_distrib]
    unfold OMA.S_mo_204519.walsh
    apply Finset.sum_congr rfl
    intro x _
    cases f x <;> simp
    ring
  have hS : ∀ b : ZMod 2, OMA.S_mo_204519.sign (b + 1) = - OMA.S_mo_204519.sign b := by
    decide
  have habs : ∀ b : ZMod 2, |OMA.S_mo_204519.sign b| = 1 := by
    intro b
    unfold OMA.S_mo_204519.sign
    split_ifs <;> simp
  have hO : ∀ γ : Fin n → ZMod 2, γ ≠ 0 →
      ∑ x, OMA.S_mo_204519.sign (OMA.S_mo_204519.dot x γ) = 0 := by
    intro γ hγ
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hγ
    have h01 : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
    have hγi : γ i = 1 := h01 _ hi
    have hdot : ∀ x, OMA.S_mo_204519.dot (x + Pi.single i 1) γ = OMA.S_mo_204519.dot x γ + 1 := by
      intro x
      simp [OMA.S_mo_204519.dot, add_mul, Finset.sum_add_distrib, Pi.single_apply, hγi]
    have h1 := Equiv.sum_comp (Equiv.addRight (Pi.single i (1 : ZMod 2)))
      (fun x => OMA.S_mo_204519.sign (OMA.S_mo_204519.dot x γ))
    simp only [Equiv.coe_addRight, hdot, hS, Finset.sum_neg_distrib] at h1
    linarith
  have hbound : ∀ γ, |∑ x ∈ T, OMA.S_mo_204519.sign (OMA.S_mo_204519.dot x γ)| ≤ (T.card : ℤ) := by
    intro γ
    calc |∑ x ∈ T, OMA.S_mo_204519.sign (OMA.S_mo_204519.dot x γ)|
        ≤ ∑ x ∈ T, |OMA.S_mo_204519.sign (OMA.S_mo_204519.dot x γ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = T.card := by simp [habs]
  have h2 : ∀ γ : Fin n → ZMod 2, γ ≠ 0 → |OMA.S_mo_204519.walsh f γ| ≤ 2 * (T.card : ℤ) := by
    intro γ hγ
    rw [hI γ, hO γ hγ, zero_sub, abs_neg, abs_mul, abs_two]
    linarith [hbound γ]
  refine ⟨?_, h2, ?_⟩
  · rw [hI 0]
    simp [OMA.S_mo_204519.dot, OMA.S_mo_204519.sign]
  · intro hn hs
    rcases T.eq_empty_or_nonempty with hT0 | ⟨x₀, hx₀⟩
    · refine ⟨Pi.single ⟨0, hn⟩ 1, ?_, ?_⟩
      · intro h
        have := congrFun h ⟨0, hn⟩
        simp at this
      · have := h2 (Pi.single ⟨0, hn⟩ 1) (by
          intro h
          have := congrFun h ⟨0, hn⟩
          simp at this)
        rw [hT0] at this ⊢
        simp only [Finset.card_empty, Nat.cast_zero, mul_zero] at this ⊢
        linarith [abs_nonneg (OMA.S_mo_204519.walsh f (Pi.single ⟨0, hn⟩ 1))]
    · have hcard : Fintype.card ({x // x ∈ T.erase x₀} → ZMod 2)
          < Fintype.card (Fin n → ZMod 2) := by
        have hpos : 0 < T.card := Finset.card_pos.mpr ⟨x₀, hx₀⟩
        have hlt : (T.erase x₀).card < n := by
          rw [Finset.card_erase_of_mem hx₀]
          omega
        simp only [Fintype.card_fun, Fintype.card_coe, ZMod.card, Fintype.card_fin]
        exact Nat.pow_lt_pow_right (by norm_num) hlt
      obtain ⟨γ₁, γ₂, hne, hF⟩ := Fintype.exists_ne_map_eq_of_card_lt
        (fun γ : Fin n → ZMod 2 => fun x : {x // x ∈ T.erase x₀} =>
          OMA.S_mo_204519.dot x.1 γ - OMA.S_mo_204519.dot x₀ γ) hcard
      have hlin : ∀ x, OMA.S_mo_204519.dot x (γ₁ - γ₂)
          = OMA.S_mo_204519.dot x γ₁ - OMA.S_mo_204519.dot x γ₂ := by
        intro x
        simp [OMA.S_mo_204519.dot, mul_sub, Finset.sum_sub_distrib]
      have hconst : ∀ x ∈ T, OMA.S_mo_204519.dot x (γ₁ - γ₂) = OMA.S_mo_204519.dot x₀ (γ₁ - γ₂) := by
        intro x hx
        by_cases hxx : x = x₀
        · rw [hxx]
        · have := congrFun hF ⟨x, Finset.mem_erase.mpr ⟨hxx, hx⟩⟩
          simp only at this
          rw [hlin, hlin]
          linear_combination this
      refine ⟨γ₁ - γ₂, sub_ne_zero.mpr hne, ?_⟩
      have hsum : ∑ x ∈ T, OMA.S_mo_204519.sign (OMA.S_mo_204519.dot x (γ₁ - γ₂))
          = T.card * OMA.S_mo_204519.sign (OMA.S_mo_204519.dot x₀ (γ₁ - γ₂)) := by
        rw [Finset.sum_congr rfl (fun x hx => by rw [hconst x hx]), Finset.sum_const, nsmul_eq_mul]
      rw [hI, hO _ (sub_ne_zero.mpr hne), hsum, zero_sub, abs_neg, abs_mul, abs_mul, habs,
        abs_two, Nat.abs_cast, mul_one]
