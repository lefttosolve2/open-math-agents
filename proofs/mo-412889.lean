import OMAStatements.S_mo_412889

-- Problem: Similarity in Navier-Stokes equation and convolution in finite abelian groups?
-- Upstream: formal-conjectures statements/mo-412889.lean:0 (declaration OMA.S_mo_412889.main)
-- Credit: @Value-DD (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.S_mo_412889

lemma key_orth {G : Type*} [AddCommGroup G] [Fintype G] (χ ψ : AddChar G ℂ) :
    ∑ g, χ (-g) * ψ g = if ψ = χ then (Fintype.card G : ℂ) else 0 := by
  classical
  have h1 : ∑ g, χ (-g) * ψ g = ∑ g, (ψ - χ) g := by
    apply Finset.sum_congr rfl
    intro g _
    rw [AddChar.sub_apply, mul_comm]
  rw [h1]
  by_cases hψ : ψ = χ
  · rw [if_pos hψ, hψ, sub_self]
    simp
  · rw [if_neg hψ]
    rw [AddChar.sum_eq_zero_iff_ne_zero]
    exact sub_ne_zero.2 hψ

theorem main_proof :
    ∀ {G : Type*} [AddCommGroup G] [Fintype G] (X : G → ℂ) (h : G),
      ∑ g, tau g X * tau (h - g) X = tau h (fun s => 2 * X s) := by
  intro G _ _ X h
  classical
  set n : ℂ := (Fintype.card G : ℂ) with hn_def
  have hn : n ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  set E : AddChar G ℂ → ℂ := fun χ => Complex.exp (∑ s, χ s * X s) with hE
  have hE2 : ∀ χ : AddChar G ℂ, Complex.exp (∑ s, χ s * (2 * X s)) = E χ * E χ := by
    intro χ
    simp only [hE]
    rw [← Complex.exp_add, ← Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro s _
    ring
  have hpsi : ∀ (ψ : AddChar G ℂ) (g : G), ψ (-(h - g)) = ψ (-h) * ψ g := by
    intro ψ g
    rw [neg_sub, sub_eq_add_neg, AddChar.map_add_eq_mul, mul_comm]
  unfold tau
  calc ∑ g, (1 / n * ∑ χ : AddChar G ℂ, χ (-g) * E χ) *
          (1 / n * ∑ ψ : AddChar G ℂ, ψ (-(h - g)) * E ψ)
      = (1 / n) ^ 2 * ∑ χ : AddChar G ℂ, ∑ ψ : AddChar G ℂ,
          (E χ * E ψ * ψ (-h)) * ∑ g, χ (-g) * ψ g := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        conv_lhs => rw [Finset.sum_comm]
        conv_rhs => rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro χ _
        conv_lhs => rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro ψ _
        apply Finset.sum_congr rfl
        intro g _
        rw [hpsi]
        ring
    _ = (1 / n) ^ 2 * ∑ χ : AddChar G ℂ, (E χ * E χ * χ (-h)) * n := by
        congr 1
        apply Finset.sum_congr rfl
        intro χ _
        rw [Finset.sum_eq_single χ]
        · rw [key_orth, if_pos rfl]
        · intro ψ _ hψ
          rw [key_orth, if_neg hψ, mul_zero]
        · intro hχ
          exact absurd (Finset.mem_univ χ) hχ
    _ = 1 / n * ∑ χ : AddChar G ℂ, χ (-h) * Complex.exp (∑ s, χ s * (2 * X s)) := by
        simp only [hE2]
        rw [Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro χ _
        field_simp


end OMA.S_mo_412889

theorem OMA.solution : type_of% @OMA.S_mo_412889.main :=
  OMA.S_mo_412889.main_proof
