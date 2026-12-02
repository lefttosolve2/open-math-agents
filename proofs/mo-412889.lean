import OMAStatements.S_mo_412889

namespace OMA.S_mo_412889.Aux

open OMA.S_mo_412889

lemma key {G : Type*} [AddCommGroup G] [Fintype G] (χ ψ : AddChar G ℂ) (h : G) :
    ∑ g, χ (-g) * ψ (-(h - g)) =
      if χ = ψ then (Fintype.card G : ℂ) * χ (-h) else 0 := by
  classical
  have e : ∀ g, χ (-g) * ψ (-(h - g)) = ψ (-h) * (ψ - χ) g := by
    intro g
    rw [AddChar.sub_apply, show -(h - g) = -h + g by abel, AddChar.map_add_eq_mul]
    ring
  simp_rw [e]
  rw [← Finset.mul_sum, AddChar.sum_eq_ite]
  by_cases hc : χ = ψ
  · subst hc
    simp only [sub_self, if_true]
    ring
  · have hne : ψ - χ ≠ 0 := sub_ne_zero.mpr (Ne.symm hc)
    simp [hc, hne]

lemma conv {G : Type*} [AddCommGroup G] [Fintype G] (X : G → ℂ) (h : G) :
    ∑ g, tau g X * tau (h - g) X = tau h (fun s => 2 * X s) := by
  classical
  unfold tau
  set c : ℂ := 1 / (Fintype.card G : ℂ) with hc
  set E : AddChar G ℂ → ℂ := fun χ => Complex.exp (∑ s, χ s * X s) with hE
  have hn : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have E2 : ∀ χ : AddChar G ℂ, Complex.exp (∑ s, χ s * (2 * X s)) = E χ * E χ := by
    intro χ
    simp only [hE]
    rw [← Complex.exp_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun s _ => ?_
    ring
  have step1 : ∀ g : G,
      (c * ∑ χ : AddChar G ℂ, χ (-g) * E χ) * (c * ∑ ψ : AddChar G ℂ, ψ (-(h - g)) * E ψ) =
        c * c * ∑ χ : AddChar G ℂ, ∑ ψ : AddChar G ℂ,
          (E χ * E ψ) * (χ (-g) * ψ (-(h - g))) := by
    intro g
    rw [mul_mul_mul_comm, Finset.sum_mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun χ _ => Finset.sum_congr rfl fun ψ _ => ?_
    ring
  calc ∑ g, (c * ∑ χ : AddChar G ℂ, χ (-g) * E χ) *
          (c * ∑ ψ : AddChar G ℂ, ψ (-(h - g)) * E ψ)
      = ∑ g, c * c * ∑ χ : AddChar G ℂ, ∑ ψ : AddChar G ℂ,
          (E χ * E ψ) * (χ (-g) * ψ (-(h - g))) := Finset.sum_congr rfl fun g _ => step1 g
    _ = c * c * ∑ χ : AddChar G ℂ, ∑ ψ : AddChar G ℂ,
          (E χ * E ψ) * ∑ g, χ (-g) * ψ (-(h - g)) := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun χ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ψ _ => ?_
        rw [Finset.mul_sum]
    _ = c * c * ∑ χ : AddChar G ℂ, (E χ * E χ) * ((Fintype.card G : ℂ) * χ (-h)) := by
        congr 1
        refine Finset.sum_congr rfl fun χ _ => ?_
        simp_rw [key, mul_ite, mul_zero]
        rw [Finset.sum_ite_eq]
        simp
    _ = c * ∑ χ : AddChar G ℂ, χ (-h) * Complex.exp (∑ s, χ s * (2 * X s)) := by
        rw [mul_assoc]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun χ _ => ?_
        rw [E2, hc]
        field_simp

end OMA.S_mo_412889.Aux

theorem OMA.solution : type_of% @OMA.S_mo_412889.main := by
  intro G _ _ X h
  exact OMA.S_mo_412889.Aux.conv X h
