import OMAReductions.R_Green16_zhao_question_R1

-- Reduction Green16.zhao_question.R1.H2.R1 of step Green16.zhao_question.R1.H2
-- Credit: @para1lel

/-! Split off the seven indices reached by maximal insertion. For the remaining indices,
construct Sidon sets whose signed difference sets avoid nonconstant weighted averages.
These are three-variable constraints on the differences. -/

namespace OMA.R_Green16_zhao_question_R1_H2_R1

open Green16 Filter Finset

/-- A maximal solution-free subset yields these first seven accuracy indices. -/
def H1 : Prop := ∀ j : ℕ, j ≤ 6 → ∀ᶠ N : ℕ in atTop,
  1 ≤ g N ∧ N^(j+1) ≤ g N^(3*(j+1))*N^3

/-- Construct sufficiently large Sidon sets whose signed differences have no
nonconstant solution to `u + 2*v = 3*w`. -/
def H2 : Prop := ∀ j : ℕ, 7 ≤ j → ∀ᶠ N : ℕ in atTop,
  ∃ A : Finset ℕ, A ⊆ Icc 1 N ∧ A.Nonempty ∧ N^(j+1) ≤ A.card^(3*(j+1))*N^3 ∧
    (∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, ∀ t ∈ A, x+y=z+t →
      (x=z ∧ y=t) ∨ (x=t ∧ y=z)) ∧
    (let D : Set ℤ := {d | ∃ x ∈ A, ∃ y ∈ A, d = (x:ℤ)-y}
     ∀ u ∈ D, ∀ v ∈ D, ∀ w ∈ D, u+2*v=3*w → u=v ∧ v=w)

theorem main : H1 → H2 → OMA.R_Green16_zhao_question_R1.H2 := by
  intro h1 h2 j
  apply eventually_atTop.1
  by_cases hj : j ≤ 6
  · exact h1 j hj
  filter_upwards [h2 j (by omega)] with N hN
  obtain ⟨A,hA,hne,hsize,hs,hd⟩ := hN
  have hf : ZhaoSolutionFree A := by
    intro x hx y hy z hz X hX Y hY Z hZ he
    obtain ⟨hL,hR⟩ := hd _ ⟨X,hX,x,hx,rfl⟩ _ ⟨Y,hY,y,hy,rfl⟩ _ ⟨z,hz,Z,hZ,rfl⟩ (by omega)
    by_cases eq₀ : x = X
    · have e₁ : y = Y := by omega
      have e₂ : z = Z := by omega
      subst X; subst Y; subst Z; exact fun _ => rfl
    obtain e | e := hs X hX y hy x hx Y hY (by omega)
    · exact (eq₀ e.1.symm).elim
    obtain f | f := hs X hX Z hZ x hx z hz (by omega)
    · exact (eq₀ f.1.symm).elim
    obtain ⟨rfl,rfl⟩ := e
    obtain ⟨rfl,rfl⟩ := f
    intro a
    split_ifs <;> omega
  have hc : A.card ≤ g N := le_csSup
    (s := {k : ℕ | ∃ S : Finset ℕ, S ⊆ Icc 1 N ∧ ZhaoSolutionFree S ∧ S.card = k})
    ⟨(Icc 1 N).card,by rintro _ ⟨S,hS,_,rfl⟩; exact card_le_card hS⟩ ⟨A,hA,hf,rfl⟩
  exact ⟨(card_pos.mpr hne).trans_le hc,hsize.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hc _))⟩

end OMA.R_Green16_zhao_question_R1_H2_R1
