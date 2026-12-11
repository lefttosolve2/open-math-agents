import OMAStatements.S_mo_382439
import Mathlib

-- Problem: mo-382439
-- Upstream: https://mathoverflow.net/questions/382439
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_382439.main := by
  open OMA.S_mo_382439 in
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G H P Pξ _ _ π actG actH _ actH_one actH_mul
    constructor
    · intro f equiv
      refine ⟨?_, ?_, ?_⟩
      · intro p g h
        simp only [inducedAssocMap, equiv, actH_mul]
      · intro p h₁ h₂
        exact (actH_mul (f p) h₁ h₂).symm
      · intro p
        exact actH_one (f p)
    · intro γ balance equiv
      constructor
      · intro p g
        simp only [restrictBaseMap, balance, mul_one]
        simpa only [one_mul] using equiv p 1 (π g)
      · intro p h
        simpa only [inducedAssocMap, restrictBaseMap, one_mul] using (equiv p 1 h).symm
  · intro H P₁ P₂ Pξ _ actH f₁ f₂ φ actH_one
    constructor
    · intro eq p h
      exact congrArg (fun y => actH y h) (eq p)
    · intro eq p
      simpa only [inducedAssocMap, actH_one] using eq p 1
  · intro G H P Pξ _ _ π actG actH f equiv actG_one _ transG freeG actH_one freeH
      transH surjπ nonemptyP
    obtain ⟨base⟩ := nonemptyP
    have surjf : Function.Surjective f := by
      intro y
      obtain ⟨h, hh⟩ := transH (f base) y
      obtain ⟨g, rfl⟩ := surjπ h
      exact ⟨actG base g, (equiv base g).trans hh⟩
    have fiber (p₁ p₂ : P) : f p₁ = f p₂ ↔ ∃ k, π k = 1 ∧ actG p₁ k = p₂ := by
      constructor
      · intro eq
        obtain ⟨k, rfl⟩ := transG p₁ p₂
        refine ⟨k, freeH (f p₁) (f p₁) (π k) 1 ?_ rfl, rfl⟩
        rw [← equiv, actH_one, eq]
      · rintro ⟨k, hk, rfl⟩
        rw [equiv, hk, actH_one]
    refine ⟨surjf, fiber, ?_⟩
    intro ε hε ker y
    obtain ⟨p₀, rfl⟩ := surjf y
    refine ⟨p₀, rfl, ?_, ?_⟩
    · intro eq
      exact hε (freeG p₀ ε 1 (eq.trans (actG_one p₀).symm))
    · intro p
      constructor
      · intro eq
        obtain ⟨k, hk, rfl⟩ := (fiber p₀ p).mp eq.symm
        rcases (ker k).mp hk with rfl | rfl
        · exact Or.inl (actG_one p₀)
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · rfl
        · rw [equiv, (ker ε).mpr (Or.inr rfl), actH_one]
  · intro I G H _ _ π g gTilde π_mul π_inv cocycle lifts
    have inKer (α β γ : I) : π (cechObstruction gTilde α β γ) = 1 := by
      simp only [cechObstruction, π_mul, π_inv, lifts, cocycle, mul_inv_cancel]
    have reduce (α β γ : I) :
        cechObstruction gTilde α β γ * gTilde α γ = gTilde α β * gTilde β γ := by
      simp [cechObstruction, mul_assoc]
    refine ⟨inKer, ?_, ?_, ?_⟩
    · intro central α β γ δ
      refine mul_right_cancel (show _ * gTilde α δ = _ * gTilde α δ from ?_)
      calc
        _ = cechObstruction gTilde β γ δ * (gTilde α β * gTilde β δ) := by
          rw [mul_assoc, reduce]
        _ = gTilde α β * (cechObstruction gTilde β γ δ * gTilde β δ) := by
          rw [← mul_assoc, central _ _ (inKer β γ δ), mul_assoc]
        _ = gTilde α β * (gTilde β γ * gTilde γ δ) := by rw [reduce]
        _ = cechObstruction gTilde α β γ * cechObstruction gTilde α γ δ *
            gTilde α δ := by
          rw [mul_assoc, reduce α γ δ,
            ← mul_assoc (cechObstruction gTilde α β γ), reduce α β γ, mul_assoc]
    · intro central lam lamKer α β γ
      have invKer : π ((lam α γ)⁻¹) = 1 := by rw [π_inv, lamKer, inv_one]
      calc
        _ = lam α β * (gTilde α β * lam β γ) *
            (gTilde β γ * (gTilde α γ)⁻¹) * (lam α γ)⁻¹ := by
          unfold cechObstruction
          group
        _ = lam α β * lam β γ *
            (cechObstruction gTilde α β γ * (lam α γ)⁻¹) := by
          rw [← central (lam β γ) (gTilde α β) (lamKer β γ)]
          unfold cechObstruction
          group
        _ = _ := by
          rw [← central _ _ invKer, ← mul_assoc]
    · constructor
      · intro vanish α β γ
        simpa only [vanish, one_mul] using (reduce α β γ).symm
      · intro eq α β γ
        simp only [cechObstruction, eq, mul_inv_cancel]
