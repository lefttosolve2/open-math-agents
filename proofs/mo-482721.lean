import OMAStatements.S_mo_482721

namespace OMA.P_mo_482721

open OMA.S_mo_482721
open scoped BigOperators

private def shape : List ℕ := [2, 1, 1, 0]

private abbrev F := Filling 4 shape

private def b₁ : List ℕ := [0, 2, 1, 1]
private def b₂ : List ℕ := [1, 0, 2, 1]
private def regular : List ℕ := [1, 1, 1, 1]

private def T₁ : F := ![0, 1, 2, 3]
private def T₂ : F := ![0, 2, 1, 3]
private def T₃ : F := ![0, 3, 1, 2]

private def A₁ : F := ![1, 1, 2, 3]
private def A₂ : F := ![0, 2, 2, 3]

private def relevantCoefficients (b : List ℕ) (T : F) : ℤ × ℤ × ℤ :=
  (hallCoeff (weight T) b 0, hallCoeff (weight T) regular 0, hallCoeff (weight T) regular 1)

private def expected (A T U : F) : ℤ × ℤ × ℤ :=
  if U = A then (1, 1, -1) else if U = T then (0, 1, 0) else (0, 0, 0)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
private theorem coefficients₁ :
    ∀ U : F, U ∈ selected 4 shape b₁ → relevantCoefficients b₁ U = expected A₁ T₁ U := by
  decide

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
private theorem coefficients₂ :
    ∀ U : F, U ∈ selected 4 shape b₂ → relevantCoefficients b₂ U = expected A₂ T₂ U := by
  decide

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
private theorem unique_charge_one :
    ∀ U : F, semistandard U = true → weight U = regular → charge U = 1 → U = T₃ := by
  decide

private theorem selected_semistandard {b : List ℕ} {U : F} (hU : U ∈ selected 4 shape b) :
    semistandard U = true := by
  exact (Bool.and_eq_true_iff.mp (Finset.mem_filter.mp hU).2).1

/-- The leading coefficient forces the shift of the extremal tableau to vanish.
The coefficient of the squarefree monomial in degree one then forces the shift
of the only selected standard tableau to be one. -/
private theorem forced_charge (b : List ℕ) (A T : F) (hAT : A ≠ T)
    (hA : A ∈ selected 4 shape b) (hT : T ∈ selected 4 shape b)
    (hlead : keyCoeff b b = 1)
    (hcoef : ∀ U : F, U ∈ selected 4 shape b → relevantCoefficients b U = expected A T U)
    (c : F → ℕ)
    (hexp : ∀ x k, (∑ U ∈ selected 4 shape b, shiftedCoeff (weight U) x k (c U)) =
      (if k = 0 then keyCoeff b x else 0)) :
    c T = 1 := by
  classical
  let S := selected 4 shape b
  have hAU : relevantCoefficients b A = (1, 1, -1) := by
    simpa [expected] using hcoef A hA
  have hTU : relevantCoefficients b T = (0, 1, 0) := by
    simpa [expected, hAT.symm] using hcoef T hT
  have hAU₀ : hallCoeff (weight A) b 0 = 1 := congrArg Prod.fst hAU
  have hAU₁ : hallCoeff (weight A) regular 1 = -1 := congrArg (fun X => X.2.2) hAU
  have hTU₀ : hallCoeff (weight T) regular 0 = 1 := congrArg (fun X => X.2.1) hTU
  have hTU₁ : hallCoeff (weight T) regular 1 = 0 := congrArg (fun X => X.2.2) hTU
  have hsum := hexp b 0
  simp only [ite_true, hlead] at hsum
  have hvanish (U : F) (hU : U ∈ selected 4 shape b) (hUA : U ≠ A) :
      shiftedCoeff (weight U) b 0 (c U) = 0 := by
    have Hz : hallCoeff (weight U) b 0 = 0 := by
      have H := congrArg Prod.fst (hcoef U hU)
      by_cases hUT : U = T <;> simpa [expected, relevantCoefficients, hUA, hUT, hAT.symm] using H
    by_cases hc : c U = 0
    · simp [shiftedCoeff, hc, Hz]
    · simp [shiftedCoeff, hc]
  rw [Finset.sum_eq_single_of_mem A hA hvanish] at hsum
  have hAc : c A = 0 := by
    by_contra h
    simp [shiftedCoeff, h] at hsum
  have hsum₂ := hexp regular 1
  change (∑ U ∈ S, _) = _ at hsum₂
  have hsubset : ({A, T} : Finset F) ⊆ S := by
    intro U hU
    rcases Finset.mem_insert.mp hU with h | h
    · simpa [h] using hA
    · rw [Finset.mem_singleton] at h
      simpa [h] using hT
  have hs := Finset.sum_subset hsubset (f := fun U => shiftedCoeff (weight U) regular 1 (c U))
    (by
      intro U hU hn
      have hUA : U ≠ A := fun h => hn (by simp [h])
      have hUT : U ≠ T := fun h => hn (by simp [h])
      have hzz : relevantCoefficients b U = (0, 0, 0) := by
        simpa [expected, hUA, hUT] using hcoef U hU
      have hU₀ : hallCoeff (weight U) regular 0 = 0 := congrArg (fun X => X.2.1) hzz
      have hU₁ : hallCoeff (weight U) regular 1 = 0 := congrArg (fun X => X.2.2) hzz
      by_cases hc : c U ≤ 1
      · have hh : c U = 0 ∨ c U = 1 := by omega
        rcases hh with hh | hh <;> simp [shiftedCoeff, hh, hU₀, hU₁]
      · simp [shiftedCoeff, hc])
  rw [← hs, Finset.sum_insert (by simpa using hAT), Finset.sum_singleton] at hsum₂
  have ha : shiftedCoeff (weight A) regular 1 (c A) = -1 := by
    simp [shiftedCoeff, hAc, hAU₁]
  have ht : shiftedCoeff (weight T) regular 1 (c T) = 1 := by
    rw [ha] at hsum₂
    norm_num at hsum₂
    linarith
  by_contra hc
  by_cases hc₀ : c T ≤ 1
  · have hcz : c T = 0 := by omega
    simp [shiftedCoeff, hcz, hTU₁] at ht
  · simp [shiftedCoeff, hc₀] at ht

end OMA.P_mo_482721

open OMA.S_mo_482721 OMA.P_mo_482721 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_482721.main) := by
  intro h
  obtain ⟨Γ, hSem, hW, hExpansion⟩ := h 4 shape (by decide) (by decide)
  have hT₁ : T₁ ∈ selected 4 shape b₁ := by decide
  have hT₂ : T₂ ∈ selected 4 shape b₂ := by decide
  have h₁ := forced_charge b₁ A₁ T₁ (by decide) (by decide) hT₁ (by decide)
    coefficients₁ (fun U => charge (Γ U)) (fun x k => hExpansion b₁ x k (by decide))
  have h₂ := forced_charge b₂ A₂ T₂ (by decide) (by decide) hT₂ (by decide)
    coefficients₂ (fun U => charge (Γ U)) (fun x k => hExpansion b₂ x k (by decide))
  have hs₁ := selected_semistandard hT₁
  have hs₂ := selected_semistandard hT₂
  have hg₁ : Γ T₁ = T₃ := unique_charge_one _ ((hSem T₁).trans hs₁)
    ((hW T₁ hs₁).trans (by decide)) h₁
  have hg₂ : Γ T₂ = T₃ := unique_charge_one _ ((hSem T₂).trans hs₂)
    ((hW T₂ hs₂).trans (by decide)) h₂
  exact (by decide : T₁ ≠ T₂) (Γ.injective (hg₁.trans hg₂.symm))
