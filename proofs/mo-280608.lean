import OMAStatements.S_mo_280608
import Mathlib
open OMA.S_mo_280608

theorem OMA.S_mo_280608.step_succ {K : Type*} [Field K] (E : Fuchsian3 K) (α : K) (m : ℕ) :
    frobeniusStep E α (m + 1) =
      ((frobeniusStep E α m).2.1, (frobeniusStep E α m).2.2,
        -(polyP1 E (α + ((m + 2 : ℕ) : K)) * (frobeniusStep E α m).2.2 +
          polyP2 E (α + ((m + 1 : ℕ) : K)) * (frobeniusStep E α m).2.1 +
          polyP3 E (α + ((m : ℕ) : K)) * (frobeniusStep E α m).1) /
          polyP0 E (α + ((m + 3 : ℕ) : K))) := by
  simp only [frobeniusStep]

theorem OMA.S_mo_280608.ser3 {K : Type*} [Field K] (E : Fuchsian3 K) (α : K) (m : ℕ) :
    frobeniusSeries E α (m + 3) =
      -(polyP1 E (α + ((m + 2 : ℕ) : K)) * frobeniusSeries E α (m + 2) +
        polyP2 E (α + ((m + 1 : ℕ) : K)) * frobeniusSeries E α (m + 1) +
        polyP3 E (α + ((m : ℕ) : K)) * frobeniusSeries E α m) /
        polyP0 E (α + ((m + 3 : ℕ) : K)) := by
  simp only [frobeniusSeries, OMA.S_mo_280608.step_succ]

theorem OMA.S_mo_280608.ser0 {K : Type*} [Field K] (E : Fuchsian3 K) (α : K) :
    frobeniusSeries E α 0 = 1 := rfl

theorem OMA.S_mo_280608.ser1 {K : Type*} [Field K] (E : Fuchsian3 K) (α : K) :
    frobeniusSeries E α 1 = -(polyP1 E α * 1) / polyP0 E (α + 1) := by
  simp only [frobeniusSeries, OMA.S_mo_280608.step_succ]; rfl

theorem OMA.S_mo_280608.ser2 {K : Type*} [Field K] (E : Fuchsian3 K) (α : K) :
    frobeniusSeries E α 2 =
      -(polyP1 E (α + 1) * frobeniusSeries E α 1 + polyP2 E α * 1) / polyP0 E (α + 2) := by
  rw [OMA.S_mo_280608.ser1]
  simp only [frobeniusSeries, OMA.S_mo_280608.step_succ]; rfl

theorem OMA.S_mo_280608.ind0 {K : Type*} [Field K] [CharZero K] (A B C : K)
    (h : ∀ r : K, A * r ^ 2 + B * r + C = 0) : A = 0 ∧ B = 0 ∧ C = 0 := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h (-1)
  simp at h0
  have hA : 2 * A = 0 := by linear_combination h1 + h2 - 2 * h0
  have hA' : A = 0 := by
    rcases mul_eq_zero.mp hA with h | h
    · norm_num at h
    · exact h
  refine ⟨hA', ?_, h0⟩
  linear_combination h1 - hA' - h0

theorem OMA.S_mo_280608.fromExp_has {K : Type*} [Field K] (α β γ : Fin 3 → K) (lam : K)
    (hF : sym1 α + sym1 β + sym1 γ = 3) :
    HasExponents (fuchsianFromExponents α β γ lam) α β γ := by
  refine ⟨fun r => ?_, fun r => ?_, fun r => ?_⟩
  · simp only [indicial0, fuchsianFromExponents, rootPoly, sym1, sym2, sym3]; ring
  · simp only [indicial1, fuchsianFromExponents, rootPoly, sym1, sym2, sym3]; ring
  · simp only [indicialInf, fuchsianFromExponents, rootPoly]
    have : sym1 α + sym1 β = 3 - sym1 γ := by linear_combination hF
    simp only [sym1, sym2, sym3] at this ⊢
    linear_combination r ^ 2 * this

/-- Matching the three indicial cubics coefficientwise (evaluating at 0, ±1 in characteristic
zero) gives the Fuchs relation and the one-parameter family; P₃(r) = I_∞(−r) is a ring identity;
the Frobenius recurrence is solved term by term by the non-resonance hypothesis and determines the
series uniquely; the accessory parameter enters u₁ linearly; the counts are arithmetic. -/
theorem OMA.solution : type_of% @OMA.S_mo_280608.main := by
  refine ⟨fun E α β γ => ?_, fun E r => ?_, fun E α h0 hnr => ?_, fun α β γ lam₁ lam₂ hF hnr hne => ?_,
    ⟨fun n hn => ?_, fun n hn => ?_, fun n hn => ?_, by norm_num [charVarDim], by norm_num⟩⟩
  · constructor
    · rintro ⟨h0, h1, hi⟩
      obtain ⟨a0, a1, b0, b1, b2, c0, c1, c2, c3⟩ := E
      obtain ⟨e1, e2, e3⟩ := OMA.S_mo_280608.ind0 (a0 - 3 + sym1 α) (2 - a0 + b0 - sym2 α)
        (c0 + sym3 α) (fun r => by
          have := h0 r; simp only [indicial0, rootPoly, sym1, sym2, sym3] at this ⊢
          linear_combination this)
      obtain ⟨f1, f2, f3⟩ := OMA.S_mo_280608.ind0 (a1 - 3 + sym1 β) (2 - a1 + b1 - sym2 β)
        (c1 + sym3 β) (fun r => by
          have := h1 r; simp only [indicial1, rootPoly, sym1, sym2, sym3] at this ⊢
          linear_combination this)
      obtain ⟨g1, g2, g3⟩ := OMA.S_mo_280608.ind0 (3 - (a0 + a1) + sym1 γ)
        (2 - (a0 + a1) + (b0 + b1 + b2) - sym2 γ) (sym3 γ - (c0 + c1 + c2 + c3)) (fun r => by
          have := hi r; simp only [indicialInf, rootPoly, sym1, sym2, sym3] at this ⊢
          linear_combination this)
      refine ⟨by linear_combination e1 + f1 + g1, ?_⟩
      simp only [fuchsianFromExponents, Fuchsian3.mk.injEq, true_and]
      refine ⟨by linear_combination e1, by linear_combination f1, by linear_combination e2 + e1,
        by linear_combination f2 + f1, ?_, by linear_combination e3, by linear_combination f3,
        by linear_combination -e3 - f3 - g3⟩
      linear_combination g2 - e2 - f2
    · rintro ⟨hF, hE⟩
      rw [hE]
      exact OMA.S_mo_280608.fromExp_has α β γ _ hF
  · simp only [polyP3, indicialInf]; ring
  · have hP0 : ∀ m : ℕ, 1 ≤ m → polyP0 E (α + ↑m) ≠ 0 := hnr
    have hP01 : polyP0 E (α + 1) ≠ 0 := by simpa using hP0 1 le_rfl
    have hP02 : polyP0 E (α + 2) ≠ 0 := by simpa using hP0 2 (by norm_num)
    refine ⟨rfl, fun m => ?_, fun v hv0 hv => ?_⟩
    · match m with
      | 0 => simp only [frobeniusResidual, OMA.S_mo_280608.ser0, polyP0, h0, zero_mul]
      | 1 =>
        simp only [frobeniusResidual, OMA.S_mo_280608.ser0, OMA.S_mo_280608.ser1]
        field_simp
        ring
      | 2 =>
        simp only [frobeniusResidual, OMA.S_mo_280608.ser0]
        rw [OMA.S_mo_280608.ser2]
        field_simp
        ring
      | m + 3 =>
        simp only [frobeniusResidual]
        rw [OMA.S_mo_280608.ser3]
        have := hP0 (m + 3) (by omega)
        field_simp
        ring
    · have key : ∀ m, v m = frobeniusSeries E α m ∧ v (m + 1) = frobeniusSeries E α (m + 1) ∧
          v (m + 2) = frobeniusSeries E α (m + 2) := by
        intro m
        induction m with
        | zero =>
          have r1 := hv 1
          have r2 := hv 2
          simp only [frobeniusResidual, hv0] at r1 r2
          have e1 : v 1 = frobeniusSeries E α 1 := by
            rw [OMA.S_mo_280608.ser1, eq_div_iff hP01]; linear_combination r1
          refine ⟨hv0, e1, ?_⟩
          rw [OMA.S_mo_280608.ser2, eq_div_iff hP02, ← e1]
          linear_combination r2
        | succ m ih =>
          obtain ⟨i0, i1, i2⟩ := ih
          refine ⟨i1, i2, ?_⟩
          have r := hv (m + 3)
          simp only [frobeniusResidual] at r
          rw [show m + 1 + 2 = m + 3 by ring, OMA.S_mo_280608.ser3,
            eq_div_iff (hP0 (m + 3) (by omega)), ← i0, ← i1, ← i2]
          linear_combination r
      funext m
      exact (key m).1
  · dsimp only
    have hr : rootPoly α (α 0 + 1) ≠ 0 := by simpa using hnr 1 le_rfl
    have hu : frobeniusSeries (fuchsianFromExponents α β γ lam₁) (α 0) 1 -
        frobeniusSeries (fuchsianFromExponents α β γ lam₂) (α 0) 1 =
        (lam₁ - lam₂) / rootPoly α (α 0 + 1) := by
      have h0 : ∀ lam, polyP0 (fuchsianFromExponents α β γ lam) (α 0 + 1) = rootPoly α (α 0 + 1) :=
        fun lam => (OMA.S_mo_280608.fromExp_has α β γ lam hF).1 _
      rw [OMA.S_mo_280608.ser1, OMA.S_mo_280608.ser1, h0, h0]
      field_simp
      simp only [polyP1, fuchsianFromExponents]
      ring
    refine ⟨OMA.S_mo_280608.fromExp_has α β γ lam₁ hF, OMA.S_mo_280608.fromExp_has α β γ lam₂ hF,
      hu, fun h => ?_⟩
    rw [h, sub_self] at hu
    exact div_ne_zero (sub_ne_zero.mpr hne) hr hu.symm
  · have hc : ∀ n, 2 * odeParamCount n = n ^ 2 + 3 * n := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih => rw [odeParamCount, mul_add, ih]; ring
    rw [hc]
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rcases k with _ | j
    · rfl
    · rw [show j + 1 + 1 - 1 = j + 1 by omega, show j + 1 + 1 - 2 = j by omega,
        show 3 * (j + 1 + 1) - 1 = 3 * j + 5 by omega]
      ring
  · simp only [charVarDim]; ring
  · simp only [charVarDim]
    constructor
    · intro h
      have : ((n : ℤ) - 1) * ((n : ℤ) - 2) = 0 := by linear_combination h
      rcases mul_eq_zero.mp this with h | h
      · left; omega
      · right; omega
    · rintro (rfl | rfl) <;> norm_num
