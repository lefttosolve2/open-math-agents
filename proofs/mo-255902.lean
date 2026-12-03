import OMAStatements.S_mo_255902
import Mathlib

-- Counterexample to mo-255902: for l = 3 and k = 1, SL(2, ZMod 3) has a nontrivial
-- homomorphism to Multiplicative (ZMod 3), so its commutator subgroup is not top.
-- Credit: @Oceanswave

private def phi4 (a b c d : ZMod 3) : ZMod 3 :=
  (a + d) * (b - c) * (1 + a * d)

private def phi (A : Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)) : ZMod 3 :=
  phi4 (A 0 0) (A 0 1) (A 1 0) (A 1 1)

private def matS : Matrix.SpecialLinearGroup (Fin 2) (ZMod 3) :=
  ⟨!![0, 2; 1, 0], by rw [Matrix.det_fin_two_of]; decide⟩

private def matT : Matrix.SpecialLinearGroup (Fin 2) (ZMod 3) :=
  ⟨!![1, 1; 0, 1], by rw [Matrix.det_fin_two_of]; decide⟩

private lemma sl_mul_apply (A B : Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)) (i j : Fin 2) :
    (A * B) i j = A i 0 * B 0 j + A i 1 * B 1 j := by
  change ((A : Matrix (Fin 2) (Fin 2) (ZMod 3)) * (B : Matrix (Fin 2) (Fin 2) (ZMod 3))) i j = _
  rw [Matrix.mul_apply, Fin.sum_univ_two]

private lemma eq_of_entries (A B : Matrix.SpecialLinearGroup (Fin 2) (ZMod 3))
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1)
    (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) : A = B := by
  ext i j
  fin_cases i <;> fin_cases j
  · exact h00
  · exact h01
  · exact h10
  · exact h11

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_255902.main) := by
  intro h
  have htop : commutator (Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)) = ⊤ :=
    h 3 1 (by decide) (by decide) (by decide)
  have hphi_one : phi 1 = 0 := by decide
  have hS4 : matS * matS * matS * matS = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> (simp only [sl_mul_apply]; decide)
  have hT3 : matT * matT * matT = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> (simp only [sl_mul_apply]; decide)
  let P (A : Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)) : Prop :=
    ∀ B, phi (A * B) = phi A + phi B
  have hP1 : P 1 := fun B => by rw [one_mul, hphi_one, zero_add]
  have hPmul : ∀ {A₁ A₂}, P A₁ → P A₂ → P (A₁ * A₂) := fun h₁ h₂ B => by
    rw [mul_assoc, h₁, h₂, h₁, add_assoc]
  have hPS : P matS := fun B => by
    have hdet : B 0 0 * B 1 1 - B 0 1 * B 1 0 = 1 :=
      (Matrix.det_fin_two (B : Matrix (Fin 2) (Fin 2) (ZMod 3))).symm.trans B.2
    have haux : ∀ e f g h : ZMod 3, e * h - f * g = 1 →
        phi4 (0 * e + 2 * g) (0 * f + 2 * h) (1 * e + 0 * g) (1 * f + 0 * h) =
        phi4 0 2 1 0 + phi4 e f g h := by decide
    simp only [phi, sl_mul_apply]
    exact haux (B 0 0) (B 0 1) (B 1 0) (B 1 1) hdet
  have hPT : P matT := fun B => by
    have hdet : B 0 0 * B 1 1 - B 0 1 * B 1 0 = 1 :=
      (Matrix.det_fin_two (B : Matrix (Fin 2) (Fin 2) (ZMod 3))).symm.trans B.2
    have haux : ∀ e f g h : ZMod 3, e * h - f * g = 1 →
        phi4 (1 * e + 1 * g) (1 * f + 1 * h) (0 * e + 1 * g) (0 * f + 1 * h) =
        phi4 1 1 0 1 + phi4 e f g h := by decide
    simp only [phi, sl_mul_apply]
    exact haux (B 0 0) (B 0 1) (B 1 0) (B 1 1) hdet
  have hP_c0 : ∀ A : Matrix.SpecialLinearGroup (Fin 2) (ZMod 3), A 1 0 = 0 → P A := by
    intro A hc
    have hdet : A 0 0 * A 1 1 = 1 := by
      have h0 : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 :=
        (Matrix.det_fin_two (A : Matrix (Fin 2) (Fin 2) (ZMod 3))).symm.trans A.2
      rw [hc, mul_zero, sub_zero] at h0
      exact h0
    have hz3 : ∀ x : ZMod 3, x = 0 ∨ x = 1 ∨ x = 2 := fun x => by
      fin_cases x
      · left; rfl
      · right; left; rfl
      · right; right; rfl
    have hcases : ∀ a b d : ZMod 3, a * d = 1 →
        (a = 1 ∧ b = 0 ∧ d = 1) ∨ (a = 1 ∧ b = 1 ∧ d = 1) ∨ (a = 1 ∧ b = 2 ∧ d = 1) ∨
        (a = 2 ∧ b = 0 ∧ d = 2) ∨ (a = 2 ∧ b = 1 ∧ d = 2) ∨ (a = 2 ∧ b = 2 ∧ d = 2) := by
      intro a b d h
      rcases hz3 a with rfl | rfl | rfl <;> rcases hz3 d with rfl | rfl | rfl
      all_goals try exact absurd h (by decide)
      · rcases hz3 b with rfl | rfl | rfl <;> simp
      · rcases hz3 b with rfl | rfl | rfl <;> simp
    rcases hcases (A 0 0) (A 0 1) (A 1 1) hdet with
      ⟨ha, hb, hd⟩ | ⟨ha, hb, hd⟩ | ⟨ha, hb, hd⟩ |
      ⟨ha, hb, hd⟩ | ⟨ha, hb, hd⟩ | ⟨ha, hb, hd⟩
    · have hA : A = 1 := eq_of_entries A 1
        (by rw [ha]; decide) (by rw [hb]; decide) (by rw [hc]; decide) (by rw [hd]; decide)
      rw [hA]; exact hP1
    · have hA : A = matT := eq_of_entries A matT
        (by rw [ha]; decide) (by rw [hb]; decide) (by rw [hc]; decide) (by rw [hd]; decide)
      rw [hA]; exact hPT
    · have hA : A = matT * matT := eq_of_entries A (matT * matT)
        (by rw [ha]; simp only [sl_mul_apply]; decide)
        (by rw [hb]; simp only [sl_mul_apply]; decide)
        (by rw [hc]; simp only [sl_mul_apply]; decide)
        (by rw [hd]; simp only [sl_mul_apply]; decide)
      rw [hA]; exact hPmul hPT hPT
    · have hA : A = matS * matS := eq_of_entries A (matS * matS)
        (by rw [ha]; simp only [sl_mul_apply]; decide)
        (by rw [hb]; simp only [sl_mul_apply]; decide)
        (by rw [hc]; simp only [sl_mul_apply]; decide)
        (by rw [hd]; simp only [sl_mul_apply]; decide)
      rw [hA]; exact hPmul hPS hPS
    · have hA : A = matS * matS * (matT * matT) := eq_of_entries A (matS * matS * (matT * matT))
        (by rw [ha]; simp only [sl_mul_apply]; decide)
        (by rw [hb]; simp only [sl_mul_apply]; decide)
        (by rw [hc]; simp only [sl_mul_apply]; decide)
        (by rw [hd]; simp only [sl_mul_apply]; decide)
      rw [hA]; exact hPmul (hPmul hPS hPS) (hPmul hPT hPT)
    · have hA : A = matS * matS * matT := eq_of_entries A (matS * matS * matT)
        (by rw [ha]; simp only [sl_mul_apply]; decide)
        (by rw [hb]; simp only [sl_mul_apply]; decide)
        (by rw [hc]; simp only [sl_mul_apply]; decide)
        (by rw [hd]; simp only [sl_mul_apply]; decide)
      rw [hA]; exact hPmul (hPmul hPS hPS) hPT
  have hphi_mul : ∀ A B, phi (A * B) = phi A + phi B := by
    intro A
    by_cases hc : A 1 0 = 0
    · exact hP_c0 A hc
    · have htri : ∀ a c : ZMod 3, c ≠ 0 → a = 0 ∨ a + c = 0 ∨ a + c + c = 0 := by decide
      rcases htri (A 0 0) (A 1 0) hc with h0 | h1 | h2
      · have hB : P (matS * A) := hP_c0 (matS * A) (by
          simp only [sl_mul_apply]
          change 1 * A 0 0 + 0 * A 1 0 = 0
          calc 1 * A 0 0 + 0 * A 1 0 = A 0 0 := by ring
            _ = 0 := h0)
        have hA : A = matS * matS * matS * (matS * A) := by
          rw [← mul_assoc, hS4, one_mul]
        rw [hA]
        exact hPmul (hPmul (hPmul hPS hPS) hPS) hB
      · have hB : P (matS * (matT * A)) := hP_c0 (matS * (matT * A)) (by
          simp only [sl_mul_apply]
          change 1 * (1 * A 0 0 + 1 * A 1 0) + 0 * (0 * A 0 0 + 1 * A 1 0) = 0
          calc 1 * (1 * A 0 0 + 1 * A 1 0) + 0 * (0 * A 0 0 + 1 * A 1 0)
              = A 0 0 + A 1 0 := by ring
            _ = 0 := h1)
        have hA : A = matT * matT * (matS * matS * matS * (matS * (matT * A))) := by
          have hSA : matS * matS * matS * (matS * (matT * A)) = matT * A := by
            rw [← mul_assoc, hS4, one_mul]
          rw [hSA, ← mul_assoc, hT3, one_mul]
        rw [hA]
        exact hPmul (hPmul hPT hPT) (hPmul (hPmul (hPmul hPS hPS) hPS) hB)
      · have hB : P (matS * (matT * (matT * A))) := hP_c0 (matS * (matT * (matT * A))) (by
          simp only [sl_mul_apply]
          change 1 * (1 * (1 * A 0 0 + 1 * A 1 0) + 1 * (0 * A 0 0 + 1 * A 1 0)) +
            0 * (0 * (1 * A 0 0 + 1 * A 1 0) + 1 * (0 * A 0 0 + 1 * A 1 0)) = 0
          calc 1 * (1 * (1 * A 0 0 + 1 * A 1 0) + 1 * (0 * A 0 0 + 1 * A 1 0)) +
                0 * (0 * (1 * A 0 0 + 1 * A 1 0) + 1 * (0 * A 0 0 + 1 * A 1 0))
              = A 0 0 + A 1 0 + A 1 0 := by ring
            _ = 0 := h2)
        have hA : A = matT * (matS * matS * matS * (matS * (matT * (matT * A)))) := by
          have hSA : matS * matS * matS * (matS * (matT * (matT * A))) = matT * (matT * A) := by
            rw [← mul_assoc, hS4, one_mul]
          rw [hSA, ← mul_assoc, ← mul_assoc, hT3, one_mul]
        rw [hA]
        exact hPmul hPT (hPmul (hPmul (hPmul hPS hPS) hPS) hB)
  let Φ : Matrix.SpecialLinearGroup (Fin 2) (ZMod 3) →* Multiplicative (ZMod 3) :=
    { toFun := fun A => Multiplicative.ofAdd (phi A)
      map_one' := by rw [hphi_one]; rfl
      map_mul' := fun A B => by rw [hphi_mul A B]; rfl }
  have hle : commutator (Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)) ≤ Φ.ker := by
    rw [commutator_def, Subgroup.commutator_le]
    intro g₁ _ g₂ _
    rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
    exact mul_comm (Φ g₁) (Φ g₂)
  have hTmem : matT ∈ Φ.ker := hle (htop ▸ Subgroup.mem_top matT)
  have hT0 : phi matT = 0 :=
    Multiplicative.ofAdd.injective (MonoidHom.mem_ker.mp hTmem)
  have hT1 : phi matT = 1 := by decide
  rw [hT1] at hT0
  exact absurd hT0 (by decide)
