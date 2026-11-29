import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R3_H2_R3

-- Step Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R2.H1.R3.H2.R3.H2: hypothesis H2 of reduction Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R2.H1.R3.H2.R3
-- Credit: @joffewilliam
-- Parseval twice: the sum of squared autocorrelations is at most p times the largest squared Fourier coefficient.

namespace OMA.ScoutFourier

lemma parseval (p : ℕ) [NeZero p] (F : ZMod p → ℂ) :
    ∑ ξ : ZMod p, Complex.normSq (∑ x : ZMod p, F x * ZMod.stdAddChar (x * ξ))
      = (p : ℝ) * ∑ x : ZMod p, Complex.normSq (F x) := by
  have key : ∀ x y : ZMod p,
      ∑ ξ : ZMod p, ZMod.stdAddChar (x * ξ) * (starRingEnd ℂ) (ZMod.stdAddChar (y * ξ))
        = if x = y then (p : ℂ) else 0 := by
    intro x y
    have h1 : ∀ ξ : ZMod p,
        ZMod.stdAddChar (x * ξ) * (starRingEnd ℂ) (ZMod.stdAddChar (y * ξ))
          = ZMod.stdAddChar (ξ * (x - y)) := by
      intro ξ
      rw [← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul]
      congr 1
      ring
    rw [Finset.sum_congr rfl fun ξ _ => h1 ξ,
      AddChar.sum_mulShift (x - y) (ZMod.isPrimitive_stdAddChar p)]
    simp [sub_eq_zero, ZMod.card]
  have e : ∑ ξ : ZMod p, (∑ x : ZMod p, F x * ZMod.stdAddChar (x * ξ))
        * (starRingEnd ℂ) (∑ y : ZMod p, F y * ZMod.stdAddChar (y * ξ))
      = (p : ℂ) * ∑ x : ZMod p, F x * (starRingEnd ℂ) (F x) := by
    simp only [map_sum, map_mul, Finset.sum_mul_sum]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    have h2 : ∀ y : ZMod p,
        ∑ ξ : ZMod p, F x * ZMod.stdAddChar (x * ξ)
            * ((starRingEnd ℂ) (F y) * (starRingEnd ℂ) (ZMod.stdAddChar (y * ξ)))
          = F x * (starRingEnd ℂ) (F y) * (if x = y then (p : ℂ) else 0) := by
      intro y
      rw [← key x y, Finset.mul_sum]
      exact Finset.sum_congr rfl fun ξ _ => by ring
    rw [Finset.sum_congr rfl fun y _ => h2 y]
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    ring
  simp only [Complex.mul_conj] at e
  exact_mod_cast e

lemma step (p : ℕ) [NeZero p] (u : ZMod p → ℝ) (hu : ∀ x, |u x| ≤ 1) :
    ∃ η : ZMod p,
      ∑ h : ZMod p, ∑ k : ZMod p, ∑ x : ZMod p,
          (u x * u (x + h)) * (u (x + k) * u (x + k + h))
        ≤ (p : ℝ) * Complex.normSq (∑ x : ZMod p, (u x : ℂ) * ZMod.stdAddChar (x * η)) := by
  set U : ZMod p → ℂ := fun ξ => ∑ x : ZMod p, (u x : ℂ) * ZMod.stdAddChar (x * ξ) with hU
  set W : ZMod p → ℝ := fun ξ => Complex.normSq (U ξ) with hW
  set A : ZMod p → ℝ := fun h => ∑ y : ZMod p, u y * u (y + h) with hA
  have hWA : ∀ ξ : ZMod p, ((W ξ : ℝ) : ℂ) = ∑ h : ZMod p, (A h : ℂ) * ZMod.stdAddChar (h * ξ) := by
    intro ξ
    have h0 : ((W ξ : ℝ) : ℂ) = U ξ * (starRingEnd ℂ) (U ξ) := (Complex.mul_conj _).symm
    rw [h0]
    simp only [hU, hA, map_sum, map_mul, Complex.conj_ofReal, Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    have h1 : ∀ y : ZMod p,
        ∑ x : ZMod p, (u x : ℂ) * ZMod.stdAddChar (x * ξ)
            * ((u y : ℂ) * (starRingEnd ℂ) (ZMod.stdAddChar (y * ξ)))
          = ∑ h : ZMod p, ((u y * u (y + h) : ℝ) : ℂ) * ZMod.stdAddChar (h * ξ) := by
      intro y
      rw [← Equiv.sum_comp (Equiv.addLeft y)]
      refine Finset.sum_congr rfl fun h _ => ?_
      have one : ZMod.stdAddChar (y * ξ) * (starRingEnd ℂ) (ZMod.stdAddChar (y * ξ)) = 1 := by
        rw [← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul, add_neg_cancel,
          AddChar.map_zero_eq_one]
      simp only [Equiv.coe_addLeft]
      rw [add_mul, AddChar.map_add_eq_mul]
      push_cast
      linear_combination ((u (y + h) : ℂ) * (u y : ℂ) * ZMod.stdAddChar (h * ξ)) * one
    rw [Finset.sum_congr rfl fun y _ => h1 y, Finset.sum_comm]
    refine Finset.sum_congr rfl fun h _ => ?_
    push_cast
    rw [Finset.sum_mul]
  have h1 : ∑ ξ : ZMod p, W ξ = (p : ℝ) * ∑ x : ZMod p, u x * u x := by
    have := parseval p (fun x => (u x : ℂ))
    simpa only [Complex.normSq_ofReal] using this
  have h2 : ∑ ξ : ZMod p, W ξ * W ξ = (p : ℝ) * ∑ h : ZMod p, A h * A h := by
    have := parseval p (fun h => (A h : ℂ))
    simp only [← hWA, Complex.normSq_ofReal] at this
    exact this
  have h3 : ∑ x : ZMod p, u x * u x ≤ (p : ℝ) := by
    have : ∀ x : ZMod p, u x * u x ≤ 1 := fun x => by
      have := abs_le.1 (hu x)
      nlinarith [this.1, this.2]
    calc ∑ x : ZMod p, u x * u x ≤ ∑ _x : ZMod p, (1 : ℝ) := Finset.sum_le_sum fun x _ => this x
      _ = (p : ℝ) := by simp [ZMod.card]
  obtain ⟨η, _, hη⟩ := Finset.exists_max_image Finset.univ W ⟨0, Finset.mem_univ _⟩
  have hW0 : ∀ ξ, 0 ≤ W ξ := fun ξ => Complex.normSq_nonneg _
  have h4 : ∑ ξ : ZMod p, W ξ * W ξ ≤ W η * ∑ ξ : ZMod p, W ξ := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun ξ _ => mul_le_mul_of_nonneg_right (hη ξ (Finset.mem_univ _)) (hW0 ξ)
  have hp : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  have h5 : (p : ℝ) * ∑ h : ZMod p, A h * A h ≤ (p : ℝ) * ((p : ℝ) * W η) := by
    calc (p : ℝ) * ∑ h : ZMod p, A h * A h = ∑ ξ : ZMod p, W ξ * W ξ := h2.symm
      _ ≤ W η * ∑ ξ : ZMod p, W ξ := h4
      _ = W η * ((p : ℝ) * ∑ x : ZMod p, u x * u x) := by rw [h1]
      _ ≤ W η * ((p : ℝ) * (p : ℝ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 hp.le) (hW0 η)
      _ = (p : ℝ) * ((p : ℝ) * W η) := by ring
  have h6 := le_of_mul_le_mul_left h5 hp
  have h7 : ∀ h : ZMod p, ∑ k : ZMod p, ∑ x : ZMod p,
      (u x * u (x + h)) * (u (x + k) * u (x + k + h)) = A h * A h := by
    intro h
    rw [Finset.sum_comm]
    have : ∀ x : ZMod p, ∑ k : ZMod p, (u x * u (x + h)) * (u (x + k) * u (x + k + h))
        = (u x * u (x + h)) * A h := by
      intro x
      rw [← Finset.mul_sum]
      congr 1
      exact Equiv.sum_comp (Equiv.addLeft x) (fun y => u y * u (y + h))
    rw [Finset.sum_congr rfl fun x _ => this x, ← Finset.sum_mul]
  refine ⟨η, ?_⟩
  rw [Finset.sum_congr rfl fun h _ => h7 h]
  exact h6

end OMA.ScoutFourier

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R3_H2_R3.H2 := by
  intro p _ f hf g1 g2 g3 g4
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hmul : ∀ a b : ℝ, |a| ≤ 1 → |b| ≤ 1 → |a * b| ≤ 1 := fun a b ha hb => by
    rw [abs_mul]
    exact mul_le_one₀ ha (abs_nonneg _) hb
  have b1 : ∀ h x, |g1 h x| ≤ 1 := fun h x => hmul _ _ (hf _) (hf _)
  have b2 : ∀ h k x, |g2 h k x| ≤ 1 := fun h k x => hmul _ _ (b1 _ _) (b1 _ _)
  have b3 : ∀ h k l x, |g3 h k l x| ≤ 1 := fun h k l x => hmul _ _ (b2 _ _ _) (b2 _ _ _)
  have H := fun h k l => OMA.ScoutFourier.step p (g3 h k l) (b3 h k l)
  choose ξ hξ using H
  refine ⟨ξ, ?_⟩
  simp only [Finset.mul_sum]
  refine Finset.sum_le_sum fun h _ => Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => ?_
  have e : ∀ z : ZMod p, Complex.exp (2 * Real.pi * Complex.I * ((z.val : ℕ) : ℂ) / (p : ℂ))
      = ZMod.stdAddChar z := fun z => by rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]
  simp only [e, ← Complex.normSq_eq_norm_sq]
  exact hξ h k l
