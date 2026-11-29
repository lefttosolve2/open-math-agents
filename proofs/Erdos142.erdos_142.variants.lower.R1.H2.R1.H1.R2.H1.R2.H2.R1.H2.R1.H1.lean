import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H1_R2_H2_R1_H2_R1

-- Step Erdos142.erdos_142.variants.lower.R1.H2.R1.H1.R2.H1.R2.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos142.erdos_142.variants.lower.R1.H2.R1.H1.R2.H1.R2.H2.R1.H2.R1
-- Credit: @josusanmartin
-- For each h1, h2 the inner sum is the U2 energy sum over h of A(h)^2 of the product function g, which equals the fourth moment of its Fourier transform over q, and this is at most max |g hat|^2 times the Parseval sum q times sum of g^2, which is at most q^2.

open scoped ComplexConjugate

lemma oma_w31_parseval (q : ℕ) [NeZero q] (c : ZMod q → ℂ) :
    ∑ h : ZMod q, ‖∑ r : ZMod q, c r * ZMod.stdAddChar (r * h)‖ ^ 2 =
      (q : ℝ) * ∑ r : ZMod q, ‖c r‖ ^ 2 := by
  classical
  apply Complex.ofReal_injective
  push_cast
  have hψ := ZMod.isPrimitive_stdAddChar q
  calc ∑ h : ZMod q, ((‖∑ r : ZMod q, c r * ZMod.stdAddChar (r * h)‖ : ℂ)) ^ 2
      = ∑ h : ZMod q, ∑ r : ZMod q, ∑ s : ZMod q,
          c r * conj (c s) * ZMod.stdAddChar (h * (r - s)) := by
        apply Finset.sum_congr rfl
        intro h _
        rw [← Complex.mul_conj', map_sum, Finset.sum_mul_sum]
        apply Finset.sum_congr rfl
        intro r _
        apply Finset.sum_congr rfl
        intro s _
        have : ZMod.stdAddChar (h * (r - s)) =
            ZMod.stdAddChar (r * h) * conj (ZMod.stdAddChar (s * h)) := by
          rw [show h * (r - s) = r * h + (-(s * h)) by ring, AddChar.map_add_eq_mul,
            AddChar.map_neg_eq_conj]
        rw [this, (starRingEnd ℂ).map_mul]
        ring
    _ = ∑ r : ZMod q, ∑ s : ZMod q, c r * conj (c s) *
          ∑ h : ZMod q, ZMod.stdAddChar (h * (r - s)) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro r _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro s _
        rw [Finset.mul_sum]
    _ = ∑ r : ZMod q, c r * conj (c r) * (q : ℂ) := by
        apply Finset.sum_congr rfl
        intro r _
        simp_rw [AddChar.sum_mulShift _ hψ, sub_eq_zero, ZMod.card]
        simp [mul_ite]
    _ = (q : ℂ) * ∑ r : ZMod q, ((‖c r‖ : ℂ)) ^ 2 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro r _
        rw [Complex.mul_conj']
        ring

lemma oma_w31_u2 (q : ℕ) [NeZero q] (g : ZMod q → ℝ) (hg : ∀ x, |g x| ≤ 1) :
    ∃ ξ : ZMod q, ∑ h₃ : ZMod q, ∑ h₄ : ZMod q, ∑ x : ZMod q,
      g x * g (x + h₃) * g (x + h₄) * g (x + h₃ + h₄) ≤
      (q : ℝ) * ‖∑ x : ZMod q, ((g x : ℝ) : ℂ) * ZMod.stdAddChar (x * ξ)‖ ^ 2 := by
  classical
  set G : ZMod q → ℂ := fun r => ∑ x : ZMod q, ((g x : ℝ) : ℂ) * ZMod.stdAddChar (x * r) with hG
  obtain ⟨ξ, hξ⟩ := Finite.exists_max (fun r => ‖G r‖)
  refine ⟨ξ, ?_⟩
  set M := ‖G ξ‖ with hM
  let A : ZMod q → ℝ := fun h => ∑ x : ZMod q, g x * g (x + h)
  have hqpos : (0 : ℝ) < q := by
    have := NeZero.pos q
    exact_mod_cast this
  -- U = Σ A(h)^2
  have hU : ∑ h₃ : ZMod q, ∑ h₄ : ZMod q, ∑ x : ZMod q,
      g x * g (x + h₃) * g (x + h₄) * g (x + h₃ + h₄) = ∑ h : ZMod q, A h ^ 2 := by
    apply Finset.sum_congr rfl
    intro h _
    rw [Finset.sum_comm, sq]
    simp only [A, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.mul_sum]
    have := Fintype.sum_equiv (Equiv.addLeft x) (fun h₄ => g x * g (x + h) * g (x + h₄) * g (x + h + h₄))
      (fun y => g x * g (x + h) * (g y * g (y + h))) (by
        intro h₄
        simp only [Equiv.coe_addLeft]
        rw [show x + h₄ + h = x + h + h₄ by ring]
        ring)
    rw [← this]
  -- Fourier of A
  have hA : ∀ h : ZMod q, ∑ r : ZMod q, ((‖G r‖ ^ 2 : ℝ) : ℂ) * ZMod.stdAddChar (r * h) =
      (q : ℂ) * (A h : ℂ) := by
    intro h
    have hψ := ZMod.isPrimitive_stdAddChar q
    calc ∑ r : ZMod q, ((‖G r‖ ^ 2 : ℝ) : ℂ) * ZMod.stdAddChar (r * h)
        = ∑ r : ZMod q, ∑ x : ZMod q, ∑ y : ZMod q,
            ((g x * g y : ℝ) : ℂ) * ZMod.stdAddChar (r * (x - y + h)) := by
          apply Finset.sum_congr rfl
          intro r _
          push_cast
          rw [← Complex.mul_conj', hG]
          simp only []
          rw [map_sum, Finset.sum_mul_sum, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro x _
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro y _
          have : ZMod.stdAddChar (r * (x - y + h)) =
              ZMod.stdAddChar (x * r) * conj (ZMod.stdAddChar (y * r)) * ZMod.stdAddChar (r * h) := by
            rw [show r * (x - y + h) = x * r + (-(y * r)) + r * h by ring, AddChar.map_add_eq_mul,
              AddChar.map_add_eq_mul, AddChar.map_neg_eq_conj]
          rw [this, (starRingEnd ℂ).map_mul, Complex.conj_ofReal]
          ring
      _ = ∑ x : ZMod q, ∑ y : ZMod q, ((g x * g y : ℝ) : ℂ) *
            ∑ r : ZMod q, ZMod.stdAddChar (r * (x - y + h)) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro x _
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro y _
          rw [Finset.mul_sum]
      _ = ∑ x : ZMod q, ((g x * g (x + h) : ℝ) : ℂ) * (q : ℂ) := by
          apply Finset.sum_congr rfl
          intro x _
          simp_rw [AddChar.sum_mulShift _ hψ, ZMod.card]
          have e : ∀ y : ZMod q, (x - y + h = 0) ↔ (x + h = y) := by
            intro y
            constructor
            · intro h'; linear_combination h'
            · intro h'; rw [← h']; ring
          simp_rw [e]
          simp [mul_ite]
      _ = (q : ℂ) * (A h : ℂ) := by
          simp only [A]
          push_cast
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro x _
          ring
  -- Parseval applied to |G|^2
  have hP1 := oma_w31_parseval q (fun r => ((‖G r‖ ^ 2 : ℝ) : ℂ))
  simp_rw [hA] at hP1
  have hP1' : (q : ℝ) ^ 2 * ∑ h : ZMod q, A h ^ 2 = (q : ℝ) * ∑ r : ZMod q, ‖G r‖ ^ 4 := by
    rw [Finset.mul_sum (a := (q : ℝ) ^ 2)]
    convert hP1 using 1
    · apply Finset.sum_congr rfl
      intro h _
      rw [norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    · congr 1
      apply Finset.sum_congr rfl
      intro r _
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
      ring
  -- Parseval applied to g
  have hP2 := oma_w31_parseval q (fun x => ((g x : ℝ) : ℂ))
  have hP2' : ∑ r : ZMod q, ‖G r‖ ^ 2 ≤ (q : ℝ) * q := by
    have e : ∑ r : ZMod q, ‖G r‖ ^ 2 = (q : ℝ) * ∑ x : ZMod q, ‖((g x : ℝ) : ℂ)‖ ^ 2 := by
      rw [← hP2]
    rw [e]
    apply mul_le_mul_of_nonneg_left _ hqpos.le
    calc ∑ x : ZMod q, ‖((g x : ℝ) : ℂ)‖ ^ 2 ≤ ∑ _x : ZMod q, (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro x _
          rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
          have := hg x
          have h0 := abs_nonneg (g x)
          nlinarith [sq_abs (g x)]
      _ = q := by simp
  have h4 : ∑ r : ZMod q, ‖G r‖ ^ 4 ≤ M ^ 2 * ∑ r : ZMod q, ‖G r‖ ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro r _
    have h1 : ‖G r‖ ≤ M := hξ r
    have h0 : 0 ≤ ‖G r‖ := norm_nonneg _
    have : ‖G r‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ h0 h1 2
    have h2 : 0 ≤ ‖G r‖ ^ 2 := by positivity
    calc ‖G r‖ ^ 4 = ‖G r‖ ^ 2 * ‖G r‖ ^ 2 := by ring
      _ ≤ M ^ 2 * ‖G r‖ ^ 2 := mul_le_mul_of_nonneg_right this h2
  rw [hU]
  have hM2 : 0 ≤ M ^ 2 := by positivity
  have : (q : ℝ) ^ 2 * ∑ h : ZMod q, A h ^ 2 ≤ (q : ℝ) ^ 2 * ((q : ℝ) * M ^ 2) := by
    rw [hP1']
    calc (q : ℝ) * ∑ r : ZMod q, ‖G r‖ ^ 4 ≤ (q : ℝ) * (M ^ 2 * ∑ r : ZMod q, ‖G r‖ ^ 2) :=
          mul_le_mul_of_nonneg_left h4 hqpos.le
      _ ≤ (q : ℝ) * (M ^ 2 * ((q : ℝ) * q)) := by
          apply mul_le_mul_of_nonneg_left _ hqpos.le
          exact mul_le_mul_of_nonneg_left hP2' hM2
      _ = (q : ℝ) ^ 2 * ((q : ℝ) * M ^ 2) := by ring
  exact le_of_mul_le_mul_left this (by positivity)

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H1_R2_H2_R1_H2_R1.H1 := by
  intro q _ f hf
  have hg : ∀ h₁ h₂ : ZMod q, ∀ x, |f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂)| ≤ 1 := by
    intro h₁ h₂ x
    rw [abs_mul, abs_mul, abs_mul]
    have a := hf x
    have b := hf (x + h₁)
    have c := hf (x + h₂)
    have d := hf (x + h₁ + h₂)
    have a0 := abs_nonneg (f x)
    have b0 := abs_nonneg (f (x + h₁))
    have c0 := abs_nonneg (f (x + h₂))
    have d0 := abs_nonneg (f (x + h₁ + h₂))
    have e1 : |f x| * |f (x + h₁)| ≤ 1 := by nlinarith
    have e2 : |f x| * |f (x + h₁)| * |f (x + h₂)| ≤ 1 := by nlinarith [mul_nonneg a0 b0]
    nlinarith [mul_nonneg (mul_nonneg a0 b0) c0]
  choose ξ hξ using fun h₁ h₂ => oma_w31_u2 q (fun x => f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂)) (hg h₁ h₂)
  refine ⟨ξ, ?_⟩
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro h₁ _
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro h₂ _
  have hh := hξ h₁ h₂
  simp only [ZMod.stdAddChar_apply, ZMod.toCircle_apply] at hh
  refine le_of_eq_of_le ?_ hh
  apply Finset.sum_congr rfl
  intro h₃ _
  apply Finset.sum_congr rfl
  intro h₄ _
  apply Finset.sum_congr rfl
  intro x _
  ring_nf
