import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H1_R2

-- Problem: Erdos142.erdos_142.variants.lower.R1.H2.R1.H1.R1.H1.R2.H1
-- Credit: @mijuny

namespace Erdos142R1H1R2H1Aux

open Finset BigOperators

noncomputable def eChar (p : ℕ) (a : ZMod p) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((a.val : ℕ) : ℂ) / (p : ℂ))

lemma eChar_zero (p : ℕ) : eChar p 0 = 1 := by
  simp [eChar]

lemma eChar_add (p : ℕ) [Fact p.Prime] (a b : ZMod p) :
    eChar p (a + b) = eChar p a * eChar p b := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  unfold eChar
  rw [← Complex.exp_add]
  have hval : ((a.val + b.val : ℕ) : ℂ) =
      (((a + b).val : ℕ) : ℂ) + (((a.val + b.val) / p : ℕ) : ℂ) * (p : ℂ) := by
    have hnat : a.val + b.val = (a + b).val + (a.val + b.val) / p * p := by
      rw [ZMod.val_add]
      have := (Nat.mod_add_div (a.val + b.val) p).symm
      simpa [Nat.mul_comm] using this
    exact_mod_cast hnat
  have harg : 2 * ↑Real.pi * Complex.I * ↑a.val / ↑p + 2 * ↑Real.pi * Complex.I * ↑b.val / ↑p =
      2 * ↑Real.pi * Complex.I * ↑(a + b).val / ↑p +
        ↑((a.val + b.val) / p : ℕ) * (2 * ↑Real.pi * Complex.I) := by
    have hsum : 2 * ↑Real.pi * Complex.I * ↑a.val / ↑p + 2 * ↑Real.pi * Complex.I * ↑b.val / ↑p =
        2 * ↑Real.pi * Complex.I * ((a.val + b.val : ℕ) : ℂ) / ↑p := by
      push_cast
      ring
    rw [hsum, hval]
    field_simp [hp0]
  rw [harg, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

lemma norm_eChar (p : ℕ) (a : ZMod p) : ‖eChar p a‖ = 1 := by
  unfold eChar
  have harg : 2 * ↑Real.pi * Complex.I * ↑a.val / ↑p =
      ((2 * Real.pi * (a.val : ℝ) / (p : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg]
  exact Complex.norm_exp_ofReal_mul_I _

lemma conj_eChar (p : ℕ) [Fact p.Prime] (a : ZMod p) :
    starRingEnd ℂ (eChar p a) = eChar p (-a) := by
  have h1 : eChar p a * eChar p (-a) = 1 := by
    rw [← eChar_add, add_neg_cancel, eChar_zero]
  have h2 : eChar p a * starRingEnd ℂ (eChar p a) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_eChar]
    norm_num
  have hne : eChar p a ≠ 0 := Complex.exp_ne_zero _
  exact mul_left_cancel₀ hne (h2.trans h1.symm)

lemma eChar_one_ne_one (p : ℕ) [Fact p.Prime] : eChar p 1 ≠ 1 := by
  have hp : p.Prime := Fact.out
  have hp2 : 2 ≤ p := hp.two_le
  have hval1 : (1 : ZMod p).val = 1 := ZMod.val_one p
  unfold eChar
  rw [hval1]
  intro h
  rw [Complex.exp_eq_one_iff] at h
  rcases h with ⟨k, hk⟩
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    have : Real.pi ≠ 0 := Real.pi_ne_zero
    simp [this, Complex.I_ne_zero]
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have heq : (1 : ℂ) / (p : ℂ) = (k : ℂ) := by
    apply mul_left_cancel₀ hpi
    calc (2 * ↑Real.pi * Complex.I) * (1 / (p : ℂ))
        = 2 * ↑Real.pi * Complex.I * ↑(1 : ℕ) / ↑p := by push_cast; ring
      _ = ↑k * (2 * ↑Real.pi * Complex.I) := hk
      _ = (2 * ↑Real.pi * Complex.I) * ↑k := by ring
  have hmul : (1 : ℂ) = (k : ℂ) * (p : ℂ) := by
    have := congrArg (· * (p : ℂ)) heq
    simpa [div_mul_cancel₀ _ hp0] using this
  have hre := congrArg Complex.re hmul
  have hint : (1 : ℤ) = k * (p : ℤ) := by
    have : (1 : ℝ) = (k : ℝ) * (p : ℝ) := by simpa using hre
    exact_mod_cast this
  have hdvd : (p : ℤ) ∣ 1 := ⟨k, by linarith⟩
  have hle : (p : ℤ) ≤ 1 := Int.le_of_dvd (by norm_num) hdvd
  omega

lemma sum_eChar_mul (p : ℕ) [Fact p.Prime] (y : ZMod p) :
    ∑ r : ZMod p, eChar p (y * r) = if y = 0 then (p : ℂ) else 0 := by
  by_cases hy : y = 0
  · subst hy
    simp [eChar_zero, ZMod.card]
  · rw [if_neg hy]
    have hshift : ∑ r : ZMod p, eChar p (y * r) =
        eChar p 1 * ∑ r : ZMod p, eChar p (y * r) := by
      rw [Finset.mul_sum]
      refine (Fintype.sum_equiv (Equiv.addRight y⁻¹) _ _ ?_).symm
      intro r
      change eChar p 1 * eChar p (y * r) = eChar p (y * (r + y⁻¹))
      rw [mul_add, mul_inv_cancel₀ hy, eChar_add, mul_comm]
    have hsub : (1 - eChar p 1) * ∑ r : ZMod p, eChar p (y * r) = 0 := by
      linear_combination hshift
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr (eChar_one_ne_one p).symm)

lemma norm_sq_fourier (p : ℕ) [Fact p.Prime] (g : ZMod p → ℝ) (r : ZMod p) :
    ((‖∑ x : ZMod p, (g x : ℂ) * eChar p (x * r)‖ : ℝ) : ℂ) ^ 2 =
      ∑ x : ZMod p, ∑ y : ZMod p, ((g x * g y : ℝ) : ℂ) * eChar p ((x - y) * r) := by
  rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  rw [map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [map_mul, Complex.conj_ofReal, conj_eChar]
  have harg : eChar p (x * r) * eChar p (-(y * r)) = eChar p ((x - y) * r) := by
    rw [← eChar_add]
    congr 1
    ring
  push_cast
  calc (g x : ℂ) * eChar p (x * r) * ((g y : ℂ) * eChar p (-(y * r)))
      = (g x : ℂ) * (g y : ℂ) * (eChar p (x * r) * eChar p (-(y * r))) := by ring
    _ = (g x : ℂ) * (g y : ℂ) * eChar p ((x - y) * r) := by rw [harg]

lemma parseval (p : ℕ) [Fact p.Prime] (g : ZMod p → ℝ) :
    ∑ r : ZMod p, ‖∑ x : ZMod p, (g x : ℂ) * eChar p (x * r)‖ ^ 2 =
      (p : ℝ) * ∑ x : ZMod p, (g x) ^ 2 := by
  apply Complex.ofReal_injective
  push_cast
  simp_rw [norm_sq_fourier]
  rw [Finset.sum_comm]
  trans ∑ x : ZMod p, ∑ y : ZMod p,
      ((g x * g y : ℝ) : ℂ) * ∑ r : ZMod p, eChar p ((x - y) * r)
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.mul_sum]
  simp_rw [sum_eChar_mul, sub_eq_zero]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single x]
  · simp [sq, mul_comm]
  · intro y _ hyx
    rw [if_neg (Ne.symm hyx), mul_zero]
  · intro hx
    exact absurd (Finset.mem_univ x) hx

lemma fourth_moment (p : ℕ) [Fact p.Prime] (g : ZMod p → ℝ) :
    ∑ r : ZMod p, ‖∑ x : ZMod p, (g x : ℂ) * eChar p (x * r)‖ ^ 4 =
      (p : ℝ) * ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
        g x * g (x + h₁) * g (x + h₂) * g (x + h₁ + h₂) := by
  apply Complex.ofReal_injective
  push_cast
  have h4 : ∀ r : ZMod p,
      ((‖∑ x : ZMod p, (g x : ℂ) * eChar p (x * r)‖ : ℝ) : ℂ) ^ 4 =
        ∑ x₁ : ZMod p, ∑ y₁ : ZMod p, ∑ x₂ : ZMod p, ∑ y₂ : ZMod p,
          ((g x₁ * g y₁ * g x₂ * g y₂ : ℝ) : ℂ) * eChar p ((x₁ - y₁ + x₂ - y₂) * r) := by
    intro r
    have hsq : ((‖∑ x : ZMod p, (g x : ℂ) * eChar p (x * r)‖ : ℝ) : ℂ) ^ 4 =
        (((‖∑ x : ZMod p, (g x : ℂ) * eChar p (x * r)‖ : ℝ) : ℂ) ^ 2) *
          (((‖∑ x : ZMod p, (g x : ℂ) * eChar p (x * r)‖ : ℝ) : ℂ) ^ 2) := by
      ring
    rw [hsq, norm_sq_fourier]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun y₁ _ =>
      Finset.sum_congr rfl fun x₂ _ => Finset.sum_congr rfl fun y₂ _ => ?_
    have harg : eChar p ((x₁ - y₁) * r) * eChar p ((x₂ - y₂) * r) =
        eChar p ((x₁ - y₁ + x₂ - y₂) * r) := by
      rw [← eChar_add]; congr 1; ring
    push_cast
    calc (g x₁ : ℂ) * (g y₁ : ℂ) * eChar p ((x₁ - y₁) * r) *
          ((g x₂ : ℂ) * (g y₂ : ℂ) * eChar p ((x₂ - y₂) * r))
        = (g x₁ : ℂ) * (g y₁ : ℂ) * (g x₂ : ℂ) * (g y₂ : ℂ) *
            (eChar p ((x₁ - y₁) * r) * eChar p ((x₂ - y₂) * r)) := by ring
      _ = (g x₁ : ℂ) * (g y₁ : ℂ) * (g x₂ : ℂ) * (g y₂ : ℂ) *
            eChar p ((x₁ - y₁ + x₂ - y₂) * r) := by rw [harg]
  simp_rw [h4]
  have hswap :
      (∑ r : ZMod p, ∑ x₁ : ZMod p, ∑ y₁ : ZMod p, ∑ x₂ : ZMod p, ∑ y₂ : ZMod p,
        ((g x₁ * g y₁ * g x₂ * g y₂ : ℝ) : ℂ) * eChar p ((x₁ - y₁ + x₂ - y₂) * r)) =
      ∑ x₁ : ZMod p, ∑ y₁ : ZMod p, ∑ x₂ : ZMod p, ∑ y₂ : ZMod p,
        ((g x₁ * g y₁ * g x₂ * g y₂ : ℝ) : ℂ) * ∑ r : ZMod p, eChar p ((x₁ - y₁ + x₂ - y₂) * r) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x₂ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y₂ _ => ?_
    rw [Finset.mul_sum]
  rw [hswap]
  simp_rw [sum_eChar_mul, sub_eq_zero]
  have hcol :
      (∑ x₁ : ZMod p, ∑ y₁ : ZMod p, ∑ x₂ : ZMod p, ∑ y₂ : ZMod p,
        ((g x₁ * g y₁ * g x₂ * g y₂ : ℝ) : ℂ) * if x₁ - y₁ + x₂ = y₂ then (p : ℂ) else 0) =
      (p : ℂ) * ∑ y₁ : ZMod p, ∑ x₁ : ZMod p, ∑ x₂ : ZMod p,
        ((g x₁ * g y₁ * g x₂ * g (x₁ - y₁ + x₂) : ℝ) : ℂ) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x₂ _ => ?_
    rw [Finset.sum_eq_single (x₁ - y₁ + x₂)]
    · simp [mul_comm]
    · intro y₂ _ hne
      rw [if_neg (Ne.symm hne), mul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [hcol]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  trans ∑ h₁ : ZMod p, ∑ x₂ : ZMod p,
      ((g (x + h₁) * g x * g x₂ * g (x + h₁ - x + x₂) : ℝ) : ℂ)
  · exact (Fintype.sum_equiv (Equiv.addLeft x) _ _ fun _ => rfl).symm
  refine Finset.sum_congr rfl fun h₁ _ => ?_
  trans ∑ h₂ : ZMod p,
      ((g (x + h₁) * g x * g (x + h₂) * g (x + h₁ - x + (x + h₂)) : ℝ) : ℂ)
  · exact (Fintype.sum_equiv (Equiv.addLeft x) _ _ fun _ => rfl).symm
  refine Finset.sum_congr rfl fun h₂ _ => ?_
  have heq : x + h₁ - x + (x + h₂) = x + h₁ + h₂ := by ring
  rw [heq]
  push_cast
  ring

lemma single_h_bound (p : ℕ) [Fact p.Prime] (g : ZMod p → ℝ) (hg : ∀ x, |g x| ≤ 1) :
    ∃ ξ : ZMod p,
      ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
        g x * g (x + h₁) * g (x + h₂) * g (x + h₁ + h₂) ≤
      (p : ℝ) * ‖∑ x : ZMod p, (g x : ℂ) * eChar p (x * ξ)‖ ^ 2 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hne : (Finset.univ : Finset (ZMod p)).Nonempty := Finset.univ_nonempty
  obtain ⟨ξ, _, hξ_max⟩ := Finset.exists_max_image (Finset.univ : Finset (ZMod p))
    (fun r => ‖∑ x : ZMod p, (g x : ℂ) * eChar p (x * r)‖ ^ 2) hne
  refine ⟨ξ, ?_⟩
  have h4 := fourth_moment p g
  have h2 := parseval p g
  have hsq_le : ∑ x : ZMod p, (g x) ^ 2 ≤ (p : ℝ) := by
    calc ∑ x : ZMod p, (g x) ^ 2
        ≤ ∑ _x : ZMod p, (1 : ℝ) := Finset.sum_le_sum fun x _ => by
          rw [← sq_abs]
          nlinarith [hg x, abs_nonneg (g x)]
      _ = (p : ℝ) := by simp [ZMod.card]
  have h2_le : ∑ r : ZMod p, ‖∑ x : ZMod p, (g x : ℂ) * eChar p (x * r)‖ ^ 2 ≤ (p : ℝ) ^ 2 := by
    rw [h2, sq]
    exact mul_le_mul_of_nonneg_left hsq_le hp_pos.le
  have h4_le : ∑ r : ZMod p, ‖∑ x : ZMod p, (g x : ℂ) * eChar p (x * r)‖ ^ 4 ≤
      ‖∑ x : ZMod p, (g x : ℂ) * eChar p (x * ξ)‖ ^ 2 *
        ∑ r : ZMod p, ‖∑ x : ZMod p, (g x : ℂ) * eChar p (x * r)‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ => ?_
    have hmax := hξ_max r (Finset.mem_univ r)
    have hnn : 0 ≤ ‖∑ x : ZMod p, (g x : ℂ) * eChar p (x * r)‖ ^ 2 := sq_nonneg _
    have hpow : ‖∑ x : ZMod p, (g x : ℂ) * eChar p (x * r)‖ ^ 4 =
        ‖∑ x : ZMod p, (g x : ℂ) * eChar p (x * r)‖ ^ 2 *
          ‖∑ x : ZMod p, (g x : ℂ) * eChar p (x * r)‖ ^ 2 := by ring
    rw [hpow]
    exact mul_le_mul_of_nonneg_right hmax hnn
  have hcomb : (p : ℝ) * ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
        g x * g (x + h₁) * g (x + h₂) * g (x + h₁ + h₂) ≤
      (p : ℝ) * ((p : ℝ) * ‖∑ x : ZMod p, (g x : ℂ) * eChar p (x * ξ)‖ ^ 2) := by
    calc (p : ℝ) * ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
            g x * g (x + h₁) * g (x + h₂) * g (x + h₁ + h₂)
        = ∑ r : ZMod p, ‖∑ x : ZMod p, (g x : ℂ) * eChar p (x * r)‖ ^ 4 := h4.symm
      _ ≤ ‖∑ x : ZMod p, (g x : ℂ) * eChar p (x * ξ)‖ ^ 2 *
            ∑ r : ZMod p, ‖∑ x : ZMod p, (g x : ℂ) * eChar p (x * r)‖ ^ 2 := h4_le
      _ ≤ ‖∑ x : ZMod p, (g x : ℂ) * eChar p (x * ξ)‖ ^ 2 * (p : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_left h2_le (sq_nonneg _)
      _ = (p : ℝ) * ((p : ℝ) * ‖∑ x : ZMod p, (g x : ℂ) * eChar p (x * ξ)‖ ^ 2) := by ring
  exact le_of_mul_le_mul_left hcomb hp_pos

end Erdos142R1H1R2H1Aux

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H1_R2.H1 := by
  intro p hp f hf
  have hchoice : ∀ h : ZMod p, ∃ ξ : ZMod p,
      ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
        (f x * f (x + h)) * (f (x + h₁) * f (x + h₁ + h)) *
        (f (x + h₂) * f (x + h₂ + h)) * (f (x + h₁ + h₂) * f (x + h₁ + h₂ + h)) ≤
      (p : ℝ) * ‖∑ x : ZMod p, ((f x * f (x + h) : ℝ) : ℂ) *
        Erdos142R1H1R2H1Aux.eChar p (x * ξ)‖ ^ 2 := by
    intro h
    have hg : ∀ x : ZMod p, |f x * f (x + h)| ≤ 1 := fun x => by
      rw [abs_mul]
      nlinarith [hf x, hf (x + h), abs_nonneg (f x), abs_nonneg (f (x + h))]
    exact Erdos142R1H1R2H1Aux.single_h_bound p (fun x => f x * f (x + h)) hg
  choose ξ hξ using hchoice
  refine ⟨ξ, ?_⟩
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (ZMod p))) fun h _ => hξ h
  rw [← Finset.mul_sum] at hsum
  have hlhs :
      (∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
        f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) *
        f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃)) =
      ∑ h₃ : ZMod p, ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
        (f x * f (x + h₃)) * (f (x + h₁) * f (x + h₁ + h₃)) *
        (f (x + h₂) * f (x + h₂ + h₃)) * (f (x + h₁ + h₂) * f (x + h₁ + h₂ + h₃)) := by
    have h1 : ∀ x h₁ h₂ : ZMod p,
        (∑ h₃ : ZMod p,
          f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) *
          f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃)) =
        ∑ h₃ : ZMod p,
          (f x * f (x + h₃)) * (f (x + h₁) * f (x + h₁ + h₃)) *
          (f (x + h₂) * f (x + h₂ + h₃)) * (f (x + h₁ + h₂) * f (x + h₁ + h₂ + h₃)) := by
      intro x h₁ h₂
      refine Finset.sum_congr rfl fun h₃ _ => by ring
    simp_rw [h1]
    trans ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₃ : ZMod p, ∑ h₂ : ZMod p,
        (f x * f (x + h₃)) * (f (x + h₁) * f (x + h₁ + h₃)) *
        (f (x + h₂) * f (x + h₂ + h₃)) * (f (x + h₁ + h₂) * f (x + h₁ + h₂ + h₃))
    · refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun h₁ _ => Finset.sum_comm
    trans ∑ x : ZMod p, ∑ h₃ : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
        (f x * f (x + h₃)) * (f (x + h₁) * f (x + h₁ + h₃)) *
        (f (x + h₂) * f (x + h₂ + h₃)) * (f (x + h₁ + h₂) * f (x + h₁ + h₂ + h₃))
    · refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
    exact Finset.sum_comm
  rw [hlhs]
  simpa only [Erdos142R1H1R2H1Aux.eChar] using hsum
