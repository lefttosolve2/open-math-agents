import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H1_R2
import Mathlib

-- Pre-verified proof of PR #37643 H1 (Erdos142.erdos_142.variants.lower.R1.H2.R1.H1.R1.H1.R2.H1)
-- Credit: @DPS0340

open Finset

private lemma zmod_orth {p : ℕ} [Fact p.Prime] (y : ZMod p) :
    ∑ ξ : ZMod p, Complex.exp (2 * Real.pi * Complex.I * (((y * ξ).val : ℕ) : ℂ) / (p : ℂ)) =
      if y = 0 then (p : ℂ) else 0 := by
  have hp : (p : ℕ) ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp
  have he_mul : ∀ a b : ZMod p,
      Complex.exp (2 * Real.pi * Complex.I * (((a + b).val : ℕ) : ℂ) / (p : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * ((a.val : ℕ) : ℂ) / (p : ℂ)) *
      Complex.exp (2 * Real.pi * Complex.I * ((b.val : ℕ) : ℂ) / (p : ℂ)) := by
    intro a b
    rw [← Complex.exp_add]
    have hmod : (a.val + b.val) % p = (a + b).val := (ZMod.val_add a b).symm
    obtain ⟨q, hq⟩ : ∃ q : ℕ, a.val + b.val = (a + b).val + p * q := by
      refine ⟨(a.val + b.val) / p, ?_⟩
      have := Nat.mod_add_div (a.val + b.val) p
      omega
    have hqC : ((a.val : ℂ) + (b.val : ℂ)) = ((a + b).val : ℂ) + (p : ℂ) * (q : ℂ) := by
      exact_mod_cast hq
    have hexp : 2 * ↑Real.pi * Complex.I * (a.val : ℂ) / (p : ℂ) +
        2 * ↑Real.pi * Complex.I * (b.val : ℂ) / (p : ℂ) =
        2 * ↑Real.pi * Complex.I * ((a + b).val : ℂ) / (p : ℂ) +
        (q : ℂ) * (2 * ↑Real.pi * Complex.I) := by
      have h1 : 2 * ↑Real.pi * Complex.I * (a.val : ℂ) / (p : ℂ) +
          2 * ↑Real.pi * Complex.I * (b.val : ℂ) / (p : ℂ) =
          2 * ↑Real.pi * Complex.I * ((a.val : ℂ) + (b.val : ℂ)) / (p : ℂ) := by ring
      rw [h1, hqC]; field_simp [hpC]
    rw [hexp, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]
  by_cases hy : y = 0
  · subst hy; simp
  · rw [if_neg hy]
    set S : ℂ := ∑ ξ : ZMod p, Complex.exp (2 * Real.pi * Complex.I * (((y * ξ).val : ℕ) : ℂ) / (p : ℂ))
    let r : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((y.val : ℕ) : ℂ) / (p : ℂ))
    have hmul : r * S = S := by
      rw [mul_sum]
      have h1 : ∀ ξ : ZMod p, r * Complex.exp (2 * Real.pi * Complex.I * (((y * ξ).val : ℕ) : ℂ) / (p : ℂ)) =
          Complex.exp (2 * Real.pi * Complex.I * (((y * (ξ + 1)).val : ℕ) : ℂ) / (p : ℂ)) := by
        intro ξ
        have hadd : y * (ξ + 1) = y + y * ξ := by ring
        rw [hadd, he_mul]
      simp_rw [h1]
      exact Equiv.sum_comp (Equiv.addRight (1 : ZMod p))
        (fun ξ => Complex.exp (2 * Real.pi * Complex.I * (((y * ξ).val : ℕ) : ℂ) / (p : ℂ)))
    have hrne : r ≠ 1 := by
      intro hr1
      rw [Complex.exp_eq_one_iff] at hr1
      obtain ⟨k, hk⟩ := hr1
      have hpi : (2 * ↑Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hdiv : (((y.val : ℕ) : ℂ) / (p : ℂ)) = (k : ℂ) := by
        have : (2 * ↑Real.pi * Complex.I) * (((y.val : ℕ) : ℂ) / (p : ℂ)) =
            (2 * ↑Real.pi * Complex.I) * (k : ℂ) := by
          have : 2 * ↑Real.pi * Complex.I * ((y.val : ℕ) : ℂ) / (p : ℂ) =
              (2 * ↑Real.pi * Complex.I) * (((y.val : ℕ) : ℂ) / (p : ℂ)) := by ring
          rw [← this, hk]; ring
        exact mul_left_cancel₀ hpi this
      have hvalC : ((y.val : ℕ) : ℂ) = (k : ℂ) * (p : ℂ) := by
        rwa [div_eq_iff hpC] at hdiv
      have hvalZ : (y.val : ℤ) = k * (p : ℤ) := by exact_mod_cast hvalC
      have hpos : 0 < y.val := Nat.pos_of_ne_zero (fun h => hy ((ZMod.val_eq_zero y).mp h))
      have hlt : y.val < p := ZMod.val_lt y
      have : (0 : ℤ) < k * (p : ℤ) ∧ k * (p : ℤ) < (p : ℤ) := by omega
      have hk1 : 1 ≤ k := by nlinarith
      nlinarith
    have h0 : (r - 1) * S = 0 := by linear_combination hmul
    exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hrne)

private lemma four_fold_parseval {p : ℕ} [Fact p.Prime] (g : ZMod p → ℝ) (hg : ∀ x, |g x| ≤ 1) :
    ∃ ξ₀ : ZMod p,
      ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
        g x * g (x + h₁) * g (x + h₂) * g (x + h₁ + h₂) ≤
      (p : ℝ) * ‖∑ x : ZMod p, (g x : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (((x * ξ₀).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2 := by
  have hp : (p : ℕ) ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hppos : (0 : ℝ) < p := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hp)
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp
  let e : ZMod p → ℂ := fun z => Complex.exp (2 * Real.pi * Complex.I * ((z.val : ℕ) : ℂ) / (p : ℂ))
  have he_add : ∀ a b : ZMod p, e (a + b) = e a * e b := by
    intro a b
    dsimp only [e]
    rw [← Complex.exp_add]
    obtain ⟨q, hq⟩ : ∃ q : ℕ, a.val + b.val = (a + b).val + p * q := by
      refine ⟨(a.val + b.val) / p, ?_⟩
      have := Nat.mod_add_div (a.val + b.val) p
      have hmod := ZMod.val_add a b
      omega
    have hqC : ((a.val : ℂ) + (b.val : ℂ)) = ((a + b).val : ℂ) + (p : ℂ) * (q : ℂ) := by
      exact_mod_cast hq
    have hexp : 2 * ↑Real.pi * Complex.I * (a.val : ℂ) / (p : ℂ) +
        2 * ↑Real.pi * Complex.I * (b.val : ℂ) / (p : ℂ) =
        2 * ↑Real.pi * Complex.I * ((a + b).val : ℂ) / (p : ℂ) +
        (q : ℂ) * (2 * ↑Real.pi * Complex.I) := by
      have h1 : 2 * ↑Real.pi * Complex.I * (a.val : ℂ) / (p : ℂ) +
          2 * ↑Real.pi * Complex.I * (b.val : ℂ) / (p : ℂ) =
          2 * ↑Real.pi * Complex.I * ((a.val : ℂ) + (b.val : ℂ)) / (p : ℂ) := by ring
      rw [h1, hqC]; field_simp [hpC]
    rw [hexp, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]
  have he_conj : ∀ a : ZMod p, star (e a) = e (-a) := by
    intro a
    have hmul : e a * e (-a) = 1 := by
      rw [← he_add, add_neg_cancel]
      simp [e]
    have hnorm : ‖e a‖ = 1 := by
      dsimp only [e]
      have : 2 * ↑Real.pi * Complex.I * ((a.val : ℕ) : ℂ) / (p : ℂ) =
          ((2 * Real.pi * (a.val : ℝ) / (p : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    have hstar : star (e a) * e a = 1 := by
      rw [RCLike.star_def, Complex.conj_mul', hnorm]; norm_num
    calc star (e a) = star (e a) * (e a * e (-a)) := by rw [hmul, mul_one]
      _ = (star (e a) * e a) * e (-a) := by ring
      _ = e (-a) := by rw [hstar, one_mul]
  let F : ZMod p → ℂ := fun ξ => ∑ x : ZMod p, (g x : ℂ) * e (x * ξ)
  have hF_sq : ∀ ξ : ZMod p, ((‖F ξ‖ ^ 2 : ℝ) : ℂ) =
      ∑ x : ZMod p, ∑ y : ZMod p, (g x : ℂ) * (g y : ℂ) * e ((x - y) * ξ) := by
    intro ξ
    have h1 : ((‖F ξ‖ ^ 2 : ℝ) : ℂ) = F ξ * star (F ξ) := by
      rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [h1]
    have hstarF : star (F ξ) = ∑ y : ZMod p, (g y : ℂ) * e ((-y) * ξ) := by
      dsimp only [F]
      rw [star_sum]
      apply sum_congr rfl; intro y _
      rw [star_mul, mul_comm, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def, he_conj]
      congr 1; ring
    rw [hstarF]
    dsimp only [F]
    rw [sum_mul]
    apply sum_congr rfl; intro x _
    rw [mul_sum]
    apply sum_congr rfl; intro y _
    have hadd : (x - y) * ξ = x * ξ + (-y) * ξ := by ring
    rw [hadd, he_add]; ring
  have hL2 : ∑ ξ : ZMod p, ‖F ξ‖ ^ 2 = (p : ℝ) * ∑ x : ZMod p, g x ^ 2 := by
    have hC : ((∑ ξ : ZMod p, ‖F ξ‖ ^ 2 : ℝ) : ℂ) = ((p : ℝ) * ∑ x : ZMod p, g x ^ 2 : ℝ) := by
      rw [Complex.ofReal_sum]
      simp_rw [hF_sq]
      rw [sum_comm]
      trans ∑ x : ZMod p, ∑ y : ZMod p, (g x : ℂ) * (g y : ℂ) * ∑ ξ : ZMod p, e ((x - y) * ξ)
      · apply sum_congr rfl; intro x _
        rw [sum_comm]
        apply sum_congr rfl; intro y _
        rw [mul_sum]
      · simp_rw [show ∀ z : ZMod p, ∑ ξ : ZMod p, e (z * ξ) = if z = 0 then (p : ℂ) else 0
            from fun z => zmod_orth z]
        simp_rw [sub_eq_zero, mul_ite, mul_zero]
        have : ∀ x : ZMod p, ∑ y : ZMod p, (if x = y then (g x : ℂ) * (g y : ℂ) * (p : ℂ) else 0) =
            (p : ℂ) * (g x : ℂ) ^ 2 := by
          intro x
          rw [sum_ite_eq univ x (fun y => (g x : ℂ) * (g y : ℂ) * (p : ℂ)), if_pos (mem_univ x)]
          ring
        simp_rw [this, ← mul_sum]
        push_cast; rfl
    exact Complex.ofReal_injective hC
  have hL4 : ∑ ξ : ZMod p, ‖F ξ‖ ^ 4 =
      (p : ℝ) * ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
        g x * g (x + h₁) * g (x + h₂) * g (x + h₁ + h₂) := by
    have hC : ((∑ ξ : ZMod p, ‖F ξ‖ ^ 4 : ℝ) : ℂ) =
        (((p : ℝ) * ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
          g x * g (x + h₁) * g (x + h₂) * g (x + h₁ + h₂) : ℝ) : ℂ) := by
      have hpow4 : ∀ ξ : ZMod p, ((‖F ξ‖ ^ 4 : ℝ) : ℂ) = ((‖F ξ‖ ^ 2 : ℝ) : ℂ) * ((‖F ξ‖ ^ 2 : ℝ) : ℂ) := by
        intro ξ; push_cast; ring
      rw [Complex.ofReal_sum]
      simp_rw [hpow4, hF_sq]
      have hexp : ∀ ξ : ZMod p,
          (∑ x₁ : ZMod p, ∑ y₁ : ZMod p, (g x₁ : ℂ) * (g y₁ : ℂ) * e ((x₁ - y₁) * ξ)) *
          (∑ x₂ : ZMod p, ∑ y₂ : ZMod p, (g x₂ : ℂ) * (g y₂ : ℂ) * e ((x₂ - y₂) * ξ)) =
          ∑ x₁ : ZMod p, ∑ y₁ : ZMod p, ∑ x₂ : ZMod p, ∑ y₂ : ZMod p,
            (g x₁ : ℂ) * (g y₁ : ℂ) * (g x₂ : ℂ) * (g y₂ : ℂ) * e ((x₁ - y₁ + x₂ - y₂) * ξ) := by
        intro ξ
        rw [sum_mul]; apply sum_congr rfl; intro x₁ _
        rw [sum_mul]; apply sum_congr rfl; intro y₁ _
        rw [mul_sum]; apply sum_congr rfl; intro x₂ _
        rw [mul_sum]; apply sum_congr rfl; intro y₂ _
        have : (x₁ - y₁ + x₂ - y₂) * ξ = (x₁ - y₁) * ξ + (x₂ - y₂) * ξ := by ring
        rw [this, he_add]; ring
      simp_rw [hexp]
      rw [sum_comm]
      trans ∑ x₁ : ZMod p, ∑ y₁ : ZMod p, ∑ x₂ : ZMod p, ∑ y₂ : ZMod p,
          (g x₁ : ℂ) * (g y₁ : ℂ) * (g x₂ : ℂ) * (g y₂ : ℂ) *
            ∑ ξ : ZMod p, e ((x₁ - y₁ + x₂ - y₂) * ξ)
      · apply sum_congr rfl; intro x₁ _
        rw [sum_comm]; apply sum_congr rfl; intro y₁ _
        rw [sum_comm]; apply sum_congr rfl; intro x₂ _
        rw [sum_comm]; apply sum_congr rfl; intro y₂ _
        rw [mul_sum]
      · simp_rw [show ∀ z : ZMod p, ∑ ξ : ZMod p, e (z * ξ) = if z = 0 then (p : ℂ) else 0
            from fun z => zmod_orth z]
        have hcol : ∀ x₁ y₁ x₂ : ZMod p,
            ∑ y₂ : ZMod p, (g x₁ : ℂ) * (g y₁ : ℂ) * (g x₂ : ℂ) * (g y₂ : ℂ) *
              (if x₁ - y₁ + x₂ - y₂ = 0 then (p : ℂ) else 0) =
            (p : ℂ) * ((g x₁ : ℂ) * (g y₁ : ℂ) * (g x₂ : ℂ) * (g (x₁ - y₁ + x₂) : ℂ)) := by
          intro x₁ y₁ x₂
          simp_rw [sub_eq_zero, mul_ite, mul_zero]
          rw [sum_ite_eq univ (x₁ - y₁ + x₂)]
          simp; ring
        simp_rw [hcol, ← mul_sum]
        push_cast
        congr 1
        -- Reindex (x₁, y₁, x₂) ↦ (x = y₁, h₁ = x₁ - y₁, h₂ = x₂ - y₁)
        rw [sum_comm]
        apply sum_congr rfl; intro x _
        rw [← Equiv.sum_comp (Equiv.addLeft x)]
        apply sum_congr rfl; intro h₁ _
        rw [← Equiv.sum_comp (Equiv.addLeft x)]
        apply sum_congr rfl; intro h₂ _
        have heq1 : x + h₁ - x + (x + h₂) = x + h₁ + h₂ := by ring
        change (g (x + h₁) : ℂ) * (g x : ℂ) * (g (x + h₂) : ℂ) * (g (x + h₁ - x + (x + h₂)) : ℂ) = _
        rw [heq1]; ring
    exact Complex.ofReal_injective hC
  have hne : (univ : Finset (ZMod p)).Nonempty := ⟨0, mem_univ _⟩
  obtain ⟨ξ₀, _, hmax⟩ := exists_max_image (univ : Finset (ZMod p)) (fun ξ => ‖F ξ‖ ^ 2) hne
  have hL4_le : ∑ ξ : ZMod p, ‖F ξ‖ ^ 4 ≤ ‖F ξ₀‖ ^ 2 * ∑ ξ : ZMod p, ‖F ξ‖ ^ 2 := by
    rw [mul_sum]
    apply sum_le_sum; intro ξ _
    have hm : ‖F ξ‖ ^ 2 ≤ ‖F ξ₀‖ ^ 2 := hmax ξ (mem_univ _)
    have hnn : 0 ≤ ‖F ξ‖ ^ 2 := sq_nonneg _
    have h4 : ‖F ξ‖ ^ 4 = ‖F ξ‖ ^ 2 * ‖F ξ‖ ^ 2 := by ring
    rw [h4]
    exact mul_le_mul_of_nonneg_right hm hnn
  have hg2 : ∑ x : ZMod p, g x ^ 2 ≤ (p : ℝ) := by
    calc ∑ x : ZMod p, g x ^ 2 ≤ ∑ _x : ZMod p, (1 : ℝ) := by
          apply sum_le_sum; intro x _
          have := sq_le_sq.mpr (show |g x| ≤ |(1 : ℝ)| by simpa using hg x)
          simpa using this
      _ = (p : ℝ) := by simp
  have hbound : (p : ℝ) * ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
      g x * g (x + h₁) * g (x + h₂) * g (x + h₁ + h₂) ≤ (p : ℝ) * ((p : ℝ) * ‖F ξ₀‖ ^ 2) := by
    rw [← hL4]
    calc ∑ ξ : ZMod p, ‖F ξ‖ ^ 4 ≤ ‖F ξ₀‖ ^ 2 * ∑ ξ : ZMod p, ‖F ξ‖ ^ 2 := hL4_le
      _ = ‖F ξ₀‖ ^ 2 * ((p : ℝ) * ∑ x : ZMod p, g x ^ 2) := by rw [hL2]
      _ ≤ ‖F ξ₀‖ ^ 2 * ((p : ℝ) * (p : ℝ)) := by
          apply mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hg2 hppos.le) (sq_nonneg _)
      _ = (p : ℝ) * ((p : ℝ) * ‖F ξ₀‖ ^ 2) := by ring
  exact ⟨ξ₀, le_of_mul_le_mul_left hbound hppos⟩

theorem test_37643_H1 :
    ∀ (p : ℕ) [Fact p.Prime] (f : ZMod p → ℝ), (∀ x, |f x| ≤ 1) →
      ∃ ξ : ZMod p → ZMod p,
        ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
          f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) *
          f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃) ≤
        (p : ℝ) * ∑ h : ZMod p,
          ‖∑ x : ZMod p, ((f x * f (x + h) : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2 := by
  intro p _ f hf
  have hchoice : ∀ h : ZMod p, ∃ ξ₀ : ZMod p,
      ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
        (f x * f (x + h)) * (f (x + h₁) * f (x + h₁ + h)) *
        (f (x + h₂) * f (x + h₂ + h)) * (f (x + h₁ + h₂) * f (x + h₁ + h₂ + h)) ≤
      (p : ℝ) * ‖∑ x : ZMod p, ((f x * f (x + h) : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (((x * ξ₀).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2 := by
    intro h
    have hg : ∀ x, |f x * f (x + h)| ≤ 1 := by
      intro x; rw [abs_mul]
      calc |f x| * |f (x + h)| ≤ 1 * 1 := mul_le_mul (hf x) (hf (x + h)) (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    simpa [add_assoc] using four_fold_parseval (fun x => f x * f (x + h)) hg
  choose ξ hξ using hchoice
  refine ⟨ξ, ?_⟩
  rw [mul_sum]
  have hreord : ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
        f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) *
        f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃) =
      ∑ h : ZMod p, ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
        (f x * f (x + h)) * (f (x + h₁) * f (x + h₁ + h)) *
        (f (x + h₂) * f (x + h₂ + h)) * (f (x + h₁ + h₂) * f (x + h₁ + h₂ + h)) := by
    trans ∑ x : ZMod p, ∑ h : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
        (f x * f (x + h)) * (f (x + h₁) * f (x + h₁ + h)) *
        (f (x + h₂) * f (x + h₂ + h)) * (f (x + h₁ + h₂) * f (x + h₁ + h₂ + h))
    · apply sum_congr rfl; intro x _
      trans ∑ h₁ : ZMod p, ∑ h : ZMod p, ∑ h₂ : ZMod p,
          (f x * f (x + h)) * (f (x + h₁) * f (x + h₁ + h)) *
          (f (x + h₂) * f (x + h₂ + h)) * (f (x + h₁ + h₂) * f (x + h₁ + h₂ + h))
      · apply sum_congr rfl; intro h₁ _
        rw [sum_comm]
        apply sum_congr rfl; intro h _
        apply sum_congr rfl; intro h₂ _
        ring
      · rw [sum_comm]
    · rw [sum_comm]
  rw [hreord]
  exact sum_le_sum fun h _ => hξ h

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H1_R2.H1 := test_37643_H1
