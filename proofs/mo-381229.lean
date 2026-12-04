import OMAStatements.S_mo_381229
import Mathlib

open ArithmeticFunction OMA.S_mo_381229 Filter Topology
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

private theorem candidate_inverse (f : ArithmeticFunction ℂ) (h1 : f 1 = 1)
    (hmul : ∀ a b : ℕ, f (a * b) = f a * f b) :
    f * f.pmul (μ : ArithmeticFunction ℂ) = 1 := by
  ext n
  rw [ArithmeticFunction.mul_apply]
  calc
    _ = ∑ xy ∈ n.divisorsAntidiagonal, f n * (μ : ArithmeticFunction ℂ) xy.2 := by
      apply Finset.sum_congr rfl
      intro xy hxy
      rw [ArithmeticFunction.pmul_apply, ← mul_assoc, ← hmul, (Nat.mem_divisorsAntidiagonal.mp hxy).1]
    _ = f n * ((ζ : ArithmeticFunction ℂ) * μ) n := by
      rw [ArithmeticFunction.mul_apply, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro xy hxy
      simp [Nat.left_ne_zero_of_mem_divisorsAntidiagonal hxy]
    _ = _ := by
      rw [coe_zeta_mul_coe_moebius]
      by_cases h : n = 1 <;> simp [h, h1]

private noncomputable def fbad : ArithmeticFunction ℂ :=
  ⟨fun n => if n = 1 then 1 else if n = 2 then 2 else 0, by simp⟩

private theorem inverse_on_powers (g : ArithmeticFunction ℂ) (hg : fbad * g = 1)
    (k : ℕ) : g (2 ^ k) = (-2) ^ k := by
  induction k with
  | zero =>
      have h := congrArg (fun v : ArithmeticFunction ℂ => v 1) hg
      change (fbad * g) 1 = (1 : ArithmeticFunction ℂ) 1 at h
      rw [ArithmeticFunction.mul_apply_one, ArithmeticFunction.one_one] at h
      simpa [fbad] using h
  | succ k ih =>
      let n := 2 ^ (k + 1)
      have hn : n = 2 * 2 ^ k := by simp [n, pow_succ']
      have hgt : 1 < n := by
        rw [hn]
        have : 0 < (2 : ℕ)^k := by positivity
        omega
      have h := congrArg (fun v : ArithmeticFunction ℂ => v n) hg
      rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply_ne hgt.ne'] at h
      have hsub : ({(1, n), (2, 2 ^ k)} : Finset (ℕ × ℕ)) ⊆ n.divisorsAntidiagonal := by
        intro p hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl <;> simp [Nat.mem_divisorsAntidiagonal, hn]
      rw [← Finset.sum_subset hsub (fun p hp hnot => ?_)] at h
      · have hne : (1, n) ≠ (2, 2 ^ k) := by simp
        simp [Finset.sum_insert, hne, fbad, ih] at h
        change g n = (-2) ^ (k + 1)
        rw [pow_succ']
        linear_combination h
      · have hp₁ : p.1 ≠ 1 := by
          intro he
          apply hnot
          have hm := (Nat.mem_divisorsAntidiagonal.mp hp).1
          simp [he] at hm
          exact Finset.mem_insert.mpr (Or.inl (Prod.ext he hm))
        have hp₂ : p.1 ≠ 2 := by
          intro he
          apply hnot
          have hm := (Nat.mem_divisorsAntidiagonal.mp hp).1
          rw [he, hn] at hm
          have he₂ : p.2 = 2 ^ k := by omega
          exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Prod.ext he he₂)))
        simp [fbad, hp₁, hp₂]

theorem OMA.solution : type_of% @OMA.S_mo_381229.main := by
  constructor
  · intro f g hf hmul hg hs
    have he : g = f.pmul (μ : ArithmeticFunction ℂ) := by
      calc
        g = g * (f * f.pmul (μ : ArithmeticFunction ℂ)) := by rw [candidate_inverse f hf hmul, mul_one]
        _ = _ := by rw [← mul_assoc, mul_comm g f, hg, one_mul]
    rw [he]
    apply hs.of_nonneg_of_le (fun _ => norm_nonneg _)
    intro n
    simp only [ArithmeticFunction.pmul_apply, norm_mul, intCoe_apply, Complex.norm_intCast]
    exact mul_le_of_le_one_right (norm_nonneg _) (by exact_mod_cast abs_moebius_le_one (n := n))
  · have hf1 : fbad 1 = 1 := by simp [fbad]
    obtain ⟨u, hu⟩ := ArithmeticFunction.isUnit_iff_isUnit_apply_one.mpr (by rw [hf1]; exact isUnit_one)
    let g : ArithmeticFunction ℂ := ↑u⁻¹
    have hg : fbad * g = 1 := by rw [← hu]; exact Units.mul_inv u
    refine ⟨fbad, g, hg, ?_, ?_⟩
    · apply summable_of_ne_finset_zero (s := ({1, 2} : Finset ℕ))
      intro n hn
      have hne : n ≠ 1 ∧ n ≠ 2 := by simpa using hn
      simp [fbad, hne.1, hne.2]
    · intro hs
      have hp : Tendsto (fun k : ℕ => (2 : ℕ)^k) atTop atTop :=
        tendsto_pow_atTop_atTop_of_one_lt (by decide)
      have hz := hs.tendsto_atTop_zero.comp hp
      have hz' : ∀ᶠ k : ℕ in atTop, ‖g ((2 : ℕ)^k)‖ < 1 :=
        hz.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
      obtain ⟨k, hk⟩ := hz'.exists
      rw [inverse_on_powers g hg, norm_pow, norm_neg, Complex.norm_ofNat] at hk
      exact (not_lt_of_ge (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))) hk
