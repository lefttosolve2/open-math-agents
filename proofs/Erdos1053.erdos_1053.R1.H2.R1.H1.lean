import OMAReductions.R_Erdos1053_erdos_1053_R1_H2_R1

/-! A logarithmic moment estimate for the reciprocal divisors. -/

open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma

private theorem dyadic (t : ℕ) (s : Finset ℕ)
    (hs : ∀ d ∈ s, 0 < d ∧ d ≤ 2 ^ t) :
    ∑ d ∈ s, Λ d / (d : ℝ) ≤ 12 * t := by
  induction t generalizing s with
  | zero =>
    have h : ∀ d ∈ s, Λ d / (d : ℝ) = 0 := by
      intro d hd
      have := hs d hd
      simp only [pow_zero] at this
      simp [show d = 1 by omega]
    simp [sum_eq_zero h]
  | succ t ih =>
    rw [← sum_filter_add_sum_filter_not s (fun d => d ≤ 2 ^ t)]
    push_cast
    rw [mul_add, mul_one]
    refine add_le_add (ih _ fun d hd => ⟨(hs d (mem_filter.mp hd).1).1,
      (mem_filter.mp hd).2⟩) ?_
    let u := s.filter fun d => ¬ d ≤ 2 ^ t
    have hu : u ⊆ Ioc 0 (2 ^ (t+1)) := fun d hd =>
      mem_Ioc.mpr (hs d (mem_filter.mp hd).1)
    have hp := Chebyshev.psi_le_const_mul_self
      (x := ((2 ^ (t+1) : ℕ) : ℝ)) (by positivity)
    rw [Chebyshev.psi, Nat.floor_natCast] at hp
    calc
      _ ≤ ∑ d ∈ u, Λ d / (2 : ℝ)^t := by
        apply sum_le_sum
        intro d hd
        exact div_le_div_of_nonneg_left vonMangoldt_nonneg (by positivity)
          (by exact_mod_cast (le_of_not_ge (mem_filter.mp hd).2 : 2 ^ t ≤ d))
      _ ≤ 12 := by
        rw [← sum_div, div_le_iff₀ (by positivity)]
        refine (sum_le_sum_of_subset_of_nonneg hu (fun _ _ _ => vonMangoldt_nonneg)).trans
          (hp.trans ?_)
        push_cast
        rw [pow_succ, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
        push_cast
        rw [← mul_assoc, mul_right_comm _ ((2 : ℝ)^t)]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        linarith [Real.log_two_lt_d9]

private theorem moment (x : ℕ) (hx : 0 < x) :
    ∑ d ∈ x.divisors, Real.log d / (d : ℝ) ≤
      (∑ a ∈ x.divisors, Λ a / (a : ℝ)) * ∑ d ∈ x.divisors, (d : ℝ)⁻¹ := by
  have he (d : ℕ) (hd : d ∈ x.divisors) :
      d.divisors = x.divisors.filter (fun a => a ∣ d) := by
    ext a
    have h := Nat.mem_divisors.mp hd
    have hd0 := (Nat.pos_of_mem_divisors hd).ne'
    simp only [Nat.mem_divisors, mem_filter]
    exact ⟨fun ha => ⟨⟨ha.1.trans h.1, hx.ne'⟩, ha.1⟩, fun ha => ⟨ha.2, hd0⟩⟩
  calc
    _ = ∑ d ∈ x.divisors, ∑ a ∈ x.divisors, if a ∣ d then Λ a / (d : ℝ) else 0 := by
      apply sum_congr rfl
      intro d hd
      rw [← sum_filter, ← he d hd, ← sum_div, vonMangoldt_sum]
    _ ≤ _ := by
      rw [sum_comm, sum_mul]
      apply sum_le_sum
      intro a ha
      rw [← sum_filter, mul_sum]
      let u := x.divisors.filter fun d => a ∣ d
      have sub : u.image (fun d => d / a) ⊆ x.divisors := by
        intro b hb
        obtain ⟨d, hd, rfl⟩ := mem_image.mp hb
        obtain ⟨h, h'⟩ := mem_filter.mp hd
        exact Nat.mem_divisors.mpr ⟨(Nat.div_dvd_of_dvd h').trans
          (Nat.mem_divisors.mp h).1, hx.ne'⟩
      have inj : Set.InjOn (fun d => d / a) (↑u : Set ℕ) := by
        intro d hd e heq h
        simpa only [Nat.div_mul_cancel (mem_filter.mp hd).2,
          Nat.div_mul_cancel (mem_filter.mp heq).2] using congrArg (· * a) h
      refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => by
        have := vonMangoldt_nonneg (n := a)
        positivity))
      rw [sum_image inj]
      apply sum_le_sum
      intro d hd
      have ha0 : (a : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors ha).ne'
      rw [Nat.cast_div (mem_filter.mp hd).2 ha0, inv_div, div_mul_div_cancel₀ ha0]

private theorem weightBound (t x : ℕ) (ht : 1 ≤ t) (hx : 0 < x)
    (h : x ≤ 2 ^ (2 ^ t)) :
    ∑ d ∈ x.divisors, Λ d / (d : ℝ) ≤ 13 * t := by
  rw [← sum_filter_add_sum_filter_not x.divisors (fun d => d ≤ 2 ^ t)]
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  refine le_trans (add_le_add (dyadic t _ fun d hd =>
    ⟨Nat.pos_of_mem_divisors (mem_filter.mp hd).1, (mem_filter.mp hd).2⟩)
    (show ∑ d ∈ x.divisors with ¬ d ≤ 2 ^ t, Λ d / (d : ℝ) ≤ 1 from ?_)) (by linarith)
  calc
    _ ≤ ∑ d ∈ x.divisors with ¬ d ≤ 2 ^ t, Λ d / (2 : ℝ)^t := by
      apply sum_le_sum
      intro d hd
      exact div_le_div_of_nonneg_left vonMangoldt_nonneg (by positivity)
        (by exact_mod_cast (le_of_not_ge (mem_filter.mp hd).2 : 2 ^ t ≤ d))
    _ ≤ 1 := by
      rw [← sum_div, div_le_iff₀ (by positivity), one_mul]
      refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun _ _ _ => vonMangoldt_nonneg)).trans ?_
      rw [vonMangoldt_sum]
      refine (Real.log_le_log (by positivity) (show (x : ℝ) ≤ ↑(2 ^ (2 ^ t) : ℕ)
        by exact_mod_cast h)).trans ?_
      push_cast
      rw [Real.log_pow]
      push_cast
      exact mul_le_of_le_one_right (by positivity) (by linarith [Real.log_two_lt_d9])

theorem OMA.solution : OMA.R_Erdos1053_erdos_1053_R1_H2_R1.H1 := by
  refine ⟨130, ?_⟩
  intro t x ht hx h
  let N := 2 ^ (64 * t)
  let S := ∑ d ∈ x.divisors, (d : ℝ)⁻¹
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hN : Real.log (N : ℝ) = 64 * t * Real.log 2 := by
    dsimp [N]
    push_cast
    rw [Real.log_pow]
    push_cast
    ring
  have small : ∑ d ∈ x.divisors with d ≤ N, (d : ℝ)⁻¹ ≤ 65 * t := by
    have sub : (x.divisors.filter fun d => d ≤ N) ⊆ Icc 1 N := by
      intro d hd
      exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors (mem_filter.mp hd).1,
        (mem_filter.mp hd).2⟩
    refine (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)).trans ?_
    have hh := harmonic_le_one_add_log N
    rw [harmonic_eq_sum_Icc] at hh
    push_cast at hh
    rw [hN] at hh
    nlinarith [mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le
      (show (0 : ℝ) ≤ t by positivity)]
  have large : 32 * (t : ℝ) * (∑ d ∈ x.divisors with ¬ d ≤ N, (d : ℝ)⁻¹) ≤
      13 * t * S := by
    refine le_trans ?_ ((moment x hx).trans (mul_le_mul_of_nonneg_right
      (weightBound t x ht hx h) (show 0 ≤ S by unfold S; positivity)))
    rw [mul_sum]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
      (filter_subset (fun d => ¬ d ≤ N) x.divisors) (fun d hd _ =>
        div_nonneg (Real.log_nonneg (by exact_mod_cast Nat.pos_of_mem_divisors hd))
          (by positivity)))
    apply sum_le_sum
    intro d hd
    rw [← div_eq_mul_inv]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hNd : N ≤ d := le_of_not_ge (mem_filter.mp hd).2
    refine le_trans ?_ (Real.log_le_log (show (0 : ℝ) < N by unfold N; positivity)
      (by exact_mod_cast hNd : (N : ℝ) ≤ d))
    rw [hN]
    nlinarith [mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le
      (show (0 : ℝ) ≤ t by positivity)]
  have bound : S ≤ 130 * t := by
    have eq : S = _ := (sum_filter_add_sum_filter_not x.divisors
      (fun d => d ≤ N) (fun d => (d : ℝ)⁻¹)).symm
    apply le_of_mul_le_mul_left _ (show (0 : ℝ) < t by linarith)
    nlinarith [mul_le_mul_of_nonneg_left small (show (0 : ℝ) ≤ t by positivity),
      congrArg (fun z : ℝ => (t : ℝ) * z) eq]
  have hs : (σ 1 x : ℝ) = S * x := by
    rw [sigma_eq_sum_div]
    push_cast
    unfold S
    rw [sum_mul]
    apply sum_congr rfl
    intro d hd
    rw [Nat.cast_div (Nat.mem_divisors.mp hd).1
      (by exact_mod_cast (Nat.pos_of_mem_divisors hd).ne'), div_eq_mul_inv, mul_comm, pow_one]
  exact_mod_cast hs.le.trans (mul_le_mul_of_nonneg_right bound (Nat.cast_nonneg x))
