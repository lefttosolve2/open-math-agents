import OMAReductions.R_aist_apn_x3_trace_ccz_permutation_R1_H1_R1_H2_R1_H2_R1

/-!
# Proof of `aist-apn-x3-trace-ccz-permutation.R1.H1.R1.H2.R1.H2.R1.H1`

Proves that any Walsh zero `(u, v)` of `F n a` with `Tr(v * a⁻¹) = 0` and `v ≠ 0` must have
`v` a cube in `GaloisField 2 n`.
-/

open OMA.S_aist_apn_x3_trace_ccz_permutation

theorem OMA.solution : OMA.R_aist_apn_x3_trace_ccz_permutation_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro n _ _ a u v ha hv htr_va hw
  let F2n := GaloisField 2 n
  let s : ZMod 2 → ℤ := fun b => if b = 0 then 1 else -1
  have hs_add : ∀ b₁ b₂ : ZMod 2, s b₁ * s b₂ = s (b₁ + b₂) := by
    intro b₁ b₂
    match b₁, b₂ with
    | 0, 0 => rfl
    | 0, 1 => rfl
    | 1, 0 => rfl
    | 1, 1 => rfl
  let q : F2n → ZMod 2 := fun x => Algebra.trace (ZMod 2) F2n (u * x + v * x ^ 3)
  have hq_eq : ∀ x : F2n,
      Algebra.trace (ZMod 2) F2n (u * x + v * F n a x) = q x := by
    intro x
    have hF : u * x + v * F n a x =
        (u * x + v * x ^ 3) + Algebra.trace (ZMod 2) F2n (a ^ 3 * x ^ 9) • (v * a⁻¹) := by
      simp only [F, tr, Algebra.smul_def]
      ring
    rw [hF, map_add, map_smul, htr_va, smul_zero, add_zero]
  have hw_q : (∑ x : F2n, s (q x)) = 0 := by
    simpa [s, hq_eq] using hw
  have hsq : (∑ h : F2n, ∑ x : F2n, s (q x + q (x + h))) = 0 := by
    have h1 : (∑ x : F2n, s (q x)) * (∑ y : F2n, s (q y)) = 0 := by
      rw [hw_q, mul_zero]
    rw [Finset.sum_mul_sum] at h1
    rw [← h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Fintype.sum_bijective (fun h : F2n => x + h) (Equiv.addLeft x).bijective
      _ _ (fun h => rfl)]
    refine Finset.sum_congr rfl fun h _ => ?_
    exact (hs_add (q x) (q (x + h))).symm
  have h2 : (2 : F2n) = 0 := CharTwo.two_eq_zero
  have hchar2 : ∀ x : F2n, x + x = 0 := fun x => CharTwo.add_self_eq_zero x
  have htr_sq : ∀ y : F2n,
      Algebra.trace (ZMod 2) F2n (y ^ 2) = Algebra.trace (ZMod 2) F2n y := by
    intro y
    have := Algebra.trace_pow_char (ZMod 2) F2n 2 y
    simpa using this
  have hq_diff : ∀ x h : F2n,
      q x + q (x + h) =
        q h + Algebra.trace (ZMod 2) F2n ((v * h + v ^ 2 * h ^ 4) * x ^ 2) := by
    intro x h
    have hexp : (u * x + v * x ^ 3) + (u * (x + h) + v * (x + h) ^ 3) =
        (u * h + v * h ^ 3) + (v * x ^ 2 * h + v * x * h ^ 2) := by
      calc (u * x + v * x ^ 3) + (u * (x + h) + v * (x + h) ^ 3)
          = (u * h + v * h ^ 3) + (v * x ^ 2 * h + v * x * h ^ 2) +
              2 * (u * x + v * x ^ 3 + v * x ^ 2 * h + v * x * h ^ 2) := by ring
        _ = (u * h + v * h ^ 3) + (v * x ^ 2 * h + v * x * h ^ 2) := by
              rw [h2, zero_mul, add_zero]
    have htr1 := congrArg (Algebra.trace (ZMod 2) F2n) hexp
    simp only [q, map_add] at htr1 ⊢
    rw [htr1]
    congr 1
    have hsq_term : Algebra.trace (ZMod 2) F2n (v * x * h ^ 2) =
        Algebra.trace (ZMod 2) F2n (v ^ 2 * h ^ 4 * x ^ 2) := by
      rw [← htr_sq (v * x * h ^ 2)]
      congr 1
      ring
    rw [hsq_term, ← map_add]
    congr 1
    ring
  by_contra hnocube
  have hcoeff_ne : ∀ h : F2n, h ≠ 0 → v * h + v ^ 2 * h ^ 4 ≠ 0 := by
    intro h hh heq
    have hfac : v * h * (1 + v * h ^ 3) = 0 := by
      calc v * h * (1 + v * h ^ 3) = v * h + v ^ 2 * h ^ 4 := by ring
        _ = 0 := heq
    rcases mul_eq_zero.mp hfac with hvh | h13
    · rcases mul_eq_zero.mp hvh with rfl | rfl
      · exact hv rfl
      · exact hh rfl
    · have h13' : v * h ^ 3 = 1 := by
        have := congrArg (· + (1 : F2n)) h13
        simpa [add_assoc, hchar2] using this
      apply hnocube
      refine ⟨h⁻¹, ?_⟩
      calc v = v * h ^ 3 * (h⁻¹) ^ 3 := by
              rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hh, one_pow, mul_one]
        _ = (h⁻¹) ^ 3 := by rw [h13', one_mul]
  have hsq_bij : Function.Bijective (fun x : F2n => x ^ 2) := by
    refine (Fintype.bijective_iff_injective_and_card (fun x : F2n => x ^ 2)).mpr ⟨?_, rfl⟩
    intro x₁ x₂ hx
    have hsub : (x₁ + x₂) ^ 2 = 0 := by
      calc (x₁ + x₂) ^ 2 = x₁ ^ 2 + x₂ ^ 2 + 2 * (x₁ * x₂) := by ring
        _ = x₁ ^ 2 + x₂ ^ 2 := by rw [h2, zero_mul, add_zero]
        _ = x₂ ^ 2 + x₂ ^ 2 := by rw [hx]
        _ = 0 := hchar2 _
    have hx12 : x₁ + x₂ = 0 := pow_eq_zero hsub
    have := congrArg (· + x₂) hx12
    simpa [add_assoc, hchar2] using this
  have hinner_zero : ∀ h : F2n, h ≠ 0 → (∑ x : F2n, s (q x + q (x + h))) = 0 := by
    intro h hh
    let w := v * h + v ^ 2 * h ^ 4
    have hw_ne : w ≠ 0 := hcoeff_ne h hh
    have hsum1 : (∑ x : F2n, s (q x + q (x + h))) =
        s (q h) * ∑ x : F2n, s (Algebra.trace (ZMod 2) F2n (w * x ^ 2)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hq_diff x h, ← hs_add]
    rw [hsum1]
    have hsum2 : (∑ x : F2n, s (Algebra.trace (ZMod 2) F2n (w * x ^ 2))) =
        ∑ y : F2n, s (Algebra.trace (ZMod 2) F2n (w * y)) :=
      Fintype.sum_bijective (fun x : F2n => x ^ 2) hsq_bij
        (fun x : F2n => s (Algebra.trace (ZMod 2) F2n (w * x ^ 2)))
        (fun y : F2n => s (Algebra.trace (ZMod 2) F2n (w * y)))
        (fun _ => rfl)
    rw [hsum2]
    obtain ⟨z, hz⟩ := Algebra.trace_surjective (ZMod 2) F2n 1
    let y₀ := w⁻¹ * z
    have hy₀ : Algebra.trace (ZMod 2) F2n (w * y₀) = 1 := by
      simp [y₀, ← mul_assoc, mul_inv_cancel₀ hw_ne, hz]
    have hbal : (∑ y : F2n, s (Algebra.trace (ZMod 2) F2n (w * y))) = 0 := by
      have hshift : (∑ y : F2n, s (Algebra.trace (ZMod 2) F2n (w * y))) =
          ∑ y : F2n, s (Algebra.trace (ZMod 2) F2n (w * (y + y₀))) :=
        (Fintype.sum_bijective (fun y : F2n => y + y₀) (Equiv.addRight y₀).bijective
          _ _ (fun _ => rfl)).symm
      have hneg : (∑ y : F2n, s (Algebra.trace (ZMod 2) F2n (w * (y + y₀)))) =
          -(∑ y : F2n, s (Algebra.trace (ZMod 2) F2n (w * y))) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [mul_add, map_add, hy₀]
        match h : Algebra.trace (ZMod 2) F2n (w * y) with
        | 0 => simp [s]; decide
        | 1 => simp [s]; decide
      omega
    rw [hbal, mul_zero]
  have hzero_term : (∑ x : F2n, s (q x + q (x + 0))) = (Fintype.card F2n : ℤ) := by
    have : ∀ x : F2n, s (q x + q (x + 0)) = (1 : ℤ) := by
      intro x
      rw [add_zero]
      have : q x + q x = 0 := CharTwo.add_self_eq_zero (q x)
      rw [this]
      rfl
    simp [this]
  have hsum_all : (∑ h : F2n, ∑ x : F2n, s (q x + q (x + h))) = (Fintype.card F2n : ℤ) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F2n))]
    have hrest : (∑ h ∈ Finset.univ.erase (0 : F2n), ∑ x : F2n, s (q x + q (x + h))) = 0 := by
      refine Finset.sum_eq_zero fun h hh => ?_
      exact hinner_zero h (Finset.ne_of_mem_erase hh)
    rw [hrest, add_zero, hzero_term]
  rw [hsq] at hsum_all
  have hpos : (0 : ℤ) < Fintype.card F2n := by exact_mod_cast Fintype.card_pos
  omega
