import OMAStatements.S_mo_208877
import Mathlib

namespace OMA.P208877

open OMA.S_mo_208877 Complex

theorem prim (n : ℕ) (hn : 0 < n) : IsPrimitiveRoot (ω n) n := by
  have h := (Complex.isPrimitiveRoot_exp n hn.ne').inv
  have e : ω n = (Complex.exp (2 * Real.pi * Complex.I / n))⁻¹ := by
    rw [ω, ← Complex.exp_neg]; congr 1; ring
  rw [e]; exact h

theorem conj_ω (n : ℕ) (hn : 0 < n) : (starRingEnd ℂ) (ω n) = (ω n)⁻¹ := by
  have h1 : ‖ω n‖ = 1 := (prim n hn).norm'_eq_one hn.ne'
  have h2 : ω n * (starRingEnd ℂ) (ω n) = 1 := by
    rw [RCLike.mul_conj, h1]; simp
  exact (eq_inv_of_mul_eq_one_right h2)

theorem ortho (n : ℕ) (hn : 0 < n) (t t' : Fin n) :
    ∑ s : Fin n, ω n ^ ((t : ℕ) * (s : ℕ)) * (starRingEnd ℂ) (ω n ^ ((t' : ℕ) * (s : ℕ))) =
      if t = t' then (n : ℂ) else 0 := by
  set z := ω n ^ (t : ℕ) * (ω n)⁻¹ ^ (t' : ℕ) with hz
  have hterm : ∀ s : ℕ, ω n ^ ((t : ℕ) * s) * (starRingEnd ℂ) (ω n ^ ((t' : ℕ) * s)) = z ^ s := by
    intro s
    rw [map_pow, conj_ω n hn, hz, mul_pow, ← pow_mul, ← pow_mul]
  rw [Finset.sum_congr rfl (fun (s : Fin n) _ => hterm (s : ℕ))]
  rw [Fin.sum_univ_eq_sum_range (fun s => z ^ s) n]
  have hp := prim n hn
  split_ifs with h
  · subst h
    have : z = 1 := by rw [hz, inv_pow, mul_inv_cancel₀ (pow_ne_zero _ (hp.ne_zero hn.ne'))]
    simp [this]
  · have hz1 : z ≠ 1 := by
      intro e
      rw [hz, inv_pow, mul_inv_eq_one₀ (pow_ne_zero _ (hp.ne_zero hn.ne'))] at e
      exact h (Fin.ext (hp.pow_inj t.2 t'.2 e))
    rw [geom_sum_eq hz1]
    have : z ^ n = 1 := by
      rw [hz, mul_pow, ← pow_mul, ← pow_mul, mul_comm (t : ℕ), mul_comm (t' : ℕ), pow_mul, pow_mul,
        inv_pow, hp.pow_eq_one]
      simp
    rw [this]; simp

theorem parseval (n : ℕ) (hn : 0 < n) (x : Fin n → ℂ) :
    ∑ s : Fin n, ‖dft n x s‖ ^ 2 = n * ∑ t : Fin n, ‖x t‖ ^ 2 := by
  have key : ((∑ s : Fin n, ‖dft n x s‖ ^ 2 : ℝ) : ℂ) = ((n * ∑ t : Fin n, ‖x t‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    simp_rw [← Complex.mul_conj']
    simp only [dft, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro t _
    rw [Finset.sum_comm]
    have e : ∀ y : Fin n, ∑ s : Fin n, ω n ^ ((s : ℕ) * (y : ℕ)) * x y *
        ((starRingEnd ℂ) (ω n ^ ((s : ℕ) * (t : ℕ))) * (starRingEnd ℂ) (x t)) =
        x y * (starRingEnd ℂ) (x t) * (if y = t then (n : ℂ) else 0) := by
      intro y
      rw [← ortho n hn y t, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      rw [mul_comm (s : ℕ) (y : ℕ), mul_comm (s : ℕ) (t : ℕ)]
      ring
    rw [Finset.sum_congr rfl (fun y _ => e y)]
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    ring
  exact_mod_cast key

end OMA.P208877

open OMA.S_mo_208877 OMA.P208877 in
theorem OMA.solution : type_of% @OMA.S_mo_208877.main := by
  intro n hn
  have part2 : ∀ x : Fin n → ℂ, ∃ s : Fin n, Real.sqrt (∑ t, ‖x t‖ ^ 2) ≤ ‖dft n x s‖ := by
    intro x
    by_contra hcon
    push Not at hcon
    have hlt : ∀ s : Fin n, ‖dft n x s‖ ^ 2 < ∑ t, ‖x t‖ ^ 2 := by
      intro s
      have h1 := hcon s
      have h0 : 0 ≤ ‖dft n x s‖ := norm_nonneg _
      have hS : 0 ≤ ∑ t, ‖x t‖ ^ 2 := Finset.sum_nonneg (fun t _ => sq_nonneg _)
      calc ‖dft n x s‖ ^ 2 < (Real.sqrt (∑ t, ‖x t‖ ^ 2)) ^ 2 := by
            exact pow_lt_pow_left₀ h1 h0 (by norm_num)
        _ = ∑ t, ‖x t‖ ^ 2 := Real.sq_sqrt hS
    have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    have := Finset.sum_lt_sum_of_nonempty hne (fun s _ => hlt s)
    rw [parseval n hn x] at this
    simp at this
  refine ⟨ortho n hn, part2, fun x hx => ?_⟩
  obtain ⟨s, hs⟩ := part2 x
  refine ⟨s, le_trans (le_of_eq ?_) hs⟩
  congr 1
  have : ∀ t, ‖x t‖ ^ 2 = 1 := by
    intro t; rcases hx t with h | h <;> simp [h]
  simp [this]
