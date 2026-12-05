import OMAStatements.S_arxiv_2608_08902
import Mathlib

/-!
Fourier inversion on the units modulo N: orthogonality of Dirichlet characters gives
ω b = φ(N)⁻¹ * ∑ χ, coefficient ω χ * χ b for every b (non-units on both sides vanish).
Substituting inside the divisor sums writes term c s ω as a finite linear combination of the
sequences term c s χ, which gives summability and the value of the series.
For opposite parities, reindexing the coefficient sum by a ↦ -a shows it equals its negative.
-/

open OMA.S_arxiv_2608_08902 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2608_08902.main := by
  intro N _ ω c s hω
  refine ⟨fun hs => ?_, fun χ h => ?_⟩
  · have hφ : (N.totient : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))).ne'
    have hinv : ∀ b : ZMod N,
        ω b = (N.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ N, coefficient ω χ * χ b := by
      intro b
      have hrow : ∀ a : ZMod N, ω a * ∑ χ : DirichletCharacter ℂ N, χ⁻¹ a * χ b =
          if a = b then ω b * N.totient else 0 := by
        intro a
        by_cases ha : IsUnit a
        · have h1 : ∀ χ : DirichletCharacter ℂ N, χ⁻¹ a = χ a⁻¹ := by
            intro χ
            rw [MulChar.inv_apply_eq_inv']
            exact inv_eq_of_mul_eq_one_left
              (by rw [← map_mul, ZMod.inv_mul_of_unit a ha, map_one])
          simp only [h1]
          rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ ha b]
          split_ifs with hab
          · rw [hab]
          · rw [mul_zero]
        · rw [hω a ha, zero_mul]
          split_ifs with hab
          · rw [← hab, hω a ha, zero_mul]
          · rfl
      have hsum : ∑ χ : DirichletCharacter ℂ N, coefficient ω χ * χ b = ω b * N.totient := by
        simp only [coefficient, Finset.sum_mul]
        rw [Finset.sum_comm]
        simp only [mul_assoc, ← Finset.mul_sum, hrow]
        simp
      rw [hsum, inv_mul_eq_div, mul_div_assoc, div_self hφ, mul_one]
    have hterm : ∀ m, term c s ω m =
        (N.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ N, coefficient ω χ * term c s χ m := by
      intro m
      simp only [term, Finset.mul_sum]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [hinv (d : ZMod N)]
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun χ _ => ?_
      ring
    have hfun : term c s ω = fun m =>
        (N.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ N, coefficient ω χ * term c s χ m :=
      funext hterm
    have hsumm : Summable (fun m =>
        ∑ χ : DirichletCharacter ℂ N, coefficient ω χ * term c s χ m) :=
      summable_sum fun χ _ => (hs χ).mul_left _
    refine ⟨by rw [hfun]; exact hsumm.mul_left _, ?_⟩
    rw [hfun, hsumm.tsum_mul_left, Summable.tsum_finsetSum fun χ _ => (hs χ).mul_left _]
    congr 1
    exact Finset.sum_congr rfl fun χ _ => (hs χ).tsum_mul_left _
  · have key : coefficient ω χ = ∑ a, ω (-a) * χ⁻¹ (-a) :=
      (Equiv.sum_comp (Equiv.neg (ZMod N)) (fun a => ω a * χ⁻¹ a)).symm
    have hneg : ∑ a, ω (-a) * χ⁻¹ (-a) = -coefficient ω χ := by
      unfold coefficient
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [MulChar.inv_apply_eq_inv']
      rcases h with ⟨hω', hχ⟩ | ⟨hω', hχ⟩
      · rw [hω' a, DirichletCharacter.Odd.eval_neg χ a hχ, inv_neg]
        ring
      · rw [hω' a, DirichletCharacter.Even.eval_neg χ a hχ]
        ring
    linear_combination (key + hneg) / 2
