import OMAStatements.S_mse_5011183
import Mathlib

open OMA.S_mse_5011183 Polynomial

theorem OMA.disproof : ¬ (type_of% @OMA.S_mse_5011183.main) := by
  intro hmain
  obtain ⟨R, _, ⟨e⟩⟩ := hmain 5 (by norm_num)
  have hP : ∀ g ∈ pruferGroup 5, ∃ n : ℕ, g ^ (5 ^ n) = 1 := fun g hg => by
    induction hg using Subgroup.closure_induction with
    | mem _ h => exact h
    | one => exact ⟨0, one_pow _⟩
    | mul x y _ _ hx hy =>
      obtain ⟨n, hn⟩ := hx; obtain ⟨m, hm⟩ := hy
      exact ⟨n + m, by rw [mul_pow, pow_add, pow_mul, hn, one_pow, mul_comm (5 ^ n), pow_mul, hm, one_pow, one_mul]⟩
    | inv _ _ hx => obtain ⟨n, hn⟩ := hx; exact ⟨n, by rw [inv_pow, hn, inv_one]⟩
  have hU : ∀ x : Rˣ, ∃ n : ℕ, x ^ (5 ^ n) = 1 := fun x => by
    obtain ⟨n, hn⟩ := hP _ (e x).2
    exact ⟨n, e.injective (Subtype.ext (by simpa [map_pow] using hn))⟩
  have hneg : (-1 : R) = 1 := by
    obtain ⟨n, hn⟩ := hU (-1)
    rw [Odd.neg_one_pow (Odd.pow (by decide))] at hn
    simpa using congrArg Units.val hn
  have h2 : (2 : R) = 0 := by rw [← one_add_one_eq_two, ← add_neg_cancel (1 : R), hneg]
  have hζ := Complex.isPrimitiveRoot_exp 5 (by norm_num)
  set w : pruferGroup 5 := ⟨Units.mk0 _ (hζ.ne_zero (by norm_num)),
    Subgroup.subset_closure ⟨1, Units.ext (by simpa using hζ.pow_eq_one)⟩⟩
  set u := e.symm w
  have hu5 : u ^ 5 = 1 := e.injective (Subtype.ext (Units.ext (by simpa [u, w] using hζ.pow_eq_one)))
  have hu5R : (u : R) ^ 5 = 1 := by simpa using congrArg Units.val hu5
  set v : R := 1 + u + (u : R) ^ 4
  have hv3 : v ^ 3 = 1 := by
    have h := congrArg (aeval (u : R)) (show ((1 : ℤ[X]) + X + X ^ 4) ^ 3 =
      1 + (X ^ 5 - 1) * (6 + 3 * X + X ^ 2 + 3 * X ^ 3 + 3 * X ^ 4 + X ^ 7) +
      2 * (3 + 3 * X + 2 * X ^ 2 + 2 * X ^ 3 + 3 * X ^ 4) by ring)
    simp only [map_pow, map_add, map_one, map_mul, map_sub, aeval_X, map_ofNat] at h
    simpa [v, hu5R, h2] using h
  set V : Rˣ := ⟨v, v ^ 2, by rw [← pow_succ', hv3], by rw [← pow_succ, hv3]⟩
  obtain ⟨n, hn⟩ := hU V
  have hV1 : V = 1 := by
    have h := pow_gcd_eq_one.mpr ⟨Units.ext (by simpa [V] using hv3), hn⟩
    rwa [Nat.Coprime.pow_right n (by decide : Nat.Coprime 3 5), pow_one] at h
  have h4 : (u : R) + (u : R) ^ 4 = 0 := by
    have h := congrArg Units.val hV1
    simp only [V, v, Units.val_one, add_assoc] at h
    exact add_left_cancel (h.trans (add_zero 1).symm)
  have hu2R : (u : R) ^ 2 = 1 := by
    have h : (u : R) ^ 2 + 1 = 0 := by
      have := congrArg ((u : R) * ·) h4
      rw [mul_zero, mul_add, ← sq, ← pow_succ', hu5R] at this
      exact this
    rw [eq_neg_of_add_eq_zero_left h, hneg]
  have hU2 : u ^ 2 = 1 := Units.ext (by simpa using hu2R)
  have hu1 : u = 1 := by
    calc u = u ^ 5 * (u ^ 2)⁻¹ ^ 2 := by group
      _ = 1 := by simp [hu5, hU2]
  have hw1 : w = 1 := by simpa [u, hu1] using (e.apply_symm_apply w).symm
  exact hζ.ne_one (by norm_num) (by simpa [w] using congrArg (fun t : pruferGroup 5 => ((t : ℂˣ) : ℂ)) hw1)
