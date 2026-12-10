import OMAStatements.S_mo_472624
import Mathlib

open Polynomial OMA.S_mo_472624 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_472624.main) := by
  rintro ⟨φ⟩
  have hdiv : ∀ p : ℤ[X], p.map (Int.castRingHom (ZMod 2)) = 0 → ∃ c, p = 2 * c := by
    intro p hp
    have hd : (C (2:ℤ)) ∣ p := by
      rw [Polynomial.C_dvd_iff_dvd_coeff]
      intro i
      have h1 := congrArg (fun q => q.coeff i) hp
      simp only [coeff_map, coeff_zero, eq_intCast, Int.coe_castRingHom] at h1
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 h1
    obtain ⟨c, hc⟩ := hd
    exact ⟨c, by rw [hc]; simp⟩
  have hmod : ∀ a e : ℤ[X], a * a - a = 2 * e → ∃ c, a = 2 * c ∨ a = 1 + 2 * c := by
    intro a e h
    have h1 := congrArg (Polynomial.map (Int.castRingHom (ZMod 2))) h
    have h2 : (2 : ℤ[X]).map (Int.castRingHom (ZMod 2)) = 0 := by
      have z : (2 : ZMod 2) = 0 := by decide
      have z2 : (2 : (ZMod 2)[X]) = C 2 := (map_ofNat C 2).symm
      rw [Polynomial.map_ofNat, z2, z, C_0]
    simp only [Polynomial.map_sub, Polynomial.map_mul, h2, zero_mul] at h1
    have h3 : a.map (Int.castRingHom (ZMod 2)) * (a.map (Int.castRingHom (ZMod 2)) - 1) = 0 := by
      rw [mul_sub, mul_one]; exact h1
    rcases mul_eq_zero.1 h3 with h4 | h4
    · obtain ⟨c, hc⟩ := hdiv a h4
      exact ⟨c, Or.inl hc⟩
    · obtain ⟨c, hc⟩ := hdiv (a - 1) (by simpa using h4)
      exact ⟨c, Or.inr (by linear_combination hc)⟩
  let X0 : intValued := ⟨X, fun n => ⟨n, by simp⟩⟩
  let E : intValued := ⟨C (1/2 : ℚ) * (X * (X - 1)), fun n => by
    obtain ⟨k, hk⟩ := Int.even_mul_pred_self n
    refine ⟨k, ?_⟩
    have : (n : ℚ) * (n - 1) = k + k := by exact_mod_cast hk
    simp
    linarith⟩
  have hc : (2 : ℚ[X]) * C (1/2 : ℚ) = 1 := by
    rw [show (2 : ℚ[X]) = C 2 from (map_ofNat C 2).symm, ← C_mul]; norm_num
  have h2c : ((2 : intValued) : ℚ[X]) = 2 := by
    first | rfl | simp | norm_cast
  have hid : X0 * X0 - X0 = 2 * E := by
    apply Subtype.ext
    show (X : ℚ[X]) * X - X = ((2 : intValued) : ℚ[X]) * (C (1/2 : ℚ) * (X * (X - 1)))
    rw [h2c]
    linear_combination (-(X * (X - 1) : ℚ[X])) * hc
  have h5 : φ X0 * φ X0 - φ X0 = 2 * φ E := by
    have h2' : φ 2 = 2 := map_ofNat φ 2
    have := congrArg φ hid
    rw [map_sub, map_mul, map_mul, h2'] at this
    exact this
  obtain ⟨c, hcase⟩ := hmod _ _ h5
  rcases hcase with h6 | h6
  · have : X0 = 2 * φ.symm c := by
      apply φ.injective
      simpa [map_ofNat φ 2] using h6
    have h7 := congrArg (fun z : intValued => (z : ℚ[X]).eval 1) this
    obtain ⟨m, hm⟩ := (φ.symm c).2 1
    simp [X0, hm] at h7
    simp only [h2c, eval_ofNat, Int.cast_one] at h7 hm
    rw [hm] at h7
    have h8 : (1:ℤ) = 2 * m := Int.cast_injective (α := ℚ) (by push_cast; exact h7)
    omega
  · have : X0 = 1 + 2 * φ.symm c := by
      apply φ.injective
      simpa [map_ofNat φ 2] using h6
    have h7 := congrArg (fun z : intValued => (z : ℚ[X]).eval 0) this
    obtain ⟨m, hm⟩ := (φ.symm c).2 0
    simp [X0, hm] at h7
    simp only [h2c, eval_ofNat, Int.cast_zero] at h7 hm
    rw [hm] at h7
    have h8 : (0:ℤ) = 1 + 2 * m := Int.cast_injective (α := ℚ) (by push_cast; exact h7)
    omega