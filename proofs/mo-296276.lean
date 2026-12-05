import OMAStatements.S_mo_296276
import Mathlib

/-!
The coefficients of both polynomials have norm one, so both tropicalizations are the single point
`(0, 2)`. Both generic fibers are fields since neither 3 nor 6 is a square in `ℚ_[3]` (odd valuation),
`1 - 3` and `1 - 6` are units of `ℤ_[3]`, and both special fibers coincide. Finally an isomorphism
would send a square root of 3 to an element `z` of the second algebra with `z * z = 3`, forcing
either 3 or 2 to be a square in `ℚ_[3]`, which is impossible (2 is not a square mod 3).
-/

theorem OMA.solution : type_of% @OMA.S_mo_296276.main := by
  have hZ3 : ∀ x : ZMod 3, x ^ 2 ≠ 2 := by decide
  have h36 : (3 : ZMod 3) = 6 := by decide
  have hp : Fact (Nat.Prime 3) := ⟨by decide⟩
  have c2 : ((2 : ℤ_[3]) : ℚ_[3]) = 2 := by exact_mod_cast PadicInt.coe_natCast (p := 3) 2
  have c3 : ((3 : ℤ_[3]) : ℚ_[3]) = 3 := by exact_mod_cast PadicInt.coe_natCast (p := 3) 3
  have c6 : ((6 : ℤ_[3]) : ℚ_[3]) = 6 := by exact_mod_cast PadicInt.coe_natCast (p := 3) 6
  have n3 : ‖(3 : ℚ_[3])‖ = 3⁻¹ := by
    have h := Padic.norm_p (p := 3)
    exact_mod_cast h
  have n2 : ‖(2 : ℚ_[3])‖ = 1 := by
    have h := (Padic.norm_natCast_eq_one_iff (p := 3) (n := 2)).mpr (by norm_num)
    exact_mod_cast h
  have n5 : ‖(5 : ℚ_[3])‖ = 1 := by
    have h := (Padic.norm_natCast_eq_one_iff (p := 3) (n := 5)).mpr (by norm_num)
    exact_mod_cast h
  have n6 : ‖(6 : ℚ_[3])‖ = 3⁻¹ := by
    rw [show (6 : ℚ_[3]) = 2 * 3 by norm_num, norm_mul, n2, n3, one_mul]
  have hS : ∀ r : ℚ_[3], ‖r ^ 2‖ ≠ 3⁻¹ := by
    intro r h
    have hr : r ≠ 0 := by
      rintro rfl
      norm_num at h
    have hv := Padic.norm_eq_zpow_neg_valuation hr
    have key : ((3 : ℕ) : ℝ) ^ (-r.valuation * 2) = ((3 : ℕ) : ℝ) ^ (-1 : ℤ) := by
      rw [zpow_mul, ← hv, zpow_ofNat, ← norm_pow, h, zpow_neg_one, Nat.cast_ofNat]
    rw [zpow_right_inj₀ (by norm_num) (by norm_num)] at key
    omega
  have hT2 : ∀ t : ℚ_[3], t ^ 2 ≠ 2 := by
    intro t ht
    have h1 : ‖t‖ ^ 2 = 1 := by rw [← norm_pow, ht, n2]
    have hn : ‖t‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg t) two_ne_zero).mp h1
    have hs : ∃ s : ℤ_[3], (s : ℚ_[3]) = t := ⟨⟨t, le_of_eq hn⟩, rfl⟩
    obtain ⟨s, rfl⟩ := hs
    have ht' : s ^ 2 = 2 := PadicInt.ext (by rw [PadicInt.coe_pow, c2]; exact ht)
    have hZ := congrArg PadicInt.toZMod ht'
    rw [map_pow, map_ofNat] at hZ
    exact hZ3 _ hZ
  have hD : ∀ d : ℤ_[3], (∀ r : ℚ_[3], r ^ 2 ≠ (d : ℚ_[3])) →
      IsDomain (QuadraticAlgebra ℚ_[3] (d : ℚ_[3]) 0) := by
    intro d hd
    have _ : Fact (∀ r : ℚ_[3], r ^ 2 ≠ (d : ℚ_[3]) + 0 * r) :=
      ⟨fun r h => hd r (by rw [h, zero_mul, add_zero])⟩
    exact inferInstance
  have hU : ∀ d : ℤ_[3], IsUnit (1 - d) → IsUnit (⟨1, 1⟩ : QuadraticAlgebra ℤ_[3] d 0) := by
    intro d hd
    obtain ⟨u, hu⟩ := hd.exists_right_inv
    exact isUnit_iff_exists_inv.mpr ⟨⟨u, -u⟩, QuadraticAlgebra.ext
      (by show 1 * u + d * 1 * -u = 1; linear_combination hu)
      (by show 1 * -u + 1 * u + 0 * 1 * -u = 0; ring)⟩
  have hT : ∀ d : ℤ_[3], ‖1 - (d : ℚ_[3])‖ = 1 →
      OMA.S_mo_296276.weightedTrop d = {((0 : ℝ), 2)} := by
    intro d hd
    have n2' : ‖(-2 : ℚ_[3])‖ = 1 := by rw [norm_neg, n2]
    have hsc : ∀ i : Fin 3, ‖(![1 - (d : ℚ_[3]), -2, 1] : Fin 3 → ℚ_[3]) i‖ = 1 := by
      intro i
      fin_cases i
      · exact hd
      · exact n2'
      · exact norm_one
    have hIS : ∀ (w : ℝ) (i : Fin 3), i ∈ OMA.S_mo_296276.initialSupport d w ↔
        ∀ j : Fin 3, (i.val : ℝ) * w ≤ (j.val : ℝ) * w := by
      intro w i
      show (∀ j, -Real.log ‖(![1 - (d : ℚ_[3]), -2, 1] : Fin 3 → ℚ_[3]) i‖ + (i.val : ℝ) * w ≤
        -Real.log ‖(![1 - (d : ℚ_[3]), -2, 1] : Fin 3 → ℚ_[3]) j‖ + (j.val : ℝ) * w) ↔ _
      simp only [hsc, Real.log_one, neg_zero, zero_add]
    have hall : ∀ k : Fin 3, k ∈ OMA.S_mo_296276.initialSupport d 0 :=
      fun k => (hIS 0 k).2 (fun j => by rw [mul_zero, mul_zero])
    ext ⟨w, n⟩
    show (∃ i j : Fin 3, i ∈ OMA.S_mo_296276.initialSupport d w ∧
      j ∈ OMA.S_mo_296276.initialSupport d w ∧ i < j ∧
      (∀ k ∈ OMA.S_mo_296276.initialSupport d w, i ≤ k ∧ k ≤ j) ∧ n = j.val - i.val) ↔
      (w, n) = ((0 : ℝ), 2)
    constructor
    · rintro ⟨i, j, hi, hj, hij, hk, hn⟩
      have h1 := (hIS w i).1 hi j
      have h2 := (hIS w j).1 hj i
      have hij' : i.val < j.val := hij
      have hlt : (i.val : ℝ) < j.val := by exact_mod_cast hij'
      have hw : w = 0 := by nlinarith
      rw [hw] at hk
      have hk0 : i.val ≤ (0 : Fin 3).val := (hk 0 (hall 0)).1
      have hk2 : (2 : Fin 3).val ≤ j.val := (hk 2 (hall 2)).2
      have e0 : (0 : Fin 3).val = 0 := rfl
      have e2 : (2 : Fin 3).val = 2 := rfl
      have hj3 := j.isLt
      have hn2 : n = 2 := by omega
      rw [hw, hn2]
    · intro h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact ⟨0, 2, hall 0, hall 2, by decide,
        fun k _ => ⟨Nat.zero_le _, Nat.le_of_lt_succ k.isLt⟩, rfl⟩
  intro a b
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hD 3 (fun r h => hS r (by rw [h, c3, n3]))
  · exact hD 6 (fun r h => hS r (by rw [h, c6, n6]))
  · have u2 : IsUnit (2 : ℤ_[3]) := PadicInt.isUnit_iff.mpr (by
      have h := (PadicInt.norm_natCast_eq_one_iff (p := 3) (n := 2)).mpr (by norm_num)
      exact_mod_cast h)
    exact hU 3 (by rw [show (1 : ℤ_[3]) - 3 = -2 by ring]; exact u2.neg)
  · have u5 : IsUnit (5 : ℤ_[3]) := PadicInt.isUnit_iff.mpr (by
      have h := (PadicInt.norm_natCast_eq_one_iff (p := 3) (n := 5)).mpr (by norm_num)
      exact_mod_cast h)
    exact hU 6 (by rw [show (1 : ℤ_[3]) - 6 = -5 by ring]; exact u5.neg)
  · have hgen : ∀ x y : ZMod 3, x = y →
        Nonempty (QuadraticAlgebra (ZMod 3) x 0 ≃ₐ[ZMod 3] QuadraticAlgebra (ZMod 3) y 0) := by
      rintro x y rfl
      exact ⟨AlgEquiv.refl⟩
    have hz : PadicInt.toZMod (3 : ℤ_[3]) = PadicInt.toZMod (6 : ℤ_[3]) := by
      rw [map_ofNat, map_ofNat]
      exact h36
    exact hgen _ _ hz
  · exact hT 3 (by rw [c3, show (1 : ℚ_[3]) - 3 = -2 by norm_num, norm_neg, n2])
  · exact hT 6 (by rw [c6, show (1 : ℚ_[3]) - 6 = -5 by norm_num, norm_neg, n5])
  · show ¬ Nonempty (QuadraticAlgebra ℚ_[3] ((3 : ℤ_[3]) : ℚ_[3]) 0 ≃ₐ[ℚ_[3]]
      QuadraticAlgebra ℚ_[3] ((6 : ℤ_[3]) : ℚ_[3]) 0)
    rintro ⟨e⟩
    have hsq : (⟨0, 1⟩ : QuadraticAlgebra ℚ_[3] ((3 : ℤ_[3]) : ℚ_[3]) 0) * ⟨0, 1⟩ =
        algebraMap ℚ_[3] _ ((3 : ℤ_[3]) : ℚ_[3]) :=
      QuadraticAlgebra.ext
        (by show (0 : ℚ_[3]) * 0 + ((3 : ℤ_[3]) : ℚ_[3]) * 1 * 1 = ((3 : ℤ_[3]) : ℚ_[3]); ring)
        (by show (0 : ℚ_[3]) * 1 + 1 * 0 + 0 * 1 * 1 = 0; ring)
    have hz : e ⟨0, 1⟩ * e ⟨0, 1⟩ = algebraMap ℚ_[3] _ ((3 : ℤ_[3]) : ℚ_[3]) := by
      rw [← map_mul, hsq, AlgEquiv.commutes]
    generalize e ⟨0, 1⟩ = z at hz
    have hre : z.re * z.re + ((6 : ℤ_[3]) : ℚ_[3]) * z.im * z.im = ((3 : ℤ_[3]) : ℚ_[3]) :=
      congrArg QuadraticAlgebra.re hz
    have him : z.re * z.im + z.im * z.re + 0 * z.im * z.im = 0 :=
      congrArg QuadraticAlgebra.im hz
    generalize z.re = x at hre him
    generalize z.im = y at hre him
    rw [c3, c6] at hre
    have h2 : (2 : ℚ_[3]) * (x * y) = 0 := by linear_combination him
    rcases mul_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left two_ne_zero) with h | h
    · exact hT2 (2 * y) (by
        linear_combination (2 / 3 : ℚ_[3]) * hre - (2 / 3 : ℚ_[3]) * x * h)
    · have h3 : x ^ 2 = 3 := by linear_combination hre - 6 * y * h
      exact hS x (by rw [h3, n3])
