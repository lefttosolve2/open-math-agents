import OMAStatements.S_mo_296276
import Mathlib

namespace OMA.S_mo_296276

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

private lemma norm_three_padic : ‖(3 : ℚ_[3])‖ = (3 : ℝ)⁻¹ := by
  simpa using (Padic.norm_p (p := 3))

private lemma norm_add_eq_one_of_norm_lt_one {x y : ℚ_[3]} (hx : ‖x‖ < 1) (hy : ‖y‖ = 1) :
    ‖x + y‖ = 1 := by
  have h1 : ‖x + y‖ ≤ 1 := by
    calc ‖x + y‖ ≤ max ‖x‖ ‖y‖ := IsUltrametricDist.norm_add_le_max x y
      _ = 1 := by rw [hy]; exact max_eq_right (le_of_lt hx)
  have h2 : 1 ≤ ‖x + y‖ := by
    have hle : ‖y‖ ≤ max ‖x + y‖ ‖-x‖ := by
      have hy_eq : y = (x + y) + (-x) := by ring
      conv_lhs => rw [hy_eq]
      exact IsUltrametricDist.norm_add_le_max (x + y) (-x)
    rw [hy, norm_neg] at hle
    rcases le_max_iff.mp hle with h | h
    · exact h
    · linarith
  exact le_antisymm h1 h2

private lemma norm_two_padic : ‖(2 : ℚ_[3])‖ = 1 := by
  have h2 : (2 : ℚ_[3]) = 3 + (-1) := by norm_num
  rw [h2]
  apply norm_add_eq_one_of_norm_lt_one
  · rw [norm_three_padic]; norm_num
  · rw [norm_neg, norm_one]

private lemma norm_six_padic : ‖(6 : ℚ_[3])‖ = (3 : ℝ)⁻¹ := by
  have h6 : (6 : ℚ_[3]) = 2 * 3 := by norm_num
  rw [h6, norm_mul, norm_two_padic, norm_three_padic, one_mul]

private lemma norm_five_padic : ‖(5 : ℚ_[3])‖ = 1 := by
  have h5 : (5 : ℚ_[3]) = 6 + (-1) := by norm_num
  rw [h5]
  apply norm_add_eq_one_of_norm_lt_one
  · rw [norm_six_padic]; norm_num
  · rw [norm_neg, norm_one]

private lemma not_sq_of_norm_inv_three {c : ℚ_[3]} (hc : ‖c‖ = (3 : ℝ)⁻¹) :
    ∀ x : ℚ_[3], x ^ 2 ≠ c := by
  intro x hx
  have hx0 : x ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by norm_num)] at hx
    rw [← hx, norm_zero] at hc
    norm_num at hc
  have hnorm : ‖x‖ = (3 : ℝ) ^ (-x.valuation) := by
    simpa using Padic.norm_eq_zpow_neg_valuation hx0
  have hsq : (3 : ℝ) ^ ((-2 : ℤ) * x.valuation) = (3 : ℝ) ^ (-1 : ℤ) := by
    have h1 : ‖x‖ ^ 2 = (3 : ℝ)⁻¹ := by
      rw [← norm_pow, hx, hc]
    rw [hnorm] at h1
    have h2 : ((3 : ℝ) ^ (-x.valuation)) ^ 2 = (3 : ℝ) ^ ((-2 : ℤ) * x.valuation) := by
      rw [← zpow_natCast, ← zpow_mul]
      congr 1
      ring
    rw [h2] at h1
    rw [zpow_neg_one]
    exact h1
  have hinj : (-2 : ℤ) * x.valuation = -1 :=
    (zpow_right_strictMono₀ (by norm_num : (1 : ℝ) < 3)).injective hsq
  omega

private lemma not_sq_two_padic : ∀ x : ℚ_[3], x ^ 2 ≠ 2 := by
  intro x hx
  have hnorm_sq : ‖x‖ ^ 2 = 1 := by
    rw [← norm_pow, hx, norm_two_padic]
  have hnorm : ‖x‖ = 1 := by
    nlinarith [norm_nonneg x]
  let z : ℤ_[3] := ⟨x, le_of_eq hnorm⟩
  have hcoe2 : ((2 : ℤ_[3]) : ℚ_[3]) = 2 := by
    have h : (2 : ℤ_[3]) = 1 + 1 := by norm_num
    rw [h]
    push_cast
    norm_num
  have hz2 : z ^ 2 = (2 : ℤ_[3]) := by
    apply Subtype.ext
    change (z : ℚ_[3]) ^ 2 = ((2 : ℤ_[3]) : ℚ_[3])
    rw [hcoe2]
    exact hx
  have hmod2 : PadicInt.toZMod (2 : ℤ_[3]) = (2 : ZMod 3) := by
    have h : (2 : ℤ_[3]) = 1 + 1 := by norm_num
    rw [h, map_add, map_one]
    decide
  have hmod : (PadicInt.toZMod z) ^ 2 = (2 : ZMod 3) := by
    have h := congrArg PadicInt.toZMod hz2
    rw [map_pow, hmod2] at h
    exact h
  generalize PadicInt.toZMod z = r at hmod
  fin_cases r <;> revert hmod <;> decide

private lemma isDomain_quadratic_of_not_sq {K : Type*} [Field K] {c : K}
    (hc : ∀ x : K, x ^ 2 ≠ c) : IsDomain (QuadraticAlgebra K c 0) := by
  have : Nontrivial (QuadraticAlgebra K c 0) :=
    ⟨⟨0, 1, fun h => zero_ne_one (congrArg QuadraticAlgebra.re h)⟩⟩
  have hnorm_ne : ∀ u : QuadraticAlgebra K c 0, u ≠ 0 → u.re ^ 2 - c * u.im ^ 2 ≠ 0 := by
    intro u hu h0
    by_cases him : u.im = 0
    · rw [him, zero_pow (by norm_num), mul_zero, sub_zero] at h0
      have hre : u.re = 0 := sq_eq_zero_iff.mp h0
      exact hu (by ext <;> simp [hre, him])
    · have hsq : (u.re / u.im) ^ 2 = c := by
        rw [div_pow, div_eq_iff (pow_ne_zero 2 him)]
        linear_combination h0
      exact hc (u.re / u.im) hsq
  have : NoZeroDivisors (QuadraticAlgebra K c 0) := by
    constructor
    intro u v huv
    by_contra h
    push Not at h
    have hmul : (u * v).re ^ 2 - c * (u * v).im ^ 2 =
        (u.re ^ 2 - c * u.im ^ 2) * (v.re ^ 2 - c * v.im ^ 2) := by
      simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, zero_mul, add_zero]
      ring
    rw [huv] at hmul
    simp only [QuadraticAlgebra.re_zero, QuadraticAlgebra.im_zero, zero_pow (by norm_num : 2 ≠ 0),
      mul_zero, sub_zero] at hmul
    exact mul_ne_zero (hnorm_ne u h.1) (hnorm_ne v h.2) hmul.symm
  exact NoZeroDivisors.to_isDomain (QuadraticAlgebra K c 0)

private lemma isUnit_one_one_model {d : ℤ_[3]} (hu : IsUnit (1 - d)) :
    IsUnit (⟨1, 1⟩ : Model d) := by
  obtain ⟨v, hv⟩ := hu
  refine isUnit_iff_exists_inv.mpr ⟨⟨(v⁻¹ : ℤ_[3]ˣ), -(v⁻¹ : ℤ_[3]ˣ)⟩, ?_⟩
  ext
  · simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_one]
    have hmul : (1 - d) * (v⁻¹ : ℤ_[3]ˣ) = 1 := by
      rw [← hv]
      exact Units.mul_inv v
    calc (1 : ℤ_[3]) * (v⁻¹ : ℤ_[3]ˣ) + d * 1 * -(v⁻¹ : ℤ_[3]ˣ)
        = (1 - d) * (v⁻¹ : ℤ_[3]ˣ) := by ring
      _ = 1 := hmul
  · simp only [QuadraticAlgebra.im_mul, QuadraticAlgebra.im_one, zero_mul, add_zero]
    ring

private lemma weightedTrop_of_norm_eq_one {d : ℤ_[3]} (hd : ‖1 - (d : ℚ_[3])‖ = 1) :
    weightedTrop d = {(0, 2)} := by
  have hscore : ∀ (w : ℝ) (i : Fin 3),
      -Real.log ‖(![1 - (d : ℚ_[3]), -2, 1] : Fin 3 → ℚ_[3]) i‖ + (i.val : ℝ) * w =
        (i.val : ℝ) * w := by
    intro w i
    fin_cases i
    · simp [hd]
    · simp [norm_neg, norm_two_padic]
    · simp
  ext ⟨w, mult⟩
  simp only [weightedTrop, initialSupport, Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨i, j, hi, hj, hij, hbound, hmult⟩
    have hi' : ∀ k : Fin 3, (i.val : ℝ) * w ≤ (k.val : ℝ) * w := by
      intro k
      simpa only [hscore w] using hi k
    have hj' : ∀ k : Fin 3, (j.val : ℝ) * w ≤ (k.val : ℝ) * w := by
      intro k
      simpa only [hscore w] using hj k
    have hw : w = 0 := by
      have h1 : (i.val : ℝ) * w ≤ (j.val : ℝ) * w := hi' j
      have h2 : (j.val : ℝ) * w ≤ (i.val : ℝ) * w := hj' i
      have hlt : (i.val : ℝ) < (j.val : ℝ) := by
        exact_mod_cast hij
      nlinarith
    subst hw
    have h0mem : (0 : Fin 3) ∈ {k : Fin 3 | ∀ l : Fin 3,
        -Real.log ‖(![1 - (d : ℚ_[3]), -2, 1] : Fin 3 → ℚ_[3]) k‖ + (k.val : ℝ) * 0 ≤
        -Real.log ‖(![1 - (d : ℚ_[3]), -2, 1] : Fin 3 → ℚ_[3]) l‖ + (l.val : ℝ) * 0} := by
      intro l
      rw [hscore 0 0, hscore 0 l]
      simp
    have h2mem : (2 : Fin 3) ∈ {k : Fin 3 | ∀ l : Fin 3,
        -Real.log ‖(![1 - (d : ℚ_[3]), -2, 1] : Fin 3 → ℚ_[3]) k‖ + (k.val : ℝ) * 0 ≤
        -Real.log ‖(![1 - (d : ℚ_[3]), -2, 1] : Fin 3 → ℚ_[3]) l‖ + (l.val : ℝ) * 0} := by
      intro l
      rw [hscore 0 2, hscore 0 l]
      simp
    have hi0 : i = 0 := le_antisymm (hbound 0 h0mem).1 (Fin.zero_le i)
    have hj2 : j = 2 := le_antisymm (Fin.le_last j) (hbound 2 h2mem).2
    refine ⟨rfl, ?_⟩
    rw [hmult, hi0, hj2]
    decide
  · rintro ⟨rfl, rfl⟩
    refine ⟨0, 2, ?_, ?_, by decide, ?_, by decide⟩
    · intro k; rw [hscore 0 0, hscore 0 k]; simp
    · intro k; rw [hscore 0 2, hscore 0 k]; simp
    · intro k _; exact ⟨Fin.zero_le k, Fin.le_last k⟩

private lemma coe_three : ((3 : ℤ_[3]) : ℚ_[3]) = 3 := by
  have h : (3 : ℤ_[3]) = 1 + 1 + 1 := by norm_num
  rw [h]
  push_cast
  norm_num

private lemma coe_six : ((6 : ℤ_[3]) : ℚ_[3]) = 6 := by
  have h : (6 : ℤ_[3]) = 3 + 3 := by norm_num
  rw [h, PadicInt.coe_add, coe_three]
  norm_num

private lemma main_proof :
    let a : ℤ_[3] := 3
    let b : ℤ_[3] := 6
    IsDomain (Generic a) ∧ IsDomain (Generic b) ∧
    IsUnit (⟨1, 1⟩ : Model a) ∧ IsUnit (⟨1, 1⟩ : Model b) ∧
    Nonempty (Special a ≃ₐ[ZMod 3] Special b) ∧
    weightedTrop a = {(0, 2)} ∧ weightedTrop b = {(0, 2)} ∧
    ¬ Nonempty (Generic a ≃ₐ[ℚ_[3]] Generic b) := by
  dsimp only
  have hnorm13 : ‖(1 : ℚ_[3]) - ((3 : ℤ_[3]) : ℚ_[3])‖ = 1 := by
    rw [coe_three]
    have h : (1 : ℚ_[3]) - 3 = -2 := by norm_num
    rw [h, norm_neg, norm_two_padic]
  have hnorm16 : ‖(1 : ℚ_[3]) - ((6 : ℤ_[3]) : ℚ_[3])‖ = 1 := by
    rw [coe_six]
    have h : (1 : ℚ_[3]) - 6 = -5 := by norm_num
    rw [h, norm_neg, norm_five_padic]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact isDomain_quadratic_of_not_sq
      (not_sq_of_norm_inv_three (by rw [coe_three]; exact norm_three_padic))
  · exact isDomain_quadratic_of_not_sq
      (not_sq_of_norm_inv_three (by rw [coe_six]; exact norm_six_padic))
  · apply isUnit_one_one_model
    rw [PadicInt.isUnit_iff]
    simpa [PadicInt.norm_def] using hnorm13
  · apply isUnit_one_one_model
    rw [PadicInt.isUnit_iff]
    simpa [PadicInt.norm_def] using hnorm16
  · have h3 : PadicInt.toZMod (3 : ℤ_[3]) = 0 := by
      have h : (3 : ℤ_[3]) = 1 + 1 + 1 := by norm_num
      rw [h, map_add, map_add, map_one]
      decide
    have h6 : PadicInt.toZMod (6 : ℤ_[3]) = 0 := by
      have h : (6 : ℤ_[3]) = 3 + 3 := by norm_num
      rw [h, map_add, h3, add_zero]
    have hmod : PadicInt.toZMod (3 : ℤ_[3]) = PadicInt.toZMod (6 : ℤ_[3]) := by
      rw [h3, h6]
    refine ⟨{ toFun := fun u => ⟨u.re, u.im⟩
              invFun := fun u => ⟨u.re, u.im⟩
              left_inv := fun u => by cases u; rfl
              right_inv := fun u => by cases u; rfl
              map_mul' := fun u v => by
                ext <;> simp [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, hmod]
              map_add' := fun _ _ => rfl
              commutes' := fun _ => rfl }⟩
  · exact weightedTrop_of_norm_eq_one hnorm13
  · exact weightedTrop_of_norm_eq_one hnorm16
  · rintro ⟨e⟩
    let w : Generic 3 := ⟨0, 1⟩
    have hw2 : w ^ 2 = algebraMap ℚ_[3] (Generic 3) 3 := by
      ext
      · simp [w, sq, coe_three]
      · simp [w, sq]
    have hew2 : (e w) ^ 2 = algebraMap ℚ_[3] (Generic 6) 3 := by
      rw [← map_pow, hw2, e.commutes]
    set x : ℚ_[3] := (e w).re
    set y : ℚ_[3] := (e w).im
    have hre : x ^ 2 + 6 * y ^ 2 = 3 := by
      have h := congrArg QuadraticAlgebra.re hew2
      simp only [sq, QuadraticAlgebra.re_mul, coe_six, QuadraticAlgebra.algebraMap_eq] at h
      change x * x + 6 * y * y = 3 at h
      linear_combination h
    have him : 2 * x * y = 0 := by
      have h := congrArg QuadraticAlgebra.im hew2
      simp only [sq, QuadraticAlgebra.im_mul, QuadraticAlgebra.algebraMap_eq, zero_mul, add_zero] at h
      change x * y + y * x = 0 at h
      linear_combination h
    have hxy : x = 0 ∨ y = 0 := by
      have h2 : (2 : ℚ_[3]) ≠ 0 := by norm_num
      rcases mul_eq_zero.mp him with h2x | hy
      · exact Or.inl ((mul_eq_zero.mp h2x).resolve_left h2)
      · exact Or.inr hy
    rcases hxy with hx0 | hy0
    · rw [hx0, zero_pow (by norm_num), zero_add] at hre
      have hsq : (2 * y) ^ 2 = 2 := by linear_combination (2 / 3 : ℚ_[3]) * hre
      exact not_sq_two_padic (2 * y) hsq
    · rw [hy0, zero_pow (by norm_num), mul_zero, add_zero] at hre
      exact not_sq_of_norm_inv_three norm_three_padic x hre

end OMA.S_mo_296276

theorem OMA.solution : type_of% @OMA.S_mo_296276.main :=
  OMA.S_mo_296276.main_proof
