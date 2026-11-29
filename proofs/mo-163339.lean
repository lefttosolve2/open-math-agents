import OMAStatements.S_mo_163339
import Mathlib

/-!
Disproof of the instance stated in statements/mo-163339.lean: the group of the elements of reduced
norm 1 of the quaternion division algebra D = (2, 3) over the 3-adic numbers is not perfect.

Plan. (1) `mem_unitary_iff`: membership in `unitary D` is the norm equation
a^2 - 2 b^2 - 3 c^2 + 6 d^2 = 1. (2) `integral`: the coordinates of such an element are 3-adic
integers, by the descent `step` and `descent`. (3) `chi`: x -> (a mod 3)^2 - (b mod 3)^2 is a
homomorphism from `unitary D` to the commutative monoid `ZMod 3` (`chi_mul`, a finite check modulo
3). (4) `chi_x0`: the element 3 + 2 i of norm 1 has value 2, not 1, so it is not in the commutator
subgroup. The lemmas `anisotropic` and `isUnit_of_ne_zero` (D is a division algebra) are not used
in the disproof; they support the header of the statement file.
-/

namespace OMA.P_mo_163339

open OMA.S_mo_163339

/-- An element of `unitary D` has reduced norm 1. -/
lemma norm_eq_of_mem {x : D} (hx : x ∈ unitary D) :
    x.re ^ 2 - 2 * x.imI ^ 2 - 3 * x.imJ ^ 2 + 6 * x.imK ^ 2 = 1 := by
  have h := congrArg QuaternionAlgebra.re hx.2
  simp only [QuaternionAlgebra.re_mul, QuaternionAlgebra.re_star, QuaternionAlgebra.imI_star,
    QuaternionAlgebra.imJ_star, QuaternionAlgebra.imK_star, QuaternionAlgebra.re_one] at h
  linear_combination h

/-- An element of reduced norm 1 lies in `unitary D`. -/
lemma mem_of_norm_eq {x : D}
    (h : x.re ^ 2 - 2 * x.imI ^ 2 - 3 * x.imJ ^ 2 + 6 * x.imK ^ 2 = 1) : x ∈ unitary D := by
  constructor <;> ext <;>
    simp only [QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul, QuaternionAlgebra.imJ_mul,
      QuaternionAlgebra.imK_mul, QuaternionAlgebra.re_star, QuaternionAlgebra.imI_star,
      QuaternionAlgebra.imJ_star, QuaternionAlgebra.imK_star, QuaternionAlgebra.re_one,
      QuaternionAlgebra.imI_one, QuaternionAlgebra.imJ_one, QuaternionAlgebra.imK_one] <;>
    first | linear_combination h | ring

/-- `unitary D` is the set of the elements of reduced norm 1. -/
lemma mem_unitary_iff (x : D) :
    x ∈ unitary D ↔ x.re ^ 2 - 2 * x.imI ^ 2 - 3 * x.imJ ^ 2 + 6 * x.imK ^ 2 = 1 :=
  ⟨norm_eq_of_mem, mem_of_norm_eq⟩

lemma f3 : ∀ s t : ZMod 3, s ^ 2 - 2 * t ^ 2 = 0 → s = 0 ∧ t = 0 := by decide

lemma three_dvd_of_toZMod {x : ℤ_[3]} (h : PadicInt.toZMod x = 0) : ∃ y : ℤ_[3], x = 3 * y := by
  have h1 : x ∈ RingHom.ker (PadicInt.toZMod : ℤ_[3] →+* ZMod 3) := h
  rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at h1
  obtain ⟨y, hy⟩ := h1
  exact ⟨y, by rw [hy]; norm_num⟩

lemma c2 : ((2 : ℤ_[3]) : ℚ_[3]) = 2 := rfl
lemma c3 : ((3 : ℤ_[3]) : ℚ_[3]) = 3 := rfl
lemma c6 : ((6 : ℤ_[3]) : ℚ_[3]) = 6 := rfl
lemma c9 : ((9 : ℤ_[3]) : ℚ_[3]) = 9 := rfl

lemma z3 : (3 : ZMod 3) = 0 := by decide
lemma z6 : (6 : ZMod 3) = 0 := by decide
lemma z9 : (9 : ZMod 3) = 0 := by decide

lemma step (A B C E n : ℤ_[3]) (h : A ^ 2 - 2 * B ^ 2 - 3 * C ^ 2 + 6 * E ^ 2 = 9 * n) :
    ∃ A' B' C' E' : ℤ_[3], A = 3 * A' ∧ B = 3 * B' ∧ C = 3 * C' ∧ E = 3 * E' := by
  have h1 := congrArg (PadicInt.toZMod : ℤ_[3] →+* ZMod 3) h
  simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, z3, z6, z9, zero_mul, sub_zero,
    add_zero] at h1
  obtain ⟨hA, hB⟩ := f3 _ _ h1
  obtain ⟨A', rfl⟩ := three_dvd_of_toZMod hA
  obtain ⟨B', rfl⟩ := three_dvd_of_toZMod hB
  have h2 : C ^ 2 - 2 * E ^ 2 = 3 * (A' ^ 2 - 2 * B' ^ 2 - n) := by
    have h3 : (3 : ℤ_[3]) ≠ 0 := by norm_num
    apply mul_left_cancel₀ h3
    linear_combination (-1 : ℤ_[3]) * h
  have h4 := congrArg (PadicInt.toZMod : ℤ_[3] →+* ZMod 3) h2
  simp only [map_sub, map_mul, map_pow, map_ofNat, z3, zero_mul] at h4
  obtain ⟨hC, hE⟩ := f3 _ _ h4
  obtain ⟨C', rfl⟩ := three_dvd_of_toZMod hC
  obtain ⟨E', rfl⟩ := three_dvd_of_toZMod hE
  exact ⟨A', B', C', E', rfl, rfl, rfl, rfl⟩

lemma descent (k : ℕ) : ∀ a b c d : ℚ_[3], a ^ 2 - 2 * b ^ 2 - 3 * c ^ 2 + 6 * d ^ 2 = 1 →
    ‖(3 : ℚ_[3]) ^ k * a‖ ≤ 1 → ‖(3 : ℚ_[3]) ^ k * b‖ ≤ 1 → ‖(3 : ℚ_[3]) ^ k * c‖ ≤ 1 →
    ‖(3 : ℚ_[3]) ^ k * d‖ ≤ 1 → ‖a‖ ≤ 1 ∧ ‖b‖ ≤ 1 ∧ ‖c‖ ≤ 1 ∧ ‖d‖ ≤ 1 := by
  induction k with
  | zero =>
    intro a b c d _ ha hb hc hd
    simpa using And.intro ha (And.intro hb (And.intro hc hd))
  | succ k ih =>
    intro a b c d h ha hb hc hd
    obtain ⟨A, hA⟩ : ∃ A : ℤ_[3], (A : ℚ_[3]) = 3 ^ (k + 1) * a := ⟨⟨_, ha⟩, rfl⟩
    obtain ⟨B, hB⟩ : ∃ B : ℤ_[3], (B : ℚ_[3]) = 3 ^ (k + 1) * b := ⟨⟨_, hb⟩, rfl⟩
    obtain ⟨C, hC⟩ : ∃ C : ℤ_[3], (C : ℚ_[3]) = 3 ^ (k + 1) * c := ⟨⟨_, hc⟩, rfl⟩
    obtain ⟨E, hE⟩ : ∃ E : ℤ_[3], (E : ℚ_[3]) = 3 ^ (k + 1) * d := ⟨⟨_, hd⟩, rfl⟩
    have key : A ^ 2 - 2 * B ^ 2 - 3 * C ^ 2 + 6 * E ^ 2 = 9 * ((3 : ℤ_[3]) ^ k) ^ 2 := by
      apply PadicInt.ext
      push_cast [c2, c3, c6, c9]
      rw [hA, hB, hC, hE]
      linear_combination (9 * ((3 : ℚ_[3]) ^ k) ^ 2) * h
    obtain ⟨A', B', C', E', rfl, rfl, rfl, rfl⟩ := step A B C E _ key
    have h3 : (3 : ℚ_[3]) ≠ 0 := by norm_num
    have aux : ∀ (Z : ℤ_[3]) (z : ℚ_[3]), ((3 * Z : ℤ_[3]) : ℚ_[3]) = 3 ^ (k + 1) * z →
        ‖(3 : ℚ_[3]) ^ k * z‖ ≤ 1 := by
      intro Z z hZ
      have : (Z : ℚ_[3]) = 3 ^ k * z := by
        apply mul_left_cancel₀ h3
        push_cast [c3] at hZ
        rw [hZ]; ring
      rw [← this]
      exact Z.2
    exact ih a b c d h (aux _ _ hA) (aux _ _ hB) (aux _ _ hC) (aux _ _ hE)

/-- The reduced norm form is anisotropic over the 3-adic numbers. -/
lemma anisotropic (a b c d : ℚ_[3]) (h : a ^ 2 - 2 * b ^ 2 - 3 * c ^ 2 + 6 * d ^ 2 = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  classical
  by_contra hne
  obtain ⟨t, ht, hmax⟩ := Finset.exists_max_image ({a, b, c, d} : Finset ℚ_[3]) (fun z => ‖z‖)
    ⟨a, by simp⟩
  have hmax' : ∀ z, z = a ∨ z = b ∨ z = c ∨ z = d → ‖z‖ ≤ ‖t‖ :=
    fun z hz => hmax z (by simpa using hz)
  have ht0 : t ≠ 0 := by
    rintro rfl
    apply hne
    simp only [norm_zero, norm_le_zero_iff] at hmax'
    exact ⟨hmax' a (by simp), hmax' b (by simp), hmax' c (by simp), hmax' d (by simp)⟩
  have hdiv : ∀ z, z = a ∨ z = b ∨ z = c ∨ z = d → ‖z / t‖ ≤ 1 := by
    intro z hz
    rw [norm_div]
    exact div_le_one_of_le₀ (hmax' z hz) (norm_nonneg _)
  obtain ⟨A, hA⟩ : ∃ A : ℤ_[3], (A : ℚ_[3]) = a / t := ⟨⟨_, hdiv a (by simp)⟩, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℤ_[3], (B : ℚ_[3]) = b / t := ⟨⟨_, hdiv b (by simp)⟩, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C : ℤ_[3], (C : ℚ_[3]) = c / t := ⟨⟨_, hdiv c (by simp)⟩, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : ℤ_[3], (E : ℚ_[3]) = d / t := ⟨⟨_, hdiv d (by simp)⟩, rfl⟩
  have key : A ^ 2 - 2 * B ^ 2 - 3 * C ^ 2 + 6 * E ^ 2 = 9 * 0 := by
    apply PadicInt.ext
    push_cast [c2, c3, c6, c9]
    rw [hA, hB, hC, hE]
    have e : (a / t) ^ 2 - 2 * (b / t) ^ 2 - 3 * (c / t) ^ 2 + 6 * (d / t) ^ 2
        = (a ^ 2 - 2 * b ^ 2 - 3 * c ^ 2 + 6 * d ^ 2) / t ^ 2 := by ring
    rw [e, h, zero_div, mul_zero]
  obtain ⟨A', B', C', E', rfl, rfl, rfl, rfl⟩ := step A B C E 0 key
  have one : ∀ Z : ℤ_[3], ((3 * Z : ℤ_[3]) : ℚ_[3]) ≠ 1 := by
    intro Z hZ
    have h4 : (3 * Z : ℤ_[3]) = 1 := PadicInt.ext hZ
    have h5 := congrArg (PadicInt.toZMod : ℤ_[3] →+* ZMod 3) h4
    simp only [map_mul, map_ofNat, z3, zero_mul, map_one] at h5
    exact absurd h5 (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact one _ (hA.trans (div_self ht0))
  · exact one _ (hB.trans (div_self ht0))
  · exact one _ (hC.trans (div_self ht0))
  · exact one _ (hE.trans (div_self ht0))

/-- `D` is a division algebra: every nonzero element is invertible. -/
lemma isUnit_of_ne_zero {x : D} (hx : x ≠ 0) : IsUnit x := by
  have hN : x.re ^ 2 - 2 * x.imI ^ 2 - 3 * x.imJ ^ 2 + 6 * x.imK ^ 2 ≠ 0 := by
    intro h
    obtain ⟨h1, h2, h3, h4⟩ := anisotropic _ _ _ _ h
    exact hx (QuaternionAlgebra.ext h1 h2 h3 h4)
  set N := x.re ^ 2 - 2 * x.imI ^ 2 - 3 * x.imJ ^ 2 + 6 * x.imK ^ 2 with hNdef
  have e1 : x * (⟨x.re / N, -x.imI / N, -x.imJ / N, -x.imK / N⟩ : D) = 1 := by
    ext <;>
    simp only [QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul, QuaternionAlgebra.imJ_mul,
      QuaternionAlgebra.imK_mul, QuaternionAlgebra.re_one,
      QuaternionAlgebra.imI_one, QuaternionAlgebra.imJ_one, QuaternionAlgebra.imK_one] <;>
    field_simp <;> rw [hNdef] <;> ring
  have e2 : (⟨x.re / N, -x.imI / N, -x.imJ / N, -x.imK / N⟩ : D) * x = 1 := by
    ext <;>
    simp only [QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul, QuaternionAlgebra.imJ_mul,
      QuaternionAlgebra.imK_mul, QuaternionAlgebra.re_one,
      QuaternionAlgebra.imI_one, QuaternionAlgebra.imJ_one, QuaternionAlgebra.imK_one] <;>
    field_simp <;> rw [hNdef] <;> ring
  exact ⟨⟨x, _, e1, e2⟩, rfl⟩

lemma norm_three : ‖(3 : ℚ_[3])‖ = 3⁻¹ := by
  have := Padic.norm_p (p := 3)
  simpa using this

lemma exists_pow (x : ℚ_[3]) : ∃ k : ℕ, ‖x‖ ≤ 3 ^ k := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ‖x‖ (by norm_num : (1 : ℝ) < 3)
  exact ⟨k, hk.le⟩

lemma norm_pow_mul (K : ℕ) (x : ℚ_[3]) (h : ‖x‖ ≤ 3 ^ K) : ‖(3 : ℚ_[3]) ^ K * x‖ ≤ 1 := by
  rw [norm_mul, norm_pow, norm_three]
  calc (3⁻¹ : ℝ) ^ K * ‖x‖ ≤ (3⁻¹ : ℝ) ^ K * 3 ^ K := by gcongr
    _ = 1 := by rw [← mul_pow]; norm_num

/-- The coordinates of an element of reduced norm 1 are 3-adic integers. -/
lemma integral {x : D} (hx : x ∈ unitary D) :
    ‖x.re‖ ≤ 1 ∧ ‖x.imI‖ ≤ 1 ∧ ‖x.imJ‖ ≤ 1 ∧ ‖x.imK‖ ≤ 1 := by
  obtain ⟨k1, h1⟩ := exists_pow x.re
  obtain ⟨k2, h2⟩ := exists_pow x.imI
  obtain ⟨k3, h3⟩ := exists_pow x.imJ
  obtain ⟨k4, h4⟩ := exists_pow x.imK
  have mono : ∀ k : ℕ, k ≤ k1 + k2 + k3 + k4 → (3 : ℝ) ^ k ≤ 3 ^ (k1 + k2 + k3 + k4) :=
    fun k hk => pow_le_pow_right₀ (by norm_num) hk
  exact descent (k1 + k2 + k3 + k4) _ _ _ _ (norm_eq_of_mem hx)
    (norm_pow_mul _ _ (h1.trans (mono _ (by omega))))
    (norm_pow_mul _ _ (h2.trans (mono _ (by omega))))
    (norm_pow_mul _ _ (h3.trans (mono _ (by omega))))
    (norm_pow_mul _ _ (h4.trans (mono _ (by omega))))

/-- Reduction modulo 3 of a 3-adic number (0 outside the 3-adic integers). -/
noncomputable def red (q : ℚ_[3]) : ZMod 3 :=
  if h : ‖q‖ ≤ 1 then PadicInt.toZMod (⟨q, h⟩ : ℤ_[3]) else 0

lemma red_coe (z : ℤ_[3]) : red (z : ℚ_[3]) = PadicInt.toZMod z := by
  unfold red
  rw [dif_pos z.2]
  rfl

/-- The square of the reduction of `re + imI * i` in the field with 9 elements. -/
noncomputable def chiFun (x : D) : ZMod 3 := red x.re ^ 2 - red x.imI ^ 2

lemma f3mul : ∀ s t u v : ZMod 3, s ^ 2 - 2 * t ^ 2 = 1 → u ^ 2 - 2 * v ^ 2 = 1 →
    (s * u + 2 * t * v) ^ 2 - (s * v + t * u) ^ 2 = (s ^ 2 - t ^ 2) * (u ^ 2 - v ^ 2) := by
  decide

lemma lift_coords {x : D} (hx : x ∈ unitary D) :
    ∃ A B C E : ℤ_[3], x.re = A ∧ x.imI = B ∧ x.imJ = C ∧ x.imK = E ∧
      PadicInt.toZMod A ^ 2 - 2 * PadicInt.toZMod B ^ 2 = 1 := by
  obtain ⟨h1, h2, h3, h4⟩ := integral hx
  obtain ⟨A, hA⟩ : ∃ A : ℤ_[3], x.re = A := ⟨⟨_, h1⟩, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℤ_[3], x.imI = B := ⟨⟨_, h2⟩, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C : ℤ_[3], x.imJ = C := ⟨⟨_, h3⟩, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : ℤ_[3], x.imK = E := ⟨⟨_, h4⟩, rfl⟩
  refine ⟨A, B, C, E, hA, hB, hC, hE, ?_⟩
  have h := norm_eq_of_mem hx
  have key : A ^ 2 - 2 * B ^ 2 - 3 * C ^ 2 + 6 * E ^ 2 = 1 := by
    apply PadicInt.ext
    push_cast [c2, c3, c6]
    rw [← hA, ← hB, ← hC, ← hE]
    exact h
  have h5 := congrArg (PadicInt.toZMod : ℤ_[3] →+* ZMod 3) key
  simpa only [map_sub, map_add, map_mul, map_pow, map_ofNat, map_one, z3, z6, zero_mul, sub_zero,
    add_zero] using h5

lemma chi_mul {x y : D} (hx : x ∈ unitary D) (hy : y ∈ unitary D) :
    chiFun (x * y) = chiFun x * chiFun y := by
  obtain ⟨A, B, C, E, hA, hB, hC, hE, hN⟩ := lift_coords hx
  obtain ⟨A', B', C', E', hA', hB', hC', hE', hN'⟩ := lift_coords hy
  have hre : (x * y).re = ((A * A' + 2 * B * B' + 3 * C * C' - 6 * E * E' : ℤ_[3]) : ℚ_[3]) := by
    rw [QuaternionAlgebra.re_mul, hA, hB, hC, hE, hA', hB', hC', hE']
    push_cast [c2, c3, c6]
    ring
  have him : (x * y).imI = ((A * B' + B * A' - 3 * C * E' + 3 * E * C' : ℤ_[3]) : ℚ_[3]) := by
    rw [QuaternionAlgebra.imI_mul, hA, hB, hC, hE, hA', hB', hC', hE']
    push_cast [c2, c3, c6]
    ring
  unfold chiFun
  rw [hre, him, hA, hB, hA', hB', red_coe, red_coe, red_coe, red_coe, red_coe, red_coe]
  simp only [map_sub, map_add, map_mul, map_ofNat, z3, z6, zero_mul, sub_zero, add_zero]
  exact f3mul _ _ _ _ hN hN'

lemma red_one : red 1 = 1 := by
  have := red_coe 1
  simpa using this

lemma red_zero : red 0 = 0 := by
  have := red_coe 0
  simpa using this

lemma red_two : red 2 = 2 := by
  have := red_coe 2
  rw [c2, map_ofNat] at this
  exact this

lemma red_three : red 3 = 0 := by
  have := red_coe 3
  rw [c3, map_ofNat, z3] at this
  exact this

/-- The character: a homomorphism from the norm one group to the commutative monoid `ZMod 3`. -/
noncomputable def chi : unitary D →* ZMod 3 where
  toFun x := chiFun x.1
  map_one' := by
    show chiFun 1 = 1
    unfold chiFun
    rw [QuaternionAlgebra.re_one, QuaternionAlgebra.imI_one, red_one, red_zero]
    decide
  map_mul' x y := chi_mul x.2 y.2

/-- The element `3 + 2 i`, of reduced norm `9 - 2 * 4 = 1`. -/
noncomputable def x0 : unitary D :=
  ⟨⟨3, 2, 0, 0⟩, mem_of_norm_eq (by norm_num)⟩

lemma chi_x0 : chi x0 = 2 := by
  show chiFun (⟨3, 2, 0, 0⟩ : D) = 2
  unfold chiFun
  rw [red_three, red_two]
  decide

end OMA.P_mo_163339

open OMA.S_mo_163339 OMA.P_mo_163339 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_163339.main) := by
  intro h
  have h1 : x0 ∈ commutator (unitary D) := by
    rw [h.commutator_eq_top]
    exact Subgroup.mem_top _
  have h2 := Abelianization.commutator_subset_ker chi.toHomUnits h1
  rw [MonoidHom.mem_ker] at h2
  have h3 : chi x0 = 1 := by
    have := congrArg Units.val h2
    simpa using this
  rw [chi_x0] at h3
  exact absurd h3 (by decide)
