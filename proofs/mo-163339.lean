import OMAStatements.S_mo_163339
import Mathlib

/-!
Disproof.  If `x ∈ unitary D` then `x.re² - 2 x.imI² - 3 x.imJ² + 6 x.imK² = 1`, and since
`‖a² - 2b²‖ = max(‖a‖,‖b‖)²` is an even power of `3` while `‖3(c² - 2d²)‖` is an odd one, all
coordinates are `3`-adic integers.  Reducing modulo `3`, `χ(x) = a² + 2b²` (with `a, b` the
residues of `x.re, x.imI`) is multiplicative on `unitary D` (the `j`, `k` parts of a product only
contribute multiples of `3`, and `a² + b² = 1` forces `ab = 0`).  So `χ` is a homomorphism to the
abelian group `(ZMod 3)ˣ`, trivial on commutators, but `χ(3 + 2i) = 2 ≠ 1`.
-/

open OMA.S_mo_163339

lemma norm_two3 : ‖(2 : ℚ_[3])‖ = 1 := by
  have := (Padic.norm_natCast_eq_one_iff (p := 3) (n := 2)).2 (by norm_num)
  exact_mod_cast this

lemma norm_three3 : ‖(3 : ℚ_[3])‖ = 3⁻¹ := by
  have := Padic.norm_p (p := 3)
  exact_mod_cast this

lemma unit_case (t : ℚ_[3]) (ht : ‖t‖ = 1) : ‖1 - 2 * t ^ 2‖ = 1 := by
  set T : ℤ_[3] := ⟨t, ht.le⟩
  have hT : ‖T‖ = 1 := ht
  have hu : IsUnit T := PadicInt.isUnit_iff.2 hT
  have hr : PadicInt.toZMod T ≠ 0 := (hu.map PadicInt.toZMod).ne_zero
  have hsq : ∀ z : ZMod 3, z ≠ 0 → 1 - 2 * z ^ 2 ≠ 0 := by decide
  have h1 : PadicInt.toZMod (1 - 2 * T ^ 2) ≠ 0 := by
    simpa [map_ofNat] using hsq _ hr
  have h2 : ¬ (1 - 2 * T ^ 2) ∈ IsLocalRing.maximalIdeal ℤ_[3] := by
    rw [← PadicInt.ker_toZMod, RingHom.mem_ker]; exact h1
  have h3 : IsUnit (1 - 2 * T ^ 2) := by
    by_contra h; exact h2 h
  have h4 := PadicInt.isUnit_iff.1 h3
  rw [PadicInt.norm_def] at h4
  have e : ((1 - 2 * T ^ 2 : ℤ_[3]) : ℚ_[3]) = 1 - 2 * t ^ 2 := by push_cast; rfl
  rwa [e] at h4

lemma normA (a b : ℚ_[3]) : ‖a ^ 2 - 2 * b ^ 2‖ = max ‖a‖ ‖b‖ ^ 2 := by
  have e2 : ‖2 * b ^ 2‖ = ‖b‖ ^ 2 := by rw [norm_mul, norm_two3, one_mul, norm_pow]
  rcases lt_trichotomy ‖a‖ ‖b‖ with h | h | h
  · have hne : ‖a ^ 2‖ ≠ ‖-(2 * b ^ 2)‖ := by
      rw [norm_neg, e2, norm_pow]; exact (pow_lt_pow_left₀ h (norm_nonneg _) two_ne_zero).ne
    rw [sub_eq_add_neg, Padic.add_eq_max_of_ne hne, norm_neg, e2, norm_pow, max_eq_right h.le,
      max_eq_right (pow_le_pow_left₀ (norm_nonneg _) h.le 2)]
  · by_cases ha : a = 0
    · have hb : b = 0 := by
        rw [ha, norm_zero] at h; exact norm_eq_zero.1 h.symm
      simp [ha, hb]
    · have hna : ‖a‖ ≠ 0 := norm_ne_zero_iff.2 ha
      have ht : ‖b / a‖ = 1 := by rw [norm_div, ← h, div_self hna]
      have e : a ^ 2 - 2 * b ^ 2 = a ^ 2 * (1 - 2 * (b / a) ^ 2) := by field_simp
      rw [e, norm_mul, unit_case _ ht, mul_one, norm_pow, ← h, max_self]
  · have hne : ‖a ^ 2‖ ≠ ‖-(2 * b ^ 2)‖ := by
      rw [norm_neg, e2, norm_pow]; exact (pow_lt_pow_left₀ h (norm_nonneg _) two_ne_zero).ne'
    rw [sub_eq_add_neg, Padic.add_eq_max_of_ne hne, norm_neg, e2, norm_pow, max_eq_left h.le,
      max_eq_left (pow_le_pow_left₀ (norm_nonneg _) h.le 2)]

lemma max_zpow (a b : ℚ_[3]) (h : a ≠ 0 ∨ b ≠ 0) : ∃ k : ℤ, max ‖a‖ ‖b‖ = (3 : ℝ) ^ k := by
  have key : ∀ x : ℚ_[3], x ≠ 0 → ∃ k : ℤ, ‖x‖ = (3 : ℝ) ^ k := by
    intro x hx
    exact ⟨-x.valuation, by exact_mod_cast Padic.norm_eq_zpow_neg_valuation hx⟩
  rcases le_total ‖a‖ ‖b‖ with hab | hab
  · rw [max_eq_right hab]
    by_cases hb : b = 0
    · have : a = 0 := by
        rw [hb, norm_zero] at hab; exact norm_eq_zero.1 (le_antisymm hab (norm_nonneg _))
      exact absurd h (by simp [this, hb])
    · exact key b hb
  · rw [max_eq_left hab]
    by_cases ha : a = 0
    · have : b = 0 := by
        rw [ha, norm_zero] at hab; exact norm_eq_zero.1 (le_antisymm hab (norm_nonneg _))
      exact absurd h (by simp [this, ha])
    · exact key a ha

lemma integral (a b c d : ℚ_[3]) (h : a ^ 2 - 2 * b ^ 2 - 3 * c ^ 2 + 6 * d ^ 2 = 1) :
    ‖a‖ ≤ 1 ∧ ‖b‖ ≤ 1 ∧ ‖c‖ ≤ 1 ∧ ‖d‖ ≤ 1 := by
  set A := a ^ 2 - 2 * b ^ 2 with hA
  set C := c ^ 2 - 2 * d ^ 2 with hC
  have hAC : A + -(3 * C) = 1 := by rw [hA, hC]; linear_combination h
  have nA := normA a b
  have nC : ‖-(3 * C)‖ = 3⁻¹ * max ‖c‖ ‖d‖ ^ 2 := by
    rw [norm_neg, norm_mul, norm_three3, hC, normA]
  have hM0 : ∀ x y : ℚ_[3], max ‖x‖ ‖y‖ = 0 → x = 0 ∧ y = 0 := by
    intro x y hxy
    have h1 : ‖x‖ = 0 := le_antisymm (hxy ▸ le_max_left _ _) (norm_nonneg _)
    have h2 : ‖y‖ = 0 := le_antisymm (hxy ▸ le_max_right _ _) (norm_nonneg _)
    exact ⟨norm_eq_zero.1 h1, norm_eq_zero.1 h2⟩
  have hne : ‖A‖ ≠ ‖-(3 * C)‖ := by
    intro heq
    rw [nA, nC] at heq
    by_cases hab : a = 0 ∧ b = 0
    · by_cases hcd : c = 0 ∧ d = 0
      · have e1 : A = 0 := by rw [hA, hab.1, hab.2]; ring
        have e2 : C = 0 := by rw [hC, hcd.1, hcd.2]; ring
        rw [e1, e2] at hAC; norm_num at hAC
      · rw [hab.1, hab.2] at heq
        simp only [norm_zero, max_self] at heq
        have : max ‖c‖ ‖d‖ = 0 := by
          have : max ‖c‖ ‖d‖ ^ 2 = 0 := by linarith
          exact pow_eq_zero_iff (two_ne_zero) |>.1 this
        exact hcd (hM0 c d this)
    · by_cases hcd : c = 0 ∧ d = 0
      · rw [hcd.1, hcd.2] at heq
        simp only [norm_zero, max_self] at heq
        have : max ‖a‖ ‖b‖ = 0 := by
          have : max ‖a‖ ‖b‖ ^ 2 = 0 := by linarith
          exact pow_eq_zero_iff (two_ne_zero) |>.1 this
        exact hab (hM0 a b this)
      · obtain ⟨k, hk⟩ := max_zpow a b (by tauto)
        obtain ⟨l, hl⟩ := max_zpow c d (by tauto)
        rw [hk, hl, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul,
          show (3 : ℝ)⁻¹ = 3 ^ (-1 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)] at heq
        have := zpow_right_injective₀ (by norm_num : (0:ℝ) < 3) (by norm_num : (3:ℝ) ≠ 1) heq
        push_cast at this
        omega
  have hmax := Padic.add_eq_max_of_ne hne
  rw [hAC, norm_one] at hmax
  have h1 : max ‖a‖ ‖b‖ ^ 2 ≤ 1 := by rw [← nA, hmax]; exact le_max_left _ _
  have h2 : 3⁻¹ * max ‖c‖ ‖d‖ ^ 2 ≤ 1 := by rw [← nC, hmax]; exact le_max_right _ _
  have hab : max ‖a‖ ‖b‖ ≤ 1 := by
    by_contra hc; push Not at hc
    have : 1 < max ‖a‖ ‖b‖ ^ 2 := one_lt_pow₀ hc two_ne_zero
    linarith
  have hcd : max ‖c‖ ‖d‖ ≤ 1 := by
    by_cases hz : c = 0 ∧ d = 0
    · simp [hz.1, hz.2]
    · obtain ⟨l, hl⟩ := max_zpow c d (by tauto)
      rw [hl] at h2 ⊢
      have h3 : ((3 : ℝ) ^ l) ^ 2 ≤ 3 := by linarith
      rw [← zpow_natCast, ← zpow_mul] at h3
      have h4 : l * ((2 : ℕ) : ℤ) ≤ 1 := by
        by_contra hc; push Not at hc
        have : (3 : ℝ) ^ (1 : ℤ) < 3 ^ (l * ((2 : ℕ) : ℤ)) := zpow_lt_zpow_right₀ (by norm_num) hc
        rw [zpow_one] at this; linarith
      have : l ≤ 0 := by push_cast at h4; omega
      exact zpow_le_one_of_nonpos₀ (by norm_num) this
  exact ⟨(le_max_left _ _).trans hab, (le_max_right _ _).trans hab,
    (le_max_left _ _).trans hcd, (le_max_right _ _).trans hcd⟩

private lemma normSq_re (x : D) :
    (star x * x).re = x.re ^ 2 - 2 * x.imI ^ 2 - 3 * x.imJ ^ 2 + 6 * x.imK ^ 2 := by
  simp [QuaternionAlgebra.re_mul]
  ring

private lemma integ (x : unitary D) :
    ‖(x : D).re‖ ≤ 1 ∧ ‖(x : D).imI‖ ≤ 1 ∧ ‖(x : D).imJ‖ ≤ 1 ∧ ‖(x : D).imK‖ ≤ 1 := by
  have h := (Unitary.mem_iff.1 x.2).1
  have h2 := congrArg QuaternionAlgebra.re h
  rw [normSq_re] at h2
  exact integral _ _ _ _ (by simpa using h2)

private noncomputable def lift (q : ℚ_[3]) (h : ‖q‖ ≤ 1) : ZMod 3 := PadicInt.toZMod ⟨q, h⟩

private noncomputable def chiFun (x : unitary D) : ZMod 3 :=
  lift _ (integ x).1 ^ 2 + 2 * lift _ (integ x).2.1 ^ 2

private lemma c2 : ((2 : ℤ_[3]) : ℚ_[3]) = 2 := by norm_cast
private lemma c3 : ((3 : ℤ_[3]) : ℚ_[3]) = 3 := by norm_cast
private lemma c6 : ((6 : ℤ_[3]) : ℚ_[3]) = 6 := by norm_cast

private lemma lift_eq (q : ℚ_[3]) (h : ‖q‖ ≤ 1) (Q : ℤ_[3]) (hQ : (Q : ℚ_[3]) = q) :
    lift q h = PadicInt.toZMod Q := by
  unfold lift
  congr 1
  exact Subtype.ext hQ.symm

private lemma zmod_identity : ∀ a b c d : ZMod 3, a ^ 2 - 2 * b ^ 2 = 1 → c ^ 2 - 2 * d ^ 2 = 1 →
    (a * c + 2 * b * d) ^ 2 + 2 * (a * d + b * c) ^ 2 = (a ^ 2 + 2 * b ^ 2) * (c ^ 2 + 2 * d ^ 2) := by
  decide

private lemma norm_mod (x : unitary D) :
    lift _ (integ x).1 ^ 2 - 2 * lift _ (integ x).2.1 ^ 2 = 1 := by
  obtain ⟨h0, h1, h2, h3⟩ := integ x
  set X0 : ℤ_[3] := ⟨(x : D).re, h0⟩
  set X1 : ℤ_[3] := ⟨(x : D).imI, h1⟩
  set X2 : ℤ_[3] := ⟨(x : D).imJ, h2⟩
  set X3 : ℤ_[3] := ⟨(x : D).imK, h3⟩
  have hn := congrArg QuaternionAlgebra.re (Unitary.mem_iff.1 x.2).1
  rw [normSq_re] at hn
  have hN : X0 ^ 2 - 2 * X1 ^ 2 - 3 * X2 ^ 2 + 6 * X3 ^ 2 = 1 := by
    apply Subtype.ext
    simp only [PadicInt.coe_add, PadicInt.coe_sub, PadicInt.coe_mul, PadicInt.coe_pow, c2, c3, c6]
    simpa [X0, X1, X2, X3] using hn
  have := congrArg PadicInt.toZMod hN
  simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, map_one] at this
  rw [lift_eq _ _ X0 rfl, lift_eq _ _ X1 rfl]
  have h3z : (3 : ZMod 3) = 0 := rfl
  have h6z : (6 : ZMod 3) = 0 := rfl
  rw [h3z, h6z] at this
  simpa using this

private lemma chi_mul (x y : unitary D) : chiFun (x * y) = chiFun x * chiFun y := by
  obtain ⟨x0, x1, x2, x3⟩ := integ x
  obtain ⟨y0, y1, y2, y3⟩ := integ y
  set X0 : ℤ_[3] := ⟨(x : D).re, x0⟩
  set X1 : ℤ_[3] := ⟨(x : D).imI, x1⟩
  set X2 : ℤ_[3] := ⟨(x : D).imJ, x2⟩
  set X3 : ℤ_[3] := ⟨(x : D).imK, x3⟩
  set Y0 : ℤ_[3] := ⟨(y : D).re, y0⟩
  set Y1 : ℤ_[3] := ⟨(y : D).imI, y1⟩
  set Y2 : ℤ_[3] := ⟨(y : D).imJ, y2⟩
  set Y3 : ℤ_[3] := ⟨(y : D).imK, y3⟩
  have hre : lift _ (integ (x * y)).1 =
      PadicInt.toZMod (X0 * Y0 + 2 * X1 * Y1 + 3 * X2 * Y2 - 6 * X3 * Y3) := by
    apply lift_eq
    simp only [PadicInt.coe_add, PadicInt.coe_sub, PadicInt.coe_mul, PadicInt.coe_pow, c2, c3, c6]
    show _ = ((x : D) * (y : D)).re
    rw [QuaternionAlgebra.re_mul]
    simp only [X0, X1, X2, X3, Y0, Y1, Y2, Y3]
    ring
  have him : lift _ (integ (x * y)).2.1 =
      PadicInt.toZMod (X0 * Y1 + X1 * Y0 - 3 * X2 * Y3 + 3 * X3 * Y2) := by
    apply lift_eq
    simp only [PadicInt.coe_add, PadicInt.coe_sub, PadicInt.coe_mul, PadicInt.coe_pow, c2, c3, c6]
    show _ = ((x : D) * (y : D)).imI
    rw [QuaternionAlgebra.imI_mul]
    simp only [X0, X1, X2, X3, Y0, Y1, Y2, Y3]
    ring
  have h3z : (3 : ZMod 3) = 0 := rfl
  have h6z : (6 : ZMod 3) = 0 := rfl
  unfold chiFun
  rw [hre, him]
  simp only [map_sub, map_add, map_mul, map_ofNat, h3z, h6z, zero_mul, add_zero, sub_zero]
  rw [lift_eq _ _ X0 rfl, lift_eq _ _ X1 rfl, lift_eq _ _ Y0 rfl, lift_eq _ _ Y1 rfl]
  have nx := norm_mod x
  have ny := norm_mod y
  rw [lift_eq _ _ X0 rfl, lift_eq _ _ X1 rfl] at nx
  rw [lift_eq _ _ Y0 rfl, lift_eq _ _ Y1 rfl] at ny
  exact zmod_identity _ _ _ _ nx ny

private noncomputable def chi : unitary D →* ZMod 3 where
  toFun := chiFun
  map_one' := by
    unfold chiFun
    rw [lift_eq _ _ 1 (by simp), lift_eq _ _ 0 (by simp)]
    simp
  map_mul' := chi_mul

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_163339.main) := by
  intro hP
  have hα : (⟨3, 2, 0, 0⟩ : D) ∈ unitary D := by
    rw [Unitary.mem_iff]
    constructor <;> ext <;>
      simp <;> norm_num
  let α : unitary D := ⟨_, hα⟩
  have h1 : chi.toHomUnits α = 1 := by
    have : α ∈ commutator (unitary D) := by rw [hP.commutator_eq_top]; trivial
    exact Abelianization.commutator_subset_ker _ this
  have h2 : chi α = 1 := by
    have := congrArg Units.val h1
    simpa using this
  have h3 : chi α = 2 := by
    show chiFun α = 2
    unfold chiFun
    rw [lift_eq _ _ 3 c3, lift_eq _ _ 2 c2]
    simp only [map_ofNat]
    decide
  rw [h2] at h3
  exact absurd h3 (by decide)
