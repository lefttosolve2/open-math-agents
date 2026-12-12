import OMAStatements.S_mo_127953
import Mathlib

/-!
An integral representative `x` gives the cocycle `n ↦ x^n g^(-n)`, which dies in `H`
through any `t` with `t x = g t`. Conversely a cocycle `a` makes `n ↦ a n * g^n` a
homomorphism, hence equal to `x^n` with `x = a 1 * g`, and triviality in `H` gives
`t x = g t`. Equal cohomology classes give a conjugator at `n = 1`.
The second part is the torsor property of the transporter: `c = k⁻¹ l`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_127953.main := by
  intro H _ K g
  have hcoc : ∀ x : K, ∀ m n : ℤ, x ^ (m + n) * (g ^ (m + n))⁻¹ =
      x ^ m * (g ^ m)⁻¹ * (g ^ m * (x ^ n * (g ^ n)⁻¹) * (g ^ m)⁻¹) := by
    intro x m n
    rw [zpow_add, zpow_add]
    group
  let cocOf : OMA.S_mo_127953.Integral K g → OMA.S_mo_127953.Coc g :=
    fun x => ⟨fun n => x.val ^ n * (g ^ n)⁻¹, hcoc x.val⟩
  have hker : ∀ x : OMA.S_mo_127953.Integral K g,
      OMA.S_mo_127953.comparison K g (Quotient.mk _ (cocOf x)) =
        OMA.S_mo_127953.neutral (g : H) := by
    intro x
    obtain ⟨t, ht⟩ := x.property
    apply Quotient.sound
    refine ⟨t, fun n => ?_⟩
    show t * (((x.val ^ n * (g ^ n)⁻¹ : K) : H) * (g : H) ^ n) = (1 * (g : H) ^ n) * t
    rw [Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_zpow, Subgroup.coe_zpow,
      inv_mul_cancel_right, one_mul]
    exact SemiconjBy.zpow_right ht n
  have hrel : ∀ x y : OMA.S_mo_127953.Integral K g,
      Quotient.mk (OMA.S_mo_127953.integralRel K g) x = Quotient.mk _ y ↔
        ∃ k : K, k * x.val = y.val * k := by
    intro x y
    constructor
    · intro h
      obtain ⟨k, hk⟩ := Quotient.exact h
      exact ⟨k, hk 0⟩
    · rintro ⟨k, hk⟩
      exact Quotient.sound ⟨k, fun _ => hk⟩
  let f : OMA.S_mo_127953.Integral K g → OMA.S_mo_127953.KernelSet K g :=
    fun x => ⟨Quotient.mk _ (cocOf x), hker x⟩
  have hf : ∀ x y : OMA.S_mo_127953.Integral K g,
      @HasEquiv.Equiv _ (@instHasEquivOfSetoid _ (OMA.S_mo_127953.integralRel K g)) x y →
        f x = f y := by
    rintro x y ⟨k, hk⟩
    apply Subtype.ext
    apply Quotient.sound
    refine ⟨k, fun n => ?_⟩
    show k * (x.val ^ n * (g ^ n)⁻¹ * g ^ n) = (y.val ^ n * (g ^ n)⁻¹ * g ^ n) * k
    rw [inv_mul_cancel_right, inv_mul_cancel_right]
    exact SemiconjBy.zpow_right (hk 0) n
  let e0 : OMA.S_mo_127953.Classes K g → OMA.S_mo_127953.KernelSet K g := Quotient.lift f hf
  have hinj : Function.Injective e0 := by
    rintro ⟨x⟩ ⟨y⟩ h
    have h' : Quotient.mk (OMA.S_mo_127953.cohom g) (cocOf x) = Quotient.mk _ (cocOf y) :=
      congrArg Subtype.val h
    obtain ⟨k, hk⟩ := Quotient.exact h'
    apply Quotient.sound
    refine ⟨k, fun _ => ?_⟩
    have h1 : k * (x.val ^ (1 : ℤ) * (g ^ (1 : ℤ))⁻¹ * g ^ (1 : ℤ)) =
        (y.val ^ (1 : ℤ) * (g ^ (1 : ℤ))⁻¹ * g ^ (1 : ℤ)) * k := hk 1
    rw [inv_mul_cancel_right, inv_mul_cancel_right, zpow_one, zpow_one] at h1
    exact h1
  have hsurj : Function.Surjective e0 := by
    rintro ⟨⟨a⟩, hc⟩
    obtain ⟨t, ht⟩ := Quotient.exact hc
    obtain ⟨h, hdef⟩ : ∃ h : ℤ → K, ∀ n, h n = a.val n * g ^ n := ⟨_, fun _ => rfl⟩
    have hmul : ∀ m n : ℤ, h (m + n) = h m * h n := by
      intro m n
      rw [hdef, hdef, hdef, a.property m n, zpow_add]
      group
    have h0 : h 0 = 1 := mul_left_cancel (a := h 0) (by rw [← hmul 0 0, add_zero, mul_one])
    have hpow : ∀ n : ℤ, h n = h 1 ^ n := by
      intro n
      induction n using Int.induction_on with
      | zero => rw [h0, zpow_zero]
      | succ i ih => rw [hmul, ih, zpow_add_one]
      | pred i ih =>
        have h2 := hmul (-(i : ℤ) - 1) 1
        rw [sub_add_cancel, ih] at h2
        rw [zpow_sub_one, h2, mul_inv_cancel_right]
    have hx : t * ((h 1 : K) : H) = (g : H) * t := by
      have h1 : t * (((a.val 1 : K) : H) * (g : H) ^ (1 : ℤ)) = (1 * (g : H) ^ (1 : ℤ)) * t :=
        ht 1
      rw [one_mul, zpow_one] at h1
      rw [hdef, Subgroup.coe_mul, Subgroup.coe_zpow, zpow_one]
      exact h1
    let x : OMA.S_mo_127953.Integral K g := ⟨h 1, t, hx⟩
    have hca : cocOf x = a := by
      apply Subtype.ext
      funext n
      show h 1 ^ n * (g ^ n)⁻¹ = a.val n
      rw [← hpow n, hdef, mul_inv_cancel_right]
    refine ⟨Quotient.mk _ x, ?_⟩
    apply Subtype.ext
    exact congrArg (Quotient.mk _) hca
  refine ⟨⟨Equiv.ofBijective e0 ⟨hinj, hsurj⟩, fun x => ⟨cocOf x, fun _ => rfl, rfl⟩⟩, ?_⟩
  intro x y
  rw [hrel]
  constructor
  · intro hk
    refine ⟨hk, fun k l hk' hl => ⟨k⁻¹ * l, ⟨?_, ?_⟩, ?_⟩⟩
    · exact (SemiconjBy.inv_symm_left_iff.mpr (show SemiconjBy k x.val y.val from hk')).mul_left hl
    · exact mul_inv_cancel_left k l
    · rintro c ⟨_, hc⟩
      exact eq_inv_mul_of_mul_eq hc
  · exact fun h => h.1
