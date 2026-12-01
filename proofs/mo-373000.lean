import OMAStatements.S_mo_373000

/-!
# Groups with trivial outer automorphism group and prescribed center

Complete proof of `OMA.S_mo_373000.main`: every abelian group `A` is the center of a group `G`
with `Out(G) = 1`, constructed as a perfect central extension of a complete star of infinite
symmetric groups.
-/

namespace OMA373000

open Classical

section Section1_CentralExtensionRigidity

/-- A group is abelian-perfect if every homomorphism into a commutative group is trivial. -/
def IsAbelianPerfect (G : Type) [Group G] : Prop :=
  ∀ (C : Type) [CommGroup C] (f : G →* C) (x : G), f x = 1

/-- A group is complete if it has trivial center and every automorphism is inner. -/
def IsComplete (K : Type) [Group K] : Prop :=
  (∀ z : K, (∀ x : K, z * x = x * z) → z = 1) ∧
  (∀ ψ : K ≃* K, ∃ k : K, ∀ x : K, ψ x = k * x * k⁻¹)

/-- Central-extension rigidity: if `G` is abelian-perfect, `ι : A ↪* G` is central,
and `π : G →* K` is surjective with `π.ker = ι.range` onto a complete group `K`,
then `Out(G) = 1` and `Z(G) ≃* A`. -/
theorem central_extension_rigidity
    {A G K : Type} [CommGroup A] [Group G] [Group K]
    (ι : A →* G) (hι_inj : Function.Injective ι)
    (hι_cent : ∀ a : A, ∀ x : G, ι a * x = x * ι a)
    (π : G →* K) (hπ_surj : Function.Surjective π)
    (h_exact : π.ker = ι.range)
    (hG_perf : IsAbelianPerfect G)
    (hK_comp : IsComplete K) :
    (∀ φ : G ≃* G, ∃ g : G, ∀ x : G, φ x = g * x * g⁻¹) ∧
    Nonempty (Subgroup.center G ≃* A) := by
  have hZ_eq_range : Subgroup.center G = ι.range := by
    apply le_antisymm
    · intro z hz
      have hzK : ∀ y : K, π z * y = y * π z := by
        intro y
        rcases hπ_surj y with ⟨x, rfl⟩
        rw [← map_mul, ← map_mul]
        have hzx : x * z = z * x := (Subgroup.mem_center_iff.mp hz) x
        rw [hzx]
      have hz1 : π z = 1 := hK_comp.1 (π z) hzK
      rw [← h_exact]
      exact hz1
    · rintro _ ⟨a, rfl⟩
      rw [Subgroup.mem_center_iff]
      intro x
      exact (hι_cent a x).symm
  have h_center_equiv : Nonempty (Subgroup.center G ≃* A) := by
    let e₁ : Subgroup.center G ≃* ι.range := MulEquiv.subgroupCongr hZ_eq_range
    let e₂ : A ≃* ι.range := MulEquiv.ofBijective ι.rangeRestrict
      ⟨fun a b h => hι_inj (congrArg Subtype.val h), ι.rangeRestrict_surjective⟩
    exact ⟨e₁.trans e₂.symm⟩
  refine ⟨?_, h_center_equiv⟩
  intro φ
  have hφ_ker : ∀ x : G, x ∈ π.ker → φ x ∈ π.ker := by
    intro x hx
    rw [h_exact, ← hZ_eq_range] at hx ⊢
    rw [Subgroup.mem_center_iff] at hx ⊢
    intro y
    have h := congrArg φ (hx (φ.symm y))
    simp only [map_mul, MulEquiv.apply_symm_apply] at h
    exact h
  have hφ_ker_symm : ∀ x : G, φ x ∈ π.ker → x ∈ π.ker := by
    intro x hx
    rw [h_exact, ← hZ_eq_range] at hx ⊢
    rw [Subgroup.mem_center_iff] at hx ⊢
    intro y
    apply φ.injective
    simp only [map_mul]
    exact hx (φ y)
  let liftK : K → K := fun k => π (φ (Classical.choose (hπ_surj k)))
  have h_liftK_eq : ∀ x : G, liftK (π x) = π (φ x) := by
    intro x
    dsimp [liftK]
    set x' := Classical.choose (hπ_surj (π x))
    have hx' : π x' = π x := Classical.choose_spec (hπ_surj (π x))
    have hdiff : x' * x⁻¹ ∈ π.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, hx', mul_inv_cancel]
    have hφdiff : φ (x' * x⁻¹) ∈ π.ker := hφ_ker _ hdiff
    rw [MonoidHom.mem_ker, map_mul, map_inv, map_mul, map_inv] at hφdiff
    exact eq_of_mul_inv_eq_one hφdiff
  have h_liftK_one : liftK 1 = 1 := by
    rw [← map_one π, h_liftK_eq, map_one, map_one]
  have h_liftK_mul : ∀ x y : K, liftK (x * y) = liftK x * liftK y := by
    intro x y
    rcases hπ_surj x with ⟨gx, rfl⟩
    rcases hπ_surj y with ⟨gy, rfl⟩
    rw [← map_mul, h_liftK_eq, h_liftK_eq, h_liftK_eq, map_mul, map_mul]
  have h_liftK_inj : Function.Injective liftK := by
    intro x y hxy
    rcases hπ_surj x with ⟨gx, rfl⟩
    rcases hπ_surj y with ⟨gy, rfl⟩
    rw [h_liftK_eq, h_liftK_eq] at hxy
    have h1 : φ (gx * gy⁻¹) ∈ π.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, map_mul, map_inv, hxy, mul_inv_cancel]
    have h2 : gx * gy⁻¹ ∈ π.ker := hφ_ker_symm _ h1
    rw [MonoidHom.mem_ker, map_mul, map_inv] at h2
    exact eq_of_mul_inv_eq_one h2
  have h_liftK_surj : Function.Surjective liftK := by
    intro y
    rcases hπ_surj y with ⟨gy, rfl⟩
    refine ⟨π (φ.symm gy), ?_⟩
    rw [h_liftK_eq, MulEquiv.apply_symm_apply]
  let liftKHom : K →* K :=
    { toFun := liftK
      map_one' := h_liftK_one
      map_mul' := h_liftK_mul }
  let ψ : K ≃* K := MulEquiv.ofBijective liftKHom ⟨h_liftK_inj, h_liftK_surj⟩
  rcases hK_comp.2 ψ with ⟨k, hk⟩
  rcases hπ_surj k with ⟨g, rfl⟩
  have hf_mem : ∀ x : G, g⁻¹ * φ x * g * x⁻¹ ∈ Subgroup.center G := by
    intro x
    rw [hZ_eq_range, ← h_exact, MonoidHom.mem_ker]
    have hψ : π (φ x) = π g * π x * (π g)⁻¹ := by
      have := hk (π x)
      change liftKHom (π x) = π g * π x * (π g)⁻¹ at this
      simpa [liftKHom, h_liftK_eq] using this
    simp only [map_mul, map_inv, hψ]
    group
  let : CommGroup (Subgroup.center G) :=
    { mul_comm := fun a b => Subtype.ext ((Subgroup.mem_center_iff.mp a.2 b.1).symm) }
  let f : G →* Subgroup.center G :=
    { toFun := fun x => ⟨g⁻¹ * φ x * g * x⁻¹, hf_mem x⟩
      map_one' := by
        ext
        simp
      map_mul' := by
        intro x y
        ext
        simp only [Subgroup.coe_mul, map_mul]
        have hinv : (g⁻¹ * φ y * g * y⁻¹) * x⁻¹ = x⁻¹ * (g⁻¹ * φ y * g * y⁻¹) :=
          ((Subgroup.mem_center_iff.mp (hf_mem y)) x⁻¹).symm
        calc g⁻¹ * (φ x * φ y) * g * (x * y)⁻¹
            = g⁻¹ * φ x * g * ((g⁻¹ * φ y * g * y⁻¹) * x⁻¹) := by group
          _ = g⁻¹ * φ x * g * (x⁻¹ * (g⁻¹ * φ y * g * y⁻¹)) := by rw [hinv]
          _ = (g⁻¹ * φ x * g * x⁻¹) * (g⁻¹ * φ y * g * y⁻¹) := by group }
  refine ⟨g, fun x => ?_⟩
  have hx : f x = 1 := hG_perf (Subgroup.center G) f x
  have hx' : g⁻¹ * φ x * g * x⁻¹ = 1 := congrArg Subtype.val hx
  calc φ x = g * (g⁻¹ * φ x * g * x⁻¹) * x * g⁻¹ := by group
    _ = g * 1 * x * g⁻¹ := by rw [hx']
    _ = g * x * g⁻¹ := by group

end Section1_CentralExtensionRigidity

section Section2_DyadicAffine

/-- The additive group `ℤ[1/2]` realized as a structure wrapping `ℚ`. -/
structure DyadicQ : Type where
  val : ℚ
  prop : ∃ (n : ℕ) (m : ℤ), val = (m : ℚ) / (2 : ℚ) ^ n

namespace DyadicQ

theorem ext {x y : DyadicQ} (h : x.val = y.val) : x = y := by
  cases x; cases y; congr

instance : Zero DyadicQ := ⟨⟨0, 0, 0, by norm_num⟩⟩
instance : One DyadicQ := ⟨⟨1, 0, 1, by norm_num⟩⟩

instance : Add DyadicQ := ⟨fun x y => ⟨x.val + y.val, by
  rcases x.prop with ⟨nx, mx, hx⟩
  rcases y.prop with ⟨ny, my, hy⟩
  refine ⟨nx + ny, mx * (2 : ℤ) ^ ny + my * (2 : ℤ) ^ nx, ?_⟩
  rw [hx, hy]
  push_cast
  field_simp
  ring⟩⟩

instance : Neg DyadicQ := ⟨fun x => ⟨-x.val, by
  rcases x.prop with ⟨nx, mx, hx⟩
  exact ⟨nx, -mx, by rw [hx]; push_cast; ring⟩⟩⟩

instance : Sub DyadicQ := ⟨fun x y => ⟨x.val - y.val, by
  rcases x.prop with ⟨nx, mx, hx⟩
  rcases y.prop with ⟨ny, my, hy⟩
  refine ⟨nx + ny, mx * (2 : ℤ) ^ ny - my * (2 : ℤ) ^ nx, ?_⟩
  rw [hx, hy]
  push_cast
  field_simp
  ring⟩⟩

instance : SMul ℕ DyadicQ := ⟨fun n x => ⟨(n : ℚ) * x.val, by
  rcases x.prop with ⟨nx, mx, hx⟩
  exact ⟨nx, (n : ℤ) * mx, by rw [hx]; push_cast; ring⟩⟩⟩

instance : SMul ℤ DyadicQ := ⟨fun n x => ⟨(n : ℚ) * x.val, by
  rcases x.prop with ⟨nx, mx, hx⟩
  exact ⟨nx, n * mx, by rw [hx]; push_cast; ring⟩⟩⟩

@[simp] theorem val_zero : (0 : DyadicQ).val = 0 := rfl
@[simp] theorem val_one : (1 : DyadicQ).val = 1 := rfl
@[simp] theorem val_add (x y : DyadicQ) : (x + y).val = x.val + y.val := rfl
@[simp] theorem val_neg (x : DyadicQ) : (-x).val = -x.val := rfl
@[simp] theorem val_sub (x y : DyadicQ) : (x - y).val = x.val - y.val := rfl
@[simp] theorem val_nsmul (n : ℕ) (x : DyadicQ) : (n • x).val = (n : ℚ) * x.val := rfl
@[simp] theorem val_zsmul (n : ℤ) (x : DyadicQ) : (n • x).val = (n : ℚ) * x.val := rfl

instance : AddCommGroup DyadicQ where
  add_assoc a b c := by apply DyadicQ.ext; simp [add_assoc]
  zero_add a := by apply DyadicQ.ext; simp
  add_zero a := by apply DyadicQ.ext; simp
  nsmul n x := n • x
  nsmul_zero x := by apply DyadicQ.ext; simp
  nsmul_succ n x := by apply DyadicQ.ext; simp [add_mul, add_comm]
  zsmul n x := n • x
  zsmul_zero' x := by apply DyadicQ.ext; simp
  zsmul_succ' n x := by apply DyadicQ.ext; simp [add_mul]
  zsmul_neg' n x := by apply DyadicQ.ext; simp; ring
  neg_add_cancel a := by apply DyadicQ.ext; simp
  add_comm a b := by apply DyadicQ.ext; simp [add_comm]
  sub_eq_add_neg a b := by apply DyadicQ.ext; simp [sub_eq_add_neg]

/-- Embed `ℤ` into `DyadicQ`. -/
def ofInt (m : ℤ) : DyadicQ := ⟨(m : ℚ), 0, m, by norm_num⟩

theorem ofInt_injective : Function.Injective ofInt := by
  intro a b h
  have hq : (a : ℚ) = (b : ℚ) := congrArg DyadicQ.val h
  exact Int.cast_injective hq

instance : Infinite DyadicQ := Infinite.of_injective ofInt ofInt_injective

instance : Countable DyadicQ :=
  Function.Injective.countable (f := DyadicQ.val) fun _ _ h => DyadicQ.ext h

theorem mk_dyadicQ : Cardinal.mk DyadicQ = Cardinal.aleph0 :=
  Cardinal.mk_eq_aleph0 DyadicQ

/-- Divide a dyadic rational by `2 ^ n`. -/
def divPow2 (x : DyadicQ) (n : ℕ) : DyadicQ :=
  ⟨x.val / (2 : ℚ) ^ n, by
    rcases x.prop with ⟨nx, mx, hx⟩
    refine ⟨nx + n, mx, ?_⟩
    rw [hx, pow_add]
    ring⟩

@[simp]
theorem val_divPow2 (x : DyadicQ) (n : ℕ) :
    (divPow2 x n).val = x.val / (2 : ℚ) ^ n := rfl

end DyadicQ

/-- Value of a unit `(s, k) ∈ ℤˣ × ℤ` inside `ℚ`. -/
def unitVal (s : ℤˣ) (k : ℤ) : ℚ := (s : ℚ) * (2 : ℚ) ^ k

theorem unitVal_one : unitVal 1 0 = 1 := by simp [unitVal]

theorem unitVal_mul (s₁ s₂ : ℤˣ) (k₁ k₂ : ℤ) :
    unitVal (s₁ * s₂) (k₁ + k₂) = unitVal s₁ k₁ * unitVal s₂ k₂ := by
  simp only [unitVal, Units.val_mul, Int.cast_mul, zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]
  ring

theorem unitVal_ne_zero (s : ℤˣ) (k : ℤ) : unitVal s k ≠ 0 := by
  unfold unitVal
  have hs : (s : ℚ) ≠ 0 := by
    rcases Int.units_eq_one_or s with rfl | rfl <;> norm_num
  have hk : (2 : ℚ) ^ k ≠ 0 := zpow_ne_zero k (by norm_num)
  exact mul_ne_zero hs hk

theorem unitVal_eq_one_iff (s : ℤˣ) (k : ℤ) : unitVal s k = 1 ↔ s = 1 ∧ k = 0 := by
  constructor
  · intro h
    rcases Int.units_eq_one_or s with rfl | rfl
    · refine ⟨rfl, ?_⟩
      simp only [unitVal, Units.val_one, Int.cast_one, one_mul] at h
      by_contra hk
      rcases lt_or_gt_of_ne hk with hk_neg | hk_pos
      · have hlt : (2 : ℚ) ^ k < 1 := zpow_lt_one_of_neg₀ (by norm_num) hk_neg
        linarith
      · have hgt : 1 < (2 : ℚ) ^ k := one_lt_zpow₀ (by norm_num) hk_pos
        linarith
    · exfalso
      simp only [unitVal, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one,
        neg_mul, one_mul] at h
      have hpos : 0 < (2 : ℚ) ^ k := zpow_pos (by norm_num) k
      linarith
  · rintro ⟨rfl, rfl⟩
    exact unitVal_one

/-- Action of `(s, k) ∈ ℤˣ × ℤ` on `DyadicQ` by multiplication. -/
def unitMul (s : ℤˣ) (k : ℤ) (x : DyadicQ) : DyadicQ :=
  ⟨unitVal s k * x.val, by
    rcases x.prop with ⟨nx, mx, hx⟩
    by_cases hk : 0 ≤ k
    · lift k to ℕ using hk
      refine ⟨nx, (s : ℤ) * (2 : ℤ) ^ k * mx, ?_⟩
      rw [hx, unitVal, zpow_natCast]
      push_cast
      ring
    · have hk' : 0 ≤ -k := by omega
      lift -k to ℕ using hk' with m hm
      have hkm : k = -(m : ℤ) := by omega
      refine ⟨nx + m, (s : ℤ) * mx, ?_⟩
      rw [hx, unitVal, hkm, zpow_neg, zpow_natCast, pow_add]
      push_cast
      ring⟩

@[simp]
theorem val_unitMul (s : ℤˣ) (k : ℤ) (x : DyadicQ) :
    (unitMul s k x).val = unitVal s k * x.val := rfl

theorem unitMul_one_zero (x : DyadicQ) : unitMul 1 0 x = x := by
  apply DyadicQ.ext; simp [unitVal_one]

theorem unitMul_mul (s₁ s₂ : ℤˣ) (k₁ k₂ : ℤ) (x : DyadicQ) :
    unitMul (s₁ * s₂) (k₁ + k₂) x = unitMul s₁ k₁ (unitMul s₂ k₂ x) := by
  apply DyadicQ.ext
  simp [unitVal_mul, mul_assoc]

theorem unitMul_add (s : ℤˣ) (k : ℤ) (x y : DyadicQ) :
    unitMul s k (x + y) = unitMul s k x + unitMul s k y := by
  apply DyadicQ.ext; simp; ring

theorem unitMul_neg (s : ℤˣ) (k : ℤ) (x : DyadicQ) :
    unitMul s k (-x) = -unitMul s k x := by
  apply DyadicQ.ext; simp

theorem unitMul_zero (s : ℤˣ) (k : ℤ) : unitMul s k 0 = 0 := by
  apply DyadicQ.ext; simp

/-- Affine group `H₀ = ℤ[1/2] ⋊ ℤ[1/2]ˣ` acting on `ℤ[1/2]`. -/
structure H0 where
  b : DyadicQ
  s : ℤˣ
  k : ℤ

theorem H0.ext {x y : H0} (hb : x.b = y.b) (hs : x.s = y.s) (hk : x.k = y.k) : x = y := by
  cases x; cases y; congr

instance : One H0 := ⟨⟨0, 1, 0⟩⟩
instance : Mul H0 := ⟨fun x y => ⟨x.b + unitMul x.s x.k y.b, x.s * y.s, x.k + y.k⟩⟩
instance : Inv H0 := ⟨fun x => ⟨-(unitMul x.s⁻¹ (-x.k) x.b), x.s⁻¹, -x.k⟩⟩

@[simp] theorem H0.one_b : (1 : H0).b = 0 := rfl
@[simp] theorem H0.one_s : (1 : H0).s = 1 := rfl
@[simp] theorem H0.one_k : (1 : H0).k = 0 := rfl
@[simp] theorem H0.mul_b (x y : H0) : (x * y).b = x.b + unitMul x.s x.k y.b := rfl
@[simp] theorem H0.mul_s (x y : H0) : (x * y).s = x.s * y.s := rfl
@[simp] theorem H0.mul_k (x y : H0) : (x * y).k = x.k + y.k := rfl
@[simp] theorem H0.inv_b (x : H0) : x⁻¹.b = -(unitMul x.s⁻¹ (-x.k) x.b) := rfl
@[simp] theorem H0.inv_s (x : H0) : x⁻¹.s = x.s⁻¹ := rfl
@[simp] theorem H0.inv_k (x : H0) : x⁻¹.k = -x.k := rfl

instance : Group H0 where
  mul_assoc a b c := by
    apply H0.ext <;> simp [unitMul_add, unitMul_mul, add_assoc, mul_assoc]
  one_mul a := by
    apply H0.ext <;> simp [unitMul_one_zero]
  mul_one a := by
    apply H0.ext <;> simp [unitMul_zero]
  inv_mul_cancel a := by
    apply H0.ext
    · apply DyadicQ.ext
      simp only [H0.mul_b, H0.inv_b, H0.inv_s, H0.inv_k, H0.one_b, DyadicQ.val_add,
        DyadicQ.val_neg, val_unitMul, DyadicQ.val_zero]
      ring
    · simp
    · simp

/-- Faithful affine action `H0 →* Equiv.Perm DyadicQ`. -/
def h0ActFun (h : H0) : Equiv.Perm DyadicQ where
  toFun x := unitMul h.s h.k x + h.b
  invFun y := unitMul h.s⁻¹ (-h.k) (y - h.b)
  left_inv x := by
    apply DyadicQ.ext
    simp only [val_unitMul, add_sub_cancel_right]
    rw [← mul_assoc, ← unitVal_mul, inv_mul_cancel, neg_add_cancel, unitVal_one, one_mul]
  right_inv y := by
    apply DyadicQ.ext
    simp only [DyadicQ.val_add, val_unitMul, DyadicQ.val_sub]
    rw [← mul_assoc, ← unitVal_mul, mul_inv_cancel, add_neg_cancel, unitVal_one, one_mul,
      sub_add_cancel]

def h0Act : H0 →* Equiv.Perm DyadicQ where
  toFun := h0ActFun
  map_one' := by
    apply Equiv.Perm.ext; intro x; apply DyadicQ.ext
    simp [h0ActFun, unitVal_one]
  map_mul' a b := by
    apply Equiv.Perm.ext; intro x; apply DyadicQ.ext
    simp [h0ActFun, unitVal_mul]
    ring

@[simp]
theorem h0Act_apply (h : H0) (x : DyadicQ) :
    h0Act h x = unitMul h.s h.k x + h.b := rfl

theorem h0Act_injective : Function.Injective h0Act := by
  intro a b hab
  have h0 : h0Act a 0 = h0Act b 0 := congrArg (fun f => f 0) hab
  have h1 : h0Act a 1 = h0Act b 1 := congrArg (fun f => f 1) hab
  have hb : a.b = b.b := by
    simpa [h0Act_apply, unitMul_zero] using h0
  have hu : unitVal a.s a.k = unitVal b.s b.k := by
    have hq := congrArg DyadicQ.val h1
    have hbq := congrArg DyadicQ.val hb
    simp only [h0Act_apply, DyadicQ.val_add, val_unitMul, DyadicQ.val_one, mul_one] at hq
    linarith
  have h_one : unitVal (a.s * b.s⁻¹) (a.k - b.k) = 1 := by
    rw [sub_eq_add_neg, unitVal_mul, hu]
    have := unitVal_mul b.s b.s⁻¹ b.k (-b.k)
    rw [mul_inv_cancel, add_neg_cancel, unitVal_one] at this
    exact this.symm
  rcases (unitVal_eq_one_iff (a.s * b.s⁻¹) (a.k - b.k)).mp h_one with ⟨hs, hk⟩
  apply H0.ext
  · exact hb
  · exact mul_inv_eq_one.mp hs
  · omega

theorem h0Act_transitive : ∀ x y : DyadicQ, ∃ h : H0, h0Act h x = y := by
  intro x y
  refine ⟨⟨y - x, 1, 0⟩, ?_⟩
  apply DyadicQ.ext
  simp [h0Act_apply, unitVal_one]

theorem h0_center_trivial : ∀ h : H0, (∀ x : H0, h * x = x * h) → h = 1 := by
  intro h hcomm
  have h1 := hcomm ⟨1, 1, 0⟩
  have h1b : h.b + unitMul h.s h.k 1 = 1 + h.b := by
    simpa [unitMul_one_zero] using congrArg H0.b h1
  have hu : unitVal h.s h.k = 1 := by
    have hq := congrArg DyadicQ.val h1b
    simp only [DyadicQ.val_add, val_unitMul, DyadicQ.val_one, mul_one] at hq
    linarith
  rcases (unitVal_eq_one_iff h.s h.k).mp hu with ⟨hs, hk⟩
  have h2 := hcomm ⟨0, 1, 1⟩
  have h2b : h.b + unitMul h.s h.k 0 = 0 + unitMul 1 1 h.b := congrArg H0.b h2
  have hb0 : h.b = 0 := by
    have hq := congrArg DyadicQ.val h2b
    simp only [DyadicQ.val_add, val_unitMul, DyadicQ.val_zero, mul_zero, add_zero, zero_add,
      unitVal, Units.val_one, Int.cast_one, zpow_one, one_mul] at hq
    have hq0 : h.b.val = 0 := by linarith
    exact DyadicQ.ext hq0
  apply H0.ext
  · exact hb0
  · exact hs
  · exact hk

theorem h0_double_comm_trivial (a b c d : H0) :
    ((a * b * a⁻¹ * b⁻¹) * (c * d * c⁻¹ * d⁻¹) *
     (a * b * a⁻¹ * b⁻¹)⁻¹ * (c * d * c⁻¹ * d⁻¹)⁻¹) = 1 := by
  set u := a * b * a⁻¹ * b⁻¹
  set v := c * d * c⁻¹ * d⁻¹
  have hus : u.s = 1 := by
    simp only [u, H0.mul_s, H0.inv_s]
    rcases Int.units_eq_one_or a.s with ha | ha <;>
      rcases Int.units_eq_one_or b.s with hb | hb <;> simp [ha, hb]
  have huk : u.k = 0 := by
    simp only [u, H0.mul_k, H0.inv_k]
    omega
  have hvs : v.s = 1 := by
    simp only [v, H0.mul_s, H0.inv_s]
    rcases Int.units_eq_one_or c.s with hc | hc <;>
      rcases Int.units_eq_one_or d.s with hd | hd <;> simp [hc, hd]
  have hvk : v.k = 0 := by
    simp only [v, H0.mul_k, H0.inv_k]
    omega
  apply H0.ext
  · simp [hus, huk, hvs, hvk, unitMul_one_zero, unitMul_neg]
  · simp [hus, hvs]
  · simp [huk, hvk]

theorem h0_pow_translation (b : DyadicQ) (n : ℕ) :
    (⟨b, 1, 0⟩ : H0) ^ n = ⟨n • b, 1, 0⟩ := by
  induction n with
  | zero => apply H0.ext <;> simp
  | succ n ih =>
    rw [pow_succ, ih]
    apply H0.ext
    · apply DyadicQ.ext
      simp only [H0.mul_b, unitMul_one_zero, DyadicQ.val_add, DyadicQ.val_nsmul]
      push_cast; ring
    · simp
    · simp

theorem h0_strong_self_norm (g : Equiv.Perm DyadicQ)
    (hg : ∀ h : H0, ∃ h' : H0, g⁻¹ * h0Act h * g = h0Act h') :
    ∃ h : H0, g = h0Act h := by
  have h_trans_conj : ∀ b : DyadicQ, ∃ c' : DyadicQ,
      g⁻¹ * h0Act ⟨b, 1, 0⟩ * g = h0Act ⟨c', 1, 0⟩ := by
    intro b
    rcases hg ⟨b, 1, 0⟩ with ⟨h', hh'⟩
    have hs : h'.s = 1 := by
      rcases hg ⟨DyadicQ.divPow2 b 1, 1, 0⟩ with ⟨h₁, hh₁⟩
      have hpow : (⟨b, 1, 0⟩ : H0) = ⟨DyadicQ.divPow2 b 1, 1, 0⟩ ^ 2 := by
        rw [h0_pow_translation]
        apply H0.ext
        · apply DyadicQ.ext; simp; ring
        · rfl
        · rfl
      have hact : h0Act h' = h0Act (h₁ ^ 2) := by
        rw [← hh', hpow, map_pow, map_pow, ← hh₁]
        simp only [pow_two]
        group
      have heq := h0Act_injective hact
      have hs2 : h'.s = h₁.s * h₁.s := by
        have := congrArg H0.s heq
        simpa [pow_two] using this
      rcases Int.units_eq_one_or h₁.s with h1 | h1 <;> simp [hs2, h1]
    have hk_dvd : ∀ n : ℕ, ((2 ^ n : ℕ) : ℤ) ∣ h'.k := by
      intro n
      rcases hg ⟨DyadicQ.divPow2 b n, 1, 0⟩ with ⟨hₙ, hhₙ⟩
      have hpow : (⟨b, 1, 0⟩ : H0) = ⟨DyadicQ.divPow2 b n, 1, 0⟩ ^ (2 ^ n) := by
        rw [h0_pow_translation]
        apply H0.ext
        · apply DyadicQ.ext; simp; field_simp
        · rfl
        · rfl
      have hact : h0Act h' = h0Act (hₙ ^ (2 ^ n)) := by
        rw [← hh', hpow, map_pow, map_pow, ← hhₙ]
        clear hhₙ hpow hh' hg
        induction (2 ^ n) with
        | zero => simp
        | succ m ihm =>
          rw [pow_succ, pow_succ, ← ihm]
          group
      have heq := h0Act_injective hact
      have hkpow : ∀ (x : H0) (m : ℕ), (x ^ m).k = (m : ℤ) * x.k := by
        intro x m
        induction m with
        | zero => simp
        | succ m ihm =>
          rw [pow_succ, H0.mul_k, ihm]
          push_cast; ring
      have hkeq := congrArg H0.k heq
      rw [hkpow] at hkeq
      exact ⟨hₙ.k, hkeq⟩
    have hk : h'.k = 0 := by
      by_contra hk0
      have hdvd := hk_dvd h'.k.natAbs
      have hle : (2 ^ h'.k.natAbs : ℕ) ≤ h'.k.natAbs := by
        have hd : (2 ^ h'.k.natAbs : ℕ) ∣ h'.k.natAbs := Int.natCast_dvd.mp hdvd
        exact Nat.le_of_dvd (Int.natAbs_pos.mpr hk0) hd
      exact absurd hle (not_le.mpr Nat.lt_two_pow_self)
    refine ⟨h'.b, ?_⟩
    rw [hh']
    congr 1
    apply H0.ext <;> simp [hs, hk]
  have h_inv_trans : ∀ c : DyadicQ, ∃ b : DyadicQ,
      g * h0Act ⟨c, 1, 0⟩ * g⁻¹ = h0Act ⟨b, 1, 0⟩ := by
    intro c
    let b := g c - g 0
    rcases h_trans_conj b with ⟨c', hc'⟩
    have hc'0 : (g⁻¹ * h0Act ⟨b, 1, 0⟩ * g) 0 = h0Act ⟨c', 1, 0⟩ 0 :=
      congrArg (fun f => f 0) hc'
    simp only [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, h0Act_apply, unitMul_one_zero,
      zero_add] at hc'0
    have h0 : g.symm (g c - g 0 + g 0) = c' := by simpa [b] using hc'0
    have h1 : g.symm (g c) = c' := by
      have heq : g c - g 0 + g 0 = g c := sub_add_cancel (g c) (g 0)
      simpa [heq] using h0
    have hc'_eq : c' = c := by
      rw [← h1]
      exact g.symm_apply_apply c
    refine ⟨b, ?_⟩
    calc g * h0Act ⟨c, 1, 0⟩ * g⁻¹
        = g * (g⁻¹ * h0Act ⟨b, 1, 0⟩ * g) * g⁻¹ := by rw [hc', hc'_eq]
      _ = h0Act ⟨b, 1, 0⟩ := by group
  let t₀ := h0Act ⟨g 0, 1, 0⟩
  let g' : Equiv.Perm DyadicQ := t₀⁻¹ * g
  have hg'0 : g' 0 = 0 := by
    simp only [g', t₀, Equiv.Perm.mul_apply, ← map_inv]
    rw [h0Act_apply]
    simp [unitMul_one_zero]
  have hg'_add : ∀ y c : DyadicQ, g' (y + c) = g' y + g' c := by
    intro y c
    rcases h_inv_trans c with ⟨b, hb⟩
    have hcomm : t₀⁻¹ * h0Act ⟨b, 1, 0⟩ = h0Act ⟨b, 1, 0⟩ * t₀⁻¹ := by
      dsimp [t₀]
      simp only [← map_inv, ← map_mul]
      congr 1
      apply H0.ext <;> simp [unitMul_one_zero, add_comm]
    have hg'_conj : g' * h0Act ⟨c, 1, 0⟩ * g'⁻¹ = h0Act ⟨b, 1, 0⟩ := by
      calc g' * h0Act ⟨c, 1, 0⟩ * g'⁻¹
          = t₀⁻¹ * (g * h0Act ⟨c, 1, 0⟩ * g⁻¹) * t₀ := by simp [g']; group
        _ = t₀⁻¹ * h0Act ⟨b, 1, 0⟩ * t₀ := by rw [hb]
        _ = h0Act ⟨b, 1, 0⟩ * t₀⁻¹ * t₀ := by rw [hcomm]
        _ = h0Act ⟨b, 1, 0⟩ := by group
    have hy : (g' * h0Act ⟨c, 1, 0⟩ * g'⁻¹) (g' y) = h0Act ⟨b, 1, 0⟩ (g' y) :=
      congrArg (fun f => f (g' y)) hg'_conj
    have h0 : (g' * h0Act ⟨c, 1, 0⟩ * g'⁻¹) (g' 0) = h0Act ⟨b, 1, 0⟩ (g' 0) :=
      congrArg (fun f => f (g' 0)) hg'_conj
    simp only [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.symm_apply_apply,
      h0Act_apply, unitMul_one_zero] at hy h0
    rw [hg'0, zero_add, zero_add] at h0
    rw [hy, ← h0]
  have hadd_nsmul : ∀ (f : Equiv.Perm DyadicQ), (∀ x y, f (x + y) = f x + f y) →
      ∀ (n : ℕ) (x : DyadicQ), f (n • x) = n • f x := by
    intro f hf n x
    induction n with
    | zero =>
      have f0 : f 0 = 0 := by
        have := hf 0 0
        rw [add_zero] at this
        exact left_eq_add.mp this
      simpa using f0
    | succ n ih =>
      rw [succ_nsmul, hf, ih, succ_nsmul]
  have hadd_zsmul : ∀ (f : Equiv.Perm DyadicQ), (∀ x y, f (x + y) = f x + f y) →
      ∀ (m : ℤ) (x : DyadicQ), f (m • x) = m • f x := by
    intro f hf m x
    have f0 : f 0 = 0 := by
      have := hf 0 0
      rw [add_zero] at this
      exact left_eq_add.mp this
    have fneg : ∀ z, f (-z) = -f z := by
      intro z
      have := hf z (-z)
      rw [add_neg_cancel, f0] at this
      exact eq_neg_of_add_eq_zero_right this.symm
    cases m with
    | ofNat n =>
      simpa using hadd_nsmul f hf n x
    | negSucc n =>
      have : Int.negSucc n • x = -((n + 1) • x) := by
        apply DyadicQ.ext; simp
      rw [this, fneg, hadd_nsmul f hf (n + 1) x]
      apply DyadicQ.ext; simp
  have hlin : ∀ (f : Equiv.Perm DyadicQ), (∀ x y, f (x + y) = f x + f y) →
      ∀ x : DyadicQ, (f x).val = (f 1).val * x.val := by
    intro f hf x
    rcases x.prop with ⟨n, m, hx⟩
    have hpow : (2 ^ n) • x = m • (1 : DyadicQ) := by
      apply DyadicQ.ext
      simp only [DyadicQ.val_nsmul, DyadicQ.val_zsmul, DyadicQ.val_one, mul_one, hx]
      push_cast
      field_simp
    have h1 := congrArg (fun z => (f z).val) hpow
    rw [hadd_nsmul f hf (2 ^ n) x, hadd_zsmul f hf m 1] at h1
    simp only [DyadicQ.val_nsmul, DyadicQ.val_zsmul] at h1
    push_cast at h1
    have h2 : (2 : ℚ) ^ n ≠ 0 := by positivity
    calc (f x).val = ((m : ℚ) * (f 1).val) / (2 : ℚ) ^ n := by
          field_simp; linarith
      _ = (f 1).val * ((m : ℚ) / (2 : ℚ) ^ n) := by ring
      _ = (f 1).val * x.val := by rw [← hx]
  have hsymm_add : ∀ y c : DyadicQ, g'.symm (y + c) = g'.symm y + g'.symm c := by
    intro y c
    apply g'.injective
    simp only [Equiv.apply_symm_apply, hg'_add]
  have hprod1 : (g' 1).val * (g'.symm 1).val = 1 := by
    have := hlin g'.symm hsymm_add (g' 1)
    rw [g'.symm_apply_apply] at this
    simpa [mul_comm] using this.symm
  rcases (g' 1).prop with ⟨n₁, m₁, hm₁⟩
  rcases (g'.symm 1).prop with ⟨n₂, m₂, hm₂⟩
  have hm_prod : m₁ * m₂ = (2 : ℤ) ^ (n₁ + n₂) := by
    have hq : ((m₁ * m₂ : ℤ) : ℚ) = (((2 : ℤ) ^ (n₁ + n₂) : ℤ) : ℚ) := by
      rw [hm₁, hm₂] at hprod1
      push_cast
      rw [pow_add]
      field_simp at hprod1
      linarith
    exact Int.cast_injective hq
  have hdvd : m₁.natAbs ∣ 2 ^ (n₁ + n₂) := by
    refine ⟨m₂.natAbs, ?_⟩
    have := congrArg Int.natAbs hm_prod
    simpa [Int.natAbs_mul] using this.symm
  rw [Nat.dvd_prime_pow Nat.prime_two] at hdvd
  rcases hdvd with ⟨r, _, hr⟩
  let s : ℤˣ := if 0 ≤ m₁ then 1 else -1
  have hs_val : (s : ℤ) * (m₁.natAbs : ℤ) = m₁ := by
    by_cases hm : 0 ≤ m₁
    · simp [s, hm, Int.natAbs_of_nonneg hm]
    · have hm' : m₁ ≤ 0 := le_of_not_ge hm
      simp [s, hm, Int.ofNat_natAbs_of_nonpos hm']
  have hu : (g' 1).val = unitVal s ((r : ℤ) - (n₁ : ℤ)) := by
    rw [hm₁, ← hs_val, hr, unitVal]
    push_cast
    rw [sub_eq_add_neg, zpow_add₀ (by norm_num), zpow_natCast, zpow_neg, zpow_natCast]
    ring
  have hg'_eq : g' = h0Act ⟨0, s, (r : ℤ) - (n₁ : ℤ)⟩ := by
    apply Equiv.Perm.ext; intro x; apply DyadicQ.ext
    simp only [h0Act_apply, val_unitMul, add_zero]
    rw [hlin g' hg'_add x, hu]
  refine ⟨⟨g 0, s, (r : ℤ) - (n₁ : ℤ)⟩, ?_⟩
  have hmul : g = t₀ * g' := by
    dsimp [g']
    group
  rw [hmul, hg'_eq]
  simp only [t₀, ← map_mul]
  congr 1
  apply H0.ext <;> simp [unitMul_zero]

end Section2_DyadicAffine

section Section3_InfinitePerm

private def orbitRel {X : Type} (σ : Equiv.Perm X) (x y : X) : Prop :=
  ∃ k : ℤ, (σ ^ k) x = y

private def orbitSetoid {X : Type} (σ : Equiv.Perm X) : Setoid X where
  r := orbitRel σ
  iseqv :=
    { refl := fun x => ⟨0, by simp⟩
      symm := fun ⟨k, hk⟩ => ⟨-k, by
        rw [← hk, ← Equiv.Perm.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero, Equiv.Perm.one_apply]⟩
      trans := fun ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩ => ⟨k₁ + k₂, by
        rw [add_comm, zpow_add, Equiv.Perm.mul_apply, hk₁, hk₂]⟩ }

/-- Every permutation on any type is a product of two involutions. -/
theorem perm_eq_mul_involutions {X : Type} (σ : Equiv.Perm X) :
    ∃ α β : Equiv.Perm X, α * α = 1 ∧ β * β = 1 ∧ σ = α * β := by
  let r : X → X := fun x => Quotient.out (Quotient.mk (orbitSetoid σ) x)
  have hr_eq : ∀ {x y : X}, orbitRel σ x y → r x = r y := fun h => by
    dsimp [r]
    rw [Quotient.sound h]
  have hr_rel : ∀ x : X, orbitRel σ (r x) x := fun x => by
    have hq : Quotient.mk (orbitSetoid σ) (r x) = Quotient.mk (orbitSetoid σ) x :=
      Quotient.out_eq (Quotient.mk (orbitSetoid σ) x)
    exact Quotient.exact hq
  have hr_idem : ∀ x : X, r (r x) = r x := fun x => hr_eq (hr_rel x)
  have hr_zpow : ∀ (x : X) (k : ℤ), r ((σ ^ k) x) = r x := fun x k =>
    hr_eq ⟨-k, by rw [← Equiv.Perm.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero,
      Equiv.Perm.one_apply]⟩
  have hr_pow : ∀ (x : X) (n : ℕ), r ((σ ^ n) x) = r x := fun x n => by
    simpa [zpow_natCast] using hr_zpow x (n : ℤ)
  let IsFinOrb (x : X) : Prop := ∃ n : ℕ, 0 < n ∧ (σ ^ n) (r x) = r x
  let orbPeriod (x : X) (hx : IsFinOrb x) : ℕ := Nat.find hx
  have horbPeriod_pos : ∀ x hx, 0 < orbPeriod x hx := fun x hx => (Nat.find_spec hx).1
  have horbPeriod_eq : ∀ x hx, (σ ^ orbPeriod x hx) (r x) = r x := fun x hx => (Nat.find_spec hx).2
  have hex_nat : ∀ x (hx : IsFinOrb x), ∃ n : ℕ, (σ ^ n) (r x) = x := by
    intro x hx
    rcases hr_rel x with ⟨k, hk⟩
    set p := orbPeriod x hx
    have hp : 0 < p := horbPeriod_pos x hx
    have hpow_p : ∀ m : ℕ, (σ ^ (m * p : ℤ)) (r x) = r x := by
      intro m
      induction m with
      | zero => simp
      | succ m ihm =>
        have : ((m + 1 : ℕ) * p : ℤ) = (m * p : ℤ) + (p : ℤ) := by push_cast; ring
        rw [this, zpow_add, Equiv.Perm.mul_apply, zpow_natCast, horbPeriod_eq x hx, ihm]
    have hle : ∃ m : ℕ, 0 ≤ k + (m : ℤ) * (p : ℤ) := by
      refine ⟨k.natAbs, ?_⟩
      have hp1 : (1 : ℤ) ≤ (p : ℤ) := Int.ofNat_le.mpr hp
      have h1 : -((k.natAbs : ℤ)) ≤ k := by omega
      nlinarith
    rcases hle with ⟨m, hm⟩
    lift k + (m : ℤ) * (p : ℤ) to ℕ using hm with n hn
    refine ⟨n, ?_⟩
    rw [← zpow_natCast, hn, zpow_add, Equiv.Perm.mul_apply, hpow_p m, hk]
  let idxFin (x : X) (hx : IsFinOrb x) : ℕ := Nat.find (hex_nat x hx)
  have hidxFin_eq : ∀ x hx, (σ ^ idxFin x hx) (r x) = x :=
    fun x hx => Nat.find_spec (hex_nat x hx)
  have hidxFin_lt : ∀ x hx, idxFin x hx < orbPeriod x hx := by
    intro x hx
    by_contra hle
    push Not at hle
    set p := orbPeriod x hx
    set n := idxFin x hx
    have hn_min := Nat.find_min (hex_nat x hx) (m := n - p)
    have hlt : n - p < n := Nat.sub_lt (lt_of_lt_of_le (horbPeriod_pos x hx) hle) (horbPeriod_pos x hx)
    apply hn_min hlt
    have hnp : n = (n - p) + p := (Nat.sub_add_cancel hle).symm
    have hpow := hidxFin_eq x hx
    change (σ ^ n) (r x) = x at hpow
    rw [hnp, pow_add, Equiv.Perm.mul_apply, horbPeriod_eq x hx] at hpow
    exact hpow
  have hidxFin_pow : ∀ (x₀ : X) (hx₀ : IsFinOrb x₀) (m : ℕ), m < orbPeriod x₀ hx₀ →
      ∀ hy : IsFinOrb ((σ ^ m) (r x₀)),
        r ((σ ^ m) (r x₀)) = r x₀ ∧ orbPeriod ((σ ^ m) (r x₀)) hy = orbPeriod x₀ hx₀ ∧
        idxFin ((σ ^ m) (r x₀)) hy = m := by
    intro x₀ hx₀ m hm hy
    have hreq : r ((σ ^ m) (r x₀)) = r x₀ := by
      rw [hr_pow (r x₀) m, hr_idem]
    have hpeq : orbPeriod ((σ ^ m) (r x₀)) hy = orbPeriod x₀ hx₀ := by
      simp only [orbPeriod]
      congr 1
      ext n
      rw [hreq]
    refine ⟨hreq, hpeq, ?_⟩
    set y := (σ ^ m) (r x₀)
    apply le_antisymm
    · exact Nat.find_le (by rw [hreq])
    · by_contra hlt
      push Not at hlt
      set k := idxFin y hy
      have hk_eq : (σ ^ k) (r x₀) = (σ ^ m) (r x₀) := by
        have := hidxFin_eq y hy
        rwa [hreq] at this
      have hdiff : (σ ^ (m - k)) (r x₀) = r x₀ := by
        apply (σ ^ k).injective
        rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le (le_of_lt hlt), hk_eq]
      have hpos : 0 < m - k := Nat.sub_pos_of_lt hlt
      have hmin : orbPeriod x₀ hx₀ ≤ m - k := Nat.find_min' hx₀ ⟨hpos, hdiff⟩
      omega
  have h_inf_uniq : ∀ x, ¬ IsFinOrb x →
      ∀ k₁ k₂ : ℤ, (σ ^ k₁) (r x) = (σ ^ k₂) (r x) → k₁ = k₂ := by
    intro x hx k₁ k₂ h12
    by_contra hne
    wlog hlt : k₁ < k₂ generalizing k₁ k₂
    · exact this k₂ k₁ h12.symm (fun h => hne h.symm)
        (lt_of_le_of_ne (not_lt.mp hlt) (fun h => hne h.symm))
    have hdiff : 0 < k₂ - k₁ := by omega
    lift k₂ - k₁ to ℕ using (le_of_lt hdiff) with n hn
    have hn_pos : 0 < n := by omega
    apply hx
    refine ⟨n, hn_pos, ?_⟩
    rw [← zpow_natCast, hn, sub_eq_add_neg, add_comm, zpow_add, Equiv.Perm.mul_apply, ← h12,
      ← Equiv.Perm.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero, Equiv.Perm.one_apply]
  let idxInf (x : X) : ℤ := Classical.choose (hr_rel x)
  have hidxInf_eq : ∀ x, (σ ^ idxInf x) (r x) = x := fun x => Classical.choose_spec (hr_rel x)
  have hidxInf_zpow : ∀ (x₀ : X) (hx₀ : ¬ IsFinOrb x₀) (k : ℤ),
      ¬ IsFinOrb ((σ ^ k) (r x₀)) ∧ r ((σ ^ k) (r x₀)) = r x₀ ∧
      idxInf ((σ ^ k) (r x₀)) = k := by
    intro x₀ hx₀ k
    have hreq : r ((σ ^ k) (r x₀)) = r x₀ := by
      rw [hr_zpow (r x₀) k, hr_idem]
    have hnot : ¬ IsFinOrb ((σ ^ k) (r x₀)) := by
      rintro ⟨n, hn, hnp⟩
      rw [hreq] at hnp
      exact hx₀ ⟨n, hn, hnp⟩
    refine ⟨hnot, hreq, ?_⟩
    apply h_inf_uniq x₀ hx₀
    have := hidxInf_eq ((σ ^ k) (r x₀))
    rwa [hreq] at this
  let αFun : X → X := fun x =>
    if hx : IsFinOrb x then
      (σ ^ ((orbPeriod x hx - idxFin x hx) % orbPeriod x hx)) (r x)
    else
      (σ ^ (-idxInf x)) (r x)
  let βFun : X → X := fun x =>
    if hx : IsFinOrb x then
      (σ ^ (orbPeriod x hx - 1 - idxFin x hx)) (r x)
    else
      (σ ^ (-1 - idxInf x)) (r x)
  have hα_inv : Function.Involutive αFun := by
    intro x
    by_cases hx : IsFinOrb x
    · set p := orbPeriod x hx
      set i := idxFin x hx
      have hi : i < p := hidxFin_lt x hx
      set m := (p - i) % p
      have hm : m < p := Nat.mod_lt _ (horbPeriod_pos x hx)
      have hαx : αFun x = (σ ^ m) (r x) := by simp [αFun, hx, m, p, i]
      have hy : IsFinOrb (αFun x) := by
        rcases hx with ⟨n, hn, hnp⟩
        refine ⟨n, hn, ?_⟩
        rw [hαx, hr_pow (r x) m, hr_idem, hnp]
      rcases hidxFin_pow x hx m hm (by rwa [← hαx]) with ⟨hry, hpy, hiy⟩
      have hy' : IsFinOrb ((σ ^ m) (r x)) := by rwa [← hαx]
      have hαα : αFun ((σ ^ m) (r x)) = (σ ^ ((p - m) % p)) (r x) := by
        dsimp [αFun]
        rw [dif_pos hy', hry, hpy, hiy]
      rw [hαx, hαα]
      have hidx_eq : (p - m) % p = i := by
        by_cases hi0 : i = 0
        · simp [m, p, hi0]
        · have hpi_lt : p - i < p := by omega
          have hm_eq : m = p - i := Nat.mod_eq_of_lt hpi_lt
          rw [hm_eq]
          have hpm : p - (p - i) = i := by omega
          rw [hpm]
          exact Nat.mod_eq_of_lt hi
      rw [hidx_eq, hidxFin_eq x hx]
    · have hαx : αFun x = (σ ^ (-idxInf x)) (r x) := by simp [αFun, hx]
      rcases hidxInf_zpow x hx (-idxInf x) with ⟨hy, hry, hiy⟩
      dsimp [αFun]
      rw [← hαx] at hy hry hiy
      rw [dif_neg hy, hry, hiy, neg_neg, hidxInf_eq x]
  have hβ_inv : Function.Involutive βFun := by
    intro x
    by_cases hx : IsFinOrb x
    · set p := orbPeriod x hx
      set i := idxFin x hx
      have hi : i < p := hidxFin_lt x hx
      set m := p - 1 - i
      have hm : m < p := by omega
      have hβx : βFun x = (σ ^ m) (r x) := by simp [βFun, hx, m, p, i]
      have hy : IsFinOrb (βFun x) := by
        rcases hx with ⟨n, hn, hnp⟩
        refine ⟨n, hn, ?_⟩
        rw [hβx, hr_pow (r x) m, hr_idem, hnp]
      rcases hidxFin_pow x hx m hm (by rwa [← hβx]) with ⟨hry, hpy, hiy⟩
      have hy' : IsFinOrb ((σ ^ m) (r x)) := by rwa [← hβx]
      have hββ : βFun ((σ ^ m) (r x)) = (σ ^ (p - 1 - m)) (r x) := by
        dsimp [βFun]
        rw [dif_pos hy', hry, hpy, hiy]
      rw [hβx, hββ]
      have hidx_eq : p - 1 - m = i := by omega
      rw [hidx_eq, hidxFin_eq x hx]
    · have hβx : βFun x = (σ ^ (-1 - idxInf x)) (r x) := by simp [βFun, hx]
      rcases hidxInf_zpow x hx (-1 - idxInf x) with ⟨hy, hry, hiy⟩
      dsimp [βFun]
      rw [← hβx] at hy hry hiy
      rw [dif_neg hy, hry, hiy]
      have : -1 - (-1 - idxInf x) = idxInf x := by omega
      rw [this, hidxInf_eq x]
  let α : Equiv.Perm X := hα_inv.toPerm αFun
  let β : Equiv.Perm X := hβ_inv.toPerm βFun
  refine ⟨α, β, ?_, ?_, ?_⟩
  · ext x; exact hα_inv x
  · ext x; exact hβ_inv x
  · ext x
    simp only [Equiv.Perm.mul_apply]
    change σ x = αFun (βFun x)
    by_cases hx : IsFinOrb x
    · set p := orbPeriod x hx
      set i := idxFin x hx
      have hi : i < p := hidxFin_lt x hx
      set m := p - 1 - i
      have hm : m < p := by omega
      have hβx : βFun x = (σ ^ m) (r x) := by simp [βFun, hx, m, p, i]
      have hy : IsFinOrb (βFun x) := by
        rcases hx with ⟨n, hn, hnp⟩
        refine ⟨n, hn, ?_⟩
        rw [hβx, hr_pow (r x) m, hr_idem, hnp]
      rcases hidxFin_pow x hx m hm (by rwa [← hβx]) with ⟨hry, hpy, hiy⟩
      have hy' : IsFinOrb ((σ ^ m) (r x)) := by rwa [← hβx]
      have hαβ : αFun ((σ ^ m) (r x)) = (σ ^ ((p - m) % p)) (r x) := by
        dsimp [αFun]
        rw [dif_pos hy', hry, hpy, hiy]
      rw [hβx, hαβ]
      have hp_pos : 0 < p := horbPeriod_pos x hx
      by_cases hip : i + 1 = p
      · have hm0 : m = 0 := by omega
        have hmod : (p - m) % p = 0 := by simp [hm0]
        rw [hmod, pow_zero, Equiv.Perm.one_apply]
        calc σ x = σ ((σ ^ i) (r x)) := by rw [hidxFin_eq x hx]
          _ = (σ ^ (i + 1)) (r x) := by rw [pow_succ', Equiv.Perm.mul_apply]
          _ = (σ ^ p) (r x) := by rw [hip]
          _ = r x := horbPeriod_eq x hx
      · have hi1 : i + 1 < p := by omega
        have hpm : p - m = i + 1 := by omega
        rw [hpm, Nat.mod_eq_of_lt hi1, pow_succ', Equiv.Perm.mul_apply, hidxFin_eq x hx]
    · have hβx : βFun x = (σ ^ (-1 - idxInf x)) (r x) := by simp [βFun, hx]
      rcases hidxInf_zpow x hx (-1 - idxInf x) with ⟨hy, hry, hiy⟩
      dsimp [αFun]
      rw [← hβx] at hy hry hiy
      rw [dif_neg hy, hry, hiy]
      have : -(-1 - idxInf x) = 1 + idxInf x := by omega
      rw [this, zpow_add, Equiv.Perm.mul_apply, zpow_one, hidxInf_eq x]

theorem exists_commutator_of_emb {X : Type} (τ : Equiv.Perm X) (S : Set X)
    (hS_inv : ∀ x, x ∈ S ↔ τ x ∈ S) (hS_fix : ∀ x ∉ S, τ x = x)
    (e : ℤ × S ↪ X) (he0 : ∀ s : S, e (0, s) = s.1) :
    ∃ a b : Equiv.Perm X, τ = a * b * a⁻¹ * b⁻¹ := by
  let τS : Equiv.Perm S :=
    { toFun := fun s => ⟨τ s.1, (hS_inv s.1).mp s.2⟩
      invFun := fun s => ⟨τ⁻¹ s.1, (hS_inv (τ⁻¹ s.1)).mpr (by simp)⟩
      left_inv := fun s => by ext; simp
      right_inv := fun s => by ext; simp }
  let aPerm : Equiv.Perm (ℤ × S) :=
    { toFun := fun ⟨n, s⟩ => if 0 ≤ n then (n, τS s) else (n, s)
      invFun := fun ⟨n, s⟩ => if 0 ≤ n then (n, τS⁻¹ s) else (n, s)
      left_inv := fun ⟨n, s⟩ => by by_cases hn : 0 ≤ n <;> simp [hn]
      right_inv := fun ⟨n, s⟩ => by by_cases hn : 0 ≤ n <;> simp [hn] }
  let bPerm : Equiv.Perm (ℤ × S) :=
    (Equiv.addRight (1 : ℤ)).prodCongr (Equiv.refl S)
  let a : Equiv.Perm X := Equiv.Perm.viaEmbeddingHom e aPerm
  let b : Equiv.Perm X := Equiv.Perm.viaEmbeddingHom e bPerm
  refine ⟨a, b, ?_⟩
  have hcomm_eq : a * b * a⁻¹ * b⁻¹ =
      Equiv.Perm.viaEmbeddingHom e (aPerm * bPerm * aPerm⁻¹ * bPerm⁻¹) := by
    simp only [a, b, map_mul, map_inv]
  rw [hcomm_eq]
  ext x
  by_cases hx : x ∈ Set.range e
  · rcases hx with ⟨⟨n, s⟩, rfl⟩
    rw [Equiv.Perm.viaEmbeddingHom_apply, Equiv.Perm.viaEmbedding_apply]
    simp only [Equiv.Perm.mul_apply, Equiv.Perm.inv_def]
    have hb_symm : bPerm.symm (n, s) = (n - 1, s) := by
      simp [bPerm, Equiv.prodCongr_apply, sub_eq_add_neg]
    have hb_fwd : ∀ m (t : S), bPerm (m, t) = (m + 1, t) := fun m t => by
      simp [bPerm, Equiv.prodCongr_apply]
    rcases lt_trichotomy n 0 with hn | rfl | hn
    · have hn1 : ¬ 0 ≤ n - 1 := by omega
      have hn0 : ¬ 0 ≤ n := by omega
      change τ (e (n, s)) = e (aPerm (bPerm (aPerm.symm (bPerm.symm (n, s)))))
      rw [hb_symm]
      simp only [aPerm, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk, hn1, ↓reduceIte, hb_fwd]
      have hsub : n - 1 + 1 = n := by omega
      rw [hsub, if_neg hn0]
      have hnot : e (n, s) ∉ S := fun hs => by
        have := congrArg Prod.fst (e.injective ((he0 ⟨e (n, s), hs⟩).symm))
        omega
      exact hS_fix _ hnot
    · have hn1 : ¬ 0 ≤ (0 : ℤ) - 1 := by omega
      change τ (e (0, s)) = e (aPerm (bPerm (aPerm.symm (bPerm.symm (0, s)))))
      rw [hb_symm]
      simp only [aPerm, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk, hn1, ↓reduceIte, hb_fwd]
      have h01 : (0 : ℤ) - 1 + 1 = 0 := by omega
      rw [h01, if_pos (le_refl 0), he0, he0]
      rfl
    · have hn1 : 0 ≤ n - 1 := by omega
      have hn0 : 0 ≤ n := by omega
      change τ (e (n, s)) = e (aPerm (bPerm (aPerm.symm (bPerm.symm (n, s)))))
      rw [hb_symm]
      simp only [aPerm, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk, hn1, ↓reduceIte, hb_fwd]
      have hsub : n - 1 + 1 = n := by omega
      rw [hsub, if_pos hn0]
      have hss : τS (τS⁻¹ s) = s := τS.apply_symm_apply s
      rw [hss]
      have hnot : e (n, s) ∉ S := fun hs => by
        have := congrArg Prod.fst (e.injective ((he0 ⟨e (n, s), hs⟩).symm))
        omega
      exact hS_fix _ hnot
  · rw [Equiv.Perm.viaEmbeddingHom_apply, Equiv.Perm.viaEmbedding_apply_of_notMem _ e x hx]
    have hnot : x ∉ S := fun hs => hx ⟨(0, ⟨x, hs⟩), he0 ⟨x, hs⟩⟩
    exact hS_fix x hnot

/-- Every involution on an infinite set is a product of at most two commutators. -/
theorem involution_eq_mul_two_commutators {X : Type} [Infinite X] (τ : Equiv.Perm X)
    (hτ : τ * τ = 1) :
    ∃ a₁ b₁ a₂ b₂ : Equiv.Perm X,
      τ = (a₁ * b₁ * a₁⁻¹ * b₁⁻¹) * (a₂ * b₂ * a₂⁻¹ * b₂⁻¹) := by
  have hτ_inv : ∀ x, τ (τ x) = x := fun x => by
    have := congrArg (fun f => f x) hτ
    simpa [Equiv.Perm.mul_apply] using this
  let P : Set X := { x : X | WellOrderingRel x (τ x) }
  have hdisj : Disjoint P (τ '' P) := by
    rw [Set.disjoint_left]
    rintro x hx ⟨y, hy, rfl⟩
    have h1 : WellOrderingRel (τ y) y := by
      have hx' : WellOrderingRel (τ y) (τ (τ y)) := hx
      rwa [hτ_inv y] at hx'
    exact asymm_of WellOrderingRel hy h1
  have hcov : ∀ x, τ x ≠ x → x ∈ P ∪ τ '' P := by
    intro x hx
    rcases trichotomous_of WellOrderingRel x (τ x) with h1 | h1 | h1
    · exact Or.inl h1
    · exact absurd h1.symm hx
    · exact Or.inr ⟨τ x, by
        show WellOrderingRel (τ x) (τ (τ x))
        rwa [hτ_inv x], hτ_inv x⟩
  have hS_helper : ∀ (Q : Set X), Q ⊆ P →
      let S := Q ∪ τ '' Q
      (∀ x, x ∈ S ↔ τ x ∈ S) := by
    intro Q _ S x
    constructor
    · rintro (hx | ⟨y, hy, rfl⟩)
      · exact Or.inr ⟨x, hx, rfl⟩
      · exact Or.inl (by simpa [hτ_inv y] using hy)
    · rintro (hx | ⟨y, hy, hyx⟩)
      · exact Or.inr ⟨τ x, hx, hτ_inv x⟩
      · exact Or.inl (by rw [← τ.injective hyx]; exact hy)
  by_cases hP_fin : P.Finite
  · let S : Set X := P ∪ τ '' P
    have hS_fin : S.Finite := hP_fin.union (hP_fin.image τ)
    have hSc_inf : Infinite (↥(Sᶜ)) := hS_fin.infinite_compl.to_subtype
    have hcard : Cardinal.mk ({ n : ℤ // n ≠ 0 } × S) ≤ Cardinal.mk ↥(Sᶜ) := by
      have : Finite S := hS_fin.to_subtype
      have hc1 : Cardinal.mk ({ n : ℤ // n ≠ 0 } × S) ≤ Cardinal.aleph0 :=
        Cardinal.mk_le_aleph0
      exact hc1.trans (Cardinal.aleph0_le_mk ↥(Sᶜ))
    rcases (Cardinal.le_def _ _).mp hcard with ⟨f⟩
    let eFun : ℤ × S → X := fun ⟨n, s⟩ =>
      if hn : n = 0 then s.1 else (f (⟨n, hn⟩, s)).1
    have he_inj : Function.Injective eFun := by
      rintro ⟨n₁, s₁⟩ ⟨n₂, s₂⟩ h
      by_cases h1 : n₁ = 0 <;> by_cases h2 : n₂ = 0
      · simp only [eFun, h1, h2, ↓reduceDIte] at h
        subst h1 h2
        exact Prod.ext rfl (Subtype.ext h)
      · exfalso
        simp only [eFun, h1, h2, ↓reduceDIte] at h
        have hs1 : eFun (n₁, s₁) ∈ S := by simp [eFun, h1]
        have hs2 : (f (⟨n₂, h2⟩, s₂)).1 ∈ Sᶜ := (f (⟨n₂, h2⟩, s₂)).2
        simp only [eFun, h1, ↓reduceDIte] at hs1
        rw [h] at hs1
        exact hs2 hs1
      · exfalso
        simp only [eFun, h1, h2, ↓reduceDIte] at h
        have hs2 : eFun (n₂, s₂) ∈ S := by simp [eFun, h2]
        have hs1 : (f (⟨n₁, h1⟩, s₁)).1 ∈ Sᶜ := (f (⟨n₁, h1⟩, s₁)).2
        simp only [eFun, h2, ↓reduceDIte] at hs2
        rw [← h] at hs2
        exact hs1 hs2
      · simp only [eFun, h1, h2, ↓reduceDIte] at h
        have hinj := f.injective (Subtype.ext h)
        have hn : n₁ = n₂ := congrArg (fun z => z.1.1) hinj
        have hs : s₁ = s₂ := congrArg Prod.snd hinj
        exact Prod.ext hn hs
    let e : ℤ × S ↪ X := ⟨eFun, he_inj⟩
    have he0 : ∀ s : S, e (0, s) = s.1 := fun s => by simp [e, eFun]
    have hS_inv : ∀ x, x ∈ S ↔ τ x ∈ S := hS_helper P Set.Subset.rfl
    have hS_fix : ∀ x ∉ S, τ x = x := fun x hx => by
      by_contra hne
      exact hx (hcov x hne)
    rcases exists_commutator_of_emb τ S hS_inv hS_fix e he0 with ⟨a₁, b₁, ha₁⟩
    refine ⟨a₁, b₁, 1, 1, ?_⟩
    simp [ha₁]
  · have hP_inf : Infinite P := Set.infinite_coe_iff.mpr hP_fin
    have hcard_bool : Cardinal.mk (Bool × P) = Cardinal.mk P := by
      rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_bool, two_mul]
      exact Cardinal.add_eq_self (Cardinal.aleph0_le_mk P)
    rcases (Cardinal.eq.mp hcard_bool) with ⟨eB⟩
    let P₁ : Set X := { x | ∃ hx : x ∈ P, (eB.symm ⟨x, hx⟩).1 = false }
    let P₂ : Set X := { x | ∃ hx : x ∈ P, (eB.symm ⟨x, hx⟩).1 = true }
    have hP₁_sub : P₁ ⊆ P := fun _ ⟨hx, _⟩ => hx
    have hP₂_sub : P₂ ⊆ P := fun _ ⟨hx, _⟩ => hx
    have hP_union : P = P₁ ∪ P₂ := by
      ext x
      constructor
      · intro hx
        cases h : (eB.symm ⟨x, hx⟩).1
        · exact Or.inl ⟨hx, h⟩
        · exact Or.inr ⟨hx, h⟩
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    have hP_disj : Disjoint P₁ P₂ := by
      rw [Set.disjoint_left]
      rintro x ⟨hx1, h1⟩ ⟨hx2, h2⟩
      rw [h1] at h2
      contradiction
    have hP₁_eq : Cardinal.mk P₁ = Cardinal.mk P := by
      have hbij : P ≃ P₁ :=
        { toFun := fun p => ⟨(eB (false, p)).1, (eB (false, p)).2, by simp⟩
          invFun := fun p => (eB.symm ⟨p.1, p.2.1⟩).2
          left_inv := fun p => by simp
          right_inv := fun p => by
            ext
            have hp : (eB.symm ⟨p.1, p.2.1⟩).1 = false := p.2.2
            have heq : ((false, (eB.symm ⟨p.1, p.2.1⟩).2) : Bool × P) = eB.symm ⟨p.1, p.2.1⟩ := by
              ext <;> simp [hp]
            have := congrArg (fun z => (eB z).1) heq
            simpa using this }
      exact Cardinal.mk_congr hbij.symm
    have hP₂_eq : Cardinal.mk P₂ = Cardinal.mk P := by
      have hbij : P ≃ P₂ :=
        { toFun := fun p => ⟨(eB (true, p)).1, (eB (true, p)).2, by simp⟩
          invFun := fun p => (eB.symm ⟨p.1, p.2.1⟩).2
          left_inv := fun p => by simp
          right_inv := fun p => by
            ext
            have hp : (eB.symm ⟨p.1, p.2.1⟩).1 = true := p.2.2
            have heq : ((true, (eB.symm ⟨p.1, p.2.1⟩).2) : Bool × P) = eB.symm ⟨p.1, p.2.1⟩ := by
              ext <;> simp [hp]
            have := congrArg (fun z => (eB z).1) heq
            simpa using this }
      exact Cardinal.mk_congr hbij.symm
    let S₁ : Set X := P₁ ∪ τ '' P₁
    let S₂ : Set X := P₂ ∪ τ '' P₂
    have hS₁_inv : ∀ x, x ∈ S₁ ↔ τ x ∈ S₁ := hS_helper P₁ hP₁_sub
    have hS₂_inv : ∀ x, x ∈ S₂ ↔ τ x ∈ S₂ := hS_helper P₂ hP₂_sub
    have hS₁₂_disj : Disjoint S₁ S₂ := by
      rw [Set.disjoint_left]
      rintro x (hx1 | ⟨y1, hy1, rfl⟩) (hx2 | ⟨y2, hy2, hy2_eq⟩)
      · exact Set.disjoint_left.mp hP_disj hx1 hx2
      · exact Set.disjoint_left.mp hdisj (hP₁_sub hx1) ⟨y2, hP₂_sub hy2, hy2_eq⟩
      · exact Set.disjoint_left.mp hdisj (hP₂_sub hx2) ⟨y1, hP₁_sub hy1, rfl⟩
      · have hy : y1 = y2 := τ.injective hy2_eq.symm
        subst hy
        exact Set.disjoint_left.mp hP_disj hy1 hy2
    let τ₁Fun : X → X := fun x => if x ∈ S₁ then τ x else x
    let τ₂Fun : X → X := fun x => if x ∈ S₂ then τ x else x
    have hτ₁_inv : Function.Involutive τ₁Fun := fun x => by
      by_cases hx : x ∈ S₁
      · have hτx : τ x ∈ S₁ := (hS₁_inv x).mp hx
        simp [τ₁Fun, hx, hτx, hτ_inv x]
      · simp [τ₁Fun, hx]
    have hτ₂_inv : Function.Involutive τ₂Fun := fun x => by
      by_cases hx : x ∈ S₂
      · have hτx : τ x ∈ S₂ := (hS₂_inv x).mp hx
        simp [τ₂Fun, hx, hτx, hτ_inv x]
      · simp [τ₂Fun, hx]
    let τ₁ : Equiv.Perm X := hτ₁_inv.toPerm τ₁Fun
    let τ₂ : Equiv.Perm X := hτ₂_inv.toPerm τ₂Fun
    have hτ_split : τ = τ₁ * τ₂ := by
      ext x
      simp only [Equiv.Perm.mul_apply]
      change τ x = τ₁Fun (τ₂Fun x)
      by_cases hx1 : x ∈ S₁
      · have hx2 : x ∉ S₂ := Set.disjoint_left.mp hS₁₂_disj hx1
        simp [τ₁Fun, τ₂Fun, hx1, hx2]
      · by_cases hx2 : x ∈ S₂
        · have hτx1 : τ x ∉ S₁ := fun h => hx1 ((hS₁_inv x).mpr h)
          simp [τ₁Fun, τ₂Fun, hx2, hτx1]
        · have hx_fix : τ x = x := by
            by_contra hne
            rcases hcov x hne with hxP | ⟨y, hyP, rfl⟩
            · rw [hP_union] at hxP
              rcases hxP with h1 | h2
              · exact hx1 (Or.inl h1)
              · exact hx2 (Or.inl h2)
            · rw [hP_union] at hyP
              rcases hyP with h1 | h2
              · exact hx1 (Or.inr ⟨y, h1, rfl⟩)
              · exact hx2 (Or.inr ⟨y, h2, rfl⟩)
          simp [τ₁Fun, τ₂Fun, hx1, hx2, hx_fix]
    have hcomm_part : ∀ (Q R : Set X) (τQ : Equiv.Perm X),
        Cardinal.mk Q = Cardinal.mk P →
        Cardinal.mk R = Cardinal.mk P →
        Disjoint (Q ∪ τ '' Q) R →
        (∀ x, x ∈ Q ∪ τ '' Q ↔ τQ x ∈ Q ∪ τ '' Q) →
        (∀ x ∉ Q ∪ τ '' Q, τQ x = x) →
        ∃ a b : Equiv.Perm X, τQ = a * b * a⁻¹ * b⁻¹ := by
      intro Q R τQ hQ_eq hR_eq hQR_disj hQ_inv hQ_fix
      let S := Q ∪ τ '' Q
      have hS_le : Cardinal.mk S ≤ Cardinal.mk Q + Cardinal.mk (↥(τ '' Q)) :=
        Cardinal.mk_union_le Q (τ '' Q)
      have hτQ_le : Cardinal.mk (↥(τ '' Q)) ≤ Cardinal.mk Q := Cardinal.mk_image_le
      have hS_leP : Cardinal.mk S ≤ Cardinal.mk P := by
        calc Cardinal.mk S ≤ Cardinal.mk Q + Cardinal.mk (↥(τ '' Q)) := hS_le
          _ ≤ Cardinal.mk P + Cardinal.mk P := add_le_add hQ_eq.le (hτQ_le.trans hQ_eq.le)
          _ = Cardinal.mk P := Cardinal.add_eq_self (Cardinal.aleph0_le_mk P)
      have hcard : Cardinal.mk ({ n : ℤ // n ≠ 0 } × S) ≤ Cardinal.mk ↥(Sᶜ) := by
        have hZ : Cardinal.mk { n : ℤ // n ≠ 0 } ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0
        have hR_sub : R ⊆ Sᶜ := Set.subset_compl_iff_disjoint_left.mpr hQR_disj
        have hSc_ge : Cardinal.mk P ≤ Cardinal.mk ↥(Sᶜ) :=
          hR_eq.symm.trans_le (Cardinal.mk_le_mk_of_subset hR_sub)
        calc Cardinal.mk ({ n : ℤ // n ≠ 0 } × S)
            = Cardinal.mk { n : ℤ // n ≠ 0 } * Cardinal.mk S := by
              rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id]
          _ ≤ Cardinal.aleph0 * Cardinal.mk P := mul_le_mul' hZ hS_leP
          _ = Cardinal.mk P := Cardinal.aleph0_mul_eq (Cardinal.aleph0_le_mk P)
          _ ≤ Cardinal.mk ↥(Sᶜ) := hSc_ge
      rcases (Cardinal.le_def _ _).mp hcard with ⟨f⟩
      let eFun : ℤ × S → X := fun ⟨n, s⟩ =>
        if hn : n = 0 then s.1 else (f (⟨n, hn⟩, s)).1
      have he_inj : Function.Injective eFun := by
        rintro ⟨n₁, s₁⟩ ⟨n₂, s₂⟩ h
        by_cases h1 : n₁ = 0 <;> by_cases h2 : n₂ = 0
        · simp only [eFun, h1, h2, ↓reduceDIte] at h
          subst h1 h2
          exact Prod.ext rfl (Subtype.ext h)
        · exfalso
          simp only [eFun, h1, h2, ↓reduceDIte] at h
          have hs1 : eFun (n₁, s₁) ∈ S := by simp [eFun, h1]
          have hs2 : (f (⟨n₂, h2⟩, s₂)).1 ∈ Sᶜ := (f (⟨n₂, h2⟩, s₂)).2
          simp only [eFun, h1, ↓reduceDIte] at hs1
          rw [h] at hs1
          exact hs2 hs1
        · exfalso
          simp only [eFun, h1, h2, ↓reduceDIte] at h
          have hs2 : eFun (n₂, s₂) ∈ S := by simp [eFun, h2]
          have hs1 : (f (⟨n₁, h1⟩, s₁)).1 ∈ Sᶜ := (f (⟨n₁, h1⟩, s₁)).2
          simp only [eFun, h2, ↓reduceDIte] at hs2
          rw [← h] at hs2
          exact hs1 hs2
        · simp only [eFun, h1, h2, ↓reduceDIte] at h
          have hinj := f.injective (Subtype.ext h)
          have hn : n₁ = n₂ := congrArg (fun z => z.1.1) hinj
          have hs : s₁ = s₂ := congrArg Prod.snd hinj
          exact Prod.ext hn hs
      exact exists_commutator_of_emb τQ S hQ_inv hQ_fix ⟨eFun, he_inj⟩ (fun s => by simp [eFun])
    have hS₁_inv' : ∀ x, x ∈ S₁ ↔ τ₁ x ∈ S₁ := fun x => by
      by_cases hx : x ∈ S₁
      · have : τ₁ x = τ x := by change τ₁Fun x = τ x; simp [τ₁Fun, hx]
        rw [this]
        exact hS₁_inv x
      · have : τ₁ x = x := by change τ₁Fun x = x; simp [τ₁Fun, hx]
        rw [this]
    have hS₁_fix : ∀ x ∉ S₁, τ₁ x = x := fun x hx => by
      change τ₁Fun x = x; simp [τ₁Fun, hx]
    have hS₂_inv' : ∀ x, x ∈ S₂ ↔ τ₂ x ∈ S₂ := fun x => by
      by_cases hx : x ∈ S₂
      · have : τ₂ x = τ x := by change τ₂Fun x = τ x; simp [τ₂Fun, hx]
        rw [this]
        exact hS₂_inv x
      · have : τ₂ x = x := by change τ₂Fun x = x; simp [τ₂Fun, hx]
        rw [this]
    have hS₂_fix : ∀ x ∉ S₂, τ₂ x = x := fun x hx => by
      change τ₂Fun x = x; simp [τ₂Fun, hx]
    have hdisj_S₁_P₂ : Disjoint S₁ P₂ :=
      hS₁₂_disj.mono_right (fun _ hx => Or.inl hx)
    have hdisj_S₂_P₁ : Disjoint S₂ P₁ :=
      hS₁₂_disj.symm.mono_right (fun _ hx => Or.inl hx)
    rcases hcomm_part P₁ P₂ τ₁ hP₁_eq hP₂_eq hdisj_S₁_P₂ hS₁_inv' hS₁_fix with ⟨a₁, b₁, hτ₁_eq⟩
    rcases hcomm_part P₂ P₁ τ₂ hP₂_eq hP₁_eq hdisj_S₂_P₁ hS₂_inv' hS₂_fix with ⟨a₂, b₂, hτ₂_eq⟩
    exact ⟨a₁, b₁, a₂, b₂, by rw [hτ_split, hτ₁_eq, hτ₂_eq]⟩

theorem perm_eq_mul_four_commutators {X : Type} [Infinite X] (σ : Equiv.Perm X) :
    ∃ a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ : Equiv.Perm X,
      σ = (a₁ * b₁ * a₁⁻¹ * b₁⁻¹) * (a₂ * b₂ * a₂⁻¹ * b₂⁻¹) *
          (a₃ * b₃ * a₃⁻¹ * b₃⁻¹) * (a₄ * b₄ * a₄⁻¹ * b₄⁻¹) := by
  rcases perm_eq_mul_involutions σ with ⟨α, β, hα, hβ, rfl⟩
  rcases involution_eq_mul_two_commutators α hα with ⟨a₁, b₁, a₂, b₂, rfl⟩
  rcases involution_eq_mul_two_commutators β hβ with ⟨a₃, b₃, a₄, b₄, rfl⟩
  exact ⟨a₁, b₁, a₂, b₂, a₃, b₃, a₄, b₄, by group⟩

theorem perm_abelian_perfect {X : Type} [Infinite X] : IsAbelianPerfect (Equiv.Perm X) := by
  intro C _ f σ
  rcases perm_eq_mul_four_commutators σ with ⟨a₁, b₁, a₂, b₂, a₃, b₃, a₄, b₄, rfl⟩
  have hcomm : ∀ u v : Equiv.Perm X, f (u * v * u⁻¹ * v⁻¹) = 1 := fun u v => by
    simp only [map_mul, map_inv]
    rw [mul_comm (f u) (f v)]
    group
  simp only [map_mul, hcomm]
  simp

private theorem exists_fresh_point {X : Type} [Infinite X] (s : Finset X) :
    ∃ x : X, x ∉ s := Infinite.exists_notMem_finset s

private theorem threeCycle_apply_fst {X : Type} {x y z : X} (hxy : x ≠ y) (hxz : x ≠ z) :
    (Equiv.swap x y * Equiv.swap y z) x = y := by
  rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hxy hxz, Equiv.swap_apply_left]

private theorem threeCycle_apply_snd {X : Type} {x y z : X} (hxz : x ≠ z) (hyz : y ≠ z) :
    (Equiv.swap x y * Equiv.swap y z) y = z := by
  rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hxz.symm hyz.symm]

private theorem threeCycle_apply_thd {X : Type} {x y z : X} :
    (Equiv.swap x y * Equiv.swap y z) z = x := by
  rw [Equiv.Perm.mul_apply, Equiv.swap_apply_right, Equiv.swap_apply_right]

private theorem threeCycle_apply_ne {X : Type} {x y z w : X}
    (hwx : w ≠ x) (hwy : w ≠ y) (hwz : w ≠ z) :
    (Equiv.swap x y * Equiv.swap y z) w = w := by
  rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hwy hwz,
    Equiv.swap_apply_of_ne_of_ne hwx hwy]

private theorem threeCycle_inv_eq {X : Type} {x y z : X} :
    (Equiv.swap x y * Equiv.swap y z)⁻¹ = Equiv.swap z y * Equiv.swap y x := by
  rw [mul_inv_rev, Equiv.swap_inv, Equiv.swap_inv, Equiv.swap_comm y z, Equiv.swap_comm x y]

private theorem threeCycle_comm_eq {X : Type} {x y z d e : X}
    (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z)
    (hdx : d ≠ x) (hdy : d ≠ y) (hdz : d ≠ z)
    (hex : e ≠ x) (hey : e ≠ y) (hez : e ≠ z) (hed : e ≠ d) :
    Equiv.swap x y * Equiv.swap y z =
      (Equiv.swap x d * Equiv.swap d z) * (Equiv.swap z y * Equiv.swap y e) *
      (Equiv.swap x d * Equiv.swap d z)⁻¹ * (Equiv.swap z y * Equiv.swap y e)⁻¹ := by
  let u := Equiv.swap x d * Equiv.swap d z
  let v := Equiv.swap z y * Equiv.swap y e
  change Equiv.swap x y * Equiv.swap y z = u * v * u⁻¹ * v⁻¹
  ext w
  rw [Equiv.Perm.mul_apply (u * v * u⁻¹), Equiv.Perm.mul_apply (u * v), Equiv.Perm.mul_apply u]
  have hu_x : u x = d := threeCycle_apply_fst hdx.symm hxz
  have hu_d : u d = z := threeCycle_apply_snd hxz hdz
  have hu_z : u z = x := threeCycle_apply_thd
  have hv_z : v z = y := threeCycle_apply_fst hyz.symm hez.symm
  have hv_y : v y = e := threeCycle_apply_snd hez.symm hey.symm
  have hv_e : v e = z := threeCycle_apply_thd
  have hui_x : u⁻¹ x = z := by rw [← hu_z]; exact u.symm_apply_apply z
  have hui_d : u⁻¹ d = x := by rw [← hu_x]; exact u.symm_apply_apply x
  have hui_z : u⁻¹ z = d := by rw [← hu_d]; exact u.symm_apply_apply d
  have hvi_z : v⁻¹ z = e := by rw [← hv_e]; exact v.symm_apply_apply e
  have hvi_y : v⁻¹ y = z := by rw [← hv_z]; exact v.symm_apply_apply z
  have hvi_e : v⁻¹ e = y := by rw [← hv_y]; exact v.symm_apply_apply y
  have hui_fix : ∀ t, t ≠ x → t ≠ d → t ≠ z → u⁻¹ t = t := fun t h1 h2 h3 => by
    have ht : u t = t := threeCycle_apply_ne h1 h2 h3
    conv_lhs => rw [← ht]
    exact u.symm_apply_apply t
  have hvi_fix : ∀ t, t ≠ z → t ≠ y → t ≠ e → v⁻¹ t = t := fun t h1 h2 h3 => by
    have ht : v t = t := threeCycle_apply_ne h1 h2 h3
    conv_lhs => rw [← ht]
    exact v.symm_apply_apply t
  by_cases hwx : w = x
  · rw [hwx, threeCycle_apply_fst hxy hxz, hvi_fix x hxz hxy hex.symm, hui_x, hv_z]
    exact (threeCycle_apply_ne hxy.symm hdy.symm hyz).symm
  by_cases hwy : w = y
  · rw [hwy, threeCycle_apply_snd hxz hyz, hvi_y, hui_z,
      threeCycle_apply_ne hdz hdy hed.symm, hu_d]
  by_cases hwz : w = z
  · rw [hwz, threeCycle_apply_thd, hvi_z, hui_fix e hex hed hez, hv_e, hu_z]
  by_cases hwd : w = d
  · rw [hwd, threeCycle_apply_ne hdx hdy hdz, hvi_fix d hdz hdy hed.symm, hui_d,
      threeCycle_apply_ne hxz hxy hex.symm, hu_x]
  by_cases hwe : w = e
  · rw [hwe, threeCycle_apply_ne hex hey hez, hvi_e, hui_fix y hxy.symm hdy.symm hyz, hv_y,
      threeCycle_apply_ne hex hed hez]
  · rw [threeCycle_apply_ne hwx hwy hwz, hvi_fix w hwz hwy hwe, hui_fix w hwx hwd hwz,
      threeCycle_apply_ne hwz hwy hwe, threeCycle_apply_ne hwx hwd hwz]

theorem three_cycle_eq_commutator {X : Type} [Infinite X] {x y z : X}
    (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    ∃ u v : Equiv.Perm X, Equiv.swap x y * Equiv.swap y z = u * v * u⁻¹ * v⁻¹ := by
  rcases exists_fresh_point ({x, y, z} : Finset X) with ⟨d, hd⟩
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hd
  rcases hd with ⟨hdx, hdy, hdz⟩
  rcases exists_fresh_point ({x, y, z, d} : Finset X) with ⟨e, he⟩
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at he
  rcases he with ⟨hex, hey, hez, hed⟩
  exact ⟨Equiv.swap x d * Equiv.swap d z, Equiv.swap z y * Equiv.swap y e,
    threeCycle_comm_eq hxy hyz hxz hdx hdy hdz hex hey hez hed⟩

theorem three_cycle_eq_double_commutator {X : Type} [Infinite X] {x y z : X}
    (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    ∃ a b c d : Equiv.Perm X,
      Equiv.swap x y * Equiv.swap y z =
        (a * b * a⁻¹ * b⁻¹) * (c * d * c⁻¹ * d⁻¹) *
        (a * b * a⁻¹ * b⁻¹)⁻¹ * (c * d * c⁻¹ * d⁻¹)⁻¹ := by
  rcases exists_fresh_point ({x, y, z} : Finset X) with ⟨p, hp⟩
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp
  rcases hp with ⟨hpx, hpy, hpz⟩
  rcases exists_fresh_point ({x, y, z, p} : Finset X) with ⟨q, hq⟩
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq
  rcases hq with ⟨hqx, hqy, hqz, hqp⟩
  rcases three_cycle_eq_commutator (Ne.symm hpx) hpz hxz with ⟨a, b, hab⟩
  rcases three_cycle_eq_commutator hyz.symm (Ne.symm hqy) (Ne.symm hqz) with ⟨c, d, hcd⟩
  refine ⟨a, b, c, d, ?_⟩
  rw [← hab, ← hcd]
  exact threeCycle_comm_eq hxy hyz hxz hpx hpy hpz hqx hqy hqz hqp

private theorem perm_conj_swap {X : Type} (g : Equiv.Perm X) (x y : X) :
    g * Equiv.swap x y * g⁻¹ = Equiv.swap (g x) (g y) :=
  (Equiv.swap_apply_apply g x y).symm

/-- The subgroup generated by all 3-cycles on `X`. -/
def Alt3 (X : Type) : Subgroup (Equiv.Perm X) :=
  Subgroup.closure { c | ∃ x y z : X, x ≠ y ∧ y ≠ z ∧ x ≠ z ∧ c = Equiv.swap x y * Equiv.swap y z }

theorem three_cycle_mem_Alt3 {X : Type} {x y z : X} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    Equiv.swap x y * Equiv.swap y z ∈ Alt3 X :=
  Subgroup.subset_closure ⟨x, y, z, hxy, hyz, hxz, rfl⟩

instance Alt3_normal (X : Type) : (Alt3 X).Normal where
  conj_mem n hn g := by
    induction hn using Subgroup.closure_induction with
    | mem c hc =>
      rcases hc with ⟨x, y, z, hxy, hyz, hxz, rfl⟩
      have hconj : g * (Equiv.swap x y * Equiv.swap y z) * g⁻¹ =
          Equiv.swap (g x) (g y) * Equiv.swap (g y) (g z) := by
        calc g * (Equiv.swap x y * Equiv.swap y z) * g⁻¹
            = (g * Equiv.swap x y * g⁻¹) * (g * Equiv.swap y z * g⁻¹) := by group
          _ = Equiv.swap (g x) (g y) * Equiv.swap (g y) (g z) := by
              rw [perm_conj_swap, perm_conj_swap]
      rw [hconj]
      exact three_cycle_mem_Alt3 (g.injective.ne hxy) (g.injective.ne hyz) (g.injective.ne hxz)
    | one => simp
    | mul a b _ _ ha hb =>
      have : g * (a * b) * g⁻¹ = (g * a * g⁻¹) * (g * b * g⁻¹) := by group
      rw [this]
      exact Subgroup.mul_mem _ ha hb
    | inv a _ ha =>
      have : g * a⁻¹ * g⁻¹ = (g * a * g⁻¹)⁻¹ := by group
      rw [this]
      exact Subgroup.inv_mem _ ha

theorem Alt3_ne_bot {X : Type} [Infinite X] : Alt3 X ≠ ⊥ := by
  intro hbot
  rcases exists_fresh_point (∅ : Finset X) with ⟨x, _⟩
  rcases exists_fresh_point ({x} : Finset X) with ⟨y, hy⟩
  rcases exists_fresh_point ({x, y} : Finset X) with ⟨z, hz⟩
  simp only [Finset.mem_singleton, Finset.mem_insert, not_or] at hy hz
  have hmem := three_cycle_mem_Alt3 (Ne.symm hy) (Ne.symm hz.2) (Ne.symm hz.1)
  rw [hbot, Subgroup.mem_bot] at hmem
  have hx := congrArg (fun f => f x) hmem
  simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply] at hx
  have hx1 : Equiv.swap y z x = x := Equiv.swap_apply_of_ne_of_ne (Ne.symm hy) (Ne.symm hz.1)
  rw [hx1, Equiv.swap_apply_left] at hx
  exact hy hx

theorem Alt3_le_of_normal_ne_bot {X : Type} [Infinite X]
    {N : Subgroup (Equiv.Perm X)} [N.Normal] (hN : N ≠ ⊥) : Alt3 X ≤ N := by
  have hex : ∃ σ ∈ N, σ ≠ (1 : Equiv.Perm X) := by
    by_contra h
    push Not at h
    apply hN
    ext σ
    simp only [Subgroup.mem_bot]
    exact ⟨fun hσ => h σ hσ, fun h1 => h1 ▸ N.one_mem⟩
  rcases hex with ⟨σ, hσN, hσ1⟩
  have hx_ex : ∃ x : X, σ x ≠ x := by
    by_contra h
    push Not at h
    apply hσ1
    ext x
    exact h x
  rcases hx_ex with ⟨x, hx⟩
  have h3_in_N : ∃ a b c : X, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ Equiv.swap a b * Equiv.swap b c ∈ N := by
    rcases exists_fresh_point ({x, σ x} : Finset X) with ⟨y, hy⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
    rcases hy with ⟨hyx, hyσ⟩
    have huN : σ * Equiv.swap x y * σ⁻¹ * Equiv.swap x y ∈ N := by
      have h1 : Equiv.swap x y * σ⁻¹ * Equiv.swap x y ∈ N :=
        Subgroup.Normal.conj_mem inferInstance σ⁻¹ (N.inv_mem hσN) (Equiv.swap x y)
      simpa [mul_assoc] using N.mul_mem hσN h1
    have hconj : σ * Equiv.swap x y * σ⁻¹ = Equiv.swap (σ x) (σ y) := perm_conj_swap σ x y
    rw [hconj] at huN
    have hσxy : σ x ≠ σ y := σ.injective.ne (Ne.symm hyx)
    by_cases hσyx : σ y = x
    · refine ⟨σ x, x, y, hσyx ▸ hσxy, Ne.symm hyx, Ne.symm hyσ, ?_⟩
      simpa [hσyx, Equiv.swap_comm] using huN
    · by_cases hσyy : σ y = y
      · refine ⟨σ x, y, x, Ne.symm hyσ, hyx, hx, ?_⟩
        rw [hσyy, Equiv.swap_comm x y] at huN
        exact huN
      · rcases exists_fresh_point ({x, y, σ x, σ y} : Finset X) with ⟨e, he⟩
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at he
        rcases he with ⟨hex, hey, heσx, heσy⟩
        set u := Equiv.swap (σ x) (σ y) * Equiv.swap x y
        have hvN : u * Equiv.swap y e * u⁻¹ * Equiv.swap y e ∈ N := by
          have h1 : Equiv.swap y e * u⁻¹ * Equiv.swap y e ∈ N :=
            Subgroup.Normal.conj_mem inferInstance u⁻¹ (N.inv_mem huN) (Equiv.swap y e)
          simpa [mul_assoc] using N.mul_mem huN h1
        have hux : u y = x := by
          change Equiv.swap (σ x) (σ y) (Equiv.swap x y y) = x
          rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hx.symm (Ne.symm hσyx)]
        have hue : u e = e := by
          change Equiv.swap (σ x) (σ y) (Equiv.swap x y e) = e
          rw [Equiv.swap_apply_of_ne_of_ne hex hey,
            Equiv.swap_apply_of_ne_of_ne heσx heσy]
        have hconj_u : u * Equiv.swap y e * u⁻¹ = Equiv.swap x e := by
          rw [perm_conj_swap, hux, hue]
        rw [hconj_u] at hvN
        exact ⟨x, e, y, Ne.symm hex, hey, Ne.symm hyx, by rw [Equiv.swap_comm e y]; exact hvN⟩
  rcases h3_in_N with ⟨a, b, c, hab, hbc, hac, hmem⟩
  rw [Alt3, Subgroup.closure_le]
  rintro _ ⟨x, y, z, hxy, hyz, hxz, rfl⟩
  have hex_bij : ∃ g : Equiv.Perm X, g a = x ∧ g b = y ∧ g c = z := by
    let g₁ := Equiv.swap a x
    let g₂ := Equiv.swap (g₁ b) y
    let g₃ := Equiv.swap (g₂ (g₁ c)) z
    have h1b : g₁ b ≠ x := fun h => hab (g₁.injective (by simpa [g₁] using h)).symm
    have h1c : g₁ c ≠ x := fun h => hac (g₁.injective (by simpa [g₁] using h)).symm
    have h2x : g₂ x = x := Equiv.swap_apply_of_ne_of_ne h1b.symm hxy
    have h2c1 : g₂ (g₁ c) ≠ x := by
      rw [← h2x]
      exact g₂.injective.ne h1c
    have h2c2 : g₂ (g₁ c) ≠ y := by
      have hbc1 : g₁ c ≠ g₁ b := g₁.injective.ne hbc.symm
      intro h
      apply hbc1
      exact g₂.injective (by simpa [g₂] using h)
    refine ⟨g₃ * g₂ * g₁, ?_, ?_, ?_⟩
    · simp only [Equiv.Perm.mul_apply]
      have ha1 : g₁ a = x := Equiv.swap_apply_left a x
      rw [ha1, h2x]
      exact Equiv.swap_apply_of_ne_of_ne h2c1.symm hxz
    · simp only [Equiv.Perm.mul_apply]
      have hb2 : g₂ (g₁ b) = y := Equiv.swap_apply_left (g₁ b) y
      rw [hb2]
      exact Equiv.swap_apply_of_ne_of_ne h2c2.symm hyz
    · simp only [Equiv.Perm.mul_apply]
      exact Equiv.swap_apply_left (g₂ (g₁ c)) z
  rcases hex_bij with ⟨g, rfl, rfl, rfl⟩
  have hconj : g * (Equiv.swap a b * Equiv.swap b c) * g⁻¹ =
      Equiv.swap (g a) (g b) * Equiv.swap (g b) (g c) := by
    calc g * (Equiv.swap a b * Equiv.swap b c) * g⁻¹
        = (g * Equiv.swap a b * g⁻¹) * (g * Equiv.swap b c * g⁻¹) := by group
      _ = Equiv.swap (g a) (g b) * Equiv.swap (g b) (g c) := by
          rw [perm_conj_swap, perm_conj_swap]
  rw [← hconj]
  exact Subgroup.Normal.conj_mem inferInstance _ hmem g

theorem mk_Alt3 {X : Type} [Infinite X] : Cardinal.mk (Alt3 X) = Cardinal.mk X := by
  apply le_antisymm
  · let dec : List (X × X × X) → Equiv.Perm X :=
      List.foldr (fun t acc => Equiv.swap t.1 t.2.1 * Equiv.swap t.2.1 t.2.2 * acc) 1
    have hdec_append : ∀ l₁ l₂ : List (X × X × X), dec (l₁ ++ l₂) = dec l₁ * dec l₂ := by
      intro l₁ l₂
      induction l₁ with
      | nil => simp [dec]
      | cons s l₁ ih₁ =>
        simp only [List.cons_append, List.foldr_cons, dec] at ih₁ ⊢
        rw [ih₁]
        group
    have hdec_inv : ∀ la : List (X × X × X), ∃ lb : List (X × X × X), dec lb = (dec la)⁻¹ := by
      intro la
      induction la with
      | nil => exact ⟨[], by simp [dec]⟩
      | cons t la ih =>
        rcases ih with ⟨lb, hlb⟩
        refine ⟨lb ++ [(t.2.2, t.2.1, t.1)], ?_⟩
        have h3_inv : (Equiv.swap t.1 t.2.1 * Equiv.swap t.2.1 t.2.2)⁻¹ =
            Equiv.swap t.2.2 t.2.1 * Equiv.swap t.2.1 t.1 := threeCycle_inv_eq
        rw [hdec_append, hlb]
        simp only [dec, List.foldr_cons, List.foldr_nil, mul_one]
        rw [mul_inv_rev, h3_inv, ← mul_assoc]
    have hsurj : ∀ c ∈ Alt3 X, ∃ l : List (X × X × X), dec l = c := by
      intro c hc
      induction hc using Subgroup.closure_induction with
      | mem c hc =>
        rcases hc with ⟨x, y, z, _, _, _, rfl⟩
        exact ⟨[(x, y, z)], by simp [dec]⟩
      | one => exact ⟨[], by simp [dec]⟩
      | mul a b _ _ ha' hb' =>
        rcases ha' with ⟨la, rfl⟩
        rcases hb' with ⟨lb, rfl⟩
        exact ⟨la ++ lb, hdec_append la lb⟩
      | inv a _ ha' =>
        rcases ha' with ⟨la, rfl⟩
        exact hdec_inv la
    let f : Alt3 X → List (X × X × X) := fun c => Classical.choose (hsurj c.1 c.2)
    have hf_inj : Function.Injective f := by
      intro c₁ c₂ h
      have h1 : dec (f c₁) = c₁.1 := Classical.choose_spec (hsurj c₁.1 c₁.2)
      have h2 : dec (f c₂) = c₂.1 := Classical.choose_spec (hsurj c₂.1 c₂.2)
      apply Subtype.ext
      rw [← h1, ← h2, h]
    calc Cardinal.mk (Alt3 X) ≤ Cardinal.mk (List (X × X × X)) := Cardinal.mk_le_of_injective hf_inj
      _ = Cardinal.mk (X × X × X) := by
          have : Infinite (X × X × X) := inferInstance
          exact Cardinal.mk_list_eq_mk (X × X × X)
      _ = Cardinal.mk X := by
          rw [Cardinal.mk_prod, Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id]
          have hXX : Cardinal.mk X * Cardinal.mk X = Cardinal.mk X :=
            Cardinal.mul_eq_self (Cardinal.aleph0_le_mk X)
          rw [hXX, hXX]
  · rcases exists_fresh_point (∅ : Finset X) with ⟨a, _⟩
    rcases exists_fresh_point ({a} : Finset X) with ⟨b, hb⟩
    simp only [Finset.mem_singleton] at hb
    have hab : a ≠ b := Ne.symm hb
    let S := { x : X // x ≠ a ∧ x ≠ b }
    have hS_eq : Cardinal.mk S = Cardinal.mk X := by
      have hsub : Cardinal.mk S ≤ Cardinal.mk X := Cardinal.mk_subtype_le _
      have hex : S ⊕ ({a, b} : Finset X) ≃ X :=
        { toFun := Sum.elim Subtype.val Subtype.val
          invFun := fun x =>
            if h : x ≠ a ∧ x ≠ b then Sum.inl ⟨x, h⟩
            else Sum.inr ⟨x, by
              simp only [Finset.mem_insert, Finset.mem_singleton]
              tauto⟩
          left_inv := by
            rintro (⟨x, hx⟩ | ⟨x, hx⟩)
            · simp [hx]
            · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl <;> simp
          right_inv := fun x => by by_cases h : x ≠ a ∧ x ≠ b <;> simp [h] }
      have hsum : Cardinal.mk S + Cardinal.mk ({a, b} : Finset X) = Cardinal.mk X := by
        simpa [Cardinal.mk_sum, Cardinal.lift_id] using Cardinal.mk_congr hex
      have hfin : Cardinal.mk ({a, b} : Finset X) < Cardinal.aleph0 :=
        Cardinal.lt_aleph0_iff_finite.mpr inferInstance
      by_contra hlt
      have hlt' : Cardinal.mk S < Cardinal.mk X := lt_of_le_of_ne hsub hlt
      have hS_lt : Cardinal.mk S < Cardinal.aleph0 := by
        by_contra hge
        push Not at hge
        have := Cardinal.add_eq_left hge (hfin.le.trans hge)
        rw [this] at hsum
        exact absurd hsum hlt'.ne
      have hX_lt : Cardinal.mk X < Cardinal.aleph0 := by
        rw [← hsum]
        exact Cardinal.add_lt_aleph0 hS_lt hfin
      exact absurd (Cardinal.aleph0_le_mk X) (not_le.mpr hX_lt)
    let f : S → Alt3 X := fun x =>
      ⟨Equiv.swap a b * Equiv.swap b x.1, three_cycle_mem_Alt3 hab x.2.2.symm x.2.1.symm⟩
    have hf_inj : Function.Injective f := by
      intro x₁ x₂ h
      have hperm : (Equiv.swap a b * Equiv.swap b x₁.1) = (Equiv.swap a b * Equiv.swap b x₂.1) :=
        congrArg Subtype.val h
      have hsw : Equiv.swap b x₁.1 = Equiv.swap b x₂.1 := mul_left_cancel hperm
      have hev := congrArg (fun p => p b) hsw
      simp only [Equiv.swap_apply_left] at hev
      exact Subtype.ext hev
    rw [← hS_eq]
    exact Cardinal.mk_le_of_injective hf_inj

theorem centralizer_Alt3_eq_bot {X : Type} [Infinite X] (σ : Equiv.Perm X)
    (hσ : ∀ c ∈ Alt3 X, σ * c = c * σ) : σ = 1 := by
  by_contra h1
  have hex : ∃ x : X, σ x ≠ x := by
    by_contra h
    push Not at h
    exact h1 (Equiv.ext h)
  rcases hex with ⟨x, hx⟩
  rcases exists_fresh_point ({x, σ x} : Finset X) with ⟨y, hy⟩
  rcases exists_fresh_point ({x, σ x, y} : Finset X) with ⟨z, hz⟩
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy hz
  have hxy : x ≠ y := Ne.symm hy.1
  have hyz : y ≠ z := Ne.symm hz.2.2
  have hxz : x ≠ z := Ne.symm hz.1
  have hc := hσ _ (three_cycle_mem_Alt3 hxy hyz hxz)
  have hev := congrArg (fun f => f x) hc
  simp only [Equiv.Perm.mul_apply] at hev
  have hL : Equiv.swap x y (Equiv.swap y z x) = y :=
    threeCycle_apply_fst hxy hxz
  have hR : Equiv.swap x y (Equiv.swap y z (σ x)) = σ x :=
    threeCycle_apply_ne hx (Ne.symm hy.2) (Ne.symm hz.2.1)
  rw [hL, hR] at hev
  exact hxy (σ.injective hev).symm

theorem perm_center_trivial {X : Type} [Infinite X] (σ : Equiv.Perm X)
    (hσ : ∀ τ : Equiv.Perm X, σ * τ = τ * σ) : σ = 1 :=
  centralizer_Alt3_eq_bot σ (fun c _ => hσ c)

theorem prod_perm_not_mulEquiv_perm {X₀ W₀ X₁ : Type}
    [Infinite X₀] [Infinite W₀] [Infinite X₁]
    (e : (Equiv.Perm X₀ × Equiv.Perm W₀) ≃* Equiv.Perm X₁) : False := by
  let M₁ : Subgroup (Equiv.Perm X₀ × Equiv.Perm W₀) := (Alt3 X₀).prod ⊥
  let M₂ : Subgroup (Equiv.Perm X₀ × Equiv.Perm W₀) := (⊥ : Subgroup (Equiv.Perm X₀)).prod (Alt3 W₀)
  have hM₁_ne : M₁ ≠ ⊥ := by
    intro h
    apply Alt3_ne_bot (X := X₀)
    ext x
    have := Subgroup.ext_iff.mp h (x, 1)
    simp only [M₁, Subgroup.mem_prod, Subgroup.mem_bot, Subgroup.one_mem, and_true,
      Prod.mk_eq_one] at this
    simpa [Subgroup.mem_bot] using this
  have hM₂_ne : M₂ ≠ ⊥ := by
    intro h
    apply Alt3_ne_bot (X := W₀)
    ext w
    have := Subgroup.ext_iff.mp h (1, w)
    simp only [M₂, Subgroup.mem_prod, Subgroup.mem_bot, Subgroup.one_mem, true_and,
      Prod.mk_eq_one] at this
    simpa [Subgroup.mem_bot] using this
  have hM₁_norm : M₁.Normal := inferInstance
  have hM₂_norm : M₂.Normal := inferInstance
  let N₁ : Subgroup (Equiv.Perm X₁) := M₁.map e.toMonoidHom
  let N₂ : Subgroup (Equiv.Perm X₁) := M₂.map e.toMonoidHom
  have hN₁_ne : N₁ ≠ ⊥ := by
    intro h
    apply hM₁_ne
    ext x
    simp only [Subgroup.mem_bot]
    constructor
    · intro hx
      have he : e x ∈ N₁ := Subgroup.mem_map_of_mem e.toMonoidHom hx
      rw [h, Subgroup.mem_bot] at he
      exact e.injective (by simpa using he)
    · rintro rfl; exact M₁.one_mem
  have hN₂_ne : N₂ ≠ ⊥ := by
    intro h
    apply hM₂_ne
    ext x
    simp only [Subgroup.mem_bot]
    constructor
    · intro hx
      have he : e x ∈ N₂ := Subgroup.mem_map_of_mem e.toMonoidHom hx
      rw [h, Subgroup.mem_bot] at he
      exact e.injective (by simpa using he)
    · rintro rfl; exact M₂.one_mem
  have hN₁_norm : N₁.Normal := Subgroup.Normal.map hM₁_norm e.toMonoidHom e.surjective
  have hN₂_norm : N₂.Normal := Subgroup.Normal.map hM₂_norm e.toMonoidHom e.surjective
  have h1 : Alt3 X₁ ≤ N₁ := Alt3_le_of_normal_ne_bot hN₁_ne
  have h2 : Alt3 X₁ ≤ N₂ := Alt3_le_of_normal_ne_bot hN₂_ne
  have hAlt_bot : Alt3 X₁ = ⊥ := by
    rw [eq_bot_iff]
    intro y hy
    rcases h1 hy with ⟨x₁, hx₁, hx₁_eq⟩
    rcases h2 hy with ⟨x₂, hx₂, hx₂_eq⟩
    have hx_eq : x₁ = x₂ := e.injective (hx₁_eq.trans hx₂_eq.symm)
    subst hx_eq
    have hx10 : x₁.1 = 1 := by simpa [M₂] using hx₂.1
    have hx20 : x₁.2 = 1 := by simpa [M₁] using hx₁.2
    have hx_one : x₁ = 1 := Prod.ext hx10 hx20
    rw [hx_one, map_one] at hx₁_eq
    rw [← hx₁_eq, Subgroup.mem_bot]
  exact Alt3_ne_bot hAlt_bot

private theorem threeCycle_pow_three {X : Type} (x y z : X)
    (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    (Equiv.swap x y * Equiv.swap y z) ^ 3 = 1 := by
  ext w
  rw [pow_succ, pow_succ, pow_one, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.Perm.one_apply]
  by_cases hwx : w = x
  · rw [hwx, threeCycle_apply_fst hxy hxz, threeCycle_apply_snd hxz hyz, threeCycle_apply_thd]
  by_cases hwy : w = y
  · rw [hwy, threeCycle_apply_snd hxz hyz, threeCycle_apply_thd, threeCycle_apply_fst hxy hxz]
  by_cases hwz : w = z
  · rw [hwz, threeCycle_apply_thd, threeCycle_apply_fst hxy hxz, threeCycle_apply_snd hxz hyz]
  · rw [threeCycle_apply_ne hwx hwy hwz, threeCycle_apply_ne hwx hwy hwz,
      threeCycle_apply_ne hwx hwy hwz]

private theorem swap_disjoint_sq {X : Type} {a b c d : X}
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    (Equiv.swap a b * Equiv.swap c d) ^ 2 = 1 := by
  rw [pow_two]
  ext w
  rw [Equiv.Perm.mul_apply, Equiv.Perm.one_apply]
  have hcomm : Equiv.swap a b * Equiv.swap c d = Equiv.swap c d * Equiv.swap a b := by
    ext t
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
    by_cases hta : t = a
    · subst hta; rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hac had,
        Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hbc hbd]
    by_cases htb : t = b
    · subst htb; rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hbc hbd,
        Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hac had]
    by_cases htc : t = c
    · subst htc; rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm,
        Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne had.symm hbd.symm]
    by_cases htd : t = d
    · subst htd; rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne had.symm hbd.symm,
        Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm]
    · rw [Equiv.swap_apply_of_ne_of_ne hta htb, Equiv.swap_apply_of_ne_of_ne htc htd,
        Equiv.swap_apply_of_ne_of_ne hta htb]
  calc ((Equiv.swap a b * Equiv.swap c d) * (Equiv.swap a b * Equiv.swap c d)) w
      = (Equiv.swap a b * (Equiv.swap c d * Equiv.swap a b) * Equiv.swap c d) w := by group
    _ = (Equiv.swap a b * (Equiv.swap a b * Equiv.swap c d) * Equiv.swap c d) w := by rw [← hcomm]
    _ = ((Equiv.swap a b * Equiv.swap a b) * (Equiv.swap c d * Equiv.swap c d)) w := by group
    _ = w := by simp

/-- Schreier-Ulam characterization of transpositions in `Sym(X)`. -/
theorem isSwap_iff {X : Type} [Infinite X] (τ : Equiv.Perm X) :
    (∃ a b : X, a ≠ b ∧ τ = Equiv.swap a b) ↔
      (τ ≠ 1 ∧ τ * τ = 1 ∧
        ∀ g : Equiv.Perm X, (τ * g * τ * g⁻¹) ^ 2 = 1 ∨ (τ * g * τ * g⁻¹) ^ 3 = 1) := by
  constructor
  · rintro ⟨a, b, hab, rfl⟩
    refine ⟨?_, Equiv.swap_mul_self a b, ?_⟩
    · intro h1
      have := congrArg (fun p => p a) h1
      simp only [Equiv.swap_apply_left, Equiv.Perm.one_apply] at this
      exact hab this.symm
    · intro g
      have hρ : Equiv.swap a b * g * Equiv.swap a b * g⁻¹ =
          Equiv.swap a b * Equiv.swap (g a) (g b) := by
        calc Equiv.swap a b * g * Equiv.swap a b * g⁻¹
            = Equiv.swap a b * (g * Equiv.swap a b * g⁻¹) := by group
          _ = Equiv.swap a b * Equiv.swap (g a) (g b) := by rw [perm_conj_swap]
      rw [hρ]
      by_cases hga_a : g a = a
      · by_cases hgb_b : g b = b
        · left; rw [hga_a, hgb_b, Equiv.swap_mul_self, one_pow]
        · have hgb_a : g b ≠ a := by rw [← hga_a]; exact g.injective.ne (Ne.symm hab)
          right; rw [hga_a, Equiv.swap_comm a b]
          exact threeCycle_pow_three b a (g b) (Ne.symm hab) (Ne.symm hgb_a) (Ne.symm hgb_b)
      · by_cases hga_b : g a = b
        · by_cases hgb_a : g b = a
          · left; rw [hga_b, hgb_a, Equiv.swap_comm b a, Equiv.swap_mul_self, one_pow]
          · have hgb_b : g b ≠ b := by
              have h := g.injective.ne (Ne.symm hab)
              rwa [hga_b] at h
            right; rw [hga_b]
            exact threeCycle_pow_three a b (g b) hab (Ne.symm hgb_b) (Ne.symm hgb_a)
        · by_cases hgb_a : g b = a
          · right; rw [hgb_a, Equiv.swap_comm (g a) a, Equiv.swap_comm a b]
            exact threeCycle_pow_three b a (g a) (Ne.symm hab) (Ne.symm hga_a) (Ne.symm hga_b)
          · by_cases hgb_b : g b = b
            · right; rw [hgb_b, Equiv.swap_comm (g a) b]
              exact threeCycle_pow_three a b (g a) hab (Ne.symm hga_b) (Ne.symm hga_a)
            · left; exact swap_disjoint_sq (Ne.symm hga_a) (Ne.symm hgb_a)
                (Ne.symm hga_b) (Ne.symm hgb_b)
  · rintro ⟨h1, h2, hcond⟩
    by_contra hnot
    have hτ_inv : ∀ x, τ (τ x) = x := fun x => by
      have := congrArg (fun f => f x) h2
      simpa [Equiv.Perm.mul_apply] using this
    have hex_a : ∃ a, τ a ≠ a := by
      by_contra h
      push Not at h
      exact h1 (Equiv.ext h)
    rcases hex_a with ⟨a, ha⟩
    set b := τ a
    have hab : a ≠ b := ha.symm
    have hτb : τ b = a := hτ_inv a
    have hne_sw : τ ≠ Equiv.swap a b := fun h => hnot ⟨a, b, hab, h⟩
    have hex_c : ∃ c, τ c ≠ Equiv.swap a b c := by
      by_contra h
      push Not at h
      exact hne_sw (Equiv.ext h)
    rcases hex_c with ⟨c, hc⟩
    have hca : c ≠ a := by rintro rfl; exact hc (by simp [b])
    have hcb : c ≠ b := by rintro rfl; exact hc (by simp [hτb])
    have hc_fix : τ c ≠ c := by
      intro hcc
      exact hc (by rw [hcc, Equiv.swap_apply_of_ne_of_ne hca hcb])
    set d := τ c
    have hcd : c ≠ d := hc_fix.symm
    have hτd : τ d = c := hτ_inv c
    have hda : d ≠ a := fun h => hcb (by
      calc c = τ d := hτd.symm
        _ = τ a := by rw [h]
        _ = b := rfl)
    have hdb : d ≠ b := fun h => hca (by
      calc c = τ d := hτd.symm
        _ = τ b := by rw [h]
        _ = a := hτb)
    by_cases hex_e : ∃ e, τ e = e
    · rcases hex_e with ⟨e, he⟩
      have hea : e ≠ a := fun h => ha (by
        calc b = τ a := rfl
          _ = τ e := by rw [h]
          _ = e := he
          _ = a := h)
      have heb : e ≠ b := fun h => hab (by
        calc a = τ b := hτb.symm
          _ = τ e := by rw [h]
          _ = e := he
          _ = b := h)
      have hec : e ≠ c := fun h => hc_fix (by
        calc d = τ c := rfl
          _ = τ e := by rw [h]
          _ = e := he
          _ = c := h)
      have hed : e ≠ d := fun h => hcd (by
        calc c = τ d := hτd.symm
          _ = τ e := by rw [h]
          _ = e := he
          _ = d := h)
      let g := Equiv.swap b c * Equiv.swap c e
      let ρ := τ * g * τ * g⁻¹
      have hg_inv : g⁻¹ = Equiv.swap e c * Equiv.swap c b := threeCycle_inv_eq
      have hga : g a = a := threeCycle_apply_ne hab (Ne.symm hca) (Ne.symm hea)
      have hgb : g b = c := threeCycle_apply_fst (Ne.symm hcb) (Ne.symm heb)
      have hgc : g c = e := threeCycle_apply_snd (Ne.symm heb) (Ne.symm hec)
      have hge : g e = b := threeCycle_apply_thd
      have hgd : g d = d := threeCycle_apply_ne hdb (Ne.symm hcd) (Ne.symm hed)
      have hgia : g⁻¹ a = a := calc
        g⁻¹ a = g⁻¹ (g a) := by rw [hga]
        _ = (g⁻¹ * g) a := rfl
        _ = a := by simp
      have hgid : g⁻¹ d = d := calc
        g⁻¹ d = g⁻¹ (g d) := by rw [hgd]
        _ = (g⁻¹ * g) d := rfl
        _ = d := by simp
      have hgie : g⁻¹ e = c := calc
        g⁻¹ e = g⁻¹ (g c) := by rw [hgc]
        _ = (g⁻¹ * g) c := rfl
        _ = c := by simp
      have hρa : ρ a = d := by
        simp only [ρ, Equiv.Perm.mul_apply]
        rw [hgia]
        change τ (g (τ a)) = d
        rw [show τ a = b from rfl, hgb]
      have hρd : ρ d = e := by
        simp only [ρ, Equiv.Perm.mul_apply]
        rw [hgid, hτd, hgc, he]
      have hρe : ρ e = c := by
        simp only [ρ, Equiv.Perm.mul_apply]
        rw [hgie]
        change τ (g (τ c)) = c
        rw [show τ c = d from rfl, hgd, hτd]
      have hρ2 : (ρ ^ 2) a = e := by rw [pow_two, Equiv.Perm.mul_apply, hρa, hρd]
      have hρ3 : (ρ ^ 3) a = c := by
        rw [pow_succ', Equiv.Perm.mul_apply, hρ2, hρe]
      rcases hcond g with hsq | hcu
      · have := congrArg (fun p => p a) hsq
        rw [hρ2, Equiv.Perm.one_apply] at this
        exact hea this
      · have := congrArg (fun p => p a) hcu
        rw [hρ3, Equiv.Perm.one_apply] at this
        exact hca this
    · push Not at hex_e
      rcases exists_fresh_point ({a, b, c, d} : Finset X) with ⟨e, he⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at he
      rcases he with ⟨hea, heb, hec, hed⟩
      set f := τ e
      have hef : e ≠ f := Ne.symm (hex_e e)
      have hfe : f ≠ e := Ne.symm hef
      have hτf : τ f = e := hτ_inv e
      have hfa : f ≠ a := fun h => heb (by
        calc e = τ f := hτf.symm
          _ = τ a := by rw [h]
          _ = b := rfl)
      have hfb : f ≠ b := fun h => hea (by
        calc e = τ f := hτf.symm
          _ = τ b := by rw [h]
          _ = a := hτb)
      have hfc : f ≠ c := fun h => hed (by
        calc e = τ f := hτf.symm
          _ = τ c := by rw [h]
          _ = d := rfl)
      have hfd : f ≠ d := fun h => hec (by
        calc e = τ f := hτf.symm
          _ = τ d := by rw [h]
          _ = c := hτd)
      rcases exists_fresh_point ({a, b, c, d, e, f} : Finset X) with ⟨u, hu⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
      rcases hu with ⟨hua, hub, huc, hud, hue, huf⟩
      set v := τ u
      have huv : u ≠ v := Ne.symm (hex_e u)
      have hvu : v ≠ u := Ne.symm huv
      have hτv : τ v = u := hτ_inv u
      have hva : v ≠ a := fun h => hub (by
        calc u = τ v := hτv.symm
          _ = τ a := by rw [h]
          _ = b := rfl)
      have hvb : v ≠ b := fun h => hua (by
        calc u = τ v := hτv.symm
          _ = τ b := by rw [h]
          _ = a := hτb)
      have hvc : v ≠ c := fun h => hud (by
        calc u = τ v := hτv.symm
          _ = τ c := by rw [h]
          _ = d := rfl)
      have hvd : v ≠ d := fun h => huc (by
        calc u = τ v := hτv.symm
          _ = τ d := by rw [h]
          _ = c := hτd)
      have hve : v ≠ e := fun h => huf (by
        calc u = τ v := hτv.symm
          _ = τ e := by rw [h]
          _ = f := rfl)
      have hvf : v ≠ f := fun h => hue (by
        calc u = τ v := hτv.symm
          _ = τ f := by rw [h]
          _ = e := hτf)
      let g := Equiv.swap b c * Equiv.swap d e * Equiv.swap f u
      let ρ := τ * g * τ * g⁻¹
      have hg_inv : g⁻¹ = Equiv.swap f u * Equiv.swap d e * Equiv.swap b c := by
        simp only [g, mul_inv_rev, Equiv.swap_inv, mul_assoc]
      have hgb : g b = c := by
        simp only [g, Equiv.Perm.mul_apply]
        rw [Equiv.swap_apply_of_ne_of_ne (Ne.symm hfb) (Ne.symm hub),
          Equiv.swap_apply_of_ne_of_ne (Ne.symm hdb) (Ne.symm heb), Equiv.swap_apply_left]
      have hgd : g d = e := by
        simp only [g, Equiv.Perm.mul_apply]
        rw [Equiv.swap_apply_of_ne_of_ne (Ne.symm hfd) (Ne.symm hud), Equiv.swap_apply_left,
          Equiv.swap_apply_of_ne_of_ne heb hec]
      have hgf : g f = u := by
        simp only [g, Equiv.Perm.mul_apply]
        rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hud hue,
          Equiv.swap_apply_of_ne_of_ne hub huc]
      have hgc : g c = b := by
        simp only [g, Equiv.Perm.mul_apply]
        rw [Equiv.swap_apply_of_ne_of_ne (Ne.symm hfc) (Ne.symm huc),
          Equiv.swap_apply_of_ne_of_ne hcd (Ne.symm hec), Equiv.swap_apply_right]
      have hgia : g⁻¹ a = a := by
        rw [hg_inv]
        simp only [Equiv.Perm.mul_apply]
        rw [Equiv.swap_apply_of_ne_of_ne hab (Ne.symm hca),
          Equiv.swap_apply_of_ne_of_ne (Ne.symm hda) (Ne.symm hea),
          Equiv.swap_apply_of_ne_of_ne (Ne.symm hfa) (Ne.symm hua)]
      have hgid : g⁻¹ d = e := by
        rw [hg_inv]
        simp only [Equiv.Perm.mul_apply]
        rw [Equiv.swap_apply_of_ne_of_ne hdb (Ne.symm hcd), Equiv.swap_apply_left,
          Equiv.swap_apply_of_ne_of_ne hef (Ne.symm hue)]
      have hgiv : g⁻¹ v = v := by
        rw [hg_inv]
        simp only [Equiv.Perm.mul_apply]
        rw [Equiv.swap_apply_of_ne_of_ne hvb hvc,
          Equiv.swap_apply_of_ne_of_ne hvd hve,
          Equiv.swap_apply_of_ne_of_ne hvf hvu]
      have hgie : g⁻¹ e = d := by
        rw [hg_inv]
        simp only [Equiv.Perm.mul_apply]
        rw [Equiv.swap_apply_of_ne_of_ne heb hec, Equiv.swap_apply_right,
          Equiv.swap_apply_of_ne_of_ne (Ne.symm hfd) (Ne.symm hud)]
      have hρa : ρ a = d := by
        simp only [ρ, Equiv.Perm.mul_apply]
        rw [hgia]; change τ (g (τ a)) = d; rw [show τ a = b from rfl, hgb]
      have hρd : ρ d = v := by
        simp only [ρ, Equiv.Perm.mul_apply]
        rw [hgid]; change τ (g (τ e)) = v; rw [show τ e = f from rfl, hgf]
      have hρv : ρ v = e := by
        simp only [ρ, Equiv.Perm.mul_apply]
        rw [hgiv, hτv]
        have hgu : g u = f := by
          simp only [g, Equiv.Perm.mul_apply]
          rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hfd hfe,
            Equiv.swap_apply_of_ne_of_ne hfb hfc]
        rw [hgu, hτf]
      have hρe : ρ e = a := by
        simp only [ρ, Equiv.Perm.mul_apply]
        rw [hgie, hτd, hgc, hτb]
      have hρ2 : (ρ ^ 2) a = v := by rw [pow_two, Equiv.Perm.mul_apply, hρa, hρd]
      have hρ3 : (ρ ^ 3) a = e := by rw [pow_succ', Equiv.Perm.mul_apply, hρ2, hρv]
      rcases hcond g with hsq | hcu
      · have := congrArg (fun p => p a) hsq
        rw [hρ2, Equiv.Perm.one_apply] at this
        exact hva this
      · have := congrArg (fun p => p a) hcu
        rw [hρ3, Equiv.Perm.one_apply] at this
        exact hea this

private theorem swap_eq_swap_iff {X : Type} {a b c d : X} (hab : a ≠ b) (hcd : c ≠ d) :
    Equiv.swap a b = Equiv.swap c d ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  constructor
  · intro h
    have ha := congrArg (fun p => p a) h
    simp only [Equiv.swap_apply_left] at ha
    by_cases hac : a = c
    · subst hac
      rw [Equiv.swap_apply_left] at ha
      left; exact ⟨rfl, ha⟩
    · by_cases had : a = d
      · subst had
        rw [Equiv.swap_apply_right] at ha
        right; exact ⟨rfl, ha⟩
      · rw [Equiv.swap_apply_of_ne_of_ne hac had] at ha
        exact absurd ha.symm hab
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact Equiv.swap_comm _ _

private theorem swap_not_comm_iff {X : Type} {a b c d : X} (hab : a ≠ b) (hcd : c ≠ d) :
    Equiv.swap a b * Equiv.swap c d ≠ Equiv.swap c d * Equiv.swap a b ↔
      ((a = c ∧ b ≠ d) ∨ (a = d ∧ b ≠ c) ∨ (b = c ∧ a ≠ d) ∨ (b = d ∧ a ≠ c)) := by
  constructor
  · intro hnc
    by_cases h_eq : (a = c ∧ b = d) ∨ (a = d ∧ b = c)
    · exfalso; apply hnc
      rcases h_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [Equiv.swap_comm]
    · by_cases h_disj : a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d
      · exfalso; apply hnc
        ext t
        rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
        by_cases hta : t = a
        · subst hta; rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h_disj.1 h_disj.2.1,
            Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h_disj.2.2.1 h_disj.2.2.2]
        by_cases htb : t = b
        · subst htb; rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h_disj.2.2.1 h_disj.2.2.2,
            Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h_disj.1 h_disj.2.1]
        by_cases htc : t = c
        · subst htc; rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h_disj.1.symm h_disj.2.2.1.symm,
            Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h_disj.2.1.symm h_disj.2.2.2.symm]
        by_cases htd : t = d
        · subst htd; rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h_disj.2.1.symm h_disj.2.2.2.symm,
            Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h_disj.1.symm h_disj.2.2.1.symm]
        · rw [Equiv.swap_apply_of_ne_of_ne hta htb, Equiv.swap_apply_of_ne_of_ne htc htd,
            Equiv.swap_apply_of_ne_of_ne hta htb]
      · push Not at h_disj h_eq
        by_cases hac : a = c
        · exact Or.inl ⟨hac, h_eq.1 hac⟩
        by_cases had : a = d
        · exact Or.inr (Or.inl ⟨had, h_eq.2 had⟩)
        by_cases hbc : b = c
        · exact Or.inr (Or.inr (Or.inl ⟨hbc, fun had' => had had'⟩))
        · have hbd : b = d := by tauto
          exact Or.inr (Or.inr (Or.inr ⟨hbd, fun hac' => hac hac'⟩))
  · rintro (⟨rfl, hbd⟩ | ⟨rfl, hbc⟩ | ⟨rfl, had⟩ | ⟨rfl, hac⟩) hcomm
    · have := congrArg (fun p => p a) hcomm
      simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right] at this
      rw [Equiv.swap_apply_of_ne_of_ne (Ne.symm hcd) (Ne.symm hbd),
        Equiv.swap_apply_of_ne_of_ne (Ne.symm hab) hbd] at this
      exact hbd this.symm
    · have := congrArg (fun p => p a) hcomm
      simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right] at this
      rw [Equiv.swap_apply_of_ne_of_ne hcd (Ne.symm hbc),
        Equiv.swap_apply_of_ne_of_ne hbc (Ne.symm hab)] at this
      exact hbc this.symm
    · have := congrArg (fun p => p b) hcomm
      simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right] at this
      rw [Equiv.swap_apply_of_ne_of_ne (Ne.symm had) (Ne.symm hcd),
        Equiv.swap_apply_of_ne_of_ne hab had] at this
      exact had this.symm
    · have := congrArg (fun p => p b) hcomm
      simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right] at this
      rw [Equiv.swap_apply_of_ne_of_ne (Ne.symm hac) hcd,
        Equiv.swap_apply_of_ne_of_ne hac hab] at this
      exact hac this.symm

/-- Every automorphism of `Sym(X)` for infinite `X` is inner. -/
theorem perm_aut_inner {X : Type} [Infinite X] (φ : Equiv.Perm X ≃* Equiv.Perm X) :
    ∃ f : Equiv.Perm X, ∀ σ : Equiv.Perm X, φ σ = f * σ * f⁻¹ := by
  have hφ_swap : ∀ a b : X, a ≠ b → ∃ u v : X, u ≠ v ∧ φ (Equiv.swap a b) = Equiv.swap u v := by
    intro a b hab
    have hs := (isSwap_iff (Equiv.swap a b)).mp ⟨a, b, hab, rfl⟩
    refine (isSwap_iff (φ (Equiv.swap a b))).mpr ⟨?_, ?_, ?_⟩
    · intro h1; exact hs.1 (φ.injective (by simpa using h1))
    · rw [← map_mul, hs.2.1, map_one]
    · intro g
      rcases hs.2.2 (φ.symm g) with h2 | h3
      · left; have := congrArg φ h2
        simpa [map_pow, map_mul, map_inv] using this
      · right; have := congrArg φ h3
        simpa [map_pow, map_mul, map_inv] using this
  have hstar : ∀ x : X, ∃ p : X, ∀ y : X, y ≠ x →
      ∃ q : X, q ≠ p ∧ φ (Equiv.swap x y) = Equiv.swap p q := by
    intro x
    rcases exists_fresh_point ({x} : Finset X) with ⟨y₁, hy₁⟩
    rcases exists_fresh_point ({x, y₁} : Finset X) with ⟨y₂, hy₂⟩
    simp only [Finset.mem_singleton, Finset.mem_insert, not_or] at hy₁ hy₂
    have hxy₁ : x ≠ y₁ := Ne.symm hy₁
    have hxy₂ : x ≠ y₂ := Ne.symm hy₂.1
    have hy₁₂ : y₁ ≠ y₂ := Ne.symm hy₂.2
    rcases hφ_swap x y₁ hxy₁ with ⟨u₁, v₁, huv₁, hsw₁⟩
    rcases hφ_swap x y₂ hxy₂ with ⟨u₂, v₂, huv₂, hsw₂⟩
    have hnc₁₂ : Equiv.swap x y₁ * Equiv.swap x y₂ ≠ Equiv.swap x y₂ * Equiv.swap x y₁ :=
      (swap_not_comm_iff hxy₁ hxy₂).mpr (Or.inl ⟨rfl, hy₁₂⟩)
    have himg_nc : Equiv.swap u₁ v₁ * Equiv.swap u₂ v₂ ≠ Equiv.swap u₂ v₂ * Equiv.swap u₁ v₁ := by
      rw [← hsw₁, ← hsw₂, ← map_mul, ← map_mul]
      exact fun h => hnc₁₂ (φ.injective h)
    have htri : ∃ p q₁ q₂ : X, p ≠ q₁ ∧ p ≠ q₂ ∧ q₁ ≠ q₂ ∧
        φ (Equiv.swap x y₁) = Equiv.swap p q₁ ∧ φ (Equiv.swap x y₂) = Equiv.swap p q₂ := by
      rcases (swap_not_comm_iff huv₁ huv₂).mp himg_nc with
        ⟨rfl, hne⟩ | ⟨rfl, hne⟩ | ⟨rfl, hne⟩ | ⟨rfl, hne⟩
      · exact ⟨u₁, v₁, v₂, huv₁, huv₂, hne, hsw₁, hsw₂⟩
      · exact ⟨u₁, v₁, u₂, huv₁, huv₂.symm, hne, hsw₁, by rw [hsw₂, Equiv.swap_comm]⟩
      · exact ⟨v₁, u₁, v₂, huv₁.symm, huv₂, hne, by rw [hsw₁, Equiv.swap_comm], hsw₂⟩
      · exact ⟨v₁, u₁, u₂, huv₁.symm, huv₂.symm, hne,
          by rw [hsw₁, Equiv.swap_comm], by rw [hsw₂, Equiv.swap_comm]⟩
    rcases htri with ⟨p, q₁, q₂, hpq₁, hpq₂, hq₁₂, h1, h2⟩
    refine ⟨p, fun y hyx => ?_⟩
    by_cases hy1 : y = y₁
    · exact ⟨q₁, hpq₁.symm, by rw [hy1, h1]⟩
    by_cases hy2 : y = y₂
    · exact ⟨q₂, hpq₂.symm, by rw [hy2, h2]⟩
    rcases exists_fresh_point ({x, y₁, y₂, y} : Finset X) with ⟨y₃, hy₃⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy₃
    rcases hy₃ with ⟨hy₃x, hy₃1, hy₃2, hy₃y⟩
    rcases hφ_swap x y hyx.symm with ⟨a, b, hab, hswy⟩
    have hnc_y_1 : Equiv.swap a b * Equiv.swap p q₁ ≠ Equiv.swap p q₁ * Equiv.swap a b := by
      rw [← hswy, ← h1, ← map_mul, ← map_mul]
      have hnc := (swap_not_comm_iff hyx.symm hxy₁).mpr (Or.inl ⟨rfl, hy1⟩)
      exact fun h => hnc (φ.injective h)
    have hnc_y_2 : Equiv.swap a b * Equiv.swap p q₂ ≠ Equiv.swap p q₂ * Equiv.swap a b := by
      rw [← hswy, ← h2, ← map_mul, ← map_mul]
      have hnc := (swap_not_comm_iff hyx.symm hxy₂).mpr (Or.inl ⟨rfl, hy2⟩)
      exact fun h => hnc (φ.injective h)
    by_cases hpa : p = a
    · exact ⟨b, hpa ▸ hab.symm, by rw [hswy, hpa]⟩
    by_cases hpb : p = b
    · exact ⟨a, hpb ▸ hab, by rw [hswy, hpb, Equiv.swap_comm]⟩
    exfalso
    have htri_contra : ∀ (hsw_eq : Equiv.swap a b = Equiv.swap q₁ q₂), False := fun hsw_eq => by
      rcases hφ_swap x y₃ (Ne.symm hy₃x) with ⟨c, d, hcd, hsw3⟩
      have hnc_3_1 : Equiv.swap c d * Equiv.swap p q₁ ≠ Equiv.swap p q₁ * Equiv.swap c d := by
        rw [← hsw3, ← h1, ← map_mul, ← map_mul]
        exact fun h => (swap_not_comm_iff (Ne.symm hy₃x) hxy₁).mpr (Or.inl ⟨rfl, hy₃1⟩) (φ.injective h)
      have hnc_3_2 : Equiv.swap c d * Equiv.swap p q₂ ≠ Equiv.swap p q₂ * Equiv.swap c d := by
        rw [← hsw3, ← h2, ← map_mul, ← map_mul]
        exact fun h => (swap_not_comm_iff (Ne.symm hy₃x) hxy₂).mpr (Or.inl ⟨rfl, hy₃2⟩) (φ.injective h)
      have hnc_3_y : Equiv.swap c d * Equiv.swap q₁ q₂ ≠ Equiv.swap q₁ q₂ * Equiv.swap c d := by
        rw [← hsw3, ← hsw_eq, ← hswy, ← map_mul, ← map_mul]
        exact fun h => (swap_not_comm_iff (Ne.symm hy₃x) (Ne.symm hyx)).mpr (Or.inl ⟨rfl, hy₃y⟩) (φ.injective h)
      have hmem_pair : ∀ u v, u ≠ v → Equiv.swap c d * Equiv.swap u v ≠ Equiv.swap u v * Equiv.swap c d →
          c = u ∨ c = v ∨ d = u ∨ d = v := fun u v huv hnc => by
        rcases (swap_not_comm_iff hcd huv).mp hnc with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> tauto
      have h1' := hmem_pair p q₁ hpq₁ hnc_3_1
      have h2' := hmem_pair p q₂ hpq₂ hnc_3_2
      have h3' := hmem_pair q₁ q₂ hq₁₂ hnc_3_y
      have h_eq1 : Equiv.swap x y₃ = Equiv.swap x y₁ → False := fun h => by
        have := congrArg (fun p => p y₃) h
        simp [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hy₃x hy₃1] at this
        exact hy₃x this.symm
      have h_eq2 : Equiv.swap x y₃ = Equiv.swap x y₂ → False := fun h => by
        have := congrArg (fun p => p y₃) h
        simp [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hy₃x hy₃2] at this
        exact hy₃x this.symm
      have h_eqy : Equiv.swap x y₃ = Equiv.swap x y → False := fun h => by
        have := congrArg (fun p => p y₃) h
        simp [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hy₃x hy₃y] at this
        exact hy₃x this.symm
      have hor : Equiv.swap c d = Equiv.swap p q₁ ∨ Equiv.swap c d = Equiv.swap p q₂ ∨
          Equiv.swap c d = Equiv.swap q₁ q₂ := by
        rcases h1' with rfl | rfl | rfl | rfl
        · rcases h3' with h3 | h3 | rfl | rfl
          · exact absurd h3 hpq₁
          · exact absurd h3 hpq₂
          · left; rfl
          · right; left; rfl
        · rcases h2' with h2' | h2' | rfl | rfl
          · exact absurd h2' (Ne.symm hpq₁)
          · exact absurd h2' hq₁₂
          · left; exact Equiv.swap_comm _ _
          · right; right; rfl
        · rcases h3' with rfl | rfl | h3 | h3
          · left; exact Equiv.swap_comm _ _
          · right; left; exact Equiv.swap_comm _ _
          · exact absurd h3 hpq₁
          · exact absurd h3 hpq₂
        · rcases h2' with rfl | rfl | h2' | h2'
          · left; rfl
          · right; right; exact Equiv.swap_comm _ _
          · exact absurd h2' (Ne.symm hpq₁)
          · exact absurd h2' hq₁₂
      rcases hor with heq | heq | heq
      · exact h_eq1 (φ.injective (by rw [hsw3, heq, ← h1]))
      · exact h_eq2 (φ.injective (by rw [hsw3, heq, ← h2]))
      · exact h_eqy (φ.injective (by rw [hsw3, heq, ← hsw_eq, ← hswy]))
    rcases (swap_not_comm_iff hab hpq₁).mp hnc_y_1 with
      ⟨rfl, _⟩ | ⟨ha1, _⟩ | ⟨rfl, _⟩ | ⟨hb1, _⟩
    · exact hpa rfl
    · rcases (swap_not_comm_iff hab hpq₂).mp hnc_y_2 with
        ⟨rfl, _⟩ | ⟨ha2, _⟩ | ⟨rfl, _⟩ | ⟨hb2, _⟩
      · exact hpa rfl
      · exact hq₁₂ (ha1.symm.trans ha2)
      · exact hpb rfl
      · exact htri_contra (by rw [ha1, hb2])
    · exact hpb rfl
    · rcases (swap_not_comm_iff hab hpq₂).mp hnc_y_2 with
        ⟨rfl, _⟩ | ⟨ha2, _⟩ | ⟨rfl, _⟩ | ⟨hb2, _⟩
      · exact hpa rfl
      · exact htri_contra (by rw [ha2, hb1, Equiv.swap_comm])
      · exact hpb rfl
      · exact hq₁₂ (hb1.symm.trans hb2)
  let f₀ : X → X := fun x => Classical.choose (hstar x)
  have hf₀_spec : ∀ x y : X, y ≠ x → ∃ q : X, q ≠ f₀ x ∧ φ (Equiv.swap x y) = Equiv.swap (f₀ x) q :=
    fun x y hy => Classical.choose_spec (hstar x) y hy
  have hf₀_inj : Function.Injective f₀ := by
    intro x y hxy_eq
    by_contra hxy
    rcases exists_fresh_point ({x, y} : Finset X) with ⟨z, hz⟩
    rcases exists_fresh_point ({x, y, z} : Finset X) with ⟨w, hw⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz hw
    rcases hf₀_spec x z hz.1 with ⟨qx, hqx, hswx⟩
    rcases hf₀_spec y w hw.2.1 with ⟨qy, hqy, hswy⟩
    have hcomm : Equiv.swap x z * Equiv.swap y w = Equiv.swap y w * Equiv.swap x z := by
      ext t
      rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
      by_cases htx : t = x
      · subst htx; rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hxy (Ne.symm hw.1),
          Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hz.2 (Ne.symm hw.2.2)]
      by_cases htz : t = z
      · subst htz; rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hz.2 (Ne.symm hw.2.2),
          Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hxy (Ne.symm hw.1)]
      by_cases hty : t = y
      · subst hty; rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (Ne.symm hxy) (Ne.symm hz.2),
          Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hw.1 hw.2.2]
      by_cases htw : t = w
      · subst htw; rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hw.1 hw.2.2,
          Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne (Ne.symm hxy) (Ne.symm hz.2)]
      · rw [Equiv.swap_apply_of_ne_of_ne htx htz, Equiv.swap_apply_of_ne_of_ne hty htw,
          Equiv.swap_apply_of_ne_of_ne htx htz]
    have himg_comm : Equiv.swap (f₀ x) qx * Equiv.swap (f₀ y) qy =
        Equiv.swap (f₀ y) qy * Equiv.swap (f₀ x) qx := by
      rw [← hswx, ← hswy, ← map_mul, ← map_mul, hcomm]
    have hq_eq : qx = qy := by
      by_contra hne
      have hnc := (swap_not_comm_iff hqx.symm hqy.symm).mpr (Or.inl ⟨hxy_eq, hne⟩)
      exact hnc himg_comm
    have hsw_eq : Equiv.swap x z = Equiv.swap y w := by
      apply φ.injective
      rw [hswx, hswy, hxy_eq, hq_eq]
    have := (swap_eq_swap_iff (Ne.symm hz.1) (Ne.symm hw.2.1)).mp hsw_eq
    rcases this with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hxy h1
    · exact hw.1 h1.symm
  have hφ_swap_f₀ : ∀ x y : X, x ≠ y → φ (Equiv.swap x y) = Equiv.swap (f₀ x) (f₀ y) := by
    intro x y hxy
    rcases hf₀_spec x y hxy.symm with ⟨qx, hqx, hswx⟩
    rcases hf₀_spec y x hxy with ⟨qy, hqy, hswy⟩
    rw [Equiv.swap_comm y x, hswx] at hswy
    rcases (swap_eq_swap_iff hqx.symm hqy.symm).mp hswy with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact absurd h1.symm (hf₀_inj.ne hxy.symm)
    · rw [hswx, h2]
  have hf₀_surj : Function.Surjective f₀ := by
    have hswap_inv : ∀ a b : X, a ≠ b → ∃ c d : X, c ≠ d ∧ φ.symm (Equiv.swap a b) = Equiv.swap c d := by
      intro a b hab
      have hs := (isSwap_iff (Equiv.swap a b)).mp ⟨a, b, hab, rfl⟩
      refine (isSwap_iff (φ.symm (Equiv.swap a b))).mpr ⟨?_, ?_, ?_⟩
      · intro h1; exact hs.1 (φ.symm.injective (by simpa using h1))
      · rw [← map_mul, hs.2.1, map_one]
      · intro g
        rcases hs.2.2 (φ g) with h2 | h3
        · left; have := congrArg φ.symm h2
          simpa [map_pow, map_mul, map_inv] using this
        · right; have := congrArg φ.symm h3
          simpa [map_pow, map_mul, map_inv] using this
    intro u
    rcases exists_fresh_point ({u} : Finset X) with ⟨v₁, hv₁⟩
    rcases exists_fresh_point ({u, v₁} : Finset X) with ⟨v₂, hv₂⟩
    simp only [Finset.mem_singleton, Finset.mem_insert, not_or] at hv₁ hv₂
    have huv₁ : u ≠ v₁ := Ne.symm hv₁
    have huv₂ : u ≠ v₂ := Ne.symm hv₂.1
    rcases hswap_inv u v₁ huv₁ with ⟨a₁, b₁, hab₁, hsw₁⟩
    rcases hswap_inv u v₂ huv₂ with ⟨a₂, b₂, hab₂, hsw₂⟩
    have h1_eq : Equiv.swap u v₁ = Equiv.swap (f₀ a₁) (f₀ b₁) := by
      have := congrArg φ hsw₁
      simpa [hφ_swap_f₀ a₁ b₁ hab₁] using this
    have h2_eq : Equiv.swap u v₂ = Equiv.swap (f₀ a₂) (f₀ b₂) := by
      have := congrArg φ hsw₂
      simpa [hφ_swap_f₀ a₂ b₂ hab₂] using this
    have hnc_12 : Equiv.swap a₁ b₁ * Equiv.swap a₂ b₂ ≠ Equiv.swap a₂ b₂ * Equiv.swap a₁ b₁ := by
      rw [← hsw₁, ← hsw₂, ← map_mul, ← map_mul]
      exact fun h => (swap_not_comm_iff huv₁ huv₂).mpr (Or.inl ⟨rfl, Ne.symm hv₂.2⟩) (φ.symm.injective h)
    rcases (swap_eq_swap_iff huv₁ (hf₀_inj.ne hab₁)).mp h1_eq with ⟨ha1, _⟩ | ⟨hb1, _⟩
    · exact ⟨a₁, ha1.symm⟩
    · exact ⟨b₁, hb1.symm⟩
  let f : Equiv.Perm X := Equiv.ofBijective f₀ ⟨hf₀_inj, hf₀_surj⟩
  refine ⟨f, fun σ => ?_⟩
  have hf_swap : ∀ x y : X, φ (Equiv.swap x y) = f * Equiv.swap x y * f⁻¹ := fun x y => by
    by_cases hxy : x = y
    · subst hxy
      have hsw : Equiv.swap x x = (1 : Equiv.Perm X) := Equiv.swap_self x
      rw [hsw, map_one]; simp
    · rw [hφ_swap_f₀ x y hxy, perm_conj_swap]
      rfl
  have h_all : ∀ x : X, (f⁻¹ * φ σ * f) x = σ x := by
    intro x
    rcases exists_fresh_point ({x} : Finset X) with ⟨y, hy⟩
    rcases exists_fresh_point ({x, y} : Finset X) with ⟨z, hz⟩
    simp only [Finset.mem_singleton, Finset.mem_insert, not_or] at hy hz
    have hxy : x ≠ y := Ne.symm hy
    have hxz : x ≠ z := Ne.symm hz.1
    have hyz : y ≠ z := Ne.symm hz.2
    have hconj_eq : ∀ u v : X, u ≠ v →
        Equiv.swap ((f⁻¹ * φ σ * f) u) ((f⁻¹ * φ σ * f) v) = Equiv.swap (σ u) (σ v) := by
      intro u v _
      have h1 : f⁻¹ * φ σ * f * Equiv.swap u v * (f⁻¹ * φ σ * f)⁻¹ = Equiv.swap (σ u) (σ v) := by
        calc f⁻¹ * φ σ * f * Equiv.swap u v * (f⁻¹ * φ σ * f)⁻¹
            = f⁻¹ * (φ σ * (f * Equiv.swap u v * f⁻¹) * (φ σ)⁻¹) * f := by group
          _ = f⁻¹ * φ (σ * Equiv.swap u v * σ⁻¹) * f := by
              rw [← hf_swap, ← map_inv, ← map_mul, ← map_mul]
          _ = f⁻¹ * φ (Equiv.swap (σ u) (σ v)) * f := by rw [perm_conj_swap]
          _ = Equiv.swap (σ u) (σ v) := by rw [hf_swap]; group
      rwa [perm_conj_swap] at h1
    have hy_pair := (swap_eq_swap_iff ((f⁻¹ * φ σ * f).injective.ne hxy) (σ.injective.ne hxy)).mp
      (hconj_eq x y hxy)
    have hz_pair := (swap_eq_swap_iff ((f⁻¹ * φ σ * f).injective.ne hxz) (σ.injective.ne hxz)).mp
      (hconj_eq x z hxz)
    rcases hy_pair with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact h1
    · rcases hz_pair with ⟨h2, _⟩ | ⟨h2, _⟩
      · exact h2
      · exfalso; exact hyz (σ.injective (h1.symm.trans h2))
  ext x
  have h_eval := congrArg (fun t => f t) (h_all (f⁻¹ x))
  have hlhs : f ((f⁻¹ * φ σ * f) (f⁻¹ x)) = (φ σ) x := by
    calc f ((f⁻¹ * φ σ * f) (f⁻¹ x))
        = (f * (f⁻¹ * φ σ * f) * f⁻¹) x := rfl
      _ = (φ σ) x := by group
  rw [hlhs] at h_eval
  exact h_eval

/-- `Sym(X₀) × Sym(W₀)` is complete whenever `X₀, W₀` are infinite of distinct cardinalities. -/
theorem prod_perm_complete {X₀ W₀ : Type} [Infinite X₀] [Infinite W₀]
    (hcard : Cardinal.mk X₀ ≠ Cardinal.mk W₀) :
    IsComplete (Equiv.Perm X₀ × Equiv.Perm W₀) := by
  constructor
  · rintro ⟨z₁, z₂⟩ hz
    ext1
    · exact perm_center_trivial z₁ (fun τ => congrArg Prod.fst (hz (τ, 1)))
    · exact perm_center_trivial z₂ (fun τ => congrArg Prod.snd (hz (1, τ)))
  · intro φ
    let M₁ : Subgroup (Equiv.Perm X₀ × Equiv.Perm W₀) := (Alt3 X₀).prod ⊥
    let M₂ : Subgroup (Equiv.Perm X₀ × Equiv.Perm W₀) := (⊥ : Subgroup (Equiv.Perm X₀)).prod (Alt3 W₀)
    have hM₁_ne : M₁ ≠ ⊥ := by
      intro h
      apply Alt3_ne_bot (X := X₀)
      ext x
      have := Subgroup.ext_iff.mp h (x, 1)
      simp only [M₁, Subgroup.mem_prod, Subgroup.mem_bot, Subgroup.one_mem, and_true,
        Prod.mk_eq_one] at this
      simpa [Subgroup.mem_bot] using this
    have hM₂_ne : M₂ ≠ ⊥ := by
      intro h
      apply Alt3_ne_bot (X := W₀)
      ext w
      have := Subgroup.ext_iff.mp h (1, w)
      simp only [M₂, Subgroup.mem_prod, Subgroup.mem_bot, Subgroup.one_mem, true_and,
        Prod.mk_eq_one] at this
      simpa [Subgroup.mem_bot] using this
    have hmin : ∀ N : Subgroup (Equiv.Perm X₀ × Equiv.Perm W₀), N.Normal → N ≠ ⊥ →
        M₁ ≤ N ∨ M₂ ≤ N := by
      intro N hN_norm hN_ne
      have hex : ∃ p ∈ N, p ≠ (1 : Equiv.Perm X₀ × Equiv.Perm W₀) := by
        by_contra h
        push Not at h
        apply hN_ne
        ext p
        simp only [Subgroup.mem_bot]
        exact ⟨fun hp => h p hp, fun h1 => h1 ▸ N.one_mem⟩
      rcases hex with ⟨⟨a, b⟩, habN, hab1⟩
      by_cases ha : a = 1
      · right
        have hb : b ≠ 1 := fun hb1 => hab1 (Prod.ext ha hb1)
        let N₂ : Subgroup (Equiv.Perm W₀) := N.comap (MonoidHom.inr _ _)
        have hN₂_norm : N₂.Normal := Subgroup.Normal.comap hN_norm (MonoidHom.inr _ _)
        have hN₂_ne : N₂ ≠ ⊥ := by
          intro hbot
          apply hb
          have : b ∈ N₂ := by
            change (1, b) ∈ N
            simpa [ha] using habN
          rwa [hbot, Subgroup.mem_bot] at this
        have hle := Alt3_le_of_normal_ne_bot hN₂_ne
        rintro ⟨x, y⟩ ⟨hx, hy⟩
        have hx1 : x = 1 := Subgroup.mem_bot.mp hx
        rw [hx1]
        exact hle hy
      · left
        have hex_c : ∃ c : Equiv.Perm X₀, a * c * a⁻¹ * c⁻¹ ≠ 1 := by
          by_contra h
          push Not at h
          apply ha
          apply perm_center_trivial a
          intro c
          have hc := h c
          calc a * c = (a * c * a⁻¹ * c⁻¹) * c * a := by group
            _ = 1 * c * a := by rw [hc]
            _ = c * a := by group
        rcases hex_c with ⟨c, hc⟩
        let N₁ : Subgroup (Equiv.Perm X₀) := N.comap (MonoidHom.inl _ _)
        have hN₁_norm : N₁.Normal := Subgroup.Normal.comap hN_norm (MonoidHom.inl _ _)
        have hN₁_ne : N₁ ≠ ⊥ := by
          intro hbot
          apply hc
          have hmem : (a * c * a⁻¹ * c⁻¹, (1 : Equiv.Perm W₀)) ∈ N := by
            have h1 : (c, (1 : Equiv.Perm W₀)) * (a, b)⁻¹ * (c, (1 : Equiv.Perm W₀))⁻¹ ∈ N :=
              hN_norm.conj_mem _ (N.inv_mem habN) (c, 1)
            have h2 : (a, b) * ((c, (1 : Equiv.Perm W₀)) * (a, b)⁻¹ * (c, (1 : Equiv.Perm W₀))⁻¹) ∈ N :=
              N.mul_mem habN h1
            have heq : (a, b) * ((c, (1 : Equiv.Perm W₀)) * (a, b)⁻¹ * (c, (1 : Equiv.Perm W₀))⁻¹) =
                (a * c * a⁻¹ * c⁻¹, 1) := by
              ext <;> simp [mul_assoc]
            rwa [heq] at h2
          have : a * c * a⁻¹ * c⁻¹ ∈ N₁ := hmem
          rwa [hbot, Subgroup.mem_bot] at this
        have hle := Alt3_le_of_normal_ne_bot hN₁_ne
        rintro ⟨x, y⟩ ⟨hx, hy⟩
        have hy1 : y = 1 := Subgroup.mem_bot.mp hy
        rw [hy1]
        exact hle hx
    have hM₁_card : Cardinal.mk M₁ = Cardinal.mk X₀ := by
      have e₁ : M₁ ≃ Alt3 X₀ :=
        { toFun := fun p => ⟨p.1.1, p.2.1⟩
          invFun := fun p => ⟨(p.1, 1), p.2, Subgroup.one_mem _⟩
          left_inv := fun p => Subtype.ext (Prod.ext rfl (Subgroup.mem_bot.mp p.2.2).symm)
          right_inv := fun p => rfl }
      rw [Cardinal.mk_congr e₁, mk_Alt3]
    have hM₂_card : Cardinal.mk M₂ = Cardinal.mk W₀ := by
      have e₂ : M₂ ≃ Alt3 W₀ :=
        { toFun := fun p => ⟨p.1.2, p.2.2⟩
          invFun := fun p => ⟨(1, p.1), Subgroup.one_mem _, p.2⟩
          left_inv := fun p => Subtype.ext (Prod.ext (Subgroup.mem_bot.mp p.2.1).symm rfl)
          right_inv := fun p => rfl }
      rw [Cardinal.mk_congr e₂, mk_Alt3]
    have hmap_le : ∀ (ψ : (Equiv.Perm X₀ × Equiv.Perm W₀) ≃* (Equiv.Perm X₀ × Equiv.Perm W₀)),
        M₁ ≤ M₁.map ψ.toMonoidHom ∨ M₂ ≤ M₁.map ψ.toMonoidHom := fun ψ => by
      apply hmin
      · exact Subgroup.Normal.map inferInstance ψ.toMonoidHom ψ.surjective
      · intro hbot
        apply hM₁_ne
        ext x
        simp only [Subgroup.mem_bot]
        constructor
        · intro hx
          have := Subgroup.mem_map_of_mem ψ.toMonoidHom hx
          rw [hbot, Subgroup.mem_bot] at this
          exact ψ.injective (by simpa using this)
        · rintro rfl; exact M₁.one_mem
    have hmap2_le : ∀ (ψ : (Equiv.Perm X₀ × Equiv.Perm W₀) ≃* (Equiv.Perm X₀ × Equiv.Perm W₀)),
        M₁ ≤ M₂.map ψ.toMonoidHom ∨ M₂ ≤ M₂.map ψ.toMonoidHom := fun ψ => by
      apply hmin
      · exact Subgroup.Normal.map inferInstance ψ.toMonoidHom ψ.surjective
      · intro hbot
        apply hM₂_ne
        ext x
        simp only [Subgroup.mem_bot]
        constructor
        · intro hx
          have := Subgroup.mem_map_of_mem ψ.toMonoidHom hx
          rw [hbot, Subgroup.mem_bot] at this
          exact ψ.injective (by simpa using this)
        · rintro rfl; exact M₂.one_mem
    have hdisj_M : ∀ x, x ∈ M₁ → x ∈ M₂ → x = 1 := fun ⟨a, b⟩ h1 h2 =>
      Prod.ext (Subgroup.mem_bot.mp h2.1) (Subgroup.mem_bot.mp h1.2)
    have h_pres_1 : ∀ (ψ : (Equiv.Perm X₀ × Equiv.Perm W₀) ≃* (Equiv.Perm X₀ × Equiv.Perm W₀)),
        M₁ ≤ M₁.map ψ.toMonoidHom := fun ψ => by
      rcases hmap_le ψ with h1 | h1
      · exact h1
      · exfalso
        rcases hmap2_le ψ with h2 | h2
        · have hc1 : Cardinal.mk M₂ ≤ Cardinal.mk (M₁.map ψ.toMonoidHom) :=
            Cardinal.mk_le_mk_of_subset h1
          have hc2 : Cardinal.mk M₁ ≤ Cardinal.mk (M₂.map ψ.toMonoidHom) :=
            Cardinal.mk_le_mk_of_subset h2
          have hm1 : Cardinal.mk (M₁.map ψ.toMonoidHom) = Cardinal.mk M₁ :=
            (Cardinal.mk_congr (Equiv.Set.image ψ M₁ ψ.injective)).symm
          have hm2 : Cardinal.mk (M₂.map ψ.toMonoidHom) = Cardinal.mk M₂ :=
            (Cardinal.mk_congr (Equiv.Set.image ψ M₂ ψ.injective)).symm
          rw [hm1, hM₂_card, hM₁_card] at hc1
          rw [hm2, hM₁_card, hM₂_card] at hc2
          exact hcard (le_antisymm hc2 hc1)
        · apply hM₂_ne
          rw [eq_bot_iff]
          intro x hx
          rcases h1 hx with ⟨a, ha, rfl⟩
          rcases h2 hx with ⟨b, hb, hab⟩
          have heq : a = b := ψ.injective hab.symm
          subst heq
          rw [hdisj_M a ha hb, map_one, Subgroup.mem_bot]
    have h_pres_2 : ∀ (ψ : (Equiv.Perm X₀ × Equiv.Perm W₀) ≃* (Equiv.Perm X₀ × Equiv.Perm W₀)),
        M₂ ≤ M₂.map ψ.toMonoidHom := fun ψ => by
      rcases hmap2_le ψ with h2 | h2
      · exfalso
        have h1 := h_pres_1 ψ
        apply hM₁_ne
        rw [eq_bot_iff]
        intro x hx
        rcases h1 hx with ⟨a, ha, rfl⟩
        rcases h2 hx with ⟨b, hb, hab⟩
        have heq : a = b := ψ.injective hab.symm
        subst heq
        rw [hdisj_M a ha hb, map_one, Subgroup.mem_bot]
      · exact h2
    have hφ_M₁ : M₁.map φ.toMonoidHom = M₁ := by
      apply le_antisymm
      · rintro y ⟨x, hx, rfl⟩
        have hle := h_pres_1 φ.symm hx
        rw [Subgroup.mem_map] at hle
        rcases hle with ⟨z, hz, hzx⟩
        have hfz : φ x = z := by simpa using congrArg φ hzx.symm
        change φ x ∈ M₁
        rwa [hfz]
      · exact h_pres_1 φ
    have hφ_M₂ : M₂.map φ.toMonoidHom = M₂ := by
      apply le_antisymm
      · rintro y ⟨x, hx, rfl⟩
        have hle := h_pres_2 φ.symm hx
        rw [Subgroup.mem_map] at hle
        rcases hle with ⟨z, hz, hzx⟩
        have hfz : φ x = z := by simpa using congrArg φ hzx.symm
        change φ x ∈ M₂
        rwa [hfz]
      · exact h_pres_2 φ
    have hφ_inl : ∀ x : Equiv.Perm X₀, (φ (x, 1)).2 = 1 := fun x => by
      apply centralizer_Alt3_eq_bot
      intro c hc
      have hcM : (1, c) ∈ M₂ := ⟨Subgroup.one_mem _, hc⟩
      have hc_pre : (1, c) ∈ M₂.map φ.toMonoidHom := hφ_M₂.symm ▸ hcM
      rcases hc_pre with ⟨⟨u, v⟩, huv, hφuv⟩
      have hu : u = 1 := Subgroup.mem_bot.mp huv.1
      subst hu
      have hcomm : (x, (1 : Equiv.Perm W₀)) * (1, v) = (1, v) * (x, 1) := by ext <;> simp
      have hmul1 : (φ ((x, (1 : Equiv.Perm W₀)) * (1, v))).2 = (φ (x, 1)).2 * c := by
        rw [map_mul]; change (φ (x, 1)).2 * (φ.toMonoidHom (1, v)).2 = _; rw [hφuv]
      have hmul2 : (φ ((1, v) * (x, (1 : Equiv.Perm W₀)))).2 = c * (φ (x, 1)).2 := by
        rw [map_mul]; change (φ.toMonoidHom (1, v)).2 * (φ (x, 1)).2 = _; rw [hφuv]
      rw [← hmul1, ← hmul2, hcomm]
    have hφ_inr : ∀ w : Equiv.Perm W₀, (φ (1, w)).1 = 1 := fun w => by
      apply centralizer_Alt3_eq_bot
      intro c hc
      have hcM : (c, 1) ∈ M₁ := ⟨hc, Subgroup.one_mem _⟩
      have hc_pre : (c, 1) ∈ M₁.map φ.toMonoidHom := hφ_M₁.symm ▸ hcM
      rcases hc_pre with ⟨⟨u, v⟩, huv, hφuv⟩
      have hv : v = 1 := Subgroup.mem_bot.mp huv.2
      subst hv
      have hcomm : ((1 : Equiv.Perm X₀), w) * (u, 1) = (u, 1) * (1, w) := by ext <;> simp
      have hmul1 : (φ (((1 : Equiv.Perm X₀), w) * (u, 1))).1 = (φ (1, w)).1 * c := by
        rw [map_mul]; change (φ (1, w)).1 * (φ.toMonoidHom (u, 1)).1 = _; rw [hφuv]
      have hmul2 : (φ ((u, 1) * ((1 : Equiv.Perm X₀), w))).1 = c * (φ (1, w)).1 := by
        rw [map_mul]; change (φ.toMonoidHom (u, 1)).1 * (φ (1, w)).1 = _; rw [hφuv]
      rw [← hmul1, ← hmul2, hcomm]
    have hφ_symm_inl : ∀ x : Equiv.Perm X₀, (φ.symm (x, 1)).2 = 1 := fun x => by
      have hφ_M₂' : M₂.map φ.symm.toMonoidHom = M₂ := by
        apply le_antisymm
        · rintro y ⟨z, hz, rfl⟩
          have hle := h_pres_2 φ hz
          rw [Subgroup.mem_map] at hle
          rcases hle with ⟨w, hw, hwz⟩
          have hfw : φ.symm z = w := by simpa using congrArg φ.symm hwz.symm
          change φ.symm z ∈ M₂
          rwa [hfw]
        · exact h_pres_2 φ.symm
      apply centralizer_Alt3_eq_bot
      intro c hc
      have hcM : (1, c) ∈ M₂ := ⟨Subgroup.one_mem _, hc⟩
      have hc_pre : (1, c) ∈ M₂.map φ.symm.toMonoidHom := hφ_M₂'.symm ▸ hcM
      rcases hc_pre with ⟨⟨u, v⟩, huv, hφuv⟩
      have hu : u = 1 := Subgroup.mem_bot.mp huv.1
      subst hu
      have hcomm : (x, (1 : Equiv.Perm W₀)) * (1, v) = (1, v) * (x, 1) := by ext <;> simp
      have hmul1 : (φ.symm ((x, (1 : Equiv.Perm W₀)) * (1, v))).2 = (φ.symm (x, 1)).2 * c := by
        rw [map_mul]; change (φ.symm (x, 1)).2 * (φ.symm.toMonoidHom (1, v)).2 = _; rw [hφuv]
      have hmul2 : (φ.symm ((1, v) * (x, (1 : Equiv.Perm W₀)))).2 = c * (φ.symm (x, 1)).2 := by
        rw [map_mul]; change (φ.symm.toMonoidHom (1, v)).2 * (φ.symm (x, 1)).2 = _; rw [hφuv]
      rw [← hmul1, ← hmul2, hcomm]
    have hφ_symm_inr : ∀ w : Equiv.Perm W₀, (φ.symm (1, w)).1 = 1 := fun w => by
      have hφ_M₁' : M₁.map φ.symm.toMonoidHom = M₁ := by
        apply le_antisymm
        · rintro y ⟨z, hz, rfl⟩
          have hle := h_pres_1 φ hz
          rw [Subgroup.mem_map] at hle
          rcases hle with ⟨w, hw, hwz⟩
          have hfw : φ.symm z = w := by simpa using congrArg φ.symm hwz.symm
          change φ.symm z ∈ M₁
          rwa [hfw]
        · exact h_pres_1 φ.symm
      apply centralizer_Alt3_eq_bot
      intro c hc
      have hcM : (c, 1) ∈ M₁ := ⟨hc, Subgroup.one_mem _⟩
      have hc_pre : (c, 1) ∈ M₁.map φ.symm.toMonoidHom := hφ_M₁'.symm ▸ hcM
      rcases hc_pre with ⟨⟨u, v⟩, huv, hφuv⟩
      have hv : v = 1 := Subgroup.mem_bot.mp huv.2
      subst hv
      have hcomm : ((1 : Equiv.Perm X₀), w) * (u, 1) = (u, 1) * (1, w) := by ext <;> simp
      have hmul1 : (φ.symm (((1 : Equiv.Perm X₀), w) * (u, 1))).1 = (φ.symm (1, w)).1 * c := by
        rw [map_mul]; change (φ.symm (1, w)).1 * (φ.symm.toMonoidHom (u, 1)).1 = _; rw [hφuv]
      have hmul2 : (φ.symm ((u, 1) * ((1 : Equiv.Perm X₀), w))).1 = c * (φ.symm (1, w)).1 := by
        rw [map_mul]; change (φ.symm.toMonoidHom (u, 1)).1 * (φ.symm (1, w)).1 = _; rw [hφuv]
      rw [← hmul1, ← hmul2, hcomm]
    let φ₁ : Equiv.Perm X₀ ≃* Equiv.Perm X₀ :=
      { toFun := fun x => (φ (x, 1)).1
        invFun := fun x => (φ.symm (x, 1)).1
        left_inv := fun x => by
          have hx : φ (x, 1) = ((φ (x, 1)).1, 1) := Prod.ext rfl (hφ_inl x)
          have := congrArg (fun p => (φ.symm p).1) hx
          simpa using this.symm
        right_inv := fun x => by
          have hx : φ.symm (x, 1) = ((φ.symm (x, 1)).1, 1) := Prod.ext rfl (hφ_symm_inl x)
          have := congrArg (fun p => (φ p).1) hx
          simpa using this.symm
        map_mul' := fun x y => by
          have hmul : ((x * y, (1 : Equiv.Perm W₀)) : Equiv.Perm X₀ × Equiv.Perm W₀) =
              (x, 1) * (y, 1) := by ext <;> simp
          rw [hmul, map_mul]
          rfl }
    let φ₂ : Equiv.Perm W₀ ≃* Equiv.Perm W₀ :=
      { toFun := fun w => (φ (1, w)).2
        invFun := fun w => (φ.symm (1, w)).2
        left_inv := fun w => by
          have hw : φ (1, w) = (1, (φ (1, w)).2) := Prod.ext (hφ_inr w) rfl
          have := congrArg (fun p => (φ.symm p).2) hw
          simpa using this.symm
        right_inv := fun w => by
          have hw : φ.symm (1, w) = (1, (φ.symm (1, w)).2) := Prod.ext (hφ_symm_inr w) rfl
          have := congrArg (fun p => (φ p).2) hw
          simpa using this.symm
        map_mul' := fun w₁ w₂ => by
          have hmul : (((1 : Equiv.Perm X₀), w₁ * w₂) : Equiv.Perm X₀ × Equiv.Perm W₀) =
              (1, w₁) * (1, w₂) := by ext <;> simp
          rw [hmul, map_mul]
          rfl }
    rcases perm_aut_inner φ₁ with ⟨f₁, hf₁⟩
    rcases perm_aut_inner φ₂ with ⟨f₂, hf₂⟩
    refine ⟨(f₁, f₂), fun ⟨a, b⟩ => ?_⟩
    have hab : ((a, b) : Equiv.Perm X₀ × Equiv.Perm W₀) = (a, 1) * (1, b) := by
      ext <;> simp
    rw [hab, map_mul]
    have ha1 : φ (a, 1) = (f₁ * a * f₁⁻¹, 1) := Prod.ext (hf₁ a) (hφ_inl a)
    have hb1 : φ (1, b) = (1, f₂ * b * f₂⁻¹) := Prod.ext (hφ_inr b) (hf₂ b)
    rw [ha1, hb1]
    ext <;> simp

end Section3_InfinitePerm

section Section3d_StrongBoundedness

/-- Bergman's strong boundedness property (uncountable cofinality for group filtrations). -/
def HasStrongBoundedness (Γ : Type) [Group Γ] : Prop :=
  ∀ U : ℕ → Set Γ,
    (1 : Γ) ∈ U 0 →
    (∀ n g, g ∈ U n → g⁻¹ ∈ U n) →
    (∀ n g h, g ∈ U n → h ∈ U n → g * h ∈ U (n + 1)) →
    (∀ g : Γ, ∃ n, g ∈ U n) →
    ∃ N : ℕ, ∀ g : Γ, g ∈ U N

private theorem filt_mono {Γ : Type} [Group Γ] (U : ℕ → Set Γ)
    (h1 : (1 : Γ) ∈ U 0) (hmul : ∀ n g h, g ∈ U n → h ∈ U n → g * h ∈ U (n + 1))
    {m n : ℕ} (hmn : m ≤ n) : U m ⊆ U n := by
  have h1_all : ∀ k, (1 : Γ) ∈ U k := fun k => by
    induction k with
    | zero => exact h1
    | succ k ih => simpa using hmul k 1 1 ih ih
  induction hmn with
  | refl => exact Set.Subset.rfl
  | @step k _ ih =>
    intro g hg
    simpa using hmul k g 1 (ih hg) (h1_all k)

private theorem filt_mul_four {Γ : Type} [Group Γ] (U : ℕ → Set Γ)
    (hmul : ∀ n g h, g ∈ U n → h ∈ U n → g * h ∈ U (n + 1))
    {n : ℕ} {a b c d : Γ} (ha : a ∈ U n) (hb : b ∈ U n) (hc : c ∈ U n) (hd : d ∈ U n) :
    a * b * c * d ∈ U (n + 2) := by
  rw [mul_assoc]
  exact hmul (n + 1) (a * b) (c * d) (hmul n a b ha hb) (hmul n c d hc hd)

theorem prod_strong_boundedness {Γ₁ Γ₂ : Type} [Group Γ₁] [Group Γ₂]
    (h₁ : HasStrongBoundedness Γ₁) (h₂ : HasStrongBoundedness Γ₂) :
    HasStrongBoundedness (Γ₁ × Γ₂) := by
  intro U hU0 hUinv hUmul hUcov
  have hL := h₁ (fun n => { x : Γ₁ | (x, (1 : Γ₂)) ∈ U n })
    hU0 (fun n x hx => by simpa using hUinv n (x, 1) hx)
    (fun n x y hx hy => by simpa using hUmul n (x, 1) (y, 1) hx hy)
    (fun x => hUcov (x, 1))
  have hR := h₂ (fun n => { y : Γ₂ | ((1 : Γ₁), y) ∈ U n })
    hU0 (fun n y hy => by simpa using hUinv n (1, y) hy)
    (fun n y₁ y₂ hy₁ hy₂ => by simpa using hUmul n (1, y₁) (1, y₂) hy₁ hy₂)
    (fun y => hUcov (1, y))
  rcases hL with ⟨N₁, hN₁⟩
  rcases hR with ⟨N₂, hN₂⟩
  refine ⟨max N₁ N₂ + 1, fun ⟨x, y⟩ => ?_⟩
  have hx : (x, (1 : Γ₂)) ∈ U (max N₁ N₂) :=
    filt_mono U hU0 hUmul (le_max_left N₁ N₂) (hN₁ x)
  have hy : ((1 : Γ₁), y) ∈ U (max N₁ N₂) :=
    filt_mono U hU0 hUmul (le_max_right N₁ N₂) (hN₂ y)
  simpa using hUmul (max N₁ N₂) (x, 1) (1, y) hx hy

/-- Bergman's theorem: `Sym(X)` has strong boundedness for every infinite set `X`. -/
theorem perm_strong_boundedness {X : Type} [Infinite X] :
    HasStrongBoundedness (Equiv.Perm X) := by
  intro U hU0 hUinv hUmul hUcov
  have hcard_nat : Cardinal.mk (ℕ × X) = Cardinal.mk X := by
    rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_nat]
    exact Cardinal.aleph0_mul_eq (Cardinal.aleph0_le_mk X)
  rcases (Cardinal.eq.mp hcard_nat) with ⟨e⟩
  have hmoiety : ∃ k m : ℕ, ∀ h : Equiv.Perm X, ∃ u ∈ U m, ∀ x : X, u (e (k, x)) = e (k, h x) := by
    by_contra hno
    push Not at hno
    have hfail : ∀ k : ℕ, ∃ h : Equiv.Perm X, ∀ u ∈ U k, ∃ x : X, u (e (k, x)) ≠ e (k, h x) :=
      fun k => hno k k
    let hs : ℕ → Equiv.Perm X := fun k => Classical.choose (hfail k)
    have hs_spec : ∀ k u, u ∈ U k → ∃ x : X, u (e (k, x)) ≠ e (k, hs k x) :=
      fun k u hu => Classical.choose_spec (hfail k) u hu
    let HPerm : Equiv.Perm (ℕ × X) :=
      { toFun := fun ⟨k, x⟩ => (k, hs k x)
        invFun := fun ⟨k, x⟩ => (k, (hs k).symm x)
        left_inv := fun ⟨k, x⟩ => by simp
        right_inv := fun ⟨k, x⟩ => by simp }
    let H : Equiv.Perm X := e.symm.trans (HPerm.trans e)
    rcases hUcov H with ⟨k, hk⟩
    rcases hs_spec k H hk with ⟨x, hx⟩
    apply hx
    simp [H, HPerm]
  rcases hmoiety with ⟨k, m, hm_spec⟩
  have hcard_3 : Cardinal.mk (Fin 3 × X) = Cardinal.mk X := by
    rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_fintype,
      Fintype.card_fin]
    apply le_antisymm
    · calc (3 : Cardinal) * Cardinal.mk X
          ≤ Cardinal.aleph0 * Cardinal.mk X :=
            mul_le_mul_of_nonneg_right (Cardinal.natCast_lt_aleph0 (n := 3)).le (zero_le)
        _ = Cardinal.mk X := Cardinal.aleph0_mul_eq (Cardinal.aleph0_le_mk X)
    · have h1 : (1 : Cardinal) ≤ 3 := by norm_num
      simpa using mul_le_mul_of_nonneg_right h1 (zero_le : 0 ≤ Cardinal.mk X)
  rcases (Cardinal.eq.mp hcard_3) with ⟨d⟩
  let emb : X ↪ X := ⟨fun x => e (k, x), fun x y h => congrArg Prod.snd (e.injective h)⟩
  let ι : Fin 3 → (X ↪ X) := fun r =>
    { toFun := fun x => emb (d (r, x))
      inj' := fun x₁ x₂ h => by
        have h1 := emb.injective h
        exact congrArg Prod.snd (d.injective h1) }
  have hι_disj : ∀ r₁ r₂ : Fin 3, r₁ ≠ r₂ → ∀ x₁ x₂, ι r₁ x₁ ≠ ι r₂ x₂ := by
    intro r₁ r₂ hr x₁ x₂ heq
    have h1 := emb.injective heq
    exact hr (congrArg Prod.fst (d.injective h1))
  let swapCop : Fin 3 → Fin 3 → Equiv.Perm X := fun r₁ r₂ =>
    let p : Equiv.Perm (Fin 3 × X) := (Equiv.swap r₁ r₂).prodCongr (Equiv.refl X)
    let p' : Equiv.Perm X := d.symm.trans (p.trans d)
    Equiv.Perm.viaEmbeddingHom emb p'
  let s₁ := swapCop 0 1
  let s₂ := swapCop 0 2
  have hs₁_0 : ∀ x : X, s₁ (ι 0 x) = ι 1 x := fun x => by
    change (Equiv.Perm.viaEmbeddingHom emb _) (emb (d (0, x))) = emb (d (1, x))
    rw [Equiv.Perm.viaEmbeddingHom_apply, Equiv.Perm.viaEmbedding_apply]
    simp [Equiv.prodCongr_apply]
  have hs₁_1 : ∀ x : X, s₁ (ι 1 x) = ι 0 x := fun x => by
    change (Equiv.Perm.viaEmbeddingHom emb _) (emb (d (1, x))) = emb (d (0, x))
    rw [Equiv.Perm.viaEmbeddingHom_apply, Equiv.Perm.viaEmbedding_apply]
    simp [Equiv.prodCongr_apply]
  have hs₁_2 : ∀ x : X, s₁ (ι 2 x) = ι 2 x := fun x => by
    change (Equiv.Perm.viaEmbeddingHom emb _) (emb (d (2, x))) = emb (d (2, x))
    rw [Equiv.Perm.viaEmbeddingHom_apply, Equiv.Perm.viaEmbedding_apply]
    have h02 : (0 : Fin 3) ≠ 2 := by decide
    have h12 : (1 : Fin 3) ≠ 2 := by decide
    simp [Equiv.prodCongr_apply, Equiv.swap_apply_of_ne_of_ne h02.symm h12.symm]
  have hs₁_out : ∀ z, (∀ x, z ≠ e (k, x)) → s₁ z = z := fun z hz => by
    change (Equiv.Perm.viaEmbeddingHom emb _) z = z
    rw [Equiv.Perm.viaEmbeddingHom_apply]
    apply Equiv.Perm.viaEmbedding_apply_of_notMem
    rintro ⟨x, hx⟩
    exact hz x hx.symm
  have hs₂_0 : ∀ x : X, s₂ (ι 0 x) = ι 2 x := fun x => by
    change (Equiv.Perm.viaEmbeddingHom emb _) (emb (d (0, x))) = emb (d (2, x))
    rw [Equiv.Perm.viaEmbeddingHom_apply, Equiv.Perm.viaEmbedding_apply]
    simp [Equiv.prodCongr_apply]
  have hs₂_2 : ∀ x : X, s₂ (ι 2 x) = ι 0 x := fun x => by
    change (Equiv.Perm.viaEmbeddingHom emb _) (emb (d (2, x))) = emb (d (0, x))
    rw [Equiv.Perm.viaEmbeddingHom_apply, Equiv.Perm.viaEmbedding_apply]
    simp [Equiv.prodCongr_apply]
  have hs₂_1 : ∀ x : X, s₂ (ι 1 x) = ι 1 x := fun x => by
    change (Equiv.Perm.viaEmbeddingHom emb _) (emb (d (1, x))) = emb (d (1, x))
    rw [Equiv.Perm.viaEmbeddingHom_apply, Equiv.Perm.viaEmbedding_apply]
    have h01 : (0 : Fin 3) ≠ 1 := by decide
    have h21 : (2 : Fin 3) ≠ 1 := by decide
    simp [Equiv.prodCongr_apply, Equiv.swap_apply_of_ne_of_ne h01.symm h21.symm]
  have hs₂_out : ∀ z, (∀ x, z ≠ e (k, x)) → s₂ z = z := fun z hz => by
    change (Equiv.Perm.viaEmbeddingHom emb _) z = z
    rw [Equiv.Perm.viaEmbeddingHom_apply]
    apply Equiv.Perm.viaEmbedding_apply_of_notMem
    rintro ⟨x, hx⟩
    exact hz x hx.symm
  have hs₁_inv : s₁⁻¹ = s₁ := by
    apply inv_eq_of_mul_eq_one_right
    ext z
    rw [Equiv.Perm.mul_apply, Equiv.Perm.one_apply]
    by_cases hz : ∃ r x, z = ι r x
    · rcases hz with ⟨r, x, rfl⟩
      fin_cases r <;> simp [hs₁_0, hs₁_1, hs₁_2]
    · push Not at hz
      have hnot : ∀ x, z ≠ e (k, x) := fun x h => by
        have := d.apply_symm_apply x
        rcases hq : d.symm x with ⟨r, y⟩
        rw [hq] at this
        exact hz r y (by rw [h, ← this]; rfl)
      rw [hs₁_out z hnot, hs₁_out z hnot]
  have hs₂_inv : s₂⁻¹ = s₂ := by
    apply inv_eq_of_mul_eq_one_right
    ext z
    rw [Equiv.Perm.mul_apply, Equiv.Perm.one_apply]
    by_cases hz : ∃ r x, z = ι r x
    · rcases hz with ⟨r, x, rfl⟩
      fin_cases r <;> simp [hs₂_0, hs₂_1, hs₂_2]
    · push Not at hz
      have hnot : ∀ x, z ≠ e (k, x) := fun x h => by
        have := d.apply_symm_apply x
        rcases hq : d.symm x with ⟨r, y⟩
        rw [hq] at this
        exact hz r y (by rw [h, ← this]; rfl)
      rw [hs₂_out z hnot, hs₂_out z hnot]
  have perm_inv_of : ∀ (p : Equiv.Perm X) (u v : X), p u = v → p⁻¹ v = u := fun p u v h => by
    rw [← h, Equiv.Perm.inv_def]; exact p.symm_apply_apply u
  have perm_apply_inv : ∀ (p : Equiv.Perm X) (z : X), p (p⁻¹ z) = z := fun p z => by
    rw [Equiv.Perm.inv_def]; exact p.apply_symm_apply z
  rcases hUcov s₁ with ⟨n₁, hn₁⟩
  rcases hUcov s₂ with ⟨n₂, hn₂⟩
  let r₀ := max m (max n₁ n₂)
  have hcomm_loc : ∀ a b : Equiv.Perm X,
      Equiv.Perm.viaEmbeddingHom (ι 0) (a * b * a⁻¹ * b⁻¹) ∈ U (r₀ + 4) := by
    intro a b
    let d₀ : X ↪ X :=
      { toFun := fun x => d (0, x)
        inj' := fun x₁ x₂ h => congrArg Prod.snd (d.injective h) }
    let ha : Equiv.Perm X := Equiv.Perm.viaEmbeddingHom d₀ a
    let hb : Equiv.Perm X := Equiv.Perm.viaEmbeddingHom d₀ b
    rcases hm_spec ha with ⟨ua, hua, hua_spec⟩
    rcases hm_spec hb with ⟨ub, hub, hub_spec⟩
    have hua_r : ua ∈ U r₀ := filt_mono U hU0 hUmul (le_max_left m _) hua
    have hub_r : ub ∈ U r₀ := filt_mono U hU0 hUmul (le_max_left m _) hub
    have hs₁_r : s₁ ∈ U r₀ :=
      filt_mono U hU0 hUmul (le_trans (le_max_left n₁ n₂) (le_max_right m _)) hn₁
    have hs₂_r : s₂ ∈ U r₀ :=
      filt_mono U hU0 hUmul (le_trans (le_max_right n₁ n₂) (le_max_right m _)) hn₂
    let wa := ua * s₁ * ua⁻¹ * s₁⁻¹
    let vb := ub * s₂ * ub⁻¹ * s₂⁻¹
    have hwa_mem : wa ∈ U (r₀ + 2) :=
      filt_mul_four U hUmul hua_r hs₁_r (hUinv r₀ ua hua_r) (hUinv r₀ s₁ hs₁_r)
    have hvb_mem : vb ∈ U (r₀ + 2) :=
      filt_mul_four U hUmul hub_r hs₂_r (hUinv r₀ ub hub_r) (hUinv r₀ s₂ hs₂_r)
    have hcomm_mem : wa * vb * wa⁻¹ * vb⁻¹ ∈ U (r₀ + 4) :=
      filt_mul_four U hUmul hwa_mem hvb_mem
        (hUinv (r₀ + 2) wa hwa_mem) (hUinv (r₀ + 2) vb hvb_mem)
    have hua_0 : ∀ x, ua (ι 0 x) = ι 0 (a x) := fun x => by
      change ua (e (k, d (0, x))) = e (k, d (0, a x))
      rw [hua_spec (d (0, x))]
      congr 2
      change (Equiv.Perm.viaEmbeddingHom d₀ a) (d₀ x) = d₀ (a x)
      rw [Equiv.Perm.viaEmbeddingHom_apply, Equiv.Perm.viaEmbedding_apply]
    have hua_1 : ∀ x, ua (ι 1 x) = ι 1 x := fun x => by
      change ua (e (k, d (1, x))) = e (k, d (1, x))
      rw [hua_spec (d (1, x))]
      congr 2
      change (Equiv.Perm.viaEmbeddingHom d₀ a) (d (1, x)) = d (1, x)
      rw [Equiv.Perm.viaEmbeddingHom_apply]
      apply Equiv.Perm.viaEmbedding_apply_of_notMem
      rintro ⟨y, hy⟩
      have := congrArg Prod.fst (d.injective hy)
      simp at this
    have hua_2 : ∀ x, ua (ι 2 x) = ι 2 x := fun x => by
      change ua (e (k, d (2, x))) = e (k, d (2, x))
      rw [hua_spec (d (2, x))]
      congr 2
      change (Equiv.Perm.viaEmbeddingHom d₀ a) (d (2, x)) = d (2, x)
      rw [Equiv.Perm.viaEmbeddingHom_apply]
      apply Equiv.Perm.viaEmbedding_apply_of_notMem
      rintro ⟨y, hy⟩
      have := congrArg Prod.fst (d.injective hy)
      simp at this
    have hub_0 : ∀ x, ub (ι 0 x) = ι 0 (b x) := fun x => by
      change ub (e (k, d (0, x))) = e (k, d (0, b x))
      rw [hub_spec (d (0, x))]
      congr 2
      change (Equiv.Perm.viaEmbeddingHom d₀ b) (d₀ x) = d₀ (b x)
      rw [Equiv.Perm.viaEmbeddingHom_apply, Equiv.Perm.viaEmbedding_apply]
    have hub_1 : ∀ x, ub (ι 1 x) = ι 1 x := fun x => by
      change ub (e (k, d (1, x))) = e (k, d (1, x))
      rw [hub_spec (d (1, x))]
      congr 2
      change (Equiv.Perm.viaEmbeddingHom d₀ b) (d (1, x)) = d (1, x)
      rw [Equiv.Perm.viaEmbeddingHom_apply]
      apply Equiv.Perm.viaEmbedding_apply_of_notMem
      rintro ⟨y, hy⟩
      have := congrArg Prod.fst (d.injective hy)
      simp at this
    have hub_2 : ∀ x, ub (ι 2 x) = ι 2 x := fun x => by
      change ub (e (k, d (2, x))) = e (k, d (2, x))
      rw [hub_spec (d (2, x))]
      congr 2
      change (Equiv.Perm.viaEmbeddingHom d₀ b) (d (2, x)) = d (2, x)
      rw [Equiv.Perm.viaEmbeddingHom_apply]
      apply Equiv.Perm.viaEmbedding_apply_of_notMem
      rintro ⟨y, hy⟩
      have := congrArg Prod.fst (d.injective hy)
      simp at this
    have hwa_0 : ∀ x, wa (ι 0 x) = ι 0 (a x) := fun x => by
      simp only [wa, hs₁_inv, Equiv.Perm.mul_apply, hs₁_0]
      rw [perm_inv_of ua _ _ (hua_1 x), hs₁_1, hua_0]
    have hwa_1 : ∀ x, wa (ι 1 x) = ι 1 (a⁻¹ x) := fun x => by
      simp only [wa, hs₁_inv, Equiv.Perm.mul_apply, hs₁_1]
      have h0 : ua (ι 0 (a⁻¹ x)) = ι 0 x := by
        rw [hua_0, perm_apply_inv a x]
      rw [perm_inv_of ua _ _ h0, hs₁_0, hua_1]
    have hs₁_fix_out : ∀ z, (∀ x, z ≠ ι 0 x) → (∀ x, z ≠ ι 1 x) → s₁ z = z := fun z hz0 hz1 => by
      by_cases hzk : ∃ y, z = e (k, y)
      · rcases hzk with ⟨y, rfl⟩
        rcases hdy : d.symm y with ⟨r, x⟩
        have hy : y = d (r, x) := by
          have := d.apply_symm_apply y
          rw [hdy] at this
          exact this.symm
        rw [hy]
        fin_cases r
        · exact absurd (congrArg (fun t => e (k, t)) hy) (hz0 x)
        · exact absurd (congrArg (fun t => e (k, t)) hy) (hz1 x)
        · exact hs₁_2 x
      · push Not at hzk
        exact hs₁_out z hzk
    have hwa_out : ∀ z, (∀ x, z ≠ ι 0 x) → (∀ x, z ≠ ι 1 x) → wa z = z := fun z hz0 hz1 => by
      have hsz : s₁ z = z := hs₁_fix_out z hz0 hz1
      have huaz0 : ∀ x, ua⁻¹ z ≠ ι 0 x := fun x h => by
        have hz_eq := congrArg ua h
        rw [perm_apply_inv ua z, hua_0] at hz_eq
        exact hz0 (a x) hz_eq
      have huaz1 : ∀ x, ua⁻¹ z ≠ ι 1 x := fun x h => by
        have hz_eq := congrArg ua h
        rw [perm_apply_inv ua z, hua_1] at hz_eq
        exact hz1 x hz_eq
      have hs_uaz : s₁ (ua⁻¹ z) = ua⁻¹ z := hs₁_fix_out (ua⁻¹ z) huaz0 huaz1
      simp only [wa, hs₁_inv, Equiv.Perm.mul_apply, hsz, hs_uaz, perm_apply_inv]
    have hvb_0 : ∀ x, vb (ι 0 x) = ι 0 (b x) := fun x => by
      simp only [vb, hs₂_inv, Equiv.Perm.mul_apply, hs₂_0]
      rw [perm_inv_of ub _ _ (hub_2 x), hs₂_2, hub_0]
    have hvb_2 : ∀ x, vb (ι 2 x) = ι 2 (b⁻¹ x) := fun x => by
      simp only [vb, hs₂_inv, Equiv.Perm.mul_apply, hs₂_2]
      have h0 : ub (ι 0 (b⁻¹ x)) = ι 0 x := by
        rw [hub_0, perm_apply_inv b x]
      rw [perm_inv_of ub _ _ h0, hs₂_0, hub_2]
    have hs₂_fix_out : ∀ z, (∀ x, z ≠ ι 0 x) → (∀ x, z ≠ ι 2 x) → s₂ z = z := fun z hz0 hz2 => by
      by_cases hzk : ∃ y, z = e (k, y)
      · rcases hzk with ⟨y, rfl⟩
        rcases hdy : d.symm y with ⟨r, x⟩
        have hy : y = d (r, x) := by
          have := d.apply_symm_apply y
          rw [hdy] at this
          exact this.symm
        rw [hy]
        fin_cases r
        · exact absurd (congrArg (fun t => e (k, t)) hy) (hz0 x)
        · exact hs₂_1 x
        · exact absurd (congrArg (fun t => e (k, t)) hy) (hz2 x)
      · push Not at hzk
        exact hs₂_out z hzk
    have hvb_out : ∀ z, (∀ x, z ≠ ι 0 x) → (∀ x, z ≠ ι 2 x) → vb z = z := fun z hz0 hz2 => by
      have hsz : s₂ z = z := hs₂_fix_out z hz0 hz2
      have hubz0 : ∀ x, ub⁻¹ z ≠ ι 0 x := fun x h => by
        have hz_eq := congrArg ub h
        rw [perm_apply_inv ub z, hub_0] at hz_eq
        exact hz0 (b x) hz_eq
      have hubz2 : ∀ x, ub⁻¹ z ≠ ι 2 x := fun x h => by
        have hz_eq := congrArg ub h
        rw [perm_apply_inv ub z, hub_2] at hz_eq
        exact hz2 x hz_eq
      have hs_ubz : s₂ (ub⁻¹ z) = ub⁻¹ z := hs₂_fix_out (ub⁻¹ z) hubz0 hubz2
      simp only [vb, hs₂_inv, Equiv.Perm.mul_apply, hsz, hs_ubz, perm_apply_inv]
    have hwa_inv_0 : ∀ x, wa⁻¹ (ι 0 x) = ι 0 (a⁻¹ x) := fun x =>
      perm_inv_of wa _ _ (by rw [hwa_0, perm_apply_inv])
    have hwa_inv_1 : ∀ x, wa⁻¹ (ι 1 x) = ι 1 (a x) := fun x =>
      perm_inv_of wa _ _ (by rw [hwa_1, perm_inv_of a _ _ rfl])
    have hwa_inv_out : ∀ z, (∀ x, z ≠ ι 0 x) → (∀ x, z ≠ ι 1 x) → wa⁻¹ z = z := fun z hz0 hz1 =>
      perm_inv_of wa z z (hwa_out z hz0 hz1)
    have hvb_inv_0 : ∀ x, vb⁻¹ (ι 0 x) = ι 0 (b⁻¹ x) := fun x =>
      perm_inv_of vb _ _ (by rw [hvb_0, perm_apply_inv])
    have hvb_inv_2 : ∀ x, vb⁻¹ (ι 2 x) = ι 2 (b x) := fun x =>
      perm_inv_of vb _ _ (by rw [hvb_2, perm_inv_of b _ _ rfl])
    have hvb_inv_out : ∀ z, (∀ x, z ≠ ι 0 x) → (∀ x, z ≠ ι 2 x) → vb⁻¹ z = z := fun z hz0 hz2 =>
      perm_inv_of vb z z (hvb_out z hz0 hz2)
    have heq_comm : wa * vb * wa⁻¹ * vb⁻¹ =
        Equiv.Perm.viaEmbeddingHom (ι 0) (a * b * a⁻¹ * b⁻¹) := by
      ext z
      rw [Equiv.Perm.viaEmbeddingHom_apply]
      by_cases hz0 : ∃ x, z = ι 0 x
      · rcases hz0 with ⟨x, rfl⟩
        rw [Equiv.Perm.viaEmbedding_apply]
        simp only [Equiv.Perm.mul_apply]
        rw [hvb_inv_0, hwa_inv_0, hvb_0, hwa_0]
      · push Not at hz0
        rw [Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ (fun ⟨x, hx⟩ => hz0 x hx.symm)]
        simp only [Equiv.Perm.mul_apply]
        by_cases hz1 : ∃ x, z = ι 1 x
        · rcases hz1 with ⟨x, rfl⟩
          rw [hvb_inv_out _ (hι_disj 1 0 (by decide) x) (hι_disj 1 2 (by decide) x),
            hwa_inv_1, hvb_out _ (hι_disj 1 0 (by decide) _) (hι_disj 1 2 (by decide) _),
            hwa_1, perm_inv_of a _ _ rfl]
        · push Not at hz1
          by_cases hz2 : ∃ x, z = ι 2 x
          · rcases hz2 with ⟨x, rfl⟩
            rw [hvb_inv_2, hwa_inv_out _ (hι_disj 2 0 (by decide) _) (hι_disj 2 1 (by decide) _),
              hvb_2, hwa_out _ (hι_disj 2 0 (by decide) _) (hι_disj 2 1 (by decide) _),
              perm_inv_of b _ _ rfl]
          · push Not at hz2
            rw [hvb_inv_out z hz0 hz2, hwa_inv_out z hz0 hz1, hvb_out z hz0 hz2, hwa_out z hz0 hz1]
    rwa [← heq_comm]
  have hY₀_all : ∀ σ : Equiv.Perm X,
      Equiv.Perm.viaEmbeddingHom (ι 0) σ ∈ U (r₀ + 6) := fun σ => by
    rcases perm_eq_mul_four_commutators σ with ⟨a₁, b₁, a₂, b₂, a₃, b₃, a₄, b₄, rfl⟩
    rw [map_mul, map_mul, map_mul]
    exact filt_mul_four U hUmul (hcomm_loc a₁ b₁) (hcomm_loc a₂ b₂)
      (hcomm_loc a₃ b₃) (hcomm_loc a₄ b₄)
  have hY₀_conj : ∀ (S : Set X), Cardinal.mk S = Cardinal.mk X → Cardinal.mk ↥(Sᶜ) = Cardinal.mk X →
      ∃ M : ℕ, ∀ τ : Equiv.Perm X, (∀ x ∉ S, τ x = x) → τ ∈ U M := by
    intro S hS_card hSc_card
    have hR0 : Cardinal.mk (Set.range (ι 0)) = Cardinal.mk X := by
      have eR : X ≃ Set.range (ι 0) := Equiv.ofInjective (ι 0) (ι 0).injective
      exact (Cardinal.mk_congr eR).symm
    have hR0c : Cardinal.mk ↥((Set.range (ι 0))ᶜ) = Cardinal.mk X := by
      apply le_antisymm (Cardinal.mk_subtype_le _)
      have hsub : Set.range (ι 1) ⊆ (Set.range (ι 0))ᶜ := by
        rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
        exact hι_disj 0 1 (by decide) y x hy
      have hR1 : Cardinal.mk (Set.range (ι 1)) = Cardinal.mk X := by
        have eR : X ≃ Set.range (ι 1) := Equiv.ofInjective (ι 1) (ι 1).injective
        exact (Cardinal.mk_congr eR).symm
      rw [← hR1]
      exact Cardinal.mk_le_mk_of_subset hsub
    have hS_eq : Cardinal.mk (Set.range (ι 0)) = Cardinal.mk S := hR0.trans hS_card.symm
    have hSc_eq : Cardinal.mk ↥((Set.range (ι 0))ᶜ) = Cardinal.mk ↥(Sᶜ) := hR0c.trans hSc_card.symm
    rcases (Cardinal.eq.mp hS_eq) with ⟨eS⟩
    rcases (Cardinal.eq.mp hSc_eq) with ⟨eSc⟩
    let g : Equiv.Perm X :=
      { toFun := fun x =>
          if hx : x ∈ Set.range (ι 0) then (eS ⟨x, hx⟩).1 else (eSc ⟨x, hx⟩).1
        invFun := fun y =>
          if hy : y ∈ S then (eS.symm ⟨y, hy⟩).1 else (eSc.symm ⟨y, hy⟩).1
        left_inv := fun x => by
          by_cases hx : x ∈ Set.range (ι 0)
          · simp [hx, (eS ⟨x, hx⟩).2]
          · have hnot : (eSc ⟨x, hx⟩).1 ∉ S := (eSc ⟨x, hx⟩).2
            simp [hx, hnot]
        right_inv := fun y => by
          by_cases hy : y ∈ S
          · simp [hy, (eS.symm ⟨y, hy⟩).2]
          · have hnot : (eSc.symm ⟨y, hy⟩).1 ∉ Set.range (ι 0) := (eSc.symm ⟨y, hy⟩).2
            simp [hy, hnot] }
    rcases hUcov g with ⟨ng, hng⟩
    refine ⟨max (r₀ + 6) ng + 2, fun τ hτ_fix => ?_⟩
    have hτ_in : ∀ y ∈ S, τ y ∈ S := fun y hy => by
      by_contra hnot
      have heq : τ (τ y) = τ y := hτ_fix (τ y) hnot
      have hy_eq : τ y = y := τ.injective heq
      rw [hy_eq] at hnot
      exact hnot hy
    have hτ_inv_in : ∀ y ∈ S, τ⁻¹ y ∈ S := fun y hy => by
      by_contra hnot
      have heq : τ (τ⁻¹ y) = τ⁻¹ y := hτ_fix (τ⁻¹ y) hnot
      rw [perm_apply_inv] at heq
      rw [heq] at hy
      exact hnot hy
    let τS : Equiv.Perm S :=
      { toFun := fun y => ⟨τ y.1, hτ_in y.1 y.2⟩
        invFun := fun y => ⟨τ⁻¹ y.1, hτ_inv_in y.1 y.2⟩
        left_inv := fun y => by ext; simp [perm_inv_of τ y.1 _ rfl]
        right_inv := fun y => by ext; simp [perm_apply_inv] }
    let eX : X ≃ Set.range (ι 0) := Equiv.ofInjective (ι 0) (ι 0).injective
    let σ : Equiv.Perm X :=
      eX.trans (eS.trans (τS.trans (eS.symm.trans eX.symm)))
    have hτ_eq : τ = g * Equiv.Perm.viaEmbeddingHom (ι 0) σ * g⁻¹ := by
      ext y
      rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.Perm.inv_def,
        Equiv.Perm.viaEmbeddingHom_apply]
      by_cases hy : y ∈ S
      · have hginv : g.symm y = (eS.symm ⟨y, hy⟩).1 := by simp [g, hy]
        rcases (eS.symm ⟨y, hy⟩).2 with ⟨x, hx⟩
        have hσ : (Equiv.Perm.viaEmbeddingHom (ι 0) σ) (g.symm y) = ι 0 (σ x) := by
          rw [hginv, ← hx, Equiv.Perm.viaEmbeddingHom_apply, Equiv.Perm.viaEmbedding_apply]
        rw [Equiv.Perm.viaEmbeddingHom_apply] at hσ
        rw [hσ]
        have hx' : (⟨ι 0 x, ⟨x, rfl⟩⟩ : Set.range (ι 0)) = eS.symm ⟨y, hy⟩ :=
          Subtype.ext hx
        have hσx : ι 0 (σ x) = (eS.symm (τS ⟨y, hy⟩)).1 := by
          change (eX (eX.symm (eS.symm (τS (eS (eX x)))))).1 = _
          rw [eX.apply_symm_apply]
          have heXx : eX x = eS.symm ⟨y, hy⟩ := hx'
          rw [heXx, eS.apply_symm_apply]
        have hg_mem : ι 0 (σ x) ∈ Set.range (ι 0) := ⟨σ x, rfl⟩
        have hg_apply : g (ι 0 (σ x)) = (eS ⟨ι 0 (σ x), hg_mem⟩).1 := by simp [g, hg_mem]
        rw [hg_apply]
        have hsub : (⟨ι 0 (σ x), hg_mem⟩ : Set.range (ι 0)) = eS.symm (τS ⟨y, hy⟩) :=
          Subtype.ext hσx
        rw [hsub, eS.apply_symm_apply]
        rfl
      · have hginv : g.symm y = (eSc.symm ⟨y, hy⟩).1 := by simp [g, hy]
        have hnot_mem : g.symm y ∉ Set.range (ι 0) := by
          rw [hginv]; exact (eSc.symm ⟨y, hy⟩).2
        rw [Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ hnot_mem]
        have hg_apply : g (g.symm y) = y := g.apply_symm_apply y
        rw [hg_apply, hτ_fix y hy]
    rw [hτ_eq]
    let M := max (r₀ + 6) ng
    have hgM : g ∈ U M := filt_mono U hU0 hUmul (le_max_right _ _) hng
    have hσM : Equiv.Perm.viaEmbeddingHom (ι 0) σ ∈ U M :=
      filt_mono U hU0 hUmul (le_max_left _ _) (hY₀_all σ)
    have hg1 : g⁻¹ ∈ U M := hUinv M g hgM
    have h1 : (1 : Equiv.Perm X) ∈ U M := filt_mono U hU0 hUmul (Nat.zero_le M) hU0
    rw [← mul_one (g * Equiv.Perm.viaEmbeddingHom (ι 0) σ * g⁻¹)]
    exact filt_mul_four U hUmul hgM hσM hg1 h1
  rcases (Cardinal.eq.mp hcard_3) with ⟨b⟩
  let B : Fin 3 → Set X := fun r => { x : X | (b.symm x).1 = r }
  have hB_card : ∀ r : Fin 3, Cardinal.mk (B r) = Cardinal.mk X := fun r => by
    have eBr : X ≃ B r :=
      { toFun := fun x => ⟨b (r, x), by simp [B]⟩
        invFun := fun y => (b.symm y.1).2
        left_inv := fun x => by simp
        right_inv := fun y => by
          ext1
          have hy : (b.symm y.1).1 = r := y.2
          have heq : ((r, (b.symm y.1).2) : Fin 3 × X) = b.symm y.1 := by ext <;> simp [hy]
          have := congrArg b heq
          simpa using this }
    exact (Cardinal.mk_congr eBr).symm
  have hBc_card : ∀ r : Fin 3, Cardinal.mk ↥((B r)ᶜ) = Cardinal.mk X := fun r => by
    apply le_antisymm (Cardinal.mk_subtype_le _)
    have hr1 : ∃ s : Fin 3, s ≠ r := by
      fin_cases r <;> [exact ⟨1, by decide⟩; exact ⟨0, by decide⟩; exact ⟨0, by decide⟩]
    rcases hr1 with ⟨s, hsr⟩
    have hsub : B s ⊆ (B r)ᶜ := fun x hxs hxr => hsr (hxs.symm.trans hxr)
    rw [← hB_card s]
    exact Cardinal.mk_le_mk_of_subset hsub
  have hB_mem : ∀ r, ∃ M, ∀ τ : Equiv.Perm X, (∀ x ∈ B r, τ x = x) → τ ∈ U M := fun r => by
    have hcompl : Cardinal.mk ↥(((B r)ᶜ)ᶜ) = Cardinal.mk X := by
      simpa [compl_compl] using hB_card r
    rcases hY₀_conj (B r)ᶜ (hBc_card r) hcompl with ⟨M, hM⟩
    exact ⟨M, fun τ hτ => hM τ (fun x hx => hτ x (by simpa using hx))⟩
  choose M_of hM_of using hB_mem
  let M₁ := max (M_of 0) (max (M_of 1) (M_of 2))
  have hB_unif : ∀ r : Fin 3, ∀ τ : Equiv.Perm X, (∀ x ∈ B r, τ x = x) → τ ∈ U M₁ := fun r τ hτ => by
    fin_cases r
    · exact filt_mono U hU0 hUmul (le_max_left _ _) (hM_of 0 τ hτ)
    · exact filt_mono U hU0 hUmul (le_trans (le_max_left _ _) (le_max_right _ _)) (hM_of 1 τ hτ)
    · exact filt_mono U hU0 hUmul (le_trans (le_max_right _ _) (le_max_right _ _)) (hM_of 2 τ hτ)
  refine ⟨M₁ + 2, fun σ => ?_⟩
  have hcov_0 : B 0 ⊆ ⋃ j : Fin 3, (B 0 ∩ ⇑(σ⁻¹) '' B j) := fun x hx => by
    rw [Set.mem_iUnion]
    refine ⟨(b.symm (σ x)).1, hx, ?_⟩
    exact ⟨σ x, rfl, σ.symm_apply_apply x⟩
  have hj_ex : ∃ j : Fin 3, Cardinal.mk ↥(B 0 ∩ ⇑(σ⁻¹) '' B j) = Cardinal.mk X := by
    by_contra hlt
    push Not at hlt
    have hlt' : ∀ j : Fin 3, Cardinal.mk ↥(B 0 ∩ ⇑(σ⁻¹) '' B j) < Cardinal.mk X := fun j =>
      lt_of_le_of_ne ((Cardinal.mk_le_mk_of_subset Set.inter_subset_left).trans (hB_card 0).le) (hlt j)
    have hsum_lt : Cardinal.mk ↥(B 0) < Cardinal.mk X := by
      have h1 : Cardinal.mk ↥(B 0) ≤
          Cardinal.mk ↥(B 0 ∩ ⇑(σ⁻¹) '' B 0) +
          (Cardinal.mk ↥(B 0 ∩ ⇑(σ⁻¹) '' B 1) + Cardinal.mk ↥(B 0 ∩ ⇑(σ⁻¹) '' B 2)) := by
        have hsub : B 0 ⊆ (B 0 ∩ ⇑(σ⁻¹) '' B 0) ∪ ((B 0 ∩ ⇑(σ⁻¹) '' B 1) ∪ (B 0 ∩ ⇑(σ⁻¹) '' B 2)) := by
          intro x hx
          rcases Set.mem_iUnion.mp (hcov_0 hx) with ⟨j, hj⟩
          fin_cases j
          · exact Or.inl hj
          · exact Or.inr (Or.inl hj)
          · exact Or.inr (Or.inr hj)
        exact (Cardinal.mk_le_mk_of_subset hsub).trans
          ((Cardinal.mk_union_le _ _).trans (add_le_add (le_refl _) (Cardinal.mk_union_le _ _)))
      have hX_inf : Cardinal.aleph0 ≤ Cardinal.mk X := Cardinal.aleph0_le_mk X
      have h23 := Cardinal.add_lt_of_lt hX_inf (hlt' 1) (hlt' 2)
      have h123 := Cardinal.add_lt_of_lt hX_inf (hlt' 0) h23
      exact h1.trans_lt h123
    rw [hB_card 0] at hsum_lt
    exact lt_irrefl _ hsum_lt
  rcases hj_ex with ⟨j, hj_card⟩
  let R : Set X := B 0 ∩ ⇑(σ⁻¹) '' B j
  have hR_inf : Infinite R := by
    rw [← Cardinal.aleph0_le_mk_iff, hj_card]
    exact Cardinal.aleph0_le_mk X
  have hcard_bool_R : Cardinal.mk (Bool × R) = Cardinal.mk R := by
    rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_bool, two_mul]
    exact Cardinal.add_eq_self (Cardinal.aleph0_le_mk R)
  rcases (Cardinal.eq.mp hcard_bool_R) with ⟨eR⟩
  let P : Set X := { x | ∃ hx : x ∈ R, (eR.symm ⟨x, hx⟩).1 = false }
  let P' : Set X := { x | ∃ hx : x ∈ R, (eR.symm ⟨x, hx⟩).1 = true }
  have hP_sub : P ⊆ R := fun _ ⟨hx, _⟩ => hx
  have hP'_sub : P' ⊆ R := fun _ ⟨hx, _⟩ => hx
  have hP_disj : Disjoint P P' := by
    rw [Set.disjoint_left]
    rintro x ⟨_, h1⟩ ⟨_, h2⟩
    rw [h1] at h2; contradiction
  have hP_card : Cardinal.mk P = Cardinal.mk X := by
    have hbij : R ≃ P :=
      { toFun := fun p => ⟨(eR (false, p)).1, (eR (false, p)).2, by simp⟩
        invFun := fun p => (eR.symm ⟨p.1, p.2.1⟩).2
        left_inv := fun p => by simp
        right_inv := fun p => by
          ext
          have hp : (eR.symm ⟨p.1, p.2.1⟩).1 = false := p.2.2
          have heq : ((false, (eR.symm ⟨p.1, p.2.1⟩).2) : Bool × R) = eR.symm ⟨p.1, p.2.1⟩ := by
            ext <;> simp [hp]
          have := congrArg (fun z => (eR z).1) heq
          simpa using this }
    rw [← hj_card]
    exact (Cardinal.mk_congr hbij).symm
  have hP'_card : Cardinal.mk P' = Cardinal.mk X := by
    have hbij : R ≃ P' :=
      { toFun := fun p => ⟨(eR (true, p)).1, (eR (true, p)).2, by simp⟩
        invFun := fun p => (eR.symm ⟨p.1, p.2.1⟩).2
        left_inv := fun p => by simp
        right_inv := fun p => by
          ext
          have hp : (eR.symm ⟨p.1, p.2.1⟩).1 = true := p.2.2
          have heq : ((true, (eR.symm ⟨p.1, p.2.1⟩).2) : Bool × R) = eR.symm ⟨p.1, p.2.1⟩ := by
            ext <;> simp [hp]
          have := congrArg (fun z => (eR z).1) heq
          simpa using this }
    rw [← hj_card]
    exact (Cardinal.mk_congr hbij).symm
  have hl_ex : ∃ l : Fin 3, l ≠ 0 ∧ l ≠ j := by
    fin_cases j
    · exact ⟨1, by decide, by decide⟩
    · exact ⟨2, by decide, by decide⟩
    · exact ⟨1, by decide, by decide⟩
  rcases hl_ex with ⟨l, hl0, hlj⟩
  have hm_ex : ∃ m' : Fin 3, m' ≠ 0 ∧ m' ≠ l := by
    fin_cases l
    · exact absurd rfl hl0
    · exact ⟨2, by decide, by decide⟩
    · exact ⟨1, by decide, by decide⟩
  rcases hm_ex with ⟨m', hm0, hml⟩
  have hr_ex : ∃ r' : Fin 3, r' ≠ j ∧ r' ≠ l := by
    fin_cases j <;> fin_cases l <;> first
      | exact absurd rfl hlj
      | exact ⟨0, by decide, by decide⟩
      | exact ⟨1, by decide, by decide⟩
      | exact ⟨2, by decide, by decide⟩
  rcases hr_ex with ⟨r', hrj, hrl⟩
  have hP_in_Bmc : P ⊆ (B m')ᶜ := fun x hx hxm => (Ne.symm hm0) ((hP_sub hx).1.symm.trans hxm)
  have hBl_in_Bmc : B l ⊆ (B m')ᶜ := fun x hxl hxm => (Ne.symm hml) (hxl.symm.trans hxm)
  have hBmc_diff_Bl : Cardinal.mk ↥((B m')ᶜ \ B l) = Cardinal.mk X := by
    apply le_antisymm (Cardinal.mk_subtype_le _)
    have hsub : B 0 ⊆ (B m')ᶜ \ B l := fun x hx0 =>
      ⟨fun hxm => (Ne.symm hm0) (hx0.symm.trans hxm), fun hxl => hl0 (hxl.symm.trans hx0)⟩
    rw [← hB_card 0]
    exact Cardinal.mk_le_mk_of_subset hsub
  have hBmc_diff_P : Cardinal.mk ↥((B m')ᶜ \ P) = Cardinal.mk X := by
    apply le_antisymm (Cardinal.mk_subtype_le _)
    have hsub : P' ⊆ (B m')ᶜ \ P := fun x hx' =>
      ⟨fun hxm => (Ne.symm hm0) ((hP'_sub hx').1.symm.trans hxm), fun hxP => Set.disjoint_left.mp hP_disj hxP hx'⟩
    rw [← hP'_card]
    exact Cardinal.mk_le_mk_of_subset hsub
  rcases (Cardinal.eq.mp ((hB_card l).trans hP_card.symm)) with ⟨e_Bl_P⟩
  rcases (Cardinal.eq.mp (hBmc_diff_Bl.trans hBmc_diff_P.symm)) with ⟨e_rest1⟩
  let α : Equiv.Perm X :=
    { toFun := fun x =>
        if hx : x ∈ B l then (e_Bl_P ⟨x, hx⟩).1
        else if hxm : x ∈ B m' then x
        else (e_rest1 ⟨x, hxm, hx⟩).1
      invFun := fun y =>
        if hy : y ∈ P then (e_Bl_P.symm ⟨y, hy⟩).1
        else if hym : y ∈ B m' then y
        else (e_rest1.symm ⟨y, hym, hy⟩).1
      left_inv := fun x => by
        dsimp only
        by_cases hx : x ∈ B l
        · have h1 := (e_Bl_P ⟨x, hx⟩).2
          simp [hx, h1]
        · by_cases hxm : x ∈ B m'
          · have hnotP : x ∉ P := fun hP => hP_in_Bmc hP hxm
            simp [hx, hxm, hnotP]
          · have h1 := (e_rest1 ⟨x, hxm, hx⟩).2
            have hval : (if hx' : x ∈ B l then (e_Bl_P ⟨x, hx'⟩).1
                else if hxm' : x ∈ B m' then x else (e_rest1 ⟨x, hxm', hx'⟩).1) =
                (e_rest1 ⟨x, hxm, hx⟩).1 := by
              rw [dif_neg hx, dif_neg hxm]
            rw [hval, dif_neg h1.2, dif_neg h1.1]
            exact congrArg Subtype.val (e_rest1.symm_apply_apply ⟨x, hxm, hx⟩)
      right_inv := fun y => by
        dsimp only
        by_cases hy : y ∈ P
        · have h1 := (e_Bl_P.symm ⟨y, hy⟩).2
          simp [hy, h1]
        · by_cases hym : y ∈ B m'
          · have hnotBl : y ∉ B l := fun hBl => hBl_in_Bmc hBl hym
            simp [hy, hym, hnotBl]
          · have h1 := (e_rest1.symm ⟨y, hym, hy⟩).2
            have hval : (if hy' : y ∈ P then (e_Bl_P.symm ⟨y, hy'⟩).1
                else if hym' : y ∈ B m' then y else (e_rest1.symm ⟨y, hym', hy'⟩).1) =
                (e_rest1.symm ⟨y, hym, hy⟩).1 := by
              rw [dif_neg hy, dif_neg hym]
            rw [hval, dif_neg h1.2, dif_neg h1.1]
            exact congrArg Subtype.val (e_rest1.apply_symm_apply ⟨y, hym, hy⟩) }
  have hα_fix : ∀ x ∈ B m', α x = x := fun x hxm => by
    have hnotBl : x ∉ B l := fun hBl => hBl_in_Bmc hBl hxm
    simp [α, hnotBl, hxm]
  have hα_mem : α ∈ U M₁ := hB_unif m' α hα_fix
  have hα_Bl : ∀ x ∈ B l, α x ∈ P := fun x hx => by
    change (if hx' : x ∈ B l then (e_Bl_P ⟨x, hx'⟩).1
      else if hxm : x ∈ B m' then x else (e_rest1 ⟨x, hxm, hx'⟩).1) ∈ P
    rw [dif_pos hx]
    exact (e_Bl_P ⟨x, hx⟩).2
  have hα_inv_P : ∀ y ∈ P, α⁻¹ y ∈ B l := fun y hy => by
    change α.symm y ∈ B l
    simp only [α, Equiv.coe_fn_symm_mk, hy, ↓reduceDIte]
    exact (e_Bl_P.symm ⟨y, hy⟩).2
  let Q : Set X := σ '' P
  have hQ_card : Cardinal.mk Q = Cardinal.mk X := by
    have eQ : P ≃ Q := Equiv.Set.image σ P σ.injective
    rw [← hP_card]
    exact (Cardinal.mk_congr eQ).symm
  have hQ_in_Brc : Q ⊆ (B r')ᶜ := by
    rintro _ ⟨x, hxP, rfl⟩ hxr
    have hxR : x ∈ R := hP_sub hxP
    have hσx : σ x ∈ B j := by
      rcases hxR.2 with ⟨y, hy, hyx⟩
      rwa [← hyx, perm_apply_inv]
    exact (Ne.symm hrj) (hσx.symm.trans hxr)
  have hBl_in_Brc : B l ⊆ (B r')ᶜ := fun x hxl hxr => (Ne.symm hrl) (hxl.symm.trans hxr)
  have hBrc_diff_Q : Cardinal.mk ↥((B r')ᶜ \ Q) = Cardinal.mk X := by
    apply le_antisymm (Cardinal.mk_subtype_le _)
    have hsub : σ '' P' ⊆ (B r')ᶜ \ Q := by
      rintro _ ⟨x, hx', rfl⟩
      refine ⟨fun hxr => ?_, fun hxQ => ?_⟩
      · have hσx : σ x ∈ B j := by
          rcases (hP'_sub hx').2 with ⟨y, hy, hyx⟩
          rwa [← hyx, perm_apply_inv]
        exact (Ne.symm hrj) (hσx.symm.trans hxr)
      · rcases hxQ with ⟨y, hyP, hyx⟩
        have := σ.injective hyx
        subst this
        exact Set.disjoint_left.mp hP_disj hyP hx'
    have hσP'_card : Cardinal.mk (↥(σ '' P')) = Cardinal.mk X := by
      rw [← hP'_card]
      exact (Cardinal.mk_congr (Equiv.Set.image σ P' σ.injective)).symm
    rw [← hσP'_card]
    exact Cardinal.mk_le_mk_of_subset hsub
  have hBrc_diff_Bl : Cardinal.mk ↥((B r')ᶜ \ B l) = Cardinal.mk X := by
    apply le_antisymm (Cardinal.mk_subtype_le _)
    have hsub : B j ⊆ (B r')ᶜ \ B l := fun x hxj =>
      ⟨fun hxr => (Ne.symm hrj) (hxj.symm.trans hxr), fun hxl => hlj (hxl.symm.trans hxj)⟩
    rw [← hB_card j]
    exact Cardinal.mk_le_mk_of_subset hsub
  rcases (Cardinal.eq.mp (hBrc_diff_Q.trans hBrc_diff_Bl.symm)) with ⟨e_rest2⟩
  let β : Equiv.Perm X :=
    { toFun := fun q =>
        if hq : q ∈ Q then (σ * α)⁻¹ q
        else if hqr : q ∈ B r' then q
        else (e_rest2 ⟨q, hqr, hq⟩).1
      invFun := fun z =>
        if hz : z ∈ B l then (σ * α) z
        else if hzr : z ∈ B r' then z
        else (e_rest2.symm ⟨z, hzr, hz⟩).1
      left_inv := fun q => by
        dsimp only
        by_cases hq : q ∈ Q
        · have hz_mem : (σ * α)⁻¹ q ∈ B l := by
            rcases hq with ⟨x, hxP, rfl⟩
            rw [mul_inv_rev, Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.Perm.inv_def]
            change α.symm (σ.symm (σ x)) ∈ B l
            rw [σ.symm_apply_apply]
            exact hα_inv_P x hxP
          have hq1 : (if hq' : q ∈ Q then (σ * α)⁻¹ q
              else if hqr : q ∈ B r' then q else (e_rest2 ⟨q, hqr, hq'⟩).1) = (σ * α)⁻¹ q := dif_pos hq
          rw [hq1, dif_pos hz_mem, perm_apply_inv]
        · by_cases hqr : q ∈ B r'
          · have hnotBl : q ∉ B l := fun hBl => hBl_in_Brc hBl hqr
            simp [hq, hqr, hnotBl]
          · have h1 := (e_rest2 ⟨q, hqr, hq⟩).2
            have hval : (if hq' : q ∈ Q then (σ * α)⁻¹ q
                else if hqr' : q ∈ B r' then q else (e_rest2 ⟨q, hqr', hq'⟩).1) =
                (e_rest2 ⟨q, hqr, hq⟩).1 := by
              rw [dif_neg hq, dif_neg hqr]
            rw [hval, dif_neg h1.2, dif_neg h1.1]
            exact congrArg Subtype.val (e_rest2.symm_apply_apply ⟨q, hqr, hq⟩)
      right_inv := fun z => by
        dsimp only
        by_cases hz : z ∈ B l
        · have hq_mem : (σ * α) z ∈ Q := ⟨α z, hα_Bl z hz, rfl⟩
          have hz1 : (if hz' : z ∈ B l then (σ * α) z
              else if hzr : z ∈ B r' then z else (e_rest2.symm ⟨z, hzr, hz'⟩).1) = (σ * α) z := dif_pos hz
          rw [hz1, dif_pos hq_mem]
          exact perm_inv_of (σ * α) z ((σ * α) z) rfl
        · by_cases hzr : z ∈ B r'
          · have hnotQ : z ∉ Q := fun hQ => hQ_in_Brc hQ hzr
            simp [hz, hzr, hnotQ]
          · have h1 := (e_rest2.symm ⟨z, hzr, hz⟩).2
            have hval : (if hz' : z ∈ B l then (σ * α) z
                else if hzr' : z ∈ B r' then z else (e_rest2.symm ⟨z, hzr', hz'⟩).1) =
                (e_rest2.symm ⟨z, hzr, hz⟩).1 := by
              rw [dif_neg hz, dif_neg hzr]
            rw [hval, dif_neg h1.2, dif_neg h1.1]
            exact congrArg Subtype.val (e_rest2.apply_symm_apply ⟨z, hzr, hz⟩) }
  have hβ_fix : ∀ q ∈ B r', β q = q := fun q hqr => by
    have hnotQ : q ∉ Q := fun hQ => hQ_in_Brc hQ hqr
    simp [β, hnotQ, hqr]
  have hβ_mem : β ∈ U M₁ := hB_unif r' β hβ_fix
  let γ := β * σ * α
  have hγ_fix : ∀ x ∈ B l, γ x = x := fun x hx => by
    have hq_mem : σ (α x) ∈ Q := ⟨α x, hα_Bl x hx, rfl⟩
    change (if hq : σ (α x) ∈ Q then (σ * α)⁻¹ (σ (α x))
      else if hqr : σ (α x) ∈ B r' then σ (α x) else (e_rest2 ⟨σ (α x), hqr, hq⟩).1) = x
    rw [dif_pos hq_mem]
    exact perm_inv_of (σ * α) x (σ (α x)) rfl
  have hγ_mem : γ ∈ U M₁ := hB_unif l γ hγ_fix
  have hσ_eq : σ = β⁻¹ * γ * α⁻¹ * 1 := by simp [γ]; group
  rw [hσ_eq]
  exact filt_mul_four U hUmul (hUinv M₁ β hβ_mem) hγ_mem (hUinv M₁ α hα_mem)
    (filt_mono U hU0 hUmul (Nat.zero_le M₁) hU0)

end Section3d_StrongBoundedness

section Section4_Trees

/-- A rooted tree structure on `V` given by a root, depth function, and parent map. -/
structure RootedTree (V : Type) where
  root : V
  depth : V → ℕ
  parent : V → V
  depth_root : depth root = 0
  parent_root : parent root = root
  eq_root_of_depth_zero : ∀ v, depth v = 0 → v = root
  depth_parent : ∀ v, v ≠ root → depth (parent v) + 1 = depth v

namespace RootedTree

variable {V : Type} (T : RootedTree V)

theorem depth_parent_sub (v : V) : T.depth (T.parent v) = T.depth v - 1 := by
  by_cases hv : v = T.root
  · subst hv; rw [T.parent_root, T.depth_root]
  · have := T.depth_parent v hv
    omega

theorem depth_iter_parent (v : V) (k : ℕ) : T.depth (T.parent^[k] v) = T.depth v - k := by
  induction k generalizing v with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih, T.depth_parent_sub]
    omega

theorem iter_parent_eq_root {v : V} {k : ℕ} (hk : T.depth v ≤ k) :
    T.parent^[k] v = T.root := by
  apply T.eq_root_of_depth_zero
  rw [T.depth_iter_parent]
  omega

/-- Undirected adjacency in a rooted tree. -/
def Adj (u v : V) : Prop :=
  (u ≠ T.root ∧ T.parent u = v) ∨ (v ≠ T.root ∧ T.parent v = u)

theorem adj_symm {u v : V} (h : T.Adj u v) : T.Adj v u := by
  rcases h with h1 | h2
  · exact Or.inr h1
  · exact Or.inl h2

theorem adj_irrefl (u : V) : ¬T.Adj u u := by
  rintro (⟨hu, hpu⟩ | ⟨hu, hpu⟩) <;>
  · have := T.depth_parent u hu
    rw [hpu] at this
    omega

/-- Ancestor relation `x ≤_anc y` (`x` lies on the path from `y` to `root`). -/
def IsAnc (x y : V) : Prop :=
  ∃ k : ℕ, T.parent^[k] y = x

theorem isAnc_refl (v : V) : T.IsAnc v v := ⟨0, rfl⟩

theorem isAnc_trans {x y z : V} (hxy : T.IsAnc x y) (hyz : T.IsAnc y z) : T.IsAnc x z := by
  rcases hxy with ⟨k₁, hk₁⟩
  rcases hyz with ⟨k₂, hk₂⟩
  refine ⟨k₁ + k₂, ?_⟩
  rw [Function.iterate_add_apply, hk₂, hk₁]

theorem depth_le_of_isAnc {x y : V} (h : T.IsAnc x y) : T.depth x ≤ T.depth y := by
  rcases h with ⟨k, rfl⟩
  rw [T.depth_iter_parent]
  omega

theorem isAnc_iff {x y : V} :
    T.IsAnc x y ↔ T.depth x ≤ T.depth y ∧ T.parent^[T.depth y - T.depth x] y = x := by
  constructor
  · rintro ⟨k, rfl⟩
    have hd : T.depth (T.parent^[k] y) ≤ T.depth y := by rw [T.depth_iter_parent]; omega
    refine ⟨hd, ?_⟩
    by_cases hk : k ≤ T.depth y
    · have hdiff : T.depth y - T.depth (T.parent^[k] y) = k := by
        rw [T.depth_iter_parent]; omega
      rw [hdiff]
    · push Not at hk
      have hroot1 : T.parent^[k] y = T.root := T.iter_parent_eq_root hk.le
      rw [hroot1, T.depth_root, Nat.sub_zero]
      exact T.iter_parent_eq_root (le_refl _)
  · rintro ⟨_, h⟩
    exact ⟨T.depth y - T.depth x, h⟩

theorem isAnc_root (v : V) : T.IsAnc T.root v :=
  ⟨T.depth v, T.iter_parent_eq_root (le_refl _)⟩

theorem isAnc_antisymm {x y : V} (hxy : T.IsAnc x y) (hyx : T.IsAnc y x) : x = y := by
  have hd1 := T.depth_le_of_isAnc hxy
  have hd2 := T.depth_le_of_isAnc hyx
  have hdeq : T.depth x = T.depth y := le_antisymm hd1 hd2
  rcases (T.isAnc_iff.mp hxy).2 with heq
  rw [hdeq, Nat.sub_self, Function.iterate_zero_apply] at heq
  exact heq.symm

theorem isAnc_linear {x y v : V} (hx : T.IsAnc x v) (hy : T.IsAnc y v)
    (hxy : T.depth x ≤ T.depth y) : T.IsAnc x y := by
  have hdx := (T.isAnc_iff.mp hx)
  have hdy := (T.isAnc_iff.mp hy)
  refine T.isAnc_iff.mpr ⟨hxy, ?_⟩
  have hadd : (T.depth y - T.depth x) + (T.depth v - T.depth y) = T.depth v - T.depth x := by omega
  calc T.parent^[T.depth y - T.depth x] y
      = T.parent^[T.depth y - T.depth x] (T.parent^[T.depth v - T.depth y] v) := by rw [hdy.2]
    _ = T.parent^[T.depth y - T.depth x + (T.depth v - T.depth y)] v := by
        rw [← Function.iterate_add_apply]
    _ = x := by rw [hadd, hdx.2]

private theorem lca_exists (u v : V) :
    ∃ k : ℕ, T.parent^[T.depth u - min (T.depth u) (T.depth v) + k] u =
      T.parent^[T.depth v - min (T.depth u) (T.depth v) + k] v := by
  refine ⟨min (T.depth u) (T.depth v), ?_⟩
  have hu : T.depth u ≤ T.depth u - min (T.depth u) (T.depth v) + min (T.depth u) (T.depth v) := by omega
  have hv : T.depth v ≤ T.depth v - min (T.depth u) (T.depth v) + min (T.depth u) (T.depth v) := by omega
  rw [T.iter_parent_eq_root hu, T.iter_parent_eq_root hv]

noncomputable def lcaK (u v : V) : ℕ :=
  @Nat.find (fun k => T.parent^[T.depth u - min (T.depth u) (T.depth v) + k] u =
    T.parent^[T.depth v - min (T.depth u) (T.depth v) + k] v) (Classical.decPred _) (T.lca_exists u v)

/-- Lowest common ancestor of `u` and `v`. -/
noncomputable def lca (u v : V) : V :=
  T.parent^[T.depth u - min (T.depth u) (T.depth v) + T.lcaK u v] u

theorem lca_eq_right (u v : V) :
    T.lca u v = T.parent^[T.depth v - min (T.depth u) (T.depth v) + T.lcaK u v] v :=
  @Nat.find_spec (fun k => T.parent^[T.depth u - min (T.depth u) (T.depth v) + k] u =
    T.parent^[T.depth v - min (T.depth u) (T.depth v) + k] v) (Classical.decPred _) (T.lca_exists u v)

theorem lcaK_le (u v : V) : T.lcaK u v ≤ min (T.depth u) (T.depth v) := by
  apply @Nat.find_min' (fun k => T.parent^[T.depth u - min (T.depth u) (T.depth v) + k] u =
    T.parent^[T.depth v - min (T.depth u) (T.depth v) + k] v) (Classical.decPred _) (T.lca_exists u v)
  have hu : T.depth u ≤ T.depth u - min (T.depth u) (T.depth v) + min (T.depth u) (T.depth v) := by omega
  have hv : T.depth v ≤ T.depth v - min (T.depth u) (T.depth v) + min (T.depth u) (T.depth v) := by omega
  rw [T.iter_parent_eq_root hu, T.iter_parent_eq_root hv]

theorem depth_lca (u v : V) : T.depth (T.lca u v) = min (T.depth u) (T.depth v) - T.lcaK u v := by
  have hk := T.lcaK_le u v
  unfold lca
  rw [T.depth_iter_parent]
  omega

theorem isAnc_lca_left (u v : V) : T.IsAnc (T.lca u v) u :=
  ⟨_, rfl⟩

theorem isAnc_lca_right (u v : V) : T.IsAnc (T.lca u v) v :=
  ⟨_, (T.lca_eq_right u v).symm⟩

theorem isAnc_lca_maximal {w u v : V} (hwu : T.IsAnc w u) (hwv : T.IsAnc w v) :
    T.IsAnc w (T.lca u v) := by
  have hdu := T.depth_le_of_isAnc hwu
  have hdv := T.depth_le_of_isAnc hwv
  have hk' : T.lcaK u v ≤ min (T.depth u) (T.depth v) - T.depth w := by
    apply @Nat.find_min' (fun k => T.parent^[T.depth u - min (T.depth u) (T.depth v) + k] u =
      T.parent^[T.depth v - min (T.depth u) (T.depth v) + k] v) (Classical.decPred _) (T.lca_exists u v)
    have h1 : T.depth u - min (T.depth u) (T.depth v) + (min (T.depth u) (T.depth v) - T.depth w) =
        T.depth u - T.depth w := by omega
    have h2 : T.depth v - min (T.depth u) (T.depth v) + (min (T.depth u) (T.depth v) - T.depth w) =
        T.depth v - T.depth w := by omega
    rw [h1, h2, (T.isAnc_iff.mp hwu).2, (T.isAnc_iff.mp hwv).2]
  have hdw_le : T.depth w ≤ T.depth (T.lca u v) := by
    rw [T.depth_lca]
    omega
  exact T.isAnc_linear hwu (T.isAnc_lca_left u v) hdw_le

theorem lca_comm (u v : V) : T.lca u v = T.lca v u := by
  apply T.isAnc_antisymm
  · exact T.isAnc_lca_maximal (T.isAnc_lca_right u v) (T.isAnc_lca_left u v)
  · exact T.isAnc_lca_maximal (T.isAnc_lca_right v u) (T.isAnc_lca_left v u)

theorem lca_self (u : V) : T.lca u u = u := by
  apply T.isAnc_antisymm (T.isAnc_lca_left u u)
  exact T.isAnc_lca_maximal (T.isAnc_refl u) (T.isAnc_refl u)

theorem lca_eq_left_of_isAnc {u v : V} (h : T.IsAnc u v) : T.lca u v = u :=
  T.isAnc_antisymm (T.isAnc_lca_left u v) (T.isAnc_lca_maximal (T.isAnc_refl u) h)

theorem lca_eq_right_of_isAnc {u v : V} (h : T.IsAnc v u) : T.lca u v = v := by
  rw [T.lca_comm]; exact T.lca_eq_left_of_isAnc h

/-- Tree distance between `u` and `v`. -/
noncomputable def dist (u v : V) : ℕ :=
  (T.depth u - T.depth (T.lca u v)) + (T.depth v - T.depth (T.lca u v))

theorem dist_self (u : V) : T.dist u u = 0 := by
  unfold dist; rw [T.lca_self]; omega

theorem dist_comm (u v : V) : T.dist u v = T.dist v u := by
  unfold dist; rw [T.lca_comm u v]; omega

theorem dist_eq_zero_iff {u v : V} : T.dist u v = 0 ↔ u = v := by
  constructor
  · intro h
    have hdu := T.depth_le_of_isAnc (T.isAnc_lca_left u v)
    have hdv := T.depth_le_of_isAnc (T.isAnc_lca_right u v)
    unfold dist at h
    have hu_anc : T.IsAnc u (T.lca u v) := T.isAnc_linear (T.isAnc_refl u) (T.isAnc_lca_left u v) (by omega)
    have hv_anc : T.IsAnc v (T.lca u v) := T.isAnc_linear (T.isAnc_refl v) (T.isAnc_lca_right u v) (by omega)
    have h1 := T.isAnc_antisymm (T.isAnc_lca_left u v) hu_anc
    have h2 := T.isAnc_antisymm (T.isAnc_lca_right u v) hv_anc
    exact h1.symm.trans h2
  · rintro rfl; exact T.dist_self u

theorem dist_mod_two (u v : V) : T.dist u v % 2 = (T.depth u + T.depth v) % 2 := by
  have hdu := T.depth_le_of_isAnc (T.isAnc_lca_left u v)
  have hdv := T.depth_le_of_isAnc (T.isAnc_lca_right u v)
  unfold dist
  omega

theorem dist_of_isAnc {x y : V} (h : T.IsAnc x y) : T.dist x y = T.depth y - T.depth x := by
  unfold dist
  rw [T.lca_eq_left_of_isAnc h]
  omega

private theorem lca_triple_top (a b c : V)
    (h13 : T.depth (T.lca a b) ≤ T.depth (T.lca a c))
    (h23 : T.depth (T.lca b c) ≤ T.depth (T.lca a c)) :
    T.lca a b = T.lca b c ∧ T.IsAnc (T.lca a b) (T.lca a c) := by
  set w₁ := T.lca a b
  set w₂ := T.lca b c
  set w₃ := T.lca a c
  have h13_anc : T.IsAnc w₁ w₃ := T.isAnc_linear (T.isAnc_lca_left a b) (T.isAnc_lca_left a c) h13
  have h23_anc : T.IsAnc w₂ w₃ := T.isAnc_linear (T.isAnc_lca_right b c) (T.isAnc_lca_right a c) h23
  have h12 : T.IsAnc w₁ w₂ :=
    T.isAnc_lca_maximal (T.isAnc_lca_right a b) (T.isAnc_trans h13_anc (T.isAnc_lca_right a c))
  have h21 : T.IsAnc w₂ w₁ :=
    T.isAnc_lca_maximal (T.isAnc_trans h23_anc (T.isAnc_lca_left a c)) (T.isAnc_lca_left b c)
  exact ⟨T.isAnc_antisymm h12 h21, h13_anc⟩

theorem lca_triple (a b c : V) :
    (T.lca a b = T.lca b c ∧ T.IsAnc (T.lca a b) (T.lca a c)) ∨
    (T.lca a b = T.lca a c ∧ T.IsAnc (T.lca a b) (T.lca b c)) ∨
    (T.lca b c = T.lca a c ∧ T.IsAnc (T.lca b c) (T.lca a b)) := by
  rcases le_total (T.depth (T.lca a b)) (T.depth (T.lca a c)) with h13 | h31
  · rcases le_total (T.depth (T.lca b c)) (T.depth (T.lca a c)) with h23 | h32
    · exact Or.inl (T.lca_triple_top a b c h13 h23)
    · have h := T.lca_triple_top b a c
        (by rw [T.lca_comm b a]; exact h13.trans h32) h32
      rw [T.lca_comm b a] at h
      exact Or.inr (Or.inl h)
  · rcases le_total (T.depth (T.lca b c)) (T.depth (T.lca a b)) with h21 | h12
    · have h := T.lca_triple_top b c a (by rw [T.lca_comm b a]; exact h21)
        (by rw [T.lca_comm c a, T.lca_comm b a]; exact h31)
      rw [T.lca_comm c a, T.lca_comm b a] at h
      exact Or.inr (Or.inr h)
    · have h := T.lca_triple_top b a c
        (by rw [T.lca_comm b a]; exact h12) (h31.trans h12)
      rw [T.lca_comm b a] at h
      exact Or.inr (Or.inl h)

theorem dist_triangle (a b c : V) : T.dist a c ≤ T.dist a b + T.dist b c := by
  have h1a := T.depth_le_of_isAnc (T.isAnc_lca_left a b)
  have h1b := T.depth_le_of_isAnc (T.isAnc_lca_right a b)
  have h2b := T.depth_le_of_isAnc (T.isAnc_lca_left b c)
  have h2c := T.depth_le_of_isAnc (T.isAnc_lca_right b c)
  have h3a := T.depth_le_of_isAnc (T.isAnc_lca_left a c)
  have h3c := T.depth_le_of_isAnc (T.isAnc_lca_right a c)
  unfold dist
  rcases T.lca_triple a b c with ⟨heq, hanc⟩ | ⟨heq, hanc⟩ | ⟨heq, hanc⟩
  · have hd := T.depth_le_of_isAnc hanc
    rw [heq] at h1a h1b hd ⊢
    omega
  · have hd := T.depth_le_of_isAnc hanc
    rw [heq] at h1a h1b hd ⊢
    omega
  · have hd := T.depth_le_of_isAnc hanc
    rw [heq] at h2b h2c hd ⊢
    omega

theorem dist_eq_one_iff_adj {u v : V} : T.dist u v = 1 ↔ T.Adj u v := by
  constructor
  · intro h
    set w := T.lca u v
    have hdu := T.depth_le_of_isAnc (T.isAnc_lca_left u v)
    have hdv := T.depth_le_of_isAnc (T.isAnc_lca_right u v)
    unfold dist at h
    rcases (by dsimp only [w]; omega :
        (T.depth u = T.depth w + 1 ∧ T.depth v = T.depth w) ∨
        (T.depth v = T.depth w + 1 ∧ T.depth u = T.depth w)) with ⟨hu1, hv0⟩ | ⟨hv1, hu0⟩
    · have hu_ne : u ≠ T.root := by intro hr; rw [hr, T.depth_root] at hu1; omega
      have hwu : T.parent^[T.depth u - T.depth w] u = w := (T.isAnc_iff.mp (T.isAnc_lca_left u v)).2
      have hdiff : T.depth u - T.depth w = 1 := by omega
      rw [hdiff, Function.iterate_one] at hwu
      have hwv : w = v := T.isAnc_antisymm (T.isAnc_lca_right u v)
        (T.isAnc_linear (T.isAnc_refl v) (T.isAnc_lca_right u v) hv0.le)
      exact Or.inl ⟨hu_ne, hwu.trans hwv⟩
    · have hv_ne : v ≠ T.root := by intro hr; rw [hr, T.depth_root] at hv1; omega
      have hwv : T.parent^[T.depth v - T.depth w] v = w := (T.isAnc_iff.mp (T.isAnc_lca_right u v)).2
      have hdiff : T.depth v - T.depth w = 1 := by omega
      rw [hdiff, Function.iterate_one] at hwv
      have hwu : w = u := T.isAnc_antisymm (T.isAnc_lca_left u v)
        (T.isAnc_linear (T.isAnc_refl u) (T.isAnc_lca_left u v) hu0.le)
      exact Or.inr ⟨hv_ne, hwv.trans hwu⟩
  · rintro (⟨hu, hpu⟩ | ⟨hv, hpv⟩)
    · have hanc : T.IsAnc v u := ⟨1, by simpa using hpu⟩
      rw [T.dist_comm, T.dist_of_isAnc hanc]
      have := T.depth_parent u hu
      rw [hpu] at this
      omega
    · have hanc : T.IsAnc u v := ⟨1, by simpa using hpv⟩
      rw [T.dist_of_isAnc hanc]
      have := T.depth_parent v hv
      rw [hpv] at this
      omega

/-- Point at distance `k` from `u` along the geodesic from `u` to `v`. -/
noncomputable def geodPoint (u v : V) (k : ℕ) : V :=
  if k ≤ T.depth u - T.depth (T.lca u v) then
    T.parent^[k] u
  else
    T.parent^[T.depth v - T.depth (T.lca u v) - (k - (T.depth u - T.depth (T.lca u v)))] v

theorem geodPoint_at_split (u v : V) :
    T.parent^[T.depth u - T.depth (T.lca u v)] u = T.lca u v ∧
    T.parent^[T.depth v - T.depth (T.lca u v)] v = T.lca u v :=
  ⟨(T.isAnc_iff.mp (T.isAnc_lca_left u v)).2, (T.isAnc_iff.mp (T.isAnc_lca_right u v)).2⟩

theorem dist_geodPoint_le (u v : V) {k₁ k₂ : ℕ} (h12 : k₁ ≤ k₂) (h2 : k₂ ≤ T.dist u v) :
    T.dist (T.geodPoint u v k₁) (T.geodPoint u v k₂) = k₂ - k₁ := by
  set w := T.lca u v
  set d₁ := T.depth u - T.depth w
  set d₂ := T.depth v - T.depth w
  have hdu := T.depth_le_of_isAnc (T.isAnc_lca_left u v)
  have hdv := T.depth_le_of_isAnc (T.isAnc_lca_right u v)
  unfold dist at h2
  by_cases hk2 : k₂ ≤ d₁
  · have hk1 : k₁ ≤ d₁ := h12.trans hk2
    have hp1 : T.geodPoint u v k₁ = T.parent^[k₁] u := if_pos hk1
    have hp2 : T.geodPoint u v k₂ = T.parent^[k₂] u := if_pos hk2
    rw [hp1, hp2]
    have hanc : T.IsAnc (T.parent^[k₂] u) (T.parent^[k₁] u) := by
      refine ⟨k₂ - k₁, ?_⟩
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel h12]
    rw [T.dist_comm, T.dist_of_isAnc hanc, T.depth_iter_parent, T.depth_iter_parent]
    omega
  · by_cases hk1 : k₁ ≤ d₁
    · have hp1 : T.geodPoint u v k₁ = T.parent^[k₁] u := if_pos hk1
      have hp2 : T.geodPoint u v k₂ = T.parent^[d₂ - (k₂ - d₁)] v := if_neg hk2
      rw [hp1, hp2]
      have h1u : T.IsAnc (T.parent^[k₁] u) u := ⟨k₁, rfl⟩
      have hw1 : T.IsAnc w (T.parent^[k₁] u) :=
        T.isAnc_linear (T.isAnc_lca_left u v) h1u
          (by rw [T.depth_iter_parent]; dsimp only [w, d₁] at hk1 ⊢; omega)
      have h2v : T.IsAnc (T.parent^[d₂ - (k₂ - d₁)] v) v := ⟨_, rfl⟩
      have hw2 : T.IsAnc w (T.parent^[d₂ - (k₂ - d₁)] v) :=
        T.isAnc_linear (T.isAnc_lca_right u v) h2v
          (by rw [T.depth_iter_parent]; dsimp only [w, d₁, d₂] at h2 hk2 ⊢; omega)
      have hlca : T.lca (T.parent^[k₁] u) (T.parent^[d₂ - (k₂ - d₁)] v) = w := by
        apply T.isAnc_antisymm
        · exact T.isAnc_lca_maximal (T.isAnc_trans (T.isAnc_lca_left _ _) h1u)
            (T.isAnc_trans (T.isAnc_lca_right _ _) h2v)
        · exact T.isAnc_lca_maximal hw1 hw2
      unfold dist
      rw [hlca, T.depth_iter_parent, T.depth_iter_parent]
      dsimp only [w, d₁, d₂] at hk1 hk2 h2 ⊢
      omega
    · have hp1 : T.geodPoint u v k₁ = T.parent^[d₂ - (k₁ - d₁)] v := if_neg hk1
      have hp2 : T.geodPoint u v k₂ = T.parent^[d₂ - (k₂ - d₁)] v := if_neg hk2
      rw [hp1, hp2]
      have hanc : T.IsAnc (T.parent^[d₂ - (k₁ - d₁)] v) (T.parent^[d₂ - (k₂ - d₁)] v) := by
        refine ⟨(d₂ - (k₁ - d₁)) - (d₂ - (k₂ - d₁)), ?_⟩
        rw [← Function.iterate_add_apply]
        have hsub : (d₂ - (k₁ - d₁)) - (d₂ - (k₂ - d₁)) + (d₂ - (k₂ - d₁)) = d₂ - (k₁ - d₁) := by
          dsimp only [w, d₁, d₂] at hk1 hk2 h2
          omega
        rw [hsub]
      rw [T.dist_of_isAnc hanc, T.depth_iter_parent, T.depth_iter_parent]
      dsimp only [w, d₁, d₂] at hk1 hk2 h2 ⊢
      omega

theorem geodPoint_zero (u v : V) : T.geodPoint u v 0 = u := by
  unfold geodPoint
  simp

theorem geodPoint_dist (u v : V) : T.geodPoint u v (T.dist u v) = v := by
  unfold geodPoint dist
  by_cases h : T.depth u - T.depth (T.lca u v) + (T.depth v - T.depth (T.lca u v)) ≤
      T.depth u - T.depth (T.lca u v)
  · have hv : T.depth v - T.depth (T.lca u v) = 0 := by omega
    rw [if_pos h]
    have hdu := T.depth_le_of_isAnc (T.isAnc_lca_left u v)
    have hdv := T.depth_le_of_isAnc (T.isAnc_lca_right u v)
    have hadd : T.depth u - T.depth (T.lca u v) + 0 = T.depth u - T.depth (T.lca u v) := by omega
    rw [hv, hadd, (T.geodPoint_at_split u v).1]
    exact T.isAnc_antisymm (T.isAnc_lca_right u v)
      (T.isAnc_linear (T.isAnc_refl v) (T.isAnc_lca_right u v) (by omega))
  · rw [if_neg h]
    have hzero : T.depth v - T.depth (T.lca u v) -
        ((T.depth u - T.depth (T.lca u v) + (T.depth v - T.depth (T.lca u v))) -
          (T.depth u - T.depth (T.lca u v))) = 0 := by omega
    rw [hzero, Function.iterate_zero_apply]

theorem dist_geodPoint_left (u v : V) {k : ℕ} (hk : k ≤ T.dist u v) :
    T.dist u (T.geodPoint u v k) = k := by
  simpa [T.geodPoint_zero] using T.dist_geodPoint_le u v (Nat.zero_le k) hk

theorem dist_geodPoint_right (u v : V) {k : ℕ} (hk : k ≤ T.dist u v) :
    T.dist (T.geodPoint u v k) v = T.dist u v - k := by
  simpa [T.geodPoint_dist] using T.dist_geodPoint_le u v hk (le_refl _)

theorem adj_geodPoint (u v : V) {k : ℕ} (hk : k < T.dist u v) :
    T.Adj (T.geodPoint u v k) (T.geodPoint u v (k + 1)) := by
  rw [← T.dist_eq_one_iff_adj]
  simpa using T.dist_geodPoint_le u v (Nat.le_succ k) hk

theorem geodPoint_unique {u v w : V} (hsum : T.dist u w + T.dist w v = T.dist u v) :
    w = T.geodPoint u v (T.dist u w) := by
  have hw_anc_and_branch : T.IsAnc (T.lca u v) w ∧ (T.IsAnc w u ∨ T.IsAnc w v) := by
    have ha_u := T.depth_le_of_isAnc (T.isAnc_lca_left u w)
    have ha_w := T.depth_le_of_isAnc (T.isAnc_lca_right u w)
    have hb_w := T.depth_le_of_isAnc (T.isAnc_lca_left w v)
    have hb_v := T.depth_le_of_isAnc (T.isAnc_lca_right w v)
    have hc_u := T.depth_le_of_isAnc (T.isAnc_lca_left u v)
    have hc_v := T.depth_le_of_isAnc (T.isAnc_lca_right u v)
    rcases T.lca_triple u w v with ⟨hab, hac⟩ | ⟨hac, hab⟩ | ⟨hbc, hba⟩
    · have hda := T.depth_le_of_isAnc hac
      have hdw_eq : T.depth w = T.depth (T.lca u w) ∧ T.depth (T.lca u v) = T.depth (T.lca u w) := by
        have hs := hsum
        unfold dist at hs
        rw [← hab] at hb_w hb_v hs
        omega
      have hw_lca : w = T.lca w v := T.isAnc_antisymm
        (T.isAnc_linear (T.isAnc_refl w) (T.isAnc_lca_left w v) (by rw [← hab]; exact hdw_eq.1.le))
        (T.isAnc_lca_left w v)
      have hcb_eq : T.lca u v = T.lca u w := T.isAnc_antisymm
        (T.isAnc_linear (T.isAnc_lca_left u v) (T.isAnc_lca_left u w) hdw_eq.2.le) hac
      have hanc' : T.IsAnc (T.lca u v) w := by
        have heq : T.lca u v = w := calc
          T.lca u v = T.lca u w := hcb_eq
          _ = T.lca w v := hab
          _ = w := hw_lca.symm
        rw [heq]; exact T.isAnc_refl w
      exact ⟨hanc', Or.inr (by rw [hw_lca]; exact T.isAnc_lca_right w v)⟩
    · have hdb := T.depth_le_of_isAnc hab
      have hdw_eq : T.depth w = T.depth (T.lca w v) := by
        have hs := hsum
        unfold dist at hs
        rw [← hac] at hc_u hc_v hs
        omega
      have hw_eq : w = T.lca w v := T.isAnc_antisymm
        (T.isAnc_linear (T.isAnc_refl w) (T.isAnc_lca_left w v) hdw_eq.le)
        (T.isAnc_lca_left w v)
      exact ⟨T.isAnc_trans (by rw [← hac]; exact hab) (by rw [← hw_eq]; exact T.isAnc_refl w),
        Or.inr (by rw [hw_eq]; exact T.isAnc_lca_right w v)⟩
    · have hda := T.depth_le_of_isAnc hba
      have hdw_eq : T.depth w = T.depth (T.lca u w) := by
        have hs := hsum
        unfold dist at hs
        rw [← hbc] at hc_u hc_v hs
        omega
      have hw_eq : w = T.lca u w := T.isAnc_antisymm
        (T.isAnc_linear (T.isAnc_refl w) (T.isAnc_lca_right u w) hdw_eq.le)
        (T.isAnc_lca_right u w)
      exact ⟨T.isAnc_trans (by rw [← hbc]; exact hba) (by rw [← hw_eq]; exact T.isAnc_refl w),
        Or.inl (by rw [hw_eq]; exact T.isAnc_lca_left u w)⟩
  rcases hw_anc_and_branch with ⟨hanc_uv, hwu | hwv⟩
  · have hk : T.dist u w = T.depth u - T.depth w := by rw [T.dist_comm, T.dist_of_isAnc hwu]
    have hdw_ge := T.depth_le_of_isAnc hanc_uv
    have hdu := T.depth_le_of_isAnc (T.isAnc_lca_left u v)
    unfold geodPoint
    rw [if_pos (by omega), hk, (T.isAnc_iff.mp hwu).2]
  · have hkv : T.dist w v = T.depth v - T.depth w := T.dist_of_isAnc hwv
    have hdw_ge := T.depth_le_of_isAnc hanc_uv
    have hdu := T.depth_le_of_isAnc (T.isAnc_lca_left u v)
    have hdv := T.depth_le_of_isAnc (T.isAnc_lca_right u v)
    have hdw_v := T.depth_le_of_isAnc hwv
    have hlca_uw : T.lca u w = T.lca u v := by
      apply T.isAnc_antisymm
      · exact T.isAnc_lca_maximal (T.isAnc_lca_left u w) (T.isAnc_trans (T.isAnc_lca_right u w) hwv)
      · exact T.isAnc_lca_maximal (T.isAnc_lca_left u v) hanc_uv
    have hduw : T.dist u w = (T.depth u - T.depth (T.lca u v)) + (T.depth w - T.depth (T.lca u v)) := by
      unfold dist; rw [hlca_uw]
    have hduv : T.dist u v = (T.depth u - T.depth (T.lca u v)) + (T.depth v - T.depth (T.lca u v)) := rfl
    have hdv_eq : T.depth v - T.depth (T.lca u v) - (T.dist u w - (T.depth u - T.depth (T.lca u v))) =
        T.depth v - T.depth w := by omega
    by_cases hk : T.dist u w ≤ T.depth u - T.depth (T.lca u v)
    · have hk_eq : T.dist u w = T.depth u - T.depth (T.lca u v) := by omega
      have hdw_eq : T.depth w = T.depth (T.lca u v) := by omega
      have hw_eq : w = T.lca u v := T.isAnc_antisymm
        (T.isAnc_linear hwv (T.isAnc_lca_right u v) hdw_eq.le) hanc_uv
      unfold geodPoint
      rw [if_pos hk, hk_eq, (T.geodPoint_at_split u v).1, hw_eq]
    · unfold geodPoint
      rw [if_neg hk, hdv_eq, (T.isAnc_iff.mp hwv).2]

theorem dist_eq_of_adj_equiv (f : Equiv.Perm V) (hf : ∀ x y : V, T.Adj x y → T.Adj (f x) (f y))
    (hf_inv : ∀ x y : V, T.Adj x y → T.Adj (f⁻¹ x) (f⁻¹ y)) (u v : V) :
    T.dist (f u) (f v) = T.dist u v := by
  have hle : ∀ (g : Equiv.Perm V), (∀ x y : V, T.Adj x y → T.Adj (g x) (g y)) →
      ∀ a b : V, T.dist (g a) (g b) ≤ T.dist a b := by
    intro g hg a b
    have hind : ∀ n : ℕ, ∀ x y : V, T.dist x y = n → T.dist (g x) (g y) ≤ n := by
      intro n
      induction n with
      | zero =>
        intro x y hxy
        rw [(T.dist_eq_zero_iff).mp hxy, T.dist_self]
      | succ n ih =>
        intro x y hxy
        let z := T.geodPoint x y n
        have hxz : T.dist x z = n := T.dist_geodPoint_left x y (by omega)
        have hzy : T.Adj z y := by
          have := T.adj_geodPoint x y (by omega : n < T.dist x y)
          rwa [show T.geodPoint x y (n + 1) = y by rw [← hxy, T.geodPoint_dist]] at this
        have hgz : T.dist (g x) (g z) ≤ n := ih x z hxz
        have hzy' : T.dist (g z) (g y) = 1 := T.dist_eq_one_iff_adj.mpr (hg z y hzy)
        calc T.dist (g x) (g y) ≤ T.dist (g x) (g z) + T.dist (g z) (g y) := T.dist_triangle _ _ _
          _ ≤ n + 1 := by omega
    exact hind (T.dist a b) a b rfl
  apply le_antisymm (hle f hf u v)
  have hback := hle f⁻¹ hf_inv (f u) (f v)
  have hfu : f⁻¹ (f u) = u := by rw [Equiv.Perm.inv_def]; exact f.symm_apply_apply u
  have hfv : f⁻¹ (f v) = v := by rw [Equiv.Perm.inv_def]; exact f.symm_apply_apply v
  rwa [hfu, hfv] at hback

/-- Median vertex of three vertices `a, b, c` in a rooted tree. -/
noncomputable def med (a b c : V) : V :=
  let w₁ := T.lca a b
  let w₂ := T.lca b c
  let w₃ := T.lca a c
  if T.depth w₂ ≤ T.depth w₁ ∧ T.depth w₃ ≤ T.depth w₁ then w₁
  else if T.depth w₃ ≤ T.depth w₂ then w₂
  else w₃

theorem med_spec (a b c : V) :
    T.dist a (T.med a b c) + T.dist (T.med a b c) b = T.dist a b ∧
    T.dist b (T.med a b c) + T.dist (T.med a b c) c = T.dist b c ∧
    T.dist a (T.med a b c) + T.dist (T.med a b c) c = T.dist a c := by
  set w₁ := T.lca a b
  set w₂ := T.lca b c
  set w₃ := T.lca a c
  have hcalc_side : ∀ (x y z w0 w : V), w = T.lca x z → w0 = T.lca x y → w0 = T.lca y z → T.IsAnc w0 w →
      T.dist x w + T.dist w y = T.dist x y := by
    intro x y z w0 w hwxz hwxy hwyz hanc
    have hlca_wy : T.lca w y = w0 := by
      apply T.isAnc_antisymm
      · rw [hwyz]
        exact T.isAnc_lca_maximal (T.isAnc_lca_right w y)
          (T.isAnc_trans (T.isAnc_lca_left w y) (by rw [hwxz]; exact T.isAnc_lca_right x z))
      · apply T.isAnc_lca_maximal hanc
        rw [hwxy]; exact T.isAnc_lca_right x y
    have hdxw : T.dist x w = T.depth x - T.depth w := by
      rw [T.dist_comm, T.dist_of_isAnc (by rw [hwxz]; exact T.isAnc_lca_left x z)]
    have hdw_ge := T.depth_le_of_isAnc hanc
    have hdx_ge : T.depth w ≤ T.depth x := T.depth_le_of_isAnc (by rw [hwxz]; exact T.isAnc_lca_left x z)
    have hdy_ge : T.depth w0 ≤ T.depth y := T.depth_le_of_isAnc (by rw [hwxy]; exact T.isAnc_lca_right x y)
    have hdx0_ge : T.depth w0 ≤ T.depth x := hdw_ge.trans hdx_ge
    rw [hdxw]
    unfold dist
    rw [hlca_wy, ← hwxy]
    omega
  have hlca_sum : ∀ {x y : V}, T.dist x (T.lca x y) + T.dist (T.lca x y) y = T.dist x y := fun {x y} => by
    rw [T.dist_comm x (T.lca x y), T.dist_of_isAnc (T.isAnc_lca_left x y),
      T.dist_of_isAnc (T.isAnc_lca_right x y)]
    rfl
  unfold med
  dsimp only [w₁, w₂, w₃]
  by_cases h1 : T.depth (T.lca b c) ≤ T.depth (T.lca a b) ∧ T.depth (T.lca a c) ≤ T.depth (T.lca a b)
  · rw [if_pos h1]
    rcases T.lca_triple a b c with ⟨hab, hac⟩ | ⟨hac, hab⟩ | ⟨hbc, hba⟩
    · have hw13 : T.lca a b = T.lca a c := T.isAnc_antisymm hac
        (T.isAnc_linear (T.isAnc_lca_left a c) (T.isAnc_lca_left a b) h1.2)
      refine ⟨hlca_sum, ?_, ?_⟩
      · rw [hab]; exact hlca_sum
      · rw [hw13]; exact hlca_sum
    · have hw12 : T.lca a b = T.lca b c := T.isAnc_antisymm hab
        (T.isAnc_linear (T.isAnc_lca_left b c) (T.isAnc_lca_right a b) h1.1)
      refine ⟨hlca_sum, ?_, ?_⟩
      · rw [hw12]; exact hlca_sum
      · rw [hac]; exact hlca_sum
    · refine ⟨hlca_sum, ?_, ?_⟩
      · exact hcalc_side b c a (T.lca b c) (T.lca a b) (T.lca_comm a b) rfl (hbc.trans (T.lca_comm a c)) hba
      · exact hcalc_side a c b (T.lca a c) (T.lca a b) rfl rfl (hbc.symm.trans (T.lca_comm b c)) (by rw [← hbc]; exact hba)
  · rw [if_neg h1]
    by_cases h2 : T.depth (T.lca a c) ≤ T.depth (T.lca b c)
    · rw [if_pos h2]
      have h12_lt : T.depth (T.lca a b) < T.depth (T.lca b c) := by
        by_contra hle; push Not at hle
        exact h1 ⟨hle, h2.trans hle⟩
      rcases T.lca_triple a b c with ⟨hab, _⟩ | ⟨hac, hab⟩ | ⟨hbc, hba⟩
      · exact absurd (hab ▸ h12_lt) (lt_irrefl _)
      · refine ⟨?_, hlca_sum, ?_⟩
        · have h := hcalc_side b a c (T.lca a b) (T.lca b c) rfl (T.lca_comm a b) hac hab
          rwa [T.dist_comm b (T.lca b c), T.dist_comm (T.lca b c) a, add_comm, T.dist_comm b a] at h
        · have h := hcalc_side c a b (T.lca a c) (T.lca b c) (T.lca_comm b c) (T.lca_comm a c) hac.symm (by rw [← hac]; exact hab)
          rwa [T.dist_comm c (T.lca b c), T.dist_comm (T.lca b c) a, add_comm, T.dist_comm c a] at h
      · have hw12 : T.lca a b = T.lca b c := T.isAnc_antisymm
          (T.isAnc_linear (T.isAnc_lca_right a b) (T.isAnc_lca_left b c) h12_lt.le) hba
        exact absurd (hw12 ▸ h12_lt) (lt_irrefl _)
    · rw [if_neg h2]
      have h13_lt : T.depth (T.lca a b) < T.depth (T.lca a c) := by
        push Not at h2
        by_contra hle; push Not at hle
        exact h1 ⟨(h2.le).trans hle, hle⟩
      have h23_lt : T.depth (T.lca b c) < T.depth (T.lca a c) := Nat.lt_of_not_le h2
      rcases T.lca_triple a b c with ⟨hab, hac⟩ | ⟨hac, _⟩ | ⟨hbc, _⟩
      · refine ⟨?_, ?_, hlca_sum⟩
        · exact hcalc_side a b c (T.lca a b) (T.lca a c) rfl rfl hab hac
        · have h := hcalc_side c b a (T.lca b c) (T.lca a c) (T.lca_comm a c) (T.lca_comm b c)
            (hab.symm.trans (T.lca_comm a b)) (by rw [← hab]; exact hac)
          rwa [T.dist_comm c (T.lca a c), T.dist_comm (T.lca a c) b, add_comm, T.dist_comm c b] at h
      · exact absurd (hac ▸ h13_lt) (lt_irrefl _)
      · exact absurd (hbc ▸ h23_lt) (lt_irrefl _)

end RootedTree

/-- Fixed-point theorem for strong boundedness groups acting on rooted trees without inversions. -/
theorem fixed_vertex_of_strong_boundedness {Γ V : Type} [Group Γ] (T : RootedTree V)
    (hSB : HasStrongBoundedness Γ)
    (act : Γ →* Equiv.Perm V)
    (hAdj : ∀ g : Γ, ∀ u v : V, T.Adj u v → T.Adj (act g u) (act g v))
    (hPar : ∀ g : Γ, ∀ v : V, T.depth (act g v) % 2 = T.depth v % 2) :
    ∃ v : V, ∀ g : Γ, act g v = v := by
  have hisom : ∀ g : Γ, ∀ u v : V, T.dist (act g u) (act g v) = T.dist u v := fun g u v => by
    apply T.dist_eq_of_adj_equiv (act g) (hAdj g)
    intro x y hxy
    have heq : (act g)⁻¹ = act g⁻¹ := (map_inv act g).symm
    rw [heq]
    exact hAdj g⁻¹ x y hxy
  let U : ℕ → Set Γ := fun n => { g : Γ | T.dist T.root (act g T.root) ≤ 2 ^ n }
  have hU0 : (1 : Γ) ∈ U 0 := by simp [U, T.dist_self]
  have hUinv : ∀ n g, g ∈ U n → g⁻¹ ∈ U n := fun n g hg => by
    change T.dist T.root (act g⁻¹ T.root) ≤ 2 ^ n
    calc T.dist T.root (act g⁻¹ T.root)
        = T.dist (act g T.root) (act g (act g⁻¹ T.root)) := (hisom g T.root (act g⁻¹ T.root)).symm
      _ = T.dist (act g T.root) T.root := by
          have : act g (act g⁻¹ T.root) = T.root := by
            change (act g * act g⁻¹) T.root = T.root
            rw [← map_mul, mul_inv_cancel, map_one, Equiv.Perm.one_apply]
          rw [this]
      _ = T.dist T.root (act g T.root) := T.dist_comm _ _
      _ ≤ 2 ^ n := hg
  have hUmul : ∀ n g h, g ∈ U n → h ∈ U n → g * h ∈ U (n + 1) := fun n g h hg hh => by
    change T.dist T.root (act (g * h) T.root) ≤ 2 ^ (n + 1)
    calc T.dist T.root (act (g * h) T.root)
        = T.dist T.root (act g (act h T.root)) := by rw [map_mul, Equiv.Perm.mul_apply]
      _ ≤ T.dist T.root (act g T.root) + T.dist (act g T.root) (act g (act h T.root)) :=
          T.dist_triangle _ _ _
      _ = T.dist T.root (act g T.root) + T.dist T.root (act h T.root) := by rw [hisom]
      _ ≤ 2 ^ n + 2 ^ n := add_le_add hg hh
      _ = 2 ^ (n + 1) := by ring
  have hUcov : ∀ g : Γ, ∃ n, g ∈ U n := fun g =>
    ⟨T.dist T.root (act g T.root), Nat.lt_two_pow_self.le⟩
  rcases hSB U hU0 hUinv hUmul hUcov with ⟨N, hN⟩
  let O : Set V := Set.range (fun g : Γ => act g T.root)
  have hO_bound : ∀ x ∈ O, ∀ y ∈ O, T.dist x y ≤ 2 * 2 ^ N := by
    rintro _ ⟨g, rfl⟩ _ ⟨h, rfl⟩
    calc T.dist (act g T.root) (act h T.root)
        ≤ T.dist (act g T.root) T.root + T.dist T.root (act h T.root) := T.dist_triangle _ _ _
      _ = T.dist T.root (act g T.root) + T.dist T.root (act h T.root) := by rw [T.dist_comm]
      _ ≤ 2 ^ N + 2 ^ N := add_le_add (hN g) (hN h)
      _ = 2 * 2 ^ N := by ring
  let P : ℕ → Prop := fun k => ∃ x ∈ O, ∃ y ∈ O, T.dist x y = 2 * 2 ^ N - k
  have hP_ex : ∃ k, P k := ⟨2 * 2 ^ N, T.root, ⟨1, by simp⟩, T.root, ⟨1, by simp⟩, by simp [T.dist_self]⟩
  let k₀ := @Nat.find P (Classical.decPred _) hP_ex
  rcases @Nat.find_spec P (Classical.decPred _) hP_ex with ⟨x₀, hx₀, y₀, hy₀, hD⟩
  let D := 2 * 2 ^ N - k₀
  have hD_max : ∀ x ∈ O, ∀ y ∈ O, T.dist x y ≤ D := by
    intro x hx y hy
    by_contra hgt
    push Not at hgt
    have hk_lt : 2 * 2 ^ N - T.dist x y < k₀ := by
      have hb := hO_bound x hx y hy
      change D < T.dist x y at hgt
      dsimp [D] at hgt
      omega
    have hk_sat : P (2 * 2 ^ N - T.dist x y) := by
      refine ⟨x, hx, y, hy, ?_⟩
      have hb := hO_bound x hx y hy
      omega
    exact @Nat.find_min P (Classical.decPred _) hP_ex _ hk_lt hk_sat
  have hD_even : D % 2 = 0 := by
    rcases hx₀ with ⟨gx, rfl⟩
    rcases hy₀ with ⟨gy, rfl⟩
    change T.dist (act gx T.root) (act gy T.root) = D at hD
    rw [← hD, T.dist_mod_two, Nat.add_mod, hPar gx T.root, hPar gy T.root]
    omega
  let r := D / 2
  have hD_eq : D = 2 * r := by omega
  let m := T.geodPoint x₀ y₀ r
  have hm_dist : ∀ z ∈ O, T.dist m z ≤ r := fun z hz => by
    let p := T.med x₀ y₀ z
    have hp := T.med_spec x₀ y₀ z
    have hzx : T.dist z x₀ ≤ 2 * r := hD_eq ▸ hD_max z hz x₀ hx₀
    have hzy : T.dist z y₀ ≤ 2 * r := hD_eq ▸ hD_max z hz y₀ hy₀
    have hxy : T.dist x₀ y₀ = 2 * r := hD.trans hD_eq
    have hpx_py : T.dist x₀ p + T.dist p y₀ = 2 * r := hxy ▸ hp.1
    have hp_geod : p = T.geodPoint x₀ y₀ (T.dist x₀ p) := T.geodPoint_unique hp.1
    by_cases hpr : T.dist x₀ p ≤ r
    · have hpm : T.dist p m = r - T.dist x₀ p := by
        conv_lhs => rw [hp_geod]
        exact T.dist_geodPoint_le x₀ y₀ hpr (by omega)
      have hpz : T.dist p z ≤ T.dist x₀ p := by
        have h1 : T.dist y₀ p + T.dist p z = T.dist y₀ z := hp.2.1
        have h2 : T.dist y₀ p = T.dist p y₀ := T.dist_comm _ _
        have h3 : T.dist y₀ z = T.dist z y₀ := T.dist_comm _ _
        omega
      calc T.dist m z ≤ T.dist m p + T.dist p z := T.dist_triangle _ _ _
        _ = T.dist p m + T.dist p z := by rw [T.dist_comm]
        _ ≤ (r - T.dist x₀ p) + T.dist x₀ p := add_le_add hpm.le hpz
        _ = r := by omega
    · push Not at hpr
      have hmp : T.dist m p = T.dist x₀ p - r := by
        conv_lhs => rw [hp_geod]
        exact T.dist_geodPoint_le x₀ y₀ hpr.le (by omega)
      have hpz : T.dist p z ≤ 2 * r - T.dist x₀ p := by
        have h1 : T.dist x₀ p + T.dist p z = T.dist x₀ z := hp.2.2
        have h2 : T.dist x₀ z = T.dist z x₀ := T.dist_comm _ _
        omega
      calc T.dist m z ≤ T.dist m p + T.dist p z := T.dist_triangle _ _ _
        _ ≤ (T.dist x₀ p - r) + (2 * r - T.dist x₀ p) := add_le_add hmp.le hpz
        _ = r := by omega
  have hm_uniq : ∀ m' : V, (∀ z ∈ O, T.dist m' z ≤ r) → m' = m := fun m' hm' => by
    have hx := hm' x₀ hx₀
    have hy := hm' y₀ hy₀
    have hxy : T.dist x₀ y₀ = 2 * r := hD.trans hD_eq
    have htri : T.dist x₀ y₀ ≤ T.dist x₀ m' + T.dist m' y₀ := T.dist_triangle _ _ _
    have hx' : T.dist x₀ m' = r := by rw [T.dist_comm] at hx; omega
    have hsum : T.dist x₀ m' + T.dist m' y₀ = T.dist x₀ y₀ := by omega
    calc m' = T.geodPoint x₀ y₀ (T.dist x₀ m') := T.geodPoint_unique hsum
      _ = m := by rw [hx']
  refine ⟨m, fun g => ?_⟩
  apply hm_uniq (act g m)
  rintro z ⟨gz, rfl⟩
  have hginv : act g⁻¹ (act gz T.root) ∈ O := ⟨g⁻¹ * gz, by dsimp only; rw [map_mul, Equiv.Perm.mul_apply]⟩
  calc T.dist (act g m) (act gz T.root)
      = T.dist (act g m) (act g (act g⁻¹ (act gz T.root))) := by
          have : act g (act g⁻¹ (act gz T.root)) = act gz T.root := by
            change (act g * act g⁻¹) (act gz T.root) = _
            rw [← map_mul, mul_inv_cancel, map_one, Equiv.Perm.one_apply]
          rw [this]
    _ = T.dist m (act g⁻¹ (act gz T.root)) := hisom g m _
    _ ≤ r := hm_dist _ hginv

end Section4_Trees

section Section5_StarGroup

/-- Generators of the amalgamated star of groups `G₀` and `(G i)_{i : I}` over `(H i)`. -/
abbrev StarGen {I : Type} (G₀ : Type) (G : I → Type) : Type :=
  G₀ ⊕ Σ i : I, G i

/-- Elementary congruence step for the amalgamated star presentation. -/
inductive StarStep {I : Type} (G₀ : Type) (G H : I → Type)
    [Group G₀] [∀ i, Group (G i)] [∀ i, Group (H i)]
    (α : ∀ i, H i →* G₀) (β : ∀ i, H i →* G i) :
    List (StarGen G₀ G) → List (StarGen G₀ G) → Prop
  | mul₀ (u v : List (StarGen G₀ G)) (a b : G₀) :
      StarStep G₀ G H α β (u ++ [Sum.inl a, Sum.inl b] ++ v) (u ++ [Sum.inl (a * b)] ++ v)
  | one₀ (u v : List (StarGen G₀ G)) :
      StarStep G₀ G H α β (u ++ [Sum.inl 1] ++ v) (u ++ v)
  | mul₁ (u v : List (StarGen G₀ G)) (i : I) (x y : G i) :
      StarStep G₀ G H α β (u ++ [Sum.inr ⟨i, x⟩, Sum.inr ⟨i, y⟩] ++ v)
        (u ++ [Sum.inr ⟨i, x * y⟩] ++ v)
  | one₁ (u v : List (StarGen G₀ G)) (i : I) :
      StarStep G₀ G H α β (u ++ [Sum.inr ⟨i, 1⟩] ++ v) (u ++ v)
  | rel (u v : List (StarGen G₀ G)) (i : I) (h : H i) :
      StarStep G₀ G H α β (u ++ [Sum.inl (α i h)] ++ v) (u ++ [Sum.inr ⟨i, β i h⟩] ++ v)

private inductive StarEqv {I : Type} (G₀ : Type) (G H : I → Type)
    [Group G₀] [∀ i, Group (G i)] [∀ i, Group (H i)]
    (α : ∀ i, H i →* G₀) (β : ∀ i, H i →* G i) :
    List (StarGen G₀ G) → List (StarGen G₀ G) → Prop
  | rel (u v : List (StarGen G₀ G)) : StarStep G₀ G H α β u v → StarEqv G₀ G H α β u v
  | refl (u : List (StarGen G₀ G)) : StarEqv G₀ G H α β u u
  | symm (u v : List (StarGen G₀ G)) : StarEqv G₀ G H α β u v → StarEqv G₀ G H α β v u
  | trans (u v w : List (StarGen G₀ G)) :
      StarEqv G₀ G H α β u v → StarEqv G₀ G H α β v w → StarEqv G₀ G H α β u w

private def starSetoid {I : Type} (G₀ : Type) (G H : I → Type)
    [Group G₀] [∀ i, Group (G i)] [∀ i, Group (H i)]
    (α : ∀ i, H i →* G₀) (β : ∀ i, H i →* G i) :
    Setoid (List (StarGen G₀ G)) where
  r := StarEqv G₀ G H α β
  iseqv := ⟨StarEqv.refl, @StarEqv.symm I G₀ G H _ _ _ α β, @StarEqv.trans I G₀ G H _ _ _ α β⟩

/-- Amalgamated star of groups `colim(G₀ ← H_i → G_i)`. -/
def StarGroup {I : Type} (G₀ : Type) (G H : I → Type)
    [Group G₀] [∀ i, Group (G i)] [∀ i, Group (H i)]
    (α : ∀ i, H i →* G₀) (β : ∀ i, H i →* G i) : Type :=
  Quotient (starSetoid G₀ G H α β)

namespace StarGroup

variable {I : Type} {G₀ : Type} {G H : I → Type}
variable [Group G₀] [∀ i, Group (G i)] [∀ i, Group (H i)]
variable {α : ∀ i, H i →* G₀} {β : ∀ i, H i →* G i}

private theorem starStep_append_left (w : List (StarGen G₀ G)) {u v : List (StarGen G₀ G)}
    (h : StarStep G₀ G H α β u v) :
    StarStep G₀ G H α β (w ++ u) (w ++ v) := by
  cases h with
  | mul₀ a b x y =>
    simpa [List.append_assoc] using StarStep.mul₀ (w ++ a) b x y
  | one₀ a b =>
    simpa [List.append_assoc] using StarStep.one₀ (w ++ a) b
  | mul₁ a b i x y =>
    simpa [List.append_assoc] using StarStep.mul₁ (w ++ a) b i x y
  | one₁ a b i =>
    simpa [List.append_assoc] using StarStep.one₁ (w ++ a) b i
  | rel a b i h0 =>
    simpa [List.append_assoc] using StarStep.rel (w ++ a) b i h0

private theorem starStep_append_right (w : List (StarGen G₀ G)) {u v : List (StarGen G₀ G)}
    (h : StarStep G₀ G H α β u v) :
    StarStep G₀ G H α β (u ++ w) (v ++ w) := by
  cases h with
  | mul₀ a b x y =>
    simpa [List.append_assoc] using StarStep.mul₀ a (b ++ w) x y
  | one₀ a b =>
    simpa [List.append_assoc] using StarStep.one₀ a (b ++ w)
  | mul₁ a b i x y =>
    simpa [List.append_assoc] using StarStep.mul₁ a (b ++ w) i x y
  | one₁ a b i =>
    simpa [List.append_assoc] using StarStep.one₁ a (b ++ w) i
  | rel a b i h0 =>
    simpa [List.append_assoc] using StarStep.rel a (b ++ w) i h0

private theorem starEqv_append_left (w : List (StarGen G₀ G)) {u v : List (StarGen G₀ G)}
    (h : StarEqv G₀ G H α β u v) :
    StarEqv G₀ G H α β (w ++ u) (w ++ v) := by
  induction h with
  | rel _ _ hstep => exact StarEqv.rel _ _ (starStep_append_left w hstep)
  | refl _ => exact StarEqv.refl _
  | symm _ _ _ ih => exact StarEqv.symm _ _ ih
  | trans _ _ _ _ _ ih1 ih2 => exact StarEqv.trans _ _ _ ih1 ih2

private theorem starEqv_append_right (w : List (StarGen G₀ G)) {u v : List (StarGen G₀ G)}
    (h : StarEqv G₀ G H α β u v) :
    StarEqv G₀ G H α β (u ++ w) (v ++ w) := by
  induction h with
  | rel _ _ hstep => exact StarEqv.rel _ _ (starStep_append_right w hstep)
  | refl _ => exact StarEqv.refl _
  | symm _ _ _ ih => exact StarEqv.symm _ _ ih
  | trans _ _ _ _ _ ih1 ih2 => exact StarEqv.trans _ _ _ ih1 ih2

private def invGen : StarGen G₀ G → StarGen G₀ G
  | Sum.inl g => Sum.inl g⁻¹
  | Sum.inr ⟨i, x⟩ => Sum.inr ⟨i, x⁻¹⟩

private def invList (l : List (StarGen G₀ G)) : List (StarGen G₀ G) :=
  (l.reverse).map invGen

private theorem invStep {u v : List (StarGen G₀ G)} (h : StarStep G₀ G H α β u v) :
    StarEqv G₀ G H α β (invList u) (invList v) := by
  cases h with
  | mul₀ a b x y =>
    have hl : invList (a ++ [Sum.inl x, Sum.inl y] ++ b) = invList b ++ [Sum.inl y⁻¹, Sum.inl x⁻¹] ++ invList a := by
      simp [invList, invGen, mul_inv_rev, List.append_assoc]
    have hr : invList (a ++ [Sum.inl (x * y)] ++ b) = invList b ++ [Sum.inl (y⁻¹ * x⁻¹)] ++ invList a := by
      simp [invList, invGen, mul_inv_rev, List.append_assoc]
    rw [hl, hr]
    exact StarEqv.rel _ _ (StarStep.mul₀ (invList b) (invList a) y⁻¹ x⁻¹)
  | one₀ a b =>
    have hl : invList (a ++ [Sum.inl 1] ++ b) = invList b ++ [Sum.inl 1] ++ invList a := by
      simp [invList, invGen, inv_one, List.append_assoc]
    have hr : invList (a ++ b) = invList b ++ invList a := by
      simp [invList, List.append_assoc]
    rw [hl, hr]
    exact StarEqv.rel _ _ (StarStep.one₀ (invList b) (invList a))
  | mul₁ a b i x y =>
    have hl : invList (a ++ [Sum.inr ⟨i, x⟩, Sum.inr ⟨i, y⟩] ++ b) =
        invList b ++ [Sum.inr ⟨i, y⁻¹⟩, Sum.inr ⟨i, x⁻¹⟩] ++ invList a := by
      simp [invList, invGen, mul_inv_rev, List.append_assoc]
    have hr : invList (a ++ [Sum.inr ⟨i, x * y⟩] ++ b) =
        invList b ++ [Sum.inr ⟨i, y⁻¹ * x⁻¹⟩] ++ invList a := by
      simp [invList, invGen, mul_inv_rev, List.append_assoc]
    rw [hl, hr]
    exact StarEqv.rel _ _ (StarStep.mul₁ (invList b) (invList a) i y⁻¹ x⁻¹)
  | one₁ a b i =>
    have hl : invList (a ++ [Sum.inr ⟨i, 1⟩] ++ b) = invList b ++ [Sum.inr ⟨i, 1⟩] ++ invList a := by
      simp [invList, invGen, inv_one, List.append_assoc]
    have hr : invList (a ++ b) = invList b ++ invList a := by
      simp [invList, List.append_assoc]
    rw [hl, hr]
    exact StarEqv.rel _ _ (StarStep.one₁ (invList b) (invList a) i)
  | rel a b i h0 =>
    have hl : invList (a ++ [Sum.inl (α i h0)] ++ b) = invList b ++ [Sum.inl (α i h0⁻¹)] ++ invList a := by
      simp [invList, invGen, ← map_inv, List.append_assoc]
    have hr : invList (a ++ [Sum.inr ⟨i, β i h0⟩] ++ b) = invList b ++ [Sum.inr ⟨i, β i h0⁻¹⟩] ++ invList a := by
      simp [invList, invGen, ← map_inv, List.append_assoc]
    rw [hl, hr]
    exact StarEqv.rel _ _ (StarStep.rel (invList b) (invList a) i h0⁻¹)

private theorem invEqv {u v : List (StarGen G₀ G)}
    (h : StarEqv G₀ G H α β u v) :
    StarEqv G₀ G H α β (invList u) (invList v) := by
  induction h with
  | rel _ _ hstep => exact invStep hstep
  | refl _ => exact StarEqv.refl _
  | symm _ _ _ ih => exact StarEqv.symm _ _ ih
  | trans _ _ _ _ _ ih1 ih2 => exact StarEqv.trans _ _ _ ih1 ih2

private theorem invList_mul_cancel (l : List (StarGen G₀ G)) :
    StarEqv G₀ G H α β (invList l ++ l) [] := by
  induction l with
  | nil => exact StarEqv.refl []
  | cons a t ih =>
    have h1 : invList (a :: t) ++ (a :: t) = invList t ++ ([invGen a, a] ++ t) := by
      simp [invList, List.append_assoc]
    have hstep : StarEqv G₀ G H α β [invGen a, a] [] := by
      cases a with
      | inl g =>
        refine StarEqv.trans _ [Sum.inl (g⁻¹ * g)] _ ?_ ?_
        · exact StarEqv.rel _ _ (by simpa [invGen] using StarStep.mul₀ (G := G) (H := H) (α := α) (β := β) [] [] g⁻¹ g)
        · rw [inv_mul_cancel]
          exact StarEqv.rel _ _ (by simpa using StarStep.one₀ (G := G) (H := H) (α := α) (β := β) [] [])
      | inr p =>
        rcases p with ⟨i, x⟩
        refine StarEqv.trans _ [Sum.inr ⟨i, x⁻¹ * x⟩] _ ?_ ?_
        · exact StarEqv.rel _ _ (by simpa [invGen] using StarStep.mul₁ (G₀ := G₀) (H := H) (α := α) (β := β) [] [] i x⁻¹ x)
        · rw [inv_mul_cancel]
          exact StarEqv.rel _ _ (by simpa using StarStep.one₁ (G₀ := G₀) (H := H) (α := α) (β := β) [] [] i)
    rw [h1]
    have h2 := starEqv_append_left (invList t) (starEqv_append_right t hstep)
    simp only [List.nil_append] at h2
    exact StarEqv.trans _ _ _ h2 ih

instance : Group (StarGroup G₀ G H α β) where
  mul := Quotient.lift₂ (fun u v => Quotient.mk (starSetoid G₀ G H α β) (u ++ v))
    (fun u₁ u₂ v₁ v₂ hu hv => Quotient.sound
      (StarEqv.trans _ (u₁ ++ v₂) _ (starEqv_append_left u₁ hv) (starEqv_append_right v₂ hu)))
  one := Quotient.mk (starSetoid G₀ G H α β) []
  inv := Quotient.lift (fun u => Quotient.mk (starSetoid G₀ G H α β) (invList u))
    (fun _ _ h => Quotient.sound (invEqv h))
  mul_assoc a b c := Quotient.inductionOn₃ a b c (fun u v w => by
    change Quotient.mk _ ((u ++ v) ++ w) = Quotient.mk _ (u ++ (v ++ w))
    rw [List.append_assoc])
  one_mul a := Quotient.inductionOn a (fun u => by
    change Quotient.mk _ ([] ++ u) = Quotient.mk _ u
    simp)
  mul_one a := Quotient.inductionOn a (fun u => by
    change Quotient.mk _ (u ++ []) = Quotient.mk _ u
    simp)
  inv_mul_cancel a := Quotient.inductionOn a (fun u =>
    Quotient.sound (invList_mul_cancel u))

/-- Canonical homomorphism from `G₀` to `StarGroup`. -/
def ι₀ : G₀ →* StarGroup G₀ G H α β where
  toFun g := Quotient.mk (starSetoid G₀ G H α β) [Sum.inl g]
  map_one' := Quotient.sound (StarEqv.rel _ _ (by simpa using StarStep.one₀ (G := G) (H := H) (α := α) (β := β) [] []))
  map_mul' a b := Quotient.sound (StarEqv.symm _ _ (StarEqv.rel _ _
    (by simpa using StarStep.mul₀ (G := G) (H := H) (α := α) (β := β) [] [] a b)))

/-- Canonical homomorphism from `G i` to `StarGroup`. -/
def ι₁ (i : I) : G i →* StarGroup G₀ G H α β where
  toFun x := Quotient.mk (starSetoid G₀ G H α β) [Sum.inr ⟨i, x⟩]
  map_one' := Quotient.sound (StarEqv.rel _ _ (by simpa using StarStep.one₁ (G₀ := G₀) (H := H) (α := α) (β := β) [] [] i))
  map_mul' x y := Quotient.sound (StarEqv.symm _ _ (StarEqv.rel _ _
    (by simpa using StarStep.mul₁ (G₀ := G₀) (H := H) (α := α) (β := β) [] [] i x y)))

theorem ι₀_comp_α (i : I) (h : H i) :
    (ι₀ (G := G) (H := H) (α := α) (β := β)) (α i h) = ι₁ i (β i h) :=
  Quotient.sound (StarEqv.rel _ _ (by simpa using StarStep.rel (G₀ := G₀) (G := G) (H := H) (α := α) (β := β) [] [] i h))

private def mkStar (l : List (StarGen G₀ G)) : StarGroup G₀ G H α β :=
  Quotient.mk (starSetoid G₀ G H α β) l

theorem induction {P : StarGroup G₀ G H α β → Prop}
    (h1 : P 1)
    (h0 : ∀ g : G₀, P (ι₀ g))
    (hi : ∀ i : I, ∀ x : G i, P (ι₁ i x))
    (hmul : ∀ a b, P a → P b → P (a * b))
    (k : StarGroup G₀ G H α β) : P k := by
  refine Quotient.inductionOn k (fun l => ?_)
  change P (mkStar (G₀ := G₀) (G := G) (H := H) (α := α) (β := β) l)
  induction l with
  | nil => exact h1
  | cons a t ih =>
    cases a with
    | inl g =>
      have hsplit : mkStar (G₀ := G₀) (G := G) (H := H) (α := α) (β := β) (Sum.inl g :: t) =
          ι₀ g * mkStar t := rfl
      rw [hsplit]
      exact hmul _ _ (h0 g) ih
    | inr p =>
      have hsplit : mkStar (G₀ := G₀) (G := G) (H := H) (α := α) (β := β) (Sum.inr p :: t) =
          ι₁ p.1 p.2 * mkStar t := rfl
      rw [hsplit]
      exact hmul _ _ (hi p.1 p.2) ih

/-- Universal property of `StarGroup`. -/
def lift {K : Type} [Group K] (f₀ : G₀ →* K) (f₁ : ∀ i, G i →* K)
    (hcompat : ∀ i h, f₀ (α i h) = f₁ i (β i h)) :
    StarGroup G₀ G H α β →* K where
  toFun := Quotient.lift
    (fun l => (l.map (Sum.elim f₀ (fun ⟨i, x⟩ => f₁ i x))).prod)
    (fun u v h => by
      induction h with
      | rel _ _ hstep =>
        cases hstep with
        | mul₀ a b x y => simp [List.map_append, List.prod_append, map_mul, mul_assoc]
        | one₀ a b => simp [List.map_append, List.prod_append]
        | mul₁ a b i x y => simp [List.map_append, List.prod_append, map_mul, mul_assoc]
        | one₁ a b i => simp [List.map_append, List.prod_append]
        | rel a b i h0 => simp [List.map_append, List.prod_append, hcompat i h0]
      | refl _ => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2)
  map_one' := rfl
  map_mul' a b := Quotient.inductionOn₂ a b (fun u v => by
    change ((u ++ v).map _).prod = _
    simp [List.map_append, List.prod_append])

theorem lift_ι₀ {K : Type} [Group K] (f₀ : G₀ →* K) (f₁ : ∀ i, G i →* K)
    (hcompat : ∀ i h, f₀ (α i h) = f₁ i (β i h)) (g : G₀) :
    lift f₀ f₁ hcompat (ι₀ g) = f₀ g := by
  change ([Sum.inl g].map _).prod = _
  simp

theorem lift_ι₁ {K : Type} [Group K] (f₀ : G₀ →* K) (f₁ : ∀ i, G i →* K)
    (hcompat : ∀ i h, f₀ (α i h) = f₁ i (β i h)) (i : I) (x : G i) :
    lift f₀ f₁ hcompat (ι₁ i x) = f₁ i x := by
  change ([Sum.inr (⟨i, x⟩ : Σ j, G j)].map _).prod = _
  simp

theorem hom_ext {K : Type} [Group K] (φ ψ : StarGroup G₀ G H α β →* K)
    (h0 : ∀ g, φ (ι₀ g) = ψ (ι₀ g)) (hi : ∀ i x, φ (ι₁ i x) = ψ (ι₁ i x)) :
    φ = ψ := by
  ext k
  refine induction (P := fun x => φ x = ψ x) ?_ h0 hi ?_ k
  · rw [map_one, map_one]
  · intro a b ha hb; rw [map_mul, map_mul, ha, hb]

end StarGroup

/-- Left-coset decomposition data for `G₀` and `G_i` modulo `H_i`. -/
structure StarCosetData {I : Type} (G₀ : Type) (G H : I → Type)
    [Group G₀] [∀ i, Group (G i)] [∀ i, Group (H i)]
    (α : ∀ i, H i →* G₀) (β : ∀ i, H i →* G i) where
  rep₀ : ∀ i, G₀ → G₀
  hid₀ : ∀ i, G₀ → H i
  spec₀ : ∀ i g, g = rep₀ i g * α i (hid₀ i g)
  rep₀_one : ∀ i g, rep₀ i g = 1 ↔ g ∈ (α i).range
  rep₀_mul_hid : ∀ i g h, rep₀ i (g * α i h) = rep₀ i g
  hid₀_mul_hid : ∀ i g h, hid₀ i (g * α i h) = hid₀ i g * h
  rep₁ : ∀ i, G i → G i
  hid₁ : ∀ i, G i → H i
  spec₁ : ∀ i g, g = rep₁ i g * β i (hid₁ i g)
  rep₁_one : ∀ i g, rep₁ i g = 1 ↔ g ∈ (β i).range
  rep₁_mul_hid : ∀ i g h, rep₁ i (g * β i h) = rep₁ i g
  hid₁_mul_hid : ∀ i g h, hid₁ i (g * β i h) = hid₁ i g * h

namespace StarCosetData

variable {I : Type} {G₀ : Type} {G H : I → Type}
variable [Group G₀] [∀ i, Group (G i)] [∀ i, Group (H i)]
variable {α : ∀ i, H i →* G₀} {β : ∀ i, H i →* G i}
variable (d : StarCosetData G₀ G H α β)

theorem rep₀_idem (i : I) (g : G₀) : d.rep₀ i (d.rep₀ i g) = d.rep₀ i g := by
  have hs := d.spec₀ i g
  calc d.rep₀ i (d.rep₀ i g) = d.rep₀ i (d.rep₀ i g * α i (d.hid₀ i g)) :=
        (d.rep₀_mul_hid i (d.rep₀ i g) (d.hid₀ i g)).symm
    _ = d.rep₀ i g := by rw [← hs]

theorem hid₀_idem (i : I) (g : G₀) (hα : Function.Injective (α i)) :
    d.hid₀ i (d.rep₀ i g) = 1 := by
  have h1 : d.rep₀ i g = d.rep₀ i g * α i 1 := by simp
  have hs' := d.spec₀ i (d.rep₀ i g)
  rw [d.rep₀_idem] at hs'
  exact hα (mul_left_cancel (hs'.symm.trans h1))

theorem rep₀_one_self (i : I) : d.rep₀ i 1 = 1 :=
  (d.rep₀_one i 1).mpr (Subgroup.one_mem _)

theorem hid₀_one_self (i : I) (hα : Function.Injective (α i)) : d.hid₀ i 1 = 1 := by
  have hs := d.spec₀ i 1
  rw [d.rep₀_one_self, one_mul] at hs
  exact hα (hs.symm.trans (map_one (α i)).symm)

theorem rep₁_idem (i : I) (g : G i) : d.rep₁ i (d.rep₁ i g) = d.rep₁ i g := by
  have hs := d.spec₁ i g
  calc d.rep₁ i (d.rep₁ i g) = d.rep₁ i (d.rep₁ i g * β i (d.hid₁ i g)) :=
        (d.rep₁_mul_hid i (d.rep₁ i g) (d.hid₁ i g)).symm
    _ = d.rep₁ i g := by rw [← hs]

theorem hid₁_idem (i : I) (g : G i) (hβ : Function.Injective (β i)) :
    d.hid₁ i (d.rep₁ i g) = 1 := by
  have h1 : d.rep₁ i g = d.rep₁ i g * β i 1 := by simp
  have hs := d.spec₁ i (d.rep₁ i g)
  rw [d.rep₁_idem] at hs
  exact hβ (mul_left_cancel (hs.symm.trans h1))

theorem rep₁_one_self (i : I) : d.rep₁ i 1 = 1 :=
  (d.rep₁_one i 1).mpr (Subgroup.one_mem _)

theorem hid₁_one_self (i : I) (hβ : Function.Injective (β i)) : d.hid₁ i 1 = 1 := by
  have hs := d.spec₁ i 1
  rw [d.rep₁_one_self, one_mul] at hs
  exact hβ (hs.symm.trans (map_one (β i)).symm)

theorem decomp₀_unique (i : I) (hα : Function.Injective (α i))
    {g q : G₀} {h : H i} (hq : d.rep₀ i q = q) (heq : g = q * α i h) :
    d.rep₀ i g = q ∧ d.hid₀ i g = h := by
  subst heq
  have hidq : d.hid₀ i q = 1 := by rw [← hq]; exact d.hid₀_idem i q hα
  rw [d.rep₀_mul_hid, d.hid₀_mul_hid, hidq, one_mul]
  exact ⟨hq, rfl⟩

theorem decomp₁_unique (i : I) (hβ : Function.Injective (β i))
    {g r : G i} {h : H i} (hr : d.rep₁ i r = r) (heq : g = r * β i h) :
    d.rep₁ i g = r ∧ d.hid₁ i g = h := by
  subst heq
  have hidr : d.hid₁ i r = 1 := by rw [← hr]; exact d.hid₁_idem i r hβ
  rw [d.rep₁_mul_hid, d.hid₁_mul_hid, hidr, one_mul]
  exact ⟨hr, rfl⟩

theorem eq_of_rep₁_mul_eq (i : I) (hβ : Function.Injective (β i))
    {r₁ r₂ : G i} {h₁ h₂ : H i} (hr₁ : d.rep₁ i r₁ = r₁) (hr₂ : d.rep₁ i r₂ = r₂)
    (heq : r₁ * β i h₁ = r₂ * β i h₂) : r₁ = r₂ ∧ h₁ = h₂ := by
  have hd := d.decomp₁_unique i hβ hr₂ heq
  have hid1 : d.hid₁ i r₁ = 1 := by rw [← hr₁]; exact d.hid₁_idem i r₁ hβ
  rw [d.rep₁_mul_hid, d.hid₁_mul_hid, hr₁, hid1, one_mul] at hd
  exact hd

end StarCosetData

/-- Default coset representatives using `Classical.choose` when `α i` and `β i` are injective. -/
noncomputable def defaultCosetData {I : Type} {G₀ : Type} {G H : I → Type}
    [Group G₀] [∀ i, Group (G i)] [∀ i, Group (H i)]
    (α : ∀ i, H i →* G₀) (β : ∀ i, H i →* G i)
    (hα : ∀ i, Function.Injective (α i)) (hβ : ∀ i, Function.Injective (β i)) :
    StarCosetData G₀ G H α β := by
  classical
  let rep₀ : ∀ i, G₀ → G₀ := fun i g =>
    if (Quotient.mk (QuotientGroup.leftRel (α i).range) g) =
        Quotient.mk (QuotientGroup.leftRel (α i).range) 1 then 1
    else Quotient.out (Quotient.mk (QuotientGroup.leftRel (α i).range) g)
  have hrep₀_eq : ∀ i g, Quotient.mk (QuotientGroup.leftRel (α i).range) (rep₀ i g) =
      Quotient.mk (QuotientGroup.leftRel (α i).range) g := fun i g => by
    dsimp only [rep₀]
    split_ifs with h
    · exact h.symm
    · exact Quotient.out_eq _
  have hmem₀ : ∀ i g, ∃ h : H i, (rep₀ i g)⁻¹ * g = α i h := fun i g => by
    have hrel : (QuotientGroup.leftRel (α i).range).r (rep₀ i g) g := Quotient.exact (hrep₀_eq i g)
    rw [QuotientGroup.leftRel_apply] at hrel
    rcases hrel with ⟨h, hh⟩
    exact ⟨h, hh.symm⟩
  let hid₀ : ∀ i, G₀ → H i := fun i g => Classical.choose (hmem₀ i g)
  have hspec₀ : ∀ i g, g = rep₀ i g * α i (hid₀ i g) := fun i g => by
    have hh := (Classical.choose_spec (hmem₀ i g)).symm
    calc g = rep₀ i g * ((rep₀ i g)⁻¹ * g) := by group
      _ = rep₀ i g * α i (hid₀ i g) := by rw [hh]
  have hquot₀ : ∀ i g h, Quotient.mk (QuotientGroup.leftRel (α i).range) (g * α i h) =
      Quotient.mk (QuotientGroup.leftRel (α i).range) g := fun i g h => by
    apply Quotient.sound
    change (QuotientGroup.leftRel (α i).range).r (g * α i h) g
    rw [QuotientGroup.leftRel_apply]
    have heq : (g * α i h)⁻¹ * g = α i h⁻¹ := by rw [mul_inv_rev, ← map_inv]; group
    rw [heq]
    exact ⟨h⁻¹, rfl⟩
  let rep₁ : ∀ i, G i → G i := fun i g =>
    if (Quotient.mk (QuotientGroup.leftRel (β i).range) g) =
        Quotient.mk (QuotientGroup.leftRel (β i).range) 1 then 1
    else Quotient.out (Quotient.mk (QuotientGroup.leftRel (β i).range) g)
  have hrep₁_eq : ∀ i g, Quotient.mk (QuotientGroup.leftRel (β i).range) (rep₁ i g) =
      Quotient.mk (QuotientGroup.leftRel (β i).range) g := fun i g => by
    dsimp only [rep₁]
    split_ifs with h
    · exact h.symm
    · exact Quotient.out_eq _
  have hmem₁ : ∀ i g, ∃ h : H i, (rep₁ i g)⁻¹ * g = β i h := fun i g => by
    have hrel : (QuotientGroup.leftRel (β i).range).r (rep₁ i g) g := Quotient.exact (hrep₁_eq i g)
    rw [QuotientGroup.leftRel_apply] at hrel
    rcases hrel with ⟨h, hh⟩
    exact ⟨h, hh.symm⟩
  let hid₁ : ∀ i, G i → H i := fun i g => Classical.choose (hmem₁ i g)
  have hspec₁ : ∀ i g, g = rep₁ i g * β i (hid₁ i g) := fun i g => by
    have hh := (Classical.choose_spec (hmem₁ i g)).symm
    calc g = rep₁ i g * ((rep₁ i g)⁻¹ * g) := by group
      _ = rep₁ i g * β i (hid₁ i g) := by rw [hh]
  have hquot₁ : ∀ i g h, Quotient.mk (QuotientGroup.leftRel (β i).range) (g * β i h) =
      Quotient.mk (QuotientGroup.leftRel (β i).range) g := fun i g h => by
    apply Quotient.sound
    change (QuotientGroup.leftRel (β i).range).r (g * β i h) g
    rw [QuotientGroup.leftRel_apply]
    have heq : (g * β i h)⁻¹ * g = β i h⁻¹ := by rw [mul_inv_rev, ← map_inv]; group
    rw [heq]
    exact ⟨h⁻¹, rfl⟩
  refine
    { rep₀ := rep₀
      hid₀ := hid₀
      spec₀ := hspec₀
      rep₀_one := fun i g => ⟨fun h => ⟨hid₀ i g, by have hs := hspec₀ i g; rw [h, one_mul] at hs; exact hs.symm⟩,
        fun ⟨h, hh⟩ => by
          dsimp only [rep₀]
          rw [if_pos]
          apply Quotient.sound
          change (QuotientGroup.leftRel (α i).range).r g 1
          rw [QuotientGroup.leftRel_apply, ← hh]
          rw [mul_one]
          exact Subgroup.inv_mem _ ⟨h, rfl⟩⟩
      rep₀_mul_hid := fun i g h => by dsimp only [rep₀]; rw [hquot₀]
      hid₀_mul_hid := fun i g h => by
        apply hα i
        have hs1 := hspec₀ i (g * α i h)
        have hrm : rep₀ i (g * α i h) = rep₀ i g := by dsimp only [rep₀]; rw [hquot₀]
        rw [hrm] at hs1
        have hs2 := hspec₀ i g
        have heq : rep₀ i g * α i (hid₀ i (g * α i h)) = rep₀ i g * α i (hid₀ i g * h) := by
          calc rep₀ i g * α i (hid₀ i (g * α i h))
              = g * α i h := hs1.symm
            _ = rep₀ i g * α i (hid₀ i g) * α i h := by conv_lhs => rw [hs2]
            _ = rep₀ i g * α i (hid₀ i g * h) := by rw [map_mul, mul_assoc]
        exact mul_left_cancel heq
      rep₁ := rep₁
      hid₁ := hid₁
      spec₁ := hspec₁
      rep₁_one := fun i g => ⟨fun h => ⟨hid₁ i g, by have hs := hspec₁ i g; rw [h, one_mul] at hs; exact hs.symm⟩,
        fun ⟨h, hh⟩ => by
          dsimp only [rep₁]
          rw [if_pos]
          apply Quotient.sound
          change (QuotientGroup.leftRel (β i).range).r g 1
          rw [QuotientGroup.leftRel_apply, ← hh]
          rw [mul_one]
          exact Subgroup.inv_mem _ ⟨h, rfl⟩⟩
      rep₁_mul_hid := fun i g h => by dsimp only [rep₁]; rw [hquot₁]
      hid₁_mul_hid := fun i g h => by
        apply hβ i
        have hs1 := hspec₁ i (g * β i h)
        have hrm : rep₁ i (g * β i h) = rep₁ i g := by dsimp only [rep₁]; rw [hquot₁]
        rw [hrm] at hs1
        have hs2 := hspec₁ i g
        have heq2 : rep₁ i g * β i (hid₁ i (g * β i h)) = rep₁ i g * β i (hid₁ i g * h) := by
          calc rep₁ i g * β i (hid₁ i (g * β i h))
              = g * β i h := hs1.symm
            _ = rep₁ i g * β i (hid₁ i g) * β i h := by conv_lhs => rw [hs2]
            _ = rep₁ i g * β i (hid₁ i g * h) := by rw [map_mul, mul_assoc]
        exact mul_left_cancel heq2 }

/-- Normal-word tail stored right-to-left: head element is the rightmost `(i, q, r)` block. -/
def ValidTail {I : Type} {G₀ : Type} {G H : I → Type}
    [Group G₀] [∀ i, Group (G i)] [∀ i, Group (H i)]
    {α : ∀ i, H i →* G₀} {β : ∀ i, H i →* G i}
    (d : StarCosetData G₀ G H α β) : List (Σ i : I, G₀ × G i) → Prop
  | [] => True
  | ⟨i, q, r⟩ :: ts =>
    d.rep₀ i q = q ∧ d.rep₁ i r = r ∧ r ≠ 1 ∧ ValidTail d ts ∧
      match ts with
      | [] => True
      | ⟨j, _, _⟩ :: _ => i = j → q ≠ 1

/-- Van der Waerden normal word `(g₀, tail)` with `eval = evalTail tail * ι₀ g₀`. -/
structure NormalWord {I : Type} {G₀ : Type} {G H : I → Type}
    [Group G₀] [∀ i, Group (G i)] [∀ i, Group (H i)]
    {α : ∀ i, H i →* G₀} {β : ∀ i, H i →* G i}
    (d : StarCosetData G₀ G H α β) : Type where
  g₀ : G₀
  tail : List (Σ i : I, G₀ × G i)
  valid : ValidTail d tail

namespace NormalWord

open Classical

section
variable {I : Type} {G₀ : Type} {G H : I → Type}
variable [Group G₀] [∀ i, Group (G i)] [∀ i, Group (H i)]
variable {α : ∀ i, H i →* G₀} {β : ∀ i, H i →* G i}

def evalTail : List (Σ i : I, G₀ × G i) → StarGroup G₀ G H α β
  | [] => 1
  | ⟨i, q, r⟩ :: ts => evalTail ts * StarGroup.ι₀ q * StarGroup.ι₁ i r

def eval {d : StarCosetData G₀ G H α β} (w : NormalWord d) : StarGroup G₀ G H α β :=
  evalTail w.tail * StarGroup.ι₀ w.g₀

variable (d : StarCosetData G₀ G H α β)

theorem ext {w₁ w₂ : NormalWord d} (hg : w₁.g₀ = w₂.g₀) (ht : w₁.tail = w₂.tail) : w₁ = w₂ := by
  cases w₁; cases w₂; subst hg; subst ht; rfl

def empty : NormalWord d := ⟨1, [], trivial⟩

def actR₀ (x : G₀) (w : NormalWord d) : NormalWord d :=
  ⟨w.g₀ * x, w.tail, w.valid⟩

noncomputable def actR₁_g₀ (i : I) (y : G i) (w_g₀ : G₀) (w_tail : List (Σ i : I, G₀ × G i)) : G₀ :=
  let q := d.rep₀ i w_g₀
  let h := d.hid₀ i w_g₀
  let r := d.rep₁ i (β i h * y)
  let h' := d.hid₁ i (β i h * y)
  if r = 1 then
    q * α i h'
  else
    match w_tail with
    | [] => α i h'
    | ⟨j, q_m, r_m⟩ :: _ =>
      if hji : j = i then
        if q = 1 then
          let r' := d.rep₁ i ((hji ▸ r_m) * r)
          let h'' := d.hid₁ i ((hji ▸ r_m) * r)
          if r' = 1 then q_m * α i (h'' * h') else α i (h'' * h')
        else α i h'
      else α i h'

noncomputable def actR₁_tail (i : I) (y : G i) (w_g₀ : G₀) (w_tail : List (Σ i : I, G₀ × G i)) :
    List (Σ i : I, G₀ × G i) :=
  let q := d.rep₀ i w_g₀
  let h := d.hid₀ i w_g₀
  let r := d.rep₁ i (β i h * y)
  if r = 1 then
    w_tail
  else
    match w_tail with
    | [] => [⟨i, q, r⟩]
    | ⟨j, q_m, r_m⟩ :: ts =>
      if hji : j = i then
        if q = 1 then
          let r' := d.rep₁ i ((hji ▸ r_m) * r)
          if r' = 1 then ts else ⟨i, q_m, r'⟩ :: ts
        else ⟨i, q, r⟩ :: w_tail
      else ⟨i, q, r⟩ :: w_tail

private theorem ite_ji_q1_neg {T : Sort*} {j i : I} {q : G₀} (a : j = i → T) (b : T)
    (h : ¬(j = i ∧ q = 1)) :
    (if hji : j = i then if q = 1 then a hji else b else b) = b := by
  by_cases hj : j = i
  · rw [dif_pos hj, if_neg (fun hq => h ⟨hj, hq⟩)]
  · rw [dif_neg hj]

private theorem actR₁_valid (i : I) (y : G i) (w_g₀ : G₀) {w_tail : List (Σ i : I, G₀ × G i)}
    (hv : ValidTail d w_tail) : ValidTail d (actR₁_tail d i y w_g₀ w_tail) := by
  unfold actR₁_tail
  set q := d.rep₀ i w_g₀
  set h := d.hid₀ i w_g₀
  set r := d.rep₁ i (β i h * y)
  by_cases hr : r = 1
  · rw [if_pos hr]; exact hv
  · rw [if_neg hr]
    cases w_tail with
    | nil =>
      exact ⟨d.rep₀_idem i w_g₀, d.rep₁_idem i _, hr, trivial, trivial⟩
    | cons a ts =>
      rcases a with ⟨j, q_m, r_m⟩
      dsimp only
      by_cases hji : j = i
      · rw [dif_pos hji]
        by_cases hq1 : q = 1
        · rw [if_pos hq1]
          set r' := d.rep₁ i ((hji ▸ r_m) * r)
          by_cases hr' : r' = 1
          · rw [if_pos hr']; exact hv.2.2.2.1
          · rw [if_neg hr']
            refine ⟨hji ▸ hv.1, d.rep₁_idem i _, hr', hv.2.2.2.1, ?_⟩
            cases ts with
            | nil => trivial
            | cons b bs =>
              intro hij
              exact hv.2.2.2.2 (hji.trans hij)
        · rw [if_neg hq1]
          refine ⟨d.rep₀_idem i w_g₀, d.rep₁_idem i _, hr, hv, ?_⟩
          intro hij hq1'
          exact hq1 hq1'
      · rw [dif_neg hji]
        refine ⟨d.rep₀_idem i w_g₀, d.rep₁_idem i _, hr, hv, ?_⟩
        intro hij _
        exact hji hij.symm

noncomputable def actR₁ (i : I) (y : G i) (w : NormalWord d) : NormalWord d :=
  ⟨actR₁_g₀ d i y w.g₀ w.tail, actR₁_tail d i y w.g₀ w.tail, actR₁_valid d i y w.g₀ w.valid⟩

theorem actR₀_one (w : NormalWord d) : actR₀ d 1 w = w := by
  cases w; simp [actR₀]

theorem actR₀_mul (x₁ x₂ : G₀) (w : NormalWord d) :
    actR₀ d (x₁ * x₂) w = actR₀ d x₂ (actR₀ d x₁ w) := by
  cases w; simp [actR₀, mul_assoc]

theorem eval_actR₀ (x : G₀) (w : NormalWord d) :
    eval (actR₀ d x w) = eval w * StarGroup.ι₀ x := by
  simp [eval, actR₀, map_mul, mul_assoc]

theorem eval_actR₁ (i : I) (y : G i) (w : NormalWord d) :
    eval (actR₁ d i y w) = eval w * StarGroup.ι₁ i y := by
  unfold eval
  change evalTail (actR₁_tail d i y w.g₀ w.tail) * StarGroup.ι₀ (actR₁_g₀ d i y w.g₀ w.tail) =
    evalTail w.tail * StarGroup.ι₀ w.g₀ * StarGroup.ι₁ i y
  unfold actR₁_tail actR₁_g₀
  set q := d.rep₀ i w.g₀
  set h := d.hid₀ i w.g₀
  set r := d.rep₁ i (β i h * y)
  set h' := d.hid₁ i (β i h * y)
  have hspec₀ : w.g₀ = q * α i h := d.spec₀ i w.g₀
  have hspec₁ : β i h * y = r * β i h' := d.spec₁ i (β i h * y)
  have hg₀_eq : (StarGroup.ι₀ w.g₀ : StarGroup G₀ G H α β) * StarGroup.ι₁ i y =
      StarGroup.ι₀ q * StarGroup.ι₁ i r * StarGroup.ι₀ (α i h') := by
    calc (StarGroup.ι₀ w.g₀ : StarGroup G₀ G H α β) * StarGroup.ι₁ i y
        = StarGroup.ι₀ q * StarGroup.ι₀ (α i h) * StarGroup.ι₁ i y := by rw [hspec₀, map_mul]
      _ = StarGroup.ι₀ q * (StarGroup.ι₁ i (β i h) * StarGroup.ι₁ i y) := by
          rw [StarGroup.ι₀_comp_α, mul_assoc]
      _ = StarGroup.ι₀ q * StarGroup.ι₁ i (r * β i h') := by rw [← map_mul, hspec₁]
      _ = StarGroup.ι₀ q * StarGroup.ι₁ i r * StarGroup.ι₀ (α i h') := by
          rw [map_mul, ← StarGroup.ι₀_comp_α, mul_assoc]
  by_cases hr : r = 1
  · rw [if_pos hr, if_pos hr]
    calc evalTail w.tail * StarGroup.ι₀ (q * α i h')
        = evalTail w.tail * (StarGroup.ι₀ q * StarGroup.ι₁ i 1 * StarGroup.ι₀ (α i h')) := by
            simp [map_mul]
      _ = evalTail w.tail * StarGroup.ι₀ w.g₀ * StarGroup.ι₁ i y := by
            rw [← hr, ← hg₀_eq, mul_assoc]
  · rw [if_neg hr, if_neg hr]
    cases htail : w.tail with
    | nil =>
      dsimp only
      simp only [evalTail, map_mul, mul_assoc]
      calc (1 : StarGroup G₀ G H α β) * StarGroup.ι₀ q * StarGroup.ι₁ i r * StarGroup.ι₀ (α i h')
          = StarGroup.ι₀ q * StarGroup.ι₁ i r * StarGroup.ι₀ (α i h') := by simp
        _ = 1 * StarGroup.ι₀ w.g₀ * StarGroup.ι₁ i y := by rw [← hg₀_eq]; simp
    | cons a ts =>
      rcases a with ⟨j, q_m, r_m⟩
      dsimp only
      by_cases hqi : j = i ∧ q = 1
      · rcases hqi with ⟨rfl, hq1⟩
        rw [dif_pos rfl, dif_pos rfl, if_pos hq1, if_pos hq1]
        set r' := d.rep₁ j (r_m * r)
        set h'' := d.hid₁ j (r_m * r)
        have hspec₂ : r_m * r = r' * β j h'' := d.spec₁ j (r_m * r)
        have htail_val : (evalTail (⟨j, q_m, r_m⟩ :: ts) : StarGroup G₀ G H α β) =
            evalTail ts * StarGroup.ι₀ q_m * StarGroup.ι₁ j r_m := rfl
        by_cases hr' : r' = 1
        · rw [if_pos hr', if_pos hr']
          calc evalTail ts * StarGroup.ι₀ (q_m * α j (h'' * h'))
              = evalTail ts * StarGroup.ι₀ q_m * StarGroup.ι₁ j (r' * β j h'') * StarGroup.ι₀ (α j h') := by
                  rw [hr', one_mul]; simp only [map_mul, ← StarGroup.ι₀_comp_α, mul_assoc]
            _ = evalTail ts * StarGroup.ι₀ q_m * (StarGroup.ι₁ j r_m * StarGroup.ι₁ j r) * StarGroup.ι₀ (α j h') := by
                  rw [← hspec₂, map_mul]
            _ = evalTail (⟨j, q_m, r_m⟩ :: ts) * StarGroup.ι₀ w.g₀ * StarGroup.ι₁ j y := by
                  have h1 : (StarGroup.ι₁ j r : StarGroup G₀ G H α β) * StarGroup.ι₀ (α j h') =
                      StarGroup.ι₀ w.g₀ * StarGroup.ι₁ j y := by
                    rw [hg₀_eq, hq1, map_one, one_mul]
                  calc evalTail ts * StarGroup.ι₀ q_m * (StarGroup.ι₁ j r_m * StarGroup.ι₁ j r) * StarGroup.ι₀ (α j h')
                      = (evalTail ts * StarGroup.ι₀ q_m * StarGroup.ι₁ j r_m) * (StarGroup.ι₁ j r * StarGroup.ι₀ (α j h')) := by
                          simp only [mul_assoc]
                    _ = evalTail (⟨j, q_m, r_m⟩ :: ts) * (StarGroup.ι₀ w.g₀ * StarGroup.ι₁ j y) := by
                          rw [← htail_val, ← h1]
                    _ = evalTail (⟨j, q_m, r_m⟩ :: ts) * StarGroup.ι₀ w.g₀ * StarGroup.ι₁ j y := by
                          simp only [mul_assoc]
        · rw [if_neg hr', if_neg hr']
          calc evalTail (⟨j, q_m, r'⟩ :: ts) * StarGroup.ι₀ (α j (h'' * h'))
              = evalTail ts * StarGroup.ι₀ q_m * (StarGroup.ι₁ j (r' * β j h'')) * StarGroup.ι₀ (α j h') := by
                  simp only [evalTail, map_mul, ← StarGroup.ι₀_comp_α, mul_assoc]
            _ = (evalTail ts * StarGroup.ι₀ q_m * StarGroup.ι₁ j r_m) * (StarGroup.ι₁ j r * StarGroup.ι₀ (α j h')) := by
                  rw [← hspec₂, map_mul]; simp only [mul_assoc]
            _ = evalTail (⟨j, q_m, r_m⟩ :: ts) * StarGroup.ι₀ w.g₀ * StarGroup.ι₁ j y := by
                  have h1 : (StarGroup.ι₁ j r : StarGroup G₀ G H α β) * StarGroup.ι₀ (α j h') =
                      StarGroup.ι₀ w.g₀ * StarGroup.ι₁ j y := by
                    rw [hg₀_eq, hq1, map_one, one_mul]
                  rw [← htail_val, h1, mul_assoc]
      · rw [ite_ji_q1_neg _ _ hqi, ite_ji_q1_neg _ _ hqi]
        rw [← htail]
        calc evalTail (⟨i, q, r⟩ :: w.tail) * StarGroup.ι₀ (α i h')
            = evalTail w.tail * (StarGroup.ι₀ q * StarGroup.ι₁ i r * StarGroup.ι₀ (α i h')) := by
                simp only [evalTail, mul_assoc]
          _ = evalTail w.tail * StarGroup.ι₀ w.g₀ * StarGroup.ι₁ i y := by
                rw [← hg₀_eq, mul_assoc]

theorem actR₁_one (_hα : ∀ i, Function.Injective (α i)) (hβ : ∀ i, Function.Injective (β i))
    (i : I) (w : NormalWord d) : actR₁ d i 1 w = w := by
  have hm : d.rep₁ i (β i (d.hid₀ i w.g₀) * 1) = 1 := by
    rw [mul_one, ← one_mul (β i _), d.rep₁_mul_hid, d.rep₁_one_self]
  have hh : d.hid₁ i (β i (d.hid₀ i w.g₀) * 1) = d.hid₀ i w.g₀ := by
    rw [mul_one, ← one_mul (β i _), d.hid₁_mul_hid, d.hid₁_one_self i (hβ i), one_mul]
  apply ext d
  · change actR₁_g₀ d i 1 w.g₀ w.tail = w.g₀
    unfold actR₁_g₀
    rw [if_pos hm, hh, ← d.spec₀ i w.g₀]
  · change actR₁_tail d i 1 w.g₀ w.tail = w.tail
    unfold actR₁_tail
    rw [if_pos hm]

private theorem actR₁_mul_aux (hα : ∀ i, Function.Injective (α i)) (hβ : ∀ i, Function.Injective (β i))
    (i : I) (y₁ y₂ : G i) (g₀ : G₀) (tail : List (Σ i : I, G₀ × G i)) (valid : ValidTail d tail) :
    actR₁_g₀ d i (y₁ * y₂) g₀ tail =
      actR₁_g₀ d i y₂ (actR₁_g₀ d i y₁ g₀ tail) (actR₁_tail d i y₁ g₀ tail) ∧
    actR₁_tail d i (y₁ * y₂) g₀ tail =
      actR₁_tail d i y₂ (actR₁_g₀ d i y₁ g₀ tail) (actR₁_tail d i y₁ g₀ tail) := by
  set q := d.rep₀ i g₀
  set h := d.hid₀ i g₀
  set r₁ := d.rep₁ i (β i h * y₁)
  set h₁ := d.hid₁ i (β i h * y₁)
  set r_c := d.rep₁ i (β i h * (y₁ * y₂))
  set h_c := d.hid₁ i (β i h * (y₁ * y₂))
  have hcomb_eq : β i h * (y₁ * y₂) = r₁ * (β i h₁ * y₂) := by
    rw [← mul_assoc, d.spec₁ i (β i h * y₁), mul_assoc]
  by_cases hr₁ : r₁ = 1
  · have hg1 : actR₁_g₀ d i y₁ g₀ tail = q * α i h₁ := by
      unfold actR₁_g₀; exact if_pos hr₁
    have ht1 : actR₁_tail d i y₁ g₀ tail = tail := by
      unfold actR₁_tail; exact if_pos hr₁
    rw [hg1, ht1]
    have hd₀ := d.decomp₀_unique i (hα i) (d.rep₀_idem i g₀) (rfl : q * α i h₁ = q * α i h₁)
    have hr_c : d.rep₁ i (β i h₁ * y₂) = r_c := by
      dsimp only [r_c]; rw [hcomb_eq, hr₁, one_mul]
    have hh_c : d.hid₁ i (β i h₁ * y₂) = h_c := by
      dsimp only [h_c]; rw [hcomb_eq, hr₁, one_mul]
    constructor
    · unfold actR₁_g₀
      dsimp only
      rw [hd₀.1, hd₀.2, hr_c, hh_c]
    · unfold actR₁_tail
      dsimp only
      rw [hd₀.1, hd₀.2, hr_c]
  · cases tail with
    | nil =>
      have hg1 : actR₁_g₀ d i y₁ g₀ [] = α i h₁ := by
        unfold actR₁_g₀; rw [if_neg hr₁]
      have ht1 : actR₁_tail d i y₁ g₀ [] = [⟨i, q, r₁⟩] := by
        unfold actR₁_tail; rw [if_neg hr₁]
      rw [hg1, ht1]
      have hd₀ := d.decomp₀_unique i (hα i) (d.rep₀_one_self i) (by simp : α i h₁ = 1 * α i h₁)
      set r₂ := d.rep₁ i (β i h₁ * y₂)
      set h₂ := d.hid₁ i (β i h₁ * y₂)
      by_cases hr₂ : r₂ = 1
      · have hdecomp : β i h * (y₁ * y₂) = r₁ * β i h₂ := by
          have hs2 : β i h₁ * y₂ = r₂ * β i h₂ := d.spec₁ i (β i h₁ * y₂)
          rw [hcomb_eq, hs2, hr₂, one_mul]
        have hdc := d.decomp₁_unique i (hβ i) (d.rep₁_idem i _) hdecomp
        have hrc_ne : r_c ≠ 1 := fun h1 => hr₁ (hdc.1.symm.trans h1)
        constructor
        · unfold actR₁_g₀
          dsimp only
          rw [if_neg hrc_ne, hd₀.2, if_pos hr₂, hd₀.1, one_mul, hdc.2]
        · unfold actR₁_tail
          dsimp only
          rw [if_neg hrc_ne, hd₀.2, if_pos hr₂, hdc.1]
      · set r_f := d.rep₁ i (r₁ * r₂)
        set h_f := d.hid₁ i (r₁ * r₂)
        have hdecomp : β i h * (y₁ * y₂) = r_f * β i (h_f * h₂) := by
          rw [hcomb_eq, d.spec₁ i (β i h₁ * y₂), ← mul_assoc, d.spec₁ i (r₁ * r₂), map_mul, mul_assoc]
        have hdc := d.decomp₁_unique i (hβ i) (d.rep₁_idem i _) hdecomp
        by_cases hrf : r_f = 1
        · have hrc1 : r_c = 1 := hdc.1.trans hrf
          constructor
          · unfold actR₁_g₀
            dsimp only
            rw [if_pos hrc1, hd₀.2, if_neg hr₂, dif_pos rfl, if_pos hd₀.1, if_pos hrf, hdc.2]
          · unfold actR₁_tail
            dsimp only
            rw [if_pos hrc1, hd₀.2, if_neg hr₂, dif_pos rfl, if_pos hd₀.1, if_pos hrf]
        · have hrc_ne : r_c ≠ 1 := fun h1 => hrf (hdc.1.symm.trans h1)
          constructor
          · unfold actR₁_g₀
            dsimp only
            rw [if_neg hrc_ne, hd₀.2, if_neg hr₂, dif_pos rfl, if_pos hd₀.1, if_neg hrf, hdc.2]
          · unfold actR₁_tail
            dsimp only
            rw [if_neg hrc_ne, hd₀.2, if_neg hr₂, dif_pos rfl, if_pos hd₀.1, if_neg hrf, hdc.1]
    | cons a ts =>
      rcases a with ⟨j, q_m, r_m⟩
      by_cases hqi : j = i ∧ q = 1
      · rcases hqi with ⟨rfl, hq1⟩
        have hqm_rep : d.rep₀ j q_m = q_m := valid.1
        have hrm_rep : d.rep₁ j r_m = r_m := valid.2.1
        have hrm_ne : r_m ≠ 1 := valid.2.2.1
        set r' := d.rep₁ j (r_m * r₁)
        set h'' := d.hid₁ j (r_m * r₁)
        have hm_eq : r_m * (β j h * (y₁ * y₂)) = r' * (β j (h'' * h₁) * y₂) := by
          rw [hcomb_eq, ← mul_assoc, d.spec₁ j (r_m * r₁), map_mul, mul_assoc, mul_assoc]
        by_cases hr' : r' = 1
        · have hg1 : actR₁_g₀ d j y₁ g₀ (⟨j, q_m, r_m⟩ :: ts) = q_m * α j (h'' * h₁) := by
            unfold actR₁_g₀; dsimp only; rw [if_neg hr₁, dif_pos rfl, if_pos hq1, if_pos hr']
          have ht1 : actR₁_tail d j y₁ g₀ (⟨j, q_m, r_m⟩ :: ts) = ts := by
            unfold actR₁_tail; dsimp only; rw [if_neg hr₁, dif_pos rfl, if_pos hq1, if_pos hr']
          rw [hg1, ht1]
          have hd₀ := d.decomp₀_unique j (hα j) hqm_rep (rfl : q_m * α j (h'' * h₁) = q_m * α j (h'' * h₁))
          set r₂ := d.rep₁ j (β j (h'' * h₁) * y₂)
          set h₂ := d.hid₁ j (β j (h'' * h₁) * y₂)
          have hm_r_eq : r_m * (r_c * β j h_c) = r₂ * β j h₂ := by
            have hspec_c : β j h * (y₁ * y₂) = r_c * β j h_c := d.spec₁ j (β j h * (y₁ * y₂))
            have hspec_2 : β j (h'' * h₁) * y₂ = r₂ * β j h₂ := d.spec₁ j (β j (h'' * h₁) * y₂)
            rw [← hspec_c, hm_eq, hr', one_mul, hspec_2]
          by_cases hr₂ : r₂ = 1
          · by_cases hrc : r_c = 1
            · exfalso
              rw [hrc, one_mul, hr₂, one_mul] at hm_r_eq
              have hrm_eq : r_m = 1 * β j (h₂ * h_c⁻¹) := by
                calc r_m = (r_m * β j h_c) * (β j h_c)⁻¹ := by group
                  _ = β j h₂ * β j h_c⁻¹ := by rw [hm_r_eq, map_inv]
                  _ = 1 * β j (h₂ * h_c⁻¹) := by rw [one_mul, map_mul]
              exact hrm_ne (hrm_rep.symm.trans (d.decomp₁_unique j (hβ j) (d.rep₁_one_self j) hrm_eq).1)
            · rw [hr₂, one_mul] at hm_r_eq
              have hrm_c : r_m * r_c = 1 * β j (h₂ * h_c⁻¹) := by
                calc r_m * r_c = r_m * (r_c * β j h_c) * (β j h_c)⁻¹ := by group
                  _ = β j h₂ * β j h_c⁻¹ := by rw [hm_r_eq, map_inv]
                  _ = 1 * β j (h₂ * h_c⁻¹) := by rw [one_mul, map_mul]
              have hd_m := d.decomp₁_unique j (hβ j) (d.rep₁_one_self j) hrm_c
              constructor
              · unfold actR₁_g₀
                dsimp only
                rw [if_neg hrc, dif_pos rfl, if_pos hq1, if_pos hd_m.1, hd₀.2, if_pos hr₂, hd₀.1, hd_m.2,
                  mul_assoc (h₂), inv_mul_cancel, mul_one]
              · unfold actR₁_tail
                dsimp only
                rw [if_neg hrc, dif_pos rfl, if_pos hq1, if_pos hd_m.1, hd₀.2, if_pos hr₂]
          · have hts_g₀ : actR₁_g₀ d j y₂ (q_m * α j (h'' * h₁)) ts = α j h₂ := by
              unfold actR₁_g₀
              dsimp only
              rw [hd₀.2, if_neg hr₂]
              cases hts : ts with
              | nil => rfl
              | cons b bs =>
                rcases b with ⟨k, q_k, r_k⟩
                dsimp only
                have hno : ¬(k = j ∧ d.rep₀ j (q_m * α j (h'' * h₁)) = 1) := fun ⟨hkj, hq1'⟩ => by
                  rw [hd₀.1] at hq1'
                  have hv := valid.2.2.2.2
                  rw [hts] at hv
                  exact hv hkj.symm hq1'
                exact ite_ji_q1_neg _ _ hno
            have hts_tail : actR₁_tail d j y₂ (q_m * α j (h'' * h₁)) ts = ⟨j, q_m, r₂⟩ :: ts := by
              unfold actR₁_tail
              dsimp only
              rw [hd₀.2, if_neg hr₂]
              cases hts : ts with
              | nil => rw [hd₀.1]
              | cons b bs =>
                rcases b with ⟨k, q_k, r_k⟩
                dsimp only
                have hno : ¬(k = j ∧ d.rep₀ j (q_m * α j (h'' * h₁)) = 1) := fun ⟨hkj, hq1'⟩ => by
                  rw [hd₀.1] at hq1'
                  have hv := valid.2.2.2.2
                  rw [hts] at hv
                  exact hv hkj.symm hq1'
                rw [ite_ji_q1_neg _ _ hno, hd₀.1]
            rw [hts_g₀, hts_tail]
            by_cases hrc : r_c = 1
            · rw [hrc, one_mul] at hm_r_eq
              have heq := d.eq_of_rep₁_mul_eq j (hβ j) hrm_rep (d.rep₁_idem j _) hm_r_eq
              constructor
              · unfold actR₁_g₀
                dsimp only
                rw [if_pos hrc]
                change q * α j h_c = α j h₂
                rw [hq1, one_mul, heq.2]
              · unfold actR₁_tail
                dsimp only
                rw [if_pos hrc, heq.1]
            · have hrm_c : r_m * r_c = r₂ * β j (h₂ * h_c⁻¹) := by
                calc r_m * r_c = r_m * (r_c * β j h_c) * (β j h_c)⁻¹ := by group
                  _ = r₂ * β j h₂ * β j h_c⁻¹ := by rw [hm_r_eq, map_inv]
                  _ = r₂ * β j (h₂ * h_c⁻¹) := by rw [map_mul, mul_assoc]
              have hd_m := d.decomp₁_unique j (hβ j) (d.rep₁_idem j _) hrm_c
              have hd_m_ne : d.rep₁ j (r_m * r_c) ≠ 1 := by rw [hd_m.1]; exact hr₂
              constructor
              · unfold actR₁_g₀
                dsimp only
                rw [if_neg hrc, dif_pos rfl, if_pos hq1, if_neg hd_m_ne, hd_m.2,
                  mul_assoc h₂, inv_mul_cancel, mul_one]
              · unfold actR₁_tail
                dsimp only
                rw [if_neg hrc, dif_pos rfl, if_pos hq1, if_neg hd_m_ne, hd_m.1]
        · have hg1 : actR₁_g₀ d j y₁ g₀ (⟨j, q_m, r_m⟩ :: ts) = α j (h'' * h₁) := by
            unfold actR₁_g₀; dsimp only; rw [if_neg hr₁, dif_pos rfl, if_pos hq1, if_neg hr']
          have ht1 : actR₁_tail d j y₁ g₀ (⟨j, q_m, r_m⟩ :: ts) = ⟨j, q_m, r'⟩ :: ts := by
            unfold actR₁_tail; dsimp only; rw [if_neg hr₁, dif_pos rfl, if_pos hq1, if_neg hr']
          rw [hg1, ht1]
          have hd₀ := d.decomp₀_unique j (hα j) (d.rep₀_one_self j) (by simp : α j (h'' * h₁) = 1 * α j (h'' * h₁))
          set r₂ := d.rep₁ j (β j (h'' * h₁) * y₂)
          set h₂ := d.hid₁ j (β j (h'' * h₁) * y₂)
          have hm_r_eq : r_m * (r_c * β j h_c) = r' * (r₂ * β j h₂) := by
            have hspec_c : β j h * (y₁ * y₂) = r_c * β j h_c := d.spec₁ j (β j h * (y₁ * y₂))
            have hspec_2 : β j (h'' * h₁) * y₂ = r₂ * β j h₂ := d.spec₁ j (β j (h'' * h₁) * y₂)
            rw [← hspec_c, hm_eq, hspec_2]
          by_cases hr₂ : r₂ = 1
          · rw [hr₂, one_mul] at hm_r_eq
            by_cases hrc : r_c = 1
            · rw [hrc, one_mul] at hm_r_eq
              have heq := d.eq_of_rep₁_mul_eq j (hβ j) hrm_rep (d.rep₁_idem j _) hm_r_eq
              constructor
              · unfold actR₁_g₀
                dsimp only
                rw [if_pos hrc, hd₀.2, if_pos hr₂, hd₀.1, one_mul]
                change q * α j h_c = α j h₂
                rw [hq1, one_mul, heq.2]
              · unfold actR₁_tail
                dsimp only
                rw [if_pos hrc, hd₀.2, if_pos hr₂, heq.1]
            · have hrm_c : r_m * r_c = r' * β j (h₂ * h_c⁻¹) := by
                calc r_m * r_c = r_m * (r_c * β j h_c) * (β j h_c)⁻¹ := by group
                  _ = r' * β j h₂ * β j h_c⁻¹ := by rw [hm_r_eq, map_inv]
                  _ = r' * β j (h₂ * h_c⁻¹) := by rw [map_mul, mul_assoc]
              have hd_m := d.decomp₁_unique j (hβ j) (d.rep₁_idem j _) hrm_c
              have hd_m_ne : d.rep₁ j (r_m * r_c) ≠ 1 := by rw [hd_m.1]; exact hr'
              constructor
              · unfold actR₁_g₀
                dsimp only
                rw [if_neg hrc, dif_pos rfl, if_pos hq1, if_neg hd_m_ne, hd₀.2, if_pos hr₂, hd₀.1, one_mul, hd_m.2,
                  mul_assoc h₂, inv_mul_cancel, mul_one]
              · unfold actR₁_tail
                dsimp only
                rw [if_neg hrc, dif_pos rfl, if_pos hq1, if_neg hd_m_ne, hd₀.2, if_pos hr₂, hd_m.1]
          · set r_f := d.rep₁ j (r' * r₂)
            set h_f := d.hid₁ j (r' * r₂)
            have hm_f_eq : r_m * (r_c * β j h_c) = r_f * β j (h_f * h₂) := by
              rw [hm_r_eq, ← mul_assoc, d.spec₁ j (r' * r₂), map_mul, mul_assoc]
            by_cases hrf : r_f = 1
            · rw [hrf, one_mul] at hm_f_eq
              have hrc : r_c ≠ 1 := fun hrc1 => by
                rw [hrc1, one_mul] at hm_f_eq
                have hrm_eq : r_m = 1 * β j (h_f * h₂ * h_c⁻¹) := by
                  calc r_m = r_m * β j h_c * (β j h_c)⁻¹ := by group
                    _ = β j (h_f * h₂) * β j h_c⁻¹ := by rw [hm_f_eq, map_inv]
                    _ = 1 * β j (h_f * h₂ * h_c⁻¹) := by rw [← map_mul, one_mul]
                exact hrm_ne (hrm_rep.symm.trans (d.decomp₁_unique j (hβ j) (d.rep₁_one_self j) hrm_eq).1)
              have hrm_c : r_m * r_c = 1 * β j (h_f * h₂ * h_c⁻¹) := by
                calc r_m * r_c = r_m * (r_c * β j h_c) * (β j h_c)⁻¹ := by group
                  _ = β j (h_f * h₂) * β j h_c⁻¹ := by rw [hm_f_eq, map_inv]
                  _ = 1 * β j (h_f * h₂ * h_c⁻¹) := by rw [← map_mul, one_mul]
              have hd_m := d.decomp₁_unique j (hβ j) (d.rep₁_one_self j) hrm_c
              constructor
              · unfold actR₁_g₀
                dsimp only
                rw [if_neg hrc, dif_pos rfl, if_pos hq1, if_pos hd_m.1, hd₀.2, if_neg hr₂,
                  dif_pos rfl, if_pos hd₀.1, if_pos hrf, hd_m.2,
                  mul_assoc (h_f * h₂), inv_mul_cancel, mul_one]
              · unfold actR₁_tail
                dsimp only
                rw [if_neg hrc, dif_pos rfl, if_pos hq1, if_pos hd_m.1, hd₀.2, if_neg hr₂,
                  dif_pos rfl, if_pos hd₀.1, if_pos hrf]
            · by_cases hrc : r_c = 1
              · rw [hrc, one_mul] at hm_f_eq
                have heq := d.eq_of_rep₁_mul_eq j (hβ j) hrm_rep (d.rep₁_idem j _) hm_f_eq
                constructor
                · unfold actR₁_g₀
                  dsimp only
                  rw [if_pos hrc, hd₀.2, if_neg hr₂, dif_pos rfl, if_pos hd₀.1, if_neg hrf]
                  change q * α j h_c = α j (h_f * h₂)
                  rw [hq1, one_mul, heq.2]
                · unfold actR₁_tail
                  dsimp only
                  rw [if_pos hrc, hd₀.2, if_neg hr₂, dif_pos rfl, if_pos hd₀.1, if_neg hrf, heq.1]
              · have hrm_c : r_m * r_c = r_f * β j (h_f * h₂ * h_c⁻¹) := by
                  calc r_m * r_c = r_m * (r_c * β j h_c) * (β j h_c)⁻¹ := by group
                    _ = r_f * β j (h_f * h₂) * β j h_c⁻¹ := by rw [hm_f_eq, map_inv]
                    _ = r_f * β j (h_f * h₂ * h_c⁻¹) := by rw [mul_assoc, ← map_mul]
                have hd_m := d.decomp₁_unique j (hβ j) (d.rep₁_idem j _) hrm_c
                have hd_m_ne : d.rep₁ j (r_m * r_c) ≠ 1 := by rw [hd_m.1]; exact hrf
                constructor
                · unfold actR₁_g₀
                  dsimp only
                  rw [if_neg hrc, dif_pos rfl, if_pos hq1, if_neg hd_m_ne, hd₀.2, if_neg hr₂,
                    dif_pos rfl, if_pos hd₀.1, if_neg hrf, hd_m.2,
                    mul_assoc (h_f * h₂), inv_mul_cancel, mul_one]
                · unfold actR₁_tail
                  dsimp only
                  rw [if_neg hrc, dif_pos rfl, if_pos hq1, if_neg hd_m_ne, hd₀.2, if_neg hr₂,
                    dif_pos rfl, if_pos hd₀.1, if_neg hrf, hd_m.1]
      · have hg1 : actR₁_g₀ d i y₁ g₀ (⟨j, q_m, r_m⟩ :: ts) = α i h₁ := by
          unfold actR₁_g₀; dsimp only; rw [if_neg hr₁, ite_ji_q1_neg _ _ hqi]
        have ht1 : actR₁_tail d i y₁ g₀ (⟨j, q_m, r_m⟩ :: ts) = ⟨i, q, r₁⟩ :: ⟨j, q_m, r_m⟩ :: ts := by
          unfold actR₁_tail; dsimp only; rw [if_neg hr₁, ite_ji_q1_neg _ _ hqi]
        rw [hg1, ht1]
        have hd₀ := d.decomp₀_unique i (hα i) (d.rep₀_one_self i) (by simp : α i h₁ = 1 * α i h₁)
        set r₂ := d.rep₁ i (β i h₁ * y₂)
        set h₂ := d.hid₁ i (β i h₁ * y₂)
        by_cases hr₂ : r₂ = 1
        · have hdecomp : β i h * (y₁ * y₂) = r₁ * β i h₂ := by
            have hs2 : β i h₁ * y₂ = r₂ * β i h₂ := d.spec₁ i (β i h₁ * y₂)
            rw [hcomb_eq, hs2, hr₂, one_mul]
          have hdc := d.decomp₁_unique i (hβ i) (d.rep₁_idem i _) hdecomp
          have hrc_ne : r_c ≠ 1 := fun h1 => hr₁ (hdc.1.symm.trans h1)
          constructor
          · unfold actR₁_g₀
            dsimp only
            rw [if_neg hrc_ne, ite_ji_q1_neg _ _ hqi, hd₀.2, if_pos hr₂, hd₀.1, one_mul, hdc.2]
          · unfold actR₁_tail
            dsimp only
            rw [if_neg hrc_ne, ite_ji_q1_neg _ _ hqi, hd₀.2, if_pos hr₂, hdc.1]
        · set r_f := d.rep₁ i (r₁ * r₂)
          set h_f := d.hid₁ i (r₁ * r₂)
          have hdecomp : β i h * (y₁ * y₂) = r_f * β i (h_f * h₂) := by
            rw [hcomb_eq, d.spec₁ i (β i h₁ * y₂), ← mul_assoc, d.spec₁ i (r₁ * r₂), map_mul, mul_assoc]
          have hdc := d.decomp₁_unique i (hβ i) (d.rep₁_idem i _) hdecomp
          by_cases hrf : r_f = 1
          · have hrc1 : r_c = 1 := hdc.1.trans hrf
            constructor
            · unfold actR₁_g₀
              dsimp only
              rw [if_pos hrc1, hd₀.2, if_neg hr₂, dif_pos rfl, if_pos hd₀.1, if_pos hrf, hdc.2]
            · unfold actR₁_tail
              dsimp only
              rw [if_pos hrc1, hd₀.2, if_neg hr₂, dif_pos rfl, if_pos hd₀.1, if_pos hrf]
          · have hrc_ne : r_c ≠ 1 := fun h1 => hrf (hdc.1.symm.trans h1)
            constructor
            · unfold actR₁_g₀
              dsimp only
              rw [if_neg hrc_ne, ite_ji_q1_neg _ _ hqi, hd₀.2, if_neg hr₂, dif_pos rfl, if_pos hd₀.1,
                if_neg hrf, hdc.2]
            · unfold actR₁_tail
              dsimp only
              rw [if_neg hrc_ne, ite_ji_q1_neg _ _ hqi, hd₀.2, if_neg hr₂, dif_pos rfl, if_pos hd₀.1,
                if_neg hrf, hdc.1]

theorem actR₁_mul (hα : ∀ i, Function.Injective (α i)) (hβ : ∀ i, Function.Injective (β i))
    (i : I) (y₁ y₂ : G i) (w : NormalWord d) :
    actR₁ d i (y₁ * y₂) w = actR₁ d i y₂ (actR₁ d i y₁ w) := by
  have h := actR₁_mul_aux d hα hβ i y₁ y₂ w.g₀ w.tail w.valid
  exact ext d h.1 h.2

theorem actR_compat (_hα : ∀ i, Function.Injective (α i)) (hβ : ∀ i, Function.Injective (β i))
    (i : I) (h₀ : H i) (w : NormalWord d) :
    actR₀ d (α i h₀) w = actR₁ d i (β i h₀) w := by
  have h1 : β i (d.hid₀ i w.g₀) * β i h₀ = 1 * β i (d.hid₀ i w.g₀ * h₀) := by
    rw [one_mul, map_mul]
  have hd := d.decomp₁_unique i (hβ i) (d.rep₁_one_self i) h1
  apply ext d
  · change w.g₀ * α i h₀ = actR₁_g₀ d i (β i h₀) w.g₀ w.tail
    unfold actR₁_g₀
    rw [if_pos hd.1, hd.2, map_mul, ← mul_assoc, ← d.spec₀ i w.g₀]
  · change w.tail = actR₁_tail d i (β i h₀) w.g₀ w.tail
    unfold actR₁_tail
    rw [if_pos hd.1]

private def permR₀ (x : G₀) : Equiv.Perm (NormalWord d) where
  toFun := actR₀ d x
  invFun := actR₀ d x⁻¹
  left_inv w := by rw [← actR₀_mul, mul_inv_cancel, actR₀_one]
  right_inv w := by rw [← actR₀_mul, inv_mul_cancel, actR₀_one]

private noncomputable def permR₁ (hα : ∀ i, Function.Injective (α i)) (hβ : ∀ i, Function.Injective (β i))
    (i : I) (y : G i) : Equiv.Perm (NormalWord d) where
  toFun := actR₁ d i y
  invFun := actR₁ d i y⁻¹
  left_inv w := by rw [← actR₁_mul d hα hβ, mul_inv_cancel, actR₁_one d hα hβ]
  right_inv w := by rw [← actR₁_mul d hα hβ, inv_mul_cancel, actR₁_one d hα hβ]

/-- Right action of `StarGroup` on `NormalWord`, packaged via `MulOpposite`. -/
noncomputable def actR (hα : ∀ i, Function.Injective (α i)) (hβ : ∀ i, Function.Injective (β i)) :
    StarGroup G₀ G H α β →* (Equiv.Perm (NormalWord d))ᵐᵒᵖ :=
  StarGroup.lift
    { toFun := fun x => MulOpposite.op (permR₀ d x)
      map_one' := by
        apply MulOpposite.unop_injective
        exact Equiv.Perm.ext fun w => actR₀_one d w
      map_mul' := fun x₁ x₂ => by
        apply MulOpposite.unop_injective
        exact Equiv.Perm.ext fun w => actR₀_mul d x₁ x₂ w }
    (fun i =>
      { toFun := fun y => MulOpposite.op (permR₁ d hα hβ i y)
        map_one' := by
          apply MulOpposite.unop_injective
          exact Equiv.Perm.ext fun w => actR₁_one d hα hβ i w
        map_mul' := fun y₁ y₂ => by
          apply MulOpposite.unop_injective
          exact Equiv.Perm.ext fun w => actR₁_mul d hα hβ i y₁ y₂ w })
    (fun i h => by
      apply MulOpposite.unop_injective
      exact Equiv.Perm.ext fun w => actR_compat d hα hβ i h w)

/-- Canonical van der Waerden normal form of `k : StarGroup`. -/
noncomputable def nf (hα : ∀ i, Function.Injective (α i)) (hβ : ∀ i, Function.Injective (β i))
    (k : StarGroup G₀ G H α β) : NormalWord d :=
  (actR d hα hβ k).unop (empty d)

theorem eval_actR (hα : ∀ i, Function.Injective (α i)) (hβ : ∀ i, Function.Injective (β i))
    (k : StarGroup G₀ G H α β) (w : NormalWord d) :
    eval ((actR d hα hβ k).unop w) = eval w * k := by
  refine StarGroup.induction (P := fun x => ∀ w : NormalWord d,
      eval ((actR d hα hβ x).unop w) = eval w * x)
    ?_ ?_ ?_ ?_ k w
  · intro w; simp [actR, map_one]
  · intro x w
    change eval (actR₀ d x w) = _
    exact eval_actR₀ d x w
  · intro i y w
    change eval (actR₁ d i y w) = _
    exact eval_actR₁ d i y w
  · intro a b ha hb w
    rw [map_mul, MulOpposite.unop_mul, Equiv.Perm.mul_apply, hb, ha, mul_assoc]

theorem eval_nf (hα : ∀ i, Function.Injective (α i)) (hβ : ∀ i, Function.Injective (β i))
    (k : StarGroup G₀ G H α β) : eval (nf d hα hβ k) = k := by
  have h := eval_actR d hα hβ k (empty d)
  have he : eval (empty d) = 1 := by simp [empty, eval, evalTail]
  rwa [he, one_mul] at h

theorem nf_mul_ι₀ (hα : ∀ i, Function.Injective (α i)) (hβ : ∀ i, Function.Injective (β i))
    (k : StarGroup G₀ G H α β) (x : G₀) :
    nf d hα hβ (k * StarGroup.ι₀ x) = actR₀ d x (nf d hα hβ k) := by
  unfold nf
  rw [map_mul, MulOpposite.unop_mul, Equiv.Perm.mul_apply]
  have h : (actR d hα hβ (StarGroup.ι₀ x)).unop = permR₀ d x := by
    simp [actR, StarGroup.lift_ι₀]
  rw [h]
  rfl

theorem nf_mul_ι₁ (hα : ∀ i, Function.Injective (α i)) (hβ : ∀ i, Function.Injective (β i))
    (k : StarGroup G₀ G H α β) (i : I) (y : G i) :
    nf d hα hβ (k * StarGroup.ι₁ i y) = actR₁ d i y (nf d hα hβ k) := by
  unfold nf
  rw [map_mul, MulOpposite.unop_mul, Equiv.Perm.mul_apply]
  have h : (actR d hα hβ (StarGroup.ι₁ i y)).unop = permR₁ d hα hβ i y := by
    simp [actR, StarGroup.lift_ι₁]
  rw [h]
  rfl

private theorem nf_evalTail (hα : ∀ i, Function.Injective (α i)) (hβ : ∀ i, Function.Injective (β i))
    (t : List (Σ i : I, G₀ × G i)) (ht : ValidTail d t) :
    nf d hα hβ (evalTail t) = ⟨1, t, ht⟩ := by
  induction t with
  | nil =>
    change nf d hα hβ 1 = empty d
    unfold nf; rw [map_one, MulOpposite.unop_one, Equiv.Perm.one_apply]
  | cons a ts ih =>
    rcases a with ⟨i, q, r⟩
    have hts : ValidTail d ts := ht.2.2.2.1
    change nf d hα hβ (evalTail ts * StarGroup.ι₀ q * StarGroup.ι₁ i r) = ⟨1, ⟨i, q, r⟩ :: ts, ht⟩
    rw [nf_mul_ι₁, nf_mul_ι₀, ih hts]
    have hd₀ := d.decomp₀_unique i (hα i) ht.1 (by simp : q = q * α i 1)
    have hd₁ := d.decomp₁_unique i (hβ i) ht.2.1 (by simp : β i 1 * r = r * β i 1)
    apply ext d
    · change actR₁_g₀ d i r ((actR₀ d q ⟨1, ts, hts⟩).g₀) ts = 1
      unfold actR₀ actR₁_g₀
      dsimp only
      rw [one_mul, hd₀.1, hd₀.2, hd₁.1, hd₁.2, if_neg ht.2.2.1]
      cases hts_eq : ts with
      | nil => simp
      | cons b bs =>
        rcases b with ⟨j, _, _⟩
        dsimp only
        have hno : ¬(j = i ∧ q = 1) := fun ⟨hji, hq1⟩ => by
          have hv := ht.2.2.2.2
          rw [hts_eq] at hv
          exact hv hji.symm hq1
        rw [ite_ji_q1_neg _ _ hno, map_one]
    · change actR₁_tail d i r ((actR₀ d q ⟨1, ts, hts⟩).g₀) ts = ⟨i, q, r⟩ :: ts
      unfold actR₀ actR₁_tail
      dsimp only
      rw [one_mul, hd₀.1, hd₀.2, hd₁.1, if_neg ht.2.2.1]
      cases hts_eq : ts with
      | nil => rfl
      | cons b bs =>
        rcases b with ⟨j, _, _⟩
        dsimp only
        have hno : ¬(j = i ∧ q = 1) := fun ⟨hji, hq1⟩ => by
          have hv := ht.2.2.2.2
          rw [hts_eq] at hv
          exact hv hji.symm hq1
        rw [ite_ji_q1_neg _ _ hno]

theorem nf_eval (hα : ∀ i, Function.Injective (α i)) (hβ : ∀ i, Function.Injective (β i))
    (w : NormalWord d) : nf d hα hβ (eval w) = w := by
  unfold eval
  rw [nf_mul_ι₀, nf_evalTail d hα hβ w.tail w.valid]
  apply ext d
  · simp [actR₀]
  · rfl

theorem ι₀_injective (hα : ∀ i, Function.Injective (α i)) (hβ : ∀ i, Function.Injective (β i)) :
    Function.Injective (StarGroup.ι₀ (G₀ := G₀) (G := G) (H := H) (α := α) (β := β)) := by
  let d := defaultCosetData α β hα hβ
  intro g₁ g₂ heq
  have h1 : nf d hα hβ (StarGroup.ι₀ g₁) = ⟨g₁, [], trivial⟩ := by
    rw [← one_mul (StarGroup.ι₀ g₁), nf_mul_ι₀]
    have hone : nf d hα hβ 1 = empty d := by simp [nf, map_one]
    rw [hone]
    simp [actR₀, empty]
  have h2 : nf d hα hβ (StarGroup.ι₀ g₂) = ⟨g₂, [], trivial⟩ := by
    rw [← one_mul (StarGroup.ι₀ g₂), nf_mul_ι₀]
    have hone : nf d hα hβ 1 = empty d := by simp [nf, map_one]
    rw [hone]
    simp [actR₀, empty]
  have hn := congrArg (fun k => (nf d hα hβ k).g₀) heq
  rw [h1, h2] at hn
  exact hn

theorem ι₀_inter_ι₁ (hα : ∀ i, Function.Injective (α i)) (hβ : ∀ i, Function.Injective (β i))
    (i : I) (g₀ : G₀) (g₁ : G i) (heq : StarGroup.ι₀ (G := G) (H := H) (α := α) (β := β) g₀ = StarGroup.ι₁ i g₁) :
    ∃ h : H i, g₀ = α i h ∧ g₁ = β i h := by
  let d := defaultCosetData α β hα hβ
  have hone : nf d hα hβ 1 = empty d := by simp [nf, map_one]
  have h_nf0 : (nf d hα hβ (StarGroup.ι₀ g₀)).tail = [] := by
    rw [← one_mul (StarGroup.ι₀ g₀), nf_mul_ι₀, hone]
    simp [actR₀, empty]
  have h_nf1 : nf d hα hβ (StarGroup.ι₁ i g₁) = actR₁ d i g₁ (empty d) := by
    rw [← one_mul (StarGroup.ι₁ i g₁), nf_mul_ι₁, hone]
  have hm : g₁ ∈ (β i).range := by
    by_contra hnot
    have hr_ne : d.rep₁ i g₁ ≠ 1 := fun h1 => hnot ((d.rep₁_one i g₁).mp h1)
    have h1 : (nf d hα hβ (StarGroup.ι₁ i g₁)).tail ≠ [] := by
      rw [h_nf1]
      change actR₁_tail d i g₁ 1 [] ≠ []
      unfold actR₁_tail
      dsimp only
      rw [d.rep₀_one_self, d.hid₀_one_self i (hα i), map_one, one_mul, if_neg hr_ne]
      simp
    rw [← heq, h_nf0] at h1
    exact h1 rfl
  rcases hm with ⟨h, rfl⟩
  rw [← StarGroup.ι₀_comp_α i h] at heq
  exact ⟨h, ι₀_injective hα hβ heq, rfl⟩

theorem ι₁_injective (hα : ∀ i, Function.Injective (α i)) (hβ : ∀ i, Function.Injective (β i))
    (i : I) : Function.Injective (StarGroup.ι₁ (G₀ := G₀) (G := G) (H := H) (α := α) (β := β) i) := by
  let d := defaultCosetData α β hα hβ
  intro x₁ x₂ heq
  have hone : nf d hα hβ 1 = empty d := by simp [nf, map_one]
  have hr₁_eq : nf d hα hβ (StarGroup.ι₁ i x₁) = actR₁ d i x₁ (empty d) := by
    rw [← one_mul (StarGroup.ι₁ i x₁), nf_mul_ι₁, hone]
  have hr₂_eq : nf d hα hβ (StarGroup.ι₁ i x₂) = actR₁ d i x₂ (empty d) := by
    rw [← one_mul (StarGroup.ι₁ i x₂), nf_mul_ι₁, hone]
  by_cases hx₁ : x₁ ∈ (β i).range
  · rcases hx₁ with ⟨h₁, rfl⟩
    rw [← StarGroup.ι₀_comp_α i h₁] at heq
    rcases ι₀_inter_ι₁ hα hβ i (α i h₁) x₂ heq with ⟨h₂, ha, hb⟩
    rw [hα i ha, hb]
  · have hr_ne₁ : d.rep₁ i x₁ ≠ 1 := fun h1 => hx₁ ((d.rep₁_one i x₁).mp h1)
    have hnf₁ : nf d hα hβ (StarGroup.ι₁ i x₁) =
        ⟨α i (d.hid₁ i x₁), [⟨i, 1, d.rep₁ i x₁⟩],
          ⟨d.rep₀_one_self i, d.rep₁_idem i _, hr_ne₁, trivial, trivial⟩⟩ := by
      rw [hr₁_eq]
      apply ext d
      · change actR₁_g₀ d i x₁ 1 [] = α i (d.hid₁ i x₁)
        unfold actR₁_g₀
        dsimp only
        rw [d.hid₀_one_self i (hα i), map_one, one_mul, if_neg hr_ne₁]
      · change actR₁_tail d i x₁ 1 [] = [⟨i, 1, d.rep₁ i x₁⟩]
        unfold actR₁_tail
        dsimp only
        rw [d.rep₀_one_self, d.hid₀_one_self i (hα i), map_one, one_mul, if_neg hr_ne₁]
    have hx₂ : x₂ ∉ (β i).range := fun ⟨h₂, hh₂⟩ => by
      rw [← hh₂, ← StarGroup.ι₀_comp_α i h₂] at heq
      rcases ι₀_inter_ι₁ hα hβ i (α i h₂) x₁ heq.symm with ⟨h₁, _, hb⟩
      exact hx₁ ⟨h₁, hb.symm⟩
    have hr_ne₂ : d.rep₁ i x₂ ≠ 1 := fun h1 => hx₂ ((d.rep₁_one i x₂).mp h1)
    have hnf₂ : nf d hα hβ (StarGroup.ι₁ i x₂) =
        ⟨α i (d.hid₁ i x₂), [⟨i, 1, d.rep₁ i x₂⟩],
          ⟨d.rep₀_one_self i, d.rep₁_idem i _, hr_ne₂, trivial, trivial⟩⟩ := by
      rw [hr₂_eq]
      apply ext d
      · change actR₁_g₀ d i x₂ 1 [] = α i (d.hid₁ i x₂)
        unfold actR₁_g₀
        dsimp only
        rw [d.hid₀_one_self i (hα i), map_one, one_mul, if_neg hr_ne₂]
      · change actR₁_tail d i x₂ 1 [] = [⟨i, 1, d.rep₁ i x₂⟩]
        unfold actR₁_tail
        dsimp only
        rw [d.rep₀_one_self, d.hid₀_one_self i (hα i), map_one, one_mul, if_neg hr_ne₂]
    have h_eq := congrArg (nf d hα hβ) heq
    rw [hnf₁, hnf₂] at h_eq
    have hg₀ : α i (d.hid₁ i x₁) = α i (d.hid₁ i x₂) := congrArg NormalWord.g₀ h_eq
    have hhid : d.hid₁ i x₁ = d.hid₁ i x₂ := hα i hg₀
    have htl : (⟨i, 1, d.rep₁ i x₁⟩ : Σ j, G₀ × G j) = ⟨i, 1, d.rep₁ i x₂⟩ := by
      have ht := congrArg NormalWord.tail h_eq
      dsimp only at ht
      exact (List.cons.inj ht).1
    have hr_eq : d.rep₁ i x₁ = d.rep₁ i x₂ :=
      congrArg Prod.snd (eq_of_heq (Sigma.mk.inj_iff.mp htl).2)
    rw [d.spec₁ i x₁, d.spec₁ i x₂, hr_eq, hhid]

end
end NormalWord

end Section5_StarGroup

namespace Section6_BassSerreTree

open NormalWord

section
open Classical

variable {I : Type} {G₀ : Type} {G H : I → Type}
variable [Group G₀] [∀ i, Group (G i)] [∀ i, Group (H i)]
variable {α : ∀ i, H i →* G₀} {β : ∀ i, H i →* G i}

/-- Vertices of the Bass-Serre tree of `StarGroup`: hub cosets `K / G₀` and leaf cosets `K / G_i`. -/
abbrev BSVertex (α : ∀ i, H i →* G₀) (β : ∀ i, H i →* G i) :=
  (StarGroup G₀ G H α β ⧸ (StarGroup.ι₀ (G := G) (H := H) (α := α) (β := β)).range) ⊕
  (Σ i : I, StarGroup G₀ G H α β ⧸ (StarGroup.ι₁ (G₀ := G₀) (G := G) (H := H) (α := α) (β := β) i).range)

def baseHub (α : ∀ i, H i →* G₀) (β : ∀ i, H i →* G i) : BSVertex α β :=
  Sum.inl (QuotientGroup.mk 1)

def baseLeaf (α : ∀ i, H i →* G₀) (β : ∀ i, H i →* G i) (i : I) : BSVertex α β :=
  Sum.inr ⟨i, QuotientGroup.mk 1⟩

private theorem qmk_eq_iff {K : Type} [Group K] (S : Subgroup K) (a b : K) :
    (QuotientGroup.mk a : K ⧸ S) = QuotientGroup.mk b ↔ a⁻¹ * b ∈ S := by
  change Quotient.mk (QuotientGroup.leftRel S) a = Quotient.mk (QuotientGroup.leftRel S) b ↔ _
  rw [Quotient.eq]
  exact QuotientGroup.leftRel_apply

/-- Normal-word tail invariant for hub cosets `K / ι₀(G₀)`. -/
noncomputable def hubKey (hα : ∀ i, Function.Injective (α i)) (hβ : ∀ i, Function.Injective (β i))
    (k : StarGroup G₀ G H α β) : List (Σ j : I, G₀ × G j) :=
  (nf (defaultCosetData α β hα hβ) hα hβ k).tail

theorem hubKey_mul_ι₀ (hα : ∀ i, Function.Injective (α i)) (hβ : ∀ i, Function.Injective (β i))
    (k : StarGroup G₀ G H α β) (g₀ : G₀) :
    hubKey hα hβ (k * StarGroup.ι₀ g₀) = hubKey hα hβ k := by
  simp [hubKey, nf_mul_ι₀, actR₀]

theorem hubKey_eq_iff (hα : ∀ i, Function.Injective (α i)) (hβ : ∀ i, Function.Injective (β i))
    (k₁ k₂ : StarGroup G₀ G H α β) :
    hubKey hα hβ k₁ = hubKey hα hβ k₂ ↔
      (QuotientGroup.mk k₁ : StarGroup G₀ G H α β ⧸ (StarGroup.ι₀).range) = QuotientGroup.mk k₂ := by
  let d := defaultCosetData α β hα hβ
  rw [qmk_eq_iff]
  constructor
  · intro ht
    have h1 := eval_nf d hα hβ k₁
    have h2 := eval_nf d hα hβ k₂
    change (evalTail (nf d hα hβ k₁).tail * StarGroup.ι₀ (nf d hα hβ k₁).g₀) = k₁ at h1
    change (evalTail (nf d hα hβ k₂).tail * StarGroup.ι₀ (nf d hα hβ k₂).g₀) = k₂ at h2
    have hts : (nf d hα hβ k₁).tail = (nf d hα hβ k₂).tail := ht
    refine ⟨(nf d hα hβ k₁).g₀⁻¹ * (nf d hα hβ k₂).g₀, ?_⟩
    rw [map_mul, map_inv]
    symm
    calc k₁⁻¹ * k₂
        = (evalTail (nf d hα hβ k₁).tail * StarGroup.ι₀ (nf d hα hβ k₁).g₀)⁻¹ *
            (evalTail (nf d hα hβ k₂).tail * StarGroup.ι₀ (nf d hα hβ k₂).g₀) := by rw [h1, h2]
      _ = (StarGroup.ι₀ (nf d hα hβ k₁).g₀)⁻¹ *
            ((evalTail (nf d hα hβ k₁).tail)⁻¹ * evalTail (nf d hα hβ k₁).tail) *
            StarGroup.ι₀ (nf d hα hβ k₂).g₀ := by rw [hts, mul_inv_rev]; simp [mul_assoc]
      _ = (StarGroup.ι₀ (nf d hα hβ k₁).g₀)⁻¹ * StarGroup.ι₀ (nf d hα hβ k₂).g₀ := by
            rw [inv_mul_cancel, mul_one]
  · rintro ⟨g₀, hg₀⟩
    have hk : k₂ = k₁ * StarGroup.ι₀ g₀ := by
      calc k₂ = k₁ * (k₁⁻¹ * k₂) := by group
        _ = k₁ * StarGroup.ι₀ g₀ := by rw [← hg₀]
    rw [hk, hubKey_mul_ι₀]

/-- Lifted tail of a hub coset `K / ι₀(G₀)`. -/
noncomputable def hubTail (hα : ∀ i, Function.Injective (α i)) (hβ : ∀ i, Function.Injective (β i)) :
    (StarGroup G₀ G H α β ⧸ (StarGroup.ι₀ (G := G) (H := H) (α := α) (β := β)).range) →
      List (Σ j : I, G₀ × G j) :=
  Quotient.lift (hubKey hα hβ) (fun a b hab => by
    have hmk : (QuotientGroup.mk a : StarGroup G₀ G H α β ⧸ StarGroup.ι₀.range) = QuotientGroup.mk b :=
      Quotient.sound hab
    exact (hubKey_eq_iff hα hβ a b).mpr hmk)

@[simp]
theorem hubTail_mk (hα : ∀ i, Function.Injective (α i)) (hβ : ∀ i, Function.Injective (β i))
    (k : StarGroup G₀ G H α β) :
    hubTail hα hβ (QuotientGroup.mk k) = hubKey hα hβ k := rfl

theorem hubTail_valid (hα : ∀ i, Function.Injective (α i)) (hβ : ∀ i, Function.Injective (β i))
    (c : StarGroup G₀ G H α β ⧸ (StarGroup.ι₀ (G := G) (H := H) (α := α) (β := β)).range) :
    ValidTail (defaultCosetData α β hα hβ) (hubTail hα hβ c) :=
  Quotient.inductionOn c (fun k => (nf (defaultCosetData α β hα hβ) hα hβ k).valid)

theorem hubTail_eq_nil_iff (hα : ∀ i, Function.Injective (α i)) (hβ : ∀ i, Function.Injective (β i))
    (c : StarGroup G₀ G H α β ⧸ (StarGroup.ι₀ (G := G) (H := H) (α := α) (β := β)).range) :
    hubTail hα hβ c = [] ↔ c = QuotientGroup.mk 1 := by
  refine Quotient.inductionOn c (fun k => ?_)
  have h1 : hubKey hα hβ (1 : StarGroup G₀ G H α β) = [] := by
    simp [hubKey, nf, map_one, empty]
  change hubKey hα hβ k = [] ↔ (QuotientGroup.mk k : _ ⧸ StarGroup.ι₀.range) = QuotientGroup.mk 1
  rw [← h1]
  exact hubKey_eq_iff hα hβ k 1

theorem qmk₀_eval_hubTail (hα : ∀ i, Function.Injective (α i)) (hβ : ∀ i, Function.Injective (β i))
    (c : StarGroup G₀ G H α β ⧸ (StarGroup.ι₀ (G := G) (H := H) (α := α) (β := β)).range) :
    QuotientGroup.mk (evalTail (hubTail hα hβ c)) = c := by
  refine Quotient.inductionOn c (fun k => ?_)
  rw [hubTail_mk]
  symm
  rw [← hubKey_eq_iff hα hβ k (evalTail (hubKey hα hβ k))]
  change (nf (defaultCosetData α β hα hβ) hα hβ k).tail =
    (nf (defaultCosetData α β hα hβ) hα hβ (evalTail (nf _ hα hβ k).tail)).tail
  rw [nf_evalTail _ hα hβ _ (nf _ hα hβ k).valid]

/-- Canonical invariant `(tail, q)` for leaf cosets `K / ι₁(G i)`. -/
noncomputable def leafKey (hα : ∀ j, Function.Injective (α j))
    (hβ : ∀ j, Function.Injective (β j)) (i : I)
    (k : StarGroup G₀ G H α β) : List (Σ j : I, G₀ × G j) × G₀ :=
  let d := defaultCosetData α β hα hβ
  let w := nf d hα hβ k
  let q := d.rep₀ i w.g₀
  match w.tail with
  | ⟨j, q_m, _⟩ :: ts => if j = i ∧ q = 1 then (ts, q_m) else (w.tail, q)
  | [] => ([], q)

theorem leafKey_mul_ι₁ (hα : ∀ j, Function.Injective (α j))
    (hβ : ∀ j, Function.Injective (β j)) (i : I)
    (k : StarGroup G₀ G H α β) (y : G i) :
    leafKey hα hβ i (k * StarGroup.ι₁ i y) = leafKey hα hβ i k := by
  let d := defaultCosetData α β hα hβ
  unfold leafKey
  dsimp only
  change (let w' := nf d hα hβ (k * StarGroup.ι₁ i y)
      let q' := d.rep₀ i w'.g₀
      match w'.tail with
      | ⟨j, q_m, _⟩ :: ts => if j = i ∧ q' = 1 then (ts, q_m) else (w'.tail, q')
      | [] => ([], q')) =
    (let w := nf d hα hβ k
      let q := d.rep₀ i w.g₀
      match w.tail with
      | ⟨j, q_m, _⟩ :: ts => if j = i ∧ q = 1 then (ts, q_m) else (w.tail, q)
      | [] => ([], q))
  set w := nf d hα hβ k
  rw [nf_mul_ι₁]
  dsimp only
  have hwg : (actR₁ d i y w).g₀ = actR₁_g₀ d i y w.g₀ w.tail := rfl
  have hwt : (actR₁ d i y w).tail = actR₁_tail d i y w.g₀ w.tail := rfl
  rw [hwg, hwt]
  set q := d.rep₀ i w.g₀
  set h := d.hid₀ i w.g₀
  set r := d.rep₁ i (β i h * y)
  set h' := d.hid₁ i (β i h * y)
  by_cases hr : r = 1
  · have hg' : actR₁_g₀ d i y w.g₀ w.tail = q * α i h' := by
      unfold actR₁_g₀; exact if_pos hr
    have ht' : actR₁_tail d i y w.g₀ w.tail = w.tail := by
      unfold actR₁_tail; exact if_pos hr
    have hq' : d.rep₀ i (q * α i h') = q :=
      (d.decomp₀_unique i (hα i) (d.rep₀_idem i w.g₀) (rfl : q * α i h' = q * α i h')).1
    rw [hg', ht', hq']
  · cases htail : w.tail with
    | nil =>
      have hg' : actR₁_g₀ d i y w.g₀ [] = α i h' := by
        unfold actR₁_g₀; exact if_neg hr
      have ht' : actR₁_tail d i y w.g₀ [] = [⟨i, q, r⟩] := by
        unfold actR₁_tail; exact if_neg hr
      have hq' : d.rep₀ i (α i h') = 1 :=
        (d.decomp₀_unique i (hα i) (d.rep₀_one_self i) (by simp : α i h' = 1 * α i h')).1
      rw [hg', ht', hq']
      simp
    | cons a ts =>
      rcases a with ⟨j, q_m, r_m⟩
      dsimp only
      by_cases hqi : j = i ∧ q = 1
      · rcases hqi with ⟨rfl, hq1⟩
        set r' := d.rep₁ j (r_m * r)
        set h'' := d.hid₁ j (r_m * r)
        by_cases hr' : r' = 1
        · have hg' : actR₁_g₀ d j y w.g₀ (⟨j, q_m, r_m⟩ :: ts) = q_m * α j (h'' * h') := by
            unfold actR₁_g₀; dsimp only; rw [if_neg hr, dif_pos rfl, if_pos hq1, if_pos hr']
          have ht' : actR₁_tail d j y w.g₀ (⟨j, q_m, r_m⟩ :: ts) = ts := by
            unfold actR₁_tail; dsimp only; rw [if_neg hr, dif_pos rfl, if_pos hq1, if_pos hr']
          have hv := htail ▸ w.valid
          have hq' : d.rep₀ j (q_m * α j (h'' * h')) = q_m :=
            (d.decomp₀_unique j (hα j) hv.1 (rfl : q_m * α j (h'' * h') = q_m * α j (h'' * h'))).1
          rw [hg', ht', hq', if_pos ⟨rfl, hq1⟩]
          cases hts : ts with
          | nil => rfl
          | cons b bs =>
            rcases b with ⟨k', q_k, r_k⟩
            dsimp only
            have hno : ¬(k' = j ∧ q_m = 1) := fun ⟨hkj, hqm1⟩ => by
              have hv2 := hv.2.2.2.2
              rw [hts] at hv2
              exact hv2 hkj.symm hqm1
            rw [if_neg hno]
        · have hg' : actR₁_g₀ d j y w.g₀ (⟨j, q_m, r_m⟩ :: ts) = α j (h'' * h') := by
            unfold actR₁_g₀; dsimp only; rw [if_neg hr, dif_pos rfl, if_pos hq1, if_neg hr']
          have ht' : actR₁_tail d j y w.g₀ (⟨j, q_m, r_m⟩ :: ts) = ⟨j, q_m, r'⟩ :: ts := by
            unfold actR₁_tail; dsimp only; rw [if_neg hr, dif_pos rfl, if_pos hq1, if_neg hr']
          have hq' : d.rep₀ j (α j (h'' * h')) = 1 :=
            (d.decomp₀_unique j (hα j) (d.rep₀_one_self j) (by simp : α j (h'' * h') = 1 * α j (h'' * h'))).1
          have h1j : j = j ∧ (1 : G₀) = 1 := ⟨rfl, rfl⟩
          have hjq : j = j ∧ q = 1 := ⟨rfl, hq1⟩
          rw [hg', ht', hq']
          dsimp only
          rw [if_pos h1j, if_pos hjq]
      · have hg' : actR₁_g₀ d i y w.g₀ (⟨j, q_m, r_m⟩ :: ts) = α i h' := by
          unfold actR₁_g₀; dsimp only; rw [if_neg hr, ite_ji_q1_neg _ _ hqi]
        have ht' : actR₁_tail d i y w.g₀ (⟨j, q_m, r_m⟩ :: ts) =
            ⟨i, q, r⟩ :: ⟨j, q_m, r_m⟩ :: ts := by
          unfold actR₁_tail; dsimp only; rw [if_neg hr, ite_ji_q1_neg _ _ hqi]
        have hq' : d.rep₀ i (α i h') = 1 :=
          (d.decomp₀_unique i (hα i) (d.rep₀_one_self i) (by simp : α i h' = 1 * α i h')).1
        have h1i : i = i ∧ (1 : G₀) = 1 := ⟨rfl, rfl⟩
        rw [hg', ht', hq']
        dsimp only
        rw [if_pos h1i, if_neg hqi]

theorem leafKey_eval (hα : ∀ j, Function.Injective (α j))
    (hβ : ∀ j, Function.Injective (β j)) (i : I) (k : StarGroup G₀ G H α β) :
    ∃ z : G i, k = evalTail (leafKey hα hβ i k).1 * StarGroup.ι₀ (leafKey hα hβ i k).2 * StarGroup.ι₁ i z := by
  let d := defaultCosetData α β hα hβ
  set w := nf d hα hβ k
  set q := d.rep₀ i w.g₀
  set h := d.hid₀ i w.g₀
  have hwg : w.g₀ = q * α i h := d.spec₀ i w.g₀
  have hnf_k : evalTail w.tail * StarGroup.ι₀ w.g₀ = k := eval_nf d hα hβ k
  cases htail : w.tail with
  | nil =>
    have hres : leafKey hα hβ i k = ([], q) := by
      unfold leafKey; dsimp only
      change (match w.tail with
        | ⟨j, q_m, _⟩ :: ts => if j = i ∧ q = 1 then (ts, q_m) else (w.tail, q)
        | [] => ([], q)) = ([], q)
      rw [htail]
    refine ⟨β i h, ?_⟩
    rw [hres, ← hnf_k, htail, hwg]
    simp only [evalTail, one_mul, map_mul, StarGroup.ι₀_comp_α]
  | cons a ts =>
    rcases a with ⟨j, q_m, r_m⟩
    by_cases hqi : j = i ∧ q = 1
    · rcases hqi with ⟨rfl, hq1⟩
      have hres : leafKey hα hβ j k = (ts, q_m) := by
        unfold leafKey; dsimp only
        change (match w.tail with
          | ⟨j', q_m', _⟩ :: ts' => if j' = j ∧ q = 1 then (ts', q_m') else (w.tail, q)
          | [] => ([], q)) = (ts, q_m)
        rw [htail]; dsimp only; rw [if_pos ⟨rfl, hq1⟩]
      refine ⟨r_m * β j h, ?_⟩
      rw [hres, ← hnf_k, htail, hwg, hq1, one_mul, StarGroup.ι₀_comp_α]
      simp [evalTail, map_mul, mul_assoc]
    · have hres : leafKey hα hβ i k = (w.tail, q) := by
        unfold leafKey; dsimp only
        change (match w.tail with
          | ⟨j', q_m', _⟩ :: ts' => if j' = i ∧ q = 1 then (ts', q_m') else (w.tail, q)
          | [] => ([], q)) = (w.tail, q)
        rw [htail]; dsimp only; rw [if_neg hqi]
      refine ⟨β i h, ?_⟩
      rw [hres, ← hnf_k, htail, hwg, map_mul, StarGroup.ι₀_comp_α, mul_assoc]

theorem leafKey_valid (hα : ∀ j, Function.Injective (α j))
    (hβ : ∀ j, Function.Injective (β j)) (i : I) (k : StarGroup G₀ G H α β) :
    ValidTail (defaultCosetData α β hα hβ) (leafKey hα hβ i k).1 ∧
    (defaultCosetData α β hα hβ).rep₀ i (leafKey hα hβ i k).2 = (leafKey hα hβ i k).2 ∧
    (match (leafKey hα hβ i k).1 with
      | [] => True
      | ⟨j, _, _⟩ :: _ => j = i → (leafKey hα hβ i k).2 ≠ 1) := by
  let d := defaultCosetData α β hα hβ
  set w := nf d hα hβ k
  unfold leafKey
  dsimp only
  cases htail : w.tail with
  | nil => exact ⟨trivial, d.rep₀_idem i _, trivial⟩
  | cons a ts =>
    rcases a with ⟨j, q_m, r_m⟩
    dsimp only
    have hv := htail ▸ w.valid
    by_cases hqi : j = i ∧ d.rep₀ i w.g₀ = 1
    · rcases hqi with ⟨rfl, hq1⟩
      rw [if_pos ⟨rfl, hq1⟩]
      refine ⟨hv.2.2.2.1, hv.1, ?_⟩
      cases hts : ts with
      | nil => trivial
      | cons b bs =>
        rcases b with ⟨k', _, _⟩
        dsimp only
        intro hkj hqm1
        have hv2 := hv.2.2.2.2
        rw [hts] at hv2
        exact hv2 hkj.symm hqm1
    · rw [if_neg hqi]
      refine ⟨hv, d.rep₀_idem i _, ?_⟩
      intro hji hq1
      exact hqi ⟨hji, hq1⟩

theorem leafKey_evalTail_mul_ι₀ (hα : ∀ j, Function.Injective (α j))
    (hβ : ∀ j, Function.Injective (β j)) (i : I)
    (t : List (Σ j : I, G₀ × G j)) (q : G₀)
    (ht : ValidTail (defaultCosetData α β hα hβ) t)
    (hq : (defaultCosetData α β hα hβ).rep₀ i q = q)
    (hhead : ∀ j q_m r_m ts, t = ⟨j, q_m, r_m⟩ :: ts → j = i → q ≠ 1) :
    leafKey hα hβ i (evalTail t * StarGroup.ι₀ q) = (t, q) := by
  let d := defaultCosetData α β hα hβ
  unfold leafKey
  dsimp only
  have hnf : nf d hα hβ (evalTail t * StarGroup.ι₀ q) = actR₀ d q ⟨1, t, ht⟩ := by
    rw [nf_mul_ι₀, nf_evalTail d hα hβ t ht]
  rw [hnf]
  simp only [actR₀, one_mul, hq]
  cases hteq : t with
  | nil => rfl
  | cons a ts =>
    rcases a with ⟨j, q_m, r_m⟩
    dsimp only
    have hno : ¬(j = i ∧ q = 1) := fun ⟨hji, hq1⟩ => hhead j q_m r_m ts hteq hji hq1
    rw [if_neg hno]

/-- Lifted invariant `(tail, q)` of a leaf coset `K / ι₁(G i)`. -/
noncomputable def leafRep (hα : ∀ j, Function.Injective (α j))
    (hβ : ∀ j, Function.Injective (β j)) (i : I) :
    (StarGroup G₀ G H α β ⧸ (StarGroup.ι₁ (G₀ := G₀) (G := G) (H := H) (α := α) (β := β) i).range) →
      List (Σ j : I, G₀ × G j) × G₀ :=
  Quotient.lift (leafKey hα hβ i) (fun a b hab => by
    have hrel : a⁻¹ * b ∈ (StarGroup.ι₁ (G₀ := G₀) (G := G) (H := H) (α := α) (β := β) i).range :=
      QuotientGroup.leftRel_apply.mp hab
    rcases hrel with ⟨y, hy⟩
    have hb : b = a * StarGroup.ι₁ i y := by
      calc b = a * (a⁻¹ * b) := by group
        _ = a * StarGroup.ι₁ i y := by rw [← hy]
    rw [hb, leafKey_mul_ι₁])

@[simp]
theorem leafRep_mk (hα : ∀ j, Function.Injective (α j)) (hβ : ∀ j, Function.Injective (β j))
    (i : I) (k : StarGroup G₀ G H α β) :
    leafRep hα hβ i (QuotientGroup.mk k) = leafKey hα hβ i k := rfl

theorem qmk₁_eval_leafRep (hα : ∀ j, Function.Injective (α j)) (hβ : ∀ j, Function.Injective (β j))
    (i : I) (c : StarGroup G₀ G H α β ⧸ (StarGroup.ι₁ (G₀ := G₀) (G := G) (H := H) (α := α) (β := β) i).range) :
    QuotientGroup.mk (evalTail (leafRep hα hβ i c).1 * StarGroup.ι₀ (leafRep hα hβ i c).2) = c := by
  refine Quotient.inductionOn c (fun k => ?_)
  rw [leafRep_mk]
  rcases leafKey_eval hα hβ i k with ⟨z, hz⟩
  rw [qmk_eq_iff]
  refine ⟨z, ?_⟩
  symm
  calc (evalTail (leafKey hα hβ i k).1 * StarGroup.ι₀ (leafKey hα hβ i k).2)⁻¹ * k
      = (evalTail (leafKey hα hβ i k).1 * StarGroup.ι₀ (leafKey hα hβ i k).2)⁻¹ *
          ((evalTail (leafKey hα hβ i k).1 * StarGroup.ι₀ (leafKey hα hβ i k).2) * StarGroup.ι₁ i z) := by
          conv_rhs => rw [← hz]
    _ = StarGroup.ι₁ i z := by group

/-- The Bass-Serre tree of `StarGroup` rooted at the base hub `G₀`. -/
noncomputable def bsTree (hα : ∀ i, Function.Injective (α i)) (hβ : ∀ i, Function.Injective (β i)) :
    RootedTree (BSVertex α β) where
  root := baseHub α β
  depth
    | Sum.inl c => 2 * (hubTail hα hβ c).length
    | Sum.inr ⟨i, c⟩ => 2 * (leafRep hα hβ i c).1.length + 1
  parent
    | Sum.inl c =>
      match hubTail hα hβ c with
      | [] => baseHub α β
      | ⟨i, q, _⟩ :: ts => Sum.inr ⟨i, QuotientGroup.mk (evalTail ts * StarGroup.ι₀ q)⟩
    | Sum.inr ⟨i, c⟩ => Sum.inl (QuotientGroup.mk (evalTail (leafRep hα hβ i c).1))
  depth_root := by
    change 2 * (hubTail hα hβ (QuotientGroup.mk 1)).length = 0
    have h1 : hubTail hα hβ (QuotientGroup.mk 1) = [] := (hubTail_eq_nil_iff hα hβ _).mpr rfl
    rw [h1]; rfl
  parent_root := by
    have h1 : hubTail hα hβ (QuotientGroup.mk 1) = [] := (hubTail_eq_nil_iff hα hβ _).mpr rfl
    change (match hubTail hα hβ (QuotientGroup.mk 1) with
      | [] => baseHub α β
      | ⟨i, q, _⟩ :: ts => Sum.inr ⟨i, QuotientGroup.mk (evalTail ts * StarGroup.ι₀ q)⟩) = baseHub α β
    rw [h1]
  eq_root_of_depth_zero := fun v hv => by
    cases v with
    | inl c =>
      change 2 * (hubTail hα hβ c).length = 0 at hv
      have hlen : (hubTail hα hβ c).length = 0 := by omega
      have hnil : hubTail hα hβ c = [] := List.length_eq_zero_iff.mp hlen
      rw [(hubTail_eq_nil_iff hα hβ c).mp hnil]; rfl
    | inr p =>
      rcases p with ⟨i, c⟩
      change 2 * (leafRep hα hβ i c).1.length + 1 = 0 at hv
      omega
  depth_parent := fun v hv => by
    cases v with
    | inl c =>
      have hne : hubTail hα hβ c ≠ [] := fun hnil =>
        hv (congrArg Sum.inl ((hubTail_eq_nil_iff hα hβ c).mp hnil))
      have hval := hubTail_valid hα hβ c
      cases hht : hubTail hα hβ c with
      | nil => exact absurd hht hne
      | cons a ts =>
        rcases a with ⟨i, q, r⟩
        rw [hht] at hval
        dsimp only
        rw [hht]
        have hhead : ∀ j q_m r_m ts', ts = ⟨j, q_m, r_m⟩ :: ts' → j = i → q ≠ 1 := by
          intro j q_m r_m ts' hts hji hq1
          have hv2 := hval.2.2.2.2
          rw [hts] at hv2
          exact hv2 hji.symm hq1
        have hrep : (leafRep hα hβ i (QuotientGroup.mk (evalTail ts * StarGroup.ι₀ q))).1 = ts := by
          rw [leafRep_mk, leafKey_evalTail_mul_ι₀ hα hβ i ts q hval.2.2.2.1 hval.1 hhead]
        change (2 * (leafRep hα hβ i (QuotientGroup.mk (evalTail ts * StarGroup.ι₀ q))).1.length + 1) + 1 =
          2 * (⟨i, (q, r)⟩ :: ts).length
        rw [hrep]
        simp [List.length_cons]
        omega
    | inr p =>
      rcases p with ⟨i, c⟩
      dsimp only
      refine Quotient.inductionOn c (fun k => ?_)
      have hval := leafKey_valid hα hβ i k
      rw [leafRep_mk]
      change 2 * (hubTail hα hβ (QuotientGroup.mk (evalTail (leafKey hα hβ i k).1))).length + 1 =
        2 * (leafKey hα hβ i k).1.length + 1
      rw [hubTail_mk]
      have hht : hubKey hα hβ (evalTail (leafKey hα hβ i k).1) = (leafKey hα hβ i k).1 := by
        unfold hubKey
        rw [nf_evalTail _ hα hβ _ hval.1]
      rw [hht]

/-- Adjacency in `bsTree` holds iff `u` and `v` share a common StarGroup representative. -/
theorem bsTree_adj_iff (hα : ∀ i, Function.Injective (α i)) (hβ : ∀ i, Function.Injective (β i))
    (u v : BSVertex α β) :
    (bsTree hα hβ).Adj u v ↔
      ∃ (i : I) (k : StarGroup G₀ G H α β),
        (u = Sum.inl (QuotientGroup.mk k) ∧ v = Sum.inr ⟨i, QuotientGroup.mk k⟩) ∨
        (u = Sum.inr ⟨i, QuotientGroup.mk k⟩ ∧ v = Sum.inl (QuotientGroup.mk k)) := by
  let d := defaultCosetData α β hα hβ
  constructor
  · have h_dir : ∀ {x y : BSVertex α β},
        x ≠ (bsTree hα hβ).root → (bsTree hα hβ).parent x = y →
        ∃ (i : I) (k : StarGroup G₀ G H α β),
          (x = Sum.inl (QuotientGroup.mk k) ∧ y = Sum.inr ⟨i, QuotientGroup.mk k⟩) ∨
          (x = Sum.inr ⟨i, QuotientGroup.mk k⟩ ∧ y = Sum.inl (QuotientGroup.mk k)) := by
      intro x y hx hpar
      cases x with
      | inl c =>
        have hne : hubTail hα hβ c ≠ [] := fun hnil =>
          hx (congrArg Sum.inl ((hubTail_eq_nil_iff hα hβ c).mp hnil))
        change (match hubTail hα hβ c with
          | [] => baseHub α β
          | ⟨i, q, _⟩ :: ts =>
            Sum.inr ⟨i, QuotientGroup.mk (evalTail ts * StarGroup.ι₀ q)⟩) = y at hpar
        cases hht : hubTail hα hβ c with
        | nil => exact absurd hht hne
        | cons a ts =>
          rcases a with ⟨i, q, r⟩
          rw [hht] at hpar
          dsimp only at hpar
          refine ⟨i, evalTail ts * StarGroup.ι₀ q * StarGroup.ι₁ i r, Or.inl ⟨?_, ?_⟩⟩
          · congr 1
            have hc := qmk₀_eval_hubTail hα hβ c
            rw [hht] at hc
            exact hc.symm
          · rw [← hpar]
            congr 1
            ext1
            · rfl
            · apply heq_of_eq
              rw [qmk_eq_iff]
              exact ⟨r, by group⟩
      | inr p =>
        rcases p with ⟨i, c⟩
        change Sum.inl (QuotientGroup.mk (evalTail (leafRep hα hβ i c).1)) = y at hpar
        refine ⟨i, evalTail (leafRep hα hβ i c).1 * StarGroup.ι₀ (leafRep hα hβ i c).2, Or.inr ⟨?_, ?_⟩⟩
        · rw [qmk₁_eval_leafRep hα hβ i c]
        · rw [← hpar]
          congr 1
          rw [qmk_eq_iff]
          exact ⟨(leafRep hα hβ i c).2, by group⟩
    rintro (⟨hx, hp⟩ | ⟨hy, hp⟩)
    · exact h_dir hx hp
    · rcases h_dir hy hp with ⟨i, k, h1 | h2⟩
      · exact ⟨i, k, Or.inr ⟨h1.2, h1.1⟩⟩
      · exact ⟨i, k, Or.inl ⟨h2.2, h2.1⟩⟩
  · have h_base : ∀ (i : I) (k : StarGroup G₀ G H α β),
        (bsTree hα hβ).Adj (Sum.inl (QuotientGroup.mk k)) (Sum.inr ⟨i, QuotientGroup.mk k⟩) := by
      intro i k
      set w := nf d hα hβ k
      by_cases hmatch : ∃ ts q_m r_m, w.tail = ⟨i, q_m, r_m⟩ :: ts ∧ d.rep₀ i w.g₀ = 1
      · rcases hmatch with ⟨ts, q_m, r_m, hwt, hq1⟩
        left
        refine ⟨?_, ?_⟩
        · intro hroot
          have hnil : hubTail hα hβ (QuotientGroup.mk k) = [] :=
            (hubTail_eq_nil_iff hα hβ _).mpr (Sum.inl.inj hroot)
          change (nf d hα hβ k).tail = [] at hnil
          rw [hwt] at hnil
          cases hnil
        · change (match hubTail hα hβ (QuotientGroup.mk k) with
            | [] => baseHub α β
            | ⟨j, q', _⟩ :: ts' => Sum.inr ⟨j, QuotientGroup.mk (evalTail ts' * StarGroup.ι₀ q')⟩) =
            Sum.inr ⟨i, QuotientGroup.mk k⟩
          have hht : hubTail hα hβ (QuotientGroup.mk k) = ⟨i, q_m, r_m⟩ :: ts := hwt
          rw [hht]
          dsimp only
          have hlk : leafRep hα hβ i (QuotientGroup.mk k) = (ts, q_m) := by
            rw [leafRep_mk]
            unfold leafKey
            dsimp only
            change (match w.tail with
              | ⟨j, q_m', _⟩ :: ts' => if j = i ∧ d.rep₀ i w.g₀ = 1 then (ts', q_m') else (w.tail, d.rep₀ i w.g₀)
              | [] => ([], d.rep₀ i w.g₀)) = (ts, q_m)
            rw [hwt]
            dsimp only
            have hcond : i = i ∧ d.rep₀ i w.g₀ = 1 := ⟨rfl, hq1⟩
            rw [if_pos hcond]
          have hcoset := qmk₁_eval_leafRep hα hβ i (QuotientGroup.mk k)
          rw [hlk] at hcoset
          rw [hcoset]
      · right
        refine ⟨(fun h => by cases h), ?_⟩
        change Sum.inl (QuotientGroup.mk (evalTail (leafRep hα hβ i (QuotientGroup.mk k)).1)) =
          Sum.inl (QuotientGroup.mk k)
        congr 1
        have hlk1 : (leafRep hα hβ i (QuotientGroup.mk k)).1 = w.tail := by
          rw [leafRep_mk]
          unfold leafKey
          dsimp only
          change (match w.tail with
            | ⟨j, q_m, _⟩ :: ts => if j = i ∧ d.rep₀ i w.g₀ = 1 then (ts, q_m) else (w.tail, d.rep₀ i w.g₀)
            | [] => ([], d.rep₀ i w.g₀)).1 = w.tail
          cases hwt : w.tail with
          | nil => rfl
          | cons a ts =>
            rcases a with ⟨j, q_m, r_m⟩
            dsimp only
            have hno : ¬(j = i ∧ d.rep₀ i w.g₀ = 1) := by
              rintro ⟨rfl, hq1⟩
              exact hmatch ⟨ts, q_m, r_m, hwt, hq1⟩
            rw [if_neg hno]
        rw [hlk1, qmk_eq_iff]
        refine ⟨w.g₀, ?_⟩
        have hnf := eval_nf d hα hβ k
        change evalTail w.tail * StarGroup.ι₀ w.g₀ = k at hnf
        symm
        calc (evalTail w.tail)⁻¹ * k = (evalTail w.tail)⁻¹ * (evalTail w.tail * StarGroup.ι₀ w.g₀) := by rw [hnf]
          _ = StarGroup.ι₀ w.g₀ := by group
    rintro ⟨i, k, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact h_base i k
    · exact (bsTree hα hβ).adj_symm (h_base i k)

private def qLeftMul {K : Type} [Group K] (S : Subgroup K) (g : K) : K ⧸ S → K ⧸ S :=
  Quotient.map (fun x => g * x) (fun a b hab => by
    change (QuotientGroup.leftRel S).r a b at hab
    change (QuotientGroup.leftRel S).r (g * a) (g * b)
    rw [QuotientGroup.leftRel_apply] at hab ⊢
    have heq : (g * a)⁻¹ * (g * b) = a⁻¹ * b := by group
    rw [heq]
    exact hab)

private theorem qLeftMul_mk {K : Type} [Group K] (S : Subgroup K) (g x : K) :
    qLeftMul S g (QuotientGroup.mk x) = QuotientGroup.mk (g * x) := rfl

/-- Left translation action of `StarGroup` on `BSVertex`. -/
def bsAct (α : ∀ i, H i →* G₀) (β : ∀ i, H i →* G i) :
    StarGroup G₀ G H α β →* Equiv.Perm (BSVertex α β) where
  toFun g :=
    { toFun := fun
        | Sum.inl c => Sum.inl (qLeftMul _ g c)
        | Sum.inr ⟨i, c⟩ => Sum.inr ⟨i, qLeftMul _ g c⟩
      invFun := fun
        | Sum.inl c => Sum.inl (qLeftMul _ g⁻¹ c)
        | Sum.inr ⟨i, c⟩ => Sum.inr ⟨i, qLeftMul _ g⁻¹ c⟩
      left_inv := fun v => by
        cases v with
        | inl c =>
          refine Quotient.inductionOn c (fun x => ?_)
          change (Sum.inl (QuotientGroup.mk (g⁻¹ * (g * x))) : BSVertex α β) =
            Sum.inl (QuotientGroup.mk x)
          rw [inv_mul_cancel_left]
        | inr p =>
          rcases p with ⟨i, c⟩
          refine Quotient.inductionOn c (fun x => ?_)
          change (Sum.inr ⟨i, QuotientGroup.mk (g⁻¹ * (g * x))⟩ : BSVertex α β) =
            Sum.inr ⟨i, QuotientGroup.mk x⟩
          rw [inv_mul_cancel_left]
      right_inv := fun v => by
        cases v with
        | inl c =>
          refine Quotient.inductionOn c (fun x => ?_)
          change (Sum.inl (QuotientGroup.mk (g * (g⁻¹ * x))) : BSVertex α β) =
            Sum.inl (QuotientGroup.mk x)
          rw [mul_inv_cancel_left]
        | inr p =>
          rcases p with ⟨i, c⟩
          refine Quotient.inductionOn c (fun x => ?_)
          change (Sum.inr ⟨i, QuotientGroup.mk (g * (g⁻¹ * x))⟩ : BSVertex α β) =
            Sum.inr ⟨i, QuotientGroup.mk x⟩
          rw [mul_inv_cancel_left] }
  map_one' := by
    ext1 v
    cases v with
    | inl c =>
      refine Quotient.inductionOn c (fun x => ?_)
      change (Sum.inl (QuotientGroup.mk (1 * x)) : BSVertex α β) =
        Sum.inl (QuotientGroup.mk x)
      rw [one_mul]
    | inr p =>
      rcases p with ⟨i, c⟩
      refine Quotient.inductionOn c (fun x => ?_)
      change (Sum.inr ⟨i, QuotientGroup.mk (1 * x)⟩ : BSVertex α β) =
        Sum.inr ⟨i, QuotientGroup.mk x⟩
      rw [one_mul]
  map_mul' a b := by
    ext1 v
    cases v with
    | inl c =>
      refine Quotient.inductionOn c (fun x => ?_)
      change (Sum.inl (QuotientGroup.mk (a * b * x)) : BSVertex α β) =
        Sum.inl (QuotientGroup.mk (a * (b * x)))
      rw [mul_assoc]
    | inr p =>
      rcases p with ⟨i, c⟩
      refine Quotient.inductionOn c (fun x => ?_)
      change (Sum.inr ⟨i, QuotientGroup.mk (a * b * x)⟩ : BSVertex α β) =
        Sum.inr ⟨i, QuotientGroup.mk (a * (b * x))⟩
      rw [mul_assoc]

theorem bsAct_adj (hα : ∀ i, Function.Injective (α i)) (hβ : ∀ i, Function.Injective (β i))
    (g : StarGroup G₀ G H α β) (u v : BSVertex α β) :
    (bsTree hα hβ).Adj u v → (bsTree hα hβ).Adj (bsAct α β g u) (bsAct α β g v) := by
  intro huv
  rw [bsTree_adj_iff] at huv ⊢
  rcases huv with ⟨i, k, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact ⟨i, g * k, Or.inl ⟨rfl, rfl⟩⟩
  · exact ⟨i, g * k, Or.inr ⟨rfl, rfl⟩⟩

theorem bsAct_parity (hα : ∀ i, Function.Injective (α i)) (hβ : ∀ i, Function.Injective (β i))
    (g : StarGroup G₀ G H α β) (v : BSVertex α β) :
    (bsTree hα hβ).depth (bsAct α β g v) % 2 = (bsTree hα hβ).depth v % 2 := by
  cases v with
  | inl _ => change (2 * _) % 2 = (2 * _) % 2; omega
  | inr p => rcases p with ⟨i, c⟩; change (2 * _ + 1) % 2 = (2 * _ + 1) % 2; omega

theorem bsAct_fix_hub_iff (k g : StarGroup G₀ G H α β) :
    bsAct α β k (Sum.inl (QuotientGroup.mk g)) = Sum.inl (QuotientGroup.mk g) ↔
      g⁻¹ * k * g ∈ (StarGroup.ι₀ (G := G) (H := H) (α := α) (β := β)).range := by
  constructor
  · intro h
    have hq : (QuotientGroup.mk (k * g) : _ ⧸ StarGroup.ι₀.range) = QuotientGroup.mk g := by
      injection h with h1
    rw [qmk_eq_iff] at hq
    have hmem : ((k * g)⁻¹ * g)⁻¹ ∈ (StarGroup.ι₀ (G := G) (H := H) (α := α) (β := β)).range :=
      Subgroup.inv_mem _ hq
    simpa [mul_assoc] using hmem
  · intro h
    have hinv : ((k * g)⁻¹ * g) ∈ (StarGroup.ι₀ (G := G) (H := H) (α := α) (β := β)).range := by
      have := Subgroup.inv_mem _ h
      simpa [mul_assoc] using this
    change (Sum.inl (qLeftMul _ k (QuotientGroup.mk g)) : BSVertex α β) =
      Sum.inl (QuotientGroup.mk g)
    rw [qLeftMul_mk, (qmk_eq_iff _ _ _).mpr hinv]

theorem bsAct_fix_leaf_iff (i : I) (k g : StarGroup G₀ G H α β) :
    bsAct α β k (Sum.inr ⟨i, QuotientGroup.mk g⟩) = Sum.inr ⟨i, QuotientGroup.mk g⟩ ↔
      g⁻¹ * k * g ∈ (StarGroup.ι₁ (G₀ := G₀) (G := G) (H := H) (α := α) (β := β) i).range := by
  constructor
  · intro h
    have hq : (QuotientGroup.mk (k * g) : _ ⧸ (StarGroup.ι₁ i).range) = QuotientGroup.mk g := by
      injection h with h1
      exact eq_of_heq (Sigma.mk.inj_iff.mp h1).2
    rw [qmk_eq_iff] at hq
    have hmem : ((k * g)⁻¹ * g)⁻¹ ∈ (StarGroup.ι₁ (G₀ := G₀) (G := G) (H := H) (α := α) (β := β) i).range :=
      Subgroup.inv_mem _ hq
    simpa [mul_assoc] using hmem
  · intro h
    have hinv : ((k * g)⁻¹ * g) ∈ (StarGroup.ι₁ (G₀ := G₀) (G := G) (H := H) (α := α) (β := β) i).range := by
      have := Subgroup.inv_mem _ h
      simpa [mul_assoc] using this
    change (Sum.inr ⟨i, qLeftMul _ k (QuotientGroup.mk g)⟩ : BSVertex α β) =
      Sum.inr ⟨i, QuotientGroup.mk g⟩
    rw [qLeftMul_mk, (qmk_eq_iff _ _ _).mpr hinv]

theorem bsTree_adj_v0_iff (hα : ∀ i, Function.Injective (α i)) (hβ : ∀ i, Function.Injective (β i))
    (w : BSVertex α β) :
    (bsTree hα hβ).Adj (baseHub α β) w ↔
      ∃ (i : I) (g₀ : G₀), w = Sum.inr ⟨i, QuotientGroup.mk (StarGroup.ι₀ g₀)⟩ := by
  rw [bsTree_adj_iff]
  constructor
  · rintro ⟨i, k, ⟨h0, rfl⟩ | ⟨h0, _⟩⟩
    · have hq : (QuotientGroup.mk 1 : _ ⧸ StarGroup.ι₀.range) = QuotientGroup.mk k := Sum.inl.inj h0
      rw [qmk_eq_iff, inv_one, one_mul] at hq
      rcases hq with ⟨g₀, rfl⟩
      exact ⟨i, g₀, rfl⟩
    · cases h0
  · rintro ⟨i, g₀, rfl⟩
    refine ⟨i, StarGroup.ι₀ g₀, Or.inl ⟨?_, rfl⟩⟩
    change (Sum.inl (QuotientGroup.mk 1) : BSVertex α β) =
      Sum.inl (QuotientGroup.mk (StarGroup.ι₀ g₀))
    congr 1
    rw [qmk_eq_iff, inv_one, one_mul]
    exact ⟨g₀, rfl⟩

theorem bsTree_adj_v1_iff (hα : ∀ i, Function.Injective (α i)) (hβ : ∀ i, Function.Injective (β i))
    (i : I) (w : BSVertex α β) :
    (bsTree hα hβ).Adj (baseLeaf α β i) w ↔
      ∃ (g₁ : G i), w = Sum.inl (QuotientGroup.mk (StarGroup.ι₁ i g₁)) := by
  rw [bsTree_adj_iff]
  constructor
  · rintro ⟨j, k, ⟨h0, _⟩ | ⟨h0, rfl⟩⟩
    · cases h0
    · have h1 := Sum.inr.inj h0
      have hj : i = j := congrArg Sigma.fst h1
      subst hj
      have hq : (QuotientGroup.mk 1 : _ ⧸ (StarGroup.ι₁ i).range) = QuotientGroup.mk k :=
        eq_of_heq (Sigma.mk.inj_iff.mp h1).2
      rw [qmk_eq_iff, inv_one, one_mul] at hq
      rcases hq with ⟨g₁, rfl⟩
      exact ⟨g₁, rfl⟩
  · rintro ⟨g₁, rfl⟩
    refine ⟨i, StarGroup.ι₁ i g₁, Or.inr ⟨?_, rfl⟩⟩
    change (Sum.inr ⟨i, QuotientGroup.mk 1⟩ : BSVertex α β) =
      Sum.inr ⟨i, QuotientGroup.mk (StarGroup.ι₁ i g₁)⟩
    congr 1
    apply congrArg (Sigma.mk i)
    rw [qmk_eq_iff, inv_one, one_mul]
    exact ⟨g₁, rfl⟩

end
end Section6_BassSerreTree

namespace Section7_Components

open Classical

noncomputable section

/-- Order type of `WellOrderingRel` on `A`. -/
def θ (A : Type) : Ordinal.{0} :=
  Ordinal.type (WellOrderingRel (α := A))

/-- Ordinal index `γ(i) < θ(A)` for each `i : A`. -/
def γ (A : Type) (i : A) : Ordinal.{0} :=
  Ordinal.typein (WellOrderingRel (α := A)) i

theorem γ_lt_θ (A : Type) (i : A) : γ A i < θ A :=
  Ordinal.typein_lt_type (WellOrderingRel (α := A)) i

theorem γ_injective (A : Type) : Function.Injective (γ A) :=
  fun _ _ h => (Ordinal.typein_inj (WellOrderingRel (α := A))).mp h

def W₀ : Type := (Cardinal.aleph 1).out

def Z (A : Type) (i : A) : Type := (Cardinal.aleph (2 + γ A i)).out

def X₀ (A : Type) : Type := (Cardinal.aleph (2 + θ A)).out

abbrev X₁ (A : Type) : Type := X₀ A ⊕ W₀

instance : Countable DyadicQ :=
  Function.Injective.countable (fun _ _ h => DyadicQ.ext h)

theorem card_DyadicQ_le : Cardinal.mk DyadicQ ≤ Cardinal.aleph0 :=
  Cardinal.mk_le_aleph0

theorem card_W₀ : Cardinal.mk W₀ = Cardinal.aleph 1 := Cardinal.mk_out _

theorem card_Z (A : Type) (i : A) : Cardinal.mk (Z A i) = Cardinal.aleph (2 + γ A i) :=
  Cardinal.mk_out _

theorem card_X₀ (A : Type) : Cardinal.mk (X₀ A) = Cardinal.aleph (2 + θ A) :=
  Cardinal.mk_out _

theorem card_W₀_gt_aleph0 : Cardinal.aleph0 < Cardinal.mk W₀ := by
  rw [card_W₀, ← Cardinal.aleph_zero, Cardinal.aleph_lt_aleph]
  exact zero_lt_one

theorem card_W₀_lt_Z (A : Type) (i : A) : Cardinal.mk W₀ < Cardinal.mk (Z A i) := by
  rw [card_W₀, card_Z, Cardinal.aleph_lt_aleph]
  exact lt_of_lt_of_le one_lt_two le_self_add

theorem card_Z_lt_X₀ (A : Type) (i : A) : Cardinal.mk (Z A i) < Cardinal.mk (X₀ A) := by
  rw [card_Z, card_X₀, Cardinal.aleph_lt_aleph]
  exact add_lt_add_right (γ_lt_θ A i) 2

theorem card_Z_injective (A : Type) {i j : A} (h : Cardinal.mk (Z A i) = Cardinal.mk (Z A j)) :
    i = j := by
  rw [card_Z, card_Z] at h
  exact γ_injective A (add_left_cancel (Cardinal.aleph.injective h))

instance instInfiniteW₀ : Infinite W₀ :=
  Cardinal.aleph0_le_mk_iff.mp (le_of_lt card_W₀_gt_aleph0)

instance instInfiniteZ (A : Type) (i : A) : Infinite (Z A i) :=
  Cardinal.aleph0_le_mk_iff.mp (le_of_lt (lt_trans card_W₀_gt_aleph0 (card_W₀_lt_Z A i)))

instance instInfiniteX₀ (A : Type) [Nonempty A] : Infinite (X₀ A) := by
  let i : A := Classical.arbitrary A
  exact Cardinal.aleph0_le_mk_iff.mp
    (le_of_lt (lt_trans card_W₀_gt_aleph0 (lt_trans (card_W₀_lt_Z A i) (card_Z_lt_X₀ A i))))

instance instInfiniteX₁ (A : Type) [Nonempty A] : Infinite (X₁ A) :=
  Infinite.of_injective Sum.inl Sum.inl_injective

theorem card_X₀_ne_W₀ (A : Type) [Nonempty A] : Cardinal.mk (X₀ A) ≠ Cardinal.mk W₀ := by
  let i : A := Classical.arbitrary A
  exact ne_of_gt (lt_trans (card_W₀_lt_Z A i) (card_Z_lt_X₀ A i))

/-- Fixed decomposition `X₀ A ≃ DyadicQ ⊕ Z A i ⊕ X₀ A` for each `i : A`. -/
def decompEquiv (A : Type) (i : A) : X₀ A ≃ DyadicQ ⊕ Z A i ⊕ X₀ A :=
  Classical.choice (Cardinal.eq.mp (by
    haveI : Nonempty A := ⟨i⟩
    have haleph : Cardinal.aleph0 ≤ Cardinal.mk (X₀ A) := Cardinal.aleph0_le_mk (X₀ A)
    have hZX : Cardinal.mk (Z A i) + Cardinal.mk (X₀ A) = Cardinal.mk (X₀ A) := by
      rw [add_comm, Cardinal.add_eq_max haleph, max_eq_left (le_of_lt (card_Z_lt_X₀ A i))]
    have hD_le : Cardinal.mk DyadicQ ≤ Cardinal.mk (X₀ A) := le_trans card_DyadicQ_le haleph
    have hDZX : Cardinal.mk DyadicQ + Cardinal.mk (X₀ A) = Cardinal.mk (X₀ A) := by
      rw [add_comm, Cardinal.add_eq_max haleph, max_eq_left hD_le]
    symm
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_sum, Cardinal.lift_id,
      Cardinal.lift_id, hZX, hDZX]))

abbrev G₀ (A : Type) := Equiv.Perm (X₀ A) × Equiv.Perm W₀

abbrev G₁ (A : Type) := Equiv.Perm (X₁ A)

abbrev H (A : Type) (i : A) := H0 × Equiv.Perm (Z A i) × Equiv.Perm (X₀ A) × Equiv.Perm W₀

def blockPerm₀ (A : Type) (i : A) :
    H0 × Equiv.Perm (Z A i) × Equiv.Perm (X₀ A) →* Equiv.Perm (X₀ A) where
  toFun u :=
    (decompEquiv A i).symm.permCongr
      (Equiv.Perm.sumCongr (h0Act u.1) (Equiv.Perm.sumCongr u.2.1 u.2.2))
  map_one' := by
    ext x
    change ((decompEquiv A i).symm ((Equiv.Perm.sumCongr (h0Act 1)
      (Equiv.Perm.sumCongr (1 : Equiv.Perm (Z A i)) (1 : Equiv.Perm (X₀ A)))) (decompEquiv A i x))) = x
    simp [map_one]
  map_mul' u v := by
    ext x
    change ((decompEquiv A i).symm ((Equiv.Perm.sumCongr (h0Act (u.1 * v.1))
      (Equiv.Perm.sumCongr (u.2.1 * v.2.1) (u.2.2 * v.2.2))) (decompEquiv A i x))) = _
    rcases u with ⟨h₁, z₁, y₁⟩
    rcases v with ⟨h₂, z₂, y₂⟩
    dsimp only
    rw [map_mul h0Act]
    cases hdx : decompEquiv A i x with
    | inl d => simp [Equiv.permCongr_apply, Equiv.Perm.sumCongr_apply, hdx]
    | inr p => cases p <;> simp [Equiv.permCongr_apply, Equiv.Perm.sumCongr_apply, hdx]

def α (A : Type) (i : A) : H A i →* G₀ A where
  toFun u := (blockPerm₀ A i (u.1, u.2.1, u.2.2.1), u.2.2.2)
  map_one' := by
    ext1
    · change blockPerm₀ A i 1 = 1
      exact map_one (blockPerm₀ A i)
    · rfl
  map_mul' u v := by
    ext <;> simp [Prod.fst_mul, Prod.snd_mul, ← map_mul (blockPerm₀ A i)]

def β (A : Type) (i : A) : H A i →* G₁ A where
  toFun u := Equiv.Perm.sumCongr (blockPerm₀ A i (u.1, u.2.1, u.2.2.1)) u.2.2.2
  map_one' := by
    ext x
    change ((blockPerm₀ A i 1).sumCongr (1 : Equiv.Perm W₀)) x = x
    rw [map_one (blockPerm₀ A i)]
    cases x <;> rfl
  map_mul' u v := by
    ext x
    rcases u with ⟨h₁, z₁, y₁, w₁⟩
    rcases v with ⟨h₂, z₂, y₂, w₂⟩
    dsimp only [Prod.fst_mul, Prod.snd_mul]
    have hbm : blockPerm₀ A i (h₁ * h₂, z₁ * z₂, y₁ * y₂) =
        blockPerm₀ A i (h₁, z₁, y₁) * blockPerm₀ A i (h₂, z₂, y₂) := by
      simpa using (blockPerm₀ A i).map_mul (h₁, z₁, y₁) (h₂, z₂, y₂)
    rw [hbm]
    cases x <;> simp [Equiv.Perm.sumCongr_apply]

def χ (A : Type) [CommGroup A] (i : A) : H A i →* A where
  toFun u := i ^ u.1.k
  map_one' := zpow_zero i
  map_mul' u v := by simp [H0.mul_k, zpow_add]

def hGen (A : Type) (i : A) : H A i := (⟨0, 1, 1⟩, 1, 1, 1)

theorem χ_hGen (A : Type) [CommGroup A] (i : A) : χ A i (hGen A i) = i := by
  simp [χ, hGen]

theorem α_injective (A : Type) (i : A) : Function.Injective (α A i) := by
  rintro ⟨h₁, z₁, y₁, w₁⟩ ⟨h₂, z₂, y₂, w₂⟩ heq
  have hw : w₁ = w₂ := congrArg Prod.snd heq
  have hb : blockPerm₀ A i (h₁, z₁, y₁) = blockPerm₀ A i (h₂, z₂, y₂) := congrArg Prod.fst heq
  have hh0 : h0Act h₁ = h0Act h₂ := by
    ext d : 1
    have h := congrArg (fun p : Equiv.Perm (X₀ A) => decompEquiv A i (p ((decompEquiv A i).symm (Sum.inl d)))) hb
    simpa [blockPerm₀, Equiv.permCongr_apply, Equiv.Perm.sumCongr_apply] using h
  have hh : h₁ = h₂ := h0Act_injective hh0
  have hz : z₁ = z₂ := by
    ext z
    have h := congrArg (fun p : Equiv.Perm (X₀ A) =>
      decompEquiv A i (p ((decompEquiv A i).symm (Sum.inr (Sum.inl z))))) hb
    simpa [blockPerm₀, Equiv.permCongr_apply, Equiv.Perm.sumCongr_apply] using h
  have hy : y₁ = y₂ := by
    ext y
    have h := congrArg (fun p : Equiv.Perm (X₀ A) =>
      decompEquiv A i (p ((decompEquiv A i).symm (Sum.inr (Sum.inr y))))) hb
    simpa [blockPerm₀, Equiv.permCongr_apply, Equiv.Perm.sumCongr_apply] using h
  subst hh; subst hz; subst hy; subst hw; rfl

theorem β_injective (A : Type) (i : A) : Function.Injective (β A i) := by
  rintro ⟨h₁, z₁, y₁, w₁⟩ ⟨h₂, z₂, y₂, w₂⟩ heq
  have hb : blockPerm₀ A i (h₁, z₁, y₁) = blockPerm₀ A i (h₂, z₂, y₂) := by
    ext x
    have h := congrArg (fun p : Equiv.Perm (X₁ A) => p (Sum.inl x)) heq
    simpa [β, Equiv.Perm.sumCongr_apply] using h
  have hw : w₁ = w₂ := by
    ext w
    have h := congrArg (fun p : Equiv.Perm (X₁ A) => p (Sum.inr w)) heq
    simpa [β, Equiv.Perm.sumCongr_apply] using h
  have heq_α : α A i (h₁, z₁, y₁, w₁) = α A i (h₂, z₂, y₂, w₂) := Prod.ext hb hw
  exact α_injective A i heq_α

theorem H_center_trivial (A : Type) (i : A) (h : H A i) (hz : ∀ x : H A i, h * x = x * h) : h = 1 := by
  have : Nonempty A := ⟨i⟩
  rcases h with ⟨h₀, z₀, y₀, w₀⟩
  have hh0 : h₀ = 1 := h0_center_trivial h₀ (fun x => congrArg Prod.fst (hz (x, 1, 1, 1)))
  have hz0 : z₀ = 1 := perm_center_trivial z₀ (fun x => congrArg (fun u : H A i => u.2.1) (hz (1, x, 1, 1)))
  have hy0 : y₀ = 1 := perm_center_trivial y₀ (fun x => congrArg (fun u : H A i => u.2.2.1) (hz (1, 1, x, 1)))
  have hw0 : w₀ = 1 := perm_center_trivial w₀ (fun x => congrArg (fun u : H A i => u.2.2.2) (hz (1, 1, 1, x)))
  subst hh0; subst hz0; subst hy0; subst hw0; rfl

theorem G₀_complete (A : Type) [Nonempty A] : IsComplete (G₀ A) :=
  prod_perm_complete (card_X₀_ne_W₀ A)

theorem G₁_complete (A : Type) [Nonempty A] : IsComplete (G₁ A) :=
  ⟨fun σ hσ => perm_center_trivial σ hσ, fun φ => perm_aut_inner φ⟩

theorem G₀_not_mulEquiv_G₁ (A : Type) [Nonempty A] (e : G₀ A ≃* G₁ A) : False :=
  prod_perm_not_mulEquiv_perm e

theorem G₀_strong_boundedness (A : Type) [Nonempty A] : HasStrongBoundedness (G₀ A) :=
  prod_strong_boundedness perm_strong_boundedness perm_strong_boundedness

theorem G₁_strong_boundedness (A : Type) [Nonempty A] : HasStrongBoundedness (G₁ A) :=
  perm_strong_boundedness

theorem G₀_abelian_perfect (A : Type) [Nonempty A] : IsAbelianPerfect (G₀ A) := by
  intro B _ f
  rintro ⟨g, w⟩
  have heq : (g, w) = (g, 1) * (1, w) := by simp
  rw [heq, map_mul]
  let f1 : Equiv.Perm (X₀ A) →* B :=
    { toFun := fun x => f (x, 1)
      map_one' := map_one f
      map_mul' := fun a b => by rw [← map_mul]; simp }
  let f2 : Equiv.Perm W₀ →* B :=
    { toFun := fun y => f (1, y)
      map_one' := map_one f
      map_mul' := fun a b => by rw [← map_mul]; simp }
  have h1 : f (g, 1) = 1 := perm_abelian_perfect B f1 g
  have h2 : f (1, w) = 1 := perm_abelian_perfect B f2 w
  rw [h1, h2, mul_one]

theorem G₁_abelian_perfect (A : Type) [Nonempty A] : IsAbelianPerfect (G₁ A) :=
  perm_abelian_perfect

theorem α_not_surj_conj (A : Type) [Nonempty A] (i : A) (g₀ : G₀ A) :
    ¬(∀ x : G₀ A, ∃ h : H A i, α A i h = g₀ * x * g₀⁻¹) := by
  intro hsurj
  let z0 : Z A i := Classical.arbitrary (Z A i)
  let y0 : X₀ A := Classical.arbitrary (X₀ A)
  let pZ : X₀ A := (decompEquiv A i).symm (Sum.inr (Sum.inl z0))
  let pY : X₀ A := (decompEquiv A i).symm (Sum.inr (Sum.inr y0))
  let x : G₀ A := (g₀.1⁻¹ * Equiv.swap pZ pY * g₀.1, 1)
  rcases hsurj x with ⟨⟨h₀, σZ, σY, σW⟩, hh⟩
  have hfst : blockPerm₀ A i (h₀, σZ, σY) = Equiv.swap pZ pY := by
    have h1 := congrArg Prod.fst hh
    change blockPerm₀ A i (h₀, σZ, σY) = g₀.1 * (g₀.1⁻¹ * Equiv.swap pZ pY * g₀.1) * g₀.1⁻¹ at h1
    simpa [mul_assoc] using h1
  have heval := congrArg (fun p : Equiv.Perm (X₀ A) => decompEquiv A i (p pZ)) hfst
  have hl : decompEquiv A i (blockPerm₀ A i (h₀, σZ, σY) pZ) = Sum.inr (Sum.inl (σZ z0)) := by
    simp [blockPerm₀, pZ, Equiv.permCongr_apply, Equiv.Perm.sumCongr_apply]
  have hne : pZ ≠ pY := by
    intro h
    have := congrArg (decompEquiv A i) h
    simp [pZ, pY] at this
  have hr : decompEquiv A i (Equiv.swap pZ pY pZ) = Sum.inr (Sum.inr y0) := by
    simp [Equiv.swap_apply_left, pY]
  rw [hl, hr] at heval
  cases heval

theorem β_not_surj_conj (A : Type) [Nonempty A] (i : A) (g₁ : G₁ A) :
    ¬(∀ x : G₁ A, ∃ h : H A i, β A i h = g₁ * x * g₁⁻¹) := by
  intro hsurj
  let x0 : X₀ A := Classical.arbitrary (X₀ A)
  let w0 : W₀ := Classical.arbitrary W₀
  let x : G₁ A := g₁⁻¹ * Equiv.swap (Sum.inl x0) (Sum.inr w0) * g₁
  rcases hsurj x with ⟨⟨h₀, σZ, σY, σW⟩, hh⟩
  have h1 : β A i (h₀, σZ, σY, σW) = Equiv.swap (Sum.inl x0) (Sum.inr w0) := by
    simpa [x, mul_assoc] using hh
  have heval := congrArg (fun p : Equiv.Perm (X₁ A) => p (Sum.inl x0)) h1
  have hl : β A i (h₀, σZ, σY, σW) (Sum.inl x0) = Sum.inl (blockPerm₀ A i (h₀, σZ, σY) x0) := by
    simp [β, Equiv.Perm.sumCongr_apply]
  have hr : Equiv.swap (Sum.inl x0) (Sum.inr w0) (Sum.inl x0) = (Sum.inr w0 : X₁ A) :=
    Equiv.swap_apply_left _ _
  rw [hl, hr] at heval
  cases heval

/-- Express any 3-cycle `(x y u)` as a commutator `[p, q]` in `Sym(S)` for infinite `S`. -/
private theorem threeCycle_eq_comm {S : Type} [Infinite S]
    {x y u : S} (hxy : x ≠ y) (hxu : x ≠ u) (hyu : y ≠ u) :
    ∃ p q : Equiv.Perm S,
      Equiv.swap x y * Equiv.swap y u = p * q * p⁻¹ * q⁻¹ := by
  obtain ⟨z, hz⟩ := Infinite.exists_notMem_finset ({x, y, u} : Finset S)
  obtain ⟨v, hv⟩ := Infinite.exists_notMem_finset ({x, y, u, z} : Finset S)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz hv
  rcases hz with ⟨hzx, hzy, hzu⟩
  rcases hv with ⟨hvx, hvy, hvu, hvz⟩
  have hxz : x ≠ z := Ne.symm hzx
  have hyz : y ≠ z := Ne.symm hzy
  have huz : u ≠ z := Ne.symm hzu
  have hxv : x ≠ v := Ne.symm hvx
  have hyv : y ≠ v := Ne.symm hvy
  have huv : u ≠ v := Ne.symm hvu
  have hzv : z ≠ v := Ne.symm hvz
  refine ⟨Equiv.swap x y * Equiv.swap y z, Equiv.swap x u * Equiv.swap u v, ?_⟩
  ext s
  by_cases hsx : s = x
  · subst hsx
    simp [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne, hxy, hxy.symm, hxu, hxu.symm, hyu, hyu.symm,
      hxz, hzx, hyz, hzy, huz, hzu, hxv, hvx, hyv, hvy, huv, hvu, hzv, hvz]
  · by_cases hsy : s = y
    · subst hsy
      simp [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne, hxy, hxy.symm, hxu, hxu.symm, hyu, hyu.symm,
        hxz, hzx, hyz, hzy, huz, hzu, hxv, hvx, hyv, hvy, huv, hvu, hzv, hvz]
    · by_cases hsu : s = u
      · subst hsu
        simp [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
          Equiv.swap_apply_of_ne_of_ne, hxy, hxy.symm, hxu, hxu.symm, hyu, hyu.symm,
          hxz, hzx, hyz, hzy, huz, hzu, hxv, hvx, hyv, hvy, huv, hvu, hzv, hvz]
      · by_cases hsz : s = z
        · subst hsz
          simp [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
            Equiv.swap_apply_of_ne_of_ne, hxy, hxy.symm, hxu, hxu.symm, hyu, hyu.symm,
            hxz, hzx, hyz, hzy, huz, hzu, hxv, hvx, hyv, hvy, huv, hvu, hzv, hvz]
        · by_cases hsv : s = v
          · subst hsv
            simp [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
              Equiv.swap_apply_of_ne_of_ne, hxy, hxy.symm, hxu, hxu.symm, hyu, hyu.symm,
              hxz, hzx, hyz, hzy, huz, hzu, hxv, hvx, hyv, hvy, huv, hvu, hzv, hvz]
          · simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne,
              hsx, hsy, hsu, hsz, hsv]

private theorem exists_double_comm_ne {S : Type} [Infinite S] (x : S) :
    ∃ p₁ q₁ p₂ q₂ : Equiv.Perm S,
      ((p₁ * q₁ * p₁⁻¹ * q₁⁻¹) * (p₂ * q₂ * p₂⁻¹ * q₂⁻¹) *
        (p₁ * q₁ * p₁⁻¹ * q₁⁻¹)⁻¹ * (p₂ * q₂ * p₂⁻¹ * q₂⁻¹)⁻¹) x ≠ x := by
  obtain ⟨y, hy⟩ := Infinite.exists_notMem_finset ({x} : Finset S)
  obtain ⟨z, hz⟩ := Infinite.exists_notMem_finset ({x, y} : Finset S)
  obtain ⟨u, hu⟩ := Infinite.exists_notMem_finset ({x, y, z} : Finset S)
  obtain ⟨v, hv⟩ := Infinite.exists_notMem_finset ({x, y, z, u} : Finset S)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy hz hu hv
  have hxy : x ≠ y := fun h => hy h.symm
  have hxz : x ≠ z := fun h => hz.1 h.symm
  have hyz : y ≠ z := fun h => hz.2 h.symm
  have hxu : x ≠ u := fun h => hu.1 h.symm
  have hyu : y ≠ u := fun h => hu.2.1 h.symm
  have hzu : z ≠ u := fun h => hu.2.2 h.symm
  have hxv : x ≠ v := fun h => hv.1 h.symm
  have hyv : y ≠ v := fun h => hv.2.1 h.symm
  have hzv : z ≠ v := fun h => hv.2.2.1 h.symm
  have huv : u ≠ v := fun h => hv.2.2.2 h.symm
  rcases threeCycle_eq_comm hxy hxz hyz with ⟨p₁, q₁, h1⟩
  rcases threeCycle_eq_comm hxu hxv huv with ⟨p₂, q₂, h2⟩
  refine ⟨p₁, q₁, p₂, q₂, ?_⟩
  rw [← h1, ← h2]
  have hev : ((Equiv.swap x y * Equiv.swap y z) * (Equiv.swap x u * Equiv.swap u v) *
      (Equiv.swap x y * Equiv.swap y z)⁻¹ * (Equiv.swap x u * Equiv.swap u v)⁻¹) x = y := by
    simp [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne, hxy, hxy.symm, hxz, hxz.symm, hyz, hyz.symm,
      hxu, hxu.symm, hyu, hyu.symm, hzu, hzu.symm, hxv, hxv.symm, hyv, hyv.symm,
      hzv, hzv.symm, huv, huv.symm]
  rw [hev]
  exact hxy.symm

private def dcomm {Γ : Type} [Group Γ] (a b c d : Γ) : Γ :=
  (a * b * a⁻¹ * b⁻¹) * (c * d * c⁻¹ * d⁻¹) *
    (a * b * a⁻¹ * b⁻¹)⁻¹ * (c * d * c⁻¹ * d⁻¹)⁻¹

private theorem map_dcomm {Γ₁ Γ₂ : Type} [Group Γ₁] [Group Γ₂] (φ : Γ₁ →* Γ₂) (a b c d : Γ₁) :
    φ (dcomm a b c d) = dcomm (φ a) (φ b) (φ c) (φ d) := by
  simp only [dcomm, map_mul, map_inv]

private theorem dcomm_conj_mem {Γ₁ Γ₂ G : Type} [Group Γ₁] [Group Γ₂] [Group G]
    (φ₁ : Γ₁ →* G) (φ₂ : Γ₂ →* G) (g : G)
    (hconj : ∀ h : Γ₁, ∃ h' : Γ₂, φ₁ h = g * φ₂ h' * g⁻¹)
    (p₁ q₁ p₂ q₂ : Γ₁) :
    ∃ p'₁ q'₁ p'₂ q'₂ : Γ₂,
      φ₁ (dcomm p₁ q₁ p₂ q₂) * g = g * φ₂ (dcomm p'₁ q'₁ p'₂ q'₂) := by
  rcases hconj p₁ with ⟨p'₁, hp₁⟩
  rcases hconj q₁ with ⟨q'₁, hq₁⟩
  rcases hconj p₂ with ⟨p'₂, hp₂⟩
  rcases hconj q₂ with ⟨q'₂, hq₂⟩
  refine ⟨p'₁, q'₁, p'₂, q'₂, ?_⟩
  simp only [dcomm, map_mul, map_inv, hp₁, hq₁, hp₂, hq₂]
  group

private noncomputable def restrictLeftEquiv {α₁ β₁ α₂ β₂ : Type*} (f : α₁ ⊕ β₁ ≃ α₂ ⊕ β₂)
    (h_to : ∀ a : α₁, ∃ a' : α₂, f (Sum.inl a) = Sum.inl a')
    (h_onto : ∀ a' : α₂, ∃ a : α₁, f.symm (Sum.inl a') = Sum.inl a) : α₁ ≃ α₂ where
  toFun a := Classical.choose (h_to a)
  invFun a' := Classical.choose (h_onto a')
  left_inv a := by
    have ha : f (Sum.inl a) = Sum.inl (Classical.choose (h_to a)) := Classical.choose_spec (h_to a)
    have hb : f.symm (Sum.inl (Classical.choose (h_to a))) =
        Sum.inl (Classical.choose (h_onto (Classical.choose (h_to a)))) :=
      Classical.choose_spec (h_onto (Classical.choose (h_to a)))
    have hc : f.symm (Sum.inl (Classical.choose (h_to a))) = Sum.inl a := by
      rw [← ha, Equiv.symm_apply_apply]
    exact Sum.inl.inj (hb.symm.trans hc)
  right_inv a' := by
    have ha : f.symm (Sum.inl a') = Sum.inl (Classical.choose (h_onto a')) := Classical.choose_spec (h_onto a')
    have hb : f (Sum.inl (Classical.choose (h_onto a'))) =
        Sum.inl (Classical.choose (h_to (Classical.choose (h_onto a')))) :=
      Classical.choose_spec (h_to (Classical.choose (h_onto a')))
    have hc : f (Sum.inl (Classical.choose (h_onto a'))) = Sum.inl a' := by
      rw [← ha, Equiv.apply_symm_apply]
    exact Sum.inl.inj (hb.symm.trans hc)

private theorem restrictLeftEquiv_apply {α₁ β₁ α₂ β₂ : Type*} (f : α₁ ⊕ β₁ ≃ α₂ ⊕ β₂)
    (h_to : ∀ a : α₁, ∃ a' : α₂, f (Sum.inl a) = Sum.inl a')
    (h_onto : ∀ a' : α₂, ∃ a : α₁, f.symm (Sum.inl a') = Sum.inl a) (a : α₁) :
    f (Sum.inl a) = Sum.inl (restrictLeftEquiv f h_to h_onto a) :=
  Classical.choose_spec (h_to a)

private noncomputable def restrictRightEquiv {α₁ β₁ α₂ β₂ : Type*} (f : α₁ ⊕ β₁ ≃ α₂ ⊕ β₂)
    (h_to : ∀ b : β₁, ∃ b' : β₂, f (Sum.inr b) = Sum.inr b')
    (h_onto : ∀ b' : β₂, ∃ b : β₁, f.symm (Sum.inr b') = Sum.inr b) : β₁ ≃ β₂ where
  toFun b := Classical.choose (h_to b)
  invFun b' := Classical.choose (h_onto b')
  left_inv b := by
    have ha : f (Sum.inr b) = Sum.inr (Classical.choose (h_to b)) := Classical.choose_spec (h_to b)
    have hb : f.symm (Sum.inr (Classical.choose (h_to b))) =
        Sum.inr (Classical.choose (h_onto (Classical.choose (h_to b)))) :=
      Classical.choose_spec (h_onto (Classical.choose (h_to b)))
    have hc : f.symm (Sum.inr (Classical.choose (h_to b))) = Sum.inr b := by
      rw [← ha, Equiv.symm_apply_apply]
    exact Sum.inr.inj (hb.symm.trans hc)
  right_inv b' := by
    have ha : f.symm (Sum.inr b') = Sum.inr (Classical.choose (h_onto b')) := Classical.choose_spec (h_onto b')
    have hb : f (Sum.inr (Classical.choose (h_onto b'))) =
        Sum.inr (Classical.choose (h_to (Classical.choose (h_onto b')))) :=
      Classical.choose_spec (h_to (Classical.choose (h_onto b')))
    have hc : f (Sum.inr (Classical.choose (h_onto b'))) = Sum.inr b' := by
      rw [← ha, Equiv.apply_symm_apply]
    exact Sum.inr.inj (hb.symm.trans hc)

private theorem restrictRightEquiv_apply {α₁ β₁ α₂ β₂ : Type*} (f : α₁ ⊕ β₁ ≃ α₂ ⊕ β₂)
    (h_to : ∀ b : β₁, ∃ b' : β₂, f (Sum.inr b) = Sum.inr b')
    (h_onto : ∀ b' : β₂, ∃ b : β₁, f.symm (Sum.inr b') = Sum.inr b) (b : β₁) :
    f (Sum.inr b) = Sum.inr (restrictRightEquiv f h_to h_onto b) :=
  Classical.choose_spec (h_to b)

private theorem sum_inr_of_inl {α₁ β₁ α₂ β₂ : Type*} (f : α₁ ⊕ β₁ ≃ α₂ ⊕ β₂)
    (h_onto : ∀ a' : α₂, ∃ a : α₁, f.symm (Sum.inl a') = Sum.inl a) (b : β₁) :
    ∃ b' : β₂, f (Sum.inr b) = Sum.inr b' := by
  cases hres : f (Sum.inr b) with
  | inr b' => exact ⟨b', rfl⟩
  | inl a' =>
    exfalso
    rcases h_onto a' with ⟨a, ha⟩
    have := congrArg f ha
    rw [Equiv.apply_symm_apply, ← hres] at this
    cases f.injective this

private theorem sum_inr_symm_of_inl {α₁ β₁ α₂ β₂ : Type*} (f : α₁ ⊕ β₁ ≃ α₂ ⊕ β₂)
    (h_to : ∀ a : α₁, ∃ a' : α₂, f (Sum.inl a) = Sum.inl a') (b' : β₂) :
    ∃ b : β₁, f.symm (Sum.inr b') = Sum.inr b := by
  cases hres : f.symm (Sum.inr b') with
  | inr b => exact ⟨b, rfl⟩
  | inl a =>
    exfalso
    rcases h_to a with ⟨a', ha'⟩
    have := congrArg f hres
    rw [Equiv.apply_symm_apply, ha'] at this
    cases this

private theorem sum_inl_of_inr {α₁ β₁ α₂ β₂ : Type*} (f : α₁ ⊕ β₁ ≃ α₂ ⊕ β₂)
    (h_onto : ∀ b' : β₂, ∃ b : β₁, f.symm (Sum.inr b') = Sum.inr b) (a : α₁) :
    ∃ a' : α₂, f (Sum.inl a) = Sum.inl a' := by
  cases hres : f (Sum.inl a) with
  | inl a' => exact ⟨a', rfl⟩
  | inr b' =>
    exfalso
    rcases h_onto b' with ⟨b, hb⟩
    have := congrArg f hb
    rw [Equiv.apply_symm_apply, ← hres] at this
    cases f.injective this

private theorem sum_inl_symm_of_inr {α₁ β₁ α₂ β₂ : Type*} (f : α₁ ⊕ β₁ ≃ α₂ ⊕ β₂)
    (h_to : ∀ b : β₁, ∃ b' : β₂, f (Sum.inr b) = Sum.inr b') (a' : α₂) :
    ∃ a : α₁, f.symm (Sum.inl a') = Sum.inl a := by
  cases hres : f.symm (Sum.inl a') with
  | inl a => exact ⟨a, rfl⟩
  | inr b =>
    exfalso
    rcases h_to b with ⟨b', hb'⟩
    have := congrArg f hres
    rw [Equiv.apply_symm_apply, hb'] at this
    cases this

private theorem perm_sumCongr_coe {S₁ S₂ : Type*} (e₁ : Equiv.Perm S₁) (e₂ : Equiv.Perm S₂) :
    ⇑(Equiv.Perm.sumCongr e₁ e₂) = Sum.map e₁ e₂ := by
  ext x; cases x <;> rfl

private theorem decomp_α_fst (A : Type) (i : A) (h : H A i) (x : DyadicQ ⊕ Z A i ⊕ X₀ A) :
    decompEquiv A i ((α A i h).1 ((decompEquiv A i).symm x)) =
      Sum.map (h0Act h.1) (Sum.map h.2.1 h.2.2.1) x := by
  simp only [α, blockPerm₀, MonoidHom.coe_mk, OneHom.coe_mk, Equiv.permCongr_apply,
    Equiv.symm_symm, Equiv.apply_symm_apply, perm_sumCongr_coe]

private theorem e_β_apply (A : Type) (i : A) (h : H A i)
    (x : DyadicQ ⊕ (Z A i ⊕ X₀ A) ⊕ W₀) :
    ((Equiv.sumCongr (decompEquiv A i) (Equiv.refl W₀)).trans (Equiv.sumAssoc _ _ _))
      (β A i h (((Equiv.sumCongr (decompEquiv A i) (Equiv.refl W₀)).trans
        (Equiv.sumAssoc _ _ _)).symm x)) =
      Sum.map (h0Act h.1) (Sum.map (Sum.map h.2.1 h.2.2.1) h.2.2.2) x := by
  rcases x with d | (z | y) | w <;>
    simp only [β, blockPerm₀, MonoidHom.coe_mk, OneHom.coe_mk, Equiv.trans_apply,
      Equiv.symm_trans_apply, Equiv.sumAssoc_symm_apply_inl,
      Equiv.sumAssoc_symm_apply_inr_inl, Equiv.sumAssoc_symm_apply_inr_inr,
      Equiv.sumCongr_apply, Equiv.sumCongr_symm, Equiv.refl_symm, Equiv.refl_apply,
      Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply, perm_sumCongr_coe,
      Sum.map_inl, Sum.map_inr] <;>
    rfl

/-- Cross-index strong self-normalizing in `G₀`. -/
theorem cross_strong_self_norm_G₀ (A : Type) (i a : A) (g₀ : G₀ A)
    (hg : ∀ h : H A i, ∃ h' : H A a, α A i h = g₀ * α A a h' * g₀⁻¹) :
    a = i ∧ ∃ h₀ : H A i, g₀ = α A i h₀ := by
  haveI : Nonempty A := ⟨i⟩
  let ψ : DyadicQ ⊕ Z A a ⊕ X₀ A ≃ DyadicQ ⊕ Z A i ⊕ X₀ A :=
    (decompEquiv A a).symm.trans (g₀.1.trans (decompEquiv A i))
  have hψ_conj : ∀ (h₀ : H0) (σZ : Equiv.Perm (Z A i)) (σY : Equiv.Perm (X₀ A)),
      ∃ h' : H A a, ∀ x,
        Sum.map (h0Act h₀) (Sum.map σZ σY) (ψ x) =
          ψ (Sum.map (h0Act h'.1) (Sum.map h'.2.1 h'.2.2.1) x) := by
    intro h₀ σZ σY
    rcases hg (h₀, σZ, σY, 1) with ⟨h', hh'⟩
    refine ⟨h', fun x => ?_⟩
    have hmul : α A i (h₀, σZ, σY, 1) * g₀ = g₀ * α A a h' := by rw [hh']; group
    have h1 := congrArg (fun p : G₀ A => decompEquiv A i (p.1 ((decompEquiv A a).symm x))) hmul
    simp only [Prod.fst_mul, Equiv.Perm.mul_apply] at h1
    have hl : decompEquiv A i ((α A i (h₀, σZ, σY, 1)).1 (g₀.1 ((decompEquiv A a).symm x))) =
        Sum.map (h0Act h₀) (Sum.map σZ σY) (ψ x) := by
      rw [← (decompEquiv A i).symm_apply_apply (g₀.1 ((decompEquiv A a).symm x))]
      exact decomp_α_fst A i (h₀, σZ, σY, 1) (ψ x)
    have hr : decompEquiv A i (g₀.1 ((α A a h').1 ((decompEquiv A a).symm x))) =
        ψ (Sum.map (h0Act h'.1) (Sum.map h'.2.1 h'.2.2.1) x) := by
      dsimp only [ψ, Equiv.trans_apply]
      rw [← decomp_α_fst A a h' x, Equiv.symm_apply_apply]
    rw [hl, hr] at h1
    exact h1
  have hψ_D_to_D : ∀ d : DyadicQ, ∃ d' : DyadicQ, ψ (Sum.inl d) = Sum.inl d' := by
    intro d
    cases hres : ψ (Sum.inl d) with
    | inl d' => exact ⟨d', rfl⟩
    | inr s =>
      exfalso
      cases s with
      | inl z =>
        rcases exists_double_comm_ne z with ⟨p₁, q₁, p₂, q₂, hne⟩
        rcases dcomm_conj_mem (α A i) (α A a) g₀ hg
          ((1, p₁, 1, 1) : H A i) ((1, q₁, 1, 1) : H A i)
          ((1, p₂, 1, 1) : H A i) ((1, q₂, 1, 1) : H A i) with
          ⟨p'₁, q'₁, p'₂, q'₂, hmul⟩
        let u : H A i := dcomm (1, p₁, 1, 1) (1, q₁, 1, 1) (1, p₂, 1, 1) (1, q₂, 1, 1)
        let u' : H A a := dcomm p'₁ q'₁ p'₂ q'₂
        have hu1 : u.1 = 1 := h0_double_comm_trivial 1 1 1 1
        have hu'1 : u'.1 = 1 := h0_double_comm_trivial p'₁.1 q'₁.1 p'₂.1 q'₂.1
        have hu2 : u.2.1 = dcomm p₁ q₁ p₂ q₂ := rfl
        have hu22 : u.2.2.1 = 1 := by simp [u, dcomm]
        have heval := congrArg (fun p : G₀ A => decompEquiv A i (p.1 ((decompEquiv A a).symm (Sum.inl d)))) hmul
        have hl : decompEquiv A i ((α A i u * g₀).1 ((decompEquiv A a).symm (Sum.inl d))) =
            Sum.inr (Sum.inl (dcomm p₁ q₁ p₂ q₂ z)) := by
          rw [Prod.fst_mul, Equiv.Perm.mul_apply,
            ← (decompEquiv A i).symm_apply_apply (g₀.1 ((decompEquiv A a).symm (Sum.inl d)))]
          change decompEquiv A i ((α A i u).1 ((decompEquiv A i).symm (ψ (Sum.inl d)))) = _
          rw [decomp_α_fst A i u (ψ (Sum.inl d)), hres]
          simp [hu1, hu2, hu22]
        have hr : decompEquiv A i ((g₀ * α A a u').1 ((decompEquiv A a).symm (Sum.inl d))) =
            Sum.inr (Sum.inl z) := by
          rw [Prod.fst_mul, Equiv.Perm.mul_apply]
          have harg : (α A a u').1 ((decompEquiv A a).symm (Sum.inl d)) =
              (decompEquiv A a).symm (Sum.inl d) := by
            apply (decompEquiv A a).injective
            rw [Equiv.apply_symm_apply, decomp_α_fst, hu'1, map_one]
            rfl
          rw [harg]
          exact hres
        rw [hl, hr] at heval
        exact hne (Sum.inl.inj (Sum.inr.inj heval))
      | inr y =>
        rcases exists_double_comm_ne y with ⟨p₁, q₁, p₂, q₂, hne⟩
        rcases dcomm_conj_mem (α A i) (α A a) g₀ hg
          ((1, 1, p₁, 1) : H A i) ((1, 1, q₁, 1) : H A i)
          ((1, 1, p₂, 1) : H A i) ((1, 1, q₂, 1) : H A i) with
          ⟨p'₁, q'₁, p'₂, q'₂, hmul⟩
        let u : H A i := dcomm (1, 1, p₁, 1) (1, 1, q₁, 1) (1, 1, p₂, 1) (1, 1, q₂, 1)
        let u' : H A a := dcomm p'₁ q'₁ p'₂ q'₂
        have hu1 : u.1 = 1 := h0_double_comm_trivial 1 1 1 1
        have hu'1 : u'.1 = 1 := h0_double_comm_trivial p'₁.1 q'₁.1 p'₂.1 q'₂.1
        have hu2 : u.2.1 = 1 := by simp [u, dcomm]
        have hu22 : u.2.2.1 = dcomm p₁ q₁ p₂ q₂ := rfl
        have heval := congrArg (fun p : G₀ A => decompEquiv A i (p.1 ((decompEquiv A a).symm (Sum.inl d)))) hmul
        have hl : decompEquiv A i ((α A i u * g₀).1 ((decompEquiv A a).symm (Sum.inl d))) =
            Sum.inr (Sum.inr (dcomm p₁ q₁ p₂ q₂ y)) := by
          rw [Prod.fst_mul, Equiv.Perm.mul_apply,
            ← (decompEquiv A i).symm_apply_apply (g₀.1 ((decompEquiv A a).symm (Sum.inl d)))]
          change decompEquiv A i ((α A i u).1 ((decompEquiv A i).symm (ψ (Sum.inl d)))) = _
          rw [decomp_α_fst A i u (ψ (Sum.inl d)), hres]
          simp [hu1, hu2, hu22]
        have hr : decompEquiv A i ((g₀ * α A a u').1 ((decompEquiv A a).symm (Sum.inl d))) =
            Sum.inr (Sum.inr y) := by
          rw [Prod.fst_mul, Equiv.Perm.mul_apply]
          have harg : (α A a u').1 ((decompEquiv A a).symm (Sum.inl d)) =
              (decompEquiv A a).symm (Sum.inl d) := by
            apply (decompEquiv A a).injective
            rw [Equiv.apply_symm_apply, decomp_α_fst, hu'1, map_one]
            rfl
          rw [harg]
          exact hres
        rw [hl, hr] at heval
        exact hne (Sum.inr.inj (Sum.inr.inj heval))
  have hψ_D_onto : ∀ d' : DyadicQ, ∃ d : DyadicQ, ψ.symm (Sum.inl d') = Sum.inl d := by
    intro d'
    cases hsrc : ψ.symm (Sum.inl d') with
    | inl d => exact ⟨d, rfl⟩
    | inr s =>
      exfalso
      rcases hψ_D_to_D (0 : DyadicQ) with ⟨c0, hc0⟩
      rcases h0Act_transitive c0 d' with ⟨h₀, hh₀⟩
      rcases hψ_conj h₀ 1 1 with ⟨h', hh'⟩
      have hev := hh' (Sum.inl 0)
      rw [hc0] at hev
      simp only [Sum.map_inl, Sum.map_inr] at hev
      rw [hh₀] at hev
      have h2 := congrArg ψ.symm hev
      rw [hsrc, Equiv.symm_apply_apply] at h2
      cases h2
  let ψD : Equiv.Perm DyadicQ := restrictLeftEquiv ψ hψ_D_to_D hψ_D_onto
  have hψ_inl : ∀ d : DyadicQ, ψ (Sum.inl d) = Sum.inl (ψD d) :=
    restrictLeftEquiv_apply ψ hψ_D_to_D hψ_D_onto
  have hψ_inr : ∀ s : Z A a ⊕ X₀ A, ∃ s' : Z A i ⊕ X₀ A, ψ (Sum.inr s) = Sum.inr s' :=
    sum_inr_of_inl ψ hψ_D_onto
  have hψ_inr_symm : ∀ s' : Z A i ⊕ X₀ A, ∃ s : Z A a ⊕ X₀ A, ψ.symm (Sum.inr s') = Sum.inr s :=
    sum_inr_symm_of_inl ψ hψ_D_to_D
  let φ : (Z A a ⊕ X₀ A) ≃ (Z A i ⊕ X₀ A) := restrictRightEquiv ψ hψ_inr hψ_inr_symm
  have hψ_inr_eq : ∀ s : Z A a ⊕ X₀ A, ψ (Sum.inr s) = Sum.inr (φ s) :=
    restrictRightEquiv_apply ψ hψ_inr hψ_inr_symm
  have hφ_conj : ∀ (σZ : Equiv.Perm (Z A i)) (σY : Equiv.Perm (X₀ A)),
      ∃ h' : H A a, ∀ s, Sum.map σZ σY (φ s) = φ (Sum.map h'.2.1 h'.2.2.1 s) := by
    intro σZ σY
    rcases hψ_conj 1 σZ σY with ⟨h', hh'⟩
    refine ⟨h', fun s => ?_⟩
    have hev := hh' (Sum.inr s)
    simp only [Sum.map_inl, Sum.map_inr] at hev
    rw [hψ_inr_eq s, hψ_inr_eq (Sum.map h'.2.1 h'.2.2.1 s)] at hev
    simp only [Sum.map_inl, Sum.map_inr] at hev
    exact Sum.inr.inj hev
  have hφ_Z_to_Z : ∀ z : Z A a, ∃ w : Z A i, φ (Sum.inl z) = Sum.inl w := by
    intro z0
    cases hres : φ (Sum.inl z0) with
    | inl w => exact ⟨w, rfl⟩
    | inr y0 =>
      exfalso
      have hcov : ∀ y : X₀ A, ∃ z : Z A a, φ.symm (Sum.inr y) = Sum.inl z := by
        intro y
        rcases hφ_conj 1 (Equiv.swap y0 y) with ⟨h', hh'⟩
        have hev := hh' (Sum.inl z0)
        rw [hres] at hev
        simp only [Sum.map_inl, Sum.map_inr] at hev
        rw [Equiv.swap_apply_left] at hev
        exact ⟨h'.2.1 z0, φ.symm_apply_eq.mpr hev⟩
      let f : X₀ A → Z A a := fun y => Classical.choose (hcov y)
      have hf_inj : Function.Injective f := by
        intro y₁ y₂ heq
        have h1 : φ.symm (Sum.inr y₁) = Sum.inl (f y₁) := Classical.choose_spec (hcov y₁)
        have h2 : φ.symm (Sum.inr y₂) = Sum.inl (f y₂) := Classical.choose_spec (hcov y₂)
        rw [heq, ← h2] at h1
        exact Sum.inr.inj (φ.symm.injective h1)
      exact absurd (Cardinal.mk_le_of_injective hf_inj) (not_le_of_gt (card_Z_lt_X₀ A a))
  let z_arb : Z A a := Classical.arbitrary (Z A a)
  rcases hφ_Z_to_Z z_arb with ⟨w_arb, hw_arb⟩
  have hφ_Z_onto : ∀ w : Z A i, ∃ z : Z A a, φ.symm (Sum.inl w) = Sum.inl z := by
    intro w
    rcases hφ_conj (Equiv.swap w_arb w) 1 with ⟨h', hh'⟩
    have hev := hh' (Sum.inl z_arb)
    rw [hw_arb] at hev
    simp only [Sum.map_inl, Sum.map_inr] at hev
    rw [Equiv.swap_apply_left] at hev
    exact ⟨h'.2.1 z_arb, φ.symm_apply_eq.mpr hev⟩
  have ha_eq : a = i := by
    let f1 : Z A a → Z A i := fun z => Classical.choose (hφ_Z_to_Z z)
    have hf1 : Function.Injective f1 := by
      intro z₁ z₂ heq
      have h1 : φ (Sum.inl z₁) = Sum.inl (f1 z₁) := Classical.choose_spec (hφ_Z_to_Z z₁)
      have h2 : φ (Sum.inl z₂) = Sum.inl (f1 z₂) := Classical.choose_spec (hφ_Z_to_Z z₂)
      rw [heq, ← h2] at h1
      exact Sum.inl.inj (φ.injective h1)
    let f2 : Z A i → Z A a := fun w => Classical.choose (hφ_Z_onto w)
    have hf2 : Function.Injective f2 := by
      intro w₁ w₂ heq
      have h1 : φ.symm (Sum.inl w₁) = Sum.inl (f2 w₁) := Classical.choose_spec (hφ_Z_onto w₁)
      have h2 : φ.symm (Sum.inl w₂) = Sum.inl (f2 w₂) := Classical.choose_spec (hφ_Z_onto w₂)
      rw [heq, ← h2] at h1
      exact Sum.inl.inj (φ.symm.injective h1)
    exact card_Z_injective A (le_antisymm (Cardinal.mk_le_of_injective hf1)
      (Cardinal.mk_le_of_injective hf2))
  subst ha_eq
  have hφ_Y_to_Y : ∀ y : X₀ A, ∃ y' : X₀ A, φ (Sum.inr y) = Sum.inr y' :=
    sum_inr_of_inl φ hφ_Z_onto
  have hφ_Y_onto : ∀ y' : X₀ A, ∃ y : X₀ A, φ.symm (Sum.inr y') = Sum.inr y :=
    sum_inr_symm_of_inl φ hφ_Z_to_Z
  let φZ : Equiv.Perm (Z A a) := restrictLeftEquiv φ hφ_Z_to_Z hφ_Z_onto
  let φY : Equiv.Perm (X₀ A) := restrictRightEquiv φ hφ_Y_to_Y hφ_Y_onto
  have hψ_norm : ∀ u : H0, ∃ u' : H0, ψD⁻¹ * h0Act u * ψD = h0Act u' := by
    intro u
    rcases hψ_conj u 1 1 with ⟨h', hh'⟩
    refine ⟨h'.1, ?_⟩
    ext d : 1
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
    change ψD⁻¹ (h0Act u (ψD d)) = h0Act h'.1 d
    have hev := hh' (Sum.inl d)
    simp only [Sum.map_inl, Sum.map_inr] at hev
    rw [hψ_inl, hψ_inl] at hev
    simp only [Sum.map_inl, Sum.map_inr] at hev
    have h2 := congrArg (⇑ψD⁻¹) (Sum.inl.inj hev)
    change ψD⁻¹ (h0Act u (ψD d)) = (ψD⁻¹ * ψD) (h0Act h'.1 d) at h2
    rwa [inv_mul_cancel, Equiv.Perm.one_apply] at h2
  rcases h0_strong_self_norm ψD hψ_norm with ⟨h₀, hh₀⟩
  refine ⟨rfl, (h₀, φZ, φY, g₀.2), ?_⟩
  ext1
  · ext x
    apply (decompEquiv A a).injective
    have hψ_eq : ψ (decompEquiv A a x) = decompEquiv A a (g₀.1 x) := by
      simp [ψ, Equiv.apply_symm_apply]
    rw [← hψ_eq]
    have hα : decompEquiv A a ((α A a (h₀, φZ, φY, g₀.2)).1 x) =
        Sum.map (h0Act h₀) (Sum.map φZ φY) (decompEquiv A a x) := by
      conv_lhs => rw [← (decompEquiv A a).symm_apply_apply x]
      exact decomp_α_fst A a (h₀, φZ, φY, g₀.2) (decompEquiv A a x)
    rw [hα]
    cases hd : decompEquiv A a x with
    | inl d =>
      rw [hψ_inl d, hh₀]
      rfl
    | inr s =>
      rw [hψ_inr_eq s]
      cases s with
      | inl z =>
        rw [restrictLeftEquiv_apply φ hφ_Z_to_Z hφ_Z_onto z]
        rfl
      | inr y =>
        rw [restrictRightEquiv_apply φ hφ_Y_to_Y hφ_Y_onto y]
        rfl
  · rfl

/-- Strong self-normalizing in `G₁`. -/
theorem strong_self_norm_G₁ (A : Type) (i : A) (g₁ : G₁ A)
    (hg : ∀ h : H A i, ∃ h' : H A i, β A i h = g₁ * β A i h' * g₁⁻¹) :
    ∃ h₀ : H A i, g₁ = β A i h₀ := by
  haveI : Nonempty A := ⟨i⟩
  let e : X₁ A ≃ DyadicQ ⊕ (Z A i ⊕ X₀ A) ⊕ W₀ :=
    (Equiv.sumCongr (decompEquiv A i) (Equiv.refl W₀)).trans (Equiv.sumAssoc _ _ _)
  let ψ : Equiv.Perm (DyadicQ ⊕ (Z A i ⊕ X₀ A) ⊕ W₀) := e.permCongr g₁
  have hβ_conj : ∀ (h₀ : H0) (σZ : Equiv.Perm (Z A i)) (σY : Equiv.Perm (X₀ A)) (σW : Equiv.Perm W₀),
      ∃ h' : H A i, ∀ x,
        Sum.map (h0Act h₀) (Sum.map (Sum.map σZ σY) σW) (ψ x) =
          ψ (Sum.map (h0Act h'.1) (Sum.map (Sum.map h'.2.1 h'.2.2.1) h'.2.2.2) x) := by
    intro h₀ σZ σY σW
    rcases hg (h₀, σZ, σY, σW) with ⟨h', hh'⟩
    refine ⟨h', fun x => ?_⟩
    have hmul : β A i (h₀, σZ, σY, σW) * g₁ = g₁ * β A i h' := by rw [hh']; group
    have h1 := congrArg (fun p : G₁ A => e (p (e.symm x))) hmul
    simp only [Equiv.Perm.mul_apply] at h1
    have hl : e (β A i (h₀, σZ, σY, σW) (g₁ (e.symm x))) =
        Sum.map (h0Act h₀) (Sum.map (Sum.map σZ σY) σW) (ψ x) := by
      rw [← e.symm_apply_apply (g₁ (e.symm x))]
      exact e_β_apply A i (h₀, σZ, σY, σW) (ψ x)
    have hr : e (g₁ (β A i h' (e.symm x))) =
        ψ (Sum.map (h0Act h'.1) (Sum.map (Sum.map h'.2.1 h'.2.2.1) h'.2.2.2) x) := by
      dsimp only [ψ, Equiv.permCongr_apply]
      rw [← e_β_apply A i h' x, e.symm_apply_apply]
    rw [hl, hr] at h1
    exact h1
  have hψ_D_to_D : ∀ d : DyadicQ, ∃ d' : DyadicQ, ψ (Sum.inl d) = Sum.inl d' := by
    intro d
    cases hres : ψ (Sum.inl d) with
    | inl d' => exact ⟨d', rfl⟩
    | inr s =>
      exfalso
      have hdc := dcomm_conj_mem (β A i) (β A i) g₁ hg
      rcases s with (z | y) | w
      · rcases exists_double_comm_ne z with ⟨p₁, q₁, p₂, q₂, hne⟩
        rcases hdc ((1, p₁, 1, 1) : H A i) ((1, q₁, 1, 1) : H A i)
          ((1, p₂, 1, 1) : H A i) ((1, q₂, 1, 1) : H A i) with ⟨p'₁, q'₁, p'₂, q'₂, hmul⟩
        let u : H A i := dcomm (1, p₁, 1, 1) (1, q₁, 1, 1) (1, p₂, 1, 1) (1, q₂, 1, 1)
        let u' : H A i := dcomm p'₁ q'₁ p'₂ q'₂
        have hu1 : u.1 = 1 := h0_double_comm_trivial 1 1 1 1
        have hu'1 : u'.1 = 1 := h0_double_comm_trivial p'₁.1 q'₁.1 p'₂.1 q'₂.1
        have hu2 : u.2.1 = dcomm p₁ q₁ p₂ q₂ := rfl
        have hu22 : u.2.2.1 = 1 := by simp [u, dcomm]
        have hu23 : u.2.2.2 = 1 := by simp [u, dcomm]
        have hev := congrArg (fun p : G₁ A => e (p (e.symm (Sum.inl d)))) hmul
        have hl : e ((β A i u * g₁) (e.symm (Sum.inl d))) = Sum.inr (Sum.inl (Sum.inl (dcomm p₁ q₁ p₂ q₂ z))) := by
          rw [Equiv.Perm.mul_apply, ← e.symm_apply_apply (g₁ (e.symm (Sum.inl d)))]
          change e (β A i u (e.symm (ψ (Sum.inl d)))) = _
          rw [e_β_apply A i u (ψ (Sum.inl d)), hres]
          simp [hu1, hu2, hu22, hu23]
        have hr : e ((g₁ * β A i u') (e.symm (Sum.inl d))) = Sum.inr (Sum.inl (Sum.inl z)) := by
          rw [Equiv.Perm.mul_apply]
          have harg : β A i u' (e.symm (Sum.inl d)) = e.symm (Sum.inl d) := by
            apply e.injective
            rw [e.apply_symm_apply, e_β_apply, hu'1, map_one]
            rfl
          rw [harg]
          exact hres
        rw [hl, hr] at hev
        exact hne (Sum.inl.inj (Sum.inl.inj (Sum.inr.inj hev)))
      · rcases exists_double_comm_ne y with ⟨p₁, q₁, p₂, q₂, hne⟩
        rcases hdc ((1, 1, p₁, 1) : H A i) ((1, 1, q₁, 1) : H A i)
          ((1, 1, p₂, 1) : H A i) ((1, 1, q₂, 1) : H A i) with ⟨p'₁, q'₁, p'₂, q'₂, hmul⟩
        let u : H A i := dcomm (1, 1, p₁, 1) (1, 1, q₁, 1) (1, 1, p₂, 1) (1, 1, q₂, 1)
        let u' : H A i := dcomm p'₁ q'₁ p'₂ q'₂
        have hu1 : u.1 = 1 := h0_double_comm_trivial 1 1 1 1
        have hu'1 : u'.1 = 1 := h0_double_comm_trivial p'₁.1 q'₁.1 p'₂.1 q'₂.1
        have hu2 : u.2.1 = 1 := by simp [u, dcomm]
        have hu22 : u.2.2.1 = dcomm p₁ q₁ p₂ q₂ := rfl
        have hu23 : u.2.2.2 = 1 := by simp [u, dcomm]
        have hev := congrArg (fun p : G₁ A => e (p (e.symm (Sum.inl d)))) hmul
        have hl : e ((β A i u * g₁) (e.symm (Sum.inl d))) = Sum.inr (Sum.inl (Sum.inr (dcomm p₁ q₁ p₂ q₂ y))) := by
          rw [Equiv.Perm.mul_apply, ← e.symm_apply_apply (g₁ (e.symm (Sum.inl d)))]
          change e (β A i u (e.symm (ψ (Sum.inl d)))) = _
          rw [e_β_apply A i u (ψ (Sum.inl d)), hres]
          simp [hu1, hu2, hu22, hu23]
        have hr : e ((g₁ * β A i u') (e.symm (Sum.inl d))) = Sum.inr (Sum.inl (Sum.inr y)) := by
          rw [Equiv.Perm.mul_apply]
          have harg : β A i u' (e.symm (Sum.inl d)) = e.symm (Sum.inl d) := by
            apply e.injective
            rw [e.apply_symm_apply, e_β_apply, hu'1, map_one]
            rfl
          rw [harg]
          exact hres
        rw [hl, hr] at hev
        exact hne (Sum.inr.inj (Sum.inl.inj (Sum.inr.inj hev)))
      · rcases exists_double_comm_ne w with ⟨p₁, q₁, p₂, q₂, hne⟩
        rcases hdc ((1, 1, 1, p₁) : H A i) ((1, 1, 1, q₁) : H A i)
          ((1, 1, 1, p₂) : H A i) ((1, 1, 1, q₂) : H A i) with ⟨p'₁, q'₁, p'₂, q'₂, hmul⟩
        let u : H A i := dcomm (1, 1, 1, p₁) (1, 1, 1, q₁) (1, 1, 1, p₂) (1, 1, 1, q₂)
        let u' : H A i := dcomm p'₁ q'₁ p'₂ q'₂
        have hu1 : u.1 = 1 := h0_double_comm_trivial 1 1 1 1
        have hu'1 : u'.1 = 1 := h0_double_comm_trivial p'₁.1 q'₁.1 p'₂.1 q'₂.1
        have hu2 : u.2.1 = 1 := by simp [u, dcomm]
        have hu22 : u.2.2.1 = 1 := by simp [u, dcomm]
        have hu23 : u.2.2.2 = dcomm p₁ q₁ p₂ q₂ := rfl
        have hev := congrArg (fun p : G₁ A => e (p (e.symm (Sum.inl d)))) hmul
        have hl : e ((β A i u * g₁) (e.symm (Sum.inl d))) = Sum.inr (Sum.inr (dcomm p₁ q₁ p₂ q₂ w)) := by
          rw [Equiv.Perm.mul_apply, ← e.symm_apply_apply (g₁ (e.symm (Sum.inl d)))]
          change e (β A i u (e.symm (ψ (Sum.inl d)))) = _
          rw [e_β_apply A i u (ψ (Sum.inl d)), hres]
          simp [hu1, hu2, hu22, hu23]
        have hr : e ((g₁ * β A i u') (e.symm (Sum.inl d))) = Sum.inr (Sum.inr w) := by
          rw [Equiv.Perm.mul_apply]
          have harg : β A i u' (e.symm (Sum.inl d)) = e.symm (Sum.inl d) := by
            apply e.injective
            rw [e.apply_symm_apply, e_β_apply, hu'1, map_one]
            rfl
          rw [harg]
          exact hres
        rw [hl, hr] at hev
        exact hne (Sum.inr.inj (Sum.inr.inj hev))
  have hψ_D_onto : ∀ d' : DyadicQ, ∃ d : DyadicQ, ψ.symm (Sum.inl d') = Sum.inl d := by
    intro d'
    cases hsrc : ψ.symm (Sum.inl d') with
    | inl d => exact ⟨d, rfl⟩
    | inr s =>
      exfalso
      rcases hψ_D_to_D (0 : DyadicQ) with ⟨c0, hc0⟩
      rcases h0Act_transitive c0 d' with ⟨h₀, hh₀⟩
      rcases hβ_conj h₀ 1 1 1 with ⟨h', hh'⟩
      have hev := hh' (Sum.inl 0)
      rw [hc0] at hev
      simp only [Sum.map_inl, Sum.map_inr] at hev
      rw [hh₀] at hev
      have h2 := congrArg ψ.symm hev
      rw [hsrc, Equiv.symm_apply_apply] at h2
      cases h2
  let ψD : Equiv.Perm DyadicQ := restrictLeftEquiv ψ hψ_D_to_D hψ_D_onto
  have hψ_inl : ∀ d : DyadicQ, ψ (Sum.inl d) = Sum.inl (ψD d) :=
    restrictLeftEquiv_apply ψ hψ_D_to_D hψ_D_onto
  have hψ_inr : ∀ s : (Z A i ⊕ X₀ A) ⊕ W₀, ∃ s' : (Z A i ⊕ X₀ A) ⊕ W₀, ψ (Sum.inr s) = Sum.inr s' :=
    sum_inr_of_inl ψ hψ_D_onto
  have hψ_inr_symm : ∀ s' : (Z A i ⊕ X₀ A) ⊕ W₀, ∃ s : (Z A i ⊕ X₀ A) ⊕ W₀, ψ.symm (Sum.inr s') = Sum.inr s :=
    sum_inr_symm_of_inl ψ hψ_D_to_D
  let φ : Equiv.Perm ((Z A i ⊕ X₀ A) ⊕ W₀) := restrictRightEquiv ψ hψ_inr hψ_inr_symm
  have hψ_inr_eq : ∀ s : (Z A i ⊕ X₀ A) ⊕ W₀, ψ (Sum.inr s) = Sum.inr (φ s) :=
    restrictRightEquiv_apply ψ hψ_inr hψ_inr_symm
  have hφ_conj : ∀ (σZ : Equiv.Perm (Z A i)) (σY : Equiv.Perm (X₀ A)) (σW : Equiv.Perm W₀),
      ∃ h' : H A i, ∀ s, Sum.map (Sum.map σZ σY) σW (φ s) = φ (Sum.map (Sum.map h'.2.1 h'.2.2.1) h'.2.2.2 s) := by
    intro σZ σY σW
    rcases hβ_conj 1 σZ σY σW with ⟨h', hh'⟩
    refine ⟨h', fun s => ?_⟩
    have hev := hh' (Sum.inr s)
    simp only [Sum.map_inl, Sum.map_inr] at hev
    rw [hψ_inr_eq s, hψ_inr_eq (Sum.map (Sum.map h'.2.1 h'.2.2.1) h'.2.2.2 s)] at hev
    simp only [Sum.map_inl, Sum.map_inr] at hev
    exact Sum.inr.inj hev
  have hφ_W_to_W : ∀ w : W₀, ∃ w' : W₀, φ (Sum.inr w) = Sum.inr w' := by
    intro w0
    cases hres : φ (Sum.inr w0) with
    | inr w' => exact ⟨w', rfl⟩
    | inl s0 =>
      exfalso
      cases s0 with
      | inl z0 =>
        have hcov : ∀ z : Z A i, ∃ w : W₀, φ.symm (Sum.inl (Sum.inl z)) = Sum.inr w := by
          intro z
          rcases hφ_conj (Equiv.swap z0 z) 1 1 with ⟨h', hh'⟩
          have hev := hh' (Sum.inr w0)
          rw [hres] at hev
          simp only [Sum.map_inl, Sum.map_inr] at hev
          rw [Equiv.swap_apply_left] at hev
          exact ⟨h'.2.2.2 w0, φ.symm_apply_eq.mpr hev⟩
        let f : Z A i → W₀ := fun z => Classical.choose (hcov z)
        have hf_inj : Function.Injective f := by
          intro z₁ z₂ heq
          have h1 : φ.symm (Sum.inl (Sum.inl z₁)) = Sum.inr (f z₁) := Classical.choose_spec (hcov z₁)
          have h2 : φ.symm (Sum.inl (Sum.inl z₂)) = Sum.inr (f z₂) := Classical.choose_spec (hcov z₂)
          rw [heq, ← h2] at h1
          exact Sum.inl.inj (Sum.inl.inj (φ.symm.injective h1))
        exact absurd (Cardinal.mk_le_of_injective hf_inj) (not_le_of_gt (card_W₀_lt_Z A i))
      | inr y0 =>
        have hcov : ∀ y : X₀ A, ∃ w : W₀, φ.symm (Sum.inl (Sum.inr y)) = Sum.inr w := by
          intro y
          rcases hφ_conj 1 (Equiv.swap y0 y) 1 with ⟨h', hh'⟩
          have hev := hh' (Sum.inr w0)
          rw [hres] at hev
          simp only [Sum.map_inl, Sum.map_inr] at hev
          rw [Equiv.swap_apply_left] at hev
          exact ⟨h'.2.2.2 w0, φ.symm_apply_eq.mpr hev⟩
        let f : X₀ A → W₀ := fun y => Classical.choose (hcov y)
        have hf_inj : Function.Injective f := by
          intro y₁ y₂ heq
          have h1 : φ.symm (Sum.inl (Sum.inr y₁)) = Sum.inr (f y₁) := Classical.choose_spec (hcov y₁)
          have h2 : φ.symm (Sum.inl (Sum.inr y₂)) = Sum.inr (f y₂) := Classical.choose_spec (hcov y₂)
          rw [heq, ← h2] at h1
          exact Sum.inr.inj (Sum.inl.inj (φ.symm.injective h1))
        exact absurd (Cardinal.mk_le_of_injective hf_inj)
          (not_le_of_gt (lt_trans (card_W₀_lt_Z A i) (card_Z_lt_X₀ A i)))
  let w_arb : W₀ := Classical.arbitrary W₀
  rcases hφ_W_to_W w_arb with ⟨w_img, hw_img⟩
  have hφ_W_onto : ∀ w' : W₀, ∃ w : W₀, φ.symm (Sum.inr w') = Sum.inr w := by
    intro w'
    rcases hφ_conj 1 1 (Equiv.swap w_img w') with ⟨h', hh'⟩
    have hev := hh' (Sum.inr w_arb)
    rw [hw_img] at hev
    simp only [Sum.map_inl, Sum.map_inr] at hev
    rw [Equiv.swap_apply_left] at hev
    exact ⟨h'.2.2.2 w_arb, φ.symm_apply_eq.mpr hev⟩
  have hφ_ZX_to_ZX : ∀ s : Z A i ⊕ X₀ A, ∃ s' : Z A i ⊕ X₀ A, φ (Sum.inl s) = Sum.inl s' :=
    sum_inl_of_inr φ hφ_W_onto
  have hφ_ZX_onto : ∀ s' : Z A i ⊕ X₀ A, ∃ s : Z A i ⊕ X₀ A, φ.symm (Sum.inl s') = Sum.inl s :=
    sum_inl_symm_of_inr φ hφ_W_to_W
  let φZX : Equiv.Perm (Z A i ⊕ X₀ A) := restrictLeftEquiv φ hφ_ZX_to_ZX hφ_ZX_onto
  let φW : Equiv.Perm W₀ := restrictRightEquiv φ hφ_W_to_W hφ_W_onto
  have hφZX_conj : ∀ (σZ : Equiv.Perm (Z A i)) (σY : Equiv.Perm (X₀ A)),
      ∃ h' : H A i, ∀ s, Sum.map σZ σY (φZX s) = φZX (Sum.map h'.2.1 h'.2.2.1 s) := by
    intro σZ σY
    rcases hφ_conj σZ σY 1 with ⟨h', hh'⟩
    refine ⟨h', fun s => ?_⟩
    have hev := hh' (Sum.inl s)
    simp only [Sum.map_inl, Sum.map_inr] at hev
    rw [restrictLeftEquiv_apply φ hφ_ZX_to_ZX hφ_ZX_onto s,
        restrictLeftEquiv_apply φ hφ_ZX_to_ZX hφ_ZX_onto (Sum.map h'.2.1 h'.2.2.1 s)] at hev
    simp only [Sum.map_inl, Sum.map_inr] at hev
    exact Sum.inl.inj hev
  have hφ_Z_to_Z : ∀ z : Z A i, ∃ w : Z A i, φZX (Sum.inl z) = Sum.inl w := by
    intro z0
    cases hres : φZX (Sum.inl z0) with
    | inl w => exact ⟨w, rfl⟩
    | inr y0 =>
      exfalso
      have hcov : ∀ y : X₀ A, ∃ z : Z A i, φZX.symm (Sum.inr y) = Sum.inl z := by
        intro y
        rcases hφZX_conj 1 (Equiv.swap y0 y) with ⟨h', hh'⟩
        have hev := hh' (Sum.inl z0)
        rw [hres] at hev
        simp only [Sum.map_inl, Sum.map_inr] at hev
        rw [Equiv.swap_apply_left] at hev
        exact ⟨h'.2.1 z0, φZX.symm_apply_eq.mpr hev⟩
      let f : X₀ A → Z A i := fun y => Classical.choose (hcov y)
      have hf_inj : Function.Injective f := by
        intro y₁ y₂ heq
        have h1 : φZX.symm (Sum.inr y₁) = Sum.inl (f y₁) := Classical.choose_spec (hcov y₁)
        have h2 : φZX.symm (Sum.inr y₂) = Sum.inl (f y₂) := Classical.choose_spec (hcov y₂)
        rw [heq, ← h2] at h1
        exact Sum.inr.inj (φZX.symm.injective h1)
      exact absurd (Cardinal.mk_le_of_injective hf_inj) (not_le_of_gt (card_Z_lt_X₀ A i))
  let z_arb : Z A i := Classical.arbitrary (Z A i)
  rcases hφ_Z_to_Z z_arb with ⟨w_arb, hw_arb⟩
  have hφ_Z_onto : ∀ w : Z A i, ∃ z : Z A i, φZX.symm (Sum.inl w) = Sum.inl z := by
    intro w
    rcases hφZX_conj (Equiv.swap w_arb w) 1 with ⟨h', hh'⟩
    have hev := hh' (Sum.inl z_arb)
    rw [hw_arb] at hev
    simp only [Sum.map_inl, Sum.map_inr] at hev
    rw [Equiv.swap_apply_left] at hev
    exact ⟨h'.2.1 z_arb, φZX.symm_apply_eq.mpr hev⟩
  have hφ_Y_to_Y : ∀ y : X₀ A, ∃ y' : X₀ A, φZX (Sum.inr y) = Sum.inr y' :=
    sum_inr_of_inl φZX hφ_Z_onto
  have hφ_Y_onto : ∀ y' : X₀ A, ∃ y : X₀ A, φZX.symm (Sum.inr y') = Sum.inr y :=
    sum_inr_symm_of_inl φZX hφ_Z_to_Z
  let φZ : Equiv.Perm (Z A i) := restrictLeftEquiv φZX hφ_Z_to_Z hφ_Z_onto
  let φY : Equiv.Perm (X₀ A) := restrictRightEquiv φZX hφ_Y_to_Y hφ_Y_onto
  have hψ_norm : ∀ u : H0, ∃ u' : H0, ψD⁻¹ * h0Act u * ψD = h0Act u' := by
    intro u
    rcases hβ_conj u 1 1 1 with ⟨h', hh'⟩
    refine ⟨h'.1, ?_⟩
    ext d : 1
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
    change ψD⁻¹ (h0Act u (ψD d)) = h0Act h'.1 d
    have hev := hh' (Sum.inl d)
    simp only [Sum.map_inl, Sum.map_inr] at hev
    rw [hψ_inl, hψ_inl] at hev
    simp only [Sum.map_inl, Sum.map_inr] at hev
    have h2 := congrArg (⇑ψD⁻¹) (Sum.inl.inj hev)
    change ψD⁻¹ (h0Act u (ψD d)) = (ψD⁻¹ * ψD) (h0Act h'.1 d) at h2
    rwa [inv_mul_cancel, Equiv.Perm.one_apply] at h2
  rcases h0_strong_self_norm ψD hψ_norm with ⟨h₀, hh₀⟩
  refine ⟨(h₀, φZ, φY, φW), ?_⟩
  ext x
  have hx : ψ (e x) = e (g₁ x) := by simp [ψ, Equiv.permCongr_apply]
  apply e.injective
  rw [← hx]
  have hβ : e (β A i (h₀, φZ, φY, φW) x) =
      Sum.map (h0Act h₀) (Sum.map (Sum.map φZ φY) φW) (e x) := by
    conv_lhs => rw [← e.symm_apply_apply x]
    exact e_β_apply A i (h₀, φZ, φY, φW) (e x)
  rw [hβ]
  cases hx' : e x with
  | inl d =>
    rw [hψ_inl d, hh₀]
    rfl
  | inr s =>
    rw [hψ_inr_eq s]
    cases s with
    | inl zx =>
      rw [restrictLeftEquiv_apply φ hφ_ZX_to_ZX hφ_ZX_onto zx]
      cases zx with
      | inl z => rw [restrictLeftEquiv_apply φZX hφ_Z_to_Z hφ_Z_onto z]; rfl
      | inr y => rw [restrictRightEquiv_apply φZX hφ_Y_to_Y hφ_Y_onto y]; rfl
    | inr w => rw [restrictRightEquiv_apply φ hφ_W_to_W hφ_W_onto w]; rfl

end

end Section7_Components

namespace Section8_CompleteStar

open Section6_BassSerreTree Section7_Components

section

abbrev K (A : Type) : Type :=
  StarGroup (G₀ A) (fun _ : A => G₁ A) (H A) (α A) (β A)

noncomputable abbrev K_ι₀ (A : Type) : G₀ A →* K A :=
  @StarGroup.ι₀ A (G₀ A) (fun _ : A => G₁ A) (H A) _ _ _ (α A) (β A)

noncomputable abbrev K_ι₁ (A : Type) (i : A) : G₁ A →* K A :=
  @StarGroup.ι₁ A (G₀ A) (fun _ : A => G₁ A) (H A) _ _ _ (α A) (β A) i

theorem K_ι₀_comp_α (A : Type) (i : A) (h : H A i) :
    K_ι₀ A (α A i h) = K_ι₁ A i (β A i h) :=
  StarGroup.ι₀_comp_α i h

theorem K_ι₀_inj (A : Type) : Function.Injective (K_ι₀ A) :=
  NormalWord.ι₀_injective (α_injective A) (β_injective A)

theorem K_ι₁_inj (A : Type) (i : A) : Function.Injective (K_ι₁ A i) :=
  NormalWord.ι₁_injective (α_injective A) (β_injective A) i

theorem K_ι₀_inter_ι₁ (A : Type) (i : A) (g₀ : G₀ A) (g₁ : G₁ A)
    (heq : K_ι₀ A g₀ = K_ι₁ A i g₁) :
    ∃ h : H A i, g₀ = α A i h ∧ g₁ = β A i h :=
  NormalWord.ι₀_inter_ι₁ (α_injective A) (β_injective A) i g₀ g₁ heq

theorem α_not_surjective (A : Type) [Nonempty A] (i : A) : ¬ Function.Surjective (α A i) := by
  intro hsurj
  let y₀ : X₀ A := Classical.arbitrary (X₀ A)
  let x₀ : X₀ A := (decompEquiv A i).symm (Sum.inl (0 : DyadicQ))
  let x₁ : X₀ A := (decompEquiv A i).symm (Sum.inr (Sum.inr y₀))
  let g₀ : G₀ A := (Equiv.swap x₀ x₁, 1)
  rcases hsurj g₀ with ⟨h, hh⟩
  have hev := congrArg (fun p : G₀ A => decompEquiv A i (p.1 x₀)) hh
  have hl : decompEquiv A i ((α A i h).1 x₀) = Sum.inl (h0Act h.1 0) := by
    simp only [x₀, α, blockPerm₀, MonoidHom.coe_mk, OneHom.coe_mk, Equiv.permCongr_apply,
      Equiv.symm_symm, Equiv.apply_symm_apply, Equiv.Perm.sumCongr_apply, Sum.map_inl]
  have hr : decompEquiv A i (g₀.1 x₀) = Sum.inr (Sum.inr y₀) := by
    simp only [g₀, Equiv.swap_apply_left, x₁, Equiv.apply_symm_apply]
  rw [hl, hr] at hev
  cases hev

theorem β_not_surjective (A : Type) [Nonempty A] (i : A) : ¬ Function.Surjective (β A i) := by
  intro hsurj
  let x₀ : X₀ A := Classical.arbitrary (X₀ A)
  let w₀ : W₀ := Classical.arbitrary W₀
  let g₁ : G₁ A := Equiv.swap (Sum.inl x₀) (Sum.inr w₀)
  rcases hsurj g₁ with ⟨h, hh⟩
  have hev := congrArg (fun p : G₁ A => p (Sum.inl x₀)) hh
  have hl : β A i h (Sum.inl x₀) = Sum.inl (blockPerm₀ A i (h.1, h.2.1, h.2.2.1) x₀) := by
    simp [β, Equiv.Perm.sumCongr_apply]
  have hr : g₁ (Sum.inl x₀) = Sum.inr w₀ := Equiv.swap_apply_left _ _
  rw [hl, hr] at hev
  cases hev

private theorem bsAct_fix_geodPoint (A : Type) (g : K A)
    {u v : BSVertex (α A) (β A)}
    (hu : bsAct (α A) (β A) g u = u) (hv : bsAct (α A) (β A) g v = v)
    {k : ℕ} (hk : k ≤ (bsTree (α_injective A) (β_injective A)).dist u v) :
    bsAct (α A) (β A) g ((bsTree (α_injective A) (β_injective A)).geodPoint u v k) =
      (bsTree (α_injective A) (β_injective A)).geodPoint u v k := by
  set T := bsTree (α_injective A) (β_injective A)
  set act := bsAct (α A) (β A)
  set w := T.geodPoint u v k
  have hisom : ∀ a b : BSVertex (α A) (β A), T.dist (act g a) (act g b) = T.dist a b := by
    apply T.dist_eq_of_adj_equiv (act g) (bsAct_adj (α_injective A) (β_injective A) g)
    intro x y hxy
    have heq : (act g)⁻¹ = act g⁻¹ := (map_inv act g).symm
    rw [heq]
    exact bsAct_adj (α_injective A) (β_injective A) g⁻¹ x y hxy
  have hsum : T.dist u (act g w) + T.dist (act g w) v = T.dist u v := by
    calc T.dist u (act g w) + T.dist (act g w) v
        = T.dist (act g u) (act g w) + T.dist (act g w) (act g v) := by rw [hu, hv]
      _ = T.dist u w + T.dist w v := by rw [hisom, hisom]
      _ = k + (T.dist u v - k) := by rw [T.dist_geodPoint_left u v hk, T.dist_geodPoint_right u v hk]
      _ = T.dist u v := Nat.add_sub_cancel' hk
  have huniq := T.geodPoint_unique hsum
  have hdu : T.dist u (act g w) = k := by
    calc T.dist u (act g w)
        = T.dist (act g u) (act g w) := by rw [hu]
      _ = T.dist u w := hisom u w
      _ = k := T.dist_geodPoint_left u v hk
  rw [hdu] at huniq
  exact huniq

theorem unique_fix_G₀ (A : Type) (w : BSVertex (α A) (β A))
    (hw : ∀ g₀ : G₀ A, bsAct (α A) (β A) (K_ι₀ A g₀) w = w) :
    w = baseHub (α A) (β A) := by
  set T := bsTree (α_injective A) (β_injective A)
  set v₀ := baseHub (α A) (β A)
  by_contra hne
  have hpos : 0 < T.dist v₀ w := Nat.pos_of_ne_zero (fun h0 => hne ((T.dist_eq_zero_iff.mp h0).symm))
  have hadj : T.Adj v₀ (T.geodPoint v₀ w 1) := by
    simpa [T.geodPoint_zero] using T.adj_geodPoint v₀ w hpos
  rcases (bsTree_adj_v0_iff (α_injective A) (β_injective A) _).mp hadj with ⟨i, g₀, hu⟩
  haveI : Nonempty A := ⟨i⟩
  have hv₀_fix : ∀ x : G₀ A, bsAct (α A) (β A) (K_ι₀ A x) v₀ = v₀ := fun x => by
    change bsAct (α A) (β A) (K_ι₀ A x) (Sum.inl (QuotientGroup.mk 1)) =
      Sum.inl (QuotientGroup.mk 1)
    rw [bsAct_fix_hub_iff]
    simpa using (⟨x, rfl⟩ : K_ι₀ A x ∈ (K_ι₀ A).range)
  have hu_fix : ∀ x : G₀ A, bsAct (α A) (β A) (K_ι₀ A x) (T.geodPoint v₀ w 1) = T.geodPoint v₀ w 1 :=
    fun x => bsAct_fix_geodPoint A (K_ι₀ A x) (hv₀_fix x) (hw x) hpos
  have hsurj : Function.Surjective (α A i) := by
    intro y
    have hf := hu_fix (g₀ * y * g₀⁻¹)
    rw [hu, bsAct_fix_leaf_iff] at hf
    simp only [map_mul, map_inv] at hf
    have hf' : K_ι₀ A y ∈ (K_ι₁ A i).range := by
      simpa [mul_assoc] using hf
    rcases hf' with ⟨g₁, hg₁⟩
    rcases K_ι₀_inter_ι₁ A i y g₁ hg₁.symm with ⟨h, ha, _⟩
    exact ⟨h, ha.symm⟩
  exact α_not_surjective A i hsurj

theorem unique_fix_G₁ (A : Type) (i : A) (w : BSVertex (α A) (β A))
    (hw : ∀ g₁ : G₁ A, bsAct (α A) (β A) (K_ι₁ A i g₁) w = w) :
    w = baseLeaf (α A) (β A) i := by
  haveI : Nonempty A := ⟨i⟩
  set T := bsTree (α_injective A) (β_injective A)
  set v₁ := baseLeaf (α A) (β A) i
  by_contra hne
  have hpos : 0 < T.dist v₁ w := Nat.pos_of_ne_zero (fun h0 => hne ((T.dist_eq_zero_iff.mp h0).symm))
  have hadj : T.Adj v₁ (T.geodPoint v₁ w 1) := by
    simpa [T.geodPoint_zero] using T.adj_geodPoint v₁ w hpos
  rcases (bsTree_adj_v1_iff (α_injective A) (β_injective A) i _).mp hadj with ⟨g₁, hu⟩
  have hv₁_fix : ∀ x : G₁ A, bsAct (α A) (β A) (K_ι₁ A i x) v₁ = v₁ := fun x => by
    change bsAct (α A) (β A) (K_ι₁ A i x) (Sum.inr ⟨i, QuotientGroup.mk 1⟩) =
      Sum.inr ⟨i, QuotientGroup.mk 1⟩
    rw [bsAct_fix_leaf_iff]
    simpa using (⟨x, rfl⟩ : K_ι₁ A i x ∈ (K_ι₁ A i).range)
  have hu_fix : ∀ x : G₁ A, bsAct (α A) (β A) (K_ι₁ A i x) (T.geodPoint v₁ w 1) = T.geodPoint v₁ w 1 :=
    fun x => bsAct_fix_geodPoint A (K_ι₁ A i x) (hv₁_fix x) (hw x) hpos
  have hsurj : Function.Surjective (β A i) := by
    intro y
    have hf := hu_fix (g₁ * y * g₁⁻¹)
    rw [hu, bsAct_fix_hub_iff] at hf
    simp only [map_mul, map_inv] at hf
    have hf' : K_ι₁ A i y ∈ (K_ι₀ A).range := by
      simpa [mul_assoc] using hf
    rcases hf' with ⟨g₀, hg₀⟩
    rcases K_ι₀_inter_ι₁ A i g₀ y hg₀ with ⟨h, _, hb⟩
    exact ⟨h, hb.symm⟩
  exact β_not_surjective A i hsurj

theorem K_center_trivial (A : Type) [Nonempty A] (z : K A) (hz : ∀ x : K A, z * x = x * z) : z = 1 := by
  set act := bsAct (α A) (β A)
  set v₀ := baseHub (α A) (β A)
  have hv₀_fix : ∀ g₀ : G₀ A, act (K_ι₀ A g₀) v₀ = v₀ := fun g₀ => by
    change act (K_ι₀ A g₀) (Sum.inl (QuotientGroup.mk 1)) = Sum.inl (QuotientGroup.mk 1)
    rw [bsAct_fix_hub_iff]
    simpa using (⟨g₀, rfl⟩ : K_ι₀ A g₀ ∈ (K_ι₀ A).range)
  have hz_fix : ∀ g₀ : G₀ A, act (K_ι₀ A g₀) (act z v₀) = act z v₀ := by
    intro g₀
    calc act (K_ι₀ A g₀) (act z v₀)
        = act (K_ι₀ A g₀ * z) v₀ := by rw [map_mul, Equiv.Perm.mul_apply]
      _ = act (z * K_ι₀ A g₀) v₀ := by rw [← hz (K_ι₀ A g₀)]
      _ = act z (act (K_ι₀ A g₀) v₀) := by rw [map_mul, Equiv.Perm.mul_apply]
      _ = act z v₀ := by rw [hv₀_fix g₀]
  have hzw : act z v₀ = v₀ := unique_fix_G₀ A (act z v₀) hz_fix
  have hzrange : z ∈ (K_ι₀ A).range := by
    change act z (Sum.inl (QuotientGroup.mk 1)) = Sum.inl (QuotientGroup.mk 1) at hzw
    rw [bsAct_fix_hub_iff] at hzw
    simpa using hzw
  rcases hzrange with ⟨g₀, rfl⟩
  have hg₀_cent : ∀ x₀ : G₀ A, g₀ * x₀ = x₀ * g₀ := fun x₀ => by
    apply K_ι₀_inj A
    rw [map_mul, map_mul, hz (K_ι₀ A x₀)]
  rw [(G₀_complete A).1 g₀ hg₀_cent, map_one]

private def conjAut {Γ : Type} [Group Γ] (c : Γ) : Γ ≃* Γ where
  toFun x := c * x * c⁻¹
  invFun x := c⁻¹ * x * c
  left_inv x := by group
  right_inv x := by group
  map_mul' a b := by group

private noncomputable def restrictMulEquiv {Γ₁ Γ₂ Γ : Type} [Group Γ₁] [Group Γ₂] [Group Γ]
    (φ : Γ ≃* Γ) (ι₁ : Γ₁ →* Γ) (ι₂ : Γ₂ →* Γ)
    (h₁ : Function.Injective ι₁) (h₂ : Function.Injective ι₂)
    (hf : ∀ x : Γ₁, φ (ι₁ x) ∈ ι₂.range)
    (hg : ∀ y : Γ₂, φ.symm (ι₂ y) ∈ ι₁.range) : Γ₁ ≃* Γ₂ where
  toFun x := Classical.choose (hf x)
  invFun y := Classical.choose (hg y)
  left_inv x := by
    have hx : ι₂ (Classical.choose (hf x)) = φ (ι₁ x) := Classical.choose_spec (hf x)
    have hy : ι₁ (Classical.choose (hg (Classical.choose (hf x)))) =
        φ.symm (ι₂ (Classical.choose (hf x))) := Classical.choose_spec (hg (Classical.choose (hf x)))
    exact h₁ (hy.trans (by rw [hx, MulEquiv.symm_apply_apply]))
  right_inv y := by
    have hy : ι₁ (Classical.choose (hg y)) = φ.symm (ι₂ y) := Classical.choose_spec (hg y)
    have hx : ι₂ (Classical.choose (hf (Classical.choose (hg y)))) =
        φ (ι₁ (Classical.choose (hg y))) := Classical.choose_spec (hf (Classical.choose (hg y)))
    exact h₂ (hx.trans (by rw [hy, MulEquiv.apply_symm_apply]))
  map_mul' a b := by
    apply h₂
    have ha : ι₂ (Classical.choose (hf a)) = φ (ι₁ a) := Classical.choose_spec (hf a)
    have hb : ι₂ (Classical.choose (hf b)) = φ (ι₁ b) := Classical.choose_spec (hf b)
    have hab : ι₂ (Classical.choose (hf (a * b))) = φ (ι₁ (a * b)) := Classical.choose_spec (hf (a * b))
    simp only [map_mul] at hab ⊢
    rw [hab, ha, hb]

private theorem restrictMulEquiv_apply {Γ₁ Γ₂ Γ : Type} [Group Γ₁] [Group Γ₂] [Group Γ]
    (φ : Γ ≃* Γ) (ι₁ : Γ₁ →* Γ) (ι₂ : Γ₂ →* Γ)
    (h₁ : Function.Injective ι₁) (h₂ : Function.Injective ι₂)
    (hf : ∀ x : Γ₁, φ (ι₁ x) ∈ ι₂.range)
    (hg : ∀ y : Γ₂, φ.symm (ι₂ y) ∈ ι₁.range) (x : Γ₁) :
    ι₂ (restrictMulEquiv φ ι₁ ι₂ h₁ h₂ hf hg x) = φ (ι₁ x) :=
  Classical.choose_spec (hf x)

theorem fix_G₀_maps_G₁ (A : Type) [Nonempty A] (φ : K A ≃* K A)
    (hφ₀ : ∀ g₀ : G₀ A, φ (K_ι₀ A g₀) = K_ι₀ A g₀) (i : A) (g₁ : G₁ A) :
    φ (K_ι₁ A i g₁) ∈ (K_ι₁ A i).range := by
  set T := bsTree (α_injective A) (β_injective A)
  set act := bsAct (α A) (β A)
  set v₀ := baseHub (α A) (β A)
  let act₁ : G₁ A →* Equiv.Perm (BSVertex (α A) (β A)) :=
    act.comp (φ.toMonoidHom.comp (K_ι₁ A i))
  have hAdj : ∀ y : G₁ A, ∀ u v : BSVertex (α A) (β A), T.Adj u v → T.Adj (act₁ y u) (act₁ y v) :=
    fun y u v huv => bsAct_adj (α_injective A) (β_injective A) (φ (K_ι₁ A i y)) u v huv
  have hPar : ∀ y : G₁ A, ∀ v : BSVertex (α A) (β A), T.depth (act₁ y v) % 2 = T.depth v % 2 :=
    fun y v => bsAct_parity (α_injective A) (β_injective A) (φ (K_ι₁ A i y)) v
  rcases fixed_vertex_of_strong_boundedness T (G₁_strong_boundedness A) act₁ hAdj hPar with ⟨w, hw⟩
  have hv₀_fix : ∀ x : G₀ A, act (K_ι₀ A x) v₀ = v₀ := fun x => by
    change act (K_ι₀ A x) (Sum.inl (QuotientGroup.mk 1)) = Sum.inl (QuotientGroup.mk 1)
    rw [bsAct_fix_hub_iff]
    simpa using (⟨x, rfl⟩ : K_ι₀ A x ∈ (K_ι₀ A).range)
  have hw_ne_v₀ : w ≠ v₀ := by
    intro hweq
    subst hweq
    have hsurj : Function.Surjective (β A i) := by
      intro y
      have hy := hw y
      change act (φ (K_ι₁ A i y)) (Sum.inl (QuotientGroup.mk 1)) = Sum.inl (QuotientGroup.mk 1) at hy
      rw [bsAct_fix_hub_iff] at hy
      have hy' : φ (K_ι₁ A i y) ∈ (K_ι₀ A).range := by simpa using hy
      rcases hy' with ⟨g₀, hg₀⟩
      have heq' : φ (K_ι₁ A i y) = φ (K_ι₀ A g₀) := by rw [hφ₀, hg₀]
      rcases K_ι₀_inter_ι₁ A i g₀ y (φ.injective heq').symm with ⟨h, _, hb⟩
      exact ⟨h, hb.symm⟩
    exact β_not_surjective A i hsurj
  have hpos : 0 < T.dist v₀ w := Nat.pos_of_ne_zero (fun h0 => hw_ne_v₀ ((T.dist_eq_zero_iff.mp h0).symm))
  have hh_fix : ∀ h : H A i, act (K_ι₀ A (α A i h)) v₀ = v₀ ∧ act (K_ι₀ A (α A i h)) w = w := by
    intro h
    refine ⟨hv₀_fix (α A i h), ?_⟩
    have heq : K_ι₀ A (α A i h) = φ (K_ι₁ A i (β A i h)) := by
      rw [← hφ₀ (α A i h), K_ι₀_comp_α]
    rw [heq]
    exact hw (β A i h)
  have hadj₁ : T.Adj v₀ (T.geodPoint v₀ w 1) := by
    simpa [T.geodPoint_zero] using T.adj_geodPoint v₀ w hpos
  rcases (bsTree_adj_v0_iff (α_injective A) (β_injective A) _).mp hadj₁ with ⟨a, g₀, hu₁⟩
  have hu₁_fix : ∀ h : H A i, act (K_ι₀ A (α A i h)) (T.geodPoint v₀ w 1) = T.geodPoint v₀ w 1 :=
    fun h => bsAct_fix_geodPoint A (K_ι₀ A (α A i h)) (hh_fix h).1 (hh_fix h).2 hpos
  have hg₀_norm : ∀ h : H A i, ∃ h' : H A a, α A i h = g₀ * α A a h' * g₀⁻¹ := by
    intro h
    have hf := hu₁_fix h
    rw [hu₁, bsAct_fix_leaf_iff] at hf
    have hf' : K_ι₀ A (g₀⁻¹ * α A i h * g₀) ∈ (K_ι₁ A a).range := by
      simpa [map_mul, map_inv, mul_assoc] using hf
    rcases hf' with ⟨g₁', hg₁'⟩
    rcases K_ι₀_inter_ι₁ A a (g₀⁻¹ * α A i h * g₀) g₁' hg₁'.symm with ⟨h', ha', _⟩
    refine ⟨h', ?_⟩
    have := congrArg (fun z => g₀ * z * g₀⁻¹) ha'
    simpa [mul_assoc] using this
  rcases cross_strong_self_norm_G₀ A i a g₀ hg₀_norm with ⟨rfl, h₀, rfl⟩
  have hu₁_eq : T.geodPoint v₀ w 1 = baseLeaf (α A) (β A) a := by
    rw [hu₁]
    change (Sum.inr ⟨a, QuotientGroup.mk (K_ι₀ A (α A a h₀))⟩ : BSVertex (α A) (β A)) =
      Sum.inr ⟨a, QuotientGroup.mk 1⟩
    congr 1
    apply congrArg (Sigma.mk a)
    rw [qmk_eq_iff, mul_one, K_ι₀_comp_α]
    exact ⟨(β A a h₀)⁻¹, by simp⟩
  have hdist1 : T.dist v₀ w = 1 := by
    by_contra hne1
    have hge2 : 2 ≤ T.dist v₀ w := by omega
    have hadj₂ : T.Adj (baseLeaf (α A) (β A) a) (T.geodPoint v₀ w 2) := by
      rw [← hu₁_eq]
      exact T.adj_geodPoint v₀ w (by omega : 1 < T.dist v₀ w)
    rcases (bsTree_adj_v1_iff (α_injective A) (β_injective A) a _).mp hadj₂ with ⟨b₁, hu₂⟩
    have hu₂_fix : ∀ h : H A a, act (K_ι₁ A a (β A a h)) (T.geodPoint v₀ w 2) = T.geodPoint v₀ w 2 := by
      intro h
      rw [← K_ι₀_comp_α]
      exact bsAct_fix_geodPoint A (K_ι₀ A (α A a h)) (hh_fix h).1 (hh_fix h).2 hge2
    have hb₁_norm : ∀ h : H A a, ∃ h' : H A a, β A a h = b₁ * β A a h' * b₁⁻¹ := by
      intro h
      have hf := hu₂_fix h
      rw [hu₂, bsAct_fix_hub_iff] at hf
      have hf' : K_ι₁ A a (b₁⁻¹ * β A a h * b₁) ∈ (K_ι₀ A).range := by
        simpa [map_mul, map_inv, mul_assoc] using hf
      rcases hf' with ⟨g₀', hg₀'⟩
      rcases K_ι₀_inter_ι₁ A a g₀' (b₁⁻¹ * β A a h * b₁) hg₀' with ⟨h', _, hb'⟩
      refine ⟨h', ?_⟩
      have := congrArg (fun z => b₁ * z * b₁⁻¹) hb'
      simpa [mul_assoc] using this
    rcases strong_self_norm_G₁ A a b₁ hb₁_norm with ⟨h₁, rfl⟩
    have hu₂_v₀ : T.geodPoint v₀ w 2 = v₀ := by
      rw [hu₂]
      change (Sum.inl (QuotientGroup.mk (K_ι₁ A a (β A a h₁))) : BSVertex (α A) (β A)) =
        Sum.inl (QuotientGroup.mk 1)
      congr 1
      rw [qmk_eq_iff, mul_one, ← K_ι₀_comp_α]
      exact ⟨(α A a h₁)⁻¹, by simp⟩
    have hd2 : T.dist v₀ (T.geodPoint v₀ w 2) = 2 := T.dist_geodPoint_left v₀ w hge2
    rw [hu₂_v₀, T.dist_self] at hd2
    omega
  have hw_eq : w = baseLeaf (α A) (β A) a := by
    rw [← hu₁_eq, ← hdist1, T.geodPoint_dist]
  have hfix_leaf : act (φ (K_ι₁ A a g₁)) (baseLeaf (α A) (β A) a) = baseLeaf (α A) (β A) a := by
    rw [← hw_eq]
    exact hw g₁
  change act (φ (K_ι₁ A a g₁)) (Sum.inr ⟨a, QuotientGroup.mk 1⟩) = Sum.inr ⟨a, QuotientGroup.mk 1⟩ at hfix_leaf
  rw [bsAct_fix_leaf_iff] at hfix_leaf
  simpa using hfix_leaf

theorem K_aut_inner (A : Type) [Nonempty A] (φ : K A ≃* K A) :
    ∃ k : K A, ∀ x : K A, φ x = k * x * k⁻¹ := by
  set T := bsTree (α_injective A) (β_injective A)
  set act := bsAct (α A) (β A)
  set v₀ := baseHub (α A) (β A)
  let act₀ : G₀ A →* Equiv.Perm (BSVertex (α A) (β A)) :=
    act.comp (φ.toMonoidHom.comp (K_ι₀ A))
  have hAdj₀ : ∀ g₀ : G₀ A, ∀ u v : BSVertex (α A) (β A), T.Adj u v → T.Adj (act₀ g₀ u) (act₀ g₀ v) :=
    fun g₀ u v huv => bsAct_adj (α_injective A) (β_injective A) (φ (K_ι₀ A g₀)) u v huv
  have hPar₀ : ∀ g₀ : G₀ A, ∀ v : BSVertex (α A) (β A), T.depth (act₀ g₀ v) % 2 = T.depth v % 2 :=
    fun g₀ v => bsAct_parity (α_injective A) (β_injective A) (φ (K_ι₀ A g₀)) v
  rcases fixed_vertex_of_strong_boundedness T (G₀_strong_boundedness A) act₀ hAdj₀ hPar₀ with ⟨w₀, hw₀⟩
  cases hw_case : w₀ with
  | inr p =>
    exfalso
    rcases p with ⟨j, q⟩
    rcases Quotient.exists_rep q with ⟨k, hk⟩
    subst hk
    let φ' : K A ≃* K A := φ.trans (conjAut k⁻¹)
    have hφ'_maps : ∀ g₀ : G₀ A, φ' (K_ι₀ A g₀) ∈ (K_ι₁ A j).range := fun g₀ => by
      have hg := hw₀ g₀
      rw [hw_case] at hg
      change act (φ (K_ι₀ A g₀)) (Sum.inr ⟨j, QuotientGroup.mk k⟩) = Sum.inr ⟨j, QuotientGroup.mk k⟩ at hg
      rw [bsAct_fix_leaf_iff] at hg
      simpa [φ', conjAut] using hg
    let act' : G₁ A →* Equiv.Perm (BSVertex (α A) (β A)) :=
      act.comp (φ'.symm.toMonoidHom.comp (K_ι₁ A j))
    have hAdj' : ∀ g₁ : G₁ A, ∀ u v : BSVertex (α A) (β A), T.Adj u v → T.Adj (act' g₁ u) (act' g₁ v) :=
      fun g₁ u v huv => bsAct_adj (α_injective A) (β_injective A) (φ'.symm (K_ι₁ A j g₁)) u v huv
    have hPar' : ∀ g₁ : G₁ A, ∀ v : BSVertex (α A) (β A), T.depth (act' g₁ v) % 2 = T.depth v % 2 :=
      fun g₁ v => bsAct_parity (α_injective A) (β_injective A) (φ'.symm (K_ι₁ A j g₁)) v
    rcases fixed_vertex_of_strong_boundedness T (G₁_strong_boundedness A) act' hAdj' hPar' with ⟨u₀, hu₀⟩
    have hu₀_v₀ : u₀ = v₀ := by
      apply unique_fix_G₀ A u₀
      intro g₀
      rcases hφ'_maps g₀ with ⟨g₁, hg₁⟩
      have hsub : K_ι₀ A g₀ = φ'.symm (K_ι₁ A j g₁) := by
        rw [hg₁, MulEquiv.symm_apply_apply]
      rw [hsub]
      exact hu₀ g₁
    have hφ'_inv : ∀ g₁ : G₁ A, φ'.symm (K_ι₁ A j g₁) ∈ (K_ι₀ A).range := fun g₁ => by
      have hu := hu₀ g₁
      rw [hu₀_v₀] at hu
      change act (φ'.symm (K_ι₁ A j g₁)) (Sum.inl (QuotientGroup.mk 1)) = Sum.inl (QuotientGroup.mk 1) at hu
      rw [bsAct_fix_hub_iff] at hu
      simpa using hu
    exact G₀_not_mulEquiv_G₁ A
      (restrictMulEquiv φ' (K_ι₀ A) (K_ι₁ A j) (K_ι₀_inj A) (K_ι₁_inj A j) hφ'_maps hφ'_inv)
  | inl q =>
    rcases Quotient.exists_rep q with ⟨k, hk⟩
    subst hk
    let φ₁ : K A ≃* K A := φ.trans (conjAut k⁻¹)
    have hφ₁_maps : ∀ g₀ : G₀ A, φ₁ (K_ι₀ A g₀) ∈ (K_ι₀ A).range := fun g₀ => by
      have hg := hw₀ g₀
      rw [hw_case] at hg
      change act (φ (K_ι₀ A g₀)) (Sum.inl (QuotientGroup.mk k)) = Sum.inl (QuotientGroup.mk k) at hg
      rw [bsAct_fix_hub_iff] at hg
      simpa [φ₁, conjAut] using hg
    let act₁ : G₀ A →* Equiv.Perm (BSVertex (α A) (β A)) :=
      act.comp (φ₁.symm.toMonoidHom.comp (K_ι₀ A))
    have hAdj₁ : ∀ g₀ : G₀ A, ∀ u v : BSVertex (α A) (β A), T.Adj u v → T.Adj (act₁ g₀ u) (act₁ g₀ v) :=
      fun g₀ u v huv => bsAct_adj (α_injective A) (β_injective A) (φ₁.symm (K_ι₀ A g₀)) u v huv
    have hPar₁ : ∀ g₀ : G₀ A, ∀ v : BSVertex (α A) (β A), T.depth (act₁ g₀ v) % 2 = T.depth v % 2 :=
      fun g₀ v => bsAct_parity (α_injective A) (β_injective A) (φ₁.symm (K_ι₀ A g₀)) v
    rcases fixed_vertex_of_strong_boundedness T (G₀_strong_boundedness A) act₁ hAdj₁ hPar₁ with ⟨u₀, hu₀⟩
    have hu₀_v₀ : u₀ = v₀ := by
      apply unique_fix_G₀ A u₀
      intro g₀
      rcases hφ₁_maps g₀ with ⟨g₀', hg₀'⟩
      have hsub : K_ι₀ A g₀ = φ₁.symm (K_ι₀ A g₀') := by
        rw [hg₀', MulEquiv.symm_apply_apply]
      rw [hsub]
      exact hu₀ g₀'
    have hφ₁_inv : ∀ g₀ : G₀ A, φ₁.symm (K_ι₀ A g₀) ∈ (K_ι₀ A).range := fun g₀ => by
      have hu := hu₀ g₀
      rw [hu₀_v₀] at hu
      change act (φ₁.symm (K_ι₀ A g₀)) (Sum.inl (QuotientGroup.mk 1)) = Sum.inl (QuotientGroup.mk 1) at hu
      rw [bsAct_fix_hub_iff] at hu
      simpa using hu
    let θ₀ : G₀ A ≃* G₀ A :=
      restrictMulEquiv φ₁ (K_ι₀ A) (K_ι₀ A) (K_ι₀_inj A) (K_ι₀_inj A) hφ₁_maps hφ₁_inv
    rcases (G₀_complete A).2 θ₀ with ⟨c₀, hc₀⟩
    let φ₂ : K A ≃* K A := φ₁.trans (conjAut (K_ι₀ A c₀)⁻¹)
    have hφ₂₀ : ∀ g₀ : G₀ A, φ₂ (K_ι₀ A g₀) = K_ι₀ A g₀ := fun g₀ => by
      have hθ := restrictMulEquiv_apply φ₁ (K_ι₀ A) (K_ι₀ A) (K_ι₀_inj A) (K_ι₀_inj A)
        hφ₁_maps hφ₁_inv g₀
      change (K_ι₀ A c₀)⁻¹ * φ₁ (K_ι₀ A g₀) * ((K_ι₀ A c₀)⁻¹)⁻¹ = K_ι₀ A g₀
      rw [← hθ, hc₀ g₀]
      simp only [inv_inv, map_mul, map_inv]
      group
    have hφ₂₀_symm : ∀ g₀ : G₀ A, φ₂.symm (K_ι₀ A g₀) = K_ι₀ A g₀ := fun g₀ => by
      apply φ₂.injective
      rw [MulEquiv.apply_symm_apply, hφ₂₀]
    have hφ₂_id : φ₂.toMonoidHom = MonoidHom.id (K A) := by
      apply StarGroup.hom_ext
      · exact hφ₂₀
      · intro i g₁
        have hmap := fix_G₀_maps_G₁ A φ₂ hφ₂₀ i
        have hmap_symm := fix_G₀_maps_G₁ A φ₂.symm hφ₂₀_symm i
        let θ₁ : G₁ A ≃* G₁ A :=
          restrictMulEquiv φ₂ (K_ι₁ A i) (K_ι₁ A i) (K_ι₁_inj A i) (K_ι₁_inj A i) hmap hmap_symm
        rcases perm_aut_inner θ₁ with ⟨a₁, ha₁⟩
        have hcent_β : ∀ h : H A i, β A i h = a₁ * β A i h * a₁⁻¹ := by
          intro h
          apply K_ι₁_inj A i
          have h1 := restrictMulEquiv_apply φ₂ (K_ι₁ A i) (K_ι₁ A i) (K_ι₁_inj A i) (K_ι₁_inj A i)
            hmap hmap_symm (β A i h)
          have h2 : φ₂ (K_ι₁ A i (β A i h)) = K_ι₁ A i (β A i h) := by
            rw [← K_ι₀_comp_α, hφ₂₀, K_ι₀_comp_α]
          have h3 := h2.symm.trans h1.symm
          rw [ha₁ (β A i h)] at h3
          exact h3
        have hnorm : ∀ h : H A i, ∃ h' : H A i, β A i h = a₁ * β A i h' * a₁⁻¹ :=
          fun h => ⟨h, hcent_β h⟩
        rcases strong_self_norm_G₁ A i a₁ hnorm with ⟨h₀, rfl⟩
        have hh₀_cent : ∀ h : H A i, h₀ * h = h * h₀ := fun h => by
          apply β_injective A i
          have hc := hcent_β h
          have hc' := congrArg (fun z => z * β A i h₀) hc
          simp only [← map_mul, ← map_inv, mul_assoc, inv_mul_cancel, mul_one] at hc'
          exact hc'.symm
        have hh₀_one : h₀ = 1 := H_center_trivial A i h₀ hh₀_cent
        have hθ₁ := restrictMulEquiv_apply φ₂ (K_ι₁ A i) (K_ι₁ A i) (K_ι₁_inj A i) (K_ι₁_inj A i)
          hmap hmap_symm g₁
        change φ₂ (K_ι₁ A i g₁) = K_ι₁ A i g₁
        rw [← hθ₁, ha₁ g₁, hh₀_one, map_one]
        simp
    refine ⟨k * K_ι₀ A c₀, fun x => ?_⟩
    have hx := congrArg (fun f : K A →* K A => f x) hφ₂_id
    dsimp only [φ₂, φ₁, conjAut, MulEquiv.coe_toMonoidHom, MulEquiv.trans_apply,
      MulEquiv.coe_mk, Equiv.coe_fn_mk, MonoidHom.id_apply] at hx
    simp only [inv_inv] at hx
    have hx' := congrArg (fun z => (k * K_ι₀ A c₀) * z * (k * K_ι₀ A c₀)⁻¹) hx
    simpa [mul_assoc] using hx'

theorem K_complete (A : Type) [Nonempty A] : IsComplete (K A) :=
  ⟨K_center_trivial A, K_aut_inner A⟩

end

end Section8_CompleteStar

namespace Section9_TwistedExtension

open Section7_Components Section8_CompleteStar

section

def χ (A : Type) [CommGroup A] (i : A) : H A i →* A where
  toFun h := i ^ h.1.k
  map_one' := by simp
  map_mul' u v := by simp [H0.mul_k, zpow_add]

noncomputable def αT (A : Type) [CommGroup A] (i : A) : (A × H A i) →* (A × G₀ A) where
  toFun p := (p.1, α A i p.2)
  map_one' := by simp [map_one]
  map_mul' p q := by simp [map_mul]

theorem αT_injective (A : Type) [CommGroup A] (i : A) : Function.Injective (αT A i) := by
  rintro ⟨a₁, h₁⟩ ⟨a₂, h₂⟩ heq
  rcases Prod.mk.inj heq with ⟨ha, hh⟩
  exact Prod.ext ha (α_injective A i hh)

noncomputable def βT (A : Type) [CommGroup A] (i : A) : (A × H A i) →* (A × G₁ A) where
  toFun p := (p.1 * χ A i p.2, β A i p.2)
  map_one' := by simp [map_one]
  map_mul' p q := by
    apply Prod.ext
    · change (p.1 * q.1) * χ A i (p.2 * q.2) = (p.1 * χ A i p.2) * (q.1 * χ A i q.2)
      rw [map_mul]
      ac_rfl
    · change β A i (p.2 * q.2) = β A i p.2 * β A i q.2
      exact map_mul (β A i) p.2 q.2

theorem βT_injective (A : Type) [CommGroup A] (i : A) : Function.Injective (βT A i) := by
  rintro ⟨a₁, h₁⟩ ⟨a₂, h₂⟩ heq
  rcases Prod.mk.inj heq with ⟨ha, hh⟩
  have hh' : h₁ = h₂ := β_injective A i hh
  subst hh'
  exact Prod.ext (mul_right_cancel ha) rfl

abbrev TwistedG (A : Type) [CommGroup A] : Type :=
  StarGroup (A × G₀ A) (fun _ : A => A × G₁ A) (fun i => A × H A i) (αT A) (βT A)

noncomputable def ιA (A : Type) [CommGroup A] : A →* TwistedG A where
  toFun a := StarGroup.ι₀ (a, 1)
  map_one' := by change StarGroup.ι₀ (1 : A × G₀ A) = 1; exact map_one _
  map_mul' a b := by
    have h : ((a * b, 1) : A × G₀ A) = (a, 1) * (b, 1) := by simp
    rw [h, map_mul]

theorem ιA_eq_ι₁ (A : Type) [CommGroup A] (i a : A) :
    ιA A a = @StarGroup.ι₁ A (A × G₀ A) (fun _ : A => A × G₁ A)
      (fun j => A × H A j) _ _ _ (αT A) (βT A) i (a, 1) := by
  have h := @StarGroup.ι₀_comp_α A (A × G₀ A) (fun _ : A => A × G₁ A)
    (fun j => A × H A j) _ _ _ (αT A) (βT A) i (a, 1)
  simpa [ιA, αT, βT] using h

theorem ιA_injective (A : Type) [CommGroup A] : Function.Injective (ιA A) := by
  intro a b hab
  have h := NormalWord.ι₀_injective (αT_injective A) (βT_injective A) hab
  exact congrArg Prod.fst h

theorem ιA_central (A : Type) [CommGroup A] (a : A) (x : TwistedG A) :
    ιA A a * x = x * ιA A a := by
  refine StarGroup.induction (P := fun z => ιA A a * z = z * ιA A a) ?_ ?_ ?_ ?_ x
  · simp
  · rintro ⟨b, g₀⟩
    change StarGroup.ι₀ (a, 1) * StarGroup.ι₀ (b, g₀) =
      StarGroup.ι₀ (b, g₀) * StarGroup.ι₀ (a, 1)
    rw [← map_mul, ← map_mul]
    congr 1
    exact Prod.ext (mul_comm a b) (by simp)
  · intro i ⟨b, g₁⟩
    rw [ιA_eq_ι₁ A i a, ← map_mul, ← map_mul]
    congr 1
    exact Prod.ext (mul_comm a b) (by simp)
  · intro u v hu hv
    calc ιA A a * (u * v) = (ιA A a * u) * v := (mul_assoc _ _ _).symm
      _ = (u * ιA A a) * v := by rw [hu]
      _ = u * (ιA A a * v) := mul_assoc _ _ _
      _ = u * (v * ιA A a) := by rw [hv]
      _ = (u * v) * ιA A a := (mul_assoc _ _ _).symm

noncomputable def π (A : Type) [CommGroup A] : TwistedG A →* K A :=
  StarGroup.lift
    ((K_ι₀ A).comp (MonoidHom.snd A (G₀ A)))
    (fun i => (K_ι₁ A i).comp (MonoidHom.snd A (G₁ A)))
    (fun i p => by simp [αT, βT, K_ι₀_comp_α])

theorem π_ι₀ (A : Type) [CommGroup A] (p : A × G₀ A) :
    π A (StarGroup.ι₀ p) = K_ι₀ A p.2 :=
  StarGroup.lift_ι₀ _ _ _ p

theorem π_ι₁ (A : Type) [CommGroup A] (i : A) (p : A × G₁ A) :
    π A (@StarGroup.ι₁ A (A × G₀ A) (fun _ : A => A × G₁ A)
      (fun j => A × H A j) _ _ _ (αT A) (βT A) i p) = K_ι₁ A i p.2 := by
  unfold π
  exact @StarGroup.lift_ι₁ A (A × G₀ A) (fun _ : A => A × G₁ A)
    (fun j => A × H A j) _ _ _ (αT A) (βT A) (K A) _
    ((K_ι₀ A).comp (MonoidHom.snd A (G₀ A)))
    (fun j => (K_ι₁ A j).comp (MonoidHom.snd A (G₁ A))) _ i p

theorem π_surjective (A : Type) [CommGroup A] : Function.Surjective (π A) := by
  intro k
  refine StarGroup.induction (P := fun y : K A => ∃ z : TwistedG A, π A z = y) ?_ ?_ ?_ ?_ k
  · exact ⟨1, map_one _⟩
  · intro g₀; exact ⟨StarGroup.ι₀ (1, g₀), by simp [π_ι₀]⟩
  · intro i g₁
    exact ⟨@StarGroup.ι₁ A (A × G₀ A) (fun _ : A => A × G₁ A)
      (fun j => A × H A j) _ _ _ (αT A) (βT A) i (1, g₁), by simp [π_ι₁]⟩
  · rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨x * y, map_mul _ _ _⟩

private noncomputable def twCosetData (A : Type) [CommGroup A] :
    StarCosetData (A × G₀ A) (fun _ : A => A × G₁ A) (fun i => A × H A i) (αT A) (βT A) :=
  let d := defaultCosetData (α A) (β A) (α_injective A) (β_injective A)
  { rep₀ := fun i p => (1, d.rep₀ i p.2)
    hid₀ := fun i p => (p.1, d.hid₀ i p.2)
    spec₀ := fun i p => Prod.ext (one_mul p.1).symm (d.spec₀ i p.2)
    rep₀_one := fun i p =>
      ⟨fun h => ⟨(p.1, d.hid₀ i p.2), Prod.ext rfl (by
          have hs := d.spec₀ i p.2
          rw [show d.rep₀ i p.2 = 1 from congrArg Prod.snd h, one_mul] at hs
          exact hs.symm)⟩,
       fun ⟨⟨_, h⟩, hh⟩ => Prod.ext rfl ((d.rep₀_one i p.2).mpr ⟨h, congrArg Prod.snd hh⟩)⟩
    rep₀_mul_hid := fun i p q => Prod.ext rfl (d.rep₀_mul_hid i p.2 q.2)
    hid₀_mul_hid := fun i p q => Prod.ext rfl (d.hid₀_mul_hid i p.2 q.2)
    rep₁ := fun i p => (1, d.rep₁ i p.2)
    hid₁ := fun i p => (p.1 * (χ A i (d.hid₁ i p.2))⁻¹, d.hid₁ i p.2)
    spec₁ := fun i p => Prod.ext (by simp [βT]) (d.spec₁ i p.2)
    rep₁_one := fun i p =>
      ⟨fun h => ⟨(p.1 * (χ A i (d.hid₁ i p.2))⁻¹, d.hid₁ i p.2),
          Prod.ext (by simp [βT]) (by
            have hs := d.spec₁ i p.2
            rw [show d.rep₁ i p.2 = 1 from congrArg Prod.snd h, one_mul] at hs
            exact hs.symm)⟩,
       fun ⟨⟨_, h⟩, hh⟩ => Prod.ext rfl ((d.rep₁_one i p.2).mpr ⟨h, congrArg Prod.snd hh⟩)⟩
    rep₁_mul_hid := fun i p q => Prod.ext rfl (d.rep₁_mul_hid i p.2 q.2)
    hid₁_mul_hid := fun i p q => by
      apply Prod.ext
      · change (p.1 * (q.1 * χ A i q.2)) * (χ A i (d.hid₁ i (p.2 * β A i q.2)))⁻¹ =
          (p.1 * (χ A i (d.hid₁ i p.2))⁻¹) * q.1
        rw [d.hid₁_mul_hid i p.2 q.2, map_mul]
        calc (p.1 * (q.1 * χ A i q.2)) * (χ A i (d.hid₁ i p.2) * χ A i q.2)⁻¹
            = p.1 * q.1 * (χ A i q.2 * (χ A i q.2)⁻¹) * (χ A i (d.hid₁ i p.2))⁻¹ := by
                rw [mul_inv_rev]; ac_rfl
          _ = (p.1 * (χ A i (d.hid₁ i p.2))⁻¹) * q.1 := by
                rw [mul_inv_cancel, mul_one]; ac_rfl
      · exact d.hid₁_mul_hid i p.2 q.2 }

private def projTail {A : Type} :
    List (Σ _ : A, (A × G₀ A) × (A × G₁ A)) → List (Σ _ : A, G₀ A × G₁ A)
  | [] => []
  | ⟨i, q, r⟩ :: ts => ⟨i, q.2, r.2⟩ :: projTail ts

private theorem projTail_valid (A : Type) [CommGroup A] :
    ∀ t : List (Σ _ : A, (A × G₀ A) × (A × G₁ A)),
      ValidTail (twCosetData A) t →
      ValidTail (defaultCosetData (α A) (β A) (α_injective A) (β_injective A)) (projTail t)
  | [], _ => trivial
  | ⟨i, q, r⟩ :: ts, ht => by
    rcases ht with ⟨ht₀, ht₁, hne, hts, hadj⟩
    have hq1 : q.1 = 1 := (congrArg Prod.fst ht₀).symm
    have hr1 : r.1 = 1 := (congrArg Prod.fst ht₁).symm
    have hq2 : (defaultCosetData (α A) (β A) (α_injective A) (β_injective A)).rep₀ i q.2 = q.2 :=
      congrArg Prod.snd ht₀
    have hr2 : (defaultCosetData (α A) (β A) (α_injective A) (β_injective A)).rep₁ i r.2 = r.2 :=
      congrArg Prod.snd ht₁
    have hne2 : r.2 ≠ 1 := fun h => hne (Prod.ext hr1 h)
    refine ⟨hq2, hr2, hne2, projTail_valid A ts hts, ?_⟩
    cases ts with
    | nil => trivial
    | cons b bs =>
      rcases b with ⟨j, _, _⟩
      intro hij hq2_one
      exact hadj hij (Prod.ext hq1 hq2_one)

private theorem π_evalTail (A : Type) [CommGroup A]
    (t : List (Σ _ : A, (A × G₀ A) × (A × G₁ A))) :
    π A (NormalWord.evalTail t) = NormalWord.evalTail (projTail t) := by
  induction t with
  | nil => simp [NormalWord.evalTail, projTail, map_one]
  | cons a ts ih =>
    rcases a with ⟨i, q, r⟩
    simp only [NormalWord.evalTail, map_mul, π_ι₀, π_ι₁, projTail, ih]

theorem π_ker_eq_ιA_range (A : Type) [CommGroup A] : (π A).ker = (ιA A).range := by
  apply le_antisymm
  · intro x hx
    rw [MonoidHom.mem_ker] at hx
    let d := defaultCosetData (α A) (β A) (α_injective A) (β_injective A)
    let w := NormalWord.nf (twCosetData A) (αT_injective A) (βT_injective A) x
    let pw : NormalWord d := ⟨w.g₀.2, projTail w.tail, projTail_valid A w.tail w.valid⟩
    have hev : NormalWord.eval pw = NormalWord.eval (NormalWord.empty d) := by
      calc NormalWord.eval pw
          = NormalWord.evalTail (projTail w.tail) * K_ι₀ A w.g₀.2 := rfl
        _ = π A (NormalWord.evalTail w.tail * StarGroup.ι₀ w.g₀) := by
            rw [map_mul, π_evalTail, π_ι₀]
        _ = π A (NormalWord.eval w) := rfl
        _ = π A x := by rw [NormalWord.eval_nf]
        _ = 1 := hx
        _ = NormalWord.eval (NormalWord.empty d) := by simp [NormalWord.empty, NormalWord.eval, NormalWord.evalTail]
    have hpw := congrArg (NormalWord.nf d (α_injective A) (β_injective A)) hev
    rw [NormalWord.nf_eval, NormalWord.nf_eval] at hpw
    have hg0 : w.g₀.2 = 1 := congrArg NormalWord.g₀ hpw
    have htail_proj : projTail w.tail = [] := congrArg NormalWord.tail hpw
    have htail : w.tail = [] := by
      cases hwt : w.tail with
      | nil => rfl
      | cons hd tl =>
        rw [hwt] at htail_proj
        cases htail_proj
    have hx_eq : x = ιA A w.g₀.1 := by
      calc x = NormalWord.eval w := (NormalWord.eval_nf (twCosetData A) (αT_injective A) (βT_injective A) x).symm
        _ = NormalWord.evalTail w.tail * StarGroup.ι₀ w.g₀ := rfl
        _ = StarGroup.ι₀ w.g₀ := by rw [htail]; simp [NormalWord.evalTail]
        _ = ιA A w.g₀.1 := by rw [show w.g₀ = (w.g₀.1, 1) from Prod.ext rfl hg0]; rfl
    exact ⟨w.g₀.1, hx_eq.symm⟩
  · rintro _ ⟨a, rfl⟩
    rw [MonoidHom.mem_ker]
    change π A (ιA A a) = 1
    simp [ιA, π_ι₀]

theorem TwistedG_abelian_perfect (A : Type) [CommGroup A] :
    IsAbelianPerfect (TwistedG A) := by
  haveI : Nonempty A := ⟨1⟩
  intro C _ f
  have hf₀ : ∀ g₀ : G₀ A, f (StarGroup.ι₀ (1, g₀)) = 1 := by
    intro g₀
    let f0 : G₀ A →* C :=
      { toFun := fun x => f (StarGroup.ι₀ (1, x))
        map_one' := by change f (StarGroup.ι₀ (1 : A × G₀ A)) = 1; simp
        map_mul' := fun x y => by
          rw [← map_mul f, ← map_mul]
          congr 2
          exact Prod.ext (one_mul 1).symm rfl }
    exact G₀_abelian_perfect A C f0 g₀
  have hf₁ : ∀ (i : A) (g₁ : G₁ A),
      f (@StarGroup.ι₁ A (A × G₀ A) (fun _ : A => A × G₁ A)
        (fun j => A × H A j) _ _ _ (αT A) (βT A) i (1, g₁)) = 1 := by
    intro i g₁
    let fi : G₁ A →* C :=
      { toFun := fun x => f (@StarGroup.ι₁ A (A × G₀ A) (fun _ : A => A × G₁ A)
          (fun j => A × H A j) _ _ _ (αT A) (βT A) i (1, x))
        map_one' := by
          change f (@StarGroup.ι₁ A (A × G₀ A) (fun _ : A => A × G₁ A)
            (fun j => A × H A j) _ _ _ (αT A) (βT A) i (1 : A × G₁ A)) = 1
          simp
        map_mul' := fun x y => by
          rw [← map_mul f, ← map_mul]
          congr 2
          exact Prod.ext (one_mul 1).symm rfl }
    exact G₁_abelian_perfect A C fi g₁
  have hfA : ∀ a : A, f (ιA A a) = 1 := by
    intro a
    let h_a : H A a := (⟨0, 1, 1⟩, 1, 1, 1)
    have hrel := @StarGroup.ι₀_comp_α A (A × G₀ A) (fun _ : A => A × G₁ A)
      (fun j => A × H A j) _ _ _ (αT A) (βT A) a (1, h_a)
    have hα : αT A a (1, h_a) = (1, α A a h_a) := rfl
    have hβ : βT A a (1, h_a) = (a, β A a h_a) := by
      apply Prod.ext
      · change 1 * χ A a h_a = a
        simp [χ, h_a]
      · rfl
    have hsplit : ((a, β A a h_a) : A × G₁ A) = (a, 1) * (1, β A a h_a) := by simp
    rw [hα, hβ, hsplit, map_mul, ← ιA_eq_ι₁] at hrel
    have hfrel := congrArg f hrel
    rw [map_mul, hf₀ (α A a h_a), hf₁ a (β A a h_a), mul_one] at hfrel
    exact hfrel.symm
  intro x
  refine StarGroup.induction (P := fun z => f z = 1) ?_ ?_ ?_ ?_ x
  · exact map_one f
  · rintro ⟨a, g₀⟩
    have hs : ((a, g₀) : A × G₀ A) = (a, 1) * (1, g₀) := by simp
    rw [hs, map_mul, map_mul]
    change f (ιA A a) * f (StarGroup.ι₀ (1, g₀)) = 1
    rw [hfA a, hf₀ g₀, mul_one]
  · intro i ⟨a, g₁⟩
    have hs : ((a, g₁) : A × G₁ A) = (a, 1) * (1, g₁) := by simp
    rw [hs, map_mul, map_mul, ← ιA_eq_ι₁, hfA a, hf₁ i g₁, mul_one]
  · intro u v hu hv
    rw [map_mul, hu, hv, mul_one]

theorem TwistedG_solution (A : Type) [CommGroup A] :
    (∀ φ : TwistedG A ≃* TwistedG A, ∃ g : TwistedG A, ∀ x : TwistedG A, φ x = g * x * g⁻¹) ∧
    Nonempty (Subgroup.center (TwistedG A) ≃* A) := by
  haveI : Nonempty A := ⟨1⟩
  exact central_extension_rigidity (ιA A) (ιA_injective A) (ιA_central A)
    (π A) (π_surjective A) (π_ker_eq_ιA_range A) (TwistedG_abelian_perfect A) (K_complete A)

end

end Section9_TwistedExtension

end OMA373000

/-- Every abelian group is the center of a group without outer automorphisms. -/
theorem OMA.solution : type_of% @OMA.S_mo_373000.main := by
  intro A _
  exact ⟨OMA373000.Section9_TwistedExtension.TwistedG A, inferInstance,
    OMA373000.Section9_TwistedExtension.TwistedG_solution A⟩

