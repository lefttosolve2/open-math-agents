import OMAStatements.S_mo_49333

namespace OMA.X_mo_49333

open TensorProduct

abbrev G := ZMod 3
variable {k : Type} [Field k] [CharZero k]

def H (k : Type) := G → k

noncomputable instance : Ring (H k) := Pi.ring
noncomputable instance : Algebra k (H k) := Pi.algebra G (fun _ => k)
instance : Module.Free k (H k) := inferInstanceAs (Module.Free k (G → k))
instance : Module.Finite k (H k) := inferInstanceAs (Module.Finite k (G → k))

theorem frH : Module.finrank k (H k) = 3 := by
  change Module.finrank k (G → k) = 3
  simp

noncomputable def e (a : G) : (H k) := Pi.single a 1

theorem e_apply (a b : G) : (e (k := k) a) b = if b = a then 1 else 0 := by
  simp [e, Pi.single_apply]

noncomputable def ev1 (a : G) : (H k) →ₐ[k] k := Pi.evalAlgHom k (fun _ => k) a
noncomputable def ev2 (a b : G) : (H k) ⊗[k] (H k) →ₐ[k] k :=
  Algebra.TensorProduct.productMap (ev1 a) (ev1 b)
noncomputable def ev3 (a b c : G) : ((H k) ⊗[k] (H k)) ⊗[k] (H k) →ₐ[k] k :=
  Algebra.TensorProduct.productMap (ev2 a b) (ev1 c)
noncomputable def ev4 (a b c d : G) : (((H k) ⊗[k] (H k)) ⊗[k] (H k)) ⊗[k] (H k) →ₐ[k] k :=
  Algebra.TensorProduct.productMap (ev3 a b c) (ev1 d)

theorem ev1_apply (a : G) (u : (H k)) : ev1 a u = u a := rfl
theorem ev2_tmul (a b : G) (u v : (H k)) : ev2 a b (u ⊗ₜ v) = u a * v b := by
  simp [ev2, Algebra.TensorProduct.productMap_apply_tmul, ev1_apply]
theorem ev3_tmul (a b c : G) (z : (H k) ⊗[k] (H k)) (w : (H k)) : ev3 a b c (z ⊗ₜ w) = ev2 a b z * w c := by
  simp [ev3, Algebra.TensorProduct.productMap_apply_tmul, ev1_apply]
theorem ev4_tmul (a b c d : G) (z : ((H k) ⊗[k] (H k)) ⊗[k] (H k)) (w : (H k)) :
    ev4 a b c d (z ⊗ₜ w) = ev3 a b c z * w d := by
  simp [ev4, Algebra.TensorProduct.productMap_apply_tmul, ev1_apply]

theorem fr2 : Module.finrank k ((H k) ⊗[k] (H k)) = Module.finrank k (G × G → k) := by
  rw [Module.finrank_tensorProduct, frH, Module.finrank_fintype_fun_eq_card]
  simp [Fintype.card_prod]

theorem fr3 : Module.finrank k (((H k) ⊗[k] (H k)) ⊗[k] (H k)) = Module.finrank k ((G × G) × G → k) := by
  rw [Module.finrank_tensorProduct, fr2, frH, Module.finrank_fintype_fun_eq_card,
    Module.finrank_fintype_fun_eq_card]
  simp [Fintype.card_prod]

theorem fr4 : Module.finrank k ((((H k) ⊗[k] (H k)) ⊗[k] (H k)) ⊗[k] (H k)) =
    Module.finrank k (((G × G) × G) × G → k) := by
  rw [Module.finrank_tensorProduct, fr3, frH, Module.finrank_fintype_fun_eq_card,
    Module.finrank_fintype_fun_eq_card]
  simp [Fintype.card_prod]

noncomputable def Ev2 : (H k) ⊗[k] (H k) →ₗ[k] (G × G → k) :=
  LinearMap.pi (fun x => (ev2 (k := k) x.1 x.2).toLinearMap)
noncomputable def Ev3 : ((H k) ⊗[k] (H k)) ⊗[k] (H k) →ₗ[k] ((G × G) × G → k) :=
  LinearMap.pi (fun x => (ev3 (k := k) x.1.1 x.1.2 x.2).toLinearMap)
noncomputable def Ev4 : (((H k) ⊗[k] (H k)) ⊗[k] (H k)) ⊗[k] (H k) →ₗ[k] (((G × G) × G) × G → k) :=
  LinearMap.pi (fun x => (ev4 (k := k) x.1.1.1 x.1.1.2 x.1.2 x.2).toLinearMap)

theorem Ev2_surj : Function.Surjective (Ev2 (k := k)) := by
  intro φ
  refine ⟨∑ x : G × G, φ x • (e (k := k) x.1 ⊗ₜ e (k := k) x.2), ?_⟩
  funext y
  simp [Ev2, map_sum, ev2_tmul, e_apply, Fintype.sum_prod_type, ite_mul, mul_ite]

theorem Ev3_surj : Function.Surjective (Ev3 (k := k)) := by
  intro φ
  refine ⟨∑ x : (G × G) × G, φ x • ((e (k := k) x.1.1 ⊗ₜ e (k := k) x.1.2) ⊗ₜ e (k := k) x.2), ?_⟩
  funext y
  simp [Ev3, map_sum, ev3_tmul, ev2_tmul, e_apply, Fintype.sum_prod_type, ite_mul, mul_ite]

theorem Ev4_surj : Function.Surjective (Ev4 (k := k)) := by
  intro φ
  refine ⟨∑ x : ((G × G) × G) × G, φ x • (((e (k := k) x.1.1.1 ⊗ₜ e (k := k) x.1.1.2) ⊗ₜ e (k := k) x.1.2) ⊗ₜ e (k := k) x.2), ?_⟩
  funext y
  simp [Ev4, map_sum, ev4_tmul, ev3_tmul, ev2_tmul, e_apply, Fintype.sum_prod_type, ite_mul,
    mul_ite]

theorem ext2 {z w : (H k) ⊗[k] (H k)} (h : ∀ a b, ev2 a b z = ev2 a b w) : z = w :=
  ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := Ev2 (k := k)) fr2).mpr Ev2_surj)
    (funext fun x => h x.1 x.2)

theorem ext3 {z w : ((H k) ⊗[k] (H k)) ⊗[k] (H k)} (h : ∀ a b c, ev3 a b c z = ev3 a b c w) : z = w :=
  ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := Ev3 (k := k)) fr3).mpr Ev3_surj)
    (funext fun x => h x.1.1 x.1.2 x.2)

set_option maxHeartbeats 4000000 in
theorem ext4 {z w : (((H k) ⊗[k] (H k)) ⊗[k] (H k)) ⊗[k] (H k)}
    (h : ∀ a b c d, ev4 a b c d z = ev4 a b c d w) : z = w :=
  ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := Ev4 (k := k)) fr4).mpr Ev4_surj)
    (funext fun x => h x.1.1.1 x.1.1.2 x.1.2 x.2)


theorem H_add (f g : (H k)) (x : G) : (f + g) x = f x + g x := rfl
theorem H_mul (f g : (H k)) (x : G) : (f * g) x = f x * g x := rfl
theorem H_smul (r : k) (f : (H k)) (x : G) : (r • f) x = r * f x := rfl
theorem H_one (x : G) : (1 : (H k)) x = 1 := rfl
theorem H_zero (x : G) : (0 : (H k)) x = 0 := rfl

noncomputable def DeltaL : (H k) →ₗ[k] (H k) ⊗[k] (H k) where
  toFun f := ∑ x : G × G, f (x.1 + x.2) • (e x.1 ⊗ₜ e x.2)
  map_add' f g := by simp [H_add, add_smul, Finset.sum_add_distrib]
  map_smul' r f := by simp [H_smul, Finset.smul_sum, smul_smul]

theorem evD (a b : G) (f : (H k)) : ev2 a b (DeltaL f) = f (a + b) := by
  simp [DeltaL, map_sum, ev2_tmul, e_apply, Fintype.sum_prod_type, mul_ite]

noncomputable def Delta : (H k) →ₐ[k] (H k) ⊗[k] (H k) :=
  AlgHom.ofLinearMap DeltaL
    (ext2 fun a b => by rw [evD, map_one, H_one])
    (fun f g => ext2 fun a b => by rw [evD, map_mul (ev2 a b), evD, evD, H_mul])

theorem evDelta (a b : G) (f : (H k)) : ev2 a b (Delta f) = f (a + b) := evD a b f

noncomputable def eps : (H k) →ₐ[k] k := ev1 0

def negH (f : (H k)) : (H k) := fun a => f (-a)

noncomputable def Sx : (H k) →ₐ[k] (H k)ᵐᵒᵖ where
  toFun f := MulOpposite.op (negH f)
  map_one' := rfl
  map_mul' f g := by
    rw [← MulOpposite.op_mul]
    congr 1
    exact funext fun a => mul_comm (f (-a)) (g (-a))
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

theorem Sx_apply (f : (H k)) (x : G) : (MulOpposite.unop (Sx f)) x = f (-x) := rfl

def kap (a b c : G) : ℤ :=
  if (a = 1 ∧ b = 2 ∧ c = 2) ∨ (a = 2 ∧ b = 1 ∧ c = 1) then 1
  else if (a = 1 ∧ b = 1 ∧ c = 2) ∨ (a = 2 ∧ b = 2 ∧ c = 1) then -1 else 0

noncomputable def T3 (φ : G → G → G → k) : ((H k) ⊗[k] (H k)) ⊗[k] (H k) :=
  ∑ x : (G × G) × G, φ x.1.1 x.1.2 x.2 • ((e x.1.1 ⊗ₜ e x.1.2) ⊗ₜ e x.2)

theorem evT3 (φ : G → G → G → k) (a b c : G) : ev3 a b c (T3 φ) = φ a b c := by
  simp [T3, map_sum, ev3_tmul, ev2_tmul, e_apply, Fintype.sum_prod_type, mul_ite]

noncomputable def Phi0 : (((H k) ⊗[k] (H k)) ⊗[k] (H k))ˣ where
  val := T3 (fun a b c => (2 : k) ^ kap a b c)
  inv := T3 (fun a b c => (2 : k) ^ (-kap a b c))
  val_inv := ext3 fun a b c => by
    rw [map_mul, evT3, evT3, map_one, zpow_neg, mul_inv_cancel₀ (zpow_ne_zero _ two_ne_zero)]
  inv_val := ext3 fun a b c => by
    rw [map_mul, evT3, evT3, map_one, zpow_neg, inv_mul_cancel₀ (zpow_ne_zero _ two_ne_zero)]

theorem ind2 {P : (H k) ⊗[k] (H k) → Prop} (h0 : P 0) (ha : ∀ x y, P x → P y → P (x + y))
    (ht : ∀ u v : (H k), P (u ⊗ₜ v)) (z : (H k) ⊗[k] (H k)) : P z :=
  TensorProduct.induction_on z h0 ht ha

theorem ind3 {P : ((H k) ⊗[k] (H k)) ⊗[k] (H k) → Prop} (h0 : P 0) (ha : ∀ x y, P x → P y → P (x + y))
    (ht : ∀ u v w : (H k), P ((u ⊗ₜ v) ⊗ₜ w)) (z : ((H k) ⊗[k] (H k)) ⊗[k] (H k)) : P z := by
  induction z using TensorProduct.induction_on with
  | zero => exact h0
  | add x y hx hy => exact ha x y hx hy
  | tmul p w =>
    induction p using TensorProduct.induction_on with
    | zero => rw [TensorProduct.zero_tmul]; exact h0
    | add p q hp hq => rw [TensorProduct.add_tmul]; exact ha _ _ hp hq
    | tmul u v => exact ht u v w


open OMA.S_mo_49333

theorem S1 (a b c : G) (u : (H k)) (w : (H k) ⊗[k] (H k)) :
    ev3 a b c ((Algebra.TensorProduct.assoc k k k (H k) (H k) (H k)).symm (u ⊗ₜ w)) = u a * ev2 b c w := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [TensorProduct.tmul_add, map_add, map_add, hx, hy, map_add, mul_add]
  | tmul v w => rw [Algebra.TensorProduct.assoc_symm_tmul, ev3_tmul, ev2_tmul, ev2_tmul]; ring

theorem S2 (a b c d : G) (p q : (H k) ⊗[k] (H k)) :
    ev4 a b c d ((Algebra.TensorProduct.assoc k k k ((H k) ⊗[k] (H k)) (H k) (H k)).symm (p ⊗ₜ q)) =
      ev2 a b p * ev2 c d q := by
  induction q using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [TensorProduct.tmul_add, map_add, map_add, hx, hy, map_add, mul_add]
  | tmul v w => rw [Algebra.TensorProduct.assoc_symm_tmul, ev4_tmul, ev3_tmul, ev2_tmul] <;> ring_nf <;> try simp

theorem L1 (a b c : G) (z : (H k) ⊗[k] (H k)) :
    ev3 a b c ((Algebra.TensorProduct.assoc k k k (H k) (H k) (H k)).symm
      (Algebra.TensorProduct.map (AlgHom.id k (H k)) Delta z)) = ev2 a (b + c) z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul u v => rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, S1, evDelta, ev2_tmul]

theorem L2 (a b c : G) (z : (H k) ⊗[k] (H k)) :
    ev3 a b c (Algebra.TensorProduct.map Delta (AlgHom.id k (H k)) z) = ev2 (a + b) c z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul u v => rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, ev3_tmul, evDelta, ev2_tmul]

theorem Lc1 (b : G) (z : (H k) ⊗[k] (H k)) :
    (Algebra.TensorProduct.lid k (H k) (Algebra.TensorProduct.map eps (AlgHom.id k (H k)) z)) b =
      ev2 0 b z := by
  induction z using TensorProduct.induction_on with
  | zero => simp; rfl
  | add x y hx hy => simp only [map_add, H_add, hx, hy]
  | tmul u v =>
    rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, Algebra.TensorProduct.lid_tmul, H_smul,
      ev2_tmul]; rfl

theorem Lc2 (a : G) (z : (H k) ⊗[k] (H k)) :
    (Algebra.TensorProduct.rid k k (H k) (Algebra.TensorProduct.map (AlgHom.id k (H k)) eps z)) a =
      ev2 a 0 z := by
  induction z using TensorProduct.induction_on with
  | zero => simp; rfl
  | add x y hx hy => simp only [map_add, H_add, hx, hy]
  | tmul u v =>
    rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, Algebra.TensorProduct.rid_tmul, H_smul,
      ev2_tmul, mul_comm]; rfl

theorem L3 (a c : G) (z : ((H k) ⊗[k] (H k)) ⊗[k] (H k)) : ev2 a c (idEpsId k (H k) eps z) = ev3 a 0 c z := by
  induction z using ind3 with
  | h0 => simp
  | ha x y hx hy => simp only [map_add, hx, hy]
  | ht u v w =>
    simp [idEpsId, ev2_tmul, ev3_tmul, eps, ev1_apply, H_smul] <;> ring_nf <;> try simp

theorem L4 (a b c d : G) (z : ((H k) ⊗[k] (H k)) ⊗[k] (H k)) : ev4 a b c d (oneTensor3 k (H k) z) = ev3 b c d z := by
  induction z using ind3 with
  | h0 => simp
  | ha x y hx hy => simp only [map_add, hx, hy]
  | ht u v w =>
    simp [oneTensor3, ev4_tmul, ev3_tmul, ev2_tmul, H_one]

theorem L5 (a b c d : G) (z : ((H k) ⊗[k] (H k)) ⊗[k] (H k)) :
    ev4 a b c d (idDeltaId k (H k) Delta z) = ev3 a (b + c) d z := by
  induction z using ind3 with
  | h0 => simp
  | ha x y hx hy => simp only [map_add, hx, hy]
  | ht u v w =>
    simp [idDeltaId, ev4_tmul, ev3_tmul, ev2_tmul, S1, evDelta]

theorem L6 (a b c d : G) (z : ((H k) ⊗[k] (H k)) ⊗[k] (H k)) : ev4 a b c d (tensorOne3 k (H k) z) = ev3 a b c z := by
  simp [tensorOne3, ev4_tmul, H_one]

theorem L7 (a b c d : G) (z : ((H k) ⊗[k] (H k)) ⊗[k] (H k)) :
    ev4 a b c d (idIdDelta k (H k) Delta z) = ev3 a b (c + d) z := by
  induction z using ind3 with
  | h0 => simp
  | ha x y hx hy => simp only [map_add, hx, hy]
  | ht u v w =>
    simp [idIdDelta, S2, ev3_tmul, ev2_tmul, evDelta]

theorem L8 (a b c d : G) (z : ((H k) ⊗[k] (H k)) ⊗[k] (H k)) :
    ev4 a b c d (deltaIdId k (H k) Delta z) = ev3 (a + b) c d z := by
  induction z using ind3 with
  | h0 => simp
  | ha x y hx hy => simp only [map_add, hx, hy]
  | ht u v w =>
    simp [deltaIdId, ev4_tmul, ev3_tmul, ev2_tmul, evDelta]

theorem L9 (a b : G) (z : (H k) ⊗[k] (H k)) :
    ev2 a b (Algebra.TensorProduct.comm k (H k) (H k) z) = ev2 b a z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul u v => rw [Algebra.TensorProduct.comm_tmul, ev2_tmul, ev2_tmul, mul_comm]

theorem P312 (a b c : G) (z : ((H k) ⊗[k] (H k)) ⊗[k] (H k)) : ev3 a b c (perm312 k (H k) z) = ev3 c a b z := by
  induction z using ind3 with
  | h0 => simp
  | ha x y hx hy => simp only [map_add, hx, hy]
  | ht u v w => simp [perm312, ev3_tmul, ev2_tmul] <;> ring_nf <;> try simp

theorem P132 (a b c : G) (z : ((H k) ⊗[k] (H k)) ⊗[k] (H k)) : ev3 a b c (perm132 k (H k) z) = ev3 a c b z := by
  induction z using ind3 with
  | h0 => simp
  | ha x y hx hy => simp only [map_add, hx, hy]
  | ht u v w => simp [perm132, ev3_tmul, ev2_tmul] <;> ring_nf <;> try simp

theorem P231 (a b c : G) (z : ((H k) ⊗[k] (H k)) ⊗[k] (H k)) : ev3 a b c (perm231 k (H k) z) = ev3 b c a z := by
  induction z using ind3 with
  | h0 => simp
  | ha x y hx hy => simp only [map_add, hx, hy]
  | ht u v w => simp [perm231, ev3_tmul, ev2_tmul] <;> ring_nf <;> try simp

theorem P213 (a b c : G) (z : ((H k) ⊗[k] (H k)) ⊗[k] (H k)) : ev3 a b c (perm213 k (H k) z) = ev3 b a c z := by
  induction z using ind3 with
  | h0 => simp
  | ha x y hx hy => simp only [map_add, hx, hy]
  | ht u v w => simp [perm213, ev3_tmul, ev2_tmul] <;> ring_nf <;> try simp


theorem La (x : G) (z : (H k) ⊗[k] (H k)) : (antipodeLeftMap k (H k) Sx 1 z) x = ev2 (-x) x z := by
  induction z using TensorProduct.induction_on with
  | zero => simp; rfl
  | add p q hp hq => simp only [map_add, H_add, hp, hq]
  | tmul u v => simp [antipodeLeftMap, H_mul, H_one, Sx_apply, ev2_tmul]

theorem Lb (x : G) (z : (H k) ⊗[k] (H k)) : (antipodeRightMap k (H k) Sx 1 z) x = ev2 x (-x) z := by
  induction z using TensorProduct.induction_on with
  | zero => simp; rfl
  | add p q hp hq => simp only [map_add, H_add, hp, hq]
  | tmul u v => simp [antipodeRightMap, H_mul, H_one, Sx_apply, ev2_tmul]

theorem Lp (x : G) (z : ((H k) ⊗[k] (H k)) ⊗[k] (H k)) :
    (antipodePhiMap k (H k) Sx 1 1 z) x = ev3 x (-x) x z := by
  induction z using ind3 with
  | h0 => simp; rfl
  | ha p q hp hq => simp only [map_add, H_add, hp, hq]
  | ht u v w =>
    have := Lb x (u ⊗ₜ v)
    simp [antipodePhiMap, H_mul, H_one, ev3_tmul, ev2_tmul] at this ⊢
    exact Or.inl this

theorem Lq (x : G) (z : ((H k) ⊗[k] (H k)) ⊗[k] (H k)) :
    (antipodePhiInvMap k (H k) Sx 1 1 z) x = ev3 (-x) x (-x) z := by
  induction z using ind3 with
  | h0 => simp; rfl
  | ha p q hp hq => simp only [map_add, H_add, hp, hq]
  | ht u v w =>
    have := La x (u ⊗ₜ v)
    simp [antipodePhiInvMap, H_mul, H_one, Sx_apply, ev3_tmul, ev2_tmul] at this ⊢
    exact Or.inl this

theorem k_counit : ∀ a c : G, kap a 0 c = 0 := by decide
theorem k_anti : ∀ x : G, kap x (-x) x = 0 := by decide
theorem k_anti' : ∀ x : G, kap (-x) x (-x) = 0 := by decide
theorem k_pent : ∀ a b c d : G,
    kap b c d + kap a (b + c) d + kap a b c = kap a b (c + d) + kap (a + b) c d := by decide
theorem k_hexL : ∀ a b c : G, kap c a b + -kap a c b + kap a b c = 0 := by decide
theorem k_hexR : ∀ a b c : G, -kap b c a + kap b a c + -kap a b c = 0 := by decide

theorem Phi_ex : ∃ P : (((H k) ⊗[k] (H k)) ⊗[k] (H k))ˣ,
    P.val = T3 (fun a b c => (2 : k) ^ kap a b c) ∧ P.inv = T3 (fun a b c => (2 : k) ^ (-kap a b c)) :=
  ⟨Phi0, rfl, rfl⟩
noncomputable def Phi : (((H k) ⊗[k] (H k)) ⊗[k] (H k))ˣ := Classical.choose (Phi_ex (k := k))
theorem Phi_val : (Phi.val : ((H k) ⊗[k] (H k)) ⊗[k] (H k)) = T3 (fun a b c => (2 : k) ^ kap a b c) :=
  (Classical.choose_spec (Phi_ex (k := k))).1
theorem Phi_inv : (Phi.inv : ((H k) ⊗[k] (H k)) ⊗[k] (H k)) = T3 (fun a b c => (2 : k) ^ (-kap a b c)) :=
  (Classical.choose_spec (Phi_ex (k := k))).2

theorem two_ne : (2 : k) ≠ 0 := two_ne_zero


theorem f_cl (h : (H k)) :
    (Algebra.TensorProduct.lid k (H k)) (Algebra.TensorProduct.map eps (AlgHom.id k (H k)) (Delta h)) = h :=
  funext fun b => (Lc1 b (Delta h)).trans (by rw [evDelta, zero_add])

theorem f_cr (h : (H k)) :
    (Algebra.TensorProduct.rid k k (H k)) (Algebra.TensorProduct.map (AlgHom.id k (H k)) eps (Delta h)) = h :=
  funext fun a => (Lc2 a (Delta h)).trans (by rw [evDelta, add_zero])

theorem f_qc (h : (H k)) :
    (Algebra.TensorProduct.assoc k k k (H k) (H k) (H k)).symm
        (Algebra.TensorProduct.map (AlgHom.id k (H k)) Delta (Delta h)) * Phi.val =
      Phi.val * Algebra.TensorProduct.map Delta (AlgHom.id k (H k)) (Delta h) := by
  exact ext3 fun a b c => by
    rw [map_mul, map_mul, L1, L2, evDelta, evDelta, add_assoc, mul_comm]

theorem f_pc : idEpsId k (H k) eps Phi.val = 1 := ext2 fun a c => by
  rw [L3, map_one, Phi_val, evT3, k_counit, zpow_zero]

theorem f_pent :
    oneTensor3 k (H k) Phi.val * idDeltaId k (H k) Delta Phi.val * tensorOne3 k (H k) Phi.val =
      idIdDelta k (H k) Delta Phi.val * deltaIdId k (H k) Delta Phi.val := ext4 fun a b c d => by
  rw [map_mul, map_mul, map_mul, L4, L5, L6, L7, L8, Phi_val, evT3, evT3, evT3, evT3, evT3,
    ← zpow_add₀ two_ne, ← zpow_add₀ two_ne, ← zpow_add₀ two_ne, k_pent]

theorem f_al (h : (H k)) : antipodeLeftMap k (H k) Sx 1 (Delta h) = eps h • (1 : (H k)) := funext fun x => by
  rw [La, evDelta, neg_add_cancel, H_smul, H_one, mul_one]; rfl

theorem f_ar (h : (H k)) : antipodeRightMap k (H k) Sx 1 (Delta h) = eps h • (1 : (H k)) := funext fun x => by
  rw [Lb, evDelta, add_neg_cancel, H_smul, H_one, mul_one]; rfl

theorem f_ap : antipodePhiMap k (H k) Sx 1 1 Phi.val = 1 := funext fun x => by
  rw [Lp, Phi_val, evT3, k_anti, zpow_zero, H_one]

theorem f_api : antipodePhiInvMap k (H k) Sx 1 1 Phi.inv = 1 := funext fun x => by
  rw [Lq, Phi_inv, evT3, k_anti', neg_zero, zpow_zero, H_one]

theorem u1 : ((1 : ((H k) ⊗[k] (H k))ˣ) : (H k) ⊗[k] (H k)) = 1 := Units.val_one

theorem f_qcc (h : (H k)) :
    Algebra.TensorProduct.comm k (H k) (H k) (Delta h) * (1 : ((H k) ⊗[k] (H k))ˣ).val =
      (1 : ((H k) ⊗[k] (H k))ˣ).val * Delta h := by
  rw [u1, mul_one, one_mul]
  exact ext2 fun a b => by rw [L9, evDelta, evDelta, add_comm]

theorem ev2_u1 (a b : G) : ev2 a b ((1 : ((H k) ⊗[k] (H k))ˣ) : (H k) ⊗[k] (H k)) = 1 := by
  rw [u1, map_one]

theorem E13 (a b c : G) (w : (H k) ⊗[k] (H k)) : ev3 a b c (embed13 k (H k) w) = ev2 a c w := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul u v => simp [embed13, ev3_tmul, ev2_tmul, H_one]

theorem E23 (a b c : G) (w : (H k) ⊗[k] (H k)) : ev3 a b c (embed23 k (H k) w) = ev2 b c w := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul u v => simp [embed23, ev3_tmul, ev2_tmul, H_one]

theorem E12 (a b c : G) (w : (H k) ⊗[k] (H k)) : ev3 a b c (embed12 k (H k) w) = ev2 a b w := by
  simp [embed12, ev3_tmul, H_one]

theorem f_hl :
    Algebra.TensorProduct.map Delta (AlgHom.id k (H k)) (1 : ((H k) ⊗[k] (H k))ˣ).val =
      perm312 k (H k) Phi.val * embed13 k (H k) (1 : ((H k) ⊗[k] (H k))ˣ).val * perm132 k (H k) Phi.inv *
        embed23 k (H k) (1 : ((H k) ⊗[k] (H k))ˣ).val * Phi.val := ext3 fun a b c => by
  rw [map_mul, map_mul, map_mul, map_mul, L2, E13, E23, P312, P132, ev2_u1, ev2_u1, ev2_u1,
    Phi_val, Phi_inv, evT3, evT3, evT3, mul_one, mul_one, ← zpow_add₀ two_ne,
    ← zpow_add₀ two_ne, k_hexL, zpow_zero]

theorem f_hr :
    (Algebra.TensorProduct.assoc k k k (H k) (H k) (H k)).symm
        (Algebra.TensorProduct.map (AlgHom.id k (H k)) Delta (1 : ((H k) ⊗[k] (H k))ˣ).val) =
      perm231 k (H k) Phi.inv * embed13 k (H k) (1 : ((H k) ⊗[k] (H k))ˣ).val * perm213 k (H k) Phi.val *
        embed12 k (H k) (1 : ((H k) ⊗[k] (H k))ˣ).val * Phi.inv := ext3 fun a b c => by
  rw [map_mul, map_mul, map_mul, map_mul, L1, E13, E12, P231, P213, ev2_u1, ev2_u1, ev2_u1,
    Phi_val, Phi_inv, evT3, evT3, evT3, mul_one, mul_one, ← zpow_add₀ two_ne,
    ← zpow_add₀ two_ne, k_hexR, zpow_zero]

theorem f_tri :
    Algebra.TensorProduct.comm k (H k) (H k) (1 : ((H k) ⊗[k] (H k))ˣ).val * (1 : ((H k) ⊗[k] (H k))ˣ).val = 1 := by
  rw [u1, map_one, mul_one]


set_option maxHeartbeats 1000000 in
noncomputable def Q : TriangularQuasiHopfAlgebra k (H k) where
  Δ := Delta
  ε := eps
  Φ := Phi
  S := Sx
  α := 1
  β := 1
  R := 1
  counit_left := f_cl
  counit_right := f_cr
  quasi_coassoc := f_qc
  phi_counit := f_pc
  pentagon := f_pent
  antipode_left := f_al
  antipode_right := f_ar
  antipode_phi := f_ap
  antipode_phi_inv := f_api
  quasi_cocomm := f_qcc
  hexagon_left := f_hl
  hexagon_right := f_hr
  triangular := f_tri

theorem Phi_ne : (Phi.val : ((H k) ⊗[k] (H k)) ⊗[k] (H k)) ≠ 1 := by
  intro h
  have := congrArg (ev3 1 1 2) h
  rw [map_one, Phi_val, evT3] at this
  have hk : kap 1 1 2 = -1 := by decide
  rw [hk, zpow_neg_one] at this
  have h2 : (2 : k) = 1 := inv_eq_one.mp this
  norm_num at h2

end OMA.X_mo_49333

open OMA.X_mo_49333 in
theorem OMA.solution : type_of% @OMA.S_mo_49333.main :=
  ⟨H ℚ, inferInstance, inferInstance, Q (k := ℚ), frH, Phi_ne, rfl⟩
