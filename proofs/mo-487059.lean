import OMAStatements.S_mo_487059

namespace OMA.P_mo_487059

open OMA.S_mo_487059

/-! ### Part 1: Isomorphism invariance of group fingerprints -/

private lemma isConj_map_iff {G H : Type*} [Group G] [Group H] (e : G ≃* H) (g h : G) :
    IsConj (e g) (e h) ↔ IsConj g h := by
  rw [isConj_iff, isConj_iff]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨e.symm c, ?_⟩
    apply e.injective
    simp only [map_mul, map_inv, MulEquiv.apply_symm_apply]
    exact hc
  · rintro ⟨c, hc⟩
    refine ⟨e c, ?_⟩
    rw [← map_mul, ← map_inv, ← map_mul, hc]

private theorem part1 {G H : Type} [Group G] [Fintype G] [Group H] [Fintype H]
    (he : Nonempty (G ≃* H)) :
    Fintype.card G = Fintype.card H ∧
    (isAbelian G ↔ isAbelian H) ∧
    orderFreq G = orderFreq H ∧
    conjClassSizeFreq G = conjClassSizeFreq H ∧
    squareCount G = squareCount H := by
  rcases he with ⟨e⟩
  refine ⟨Fintype.card_congr e.toEquiv, ?_, ?_, ?_, ?_⟩
  · constructor
    · intro hG a b
      have h := hG (e.symm a) (e.symm b)
      have h' := congrArg e h
      simpa [map_mul] using h'
    · intro hH a b
      exact e.injective (by simpa [map_mul] using hH (e a) (e b))
  · funext d
    unfold orderFreq
    classical
    refine Finset.card_bij (fun g _ => e g) ?_ ?_ ?_
    · intro g hg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
      rw [e.orderOf_eq, hg]
    · intro g₁ _ g₂ _ h
      exact e.injective h
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [e.symm.orderOf_eq, hy]
  · funext m
    unfold conjClassSizeFreq
    classical
    have hclass : ∀ g : G,
        (Finset.univ.filter (fun h : G => IsConj g h)).image e =
        Finset.univ.filter (fun h' : H => IsConj (e g) h') := by
      intro g
      ext y
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨h, hgh, rfl⟩
        exact (isConj_map_iff e g h).mpr hgh
      · intro hy
        refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
        exact (isConj_map_iff e g (e.symm y)).mp (by simpa using hy)
    refine Finset.card_bij (fun C _ => C.image e) ?_ ?_ ?_
    · intro C hC
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and] at hC ⊢
      rcases hC with ⟨⟨g, rfl⟩, hcard⟩
      refine ⟨⟨e g, (hclass g).symm⟩, ?_⟩
      rw [Finset.card_image_of_injective _ e.injective, hcard]
    · intro C₁ _ C₂ _ hEq
      ext x
      have hx := Finset.ext_iff.mp hEq (e x)
      simp only [Finset.mem_image, e.injective.eq_iff, exists_eq_right] at hx
      exact hx
    · intro D hD
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and] at hD
      rcases hD with ⟨⟨y, rfl⟩, hcard⟩
      let C := Finset.univ.filter (fun h : G => IsConj (e.symm y) h)
      have hCe : C.image e = Finset.univ.filter (fun h' : H => IsConj y h') := by
        simpa [C] using hclass (e.symm y)
      refine ⟨C, ?_, hCe⟩
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      refine ⟨⟨e.symm y, rfl⟩, ?_⟩
      rw [← Finset.card_image_of_injective C e.injective, hCe, hcard]
  · unfold squareCount
    classical
    refine Finset.card_bij (fun x _ => e x) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at hx ⊢
      rcases hx with ⟨g, rfl⟩
      exact ⟨e g, (map_mul e g g).symm⟩
    · intro x₁ _ x₂ _ h
      exact e.injective h
    · intro y hy
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at hy
      rcases hy with ⟨h, rfl⟩
      refine ⟨e.symm h * e.symm h, ?_, by simp [map_mul]⟩
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨e.symm h, rfl⟩

/-! ### Part 2a: Order 16 witnesses `Z₈ × Z₂` and `M₁₆ = Z₈ ⋊₅ Z₂` -/

private structure G16A where
  a : Fin 8
  b : Fin 2
  deriving DecidableEq

private instance : Fintype G16A :=
  Fintype.ofEquiv (Fin 8 × Fin 2)
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun x => (x.a, x.b)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

private def g16AMul (x y : G16A) : G16A :=
  ⟨⟨(x.a.1 + y.a.1) % 8, by omega⟩, ⟨(x.b.1 + y.b.1) % 2, by omega⟩⟩

private def g16AInv (x : G16A) : G16A :=
  ⟨⟨(8 - x.a.1) % 8, by omega⟩, x.b⟩

private instance : Group G16A where
  one := ⟨0, 0⟩
  mul := g16AMul
  inv := g16AInv
  mul_assoc x y z := by
    rcases x with ⟨⟨xa, hxa⟩, ⟨xb, hxb⟩⟩
    rcases y with ⟨⟨ya, hya⟩, ⟨yb, hyb⟩⟩
    rcases z with ⟨⟨za, hza⟩, ⟨zb, hzb⟩⟩
    change g16AMul (g16AMul _ _) _ = g16AMul _ (g16AMul _ _)
    simp only [g16AMul, G16A.mk.injEq, Fin.ext_iff]
    constructor <;> omega
  one_mul x := by
    rcases x with ⟨⟨xa, hxa⟩, ⟨xb, hxb⟩⟩
    change g16AMul ⟨0, 0⟩ _ = _
    simp only [g16AMul, G16A.mk.injEq, Fin.ext_iff]
    constructor <;> omega
  mul_one x := by
    rcases x with ⟨⟨xa, hxa⟩, ⟨xb, hxb⟩⟩
    change g16AMul _ ⟨0, 0⟩ = _
    simp only [g16AMul, G16A.mk.injEq, Fin.ext_iff]
    constructor <;> omega
  inv_mul_cancel x := by
    rcases x with ⟨⟨xa, hxa⟩, ⟨xb, hxb⟩⟩
    change g16AMul (g16AInv _) _ = ⟨0, 0⟩
    simp only [g16AMul, g16AInv, G16A.mk.injEq, Fin.ext_iff]
    constructor <;> omega

private structure M16 where
  a : Fin 8
  b : Fin 2
  deriving DecidableEq

private instance : Fintype M16 :=
  Fintype.ofEquiv (Fin 8 × Fin 2)
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun x => (x.a, x.b)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

private def m16Mul (x y : M16) : M16 :=
  ⟨⟨(x.a.1 + (if x.b.1 = 0 then 1 else 5) * y.a.1) % 8, by omega⟩,
   ⟨(x.b.1 + y.b.1) % 2, by omega⟩⟩

private def m16Inv (x : M16) : M16 :=
  ⟨⟨((if x.b.1 = 0 then 7 else 3) * x.a.1) % 8, by omega⟩, x.b⟩

private instance : Group M16 where
  one := ⟨0, 0⟩
  mul := m16Mul
  inv := m16Inv
  mul_assoc x y z := by
    rcases x with ⟨⟨xa, hxa⟩, ⟨xb, hxb⟩⟩
    rcases y with ⟨⟨ya, hya⟩, ⟨yb, hyb⟩⟩
    rcases z with ⟨⟨za, hza⟩, ⟨zb, hzb⟩⟩
    change m16Mul (m16Mul _ _) _ = m16Mul _ (m16Mul _ _)
    simp only [m16Mul, M16.mk.injEq, Fin.ext_iff]
    have hxb' : xb = 0 ∨ xb = 1 := by omega
    have hyb' : yb = 0 ∨ yb = 1 := by omega
    rcases hxb' with rfl | rfl <;> rcases hyb' with rfl | rfl <;> (simp only [Nat.reduceAdd, Nat.reduceMod, Nat.one_ne_zero, ↓reduceIte]; constructor <;> omega)
  one_mul x := by
    rcases x with ⟨⟨xa, hxa⟩, ⟨xb, hxb⟩⟩
    change m16Mul ⟨0, 0⟩ _ = _
    simp only [m16Mul, M16.mk.injEq, Fin.ext_iff, Fin.val_zero, ↓reduceIte]
    constructor <;> omega
  mul_one x := by
    rcases x with ⟨⟨xa, hxa⟩, ⟨xb, hxb⟩⟩
    change m16Mul _ ⟨0, 0⟩ = _
    simp only [m16Mul, M16.mk.injEq, Fin.ext_iff]
    have hxb' : xb = 0 ∨ xb = 1 := by omega
    rcases hxb' with rfl | rfl <;> constructor <;> omega
  inv_mul_cancel x := by
    rcases x with ⟨⟨xa, hxa⟩, ⟨xb, hxb⟩⟩
    change m16Mul (m16Inv _) _ = ⟨0, 0⟩
    simp only [m16Mul, m16Inv, M16.mk.injEq, Fin.ext_iff, Fin.val_zero]
    have hxb' : xb = 0 ∨ xb = 1 := by omega
    rcases hxb' with rfl | rfl <;> (simp only [Nat.one_ne_zero, ↓reduceIte]; constructor <;> first | trivial | omega)

private lemma orderOf_eq_of_pow_mem {G : Type*} [Group G] [DecidableEq G]
    (x : G) (n : ℕ) (hn : 0 < n) (hpow : x ^ n = 1)
    (hmin : ∀ m : Fin n, 0 < m.1 → x ^ m.1 ≠ 1) : orderOf x = n := by
  rw [orderOf_eq_iff hn]
  exact ⟨hpow, fun m hmn hm0 => hmin ⟨m, hmn⟩ hm0⟩

private def ord16 (a : Fin 8) (b : Fin 2) : ℕ :=
  if a.1 = 0 ∧ b.1 = 0 then 1
  else if a.1 % 4 = 0 then 2
  else if a.1 % 2 = 0 then 4
  else 8

private lemma G16A_orderOf (x : G16A) : orderOf x = ord16 x.a x.b :=
  orderOf_eq_of_pow_mem x (ord16 x.a x.b)
    (by revert x; decide) (by revert x; decide) (by revert x; decide)

private lemma M16_orderOf (x : M16) : orderOf x = ord16 x.a x.b :=
  orderOf_eq_of_pow_mem x (ord16 x.a x.b)
    (by revert x; decide) (by revert x; decide) (by revert x; decide)

private theorem part2a :
    ∃ (G₁ H₁ : Type) (_ : Group G₁) (_ : Fintype G₁) (_ : Group H₁) (_ : Fintype H₁),
      Fintype.card G₁ = 16 ∧ Fintype.card H₁ = 16 ∧
      orderFreq G₁ = orderFreq H₁ ∧ isAbelian G₁ ∧ ¬ isAbelian H₁ ∧
      IsEmpty (G₁ ≃* H₁) := by
  have hG16_ab : isAbelian G16A := fun x y => by
    rcases x with ⟨⟨xa, hxa⟩, ⟨xb, hxb⟩⟩
    rcases y with ⟨⟨ya, hya⟩, ⟨yb, hyb⟩⟩
    change g16AMul _ _ = g16AMul _ _
    simp only [g16AMul, G16A.mk.injEq, Fin.ext_iff]
    constructor <;> omega
  have hM16_not_ab : ¬ isAbelian M16 := fun hab =>
    absurd (hab ⟨1, 0⟩ ⟨0, 1⟩) (by decide)
  refine ⟨G16A, M16, inferInstance, inferInstance, inferInstance, inferInstance,
    by decide, by decide, ?_, hG16_ab, hM16_not_ab, ?_⟩
  · funext d
    unfold orderFreq
    classical
    refine Finset.card_bij (fun x _ => (⟨x.a, x.b⟩ : M16)) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rw [M16_orderOf, ← G16A_orderOf, hx]
    · intro x₁ _ x₂ _ h
      cases x₁; cases x₂; cases h; rfl
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      refine ⟨⟨y.a, y.b⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [G16A_orderOf, ← M16_orderOf, hy]
  · refine ⟨fun e => hM16_not_ab ((part1 ⟨e⟩).2.1.mp hG16_ab)⟩

/-! ### Part 2b: Order 27 witnesses `Z₃³` and `Heis(Z₃)` -/

private structure G27A where
  a : Fin 3
  b : Fin 3
  c : Fin 3
  deriving DecidableEq

private instance : Fintype G27A :=
  Fintype.ofEquiv (Fin 3 × Fin 3 × Fin 3)
    { toFun := fun p => ⟨p.1, p.2.1, p.2.2⟩
      invFun := fun x => (x.a, x.b, x.c)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

private def g27AMul (x y : G27A) : G27A :=
  ⟨⟨(x.a.1 + y.a.1) % 3, by omega⟩,
   ⟨(x.b.1 + y.b.1) % 3, by omega⟩,
   ⟨(x.c.1 + y.c.1) % 3, by omega⟩⟩

private def g27AInv (x : G27A) : G27A :=
  ⟨⟨(3 - x.a.1) % 3, by omega⟩,
   ⟨(3 - x.b.1) % 3, by omega⟩,
   ⟨(3 - x.c.1) % 3, by omega⟩⟩

private instance : Group G27A where
  one := ⟨0, 0, 0⟩
  mul := g27AMul
  inv := g27AInv
  mul_assoc x y z := by
    rcases x with ⟨⟨xa, hxa⟩, ⟨xb, hxb⟩, ⟨xc, hxc⟩⟩
    rcases y with ⟨⟨ya, hya⟩, ⟨yb, hyb⟩, ⟨yc, hyc⟩⟩
    rcases z with ⟨⟨za, hza⟩, ⟨zb, hzb⟩, ⟨zc, hzc⟩⟩
    change g27AMul (g27AMul _ _) _ = g27AMul _ (g27AMul _ _)
    simp only [g27AMul, G27A.mk.injEq, Fin.ext_iff]
    refine ⟨by omega, by omega, by omega⟩
  one_mul x := by
    rcases x with ⟨⟨xa, hxa⟩, ⟨xb, hxb⟩, ⟨xc, hxc⟩⟩
    change g27AMul ⟨0, 0, 0⟩ _ = _
    simp only [g27AMul, G27A.mk.injEq, Fin.ext_iff]
    refine ⟨by omega, by omega, by omega⟩
  mul_one x := by
    rcases x with ⟨⟨xa, hxa⟩, ⟨xb, hxb⟩, ⟨xc, hxc⟩⟩
    change g27AMul _ ⟨0, 0, 0⟩ = _
    simp only [g27AMul, G27A.mk.injEq, Fin.ext_iff]
    refine ⟨by omega, by omega, by omega⟩
  inv_mul_cancel x := by
    rcases x with ⟨⟨xa, hxa⟩, ⟨xb, hxb⟩, ⟨xc, hxc⟩⟩
    change g27AMul (g27AInv _) _ = ⟨0, 0, 0⟩
    simp only [g27AMul, g27AInv, G27A.mk.injEq, Fin.ext_iff]
    refine ⟨by omega, by omega, by omega⟩

private structure Heis3 where
  a : Fin 3
  b : Fin 3
  c : Fin 3
  deriving DecidableEq

private instance : Fintype Heis3 :=
  Fintype.ofEquiv (Fin 3 × Fin 3 × Fin 3)
    { toFun := fun p => ⟨p.1, p.2.1, p.2.2⟩
      invFun := fun x => (x.a, x.b, x.c)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

private def heis3Mul (x y : Heis3) : Heis3 :=
  ⟨⟨(x.a.1 + y.a.1) % 3, by omega⟩,
   ⟨(x.b.1 + y.b.1) % 3, by omega⟩,
   ⟨(x.c.1 + y.c.1 + x.a.1 * y.b.1) % 3, by omega⟩⟩

private def heis3Inv (x : Heis3) : Heis3 :=
  ⟨⟨(3 - x.a.1) % 3, by omega⟩,
   ⟨(3 - x.b.1) % 3, by omega⟩,
   ⟨(3 - x.c.1 + x.a.1 * x.b.1) % 3, by omega⟩⟩

private instance : Group Heis3 where
  one := ⟨0, 0, 0⟩
  mul := heis3Mul
  inv := heis3Inv
  mul_assoc x y z := by
    rcases x with ⟨⟨xa, hxa⟩, ⟨xb, hxb⟩, ⟨xc, hxc⟩⟩
    rcases y with ⟨⟨ya, hya⟩, ⟨yb, hyb⟩, ⟨yc, hyc⟩⟩
    rcases z with ⟨⟨za, hza⟩, ⟨zb, hzb⟩, ⟨zc, hzc⟩⟩
    change heis3Mul (heis3Mul _ _) _ = heis3Mul _ (heis3Mul _ _)
    simp only [heis3Mul, Heis3.mk.injEq, Fin.ext_iff]
    refine ⟨by omega, by omega, ?_⟩
    have hxa' : xa = 0 ∨ xa = 1 ∨ xa = 2 := by omega
    have hya' : ya = 0 ∨ ya = 1 ∨ ya = 2 := by omega
    have hyb' : yb = 0 ∨ yb = 1 ∨ yb = 2 := by omega
    have hzb' : zb = 0 ∨ zb = 1 ∨ zb = 2 := by omega
    rcases hxa' with rfl | rfl | rfl <;>
    rcases hya' with rfl | rfl | rfl <;>
    rcases hyb' with rfl | rfl | rfl <;>
    rcases hzb' with rfl | rfl | rfl <;> omega
  one_mul x := by
    rcases x with ⟨⟨xa, hxa⟩, ⟨xb, hxb⟩, ⟨xc, hxc⟩⟩
    change heis3Mul ⟨0, 0, 0⟩ _ = _
    simp only [heis3Mul, Heis3.mk.injEq, Fin.ext_iff]
    refine ⟨by omega, by omega, by omega⟩
  mul_one x := by
    rcases x with ⟨⟨xa, hxa⟩, ⟨xb, hxb⟩, ⟨xc, hxc⟩⟩
    change heis3Mul _ ⟨0, 0, 0⟩ = _
    simp only [heis3Mul, Heis3.mk.injEq, Fin.ext_iff]
    refine ⟨by omega, by omega, by omega⟩
  inv_mul_cancel x := by
    rcases x with ⟨⟨xa, hxa⟩, ⟨xb, hxb⟩, ⟨xc, hxc⟩⟩
    change heis3Mul (heis3Inv _) _ = ⟨0, 0, 0⟩
    simp only [heis3Mul, heis3Inv, Heis3.mk.injEq, Fin.ext_iff]
    refine ⟨by omega, by omega, ?_⟩
    have hxa' : xa = 0 ∨ xa = 1 ∨ xa = 2 := by omega
    have hxb' : xb = 0 ∨ xb = 1 ∨ xb = 2 := by omega
    rcases hxa' with rfl | rfl | rfl <;> rcases hxb' with rfl | rfl | rfl <;> omega

private lemma G27A_pow_three (x : G27A) : x ^ 3 = 1 := by
  revert x; decide

private lemma Heis3_pow_three (x : Heis3) : x ^ 3 = 1 := by
  revert x; decide

private lemma orderOf_eq_one_or_three {G : Type*} [Group G] [DecidableEq G]
    (x : G) (h3 : x ^ 3 = 1) : orderOf x = if x = 1 then 1 else 3 := by
  split_ifs with hx
  · subst hx; exact orderOf_one
  · rw [orderOf_eq_iff (by decide : 0 < 3)]
    refine ⟨h3, fun m hm3 hm0 => ?_⟩
    have hm : m = 1 ∨ m = 2 := by omega
    rcases hm with rfl | rfl
    · simpa using hx
    · intro h2
      have h1 : x = 1 := by
        calc x = x * 1 := (mul_one x).symm
          _ = x * x ^ 2 := by rw [h2]
          _ = x ^ 3 := (pow_succ' x 2).symm
          _ = 1 := h3
      exact hx h1

private theorem part2b :
    ∃ (G₂ H₂ : Type) (_ : Group G₂) (_ : Fintype G₂) (_ : Group H₂) (_ : Fintype H₂),
      Fintype.card G₂ = 27 ∧ Fintype.card H₂ = 27 ∧
      orderFreq G₂ = orderFreq H₂ ∧ isAbelian G₂ ∧ ¬ isAbelian H₂ ∧
      IsEmpty (G₂ ≃* H₂) := by
  have hG27_ab : isAbelian G27A := fun x y => by
    rcases x with ⟨⟨xa, hxa⟩, ⟨xb, hxb⟩, ⟨xc, hxc⟩⟩
    rcases y with ⟨⟨ya, hya⟩, ⟨yb, hyb⟩, ⟨yc, hyc⟩⟩
    change g27AMul _ _ = g27AMul _ _
    simp only [g27AMul, G27A.mk.injEq, Fin.ext_iff]
    refine ⟨by omega, by omega, by omega⟩
  have hHeis_not_ab : ¬ isAbelian Heis3 := fun hab =>
    absurd (hab ⟨1, 0, 0⟩ ⟨0, 1, 0⟩) (by decide)
  refine ⟨G27A, Heis3, inferInstance, inferInstance, inferInstance, inferInstance,
    by decide, by decide, ?_, hG27_ab, hHeis_not_ab, ?_⟩
  · funext d
    unfold orderFreq
    classical
    refine Finset.card_bij (fun x _ => (⟨x.a, x.b, x.c⟩ : Heis3)) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rw [orderOf_eq_one_or_three _ (Heis3_pow_three _)]
      rw [orderOf_eq_one_or_three _ (G27A_pow_three _)] at hx
      have h1 : (⟨x.a, x.b, x.c⟩ : Heis3) = 1 ↔ x = 1 := by
        cases x; constructor <;> intro h <;> cases h <;> rfl
      simpa [h1] using hx
    · intro x₁ _ x₂ _ h
      cases x₁; cases x₂; cases h; rfl
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      refine ⟨⟨y.a, y.b, y.c⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [orderOf_eq_one_or_three _ (G27A_pow_three _)]
      rw [orderOf_eq_one_or_three _ (Heis3_pow_three _)] at hy
      have h1 : (⟨y.a, y.b, y.c⟩ : G27A) = 1 ↔ y = 1 := by
        cases y; constructor <;> intro h <;> cases h <;> rfl
      simpa [h1] using hy
  · refine ⟨fun e => hHeis_not_ab ((part1 ⟨e⟩).2.1.mp hG27_ab)⟩

/-! ### Part 3: Order 16 witnesses `Z₄ ⋊ Z₄` and `Q₈ × Z₂` -/

private structure Semi44 where
  a : Fin 4
  b : Fin 4
  deriving DecidableEq

private instance : Fintype Semi44 :=
  Fintype.ofEquiv (Fin 4 × Fin 4)
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun x => (x.a, x.b)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

private def semi44Mul (x y : Semi44) : Semi44 :=
  ⟨⟨(x.a.1 + (if x.b.1 % 2 = 0 then 1 else 3) * y.a.1) % 4, by omega⟩,
   ⟨(x.b.1 + y.b.1) % 4, by omega⟩⟩

private def semi44Inv (x : Semi44) : Semi44 :=
  ⟨⟨((if x.b.1 % 2 = 0 then 3 else 1) * x.a.1) % 4, by omega⟩,
   ⟨(4 - x.b.1) % 4, by omega⟩⟩

private instance : Group Semi44 where
  one := ⟨0, 0⟩
  mul := semi44Mul
  inv := semi44Inv
  mul_assoc x y z := by
    rcases x with ⟨⟨xa, hxa⟩, ⟨xb, hxb⟩⟩
    rcases y with ⟨⟨ya, hya⟩, ⟨yb, hyb⟩⟩
    rcases z with ⟨⟨za, hza⟩, ⟨zb, hzb⟩⟩
    change semi44Mul (semi44Mul _ _) _ = semi44Mul _ (semi44Mul _ _)
    simp only [semi44Mul, Semi44.mk.injEq, Fin.ext_iff]
    have hxb' : xb = 0 ∨ xb = 1 ∨ xb = 2 ∨ xb = 3 := by omega
    have hyb' : yb = 0 ∨ yb = 1 ∨ yb = 2 ∨ yb = 3 := by omega
    rcases hxb' with rfl | rfl | rfl | rfl <;>
    rcases hyb' with rfl | rfl | rfl | rfl <;> (simp only [Nat.reduceAdd, Nat.reduceMod, Nat.one_ne_zero, ↓reduceIte]; constructor <;> omega)
  one_mul x := by
    rcases x with ⟨⟨xa, hxa⟩, ⟨xb, hxb⟩⟩
    change semi44Mul ⟨0, 0⟩ _ = _
    simp only [semi44Mul, Semi44.mk.injEq, Fin.ext_iff, Fin.val_zero, Nat.reduceMod, ↓reduceIte]
    constructor <;> omega
  mul_one x := by
    rcases x with ⟨⟨xa, hxa⟩, ⟨xb, hxb⟩⟩
    change semi44Mul _ ⟨0, 0⟩ = _
    simp only [semi44Mul, Semi44.mk.injEq, Fin.ext_iff]
    have hxb' : xb = 0 ∨ xb = 1 ∨ xb = 2 ∨ xb = 3 := by omega
    rcases hxb' with rfl | rfl | rfl | rfl <;> constructor <;> omega
  inv_mul_cancel x := by
    rcases x with ⟨⟨xa, hxa⟩, ⟨xb, hxb⟩⟩
    change semi44Mul (semi44Inv _) _ = ⟨0, 0⟩
    simp only [semi44Mul, semi44Inv, Semi44.mk.injEq, Fin.ext_iff, Fin.val_zero]
    have hxb' : xb = 0 ∨ xb = 1 ∨ xb = 2 ∨ xb = 3 := by omega
    rcases hxb' with rfl | rfl | rfl | rfl <;> (simp only [Nat.reduceSub, Nat.reduceMod, Nat.one_ne_zero, ↓reduceIte]; constructor <;> first | trivial | omega)

private structure Q8xZ2 where
  a : Fin 4
  b : Fin 2
  z : Fin 2
  deriving DecidableEq

private instance : Fintype Q8xZ2 :=
  Fintype.ofEquiv (Fin 4 × Fin 2 × Fin 2)
    { toFun := fun p => ⟨p.1, p.2.1, p.2.2⟩
      invFun := fun x => (x.a, x.b, x.z)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

private def q8xZ2Mul (x y : Q8xZ2) : Q8xZ2 :=
  ⟨⟨(x.a.1 + (if x.b.1 = 0 then 1 else 3) * y.a.1 +
      if x.b.1 = 1 ∧ y.b.1 = 1 then 2 else 0) % 4, by omega⟩,
   ⟨(x.b.1 + y.b.1) % 2, by omega⟩,
   ⟨(x.z.1 + y.z.1) % 2, by omega⟩⟩

private def q8xZ2Inv (x : Q8xZ2) : Q8xZ2 :=
  ⟨⟨(if x.b.1 = 0 then 3 * x.a.1 else x.a.1 + 2) % 4, by omega⟩,
   x.b, x.z⟩

private instance : Group Q8xZ2 where
  one := ⟨0, 0, 0⟩
  mul := q8xZ2Mul
  inv := q8xZ2Inv
  mul_assoc x y z := by
    rcases x with ⟨⟨xa, hxa⟩, ⟨xb, hxb⟩, ⟨xz, hxz⟩⟩
    rcases y with ⟨⟨ya, hya⟩, ⟨yb, hyb⟩, ⟨yz, hyz⟩⟩
    rcases z with ⟨⟨za, hza⟩, ⟨zb, hzb⟩, ⟨zz, hzz⟩⟩
    change q8xZ2Mul (q8xZ2Mul _ _) _ = q8xZ2Mul _ (q8xZ2Mul _ _)
    simp only [q8xZ2Mul, Q8xZ2.mk.injEq, Fin.ext_iff]
    have hxb' : xb = 0 ∨ xb = 1 := by omega
    have hyb' : yb = 0 ∨ yb = 1 := by omega
    have hzb' : zb = 0 ∨ zb = 1 := by omega
    rcases hxb' with rfl | rfl <;>
    rcases hyb' with rfl | rfl <;>
    rcases hzb' with rfl | rfl <;>
    (simp only [Nat.reduceAdd, Nat.reduceMod, Nat.zero_ne_one, Nat.one_ne_zero, and_self, and_false, false_and, ↓reduceIte]; refine ⟨by omega, by trivial, by omega⟩)
  one_mul x := by
    rcases x with ⟨⟨xa, hxa⟩, ⟨xb, hxb⟩, ⟨xz, hxz⟩⟩
    change q8xZ2Mul ⟨0, 0, 0⟩ _ = _
    simp only [q8xZ2Mul, Q8xZ2.mk.injEq, Fin.ext_iff, Fin.val_zero, Nat.zero_ne_one, false_and, ↓reduceIte]
    refine ⟨by omega, by omega, by omega⟩
  mul_one x := by
    rcases x with ⟨⟨xa, hxa⟩, ⟨xb, hxb⟩, ⟨xz, hxz⟩⟩
    change q8xZ2Mul _ ⟨0, 0, 0⟩ = _
    simp only [q8xZ2Mul, Q8xZ2.mk.injEq, Fin.ext_iff, Fin.val_zero, Nat.zero_ne_one, and_false, ↓reduceIte]
    have hxb' : xb = 0 ∨ xb = 1 := by omega
    rcases hxb' with rfl | rfl <;> (simp only [Nat.one_ne_zero, ↓reduceIte]; refine ⟨by omega, by trivial, by omega⟩)
  inv_mul_cancel x := by
    rcases x with ⟨⟨xa, hxa⟩, ⟨xb, hxb⟩, ⟨xz, hxz⟩⟩
    change q8xZ2Mul (q8xZ2Inv _) _ = ⟨0, 0, 0⟩
    simp only [q8xZ2Mul, q8xZ2Inv, Q8xZ2.mk.injEq, Fin.ext_iff, Fin.val_zero]
    have hxb' : xb = 0 ∨ xb = 1 := by omega
    rcases hxb' with rfl | rfl <;> (simp only [Nat.zero_ne_one, Nat.one_ne_zero, and_self, ↓reduceIte]; refine ⟨by omega, by trivial, by omega⟩)

private def phi16 : Semi44 ≃ Q8xZ2 where
  toFun x := ⟨x.a, ⟨x.b.1 % 2, by omega⟩, ⟨x.b.1 / 2, by omega⟩⟩
  invFun y := ⟨y.a, ⟨y.b.1 + 2 * y.z.1, by omega⟩⟩
  left_inv x := by
    rcases x with ⟨a, ⟨b, hb⟩⟩
    simp only [Semi44.mk.injEq, Fin.ext_iff, true_and]
    omega
  right_inv y := by
    rcases y with ⟨a, ⟨b, hb⟩, ⟨z, hz⟩⟩
    simp only [Q8xZ2.mk.injEq, Fin.ext_iff, true_and]
    constructor <;> first | trivial | omega

private def ordSemi (x : Semi44) : ℕ :=
  if x.a.1 = 0 ∧ x.b.1 = 0 then 1
  else if x.a.1 % 2 = 0 ∧ x.b.1 % 2 = 0 then 2
  else 4

private lemma Semi44_orderOf (x : Semi44) : orderOf x = ordSemi x :=
  orderOf_eq_of_pow_mem x (ordSemi x)
    (by revert x; decide) (by revert x; decide) (by revert x; decide)

private lemma Q8xZ2_orderOf (x : Semi44) : orderOf (phi16 x) = ordSemi x :=
  orderOf_eq_of_pow_mem (phi16 x) (ordSemi x)
    (by revert x; decide) (by revert x; decide) (by revert x; decide)

private lemma phi16_isConj_iff (x y : Semi44) :
    IsConj (phi16 x) (phi16 y) ↔ IsConj x y := by
  rw [isConj_iff, isConj_iff]
  revert x y
  decide

private lemma Semi44_squareCount : squareCount Semi44 = 3 := by
  unfold squareCount
  have hEq : (Finset.univ.image (fun g : Semi44 => g * g)) =
      ({⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩} : Finset Semi44) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    revert x
    decide
  have hcard : (Finset.univ.image (fun g : Semi44 => g * g)).card = 3 := by
    rw [hEq]; decide
  convert hcard

private lemma Q8xZ2_squareCount : squareCount Q8xZ2 = 2 := by
  unfold squareCount
  have hEq : (Finset.univ.image (fun g : Q8xZ2 => g * g)) =
      ({⟨0, 0, 0⟩, ⟨2, 0, 0⟩} : Finset Q8xZ2) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    revert x
    decide
  have hcard : (Finset.univ.image (fun g : Q8xZ2 => g * g)).card = 2 := by
    rw [hEq]; decide
  convert hcard

private theorem part3 :
    ∃ (G₃ H₃ : Type) (_ : Group G₃) (_ : Fintype G₃) (_ : Group H₃) (_ : Fintype H₃),
      Fintype.card G₃ = 16 ∧ Fintype.card H₃ = 16 ∧
      ¬ isAbelian G₃ ∧ ¬ isAbelian H₃ ∧
      orderFreq G₃ = orderFreq H₃ ∧
      conjClassSizeFreq G₃ = conjClassSizeFreq H₃ ∧
      squareCount G₃ ≠ squareCount H₃ ∧
      IsEmpty (G₃ ≃* H₃) := by
  have hsq : squareCount Semi44 ≠ squareCount Q8xZ2 := by
    rw [Semi44_squareCount, Q8xZ2_squareCount]
    decide
  refine ⟨Semi44, Q8xZ2, inferInstance, inferInstance, inferInstance, inferInstance,
    by decide, by decide, ?_, ?_, ?_, ?_, hsq, ?_⟩
  · intro hab
    exact absurd (hab ⟨1, 0⟩ ⟨0, 1⟩) (by decide)
  · intro hab
    exact absurd (hab ⟨1, 0, 0⟩ ⟨0, 1, 0⟩) (by decide)
  · funext d
    unfold orderFreq
    classical
    refine Finset.card_bij (fun x _ => phi16 x) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rw [Q8xZ2_orderOf, ← Semi44_orderOf, hx]
    · intro x₁ _ x₂ _ h
      exact phi16.injective h
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      refine ⟨phi16.symm y, ?_, phi16.apply_symm_apply y⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [Semi44_orderOf, ← Q8xZ2_orderOf, phi16.apply_symm_apply, hy]
  · funext m
    unfold conjClassSizeFreq
    classical
    have hclass : ∀ x : Semi44,
        (Finset.univ.filter (fun y : Semi44 => IsConj x y)).image phi16 =
        Finset.univ.filter (fun y' : Q8xZ2 => IsConj (phi16 x) y') := by
      intro x
      ext y'
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨y, hxy, rfl⟩
        exact (phi16_isConj_iff x y).mpr hxy
      · intro hy'
        refine ⟨phi16.symm y', ?_, phi16.apply_symm_apply y'⟩
        exact (phi16_isConj_iff x (phi16.symm y')).mp (by simpa using hy')
    refine Finset.card_bij (fun C _ => C.image phi16) ?_ ?_ ?_
    · intro C hC
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and] at hC ⊢
      rcases hC with ⟨⟨x, rfl⟩, hcard⟩
      refine ⟨⟨phi16 x, (hclass x).symm⟩, ?_⟩
      rw [Finset.card_image_of_injective _ phi16.injective, hcard]
    · intro C₁ _ C₂ _ hEq
      ext x
      have hx := Finset.ext_iff.mp hEq (phi16 x)
      simp only [Finset.mem_image, phi16.injective.eq_iff, exists_eq_right] at hx
      exact hx
    · intro D hD
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and] at hD
      rcases hD with ⟨⟨y, rfl⟩, hcard⟩
      let C := Finset.univ.filter (fun x : Semi44 => IsConj (phi16.symm y) x)
      have hCe : C.image phi16 = Finset.univ.filter (fun y' : Q8xZ2 => IsConj y y') := by
        simpa [C] using hclass (phi16.symm y)
      refine ⟨C, ?_, hCe⟩
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      refine ⟨⟨phi16.symm y, rfl⟩, ?_⟩
      rw [← Finset.card_image_of_injective C phi16.injective, hCe, hcard]
  · refine ⟨fun e => hsq (part1 ⟨e⟩).2.2.2.2⟩

/-! ### Part 4: Complete canonical Cayley-table fingerprint on `Fin k` -/

private def cayleyTable (k : ℕ) (g : Group (Fin k)) (σ : Equiv.Perm (Fin k)) : List ℕ :=
  k :: (List.finRange k).flatMap (fun i =>
    (List.finRange k).map (fun j => (σ (g.mul (σ.symm i) (σ.symm j))).1))

private lemma cayleyTable_eq_iff (k : ℕ) (g₁ g₂ : Group (Fin k))
    (σ₁ σ₂ : Equiv.Perm (Fin k)) :
    cayleyTable k g₁ σ₁ = cayleyTable k g₂ σ₂ ↔
      ∀ i j : Fin k, σ₁ (g₁.mul (σ₁.symm i) (σ₁.symm j)) =
        σ₂ (g₂.mul (σ₂.symm i) (σ₂.symm j)) := by
  constructor
  · intro h i j
    unfold cayleyTable at h
    have hflat : (List.finRange k).flatMap (fun i =>
        (List.finRange k).map (fun j => (σ₁ (g₁.mul (σ₁.symm i) (σ₁.symm j))).1)) =
      (List.finRange k).flatMap (fun i =>
        (List.finRange k).map (fun j => (σ₂ (g₂.mul (σ₂.symm i) (σ₂.symm j))).1)) :=
      (List.cons.inj h).2
    have hidx : i.1 * k + j.1 <
        ((List.finRange k).flatMap (fun i =>
          (List.finRange k).map (fun j => (σ₁ (g₁.mul (σ₁.symm i) (σ₁.symm j))).1))).length := by
      rw [List.length_flatMap]
      have hsum : ((List.finRange k).map (fun i =>
          ((List.finRange k).map (fun j => (σ₁ (g₁.mul (σ₁.symm i) (σ₁.symm j))).1)).length)).sum =
          k * k := by
        simp [List.length_finRange, List.map_const', List.sum_replicate]
      rw [hsum]
      calc i.1 * k + j.1 < i.1 * k + k := Nat.add_lt_add_left j.2 _
        _ = (i.1 + 1) * k := (Nat.succ_mul i.1 k).symm
        _ ≤ k * k := Nat.mul_le_mul_right k i.2
    have hget : ∀ (g : Group (Fin k)) (σ : Equiv.Perm (Fin k)) (hpos : i.1 * k + j.1 <
        ((List.finRange k).flatMap (fun i =>
          (List.finRange k).map (fun j => (σ (g.mul (σ.symm i) (σ.symm j))).1))).length),
        ((List.finRange k).flatMap (fun i =>
          (List.finRange k).map (fun j => (σ (g.mul (σ.symm i) (σ.symm j))).1)))[i.1 * k + j.1]'hpos =
          (σ (g.mul (σ.symm i) (σ.symm j))).1 := by
      intro g σ hpos
      have hrow : ∀ (L : List (Fin k)) (f : Fin k → List ℕ) (hf : ∀ x ∈ L, (f x).length = k)
          (r : ℕ) (hr : r < L.length) (c : ℕ) (hc : c < k)
          (hrc : r * k + c < (L.flatMap f).length),
          (L.flatMap f)[r * k + c]'hrc = (f (L[r]'hr))[c]'(by rw [hf _ (List.getElem_mem hr)]; exact hc) := by
        intro L f hf r
        induction L generalizing r with
        | nil => intro hr; cases hr
        | cons a tl ih =>
          intro hr c hc hrc
          cases r with
          | zero =>
            simp only [Nat.zero_mul, Nat.zero_add, List.flatMap_cons, List.getElem_cons_zero]
            rw [List.getElem_append_left]
          | succ r' =>
            simp only [List.flatMap_cons, List.getElem_cons_succ]
            have hfa : (f a).length = k := hf a List.mem_cons_self
            have hge : (f a).length ≤ (r' + 1) * k + c := by
              rw [hfa, Nat.succ_mul]; omega
            rw [List.getElem_append_right hge]
            have hsub : (r' + 1) * k + c - (f a).length = r' * k + c := by
              rw [hfa, Nat.succ_mul]; omega
            simp only [hsub]
            exact ih (fun x hx => hf x (List.mem_cons_of_mem a hx)) r' (Nat.lt_of_succ_lt_succ hr) c hc _
      have h1 := hrow (List.finRange k)
        (fun i => (List.finRange k).map (fun j => (σ (g.mul (σ.symm i) (σ.symm j))).1))
        (fun _ _ => by simp [List.length_finRange])
        i.1 (by simp [List.length_finRange]) j.1 j.2 hpos
      rw [h1]
      simp [List.getElem_finRange]
    have hval := hget g₁ σ₁ hidx
    have hval2 := hget g₂ σ₂ (hflat ▸ hidx)
    apply Fin.ext
    rw [← hval, ← hval2]
    congr 1
  · intro h
    unfold cayleyTable
    congr 1
    apply List.flatMap_congr
    intro i _
    apply List.map_congr_left
    intro j _
    exact congrArg Fin.val (h i j)

private noncomputable def canonTable (k : ℕ) (g : Group (Fin k)) : List ℕ := by
  classical
  haveI : Finite (Equiv.Perm (Fin k)) :=
    Finite.of_injective (fun σ : Equiv.Perm (Fin k) => (σ : Fin k → Fin k)) DFunLike.coe_injective
  have hfin : (Set.range (cayleyTable k g)).Finite := Set.finite_range _
  have hne : hfin.toFinset.Nonempty := ⟨cayleyTable k g 1, hfin.mem_toFinset.mpr ⟨1, rfl⟩⟩
  exact hfin.toFinset.min' hne

private lemma canonTable_mem_range (k : ℕ) (g : Group (Fin k)) :
    ∃ σ : Equiv.Perm (Fin k), canonTable k g = cayleyTable k g σ := by
  classical
  unfold canonTable
  have : Finite (Equiv.Perm (Fin k)) :=
    Finite.of_injective (fun σ : Equiv.Perm (Fin k) => (σ : Fin k → Fin k)) DFunLike.coe_injective
  have hfin : (Set.range (cayleyTable k g)).Finite := Set.finite_range _
  have hne : hfin.toFinset.Nonempty := ⟨cayleyTable k g 1, hfin.mem_toFinset.mpr ⟨1, rfl⟩⟩
  have hmem : hfin.toFinset.min' hne ∈ hfin.toFinset := Finset.min'_mem hfin.toFinset hne
  rw [Set.Finite.mem_toFinset] at hmem
  rcases hmem with ⟨σ, hσ⟩
  exact ⟨σ, hσ.symm⟩

private lemma canonTable_eq_of_range_eq (k : ℕ) (g₁ g₂ : Group (Fin k))
    (hrange : Set.range (cayleyTable k g₁) = Set.range (cayleyTable k g₂)) :
    canonTable k g₁ = canonTable k g₂ := by
  classical
  have hle : ∀ (a b : Group (Fin k)),
      Set.range (cayleyTable k a) = Set.range (cayleyTable k b) →
      canonTable k a ≤ canonTable k b := by
    intro a b hab
    obtain ⟨σ, hσ⟩ := canonTable_mem_range k b
    rw [hσ]
    unfold canonTable
    apply Finset.min'_le
    rw [Set.Finite.mem_toFinset, hab]
    exact ⟨σ, rfl⟩
  exact le_antisymm (hle g₁ g₂ hrange) (hle g₂ g₁ hrange.symm)

private theorem part4 :
    ∃ f : ∀ (k : ℕ), Group (Fin k) → List ℕ,
      ∀ (k₁ k₂ : ℕ) (g₁ : Group (Fin k₁)) (g₂ : Group (Fin k₂)),
        f k₁ g₁ = f k₂ g₂ ↔
          Nonempty (@MulEquiv (Fin k₁) (Fin k₂) g₁.toMul g₂.toMul) := by
  refine ⟨canonTable, fun k₁ k₂ g₁ g₂ => ?_⟩
  constructor
  · intro heq
    obtain ⟨σ₁, hσ₁⟩ := canonTable_mem_range k₁ g₁
    obtain ⟨σ₂, hσ₂⟩ := canonTable_mem_range k₂ g₂
    have htab : cayleyTable k₁ g₁ σ₁ = cayleyTable k₂ g₂ σ₂ := by
      rw [← hσ₁, ← hσ₂, heq]
    have hk : k₁ = k₂ := (List.cons.inj htab).1
    subst hk
    have hall := (cayleyTable_eq_iff k₁ g₁ g₂ σ₁ σ₂).mp htab
    let eEquiv : Fin k₁ ≃ Fin k₁ := σ₁.trans σ₂.symm
    refine ⟨@MulEquiv.mk (Fin k₁) (Fin k₁) g₁.toMul g₂.toMul eEquiv (fun x y => ?_)⟩
    have hxy := hall (σ₁ x) (σ₁ y)
    simp only [Equiv.symm_apply_apply] at hxy
    have hres := congrArg σ₂.symm hxy
    simp only [Equiv.symm_apply_apply] at hres
    exact hres
  · rintro ⟨e⟩
    have hk : k₁ = k₂ := by
      have hcard := Fintype.card_congr (@MulEquiv.toEquiv _ _ g₁.toMul g₂.toMul e)
      simpa using hcard
    subst hk
    let eEq : Fin k₁ ≃ Fin k₁ := @MulEquiv.toEquiv _ _ g₁.toMul g₂.toMul e
    have heMul : ∀ x y : Fin k₁, eEq (g₁.mul x y) = g₂.mul (eEq x) (eEq y) :=
      @MulEquiv.map_mul' _ _ g₁.toMul g₂.toMul e
    apply canonTable_eq_of_range_eq
    ext L
    simp only [Set.mem_range]
    constructor
    · rintro ⟨σ, rfl⟩
      refine ⟨eEq.symm.trans σ, ?_⟩
      rw [cayleyTable_eq_iff]
      intro i j
      simp only [Equiv.trans_apply, Equiv.symm_trans_apply, Equiv.symm_symm]
      rw [← heMul, Equiv.symm_apply_apply]
    · rintro ⟨σ, rfl⟩
      refine ⟨eEq.trans σ, ?_⟩
      rw [cayleyTable_eq_iff]
      intro i j
      simp only [Equiv.trans_apply, Equiv.symm_trans_apply]
      have hmul : eEq (g₁.mul (eEq.symm (σ.symm i)) (eEq.symm (σ.symm j))) =
          g₂.mul (σ.symm i) (σ.symm j) := by
        rw [heMul, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      rw [hmul]

end OMA.P_mo_487059

theorem OMA.solution : type_of% @OMA.S_mo_487059.main :=
  ⟨OMA.P_mo_487059.part1,
   OMA.P_mo_487059.part2a,
   OMA.P_mo_487059.part2b,
   OMA.P_mo_487059.part3,
   OMA.P_mo_487059.part4⟩
