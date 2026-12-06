import OMAReductions.R_Erdos1160_erdos_1160_R1_H2_R1_H2_R1_H1_R1
import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.GroupTheory.SpecificGroups.Quaternion
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

/-!
Proves `OMA.R_Erdos1160_erdos_1160_R1_H2_R1_H2_R1_H1_R1.H1`:
`g 20 ≤ g 16 ∧ g 28 ≤ g 16`.

- Lower bound `8 ≤ g 16`: eight explicit groups of order 16 (`C_16`, `C_8 × C_2`,
  `C_4 × C_4`, `C_4 × C_2^2`, `C_2^4`, `D_8`, `D_4 × C_2`, `Q_8 × C_2`) have
  pairwise distinct isomorphism invariants `(isAbelian, #{x | x^2 = 1}, #{x | x^4 = 1})`.
- Upper bound `g (4 * p) ≤ 8` for `p ∈ {5, 7}`: Sylow forces a unique normal `C_p`,
  giving a semidirect product `C_p ⋊_φ P` with `|P| = 4` (`C_4` or `C_2 × C_2`) and
  at most `4 + 4 = 8` homomorphisms `φ : P →* (ZMod p)ˣ`.
-/

open CategoryTheory Erdos1160

namespace Erdos1160Deficit3M5

private abbrev Classes (n : ℕ) :=
  Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) '' {G : FiniteGrp.{0} | Nat.card G = n}

private lemma classes_finite (n : ℕ) : (Classes n).Finite :=
  OMA.R_Erdos1160_erdos_1160_R1.finite_groups_of_order n

private def inv (G : Type*) [Group G] [Fintype G] [DecidableEq G] : Bool × ℕ × ℕ :=
  (decide (∀ x y : G, x * y = y * x),
   (Finset.univ.filter (fun x : G => x * x = 1)).card,
   (Finset.univ.filter (fun x : G => x ^ 4 = 1)).card)

private lemma inv_eq_of_mulEquiv {G H : Type*} [Group G] [Group H]
    [Fintype G] [Fintype H] [DecidableEq G] [DecidableEq H] (e : G ≃* H) :
    inv G = inv H := by
  classical
  have hab : (∀ x y : G, x * y = y * x) ↔ (∀ x y : H, x * y = y * x) := by
    constructor
    · intro h x y
      simpa [map_mul] using congrArg e (h (e.symm x) (e.symm y))
    · intro h x y
      exact e.injective (by simpa [map_mul] using h (e x) (e y))
  have h2 : (Finset.univ.filter (fun x : G => x * x = 1)).card =
      (Finset.univ.filter (fun x : H => x * x = 1)).card := by
    refine Finset.card_bij (fun x _ => e x) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rw [← map_mul, hx, map_one]
    · intro x _ y _ h; exact e.injective h
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← map_mul, hy, map_one]
  have h4 : (Finset.univ.filter (fun x : G => x ^ 4 = 1)).card =
      (Finset.univ.filter (fun x : H => x ^ 4 = 1)).card := by
    refine Finset.card_bij (fun x _ => e x) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rw [← map_pow, hx, map_one]
    · intro x _ y _ h; exact e.injective h
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← map_pow, hy, map_one]
  simp only [inv, h2, h4, Prod.mk.injEq, and_true]
  exact decide_eq_decide.mpr hab

private lemma eight_le_g_16 : 8 ≤ g 16 := by
  let G0 := Multiplicative (ZMod 16)
  let G1 := Multiplicative (ZMod 8 × ZMod 2)
  let G2 := Multiplicative (ZMod 4 × ZMod 4)
  let G3 := Multiplicative (ZMod 4 × ZMod 2 × ZMod 2)
  let G4 := Multiplicative (ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2)
  let G5 := DihedralGroup 8
  let G6 := DihedralGroup 4 × Multiplicative (ZMod 2)
  let G7 := QuaternionGroup 2 × Multiplicative (ZMod 2)
  let fam : Fin 8 → FiniteGrp.{0}
    | 0 => FiniteGrp.of G0
    | 1 => FiniteGrp.of G1
    | 2 => FiniteGrp.of G2
    | 3 => FiniteGrp.of G3
    | 4 => FiniteGrp.of G4
    | 5 => FiniteGrp.of G5
    | 6 => FiniteGrp.of G6
    | 7 => FiniteGrp.of G7
  let invVal : Fin 8 → Bool × ℕ × ℕ
    | 0 => inv G0
    | 1 => inv G1
    | 2 => inv G2
    | 3 => inv G3
    | 4 => inv G4
    | 5 => inv G5
    | 6 => inv G6
    | 7 => inv G7
  have hord : ∀ i : Fin 8, Nat.card (fam i) = 16 := by
    intro i
    fin_cases i
    · change Nat.card G0 = 16; simp [G0, Nat.card_eq_fintype_card]
    · change Nat.card G1 = 16; simp [G1, Nat.card_eq_fintype_card]
    · change Nat.card G2 = 16; simp [G2, Nat.card_eq_fintype_card]
    · change Nat.card G3 = 16; simp [G3, Nat.card_eq_fintype_card]
    · change Nat.card G4 = 16; simp [G4, Nat.card_eq_fintype_card]
    · change Nat.card G5 = 16; simp [G5, DihedralGroup.card]
    · change Nat.card G6 = 16; simp [G6, Nat.card_prod, DihedralGroup.card]
    · change Nat.card G7 = 16; simp [G7, Nat.card_prod, QuaternionGroup.card]
  have hvals : ∀ i j : Fin 8, invVal i = invVal j → i = j := by decide
  have hinj : Function.Injective (fun i : Fin 8 =>
      (⟨Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) (fam i), fam i, hord i, rfl⟩ : Classes 16)) := by
    intro i j hij
    have hq := congrArg Subtype.val hij
    obtain ⟨iso⟩ := Quotient.exact hq
    obtain ⟨e⟩ := OMA.R_Erdos1160_erdos_1160_R1.mulEquiv_of_finiteGrp_iso iso
    apply hvals
    fin_cases i <;> fin_cases j <;> exact inv_eq_of_mulEquiv e
  let : Finite (Classes 16) := (classes_finite 16).to_subtype
  calc (8 : ℕ) = Nat.card (Fin 8) := by simp
    _ ≤ Nat.card (Classes 16) := Nat.card_le_card_of_injective _ hinj
    _ = g 16 := Nat.card_coe_set_eq _

private lemma g_le_of_surj {n : ℕ} {α : Type*} [Finite α] (f : α → FiniteGrp.{0})
    (hsurj : ∀ G : FiniteGrp.{0}, Nat.card G = n → ∃ a : α, Nonempty (G ≃* f a)) :
    g n ≤ Nat.card α := by
  classical
  let : Finite (Classes n) := (classes_finite n).to_subtype
  have hpick : ∀ c : Classes n, ∃ a : α, Nonempty (c.property.choose ≃* f a) :=
    fun c => hsurj c.property.choose c.property.choose_spec.1
  choose pick hpick using hpick
  have hinj : Function.Injective pick := by
    intro c d hcd
    obtain ⟨ec⟩ := hpick c
    obtain ⟨ed⟩ := hpick d
    have ef : f (pick c) ≃* f (pick d) := by rw [hcd]
    have e : c.property.choose ≃* d.property.choose :=
      ec.trans (ef.trans ed.symm)
    apply Subtype.ext
    rw [← c.property.choose_spec.2, ← d.property.choose_spec.2]
    exact Quotient.sound (OMA.R_Erdos1160_erdos_1160_R1.finiteGrp_iso_of_mulEquiv e)
  rw [show g n = Nat.card (Classes n) from (Nat.card_coe_set_eq _).symm]
  exact Nat.card_le_card_of_injective pick hinj

private def unitAut (p : ℕ) [NeZero p] : (ZMod p)ˣ →* MulAut (Multiplicative (ZMod p)) where
  toFun u :=
    { toFun := fun x => Multiplicative.ofAdd ((u : ZMod p) * Multiplicative.toAdd x)
      invFun := fun x => Multiplicative.ofAdd (((u⁻¹ : (ZMod p)ˣ) : ZMod p) * Multiplicative.toAdd x)
      left_inv := fun x => by
        simp only [toAdd_ofAdd, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one,
          one_mul, ofAdd_toAdd]
      right_inv := fun x => by
        simp only [toAdd_ofAdd, ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one,
          one_mul, ofAdd_toAdd]
      map_mul' := fun x y => by simp [toAdd_mul, mul_add, ofAdd_add] }
  map_one' := by ext x; simp
  map_mul' u v := by ext x; simp [mul_assoc]

private abbrev SDP (p : ℕ) [NeZero p] (P : Type*) [Group P] (φ : P →* (ZMod p)ˣ) :=
  Multiplicative (ZMod p) ⋊[(unitAut p).comp φ] P

private def sdpEquivProd (p : ℕ) [NeZero p] (P : Type*) [Group P] (φ : P →* (ZMod p)ˣ) :
    SDP p P φ ≃ Multiplicative (ZMod p) × P where
  toFun x := (x.left, x.right)
  invFun y := ⟨y.1, y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private instance (p : ℕ) [NeZero p] (P : Type*) [Group P] [Finite P] (φ : P →* (ZMod p)ˣ) :
    Finite (SDP p P φ) :=
  Finite.of_equiv _ (sdpEquivProd p P φ).symm

private def sdpCongrRight {p : ℕ} [NeZero p] {P Q : Type*} [Group P] [Group Q]
    (φ : P →* (ZMod p)ˣ) (ψ : P ≃* Q) :
    SDP p P φ ≃* SDP p Q (φ.comp ψ.symm.toMonoidHom) where
  toFun x := ⟨x.left, ψ x.right⟩
  invFun y := ⟨y.left, ψ.symm y.right⟩
  left_inv x := by cases x; simp
  right_inv y := by cases y; simp
  map_mul' x y := by
    cases x with | mk xl xr =>
    cases y with | mk yl yr =>
    apply SemidirectProduct.ext
    · change xl * unitAut p (φ xr) yl = xl * unitAut p (φ (ψ.symm (ψ xr))) yl
      rw [ψ.symm_apply_apply]
    · exact map_mul ψ xr yr

private lemma classify_order_4 (P : Type*) [Group P] [Finite P] (hP : Nat.card P = 4) :
    Nonempty (P ≃* Multiplicative (ZMod 4)) ∨
    Nonempty (P ≃* Multiplicative (ZMod 2 × ZMod 2)) := by
  classical
  by_cases hcyc : IsCyclic P
  · left
    have e : Multiplicative (ZMod 4) ≃* P :=
      (show Multiplicative (ZMod 4) ≃* Multiplicative (ZMod (Nat.card P)) by rw [hP]).trans
        (zmodCyclicMulEquiv hcyc)
    exact ⟨e.symm⟩
  · right
    have hsq : ∀ x : P, x * x = 1 := by
      intro x
      have hdvd : orderOf x ∣ 4 := hP ▸ orderOf_dvd_natCard x
      have hne4 : orderOf x ≠ 4 := fun h => hcyc (isCyclic_of_orderOf_eq_card x (h.trans hP.symm))
      have hpos : 0 < orderOf x := orderOf_pos x
      have hle2 : orderOf x = 1 ∨ orderOf x = 2 := by
        have hle := Nat.le_of_dvd (by decide) hdvd
        interval_cases h : orderOf x <;> simp_all
      rcases hle2 with h1 | h2
      · have hx1 : x = 1 := orderOf_eq_one_iff.mp h1; simp [hx1]
      · rw [← sq, ← h2, pow_orderOf_eq_one]
    have hcomm : ∀ x y : P, x * y = y * x := by
      intro x y
      have hinv : ∀ z : P, z⁻¹ = z := fun z => inv_eq_of_mul_eq_one_right (hsq z)
      calc x * y = (x * y)⁻¹ := (hinv (x * y)).symm
        _ = y⁻¹ * x⁻¹ := mul_inv_rev x y
        _ = y * x := by rw [hinv x, hinv y]
    let : Fintype P := Fintype.ofFinite P
    have hfcard : Fintype.card P = 4 := by rw [← Nat.card_eq_fintype_card, hP]
    have ha_ex : ∃ a : P, a ≠ 1 := by
      by_contra! hall
      have : Fintype.card P ≤ 1 := by
        have : Subsingleton P := ⟨fun x y => (hall x).trans (hall y).symm⟩
        exact Fintype.card_le_one_iff_subsingleton.mpr this
      omega
    obtain ⟨a, ha⟩ := ha_ex
    have hb_ex : ∃ b : P, b ≠ 1 ∧ b ≠ a := by
      by_contra! hall
      have hsub : (Finset.univ : Finset P) ⊆ {1, a} := by
        intro x _; simp only [Finset.mem_insert, Finset.mem_singleton]
        by_cases hx : x = 1; · exact Or.inl hx
        · exact Or.inr (hall x hx)
      have hle := (Finset.card_le_card hsub).trans (Finset.card_le_two)
      rw [Finset.card_univ, hfcard] at hle; omega
    obtain ⟨b, hb1, hba⟩ := hb_ex
    let f : Multiplicative (ZMod 2 × ZMod 2) →* P :=
      { toFun := fun z => a ^ (Multiplicative.toAdd z).1.val * b ^ (Multiplicative.toAdd z).2.val
        map_one' := by simp
        map_mul' := fun x y => by
          rcases hx : Multiplicative.toAdd x with ⟨x1, x2⟩
          rcases hy : Multiplicative.toAdd y with ⟨y1, y2⟩
          have hxy : Multiplicative.toAdd (x * y) = (x1 + y1, x2 + y2) := by
            rw [toAdd_mul, hx, hy]; rfl
          dsimp only
          rw [hxy]
          have hpow : ∀ (u : P), u * u = 1 → ∀ (i j : ZMod 2),
              u ^ (i + j).val = u ^ i.val * u ^ j.val := by
            intro u hu i j
            have hb : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
            rcases hb i with rfl | rfl <;> rcases hb j with rfl | rfl
            · simp
            · simp
            · simp
            · rw [show (1 : ZMod 2) + 1 = 0 by decide, ZMod.val_zero, ZMod.val_one,
                  pow_zero, pow_one, hu]
          dsimp only
          rw [hpow a (hsq a) x1 y1, hpow b (hsq b) x2 y2]
          calc (a ^ x1.val * a ^ y1.val) * (b ^ x2.val * b ^ y2.val)
              = a ^ x1.val * (a ^ y1.val * b ^ x2.val) * b ^ y2.val := by simp only [mul_assoc]
            _ = a ^ x1.val * (b ^ x2.val * a ^ y1.val) * b ^ y2.val := by
                rw [hcomm (a ^ y1.val) (b ^ x2.val)]
            _ = (a ^ x1.val * b ^ x2.val) * (a ^ y1.val * b ^ y2.val) := by simp only [mul_assoc] }
    have hinj : Function.Injective f := by
      rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
      intro z hz
      rw [MonoidHom.mem_ker] at hz
      rcases hzt : Multiplicative.toAdd z with ⟨i, j⟩
      have hzeq : a ^ i.val * b ^ j.val = 1 := by simpa [f, hzt] using hz
      have hbit : ∀ u : ZMod 2, u = 0 ∨ u = 1 := by decide
      rcases hbit i with rfl | rfl <;> rcases hbit j with rfl | rfl
      · exact Multiplicative.toAdd.injective (hzt.trans rfl)
      · simp only [ZMod.val_zero, pow_zero, one_mul, ZMod.val_one, pow_one] at hzeq
        exact absurd hzeq hb1
      · simp only [ZMod.val_zero, pow_zero, mul_one, ZMod.val_one, pow_one] at hzeq
        exact absurd hzeq ha
      · simp only [ZMod.val_one, pow_one] at hzeq
        have : b = a := by
          calc b = 1 * b := (one_mul b).symm
            _ = (a * a) * b := by rw [hsq a]
            _ = a * (a * b) := by rw [mul_assoc]
            _ = a * 1 := by rw [hzeq]
            _ = a := mul_one a
        exact absurd this hba
    have hbij : Function.Bijective f := by
      rw [Fintype.bijective_iff_injective_and_card]
      exact ⟨hinj, by
        rw [hfcard, ← Nat.card_eq_fintype_card, Nat.card_congr Multiplicative.toAdd,
            Nat.card_prod, Nat.card_zmod]⟩
    exact ⟨(MulEquiv.ofBijective f hbij).symm⟩

private lemma exists_sdp_four_mul_prime {p : ℕ} [hp : Fact p.Prime] (hp5 : 5 ≤ p)
    (G : FiniteGrp.{0}) (hG : Nat.card G = 4 * p) :
    ∃ (P : Subgroup G) (φ : P →* (ZMod p)ˣ), Nat.card P = 4 ∧ Nonempty (G ≃* SDP p P φ) := by
  classical
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hne2 : p ≠ 2 := by omega
  let N : Sylow p G := Classical.arbitrary (Sylow p G)
  have hcardN : Nat.card N.1 = p := by
    change Nat.card N = p
    rw [Sylow.card_eq_multiplicity, hG,
        Nat.factorization_mul (by decide) hp.out.ne_zero, Finsupp.add_apply,
        hp.out.factorization_self,
        show (4 : ℕ).factorization p = 0 from Nat.factorization_eq_zero_of_not_dvd (by
          intro hd; have := Nat.le_of_dvd (by decide) hd; omega),
        zero_add, pow_one]
  have hindN : N.1.index = 4 := by
    have hm := Subgroup.index_mul_card N.1
    rw [hG, hcardN] at hm
    exact Nat.eq_of_mul_eq_mul_right hp.out.pos hm
  have hnN : Nat.card (Sylow p G) = 1 := by
    have hdvd : Nat.card (Sylow p G) ∣ 4 := hindN ▸ Sylow.card_dvd_index N
    have hmod := card_sylow_modEq_one p G
    have hpos : 0 < Nat.card (Sylow p G) := Nat.card_pos
    have hle := Nat.le_of_dvd (by decide) hdvd
    interval_cases h : Nat.card (Sylow p G)
    · rfl
    · have : p ∣ 1 := (Nat.modEq_iff_dvd' (by decide)).mp hmod.symm
      have := Nat.le_of_dvd (by decide) this; omega
    · omega
    · have : p ∣ 3 := (Nat.modEq_iff_dvd' (by decide)).mp hmod.symm
      have := Nat.le_of_dvd (by decide) this; omega
  have : Subsingleton (Sylow p G) := (Nat.card_eq_one_iff_unique.mp hnN).1
  have hNN : N.1.Normal := Sylow.normal_of_subsingleton N
  let P : Sylow 2 G := Classical.arbitrary (Sylow 2 G)
  have hcardP : Nat.card P.1 = 4 := by
    change Nat.card P = 4
    have hnd : ¬ 2 ∣ p := fun hd => hne2 ((hp.out.eq_one_or_self_of_dvd 2 hd).resolve_left (by decide)).symm
    rw [Sylow.card_eq_multiplicity, hG,
        Nat.factorization_mul (by decide) hp.out.ne_zero, Finsupp.add_apply,
        show (4 : ℕ) = 2 ^ 2 by decide, Nat.Prime.factorization_pow Nat.prime_two,
        Finsupp.single_eq_same, Nat.factorization_eq_zero_of_not_dvd hnd, add_zero]
  have eN : Multiplicative (ZMod p) ≃* N.1 :=
    (show Multiplicative (ZMod p) ≃* Multiplicative (ZMod (Nat.card N.1)) by rw [hcardN]).trans
      (zmodCyclicMulEquiv (isCyclic_of_prime_card hcardN))
  let act (g : P.1) : ZMod p →+ ZMod p :=
    { toFun := fun i => Multiplicative.toAdd
        (eN.symm ⟨g.1 * (eN (Multiplicative.ofAdd i) : G) * g.1⁻¹,
          hNN.conj_mem _ (eN (Multiplicative.ofAdd i)).2 g.1⟩)
      map_zero' := by simp
      map_add' := fun i j => by
        have h : g.1 * (eN (Multiplicative.ofAdd (i + j)) : G) * g.1⁻¹ =
            (g.1 * (eN (Multiplicative.ofAdd i) : G) * g.1⁻¹) *
            (g.1 * (eN (Multiplicative.ofAdd j) : G) * g.1⁻¹) := by
          simp only [ofAdd_add, map_mul, Subgroup.coe_mul]; group
        have hsub : (⟨g.1 * (eN (Multiplicative.ofAdd (i + j)) : G) * g.1⁻¹,
            hNN.conj_mem _ (eN (Multiplicative.ofAdd (i + j))).2 g.1⟩ : N.1) =
          ⟨g.1 * (eN (Multiplicative.ofAdd i) : G) * g.1⁻¹,
            hNN.conj_mem _ (eN (Multiplicative.ofAdd i)).2 g.1⟩ *
          ⟨g.1 * (eN (Multiplicative.ofAdd j) : G) * g.1⁻¹,
            hNN.conj_mem _ (eN (Multiplicative.ofAdd j)).2 g.1⟩ := Subtype.ext h
        rw [hsub, map_mul, toAdd_mul] }
  have hact_mul (g : P.1) (i : ZMod p) : act g i = i * act g 1 := by
    obtain ⟨k, rfl⟩ := ZMod.intCast_surjective i
    calc act g (k : ZMod p) = act g (k • (1 : ZMod p)) := by rw [zsmul_eq_mul, mul_one]
      _ = k • act g 1 := map_zsmul (act g) k 1
      _ = (k : ZMod p) * act g 1 := zsmul_eq_mul _ k
  have hact_spec (g : P.1) (i : ZMod p) :
      (eN (Multiplicative.ofAdd (act g i)) : G) =
        g.1 * (eN (Multiplicative.ofAdd i) : G) * g.1⁻¹ := by
    have h := congrArg Subtype.val (eN.apply_symm_apply
      ⟨g.1 * (eN (Multiplicative.ofAdd i) : G) * g.1⁻¹,
        hNN.conj_mem _ (eN (Multiplicative.ofAdd i)).2 g.1⟩)
    exact h
  have hact_one : act 1 1 = 1 := by simp [act]
  have hact_comp (g h : P.1) : act (g * h) 1 = act g 1 * act h 1 := by
    apply Multiplicative.ofAdd.injective
    apply eN.injective
    apply Subtype.ext
    rw [hact_spec, show (g * h).1 = g.1 * h.1 from rfl, mul_inv_rev,
        show g.1 * h.1 * (eN (Multiplicative.ofAdd 1) : G) * (h.1⁻¹ * g.1⁻¹) =
          g.1 * (h.1 * (eN (Multiplicative.ofAdd 1) : G) * h.1⁻¹) * g.1⁻¹ by group,
        ← hact_spec h 1, ← hact_spec g (act h 1), hact_mul g (act h 1), mul_comm]
  let φ : P.1 →* (ZMod p)ˣ :=
    { toFun := fun g =>
        { val := act g 1
          inv := act g⁻¹ 1
          val_inv := by rw [← hact_comp, mul_inv_cancel, hact_one]
          inv_val := by rw [← hact_comp, inv_mul_cancel, hact_one] }
      map_one' := Units.ext hact_one
      map_mul' := fun g h => Units.ext (hact_comp g h) }
  let ψ : SDP p P.1 φ →* G :=
    { toFun := fun x => (eN x.left : G) * x.right.1
      map_one' := by simp
      map_mul' := fun x y => by
        rcases x with ⟨xl, xr⟩
        rcases y with ⟨yl, yr⟩
        change (eN (xl * unitAut p (φ xr) yl) : G) * (xr.1 * yr.1) =
          ((eN xl : G) * xr.1) * ((eN yl : G) * yr.1)
        have hstep : (eN (unitAut p (φ xr) yl) : G) = xr.1 * (eN yl : G) * xr.1⁻¹ := by
          have : unitAut p (φ xr) yl = Multiplicative.ofAdd (act xr (Multiplicative.toAdd yl)) := by
            change Multiplicative.ofAdd (act xr 1 * Multiplicative.toAdd yl) = _
            rw [hact_mul xr (Multiplicative.toAdd yl), mul_comm]
          rw [this, hact_spec, ofAdd_toAdd]
        rw [map_mul, Subgroup.coe_mul, hstep]
        group }
  have hdisj : ∀ x : G, x ∈ N.1 → x ∈ P.1 → x = 1 := by
    intro x hxN hxP
    have h1 : orderOf x ∣ p := by
      have hd := orderOf_dvd_natCard (⟨x, hxN⟩ : N.1)
      rw [← Subgroup.orderOf_coe ⟨x, hxN⟩] at hd
      exact hcardN ▸ hd
    have h2 : orderOf x ∣ 4 := by
      have hd := orderOf_dvd_natCard (⟨x, hxP⟩ : P.1)
      rw [← Subgroup.orderOf_coe ⟨x, hxP⟩] at hd
      exact hcardP ▸ hd
    have hcop : Nat.Coprime p 4 := by
      have : Nat.Coprime p 2 := hp.out.coprime_iff_not_dvd.mpr (fun hd => by
        have := Nat.le_of_dvd (by decide) hd; omega)
      simpa [show (4 : ℕ) = 2 ^ 2 by decide] using this.pow_right 2
    exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes hcop h1 h2)
  have hinj : Function.Injective ψ := by
    rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
    rintro ⟨xl, xr⟩ h
    rw [MonoidHom.mem_ker] at h
    change (eN xl : G) * xr.1 = 1 at h
    have heq : (eN xl : G) = xr.1⁻¹ := eq_inv_of_mul_eq_one_left h
    have hmemP : (eN xl : G) ∈ P.1 := heq ▸ P.1.inv_mem xr.2
    have hx1 : (eN xl : G) = 1 := hdisj _ (eN xl).2 hmemP
    have hxl : xl = 1 := eN.injective (Subtype.ext (by simpa using hx1))
    have hxr : xr = 1 := Subtype.ext (by rw [hx1, one_mul] at h; exact h)
    apply SemidirectProduct.ext <;> simp [hxl, hxr]
  let : Fintype G := Fintype.ofFinite G
  let : Fintype (SDP p P.1 φ) := Fintype.ofFinite _
  have hbij : Function.Bijective ψ := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨hinj, ?_⟩
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hG]
    rw [Nat.card_congr (sdpEquivProd p P.1 φ), Nat.card_prod,
        Nat.card_congr Multiplicative.toAdd, Nat.card_zmod, hcardP, mul_comm]
  exact ⟨P.1, φ, hcardP, ⟨(MulEquiv.ofBijective ψ hbij).symm⟩⟩

private lemma card_hom_c4_le (p : ℕ) [NeZero p] :
    Nat.card (Multiplicative (ZMod 4) →* (ZMod p)ˣ) ≤ Fintype.card {u : (ZMod p)ˣ // u ^ 4 = 1} := by
  let ev : (Multiplicative (ZMod 4) →* (ZMod p)ˣ) → {u : (ZMod p)ˣ // u ^ 4 = 1} :=
    fun φ => ⟨φ (Multiplicative.ofAdd 1), by
      rw [← map_pow, show (Multiplicative.ofAdd (1 : ZMod 4)) ^ 4 = 1 from
        Multiplicative.toAdd.injective (by decide), map_one]⟩
  have hinj : Function.Injective ev := by
    intro φ₁ φ₂ h
    have h1 : φ₁ (Multiplicative.ofAdd 1) = φ₂ (Multiplicative.ofAdd 1) := congrArg Subtype.val h
    apply DFunLike.ext; intro x
    have hx : x = Multiplicative.ofAdd (1 : ZMod 4) ^ (Multiplicative.toAdd x).val := by
      have h4 : ∀ u : ZMod 4, u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 := by decide
      apply Multiplicative.toAdd.injective
      rcases h4 (Multiplicative.toAdd x) with hu | hu | hu | hu <;> rw [hu] <;> decide
    rw [hx, map_pow, map_pow, h1]
  rw [← Nat.card_eq_fintype_card]
  exact Nat.card_le_card_of_injective ev hinj

private lemma card_hom_v4_le (p : ℕ) [NeZero p] :
    Nat.card (Multiplicative (ZMod 2 × ZMod 2) →* (ZMod p)ˣ) ≤
      Fintype.card {u : (ZMod p)ˣ // u ^ 2 = 1} * Fintype.card {u : (ZMod p)ˣ // u ^ 2 = 1} := by
  let ev : (Multiplicative (ZMod 2 × ZMod 2) →* (ZMod p)ˣ) →
      {u : (ZMod p)ˣ // u ^ 2 = 1} × {u : (ZMod p)ˣ // u ^ 2 = 1} :=
    fun φ =>
      (⟨φ (Multiplicative.ofAdd (1, 0)), by
        rw [← map_pow, show (Multiplicative.ofAdd ((1 : ZMod 2), (0 : ZMod 2))) ^ 2 = 1 from
          Multiplicative.toAdd.injective (by decide), map_one]⟩,
       ⟨φ (Multiplicative.ofAdd (0, 1)), by
        rw [← map_pow, show (Multiplicative.ofAdd ((0 : ZMod 2), (1 : ZMod 2))) ^ 2 = 1 from
          Multiplicative.toAdd.injective (by decide), map_one]⟩)
  have hinj : Function.Injective ev := by
    intro φ₁ φ₂ h
    have h1 : φ₁ (Multiplicative.ofAdd (1, 0)) = φ₂ (Multiplicative.ofAdd (1, 0)) :=
      congrArg (fun q => q.1.1) h
    have h2 : φ₁ (Multiplicative.ofAdd (0, 1)) = φ₂ (Multiplicative.ofAdd (0, 1)) :=
      congrArg (fun q => q.2.1) h
    apply DFunLike.ext; intro x
    rcases hx : Multiplicative.toAdd x with ⟨a, b⟩
    have hxeq : x = Multiplicative.ofAdd (a, b) := Multiplicative.toAdd.injective (by simpa using hx)
    rw [hxeq]
    have hbit : ∀ u : ZMod 2, u = 0 ∨ u = 1 := by decide
    rcases hbit a with rfl | rfl <;> rcases hbit b with rfl | rfl
    · have h0 : Multiplicative.ofAdd ((0 : ZMod 2), (0 : ZMod 2)) = 1 := rfl
      rw [h0, map_one, map_one]
    · exact h2
    · exact h1
    · rw [show Multiplicative.ofAdd ((1 : ZMod 2), (1 : ZMod 2)) =
            Multiplicative.ofAdd ((1 : ZMod 2), (0 : ZMod 2)) *
            Multiplicative.ofAdd ((0 : ZMod 2), (1 : ZMod 2)) from
              Multiplicative.toAdd.injective (by decide),
          map_mul, map_mul, h1, h2]
  calc Nat.card _ ≤ Nat.card ({u : (ZMod p)ˣ // u ^ 2 = 1} × {u : (ZMod p)ˣ // u ^ 2 = 1}) :=
        Nat.card_le_card_of_injective ev hinj
    _ = _ := by rw [Nat.card_prod, Nat.card_eq_fintype_card]

private lemma g_four_mul_prime_le_eight {p : ℕ} [hp : Fact p.Prime] [NeZero p] (hp5 : 5 ≤ p)
    (hr4 : Fintype.card {u : (ZMod p)ˣ // u ^ 4 = 1} ≤ 4)
    (hr2 : Fintype.card {u : (ZMod p)ˣ // u ^ 2 = 1} ≤ 2) :
    g (4 * p) ≤ 8 := by
  let P0 := Multiplicative (ZMod 4)
  let P1 := Multiplicative (ZMod 2 × ZMod 2)
  let : Finite (P0 →* (ZMod p)ˣ) :=
    Finite.of_injective (fun φ : P0 →* (ZMod p)ˣ => (φ : P0 → (ZMod p)ˣ)) DFunLike.coe_injective
  let : Finite (P1 →* (ZMod p)ˣ) :=
    Finite.of_injective (fun φ : P1 →* (ZMod p)ˣ => (φ : P1 → (ZMod p)ˣ)) DFunLike.coe_injective
  let f : (P0 →* (ZMod p)ˣ) ⊕ (P1 →* (ZMod p)ˣ) → FiniteGrp.{0}
    | .inl φ => FiniteGrp.of (SDP p P0 φ)
    | .inr φ => FiniteGrp.of (SDP p P1 φ)
  have hle : g (4 * p) ≤ Nat.card ((P0 →* (ZMod p)ˣ) ⊕ (P1 →* (ZMod p)ˣ)) := by
    refine g_le_of_surj f fun G hG => ?_
    obtain ⟨P, φ, hPcard, ⟨e⟩⟩ := exists_sdp_four_mul_prime hp5 G hG
    rcases classify_order_4 P hPcard with h0 | h1
    · obtain ⟨ψ⟩ := h0
      exact ⟨.inl (φ.comp ψ.symm.toMonoidHom), ⟨e.trans (sdpCongrRight φ ψ)⟩⟩
    · obtain ⟨ψ⟩ := h1
      exact ⟨.inr (φ.comp ψ.symm.toMonoidHom), ⟨e.trans (sdpCongrRight φ ψ)⟩⟩
  rw [Nat.card_sum] at hle
  dsimp only [P0, P1] at hle
  have h0 := (card_hom_c4_le p).trans hr4
  have h1 := (card_hom_v4_le p).trans (Nat.mul_le_mul hr2 hr2)
  omega

private lemma r4_5 : Fintype.card {u : (ZMod 5)ˣ // u ^ 4 = 1} ≤ 4 := by decide
private lemma r2_5 : Fintype.card {u : (ZMod 5)ˣ // u ^ 2 = 1} ≤ 2 := by decide
private lemma r4_7 : Fintype.card {u : (ZMod 7)ˣ // u ^ 4 = 1} ≤ 4 := by decide
private lemma r2_7 : Fintype.card {u : (ZMod 7)ˣ // u ^ 2 = 1} ≤ 2 := by decide

end Erdos1160Deficit3M5

theorem OMA.solution : OMA.R_Erdos1160_erdos_1160_R1_H2_R1_H2_R1_H1_R1.H1 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  refine ⟨?_, ?_⟩
  · exact (Erdos1160Deficit3M5.g_four_mul_prime_le_eight (p := 5) (by decide)
      Erdos1160Deficit3M5.r4_5 Erdos1160Deficit3M5.r2_5).trans Erdos1160Deficit3M5.eight_le_g_16
  · exact (Erdos1160Deficit3M5.g_four_mul_prime_le_eight (p := 7) (by decide)
      Erdos1160Deficit3M5.r4_7 Erdos1160Deficit3M5.r2_7).trans Erdos1160Deficit3M5.eight_le_g_16
