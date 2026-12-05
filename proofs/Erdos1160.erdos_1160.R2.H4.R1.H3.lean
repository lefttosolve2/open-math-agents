import OMAReductions.R_Erdos1160_erdos_1160_R2_H4_R1

/-! Proof of H3 for Erdős 1160 even-order dyadic reduction:
for 1 ≤ a, odd prime p > 2^a, 3 ≤ m, and 2^(m-1) < 2^a * p < 2^m,
we have g(2^a * p) ≤ g(2^m). -/

universe u v

namespace Erdos1160H3

open OMA.R_Erdos1160_erdos_1160_R2
open scoped commutatorElement

/-! ### Section 1: Monotonicity and g(32) ≥ 8 -/

private lemma g_two_pow_mono {k m : ℕ} (h : k ≤ m) :
    Erdos1160.g (2 ^ k) ≤ Erdos1160.g (2 ^ m) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
  induction t with
  | zero => simp
  | succ t ih =>
    have hstep : Erdos1160.g (2 ^ (k + t)) ≤ Erdos1160.g (2 * 2 ^ (k + t)) :=
      g_le_g_two_mul (2 ^ (k + t))
    have hpow : 2 * 2 ^ (k + t) = 2 ^ (k + (t + 1)) := by
      rw [← pow_succ', Nat.add_assoc]
    rw [← hpow]
    exact (ih (by omega)).trans hstep

private lemma card_pow_eq_one_congr {G H : Type*} [Group G] [Group H] (e : G ≃* H) (k : ℕ) :
    Nat.card {x : G // x ^ k = 1} = Nat.card {y : H // y ^ k = 1} := by
  refine Nat.card_congr
    { toFun := fun ⟨x, hx⟩ => ⟨e x, by rw [← map_pow, hx, map_one]⟩
      invFun := fun ⟨y, hy⟩ => ⟨e.symm y, by rw [← map_pow, hy, map_one]⟩
      left_inv := fun ⟨x, _⟩ => Subtype.ext (e.symm_apply_apply x)
      right_inv := fun ⟨y, _⟩ => Subtype.ext (e.apply_symm_apply y) }

private lemma isComm_congr {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    (∀ x y : G, x * y = y * x) ↔ (∀ x y : H, x * y = y * x) := by
  constructor
  · intro h x y
    have h1 := h (e.symm x) (e.symm y)
    have h2 := congrArg e h1
    simpa [map_mul] using h2
  · intro h x y
    have h1 := h (e x) (e y)
    have h2 := congrArg e.symm h1
    simpa [map_mul] using h2

private lemma eight_le_g_32 : 8 ≤ Erdos1160.g 32 := by
  classical
  let G0 : FiniteGrp.{0} := FiniteGrp.of (Multiplicative (ZMod 32))
  let G1 : FiniteGrp.{0} := FiniteGrp.of (Multiplicative (ZMod 16 × ZMod 2))
  let G2 : FiniteGrp.{0} := FiniteGrp.of (Multiplicative (ZMod 8 × ZMod 4))
  let G3 : FiniteGrp.{0} := FiniteGrp.of (Multiplicative (ZMod 8 × ZMod 2 × ZMod 2))
  let G4 : FiniteGrp.{0} := FiniteGrp.of (Multiplicative (ZMod 4 × ZMod 4 × ZMod 2))
  let G5 : FiniteGrp.{0} := FiniteGrp.of (Multiplicative (ZMod 4 × ZMod 2 × ZMod 2 × ZMod 2))
  let G6 : FiniteGrp.{0} := FiniteGrp.of (Multiplicative (ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2))
  let G7 : FiniteGrp.{0} := FiniteGrp.of (DihedralGroup 4 × Multiplicative (ZMod 4))
  let gs : Fin 8 → FiniteGrp.{0} := ![G0, G1, G2, G3, G4, G5, G6, G7]
  let mkQ : FiniteGrp.{0} → Quotient (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) :=
    Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0})
  have hcard : ∀ i : Fin 8, Nat.card (gs i) = 32 := by
    intro i
    fin_cases i
    · change Nat.card (Multiplicative (ZMod 32)) = 32
      rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
    · change Nat.card (Multiplicative (ZMod 16 × ZMod 2)) = 32
      rw [Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_zmod, Nat.card_zmod]
    · change Nat.card (Multiplicative (ZMod 8 × ZMod 4)) = 32
      rw [Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_zmod, Nat.card_zmod]
    · change Nat.card (Multiplicative (ZMod 8 × ZMod 2 × ZMod 2)) = 32
      rw [Nat.card_congr Multiplicative.toAdd]; simp only [Nat.card_prod, Nat.card_zmod]
    · change Nat.card (Multiplicative (ZMod 4 × ZMod 4 × ZMod 2)) = 32
      rw [Nat.card_congr Multiplicative.toAdd]; simp only [Nat.card_prod, Nat.card_zmod]
    · change Nat.card (Multiplicative (ZMod 4 × ZMod 2 × ZMod 2 × ZMod 2)) = 32
      rw [Nat.card_congr Multiplicative.toAdd]; simp only [Nat.card_prod, Nat.card_zmod]
    · change Nat.card (Multiplicative (ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2)) = 32
      rw [Nat.card_congr Multiplicative.toAdd]; simp only [Nat.card_prod, Nat.card_zmod]
    · change Nat.card (DihedralGroup 4 × Multiplicative (ZMod 4)) = 32
      rw [Nat.card_prod, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod,
          Nat.card_eq_fintype_card, DihedralGroup.card]
  let inv (G : FiniteGrp.{0}) : Bool × ℕ × ℕ :=
    (decide (∀ x y : G, x * y = y * x),
     Nat.card {x : G // x ^ 2 = 1},
     Nat.card {x : G // x ^ 4 = 1})
  have hinv_eq : ∀ {G H : FiniteGrp.{0}}, mkQ G = mkQ H → inv G = inv H := by
    intro G H h
    obtain ⟨iso⟩ := Quotient.exact h
    obtain ⟨e⟩ := mulEquiv_of_finiteGrp_iso iso
    simp only [inv, Prod.mk.injEq]
    refine ⟨?_, card_pow_eq_one_congr e 2, card_pow_eq_one_congr e 4⟩
    exact decide_eq_decide.mpr (isComm_congr e)
  have hinv_add : ∀ (A : Type) [AddCommGroup A] [Fintype A] [DecidableEq A],
      inv (FiniteGrp.of (Multiplicative A)) =
        (true, Fintype.card {x : A // 2 • x = 0}, Fintype.card {x : A // 4 • x = 0}) := by
    intro A _ _ _
    simp only [inv, Prod.mk.injEq]
    refine ⟨decide_eq_true_iff.mpr
      (fun x y => @mul_comm (Multiplicative A) _ x y), ?_, ?_⟩
    · rw [← Nat.card_eq_fintype_card]
      exact Nat.card_congr
        { toFun := fun x => ⟨Multiplicative.toAdd (x.1 : Multiplicative A),
            (toAdd_pow (α := A) x.1 2).symm.trans
              ((congrArg (Multiplicative.toAdd (α := A)) x.2).trans (toAdd_one (α := A)))⟩
          invFun := fun x => ⟨(Multiplicative.ofAdd x.1 : Multiplicative A),
            (ofAdd_nsmul (α := A) 2 x.1).symm.trans ((congrArg (Multiplicative.ofAdd (α := A)) x.2).trans (ofAdd_zero (α := A)))⟩
          left_inv := fun x => Subtype.ext rfl
          right_inv := fun x => Subtype.ext rfl }
    · rw [← Nat.card_eq_fintype_card]
      exact Nat.card_congr
        { toFun := fun x => ⟨Multiplicative.toAdd (x.1 : Multiplicative A),
            (toAdd_pow (α := A) x.1 4).symm.trans
              ((congrArg (Multiplicative.toAdd (α := A)) x.2).trans (toAdd_one (α := A)))⟩
          invFun := fun x => ⟨(Multiplicative.ofAdd x.1 : Multiplicative A),
            (ofAdd_nsmul (α := A) 4 x.1).symm.trans ((congrArg (Multiplicative.ofAdd (α := A)) x.2).trans (ofAdd_zero (α := A)))⟩
          left_inv := fun x => Subtype.ext rfl
          right_inv := fun x => Subtype.ext rfl }
  have hinv0 : inv G0 = (true, 2, 4) := by rw [hinv_add]; decide
  have hinv1 : inv G1 = (true, 4, 8) := by rw [hinv_add]; decide
  have hinv2 : inv G2 = (true, 4, 16) := by rw [hinv_add]; decide
  have hinv3 : inv G3 = (true, 8, 16) := by rw [hinv_add]; decide
  have hinv4 : inv G4 = (true, 8, 32) := by rw [hinv_add]; decide
  have hinv5 : inv G5 = (true, 16, 32) := by rw [hinv_add]; decide
  have hinv6 : inv G6 = (true, 32, 32) := by rw [hinv_add]; decide
  have hinv7 : (inv G7).1 = false := by
    simp only [inv, decide_eq_false_iff_not]
    intro h
    have h1 := h (DihedralGroup.sr 0, 1) (DihedralGroup.r 1, 1)
    have h2 := congrArg Prod.fst h1
    revert h2
    decide
  let f : Bool × ℕ × ℕ → Fin 8 := fun x =>
    if x.1 = false then 7 else if x.2 = (2, 4) then 0 else if x.2 = (4, 8) then 1
    else if x.2 = (4, 16) then 2 else if x.2 = (8, 16) then 3 else if x.2 = (8, 32) then 4
    else if x.2 = (16, 32) then 5 else 6
  have hkey : ∀ i : Fin 8, f (inv (gs i)) = i := by
    intro i
    fin_cases i
    · exact (congrArg f hinv0).trans (by decide)
    · exact (congrArg f hinv1).trans (by decide)
    · exact (congrArg f hinv2).trans (by decide)
    · exact (congrArg f hinv3).trans (by decide)
    · exact (congrArg f hinv4).trans (by decide)
    · exact (congrArg f hinv5).trans (by decide)
    · exact (congrArg f hinv6).trans (by decide)
    · show f (inv G7) = 7
      simp only [f, hinv7, if_true]
  have hinj : Function.Injective (fun i : Fin 8 => mkQ (gs i)) := by
    intro i j hij
    have hi := hinv_eq hij
    rw [← hkey i, ← hkey j]
    exact congrArg f hi
  have hmaps : Set.MapsTo (fun i : Fin 8 => mkQ (gs i)) Set.univ
      (mkQ '' {G : FiniteGrp.{0} | Nat.card G = 32}) := by
    intro i _
    exact ⟨gs i, hcard i, rfl⟩
  have hle := Set.ncard_le_ncard_of_injOn (fun i : Fin 8 => mkQ (gs i)) hmaps
    (fun i _ j _ h => hinj h) (finite_groups_of_order 32)
  have h8 : (Set.univ : Set (Fin 8)).ncard = 8 := by
    rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  unfold Erdos1160.g
  rw [← h8]
  exact hle

/-! ### Section 2: Higman lower bound for 2-groups -/

private abbrev ValidB (d k : ℕ) (hkd : k ≤ d) : Type :=
  { B : Fin d → Fin d → (Fin k → ZMod 2) //
    (∀ i j : Fin d, j < i → B i j = 0) ∧
    (∀ t : Fin k, B ⟨t.val, lt_of_lt_of_le t.isLt hkd⟩ ⟨t.val, lt_of_lt_of_le t.isLt hkd⟩ =
      Pi.single t 1) }

private structure HigmanGrp {d k : ℕ} {hkd : k ≤ d} (B : ValidB d k hkd) where
  v : Fin d → ZMod 2
  z : Fin k → ZMod 2

private def higmanEquiv {d k : ℕ} {hkd : k ≤ d} (B : ValidB d k hkd) :
    HigmanGrp B ≃ (Fin d → ZMod 2) × (Fin k → ZMod 2) where
  toFun x := (x.v, x.z)
  invFun p := ⟨p.1, p.2⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

private instance higmanFinite {d k : ℕ} {hkd : k ≤ d} (B : ValidB d k hkd) :
    Finite (HigmanGrp B) := Finite.of_equiv _ (higmanEquiv B).symm

private def higmanBilin {d k : ℕ} {hkd : k ≤ d} (B : ValidB d k hkd)
    (v1 v2 : Fin d → ZMod 2) : Fin k → ZMod 2 :=
  ∑ i : Fin d, ∑ j : Fin d, (v1 i * v2 j) • B.1 i j

private lemma higmanBilin_add_left {d k : ℕ} {hkd : k ≤ d} (B : ValidB d k hkd)
    (v1 v2 v3 : Fin d → ZMod 2) :
    higmanBilin B (v1 + v2) v3 = higmanBilin B v1 v3 + higmanBilin B v2 v3 := by
  simp only [higmanBilin, Pi.add_apply, add_mul, add_smul, Finset.sum_add_distrib]

private lemma higmanBilin_add_right {d k : ℕ} {hkd : k ≤ d} (B : ValidB d k hkd)
    (v1 v2 v3 : Fin d → ZMod 2) :
    higmanBilin B v1 (v2 + v3) = higmanBilin B v1 v2 + higmanBilin B v1 v3 := by
  simp only [higmanBilin, Pi.add_apply, mul_add, add_smul, Finset.sum_add_distrib]

private lemma higmanBilin_zero_left {d k : ℕ} {hkd : k ≤ d} (B : ValidB d k hkd)
    (v : Fin d → ZMod 2) : higmanBilin B 0 v = 0 := by
  simp [higmanBilin]

private lemma higmanBilin_zero_right {d k : ℕ} {hkd : k ≤ d} (B : ValidB d k hkd)
    (v : Fin d → ZMod 2) : higmanBilin B v 0 = 0 := by
  simp [higmanBilin]

private lemma zmod2_add_self {α : Type*} (x : α → ZMod 2) : x + x = 0 := by
  ext i
  have : ∀ a : ZMod 2, a + a = 0 := by decide
  exact this (x i)

private instance higmanGroup {d k : ℕ} {hkd : k ≤ d} (B : ValidB d k hkd) :
    Group (HigmanGrp B) where
  mul x y := ⟨x.v + y.v, x.z + y.z + higmanBilin B x.v y.v⟩
  one := ⟨0, 0⟩
  inv x := ⟨x.v, x.z + higmanBilin B x.v x.v⟩
  mul_assoc x y z := by
    change HigmanGrp.mk (x.v + y.v + z.v)
        (x.z + y.z + higmanBilin B x.v y.v + z.z + higmanBilin B (x.v + y.v) z.v) =
      HigmanGrp.mk (x.v + (y.v + z.v))
        (x.z + (y.z + z.z + higmanBilin B y.v z.v) + higmanBilin B x.v (y.v + z.v))
    rw [higmanBilin_add_left, higmanBilin_add_right, add_assoc x.v]
    congr 1
    abel
  one_mul x := by
    change HigmanGrp.mk (0 + x.v) (0 + x.z + higmanBilin B 0 x.v) = x
    rw [higmanBilin_zero_left, zero_add, zero_add, add_zero]
  mul_one x := by
    change HigmanGrp.mk (x.v + 0) (x.z + 0 + higmanBilin B x.v 0) = x
    rw [higmanBilin_zero_right, add_zero, add_zero, add_zero]
  inv_mul_cancel x := by
    change HigmanGrp.mk (x.v + x.v)
      (x.z + higmanBilin B x.v x.v + x.z + higmanBilin B x.v x.v) = HigmanGrp.mk 0 0
    have hz : x.z + higmanBilin B x.v x.v + x.z + higmanBilin B x.v x.v =
        (x.z + x.z) + (higmanBilin B x.v x.v + higmanBilin B x.v x.v) := by abel
    rw [zmod2_add_self, hz, zmod2_add_self, zmod2_add_self, add_zero]

private lemma higmanGrp_card {d k : ℕ} {hkd : k ≤ d} (B : ValidB d k hkd) :
    Nat.card (HigmanGrp B) = 2 ^ (d + k) := by
  have e : HigmanGrp B ≃ (Fin d → ZMod 2) × (Fin k → ZMod 2) :=
    { toFun := fun x => (x.v, x.z)
      invFun := fun p => ⟨p.1, p.2⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_fun, Nat.card_fun,
      Nat.card_zmod, Nat.card_eq_fintype_card, Fintype.card_fin,
      Nat.card_eq_fintype_card, Fintype.card_fin, pow_add]

private lemma higmanGrp_sq {d k : ℕ} {hkd : k ≤ d} (B : ValidB d k hkd) (x : HigmanGrp B) :
    x * x = ⟨0, higmanBilin B x.v x.v⟩ := by
  cases x with
  | mk v z =>
    change HigmanGrp.mk (v + v) (z + z + higmanBilin B v v) = HigmanGrp.mk 0 (higmanBilin B v v)
    rw [zmod2_add_self v, zmod2_add_self z, zero_add]

private lemma higmanGrp_comm {d k : ℕ} {hkd : k ≤ d} (B : ValidB d k hkd) (x y : HigmanGrp B) :
    x * y * x⁻¹ * y⁻¹ = ⟨0, higmanBilin B x.v y.v + higmanBilin B y.v x.v⟩ := by
  cases x with
  | mk v1 z1 =>
  cases y with
  | mk v2 z2 =>
    change HigmanGrp.mk (v1 + v2 + v1 + v2) (z1 + z2 + higmanBilin B v1 v2 +
        (z1 + higmanBilin B v1 v1) + higmanBilin B (v1 + v2) v1 + (z2 + higmanBilin B v2 v2) +
        higmanBilin B (v1 + v2 + v1) v2) = _
    have h1 : (v1 + v2 + v1) = v2 := by
      rw [add_right_comm v1 v2 v1, zmod2_add_self v1, zero_add]
    have h4 : z1 + z2 + higmanBilin B v1 v2 + (z1 + higmanBilin B v1 v1) +
        higmanBilin B (v1 + v2) v1 + (z2 + higmanBilin B v2 v2) + higmanBilin B v2 v2 =
        (z1 + z1) + (z2 + z2) + (higmanBilin B v1 v1 + higmanBilin B v1 v1) +
        (higmanBilin B v2 v2 + higmanBilin B v2 v2) +
        (higmanBilin B v1 v2 + higmanBilin B v2 v1) := by
      rw [higmanBilin_add_left]
      abel
    rw [h1, zmod2_add_self v2, h4]
    simp only [zmod2_add_self, zero_add]

private lemma higmanBilin_single {d k : ℕ} {hkd : k ≤ d} (B : ValidB d k hkd) (i j : Fin d) :
    higmanBilin B (Pi.single i 1) (Pi.single j 1) = B.1 i j := by
  unfold higmanBilin
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hbj
      simp [Pi.single_eq_of_ne hbj]
    · intro hj; exact (hj (Finset.mem_univ j)).elim
  · intro a _ hai
    refine Finset.sum_eq_zero fun b _ => ?_
    simp [Pi.single_eq_of_ne hai]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

private lemma higman_zero_mul {d k : ℕ} {hkd : k ≤ d} (B : ValidB d k hkd)
    (z1 z2 : Fin k → ZMod 2) :
    (⟨0, z1⟩ : HigmanGrp B) * ⟨0, z2⟩ = ⟨0, z1 + z2⟩ := by
  change HigmanGrp.mk (0 + 0) (z1 + z2 + higmanBilin B 0 0) = _
  simp [higmanBilin_zero_left]

private lemma higman_fiber_inj {d k : ℕ} {hkd : k ≤ d} (B1 : ValidB d k hkd) :
    ∃ f : { B2 : ValidB d k hkd // Nonempty (HigmanGrp B2 ≃* HigmanGrp B1) } →
        { M : (Fin d → ZMod 2) →ₗ[ZMod 2] (Fin d → ZMod 2) // Function.Injective M },
      Function.Injective f := by
  classical
  let e_of : ∀ B2 : ValidB d k hkd, Nonempty (HigmanGrp B2 ≃* HigmanGrp B1) →
      (HigmanGrp B2 ≃* HigmanGrp B1) := fun _ h => Classical.choice h
  let M_of (B2 : ValidB d k hkd) (ψ : HigmanGrp B2 ≃* HigmanGrp B1) :
      (Fin d → ZMod 2) →ₗ[ZMod 2] (Fin d → ZMod 2) :=
    { toFun := fun c => ∑ i, c i • (ψ ⟨Pi.single i 1, 0⟩).v
      map_add' := by
        intro x y
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := by
        intro r x
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, Finset.smul_sum] }
  have hM_single : ∀ (B2 : ValidB d k hkd) (ψ : HigmanGrp B2 ≃* HigmanGrp B1) (i : Fin d),
      M_of B2 ψ (Pi.single i 1) = (ψ ⟨Pi.single i 1, 0⟩).v := by
    intro B2 ψ i
    change ∑ j, (Pi.single i (1 : ZMod 2) : Fin d → ZMod 2) j • (ψ ⟨Pi.single j 1, 0⟩).v = _
    rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hb
      simp [Pi.single_eq_of_ne hb]
    · intro h
      exact (h (Finset.mem_univ i)).elim
  have hpsi_z : ∀ (B2 : ValidB d k hkd) (ψ : HigmanGrp B2 ≃* HigmanGrp B1) (z : Fin k → ZMod 2),
      ψ ⟨0, z⟩ = ⟨0, ∑ t : Fin k, z t •
        higmanBilin B1 (M_of B2 ψ (Pi.single ⟨t.val, lt_of_lt_of_le t.isLt hkd⟩ 1))
                       (M_of B2 ψ (Pi.single ⟨t.val, lt_of_lt_of_le t.isLt hkd⟩ 1))⟩ := by
    intro B2 ψ z
    have hwt : ∀ t : Fin k,
        ψ ⟨0, Pi.single t 1⟩ = ⟨0, higmanBilin B1
          (M_of B2 ψ (Pi.single ⟨t.val, lt_of_lt_of_le t.isLt hkd⟩ 1))
          (M_of B2 ψ (Pi.single ⟨t.val, lt_of_lt_of_le t.isLt hkd⟩ 1))⟩ := by
      intro t
      let idx : Fin d := ⟨t.val, lt_of_lt_of_le t.isLt hkd⟩
      have hsq : (⟨Pi.single idx 1, 0⟩ : HigmanGrp B2) * ⟨Pi.single idx 1, 0⟩ = ⟨0, Pi.single t 1⟩ := by
        rw [higmanGrp_sq, higmanBilin_single, B2.2.2 t]
      rw [← hsq, map_mul, higmanGrp_sq, hM_single]
    have hsum_z : ∀ (S : Finset (Fin k)) (z : Fin k → ZMod 2),
        ψ ⟨0, ∑ t ∈ S, z t • Pi.single t 1⟩ =
          ⟨0, ∑ t ∈ S, z t • higmanBilin B1
            (M_of B2 ψ (Pi.single ⟨t.val, lt_of_lt_of_le t.isLt hkd⟩ 1))
            (M_of B2 ψ (Pi.single ⟨t.val, lt_of_lt_of_le t.isLt hkd⟩ 1))⟩ := by
      intro S z
      induction S using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        exact map_one ψ
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, ← higman_zero_mul, map_mul, ih]
        have ha_term : ψ ⟨0, z a • Pi.single a 1⟩ =
            ⟨0, z a • higmanBilin B1
              (M_of B2 ψ (Pi.single ⟨a.val, lt_of_lt_of_le a.isLt hkd⟩ 1))
              (M_of B2 ψ (Pi.single ⟨a.val, lt_of_lt_of_le a.isLt hkd⟩ 1))⟩ := by
          have hz2 : z a = 0 ∨ z a = 1 := by
            exact (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) (z a)
          rcases hz2 with h0 | h1
          · simp only [h0, zero_smul]
            exact map_one ψ
          · simp only [h1, one_smul]
            exact hwt a
        rw [ha_term, higman_zero_mul]
    have hdecomp : z = ∑ t : Fin k, z t • Pi.single t (1 : ZMod 2) := by
      ext t
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hdecomp]
    exact hsum_z Finset.univ z
  have hM_inj : ∀ (B2 : ValidB d k hkd) (ψ : HigmanGrp B2 ≃* HigmanGrp B1),
      Function.Injective (M_of B2 ψ) := by
    intro B2 ψ
    rw [injective_iff_map_eq_zero]
    intro c hc
    let L : (Fin k → ZMod 2) → (Fin k → ZMod 2) := fun z =>
      ∑ t : Fin k, z t •
        higmanBilin B1 (M_of B2 ψ (Pi.single ⟨t.val, lt_of_lt_of_le t.isLt hkd⟩ 1))
                       (M_of B2 ψ (Pi.single ⟨t.val, lt_of_lt_of_le t.isLt hkd⟩ 1))
    have hL_inj : Function.Injective L := by
      intro z1 z2 hz
      have h1 : ψ ⟨0, z1⟩ = ψ ⟨0, z2⟩ := by rw [hpsi_z, hpsi_z]; exact congrArg (HigmanGrp.mk 0) hz
      exact congrArg HigmanGrp.z (ψ.injective h1)
    have hL_surj : Function.Surjective L := Finite.injective_iff_surjective.mp hL_inj
    have hfst_mul : ∀ x y : HigmanGrp B1, (x * y).v = x.v + y.v := fun _ _ => rfl
    have hprod_v : ∀ (S : Finset (Fin d)),
        ∃ z0 : Fin k → ZMod 2,
          (ψ ⟨∑ i ∈ S, c i • Pi.single i 1, z0⟩).v =
            ∑ i ∈ S, c i • (ψ ⟨Pi.single i 1, 0⟩).v := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
        refine ⟨0, ?_⟩
        simp only [Finset.sum_empty]
        change (ψ 1).v = 0
        rw [map_one]; rfl
      | insert a s ha ih =>
        obtain ⟨z0, hz0⟩ := ih
        have ha_term : c a = 0 ∨ c a = 1 := by
          exact (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) (c a)
        rcases ha_term with h0 | h1
        · refine ⟨z0, ?_⟩
          simp [Finset.sum_insert ha, h0, hz0]
        · refine ⟨z0 + higmanBilin B2 (Pi.single a 1) (∑ i ∈ s, c i • Pi.single i 1), ?_⟩
          have hmul : (⟨Pi.single a 1, 0⟩ : HigmanGrp B2) * ⟨∑ i ∈ s, c i • Pi.single i 1, z0⟩ =
              ⟨∑ i ∈ insert a s, c i • Pi.single i 1,
                z0 + higmanBilin B2 (Pi.single a 1) (∑ i ∈ s, c i • Pi.single i 1)⟩ := by
            change HigmanGrp.mk (Pi.single a 1 + _) (0 + z0 + _) = _
            rw [Finset.sum_insert ha, h1, one_smul, zero_add]
          rw [← hmul, map_mul, hfst_mul, hz0, Finset.sum_insert ha, h1, one_smul]
    obtain ⟨z0, hz0⟩ := hprod_v Finset.univ
    have hdecomp_c : ∑ i : Fin d, c i • Pi.single i (1 : ZMod 2) = c := by
      ext i; simp [Finset.sum_apply, Pi.single_apply]
    have hM_c : ∑ i : Fin d, c i • (ψ ⟨Pi.single i 1, 0⟩).v = M_of B2 ψ c := by
      conv_rhs => rw [← hdecomp_c]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, hM_single]
    rw [hdecomp_c, hM_c, hc] at hz0
    obtain ⟨z', hz'⟩ := hL_surj (ψ ⟨c, z0⟩).z
    have heq : ψ ⟨c, z0⟩ = ψ ⟨0, z'⟩ := by
      rw [hpsi_z]
      change _ = HigmanGrp.mk 0 (L z')
      rw [hz']
      cases h : ψ ⟨c, z0⟩ with
      | mk v z =>
        rw [h] at hz0
        change v = 0 at hz0
        rw [hz0]
    exact congrArg HigmanGrp.v (ψ.injective heq)
  refine ⟨fun ⟨B2, h⟩ => ⟨M_of B2 (e_of B2 h), hM_inj B2 (e_of B2 h)⟩, ?_⟩
  rintro ⟨B2, h2⟩ ⟨B3, h3⟩ hMeq
  have hM : M_of B2 (e_of B2 h2) = M_of B3 (e_of B3 h3) := congrArg Subtype.val hMeq
  apply Subtype.ext
  apply Subtype.ext
  funext i j
  let ψ2 := e_of B2 h2
  let ψ3 := e_of B3 h3
  let L : (Fin k → ZMod 2) → (Fin k → ZMod 2) := fun z =>
    ∑ t : Fin k, z t •
      higmanBilin B1 (M_of B2 ψ2 (Pi.single ⟨t.val, lt_of_lt_of_le t.isLt hkd⟩ 1))
                     (M_of B2 ψ2 (Pi.single ⟨t.val, lt_of_lt_of_le t.isLt hkd⟩ 1))
  have hL_inj : Function.Injective L := by
    intro z1 z2 hz
    have h1 : ψ2 ⟨0, z1⟩ = ψ2 ⟨0, z2⟩ := by rw [hpsi_z, hpsi_z]; exact congrArg (HigmanGrp.mk 0) hz
    exact congrArg HigmanGrp.z (ψ2.injective h1)
  have hL_2 : ∀ z, (ψ2 ⟨0, z⟩).z = L z := fun z => congrArg HigmanGrp.z (hpsi_z B2 ψ2 z)
  have hL_3 : ∀ z, (ψ3 ⟨0, z⟩).z = L z := fun z => by
    have := congrArg HigmanGrp.z (hpsi_z B3 ψ3 z)
    rw [← hM] at this
    exact this
  rcases lt_trichotomy i j with hij | rfl | hji
  · apply hL_inj
    rw [← hL_2, ← hL_3]
    have h2c : (⟨Pi.single i 1, 0⟩ : HigmanGrp B2) * ⟨Pi.single j 1, 0⟩ *
        (⟨Pi.single i 1, 0⟩ : HigmanGrp B2)⁻¹ * (⟨Pi.single j 1, 0⟩ : HigmanGrp B2)⁻¹ =
        ⟨0, B2.1 i j⟩ := by
      rw [higmanGrp_comm, higmanBilin_single, higmanBilin_single, B2.2.1 j i hij, add_zero]
    have h3c : (⟨Pi.single i 1, 0⟩ : HigmanGrp B3) * ⟨Pi.single j 1, 0⟩ *
        (⟨Pi.single i 1, 0⟩ : HigmanGrp B3)⁻¹ * (⟨Pi.single j 1, 0⟩ : HigmanGrp B3)⁻¹ =
        ⟨0, B3.1 i j⟩ := by
      rw [higmanGrp_comm, higmanBilin_single, higmanBilin_single, B3.2.1 j i hij, add_zero]
    rw [← h2c, ← h3c, map_mul, map_mul, map_mul, map_inv, map_inv,
        map_mul, map_mul, map_mul, map_inv, map_inv,
        higmanGrp_comm, higmanGrp_comm]
    simp only [← hM_single]
    rw [show M_of B2 ψ2 = M_of B3 ψ3 from hM]
  · apply hL_inj
    rw [← hL_2, ← hL_3]
    have h2s : (⟨Pi.single i 1, 0⟩ : HigmanGrp B2) * ⟨Pi.single i 1, 0⟩ = ⟨0, B2.1 i i⟩ := by
      rw [higmanGrp_sq, higmanBilin_single]
    have h3s : (⟨Pi.single i 1, 0⟩ : HigmanGrp B3) * ⟨Pi.single i 1, 0⟩ = ⟨0, B3.1 i i⟩ := by
      rw [higmanGrp_sq, higmanBilin_single]
    rw [← h2s, ← h3s, map_mul, map_mul, higmanGrp_sq, higmanGrp_sq]
    simp only [← hM_single]
    rw [show M_of B2 ψ2 = M_of B3 ψ3 from hM]
  · rw [B2.2.1 i j hji, B3.2.1 i j hji]

private lemma card_validB {d k : ℕ} (hkd : k ≤ d) :
    Nat.card (ValidB d k hkd) = 2 ^ (k * (d * (d + 1) / 2 - k)) := by
  classical
  let idxSet : Finset (Fin d × Fin d) :=
    Finset.univ.filter (fun p => p.1 ≤ p.2 ∧ ¬ (p.1 = p.2 ∧ p.1.val < k))
  let e : ValidB d k hkd ≃ (idxSet → (Fin k → ZMod 2)) :=
    { toFun := fun B p => B.1 p.1.1 p.1.2
      invFun := fun f =>
        ⟨fun i j =>
          if h1 : j < i then 0
          else if h2 : i = j ∧ i.val < k then Pi.single ⟨i.val, h2.2⟩ 1
          else f ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp h1, h2⟩⟩,
         ⟨fun i j hij => by simp [hij],
          fun t => by
            have h1 : ¬ (⟨t.val, lt_of_lt_of_le t.isLt hkd⟩ : Fin d) < ⟨t.val, lt_of_lt_of_le t.isLt hkd⟩ := lt_irrefl _
            simp [h1, t.isLt]⟩⟩
      left_inv := fun B => by
        apply Subtype.ext
        funext i j
        dsimp only
        split_ifs with h1 h2
        · exact (B.2.1 i j h1).symm
        · rcases h2 with ⟨rfl, hlt⟩
          exact (B.2.2 ⟨i.val, hlt⟩).symm
        · rfl
      right_inv := fun f => by
        funext ⟨⟨i, j⟩, hp⟩
        obtain ⟨_, hle, hnot⟩ := Finset.mem_filter.mp hp
        have h1 : ¬ j < i := not_lt.mpr hle
        simp [h1, hnot] }
  have hcard_idx : idxSet.card = d * (d + 1) / 2 - k := by
    let upper : Finset (Fin d × Fin d) := Finset.univ.filter (fun p => p.1 ≤ p.2)
    let fixed : Finset (Fin d × Fin d) := Finset.univ.filter (fun p => p.1 = p.2 ∧ p.1.val < k)
    have hsub : fixed ⊆ upper := by
      intro p hp
      obtain ⟨_, heq, _⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_eq heq⟩
    have hsdiff : idxSet = upper \ fixed := by
      ext p
      simp [idxSet, upper, fixed]
    have hfixed : fixed.card = k := by
      have ef : Fin k ≃ fixed :=
        { toFun := fun t => ⟨(⟨t.val, lt_of_lt_of_le t.isLt hkd⟩, ⟨t.val, lt_of_lt_of_le t.isLt hkd⟩),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, t.isLt⟩⟩
          invFun := fun p => ⟨p.1.1.val, (Finset.mem_filter.mp p.2).2.2⟩
          left_inv := fun t => Fin.ext rfl
          right_inv := fun p => by
            obtain ⟨⟨i, j⟩, hp⟩ := p
            obtain ⟨_, heq, _⟩ := Finset.mem_filter.mp hp
            have heq' : i = j := heq
            subst heq'
            rfl }
      rw [← Fintype.card_coe, ← Fintype.card_congr ef, Fintype.card_fin]
    have hupper : upper.card = d * (d + 1) / 2 := by
      have hbi : upper.card = ∑ i : Fin d, (Finset.univ.filter (fun j : Fin d => i ≤ j)).card := by
        simp only [upper, Finset.card_filter, Fintype.sum_prod_type]
      rw [hbi]
      have hrow : ∀ i : Fin d, (Finset.univ.filter (fun j : Fin d => i ≤ j)).card = d - i.val := by
        intro i
        have er : Fin (d - i.val) ≃ {j : Fin d // i ≤ j} :=
          { toFun := fun t => ⟨⟨i.val + t.val, by omega⟩, by change i.val ≤ i.val + t.val; omega⟩
            invFun := fun j => ⟨j.1.val - i.val, by have := j.1.isLt; have : i.val ≤ j.1.val := j.2; omega⟩
            left_inv := fun t => Fin.ext (by simp)
            right_inv := fun j => Subtype.ext (Fin.ext (by have : i.val ≤ j.1.val := j.2; dsimp; omega)) }
        rw [← Fintype.card_subtype, ← Fintype.card_congr er, Fintype.card_fin]
      simp_rw [hrow]
      have hsum : ∑ i : Fin d, (d - i.val) = ∑ i ∈ Finset.range d, (i + 1) := by
        rw [Fin.sum_univ_eq_sum_range (fun n => d - n)]
        rw [← Finset.sum_range_reflect]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi' := Finset.mem_range.mp hi
        omega
      rw [hsum]
      clear hsum hrow hbi hfixed hsdiff hsub fixed upper e idxSet hkd k
      induction d with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, ih]
        have h2 : 2 ∣ n * (n + 1) := Nat.even_mul_succ_self n |>.two_dvd
        rw [show (n + 1) * (n + 1 + 1) = n * (n + 1) + 2 * (n + 1) by ring]
        omega
    rw [hsdiff, Finset.card_sdiff_of_subset hsub, hupper, hfixed]
  rw [Nat.card_congr e, Nat.card_fun, Nat.card_fun, Nat.card_zmod,
      Nat.card_eq_fintype_card, Fintype.card_fin,
      Nat.card_eq_fintype_card, Fintype.card_coe, hcard_idx, ← pow_mul]

private lemma lin_emb_inj (r n : ℕ) :
    Function.Injective (fun (M : (Fin r → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2)) (i : Fin r) =>
      M (Pi.single i 1)) := by
  intro M1 M2 h
  apply LinearMap.pi_ext'
  intro i
  apply LinearMap.ext_ring
  exact congrFun h i

private instance lin_finite (r n : ℕ) :
    Finite ((Fin r → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2)) :=
  Finite.of_injective _ (lin_emb_inj r n)

private lemma inj_lin_emb_inj (d : ℕ) :
    Function.Injective (fun (M : { M : (Fin d → ZMod 2) →ₗ[ZMod 2] (Fin d → ZMod 2) //
      Function.Injective M }) (i : Fin d) => M.1 (Pi.single i 1)) :=
  (lin_emb_inj d d).comp Subtype.val_injective

private lemma card_inj_lin_le_pow (d : ℕ) :
    Nat.card { M : (Fin d → ZMod 2) →ₗ[ZMod 2] (Fin d → ZMod 2) // Function.Injective M } ≤
      2 ^ (d * d) := by
  have hle := Nat.card_le_card_of_injective _ (inj_lin_emb_inj d)
  have hcard : Nat.card (Fin d → Fin d → ZMod 2) = 2 ^ (d * d) := by
    rw [Nat.card_fun, Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card, Fintype.card_fin,
      ← pow_mul]
  rwa [hcard] at hle

private lemma higman_lower_bound {d k : ℕ} (hkd : k ≤ d) :
    2 ^ (k * (d * (d + 1) / 2 - k)) ≤
      Nat.card { M : (Fin d → ZMod 2) →ₗ[ZMod 2] (Fin d → ZMod 2) // Function.Injective M } *
        Erdos1160.g (2 ^ (d + k)) := by
  classical
  let mkQ : FiniteGrp.{0} → Quotient (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) :=
    Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0})
  let Φ : ValidB d k hkd → Quotient (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) :=
    fun B => mkQ (FiniteGrp.of (HigmanGrp B))
  let S : Set (Quotient (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0})) :=
    mkQ '' {G : FiniteGrp.{0} | Nat.card G = 2 ^ (d + k)}
  have hmaps : ∀ B : ValidB d k hkd, Φ B ∈ S := fun B =>
    ⟨FiniteGrp.of (HigmanGrp B), higmanGrp_card B, rfl⟩
  let Sfin : Finset (Quotient (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0})) :=
    (finite_groups_of_order (2 ^ (d + k))).toFinset
  have hcard_Sfin : Sfin.card = Erdos1160.g (2 ^ (d + k)) := by
    exact (Set.ncard_eq_toFinset_card _ _).symm
  let Mbound := Nat.card { M : (Fin d → ZMod 2) →ₗ[ZMod 2] (Fin d → ZMod 2) // Function.Injective M }
  have hfiber : ∀ c ∈ Sfin, (Finset.univ.filter (fun B : ValidB d k hkd => Φ B = c)).card ≤ Mbound := by
    intro c _
    by_cases hne : (Finset.univ.filter (fun B : ValidB d k hkd => Φ B = c)).Nonempty
    · obtain ⟨B1, hB1⟩ := hne
      have hc1 : Φ B1 = c := (Finset.mem_filter.mp hB1).2
      obtain ⟨f, hf⟩ := higman_fiber_inj B1
      let g : { B2 : ValidB d k hkd // Φ B2 = c } →
          { M : (Fin d → ZMod 2) →ₗ[ZMod 2] (Fin d → ZMod 2) // Function.Injective M } :=
        fun ⟨B2, hB2⟩ => f ⟨B2, by
          have heq : Φ B2 = Φ B1 := hB2.trans hc1.symm
          obtain ⟨iso⟩ := Quotient.exact heq
          exact mulEquiv_of_finiteGrp_iso iso⟩
      have hg : Function.Injective g := by
        intro ⟨B2, hB2⟩ ⟨B3, hB3⟩ h
        have h' : B2 = B3 := congrArg Subtype.val (hf h)
        exact Subtype.ext h'
      rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
      exact Nat.card_le_card_of_injective g hg
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
      exact Nat.zero_le _
  have hsum : Fintype.card (ValidB d k hkd) =
      ∑ c ∈ Sfin, (Finset.univ.filter (fun B : ValidB d k hkd => Φ B = c)).card := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := Φ) (t := Sfin)
      (fun B _ => (Set.Finite.mem_toFinset _).mpr (hmaps B))]
  have hle : Fintype.card (ValidB d k hkd) ≤ Sfin.card * Mbound := by
    rw [hsum]
    calc
      ∑ c ∈ Sfin, (Finset.univ.filter (fun B : ValidB d k hkd => Φ B = c)).card
          ≤ ∑ _c ∈ Sfin, Mbound := Finset.sum_le_sum hfiber
      _ = Sfin.card * Mbound := by simp
  rw [← Nat.card_eq_fintype_card, card_validB hkd, hcard_Sfin, mul_comm (Erdos1160.g _)] at hle
  exact hle

private def extZero (r : ℕ) : (Fin r → ZMod 2) →ₗ[ZMod 2] (Fin (r + 1) → ZMod 2) where
  toFun v := Fin.snoc v 0
  map_add' v1 v2 := by
    ext i
    refine Fin.lastCases ?_ ?_ i <;> simp
  map_smul' c v := by
    ext i
    refine Fin.lastCases ?_ ?_ i <;> simp

private lemma extZero_inj (r : ℕ) : Function.Injective (extZero r) := by
  intro v1 v2 h
  ext i
  have hi := congrFun h (Fin.castSucc i)
  simpa [extZero] using hi

private lemma card_inj_lin_fin4 :
    Nat.card { M : (Fin 4 → ZMod 2) →ₗ[ZMod 2] (Fin 4 → ZMod 2) // Function.Injective M } ≤ 20160 := by
  classical
  have hgen : ∀ r : ℕ, r ≤ 4 →
      Nat.card { M : (Fin r → ZMod 2) →ₗ[ZMod 2] (Fin 4 → ZMod 2) // Function.Injective M } ≤
        ∏ i ∈ Finset.range r, (16 - 2 ^ i) := by
    intro r hr
    induction r with
    | zero =>
      simp only [Finset.range_zero, Finset.prod_empty]
      have : Subsingleton { M : (Fin 0 → ZMod 2) →ₗ[ZMod 2] (Fin 4 → ZMod 2) // Function.Injective M } := by
        constructor
        intro a b
        apply Subtype.ext
        apply LinearMap.pi_ext'
        intro i
        exact i.elim0
      exact Finite.card_le_one_iff_subsingleton.mpr this
    | succ r ih =>
      haveI : Fintype { M : (Fin (r + 1) → ZMod 2) →ₗ[ZMod 2] (Fin 4 → ZMod 2) // Function.Injective M } := Fintype.ofFinite _
      haveI : Fintype { M : (Fin r → ZMod 2) →ₗ[ZMod 2] (Fin 4 → ZMod 2) // Function.Injective M } := Fintype.ofFinite _
      let res : { M : (Fin (r + 1) → ZMod 2) →ₗ[ZMod 2] (Fin 4 → ZMod 2) // Function.Injective M } → { M : (Fin r → ZMod 2) →ₗ[ZMod 2] (Fin 4 → ZMod 2) // Function.Injective M } := fun ⟨M, hM⟩ => ⟨M.comp (extZero r), hM.comp (extZero_inj r)⟩
      have hfib : ∀ M0 : { M : (Fin r → ZMod 2) →ₗ[ZMod 2] (Fin 4 → ZMod 2) // Function.Injective M },
          (Finset.univ.filter (fun M : { M : (Fin (r + 1) → ZMod 2) →ₗ[ZMod 2] (Fin 4 → ZMod 2) // Function.Injective M } => res M = M0)).card ≤ 16 - 2 ^ r := by
        intro M0
        let compl : Finset (Fin 4 → ZMod 2) := Finset.univ \ Finset.univ.image M0.1
        have hcompl_card : compl.card = 16 - 2 ^ r := by
          have himg : (Finset.univ.image M0.1).card = 2 ^ r := by
            rw [Finset.card_image_of_injective _ M0.2, Finset.card_univ, Fintype.card_fun,
                ZMod.card, Fintype.card_fin]
          have huniv : (Finset.univ : Finset (Fin 4 → ZMod 2)).card = 16 := by
            rw [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]; norm_num
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), huniv, himg]
        let toC : { M : { M : (Fin (r + 1) → ZMod 2) →ₗ[ZMod 2] (Fin 4 → ZMod 2) // Function.Injective M } // res M = M0 } → compl := fun ⟨M, hM⟩ =>
          ⟨M.1 (Pi.single (Fin.last r) 1), by
            rw [Finset.mem_sdiff]
            refine ⟨Finset.mem_univ _, ?_⟩
            intro hmem
            obtain ⟨u, _, hu⟩ := Finset.mem_image.mp hmem
            have hM0 : M0.1 u = M.1 (extZero r u) := by
              have := congrArg (fun f : { M : (Fin r → ZMod 2) →ₗ[ZMod 2] (Fin 4 → ZMod 2) // Function.Injective M } => f.1 u) hM
              exact this.symm
            rw [hM0] at hu
            have heq := M.2 hu
            have hlast := congrFun heq (Fin.last r)
            simp [extZero] at hlast⟩
        have htoC_inj : Function.Injective toC := by
          intro ⟨M1, hM1⟩ ⟨M2, hM2⟩ heq
          have hlast : M1.1 (Pi.single (Fin.last r) 1) = M2.1 (Pi.single (Fin.last r) 1) :=
            congrArg Subtype.val heq
          apply Subtype.ext
          apply Subtype.ext
          apply LinearMap.ext
          intro v
          have hv : v = extZero r (fun i => v (Fin.castSucc i)) +
              v (Fin.last r) • Pi.single (Fin.last r) (1 : ZMod 2) := by
            ext i
            refine Fin.lastCases ?_ ?_ i
            · simp [extZero]
            · intro j
              simp [extZero, Pi.single_eq_of_ne (Fin.castSucc_ne_last j)]
          conv_lhs => rw [hv]
          conv_rhs => rw [hv]
          rw [map_add, map_add, map_smul, map_smul, hlast]
          have h1 : M1.1 (extZero r (fun i => v (Fin.castSucc i))) =
              M0.1 (fun i => v (Fin.castSucc i)) := congrArg (fun f : { M : (Fin r → ZMod 2) →ₗ[ZMod 2] (Fin 4 → ZMod 2) // Function.Injective M } => f.1 _) hM1
          have h2 : M2.1 (extZero r (fun i => v (Fin.castSucc i))) =
              M0.1 (fun i => v (Fin.castSucc i)) := congrArg (fun f : { M : (Fin r → ZMod 2) →ₗ[ZMod 2] (Fin 4 → ZMod 2) // Function.Injective M } => f.1 _) hM2
          rw [h1, h2]
        rw [← Fintype.card_subtype, ← hcompl_card, ← Fintype.card_coe]
        exact Fintype.card_le_of_injective toC htoC_inj
      have hsum : Fintype.card { M : (Fin (r + 1) → ZMod 2) →ₗ[ZMod 2] (Fin 4 → ZMod 2) // Function.Injective M } =
          ∑ M0 : { M : (Fin r → ZMod 2) →ₗ[ZMod 2] (Fin 4 → ZMod 2) // Function.Injective M }, (Finset.univ.filter (fun M : { M : (Fin (r + 1) → ZMod 2) →ₗ[ZMod 2] (Fin 4 → ZMod 2) // Function.Injective M } => res M = M0)).card := by
        rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := res) (t := Finset.univ)
          (fun _ _ => Finset.mem_univ _)]
      have hstep : Fintype.card { M : (Fin (r + 1) → ZMod 2) →ₗ[ZMod 2] (Fin 4 → ZMod 2) // Function.Injective M } ≤ Fintype.card { M : (Fin r → ZMod 2) →ₗ[ZMod 2] (Fin 4 → ZMod 2) // Function.Injective M } * (16 - 2 ^ r) := by
        rw [hsum]
        calc
          ∑ M0 : { M : (Fin r → ZMod 2) →ₗ[ZMod 2] (Fin 4 → ZMod 2) // Function.Injective M }, (Finset.univ.filter (fun M : { M : (Fin (r + 1) → ZMod 2) →ₗ[ZMod 2] (Fin 4 → ZMod 2) // Function.Injective M } => res M = M0)).card
              ≤ ∑ _M0 : { M : (Fin r → ZMod 2) →ₗ[ZMod 2] (Fin 4 → ZMod 2) // Function.Injective M }, (16 - 2 ^ r) := Finset.sum_le_sum (fun M0 _ => hfib M0)
          _ = Fintype.card { M : (Fin r → ZMod 2) →ₗ[ZMod 2] (Fin 4 → ZMod 2) // Function.Injective M } * (16 - 2 ^ r) := by simp
      rw [Nat.card_eq_fintype_card, Finset.prod_range_succ]
      have ih' := ih (Nat.le_of_succ_le hr)
      rw [Nat.card_eq_fintype_card] at ih'
      exact hstep.trans (Nat.mul_le_mul_right _ ih')
  have h4 := hgen 4 le_rfl
  have hprod : ∏ i ∈ Finset.range 4, (16 - 2 ^ i) = 20160 := by decide
  rwa [hprod] at h4

private lemma g_128_ge_105 : 105 ≤ Erdos1160.g 128 := by
  have h := higman_lower_bound (d := 4) (k := 3) (by decide)
  have hM := card_inj_lin_fin4
  have h21 : 2 ^ (3 * (4 * (4 + 1) / 2 - 3)) = 2 ^ 21 := by decide
  have h128 : 2 ^ (4 + 3) = 128 := by decide
  rw [h21, h128] at h
  have hmul : 2 ^ 21 ≤ 20160 * Erdos1160.g 128 := h.trans (Nat.mul_le_mul_right _ hM)
  omega

/-! ### Section 3: Sylow + Semidirect Product upper bound -/

private lemma card_pow_eq_one_le_of_cyclic {C : Type*} [Group C] [Finite C] [IsCyclic C]
    {q : ℕ} (hq : 0 < q) :
    Nat.card {c : C // c ^ q = 1} ≤ q := by
  classical
  haveI := Fintype.ofFinite C
  have h := IsCyclic.card_pow_eq_one_le (α := C) hq
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact h

private lemma card_hom_to_cyclic_le_of_comm {A : Type u} {C : Type v} [CommGroup A] [Finite A]
    [CommGroup C] [Finite C] [IsCyclic C] :
    Nat.card (A →* C) ≤ Nat.card A := by
  classical
  suffices ∀ n : ℕ, ∀ (A : Type u) [CommGroup A] [Finite A], Nat.card A = n →
      Nat.card (A →* C) ≤ n from this (Nat.card A) A rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro A _ _ hA
    have hpos : 0 < n := hA ▸ Nat.card_pos
    by_cases hn1 : n ≤ 1
    · have : Subsingleton A := (Nat.card_eq_one_iff_unique.mp (by omega : Nat.card A = 1)).1
      haveI : Finite (A →* C) := Finite.of_injective _ DFunLike.coe_injective
      have : Subsingleton (A →* C) :=
        ⟨fun f g => by ext x; rw [Subsingleton.elim x 1, map_one, map_one]⟩
      exact (Finite.card_le_one_iff_subsingleton.mpr this).trans (by omega)
    · let q := n.minFac
      have hq : q.Prime := Nat.minFac_prime (by omega)
      have : Fact q.Prime := ⟨hq⟩
      have hqdvd : q ∣ Nat.card A := hA ▸ Nat.minFac_dvd n
      obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' q hqdvd
      let H : Subgroup A := Subgroup.zpowers x
      have hHcard : Nat.card H = q := by rw [Nat.card_zpowers, hx]
      have hQmul : Nat.card (A ⧸ H) * q = n := by
        rw [← hHcard, ← hA, ← Subgroup.index_eq_card, mul_comm]
        exact Subgroup.card_mul_index H
      have hQlt : Nat.card (A ⧸ H) < n := by
        have hqp : 1 < q := hq.one_lt
        have hQpos : 0 < Nat.card (A ⧸ H) := Nat.card_pos
        nlinarith
      have hQle : Nat.card (A ⧸ H →* C) ≤ Nat.card (A ⧸ H) :=
        ih (Nat.card (A ⧸ H)) hQlt (A ⧸ H) rfl
      have hHhom : Nat.card (H →* C) ≤ q := by
        let ev : (H →* C) → {c : C // c ^ q = 1} := fun f =>
          ⟨f ⟨x, Subgroup.mem_zpowers x⟩, by
            rw [← map_pow]
            have : (⟨x, Subgroup.mem_zpowers x⟩ : H) ^ q = 1 := by
              apply Subtype.ext
              change x ^ q = 1
              rw [← hx, pow_orderOf_eq_one]
            rw [this, map_one]⟩
        have hev_inj : Function.Injective ev := by
          intro f1 f2 hf
          have hx_eq : f1 ⟨x, Subgroup.mem_zpowers x⟩ = f2 ⟨x, Subgroup.mem_zpowers x⟩ :=
            congrArg Subtype.val hf
          ext ⟨y, hy⟩
          obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
          have hk : (⟨x ^ k, ⟨k, rfl⟩⟩ : H) = (⟨x, Subgroup.mem_zpowers x⟩ : H) ^ k := by
            apply Subtype.ext; rfl
          rw [hk, map_zpow, map_zpow, hx_eq]
        have : Finite (H →* C) := Finite.of_injective _ DFunLike.coe_injective
        exact (Nat.card_le_card_of_injective ev hev_inj).trans (card_pow_eq_one_le_of_cyclic hq.pos)
      have : Finite (A →* C) := Finite.of_injective _ DFunLike.coe_injective
      have : Finite (H →* C) := Finite.of_injective _ DFunLike.coe_injective
      have : Finite (A ⧸ H →* C) := Finite.of_injective _ DFunLike.coe_injective
      have : Fintype (A →* C) := Fintype.ofFinite _
      have : Fintype (H →* C) := Fintype.ofFinite _
      have : Fintype (A ⧸ H →* C) := Fintype.ofFinite _
      let res : (A →* C) → (H →* C) := fun f => f.comp H.subtype
      have hfib : ∀ g : H →* C, (Finset.univ.filter (fun f : A →* C => res f = g)).card ≤
          Nat.card (A ⧸ H →* C) := by
        intro g
        by_cases hne : (Finset.univ.filter (fun f : A →* C => res f = g)).Nonempty
        · obtain ⟨f0, hf0⟩ := hne
          have hrf0 : res f0 = g := (Finset.mem_filter.mp hf0).2
          let toQ : { f : A →* C // res f = g } → (A ⧸ H →* C) := fun ⟨f, hf⟩ =>
            QuotientGroup.lift H
              { toFun := fun a => f a * (f0 a)⁻¹
                map_one' := by simp
                map_mul' := fun a b => by
                  rw [map_mul, map_mul, mul_inv]
                  exact mul_mul_mul_comm _ _ _ _ }
              (fun h hh => by
                have h1 : f h = g ⟨h, hh⟩ := congrArg (fun φ : H →* C => φ ⟨h, hh⟩) hf
                have h2 : f0 h = g ⟨h, hh⟩ := congrArg (fun φ : H →* C => φ ⟨h, hh⟩) hrf0
                simp [h1, h2])
          have htoQ_inj : Function.Injective toQ := by
            intro ⟨f1, hf1⟩ ⟨f2, hf2⟩ heq
            apply Subtype.ext
            ext a
            have ha := congrArg (fun φ : A ⧸ H →* C => φ (QuotientGroup.mk a)) heq
            dsimp [toQ] at ha
            exact mul_right_cancel ha
          rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
          exact Nat.card_le_card_of_injective toQ htoQ_inj
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
          exact Nat.zero_le _
      have hsum : Fintype.card (A →* C) =
          ∑ g : H →* C, (Finset.univ.filter (fun f : A →* C => res f = g)).card := by
        rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := res) (t := Finset.univ)
          (fun _ _ => Finset.mem_univ _)]
      have htot : Fintype.card (A →* C) ≤ Fintype.card (H →* C) * Nat.card (A ⧸ H →* C) := by
        rw [hsum]
        calc
          ∑ g : H →* C, (Finset.univ.filter (fun f : A →* C => res f = g)).card
              ≤ ∑ _g : H →* C, Nat.card (A ⧸ H →* C) := Finset.sum_le_sum (fun g _ => hfib g)
          _ = Fintype.card (H →* C) * Nat.card (A ⧸ H →* C) := by simp
      rw [Nat.card_eq_fintype_card]
      rw [Nat.card_eq_fintype_card] at hHhom
      calc
        Fintype.card (A →* C) ≤ Fintype.card (H →* C) * Nat.card (A ⧸ H →* C) := htot
        _ ≤ q * Nat.card (A ⧸ H) := Nat.mul_le_mul hHhom hQle
        _ = n := by rw [mul_comm, hQmul]

private lemma card_hom_to_cyclic_le {P C : Type*} [Group P] [Finite P]
    [Group C] [Finite C] [IsCyclic C] :
    Nat.card (P →* C) ≤ Nat.card (Abelianization P) := by
  letI : CommGroup C := IsCyclic.commGroup
  calc Nat.card (P →* C) = Nat.card (Abelianization P →* C) :=
        Nat.card_congr Abelianization.lift
    _ ≤ _ := card_hom_to_cyclic_le_of_comm

private lemma card_abelianization_le {P : Type*} [Group P] [Finite P] :
    Nat.card (Abelianization P) ≤ Nat.card P := by
  have hmul : Nat.card (Abelianization P) * Nat.card (commutator P) = Nat.card P := by
    change Nat.card (P ⧸ commutator P) * Nat.card (commutator P) = Nat.card P
    rw [← Subgroup.index_eq_card, mul_comm]
    exact Subgroup.card_mul_index (commutator P)
  have hpos : 0 < Nat.card (commutator P) := Nat.card_pos
  nlinarith

private lemma two_mul_card_abelianization_le_of_noncomm {P : Type*} [Group P] [Finite P]
    (hnc : ¬ ∀ x y : P, x * y = y * x) :
    2 * Nat.card (Abelianization P) ≤ Nat.card P := by
  have hmul : Nat.card (Abelianization P) * Nat.card (commutator P) = Nat.card P := by
    change Nat.card (P ⧸ commutator P) * Nat.card (commutator P) = Nat.card P
    rw [← Subgroup.index_eq_card, mul_comm]
    exact Subgroup.card_mul_index (commutator P)
  have hne : commutator P ≠ ⊥ := by
    intro hbot
    apply hnc
    intro x y
    have hmem : ⁅x, y⁆ ∈ commutator P := Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y)
    rw [hbot, Subgroup.mem_bot] at hmem
    exact commutatorElement_eq_one_iff_mul_comm.mp hmem
  have h2 : 2 ≤ Nat.card (commutator P) := by
    have hpos : 0 < Nat.card (commutator P) := Nat.card_pos
    by_contra hlt
    have h1 : Nat.card (commutator P) = 1 := by omega
    have : Subsingleton (commutator P) := (Nat.card_eq_one_iff_unique.mp h1).1
    apply hne
    ext x
    simp only [Subgroup.mem_bot]
    constructor
    · intro hx; exact congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : commutator P) 1)
    · intro hx; rw [hx]; exact (commutator P).one_mem
  nlinarith

private lemma mulAut_zmod_inj {p : ℕ} (hp : p.Prime) :
    ∃ f : MulAut (Multiplicative (ZMod p)) →* (ZMod p)ˣ, Function.Injective f := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hmul_eval : ∀ (α : MulAut (Multiplicative (ZMod p))) (k : ZMod p),
      Multiplicative.toAdd (α (Multiplicative.ofAdd k)) =
        k * Multiplicative.toAdd (α (Multiplicative.ofAdd 1)) := by
    intro α k
    have hk : Multiplicative.ofAdd k = (Multiplicative.ofAdd (1 : ZMod p)) ^ k.val := by
      rw [← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
    rw [hk, map_pow, toAdd_pow, nsmul_eq_mul, ZMod.natCast_zmod_val]
  let val (α : MulAut (Multiplicative (ZMod p))) : ZMod p :=
    Multiplicative.toAdd (α (Multiplicative.ofAdd 1))
  have hval_mul : ∀ α β : MulAut (Multiplicative (ZMod p)), val (α * β) = val α * val β := by
    intro α β
    dsimp [val]
    change Multiplicative.toAdd (α (β (Multiplicative.ofAdd 1))) = _
    rw [← ofAdd_toAdd (β (Multiplicative.ofAdd 1)), hmul_eval, toAdd_ofAdd]
    ring
  have hval_one : val 1 = 1 := rfl
  let f : MulAut (Multiplicative (ZMod p)) →* (ZMod p)ˣ :=
    { toFun := fun α =>
        { val := val α
          inv := val α⁻¹
          val_inv := by rw [← hval_mul, mul_inv_cancel, hval_one]
          inv_val := by rw [← hval_mul, inv_mul_cancel, hval_one] }
      map_one' := Units.ext hval_one
      map_mul' := fun α β => Units.ext (hval_mul α β) }
  refine ⟨f, ?_⟩
  intro α β hab
  have hv : val α = val β := congrArg Units.val hab
  ext x
  have h1 : Multiplicative.toAdd (α x) = Multiplicative.toAdd (β x) := by
    have hx : x = Multiplicative.ofAdd (Multiplicative.toAdd x) := rfl
    rw [hx, hmul_eval α, hmul_eval β]
    exact congrArg (Multiplicative.toAdd x * ·) hv
  exact Multiplicative.toAdd.injective h1

private lemma card_hom_to_mulAut_zmod {P : Type*} [Group P] [Finite P] {p : ℕ} (hp : p.Prime) :
    Nat.card (P →* MulAut (Multiplicative (ZMod p))) ≤ Nat.card (Abelianization P) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨emb, hemb⟩ := mulAut_zmod_inj hp
  have : Finite (P →* MulAut (Multiplicative (ZMod p))) := Finite.of_injective _ DFunLike.coe_injective
  have : Finite (P →* (ZMod p)ˣ) := Finite.of_injective _ DFunLike.coe_injective
  have hle : Nat.card (P →* MulAut (Multiplicative (ZMod p))) ≤ Nat.card (P →* (ZMod p)ˣ) := by
    refine Nat.card_le_card_of_injective (fun φ => emb.comp φ) ?_
    intro φ1 φ2 h
    apply MonoidHom.ext
    intro x
    exact hemb (congrArg (fun ψ : P →* (ZMod p)ˣ => ψ x) h)
  exact hle.trans card_hom_to_cyclic_le

private instance sdFinite {N H : Type*} [Group N] [Group H] [Finite N] [Finite H]
    {φ : H →* MulAut N} : Finite (N ⋊[φ] H) :=
  Finite.of_equiv (N × H)
    { toFun := fun x => ⟨x.1, x.2⟩
      invFun := fun x => (x.left, x.right)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

private lemma sylow_semidirect_decomp {G : Type} [Group G] [Finite G]
    {a p : ℕ} (hp : p.Prime) (hodd : Odd p) (hlt : 2 ^ a < p) (hcard : Nat.card G = 2 ^ a * p) :
    ∃ (P : FiniteGrp.{0}), Nat.card P = 2 ^ a ∧
      ∃ (ψ : P →* MulAut (Multiplicative (ZMod p))),
        Nonempty (G ≃* (Multiplicative (ZMod p) ⋊[ψ] P)) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hcop : Nat.Coprime (2 ^ a) p := by
    refine Nat.Coprime.pow_left a ?_
    exact (Nat.coprime_primes Nat.prime_two hp).mpr (by obtain ⟨k, rfl⟩ := hodd; omega)
  let N : Sylow p G := Classical.arbitrary (Sylow p G)
  have h2p : (2 : ℕ) ≠ p := by obtain ⟨k, rfl⟩ := hodd; omega
  have hNcard : Nat.card N = p := by
    have h1 := N.card_eq_multiplicity
    rw [hcard, Nat.factorization_mul (by positivity) hp.ne_zero, Finsupp.add_apply,
        hp.factorization_self, Nat.factorization_pow, Nat.prime_two.factorization] at h1
    simpa [Finsupp.single_apply, h2p] using h1
  have hNindex : N.index = 2 ^ a := by
    have hm := Subgroup.card_mul_index N.toSubgroup
    rw [hNcard, hcard, mul_comm] at hm
    exact Nat.eq_of_mul_eq_mul_right hp.pos hm
  have hNnormal : N.toSubgroup.Normal := by
    have hmod := card_sylow_modEq_one p G
    have hdvd := Sylow.card_dvd_index N
    rw [hNindex] at hdvd
    have hpos : 0 < Nat.card (Sylow p G) := Nat.card_pos
    have hle : Nat.card (Sylow p G) ≤ 2 ^ a := Nat.le_of_dvd (by positivity) hdvd
    have h1 : Nat.card (Sylow p G) = 1 := by
      rw [Nat.ModEq] at hmod
      rw [Nat.mod_eq_of_lt (lt_of_le_of_lt hle hlt), Nat.mod_eq_of_lt hp.one_lt] at hmod
      exact hmod
    have : Subsingleton (Sylow p G) := (Nat.card_eq_one_iff_unique.mp h1).1
    exact Sylow.normal_of_subsingleton N
  let P : Sylow 2 G := Classical.arbitrary (Sylow 2 G)
  have hPcard : Nat.card P = 2 ^ a := by
    have h1 := P.card_eq_multiplicity
    rw [hcard, Nat.factorization_mul (by positivity) hp.ne_zero, Finsupp.add_apply,
        Nat.factorization_pow, Nat.prime_two.factorization, hp.factorization] at h1
    simpa [Finsupp.single_apply, h2p, Ne.symm h2p] using h1
  have hdisj : N.toSubgroup ⊓ P.toSubgroup = ⊥ := by
    ext x
    simp only [Subgroup.mem_inf, Subgroup.mem_bot]
    constructor
    · rintro ⟨hxN, hxP⟩
      have hd1 : orderOf x ∣ p := by
        have h := orderOf_dvd_natCard (⟨x, hxN⟩ : N.toSubgroup)
        rw [← Subgroup.orderOf_coe] at h
        rw [← hNcard]
        exact h
      have hd2 : orderOf x ∣ 2 ^ a := by
        have h := orderOf_dvd_natCard (⟨x, hxP⟩ : P.toSubgroup)
        rw [← Subgroup.orderOf_coe] at h
        rw [← hPcard]
        exact h
      have hd : orderOf x ∣ Nat.gcd (2 ^ a) p := Nat.dvd_gcd hd2 hd1
      rw [hcop.gcd_eq_one, Nat.dvd_one] at hd
      exact orderOf_eq_one_iff.mp hd
    · rintro rfl
      exact ⟨N.toSubgroup.one_mem, P.toSubgroup.one_mem⟩
  let φ : P.toSubgroup →* MulAut N.toSubgroup :=
    { toFun := fun y =>
        { toFun := fun x => ⟨y.1 * x.1 * y.1⁻¹, hNnormal.conj_mem x.1 x.2 y.1⟩
          invFun := fun x => ⟨y.1⁻¹ * x.1 * y.1, by simpa using hNnormal.conj_mem x.1 x.2 y.1⁻¹⟩
          left_inv := fun x => Subtype.ext (by group)
          right_inv := fun x => Subtype.ext (by group)
          map_mul' := fun x1 x2 => Subtype.ext (by
            simp only [Subgroup.coe_mul, mul_assoc, inv_mul_cancel_left]) }
      map_one' := by ext x; simp
      map_mul' := fun y1 y2 => by ext x; simp [mul_assoc] }
  let liftHom : (N.toSubgroup ⋊[φ] P.toSubgroup) →* G :=
    SemidirectProduct.lift N.toSubgroup.subtype P.toSubgroup.subtype (fun y => by
      ext x
      simp [φ, mul_assoc])
  have hlift_inj : Function.Injective liftHom := by
    rw [injective_iff_map_eq_one]
    rintro ⟨n, y⟩ h
    change n.1 * y.1 = 1 at h
    have hny : n.1 = y.1⁻¹ := eq_inv_of_mul_eq_one_left h
    have hmem : n.1 ∈ N.toSubgroup ⊓ P.toSubgroup :=
      ⟨n.2, by rw [hny]; exact P.toSubgroup.inv_mem y.2⟩
    rw [hdisj, Subgroup.mem_bot] at hmem
    have hn1 : n = 1 := Subtype.ext hmem
    have hy1 : y = 1 := by
      apply Subtype.ext
      rw [hmem] at h
      simpa using h
    exact SemidirectProduct.ext hn1 hy1
  have hsd_card : Nat.card (N.toSubgroup ⋊[φ] P.toSubgroup) = Nat.card G := by
    have eProd : (N.toSubgroup ⋊[φ] P.toSubgroup) ≃ N.toSubgroup × P.toSubgroup :=
      { toFun := fun x => (x.left, x.right)
        invFun := fun p => ⟨p.1, p.2⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
    rw [Nat.card_congr eProd, Nat.card_prod, hNcard, hPcard, hcard, mul_comm]
  have hlift_bij : Function.Bijective liftHom := by
    have := Fintype.ofFinite (N.toSubgroup ⋊[φ] P.toSubgroup)
    have := Fintype.ofFinite G
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨hlift_inj, ?_⟩
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    exact hsd_card
  let eG : (N.toSubgroup ⋊[φ] P.toSubgroup) ≃* G := MulEquiv.ofBijective liftHom hlift_bij
  have hNcyc : IsCyclic N.toSubgroup := isCyclic_of_prime_card hNcard
  let eN : Multiplicative (ZMod p) ≃* N.toSubgroup :=
    (AddEquiv.toMultiplicative (ZMod.ringEquivCongr hNcard.symm).toAddEquiv).trans
      (zmodCyclicMulEquiv hNcyc)
  let ψ : P.toSubgroup →* MulAut (Multiplicative (ZMod p)) :=
    { toFun := fun y => eN.trans ((φ y).trans eN.symm)
      map_one' := by ext x; simp
      map_mul' := fun y1 y2 => by ext x; simp }
  let eSD : (Multiplicative (ZMod p) ⋊[ψ] P.toSubgroup) ≃* (N.toSubgroup ⋊[φ] P.toSubgroup) :=
    { toFun := fun x => ⟨eN x.left, x.right⟩
      invFun := fun x => ⟨eN.symm x.left, x.right⟩
      left_inv := fun ⟨a, b⟩ => SemidirectProduct.ext (eN.symm_apply_apply a) rfl
      right_inv := fun ⟨a, b⟩ => SemidirectProduct.ext (eN.apply_symm_apply a) rfl
      map_mul' := fun ⟨a1, b1⟩ ⟨a2, b2⟩ => by
        apply SemidirectProduct.ext
        · change eN (a1 * eN.symm (φ b1 (eN a2))) = eN a1 * φ b1 (eN a2)
          rw [map_mul, eN.apply_symm_apply]
        · rfl }
  refine ⟨FiniteGrp.of P.toSubgroup, hPcard, ψ, ⟨(eSD.trans eG).symm⟩⟩

private instance mulAutZmodFinite (p : ℕ) [NeZero p] :
    Finite (MulAut (Multiplicative (ZMod p))) :=
  Finite.of_injective _ DFunLike.coe_injective

private lemma g_two_pow_mul_prime_le {a p : ℕ} (hp : p.Prime) (hodd : Odd p) (hlt : 2 ^ a < p) :
    Erdos1160.g (2 ^ a * p) ≤ 2 ^ a * Erdos1160.g (2 ^ a) := by
  classical
  haveI : NeZero p := ⟨hp.ne_zero⟩
  let mkQ : FiniteGrp.{0} → Quotient (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) :=
    Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0})
  let S2 : Finset (Quotient (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0})) :=
    (finite_groups_of_order (2 ^ a)).toFinset
  have hS2_card : S2.card = Erdos1160.g (2 ^ a) :=
    (Set.ncard_eq_toFinset_card _ _).symm
  let rep : S2 → FiniteGrp.{0} := fun c =>
    (((Set.Finite.mem_toFinset _).mp c.2).choose)
  have hrep_card : ∀ c : S2, Nat.card (rep c) = 2 ^ a := fun c =>
    (((Set.Finite.mem_toFinset _).mp c.2).choose_spec).1
  have hrep_mk : ∀ c : S2, mkQ (rep c) = c.1 := fun c =>
    (((Set.Finite.mem_toFinset _).mp c.2).choose_spec).2
  let Param := Σ c : S2, (rep c →* MulAut (Multiplicative (ZMod p)))
  let Φ : Param → Quotient (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) :=
    fun ⟨c, ψ⟩ => mkQ (FiniteGrp.of (Multiplicative (ZMod p) ⋊[ψ] rep c))
  have hcover : (mkQ '' {G : FiniteGrp.{0} | Nat.card G = 2 ^ a * p}) ⊆ Set.range Φ := by
    rintro _ ⟨G, hG, rfl⟩
    obtain ⟨P, hPcard, ψ, ⟨eG⟩⟩ := sylow_semidirect_decomp hp hodd hlt hG
    let c : S2 := ⟨mkQ P, (Set.Finite.mem_toFinset _).mpr ⟨P, hPcard, rfl⟩⟩
    have hP_iso : Nonempty (P ≃* rep c) := by
      have heq : mkQ P = mkQ (rep c) := (hrep_mk c).symm
      obtain ⟨iso⟩ := Quotient.exact heq
      exact mulEquiv_of_finiteGrp_iso iso
    obtain ⟨eP⟩ := hP_iso
    let ψ' : rep c →* MulAut (Multiplicative (ZMod p)) := ψ.comp eP.symm.toMonoidHom
    refine ⟨⟨c, ψ'⟩, ?_⟩
    apply Quotient.sound
    let eSD : (Multiplicative (ZMod p) ⋊[ψ'] rep c) ≃* (Multiplicative (ZMod p) ⋊[ψ] P) :=
      { toFun := fun x => ⟨x.left, eP.symm x.right⟩
        invFun := fun x => ⟨x.left, eP x.right⟩
        left_inv := fun ⟨u, v⟩ => SemidirectProduct.ext rfl (eP.apply_symm_apply v)
        right_inv := fun ⟨u, v⟩ => SemidirectProduct.ext rfl (eP.symm_apply_apply v)
        map_mul' := fun ⟨u1, v1⟩ ⟨u2, v2⟩ => by
          apply SemidirectProduct.ext
          · rfl
          · exact map_mul eP.symm v1 v2 }
    exact finiteGrp_iso_of_mulEquiv (eSD.trans eG.symm)
  have hfin_param : Finite Param := by
    have : ∀ c : S2, Finite (rep c →* MulAut (Multiplicative (ZMod p))) := fun c =>
      Finite.of_injective _ DFunLike.coe_injective
    infer_instance
  have : Fintype Param := Fintype.ofFinite Param
  have hncard_le : Erdos1160.g (2 ^ a * p) ≤ Nat.card Param := by
    have h1 := Set.ncard_le_ncard hcover (Set.finite_range Φ)
    have h2 : (Set.range Φ).ncard ≤ Nat.card Param := by
      rw [← Set.image_univ, ← Set.ncard_univ]
      exact Set.ncard_image_le Set.finite_univ
    exact h1.trans h2
  have hparam_le : Nat.card Param ≤ 2 ^ a * S2.card := by
    have : ∀ c : S2, Finite (rep c →* MulAut (Multiplicative (ZMod p))) := fun c =>
      Finite.of_injective _ DFunLike.coe_injective
    rw [show Nat.card Param = ∑ c : S2, Nat.card (rep c →* MulAut (Multiplicative (ZMod p)))
      from Nat.card_sigma]
    calc
      ∑ c : S2, Nat.card (rep c →* MulAut (Multiplicative (ZMod p)))
          ≤ ∑ _c : S2, 2 ^ a := Finset.sum_le_sum fun c _ =>
            (card_hom_to_mulAut_zmod hp).trans (card_abelianization_le.trans_eq (hrep_card c))
      _ = 2 ^ a * S2.card := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul, mul_comm]
  rw [← hS2_card]
  exact hncard_le.trans hparam_le

private lemma g_8_mul_prime_le {p : ℕ} (hp : p.Prime) (hodd : Odd p) (hlt : 8 < p) :
    Erdos1160.g (8 * p) ≤
      8 * (Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) ''
            {P : FiniteGrp.{0} | Nat.card P = 8 ∧ ∀ x y : P, x * y = y * x}).ncard +
      4 * (Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) ''
            {P : FiniteGrp.{0} | Nat.card P = 8 ∧ ¬ ∀ x y : P, x * y = y * x}).ncard := by
  classical
  haveI : NeZero p := ⟨hp.ne_zero⟩
  let mkQ : FiniteGrp.{0} → Quotient (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) :=
    Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0})
  let S2 : Finset (Quotient (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0})) :=
    (finite_groups_of_order 8).toFinset
  let rep : S2 → FiniteGrp.{0} := fun c =>
    (((Set.Finite.mem_toFinset _).mp c.2).choose)
  have hrep_card : ∀ c : S2, Nat.card (rep c) = 8 := fun c =>
    (((Set.Finite.mem_toFinset _).mp c.2).choose_spec).1
  have hrep_mk : ∀ c : S2, mkQ (rep c) = c.1 := fun c =>
    (((Set.Finite.mem_toFinset _).mp c.2).choose_spec).2
  let Param := Σ c : S2, (rep c →* MulAut (Multiplicative (ZMod p)))
  let Φ : Param → Quotient (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) :=
    fun ⟨c, ψ⟩ => mkQ (FiniteGrp.of (Multiplicative (ZMod p) ⋊[ψ] rep c))
  have hcover : (mkQ '' {G : FiniteGrp.{0} | Nat.card G = 8 * p}) ⊆ Set.range Φ := by
    rintro _ ⟨G, hG, rfl⟩
    obtain ⟨P, hPcard, ψ, ⟨eG⟩⟩ := sylow_semidirect_decomp (a := 3) hp hodd hlt hG
    let c : S2 := ⟨mkQ P, (Set.Finite.mem_toFinset _).mpr ⟨P, hPcard, rfl⟩⟩
    have hP_iso : Nonempty (P ≃* rep c) := by
      have heq : mkQ P = mkQ (rep c) := (hrep_mk c).symm
      obtain ⟨iso⟩ := Quotient.exact heq
      exact mulEquiv_of_finiteGrp_iso iso
    obtain ⟨eP⟩ := hP_iso
    let ψ' : rep c →* MulAut (Multiplicative (ZMod p)) := ψ.comp eP.symm.toMonoidHom
    refine ⟨⟨c, ψ'⟩, ?_⟩
    apply Quotient.sound
    let eSD : (Multiplicative (ZMod p) ⋊[ψ'] rep c) ≃* (Multiplicative (ZMod p) ⋊[ψ] P) :=
      { toFun := fun x => ⟨x.left, eP.symm x.right⟩
        invFun := fun x => ⟨x.left, eP x.right⟩
        left_inv := fun ⟨u, v⟩ => SemidirectProduct.ext rfl (eP.apply_symm_apply v)
        right_inv := fun ⟨u, v⟩ => SemidirectProduct.ext rfl (eP.symm_apply_apply v)
        map_mul' := fun ⟨u1, v1⟩ ⟨u2, v2⟩ => by
          apply SemidirectProduct.ext
          · rfl
          · exact map_mul eP.symm v1 v2 }
    exact finiteGrp_iso_of_mulEquiv (eSD.trans eG.symm)
  have hfin_param : Finite Param := by
    have : ∀ c : S2, Finite (rep c →* MulAut (Multiplicative (ZMod p))) := fun c =>
      Finite.of_injective _ DFunLike.coe_injective
    infer_instance
  have : Fintype Param := Fintype.ofFinite Param
  have hncard_le : Erdos1160.g (8 * p) ≤ Nat.card Param := by
    have h1 := Set.ncard_le_ncard hcover (Set.finite_range Φ)
    have h2 : (Set.range Φ).ncard ≤ Nat.card Param := by
      rw [← Set.image_univ, ← Set.ncard_univ]
      exact Set.ncard_image_le Set.finite_univ
    exact h1.trans h2
  let Sab : Finset S2 := Finset.univ.filter (fun c : S2 => ∀ x y : rep c, x * y = y * x)
  let Snc : Finset S2 := Finset.univ.filter (fun c : S2 => ¬ ∀ x y : rep c, x * y = y * x)
  have hsplit : ∑ c : S2, Nat.card (rep c →* MulAut (Multiplicative (ZMod p))) =
      (∑ c ∈ Sab, Nat.card (rep c →* MulAut (Multiplicative (ZMod p)))) +
      (∑ c ∈ Snc, Nat.card (rep c →* MulAut (Multiplicative (ZMod p)))) := by
    exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hab_le : ∑ c ∈ Sab, Nat.card (rep c →* MulAut (Multiplicative (ZMod p))) ≤ 8 * Sab.card := by
    calc
      ∑ c ∈ Sab, Nat.card (rep c →* MulAut (Multiplicative (ZMod p)))
          ≤ ∑ _c ∈ Sab, 8 := by
            refine Finset.sum_le_sum fun c _ => ?_
            exact (card_hom_to_mulAut_zmod hp).trans
              (card_abelianization_le.trans_eq (hrep_card c))
      _ = Sab.card * 8 := by simp
      _ = 8 * Sab.card := mul_comm _ _
  have hnc_le : ∑ c ∈ Snc, Nat.card (rep c →* MulAut (Multiplicative (ZMod p))) ≤ 4 * Snc.card := by
    calc
      ∑ c ∈ Snc, Nat.card (rep c →* MulAut (Multiplicative (ZMod p)))
          ≤ ∑ _c ∈ Snc, 4 := by
            refine Finset.sum_le_sum fun c hc => ?_
            have hnc : ¬ ∀ x y : rep c, x * y = y * x := (Finset.mem_filter.mp hc).2
            have h2 := two_mul_card_abelianization_le_of_noncomm hnc
            rw [hrep_card c] at h2
            have h1 := card_hom_to_mulAut_zmod (P := rep c) hp
            omega
      _ = Snc.card * 4 := by simp
      _ = 4 * Snc.card := mul_comm _ _
  have hSab_card : Sab.card ≤ (mkQ '' {P : FiniteGrp.{0} | Nat.card P = 8 ∧ ∀ x y : P, x * y = y * x}).ncard := by
    have hfin : (mkQ '' {P : FiniteGrp.{0} | Nat.card P = 8 ∧ ∀ x y : P, x * y = y * x}).Finite :=
      (finite_groups_of_order 8).subset (by rintro _ ⟨P, ⟨h1, _⟩, rfl⟩; exact ⟨P, h1, rfl⟩)
    have hmaps : Set.MapsTo (fun c : S2 => c.1) (Sab : Set S2)
        (mkQ '' {P : FiniteGrp.{0} | Nat.card P = 8 ∧ ∀ x y : P, x * y = y * x}) := by
      intro c hc
      have hcomm : ∀ x y : rep c, x * y = y * x := (Finset.mem_filter.mp hc).2
      exact ⟨rep c, ⟨hrep_card c, hcomm⟩, hrep_mk c⟩
    have hinj : Set.InjOn (fun c : S2 => c.1) (Sab : Set S2) := fun _ _ _ _ h => Subtype.ext h
    have h := Set.ncard_le_ncard_of_injOn (fun c : S2 => c.1) hmaps hinj hfin
    simpa [Set.ncard_coe_finset] using h
  have hSnc_card : Snc.card ≤ (mkQ '' {P : FiniteGrp.{0} | Nat.card P = 8 ∧ ¬ ∀ x y : P, x * y = y * x}).ncard := by
    have hfin : (mkQ '' {P : FiniteGrp.{0} | Nat.card P = 8 ∧ ¬ ∀ x y : P, x * y = y * x}).Finite :=
      (finite_groups_of_order 8).subset (by rintro _ ⟨P, ⟨h1, _⟩, rfl⟩; exact ⟨P, h1, rfl⟩)
    have hmaps : Set.MapsTo (fun c : S2 => c.1) (Snc : Set S2)
        (mkQ '' {P : FiniteGrp.{0} | Nat.card P = 8 ∧ ¬ ∀ x y : P, x * y = y * x}) := by
      intro c hc
      have hnc : ¬ ∀ x y : rep c, x * y = y * x := (Finset.mem_filter.mp hc).2
      exact ⟨rep c, ⟨hrep_card c, hnc⟩, hrep_mk c⟩
    have hinj : Set.InjOn (fun c : S2 => c.1) (Snc : Set S2) := fun _ _ _ _ h => Subtype.ext h
    have h := Set.ncard_le_ncard_of_injOn (fun c : S2 => c.1) hmaps hinj hfin
    simpa [Set.ncard_coe_finset] using h
  have : ∀ c : S2, Finite (rep c →* MulAut (Multiplicative (ZMod p))) := fun c =>
    Finite.of_injective _ DFunLike.coe_injective
  rw [show Nat.card Param = ∑ c : S2, Nat.card (rep c →* MulAut (Multiplicative (ZMod p)))
    from Nat.card_sigma, hsplit] at hncard_le
  exact hncard_le.trans (Nat.add_le_add (hab_le.trans (Nat.mul_le_mul_left 8 hSab_card))
    (hnc_le.trans (Nat.mul_le_mul_left 4 hSnc_card)))

/-! ### Section 4: Central-series upper bound on g(2^a) -/

private def evalBasis {P : Type*} [Group P] : ∀ {a : ℕ}, (Fin a → P) → (Fin a → Fin 2) → P
  | 0, _, _ => 1
  | _ + 1, g, e =>
    evalBasis (fun i => g (Fin.castSucc i)) (fun i => e (Fin.castSucc i)) *
      g (Fin.last _) ^ (e (Fin.last _)).val

private structure CentralData (a : ℕ) where
  sq : ∀ i : Fin a, Fin i.val → Fin 2
  comm : ∀ i j : Fin a, i < j → Fin i.val → Fin 2

private structure IsCentralBasis {P : Type*} [Group P] {a : ℕ}
    (g : Fin a → P) (d : CentralData a) : Prop where
  bij : Function.Bijective (evalBasis g)
  sq_eq : ∀ i : Fin a,
    g i ^ 2 = evalBasis (fun k : Fin i.val => g ⟨k.val, lt_trans k.isLt i.isLt⟩) (d.sq i)
  comm_eq : ∀ (i j : Fin a) (hij : i < j),
    g j * g i * (g j)⁻¹ =
      evalBasis (fun k : Fin i.val => g ⟨k.val, lt_trans k.isLt i.isLt⟩) (d.comm i j hij) * g i

private lemma evalBasis_cast {P : Type*} [Group P] {a b : ℕ} (h : a = b)
    (g : Fin b → P) (e : Fin a → Fin 2) :
    evalBasis (fun i : Fin a => g (Fin.cast h i)) e =
      evalBasis g (fun i : Fin b => e (Fin.cast h.symm i)) := by
  subst h
  rfl

private lemma evalBasis_zero {P : Type*} [Group P] {a : ℕ} (g : Fin a → P) :
    evalBasis g (fun _ => 0) = 1 := by
  induction a with
  | zero => rfl
  | succ a ih =>
    simp only [evalBasis, Fin.val_zero, pow_zero, mul_one]
    exact ih (fun i => g (Fin.castSucc i))

private lemma evalBasis_single {P : Type*} [Group P] {a : ℕ} (g : Fin a → P) (k : Fin a) :
    evalBasis g (fun i => if i = k then 1 else 0) = g k := by
  induction a with
  | zero => exact Fin.elim0 k
  | succ a ih =>
    simp only [evalBasis]
    refine Fin.lastCases ?_ ?_ k
    · have h0 : ∀ i : Fin a, (if Fin.castSucc i = Fin.last a then (1 : Fin 2) else 0) = 0 := by
        intro i; simp [Fin.castSucc_ne_last]
      simp_rw [h0]
      rw [evalBasis_zero, one_mul]
      simp
    · intro j
      have hne : Fin.last a ≠ Fin.castSucc j := (Fin.castSucc_ne_last j).symm
      have hcast : ∀ i : Fin a, (if Fin.castSucc i = Fin.castSucc j then (1 : Fin 2) else 0) =
          (if i = j then 1 else 0) := by
        intro i; simp [Fin.castSucc_inj]
      simp_rw [hcast]
      rw [if_neg hne]
      simp only [Fin.val_zero, pow_zero, mul_one]
      exact ih (fun i => g (Fin.castSucc i)) j

private lemma evalBasis_hom {P Q : Type*} [Group P] [Group Q] (f : P →* Q)
    {a : ℕ} (g : Fin a → P) (e : Fin a → Fin 2) :
    f (evalBasis g e) = evalBasis (fun i => f (g i)) e := by
  induction a with
  | zero => exact map_one f
  | succ a ih =>
    simp only [evalBasis, map_mul, map_pow]
    rw [ih]

private lemma exists_central_basis :
    ∀ (a : ℕ) (P : Type*) [Group P] [Finite P], Nat.card P = 2 ^ a →
      ∃ (g : Fin a → P) (d : CentralData a), IsCentralBasis g d := by
  intro a
  induction a with
  | zero =>
    intro P _ _ hP
    have : Subsingleton P := (Nat.card_eq_one_iff_unique.mp (by simpa using hP)).1
    refine ⟨Fin.elim0, ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩, ?_, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
    refine ⟨fun _ _ _ => funext (fun i => Fin.elim0 i), fun x => ⟨Fin.elim0, Subsingleton.elim _ _⟩⟩
  | succ a ih =>
    intro P _ _ hP
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hPgrp : IsPGroup 2 P := IsPGroup.of_card hP
    have hPnt : Nontrivial P := by
      have h1 : 1 < Nat.card P := by rw [hP]; exact Nat.one_lt_two_pow (Nat.succ_ne_zero a)
      exact Finite.one_lt_card_iff_nontrivial.mp h1
    have hZnt : Nontrivial (Subgroup.center P) := hPgrp.center_nontrivial
    have hZcard_gt : 1 < Nat.card (Subgroup.center P) := Finite.one_lt_card_iff_nontrivial.mpr hZnt
    have hZdvd : Nat.card (Subgroup.center P) ∣ 2 ^ (a + 1) := by
      rw [← hP]
      exact Subgroup.card_subgroup_dvd_card (Subgroup.center P)
    have h2dvd : 2 ∣ Nat.card (Subgroup.center P) := by
      obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hZdvd
      have hkpos : 0 < k := by
        by_contra h0; push_neg at h0
        have : k = 0 := by omega
        rw [this, pow_zero] at hk
        omega
      rw [hk]
      exact dvd_pow_self 2 hkpos.ne'
    obtain ⟨⟨z, hzZ⟩, hzord⟩ := exists_prime_orderOf_dvd_card' 2 h2dvd
    have hzordP : orderOf z = 2 := by
      have h := hzord
      rw [← Subgroup.orderOf_coe] at h
      exact h
    let Z : Subgroup P := Subgroup.zpowers z
    have hZle : Z ≤ Subgroup.center P := Subgroup.zpowers_le.mpr hzZ
    have hZnorm : Z.Normal := ⟨fun n hn g => by
      have hc := Subgroup.mem_center_iff.mp (hZle hn) g
      rw [hc, mul_inv_cancel_right]
      exact hn⟩
    have hZcard : Nat.card Z = 2 := by rw [Nat.card_zpowers, hzordP]
    let Q := P ⧸ Z
    have hQcard : Nat.card Q = 2 ^ a := by
      have hm : Nat.card Q * Nat.card Z = Nat.card P := by
        rw [← Subgroup.index_eq_card, mul_comm]
        exact Subgroup.card_mul_index Z
      rw [hZcard, hP, pow_succ] at hm
      exact Nat.mul_right_cancel (by decide : 0 < 2) hm
    obtain ⟨q, dQ, hQ⟩ := ih Q hQcard
    let liftQ : Fin a → P := fun i => (QuotientGroup.mk_surjective (q i)).choose
    have hliftQ : ∀ i : Fin a, QuotientGroup.mk (liftQ i) = q i :=
      fun i => (QuotientGroup.mk_surjective (q i)).choose_spec
    let g : Fin (a + 1) → P := Fin.cons z liftQ
    have hZ_elem : ∀ u ∈ Z, ∃ ε : Fin 2, u = z ^ ε.val := by
      intro u hu
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hu
      have h1 : z ^ (2 : ℤ) = 1 := by
        rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by norm_num, zpow_natCast, ← hzordP, pow_orderOf_eq_one]
      have hnn : 0 ≤ k % 2 := Int.emod_nonneg k (by decide)
      have hlt : k % 2 < 2 := Int.emod_lt_of_pos k (by decide)
      have hk : z ^ k = z ^ (k % 2).toNat := by
        rw [← zpow_natCast, Int.toNat_of_nonneg hnn]
        conv_lhs => rw [← Int.emod_add_mul_ediv k 2, zpow_add, zpow_mul, h1, one_zpow, mul_one]
      refine ⟨⟨(k % 2).toNat, by omega⟩, hk⟩
    have heval_cons : ∀ (m : ℕ) (hm : m ≤ a) (e : Fin (m + 1) → Fin 2),
        evalBasis (fun k : Fin (m + 1) => g ⟨k.val, by omega⟩) e =
          z ^ (e 0).val *
            evalBasis (fun k : Fin m => liftQ ⟨k.val, by omega⟩) (fun k => e k.succ) := by
      intro m
      induction m with
      | zero =>
        intro _ e
        simp [evalBasis, g]
      | succ m ihm =>
        intro hm e
        have h := ihm (Nat.le_of_succ_le hm) (fun i => e (Fin.castSucc i))
        exact (congrArg (· * g ⟨m + 1, by omega⟩ ^ (e (Fin.last (m + 1))).val) h).trans
          (mul_assoc _ _ _)
    have heval_mk : ∀ e : Fin (a + 1) → Fin 2,
        QuotientGroup.mk (evalBasis g e) = evalBasis q (fun i => e i.succ) := by
      intro e
      have h1 := heval_cons a le_rfl e
      have hg_eq : (fun k : Fin (a + 1) => g ⟨k.val, by omega⟩) = g := by funext k; rfl
      rw [hg_eq] at h1
      rw [h1]
      change QuotientGroup.mk' Z _ = _
      rw [map_mul]
      have hz0 : QuotientGroup.mk' Z (z ^ (e 0).val) = 1 := by
        rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
        exact Subgroup.pow_mem Z (Subgroup.mem_zpowers z) _
      rw [hz0, one_mul, evalBasis_hom]
      congr 1
      funext i
      exact hliftQ i
    have hbij : Function.Bijective (evalBasis g) := by
      have hcard_eq : Fintype.card (Fin (a + 1) → Fin 2) = Nat.card P := by
        rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, hP]
      have := Fintype.ofFinite P
      rw [Fintype.bijective_iff_injective_and_card]
      refine ⟨?_, by rw [hcard_eq, Nat.card_eq_fintype_card]⟩
      intro e1 e2 heq
      have hmk : evalBasis q (fun i => e1 i.succ) = evalBasis q (fun i => e2 i.succ) := by
        rw [← heval_mk e1, ← heval_mk e2, heq]
      have hsucc : (fun i : Fin a => e1 i.succ) = (fun i : Fin a => e2 i.succ) := hQ.bij.1 hmk
      have h1 := heval_cons a le_rfl e1
      have h2 := heval_cons a le_rfl e2
      have hg_eq : (fun k : Fin (a + 1) => g ⟨k.val, by omega⟩) = g := by funext k; rfl
      rw [hg_eq] at h1 h2
      rw [h1, h2, hsucc] at heq
      have hz_eq : z ^ (e1 0).val = z ^ (e2 0).val := mul_right_cancel heq
      have h0 : e1 0 = e2 0 := by
        have hlt1 : (e1 0).val < orderOf z := by rw [hzordP]; exact (e1 0).isLt
        have hlt2 : (e2 0).val < orderOf z := by rw [hzordP]; exact (e2 0).isLt
        exact Fin.ext (pow_injOn_Iio_orderOf hlt1 hlt2 hz_eq)
      funext i
      refine Fin.cases h0 (fun j => congrFun hsucc j) i
    have hsq_ex : ∀ i : Fin (a + 1), ∃ e : Fin i.val → Fin 2,
        g i ^ 2 = evalBasis (fun k : Fin i.val => g ⟨k.val, lt_trans k.isLt i.isLt⟩) e := by
      intro i
      refine Fin.cases ?_ ?_ i
      · refine ⟨Fin.elim0, ?_⟩
        simp only [Fin.val_zero, g, Fin.cons_zero, evalBasis]
        rw [← hzordP, pow_orderOf_eq_one]
      · intro j
        have hqsq := hQ.sq_eq j
        have hmk_sq : (QuotientGroup.mk (liftQ j ^ 2) : Q) =
            QuotientGroup.mk (evalBasis (fun k : Fin j.val => liftQ ⟨k.val, lt_trans k.isLt j.isLt⟩) (dQ.sq j)) := by
          change QuotientGroup.mk' Z (liftQ j ^ 2) = QuotientGroup.mk' Z _
          rw [map_pow, evalBasis_hom]
          simp only [QuotientGroup.mk'_apply, hliftQ]
          exact hqsq
        have hmemZ : liftQ j ^ 2 *
            (evalBasis (fun k : Fin j.val => liftQ ⟨k.val, lt_trans k.isLt j.isLt⟩) (dQ.sq j))⁻¹ ∈ Z := by
          exact hZnorm.mem_comm (QuotientGroup.eq.mp hmk_sq.symm)
        obtain ⟨ε, hε⟩ := hZ_elem _ hmemZ
        refine ⟨Fin.cons ε (dQ.sq j), ?_⟩
        have h1 := heval_cons j.val (Nat.le_of_lt j.isLt) (Fin.cons ε (dQ.sq j))
        simp only [Fin.cons_zero, Fin.cons_succ] at h1
        refine Eq.trans ?_ h1.symm
        change liftQ j ^ 2 = _
        rw [← hε]
        group
    have hcomm_ex : ∀ (i j : Fin (a + 1)) (hij : i < j), ∃ e : Fin i.val → Fin 2,
        g j * g i * (g j)⁻¹ =
          evalBasis (fun k : Fin i.val => g ⟨k.val, lt_trans k.isLt i.isLt⟩) e * g i := by
      intro i j hij
      cases i using Fin.cases with
      | zero =>
        refine ⟨Fin.elim0, ?_⟩
        have hcomm : g j * z = z * g j := Subgroup.mem_center_iff.mp hzZ (g j)
        show g j * z * (g j)⁻¹ = 1 * z
        rw [hcomm, mul_inv_cancel_right, one_mul]
      | succ i' =>
        cases j using Fin.cases with
        | zero => exact (Fin.not_lt_zero _ hij).elim
        | succ j' =>
          have hij' : i' < j' := Fin.succ_lt_succ_iff.mp hij
          have hqc := hQ.comm_eq i' j' hij'
          have hmk_c : (QuotientGroup.mk (liftQ j' * liftQ i' * (liftQ j')⁻¹) : Q) =
              QuotientGroup.mk (evalBasis (fun k : Fin i'.val => liftQ ⟨k.val, lt_trans k.isLt i'.isLt⟩) (dQ.comm i' j' hij') * liftQ i') := by
            change QuotientGroup.mk' Z _ = QuotientGroup.mk' Z _
            rw [map_mul, map_mul, map_inv, map_mul, evalBasis_hom]
            simp only [QuotientGroup.mk'_apply, hliftQ]
            exact hqc
          have hmemZ : (liftQ j' * liftQ i' * (liftQ j')⁻¹) *
              (evalBasis (fun k : Fin i'.val => liftQ ⟨k.val, lt_trans k.isLt i'.isLt⟩) (dQ.comm i' j' hij') * liftQ i')⁻¹ ∈ Z := by
            exact hZnorm.mem_comm (QuotientGroup.eq.mp hmk_c.symm)
          obtain ⟨ε, hε⟩ := hZ_elem _ hmemZ
          refine ⟨Fin.cons ε (dQ.comm i' j' hij'), ?_⟩
          have h1 := heval_cons i'.val (Nat.le_of_lt i'.isLt) (Fin.cons ε (dQ.comm i' j' hij'))
          simp only [Fin.cons_zero, Fin.cons_succ] at h1
          refine Eq.trans ?_ (congrArg (· * g i'.succ) h1).symm
          simp only [g, Fin.cons_succ]
          rw [← hε]
          group
    exact ⟨g, ⟨fun i => (hsq_ex i).choose, fun i j hij => (hcomm_ex i j hij).choose⟩,
      ⟨hbij, fun i => (hsq_ex i).choose_spec, fun i j hij => (hcomm_ex i j hij).choose_spec⟩⟩

private lemma range_evalBasis_eq_closure {P : Type*} [Group P] :
    ∀ {a : ℕ} (g : Fin a → P) (d : CentralData a),
      (∀ i : Fin a, g i ^ 2 = evalBasis (fun k : Fin i.val => g ⟨k.val, lt_trans k.isLt i.isLt⟩) (d.sq i)) →
      (∀ (i j : Fin a) (hij : i < j),
        g j * g i * (g j)⁻¹ =
          evalBasis (fun k : Fin i.val => g ⟨k.val, lt_trans k.isLt i.isLt⟩) (d.comm i j hij) * g i) →
      ∀ x : P, x ∈ Subgroup.closure (Set.range g) ↔ ∃ v : Fin a → Fin 2, x = evalBasis g v := by
  intro a
  induction a with
  | zero =>
    intro g _ _ _ x
    have hrange : Set.range g = ∅ := Set.range_eq_empty g
    rw [hrange, Subgroup.closure_empty, Subgroup.mem_bot]
    constructor
    · rintro rfl; exact ⟨Fin.elim0, rfl⟩
    · rintro ⟨_, rfl⟩; rfl
  | succ a ih =>
    intro g d hsq hcomm
    let g0 : Fin a → P := fun i => g (Fin.castSucc i)
    let d0 : CentralData a :=
      { sq := fun i => d.sq (Fin.castSucc i)
        comm := fun i j hij => d.comm (Fin.castSucc i) (Fin.castSucc j) (Fin.castSucc_lt_castSucc_iff.mpr hij) }
    have hH0 := ih g0 d0
      (fun i => hsq (Fin.castSucc i))
      (fun i j hij => hcomm (Fin.castSucc i) (Fin.castSucc j) (Fin.castSucc_lt_castSucc_iff.mpr hij))
    let H0 : Subgroup P := Subgroup.closure (Set.range g0)
    have hmem_prefix : ∀ (i : Fin a) (u : Fin i.val → Fin 2),
        evalBasis (fun k : Fin i.val => g ⟨k.val, lt_trans k.isLt (Fin.castSucc i).isLt⟩) u ∈ H0 := by
      intro i u
      have hgen : ∀ (m : ℕ) (hm : m ≤ a) (w : Fin m → Fin 2),
          evalBasis (fun k : Fin m => g ⟨k.val, by omega⟩) w ∈ H0 := by
        intro m
        induction m with
        | zero => intro _ _; exact H0.one_mem
        | succ m ihm =>
          intro hm w
          simp only [evalBasis]
          exact H0.mul_mem (ihm (Nat.le_of_succ_le hm) _)
            (H0.pow_mem (Subgroup.subset_closure ⟨⟨m, hm⟩, rfl⟩) _)
      exact hgen i.val (Nat.le_of_lt i.isLt) u
    have hga_sq : g (Fin.last a) ^ 2 ∈ H0 := by
      rw [hsq (Fin.last a)]
      exact (hH0 _).mpr ⟨d.sq (Fin.last a), rfl⟩
    have hga_conj : ∀ h ∈ H0, g (Fin.last a) * h * (g (Fin.last a))⁻¹ ∈ H0 := by
      intro h hh
      refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hh
      · rintro _ ⟨i, rfl⟩
        have hc := hcomm (Fin.castSucc i) (Fin.last a) (Fin.castSucc_lt_last i)
        change g (Fin.last a) * g (Fin.castSucc i) * (g (Fin.last a))⁻¹ ∈ H0
        rw [hc]
        exact H0.mul_mem (hmem_prefix i _) (Subgroup.subset_closure ⟨i, rfl⟩)
      · simp [H0.one_mem]
      · intro x y _ _ hx hy
        have heq : g (Fin.last a) * (x * y) * (g (Fin.last a))⁻¹ =
            (g (Fin.last a) * x * (g (Fin.last a))⁻¹) * (g (Fin.last a) * y * (g (Fin.last a))⁻¹) := by group
        rw [heq]
        exact H0.mul_mem hx hy
      · intro x _ hx
        have heq : g (Fin.last a) * x⁻¹ * (g (Fin.last a))⁻¹ =
            (g (Fin.last a) * x * (g (Fin.last a))⁻¹)⁻¹ := by group
        rw [heq]
        exact H0.inv_mem hx
    have hga_inv_conj : ∀ h ∈ H0, (g (Fin.last a))⁻¹ * h * g (Fin.last a) ∈ H0 := by
      intro h hh
      have heq : (g (Fin.last a))⁻¹ * h * g (Fin.last a) =
          (g (Fin.last a) ^ 2)⁻¹ * (g (Fin.last a) * h * (g (Fin.last a))⁻¹) * g (Fin.last a) ^ 2 := by group
      rw [heq]
      exact H0.mul_mem (H0.mul_mem (H0.inv_mem hga_sq) (hga_conj h hh)) hga_sq
    let S : Subgroup P :=
      { carrier := { x : P | ∃ h ∈ H0, ∃ ε : Fin 2, x = h * g (Fin.last a) ^ ε.val }
        one_mem' := ⟨1, H0.one_mem, 0, by simp⟩
        mul_mem' := by
          rintro _ _ ⟨h1, hh1, ε1, rfl⟩ ⟨h2, hh2, ε2, rfl⟩
          fin_cases ε1 <;> fin_cases ε2
          · exact ⟨h1 * h2, H0.mul_mem hh1 hh2, 0, by simp⟩
          · exact ⟨h1 * h2, H0.mul_mem hh1 hh2, 1, by simp [mul_assoc]⟩
          · refine ⟨h1 * (g (Fin.last a) * h2 * (g (Fin.last a))⁻¹),
              H0.mul_mem hh1 (hga_conj h2 hh2), 1, ?_⟩
            simp only [Fin.val_one, Fin.val_zero, pow_one, pow_zero, mul_one]
            group
          · refine ⟨h1 * (g (Fin.last a) * h2 * (g (Fin.last a))⁻¹) * g (Fin.last a) ^ 2,
              H0.mul_mem (H0.mul_mem hh1 (hga_conj h2 hh2)) hga_sq, 0, ?_⟩
            simp only [Fin.val_one, Fin.val_zero, pow_one, pow_zero, mul_one]
            group
        inv_mem' := by
          rintro _ ⟨h, hh, ε, rfl⟩
          fin_cases ε
          · exact ⟨h⁻¹, H0.inv_mem hh, 0, by simp⟩
          · refine ⟨((g (Fin.last a))⁻¹ * h⁻¹ * g (Fin.last a)) * (g (Fin.last a) ^ 2)⁻¹,
              H0.mul_mem (hga_inv_conj h⁻¹ (H0.inv_mem hh)) (H0.inv_mem hga_sq), 1, ?_⟩
            simp only [Fin.val_one, pow_one]
            group }
    have hSeq : Subgroup.closure (Set.range g) = S := by
      apply le_antisymm
      · rw [Subgroup.closure_le]
        rintro _ ⟨i, rfl⟩
        refine Fin.lastCases ?_ ?_ i
        · exact ⟨1, H0.one_mem, 1, by simp⟩
        · intro j
          exact ⟨g0 j, Subgroup.subset_closure ⟨j, rfl⟩, 0, by simp [g0]⟩
      · rintro _ ⟨h, hh, ε, rfl⟩
        have hH0_le : H0 ≤ Subgroup.closure (Set.range g) :=
          Subgroup.closure_mono (by rintro _ ⟨i, rfl⟩; exact ⟨Fin.castSucc i, rfl⟩)
        exact Subgroup.mul_mem _ (hH0_le hh)
          (Subgroup.pow_mem _ (Subgroup.subset_closure (Set.mem_range_self (Fin.last a))) _)
    intro x
    rw [hSeq]
    constructor
    · rintro ⟨h, hh, ε, rfl⟩
      obtain ⟨v0, rfl⟩ := (hH0 h).mp hh
      refine ⟨Fin.snoc v0 ε, ?_⟩
      simp only [evalBasis, Fin.snoc_castSucc, Fin.snoc_last]
      rfl
    · rintro ⟨v, rfl⟩
      exact ⟨evalBasis g0 (fun i => v (Fin.castSucc i)), (hH0 _).mpr ⟨_, rfl⟩, v (Fin.last a), rfl⟩

private lemma central_basis_unique {a : ℕ} :
    ∀ {P Q : Type*} [Group P] [Group Q] (g : Fin a → P) (g' : Fin a → Q) (d : CentralData a),
      IsCentralBasis g d → IsCentralBasis g' d →
        ∃ e : P ≃* Q, ∀ v : Fin a → Fin 2, e (evalBasis g v) = evalBasis g' v := by
  induction a with
  | zero =>
    intro P Q _ _ g g' d hP hQ
    let e0 : P ≃ Q := (Equiv.ofBijective (evalBasis g) hP.bij).symm.trans
      (Equiv.ofBijective (evalBasis g') hQ.bij)
    have hPsub : Subsingleton P := (Equiv.ofBijective (evalBasis g) hP.bij).symm.injective.subsingleton
    have hQsub : Subsingleton Q := (Equiv.ofBijective (evalBasis g') hQ.bij).symm.injective.subsingleton
    refine ⟨{ toEquiv := e0, map_mul' := fun _ _ => Subsingleton.elim _ _ },
      fun _ => Subsingleton.elim _ _⟩
  | succ a ih =>
    intro P Q _ _ g g' d hP hQ
    let g0 : Fin a → P := fun i => g (Fin.castSucc i)
    let g0' : Fin a → Q := fun i => g' (Fin.castSucc i)
    let d0 : CentralData a :=
      { sq := fun i => d.sq (Fin.castSucc i)
        comm := fun i j hij => d.comm (Fin.castSucc i) (Fin.castSucc j) (Fin.castSucc_lt_castSucc_iff.mpr hij) }
    let H : Subgroup P := Subgroup.closure (Set.range g0)
    let H' : Subgroup Q := Subgroup.closure (Set.range g0')
    have hH_mem := range_evalBasis_eq_closure g0 d0
      (fun i => hP.sq_eq (Fin.castSucc i))
      (fun i j hij => hP.comm_eq (Fin.castSucc i) (Fin.castSucc j) (Fin.castSucc_lt_castSucc_iff.mpr hij))
    have hH'_mem := range_evalBasis_eq_closure g0' d0
      (fun i => hQ.sq_eq (Fin.castSucc i))
      (fun i j hij => hQ.comm_eq (Fin.castSucc i) (Fin.castSucc j) (Fin.castSucc_lt_castSucc_iff.mpr hij))
    let gH : Fin a → H := fun i => ⟨g0 i, Subgroup.subset_closure ⟨i, rfl⟩⟩
    let gH' : Fin a → H' := fun i => ⟨g0' i, Subgroup.subset_closure ⟨i, rfl⟩⟩
    have hevalH : ∀ (m : ℕ) (hm : m ≤ a) (u : Fin m → Fin 2),
        ((evalBasis (fun k : Fin m => gH ⟨k.val, lt_of_lt_of_le k.isLt hm⟩) u : H) : P) =
          evalBasis (fun k : Fin m => g0 ⟨k.val, lt_of_lt_of_le k.isLt hm⟩) u :=
      fun m hm u => evalBasis_hom H.subtype _ u
    have hevalHa : ∀ u : Fin a → Fin 2, ((evalBasis gH u : H) : P) = evalBasis g0 u :=
      fun u => evalBasis_hom H.subtype gH u
    have hevalH' : ∀ (m : ℕ) (hm : m ≤ a) (u : Fin m → Fin 2),
        ((evalBasis (fun k : Fin m => gH' ⟨k.val, lt_of_lt_of_le k.isLt hm⟩) u : H') : Q) =
          evalBasis (fun k : Fin m => g0' ⟨k.val, lt_of_lt_of_le k.isLt hm⟩) u :=
      fun m hm u => evalBasis_hom H'.subtype _ u
    have hevalH'a : ∀ u : Fin a → Fin 2, ((evalBasis gH' u : H') : Q) = evalBasis g0' u :=
      fun u => evalBasis_hom H'.subtype gH' u
    have hcbH : IsCentralBasis gH d0 := by
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
      · intro v1 v2 hv
        have hvP : evalBasis g0 v1 = evalBasis g0 v2 := by
          have := congrArg Subtype.val hv
          rwa [hevalHa, hevalHa] at this
        have hsnoc : evalBasis g (Fin.snoc v1 0) = evalBasis g (Fin.snoc v2 0) := by
          simp only [evalBasis, Fin.snoc_castSucc, Fin.snoc_last, Fin.val_zero, pow_zero, mul_one]
          exact hvP
        have heq := hP.bij.1 hsnoc
        funext i
        have hi := congrFun heq (Fin.castSucc i)
        simpa using hi
      · intro ⟨x, hx⟩
        obtain ⟨v, hv⟩ := (hH_mem x).mp hx
        refine ⟨v, Subtype.ext ?_⟩
        rw [hevalHa]
        exact hv.symm
      · intro i
        apply Subtype.ext
        rw [SubmonoidClass.coe_pow, hevalH i.val (Nat.le_of_lt i.isLt)]
        exact hP.sq_eq (Fin.castSucc i)
      · intro i j hij
        apply Subtype.ext
        simp only [Subgroup.coe_mul, InvMemClass.coe_inv]
        rw [hevalH i.val (Nat.le_of_lt i.isLt)]
        exact hP.comm_eq (Fin.castSucc i) (Fin.castSucc j) (Fin.castSucc_lt_castSucc_iff.mpr hij)
    have hcbH' : IsCentralBasis gH' d0 := by
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
      · intro v1 v2 hv
        have hvQ : evalBasis g0' v1 = evalBasis g0' v2 := by
          have := congrArg Subtype.val hv
          rwa [hevalH'a, hevalH'a] at this
        have hsnoc : evalBasis g' (Fin.snoc v1 0) = evalBasis g' (Fin.snoc v2 0) := by
          simp only [evalBasis, Fin.snoc_castSucc, Fin.snoc_last, Fin.val_zero, pow_zero, mul_one]
          exact hvQ
        have heq := hQ.bij.1 hsnoc
        funext i
        have hi := congrFun heq (Fin.castSucc i)
        simpa using hi
      · intro ⟨x, hx⟩
        obtain ⟨v, hv⟩ := (hH'_mem x).mp hx
        refine ⟨v, Subtype.ext ?_⟩
        rw [hevalH'a]
        exact hv.symm
      · intro i
        apply Subtype.ext
        rw [SubmonoidClass.coe_pow, hevalH' i.val (Nat.le_of_lt i.isLt)]
        exact hQ.sq_eq (Fin.castSucc i)
      · intro i j hij
        apply Subtype.ext
        simp only [Subgroup.coe_mul, InvMemClass.coe_inv]
        rw [hevalH' i.val (Nat.le_of_lt i.isLt)]
        exact hQ.comm_eq (Fin.castSucc i) (Fin.castSucc j) (Fin.castSucc_lt_castSucc_iff.mpr hij)
    obtain ⟨eH, heH⟩ := ih gH gH' d0 hcbH hcbH'
    have heH_gen : ∀ i : Fin a, (eH (gH i) : Q) = g0' i := by
      intro i
      have h1 := heH (fun k => if k = i then 1 else 0)
      rw [evalBasis_single, evalBasis_single] at h1
      exact congrArg Subtype.val h1
    have hmemH : ∀ (i : Fin a) (u : Fin i.val → Fin 2),
        evalBasis (fun k : Fin i.val => g0 ⟨k.val, lt_trans k.isLt i.isLt⟩) u ∈ H := by
      intro i u
      have hm := (evalBasis (fun k : Fin i.val =>
        gH ⟨k.val, lt_of_lt_of_le k.isLt (Nat.le_of_lt i.isLt)⟩) u).2
      rw [hevalH i.val (Nat.le_of_lt i.isLt) u] at hm
      exact hm
    have heH_prefix : ∀ (i : Fin a) (u : Fin i.val → Fin 2),
        (eH ⟨evalBasis (fun k : Fin i.val => g0 ⟨k.val, lt_trans k.isLt i.isLt⟩) u,
          hmemH i u⟩ : Q) =
          evalBasis (fun k : Fin i.val => g0' ⟨k.val, lt_trans k.isLt i.isLt⟩) u := by
      intro i u
      have hsub : (⟨evalBasis (fun k : Fin i.val => g0 ⟨k.val, lt_trans k.isLt i.isLt⟩) u,
          hmemH i u⟩ : H) =
          evalBasis (fun k : Fin i.val => gH ⟨k.val, lt_trans k.isLt i.isLt⟩) u :=
        Subtype.ext (hevalH i.val (Nat.le_of_lt i.isLt) u).symm
      rw [hsub]
      have := evalBasis_hom ((H'.subtype).comp eH.toMonoidHom)
        (fun k : Fin i.val => gH ⟨k.val, lt_trans k.isLt i.isLt⟩) u
      refine this.trans ?_
      congr 1
      funext k
      exact heH_gen _
    have hga_sq_H : g (Fin.last a) ^ 2 ∈ H := by
      rw [hP.sq_eq (Fin.last a)]
      exact (hH_mem _).mpr ⟨d.sq (Fin.last a), rfl⟩
    have heH_sq : (eH ⟨g (Fin.last a) ^ 2, hga_sq_H⟩ : Q) = g' (Fin.last a) ^ 2 := by
      have h1 : (⟨g (Fin.last a) ^ 2, hga_sq_H⟩ : H) = evalBasis gH (d.sq (Fin.last a)) := by
        apply Subtype.ext
        rw [hevalHa]
        exact hP.sq_eq (Fin.last a)
      rw [h1, heH, hevalH'a]
      exact (hQ.sq_eq (Fin.last a)).symm
    have hga_conj : ∀ h : H, g (Fin.last a) * (h : P) * (g (Fin.last a))⁻¹ ∈ H := by
      intro ⟨h, hh⟩
      refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hh
      · rintro _ ⟨i, rfl⟩
        have hc := hP.comm_eq (Fin.castSucc i) (Fin.last a) (Fin.castSucc_lt_last i)
        change g (Fin.last a) * g (Fin.castSucc i) * (g (Fin.last a))⁻¹ ∈ H
        rw [hc]
        exact H.mul_mem (hmemH i _) (Subgroup.subset_closure ⟨i, rfl⟩)
      · simp [H.one_mem]
      · intro x y _ _ hx hy
        have heq : g (Fin.last a) * (x * y) * (g (Fin.last a))⁻¹ =
            (g (Fin.last a) * x * (g (Fin.last a))⁻¹) * (g (Fin.last a) * y * (g (Fin.last a))⁻¹) := by group
        rw [heq]; exact H.mul_mem hx hy
      · intro x _ hx
        have heq : g (Fin.last a) * x⁻¹ * (g (Fin.last a))⁻¹ =
            (g (Fin.last a) * x * (g (Fin.last a))⁻¹)⁻¹ := by group
        rw [heq]; exact H.inv_mem hx
    have heH_conj : ∀ h : H,
        (eH ⟨g (Fin.last a) * (h : P) * (g (Fin.last a))⁻¹, hga_conj h⟩ : Q) =
          g' (Fin.last a) * (eH h : Q) * (g' (Fin.last a))⁻¹ := by
      intro ⟨h, hh⟩
      refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hh
      · rintro _ ⟨i, rfl⟩
        have hcP := hP.comm_eq (Fin.castSucc i) (Fin.last a) (Fin.castSucc_lt_last i)
        have hcQ := hQ.comm_eq (Fin.castSucc i) (Fin.last a) (Fin.castSucc_lt_last i)
        have h1 : (⟨g (Fin.last a) * g0 i * (g (Fin.last a))⁻¹, hga_conj (gH i)⟩ : H) =
            evalBasis (fun k : Fin i.val => gH ⟨k.val, lt_trans k.isLt i.isLt⟩)
              (d.comm (Fin.castSucc i) (Fin.last a) (Fin.castSucc_lt_last i)) * gH i := by
          apply Subtype.ext
          simp only [Subgroup.coe_mul]
          rw [hevalH i.val (Nat.le_of_lt i.isLt)]
          exact hcP
        have h2 : (eH (evalBasis (fun k : Fin i.val => gH ⟨k.val, lt_trans k.isLt i.isLt⟩)
            (d.comm (Fin.castSucc i) (Fin.last a) (Fin.castSucc_lt_last i))) : Q) =
            evalBasis (fun k : Fin i.val => g0' ⟨k.val, lt_trans k.isLt i.isLt⟩)
              (d.comm (Fin.castSucc i) (Fin.last a) (Fin.castSucc_lt_last i)) := by
          rw [← heH_prefix i]
          exact congrArg (fun h => ((eH h : H') : Q)) (Subtype.ext (hevalH i.val (Nat.le_of_lt i.isLt) _))
        rw [h1, map_mul, Subgroup.coe_mul, h2, heH_gen i]
        exact hcQ.symm
      · have h1 : (⟨g (Fin.last a) * 1 * (g (Fin.last a))⁻¹, hga_conj 1⟩ : H) = 1 :=
          Subtype.ext (by simp)
        rw [h1]
        show ((eH 1 : H') : Q) = g' (Fin.last a) * ((eH 1 : H') : Q) * (g' (Fin.last a))⁻¹
        simp
      · intro x y hx hy ihx ihy
        have h1 : (⟨g (Fin.last a) * (x * y) * (g (Fin.last a))⁻¹, hga_conj ⟨x * y, H.mul_mem hx hy⟩⟩ : H) =
            ⟨g (Fin.last a) * x * (g (Fin.last a))⁻¹, hga_conj ⟨x, hx⟩⟩ *
            ⟨g (Fin.last a) * y * (g (Fin.last a))⁻¹, hga_conj ⟨y, hy⟩⟩ :=
          Subtype.ext (by simp [mul_assoc])
        have h2 : (⟨x * y, H.mul_mem hx hy⟩ : H) = ⟨x, hx⟩ * ⟨y, hy⟩ := rfl
        rw [h1, map_mul, Subgroup.coe_mul, ihx, ihy, h2, map_mul, Subgroup.coe_mul]
        group
      · intro x hx ihx
        have h1 : (⟨g (Fin.last a) * x⁻¹ * (g (Fin.last a))⁻¹, hga_conj ⟨x⁻¹, H.inv_mem hx⟩⟩ : H) =
            (⟨g (Fin.last a) * x * (g (Fin.last a))⁻¹, hga_conj ⟨x, hx⟩⟩ : H)⁻¹ :=
          Subtype.ext (by simp [mul_assoc])
        have h2 : (⟨x⁻¹, H.inv_mem hx⟩ : H) = (⟨x, hx⟩ : H)⁻¹ := rfl
        rw [h1, map_inv, InvMemClass.coe_inv, ihx, h2, map_inv, InvMemClass.coe_inv]
        group
    let eEquiv : P ≃ Q := (Equiv.ofBijective (evalBasis g) hP.bij).symm.trans
      (Equiv.ofBijective (evalBasis g') hQ.bij)
    have heEquiv_eval : ∀ v : Fin (a + 1) → Fin 2, eEquiv (evalBasis g v) = evalBasis g' v := by
      intro v
      simp [eEquiv]
    have heEquiv_h : ∀ (h : H) (ε : Fin 2),
        eEquiv ((h : P) * g (Fin.last a) ^ ε.val) = (eH h : Q) * g' (Fin.last a) ^ ε.val := by
      intro h ε
      obtain ⟨v0, hv0⟩ := hcbH.bij.2 h
      have hvP : (h : P) = evalBasis g0 v0 := by
        rw [← hv0, hevalHa]
      have hvQ : (eH h : Q) = evalBasis g0' v0 := by
        rw [← hv0, heH v0, hevalH'a]
      rw [hvP, hvQ]
      have hsnocP : evalBasis g0 v0 * g (Fin.last a) ^ ε.val = evalBasis g (Fin.snoc v0 ε) := by
        simp only [evalBasis, Fin.snoc_castSucc, Fin.snoc_last]; rfl
      have hsnocQ : evalBasis g0' v0 * g' (Fin.last a) ^ ε.val = evalBasis g' (Fin.snoc v0 ε) := by
        simp only [evalBasis, Fin.snoc_castSucc, Fin.snoc_last]; rfl
      rw [hsnocP, hsnocQ, heEquiv_eval]
    refine ⟨{ toEquiv := eEquiv, map_mul' := fun x y => ?_ }, heEquiv_eval⟩
    obtain ⟨vx, rfl⟩ := hP.bij.2 x
    obtain ⟨vy, rfl⟩ := hP.bij.2 y
    let hx : H := ⟨evalBasis g0 (fun i => vx (Fin.castSucc i)), (hH_mem _).mpr ⟨_, rfl⟩⟩
    let hy : H := ⟨evalBasis g0 (fun i => vy (Fin.castSucc i)), (hH_mem _).mpr ⟨_, rfl⟩⟩
    change eEquiv (((hx : P) * g (Fin.last a) ^ (vx (Fin.last a)).val) *
        ((hy : P) * g (Fin.last a) ^ (vy (Fin.last a)).val)) =
      eEquiv ((hx : P) * g (Fin.last a) ^ (vx (Fin.last a)).val) *
        eEquiv ((hy : P) * g (Fin.last a) ^ (vy (Fin.last a)).val)
    rw [heEquiv_h hx, heEquiv_h hy]
    generalize vx (Fin.last a) = εx
    generalize vy (Fin.last a) = εy
    have h01 : ∀ c : Fin 2, c = 0 ∨ c = 1 := by decide
    rcases h01 εx with rfl | rfl <;> rcases h01 εy with rfl | rfl
    · have hmul : ((hx : P) * g (Fin.last a) ^ (0 : Fin 2).val) *
          ((hy : P) * g (Fin.last a) ^ (0 : Fin 2).val) =
          ((hx * hy : H) : P) * g (Fin.last a) ^ (0 : Fin 2).val := by simp
      rw [hmul, heEquiv_h (hx * hy) 0, map_mul, Subgroup.coe_mul]
      simp
    · have hmul : ((hx : P) * g (Fin.last a) ^ (0 : Fin 2).val) *
          ((hy : P) * g (Fin.last a) ^ (1 : Fin 2).val) =
          ((hx * hy : H) : P) * g (Fin.last a) ^ (1 : Fin 2).val := by simp [mul_assoc]
      rw [hmul, heEquiv_h (hx * hy) 1, map_mul, Subgroup.coe_mul]
      simp [mul_assoc]
    · let cH : H := ⟨g (Fin.last a) * (hy : P) * (g (Fin.last a))⁻¹, hga_conj hy⟩
      have hmul : ((hx : P) * g (Fin.last a) ^ (1 : Fin 2).val) *
          ((hy : P) * g (Fin.last a) ^ (0 : Fin 2).val) =
          ((hx * cH : H) : P) * g (Fin.last a) ^ (1 : Fin 2).val := by
        simp only [Fin.val_zero, Fin.val_one, pow_one, pow_zero, mul_one, Subgroup.coe_mul, cH]
        group
      rw [hmul, heEquiv_h (hx * cH) 1, map_mul, Subgroup.coe_mul, heH_conj hy]
      simp only [Fin.val_zero, Fin.val_one, pow_one, pow_zero, mul_one]
      group
    · let cH : H := ⟨g (Fin.last a) * (hy : P) * (g (Fin.last a))⁻¹, hga_conj hy⟩
      let sqH : H := ⟨g (Fin.last a) ^ 2, hga_sq_H⟩
      have hmul : ((hx : P) * g (Fin.last a) ^ (1 : Fin 2).val) *
          ((hy : P) * g (Fin.last a) ^ (1 : Fin 2).val) =
          ((hx * cH * sqH : H) : P) * g (Fin.last a) ^ (0 : Fin 2).val := by
        simp only [Fin.val_zero, Fin.val_one, pow_one, pow_zero, mul_one, Subgroup.coe_mul, cH, sqH]
        group
      rw [hmul, heEquiv_h (hx * cH * sqH) 0, map_mul, map_mul, Subgroup.coe_mul, Subgroup.coe_mul,
          heH_conj hy, heH_sq]
      simp only [Fin.val_zero, Fin.val_one, pow_one, pow_zero, mul_one]
      group

private lemma sum_central_exp (a : ℕ) :
    ∑ i ∈ Finset.range a, (i + i * (a - 1 - i)) = a * (a ^ 2 - 1) / 6 := by
  induction a with
  | zero => simp
  | succ n ih =>
    have hsplit : ∑ i ∈ Finset.range (n + 1), (i + i * (n - i)) =
        (∑ i ∈ Finset.range n, (i + i * (n - 1 - i))) + ∑ i ∈ Finset.range n, i + n := by
      rw [Finset.sum_range_succ]
      simp only [Nat.sub_self, mul_zero, add_zero]
      congr 1
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' := Finset.mem_range.mp hi
      have h1 : n - i = (n - 1 - i) + 1 := by omega
      rw [h1, mul_add, mul_one]
      omega
    have hsum_i : ∑ i ∈ Finset.range n, i = n * (n - 1) / 2 := Finset.sum_range_id n
    have hdiv6 : ∀ k : ℕ, 6 ∣ k * (k ^ 2 - 1) := by
      intro k
      cases k with
      | zero => simp
      | succ m =>
        have hfac : (m + 1) * ((m + 1) ^ 2 - 1) = m * (m + 1) * (m + 2) := by
          have : (m + 1) ^ 2 - 1 = m * (m + 2) := by
            have : (m + 1) ^ 2 = m * (m + 2) + 1 := by ring
            omega
          rw [this]; ring
        rw [hfac]
        have h2 : 2 ∣ m * (m + 1) * (m + 2) :=
          dvd_mul_of_dvd_left (Nat.even_mul_succ_self m).two_dvd _
        have h3 : 3 ∣ m * (m + 1) * (m + 2) := by
          have : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
          rcases this with h | h | h
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero h) _) _
          · exact dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero (by omega)) _
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero (by omega)) _) _
        exact (by decide : Nat.Coprime 2 3).mul_dvd_of_dvd_of_dvd h2 h3
    simp only [Nat.add_sub_cancel]
    rw [hsplit, ih, hsum_i]
    have h6n := hdiv6 n
    have h6n1 := hdiv6 (n + 1)
    have h2n : 2 ∣ n * (n - 1) := by
      cases n with
      | zero => simp
      | succ m => simpa [mul_comm] using (Nat.even_mul_succ_self m).two_dvd
    have hsq1 : (n + 1) * ((n + 1) ^ 2 - 1) = n * (n ^ 2 - 1) + 3 * (n * (n - 1)) + 6 * n := by
      cases n with
      | zero => simp
      | succ m =>
        have h1 : (m + 1) ^ 2 - 1 = m * (m + 2) := by
          rw [show (m + 1) ^ 2 = m * (m + 2) + 1 by ring]; omega
        have h2 : (m + 2) ^ 2 - 1 = (m + 1) * (m + 3) := by
          rw [show (m + 2) ^ 2 = (m + 1) * (m + 3) + 1 by ring]; omega
        simp only [Nat.add_sub_cancel]
        rw [h1, h2]; ring
    omega

private def centralDataEquiv (a : ℕ) : CentralData a ≃
    (∀ i : Fin a, Fin i.val → Fin 2) × (∀ p : { p : Fin a × Fin a // p.1 < p.2 }, Fin p.1.1.val → Fin 2) :=
  { toFun := fun d => (d.sq, fun p => d.comm p.1.1 p.1.2 p.2)
    invFun := fun q => ⟨q.1, fun i j hij => q.2 ⟨(i, j), hij⟩⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

private instance centralDataFinite (a : ℕ) : Finite (CentralData a) :=
  Finite.of_equiv _ (centralDataEquiv a).symm

private lemma card_centralData (a : ℕ) : Nat.card (CentralData a) = 2 ^ (a * (a ^ 2 - 1) / 6) := by
  classical
  let e1 := centralDataEquiv a
  rw [Nat.card_congr e1, Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Fintype.card_pi, Fintype.card_pi]
  simp only [Fintype.card_fun, Fintype.card_fin]
  rw [Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum, ← pow_add]
  congr 1
  have h1 : ∑ i : Fin a, i.val = ∑ i ∈ Finset.range a, i := Fin.sum_univ_eq_sum_range id a
  have h2 : ∑ p : { p : Fin a × Fin a // p.1 < p.2 }, p.1.1.val =
      ∑ i ∈ Finset.range a, i * (a - 1 - i) := by
    have hs : ∑ p : { p : Fin a × Fin a // p.1 < p.2 }, p.1.1.val =
        ∑ p ∈ Finset.univ.filter (fun p : Fin a × Fin a => p.1 < p.2), p.1.val := by
      exact (Finset.sum_subtype _ (fun x => by simp) (fun p : Fin a × Fin a => p.1.val)).symm
    rw [hs, Finset.sum_filter, Fintype.sum_prod_type]
    have hrow : ∀ i : Fin a, ∑ j : Fin a, (if i < j then i.val else 0) = i.val * (a - 1 - i.val) := by
      intro i
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
      congr 1
      have er : Fin (a - 1 - i.val) ≃ {j : Fin a // i < j} :=
        { toFun := fun t => ⟨⟨i.val + 1 + t.val, by omega⟩, by change i.val < i.val + 1 + t.val; omega⟩
          invFun := fun j => ⟨j.1.val - i.val - 1, by have := j.1.isLt; have : i.val < j.1.val := j.2; omega⟩
          left_inv := fun t => Fin.ext (by simp; omega)
          right_inv := fun j => Subtype.ext (Fin.ext (by have : i.val < j.1.val := j.2; dsimp; omega)) }
      rw [← Fintype.card_subtype, ← Fintype.card_congr er, Fintype.card_fin]
    simp_rw [hrow]
    exact Fin.sum_univ_eq_sum_range (fun i => i * (a - 1 - i)) a
  rw [h1, h2, ← Finset.sum_add_distrib, sum_central_exp]

private lemma g_two_pow_le_central (a : ℕ) :
    Erdos1160.g (2 ^ a) ≤ 2 ^ (a * (a ^ 2 - 1) / 6) := by
  classical
  let mkQ : FiniteGrp.{0} → Quotient (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) :=
    Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0})
  let S : Finset (Quotient (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0})) :=
    (finite_groups_of_order (2 ^ a)).toFinset
  have hScard : S.card = Erdos1160.g (2 ^ a) := (Set.ncard_eq_toFinset_card _ _).symm
  let rep : S → FiniteGrp.{0} := fun c => (((Set.Finite.mem_toFinset _).mp c.2).choose)
  have hrep_card : ∀ c : S, Nat.card (rep c) = 2 ^ a := fun c =>
    (((Set.Finite.mem_toFinset _).mp c.2).choose_spec).1
  have hrep_mk : ∀ c : S, mkQ (rep c) = c.1 := fun c =>
    (((Set.Finite.mem_toFinset _).mp c.2).choose_spec).2
  let toD : S → CentralData a := fun c => (exists_central_basis a (rep c) (hrep_card c)).choose_spec.choose
  have htoD_inj : Function.Injective toD := by
    intro c1 c2 h
    have hg1 : IsCentralBasis (exists_central_basis a (rep c1) (hrep_card c1)).choose (toD c1) :=
      (exists_central_basis a (rep c1) (hrep_card c1)).choose_spec.choose_spec
    have hg2 : IsCentralBasis (exists_central_basis a (rep c2) (hrep_card c2)).choose (toD c2) :=
      (exists_central_basis a (rep c2) (hrep_card c2)).choose_spec.choose_spec
    rw [h] at hg1
    obtain ⟨e, _⟩ := central_basis_unique _ _ _ hg1 hg2
    apply Subtype.ext
    rw [← hrep_mk c1, ← hrep_mk c2]
    exact Quotient.sound (finiteGrp_iso_of_mulEquiv e)
  have hle := Nat.card_le_card_of_injective toD htoD_inj
  rw [Nat.card_eq_fintype_card, Fintype.card_coe, hScard, card_centralData] at hle
  exact hle

private lemma g_8_ab_nonab_le_8 :
    (Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) ''
      {P : FiniteGrp.{0} | Nat.card P = 8 ∧ ∀ x y : P, x * y = y * x}).ncard ≤ 8 ∧
    (Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) ''
      {P : FiniteGrp.{0} | Nat.card P = 8 ∧ ¬ ∀ x y : P, x * y = y * x}).ncard ≤ 8 := by
  classical
  let mkQ : FiniteGrp.{0} → Quotient (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) :=
    Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0})
  let bit : CentralData 3 → Fin 2 :=
    fun d => d.comm ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide) ⟨0, by decide⟩
  have hbit_card : ∀ b : Fin 2, Nat.card { d : CentralData 3 // bit d = b } = 8 := by
    intro b
    let flip : CentralData 3 ≃ CentralData 3 :=
      { toFun := fun d =>
          ⟨d.sq, fun i j hij k =>
            if i = ⟨1, by decide⟩ ∧ j = ⟨2, by decide⟩ then 1 - d.comm i j hij k
            else d.comm i j hij k⟩
        invFun := fun d =>
          ⟨d.sq, fun i j hij k =>
            if i = ⟨1, by decide⟩ ∧ j = ⟨2, by decide⟩ then 1 - d.comm i j hij k
            else d.comm i j hij k⟩
        left_inv := fun d => by
          cases d; simp only [CentralData.mk.injEq, true_and]
          funext i j hij k; split_ifs
          · exact (by decide : ∀ x : Fin 2, 1 - (1 - x) = x) _
          · rfl
        right_inv := fun d => by
          cases d; simp only [CentralData.mk.injEq, true_and]
          funext i j hij k; split_ifs
          · exact (by decide : ∀ x : Fin 2, 1 - (1 - x) = x) _
          · rfl }
    have hflip_bit : ∀ d : CentralData 3, bit (flip d) = 1 - bit d := by
      intro d; simp [bit, flip]
    have h01 : Nat.card { d : CentralData 3 // bit d = 0 } =
        Nat.card { d : CentralData 3 // bit d = 1 } := by
      refine Nat.card_congr
        { toFun := fun ⟨d, hd⟩ => ⟨flip d, by rw [hflip_bit, hd]; decide⟩
          invFun := fun ⟨d, hd⟩ => ⟨flip d, by rw [hflip_bit, hd]; decide⟩
          left_inv := fun ⟨d, _⟩ => Subtype.ext (flip.left_inv d)
          right_inv := fun ⟨d, _⟩ => Subtype.ext (flip.right_inv d) }
    have hsum : Nat.card { d : CentralData 3 // bit d = 0 } +
        Nat.card { d : CentralData 3 // bit d = 1 } = Nat.card (CentralData 3) := by
      have e : ({ d : CentralData 3 // bit d = 0 } ⊕ { d : CentralData 3 // bit d = 1 }) ≃
          CentralData 3 :=
        { toFun := Sum.elim Subtype.val Subtype.val
          invFun := fun d => if h : bit d = 0 then Sum.inl ⟨d, h⟩
            else Sum.inr ⟨d, by generalize hb : bit d = x at h ⊢; fin_cases x <;> simp_all⟩
          left_inv := fun s => by
            rcases s with ⟨d, hd⟩ | ⟨d, hd⟩
            · simp [hd]
            · simp [hd]
          right_inv := fun d => by dsimp only; split_ifs <;> rfl }
      rw [← Nat.card_sum, Nat.card_congr e]
    have h16 : Nat.card (CentralData 3) = 16 := by rw [card_centralData]; decide
    rcases (by decide : ∀ c : Fin 2, c = 0 ∨ c = 1) b with rfl | rfl <;> omega
  have hcomm_iff : ∀ (P : Type) [Group P] (g : Fin 3 → P) (d : CentralData 3),
      IsCentralBasis g d → ((∀ x y : P, x * y = y * x) ↔ bit d = 0) := by
    intro P _ g d hcb
    constructor
    · intro hcomm
      have hc := hcb.comm_eq ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide)
      have h1 : g ⟨2, by decide⟩ * g ⟨1, by decide⟩ * (g ⟨2, by decide⟩)⁻¹ = g ⟨1, by decide⟩ := by
        rw [hcomm]; group
      rw [h1] at hc
      have h2 : evalBasis (fun k : Fin 1 => g ⟨k.val, by omega⟩)
          (d.comm ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide)) = 1 := by
        have := mul_right_cancel (hc.symm.trans (one_mul _).symm)
        exact this
      have h3 : g ⟨0, by decide⟩ ^ (bit d).val = 1 := by
        simpa [evalBasis, bit] using h2
      by_contra hne
      have hb1 : bit d = 1 := by generalize hx : bit d = x at hne ⊢; fin_cases x <;> simp_all
      rw [hb1] at h3
      simp only [Fin.val_one, pow_one] at h3
      have h0 := hcb.bij.1 (show evalBasis g (fun i => if i = ⟨0, by decide⟩ then 1 else 0) =
          evalBasis g (fun _ => 0) by rw [evalBasis_single, evalBasis_zero, h3])
      have h0' := congrFun h0 ⟨0, by decide⟩
      simp at h0'
    · intro hb0
      have hgen_comm : ∀ i j : Fin 3, g i * g j = g j * g i := by
        have hlt_comm : ∀ (i j : Fin 3) (hij : i < j), g j * g i = g i * g j := by
          intro i j hij
          have hc := hcb.comm_eq i j hij
          have htriv : evalBasis (fun k : Fin i.val => g ⟨k.val, lt_trans k.isLt i.isLt⟩)
              (d.comm i j hij) = 1 := by
            fin_cases i
            · rfl
            · fin_cases j
              · exact (Fin.not_lt_zero _ hij).elim
              · exact (lt_irrefl _ hij).elim
              · change 1 * g ⟨0, by decide⟩ ^ (bit d).val = 1
                rw [hb0]; simp
            · fin_cases j <;> exact absurd hij (by decide)
          rw [htriv, one_mul] at hc
          exact (eq_mul_inv_iff_mul_eq.mp hc.symm).symm
        intro i j
        rcases lt_trichotomy i j with hij | rfl | hji
        · exact (hlt_comm i j hij).symm
        · rfl
        · exact hlt_comm j i hji
      have hclosure : Subgroup.closure (Set.range g) = ⊤ := by
        rw [eq_top_iff]
        intro x _
        obtain ⟨v, rfl⟩ := hcb.bij.2 x
        exact (range_evalBasis_eq_closure g d hcb.sq_eq hcb.comm_eq _).mpr ⟨v, rfl⟩
      intro x y
      have hx : x ∈ Subgroup.closure (Set.range g) := hclosure ▸ Subgroup.mem_top x
      have hy : y ∈ Subgroup.closure (Set.range g) := hclosure ▸ Subgroup.mem_top y
      refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hx
      · rintro _ ⟨i, rfl⟩
        refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hy
        · rintro _ ⟨j, rfl⟩; exact hgen_comm i j
        · simp
        · intro a b _ _ ha hb; rw [← mul_assoc, ha, mul_assoc, hb, ← mul_assoc]
        · intro a _ ha
          have : g i * a⁻¹ = a⁻¹ * g i := by
            rw [mul_inv_eq_iff_eq_mul, mul_assoc, ha, ← mul_assoc, inv_mul_cancel, one_mul]
          exact this
      · simp
      · intro a b _ _ ha hb; rw [mul_assoc, hb, ← mul_assoc, ha, mul_assoc]
      · intro a _ ha
        rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ha, mul_assoc, mul_inv_cancel, mul_one]
  constructor
  · have hfin : (mkQ '' {P : FiniteGrp.{0} | Nat.card P = 8 ∧ ∀ x y : P, x * y = y * x}).Finite :=
      (finite_groups_of_order 8).subset (by rintro _ ⟨P, ⟨h1, _⟩, rfl⟩; exact ⟨P, h1, rfl⟩)
    let S := hfin.toFinset
    let rep : S → FiniteGrp.{0} := fun c => (((Set.Finite.mem_toFinset _).mp c.2).choose)
    have hrep_card : ∀ c : S, Nat.card (rep c) = 8 := fun c =>
      (((Set.Finite.mem_toFinset _).mp c.2).choose_spec).1.1
    have hrep_comm : ∀ c : S, ∀ x y : rep c, x * y = y * x := fun c =>
      (((Set.Finite.mem_toFinset _).mp c.2).choose_spec).1.2
    have hrep_mk : ∀ c : S, mkQ (rep c) = c.1 := fun c =>
      (((Set.Finite.mem_toFinset _).mp c.2).choose_spec).2
    let toD : S → { d : CentralData 3 // bit d = 0 } := fun c =>
      ⟨(exists_central_basis 3 (rep c) (hrep_card c)).choose_spec.choose,
       (hcomm_iff (rep c) _ _ (exists_central_basis 3 (rep c) (hrep_card c)).choose_spec.choose_spec).mp
         (hrep_comm c)⟩
    have htoD_inj : Function.Injective toD := by
      intro c1 c2 h
      have hd : (toD c1).1 = (toD c2).1 := congrArg Subtype.val h
      have hg1 : IsCentralBasis (exists_central_basis 3 (rep c1) (hrep_card c1)).choose (toD c1).1 :=
        (exists_central_basis 3 (rep c1) (hrep_card c1)).choose_spec.choose_spec
      have hg2 : IsCentralBasis (exists_central_basis 3 (rep c2) (hrep_card c2)).choose (toD c2).1 :=
        (exists_central_basis 3 (rep c2) (hrep_card c2)).choose_spec.choose_spec
      rw [hd] at hg1
      obtain ⟨e, _⟩ := central_basis_unique _ _ _ hg1 hg2
      apply Subtype.ext
      rw [← hrep_mk c1, ← hrep_mk c2]
      exact Quotient.sound (finiteGrp_iso_of_mulEquiv e)
    have hle := Nat.card_le_card_of_injective toD htoD_inj
    rw [Nat.card_eq_fintype_card, Fintype.card_coe, hbit_card 0,
      ← Set.ncard_eq_toFinset_card _ hfin] at hle
    exact hle
  · have hfin : (mkQ '' {P : FiniteGrp.{0} | Nat.card P = 8 ∧ ¬ ∀ x y : P, x * y = y * x}).Finite :=
      (finite_groups_of_order 8).subset (by rintro _ ⟨P, ⟨h1, _⟩, rfl⟩; exact ⟨P, h1, rfl⟩)
    let S := hfin.toFinset
    let rep : S → FiniteGrp.{0} := fun c => (((Set.Finite.mem_toFinset _).mp c.2).choose)
    have hrep_card : ∀ c : S, Nat.card (rep c) = 8 := fun c =>
      (((Set.Finite.mem_toFinset _).mp c.2).choose_spec).1.1
    have hrep_nc : ∀ c : S, ¬ ∀ x y : rep c, x * y = y * x := fun c =>
      (((Set.Finite.mem_toFinset _).mp c.2).choose_spec).1.2
    have hrep_mk : ∀ c : S, mkQ (rep c) = c.1 := fun c =>
      (((Set.Finite.mem_toFinset _).mp c.2).choose_spec).2
    let toD : S → { d : CentralData 3 // bit d = 1 } := fun c =>
      ⟨(exists_central_basis 3 (rep c) (hrep_card c)).choose_spec.choose, by
        have hne : bit (exists_central_basis 3 (rep c) (hrep_card c)).choose_spec.choose ≠ 0 := by
          intro h0
          exact hrep_nc c
            ((hcomm_iff (rep c) _ _ (exists_central_basis 3 (rep c) (hrep_card c)).choose_spec.choose_spec).mpr h0)
        generalize hx : bit _ = x at hne ⊢; fin_cases x <;> simp_all⟩
    have htoD_inj : Function.Injective toD := by
      intro c1 c2 h
      have hd : (toD c1).1 = (toD c2).1 := congrArg Subtype.val h
      have hg1 : IsCentralBasis (exists_central_basis 3 (rep c1) (hrep_card c1)).choose (toD c1).1 :=
        (exists_central_basis 3 (rep c1) (hrep_card c1)).choose_spec.choose_spec
      have hg2 : IsCentralBasis (exists_central_basis 3 (rep c2) (hrep_card c2)).choose (toD c2).1 :=
        (exists_central_basis 3 (rep c2) (hrep_card c2)).choose_spec.choose_spec
      rw [hd] at hg1
      obtain ⟨e, _⟩ := central_basis_unique _ _ _ hg1 hg2
      apply Subtype.ext
      rw [← hrep_mk c1, ← hrep_mk c2]
      exact Quotient.sound (finiteGrp_iso_of_mulEquiv e)
    have hle := Nat.card_le_card_of_injective toD htoD_inj
    rw [Nat.card_eq_fintype_card, Fintype.card_coe, hbit_card 1,
      ← Set.ncard_eq_toFinset_card _ hfin] at hle
    exact hle

/-! ### Section 5: Arithmetic comparison for a ≥ 4 -/

private lemma exp_ineq_of_ge_four {a m : ℕ} (ha : 4 ≤ a) (hm : 2 * a + 1 ≤ m) :
    a + a * (a ^ 2 - 1) / 6 + (m - m / 3) * (m - m / 3) ≤
      (m / 3) * ((m - m / 3) * ((m - m / 3) + 1) / 2 - m / 3) := by
  obtain ⟨k, hk_def⟩ : ∃ k, k = m / 3 := ⟨_, rfl⟩
  obtain ⟨r, hr_def⟩ : ∃ r, r = m % 3 := ⟨_, rfl⟩
  have hmr : m = 3 * k + r := by omega
  have hr2 : r < 3 := by omega
  rw [← hk_def]
  have hd : m - k = 2 * k + r := by omega
  rw [hd]
  have hk : 3 ≤ k := by omega
  have ha_ub : 2 * a + 1 ≤ 3 * k + r := by omega
  obtain ⟨X, hX⟩ : ∃ X, X = (2 * k + r) * (2 * k + r + 1) / 2 := ⟨_, rfl⟩
  have hX2 : X * 2 = (2 * k + r) * (2 * k + r + 1) := by
    rw [hX]; exact Nat.div_mul_cancel (Nat.even_mul_succ_self _).two_dvd
  obtain ⟨D, hD⟩ : ∃ D, D = a * (a ^ 2 - 1) / 6 := ⟨_, rfl⟩
  have hD6 : D * 6 ≤ a * (a ^ 2 - 1) := by rw [hD]; exact Nat.div_mul_le_self _ 6
  rw [← hX, ← hD]
  have hkX : k ≤ X := by
    have h1 : 2 * k ≤ (2 * k + r) * (2 * k + r + 1) :=
      le_trans (Nat.le_add_right _ r) (Nat.le_mul_of_pos_right _ (by omega))
    omega
  have ha2 : 1 ≤ a ^ 2 := Nat.one_le_pow _ _ (by omega)
  zify [hkX, ha2] at hD6 hX2 ha_ub ⊢
  have hKX : (k : ℤ) * ((X : ℤ) * 2) = k * ((2 * k + r) * (2 * k + r + 1)) := by rw [hX2]
  have hcube : (2 * (a : ℤ)) ^ 3 ≤ (3 * (k : ℤ) + r - 1) ^ 3 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 3
  have hk' : (3 : ℤ) ≤ k := by exact_mod_cast hk
  have p1 : 0 ≤ (k : ℤ) ^ 2 * (k - 3) := mul_nonneg (sq_nonneg _) (by linarith)
  have p2 : 0 ≤ (k : ℤ) * (k - 3) := mul_nonneg (by linarith) (by linarith)
  interval_cases r <;> push_cast at hKX hcube ha_ub ⊢ <;> linarith

end Erdos1160H3

theorem OMA.solution : OMA.R_Erdos1160_erdos_1160_R2_H4_R1.H3 := by
  intro a p m ha hp hodd hlt hm _ hhi
  have h2a_lt_m : 2 * a < m := by
    have h1 : 2 ^ (2 * a) < 2 ^ m := by
      calc
        2 ^ (2 * a) = 2 ^ a * 2 ^ a := by rw [← pow_add, two_mul]
        _ < 2 ^ a * p := Nat.mul_lt_mul_of_pos_left hlt (by positivity)
        _ < 2 ^ m := hhi
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h1
  by_cases ha4 : 4 ≤ a
  · have hm_ge : 2 * a + 1 ≤ m := by omega
    have hkd : m / 3 ≤ m - m / 3 := by omega
    have hub1 := Erdos1160H3.g_two_pow_mul_prime_le hp hodd hlt
    have hub2 := Erdos1160H3.g_two_pow_le_central a
    have hub : Erdos1160.g (2 ^ a * p) ≤ 2 ^ (a + a * (a ^ 2 - 1) / 6) := by
      rw [pow_add]
      exact hub1.trans (Nat.mul_le_mul_left _ hub2)
    have hlb1 := Erdos1160H3.higman_lower_bound hkd
    have hlb2 := Erdos1160H3.card_inj_lin_le_pow (m - m / 3)
    have hdm : m - m / 3 + m / 3 = m := Nat.sub_add_cancel (Nat.div_le_self m 3)
    rw [hdm] at hlb1
    have hlb : 2 ^ (m / 3 * ((m - m / 3) * ((m - m / 3) + 1) / 2 - m / 3)) ≤
        2 ^ ((m - m / 3) * (m - m / 3)) * Erdos1160.g (2 ^ m) :=
      hlb1.trans (Nat.mul_le_mul_right _ hlb2)
    have hexp := Erdos1160H3.exp_ineq_of_ge_four ha4 hm_ge
    have hpow : 2 ^ (a + a * (a ^ 2 - 1) / 6) * 2 ^ ((m - m / 3) * (m - m / 3)) ≤
        2 ^ (m / 3 * ((m - m / 3) * ((m - m / 3) + 1) / 2 - m / 3)) := by
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by decide) hexp
    have hmul : 2 ^ ((m - m / 3) * (m - m / 3)) * Erdos1160.g (2 ^ a * p) ≤
        2 ^ ((m - m / 3) * (m - m / 3)) * Erdos1160.g (2 ^ m) := by
      calc
        2 ^ ((m - m / 3) * (m - m / 3)) * Erdos1160.g (2 ^ a * p)
            ≤ 2 ^ ((m - m / 3) * (m - m / 3)) * 2 ^ (a + a * (a ^ 2 - 1) / 6) :=
              Nat.mul_le_mul_left _ hub
        _ = 2 ^ (a + a * (a ^ 2 - 1) / 6) * 2 ^ ((m - m / 3) * (m - m / 3)) := mul_comm _ _
        _ ≤ 2 ^ (m / 3 * ((m - m / 3) * ((m - m / 3) + 1) / 2 - m / 3)) := hpow
        _ ≤ 2 ^ ((m - m / 3) * (m - m / 3)) * Erdos1160.g (2 ^ m) := hlb
    exact Nat.le_of_mul_le_mul_left hmul (by positivity)
  · interval_cases a
    · have hub1 := Erdos1160H3.g_two_pow_mul_prime_le hp hodd hlt
      have hub2 := Erdos1160H3.g_two_pow_le_central 1
      have hub : Erdos1160.g (2 ^ 1 * p) ≤ 2 := by
        calc
          Erdos1160.g (2 ^ 1 * p) ≤ 2 ^ 1 * Erdos1160.g (2 ^ 1) := hub1
          _ ≤ 2 ^ 1 * 2 ^ (1 * (1 ^ 2 - 1) / 6) := Nat.mul_le_mul_left _ hub2
          _ = 2 := by decide
      exact hub.trans (OMA.R_Erdos1160_erdos_1160_R2.two_le_g_two_pow (by omega))
    · have hub1 := Erdos1160H3.g_two_pow_mul_prime_le hp hodd hlt
      have hub2 := Erdos1160H3.g_two_pow_le_central 2
      have hub : Erdos1160.g (2 ^ 2 * p) ≤ 8 := by
        calc
          Erdos1160.g (2 ^ 2 * p) ≤ 2 ^ 2 * Erdos1160.g (2 ^ 2) := hub1
          _ ≤ 2 ^ 2 * 2 ^ (2 * (2 ^ 2 - 1) / 6) := Nat.mul_le_mul_left _ hub2
          _ = 8 := by decide
      have h32 : 8 ≤ Erdos1160.g (2 ^ 5) := Erdos1160H3.eight_le_g_32
      exact hub.trans (h32.trans (Erdos1160H3.g_two_pow_mono (by omega)))
    · have hub1 := Erdos1160H3.g_8_mul_prime_le hp hodd hlt
      obtain ⟨hab, hnc⟩ := Erdos1160H3.g_8_ab_nonab_le_8
      have hub : Erdos1160.g (2 ^ 3 * p) ≤ 96 := by
        change Erdos1160.g (8 * p) ≤ 96
        omega
      have h128 : 105 ≤ Erdos1160.g (2 ^ 7) := Erdos1160H3.g_128_ge_105
      exact hub.trans ((by decide : 96 ≤ 105).trans (h128.trans (Erdos1160H3.g_two_pow_mono (by omega))))

