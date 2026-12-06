import OMAReductions.R_Erdos1160_erdos_1160_R1_H2_R1_H2_R1_H1_R1
import Mathlib.Algebra.Category.Grp.FiniteGrp
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.CategoryTheory.IsomorphismClasses
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Set.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.GroupTheory.Frattini
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.Sylow
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Hom.Instances
import Mathlib.Algebra.Group.TransferInstance
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Set.Finite.Range
import Mathlib.Data.Setoid.Basic
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic

/-!
Proves `OMA.R_Erdos1160_erdos_1160_R1_H2_R1_H2_R1_H1_R1.H2`:
`g 40 ≤ g 32 ∧ g 56 ≤ g 32`.

- `24 ≤ g 32`: adapted from `Erdos1160H3Lower` in `proofs/Erdos1160.erdos_1160.R1.H2.R1.H1.R1.H3.lean`.
- Order-8 classification and `Hom(P, (ZMod p)ˣ)` bounds: adapted from `proofs/Erdos1160.erdos_1160.R2.H4.R1.H3.lean` (@Narden91).
- `g 40 ≤ 22`: Sylow forces `n_5 = 1`, and modding `Hom(C_2^3, (ZMod 5)ˣ)` by `MulAut (C_2^3)` leaves 2 orbits (`4 + 8 + 2 + 4 + 4 = 22`).
- `g 56 ≤ 17`: Sylow forces `n_7 ∈ {1, 8}`. `n_7 = 1` gives `2 + 4 + 2 + 4 + 4 = 16`.
  `n_7 = 8` yields 48 elements of order 7, forcing a unique normal Sylow 2-subgroup `P` of exponent 2
  (hence `P ≅ C_2^3`), and Sylow conjugacy in `MulAut (C_2^3)` (order `168 = 7 * 24`) leaves at most 1 class.
-/

namespace Erdos1160H3Lower

open CategoryTheory Erdos1160

private abbrev grpSetoid : Setoid FiniteGrp.{0} :=
  CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}

private lemma mulEquiv_of_iso {G H : FiniteGrp.{0}} (e : G ≅ H) : Nonempty (G ≃* H) :=
  ⟨{ toFun := e.hom.hom.hom
     invFun := e.inv.hom.hom
     left_inv := fun x => congrArg (fun f : G ⟶ G => f.hom.hom x) e.hom_inv_id
     right_inv := fun x => congrArg (fun f : H ⟶ H => f.hom.hom x) e.inv_hom_id
     map_mul' := e.hom.hom.hom.map_mul }⟩

private lemma finiteGrp_iso_of_mulEquiv {G H : FiniteGrp.{0}} (e : G ≃* H) : Nonempty (G ≅ H) :=
  ⟨{ hom := FiniteGrp.ofHom e.toMonoidHom
     inv := FiniteGrp.ofHom e.symm.toMonoidHom
     hom_inv_id := by ext x; exact e.symm_apply_apply x
     inv_hom_id := by ext x; exact e.apply_symm_apply x }⟩

private lemma classes_finite (k : ℕ) :
    (Quotient.mk grpSetoid '' {G : FiniteGrp.{0} | Nat.card G = k}).Finite := by
  classical
  let mkQ : (Fin k → Fin k → Fin k) → Set (Quotient grpSetoid) :=
    fun m => if h : ∃ g : Group (Fin k), g.mul = m then
      {Quotient.mk grpSetoid (@FiniteGrp.of (Fin k) h.choose _)}
    else ∅
  have hfin : (⋃ m : Fin k → Fin k → Fin k, mkQ m).Finite :=
    Set.finite_iUnion fun m => by
      dsimp only [mkQ]; split_ifs
      · exact Set.finite_singleton _
      · exact Set.finite_empty
  refine hfin.subset ?_
  rintro _ ⟨G, hG, rfl⟩
  have e : G ≃ Fin k := Finite.equivFinOfCardEq hG
  let gFin : Group (Fin k) := e.symm.group
  have hex : ∃ g : Group (Fin k), g.mul = gFin.mul := ⟨gFin, rfl⟩
  refine Set.mem_iUnion.mpr ⟨gFin.mul, ?_⟩
  dsimp only [mkQ]; rw [dif_pos hex, Set.mem_singleton_iff]
  apply Quotient.sound
  apply finiteGrp_iso_of_mulEquiv (G := G) (H := @FiniteGrp.of (Fin k) hex.choose _)
  exact {
    toFun := e, invFun := e.symm, left_inv := e.left_inv, right_inv := e.right_inv
    map_mul' := fun x y => by
      show e (x * y) = hex.choose.mul (e x) (e y)
      rw [hex.choose_spec]
      change e (x * y) = e (e.symm (e x) * e.symm (e y)); simp
  }

private def isStrictInc : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => Nat.blt a b && isStrictInc (b :: rest)

private lemma pairwise_lt_of_isStrictInc : ∀ l : List ℕ, isStrictInc l = true → l.Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: rest, h => by
    simp only [isStrictInc, Bool.and_eq_true, Nat.blt_eq] at h
    have ht := pairwise_lt_of_isStrictInc (b :: rest) h.2
    refine List.pairwise_cons.mpr ⟨?_, ht⟩
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hcr
    · exact h.1
    · exact lt_trans h.1 ((List.pairwise_cons.mp ht).1 c hcr)

private lemma nodup_of_isStrictInc {l : List ℕ} (h : isStrictInc l = true) : l.Nodup :=
  (pairwise_lt_of_isStrictInc l h).imp (fun hab => ne_of_lt hab)

/-! ### Elementary `Finite`-polymorphic invariants -/

private noncomputable def powCard (G : Type) [Group G] [Finite G] (k : ℕ) : ℕ :=
  letI := Fintype.ofFinite G
  letI := Classical.decEq G
  (Finset.univ.filter fun x : G => x ^ k = 1).card

private lemma powCard_eq_fintype (G : Type) [Group G] [Fintype G] [DecidableEq G] (k : ℕ) :
    powCard G k = (Finset.univ.filter fun x : G => x ^ k = 1).card := by
  dsimp only [powCard]
  convert rfl

private lemma powCard_congr {G H : Type} [Group G] [Finite G] [Group H] [Finite H]
    (e : G ≃* H) (k : ℕ) : powCard G k = powCard H k := by
  let := Fintype.ofFinite G; let := Fintype.ofFinite H
  let := Classical.decEq G; let := Classical.decEq H
  rw [powCard_eq_fintype, powCard_eq_fintype]
  refine Finset.card_bij (fun x _ => e x) ?_ (fun _ _ _ _ h => e.injective h) ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rw [← map_pow, hx, map_one]
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← map_pow, hy, map_one]

private lemma powCard_prod (G H : Type) [Group G] [Fintype G] [Group H] [Fintype H] (k : ℕ) :
    powCard (G × H) k = powCard G k * powCard H k := by
  let := Classical.decEq G; let := Classical.decEq H
  rw [powCard_eq_fintype (G × H), powCard_eq_fintype G, powCard_eq_fintype H, ← Finset.card_product]
  congr 1; ext ⟨x, y⟩; simp [Prod.ext_iff, Prod.pow_def]

private lemma powCard_mult_zmod (m k : ℕ) [NeZero m] :
    powCard (Multiplicative (ZMod m)) k = Nat.gcd m k := by
  let := Classical.decEq (Multiplicative (ZMod m))
  rw [powCard_eq_fintype]
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have heq : (Finset.univ.filter fun x : Multiplicative (ZMod m) => x ^ k = 1).card =
      (Finset.univ.filter fun x : ZMod m => k • x = 0).card :=
    Finset.card_bij (fun x _ => Multiplicative.toAdd x)
      (fun x hx => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        exact hx)
      (fun _ _ _ _ h => Multiplicative.toAdd.injective h)
      (fun y hy => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
        exact ⟨Multiplicative.ofAdd y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩, rfl⟩)
  rw [heq]
  set d := Nat.gcd m k
  have hdpos : 0 < d := Nat.gcd_pos_of_pos_left k hm
  set q := m / d
  have hmq : d * q = m := Nat.mul_div_cancel' (Nat.gcd_dvd_left m k)
  have hqpos : 0 < q := by
    by_contra h0
    have hq0 : q = 0 := Nat.eq_zero_of_not_pos h0
    rw [hq0, mul_zero] at hmq
    exact hm.ne' hmq.symm
  have hcop : Nat.Coprime q (k / d) := Nat.coprime_div_gcd_div_gcd hdpos
  have hiff : ∀ x : ZMod m, k • x = 0 ↔ q ∣ x.val := fun x => by
    rw [nsmul_eq_mul, show (k : ZMod m) * x = ((k * x.val : ℕ) : ZMod m) by simp,
      ZMod.natCast_eq_zero_iff]
    have hkd : d * (k / d) = k := Nat.mul_div_cancel' (Nat.gcd_dvd_right m k)
    generalize x.val = v
    constructor
    · intro h
      have h1 : d * q ∣ d * ((k / d) * v) := by
        rw [← mul_assoc, hmq, hkd]; exact h
      exact hcop.dvd_of_dvd_mul_left ((Nat.mul_dvd_mul_iff_left hdpos).mp h1)
    · rintro ⟨t, ht⟩
      refine ⟨(k / d) * t, ?_⟩
      calc k * v = (d * (k / d)) * (q * t) := by rw [hkd, ht]
        _ = (d * q) * ((k / d) * t) := by ring
        _ = m * ((k / d) * t) := by rw [hmq]
  have hbij : (Finset.univ.filter fun x : ZMod m => k • x = 0).card = (Finset.range d).card := by
    refine Finset.card_bij (fun x _ => x.val / q) ?_ ?_ ?_
    · intro x _; simp only [Finset.mem_range]
      exact (Nat.div_lt_iff_lt_mul hqpos).mpr (hmq.symm ▸ ZMod.val_lt x)
    · intro x₁ hx₁ x₂ hx₂ he
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
      apply ZMod.val_injective
      rw [← Nat.div_mul_cancel ((hiff x₁).mp hx₁), ← Nat.div_mul_cancel ((hiff x₂).mp hx₂), he]
    · intro r hr; simp only [Finset.mem_range] at hr
      have hlt : r * q < m := (Nat.mul_lt_mul_of_pos_right hr hqpos).trans_eq hmq
      refine ⟨((r * q : ℕ) : ZMod m), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hiff, ZMod.val_natCast_of_lt hlt]; exact ⟨r, by ring⟩
      · rw [ZMod.val_natCast_of_lt hlt, Nat.mul_div_cancel r hqpos]
  rw [hbij, Finset.card_range]

private lemma card_le_g_of_list {α : Type*} (n : ℕ) (l : List α)
    (toGrp : α → FiniteGrp.{0})
    (hcard : ∀ a ∈ l, Nat.card (toGrp a) = n)
    (hkey : ∃ f : FiniteGrp.{0} → ℕ,
      (∀ G H : FiniteGrp.{0}, Nonempty (G ≃* H) → f G = f H) ∧
      (l.map (fun a => f (toGrp a))).Nodup) :
    l.length ≤ g n := by
  classical
  rcases hkey with ⟨f, hfinv, hnodup⟩
  have hqnodup : (l.map (fun a => Quotient.mk grpSetoid (toGrp a))).Nodup := by
    refine List.Nodup.of_map
      (Quotient.lift f (fun G H h => hfinv G H (mulEquiv_of_iso (Classical.choice h)))) ?_
    rw [List.map_map]; exact hnodup
  have hsub : ((l.map (fun a => Quotient.mk grpSetoid (toGrp a))).toFinset : Set (Quotient grpSetoid)) ⊆
      Quotient.mk grpSetoid '' {G : FiniteGrp.{0} | Nat.card G = n} := by
    intro q hq; simp only [Finset.mem_coe, List.mem_toFinset, List.mem_map] at hq
    rcases hq with ⟨a, ha, rfl⟩; exact ⟨toGrp a, hcard a ha, rfl⟩
  calc l.length
      = (l.map (fun a => Quotient.mk grpSetoid (toGrp a))).length := (List.length_map _).symm
    _ = (l.map (fun a => Quotient.mk grpSetoid (toGrp a))).toFinset.card :=
        (List.toFinset_card_of_nodup hqnodup).symm
    _ = ((l.map (fun a => Quotient.mk grpSetoid (toGrp a))).toFinset : Set (Quotient grpSetoid)).ncard :=
        (Set.ncard_coe_finset _).symm
    _ ≤ g n := Set.ncard_le_ncard hsub (classes_finite n)

private lemma natCard_of (G : Type) [Group G] [Fintype G] :
    Nat.card (FiniteGrp.of G) = Fintype.card G := by
  change Nat.card G = Fintype.card G
  exact Nat.card_eq_fintype_card

private lemma card_mult_zmod (m : ℕ) [NeZero m] :
    Fintype.card (Multiplicative (ZMod m)) = m := by
  rw [Fintype.card_congr Multiplicative.toAdd, ZMod.card]

private lemma g_16_ge_5 : 5 ≤ g 16 := by
  let ab16 : List FiniteGrp.{0} := [
    FiniteGrp.of (Multiplicative (ZMod 16)),
    FiniteGrp.of (Multiplicative (ZMod 8) × Multiplicative (ZMod 2)),
    FiniteGrp.of (Multiplicative (ZMod 4) × Multiplicative (ZMod 4)),
    FiniteGrp.of (Multiplicative (ZMod 4) × Multiplicative (ZMod 2) × Multiplicative (ZMod 2)),
    FiniteGrp.of (Multiplicative (ZMod 2) × Multiplicative (ZMod 2) × Multiplicative (ZMod 2) × Multiplicative (ZMod 2))
  ]
  refine card_le_g_of_list 16 ab16 id ?_ ?_
  · intro G hG
    simp only [ab16, List.mem_cons, List.not_mem_nil, or_false] at hG
    rcases hG with rfl | rfl | rfl | rfl | rfl <;>
      simp only [id_eq, natCard_of, Fintype.card_prod, card_mult_zmod]
  · refine ⟨fun G => powCard G 2 * 100 + powCard G 4,
      fun G H ⟨e⟩ => by dsimp only; rw [powCard_congr e 2, powCard_congr e 4], ?_⟩
    change [
      powCard (Multiplicative (ZMod 16)) 2 * 100 + powCard (Multiplicative (ZMod 16)) 4,
      powCard (Multiplicative (ZMod 8) × Multiplicative (ZMod 2)) 2 * 100 + powCard (Multiplicative (ZMod 8) × Multiplicative (ZMod 2)) 4,
      powCard (Multiplicative (ZMod 4) × Multiplicative (ZMod 4)) 2 * 100 + powCard (Multiplicative (ZMod 4) × Multiplicative (ZMod 4)) 4,
      powCard (Multiplicative (ZMod 4) × Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) 2 * 100 + powCard (Multiplicative (ZMod 4) × Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) 4,
      powCard (Multiplicative (ZMod 2) × Multiplicative (ZMod 2) × Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) 2 * 100 + powCard (Multiplicative (ZMod 2) × Multiplicative (ZMod 2) × Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) 4
    ].Nodup
    simp only [powCard_prod, powCard_mult_zmod]
    decide

/-! ### Full scalar group invariant (Finite-polymorphic) -/

private def fPair (a b : ℕ) : ℕ :=
  if a == 0 && b == 0 then 0
  else
    let x := (a * 4111 + b + 1) % 1000000007
    (x * x * x) % 1000000007

private def packKey (nZ nInv cc sw : ℕ) : ℕ :=
  ((nZ * 100 + nInv) * 20000000 + cc) * 10000000000 + sw

private noncomputable def centCard (G : Type) [Group G] [Fintype G] (g : G) : ℕ :=
  letI := Classical.decEq G
  (Finset.univ.filter fun h : G => g * h = h * g).card

private noncomputable def sqCard (G : Type) [Group G] [Fintype G] (z : G) : ℕ :=
  letI := Classical.decEq G
  (Finset.univ.filter fun g : G => g * g = z).card

private noncomputable def commCard (G : Type) [Group G] [Fintype G] (z : G) : ℕ :=
  letI := Classical.decEq G
  (Finset.univ.filter fun p : G × G => p.1 * p.2 * p.1⁻¹ * p.2⁻¹ = z).card

private noncomputable def grpKeyF (G : Type) [Group G] [Fintype G] : ℕ :=
  letI := Classical.decEq G
  let nZ := (Finset.univ.filter fun g : G => centCard G g = Fintype.card G).card
  let nInv := (Finset.univ.filter fun g : G => g * g = 1).card
  let cc := ∑ g ∈ Finset.univ.filter (fun g : G => g * g = 1), (centCard G g) ^ 3
  let sw := ∑ z ∈ Finset.univ.filter (fun z : G => z ≠ 1), fPair (sqCard G z) (commCard G z)
  packKey nZ nInv cc sw

private noncomputable def grpKey (G : Type) [Group G] [Finite G] : ℕ :=
  @grpKeyF G _ (Fintype.ofFinite G)

private lemma grpKey_eq_fintype (G : Type) [Group G] [Fintype G] : grpKey G = grpKeyF G :=
  congrArg (@grpKeyF G _) (Subsingleton.elim _ _)

private lemma centCard_congr {G H : Type} [Group G] [Fintype G] [Group H] [Fintype H]
    (e : G ≃* H) (g : G) : centCard H (e g) = centCard G g := by
  classical
  dsimp only [centCard]
  refine Finset.card_bij (fun h _ => e.symm h) ?_ (fun _ _ _ _ h => e.symm.injective h) ?_
  · intro h hh; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh ⊢
    apply e.injective; simpa [map_mul] using hh
  · intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    exact ⟨e x, by simp [← map_mul, hx], e.symm_apply_apply x⟩

private lemma sqCard_congr {G H : Type} [Group G] [Fintype G] [Group H] [Fintype H]
    (e : G ≃* H) (z : G) : sqCard H (e z) = sqCard G z := by
  classical
  dsimp only [sqCard]
  refine Finset.card_bij (fun g _ => e.symm g) ?_ (fun _ _ _ _ h => e.symm.injective h) ?_
  · intro g hg; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
    apply e.injective; simpa [map_mul] using hg
  · intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    exact ⟨e x, by simp [← map_mul, hx], e.symm_apply_apply x⟩

private lemma commCard_congr {G H : Type} [Group G] [Fintype G] [Group H] [Fintype H]
    (e : G ≃* H) (z : G) : commCard H (e z) = commCard G z := by
  classical
  dsimp only [commCard]
  refine Finset.card_bij (fun p _ => (e.symm p.1, e.symm p.2)) ?_
    (fun _ _ _ _ h => Prod.ext (e.symm.injective (Prod.mk.inj h).1) (e.symm.injective (Prod.mk.inj h).2)) ?_
  · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    apply e.injective; simpa [map_mul, map_inv] using hp
  · intro q hq; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    refine ⟨(e q.1, e q.2), ?_, Prod.ext (e.symm_apply_apply _) (e.symm_apply_apply _)⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← map_inv, ← map_inv, ← map_mul, ← map_mul, ← map_mul, hq]

private lemma grpKey_congr {G H : Type} [Group G] [Finite G] [Group H] [Finite H]
    (e : G ≃* H) : grpKey G = grpKey H := by
  let := Fintype.ofFinite G; let := Fintype.ofFinite H
  classical
  rw [grpKey_eq_fintype, grpKey_eq_fintype]
  dsimp only [grpKeyF]
  have hcard : Fintype.card G = Fintype.card H := Fintype.card_congr e.toEquiv
  congr 1
  · refine Finset.card_bij (fun g _ => e g) ?_ (fun _ _ _ _ h => e.injective h) ?_
    · intro g hg; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
      rw [centCard_congr e, ← hcard, hg]
    · intro y hy; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have h := centCard_congr e (e.symm y); rw [e.apply_symm_apply] at h; rw [← h, hy, hcard]
  · refine Finset.card_bij (fun g _ => e g) ?_ (fun _ _ _ _ h => e.injective h) ?_
    · intro g hg; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
      rw [← map_mul, hg, map_one]
    · intro y hy; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      exact ⟨e.symm y, by simp [← map_mul, hy], e.apply_symm_apply y⟩
  · refine Finset.sum_nbij (fun g => e g) ?_ (fun _ _ _ _ h => e.injective h) ?_ ?_
    · intro g hg; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
      rw [← map_mul, hg, map_one]
    · intro y hy; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      exact ⟨e.symm y, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [← map_mul, hy, map_one]⟩), e.apply_symm_apply y⟩
    · intro g _; rw [centCard_congr e]
  · refine Finset.sum_nbij (fun z => e z) ?_ (fun _ _ _ _ h => e.injective h) ?_ ?_
    · intro z hz; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      intro he; exact hz (e.injective (he.trans (map_one e).symm))
    · intro y hy; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      exact ⟨e.symm y, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun he => hy (e.symm.injective (he.trans (map_one e.symm).symm))⟩), e.apply_symm_apply y⟩
    · intro z _; rw [sqCard_congr e, commCard_congr e]

/-! ### Polymorphic `C2G` over `F_2` -/

private class XorGrp (α : Type) where
  zero : α
  xadd : α → α → α
  xadd_assoc : ∀ a b c, xadd (xadd a b) c = xadd a (xadd b c)
  xadd_comm : ∀ a b, xadd a b = xadd b a
  zero_xadd : ∀ a, xadd zero a = a
  xadd_self : ∀ a, xadd a a = zero

private lemma xadd_zero {α : Type} [XorGrp α] (a : α) : XorGrp.xadd a XorGrp.zero = a := by
  rw [XorGrp.xadd_comm, XorGrp.zero_xadd]

private lemma xadd_left_cancel {α : Type} [XorGrp α] {a b c : α}
    (h : XorGrp.xadd a b = XorGrp.xadd a c) : b = c := by
  have h1 := congrArg (XorGrp.xadd a) h
  simpa [← XorGrp.xadd_assoc, XorGrp.xadd_self, XorGrp.zero_xadd] using h1

private lemma xadd_eq_zero_iff {α : Type} [XorGrp α] {a b : α} :
    XorGrp.xadd a b = XorGrp.zero ↔ a = b :=
  ⟨fun h => (xadd_left_cancel (h.trans (XorGrp.xadd_self a).symm)).symm, fun h => h ▸ XorGrp.xadd_self a⟩

private instance : XorGrp Bool where
  zero := false
  xadd := xor
  xadd_assoc := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  xadd_comm := fun a b => by cases a <;> cases b <;> rfl
  zero_xadd := fun a => by cases a <;> rfl
  xadd_self := fun a => by cases a <;> rfl

private instance {α β : Type} [XorGrp α] [XorGrp β] : XorGrp (α × β) where
  zero := (XorGrp.zero, XorGrp.zero)
  xadd p q := (XorGrp.xadd p.1 q.1, XorGrp.xadd p.2 q.2)
  xadd_assoc _p _q _r := Prod.ext (XorGrp.xadd_assoc _ _ _) (XorGrp.xadd_assoc _ _ _)
  xadd_comm _p _q := Prod.ext (XorGrp.xadd_comm _ _) (XorGrp.xadd_comm _ _)
  zero_xadd _p := Prod.ext (XorGrp.zero_xadd _) (XorGrp.zero_xadd _)
  xadd_self _p := Prod.ext (XorGrp.xadd_self _) (XorGrp.xadd_self _)

private structure BiAdd (X Y : Type) [XorGrp X] [XorGrp Y] where
  toFun : X → X → Y
  map_left : ∀ a b c, toFun (XorGrp.xadd a b) c = XorGrp.xadd (toFun a c) (toFun b c)
  map_right : ∀ a b c, toFun a (XorGrp.xadd b c) = XorGrp.xadd (toFun a b) (toFun a c)

private lemma BiAdd.zero_left {X Y : Type} [XorGrp X] [XorGrp Y] (B : BiAdd X Y) (c : X) :
    B.toFun XorGrp.zero c = XorGrp.zero := by
  have h := B.map_left XorGrp.zero XorGrp.zero c
  rwa [XorGrp.zero_xadd, XorGrp.xadd_self] at h

private lemma BiAdd.zero_right {X Y : Type} [XorGrp X] [XorGrp Y] (B : BiAdd X Y) (a : X) :
    B.toFun a XorGrp.zero = XorGrp.zero := by
  have h := B.map_right a XorGrp.zero XorGrp.zero
  rwa [XorGrp.zero_xadd, XorGrp.xadd_self] at h

private def BiAdd.alt {X Y : Type} [XorGrp X] [XorGrp Y] (B : BiAdd X Y) (a b : X) : Y :=
  XorGrp.xadd (B.toFun a b) (B.toFun b a)

private structure C2G {X Y : Type} [XorGrp X] [XorGrp Y] (B : BiAdd X Y) where
  x : X
  y : Y

private lemma C2G.ext {X Y : Type} [XorGrp X] [XorGrp Y] {B : BiAdd X Y}
    {g h : C2G B} (hx : g.x = h.x) (hy : g.y = h.y) : g = h := by
  cases g; cases h; simp only [C2G.mk.injEq]; exact ⟨hx, hy⟩

private def C2G.equivProd {X Y : Type} [XorGrp X] [XorGrp Y] (B : BiAdd X Y) :
    C2G B ≃ X × Y where
  toFun g := (g.x, g.y)
  invFun p := ⟨p.1, p.2⟩
  left_inv := fun ⟨_, _⟩ => rfl
  right_inv := fun ⟨_, _⟩ => rfl

private instance {X Y : Type} [XorGrp X] [XorGrp Y] [Fintype X] [Fintype Y] (B : BiAdd X Y) :
    Fintype (C2G B) := Fintype.ofEquiv (X × Y) (C2G.equivProd B).symm

private lemma C2G.card {X Y : Type} [XorGrp X] [XorGrp Y] [Fintype X] [Fintype Y] (B : BiAdd X Y) :
    Fintype.card (C2G B) = Fintype.card X * Fintype.card Y := by
  rw [Fintype.card_congr (C2G.equivProd B), Fintype.card_prod]

private instance {X Y : Type} [XorGrp X] [XorGrp Y] (B : BiAdd X Y) : Group (C2G B) where
  one := ⟨XorGrp.zero, XorGrp.zero⟩
  mul g h := ⟨XorGrp.xadd g.x h.x, XorGrp.xadd (XorGrp.xadd g.y h.y) (B.toFun g.x h.x)⟩
  inv g := ⟨g.x, XorGrp.xadd g.y (B.toFun g.x g.x)⟩
  mul_assoc a b c := by
    apply C2G.ext (XorGrp.xadd_assoc _ _ _)
    change XorGrp.xadd (XorGrp.xadd (XorGrp.xadd (XorGrp.xadd a.y b.y) (B.toFun a.x b.x)) c.y)
        (B.toFun (XorGrp.xadd a.x b.x) c.x) =
      XorGrp.xadd (XorGrp.xadd a.y (XorGrp.xadd (XorGrp.xadd b.y c.y) (B.toFun b.x c.x)))
        (B.toFun a.x (XorGrp.xadd b.x c.x))
    rw [B.map_left, B.map_right]; simp only [XorGrp.xadd_assoc]; congr 1
    rw [← XorGrp.xadd_assoc (B.toFun a.x b.x), XorGrp.xadd_comm (B.toFun a.x b.x) c.y,
      XorGrp.xadd_assoc]; congr 1
    rw [← XorGrp.xadd_assoc (B.toFun a.x b.x), ← XorGrp.xadd_assoc (B.toFun b.x c.x),
      XorGrp.xadd_comm (B.toFun b.x c.x) (B.toFun a.x b.x)]
    simp only [XorGrp.xadd_assoc]; rw [XorGrp.xadd_comm (B.toFun a.x c.x) (B.toFun b.x c.x)]
  one_mul a := C2G.ext (XorGrp.zero_xadd _) (by
    change XorGrp.xadd (XorGrp.xadd XorGrp.zero a.y) (B.toFun XorGrp.zero a.x) = a.y
    rw [XorGrp.zero_xadd, B.zero_left, xadd_zero])
  mul_one a := C2G.ext (xadd_zero _) (by
    change XorGrp.xadd (XorGrp.xadd a.y XorGrp.zero) (B.toFun a.x XorGrp.zero) = a.y
    rw [xadd_zero, B.zero_right, xadd_zero])
  inv_mul_cancel a := C2G.ext (XorGrp.xadd_self _) (by
    change XorGrp.xadd (XorGrp.xadd (XorGrp.xadd a.y (B.toFun a.x a.x)) a.y) (B.toFun a.x a.x) = XorGrp.zero
    rw [XorGrp.xadd_assoc]
    exact XorGrp.xadd_self _)

private lemma C2G.sq_eq {X Y : Type} [XorGrp X] [XorGrp Y] (B : BiAdd X Y) (g : C2G B) :
    g * g = ⟨XorGrp.zero, B.toFun g.x g.x⟩ :=
  C2G.ext (XorGrp.xadd_self _) (by dsimp only [HMul.hMul, Mul.mul]; rw [XorGrp.xadd_self, XorGrp.zero_xadd])

private lemma C2G.pow_four_eq_one {X Y : Type} [XorGrp X] [XorGrp Y] (B : BiAdd X Y) (g : C2G B) :
    g ^ 4 = 1 := by
  rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, sq, C2G.sq_eq, C2G.sq_eq]
  exact C2G.ext rfl (B.zero_left _)

private lemma C2G.comm_iff {X Y : Type} [XorGrp X] [XorGrp Y] (B : BiAdd X Y) (g h : C2G B) :
    g * h = h * g ↔ B.alt g.x h.x = XorGrp.zero := by
  constructor
  · intro he
    have hy : XorGrp.xadd (XorGrp.xadd g.y h.y) (B.toFun g.x h.x) =
        XorGrp.xadd (XorGrp.xadd h.y g.y) (B.toFun h.x g.x) := congrArg C2G.y he
    rw [XorGrp.xadd_comm h.y g.y] at hy
    exact xadd_eq_zero_iff.mpr (xadd_left_cancel hy)
  · intro ha
    exact C2G.ext (XorGrp.xadd_comm _ _) (by
      dsimp only [HMul.hMul, Mul.mul]; rw [XorGrp.xadd_comm g.y h.y, xadd_eq_zero_iff.mp ha])

private lemma C2G.commutator_eq {X Y : Type} [XorGrp X] [XorGrp Y] (B : BiAdd X Y) (g h : C2G B) :
    g * h * g⁻¹ * h⁻¹ = ⟨XorGrp.zero, B.alt g.x h.x⟩ := by
  rw [mul_assoc (g * h)]
  apply C2G.ext (XorGrp.xadd_self _)
  change XorGrp.xadd
    (XorGrp.xadd
      (XorGrp.xadd (XorGrp.xadd g.y h.y) (B.toFun g.x h.x))
      (XorGrp.xadd (XorGrp.xadd (XorGrp.xadd g.y (B.toFun g.x g.x))
        (XorGrp.xadd h.y (B.toFun h.x h.x))) (B.toFun g.x h.x)))
    (B.toFun (XorGrp.xadd g.x h.x) (XorGrp.xadd g.x h.x)) =
    XorGrp.xadd (B.toFun g.x h.x) (B.toFun h.x g.x)
  have x4 : ∀ p q r s : Y, XorGrp.xadd (XorGrp.xadd p q) (XorGrp.xadd r s) =
      XorGrp.xadd (XorGrp.xadd p r) (XorGrp.xadd q s) := fun p q r s => by
    simp only [XorGrp.xadd_assoc]; congr 1
    rw [← XorGrp.xadd_assoc q, XorGrp.xadd_comm q r, XorGrp.xadd_assoc]
  rw [x4 g.y (B.toFun g.x g.x) h.y (B.toFun h.x h.x),
      x4 (XorGrp.xadd g.y h.y) (B.toFun g.x h.x) _ (B.toFun g.x h.x),
      XorGrp.xadd_self, xadd_zero,
      ← XorGrp.xadd_assoc, XorGrp.xadd_self, XorGrp.zero_xadd,
      B.map_left, B.map_right, B.map_right,
      x4 (B.toFun g.x g.x) (B.toFun g.x h.x) (B.toFun h.x g.x) (B.toFun h.x h.x),
      XorGrp.xadd_comm (B.toFun g.x g.x) (B.toFun h.x g.x),
      x4 (B.toFun h.x g.x) (B.toFun g.x g.x) (B.toFun g.x h.x) (B.toFun h.x h.x),
      XorGrp.xadd_comm (XorGrp.xadd (B.toFun h.x g.x) (B.toFun g.x h.x)),
      ← XorGrp.xadd_assoc, XorGrp.xadd_self, XorGrp.zero_xadd, XorGrp.xadd_comm]

private lemma C2G.grpKey_eq {X Y : Type} [XorGrp X] [XorGrp Y] [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] (B : BiAdd X Y) :
    let cX : X → ℕ := fun x => (Finset.univ.filter fun x' : X => B.alt x x' = XorGrp.zero).card
    let sqX : Y → ℕ := fun v => (Finset.univ.filter fun x : X => B.toFun x x = v).card
    let wX : Y → ℕ := fun v => (Finset.univ.filter fun p : X × X => B.alt p.1 p.2 = v).card
    let S := Fintype.card Y
    grpKey (C2G B) = packKey
      (S * (Finset.univ.filter fun x : X => cX x = Fintype.card X).card)
      (S * (Finset.univ.filter fun x : X => B.toFun x x = XorGrp.zero).card)
      (S * ∑ x ∈ Finset.univ.filter (fun x : X => B.toFun x x = XorGrp.zero), (S * cX x) ^ 3)
      (∑ v ∈ Finset.univ.filter (fun v : Y => v ≠ XorGrp.zero), fPair (S * sqX v) (S * S * wX v)) := by
  classical
  rw [grpKey_eq_fintype]
  intro cX sqX wX S
  have hSpos : 0 < S := Fintype.card_pos_iff.mpr ⟨XorGrp.zero⟩
  have hcent : ∀ g : C2G B, centCard (C2G B) g = S * cX g.x := fun g => by
    dsimp only [centCard, cX, S]; rw [← Finset.card_univ (α := Y), ← Finset.card_product]
    refine Finset.card_bij (fun h _ => (h.y, h.x)) ?_
      (fun _ _ _ _ he => C2G.ext (Prod.mk.inj he).2 (Prod.mk.inj he).1) ?_
    · intro h hh; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product] at hh ⊢
      exact (C2G.comm_iff B g h).mp hh
    · rintro ⟨y, x⟩ hp; simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_filter, true_and] at hp
      exact ⟨⟨x, y⟩, by simp [C2G.comm_iff, hp], rfl⟩
  have hsq : ∀ z : C2G B, sqCard (C2G B) z = if z.x = XorGrp.zero then S * sqX z.y else 0 := fun z => by
    dsimp only [sqCard, sqX, S]; split_ifs with hz
    · rw [← Finset.card_univ (α := Y), ← Finset.card_product]
      refine Finset.card_bij (fun g _ => (g.y, g.x)) ?_
        (fun _ _ _ _ he => C2G.ext (Prod.mk.inj he).2 (Prod.mk.inj he).1) ?_
      · intro g hg; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product] at hg ⊢
        rw [C2G.sq_eq] at hg; exact congrArg C2G.y hg
      · rintro ⟨y, x⟩ hp; simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_filter, true_and] at hp
        exact ⟨⟨x, y⟩, by simp [C2G.sq_eq]; exact C2G.ext hz.symm hp, rfl⟩
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro g _ hg; rw [C2G.sq_eq] at hg; exact hz (congrArg C2G.x hg).symm
  have hcomm : ∀ z : C2G B, commCard (C2G B) z = if z.x = XorGrp.zero then S * S * wX z.y else 0 := fun z => by
    dsimp only [commCard, wX, S]; split_ifs with hz
    · rw [show Fintype.card Y * Fintype.card Y = (Finset.univ (α := Y × Y)).card by simp [Fintype.card_prod],
        ← Finset.card_product]
      refine Finset.card_bij (fun p _ => ((p.1.y, p.2.y), (p.1.x, p.2.x))) ?_
        (fun _ _ _ _ he => let h1 := Prod.mk.inj he
          Prod.ext (C2G.ext (Prod.mk.inj h1.2).1 (Prod.mk.inj h1.1).1)
            (C2G.ext (Prod.mk.inj h1.2).2 (Prod.mk.inj h1.1).2)) ?_
      · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product] at hp ⊢
        rw [C2G.commutator_eq] at hp; exact congrArg C2G.y hp
      · rintro ⟨⟨y₁, y₂⟩, ⟨x₁, x₂⟩⟩ hp
        simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_filter, true_and] at hp
        exact ⟨(⟨x₁, y₁⟩, ⟨x₂, y₂⟩), by simp [C2G.commutator_eq]; exact C2G.ext hz.symm hp, rfl⟩
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro p _ hp; rw [C2G.commutator_eq] at hp; exact hz (congrArg C2G.x hp).symm
  dsimp only [grpKeyF]; congr 1
  · rw [show S = (Finset.univ (α := Y)).card from Finset.card_univ.symm, ← Finset.card_product]
    refine Finset.card_bij (fun g _ => (g.y, g.x)) ?_
      (fun _ _ _ _ he => C2G.ext (Prod.mk.inj he).2 (Prod.mk.inj he).1) ?_
    · intro g hg; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product] at hg ⊢
      rw [hcent, C2G.card, mul_comm (Fintype.card X) S] at hg; exact Nat.eq_of_mul_eq_mul_left hSpos hg
    · rintro ⟨y, x⟩ hp; simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_filter, true_and] at hp
      exact ⟨⟨x, y⟩, by simp [hcent, C2G.card, hp, mul_comm, S], rfl⟩
  · rw [show S = (Finset.univ (α := Y)).card from Finset.card_univ.symm, ← Finset.card_product]
    refine Finset.card_bij (fun g _ => (g.y, g.x)) ?_
      (fun _ _ _ _ he => C2G.ext (Prod.mk.inj he).2 (Prod.mk.inj he).1) ?_
    · intro g hg; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product] at hg ⊢
      rw [C2G.sq_eq] at hg; exact congrArg C2G.y hg
    · rintro ⟨y, x⟩ hp; simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_filter, true_and] at hp
      exact ⟨⟨x, y⟩, by simp [C2G.sq_eq]; exact C2G.ext rfl hp, rfl⟩
  · have hsum := Finset.sum_nbij (s := Finset.univ.filter (fun g : C2G B => g * g = 1))
      (t := (Finset.univ (α := Y)) ×ˢ (Finset.univ.filter fun x : X => B.toFun x x = XorGrp.zero))
      (f := fun g : C2G B => (centCard (C2G B) g) ^ 3)
      (g := fun p : Y × X => (S * cX p.2) ^ 3)
      (i := fun g => (g.y, g.x))
      (fun g hg => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product] at hg ⊢
        rw [C2G.sq_eq] at hg; exact congrArg C2G.y hg)
      (fun _ _ _ _ he => C2G.ext (Prod.mk.inj he).2 (Prod.mk.inj he).1)
      (fun ⟨y, x⟩ hp => by
        simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_univ, Finset.mem_filter, true_and] at hp ⊢
        exact ⟨⟨x, y⟩, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [C2G.sq_eq]; exact C2G.ext rfl hp⟩), rfl⟩)
      (fun g _ => by dsimp only; rw [hcent])
    rw [hsum, Finset.sum_product]; dsimp only; rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  · have hzero : ∀ z : C2G B, z.x ≠ XorGrp.zero → fPair (sqCard (C2G B) z) (commCard (C2G B) z) = 0 := by
      intro z hz; rw [hsq, hcomm, if_neg hz, if_neg hz]; rfl
    rw [← Finset.sum_filter_of_ne (p := fun z : C2G B => z.x = XorGrp.zero) (fun z _ hne => by
      by_contra h; exact hne (hzero z h)), Finset.filter_filter]
    refine Finset.sum_nbij (fun z : C2G B => z.y) ?_ ?_ ?_ ?_
    · intro z hz; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      intro hy; exact hz.1 (C2G.ext hz.2 hy)
    · intro z₁ hz₁ z₂ hz₂ he
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hz₁ hz₂
      exact C2G.ext (hz₁.2.trans hz₂.2.symm) he
    · intro v hv; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      exact ⟨⟨XorGrp.zero, v⟩, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => hv (congrArg C2G.y h), rfl⟩), rfl⟩
    · intro z hz; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
      rw [hsq, hcomm, if_pos hz.2, if_pos hz.2]

/-! ### Fast Bool-struct evaluators (zero Nat division in inner loops) -/

private abbrev Vec2 := Bool × Bool
private abbrev Vec3 := Bool × Bool × Bool
private abbrev Vec4 := Bool × Bool × Bool × Bool

private structure Mat3 where
  b00 : Bool
  b01 : Bool
  b02 : Bool
  b11 : Bool
  b12 : Bool
  b22 : Bool

private structure Mat4 where
  b00 : Bool
  b01 : Bool
  b02 : Bool
  b03 : Bool
  b11 : Bool
  b12 : Bool
  b13 : Bool
  b22 : Bool
  b23 : Bool
  b33 : Bool

private def allVec2NZ : List Vec2 := [(true, false), (false, true), (true, true)]
private def allVec3 : List Vec3 :=
  [(false, false, false), (true, false, false), (false, true, false), (true, true, false),
   (false, false, true), (true, false, true), (false, true, true), (true, true, true)]
private def allVec3NZ : List Vec3 :=
  [(true, false, false), (false, true, false), (true, true, false),
   (false, false, true), (true, false, true), (false, true, true), (true, true, true)]
private def allVec4 : List Vec4 :=
  [(false,false,false,false), (true,false,false,false), (false,true,false,false), (true,true,false,false),
   (false,false,true,false),  (true,false,true,false),  (false,true,true,false),  (true,true,true,false),
   (false,false,false,true),  (true,false,false,true),  (false,true,false,true),  (true,true,false,true),
   (false,false,true,true),   (true,false,true,true),   (false,true,true,true),   (true,true,true,true)]

private lemma toFinset_allVec2NZ : allVec2NZ.toFinset = Finset.univ.filter (· ≠ (false, false)) := by decide
private lemma nodup_allVec2NZ : allVec2NZ.Nodup := by decide
private lemma toFinset_allVec3 : allVec3.toFinset = Finset.univ := by decide
private lemma nodup_allVec3 : allVec3.Nodup := by decide
private lemma toFinset_allVec3NZ : allVec3NZ.toFinset = Finset.univ.filter (· ≠ (false, false, false)) := by decide
private lemma nodup_allVec3NZ : allVec3NZ.Nodup := by decide
private lemma toFinset_allVec4 : allVec4.toFinset = Finset.univ := by decide
private lemma nodup_allVec4 : allVec4.Nodup := by decide

private lemma list_sum_eq_finset_sum {α : Type} [DecidableEq α] (l : List α) (hl : l.Nodup) (f : α → ℕ) :
    (l.map f).sum = ∑ x ∈ l.toFinset, f x := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.sum_cons, List.toFinset_cons, Finset.sum_insert (by simp [hl.1]), ih hl.2]

private lemma list_countP_eq_filter_card {α : Type} [DecidableEq α] (l : List α) (hl : l.Nodup) (p : α → Bool) :
    l.countP p = (l.toFinset.filter (fun x => p x = true)).card := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hl
    rw [List.countP_cons, List.toFinset_cons, Finset.filter_insert]
    cases hpa : p a <;> simp [hl.1, ih hl.2, Nat.add_comm]

private lemma bool_term_add_left (m a b c : Bool) :
    (m && xor a b && c) = xor (m && a && c) (m && b && c) := by
  cases m <;> cases a <;> cases b <;> cases c <;> rfl

private lemma bool_term_add_right (m a b c : Bool) :
    (m && a && xor b c) = xor (m && a && b) (m && a && c) := by
  cases m <;> cases a <;> cases b <;> cases c <;> rfl

private lemma xor_interchange (a b c d : Bool) :
    xor (xor a b) (xor c d) = xor (xor a c) (xor b d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

private def evalMat3 (m : Mat3) (x y : Vec3) : Bool :=
  xor (xor (m.b00 && x.1 && y.1) (xor (m.b01 && x.1 && y.2.1) (m.b02 && x.1 && y.2.2)))
      (xor (m.b11 && x.2.1 && y.2.1) (xor (m.b12 && x.2.1 && y.2.2) (m.b22 && x.2.2 && y.2.2)))

private lemma evalMat3_left (m : Mat3) (a b y : Vec3) :
    evalMat3 m (XorGrp.xadd a b) y = xor (evalMat3 m a y) (evalMat3 m b y) := by
  simp only [evalMat3, XorGrp.xadd, bool_term_add_left]; simp only [xor_interchange]

private lemma evalMat3_right (m : Mat3) (x a b : Vec3) :
    evalMat3 m x (XorGrp.xadd a b) = xor (evalMat3 m x a) (evalMat3 m x b) := by
  simp only [evalMat3, XorGrp.xadd, bool_term_add_right]; simp only [xor_interchange]

private def bi32 (m0 m1 : Mat3) : BiAdd Vec3 Vec2 where
  toFun x y := (evalMat3 m0 x y, evalMat3 m1 x y)
  map_left a b y := Prod.ext (evalMat3_left m0 a b y) (evalMat3_left m1 a b y)
  map_right x a b := Prod.ext (evalMat3_right m0 x a b) (evalMat3_right m1 x a b)

private def bi33 (m0 m1 m2 : Mat3) : BiAdd Vec3 Vec3 where
  toFun x y := (evalMat3 m0 x y, evalMat3 m1 x y, evalMat3 m2 x y)
  map_left a b y := Prod.ext (evalMat3_left m0 a b y) (Prod.ext (evalMat3_left m1 a b y) (evalMat3_left m2 a b y))
  map_right x a b := Prod.ext (evalMat3_right m0 x a b) (Prod.ext (evalMat3_right m1 x a b) (evalMat3_right m2 x a b))

private def evalMat4 (m : Mat4) (x y : Vec4) : Bool :=
  let r0 := xor (xor (m.b00 && x.1 && y.1) (m.b01 && x.1 && y.2.1))
                (xor (m.b02 && x.1 && y.2.2.1) (m.b03 && x.1 && y.2.2.2))
  let r1 := xor (m.b11 && x.2.1 && y.2.1)
                (xor (m.b12 && x.2.1 && y.2.2.1) (m.b13 && x.2.1 && y.2.2.2))
  let r2 := xor (m.b22 && x.2.2.1 && y.2.2.1)
                (xor (m.b23 && x.2.2.1 && y.2.2.2) (m.b33 && x.2.2.2 && y.2.2.2))
  xor r0 (xor r1 r2)

private lemma evalMat4_left (m : Mat4) (a b y : Vec4) :
    evalMat4 m (XorGrp.xadd a b) y = xor (evalMat4 m a y) (evalMat4 m b y) := by
  simp only [evalMat4, XorGrp.xadd, bool_term_add_left]; simp only [xor_interchange]

private lemma evalMat4_right (m : Mat4) (x a b : Vec4) :
    evalMat4 m x (XorGrp.xadd a b) = xor (evalMat4 m x a) (evalMat4 m x b) := by
  simp only [evalMat4, XorGrp.xadd, bool_term_add_right]; simp only [xor_interchange]

private def bi42 (m0 m1 : Mat4) : BiAdd Vec4 Vec2 where
  toFun x y := (evalMat4 m0 x y, evalMat4 m1 x y)
  map_left a b y := Prod.ext (evalMat4_left m0 a b y) (evalMat4_left m1 a b y)
  map_right x a b := Prod.ext (evalMat4_right m0 x a b) (evalMat4_right m1 x a b)

-- O(1) dot-product fiber formulas for Vec3 (dot3) and Vec4 (dot4)
private def dot3 (r y : Vec3) : Bool :=
  xor (r.1 && y.1) (xor (r.2.1 && y.2.1) (r.2.2 && y.2.2))

private def altRow3 (m : Mat3) (x : Vec3) : Vec3 :=
  ( xor (m.b01 && x.2.1) (m.b02 && x.2.2),
    xor (m.b01 && x.1) (m.b12 && x.2.2),
    xor (m.b02 && x.1) (m.b12 && x.2.1) )

private lemma xor_evalMat3_eq_dot3 (m : Mat3) (x y : Vec3) :
    xor (evalMat3 m x y) (evalMat3 m y x) = dot3 (altRow3 m x) y := by
  rcases m with ⟨b00,b01,b02,b11,b12,b22⟩
  rcases x with ⟨x0,x1,x2⟩; rcases y with ⟨y0,y1,y2⟩
  simp only [evalMat3, dot3, altRow3, Bool.and_xor_distrib_right]
  have hterm : ∀ b u v : Bool, (b && v && u) = (b && u && v) := fun b u v => by
    cases b <;> cases u <;> cases v <;> rfl
  rw [hterm b00 y0 x0, hterm b01 y0 x1, hterm b02 y0 x2,
      hterm b11 y1 x1, hterm b12 y1 x2, hterm b22 y2 x2]
  have hcan3 : ∀ d0 d1 d2 a1 a2 a3 a4 a5 a6 : Bool,
      xor (xor (xor d0 (xor a1 a2)) (xor d1 (xor a3 d2)))
          (xor (xor d0 (xor a4 a5)) (xor d1 (xor a6 d2))) =
      xor (xor a4 a5) (xor (xor a1 a6) (xor a2 a3)) := by
    intro d0 d1 d2 a1 a2 a3 a4 a5 a6
    have hd : ∀ u v w : Bool, xor (xor u v) (xor u w) = xor v w := by decide
    have hdr : ∀ u v w : Bool, xor (xor v u) (xor w u) = xor v w := by decide
    rw [xor_interchange, hd d0, hd d1, hdr d2]
    revert a1 a2 a3 a4 a5 a6; decide
  exact hcan3 _ _ _ _ _ _ _ _ _

private def dot4 (r y : Vec4) : Bool :=
  xor (xor (r.1 && y.1) (r.2.1 && y.2.1)) (xor (r.2.2.1 && y.2.2.1) (r.2.2.2 && y.2.2.2))

private def altRow4 (m : Mat4) (x : Vec4) : Vec4 :=
  ( xor (m.b01 && x.2.1) (xor (m.b02 && x.2.2.1) (m.b03 && x.2.2.2)),
    xor (m.b01 && x.1) (xor (m.b12 && x.2.2.1) (m.b13 && x.2.2.2)),
    xor (m.b02 && x.1) (xor (m.b12 && x.2.1) (m.b23 && x.2.2.2)),
    xor (m.b03 && x.1) (xor (m.b13 && x.2.1) (m.b23 && x.2.2.1)) )

private lemma xor_evalMat4_eq_dot4 (m : Mat4) (x y : Vec4) :
    xor (evalMat4 m x y) (evalMat4 m y x) = dot4 (altRow4 m x) y := by
  rcases m with ⟨b00,b01,b02,b03,b11,b12,b13,b22,b23,b33⟩
  rcases x with ⟨x0,x1,x2,x3⟩; rcases y with ⟨y0,y1,y2,y3⟩
  simp only [evalMat4, dot4, altRow4, Bool.and_xor_distrib_right]
  have hterm : ∀ b u v : Bool, (b && v && u) = (b && u && v) := fun b u v => by
    cases b <;> cases u <;> cases v <;> rfl
  rw [hterm b00 y0 x0, hterm b01 y0 x1, hterm b02 y0 x2, hterm b03 y0 x3,
      hterm b11 y1 x1, hterm b12 y1 x2, hterm b13 y1 x3,
      hterm b22 y2 x2, hterm b23 y2 x3, hterm b33 y3 x3]
  have hcan4 : ∀ d0 d1 d2 d3 p01 p02 p03 p12 p13 p23 q01 q02 q03 q12 q13 q23 : Bool,
      xor (xor (xor (xor d0 p01) (xor p02 p03)) (xor (xor d1 (xor p12 p13)) (xor d2 (xor p23 d3))))
          (xor (xor (xor d0 q01) (xor q02 q03)) (xor (xor d1 (xor q12 q13)) (xor d2 (xor q23 d3)))) =
      xor (xor (xor q01 (xor q02 q03)) (xor p01 (xor q12 q13)))
          (xor (xor p02 (xor p12 q23)) (xor p03 (xor p13 p23))) := by
    let φ : Bool → ZMod 2 := fun b => if b then 1 else 0
    have hφ_inj : Function.Injective φ := by decide
    have hφ_xor : ∀ a b : Bool, φ (xor a b) = φ a + φ b := by decide
    have h2 : ∀ z : ZMod 2, z + z = 0 := by decide
    intro d0 d1 d2 d3 p01 p02 p03 p12 p13 p23 q01 q02 q03 q12 q13 q23
    apply hφ_inj
    simp only [hφ_xor]
    have hkill : ∀ z : ZMod 2, (2 : ZMod 2) * z = 0 := by decide
    calc φ d0 + φ p01 + (φ p02 + φ p03) + (φ d1 + (φ p12 + φ p13) + (φ d2 + (φ p23 + φ d3))) +
          (φ d0 + φ q01 + (φ q02 + φ q03) + (φ d1 + (φ q12 + φ q13) + (φ d2 + (φ q23 + φ d3))))
        = 2 * φ d0 + 2 * φ d1 + 2 * φ d2 + 2 * φ d3 +
          (φ q01 + (φ q02 + φ q03) + (φ p01 + (φ q12 + φ q13)) +
            (φ p02 + (φ p12 + φ q23) + (φ p03 + (φ p13 + φ p23)))) := by ring
      _ = φ q01 + (φ q02 + φ q03) + (φ p01 + (φ q12 + φ q13)) +
            (φ p02 + (φ p12 + φ q23) + (φ p03 + (φ p13 + φ p23))) := by
          simp only [hkill, zero_add]
  exact hcan4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

private def fiber4 (r0 r1 : Vec4) (v : Vec2) : ℕ :=
  let z : Vec4 := (false, false, false, false)
  if r0 == z && r1 == z then (if v == (false, false) then 16 else 0)
  else if r1 == z then (if v.2 == false then 8 else 0)
  else if r0 == z then (if v.1 == false then 8 else 0)
  else if r0 == r1 then (if v.1 == v.2 then 8 else 0)
  else 4

private lemma card_dot4_eq (r : Vec4) (hr : r ≠ (false, false, false, false)) (b : Bool) :
    (Finset.univ.filter fun y : Vec4 => dot4 r y = b).card = 8 := by
  have hflip : ∃ f : Vec4 → Vec4, (∀ y, f (f y) = y) ∧ (∀ y, dot4 r (f y) = !(dot4 r y)) := by
    rcases r with ⟨r0, r1, r2, r3⟩
    by_cases h0 : r0 = true
    · subst h0; refine ⟨fun y => (!y.1, y.2.1, y.2.2.1, y.2.2.2), fun _ => by simp, ?_⟩
      rintro ⟨a,b1,c,d⟩; simp [dot4]
    · by_cases h1 : r1 = true
      · subst h1; refine ⟨fun y => (y.1, !y.2.1, y.2.2.1, y.2.2.2), fun _ => by simp, ?_⟩
        rintro ⟨a,b1,c,d⟩; simp [dot4]
      · by_cases h2 : r2 = true
        · subst h2; refine ⟨fun y => (y.1, y.2.1, !y.2.2.1, y.2.2.2), fun _ => by simp, ?_⟩
          rintro ⟨a,b1,c,d⟩; simp [dot4]
        · have h3 : r3 = true := by cases r0 <;> cases r1 <;> cases r2 <;> cases r3 <;> simp_all
          subst h3; refine ⟨fun y => (y.1, y.2.1, y.2.2.1, !y.2.2.2), fun _ => by simp, ?_⟩
          rintro ⟨a,b1,c,d⟩; simp [dot4]
  rcases hflip with ⟨f, hinv, hdot⟩
  have heq : (Finset.univ.filter fun y : Vec4 => dot4 r y = b).card =
      (Finset.univ.filter fun y : Vec4 => dot4 r y = !b).card :=
    Finset.card_bij (fun y _ => f y)
      (fun y hy => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢; rw [hdot, hy])
      (fun _ _ _ _ h => by have := congrArg f h; rwa [hinv, hinv] at this)
      (fun y hy => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
                      exact ⟨f y, by simp [hdot, hy], hinv y⟩)
  have hsum : (Finset.univ.filter fun y : Vec4 => dot4 r y = b).card +
      (Finset.univ.filter fun y : Vec4 => dot4 r y = !b).card = 16 := by
    rw [← Finset.card_union_of_disjoint]
    · have : (Finset.univ.filter fun y : Vec4 => dot4 r y = b) ∪
          (Finset.univ.filter fun y : Vec4 => dot4 r y = !b) = Finset.univ := by
        ext y; simp; cases dot4 r y <;> cases b <;> decide
      rw [this]; decide
    · rw [Finset.disjoint_left]; intro y h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      rw [h1] at h2; cases b <;> simp at h2
  omega

private lemma card_dot4_pair_indep (r0 r1 : Vec4)
    (h0 : r0 ≠ (false, false, false, false)) (h1 : r1 ≠ (false, false, false, false))
    (hne : r0 ≠ r1) (b0 b1 : Bool) :
    (Finset.univ.filter fun y : Vec4 => dot4 r0 y = b0 ∧ dot4 r1 y = b1).card = 4 := by
  have flip_only : ∀ (u v : Vec4), (u.1 = true ∧ v.1 = false) ∨ (u.2.1 = true ∧ v.2.1 = false) ∨
      (u.2.2.1 = true ∧ v.2.2.1 = false) ∨ (u.2.2.2 = true ∧ v.2.2.2 = false) →
      ∃ f : Vec4 → Vec4, (∀ y, f (f y) = y) ∧ (∀ y, dot4 u (f y) = !(dot4 u y)) ∧ (∀ y, dot4 v (f y) = dot4 v y) := by
    intro ⟨u0,u1,u2,u3⟩ ⟨v0,v1,v2,v3⟩ h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨fun y => (!y.1, y.2.1, y.2.2.1, y.2.2.2), fun _ => by simp, ?_, fun _ => by simp [dot4]⟩
      rintro ⟨a,b,c,d⟩; simp [dot4]
    · refine ⟨fun y => (y.1, !y.2.1, y.2.2.1, y.2.2.2), fun _ => by simp, ?_, fun _ => by simp [dot4]⟩
      rintro ⟨a,b,c,d⟩; simp [dot4]
    · refine ⟨fun y => (y.1, y.2.1, !y.2.2.1, y.2.2.2), fun _ => by simp, ?_, fun _ => by simp [dot4]⟩
      rintro ⟨a,b,c,d⟩; simp [dot4]
    · refine ⟨fun y => (y.1, y.2.1, y.2.2.1, !y.2.2.2), fun _ => by simp, ?_, fun _ => by simp [dot4]⟩
      rintro ⟨a,b,c,d⟩; simp [dot4]
  have half_of_flip : ∀ (u v : Vec4) (hv : v ≠ (false, false, false, false)) (bu bv : Bool),
      (∃ f : Vec4 → Vec4, (∀ y, f (f y) = y) ∧ (∀ y, dot4 u (f y) = !(dot4 u y)) ∧ (∀ y, dot4 v (f y) = dot4 v y)) →
      (Finset.univ.filter fun y : Vec4 => dot4 u y = bu ∧ dot4 v y = bv).card = 4 := by
    rintro u v hv bu bv ⟨f, hinv, hdu, hdv⟩
    have heq : (Finset.univ.filter fun y : Vec4 => dot4 u y = bu ∧ dot4 v y = bv).card =
        (Finset.univ.filter fun y : Vec4 => dot4 u y = !bu ∧ dot4 v y = bv).card :=
      Finset.card_bij (fun y _ => f y)
        (fun y hy => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢; exact ⟨by rw [hdu, hy.1], by rw [hdv, hy.2]⟩)
        (fun _ _ _ _ h => by have := congrArg f h; rwa [hinv, hinv] at this)
        (fun y hy => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
                        exact ⟨f y, by simp [hdu, hdv, hy.1, hy.2], hinv y⟩)
    have hsum : (Finset.univ.filter fun y : Vec4 => dot4 u y = bu ∧ dot4 v y = bv).card +
        (Finset.univ.filter fun y : Vec4 => dot4 u y = !bu ∧ dot4 v y = bv).card = 8 := by
      rw [← Finset.card_union_of_disjoint]
      · have : (Finset.univ.filter fun y : Vec4 => dot4 u y = bu ∧ dot4 v y = bv) ∪
            (Finset.univ.filter fun y : Vec4 => dot4 u y = !bu ∧ dot4 v y = bv) =
            Finset.univ.filter (fun y : Vec4 => dot4 v y = bv) := by
          ext y; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨by rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h, fun h => by cases dot4 u y <;> cases bu <;> simp [h]⟩
        rw [this]; exact card_dot4_eq v hv bv
      · rw [Finset.disjoint_left]; intro y h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        rw [h1.1] at h2; cases bu <;> simp at h2
    omega
  have hdiff : ((r0.1 = true ∧ r1.1 = false) ∨ (r0.2.1 = true ∧ r1.2.1 = false) ∨
      (r0.2.2.1 = true ∧ r1.2.2.1 = false) ∨ (r0.2.2.2 = true ∧ r1.2.2.2 = false)) ∨
      ((r1.1 = true ∧ r0.1 = false) ∨ (r1.2.1 = true ∧ r0.2.1 = false) ∨
      (r1.2.2.1 = true ∧ r0.2.2.1 = false) ∨ (r1.2.2.2 = true ∧ r0.2.2.2 = false)) := by
    clear flip_only half_of_flip h0 h1 b0 b1
    revert r0 r1 hne; decide
  rcases hdiff with hl | hr
  · exact half_of_flip r0 r1 h1 b0 b1 (flip_only r0 r1 hl)
  · have := half_of_flip r1 r0 h0 b1 b0 (flip_only r1 r0 hr)
    convert this using 2; ext y; simp [and_comm]

private lemma card_dot4_pair (r0 r1 : Vec4) (v : Vec2) :
    (Finset.univ.filter fun y : Vec4 => (dot4 r0 y, dot4 r1 y) = v).card = fiber4 r0 r1 v := by
  have hz : ∀ y : Vec4, dot4 (false, false, false, false) y = false := fun _ => rfl
  rcases v with ⟨v0, v1⟩; dsimp only [fiber4]
  simp only [Prod.mk.injEq]
  by_cases h0 : r0 = (false, false, false, false)
  · subst h0; by_cases h1 : r1 = (false, false, false, false)
    · subst h1; simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte, hz]
      cases v0 <;> cases v1 <;> decide
    · simp only [beq_self_eq_true, beq_eq_false_iff_ne.mpr h1, Bool.and_false, Bool.false_eq_true, ↓reduceIte, hz]
      cases v0
      · simp only [true_and, beq_self_eq_true, ↓reduceIte]; exact card_dot4_eq r1 h1 v1
      · simp only [Bool.false_eq_true, false_and, Finset.filter_false, Finset.card_empty]; rfl
  · by_cases h1 : r1 = (false, false, false, false)
    · subst h1
      simp only [beq_eq_false_iff_ne.mpr h0, beq_self_eq_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hz]
      cases v1
      · simp only [and_true, beq_self_eq_true, ↓reduceIte]; exact card_dot4_eq r0 h0 v0
      · simp only [Bool.false_eq_true, and_false, Finset.filter_false, Finset.card_empty]; rfl
    · by_cases heq : r0 = r1
      · subst heq
        simp only [beq_eq_false_iff_ne.mpr h0, Bool.and_self, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
        by_cases hv : v0 = v1
        · subst hv; simp only [and_self, beq_self_eq_true, ↓reduceIte]; exact card_dot4_eq r0 h0 v0
        · rw [if_neg (by simp [hv]), Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro y _ ⟨ha, hb⟩; exact hv (ha.symm.trans hb)
      · simp only [beq_eq_false_iff_ne.mpr h0, beq_eq_false_iff_ne.mpr h1, beq_eq_false_iff_ne.mpr heq,
          Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        exact card_dot4_pair_indep r0 r1 h0 h1 heq v0 v1

-- Fiber formula for Vec3 -> Vec2 and Vec3 -> Vec3 via 8-element tally (tiny!)
private def fiber32 (r0 r1 : Vec3) (v : Vec2) : ℕ :=
  let z : Vec3 := (false, false, false)
  if r0 == z && r1 == z then (if v == (false, false) then 8 else 0)
  else if r1 == z then (if v.2 == false then 4 else 0)
  else if r0 == z then (if v.1 == false then 4 else 0)
  else if r0 == r1 then (if v.1 == v.2 then 4 else 0)
  else 2

private lemma card_dot3_pair (r0 r1 : Vec3) (v : Vec2) :
    (Finset.univ.filter fun y : Vec3 => (dot3 r0 y, dot3 r1 y) = v).card = fiber32 r0 r1 v := by
  revert r0 r1 v; decide

-- For Vec3 -> Vec3 (only 8x8x8 = 512 triples of Vec3, or O(1) rank check!)
private def fiber33 (r0 r1 r2 : Vec3) (v : Vec3) : ℕ :=
  let z : Vec3 := (false, false, false)
  let x3 (a b : Vec3) : Vec3 := (xor a.1 b.1, xor a.2.1 b.2.1, xor a.2.2 b.2.2)
  if r0 == z then
    if v.1 == false then fiber32 r1 r2 (v.2.1, v.2.2) else 0
  else if r1 == z then
    if v.2.1 == false then fiber32 r0 r2 (v.1, v.2.2) else 0
  else if r1 == r0 then
    if v.1 == v.2.1 then fiber32 r0 r2 (v.1, v.2.2) else 0
  else if r2 == z then
    if v.2.2 == false then 2 else 0
  else if r2 == r0 then
    if v.2.2 == v.1 then 2 else 0
  else if r2 == r1 then
    if v.2.2 == v.2.1 then 2 else 0
  else if r2 == x3 r0 r1 then
    if v.2.2 == xor v.1 v.2.1 then 2 else 0
  else 1

private lemma card_dot3_triple (r0 r1 r2 : Vec3) (v : Vec3) :
    (Finset.univ.filter fun y : Vec3 => (dot3 r0 y, dot3 r1 y, dot3 r2 y) = v).card = fiber33 r0 r1 r2 v := by
  have hxr : ∀ a b y : Vec3, dot3 (xor a.1 b.1, xor a.2.1 b.2.1, xor a.2.2 b.2.2) y = xor (dot3 a y) (dot3 b y) := by
    rintro ⟨a0,a1,a2⟩ ⟨b0,b1,b2⟩ ⟨y0,y1,y2⟩
    simp only [dot3, Bool.and_xor_distrib_right, xor_interchange]
  have hz : ∀ y : Vec3, dot3 (false, false, false) y = false := fun _ => rfl
  have hcard_indep : ∀ u0 u1 u2 : Vec3, u0 ≠ (false,false,false) → u1 ≠ (false,false,false) →
      u1 ≠ u0 → u2 ≠ (false,false,false) → u2 ≠ u0 → u2 ≠ u1 →
      u2 ≠ (xor u0.1 u1.1, xor u0.2.1 u1.2.1, xor u0.2.2 u1.2.2) →
      ∀ w : Vec3, (Finset.univ.filter fun y : Vec3 => (dot3 u0 y, dot3 u1 y, dot3 u2 y) = w).card = 1 := by
    intro u0 u1 u2 h0 h1 h10 h2 h20 h21 h201 w
    let f : Vec3 → Vec3 := fun y => (dot3 u0 y, dot3 u1 y, dot3 u2 y)
    -- f is injective: actually prove surjective/injective via kernel = 0!
    -- Even easier: f is determined by matrix [u0; u1; u2], its dual map (c0,c1,c2) ↦ c0 u0 ⊕ c1 u1 ⊕ c2 u2 is injective!
    let g : Vec3 → Vec3 := fun c =>
      (xor (c.1 && u0.1) (xor (c.2.1 && u1.1) (c.2.2 && u2.1)),
       xor (c.1 && u0.2.1) (xor (c.2.1 && u1.2.1) (c.2.2 && u2.2.1)),
       xor (c.1 && u0.2.2) (xor (c.2.1 && u1.2.2) (c.2.2 && u2.2.2)))
    have hginj : Function.Injective g := by
      have hgadd : ∀ a b : Vec3, g (XorGrp.xadd a b) = XorGrp.xadd (g a) (g b) := fun a b => by
        simp only [g, XorGrp.xadd, Bool.and_xor_distrib_right, xor_interchange]
      intro a b hab
      have h0' : g (XorGrp.xadd a b) = (false, false, false) := by
        rw [hgadd, hab]; exact XorGrp.xadd_self _
      have hc0 : XorGrp.xadd a b = (false, false, false) := by
        rcases hq : XorGrp.xadd a b with ⟨c0, c1, c2⟩
        rw [hq] at h0'
        have hxeq : ∀ a b : Bool, xor a b = false → a = b := by decide
        have hxeq3 : ∀ a b c : Bool, xor a (xor b c) = false → c = xor a b := by decide
        cases c0 <;> cases c1 <;> cases c2 <;>
          simp only [g, Bool.false_and, Bool.true_and, Bool.false_xor, Bool.xor_false, Prod.mk.injEq] at h0'
        · rfl
        · exact absurd (Prod.ext h0'.1 (Prod.ext h0'.2.1 h0'.2.2)) h2
        · exact absurd (Prod.ext h0'.1 (Prod.ext h0'.2.1 h0'.2.2)) h1
        · exact absurd (Prod.ext (hxeq _ _ h0'.1).symm (Prod.ext (hxeq _ _ h0'.2.1).symm (hxeq _ _ h0'.2.2).symm)) h21
        · exact absurd (Prod.ext h0'.1 (Prod.ext h0'.2.1 h0'.2.2)) h0
        · exact absurd (Prod.ext (hxeq _ _ h0'.1).symm (Prod.ext (hxeq _ _ h0'.2.1).symm (hxeq _ _ h0'.2.2).symm)) h20
        · exact absurd (Prod.ext (hxeq _ _ h0'.1).symm (Prod.ext (hxeq _ _ h0'.2.1).symm (hxeq _ _ h0'.2.2).symm)) h10
        · exact absurd (Prod.ext (hxeq3 _ _ _ h0'.1) (Prod.ext (hxeq3 _ _ _ h0'.2.1) (hxeq3 _ _ _ h0'.2.2))) h201
      exact xadd_eq_zero_iff.mp hc0
    have hgsurj : Function.Surjective g := (Fintype.bijective_iff_injective_and_card g).mpr ⟨hginj, rfl⟩ |>.2
    have hdot_adj : ∀ c y : Vec3, dot3 (g c) y = dot3 c (f y) := by
      rintro ⟨c0,c1,c2⟩ ⟨y0,y1,y2⟩
      simp only [dot3, g, f, Bool.and_xor_distrib_right, Bool.and_xor_distrib_left]
      simp only [Bool.and_assoc, xor_interchange]
    have hfinj : Function.Injective f := by
      intro y₁ y₂ hf
      have hall : ∀ e : Vec3, dot3 e y₁ = dot3 e y₂ := fun e => by
        obtain ⟨c, rfl⟩ := hgsurj e; rw [hdot_adj, hdot_adj, hf]
      have h1' := hall (true, false, false)
      have h2' := hall (false, true, false)
      have h3' := hall (false, false, true)
      simp [dot3] at h1' h2' h3'
      exact Prod.ext h1' (Prod.ext h2' h3')
    obtain ⟨y0, hy0⟩ := ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, rfl⟩).2 w
    have hsing : (Finset.univ.filter fun y : Vec3 => f y = w) = {y0} := by
      ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h => hfinj (h.trans hy0.symm), fun h => h ▸ hy0⟩
    rw [hsing, Finset.card_singleton]
  rcases v with ⟨v0, v1, v2⟩
  dsimp only [fiber33]
  simp only [Prod.mk.injEq]
  by_cases h0 : r0 = (false, false, false)
  · subst h0; simp only [beq_self_eq_true, ↓reduceIte, hz]
    cases v0
    · simp only [true_and, beq_self_eq_true, ↓reduceIte]
      simpa only [Prod.mk.injEq] using card_dot3_pair r1 r2 (v1, v2)
    · simp only [Bool.false_eq_true, false_and, Finset.filter_false, Finset.card_empty]; rfl
  · by_cases h1 : r1 = (false, false, false)
    · subst h1; simp only [beq_eq_false_iff_ne.mpr h0, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, hz]
      cases v1
      · simp only [true_and, beq_self_eq_true, ↓reduceIte]
        simpa only [Prod.mk.injEq] using card_dot3_pair r0 r2 (v0, v2)
      · simp only [Bool.false_eq_true, false_and, and_false, Finset.filter_false, Finset.card_empty]; rfl
    · by_cases h10 : r1 = r0
      · subst h10; simp only [beq_eq_false_iff_ne.mpr h0, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
        by_cases hv : v0 = v1
        · subst hv; simp only [beq_self_eq_true, ↓reduceIte]
          rw [← card_dot3_pair r1 r2 (v0, v2)]; congr 1; ext y
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
          exact ⟨fun ⟨a, _, c⟩ => ⟨a, c⟩, fun ⟨a, c⟩ => ⟨a, a, c⟩⟩
        · rw [if_neg (by simp [hv]), Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro y _ ⟨ha, hb, _⟩; exact hv (ha.symm.trans hb)
      · have hpair : ∀ w0 w1 : Bool, (Finset.univ.filter fun y : Vec3 => dot3 r0 y = w0 ∧ dot3 r1 y = w1).card = 2 := by
          intro w0 w1; have := card_dot3_pair r0 r1 (w0, w1)
          simp only [Prod.mk.injEq, fiber32, beq_eq_false_iff_ne.mpr h0, beq_eq_false_iff_ne.mpr h1,
            beq_eq_false_iff_ne.mpr (Ne.symm h10), Bool.false_and, Bool.false_eq_true, ↓reduceIte] at this
          exact this
        by_cases h2 : r2 = (false, false, false)
        · subst h2
          simp only [beq_eq_false_iff_ne.mpr h0, beq_eq_false_iff_ne.mpr h1, beq_eq_false_iff_ne.mpr h10,
            Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, hz]
          cases v2
          · simp only [and_true, beq_self_eq_true, ↓reduceIte]; exact hpair v0 v1
          · simp only [Bool.false_eq_true, and_false, Finset.filter_false, Finset.card_empty]; rfl
        · by_cases h20 : r2 = r0
          · subst h20
            simp only [beq_eq_false_iff_ne.mpr h0, beq_eq_false_iff_ne.mpr h1, beq_eq_false_iff_ne.mpr h10,
              Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
            by_cases hv : v2 = v0
            · subst hv; simp only [beq_self_eq_true, ↓reduceIte]
              rw [← hpair v2 v1]; congr 1; ext y
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨fun ⟨a, b, _⟩ => ⟨a, b⟩, fun ⟨a, b⟩ => ⟨a, b, a⟩⟩
            · rw [if_neg (by simp [hv]), Finset.card_eq_zero, Finset.filter_eq_empty_iff]
              intro y _ ⟨ha, _, hc⟩; exact hv (hc.symm.trans ha)
          · by_cases h21 : r2 = r1
            · subst h21
              simp only [beq_eq_false_iff_ne.mpr h0, beq_eq_false_iff_ne.mpr h1, beq_eq_false_iff_ne.mpr h10,
                Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
              by_cases hv : v2 = v1
              · subst hv; simp only [beq_self_eq_true, ↓reduceIte]
                rw [← hpair v0 v2]; congr 1; ext y
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                exact ⟨fun ⟨a, b, _⟩ => ⟨a, b⟩, fun ⟨a, b⟩ => ⟨a, b, b⟩⟩
              · rw [if_neg (by simp [hv]), Finset.card_eq_zero, Finset.filter_eq_empty_iff]
                intro y _ ⟨_, hb, hc⟩; exact hv (hc.symm.trans hb)
            · by_cases h201 : r2 = (xor r0.1 r1.1, xor r0.2.1 r1.2.1, xor r0.2.2 r1.2.2)
              · subst h201
                simp only [beq_eq_false_iff_ne.mpr h0, beq_eq_false_iff_ne.mpr h1, beq_eq_false_iff_ne.mpr h10,
                  beq_eq_false_iff_ne.mpr h2, beq_eq_false_iff_ne.mpr h20, beq_eq_false_iff_ne.mpr h21,
                  Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, hxr]
                by_cases hv : v2 = xor v0 v1
                · subst hv; simp only [beq_self_eq_true, ↓reduceIte]
                  rw [← hpair v0 v1]; congr 1; ext y
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                  exact ⟨fun ⟨a, b, _⟩ => ⟨a, b⟩, fun ⟨a, b⟩ => ⟨a, b, by rw [a, b]⟩⟩
                · rw [if_neg (by simp [hv]), Finset.card_eq_zero, Finset.filter_eq_empty_iff]
                  intro y _ ⟨ha, hb, hc⟩; exact hv (by rw [← hc, ha, hb])
              · simp only [beq_eq_false_iff_ne.mpr h0, beq_eq_false_iff_ne.mpr h1, beq_eq_false_iff_ne.mpr h10,
                  beq_eq_false_iff_ne.mpr h2, beq_eq_false_iff_ne.mpr h20, beq_eq_false_iff_ne.mpr h21,
                  beq_eq_false_iff_ne.mpr h201, Bool.false_eq_true, ↓reduceIte]
                simpa only [Prod.mk.injEq] using hcard_indep r0 r1 r2 h0 h1 h10 h2 h20 h21 h201 (v0, v1, v2)

private def fastKey32 (m0 m1 : Mat3) : ℕ :=
  let cX (x : Vec3) := fiber32 (altRow3 m0 x) (altRow3 m1 x) (false, false)
  let isSq0 (x : Vec3) := (evalMat3 m0 x x == false) && (evalMat3 m1 x x == false)
  let nZ := 4 * allVec3.countP (fun x => cX x == 8)
  let nInv := 4 * allVec3.countP isSq0
  let cc := 4 * (allVec3.map fun x => if isSq0 x then (4 * cX x) ^ 3 else 0).sum
  let sqX (v : Vec2) := allVec3.countP fun x => (evalMat3 m0 x x == v.1) && (evalMat3 m1 x x == v.2)
  let wX (v : Vec2) := (allVec3.map fun x => fiber32 (altRow3 m0 x) (altRow3 m1 x) v).sum
  let sw := (allVec2NZ.map fun v => fPair (4 * sqX v) (16 * wX v)).sum
  packKey nZ nInv cc sw

private def fastKey33 (m0 m1 m2 : Mat3) : ℕ :=
  let cX (x : Vec3) := fiber33 (altRow3 m0 x) (altRow3 m1 x) (altRow3 m2 x) (false, false, false)
  let isSq0 (x : Vec3) := (evalMat3 m0 x x == false) && (evalMat3 m1 x x == false) && (evalMat3 m2 x x == false)
  let nZ := 8 * allVec3.countP (fun x => cX x == 8)
  let nInv := 8 * allVec3.countP isSq0
  let cc := 8 * (allVec3.map fun x => if isSq0 x then (8 * cX x) ^ 3 else 0).sum
  let sqX (v : Vec3) := allVec3.countP fun x =>
    (evalMat3 m0 x x == v.1) && (evalMat3 m1 x x == v.2.1) && (evalMat3 m2 x x == v.2.2)
  let wX (v : Vec3) := (allVec3.map fun x => fiber33 (altRow3 m0 x) (altRow3 m1 x) (altRow3 m2 x) v).sum
  let sw := (allVec3NZ.map fun v => fPair (8 * sqX v) (64 * wX v)).sum
  packKey nZ nInv cc sw

private def fastKey42 (m0 m1 : Mat4) : ℕ :=
  let cX (x : Vec4) := fiber4 (altRow4 m0 x) (altRow4 m1 x) (false, false)
  let isSq0 (x : Vec4) := (evalMat4 m0 x x == false) && (evalMat4 m1 x x == false)
  let nZ := 4 * allVec4.countP (fun x => cX x == 16)
  let nInv := 4 * allVec4.countP isSq0
  let cc := 4 * (allVec4.map fun x => if isSq0 x then (4 * cX x) ^ 3 else 0).sum
  let sqX (v : Vec2) := allVec4.countP fun x => (evalMat4 m0 x x == v.1) && (evalMat4 m1 x x == v.2)
  let wX (v : Vec2) := (allVec4.map fun x => fiber4 (altRow4 m0 x) (altRow4 m1 x) v).sum
  let sw := (allVec2NZ.map fun v => fPair (4 * sqX v) (16 * wX v)).sum
  packKey nZ nInv cc sw

private lemma finset_card_prod_filter {α : Type} [Fintype α] [DecidableEq α]
    (p : α → α → Prop) [DecidablePred (fun q : α × α => p q.1 q.2)] [∀ x, DecidablePred (p x)] :
    (Finset.univ.filter fun q : α × α => p q.1 q.2).card =
    ∑ x : α, (Finset.univ.filter fun y : α => p x y).card := by
  rw [Finset.card_filter, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun _ _ => (Finset.card_filter _ _).symm

private lemma packKey_congr {a1 a2 b1 b2 c1 c2 d1 d2 : ℕ}
    (ha : a1 = a2) (hb : b1 = b2) (hc : c1 = c2) (hd : d1 = d2) :
    packKey a1 b1 c1 d1 = packKey a2 b2 c2 d2 := by
  subst ha hb hc hd; rfl

private lemma grpKey_bi32 (m0 m1 : Mat3) : grpKey (C2G (bi32 m0 m1)) = fastKey32 m0 m1 := by
  rw [C2G.grpKey_eq]
  have hY : Fintype.card Vec2 = 4 := by decide
  have hX : Fintype.card Vec3 = 8 := by decide
  have halt : ∀ x y : Vec3, (bi32 m0 m1).alt x y = (dot3 (altRow3 m0 x) y, dot3 (altRow3 m1 x) y) :=
    fun x y => Prod.ext (xor_evalMat3_eq_dot3 m0 x y) (xor_evalMat3_eq_dot3 m1 x y)
  have hcX : ∀ x : Vec3, (Finset.univ.filter fun x' : Vec3 => (bi32 m0 m1).alt x x' = XorGrp.zero).card =
      fiber32 (altRow3 m0 x) (altRow3 m1 x) (false, false) := fun x => by
    simp_rw [halt]; exact card_dot3_pair _ _ (false, false)
  have hsqX : ∀ v : Vec2, (Finset.univ.filter fun x : Vec3 => (bi32 m0 m1).toFun x x = v).card =
      allVec3.countP fun x => (evalMat3 m0 x x == v.1) && (evalMat3 m1 x x == v.2) := fun v => by
    rw [list_countP_eq_filter_card _ nodup_allVec3, toFinset_allVec3]
    congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, bi32, Prod.ext_iff,
      Bool.and_eq_true, beq_iff_eq]
  have hwX : ∀ v : Vec2, (Finset.univ.filter fun p : Vec3 × Vec3 => (bi32 m0 m1).alt p.1 p.2 = v).card =
      (allVec3.map fun x => fiber32 (altRow3 m0 x) (altRow3 m1 x) v).sum := fun v => by
    rw [Finset.card_filter, Fintype.sum_prod_type, list_sum_eq_finset_sum _ nodup_allVec3, toFinset_allVec3]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.card_filter]; simp_rw [halt]; exact card_dot3_pair _ _ v
  dsimp only [fastKey32]
  apply packKey_congr
  · rw [hY, hX]; congr 1
    rw [list_countP_eq_filter_card _ nodup_allVec3, toFinset_allVec3]
    congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hcX, beq_iff_eq]
  · rw [hY]; exact congrArg (4 * ·) (hsqX (false, false))
  · rw [hY]; congr 1
    rw [list_sum_eq_finset_sum _ nodup_allVec3, toFinset_allVec3, Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hcX x]; simp only [bi32, XorGrp.zero, Prod.ext_iff, Bool.and_eq_true, beq_iff_eq]
  · rw [hY, list_sum_eq_finset_sum _ nodup_allVec2NZ, toFinset_allVec2NZ]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [hsqX v, hwX v]

private lemma grpKey_bi33 (m0 m1 m2 : Mat3) : grpKey (C2G (bi33 m0 m1 m2)) = fastKey33 m0 m1 m2 := by
  rw [C2G.grpKey_eq]
  have hX : Fintype.card Vec3 = 8 := by decide
  have halt : ∀ x y : Vec3, (bi33 m0 m1 m2).alt x y =
      (dot3 (altRow3 m0 x) y, dot3 (altRow3 m1 x) y, dot3 (altRow3 m2 x) y) := fun x y =>
    Prod.ext (xor_evalMat3_eq_dot3 m0 x y) (Prod.ext (xor_evalMat3_eq_dot3 m1 x y) (xor_evalMat3_eq_dot3 m2 x y))
  have hcX : ∀ x : Vec3, (Finset.univ.filter fun x' : Vec3 => (bi33 m0 m1 m2).alt x x' = XorGrp.zero).card =
      fiber33 (altRow3 m0 x) (altRow3 m1 x) (altRow3 m2 x) (false, false, false) := fun x => by
    simp_rw [halt]; exact card_dot3_triple _ _ _ (false, false, false)
  have hsqX : ∀ v : Vec3, (Finset.univ.filter fun x : Vec3 => (bi33 m0 m1 m2).toFun x x = v).card =
      allVec3.countP fun x =>
        (evalMat3 m0 x x == v.1) && (evalMat3 m1 x x == v.2.1) && (evalMat3 m2 x x == v.2.2) := fun v => by
    rw [list_countP_eq_filter_card _ nodup_allVec3, toFinset_allVec3]
    congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, bi33, Prod.ext_iff,
      Bool.and_eq_true, beq_iff_eq, and_assoc]
  have hwX : ∀ v : Vec3, (Finset.univ.filter fun p : Vec3 × Vec3 => (bi33 m0 m1 m2).alt p.1 p.2 = v).card =
      (allVec3.map fun x => fiber33 (altRow3 m0 x) (altRow3 m1 x) (altRow3 m2 x) v).sum := fun v => by
    rw [Finset.card_filter, Fintype.sum_prod_type, list_sum_eq_finset_sum _ nodup_allVec3, toFinset_allVec3]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.card_filter]; simp_rw [halt]; exact card_dot3_triple _ _ _ v
  dsimp only [fastKey33]
  apply packKey_congr
  · rw [hX]; congr 1
    rw [list_countP_eq_filter_card _ nodup_allVec3, toFinset_allVec3]
    congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hcX, beq_iff_eq]
  · rw [hX]; congr 1; exact hsqX (false, false, false)
  · rw [hX]; congr 1
    rw [list_sum_eq_finset_sum _ nodup_allVec3, toFinset_allVec3, Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hcX x]; simp only [bi33, XorGrp.zero, Prod.ext_iff, Bool.and_eq_true, beq_iff_eq, and_assoc]
  · rw [hX, list_sum_eq_finset_sum _ nodup_allVec3NZ, toFinset_allVec3NZ]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [hsqX v, hwX v]

private lemma grpKey_bi42 (m0 m1 : Mat4) : grpKey (C2G (bi42 m0 m1)) = fastKey42 m0 m1 := by
  rw [C2G.grpKey_eq]
  have hY : Fintype.card Vec2 = 4 := by decide
  have hX : Fintype.card Vec4 = 16 := by decide
  have halt : ∀ x y : Vec4, (bi42 m0 m1).alt x y = (dot4 (altRow4 m0 x) y, dot4 (altRow4 m1 x) y) :=
    fun x y => Prod.ext (xor_evalMat4_eq_dot4 m0 x y) (xor_evalMat4_eq_dot4 m1 x y)
  have hcX : ∀ x : Vec4, (Finset.univ.filter fun x' : Vec4 => (bi42 m0 m1).alt x x' = XorGrp.zero).card =
      fiber4 (altRow4 m0 x) (altRow4 m1 x) (false, false) := fun x => by
    simp_rw [halt]; exact card_dot4_pair _ _ (false, false)
  have hsqX : ∀ v : Vec2, (Finset.univ.filter fun x : Vec4 => (bi42 m0 m1).toFun x x = v).card =
      allVec4.countP fun x => (evalMat4 m0 x x == v.1) && (evalMat4 m1 x x == v.2) := fun v => by
    rw [list_countP_eq_filter_card _ nodup_allVec4, toFinset_allVec4]
    congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, bi42, Prod.ext_iff,
      Bool.and_eq_true, beq_iff_eq]
  have hwX : ∀ v : Vec2, (Finset.univ.filter fun p : Vec4 × Vec4 => (bi42 m0 m1).alt p.1 p.2 = v).card =
      (allVec4.map fun x => fiber4 (altRow4 m0 x) (altRow4 m1 x) v).sum := fun v => by
    rw [Finset.card_filter, Fintype.sum_prod_type, list_sum_eq_finset_sum _ nodup_allVec4, toFinset_allVec4]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.card_filter]; simp_rw [halt]; exact card_dot4_pair _ _ v
  dsimp only [fastKey42]
  apply packKey_congr
  · rw [hY, hX]; apply congrArg (4 * ·)
    rw [list_countP_eq_filter_card _ nodup_allVec4, toFinset_allVec4]
    congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hcX, beq_iff_eq]
  · rw [hY]; congr 1; exact hsqX (false, false)
  · rw [hY]; apply congrArg (4 * ·)
    rw [list_sum_eq_finset_sum _ nodup_allVec4, toFinset_allVec4, Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hcX x]; simp only [bi42, XorGrp.zero, Prod.ext_iff, Bool.and_eq_true, beq_iff_eq]
  · rw [hY, list_sum_eq_finset_sum _ nodup_allVec2NZ, toFinset_allVec2NZ]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [hsqX v, hwX v]

/-! ### Disjoint union helper & witness tables (orders 32 and 64) -/

private lemma add_le_g_of_exp4_split {α β : Type*} (n : ℕ)
    (l1 : List α) (g1 : α → FiniteGrp.{0})
    (hc1 : ∀ a ∈ l1, Nat.card (g1 a) = n)
    (hexp1 : ∀ a ∈ l1, ∀ x : g1 a, x ^ 4 = 1)
    (hf1 : (l1.map (fun a => grpKey (g1 a))).Nodup)
    (l2 : List β) (g2 : β → FiniteGrp.{0})
    (hc2 : ∀ b ∈ l2, Nat.card (g2 b) = n)
    (hexp2 : ∀ b ∈ l2, powCard (g2 b) 4 < n)
    (hkey2 : ∃ f : FiniteGrp.{0} → ℕ,
      (∀ G H : FiniteGrp.{0}, Nonempty (G ≃* H) → f G = f H) ∧
      (l2.map (fun b => f (g2 b))).Nodup) :
    l1.length + l2.length ≤ g n := by
  classical
  rcases hkey2 with ⟨f2, hf2inv, hf2nodup⟩
  let q1 := (l1.map (fun a => Quotient.mk grpSetoid (g1 a))).toFinset
  let q2 := (l2.map (fun b => Quotient.mk grpSetoid (g2 b))).toFinset
  have hnd1 : (l1.map (fun a => Quotient.mk grpSetoid (g1 a))).Nodup := by
    refine List.Nodup.of_map
      (Quotient.lift (fun G : FiniteGrp.{0} => grpKey G)
        (fun G H h => grpKey_congr (Classical.choice (mulEquiv_of_iso (Classical.choice h))))) ?_
    rw [List.map_map]; exact hf1
  have hnd2 : (l2.map (fun b => Quotient.mk grpSetoid (g2 b))).Nodup := by
    refine List.Nodup.of_map
      (Quotient.lift f2 (fun G H h => hf2inv G H (mulEquiv_of_iso (Classical.choice h)))) ?_
    rw [List.map_map]; exact hf2nodup
  have hdisj : Disjoint q1 q2 := by
    rw [Finset.disjoint_left]; intro q hq1 hq2
    simp only [q1, q2, List.mem_toFinset, List.mem_map] at hq1 hq2
    rcases hq1 with ⟨a, ha, rfl⟩; rcases hq2 with ⟨b, hb, heq⟩
    obtain ⟨e⟩ := mulEquiv_of_iso (Classical.choice (Quotient.exact heq))
    have hpc := powCard_congr e 4
    have h1 : powCard (g1 a) 4 = n := by
      let _ := Fintype.ofFinite (g1 a); let _ := Classical.decEq (g1 a)
      rw [powCard_eq_fintype]
      have : (Finset.univ.filter fun x : g1 a => x ^ 4 = 1) = Finset.univ := by
        ext x; simp [hexp1 a ha x]
      rw [this, Finset.card_univ, ← Nat.card_eq_fintype_card, hc1 a ha]
    have h2 := hexp2 b hb; omega
  have hsub : ((q1 ∪ q2 : Finset (Quotient grpSetoid)) : Set (Quotient grpSetoid)) ⊆
      Quotient.mk grpSetoid '' {G : FiniteGrp.{0} | Nat.card G = n} := by
    intro q hq
    simp only [Finset.mem_coe, Finset.mem_union, q1, q2, List.mem_toFinset, List.mem_map] at hq
    rcases hq with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
    · exact ⟨g1 a, hc1 a ha, rfl⟩
    · exact ⟨g2 b, hc2 b hb, rfl⟩
  calc l1.length + l2.length
      = q1.card + q2.card := by
        dsimp only [q1, q2]
        rw [List.toFinset_card_of_nodup hnd1, List.toFinset_card_of_nodup hnd2,
          List.length_map, List.length_map]
    _ = (q1 ∪ q2).card := (Finset.card_union_of_disjoint hdisj).symm
    _ = ((q1 ∪ q2 : Finset (Quotient grpSetoid)) : Set (Quotient grpSetoid)).ncard :=
        (Set.ncard_coe_finset _).symm
    _ ≤ g n := Set.ncard_le_ncard hsub (classes_finite n)

private def w32_0 : Mat3 × Mat3 := ((Mat3.mk true true false true false false), (Mat3.mk false true true false false true))
private def w32_1 : Mat3 × Mat3 := ((Mat3.mk false true false false false false), (Mat3.mk true false true true true true))
private def w32_2 : Mat3 × Mat3 := ((Mat3.mk false false true true false false), (Mat3.mk true true false false true false))
private def w32_3 : Mat3 × Mat3 := ((Mat3.mk false true false false false false), (Mat3.mk true false true false false true))
private def w32_4 : Mat3 × Mat3 := ((Mat3.mk false true false false false false), (Mat3.mk true false true false true true))
private def w32_5 : Mat3 × Mat3 := ((Mat3.mk false true false false false false), (Mat3.mk false false true true false false))
private def w32_6 : Mat3 × Mat3 := ((Mat3.mk false true false false false false), (Mat3.mk false false true false true false))
private def w32_7 : Mat3 × Mat3 := ((Mat3.mk false true false false false false), (Mat3.mk false false true false true true))
private def w32_8 : Mat3 × Mat3 := ((Mat3.mk false true false false false false), (Mat3.mk false false true false false false))
private def w32_9 : Mat3 × Mat3 := ((Mat3.mk true false false false false false), (Mat3.mk false false false true true true))
private def w32_10 : Mat3 × Mat3 := ((Mat3.mk true false false false false false), (Mat3.mk false false true true false false))
private def w32_11 : Mat3 × Mat3 := ((Mat3.mk false false false false false false), (Mat3.mk true true false true false false))
private def w32_12 : Mat3 × Mat3 := ((Mat3.mk true false false false false false), (Mat3.mk false true false true false false))
private def w32_13 : Mat3 × Mat3 := ((Mat3.mk true false false false false false), (Mat3.mk false false false false true false))
private def w32_14 : Mat3 × Mat3 := ((Mat3.mk false false false false false false), (Mat3.mk false false true true false false))
private def w32_15 : Mat3 × Mat3 := ((Mat3.mk true false false false false false), (Mat3.mk false true false false false false))
private def w32_16 : Mat3 × Mat3 := ((Mat3.mk false false false false false false), (Mat3.mk false true false false false false))
private def w32_17 : Mat3 × Mat3 := ((Mat3.mk true false false false false false), (Mat3.mk false false false true false false))
private def w32_18 : Mat3 × Mat3 := ((Mat3.mk false false false false false false), (Mat3.mk true false false false false false))
private def w32_19 : Mat3 × Mat3 := ((Mat3.mk false false false false false false), (Mat3.mk false false false false false false))
private lemma wk32_0 : fastKey32 w32_0.1 w32_0.2 = 80801310721422810281 := rfl
private lemma wk32_1 : fastKey32 w32_1.1 w32_1.2 = 80801310721965210060 := rfl
private lemma wk32_2 : fastKey32 w32_2.1 w32_2.2 = 81601331200830451081 := rfl
private lemma wk32_3 : fastKey32 w32_3.1 w32_3.2 = 81601474560364244656 := rfl
private lemma wk32_4 : fastKey32 w32_4.1 w32_4.2 = 82401351682138437078 := rfl
private lemma wk32_5 : fastKey32 w32_5.1 w32_5.2 = 82401495042138437078 := rfl
private lemma wk32_6 : fastKey32 w32_6.1 w32_6.2 = 83201515520560823111 := rfl
private lemma wk32_7 : fastKey32 w32_7.1 w32_7.2 = 84001392642854063875 := rfl
private lemma wk32_8 : fastKey32 w32_8.1 w32_8.2 = 84001822722854063875 := rfl
private lemma wk32_9 : fastKey32 w32_9.1 w32_9.2 = 160801310721778883182 := rfl
private lemma wk32_10 : fastKey32 w32_10.1 w32_10.2 = 161601474561451784253 := rfl
private lemma wk32_11 : fastKey32 w32_11.1 w32_11.2 = 161602621440453412469 := rfl
private lemma wk32_12 : fastKey32 w32_12.1 w32_12.2 = 161602621440958719861 := rfl
private lemma wk32_13 : fastKey32 w32_13.1 w32_13.2 = 162401638401518316019 := rfl
private lemma wk32_14 : fastKey32 w32_14.1 w32_14.2 = 163201802240082504046 := rfl
private lemma wk32_15 : fastKey32 w32_15.1 w32_15.2 = 163202949121219391313 := rfl
private lemma wk32_16 : fastKey32 w32_16.1 w32_16.2 = 164803276800289459565 := rfl
private lemma wk32_17 : fastKey32 w32_17.1 w32_17.2 = 641602621441743487032 := rfl
private lemma wk32_18 : fastKey32 w32_18.1 w32_18.2 = 643205242880669260296 := rfl
private lemma wk32_19 : fastKey32 w32_19.1 w32_19.2 = 646410485760000000000 := rfl
private def wits32 : List (Mat3 × Mat3) := [w32_0, w32_1, w32_2, w32_3, w32_4, w32_5, w32_6, w32_7, w32_8, w32_9, w32_10, w32_11, w32_12, w32_13, w32_14, w32_15, w32_16, w32_17, w32_18, w32_19]

private lemma wits32_strict : isStrictInc (wits32.map fun p => fastKey32 p.1 p.2) = true := by
  have hm : (wits32.map fun p => fastKey32 p.1 p.2) = [80801310721422810281, 80801310721965210060, 81601331200830451081, 81601474560364244656, 82401351682138437078, 82401495042138437078, 83201515520560823111, 84001392642854063875, 84001822722854063875, 160801310721778883182, 161601474561451784253, 161602621440453412469, 161602621440958719861, 162401638401518316019, 163201802240082504046, 163202949121219391313, 164803276800289459565, 641602621441743487032, 643205242880669260296, 646410485760000000000] := by
    simp only [wits32, List.map_cons, List.map_nil, wk32_0, wk32_1, wk32_2, wk32_3, wk32_4, wk32_5, wk32_6, wk32_7, wk32_8, wk32_9, wk32_10, wk32_11, wk32_12, wk32_13, wk32_14, wk32_15, wk32_16, wk32_17, wk32_18, wk32_19]
  rw [hm]; rfl

lemma g_32_ge_24 : 24 ≤ g 32 := by
  let ab32 : List FiniteGrp.{0} := [
    FiniteGrp.of (Multiplicative (ZMod 32)),
    FiniteGrp.of (Multiplicative (ZMod 16) × Multiplicative (ZMod 2)),
    FiniteGrp.of (Multiplicative (ZMod 8) × Multiplicative (ZMod 4)),
    FiniteGrp.of (Multiplicative (ZMod 8) × Multiplicative (ZMod 2) × Multiplicative (ZMod 2))
  ]
  have h := add_le_g_of_exp4_split 32
    wits32 (fun p => FiniteGrp.of (C2G (bi32 p.1 p.2)))
    (fun p _ => by
      change Nat.card (C2G (bi32 p.1 p.2)) = 32
      rw [Nat.card_eq_fintype_card, C2G.card]; decide)
    (fun p _ x => C2G.pow_four_eq_one (bi32 p.1 p.2) x)
    (by
      have heq : (wits32.map fun p => grpKey (FiniteGrp.of (C2G (bi32 p.1 p.2)))) =
          wits32.map (fun p => fastKey32 p.1 p.2) :=
        List.map_congr_left fun p _ => grpKey_bi32 p.1 p.2
      rw [heq]; exact nodup_of_isStrictInc wits32_strict)
    ab32 id
    (fun G hG => by
      simp only [ab32, List.mem_cons, List.not_mem_nil, or_false] at hG
      rcases hG with rfl | rfl | rfl | rfl <;>
        simp only [id_eq, natCard_of, Fintype.card_prod, card_mult_zmod])
    (fun G hG => by
      simp only [ab32, List.mem_cons, List.not_mem_nil, or_false] at hG
      rcases hG with rfl | rfl | rfl | rfl
      · change powCard (Multiplicative (ZMod 32)) 4 < 32
        rw [powCard_mult_zmod]; decide
      · change powCard (Multiplicative (ZMod 16) × Multiplicative (ZMod 2)) 4 < 32
        simp only [powCard_prod, powCard_mult_zmod]; decide
      · change powCard (Multiplicative (ZMod 8) × Multiplicative (ZMod 4)) 4 < 32
        simp only [powCard_prod, powCard_mult_zmod]; decide
      · change powCard (Multiplicative (ZMod 8) × Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) 4 < 32
        simp only [powCard_prod, powCard_mult_zmod]; decide)
    ⟨fun G => (powCard G 2 * 100 + powCard G 4) * 100 + powCard G 8,
     fun G H ⟨e⟩ => by dsimp only; rw [powCard_congr e 2, powCard_congr e 4, powCard_congr e 8],
     by
       change [
         (powCard (Multiplicative (ZMod 32)) 2 * 100 + powCard (Multiplicative (ZMod 32)) 4) * 100 + powCard (Multiplicative (ZMod 32)) 8,
         (powCard (Multiplicative (ZMod 16) × Multiplicative (ZMod 2)) 2 * 100 + powCard (Multiplicative (ZMod 16) × Multiplicative (ZMod 2)) 4) * 100 + powCard (Multiplicative (ZMod 16) × Multiplicative (ZMod 2)) 8,
         (powCard (Multiplicative (ZMod 8) × Multiplicative (ZMod 4)) 2 * 100 + powCard (Multiplicative (ZMod 8) × Multiplicative (ZMod 4)) 4) * 100 + powCard (Multiplicative (ZMod 8) × Multiplicative (ZMod 4)) 8,
         (powCard (Multiplicative (ZMod 8) × Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) 2 * 100 + powCard (Multiplicative (ZMod 8) × Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) 4) * 100 + powCard (Multiplicative (ZMod 8) × Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) 8
       ].Nodup
       simp only [powCard_prod, powCard_mult_zmod]; decide⟩
  exact le_trans (by decide) h


end Erdos1160H3Lower

namespace Erdos1160R2H4R1H3

open CategoryTheory Erdos1160

/-! ## Section 1: Finite isomorphism-class cardinality helpers -/

private def classes (n : ℕ) : Set (Quotient (isIsomorphicSetoid FiniteGrp.{0})) :=
  Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) '' {G : FiniteGrp.{0} | Nat.card G = n}

private lemma mk_eq_of_mulEquiv {G H : FiniteGrp.{0}} (e : G ≃* H) :
    Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) G =
      Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) H :=
  Quotient.sound ⟨InducedCategory.isoMk (F := FiniteGrp.toGrp)
    (MulEquiv.toGrpIso (X := G.toGrp) (Y := H.toGrp) e)⟩

private lemma mulEquiv_of_mk_eq {G H : FiniteGrp.{0}}
    (h : Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) G =
      Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) H) :
    Nonempty (G ≃* H) := by
  obtain ⟨v⟩ := Quotient.exact h
  exact ⟨Iso.groupIsoToMulEquiv ((inducedFunctor FiniteGrp.toGrp).mapIso v)⟩

private lemma classes_finite (n : ℕ) : (classes n).Finite := by
  classical
  change Finite ↥(classes n)
  let rep (i : classes n) : FiniteGrp.{0} := i.property.choose
  have rep_spec (i : classes n) :
      Nat.card (rep i) = n ∧
        Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) (rep i) = i.val :=
    i.property.choose_spec
  let _ (i : classes n) : Fintype (rep i) := Fintype.ofFinite _
  let e (i : classes n) : rep i ≃ Fin n :=
    Fintype.equivFinOfCardEq (by rw [← Nat.card_eq_fintype_card, (rep_spec i).1])
  let tbl (i : classes n) (a b : Fin n) := e i ((e i).symm a * (e i).symm b)
  apply Finite.of_injective tbl
  intro i j h
  let u := (e i).trans (e j).symm
  have hequiv : rep i ≃* rep j :=
    { toEquiv := u
      map_mul' := fun x y => by
        apply (e j).injective
        have hh := congrFun (congrFun h (e i x)) (e i y)
        simpa [tbl, u] using hh }
  apply Subtype.ext
  rw [← (rep_spec i).2, ← (rep_spec j).2]
  exact mk_eq_of_mulEquiv hequiv

private lemma g_le_of_surj {n : ℕ} {α : Type*} [Finite α] (f : α → FiniteGrp.{0})
    (hsurj : ∀ G : FiniteGrp.{0}, Nat.card G = n → ∃ a : α, Nonempty (G ≃* f a)) :
    g n ≤ Nat.card α := by
  classical
  change (classes n).ncard ≤ Nat.card α
  rw [← Nat.card_coe_set_eq]
  have hpick : ∀ c : classes n, ∃ a : α, Nonempty (c.property.choose ≃* f a) :=
    fun c => hsurj c.property.choose c.property.choose_spec.1
  let toA : classes n → α := fun c => (hpick c).choose
  refine Nat.card_le_card_of_injective toA fun c₁ c₂ h => ?_
  obtain ⟨e₁⟩ := (hpick c₁).choose_spec
  obtain ⟨e₂⟩ := (hpick c₂).choose_spec
  apply Subtype.ext
  rw [← c₁.property.choose_spec.2, ← c₂.property.choose_spec.2,
    mk_eq_of_mulEquiv e₁, mk_eq_of_mulEquiv e₂]
  exact congrArg (fun a => Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) (f a)) h

private lemma le_g_of_inj {n : ℕ} {α : Type*} [Fintype α] (f : α → FiniteGrp.{0})
    (hcard : ∀ a : α, Nat.card (f a) = n)
    (hinj : ∀ a b : α, Nonempty (f a ≃* f b) → a = b) :
    Fintype.card α ≤ g n := by
  change Fintype.card α ≤ (classes n).ncard
  rw [← Nat.card_coe_set_eq, ← Nat.card_eq_fintype_card]
  have : Finite ↥(classes n) := (classes_finite n).to_subtype
  let emb : α → classes n := fun a =>
    ⟨Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) (f a), f a, hcard a, rfl⟩
  refine Nat.card_le_card_of_injective emb fun a b h => hinj a b ?_
  exact mulEquiv_of_mk_eq (congrArg Subtype.val h)

/-! ## Section 2: Semidirect product `ZMod p ⋊_φ P` -/

private structure SDP (p : ℕ) (P : Type) [Group P] (φ : P →* (ZMod p)ˣ) where
  x : ZMod p
  h : P

private lemma SDP.ext {p : ℕ} {P : Type} [Group P] {φ : P →* (ZMod p)ˣ}
    {a b : SDP p P φ} (hx : a.x = b.x) (hh : a.h = b.h) : a = b := by
  cases a; cases b; cases hx; cases hh; rfl

private instance instGroupSDP {p : ℕ} {P : Type} [Group P] {φ : P →* (ZMod p)ˣ} :
    Group (SDP p P φ) where
  one := ⟨0, 1⟩
  mul a b := ⟨a.x + (φ a.h : ZMod p) * b.x, a.h * b.h⟩
  inv a := ⟨-((φ a.h⁻¹ : ZMod p) * a.x), a.h⁻¹⟩
  mul_assoc a b c := by
    apply SDP.ext
    · change a.x + (φ a.h : ZMod p) * b.x + (φ (a.h * b.h) : ZMod p) * c.x =
        a.x + (φ a.h : ZMod p) * (b.x + (φ b.h : ZMod p) * c.x)
      rw [map_mul, Units.val_mul]
      ring
    · exact mul_assoc a.h b.h c.h
  one_mul a := by
    apply SDP.ext
    · change (0 : ZMod p) + (φ 1 : ZMod p) * a.x = a.x
      rw [map_one, Units.val_one, one_mul, zero_add]
    · exact one_mul a.h
  mul_one a := by
    apply SDP.ext
    · change a.x + (φ a.h : ZMod p) * 0 = a.x
      rw [mul_zero, add_zero]
    · exact mul_one a.h
  inv_mul_cancel a := by
    apply SDP.ext
    · change -((φ a.h⁻¹ : ZMod p) * a.x) + (φ a.h⁻¹ : ZMod p) * a.x = 0
      ring
    · exact inv_mul_cancel a.h

private lemma sdp_equiv_prod (p : ℕ) (P : Type) [Group P] (φ : P →* (ZMod p)ˣ) :
    Nonempty (SDP p P φ ≃ ZMod p × P) :=
  ⟨{ toFun := fun s => (s.x, s.h)
     invFun := fun q => ⟨q.1, q.2⟩
     left_inv := fun ⟨_, _⟩ => rfl
     right_inv := fun ⟨_, _⟩ => rfl }⟩

private instance instFiniteSDP (p : ℕ) [NeZero p] (P : Type) [Group P] [Finite P]
    (φ : P →* (ZMod p)ˣ) : Finite (SDP p P φ) :=
  Finite.of_equiv (ZMod p × P) (sdp_equiv_prod p P φ).some.symm

private lemma card_SDP (p : ℕ) [NeZero p] (P : Type) [Group P] [Finite P]
    (φ : P →* (ZMod p)ˣ) : Nat.card (SDP p P φ) = p * Nat.card P := by
  rw [Nat.card_congr (sdp_equiv_prod p P φ).some, Nat.card_prod, Nat.card_zmod]

private def sdpCongrRight {p : ℕ} {P Q : Type} [Group P] [Group Q]
    (φ : P →* (ZMod p)ˣ) (ψ : P ≃* Q) :
    SDP p P φ ≃* SDP p Q (φ.comp ψ.symm.toMonoidHom) where
  toFun s := ⟨s.x, ψ s.h⟩
  invFun s := ⟨s.x, ψ.symm s.h⟩
  left_inv s := by apply SDP.ext <;> simp
  right_inv s := by apply SDP.ext <;> simp
  map_mul' a b := by
    apply SDP.ext
    · change a.x + (φ a.h : ZMod p) * b.x =
        a.x + (φ (ψ.symm (ψ a.h)) : ZMod p) * b.x
      simp
    · exact map_mul ψ a.h b.h

/-! ## Section 3: Sylow splitting for `|G| = 2 ^ a * p` with `2 ^ a < p` -/

private lemma exists_sdp_of_unique_sylow {a p : ℕ} [hp : Fact p.Prime]
    (hodd : Odd p) (G : FiniteGrp.{0}) (hG : Nat.card G = 2 ^ a * p)
    (hsylow_card : Nat.card (Sylow p G) = 1) :
    ∃ (P : FiniteGrp.{0}) (φ : P →* (ZMod p)ˣ),
      Nat.card P = 2 ^ a ∧ Nonempty (G ≃* SDP p P φ) := by
  classical
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hp2 : p ≠ 2 := by
    intro h
    rw [h] at hodd
    exact (Nat.not_odd_iff_even.mpr even_two) hodd
  have hcop : Nat.Coprime p (2 ^ a) :=
    (hp.out.coprime_iff_not_dvd.mpr fun h =>
      hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp h)).pow_right a
  let N : Sylow p G := default
  have hfac_p : (Nat.card G).factorization p = 1 := by
    rw [hG, Nat.factorization_mul (by positivity) hp.out.ne_zero,
      Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
      hp.out.factorization_self, Nat.prime_two.factorization, Finsupp.single_apply]
    simp [Ne.symm hp2]
  have hNcard : Nat.card N = p := by
    rw [N.card_eq_multiplicity, hfac_p, pow_one]
  have hNidx : N.index = 2 ^ a := by
    have hmul := Subgroup.index_mul_card (N : Subgroup G)
    change N.index * Nat.card N = Nat.card G at hmul
    rw [hNcard, hG] at hmul
    exact Nat.eq_of_mul_eq_mul_right hp.out.pos hmul
  have : Subsingleton (Sylow p G) := (Nat.card_eq_one_iff_unique.mp hsylow_card).1
  have hNnorm : (N : Subgroup G).Normal := N.normal_of_subsingleton
  let P : Sylow 2 G := default
  have hfac_2 : (Nat.card G).factorization 2 = a := by
    rw [hG, Nat.factorization_mul (by positivity) hp.out.ne_zero,
      Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
      Nat.prime_two.factorization_self, hp.out.factorization, Finsupp.single_apply]
    simp [hp2]
  have hPcard : Nat.card P = 2 ^ a := by
    rw [P.card_eq_multiplicity, hfac_2]
  have hinf : (N : Subgroup G) ⊓ (P : Subgroup G) = ⊥ := by
    have hd1 : Nat.card ((N : Subgroup G) ⊓ (P : Subgroup G) : Subgroup G) ∣ p := by
      have h := Subgroup.card_dvd_of_le
        (show (N : Subgroup G) ⊓ (P : Subgroup G) ≤ N from inf_le_left)
      rwa [hNcard] at h
    have hd2 : Nat.card ((N : Subgroup G) ⊓ (P : Subgroup G) : Subgroup G) ∣ 2 ^ a := by
      have h := Subgroup.card_dvd_of_le
        (show (N : Subgroup G) ⊓ (P : Subgroup G) ≤ P from inf_le_right)
      rwa [hPcard] at h
    have h1 : Nat.card ((N : Subgroup G) ⊓ (P : Subgroup G) : Subgroup G) = 1 :=
      Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd hd1 hd2)
    exact (Subgroup.card_eq_one.mp h1)
  -- Pick generator g₀ of N of order p
  obtain ⟨⟨g₀, hg₀⟩, hord_sub⟩ := exists_prime_orderOf_dvd_card' p (by rw [hNcard])
  have hord : orderOf g₀ = p := by rwa [Subgroup.orderOf_mk] at hord_sub
  have hg₀_pow_p : g₀ ^ p = 1 := by rw [← hord]; exact pow_orderOf_eq_one g₀
  have hpow_mod : ∀ k : ℕ, g₀ ^ k = g₀ ^ (k : ZMod p).val := by
    intro k
    rw [ZMod.val_natCast, ← hord, pow_mod_orderOf]
  let powN : ZMod p → N := fun k => ⟨g₀ ^ k.val, Subgroup.pow_mem _ hg₀ k.val⟩
  have hpowN_inj : Function.Injective powN := by
    intro k₁ k₂ h
    have heq : g₀ ^ k₁.val = g₀ ^ k₂.val := congrArg Subtype.val h
    have h1 : k₁.val < p := ZMod.val_lt k₁
    have h2 : k₂.val < p := ZMod.val_lt k₂
    apply ZMod.val_injective p
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt' | hgt'
    · have hsub : g₀ ^ (k₂.val - k₁.val) = 1 := by
        have hmul : g₀ ^ (k₂.val - k₁.val) * g₀ ^ k₁.val = g₀ ^ k₁.val := by
          rw [← pow_add, Nat.sub_add_cancel hlt'.le, ← heq]
        exact mul_right_cancel (hmul.trans (one_mul _).symm)
      have hdvd : p ∣ k₂.val - k₁.val := by
        have h := orderOf_dvd_of_pow_eq_one hsub; rwa [hord] at h
      have := Nat.le_of_dvd (by omega) hdvd
      omega
    · have hsub : g₀ ^ (k₁.val - k₂.val) = 1 := by
        have hmul : g₀ ^ (k₁.val - k₂.val) * g₀ ^ k₂.val = g₀ ^ k₂.val := by
          rw [← pow_add, Nat.sub_add_cancel hgt'.le, heq]
        exact mul_right_cancel (hmul.trans (one_mul _).symm)
      have hdvd : p ∣ k₁.val - k₂.val := by
        have h := orderOf_dvd_of_pow_eq_one hsub; rwa [hord] at h
      have := Nat.le_of_dvd (by omega) hdvd
      omega
  have hpowN_bij : Function.Bijective powN := by
    have : Fintype N := Fintype.ofFinite N
    refine (Fintype.bijective_iff_injective_and_card powN).mpr ⟨hpowN_inj, ?_⟩
    rw [ZMod.card, ← Nat.card_eq_fintype_card]
    exact hNcard.symm
  have hpow_inj : ∀ k₁ k₂ : ZMod p, g₀ ^ k₁.val = g₀ ^ k₂.val → k₁ = k₂ :=
    fun k₁ k₂ h => hpowN_inj (Subtype.ext h)
  have hpow_add : ∀ k₁ k₂ : ZMod p, g₀ ^ (k₁ + k₂).val = g₀ ^ k₁.val * g₀ ^ k₂.val := by
    intro k₁ k₂
    rw [← pow_add, hpow_mod (k₁.val + k₂.val), Nat.cast_add, ZMod.natCast_zmod_val,
      ZMod.natCast_zmod_val]
  have hpow_mul : ∀ k₁ k₂ : ZMod p, g₀ ^ (k₁ * k₂).val = (g₀ ^ k₁.val) ^ k₂.val := by
    intro k₁ k₂
    rw [← pow_mul, hpow_mod (k₁.val * k₂.val), Nat.cast_mul, ZMod.natCast_zmod_val,
      ZMod.natCast_zmod_val]
  -- Define conjugation character c : P → ZMod p
  let c : P → ZMod p := fun h =>
    (hpowN_bij.2 ⟨h.1 * g₀ * h.1⁻¹, hNnorm.conj_mem g₀ hg₀ h.1⟩).choose
  have hc_spec : ∀ h : P, g₀ ^ (c h).val = h.1 * g₀ * h.1⁻¹ := fun h =>
    congrArg Subtype.val (hpowN_bij.2 ⟨h.1 * g₀ * h.1⁻¹, hNnorm.conj_mem g₀ hg₀ h.1⟩).choose_spec
  have hc_ne : ∀ h : P, c h ≠ 0 := by
    intro h h0
    have h1 := hc_spec h
    rw [h0, ZMod.val_zero, pow_zero] at h1
    have hg1 : g₀ = 1 := by
      have := congrArg (fun x => h.1⁻¹ * x * h.1) h1.symm
      simpa [mul_assoc] using this
    rw [hg1, orderOf_one] at hord
    exact hp.out.ne_one hord.symm
  have hc_one : c 1 = 1 := by
    apply hpow_inj
    rw [hc_spec 1, Subgroup.coe_one, one_mul, inv_one, mul_one, ZMod.val_one, pow_one]
  have hconj_pow : ∀ (u v : G) (n : ℕ), (u * v * u⁻¹) ^ n = u * v ^ n * u⁻¹ := by
    intro u v n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, ih, pow_succ]; group
  have hc_mul : ∀ h₁ h₂ : P, c (h₁ * h₂) = c h₁ * c h₂ := by
    intro h₁ h₂
    apply hpow_inj
    rw [hc_spec (h₁ * h₂), hpow_mul, hc_spec h₁, Subgroup.coe_mul, mul_inv_rev,
      hconj_pow, hc_spec h₂]
    group
  let φ : FiniteGrp.of P →* (ZMod p)ˣ :=
    { toFun := fun h => Units.mk0 (c h) (hc_ne h)
      map_one' := Units.ext hc_one
      map_mul' := fun h₁ h₂ => Units.ext (hc_mul h₁ h₂) }
  let toG : SDP p (FiniteGrp.of P) φ →* G :=
    { toFun := fun s => g₀ ^ s.x.val * s.h.1
      map_one' := by change g₀ ^ (0 : ZMod p).val * (1 : G) = 1; simp
      map_mul' := fun a b => by
        change g₀ ^ (a.x + c a.h * b.x).val * (a.h.1 * b.h.1) =
          (g₀ ^ a.x.val * a.h.1) * (g₀ ^ b.x.val * b.h.1)
        rw [hpow_add, hpow_mul, hc_spec a.h, hconj_pow]
        group }
  have htoG_inj : Function.Injective toG := by
    intro a b hab
    change g₀ ^ a.x.val * a.h.1 = g₀ ^ b.x.val * b.h.1 at hab
    have hmem : (g₀ ^ b.x.val)⁻¹ * g₀ ^ a.x.val ∈ (N : Subgroup G) ⊓ (P : Subgroup G) := by
      refine ⟨Subgroup.mul_mem _ (Subgroup.inv_mem _ (Subgroup.pow_mem _ hg₀ _))
        (Subgroup.pow_mem _ hg₀ _), ?_⟩
      have heq : (g₀ ^ b.x.val)⁻¹ * g₀ ^ a.x.val = b.h.1 * a.h.1⁻¹ := by
        calc (g₀ ^ b.x.val)⁻¹ * g₀ ^ a.x.val
            = (g₀ ^ b.x.val)⁻¹ * (g₀ ^ a.x.val * a.h.1) * a.h.1⁻¹ := by group
          _ = (g₀ ^ b.x.val)⁻¹ * (g₀ ^ b.x.val * b.h.1) * a.h.1⁻¹ := by rw [hab]
          _ = b.h.1 * a.h.1⁻¹ := by group
      rw [heq]
      exact Subgroup.mul_mem _ b.h.2 (Subgroup.inv_mem _ a.h.2)
    rw [hinf, Subgroup.mem_bot] at hmem
    have hgx : g₀ ^ a.x.val = g₀ ^ b.x.val := by
      have := congrArg (fun x => g₀ ^ b.x.val * x) hmem
      simpa [mul_assoc] using this
    have hx : a.x = b.x := hpow_inj a.x b.x hgx
    have hh : a.h = b.h := by
      apply Subtype.ext
      rw [hx] at hab
      exact mul_left_cancel hab
    exact SDP.ext hx hh
  have htoG_bij : Function.Bijective toG := by
    have : Fintype (SDP p (FiniteGrp.of P) φ) := Fintype.ofFinite _
    have : Fintype G := Fintype.ofFinite _
    refine (Fintype.bijective_iff_injective_and_card toG).mpr ⟨htoG_inj, ?_⟩
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, card_SDP, hG]
    change p * Nat.card P = 2 ^ a * p
    rw [hPcard, mul_comm]
  exact ⟨FiniteGrp.of P, φ, hPcard, ⟨(MulEquiv.ofBijective toG htoG_bij).symm⟩⟩

/-! ## Section 4: Bound `|Hom(P, (ZMod p)ˣ)| ≤ 2 ^ a` and `g (2 ^ a * p) ≤ 2 ^ a * g (2 ^ a)` -/

private lemma card_sq_eq_one_zmod_units (p : ℕ) [Fact p.Prime] :
    Nat.card {u : (ZMod p)ˣ // u ^ 2 = 1} ≤ 2 := by
  let f : {u : (ZMod p)ˣ // u ^ 2 = 1} → Bool := fun u => decide (u.1 = 1)
  have hpm : ∀ w : (ZMod p)ˣ, w ^ 2 = 1 → w = 1 ∨ w = -1 := by
    intro w hw
    have hzw : (w : ZMod p) ^ 2 = 1 := by
      rw [← Units.val_pow_eq_pow_val, hw, Units.val_one]
    rcases sq_eq_one_iff.mp hzw with h1 | h1
    · exact Or.inl (Units.ext h1)
    · exact Or.inr (Units.ext (by simpa using h1))
  have hinj : Function.Injective f := by
    intro ⟨u, hu⟩ ⟨v, hv⟩ heq
    apply Subtype.ext
    rcases hpm u hu with rfl | rfl <;> rcases hpm v hv with rfl | rfl
    · rfl
    · simp [f] at heq; exact heq.symm
    · simp [f] at heq; exact heq
    · rfl
  calc Nat.card {u : (ZMod p)ˣ // u ^ 2 = 1}
      ≤ Nat.card Bool := Nat.card_le_card_of_injective f hinj
    _ = 2 := by simp

private lemma card_hom_zmod_units_le (p : ℕ) [Fact p.Prime] :
    ∀ (a : ℕ) (P : Type) [Group P] [Finite P],
      Nat.card P = 2 ^ a → Nat.card (P →* (ZMod p)ˣ) ≤ 2 ^ a := by
  classical
  intro a
  induction a with
  | zero =>
    intro P _ _ hP
    rw [pow_zero] at hP ⊢
    have : Subsingleton P := (Nat.card_eq_one_iff_unique.mp hP).1
    have : Subsingleton (P →* (ZMod p)ˣ) :=
      ⟨fun f g => MonoidHom.ext fun x => by rw [Subsingleton.elim x 1, map_one, map_one]⟩
    exact Finite.card_le_one_iff_subsingleton.mpr inferInstance
  | succ a ih =>
    intro P _ _ hP
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨k, hk0, hk⟩ := IsPGroup.card_center_eq_prime_pow hP (Nat.succ_pos a)
    have hdvd : 2 ∣ Nat.card (Subgroup.center P) := by
      rw [hk]; exact dvd_pow_self 2 hk0.ne'
    obtain ⟨⟨z, hzc⟩, hz⟩ := exists_prime_orderOf_dvd_card' 2 hdvd
    rw [Subgroup.orderOf_mk] at hz
    let Z : Subgroup P := Subgroup.zpowers z
    have hZc : Z ≤ Subgroup.center P := Subgroup.zpowers_le.2 hzc
    have : Z.Normal := ⟨fun x hx g => by
      rw [Subgroup.mem_center_iff.1 (hZc hx) g, mul_inv_cancel_right]; exact hx⟩
    have hZcard : Nat.card Z = 2 := by rw [Nat.card_zpowers, hz]
    have hQ : Nat.card (P ⧸ Z) = 2 ^ a := by
      have h := Subgroup.card_eq_card_quotient_mul_card_subgroup Z
      rw [hP, hZcard, pow_succ] at h
      exact (Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2) h).symm
    have hz2 : z ^ 2 = 1 := hz ▸ pow_orderOf_eq_one z
    let U := {u : (ZMod p)ˣ // u ^ 2 = 1}
    let ev : (P →* (ZMod p)ˣ) → U :=
      fun φ => ⟨φ z, by rw [← map_pow, hz2, map_one]⟩
    have : Finite (P →* (ZMod p)ˣ) :=
      Finite.of_injective (fun φ : P →* (ZMod p)ˣ => (φ : P → (ZMod p)ˣ)) DFunLike.coe_injective
    have : Fintype U := Fintype.ofFinite U
    have hfiber : ∀ u : U, Nat.card {φ : P →* (ZMod p)ˣ // ev φ = u} ≤ 2 ^ a := by
      intro u
      by_cases hne : Nonempty {φ : P →* (ZMod p)ˣ // ev φ = u}
      · obtain ⟨⟨φ₀, hφ₀⟩⟩ := hne
        let toQ : {φ : P →* (ZMod p)ˣ // ev φ = u} → (P ⧸ Z →* (ZMod p)ˣ) := fun ⟨φ, hφ⟩ =>
          QuotientGroup.lift Z (φ₀⁻¹ * φ) fun x hx => by
            obtain ⟨t, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
            have hzeq : φ z = φ₀ z := by
              have h1 := congrArg Subtype.val hφ
              have h2 := congrArg Subtype.val hφ₀
              exact h1.trans h2.symm
            simp [MonoidHom.mul_apply, MonoidHom.inv_apply, map_zpow, hzeq]
        have : Finite (P ⧸ Z →* (ZMod p)ˣ) :=
          Finite.of_injective (fun ψ : P ⧸ Z →* (ZMod p)ˣ => (ψ : P ⧸ Z → (ZMod p)ˣ))
            DFunLike.coe_injective
        have hinj : Function.Injective toQ := by
          intro ⟨φ₁, h₁⟩ ⟨φ₂, h₂⟩ heq
          apply Subtype.ext
          apply MonoidHom.ext
          intro x
          have hx := DFunLike.congr_fun heq (QuotientGroup.mk x)
          simp only [toQ, QuotientGroup.lift_mk, MonoidHom.mul_apply, MonoidHom.inv_apply] at hx
          exact mul_left_cancel hx
        exact (Nat.card_le_card_of_injective toQ hinj).trans (ih (P ⧸ Z) hQ)
      · have : IsEmpty {φ : P →* (ZMod p)ˣ // ev φ = u} := not_nonempty_iff.mp hne
        simp
    calc Nat.card (P →* (ZMod p)ˣ)
        = Nat.card ((u : U) × {φ : P →* (ZMod p)ˣ // ev φ = u}) :=
            (Nat.card_congr (Equiv.sigmaFiberEquiv ev)).symm
      _ = ∑ u : U, Nat.card {φ : P →* (ZMod p)ˣ // ev φ = u} := Nat.card_sigma
      _ ≤ ∑ _u : U, 2 ^ a := Finset.sum_le_sum fun u _ => hfiber u
      _ = Nat.card U * 2 ^ a := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul,
            Nat.card_eq_fintype_card]
      _ ≤ 2 * 2 ^ a := Nat.mul_le_mul_right _ (card_sq_eq_one_zmod_units p)
      _ = 2 ^ (a + 1) := by ring


private lemma zmod2_cases (b : ZMod 2) : b = 0 ∨ b = 1 := by
  fin_cases b
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma zmod4_cases (b : ZMod 4) : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 := by
  fin_cases b
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))

private structure DihGrp (n : ℕ) where
  r : ZMod n
  f : ZMod 2

private lemma DihGrp.ext {n : ℕ} {a b : DihGrp n} (hr : a.r = b.r) (hf : a.f = b.f) :
    a = b := by
  cases a; cases b; cases hr; cases hf; rfl

private instance instGroupDihGrp (n : ℕ) : Group (DihGrp n) where
  one := ⟨0, 0⟩
  mul a b := ⟨a.r + if a.f = 0 then b.r else -b.r, a.f + b.f⟩
  inv a := ⟨if a.f = 0 then -a.r else a.r, a.f⟩
  mul_assoc a b c := by
    apply DihGrp.ext
    · rcases a with ⟨ra, fa⟩; rcases b with ⟨rb, fb⟩; rcases c with ⟨rc, fc⟩
      change (ra + if fa = 0 then rb else -rb) +
          (if fa + fb = 0 then rc else -rc) =
        ra + if fa = 0 then (rb + if fb = 0 then rc else -rc)
          else -(rb + if fb = 0 then rc else -rc)
      rcases zmod2_cases fa with rfl | rfl <;> rcases zmod2_cases fb with rfl | rfl <;>
        simp [show (1 : ZMod 2) + 1 = 0 by decide] <;> ring
    · exact add_assoc a.f b.f c.f
  one_mul a := by
    apply DihGrp.ext
    · change (0 : ZMod n) + (if (0 : ZMod 2) = 0 then a.r else -a.r) = a.r
      simp
    · exact zero_add a.f
  mul_one a := by
    apply DihGrp.ext
    · rcases a with ⟨ra, fa⟩
      change ra + (if fa = 0 then 0 else -(0 : ZMod n)) = ra
      rcases zmod2_cases fa with rfl | rfl <;> simp
    · exact add_zero a.f
  inv_mul_cancel a := by
    apply DihGrp.ext
    · rcases a with ⟨ra, fa⟩
      change (if fa = 0 then -ra else ra) + (if fa = 0 then ra else -ra) = 0
      rcases zmod2_cases fa with rfl | rfl <;> simp
    · rcases a with ⟨ra, fa⟩
      change fa + fa = 0
      rcases zmod2_cases fa with rfl | rfl <;> decide

private def dihEquivProd (n : ℕ) : DihGrp n ≃ ZMod n × ZMod 2 where
  toFun s := (s.r, s.f)
  invFun q := ⟨q.1, q.2⟩
  left_inv := fun ⟨_, _⟩ => rfl
  right_inv := fun ⟨_, _⟩ => rfl

private instance instFintypeDihGrp (n : ℕ) [NeZero n] : Fintype (DihGrp n) :=
  Fintype.ofEquiv (ZMod n × ZMod 2) (dihEquivProd n).symm

private lemma card_dihGrp (n : ℕ) [NeZero n] : Nat.card (DihGrp n) = 2 * n := by
  rw [Nat.card_congr (dihEquivProd n), Nat.card_prod, Nat.card_zmod, Nat.card_zmod, mul_comm]

private lemma dih_rot_pow {n : ℕ} (a : ZMod n) (k : ℕ) :
    (⟨a, 0⟩ : DihGrp n) ^ k = ⟨k • a, 0⟩ := by
  induction k with
  | zero => apply DihGrp.ext <;> simp; rfl; rfl
  | succ k ih =>
    rw [pow_succ, ih]
    apply DihGrp.ext
    · change k • a + (if (0 : ZMod 2) = 0 then a else -a) = (k + 1) • a
      simp only [↓reduceIte, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      ring
    · change (0 : ZMod 2) + 0 = 0; decide

private lemma dih_refl_sq {n : ℕ} (a : ZMod n) : (⟨a, 1⟩ : DihGrp n) ^ 2 = 1 := by
  rw [sq]
  apply DihGrp.ext
  · change a + (if (1 : ZMod 2) = 0 then a else -a) = 0; simp
  · change (1 : ZMod 2) + 1 = 0; decide


/-! ## Section 7: Classification of groups of order 8 and `g (8 * p) ≤ 28` for `p ∈ {11, 13}` -/

private structure Q8Grp where
  r : ZMod 4
  f : ZMod 2

private lemma Q8Grp.ext {a b : Q8Grp} (hr : a.r = b.r) (hf : a.f = b.f) : a = b := by
  cases a; cases b; cases hr; cases hf; rfl

private instance instGroupQ8Grp : Group Q8Grp where
  one := ⟨0, 0⟩
  mul a b := ⟨a.r + (if a.f = 0 then b.r else -b.r) +
      (if a.f = 1 ∧ b.f = 1 then 2 else 0), a.f + b.f⟩
  inv a := ⟨if a.f = 0 then -a.r else a.r + 2, a.f⟩
  mul_assoc a b c := by
    apply Q8Grp.ext
    · rcases a with ⟨ra, fa⟩; rcases b with ⟨rb, fb⟩; rcases c with ⟨rc, fc⟩
      change (ra + (if fa = 0 then rb else -rb) + (if fa = 1 ∧ fb = 1 then 2 else 0)) +
          (if fa + fb = 0 then rc else -rc) +
          (if fa + fb = 1 ∧ fc = 1 then 2 else 0) =
        ra + (if fa = 0 then rb + (if fb = 0 then rc else -rc) + (if fb = 1 ∧ fc = 1 then 2 else 0)
              else -(rb + (if fb = 0 then rc else -rc) + (if fb = 1 ∧ fc = 1 then 2 else 0))) +
          (if fa = 1 ∧ fb + fc = 1 then 2 else 0)
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      have h2n : -(2 : ZMod 4) = 2 := by decide
      rcases zmod2_cases fa with rfl | rfl <;> rcases zmod2_cases fb with rfl | rfl <;>
        rcases zmod2_cases fc with rfl | rfl <;> simp [h11, h2n] <;> ring
    · exact add_assoc a.f b.f c.f
  one_mul a := by
    apply Q8Grp.ext
    · change (0 : ZMod 4) + (if (0 : ZMod 2) = 0 then a.r else -a.r) +
          (if (0 : ZMod 2) = 1 ∧ a.f = 1 then 2 else 0) = a.r
      simp
    · exact zero_add a.f
  mul_one a := by
    apply Q8Grp.ext
    · rcases a with ⟨ra, fa⟩
      change ra + (if fa = 0 then 0 else -(0 : ZMod 4)) +
          (if fa = 1 ∧ (0 : ZMod 2) = 1 then 2 else 0) = ra
      rcases zmod2_cases fa with rfl | rfl <;> simp
    · exact add_zero a.f
  inv_mul_cancel a := by
    apply Q8Grp.ext
    · rcases a with ⟨ra, fa⟩
      change (if fa = 0 then -ra else ra + 2) + (if fa = 0 then ra else -ra) +
          (if fa = 1 ∧ fa = 1 then 2 else 0) = 0
      rcases zmod2_cases fa with rfl | rfl
      · simp
      · simp only [one_ne_zero, ↓reduceIte, and_self]
        have h4 : (2 : ZMod 4) + 2 = 0 := by decide
        calc ra + 2 + -ra + 2 = 2 + 2 := by ring
          _ = 0 := h4
    · rcases a with ⟨ra, fa⟩
      change fa + fa = 0
      rcases zmod2_cases fa with rfl | rfl <;> decide

private def q8EquivProd : Q8Grp ≃ ZMod 4 × ZMod 2 where
  toFun s := (s.r, s.f)
  invFun q := ⟨q.1, q.2⟩
  left_inv := fun ⟨_, _⟩ => rfl
  right_inv := fun ⟨_, _⟩ => rfl

private instance instFintypeQ8Grp : Fintype Q8Grp :=
  Fintype.ofEquiv (ZMod 4 × ZMod 2) q8EquivProd.symm

private lemma card_q8Grp : Nat.card Q8Grp = 8 := by
  rw [Nat.card_congr q8EquivProd, Nat.card_prod, Nat.card_zmod, Nat.card_zmod]

private lemma inv_mul_mem_of_index_two {P : Type*} [Group P] [Finite P]
    (R : Subgroup P) (hidx : R.index = 2) {a b : P} (ha : a ∉ R) (hb : b ∉ R) :
    a⁻¹ * b ∈ R := by
  classical
  have : Fintype (P ⧸ R) := Fintype.ofFinite _
  have hcard : Fintype.card (P ⧸ R) = 2 := by
    rw [← Nat.card_eq_fintype_card]; exact hidx
  have ha' : (QuotientGroup.mk a : P ⧸ R) ≠ QuotientGroup.mk 1 := by
    intro h; exact ha (by simpa [QuotientGroup.eq] using h)
  have hb' : (QuotientGroup.mk b : P ⧸ R) ≠ QuotientGroup.mk 1 := by
    intro h; exact hb (by simpa [QuotientGroup.eq] using h)
  have hab : (QuotientGroup.mk a : P ⧸ R) = QuotientGroup.mk b := by
    by_contra hne
    have h3 : ({QuotientGroup.mk 1, QuotientGroup.mk a, QuotientGroup.mk b} :
        Finset (P ⧸ R)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hne]
      · simp [ha'.symm, hb'.symm]
    have hle := Finset.card_le_univ
      ({QuotientGroup.mk 1, QuotientGroup.mk a, QuotientGroup.mk b} : Finset (P ⧸ R))
    omega
  exact QuotientGroup.eq.mp hab

private lemma pow_zmod2_add {P : Type*} [Group P] {x : P} (hx : x * x = 1) (u v : ZMod 2) :
    x ^ (u + v).val = x ^ u.val * x ^ v.val := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases zmod2_cases u with rfl | rfl <;> rcases zmod2_cases v with rfl | rfl
  · simp
  · simp
  · simp
  · rw [h11, ZMod.val_zero, ZMod.val_one, pow_zero, pow_one, hx]

private lemma pow_zmod4_add {P : Type*} [Group P] {x : P} (hx : x ^ 4 = 1) (u v : ZMod 4) :
    x ^ (u + v).val = x ^ u.val * x ^ v.val := by
  rw [← pow_add, ZMod.val_add]
  have hmod : ∀ n : ℕ, x ^ (n % 4) = x ^ n := fun n => by
    conv_rhs => rw [← Nat.div_add_mod n 4, pow_add, pow_mul, hx, one_pow, one_mul]
  exact hmod _

private lemma classify_order_8 (P : Type) [Group P] [Finite P] (hP : Nat.card P = 8) :
    Nonempty (P ≃* Multiplicative (ZMod 8)) ∨
    Nonempty (P ≃* Multiplicative (ZMod 4 × ZMod 2)) ∨
    Nonempty (P ≃* Multiplicative (ZMod 2 × ZMod 2 × ZMod 2)) ∨
    Nonempty (P ≃* DihGrp 4) ∨
    Nonempty (P ≃* Q8Grp) := by
  classical
  have : Fintype P := Fintype.ofFinite P
  have hPf : Fintype.card P = 8 := by rwa [← Nat.card_eq_fintype_card]
  by_cases h8 : ∃ x : P, orderOf x = 8
  · obtain ⟨x, hx⟩ := h8
    left
    have hx8 : x ^ 8 = 1 := hx ▸ pow_orderOf_eq_one x
    let f : Multiplicative (ZMod 8) →* P :=
      { toFun := fun k => x ^ (Multiplicative.toAdd k).val
        map_one' := by change x ^ (0 : ZMod 8).val = 1; simp
        map_mul' := fun a b => by
          change x ^ (Multiplicative.toAdd a + Multiplicative.toAdd b).val =
            x ^ (Multiplicative.toAdd a).val * x ^ (Multiplicative.toAdd b).val
          rw [← pow_add, ZMod.val_add]
          conv_rhs => rw [← Nat.div_add_mod ((Multiplicative.toAdd a).val +
            (Multiplicative.toAdd b).val) 8, pow_add, pow_mul, hx8, one_pow, one_mul] }
    have hinj : Function.Injective f := by
      refine (injective_iff_map_eq_one f).mpr fun k hk => ?_
      have hk' : x ^ (Multiplicative.toAdd k).val = 1 := hk
      have hdvd : 8 ∣ (Multiplicative.toAdd k).val := by
        have h := orderOf_dvd_of_pow_eq_one hk'; rwa [hx] at h
      have hlt : (Multiplicative.toAdd k).val < 8 := ZMod.val_lt _
      have hz : (Multiplicative.toAdd k).val = 0 := by
        rcases eq_or_ne (Multiplicative.toAdd k).val 0 with h0 | hne
        · exact h0
        · have := Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hdvd; omega
      exact Multiplicative.toAdd.injective (ZMod.val_injective 8 hz)
    have hbij := (Fintype.bijective_iff_injective_and_card f).mpr
      ⟨hinj, by rw [Fintype.card_congr Multiplicative.toAdd, ZMod.card, hPf]⟩
    exact ⟨(MulEquiv.ofBijective f hbij).symm⟩
  · by_cases h2 : ∀ x : P, x ^ 2 = 1
    · right; right; left
      have hsq : ∀ x : P, x * x = 1 := fun x => by simpa [sq] using h2 x
      have hinv : ∀ x : P, x⁻¹ = x := fun x => inv_eq_of_mul_eq_one_right (hsq x)
      have hcomm : ∀ x y : P, x * y = y * x := fun x y => by
        rw [← hinv (x * y), mul_inv_rev, hinv, hinv]
      have hex1 : ∃ a : P, a ∉ ({1} : Finset P) := by
        by_contra hall; push Not at hall
        have := Finset.card_le_card (show Finset.univ ⊆ ({1} : Finset P) from fun x _ => hall x)
        simp [hPf] at this
      obtain ⟨a, ha⟩ := hex1
      have ha1 : a ≠ 1 := by simpa using ha
      have hex2 : ∃ b : P, b ∉ ({1, a} : Finset P) := by
        by_contra hall; push Not at hall
        have hle := Finset.card_le_card
          (show Finset.univ ⊆ ({1, a} : Finset P) from fun x _ => hall x)
        have h2c : ({1, a} : Finset P).card ≤ 2 := Finset.card_le_two
        rw [Finset.card_univ, hPf] at hle; omega
      obtain ⟨b, hb⟩ := hex2
      have hex3 : ∃ c : P, c ∉ ({1, a, b, a * b} : Finset P) := by
        by_contra hall; push Not at hall
        have hle := Finset.card_le_card
          (show Finset.univ ⊆ ({1, a, b, a * b} : Finset P) from fun x _ => hall x)
        have h4c : ({1, a, b, a * b} : Finset P).card ≤ 4 := by
          calc ({1, a, b, a * b} : Finset P).card
              ≤ ({a, b, a * b} : Finset P).card + 1 := Finset.card_insert_le _ _
            _ ≤ ({b, a * b} : Finset P).card + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) _
            _ ≤ 2 + 1 + 1 := by have := Finset.card_le_two (a := b) (b := a * b); omega
        rw [Finset.card_univ, hPf] at hle; omega
      obtain ⟨c, hc⟩ := hex3
      let f : Multiplicative (ZMod 2 × ZMod 2 × ZMod 2) →* P :=
        { toFun := fun q =>
            let t := Multiplicative.toAdd q
            a ^ t.1.val * b ^ t.2.1.val * c ^ t.2.2.val
          map_one' := by
            change a ^ (0 : ZMod 2).val * b ^ (0 : ZMod 2).val * c ^ (0 : ZMod 2).val = 1
            simp
          map_mul' := fun q₁ q₂ => by
            let i₁ := (Multiplicative.toAdd q₁).1
            let j₁ := (Multiplicative.toAdd q₁).2.1
            let k₁ := (Multiplicative.toAdd q₁).2.2
            let i₂ := (Multiplicative.toAdd q₂).1
            let j₂ := (Multiplicative.toAdd q₂).2.1
            let k₂ := (Multiplicative.toAdd q₂).2.2
            change a ^ (i₁ + i₂).val * b ^ (j₁ + j₂).val * c ^ (k₁ + k₂).val =
              (a ^ i₁.val * b ^ j₁.val * c ^ k₁.val) * (a ^ i₂.val * b ^ j₂.val * c ^ k₂.val)
            rw [pow_zmod2_add (hsq a), pow_zmod2_add (hsq b), pow_zmod2_add (hsq c)]
            have c1 : a ^ i₂.val * b ^ j₁.val = b ^ j₁.val * a ^ i₂.val := hcomm _ _
            have c2 : a ^ i₂.val * c ^ k₁.val = c ^ k₁.val * a ^ i₂.val := hcomm _ _
            have c3 : b ^ j₂.val * c ^ k₁.val = c ^ k₁.val * b ^ j₂.val := hcomm _ _
            calc a ^ i₁.val * a ^ i₂.val * (b ^ j₁.val * b ^ j₂.val) * (c ^ k₁.val * c ^ k₂.val)
                = a ^ i₁.val * (a ^ i₂.val * b ^ j₁.val) * b ^ j₂.val * c ^ k₁.val * c ^ k₂.val := by
                    simp only [mul_assoc]
              _ = a ^ i₁.val * b ^ j₁.val * a ^ i₂.val * (b ^ j₂.val * c ^ k₁.val) * c ^ k₂.val := by
                    rw [c1]; simp only [mul_assoc]
              _ = a ^ i₁.val * b ^ j₁.val * (a ^ i₂.val * c ^ k₁.val) * b ^ j₂.val * c ^ k₂.val := by
                    rw [c3]; simp only [mul_assoc]
              _ = (a ^ i₁.val * b ^ j₁.val * c ^ k₁.val) *
                    (a ^ i₂.val * b ^ j₂.val * c ^ k₂.val) := by
                    rw [c2]; simp only [mul_assoc] }
      have hinj : Function.Injective f := by
        refine (injective_iff_map_eq_one f).mpr fun q hq => ?_
        have hq' : ∀ i j k : ZMod 2, a ^ i.val * b ^ j.val * c ^ k.val = 1 →
            (i, j, k) = (0, 0, 0) := by
          intro i j k heq
          have heq_mul : ∀ u v : P, u * v = 1 → v = u := fun u v huv => by
            rw [← hinv u]; exact inv_eq_of_mul_eq_one_right huv |>.symm
          rcases zmod2_cases i with rfl | rfl <;> rcases zmod2_cases j with rfl | rfl <;>
            rcases zmod2_cases k with rfl | rfl
          · rfl
          · simp only [ZMod.val_zero, ZMod.val_one, pow_zero, pow_one, one_mul] at heq
            exact absurd heq (fun h => hc (by simp [h]))
          · simp only [ZMod.val_zero, ZMod.val_one, pow_zero, pow_one, one_mul, mul_one] at heq
            exact absurd heq (fun h => hb (by simp [h]))
          · simp only [ZMod.val_zero, ZMod.val_one, pow_zero, pow_one, one_mul] at heq
            exact absurd (heq_mul b c heq) (fun h => hc (by simp [h]))
          · simp only [ZMod.val_zero, ZMod.val_one, pow_zero, pow_one, mul_one] at heq
            exact absurd heq ha1
          · simp only [ZMod.val_zero, ZMod.val_one, pow_zero, pow_one, mul_one] at heq
            exact absurd (heq_mul a c heq) (fun h => hc (by simp [h]))
          · simp only [ZMod.val_zero, ZMod.val_one, pow_zero, pow_one, mul_one] at heq
            exact absurd (heq_mul a b heq) (fun h => hb (by simp [h]))
          · simp only [ZMod.val_one, pow_one] at heq
            exact absurd (heq_mul (a * b) c heq) (fun h => hc (by simp [h]))
        exact Multiplicative.toAdd.injective (hq' _ _ _ hq)
      have hbij := (Fintype.bijective_iff_injective_and_card f).mpr
        ⟨hinj, by rw [Fintype.card_congr Multiplicative.toAdd]; simp [hPf]⟩
      exact ⟨(MulEquiv.ofBijective f hbij).symm⟩
    · push Not at h2
      obtain ⟨x, hx2⟩ := h2
      have hord_dvd : orderOf x ∣ 8 := hP ▸ orderOf_dvd_natCard x
      have hxord : orderOf x = 4 := by
        have hne8 : orderOf x ≠ 8 := fun h => h8 ⟨x, h⟩
        have hne1 : orderOf x ≠ 1 := fun h => hx2 (by rw [orderOf_eq_one_iff.mp h, one_pow])
        have hne2 : orderOf x ≠ 2 := fun h => hx2 (h ▸ pow_orderOf_eq_one x)
        have hpos : 0 < orderOf x := orderOf_pos x
        have hle : orderOf x ≤ 8 := Nat.le_of_dvd (by decide) hord_dvd
        interval_cases h : orderOf x <;> simp_all
      have hx4 : x ^ 4 = 1 := hxord ▸ pow_orderOf_eq_one x
      let R : Subgroup P := Subgroup.zpowers x
      have hRcard : Nat.card R = 4 := by rw [Nat.card_zpowers, hxord]
      have hRidx : R.index = 2 := by
        have h := Subgroup.index_mul_card R
        change R.index * Nat.card R = Nat.card P at h
        rw [hRcard, hP] at h; omega
      have hRmem : ∀ g ∈ R, g = 1 ∨ g = x ∨ g = x ^ 2 ∨ g = x ^ 3 := by
        intro g hg
        obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
        have hm : x ^ k = x ^ (k % 4).toNat := by
          have hk := Int.mul_ediv_add_emod k 4
          have hnn : 0 ≤ k % 4 := Int.emod_nonneg k (by decide)
          calc x ^ k = x ^ (4 * (k / 4) + k % 4) := by rw [hk]
            _ = (x ^ (4 : ℤ)) ^ (k / 4) * x ^ (k % 4) := by rw [zpow_add, zpow_mul]
            _ = x ^ (k % 4) := by
                have : x ^ (4 : ℤ) = 1 := by exact_mod_cast hx4
                rw [this, one_zpow, one_mul]
            _ = x ^ (k % 4).toNat := by
                conv_lhs => rw [← Int.toNat_of_nonneg hnn]
                exact zpow_natCast x _
        have hlt : (k % 4).toNat < 4 := by
          have := Int.emod_lt_of_pos k (by decide : (0 : ℤ) < 4)
          omega
        rw [hm]
        interval_cases (k % 4).toNat <;> simp
      have hex_y : ∃ y : P, y ∉ R := by
        by_contra hall; push Not at hall
        have : R = ⊤ := by ext g; exact ⟨fun _ => Subgroup.mem_top g, fun _ => hall g⟩
        rw [this, Subgroup.card_top, hP] at hRcard; omega
      obtain ⟨y, hy⟩ := hex_y
      have hy_inv : y⁻¹ ∉ R := fun h => hy (by simpa using Subgroup.inv_mem R h)
      have hy2_mem : y ^ 2 ∈ R := by
        have := inv_mul_mem_of_index_two R hRidx hy_inv hy
        simpa [sq] using this
      have ord_eq_8_of_pow4_ne : ∀ (u : P), u ^ 4 ≠ 1 → orderOf u = 8 := by
        intro u hu4
        have hdvd : orderOf u ∣ 8 := hP ▸ orderOf_dvd_natCard u
        have hle : orderOf u ≤ 8 := Nat.le_of_dvd (by decide) hdvd
        have hpos : 0 < orderOf u := orderOf_pos u
        have hpow_o := pow_orderOf_eq_one u
        interval_cases ho : orderOf u
        · rw [pow_one] at hpow_o; exact absurd (by rw [hpow_o, one_pow]) hu4
        · exact absurd (by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hpow_o, one_pow]) hu4
        · exact absurd hdvd (by decide)
        · exact absurd hpow_o hu4
        · exact absurd hdvd (by decide)
        · exact absurd hdvd (by decide)
        · exact absurd hdvd (by decide)
        · rfl
      have hy2_cases : y ^ 2 = 1 ∨ y ^ 2 = x ^ 2 := by
        rcases hRmem _ hy2_mem with h | h | h | h
        · exact Or.inl h
        · exfalso; apply h8
          refine ⟨y, ord_eq_8_of_pow4_ne y ?_⟩
          rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, h]; exact hx2
        · exact Or.inr h
        · exfalso; apply h8
          refine ⟨y, ord_eq_8_of_pow4_ne y ?_⟩
          rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, h, ← pow_mul]
          have : x ^ 6 = x ^ 2 := by
            rw [show (6 : ℕ) = 4 + 2 by rfl, pow_add, hx4, one_mul]
          rw [this]; exact hx2
      have hconj_mem : y * x * y⁻¹ ∈ R := by
        have hyx : y * x ∉ R := fun h =>
          hy (by simpa [mul_assoc] using Subgroup.mul_mem R h (Subgroup.inv_mem R (Subgroup.mem_zpowers x)))
        have hyx_inv : (y * x)⁻¹ ∉ R := fun h => hyx (by simpa using Subgroup.inv_mem R h)
        have := inv_mul_mem_of_index_two R hRidx hyx_inv hy_inv
        simpa [mul_assoc] using this
      have hconj_ord : orderOf (y * x * y⁻¹) = 4 := by
        rw [show y * x * y⁻¹ = (MulAut.conj y) x from rfl, MulEquiv.orderOf_eq, hxord]
      have hconj_cases : y * x * y⁻¹ = x ∨ y * x * y⁻¹ = x ^ 3 := by
        rcases hRmem _ hconj_mem with h | h | h | h
        · rw [h, orderOf_one] at hconj_ord; omega
        · exact Or.inl h
        · exfalso
          have : (y * x * y⁻¹) ^ 2 = 1 := by rw [h, ← pow_mul]; exact hx4
          have := orderOf_dvd_of_pow_eq_one this
          rw [hconj_ord] at this; omega
        · exact Or.inr h
      have hpow4_inj : ∀ i : ZMod 4, x ^ i.val = 1 → i = 0 := fun i hi => by
        have hdvd := orderOf_dvd_of_pow_eq_one hi
        rw [hxord] at hdvd
        have hlt := ZMod.val_lt i
        apply ZMod.val_injective 4
        rcases eq_or_ne i.val 0 with h0 | hne
        · exact h0
        · have := Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hdvd; omega
      have hxy_inj : ∀ (w : P) (_ : w ∉ R) (i : ZMod 4) (j : ZMod 2),
          x ^ i.val * w ^ j.val = 1 → i = 0 ∧ j = 0 := by
        intro w hw i j hij
        rcases zmod2_cases j with rfl | rfl
        · simp only [ZMod.val_zero, pow_zero, mul_one] at hij
          exact ⟨hpow4_inj i hij, rfl⟩
        · exfalso
          simp only [ZMod.val_one, pow_one] at hij
          have : w = (x ^ i.val)⁻¹ := eq_inv_of_mul_eq_one_right hij
          rw [this] at hw
          exact hw (Subgroup.inv_mem R (Subgroup.pow_mem R (Subgroup.mem_zpowers x) _))
      -- Helper for C_4 × C_2 given commuting y' ∉ R with y'^2 = 1
      have mkC4C2 : ∀ (w : P), w ∉ R → w * x = x * w → w * w = 1 →
          Nonempty (P ≃* Multiplicative (ZMod 4 × ZMod 2)) := by
        intro w hw hwx hw2
        have hwxp : ∀ k : ℕ, w * x ^ k = x ^ k * w := fun k => by
          induction k with
          | zero => simp
          | succ k ih => rw [pow_succ, ← mul_assoc, ih, mul_assoc, hwx, ← mul_assoc]
        let f : Multiplicative (ZMod 4 × ZMod 2) →* P :=
          { toFun := fun q => x ^ (Multiplicative.toAdd q).1.val * w ^ (Multiplicative.toAdd q).2.val
            map_one' := by change x ^ (0 : ZMod 4).val * w ^ (0 : ZMod 2).val = 1; simp
            map_mul' := fun q₁ q₂ => by
              let i₁ := (Multiplicative.toAdd q₁).1
              let j₁ := (Multiplicative.toAdd q₁).2
              let i₂ := (Multiplicative.toAdd q₂).1
              let j₂ := (Multiplicative.toAdd q₂).2
              change x ^ (i₁ + i₂).val * w ^ (j₁ + j₂).val =
                (x ^ i₁.val * w ^ j₁.val) * (x ^ i₂.val * w ^ j₂.val)
              rw [pow_zmod4_add hx4, pow_zmod2_add hw2]
              rcases zmod2_cases j₁ with hj₁ | hj₁
              · rw [hj₁]; simp [mul_assoc]
              · rw [hj₁]; simp only [ZMod.val_one, pow_one, mul_assoc]
                rw [← mul_assoc w (x ^ i₂.val), hwxp, mul_assoc] }
        have hinj : Function.Injective f := (injective_iff_map_eq_one f).mpr fun q hq => by
          have ⟨h1, h2⟩ := hxy_inj w hw _ _ hq
          exact Multiplicative.toAdd.injective (Prod.ext h1 h2)
        have hbij := (Fintype.bijective_iff_injective_and_card f).mpr
          ⟨hinj, by rw [Fintype.card_congr Multiplicative.toAdd]; simp [hPf]⟩
        exact ⟨(MulEquiv.ofBijective f hbij).symm⟩
      rcases hconj_cases with hcomm_y | hinv_y
      · right; left
        have hyx : y * x = x * y := by
          have := congrArg (· * y) hcomm_y; simpa [mul_assoc] using this
        rcases hy2_cases with hy1 | hyx2
        · exact mkC4C2 y hy hyx (by simpa [sq] using hy1)
        · let w := x⁻¹ * y
          have hw : w ∉ R := fun h => by
            have := Subgroup.mul_mem R (Subgroup.mem_zpowers x) h
            simp [w] at this; exact hy this
          have hwx : w * x = x * w := by
            dsimp [w]; rw [mul_assoc, hyx, ← mul_assoc, inv_mul_cancel, one_mul,
              ← mul_assoc, mul_inv_cancel, one_mul]
          have hw2 : w * w = 1 := by
            have hyxi : y * x⁻¹ = x⁻¹ * y := by
              calc y * x⁻¹ = x⁻¹ * (x * y) * x⁻¹ := by group
                _ = x⁻¹ * (y * x) * x⁻¹ := by rw [← hyx]
                _ = x⁻¹ * y := by group
            calc (x⁻¹ * y) * (x⁻¹ * y) = x⁻¹ * (y * x⁻¹) * y := by group
              _ = x⁻¹ * (x⁻¹ * y) * y := by rw [hyxi]
              _ = (x ^ 2)⁻¹ * y ^ 2 := by rw [sq, sq, mul_inv_rev]; group
              _ = 1 := by rw [hyx2, inv_mul_cancel]
          exact mkC4C2 w hw hwx hw2
      · have hyx : y * x = x ^ 3 * y := by
          have := congrArg (· * y) hinv_y; simpa [mul_assoc] using this
        have hpow_neg : ∀ i : ZMod 4, y * x ^ i.val = x ^ (-i).val * y := by
          intro i
          have hv1 : (1 : ZMod 4).val = 1 := by decide
          have hv2 : (2 : ZMod 4).val = 2 := by decide
          have hv3 : (3 : ZMod 4).val = 3 := by decide
          have hn1 : (-(1 : ZMod 4)).val = 3 := by decide
          have hn2 : (-(2 : ZMod 4)).val = 2 := by decide
          have hn3 : (-(3 : ZMod 4)).val = 1 := by decide
          have hyx2' : y * x ^ 2 = x ^ 2 * y := calc
            y * x ^ 2 = (y * x) * x := by rw [sq, ← mul_assoc]
            _ = (x ^ 3 * y) * x := congrArg (· * x) hyx
            _ = x ^ 3 * (y * x) := mul_assoc _ _ _
            _ = x ^ 3 * (x ^ 3 * y) := congrArg (x ^ 3 * ·) hyx
            _ = x ^ 6 * y := by rw [← mul_assoc, ← pow_add]
            _ = x ^ 2 * y := by rw [show (6 : ℕ) = 4 + 2 by rfl, pow_add, hx4, one_mul]
          rcases zmod4_cases i with rfl | rfl | rfl | rfl
          · simp
          · rw [hv1, hn1, pow_one]; exact hyx
          · rw [hv2, hn2]; exact hyx2'
          · rw [hv3, hn3, pow_one]
            calc y * x ^ 3 = (y * x ^ 2) * x := by
                  rw [show (3 : ℕ) = 2 + 1 by rfl, pow_add, pow_one, ← mul_assoc]
              _ = (x ^ 2 * y) * x := congrArg (· * x) hyx2'
              _ = x ^ 2 * (y * x) := mul_assoc _ _ _
              _ = x ^ 2 * (x ^ 3 * y) := congrArg (x ^ 2 * ·) hyx
              _ = x ^ 5 * y := by rw [← mul_assoc, ← pow_add]
              _ = x * y := by
                  rw [show (5 : ℕ) = 4 + 1 by rfl, pow_add, hx4, one_mul, pow_one]
        rcases hy2_cases with hy1 | hyx2
        · right; right; right; left
          let f : DihGrp 4 →* P :=
            { toFun := fun s => x ^ s.r.val * y ^ s.f.val
              map_one' := by change x ^ (0 : ZMod 4).val * y ^ (0 : ZMod 2).val = 1; simp
              map_mul' := fun ⟨ra, fa⟩ ⟨rb, fb⟩ => by
                change x ^ (ra + if fa = 0 then rb else -rb).val * y ^ (fa + fb).val =
                  (x ^ ra.val * y ^ fa.val) * (x ^ rb.val * y ^ fb.val)
                rw [pow_zmod4_add hx4, pow_zmod2_add (by simpa [sq] using hy1)]
                rcases zmod2_cases fa with rfl | rfl
                · simp [mul_assoc]
                · simp only [one_ne_zero, ↓reduceIte, ZMod.val_one, pow_one, mul_assoc]
                  rw [← mul_assoc y (x ^ rb.val), hpow_neg, mul_assoc] }
          have hinj : Function.Injective f := (injective_iff_map_eq_one f).mpr fun ⟨r, s⟩ h => by
            have ⟨h1, h2⟩ := hxy_inj y hy r s h; exact DihGrp.ext h1 h2
          have hbij := (Fintype.bijective_iff_injective_and_card f).mpr
            ⟨hinj, by rw [← Nat.card_eq_fintype_card, card_dihGrp, hPf]⟩
          exact ⟨(MulEquiv.ofBijective f hbij).symm⟩
        · right; right; right; right
          let f : Q8Grp →* P :=
            { toFun := fun s => x ^ s.r.val * y ^ s.f.val
              map_one' := by change x ^ (0 : ZMod 4).val * y ^ (0 : ZMod 2).val = 1; simp
              map_mul' := fun ⟨ra, fa⟩ ⟨rb, fb⟩ => by
                change x ^ (ra + (if fa = 0 then rb else -rb) +
                    (if fa = 1 ∧ fb = 1 then 2 else 0)).val * y ^ (fa + fb).val =
                  (x ^ ra.val * y ^ fa.val) * (x ^ rb.val * y ^ fb.val)
                rw [pow_zmod4_add hx4, pow_zmod4_add hx4]
                rcases zmod2_cases fa with rfl | rfl <;> rcases zmod2_cases fb with rfl | rfl
                · simp
                · simp [mul_assoc]
                · simp only [one_ne_zero, ↓reduceIte, zero_ne_one, and_false, add_zero,
                    ZMod.val_zero, ZMod.val_one, pow_zero, pow_one, mul_one]
                  rw [mul_assoc, ← hpow_neg, ← mul_assoc]
                · have h11 : ((1 : ZMod 2) + 1).val = 0 := by decide
                  have h2v : (2 : ZMod 4).val = 2 := by decide
                  simp only [one_ne_zero, ↓reduceIte, and_self, ZMod.val_one, pow_one,
                    h11, h2v, pow_zero, mul_one]
                  calc x ^ ra.val * x ^ (-rb).val * x ^ 2
                      = x ^ ra.val * (x ^ (-rb).val * y) * y := by
                          rw [← hyx2, sq]; simp only [mul_assoc]
                    _ = x ^ ra.val * (y * x ^ rb.val) * y := by rw [hpow_neg]
                    _ = x ^ ra.val * y * (x ^ rb.val * y) := by simp only [mul_assoc] }
          have hinj : Function.Injective f := (injective_iff_map_eq_one f).mpr fun ⟨r, s⟩ h => by
            have ⟨h1, h2⟩ := hxy_inj y hy r s h; exact Q8Grp.ext h1 h2
          have hbij := (Fintype.bijective_iff_injective_and_card f).mpr
            ⟨hinj, by rw [← Nat.card_eq_fintype_card, card_q8Grp, hPf]⟩
          exact ⟨(MulEquiv.ofBijective f hbij).symm⟩

private lemma card_hom_dih4_le (p : ℕ) [Fact p.Prime] :
    Nat.card (DihGrp 4 →* (ZMod p)ˣ) ≤ 4 := by
  let U := {u : (ZMod p)ˣ // u ^ 2 = 1}
  let r₀ : DihGrp 4 := ⟨1, 0⟩
  let s₀ : DihGrp 4 := ⟨0, 1⟩
  have hrel : s₀ * r₀ = r₀ ^ 3 * s₀ := by
    apply DihGrp.ext <;> decide
  have hs2 : s₀ ^ 2 = 1 := dih_refl_sq 0
  let toU : (DihGrp 4 →* (ZMod p)ˣ) → U × U := fun φ =>
    (⟨φ r₀, by
        have h := congrArg φ hrel
        rw [map_mul, map_mul, map_pow] at h
        have hc : φ s₀ * φ r₀ = φ r₀ * φ s₀ := mul_comm _ _
        rw [hc] at h
        have h1 : φ r₀ = φ r₀ ^ 3 := mul_right_cancel h
        have h2 : φ r₀ * 1 = φ r₀ * φ r₀ ^ 2 := by simpa [pow_succ'] using h1
        exact (mul_left_cancel h2).symm⟩,
     ⟨φ s₀, by rw [← map_pow, hs2, map_one]⟩)
  have hinj : Function.Injective toU := by
    intro φ₁ φ₂ h
    have hr : φ₁ r₀ = φ₂ r₀ := congrArg (fun q => q.1.1) h
    have hs : φ₁ s₀ = φ₂ s₀ := congrArg (fun q => q.2.1) h
    ext ⟨a, b⟩
    have hgen : (⟨a, b⟩ : DihGrp 4) = r₀ ^ a.val * s₀ ^ b.val := by
      fin_cases a <;> fin_cases b <;> apply DihGrp.ext <;> decide
    rw [hgen, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow, hr, hs]
  calc Nat.card (DihGrp 4 →* (ZMod p)ˣ)
      ≤ Nat.card (U × U) := Nat.card_le_card_of_injective toU hinj
    _ = Nat.card U * Nat.card U := Nat.card_prod _ _
    _ ≤ 2 * 2 := Nat.mul_le_mul (card_sq_eq_one_zmod_units p) (card_sq_eq_one_zmod_units p)

private lemma card_hom_q8_le (p : ℕ) [Fact p.Prime] :
    Nat.card (Q8Grp →* (ZMod p)ˣ) ≤ 4 := by
  let U := {u : (ZMod p)ˣ // u ^ 2 = 1}
  let r₀ : Q8Grp := ⟨1, 0⟩
  let s₀ : Q8Grp := ⟨0, 1⟩
  have hrel : s₀ * r₀ = r₀ ^ 3 * s₀ := by
    apply Q8Grp.ext <;> decide
  have hs2 : s₀ ^ 2 = r₀ ^ 2 := by
    apply Q8Grp.ext <;> decide
  have hr_sq : ∀ φ : Q8Grp →* (ZMod p)ˣ, φ r₀ ^ 2 = 1 := fun φ => by
    have h := congrArg φ hrel
    rw [map_mul, map_mul, map_pow] at h
    rw [mul_comm (φ s₀) (φ r₀)] at h
    have h1 : φ r₀ = φ r₀ ^ 3 := mul_right_cancel h
    have h2 : φ r₀ * 1 = φ r₀ * φ r₀ ^ 2 := by simpa [pow_succ'] using h1
    exact (mul_left_cancel h2).symm
  let toU : (Q8Grp →* (ZMod p)ˣ) → U × U := fun φ =>
    (⟨φ r₀, hr_sq φ⟩,
     ⟨φ s₀, by rw [← map_pow, hs2, map_pow, hr_sq φ]⟩)
  have hinj : Function.Injective toU := by
    intro φ₁ φ₂ h
    have hr : φ₁ r₀ = φ₂ r₀ := congrArg (fun q => q.1.1) h
    have hs : φ₁ s₀ = φ₂ s₀ := congrArg (fun q => q.2.1) h
    ext ⟨a, b⟩
    have hgen : (⟨a, b⟩ : Q8Grp) = r₀ ^ a.val * s₀ ^ b.val := by
      fin_cases a <;> fin_cases b <;> apply Q8Grp.ext <;> decide
    rw [hgen, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow, hr, hs]
  calc Nat.card (Q8Grp →* (ZMod p)ˣ)
      ≤ Nat.card (U × U) := Nat.card_le_card_of_injective toU hinj
    _ = Nat.card U * Nat.card U := Nat.card_prod _ _
    _ ≤ 2 * 2 := Nat.mul_le_mul (card_sq_eq_one_zmod_units p) (card_sq_eq_one_zmod_units p)

private lemma card_hom_c8_le_of_roots {p : ℕ} [Fact p.Prime]
    (hroots : Fintype.card {u : (ZMod p)ˣ // u ^ 8 = 1} ≤ 4) :
    Nat.card (Multiplicative (ZMod 8) →* (ZMod p)ˣ) ≤ 4 := by
  let g₁ : Multiplicative (ZMod 8) := Multiplicative.ofAdd 1
  have hg8 : g₁ ^ 8 = 1 := by
    change (8 : ℕ) • (1 : ZMod 8) = 0; decide
  let ev : (Multiplicative (ZMod 8) →* (ZMod p)ˣ) → {u : (ZMod p)ˣ // u ^ 8 = 1} :=
    fun φ => ⟨φ g₁, by rw [← map_pow, hg8, map_one]⟩
  have hinj : Function.Injective ev := by
    intro φ₁ φ₂ h
    have hg : φ₁ g₁ = φ₂ g₁ := congrArg Subtype.val h
    apply MonoidHom.ext
    intro k
    have hk : k = g₁ ^ (Multiplicative.toAdd k).val := by
      apply Multiplicative.toAdd.injective
      change Multiplicative.toAdd k = (Multiplicative.toAdd k).val • (1 : ZMod 8)
      rw [nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
    rw [hk, map_pow, map_pow, hg]
  calc Nat.card (Multiplicative (ZMod 8) →* (ZMod p)ˣ)
      ≤ Nat.card {u : (ZMod p)ˣ // u ^ 8 = 1} := Nat.card_le_card_of_injective ev hinj
    _ = Fintype.card {u : (ZMod p)ˣ // u ^ 8 = 1} := Nat.card_eq_fintype_card
    _ ≤ 4 := hroots


/-! ## Section 8: Bounds `g 40 ≤ 22` and `g 56 ≤ 17` -/

private abbrev V3 := ZMod 2 × ZMod 2 × ZMod 2
private abbrev P2Cube := Multiplicative V3

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  rcases zmod2_cases a with rfl | rfl <;> decide

private lemma v3_add_self (v : V3) : v + v = 0 := by
  rcases v with ⟨a, b, c⟩
  rcases zmod2_cases a with rfl | rfl <;>
  rcases zmod2_cases b with rfl | rfl <;>
  rcases zmod2_cases c with rfl | rfl <;> decide

private lemma card_s1_v3 : (Finset.univ.filter fun v1 : V3 => v1 ≠ 0).card = 7 := by decide
private lemma card_s2_v3 : ∀ v1 : V3, v1 ≠ 0 →
    (Finset.univ.filter fun v2 : V3 => v2 ≠ 0 ∧ v2 ≠ v1).card = 6 := by decide
private lemma card_s3_v3 : ∀ v1 v2 : V3, v1 ≠ 0 → v2 ≠ 0 → v2 ≠ v1 →
    (Finset.univ.filter fun v3 : V3 => v3 ≠ 0 ∧ v3 ≠ v1 ∧ v3 ≠ v2 ∧ v3 ≠ v1 + v2).card = 4 := by
  decide

private lemma hr5_le : Fintype.card {u : (ZMod 5)ˣ // u ^ 8 = 1} ≤ 4 := by decide
private lemma hr7_le : Fintype.card {u : (ZMod 7)ˣ // u ^ 8 = 1} ≤ 2 := by decide
private lemma inv_mod7 : ∀ d : ℕ, 0 < d → d < 7 → ∃ m : ℕ, d * m % 7 = 1 := by
  intro d h0 h7
  interval_cases d
  · exact ⟨1, by decide⟩
  · exact ⟨4, by decide⟩
  · exact ⟨5, by decide⟩
  · exact ⟨2, by decide⟩
  · exact ⟨3, by decide⟩
  · exact ⟨6, by decide⟩

private lemma zmod7_one_ne_zero : (1 : ZMod 7) ≠ 0 := by decide
private lemma zmod7_pow7 : (Multiplicative.ofAdd (1 : ZMod 7)) ^ 7 = 1 :=
  Multiplicative.toAdd.injective (by decide)
private lemma c8_one_sq_ne : (1 : ZMod 8) + 1 ≠ 0 := by decide
private lemma c4xc2_one_sq_ne : ((1 : ZMod 4), (0 : ZMod 2)) + (1, 0) ≠ (0, 0) := by decide
private lemma dih4_r0_sq_ne : (⟨1, 0⟩ : DihGrp 4) * ⟨1, 0⟩ ≠ 1 := fun h => by
  have hr := congrArg DihGrp.r h
  change (1 : ZMod 4) + (if (0 : ZMod 2) = 0 then 1 else -1) = 0 at hr
  rw [if_pos rfl] at hr
  exact (by decide : (1 : ZMod 4) + 1 ≠ 0) hr
private lemma q8_r0_sq_ne : (⟨1, 0⟩ : Q8Grp) * ⟨1, 0⟩ ≠ 1 := fun h => by
  have hr := congrArg Q8Grp.r h
  change (1 : ZMod 4) + (if (0 : ZMod 2) = 0 then 1 else -1) +
    (if (0 : ZMod 2) = 1 ∧ (0 : ZMod 2) = 1 then 2 else 0) = 0 at hr
  rw [if_pos rfl, if_neg (by decide), add_zero] at hr
  exact (by decide : (1 : ZMod 4) + 1 ≠ 0) hr

private lemma fac_40_5 : (40 : ℕ).factorization 5 = 1 := by
  have hp5 : Nat.Prime 5 := by decide
  rw [show (40 : ℕ) = 8 * 5 by decide, Nat.factorization_mul (by decide) (by decide),
      Finsupp.add_apply, hp5.factorization_self,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 5 ∣ 8), zero_add]

private lemma fac_56_7 : (56 : ℕ).factorization 7 = 1 := by
  have hp7 : Nat.Prime 7 := by decide
  rw [show (56 : ℕ) = 8 * 7 by decide, Nat.factorization_mul (by decide) (by decide),
      Finsupp.add_apply, hp7.factorization_self,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 7 ∣ 8), zero_add]

private lemma fac_56_2 : (56 : ℕ).factorization 2 = 3 := by
  rw [show (56 : ℕ) = 2 ^ 3 * 7 by decide, Nat.factorization_mul (by decide) (by decide),
      Finsupp.add_apply, Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 7), add_zero]

private lemma zmod_units_sq_eq_one_cases {p : ℕ} [Fact p.Prime] {u : (ZMod p)ˣ}
    (hu : u * u = 1) : u = 1 ∨ u = -1 := by
  have hv : (u : ZMod p) * (u : ZMod p) = 1 := by
    rw [← Units.val_mul, hu, Units.val_one]
  rcases mul_self_eq_one_iff.mp hv with h1 | h2
  · left; exact Units.ext h1
  · right; exact Units.ext h2

private def cubeSwap (f g : V3 → V3)
    (hfg : ∀ x, g (f x) = x) (hgf : ∀ x, f (g x) = x)
    (hadd : ∀ x y, f (x + y) = f x + f y) : P2Cube ≃* P2Cube where
  toFun x := Multiplicative.ofAdd (f (Multiplicative.toAdd x))
  invFun x := Multiplicative.ofAdd (g (Multiplicative.toAdd x))
  left_inv x := by simp [hfg]
  right_inv x := by simp [hgf]
  map_mul' x y := by simp [toAdd_mul, hadd, ofAdd_add]

private def phiStd (p : ℕ) [NeZero p] : P2Cube →* (ZMod p)ˣ where
  toFun x := if (Multiplicative.toAdd x).1 = 0 then 1 else -1
  map_one' := by simp
  map_mul' x y := by
    have h : ∀ a b : ZMod 2,
        (if a + b = 0 then (1 : (ZMod p)ˣ) else -1) =
        (if a = 0 then 1 else -1) * (if b = 0 then 1 else -1) := by
      intro a b
      rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl
      · simp
      · simp [show (1 : ZMod 2) ≠ 0 by decide]
      · simp [show (1 : ZMod 2) ≠ 0 by decide]
      · simp [show (1 : ZMod 2) + 1 = 0 by decide, show (1 : ZMod 2) ≠ 0 by decide]
    simpa [toAdd_mul] using h (Multiplicative.toAdd x).1 (Multiplicative.toAdd y).1

private lemma p2cube_decomp (x : P2Cube) :
    let e1 : P2Cube := Multiplicative.ofAdd (1, 0, 0)
    let e2 : P2Cube := Multiplicative.ofAdd (0, 1, 0)
    let e3 : P2Cube := Multiplicative.ofAdd (0, 0, 1)
    let v := Multiplicative.toAdd x
    x = (if v.1 = 0 then 1 else e1) * (if v.2.1 = 0 then 1 else e2) *
        (if v.2.2 = 0 then 1 else e3) := by
  apply Multiplicative.toAdd.injective
  rcases Multiplicative.toAdd x with ⟨a, b, c⟩
  rcases zmod2_cases a with rfl | rfl <;>
  rcases zmod2_cases b with rfl | rfl <;>
  rcases zmod2_cases c with rfl | rfl <;> decide

private lemma p2cube_hom_orbit {p : ℕ} [Fact p.Prime] [NeZero p] (φ : P2Cube →* (ZMod p)ˣ) :
    φ = 1 ∨ ∃ ψ : P2Cube ≃* P2Cube, φ.comp ψ.symm.toMonoidHom = phiStd p := by
  let e1 : P2Cube := Multiplicative.ofAdd (1, 0, 0)
  let e2 : P2Cube := Multiplicative.ofAdd (0, 1, 0)
  let e3 : P2Cube := Multiplicative.ofAdd (0, 0, 1)
  have hsq : ∀ v : P2Cube, φ v = 1 ∨ φ v = -1 := fun v =>
    zmod_units_sq_eq_one_cases (by
      rw [← map_mul, show v * v = 1 from Multiplicative.toAdd.injective (v3_add_self _), map_one])
  have check_ext : ∀ (f g : P2Cube →* (ZMod p)ˣ),
      f e1 = g e1 → f e2 = g e2 → f e3 = g e3 → f = g := by
    intro f g h1 h2 h3
    apply DFunLike.ext; intro x
    have hd := p2cube_decomp x
    dsimp only at hd
    rw [hd, map_mul, map_mul, map_mul, map_mul]
    rcases Multiplicative.toAdd x with ⟨a, b, c⟩
    rcases zmod2_cases a with rfl | rfl <;>
    rcases zmod2_cases b with rfl | rfl <;>
    rcases zmod2_cases c with rfl | rfl <;>
      simp [show (1 : ZMod 2) ≠ 0 by decide, h1, h2, h3, e1, e2, e3]
  have hstd1 : phiStd p e1 = -1 := by simp [phiStd, e1]
  have hstd2 : phiStd p e2 = 1 := by simp [phiStd, e2]
  have hstd3 : phiStd p e3 = 1 := by simp [phiStd, e3]
  rcases hsq e1 with h1 | h1 <;> rcases hsq e2 with h2 | h2 <;> rcases hsq e3 with h3 | h3
  · left; exact check_ext φ 1 (by simpa using h1) (by simpa using h2) (by simpa using h3)
  · right
    let α := cubeSwap (fun v => (v.2.2, v.2.1, v.1)) (fun v => (v.2.2, v.2.1, v.1))
      (by decide) (by decide) (by decide)
    refine ⟨α.symm, check_ext _ _ ?_ ?_ ?_⟩
    · change φ e3 = phiStd p e1; rw [h3, hstd1]
    · change φ e2 = phiStd p e2; rw [h2, hstd2]
    · change φ e1 = phiStd p e3; rw [h1, hstd3]
  · right
    let α := cubeSwap (fun v => (v.2.1, v.1, v.2.2)) (fun v => (v.2.1, v.1, v.2.2))
      (by decide) (by decide) (by decide)
    refine ⟨α.symm, check_ext _ _ ?_ ?_ ?_⟩
    · change φ e2 = phiStd p e1; rw [h2, hstd1]
    · change φ e1 = phiStd p e2; rw [h1, hstd2]
    · change φ e3 = phiStd p e3; rw [h3, hstd3]
  · right
    let α := cubeSwap (fun v => (v.2.1, v.1 + v.2.2, v.2.2)) (fun v => (v.2.1 + v.2.2, v.1, v.2.2))
      (by decide) (by decide) (by decide)
    refine ⟨α.symm, check_ext _ _ ?_ ?_ ?_⟩
    · change φ e2 = phiStd p e1; rw [h2, hstd1]
    · change φ e1 = phiStd p e2; rw [h1, hstd2]
    · have h23 : Multiplicative.ofAdd ((0 : ZMod 2), (1 : ZMod 2), (1 : ZMod 2)) = e2 * e3 :=
        Multiplicative.toAdd.injective (by decide)
      change φ (Multiplicative.ofAdd (0, 0 + 1, 1)) = phiStd p e3
      rw [zero_add, h23, map_mul, h2, h3, hstd3]; simp
  · right
    refine ⟨MulEquiv.refl _, check_ext _ _ ?_ ?_ ?_⟩ <;> simp [h1, h2, h3, hstd1, hstd2, hstd3]
  · right
    let α := cubeSwap (fun v => (v.1 + v.2.2, v.2.1, v.2.2)) (fun v => (v.1 + v.2.2, v.2.1, v.2.2))
      (by decide) (by decide) (by decide)
    refine ⟨α.symm, check_ext _ _ ?_ ?_ ?_⟩
    · change φ (Multiplicative.ofAdd (1 + 0, 0, 0)) = phiStd p e1; rw [add_zero]; exact h1.trans hstd1.symm
    · change φ (Multiplicative.ofAdd (0 + 0, 1, 0)) = phiStd p e2; rw [add_zero]; exact h2.trans hstd2.symm
    · have h13 : Multiplicative.ofAdd ((1 : ZMod 2), (0 : ZMod 2), (1 : ZMod 2)) = e1 * e3 :=
        Multiplicative.toAdd.injective (by decide)
      change φ (Multiplicative.ofAdd (0 + 1, 0, 1)) = phiStd p e3
      rw [zero_add, h13, map_mul, h1, h3, hstd3]; simp
  · right
    let α := cubeSwap (fun v => (v.1 + v.2.1, v.2.1, v.2.2)) (fun v => (v.1 + v.2.1, v.2.1, v.2.2))
      (by decide) (by decide) (by decide)
    refine ⟨α.symm, check_ext _ _ ?_ ?_ ?_⟩
    · change φ (Multiplicative.ofAdd (1 + 0, 0, 0)) = phiStd p e1; rw [add_zero]; exact h1.trans hstd1.symm
    · have h12 : Multiplicative.ofAdd ((1 : ZMod 2), (1 : ZMod 2), (0 : ZMod 2)) = e1 * e2 :=
        Multiplicative.toAdd.injective (by decide)
      change φ (Multiplicative.ofAdd (0 + 1, 1, 0)) = phiStd p e2
      rw [zero_add, h12, map_mul, h1, h2, hstd2]; simp
    · change φ (Multiplicative.ofAdd (0 + 0, 0, 1)) = phiStd p e3; rw [add_zero]; exact h3.trans hstd3.symm
  · right
    let α := cubeSwap (fun v => (v.1 + v.2.1 + v.2.2, v.2.1, v.2.2))
      (fun v => (v.1 + v.2.1 + v.2.2, v.2.1, v.2.2))
      (by decide) (by decide) (by decide)
    refine ⟨α.symm, check_ext _ _ ?_ ?_ ?_⟩
    · change φ (Multiplicative.ofAdd (1 + 0 + 0, 0, 0)) = phiStd p e1
      rw [add_zero, add_zero]; exact h1.trans hstd1.symm
    · have h12 : Multiplicative.ofAdd ((1 : ZMod 2), (1 : ZMod 2), (0 : ZMod 2)) = e1 * e2 :=
        Multiplicative.toAdd.injective (by decide)
      change φ (Multiplicative.ofAdd (0 + 1 + 0, 1, 0)) = phiStd p e2
      rw [zero_add, add_zero, h12, map_mul, h1, h2, hstd2]; simp
    · have h13 : Multiplicative.ofAdd ((1 : ZMod 2), (0 : ZMod 2), (1 : ZMod 2)) = e1 * e3 :=
        Multiplicative.toAdd.injective (by decide)
      change φ (Multiplicative.ofAdd (0 + 0 + 1, 0, 1)) = phiStd p e3
      rw [add_zero, zero_add, h13, map_mul, h1, h3, hstd3]; simp

private lemma g_40_le_22 : g 40 ≤ 22 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let P0 := Multiplicative (ZMod 8)
  let P1 := Multiplicative (ZMod 4 × ZMod 2)
  let P3 := DihGrp 4
  let P4 := Q8Grp
  let : Finite (P0 →* (ZMod 5)ˣ) :=
    Finite.of_injective (fun φ : P0 →* (ZMod 5)ˣ => (φ : P0 → (ZMod 5)ˣ)) DFunLike.coe_injective
  let : Finite (P1 →* (ZMod 5)ˣ) :=
    Finite.of_injective (fun φ : P1 →* (ZMod 5)ˣ => (φ : P1 → (ZMod 5)ˣ)) DFunLike.coe_injective
  let : Finite (P3 →* (ZMod 5)ˣ) :=
    Finite.of_injective (fun φ : P3 →* (ZMod 5)ˣ => (φ : P3 → (ZMod 5)ˣ)) DFunLike.coe_injective
  let : Finite (P4 →* (ZMod 5)ˣ) :=
    Finite.of_injective (fun φ : P4 →* (ZMod 5)ˣ => (φ : P4 → (ZMod 5)ˣ)) DFunLike.coe_injective
  let idx := (P0 →* (ZMod 5)ˣ) ⊕ (P1 →* (ZMod 5)ˣ) ⊕ Bool ⊕
      (P3 →* (ZMod 5)ˣ) ⊕ (P4 →* (ZMod 5)ˣ)
  let f : idx → FiniteGrp.{0}
    | .inl φ => FiniteGrp.of (SDP 5 P0 φ)
    | .inr (.inl φ) => FiniteGrp.of (SDP 5 P1 φ)
    | .inr (.inr (.inl false)) => FiniteGrp.of (SDP 5 P2Cube 1)
    | .inr (.inr (.inl true)) => FiniteGrp.of (SDP 5 P2Cube (phiStd 5))
    | .inr (.inr (.inr (.inl φ))) => FiniteGrp.of (SDP 5 P3 φ)
    | .inr (.inr (.inr (.inr φ))) => FiniteGrp.of (SDP 5 P4 φ)
  have hle : g 40 ≤ Nat.card idx := by
    refine g_le_of_surj f fun G hG => ?_
    have hn5 : Nat.card (Sylow 5 G) = 1 := by
      let S : Sylow 5 G := Classical.arbitrary _
      have hSc : Nat.card S = 5 := by
        rw [S.card_eq_multiplicity, hG, fac_40_5, pow_one]
      have hidx : S.index = 8 := by
        have hm := Subgroup.index_mul_card (S : Subgroup G)
        change S.index * Nat.card S = Nat.card G at hm
        rw [hSc, hG] at hm; omega
      have hdvd : Nat.card (Sylow 5 G) ∣ 8 := hidx ▸ S.card_dvd_index
      have hmod : Nat.card (Sylow 5 G) ≡ 1 [MOD 5] := _root_.card_sylow_modEq_one 5 G
      have hpos : 0 < Nat.card (Sylow 5 G) := Nat.card_pos
      have hle8 := Nat.le_of_dvd (by decide) hdvd
      interval_cases h : Nat.card (Sylow 5 G) <;>
        first | rfl | (exfalso; revert hdvd hmod; decide)
    obtain ⟨P, φ, hPcard, ⟨e⟩⟩ :=
      exists_sdp_of_unique_sylow (a := 3) (p := 5) ⟨2, rfl⟩ G (by simpa using hG) hn5
    rcases classify_order_8 P (by simpa using hPcard) with h | h | h | h | h
    · obtain ⟨ψ⟩ := h
      exact ⟨.inl (φ.comp ψ.symm.toMonoidHom), ⟨e.trans (sdpCongrRight φ ψ)⟩⟩
    · obtain ⟨ψ⟩ := h
      exact ⟨.inr (.inl (φ.comp ψ.symm.toMonoidHom)), ⟨e.trans (sdpCongrRight φ ψ)⟩⟩
    · obtain ⟨ψ⟩ := h
      let φ' := φ.comp ψ.symm.toMonoidHom
      rcases p2cube_hom_orbit φ' with htriv | ⟨α, hα⟩
      · have htrivE : SDP 5 P2Cube φ' ≃* SDP 5 P2Cube 1 := by rw [htriv]
        exact ⟨.inr (.inr (.inl false)),
          ⟨e.trans ((sdpCongrRight φ ψ).trans htrivE)⟩⟩
      · have hαE : SDP 5 P2Cube (φ'.comp α.symm.toMonoidHom) ≃* SDP 5 P2Cube (phiStd 5) := by rw [hα]
        exact ⟨.inr (.inr (.inl true)),
          ⟨e.trans ((sdpCongrRight φ ψ).trans ((sdpCongrRight φ' α).trans hαE))⟩⟩
    · obtain ⟨ψ⟩ := h
      exact ⟨.inr (.inr (.inr (.inl (φ.comp ψ.symm.toMonoidHom)))), ⟨e.trans (sdpCongrRight φ ψ)⟩⟩
    · obtain ⟨ψ⟩ := h
      exact ⟨.inr (.inr (.inr (.inr (φ.comp ψ.symm.toMonoidHom)))), ⟨e.trans (sdpCongrRight φ ψ)⟩⟩
  have h1 : Nat.card (P1 →* (ZMod 5)ˣ) ≤ 8 :=
    card_hom_zmod_units_le 5 3 P1 (by
      rw [Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_zmod, Nat.card_zmod]; decide)
  calc g 40 ≤ Nat.card idx := hle
    _ = Nat.card (P0 →* (ZMod 5)ˣ) + (Nat.card (P1 →* (ZMod 5)ˣ) +
          (2 + (Nat.card (P3 →* (ZMod 5)ˣ) + Nat.card (P4 →* (ZMod 5)ˣ)))) := by
          simp [idx, Nat.card_sum]
    _ ≤ 4 + (8 + (2 + (4 + 4))) :=
          Nat.add_le_add (card_hom_c8_le_of_roots hr5_le)
            (Nat.add_le_add h1 (Nat.add_le_add le_rfl
              (Nat.add_le_add (card_hom_dih4_le 5) (card_hom_q8_le 5))))

private lemma card_mulAut_p2cube : Nat.card (MulAut P2Cube) = 168 := by
  let e1 : V3 := (1, 0, 0)
  let e2 : V3 := (0, 1, 0)
  let e3 : V3 := (0, 0, 1)
  let Good (t : V3 × V3 × V3) : Prop :=
    t.1 ≠ 0 ∧ t.2.1 ≠ 0 ∧ t.2.1 ≠ t.1 ∧
    t.2.2 ≠ 0 ∧ t.2.2 ≠ t.1 ∧ t.2.2 ≠ t.2.1 ∧ t.2.2 ≠ t.1 + t.2.1
  let linMap (t : V3 × V3 × V3) (x : V3) : V3 :=
    (if x.1 = 0 then 0 else t.1) + (if x.2.1 = 0 then 0 else t.2.1) +
    (if x.2.2 = 0 then 0 else t.2.2)
  have hlin_add (t : V3 × V3 × V3) (x y : V3) :
      linMap t (x + y) = linMap t x + linMap t y := by
    have hbit : ∀ (a b : ZMod 2) (v : V3),
        (if a + b = 0 then (0 : V3) else v) = (if a = 0 then 0 else v) + (if b = 0 then 0 else v) := by
      intro a b v
      rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl
      · simp
      · simp [show (1 : ZMod 2) ≠ 0 by decide]
      · simp [show (1 : ZMod 2) ≠ 0 by decide]
      · simp [show (1 : ZMod 2) + 1 = 0 by decide, show (1 : ZMod 2) ≠ 0 by decide, v3_add_self v]
    simp only [linMap, Prod.fst_add, Prod.snd_add, hbit]
    abel
  have hlin_inj (t : V3 × V3 × V3) (ht : Good t) : Function.Injective (linMap t) := by
    intro x y hxy
    have hsub : linMap t (x + y) = 0 := by rw [hlin_add, hxy, v3_add_self]
    have hzero : ∀ z : V3, linMap t z = 0 → z = 0 := by
      rintro ⟨a, b, c⟩ hz
      have hsum_ne : ∀ u v : V3, u ≠ v → u + v ≠ 0 := by
        intro u v huv h0
        apply huv
        calc u = u + 0 := (add_zero u).symm
          _ = u + (u + v) := by rw [h0]
          _ = (u + u) + v := (add_assoc u u v).symm
          _ = v := by rw [v3_add_self, zero_add]
      rcases ht with ⟨h1, h2, h21, h3, h31, h32, h312⟩
      rcases zmod2_cases a with rfl | rfl <;>
      rcases zmod2_cases b with rfl | rfl <;>
      rcases zmod2_cases c with rfl | rfl <;>
        simp [linMap, show (1 : ZMod 2) ≠ 0 by decide] at hz
      · rfl
      · exact absurd hz h3
      · exact absurd hz h2
      · exact absurd hz (hsum_ne _ _ h32.symm)
      · exact absurd hz h1
      · exact absurd hz (hsum_ne _ _ h31.symm)
      · exact absurd hz (hsum_ne _ _ h21.symm)
      · exact absurd hz (hsum_ne _ _ h312.symm)
    have hxy0 := hzero (x + y) hsub
    calc x = x + 0 := (add_zero x).symm
      _ = x + (y + y) := by rw [v3_add_self]
      _ = (x + y) + y := (add_assoc x y y).symm
      _ = y := by rw [hxy0, zero_add]
  let toTriple (α : MulAut P2Cube) : {t : V3 × V3 × V3 // Good t} :=
    ⟨(Multiplicative.toAdd (α (Multiplicative.ofAdd e1)),
      Multiplicative.toAdd (α (Multiplicative.ofAdd e2)),
      Multiplicative.toAdd (α (Multiplicative.ofAdd e3))), by
      have hinj : Function.Injective (fun v : V3 => Multiplicative.toAdd (α (Multiplicative.ofAdd v))) :=
        fun u w h => Multiplicative.ofAdd.injective (α.injective (Multiplicative.toAdd.injective h))
      have h0 : Multiplicative.toAdd (α (Multiplicative.ofAdd 0)) = 0 := by
        change Multiplicative.toAdd (α 1) = 0; simp
      have hadd : ∀ u w : V3, Multiplicative.toAdd (α (Multiplicative.ofAdd (u + w))) =
          Multiplicative.toAdd (α (Multiplicative.ofAdd u)) +
          Multiplicative.toAdd (α (Multiplicative.ofAdd w)) := by
        intro u w; simp [ofAdd_add, map_mul, toAdd_mul]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro h; exact absurd (hinj (h.trans h0.symm)) (by decide)
      · intro h; exact absurd (hinj (h.trans h0.symm)) (by decide)
      · intro h; exact absurd (hinj h) (by decide)
      · intro h; exact absurd (hinj (h.trans h0.symm)) (by decide)
      · intro h; exact absurd (hinj h) (by decide)
      · intro h; exact absurd (hinj h) (by decide)
      · intro h; rw [← hadd e1 e2] at h; exact absurd (hinj h) (by decide)⟩
  let fromTriple (t : {t : V3 × V3 × V3 // Good t}) : MulAut P2Cube :=
    let mh : P2Cube →* P2Cube :=
      { toFun := fun x => Multiplicative.ofAdd (linMap t.1 (Multiplicative.toAdd x))
        map_one' := by change Multiplicative.ofAdd (linMap t.1 0) = 1; simp [linMap]
        map_mul' := fun x y => by simp [toAdd_mul, hlin_add, ofAdd_add] }
    have hbij : Function.Bijective mh :=
      (Fintype.bijective_iff_injective_and_card mh).mpr
        ⟨fun x y h => Multiplicative.toAdd.injective
           (hlin_inj t.1 t.2 (Multiplicative.ofAdd.injective h)), rfl⟩
    MulEquiv.ofBijective mh hbij
  have heq : Function.Bijective toTriple := by
    refine ⟨?_, ?_⟩
    · intro α β h
      have h1 : α (Multiplicative.ofAdd e1) = β (Multiplicative.ofAdd e1) :=
        Multiplicative.toAdd.injective (congrArg (fun s => s.1.1) h)
      have h2 : α (Multiplicative.ofAdd e2) = β (Multiplicative.ofAdd e2) :=
        Multiplicative.toAdd.injective (congrArg (fun s => s.1.2.1) h)
      have h3 : α (Multiplicative.ofAdd e3) = β (Multiplicative.ofAdd e3) :=
        Multiplicative.toAdd.injective (congrArg (fun s => s.1.2.2) h)
      apply MulEquiv.ext; intro x
      have hd := p2cube_decomp x
      dsimp only at hd
      rw [hd, map_mul, map_mul, map_mul, map_mul]
      rcases Multiplicative.toAdd x with ⟨a, b, c⟩
      rcases zmod2_cases a with rfl | rfl <;>
      rcases zmod2_cases b with rfl | rfl <;>
      rcases zmod2_cases c with rfl | rfl <;>
        simp [show (1 : ZMod 2) ≠ 0 by decide, h1, h2, h3, e1, e2, e3]
    · intro t
      refine ⟨fromTriple t, Subtype.ext ?_⟩
      apply Prod.ext
      · simp [toTriple, fromTriple, linMap, e1, show (1 : ZMod 2) ≠ 0 by decide]
      · apply Prod.ext
        · simp [toTriple, fromTriple, linMap, e2, show (1 : ZMod 2) ≠ 0 by decide]
        · simp [toTriple, fromTriple, linMap, e3, show (1 : ZMod 2) ≠ 0 by decide]
  rw [Nat.card_congr (Equiv.ofBijective toTriple heq)]
  let S1 : Finset V3 := Finset.univ.filter fun v1 => v1 ≠ 0
  let S2 (v1 : V3) : Finset V3 := Finset.univ.filter fun v2 => v2 ≠ 0 ∧ v2 ≠ v1
  let S3 (v1 v2 : V3) : Finset V3 :=
    Finset.univ.filter fun v3 => v3 ≠ 0 ∧ v3 ≠ v1 ∧ v3 ≠ v2 ∧ v3 ≠ v1 + v2
  have hsum : (∑ v1 ∈ S1, ∑ v2 ∈ S2 v1, (S3 v1 v2).card) = 168 := by
    calc ∑ v1 ∈ S1, ∑ v2 ∈ S2 v1, (S3 v1 v2).card
        = ∑ v1 ∈ S1, ∑ _v2 ∈ S2 v1, 4 :=
            Finset.sum_congr rfl fun v1 hv1 => Finset.sum_congr rfl fun v2 hv2 => by
              have h1 : v1 ≠ 0 := (Finset.mem_filter.mp hv1).2
              have h2 := (Finset.mem_filter.mp hv2).2
              exact card_s3_v3 v1 v2 h1 h2.1 h2.2
      _ = ∑ v1 ∈ S1, (S2 v1).card * 4 := by simp
      _ = ∑ _v1 ∈ S1, 6 * 4 := Finset.sum_congr rfl fun v1 hv1 => by
            rw [card_s2_v3 v1 (Finset.mem_filter.mp hv1).2]
      _ = 168 := by simp [S1, card_s1_v3]
  let sig := (v1 : S1) × (v2 : S2 v1.1) × S3 v1.1 v2.1
  let esig : {t : V3 × V3 × V3 // Good t} ≃ sig :=
    { toFun := fun ⟨⟨v1, v2, v3⟩, ht⟩ =>
        ⟨⟨v1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht.1⟩⟩,
         ⟨v2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht.2.1, ht.2.2.1⟩⟩,
         ⟨v3, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht.2.2.2⟩⟩⟩
      invFun := fun ⟨⟨v1, h1⟩, ⟨v2, h2⟩, ⟨v3, h3⟩⟩ =>
        ⟨⟨v1, v2, v3⟩, by
          simp only [S1, S2, S3, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2 h3
          exact ⟨h1, h2.1, h2.2, h3⟩⟩
      left_inv := fun ⟨⟨_, _, _⟩, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩⟩ => rfl }
  rw [Nat.card_congr esig, Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp only [Fintype.card_sigma, Fintype.card_coe]
  rw [Finset.sum_coe_sort S1 (fun v1 => ∑ v2 : S2 v1, (S3 v1 v2.1).card)]
  trans (∑ v1 ∈ S1, ∑ v2 ∈ S2 v1, (S3 v1 v2).card)
  · exact Finset.sum_congr rfl fun v1 _ => Finset.sum_coe_sort (S2 v1) (fun v2 => (S3 v1 v2).card)
  · exact hsum

private lemma card_hom_c4xc2_zmod7 :
    Nat.card (Multiplicative (ZMod 4 × ZMod 2) →* (ZMod 7)ˣ) ≤ 4 := by
  let U := {u : (ZMod 7)ˣ // u ^ 2 = 1}
  have hsq : ∀ u : (ZMod 7)ˣ, u ^ 4 = 1 → u ^ 2 = 1 := by decide
  let ev : (Multiplicative (ZMod 4 × ZMod 2) →* (ZMod 7)ˣ) → U × U := fun φ =>
    (⟨φ (Multiplicative.ofAdd (1, 0)), hsq _ (by
        rw [← map_pow, show (Multiplicative.ofAdd ((1 : ZMod 4), (0 : ZMod 2))) ^ 4 = 1 from
          Multiplicative.toAdd.injective (by decide), map_one])⟩,
     ⟨φ (Multiplicative.ofAdd (0, 1)), by
        rw [← map_pow, show (Multiplicative.ofAdd ((0 : ZMod 4), (1 : ZMod 2))) ^ 2 = 1 from
          Multiplicative.toAdd.injective (by decide), map_one]⟩)
  have hinj : Function.Injective ev := by
    intro φ₁ φ₂ h
    have h1 : φ₁ (Multiplicative.ofAdd (1, 0)) = φ₂ (Multiplicative.ofAdd (1, 0)) :=
      congrArg (fun p => p.1.1) h
    have h2 : φ₁ (Multiplicative.ofAdd (0, 1)) = φ₂ (Multiplicative.ofAdd (0, 1)) :=
      congrArg (fun p => p.2.1) h
    apply DFunLike.ext; intro x
    rcases hx : Multiplicative.toAdd x with ⟨a, b⟩
    have hxeq : x = Multiplicative.ofAdd ((1 : ZMod 4), (0 : ZMod 2)) ^ a.val *
        Multiplicative.ofAdd ((0 : ZMod 4), (1 : ZMod 2)) ^ b.val := by
      apply Multiplicative.toAdd.injective; rw [hx]
      rcases zmod4_cases a with rfl | rfl | rfl | rfl <;>
      rcases zmod2_cases b with rfl | rfl <;> decide
    rw [hxeq, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow, h1, h2]
  calc Nat.card _ ≤ Nat.card (U × U) := Nat.card_le_card_of_injective ev hinj
    _ = Fintype.card U * Fintype.card U := by rw [Nat.card_prod, Nat.card_eq_fintype_card]
    _ = 4 := by decide

private def semiEquivProd {N H : Type*} [Group N] [Group H] {φ : H →* MulAut N} :
    N ⋊[φ] H ≃ N × H where
  toFun x := (x.left, x.right)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private lemma g_56_le_19 : g 56 ≤ 19 := by
  classical
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let hasInj : Prop := ∃ φ : Multiplicative (ZMod 7) →* MulAut P2Cube, Function.Injective φ
  let φ₀ : Multiplicative (ZMod 7) →* MulAut P2Cube :=
    if h : hasInj then h.choose else 1
  let : Finite (P2Cube ⋊[φ₀] Multiplicative (ZMod 7)) :=
    Finite.of_equiv _ semiEquivProd.symm
  let P0 := Multiplicative (ZMod 8)
  let P1 := Multiplicative (ZMod 4 × ZMod 2)
  let P3 := DihGrp 4
  let P4 := Q8Grp
  let : Finite (P0 →* (ZMod 7)ˣ) :=
    Finite.of_injective (fun φ : P0 →* (ZMod 7)ˣ => (φ : P0 → (ZMod 7)ˣ)) DFunLike.coe_injective
  let : Finite (P1 →* (ZMod 7)ˣ) :=
    Finite.of_injective (fun φ : P1 →* (ZMod 7)ˣ => (φ : P1 → (ZMod 7)ˣ)) DFunLike.coe_injective
  let : Finite (P3 →* (ZMod 7)ˣ) :=
    Finite.of_injective (fun φ : P3 →* (ZMod 7)ˣ => (φ : P3 → (ZMod 7)ˣ)) DFunLike.coe_injective
  let : Finite (P4 →* (ZMod 7)ˣ) :=
    Finite.of_injective (fun φ : P4 →* (ZMod 7)ˣ => (φ : P4 → (ZMod 7)ˣ)) DFunLike.coe_injective
  let idx := (P0 →* (ZMod 7)ˣ) ⊕ (P1 →* (ZMod 7)ˣ) ⊕ Bool ⊕
      (P3 →* (ZMod 7)ˣ) ⊕ (P4 →* (ZMod 7)ˣ) ⊕ Unit
  let f : idx → FiniteGrp.{0}
    | .inl φ => FiniteGrp.of (SDP 7 P0 φ)
    | .inr (.inl φ) => FiniteGrp.of (SDP 7 P1 φ)
    | .inr (.inr (.inl false)) => FiniteGrp.of (SDP 7 P2Cube 1)
    | .inr (.inr (.inl true)) => FiniteGrp.of (SDP 7 P2Cube (phiStd 7))
    | .inr (.inr (.inr (.inl φ))) => FiniteGrp.of (SDP 7 P3 φ)
    | .inr (.inr (.inr (.inr (.inl φ)))) => FiniteGrp.of (SDP 7 P4 φ)
    | .inr (.inr (.inr (.inr (.inr ())))) => FiniteGrp.of (P2Cube ⋊[φ₀] Multiplicative (ZMod 7))
  have hle : g 56 ≤ Nat.card idx := by
    refine g_le_of_surj f fun G hG => ?_
    have hn7_cases : Nat.card (Sylow 7 G) = 1 ∨ Nat.card (Sylow 7 G) = 8 := by
      let S : Sylow 7 G := Classical.arbitrary _
      have hSc : Nat.card S = 7 := by rw [S.card_eq_multiplicity, hG, fac_56_7, pow_one]
      have hidx : S.index = 8 := by
        have hm := Subgroup.index_mul_card (S : Subgroup G)
        change S.index * Nat.card S = Nat.card G at hm
        rw [hSc, hG] at hm; omega
      have hdvd : Nat.card (Sylow 7 G) ∣ 8 := hidx ▸ S.card_dvd_index
      have hmod : Nat.card (Sylow 7 G) ≡ 1 [MOD 7] := _root_.card_sylow_modEq_one 7 G
      have hpos : 0 < Nat.card (Sylow 7 G) := Nat.card_pos
      have hle8 := Nat.le_of_dvd (by decide) hdvd
      interval_cases h : Nat.card (Sylow 7 G) <;>
        first | exact Or.inl rfl | exact Or.inr rfl | (exfalso; revert hdvd hmod; decide)
    rcases hn7_cases with hn1 | hn8
    · obtain ⟨P, φ, hPcard, ⟨e⟩⟩ :=
        exists_sdp_of_unique_sylow (a := 3) (p := 7) ⟨3, rfl⟩ G (by simpa using hG) hn1
      rcases classify_order_8 P (by simpa using hPcard) with h | h | h | h | h
      · obtain ⟨ψ⟩ := h
        exact ⟨.inl (φ.comp ψ.symm.toMonoidHom), ⟨e.trans (sdpCongrRight φ ψ)⟩⟩
      · obtain ⟨ψ⟩ := h
        exact ⟨.inr (.inl (φ.comp ψ.symm.toMonoidHom)), ⟨e.trans (sdpCongrRight φ ψ)⟩⟩
      · obtain ⟨ψ⟩ := h
        let φ' := φ.comp ψ.symm.toMonoidHom
        rcases p2cube_hom_orbit φ' with htriv | ⟨α, hα⟩
        · have htrivE : SDP 7 P2Cube φ' ≃* SDP 7 P2Cube 1 := by rw [htriv]
          exact ⟨.inr (.inr (.inl false)),
            ⟨e.trans ((sdpCongrRight φ ψ).trans htrivE)⟩⟩
        · have hαE : SDP 7 P2Cube (φ'.comp α.symm.toMonoidHom) ≃* SDP 7 P2Cube (phiStd 7) := by rw [hα]
          exact ⟨.inr (.inr (.inl true)),
            ⟨e.trans ((sdpCongrRight φ ψ).trans ((sdpCongrRight φ' α).trans hαE))⟩⟩
      · obtain ⟨ψ⟩ := h
        exact ⟨.inr (.inr (.inr (.inl (φ.comp ψ.symm.toMonoidHom)))), ⟨e.trans (sdpCongrRight φ ψ)⟩⟩
      · obtain ⟨ψ⟩ := h
        exact ⟨.inr (.inr (.inr (.inr (.inl (φ.comp ψ.symm.toMonoidHom))))),
          ⟨e.trans (sdpCongrRight φ ψ)⟩⟩
    · refine ⟨.inr (.inr (.inr (.inr (.inr ())))), ?_⟩
      let : Fintype G := Fintype.ofFinite G
      let : Fintype (Sylow 7 G) := Fintype.ofFinite _
      have hGf : Fintype.card G = 56 := by rw [← Nat.card_eq_fintype_card, hG]
      have hScard (S : Sylow 7 G) : Nat.card S.1 = 7 := by
        change Nat.card S = 7; rw [S.card_eq_multiplicity, hG, fac_56_7, pow_one]
      have hP2card (P : Sylow 2 G) : Nat.card P.1 = 8 := by
        change Nat.card P = 8; rw [P.card_eq_multiplicity, hG, fac_56_2]; decide
      let ord7 : Finset G := Finset.univ.filter fun x : G => orderOf x = 7
      have hord7_ge : 48 ≤ ord7.card := by
        let pair (S : Sylow 7 G) : Finset G := Finset.univ.filter fun x : G => x ∈ S.1 ∧ x ≠ 1
        have hpc (S : Sylow 7 G) : (pair S).card = 6 := by
          have hall : (Finset.univ.filter fun x : G => x ∈ S.1).card = 7 := by
            rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]; exact hScard S
          have h1mem : (1 : G) ∈ Finset.univ.filter (fun x : G => x ∈ S.1) := by
            simp [S.1.one_mem]
          have heq : pair S = (Finset.univ.filter fun x : G => x ∈ S.1).erase 1 := by
            ext x; simp [pair, and_comm]
          rw [heq, Finset.card_erase_of_mem h1mem, hall]
        have hmem_ord7 (S : Sylow 7 G) {x : G} (hx : x ∈ S.1) (hx1 : x ≠ 1) : orderOf x = 7 := by
          have hd := orderOf_dvd_natCard (⟨x, hx⟩ : S.1)
          rw [← Subgroup.orderOf_coe ⟨x, hx⟩, hScard S] at hd
          exact (((by decide : Nat.Prime 7).dvd_iff_eq (fun h => hx1 (orderOf_eq_one_iff.mp h))).mp hd).symm
        have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Sylow 7 G)) pair := by
          intro S1 _ S2 _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          simp only [pair, Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
          apply hne
          have hxo : orderOf x = 7 := hmem_ord7 S1 hx1.1 hx1.2
          have hzp1 : Subgroup.zpowers x = S1.1 :=
            Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hx1.1)
              (by rw [Nat.card_zpowers, hxo, hScard S1])
          have hzp2 : Subgroup.zpowers x = S2.1 :=
            Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hx2.1)
              (by rw [Nat.card_zpowers, hxo, hScard S2])
          exact Sylow.ext (hzp1.symm.trans hzp2)
        have hsub : Finset.univ.biUnion pair ⊆ ord7 := by
          intro x hx
          obtain ⟨S, _, hxS⟩ := Finset.mem_biUnion.mp hx
          simp only [pair, Finset.mem_filter, Finset.mem_univ, true_and] at hxS
          simp only [ord7, Finset.mem_filter, Finset.mem_univ, true_and]
          exact hmem_ord7 S hxS.1 hxS.2
        calc 48 = 8 * 6 := by decide
          _ = Fintype.card (Sylow 7 G) * 6 := by rw [← Nat.card_eq_fintype_card, hn8]
          _ = ∑ S : Sylow 7 G, (pair S).card := by simp [hpc]
          _ = (Finset.univ.biUnion pair).card := (Finset.card_biUnion hdisj).symm
          _ ≤ ord7.card := Finset.card_le_card hsub
      have hP2_sub (P : Sylow 2 G) : ∀ x : G, x ∈ P.1 → orderOf x ≠ 7 := by
        intro x hx h7
        have hd := orderOf_dvd_natCard (⟨x, hx⟩ : P.1)
        rw [← Subgroup.orderOf_coe ⟨x, hx⟩, h7, hP2card P] at hd
        exact absurd hd (by decide)
      have hP2_eq_compl (P : Sylow 2 G) : ∀ x : G, x ∈ P.1 ↔ orderOf x ≠ 7 := by
        let Pf : Finset G := Finset.univ.filter fun x : G => x ∈ P.1
        have hPc : Pf.card = 8 := by
          rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]; exact hP2card P
        have hsub : Pf ⊆ Finset.univ \ ord7 := by
          intro x hx
          simp only [Pf, Finset.mem_filter, Finset.mem_univ, true_and] at hx
          simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, ord7, Finset.mem_filter]
          exact hP2_sub P x hx
        have hcs : (Finset.univ \ ord7).card ≤ 8 := by
          have ha := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ ord7)
          rw [Finset.card_univ, hGf] at ha; omega
        have heq : Pf = Finset.univ \ ord7 := Finset.eq_of_subset_of_card_le hsub (by omega)
        intro x
        have hx := Finset.ext_iff.mp heq x
        simpa [Pf, ord7] using hx
      let P : Sylow 2 G := Classical.arbitrary _
      have hPcard : Nat.card P.1 = 8 := hP2card P
      have hPN : P.1.Normal := by
        constructor
        intro x hx g
        rw [hP2_eq_compl P, show g * x * g⁻¹ = MulAut.conj g x from rfl, MulEquiv.orderOf_eq]
        exact (hP2_eq_compl P x).mp hx
      let Q : Sylow 7 G := Classical.arbitrary _
      have hQcard : Nat.card Q.1 = 7 := hScard Q
      have eQ : Multiplicative (ZMod 7) ≃* Q.1 :=
        (show Multiplicative (ZMod 7) ≃* Multiplicative (ZMod (Nat.card Q.1)) by rw [hQcard]).trans
          (zmodCyclicMulEquiv (isCyclic_of_prime_card hQcard))
      let conjQ : Multiplicative (ZMod 7) →* MulAut P.1 :=
        { toFun := fun q =>
            { toFun := fun x => ⟨(eQ q).1 * x.1 * (eQ q).1⁻¹, hPN.conj_mem x.1 x.2 (eQ q).1⟩
              invFun := fun x => ⟨(eQ q).1⁻¹ * x.1 * (eQ q).1, by
                simpa [inv_inv] using hPN.conj_mem x.1 x.2 (eQ q).1⁻¹⟩
              left_inv := fun x => Subtype.ext (by group)
              right_inv := fun x => Subtype.ext (by group)
              map_mul' := fun x y => Subtype.ext (by simp [mul_assoc]) }
          map_one' := by apply MulEquiv.ext; intro x; apply Subtype.ext; simp
          map_mul' := fun a b => by apply MulEquiv.ext; intro x; apply Subtype.ext; simp [mul_assoc] }
      have hdisj_PQ : ∀ (x : P.1) (y : Q.1), x.1 * y.1 = 1 → x = 1 ∧ y = 1 := by
        intro x y hxy
        have hx : x.1 = y.1⁻¹ := eq_inv_of_mul_eq_one_left hxy
        have ho1 : orderOf x.1 ∣ 8 := by
          rw [Subgroup.orderOf_coe x, ← hPcard]; exact orderOf_dvd_natCard x
        have ho2 : orderOf x.1 ∣ 7 := by
          rw [hx, orderOf_inv, Subgroup.orderOf_coe y]
          exact (orderOf_dvd_natCard y).trans hQcard.dvd
        have hx1 : x.1 = 1 := orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes (by decide) ho1 ho2)
        have hy1 : y.1 = 1 := by rwa [hx1, one_mul] at hxy
        exact ⟨Subtype.ext hx1, Subtype.ext hy1⟩
      have hconj_ne1 : conjQ ≠ 1 := by
        intro h1
        have hcomm : ∀ (x : P.1) (y : Q.1), y.1 * x.1 = x.1 * y.1 := by
          intro x y
          have := congrArg (fun f => (f (eQ.symm y) x).1) h1
          simp only [conjQ, MonoidHom.coe_mk, OneHom.coe_mk, MulEquiv.coe_mk, Equiv.coe_fn_mk,
            eQ.apply_symm_apply, MonoidHom.one_apply, MulAut.one_apply] at this
          calc y.1 * x.1 = (y.1 * x.1 * y.1⁻¹) * y.1 := by group
            _ = x.1 * y.1 := by rw [this]
        have hsurj : ∀ g : G, ∃ (x : P.1) (y : Q.1), g = x.1 * y.1 := by
          let m : P.1 × Q.1 → G := fun z => z.1.1 * z.2.1
          have minj : Function.Injective m := by
            rintro ⟨x1, y1⟩ ⟨x2, y2⟩ heq
            have h12 : (x2⁻¹ * x1).1 * (y1 * y2⁻¹).1 = 1 := by
              change x2.1⁻¹ * x1.1 * (y1.1 * y2.1⁻¹) = 1
              have heq' : x1.1 * y1.1 = x2.1 * y2.1 := heq
              calc x2.1⁻¹ * x1.1 * (y1.1 * y2.1⁻¹) = x2.1⁻¹ * (x1.1 * y1.1) * y2.1⁻¹ := by group
                _ = x2.1⁻¹ * (x2.1 * y2.1) * y2.1⁻¹ := by rw [heq']
                _ = 1 := by group
            obtain ⟨hx, hy⟩ := hdisj_PQ _ _ h12
            exact Prod.ext (inv_mul_eq_one.mp hx).symm (mul_inv_eq_one.mp hy)
          have := (Fintype.bijective_iff_injective_and_card m).mpr
            ⟨minj, by rw [Fintype.card_prod, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
              hPcard, hQcard, hGf]⟩ |>.2
          intro g; obtain ⟨⟨x, y⟩, hxy⟩ := this g; exact ⟨x, y, hxy.symm⟩
        have hQN : Q.1.Normal := by
          constructor
          intro y hy g
          obtain ⟨xp, yq, rfl⟩ := hsurj g
          rw [mul_inv_rev, show xp.1 * yq.1 * y * (yq.1⁻¹ * xp.1⁻¹) =
            xp.1 * (yq.1 * y * yq.1⁻¹) * xp.1⁻¹ by group]
          have hmem : yq.1 * y * yq.1⁻¹ ∈ Q.1 := Q.1.mul_mem (Q.1.mul_mem yq.2 hy) (Q.1.inv_mem yq.2)
          have := hcomm xp ⟨_, hmem⟩
          rwa [show xp.1 * (yq.1 * y * yq.1⁻¹) * xp.1⁻¹ = yq.1 * y * yq.1⁻¹ by
            calc _ = (yq.1 * y * yq.1⁻¹ * xp.1) * xp.1⁻¹ := by rw [← this]
              _ = _ := by group]
        have : Subsingleton (Sylow 7 G) := ⟨fun A B => by
          have hfix : ∀ K : Sylow 7 G, K = Q := fun K => by
            obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G Q K
            rw [← hg]; apply Sylow.ext; ext x
            constructor
            · rintro ⟨y, hy, rfl⟩; exact hQN.conj_mem y hy g
            · intro hx
              refine ⟨g⁻¹ * x * g, ?_, ?_⟩
              · change g⁻¹ * x * g ∈ Q.1
                have h := hQN.conj_mem x hx g⁻¹
                rwa [inv_inv] at h
              · change g * (g⁻¹ * x * g) * g⁻¹ = x
                group
          exact (hfix A).trans (hfix B).symm⟩
        have h1card : Nat.card (Sylow 7 G) = 1 := Nat.card_unique
        omega
      have hconj_inj : Function.Injective conjQ := by
        rw [← MonoidHom.ker_eq_bot_iff]
        have hd : Nat.card conjQ.ker ∣ 7 := by
          have := Subgroup.card_subgroup_dvd_card conjQ.ker
          simpa [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod] using this
        rcases (by decide : Nat.Prime 7).eq_one_or_self_of_dvd _ hd with h1 | h7
        · exact Subgroup.eq_bot_of_card_eq _ h1
        · exfalso; apply hconj_ne1
          have htop : conjQ.ker = ⊤ := Subgroup.eq_top_of_card_eq _ (by
            simpa [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod] using h7)
          apply DFunLike.ext; intro q
          exact MonoidHom.mem_ker.mp (htop ▸ Subgroup.mem_top q)
      let y0 : Multiplicative (ZMod 7) := Multiplicative.ofAdd 1
      let α0 : MulAut P.1 := conjQ y0
      have hα0_ne1 : α0 ≠ 1 := fun h => by
        have := hconj_inj (h.trans (map_one conjQ).symm)
        exact zmod7_one_ne_zero (congrArg Multiplicative.toAdd this)
      have hα0_ord : orderOf α0 = 7 := by
        have h7 : α0 ^ 7 = 1 := by
          rw [← map_pow, show y0 ^ 7 = 1 from zmod7_pow7, map_one]
        exact (((by decide : Nat.Prime 7).dvd_iff_eq (fun h => hα0_ne1 (orderOf_eq_one_iff.mp h))).mp
          (orderOf_dvd_of_pow_eq_one h7)).symm
      have orb_inj {w : P.1} (hw : α0 w ≠ w) : Function.Injective (fun i : Fin 7 => (α0 ^ i.val) w) := by
        intro i j hij
        by_contra hne
        have hlt_or : i.val < j.val ∨ j.val < i.val := lt_or_gt_of_ne (fun h => hne (Fin.ext h))
        have aux : ∀ a b : Fin 7, a.val < b.val → (α0 ^ a.val) w = (α0 ^ b.val) w → False := by
          intro a b hab heq
          let d := b.val - a.val
          have hfix_d : (α0 ^ d) w = w := by
            have h := congrArg (fun u => (α0 ^ a.val)⁻¹ u) heq.symm
            rw [show (α0 ^ b.val) w = (α0 ^ a.val) ((α0 ^ d) w) by
              rw [← MulAut.mul_apply, ← pow_add, show a.val + d = b.val by omega]] at h
            simpa using h
          obtain ⟨m, hm⟩ := inv_mod7 d (by omega) (by omega)
          have hpow_fix : ∀ n : ℕ, (α0 ^ (d * n)) w = w := by
            intro n; induction n with
            | zero => simp
            | succ n ih => rw [Nat.mul_succ, pow_add, MulAut.mul_apply, hfix_d, ih]
          have h1 := hpow_fix m
          rw [← pow_mod_orderOf, hα0_ord, hm, pow_one] at h1
          exact hw h1
        rcases hlt_or with h | h
        · exact aux i j h hij
        · exact aux j i h hij.symm
      let : Fintype P.1 := Fintype.ofFinite _
      have hP1f : Fintype.card P.1 = 8 := by rw [← Nat.card_eq_fintype_card, hPcard]
      have orb_eq {w : P.1} (hw : α0 w ≠ w) :
          Finset.univ.image (fun i : Fin 7 => (α0 ^ i.val) w) = Finset.univ.erase 1 :=
        Finset.eq_of_subset_of_card_le
          (fun u hu => by
            obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
            refine Finset.mem_erase.mpr ⟨fun h => hw ?_, Finset.mem_univ _⟩
            have hw1 : w = 1 := (α0 ^ i.val).injective (h.trans (map_one _).symm)
            rw [hw1, map_one])
          (by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hP1f,
                  Finset.card_image_of_injective _ (orb_inj hw), Finset.card_fin])
      have hno_fix : ∀ x : P.1, x ≠ 1 → α0 x ≠ x := by
        have hz_ex : ∃ z : P.1, α0 z ≠ z := by
          by_contra! hall; exact hα0_ne1 (MulEquiv.ext hall)
        obtain ⟨z, hz⟩ := hz_ex
        intro x hx hfx
        have hxorb := (orb_eq hz).symm ▸ Finset.mem_erase.mpr ⟨hx, Finset.mem_univ _⟩
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hxorb
        apply hz
        apply (α0 ^ i.val).injective
        rw [← MulAut.mul_apply, ← pow_succ, pow_succ', MulAut.mul_apply, hfx]
      obtain ⟨x0, hx0⟩ := exists_prime_orderOf_dvd_card' (G := P.1) 2 (by rw [hPcard]; decide)
      have hx0_ne1 : x0 ≠ 1 := fun h => by rw [h, orderOf_one] at hx0; omega
      have hx0_sq : x0 * x0 = 1 :=
        calc x0 * x0 = x0 ^ 2 := (sq x0).symm
          _ = x0 ^ orderOf x0 := congrArg (x0 ^ ·) hx0.symm
          _ = 1 := pow_orderOf_eq_one x0
      have hP_exp2 : ∀ x : P.1, x * x = 1 := by
        intro x
        by_cases hx : x = 1
        · simp [hx]
        · have hxorb := (orb_eq (hno_fix x0 hx0_ne1)).symm ▸ Finset.mem_erase.mpr ⟨hx, Finset.mem_univ _⟩
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hxorb
          rw [← map_mul, hx0_sq, map_one]
      have hP_iso : Nonempty (P.1 ≃* P2Cube) := by
        rcases classify_order_8 P.1 hPcard with h | h | h | h | h
        · obtain ⟨ψ⟩ := h; exfalso
          have := congrArg ψ (hP_exp2 (ψ.symm (Multiplicative.ofAdd 1)))
          simp only [map_mul, MulEquiv.apply_symm_apply, map_one] at this
          exact c8_one_sq_ne (congrArg Multiplicative.toAdd this)
        · obtain ⟨ψ⟩ := h; exfalso
          have := congrArg ψ (hP_exp2 (ψ.symm (Multiplicative.ofAdd (1, 0))))
          simp only [map_mul, MulEquiv.apply_symm_apply, map_one] at this
          exact c4xc2_one_sq_ne (congrArg Multiplicative.toAdd this)
        · exact h
        · obtain ⟨ψ⟩ := h; exfalso
          have := congrArg ψ (hP_exp2 (ψ.symm (⟨1, 0⟩ : DihGrp 4)))
          simp only [map_mul, MulEquiv.apply_symm_apply, map_one] at this
          exact dih4_r0_sq_ne this
        · obtain ⟨ψ⟩ := h; exfalso
          have := congrArg ψ (hP_exp2 (ψ.symm (⟨1, 0⟩ : Q8Grp)))
          simp only [map_mul, MulEquiv.apply_symm_apply, map_one] at this
          exact q8_r0_sq_ne this
      obtain ⟨eP⟩ := hP_iso
      let φ : Multiplicative (ZMod 7) →* MulAut P2Cube :=
        { toFun := fun q => (eP.symm.trans (conjQ q)).trans eP
          map_one' := by apply MulEquiv.ext; intro x; simp
          map_mul' := fun a b => by apply MulEquiv.ext; intro x; simp [MulAut.mul_apply] }
      have hφ_inj : Function.Injective φ := by
        intro q1 q2 h
        apply hconj_inj
        apply MulEquiv.ext; intro x
        have := congrArg (fun f => eP.symm (f (eP x))) h
        simpa [φ] using this
      have hhas : hasInj := ⟨φ, hφ_inj⟩
      have hφ₀_inj : Function.Injective φ₀ := by
        simp only [φ₀, hhas, ↓reduceDIte]; exact hhas.choose_spec
      let : Finite (MulAut P2Cube) :=
        Finite.of_injective (fun f : MulAut P2Cube => (f : P2Cube → P2Cube)) DFunLike.coe_injective
      let mkSyl (θ : Multiplicative (ZMod 7) →* MulAut P2Cube) (hθ : Function.Injective θ) :
          Sylow 7 (MulAut P2Cube) :=
        have hrc : Nat.card θ.range = 7 := by
          rw [← Nat.card_congr (Equiv.ofBijective θ.rangeRestrict
            ⟨fun a b h => hθ (congrArg Subtype.val h), MonoidHom.rangeRestrict_surjective θ⟩),
            Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
        have hpg : IsPGroup 7 θ.range := IsPGroup.of_card (by rw [hrc, pow_one])
        ⟨θ.range, hpg, fun {K} hK hle => by
          have hd : Nat.card K ∣ 168 := card_mulAut_p2cube ▸ Subgroup.card_subgroup_dvd_card K
          obtain ⟨j, hj⟩ := hK.exists_card_eq
          have hge : 7 ≤ Nat.card K := by
            rw [← hrc]; exact Nat.card_le_card_of_injective _ (Subgroup.inclusion_injective hle)
          rw [hj] at hd hge
          have hj1 : j = 1 := by
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have : j = 0 := by omega
              subst this; simp at hge
            · have : 49 ∣ 168 := (show 7 ^ 2 ∣ 7 ^ j from Nat.pow_dvd_pow 7 hgt).trans hd
              exact absurd this (by decide)
          exact (Subgroup.eq_of_le_of_card_ge hle (by rw [hrc, hj, hj1, pow_one])).symm⟩
      let S1 := mkSyl φ hφ_inj
      let S2 := mkSyl φ₀ hφ₀_inj
      obtain ⟨α, hα⟩ := MulAction.exists_smul_eq (MulAut P2Cube) S1 S2
      have hconj_mem (q : Multiplicative (ZMod 7)) : α * φ q * α⁻¹ ∈ φ₀.range := by
        have hm : φ q ∈ (S1 : Subgroup (MulAut P2Cube)) := ⟨q, rfl⟩
        have hsm : α * φ q * α⁻¹ ∈ ((α • S1 : Sylow 7 (MulAut P2Cube)) : Subgroup (MulAut P2Cube)) :=
          ⟨φ q, hm, rfl⟩
        rwa [hα] at hsm
      let ψFun (q : Multiplicative (ZMod 7)) : Multiplicative (ZMod 7) := (hconj_mem q).choose
      have hψ_spec (q : Multiplicative (ZMod 7)) : φ₀ (ψFun q) = α * φ q * α⁻¹ :=
        (hconj_mem q).choose_spec
      let ψHom : Multiplicative (ZMod 7) →* Multiplicative (ZMod 7) :=
        { toFun := ψFun
          map_one' := hφ₀_inj (by rw [hψ_spec, map_one, map_one, mul_one, mul_inv_cancel])
          map_mul' := fun a b => hφ₀_inj (by
            rw [map_mul, hψ_spec, hψ_spec, hψ_spec, map_mul]; group) }
      have hψ_bij : Function.Bijective ψHom :=
        (Fintype.bijective_iff_injective_and_card ψHom).mpr
          ⟨fun a b h => hφ_inj (by
            have := congrArg φ₀ h
            rw [show φ₀ (ψHom a) = α * φ a * α⁻¹ from hψ_spec a,
                show φ₀ (ψHom b) = α * φ b * α⁻¹ from hψ_spec b] at this
            exact mul_left_cancel (mul_right_cancel this)), rfl⟩
      let ψ : Multiplicative (ZMod 7) ≃* Multiplicative (ZMod 7) := MulEquiv.ofBijective ψHom hψ_bij
      let toG : (P2Cube ⋊[φ] Multiplicative (ZMod 7)) →* G :=
        { toFun := fun z => (eP.symm z.left).1 * (eQ z.right).1
          map_one' := by simp
          map_mul' := fun x y => by
            rcases x with ⟨xl, xr⟩; rcases y with ⟨yl, yr⟩
            change (eP.symm (xl * φ xr yl)).1 * (eQ (xr * yr)).1 =
              ((eP.symm xl).1 * (eQ xr).1) * ((eP.symm yl).1 * (eQ yr).1)
            have hstep : (eP.symm (φ xr yl)).1 = (eQ xr).1 * (eP.symm yl).1 * (eQ xr).1⁻¹ := by
              simp [φ, conjQ]
            rw [map_mul, Subgroup.coe_mul, map_mul, Subgroup.coe_mul, hstep]
            group }
      have htoG_inj : Function.Injective toG := by
        rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
        rintro ⟨xl, xr⟩ h
        rw [MonoidHom.mem_ker] at h
        change (eP.symm xl).1 * (eQ xr).1 = 1 at h
        obtain ⟨hxl1, hxr1⟩ := hdisj_PQ (eP.symm xl) (eQ xr) h
        apply SemidirectProduct.ext
        · exact eP.symm.injective (hxl1.trans (map_one eP.symm).symm)
        · exact eQ.injective (hxr1.trans (map_one eQ).symm)
      let : Finite (P2Cube ⋊[φ] Multiplicative (ZMod 7)) :=
        Finite.of_equiv _ semiEquivProd.symm
      let : Fintype (P2Cube ⋊[φ] Multiplicative (ZMod 7)) := Fintype.ofFinite _
      have htoG_bij : Function.Bijective toG :=
        (Fintype.bijective_iff_injective_and_card toG).mpr
          ⟨htoG_inj, by
            rw [← Nat.card_eq_fintype_card, hGf, Nat.card_congr semiEquivProd,
                Nat.card_prod, Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_prod,
                Nat.card_zmod, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]⟩
      let e1 : G ≃* (P2Cube ⋊[φ] Multiplicative (ZMod 7)) := (MulEquiv.ofBijective toG htoG_bij).symm
      let e2 : (P2Cube ⋊[φ] Multiplicative (ZMod 7)) ≃* (P2Cube ⋊[φ₀] Multiplicative (ZMod 7)) :=
        { toFun := fun z => ⟨α z.left, ψ z.right⟩
          invFun := fun z => ⟨α⁻¹ z.left, ψ.symm z.right⟩
          left_inv := fun z => by cases z; simp
          right_inv := fun z => by cases z; simp
          map_mul' := fun x y => by
            rcases x with ⟨xl, xr⟩; rcases y with ⟨yl, yr⟩
            apply SemidirectProduct.ext
            · change α (xl * φ xr yl) = α xl * φ₀ (ψ xr) (α yl)
              have hs : φ₀ (ψ xr) = α * φ xr * α⁻¹ := hψ_spec xr
              rw [map_mul, hs]
              simp [MulAut.mul_apply]
            · change ψ (xr * yr) = ψ xr * ψ yr; exact map_mul ψ xr yr }
      exact ⟨e1.trans e2⟩
  calc g 56 ≤ Nat.card idx := hle
    _ = Nat.card (P0 →* (ZMod 7)ˣ) + (Nat.card (P1 →* (ZMod 7)ˣ) +
          (2 + (Nat.card (P3 →* (ZMod 7)ˣ) + (Nat.card (P4 →* (ZMod 7)ˣ) + 1)))) := by
          simp [idx, Nat.card_sum]
    _ ≤ 4 + (4 + (2 + (4 + (4 + 1)))) :=
          Nat.add_le_add (card_hom_c8_le_of_roots (hr7_le.trans (by decide)))
            (Nat.add_le_add card_hom_c4xc2_zmod7 (Nat.add_le_add le_rfl
              (Nat.add_le_add (card_hom_dih4_le 7) (Nat.add_le_add (card_hom_q8_le 7) le_rfl))))

lemma deficit3_m6 : g 40 ≤ g 32 ∧ g 56 ≤ g 32 :=
  ⟨g_40_le_22.trans (by have := Erdos1160H3Lower.g_32_ge_24; omega),
   g_56_le_19.trans (by have := Erdos1160H3Lower.g_32_ge_24; omega)⟩

end Erdos1160R2H4R1H3

theorem OMA.solution : OMA.R_Erdos1160_erdos_1160_R1_H2_R1_H2_R1_H1_R1.H2 :=
  Erdos1160R2H4R1H3.deficit3_m6
