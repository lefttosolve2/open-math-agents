import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R2_H2_R2_H1_R1
import Mathlib.Algebra.Category.Grp.FiniteGrp
import Mathlib.CategoryTheory.IsomorphismClasses
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.SetTheory.Cardinal.Finite

/-!
Proof of `Erdos1160.erdos_1160.variants.sum.R2.H2.R2.H1.R1.H1`:
eventually in `m`, every prime `n < 2 ^ m` satisfies `g n ≤ 2 ^ (m - 1) * g (2 ^ (m - 2))`.

Every finite group of prime order `p` is cyclic and hence isomorphic to `Multiplicative (ZMod p)`,
so `g p ≤ 1`. On the right-hand side, `Multiplicative (ZMod (2 ^ (m - 2)))` witnesses
`1 ≤ g (2 ^ (m - 2))`, giving `g p ≤ 1 ≤ 2 ^ (m - 1) * g (2 ^ (m - 2))`.

Credits:
- @josephabickel, @Narden91.
-/

open CategoryTheory Erdos1160

namespace Erdos1160.R2H2R2H1R1H1

lemma nonempty_mulEquiv_of_iso {X Y : FiniteGrp.{0}} (i : X ≅ Y) :
    Nonempty (X ≃* Y) :=
  ⟨Iso.groupIsoToMulEquiv ((inducedFunctor FiniteGrp.toGrp).mapIso i)⟩

lemma finiteGrp_iso_of_mulEquiv {X Y : FiniteGrp.{0}} (e : X ≃* Y) :
    Nonempty (X ≅ Y) :=
  ⟨InducedCategory.isoMk (F := FiniteGrp.toGrp)
    (MulEquiv.toGrpIso (X := X.toGrp) (Y := Y.toGrp) e)⟩

lemma card_out {n : ℕ} {x : Quotient (isIsomorphicSetoid FiniteGrp.{0})}
    (hx : x ∈ Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
      {G : FiniteGrp.{0} | Nat.card G = n}) :
    Nat.card (Quotient.out x : FiniteGrp.{0}) = n := by
  obtain ⟨G, hG, rfl⟩ := hx
  obtain ⟨i⟩ := Quotient.mk_out (s := isIsomorphicSetoid FiniteGrp.{0}) G
  obtain ⟨e⟩ := nonempty_mulEquiv_of_iso i
  rw [Nat.card_congr e.toEquiv]
  exact hG

lemma classes_finite (n : ℕ) :
    (Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
      {G : FiniteGrp.{0} | Nat.card G = n}).Finite := by
  classical
  set S := Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
    {G : FiniteGrp.{0} | Nat.card G = n}
  let e : ∀ x : S, (Quotient.out x.1 : FiniteGrp.{0}) ≃ Fin n := fun x =>
    (Finite.equivFin _).trans (finCongr (card_out x.2))
  let tab : S → Fin n → Fin n → Fin n := fun x a b => e x ((e x).symm a * (e x).symm b)
  have hinj : Function.Injective tab := by
    intro x y hxy
    let f : (Quotient.out x.1 : FiniteGrp.{0}) ≃* (Quotient.out y.1 : FiniteGrp.{0}) :=
      { toEquiv := (e x).trans (e y).symm
        map_mul' := fun a b => by
          have h := congrFun (congrFun hxy (e x a)) (e x b)
          simp only [tab, Equiv.symm_apply_apply] at h
          show (e y).symm (e x (a * b)) = (e y).symm (e x a) * (e y).symm (e x b)
          rw [h, Equiv.symm_apply_apply] }
    apply Subtype.ext
    calc x.1 = Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) (Quotient.out x.1) :=
          (Quotient.out_eq _).symm
      _ = Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) (Quotient.out y.1) :=
          Quotient.sound (finiteGrp_iso_of_mulEquiv f)
      _ = y.1 := Quotient.out_eq _
  have : Finite S := Finite.of_injective tab hinj
  exact Set.toFinite S

lemma mulEquiv_of_prime_card_eq {G H : Type} [Group G] [Finite G] [Group H] [Finite H]
    {p : ℕ} (hp : p.Prime) (hG : Nat.card G = p) (hH : Nat.card H = p) :
    Nonempty (G ≃* H) := by
  haveI : Fact p.Prime := ⟨hp⟩
  exact ⟨mulEquivOfPrimeCardEq hG hH⟩

lemma g_prime_le_one {p : ℕ} (hp : p.Prime) : Erdos1160.g p ≤ 1 := by
  classical
  set S := Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
    {G : FiniteGrp.{0} | Nat.card G = p}
  have hsub : Set.Subsingleton S := by
    rintro _ ⟨G₁, hG₁, rfl⟩ _ ⟨G₂, hG₂, rfl⟩
    obtain ⟨e⟩ := mulEquiv_of_prime_card_eq hp hG₁ hG₂
    exact Quotient.sound (finiteGrp_iso_of_mulEquiv e)
  have hS : Erdos1160.g p = Nat.card S := by rw [Erdos1160.g, Nat.card_coe_set_eq]
  rw [hS]
  haveI : Subsingleton S := hsub.coe_sort
  haveI : Finite S := (classes_finite p).to_subtype
  letI : Fintype S := Fintype.ofFinite S
  rw [Nat.card_eq_fintype_card]
  exact Fintype.card_le_one_iff_subsingleton.mpr inferInstance

lemma one_le_g_of_pos {n : ℕ} (hn : 0 < n) : 1 ≤ Erdos1160.g n := by
  classical
  haveI : NeZero n := ⟨Nat.ne_of_gt hn⟩
  set S := Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
    {G : FiniteGrp.{0} | Nat.card G = n}
  haveI : Finite S := (classes_finite n).to_subtype
  let G0 : FiniteGrp.{0} := FiniteGrp.of (Multiplicative (ZMod n))
  have hG0 : Nat.card G0 = n := Nat.card_zmod n
  haveI : Nonempty S := ⟨⟨Quotient.mk _ G0, G0, hG0, rfl⟩⟩
  have hS : Erdos1160.g n = Nat.card S := by rw [Erdos1160.g, Nat.card_coe_set_eq]
  rw [hS]
  exact Nat.card_pos

end Erdos1160.R2H2R2H1R1H1

theorem OMA.solution : OMA.R_Erdos1160_erdos_1160_variants_sum_R2_H2_R2_H1_R1.H1 := by
  refine Filter.eventually_atTop.mpr ⟨2, fun m _ n _ _ hp => ?_⟩
  have h1 : Erdos1160.g n ≤ 1 := Erdos1160.R2H2R2H1R1H1.g_prime_le_one hp
  have h2 : 1 ≤ Erdos1160.g (2 ^ (m - 2)) :=
    Erdos1160.R2H2R2H1R1H1.one_le_g_of_pos (Nat.two_pow_pos _)
  calc Erdos1160.g n ≤ 1 := h1
    _ ≤ Erdos1160.g (2 ^ (m - 2)) := h2
    _ ≤ 2 ^ (m - 1) * Erdos1160.g (2 ^ (m - 2)) :=
      Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
