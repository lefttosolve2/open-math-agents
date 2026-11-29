import OMAStatements.S_mo_285750
import Mathlib

open Finset

namespace OMA.Proof_mo_285750

/-- In a finite cyclic group of even order, left multiplication by a generator is an odd
permutation. -/
theorem sign_mulLeft_generator {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (g : G) (hg : ∀ y : G, y ∈ Subgroup.zpowers g) (hev : Even (Fintype.card G))
    (h2 : 2 ≤ Fintype.card G) :
    Equiv.Perm.sign (MulAction.toPermHom G G g) = -1 := by
  set f := MulAction.toPermHom G G g with hf
  have hg1 : g ≠ 1 := by
    intro h1
    have : ∀ y : G, y = 1 := by
      intro y
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hg y)
      rw [← hk, h1, one_zpow]
    have hc : Fintype.card G ≤ 1 := Fintype.card_le_one_iff.mpr (fun a b => by rw [this a, this b])
    omega
  have hfy : ∀ y : G, f y ≠ y := by
    intro y hy
    apply hg1
    have : g * y = y := hy
    simpa using this
  have hcyc : f.IsCycle := by
    refine ⟨1, hfy 1, fun y _ => ?_⟩
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hg y)
    refine ⟨k, ?_⟩
    rw [hf, ← map_zpow]
    change g ^ k • (1 : G) = y
    rw [smul_eq_mul, mul_one, hk]
  have hsupp : f.support = univ := by
    ext y
    simp only [Equiv.Perm.mem_support, mem_univ, iff_true]
    exact hfy y
  rw [hcyc.sign, hsupp, card_univ, hev.neg_one_pow]

theorem main_proof : ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ (a : ℤ) (ha : (a : ZMod p) ≠ 0),
    legendreSym p a = (-1) ^ #{x ∈ Ico 1 (p / 2).succ | p / 2 < (a * x.cast : ZMod p).val} ∧
    legendreSym p a =
      ((Equiv.Perm.sign (Equiv.mulLeft (Units.mk0 (a : ZMod p) ha)) : ℤˣ) : ℤ) := by
  intro p hpp hp2 a ha
  refine ⟨ZMod.gauss_lemma hp2 ha, ?_⟩
  classical
  have hpodd : Odd p := hpp.out.odd_of_ne_two hp2
  have hcard : Fintype.card (ZMod p)ˣ = p - 1 := ZMod.card_units p
  have hp3 : 3 ≤ p := by
    have := hpp.out.two_le
    rcases hpodd with ⟨k, hk⟩
    omega
  have hev : Even (Fintype.card (ZMod p)ˣ) := by
    rw [hcard]
    rcases hpodd with ⟨k, hk⟩
    exact ⟨k, by omega⟩
  have h2 : 2 ≤ Fintype.card (ZMod p)ˣ := by omega
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  set χ := quadraticChar (ZMod p) with hχ
  let φ : (ZMod p)ˣ →* ℤˣ := Equiv.Perm.sign.comp (MulAction.toPermHom (ZMod p)ˣ (ZMod p)ˣ)
  let ψ : (ZMod p)ˣ →* ℤˣ := χ.toUnitHom
  have hφg : φ g = -1 := sign_mulLeft_generator g hg hev h2
  have hψg : ψ g = -1 := by
    apply Units.ext
    show χ.toUnitHom g = ((-1 : ℤˣ) : ℤ)
    rw [MulChar.coe_toUnitHom, Units.val_neg, Units.val_one, hχ,
      quadraticChar_neg_one_iff_not_isSquare]
    rintro ⟨y, hy⟩
    have hringChar : ringChar (ZMod p) ≠ 2 := by
      rw [ZMod.ringChar_zmod_n]
      exact hp2
    obtain ⟨b, hb⟩ := FiniteField.exists_nonsquare hringChar
    apply hb
    have hb0 : b ≠ 0 := by
      rintro rfl
      exact hb ⟨0, by simp⟩
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hg (Units.mk0 b hb0))
    have hy0 : y ≠ 0 := by
      rintro rfl
      simp at hy
    refine ⟨((Units.mk0 y hy0) ^ k : (ZMod p)ˣ), ?_⟩
    have : ((Units.mk0 b hb0 : (ZMod p)ˣ) : ZMod p) = b := rfl
    rw [← this, ← hk]
    have hgy : g = Units.mk0 y hy0 * Units.mk0 y hy0 := Units.ext (by simpa using hy)
    rw [hgy, mul_zpow, Units.val_mul]
  have hφψ : ∀ u : (ZMod p)ˣ, φ u = ψ u := by
    intro u
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hg u)
    rw [← hk, map_zpow, map_zpow, hφg, hψg]
  have key := hφψ (Units.mk0 (a : ZMod p) ha)
  have hperm : MulAction.toPermHom (ZMod p)ˣ (ZMod p)ˣ (Units.mk0 (a : ZMod p) ha) =
      Equiv.mulLeft (Units.mk0 (a : ZMod p) ha) := by
    ext x
    rfl
  have hφ : φ (Units.mk0 (a : ZMod p) ha) =
      Equiv.Perm.sign (Equiv.mulLeft (Units.mk0 (a : ZMod p) ha)) := by
    show Equiv.Perm.sign (MulAction.toPermHom (ZMod p)ˣ (ZMod p)ˣ (Units.mk0 (a : ZMod p) ha)) = _
    rw [hperm]
  rw [← hφ, key]
  show legendreSym p a = χ ((Units.mk0 (a : ZMod p) ha : (ZMod p)ˣ) : ZMod p)
  rfl

end OMA.Proof_mo_285750

theorem OMA.solution : type_of% @OMA.S_mo_285750.main :=
  OMA.Proof_mo_285750.main_proof
