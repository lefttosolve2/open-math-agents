import OMAStatements.S_mo_219896
import Mathlib

/-!
# Proof of MathOverflow 219896 (Finite-group `H₁` cardinality bound)

For any finite group `H` (`H : Type`) and any finite `ℤ[H]`-module `A : Rep ℤ H`, we show
`Finite (groupHomology.H1 A)` and `Nat.card (groupHomology.H1 A) ≤ Nat.card A ^ (Nat.card H - 1)`:
- On the inhomogeneous 2-chain `b = Finsupp.single (1, 1) a`, `groupHomology.d₂₁ A` evaluates to
  `Finsupp.single 1 a`, so every 1-chain supported at `1 : H` is a 1-boundary and vanishes under
  `groupHomology.H1π A`.
- Subtracting `Finsupp.single 1 (c 1)` from any 1-cycle `c` shows that `groupHomology.H1π A`
  surjects from `{c : cycles₁ A // (c : H →₀ A) 1 = 0}` onto `H1 A`, while restriction to
  `{h : H // h ≠ 1}` embeds that subtype into `{h : H // h ≠ 1} → A`.
- Instantiating this general bound on `Rep.of (conjRep N)` (group `G`) and
  `Rep.of (quotientConjRep N)` (group `G ⧸ N`) yields all four conjuncts.
-/

namespace OMA.P_mo_219896

open OMA.S_mo_219896

private lemma card_H1_le {H : Type} [Group H] [Finite H] (A : Rep ℤ H) [Finite A] :
    Finite (groupHomology.H1 A) ∧
      Nat.card (groupHomology.H1 A) ≤ Nat.card A ^ (Nat.card H - 1) := by
  classical
  let S := { c : groupHomology.cycles₁ A // (c.1 : H →₀ A) 1 = 0 }
  let πS : S → groupHomology.H1 A := fun c =>
    (CategoryTheory.ConcreteCategory.hom (groupHomology.H1π A)) c.1
  have h_surj : Function.Surjective πS := by
    intro x
    refine groupHomology.H1_induction_on x fun c => ?_
    let a0 : A := (c.1 : H →₀ A) 1
    let c0_val : H →₀ A := Finsupp.single (1 : H) a0
    have hc0_d21 : (CategoryTheory.ConcreteCategory.hom (groupHomology.d₂₁ A))
        (Finsupp.single ((1 : H), (1 : H)) a0) = c0_val := by
      rw [groupHomology.d₂₁_single]
      simp [c0_val]
    have hc0_ker : c0_val ∈ groupHomology.cycles₁ A := by
      change (CategoryTheory.ConcreteCategory.hom (groupHomology.d₁₀ A)) c0_val = 0
      rw [groupHomology.d₁₀_single]
      simp
    let c0 : groupHomology.cycles₁ A := ⟨c0_val, hc0_ker⟩
    have hc0_bd : (c0 : H →₀ A) ∈ groupHomology.boundaries₁ A := by
      change c0_val ∈ groupHomology.boundaries₁ A
      rw [← hc0_d21]
      exact ⟨Finsupp.single (1, 1) a0, rfl⟩
    have hπ0 : (CategoryTheory.ConcreteCategory.hom (groupHomology.H1π A)) c0 = 0 :=
      (groupHomology.H1π_eq_zero_iff c0).mpr hc0_bd
    refine ⟨⟨c - c0, ?_⟩, ?_⟩
    · show ((c.1 : H →₀ A) - c0_val) 1 = 0
      simp [c0_val, a0]
    · show (CategoryTheory.ConcreteCategory.hom (groupHomology.H1π A)) (c - c0) =
          (CategoryTheory.ConcreteCategory.hom (groupHomology.H1π A)) c
      rw [map_sub, hπ0, sub_zero]
  let ι : S → ({ h : H // h ≠ 1 } → A) := fun c h => (c.1.1 : H →₀ A) h.1
  have h_inj : Function.Injective ι := by
    intro c1 c2 h
    apply Subtype.ext
    apply Subtype.ext
    ext g
    by_cases hg : g = 1
    · subst hg
      rw [c1.2, c2.2]
    · exact congrFun h ⟨g, hg⟩
  have : Finite S := Finite.of_injective ι h_inj
  have : Finite (groupHomology.H1 A) := Finite.of_surjective πS h_surj
  refine ⟨inferInstance, ?_⟩
  have : Fintype H := Fintype.ofFinite H
  have : Fintype A := Fintype.ofFinite A
  have : Fintype S := Fintype.ofFinite S
  have : Fintype (groupHomology.H1 A) := Fintype.ofFinite (groupHomology.H1 A)
  have h1 : Fintype.card (groupHomology.H1 A) ≤ Fintype.card S :=
    Fintype.card_le_of_surjective πS h_surj
  have h2 : Fintype.card S ≤ Fintype.card ({ h : H // h ≠ 1 } → A) :=
    Fintype.card_le_of_injective ι h_inj
  have hsub : Fintype.card { h : H // h ≠ 1 } = Fintype.card H - 1 := by
    have hs : ({ h : H // h ≠ 1 } : Type) ≃ { h : H // h ∈ (Finset.univ.erase (1 : H)) } :=
      ⟨fun x => ⟨x.1, Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩⟩,
       fun x => ⟨x.1, (Finset.mem_erase.mp x.2).1⟩,
       fun ⟨_, _⟩ => rfl, fun ⟨_, _⟩ => rfl⟩
    rw [Fintype.card_congr hs, Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ]
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  have h3 : Fintype.card ({ h : H // h ≠ 1 } → A) = Fintype.card A ^ (Fintype.card H - 1) := by
    rw [Fintype.card_fun, hsub]
  exact h1.trans (h2.trans h3.le)

theorem main_proof : type_of% @OMA.S_mo_219896.main := by
  intro G _ _ p _ _ N _
  have : Finite (Abelianization N) := Quotient.finite _
  have : Finite (Additive (Abelianization N)) :=
    Finite.of_equiv (Abelianization N) Additive.ofMul
  have : Finite (G ⧸ N) := Quotient.finite _
  have hG := card_H1_le (Rep.of (conjRep N))
  have hQ := card_H1_le (Rep.of (quotientConjRep N))
  have hcard : Nat.card (Additive (Abelianization N)) = Nat.card (Abelianization N) := rfl
  refine ⟨hG.1, hQ.1, ?_, ?_⟩
  · simpa [hcard] using hG.2
  · simpa [hcard] using hQ.2

end OMA.P_mo_219896

theorem OMA.solution : type_of% @OMA.S_mo_219896.main :=
  OMA.P_mo_219896.main_proof
