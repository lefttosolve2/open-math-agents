import OMAReductions.R_Erdos101_erdos_101_R8_H2_R3_H3_R2
import Mathlib

/-!
Four-partite extraction for 4-regular unit dot-product configurations `(P, U)`
by averaging over all 4-colorings `P → Fin 4`.
Each 4-element incidence set `S_u ⊆ P` is rainbow under exactly `4! * 4^(|P|-4)`
of the `4^|P|` colorings, giving fraction `24 / 256 = 3 / 32`.
-/

namespace OMA.Erdos101R8H2R3H3R2H1

open EuclideanGeometry
open scoped Classical Finset

private noncomputable def extColor {α : Type*} (P : Finset α) (c : P → Fin 4) (p : α) : Fin 4 :=
  if hp : p ∈ P then c ⟨p, hp⟩ else 0

private noncomputable def colorPart {α : Type*} (P : Finset α) (c : P → Fin 4) (k : Fin 4) : Finset α :=
  P.filter (fun p => extColor P c p = k)

private lemma colorPart_subset {α : Type*} (P : Finset α) (c : P → Fin 4) (k : Fin 4) :
    colorPart P c k ⊆ P :=
  Finset.filter_subset _ P

private lemma colorPart_disjoint {α : Type*} (P : Finset α) (c : P → Fin 4)
    {i j : Fin 4} (hij : i ≠ j) : Disjoint (colorPart P c i) (colorPart P c j) := by
  refine Finset.disjoint_filter.mpr ?_
  intro p _ hi hj
  exact hij (hi.symm.trans hj)

private lemma filter_colorPart_eq {α : Type*} (P : Finset α) (c : P → Fin 4)
    (k : Fin 4) (pred : α → Prop) :
    (colorPart P c k).filter pred = (P.filter pred).filter (fun p => extColor P c p = k) := by
  ext p
  simp only [colorPart, Finset.mem_filter]
  tauto

private lemma card_filter_eq_one_of_bijective {α : Type*} (P S : Finset α) (hsub : S ⊆ P)
    (c : P → Fin 4) (hb : Function.Bijective (fun x : S => c ⟨x.1, hsub x.2⟩)) (k : Fin 4) :
    (S.filter (fun p => extColor P c p = k)).card = 1 := by
  obtain ⟨x, hx⟩ := hb.2 k
  have hEq : S.filter (fun p => extColor P c p = k) = {x.1} := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hpS, hpk⟩
      have hpP : p ∈ P := hsub hpS
      simp only [extColor, hpP, ↓reduceDIte] at hpk
      have hsubEq : (⟨p, hpS⟩ : S) = x := hb.1 (hpk.trans hx.symm)
      exact congrArg Subtype.val hsubEq
    · rintro rfl
      refine ⟨x.2, ?_⟩
      simp only [extColor, hsub x.2, ↓reduceDIte]
      exact hx
  rw [hEq, Finset.card_singleton]

private lemma card_bijective_restrict {α : Type*} (P S : Finset α) (hsub : S ⊆ P)
    (hcard : S.card = 4) :
    32 * (Finset.univ.filter (fun c : P → Fin 4 =>
      Function.Bijective (fun x : S => c ⟨x.1, hsub x.2⟩))).card =
    3 * Fintype.card (P → Fin 4) := by
  let good : (P → Fin 4) → Prop :=
    fun c => Function.Bijective (fun x : S => c ⟨x.1, hsub x.2⟩)
  let e : {c : P → Fin 4 // good c} ≃ (S ≃ Fin 4) × ((P \ S : Finset α) → Fin 4) :=
    { toFun := fun ⟨c, hc⟩ =>
        (Equiv.ofBijective (fun x : S => c ⟨x.1, hsub x.2⟩) hc,
         fun y => c ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩)
      invFun := fun ⟨f, g⟩ =>
        ⟨fun p => if hp : p.1 ∈ S then f ⟨p.1, hp⟩
                  else g ⟨p.1, Finset.mem_sdiff.mpr ⟨p.2, hp⟩⟩, by
          have hfun : (fun x : S =>
              (if hp : x.1 ∈ S then f ⟨x.1, hp⟩
               else g ⟨x.1, Finset.mem_sdiff.mpr ⟨hsub x.2, hp⟩⟩)) = f := by
            funext x
            simp [x.2]
          dsimp only [good]
          rw [hfun]
          exact f.bijective⟩
      left_inv := fun ⟨c, hc⟩ => by
        apply Subtype.ext
        funext ⟨p, hp⟩
        by_cases h : p ∈ S
        · simp [h]
        · simp [h]
      right_inv := fun ⟨f, g⟩ => by
        apply Prod.ext
        · apply Equiv.ext
          intro x
          simp
        · funext y
          have hy : y.1 ∉ S := (Finset.mem_sdiff.mp y.2).2
          simp [hy] }
  have hGoodCard : (Finset.univ.filter good).card =
      Fintype.card (S ≃ Fin 4) * Fintype.card ((P \ S : Finset α) → Fin 4) := by
    rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_prod]
  have hCardS : Fintype.card S = Fintype.card (Fin 4) := by
    simp [hcard]
  have hEquivCard : Fintype.card (S ≃ Fin 4) = 24 := by
    let eqS : S ≃ Fin 4 := Fintype.equivOfCardEq hCardS
    have hcongr : Fintype.card (S ≃ Fin 4) = Fintype.card (Equiv.Perm (Fin 4)) :=
      Fintype.card_congr (Equiv.equivCongr eqS (Equiv.refl (Fin 4)))
    rw [hcongr, Fintype.card_perm, Fintype.card_fin]
    decide
  have hRestCard : Fintype.card ((P \ S : Finset α) → Fin 4) = 4 ^ (P \ S).card := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
  have hTotalCard : Fintype.card (P → Fin 4) = 4 ^ P.card := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
  have hSplit : 4 + (P \ S).card = P.card := by
    have hs := Finset.card_sdiff_add_card_eq_card hsub
    omega
  change 32 * (Finset.univ.filter good).card = 3 * Fintype.card (P → Fin 4)
  rw [hGoodCard, hEquivCard, hRestCard, hTotalCard, ← hSplit, pow_add]
  ring

private lemma four_partite_extraction {α β : Type*} (P : Finset α) (U : Finset β)
    (inc : α → β → Prop)
    (hU : ∀ u ∈ U, (P.filter (fun p => inc p u)).card = 4) :
    ∃ P0 P1 P2 P3 : Finset α, ∃ U' : Finset β,
      P0 ⊆ P ∧ P1 ⊆ P ∧ P2 ⊆ P ∧ P3 ⊆ P ∧ U' ⊆ U ∧
      Disjoint P0 P1 ∧ Disjoint P0 P2 ∧ Disjoint P0 P3 ∧
      Disjoint P1 P2 ∧ Disjoint P1 P3 ∧ Disjoint P2 P3 ∧
      (3 : ℝ) / 32 * (U.card : ℝ) ≤ (U'.card : ℝ) ∧
      ∀ u ∈ U',
        (P0.filter (fun p => inc p u)).card = 1 ∧
        (P1.filter (fun p => inc p u)).card = 1 ∧
        (P2.filter (fun p => inc p u)).card = 1 ∧
        (P3.filter (fun p => inc p u)).card = 1 := by
  let good : (P → Fin 4) → β → Prop := fun c u =>
    Function.Bijective (fun x : (P.filter (fun p => inc p u)) =>
      c ⟨x.1, (Finset.mem_filter.mp x.2).1⟩)
  have hsum : 32 * ∑ c : P → Fin 4, (U.filter (fun u => good c u)).card =
      3 * U.card * Fintype.card (P → Fin 4) := by
    have h1 : ∀ c : P → Fin 4,
        (U.filter (fun u => good c u)).card = ∑ u ∈ U, if good c u then 1 else 0 := by
      intro c
      rw [Finset.card_filter]
    simp_rw [h1]
    rw [Finset.sum_comm, Finset.mul_sum]
    have h2 : ∀ u ∈ U, 32 * ∑ c : P → Fin 4, (if good c u then 1 else 0) =
        3 * Fintype.card (P → Fin 4) := by
      intro u hu
      rw [← Finset.card_filter]
      exact card_bijective_restrict P (P.filter (fun p => inc p u))
        (Finset.filter_subset _ P) (hU u hu)
    rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul]
    ring
  have hex : ∃ c : P → Fin 4, 3 * U.card ≤ 32 * (U.filter (fun u => good c u)).card := by
    by_contra hlt
    push Not at hlt
    have hne : (Finset.univ : Finset (P → Fin 4)).Nonempty :=
      ⟨fun _ => 0, Finset.mem_univ _⟩
    have hstrict : ∑ c : P → Fin 4, 32 * (U.filter (fun u => good c u)).card <
        ∑ _c : P → Fin 4, 3 * U.card :=
      Finset.sum_lt_sum_of_nonempty hne (fun c _ => hlt c)
    rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hstrict
    linarith [hsum]
  obtain ⟨c, hc⟩ := hex
  refine ⟨colorPart P c 0, colorPart P c 1, colorPart P c 2, colorPart P c 3,
    U.filter (fun u => good c u),
    colorPart_subset P c 0, colorPart_subset P c 1,
    colorPart_subset P c 2, colorPart_subset P c 3,
    Finset.filter_subset _ U,
    colorPart_disjoint P c (by decide), colorPart_disjoint P c (by decide),
    colorPart_disjoint P c (by decide), colorPart_disjoint P c (by decide),
    colorPart_disjoint P c (by decide), colorPart_disjoint P c (by decide), ?_, ?_⟩
  · have hcR : (3 : ℝ) * (U.card : ℝ) ≤ 32 * ((U.filter (fun u => good c u)).card : ℝ) := by
      exact_mod_cast hc
    linarith
  · intro u hu
    have hgu : good c u := (Finset.mem_filter.mp hu).2
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [filter_colorPart_eq]
      exact card_filter_eq_one_of_bijective P _ (Finset.filter_subset _ P) c hgu 0
    · rw [filter_colorPart_eq]
      exact card_filter_eq_one_of_bijective P _ (Finset.filter_subset _ P) c hgu 1
    · rw [filter_colorPart_eq]
      exact card_filter_eq_one_of_bijective P _ (Finset.filter_subset _ P) c hgu 2
    · rw [filter_colorPart_eq]
      exact card_filter_eq_one_of_bijective P _ (Finset.filter_subset _ P) c hgu 3

end OMA.Erdos101R8H2R3H3R2H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R8_H2_R3_H3_R2.H1 := by
  intro P U hU
  exact OMA.Erdos101R8H2R3H3R2H1.four_partite_extraction P U
    (fun p u => p 0 * u 0 + p 1 * u 1 = 1) hU
