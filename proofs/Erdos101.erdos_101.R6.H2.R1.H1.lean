import OMAReductions.R_Erdos101_erdos_101_R6_H2_R1
import Mathlib

/-!
# Proof of `Erdos101.erdos_101.R6.H2.R1.H1`

Random 4-colouring of the dual lines, done by averaging: every concurrency vertex `q ∈ Q`
lies on exactly four lines of `A`, and at least `1/256` of all colourings `A → Fin 4` give
those four lines four different colours, so some colouring makes at least `|Q|/256`
vertices rainbow. The averaging lemma is the incidence-generic form of `exists_rainbow_4`
from the merged proof `proofs/Erdos101.erdos_101.R4.H1.lean` (credit @DPS0340).
-/

namespace OMAProofR6H2R1H1

open EuclideanGeometry
open scoped Classical

lemma exists_rainbow_4 {β : Type*} (r : ℝ² → β → Prop) {S : Finset ℝ²} {A : Finset β}
    (hA : ∀ L ∈ A, (S.filter (fun p => r p L)).card = 4) :
    ∃ V0 V1 V2 V3 : Finset ℝ²,
      V0 ⊆ S ∧ V1 ⊆ S ∧ V2 ⊆ S ∧ V3 ⊆ S ∧
      Disjoint V0 V1 ∧ Disjoint V0 V2 ∧ Disjoint V0 V3 ∧
      Disjoint V1 V2 ∧ Disjoint V1 V3 ∧ Disjoint V2 V3 ∧
      ∃ B ⊆ A, A.card ≤ 256 * B.card ∧
        ∀ L ∈ B,
          (V0.filter (fun p => r p L)).card = 1 ∧
          (V1.filter (fun p => r p L)).card = 1 ∧
          (V2.filter (fun p => r p L)).card = 1 ∧
          (V3.filter (fun p => r p L)).card = 1 := by
  let part (f : ↥S → Fin 4) (i : Fin 4) : Finset ℝ² :=
    S.filter (fun p => ∃ h : p ∈ S, f ⟨p, h⟩ = i)
  let good (f : ↥S → Fin 4) (L : β) : Prop :=
    ((part f 0).filter (fun p => r p L)).card = 1 ∧
    ((part f 1).filter (fun p => r p L)).card = 1 ∧
    ((part f 2).filter (fun p => r p L)).card = 1 ∧
    ((part f 3).filter (fun p => r p L)).card = 1
  have hL_cnt : ∀ L ∈ A,
      Fintype.card (↥S → Fin 4) ≤
        256 * (Finset.univ.filter (fun f : ↥S → Fin 4 => good f L)).card := by
    intro L hL
    let P := S.filter (fun p => r p L)
    have hPsub : P ⊆ S := Finset.filter_subset _ S
    have hPcard : P.card = 4 := hA L hL
    have hPcard' : Fintype.card ↥P = Fintype.card (Fin 4) := by
      rw [Fintype.card_coe, hPcard, Fintype.card_fin]
    let e : Fin 4 ≃ ↥P := (Fintype.equivOfCardEq hPcard').symm
    let ι : (↥(S \ P) → Fin 4) → (↥S → Fin 4) := fun g x =>
      if hx : (x : ℝ²) ∈ P then e.symm ⟨x, hx⟩
      else g ⟨x, Finset.mem_sdiff.mpr ⟨x.2, hx⟩⟩
    have hinj : Function.Injective ι := by
      intro g₁ g₂ h
      funext y
      have hy := Finset.mem_sdiff.mp y.2
      have hx := congr_fun h ⟨y.1, hy.1⟩
      simp only [ι, dif_neg hy.2] at hx
      exact hx
    have hgood : ∀ g : ↥(S \ P) → Fin 4, good (ι g) L := by
      intro g
      have hcard_i : ∀ i : Fin 4, ((part (ι g) i).filter (fun p => r p L)).card = 1 := by
        intro i
        have heq : (part (ι g) i).filter (fun p => r p L) = {(e i : ℝ²)} := by
          ext q
          simp only [Finset.mem_filter, Finset.mem_singleton, part]
          constructor
          · rintro ⟨⟨hqS, _, hfq⟩, hqL⟩
            have hqP : q ∈ P := Finset.mem_filter.mpr ⟨hqS, hqL⟩
            simp only [ι, dif_pos hqP] at hfq
            have hqe : (⟨q, hqP⟩ : ↥P) = e i := by
              rw [← hfq, Equiv.apply_symm_apply]
            exact congrArg Subtype.val hqe
          · rintro rfl
            have hmemP : (e i : ℝ²) ∈ P := (e i).2
            obtain ⟨hqS, hqL⟩ := Finset.mem_filter.mp hmemP
            refine ⟨⟨hqS, hqS, ?_⟩, hqL⟩
            simp only [ι, dif_pos hmemP]
            exact e.symm_apply_apply i
        rw [heq, Finset.card_singleton]
      exact ⟨hcard_i 0, hcard_i 1, hcard_i 2, hcard_i 3⟩
    have hsub : Finset.univ.image ι ⊆ Finset.univ.filter (fun f : ↥S → Fin 4 => good f L) := by
      intro f hf
      obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hf
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgood g⟩
    have hle : Fintype.card (↥(S \ P) → Fin 4) ≤
        (Finset.univ.filter (fun f : ↥S → Fin 4 => good f L)).card := by
      calc Fintype.card (↥(S \ P) → Fin 4)
          = (Finset.univ : Finset (↥(S \ P) → Fin 4)).card := (Finset.card_univ).symm
        _ = (Finset.univ.image ι).card := (Finset.card_image_of_injective _ hinj).symm
        _ ≤ (Finset.univ.filter (fun f : ↥S → Fin 4 => good f L)).card := Finset.card_le_card hsub
    have hadd : (S \ P).card + 4 = S.card := by
      rw [← hPcard]
      exact Finset.card_sdiff_add_card_eq_card hPsub
    have hcards : Fintype.card (↥S → Fin 4) = 256 * Fintype.card (↥(S \ P) → Fin 4) := by
      simp only [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
      rw [← hadd, pow_add]
      norm_num
      ring
    omega
  have hsum :
      A.card * Fintype.card (↥S → Fin 4) ≤
        ∑ f : ↥S → Fin 4, 256 * (A.filter (fun L => good f L)).card := by
    calc A.card * Fintype.card (↥S → Fin 4)
        = ∑ _L ∈ A, Fintype.card (↥S → Fin 4) := by simp
      _ ≤ ∑ L ∈ A, 256 * (Finset.univ.filter (fun f : ↥S → Fin 4 => good f L)).card :=
          Finset.sum_le_sum fun L hL => hL_cnt L hL
      _ = 256 * ∑ L ∈ A, (Finset.univ.filter (fun f : ↥S → Fin 4 => good f L)).card := by
          rw [Finset.mul_sum]
      _ = 256 * ∑ f ∈ (Finset.univ : Finset (↥S → Fin 4)), (A.filter (fun L => good f L)).card := by
          congr 1
          exact Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun L f => good f L)
      _ = ∑ f : ↥S → Fin 4, 256 * (A.filter (fun L => good f L)).card := by
          rw [Finset.mul_sum]
  have hex : ∃ f : ↥S → Fin 4, A.card ≤ 256 * (A.filter (fun L => good f L)).card := by
    by_contra h
    push Not at h
    have hlt : ∑ f : ↥S → Fin 4, 256 * (A.filter (fun L => good f L)).card <
        ∑ _f : ↥S → Fin 4, A.card :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun f _ => h f)
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hlt
    rw [mul_comm (Fintype.card _)] at hlt
    omega
  obtain ⟨f, hf⟩ := hex
  have hdisj : ∀ i j : Fin 4, i ≠ j → Disjoint (part f i) (part f j) := by
    intro i j hij
    refine Finset.disjoint_left.mpr fun p hp1 hp2 => ?_
    obtain ⟨_, _, h1⟩ := Finset.mem_filter.mp hp1
    obtain ⟨_, _, h2⟩ := Finset.mem_filter.mp hp2
    exact hij (h1.symm.trans h2)
  refine ⟨part f 0, part f 1, part f 2, part f 3,
    Finset.filter_subset _ S, Finset.filter_subset _ S,
    Finset.filter_subset _ S, Finset.filter_subset _ S,
    hdisj 0 1 (by decide), hdisj 0 2 (by decide), hdisj 0 3 (by decide),
    hdisj 1 2 (by decide), hdisj 1 3 (by decide), hdisj 2 3 (by decide),
    A.filter (fun L => good f L), Finset.filter_subset _ A, hf, ?_⟩
  intro L hL
  exact (Finset.mem_filter.mp hL).2



theorem main : OMA.R_Erdos101_erdos_101_R6_H2_R1.H1 := by
  intro η hη
  refine ⟨η / 256, by positivity, 0, ?_⟩
  intro A Q _ _ hQ4 hQcard
  obtain ⟨A0, A1, A2, A3, h0, h1, h2, h3, d01, d02, d03, d12, d13, d23, B, hBQ, hB, hBr⟩ :=
    exists_rainbow_4 (fun (a q : ℝ²) => q 1 = a 0 * q 0 - a 1) (S := A) (A := Q) hQ4
  refine ⟨A0, A1, A2, A3, B, h0, h1, h2, h3, hBQ, d01, d02, d03, d12, d13, d23, ?_, hBr⟩
  have : (Q.card : ℝ) ≤ 256 * B.card := by exact_mod_cast hB
  calc η / 256 * (A.card : ℝ) ^ 2 = (η * (A.card : ℝ) ^ 2) / 256 := by ring
    _ ≤ (Q.card : ℝ) / 256 := by gcongr
    _ ≤ (B.card : ℝ) := by linarith

end OMAProofR6H2R1H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R6_H2_R1.H1 := OMAProofR6H2R1H1.main
