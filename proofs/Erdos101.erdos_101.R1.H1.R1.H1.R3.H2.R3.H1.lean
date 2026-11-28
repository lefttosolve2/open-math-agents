import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R3_H2_R3
import Mathlib

/-!
# Proofs of `H1` and `H2` for `Erdos101.erdos_101.R1.H1.R1.H1.R3.H2.R3`
Twelve-color anchor role assignment (`≤ 12^12×`), Cauchy-Schwarz cubic cherry energy,
and heavy-point line retention.
Credit: @DPS0340
-/

namespace ScratchR1H1R1H1R3H2R3

open EuclideanGeometry MvPolynomial
open scoped BigOperators Classical

theorem h1 :
    ∀ B : Finset ℝ², ∀ A : Finset (AffineSubspace ℝ ℝ²),
      ∀ w : AffineSubspace ℝ ℝ² → Fin 12 → ℝ²,
        (∀ L ∈ A, Function.Injective (w L) ∧ ∀ i : Fin 12, w L i ∈ B) →
        ∃ χ : ℝ² → Fin 12,
          A.card ≤ 12 ^ 12 * (A.filter (fun L => ∀ i : Fin 12, χ (w L i) = i)).card := by
  intro B A w hw
  let Col := B → Fin 12
  have hCol_ne : (Finset.univ : Finset Col).Nonempty := ⟨fun _ => 0, Finset.mem_univ _⟩
  let ext (c : Col) : ℝ² → Fin 12 := fun x => if hx : x ∈ B then c ⟨x, hx⟩ else 0
  let goodLine (c : Col) (L : AffineSubspace ℝ ℝ²) : Prop :=
    L ∈ A ∧ ∀ i : Fin 12, ext c (w L i) = i
  have hper_L : ∀ L ∈ A,
      Fintype.card Col ≤ 12 ^ 12 * (Finset.univ.filter (fun c : Col => goodLine c L)).card := by
    intro L hL
    obtain ⟨hinjL, hmemL⟩ := hw L hL
    let wB : Fin 12 → B := fun i => ⟨w L i, hmemL i⟩
    have hwB_inj : Function.Injective wB := fun i j hij => hinjL (congrArg Subtype.val hij)
    let paint : Col → Col := fun c x =>
      if h : ∃ i : Fin 12, wB i = x then Classical.choose h else c x
    have hpainted : ∀ c i, paint c (wB i) = i := by
      intro c i
      have h : ∃ j : Fin 12, wB j = wB i := ⟨i, rfl⟩
      change (if h' : ∃ j : Fin 12, wB j = wB i then Classical.choose h' else c (wB i)) = i
      rw [dif_pos h]
      exact hwB_inj (Classical.choose_spec h)
    let encode : Col → Col × (Fin 12 → Fin 12) := fun c => (paint c, fun i => c (wB i))
    have hinj : Function.Injective encode := by
      intro c₁ c₂ heq
      have hp1 : paint c₁ = paint c₂ := congrArg Prod.fst heq
      have hp2 : (fun i => c₁ (wB i)) = (fun i => c₂ (wB i)) := congrArg Prod.snd heq
      funext x
      by_cases hx : ∃ i : Fin 12, wB i = x
      · obtain ⟨i, rfl⟩ := hx; exact congrFun hp2 i
      · have hfx := congrFun hp1 x
        simp only [paint, dif_neg hx] at hfx
        exact hfx
    have himg : Finset.univ.image encode ⊆
        (Finset.univ.filter (fun c : Col => goodLine c L)) ×ˢ (Finset.univ : Finset (Fin 12 → Fin 12)) := by
      intro q hq
      obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hq
      refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hL, ?_⟩, Finset.mem_univ _⟩
      intro i
      simp only [ext, dif_pos (hmemL i)]
      exact hpainted c i
    have hle := Finset.card_le_card himg
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Finset.card_product, Finset.card_univ] at hle
    have h12 : Fintype.card (Fin 12 → Fin 12) = 12 ^ 12 := by
      rw [Fintype.card_fun, Fintype.card_fin]
    rw [h12] at hle
    linarith
  have hsum_le : Fintype.card Col * A.card ≤
      12 ^ 12 * ∑ c : Col, (A.filter (fun L => ∀ i : Fin 12, ext c (w L i) = i)).card := by
    calc Fintype.card Col * A.card
        = ∑ _L ∈ A, Fintype.card Col := by simp [mul_comm]
      _ ≤ ∑ L ∈ A, 12 ^ 12 * (Finset.univ.filter (fun c : Col => goodLine c L)).card :=
          Finset.sum_le_sum fun L hL => hper_L L hL
      _ = 12 ^ 12 * ∑ L ∈ A, (Finset.univ.filter (fun c : Col => goodLine c L)).card := by
          rw [Finset.mul_sum]
      _ = 12 ^ 12 * ∑ c : Col, (A.filter (goodLine c)).card := by
          congr 1; simp only [Finset.card_filter]; exact Finset.sum_comm
      _ = 12 ^ 12 * ∑ c : Col, (A.filter (fun L => ∀ i : Fin 12, ext c (w L i) = i)).card := by
          congr 1
          refine Finset.sum_congr rfl fun c _ => ?_
          congr 1
          ext L
          simp only [Finset.mem_filter, goodLine]
          tauto
  have hex : ∃ c : Col, A.card ≤ 12 ^ 12 * (A.filter (fun L => ∀ i : Fin 12, ext c (w L i) = i)).card := by
    by_contra hall
    push Not at hall
    have hlt : 12 ^ 12 * ∑ c : Col, (A.filter (fun L => ∀ i : Fin 12, ext c (w L i) = i)).card <
        Fintype.card Col * A.card := by
      calc 12 ^ 12 * ∑ c : Col, (A.filter (fun L => ∀ i : Fin 12, ext c (w L i) = i)).card
          = ∑ c : Col, 12 ^ 12 * (A.filter (fun L => ∀ i : Fin 12, ext c (w L i) = i)).card := by
              rw [Finset.mul_sum]
        _ < ∑ _c ∈ (Finset.univ : Finset Col), A.card :=
            Finset.sum_lt_sum_of_nonempty hCol_ne (fun c _ => hall c)
        _ = Fintype.card Col * A.card := by simp
    omega
  obtain ⟨c, hc⟩ := hex
  exact ⟨ext c, hc⟩

theorem h2 :
    ∀ ρ : ℝ, 0 < ρ → ∀ W U : Finset ℝ², U ⊆ W →
      ∀ A : Finset (AffineSubspace ℝ ℝ²), ρ * (W.card : ℝ) ^ 2 ≤ (A.card : ℝ) →
        (∀ L ∈ A, 3 ≤ (U.filter (fun p => p ∈ L)).card) →
        (9 * ρ ^ 2) * (W.card : ℝ) ^ 3 ≤
          ∑ p ∈ U, ((A.filter (fun L => p ∈ L)).card : ℝ) ^ 2 ∧
        ∃ Uhi ⊆ U, ∃ Ahi ⊆ A,
          (2 * ρ / 3) * (W.card : ℝ) ^ 2 ≤ (Ahi.card : ℝ) ∧
          (∀ p ∈ Uhi, ρ * (W.card : ℝ) ≤ ((A.filter (fun L => p ∈ L)).card : ℝ)) ∧
          ∀ L ∈ Ahi, ∃ p ∈ Uhi, p ∈ L := by
  intro ρ hρ W U hUW A hAcard hA3
  have hinc : 3 * A.card ≤ ∑ p ∈ U, (A.filter (fun L => p ∈ L)).card := by
    calc 3 * A.card
        = ∑ _L ∈ A, 3 := by simp [mul_comm]
      _ ≤ ∑ L ∈ A, (U.filter (fun p => p ∈ L)).card := Finset.sum_le_sum fun L hL => hA3 L hL
      _ = ∑ L ∈ A, ∑ p ∈ U, (if p ∈ L then 1 else 0) := by
          refine Finset.sum_congr rfl fun L _ => by rw [Finset.card_filter]
      _ = ∑ p ∈ U, ∑ L ∈ A, (if p ∈ L then 1 else 0) := Finset.sum_comm
      _ = ∑ p ∈ U, (A.filter (fun L => p ∈ L)).card := by
          refine Finset.sum_congr rfl fun p _ => by rw [Finset.card_filter]
  have hU_le_W : (U.card : ℝ) ≤ (W.card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hUW)
  constructor
  · by_cases hW0 : W.card = 0
    · rw [hW0]; simp; positivity
    have hWpos : (0 : ℝ) < (W.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hW0)
    have hincR : 3 * (A.card : ℝ) ≤ ∑ p ∈ U, ((A.filter (fun L => p ∈ L)).card : ℝ) := by
      exact_mod_cast hinc
    have h3rho : 3 * ρ * (W.card : ℝ) ^ 2 ≤ ∑ p ∈ U, ((A.filter (fun L => p ∈ L)).card : ℝ) := by
      linarith
    have hcs : (∑ p ∈ U, ((A.filter (fun L => p ∈ L)).card : ℝ)) ^ 2 ≤
        (U.card : ℝ) * ∑ p ∈ U, ((A.filter (fun L => p ∈ L)).card : ℝ) ^ 2 := by
      simpa using sq_sum_le_card_mul_sum_sq (s := U) (f := fun p => ((A.filter (fun L => p ∈ L)).card : ℝ))
    have hsq_nn : 0 ≤ ∑ p ∈ U, ((A.filter (fun L => p ∈ L)).card : ℝ) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hWcs : (3 * ρ * (W.card : ℝ) ^ 2) ^ 2 ≤
        (W.card : ℝ) * ∑ p ∈ U, ((A.filter (fun L => p ∈ L)).card : ℝ) ^ 2 := by
      have h1 : (3 * ρ * (W.card : ℝ) ^ 2) ^ 2 ≤
          (∑ p ∈ U, ((A.filter (fun L => p ∈ L)).card : ℝ)) ^ 2 := by
        have hpos : 0 ≤ 3 * ρ * (W.card : ℝ) ^ 2 := by positivity
        nlinarith
      have h2 : (U.card : ℝ) * ∑ p ∈ U, ((A.filter (fun L => p ∈ L)).card : ℝ) ^ 2 ≤
          (W.card : ℝ) * ∑ p ∈ U, ((A.filter (fun L => p ∈ L)).card : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right hU_le_W hsq_nn
      linarith
    nlinarith
  · let Uhi := U.filter (fun p => ρ * (W.card : ℝ) ≤ ((A.filter (fun L => p ∈ L)).card : ℝ))
    let Ahi := A.filter (fun L => ∃ p ∈ Uhi, p ∈ L)
    let Alo := A.filter (fun L => ¬ ∃ p ∈ Uhi, p ∈ L)
    let Ulo := U.filter (fun p => ¬ (ρ * (W.card : ℝ) ≤ ((A.filter (fun L => p ∈ L)).card : ℝ)))
    refine ⟨Uhi, Finset.filter_subset _ _, Ahi, Finset.filter_subset _ _, ?_,
      fun p hp => (Finset.mem_filter.mp hp).2, fun L hL => (Finset.mem_filter.mp hL).2⟩
    have hAlo_inc : 3 * Alo.card ≤ ∑ p ∈ Ulo, (A.filter (fun L => p ∈ L)).card := by
      calc 3 * Alo.card
          = ∑ _L ∈ Alo, 3 := by simp [mul_comm]
        _ ≤ ∑ L ∈ Alo, (Ulo.filter (fun p => p ∈ L)).card := by
            refine Finset.sum_le_sum fun L hL => ?_
            obtain ⟨hLA, hLno⟩ := Finset.mem_filter.mp hL
            have hsub : U.filter (fun p => p ∈ L) ⊆ Ulo.filter (fun p => p ∈ L) := by
              intro p hp
              obtain ⟨hpU, hpL⟩ := Finset.mem_filter.mp hp
              refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hpU, ?_⟩, hpL⟩
              intro hdeg
              exact hLno ⟨p, Finset.mem_filter.mpr ⟨hpU, hdeg⟩, hpL⟩
            exact le_trans (hA3 L hLA) (Finset.card_le_card hsub)
        _ = ∑ L ∈ Alo, ∑ p ∈ Ulo, (if p ∈ L then 1 else 0) := by
            refine Finset.sum_congr rfl fun L _ => by rw [Finset.card_filter]
        _ = ∑ p ∈ Ulo, ∑ L ∈ Alo, (if p ∈ L then 1 else 0) := Finset.sum_comm
        _ = ∑ p ∈ Ulo, (Alo.filter (fun L => p ∈ L)).card := by
            refine Finset.sum_congr rfl fun p _ => by rw [Finset.card_filter]
        _ ≤ ∑ p ∈ Ulo, (A.filter (fun L => p ∈ L)).card := by
            refine Finset.sum_le_sum fun p _ => Finset.card_le_card fun L hL => by
              obtain ⟨hLlo, hpL⟩ := Finset.mem_filter.mp hL
              exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hLlo).1, hpL⟩
    have hAlo_real : 3 * (Alo.card : ℝ) ≤ ∑ p ∈ Ulo, ((A.filter (fun L => p ∈ L)).card : ℝ) := by
      exact_mod_cast hAlo_inc
    have hUlo_sum : ∑ p ∈ Ulo, ((A.filter (fun L => p ∈ L)).card : ℝ) ≤ ρ * (W.card : ℝ) ^ 2 := by
      calc ∑ p ∈ Ulo, ((A.filter (fun L => p ∈ L)).card : ℝ)
          ≤ ∑ _p ∈ Ulo, (ρ * (W.card : ℝ)) := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hlt := (Finset.mem_filter.mp hp).2
            linarith
        _ = (Ulo.card : ℝ) * (ρ * (W.card : ℝ)) := by simp
        _ ≤ (W.card : ℝ) * (ρ * (W.card : ℝ)) := by
            have hle : (Ulo.card : ℝ) ≤ (W.card : ℝ) :=
              le_trans (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))) hU_le_W
            have hnn : 0 ≤ ρ * (W.card : ℝ) := by positivity
            exact mul_le_mul_of_nonneg_right hle hnn
        _ = ρ * (W.card : ℝ) ^ 2 := by ring
    have hsplit : (Ahi.card : ℝ) + (Alo.card : ℝ) = (A.card : ℝ) := by
      exact_mod_cast Finset.card_filter_add_card_filter_not (s := A) (p := fun L => ∃ p ∈ Uhi, p ∈ L)
    linarith

end ScratchR1H1R1H1R3H2R3

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R3_H2_R3.H1 := ScratchR1H1R1H1R3H2R3.h1
