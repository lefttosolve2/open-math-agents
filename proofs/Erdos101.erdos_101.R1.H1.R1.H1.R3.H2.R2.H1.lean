import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R3_H2_R2
import Mathlib

/-!
# Proofs of `H1` and `H2` for `Erdos101.erdos_101.R1.H1.R1.H1.R3.H2.R2`
Three-coloring rainbow extraction (`≤ 27×`) and iterative minimum-degree core peeling.
Credit: @DPS0340
-/

namespace ScratchR1H1R1H1R3H2R2

open EuclideanGeometry MvPolynomial
open scoped BigOperators Classical

theorem h1 :
    ∀ U : Finset ℝ², ∀ A : Finset (AffineSubspace ℝ ℝ²),
      (∀ L ∈ A, ∃ p₁ ∈ U, ∃ p₂ ∈ U, ∃ p₃ ∈ U,
        p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ ∧ L = line[ℝ, p₁, p₂] ∧ p₃ ∈ L) →
      ∃ W1 W2 W3 : Finset ℝ²,
        W1 ⊆ U ∧ W2 ⊆ U ∧ W3 ⊆ U ∧
        Disjoint W1 W2 ∧ Disjoint W1 W3 ∧ Disjoint W2 W3 ∧
        ∃ A1 ⊆ A, A.card ≤ 27 * A1.card ∧
          ∀ L ∈ A1, (W1.filter (fun p => p ∈ L)).Nonempty ∧
            (W2.filter (fun p => p ∈ L)).Nonempty ∧
            (W3.filter (fun p => p ∈ L)).Nonempty := by
  intro U A hA
  let Col := U → Fin 3
  have hCol_ne : (Finset.univ : Finset Col).Nonempty := ⟨fun _ => 0, Finset.mem_univ _⟩
  let cls (c : Col) (k : Fin 3) : Finset ℝ² :=
    (U.attach.filter (fun x => c x = k)).image Subtype.val
  have hcls_mem : ∀ c k x, x ∈ cls c k ↔ ∃ hx : x ∈ U, c ⟨x, hx⟩ = k := by
    intro c k x
    simp only [cls, Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and]
    exact ⟨fun ⟨⟨y, hy⟩, hcy, hyx⟩ => hyx ▸ ⟨hy, hcy⟩, fun ⟨hx, hcx⟩ => ⟨⟨x, hx⟩, hcx, rfl⟩⟩
  let wit : ∀ L ∈ A, Fin 3 ↪ U := fun L hL => by
    have h1s := Classical.choose_spec (hA L hL)
    have h2s := Classical.choose_spec h1s.2
    have h3s := Classical.choose_spec h2s.2
    let p1 : U := ⟨Classical.choose (hA L hL), h1s.1⟩
    let p2 : U := ⟨Classical.choose h1s.2, h2s.1⟩
    let p3 : U := ⟨Classical.choose h2s.2, h3s.1⟩
    refine ⟨![p1, p2, p3], ?_⟩
    intro i j hij
    have hval := congrArg Subtype.val hij
    have h12 : (p1 : ℝ²) ≠ (p2 : ℝ²) := h3s.2.1
    have h13 : (p1 : ℝ²) ≠ (p3 : ℝ²) := h3s.2.2.1
    have h23 : (p2 : ℝ²) ≠ (p3 : ℝ²) := h3s.2.2.2.1
    fin_cases i <;> fin_cases j <;> dsimp only at hval ⊢
    all_goals first
      | rfl
      | exact absurd hval h12
      | exact absurd hval.symm h12
      | exact absurd hval h13
      | exact absurd hval.symm h13
      | exact absurd hval h23
      | exact absurd hval.symm h23
  have hwit_on : ∀ L (hL : L ∈ A) (i : Fin 3), ((wit L hL i : U) : ℝ²) ∈ L := by
    intro L hL i
    have h1s := Classical.choose_spec (hA L hL)
    have h2s := Classical.choose_spec h1s.2
    have h3s := Classical.choose_spec h2s.2
    have hLeq : L = line[ℝ, Classical.choose (hA L hL), Classical.choose h1s.2] := h3s.2.2.2.2.1
    have hp3L : Classical.choose h2s.2 ∈ L := h3s.2.2.2.2.2
    fin_cases i
    · change Classical.choose (hA L hL) ∈ L
      exact (SetLike.ext_iff.mp hLeq _).mpr (left_mem_affineSpan_pair _ _ _)
    · change Classical.choose h1s.2 ∈ L
      exact (SetLike.ext_iff.mp hLeq _).mpr (right_mem_affineSpan_pair _ _ _)
    · exact hp3L
  let goodLine (c : Col) (L : AffineSubspace ℝ ℝ²) : Prop :=
    ∃ hL : L ∈ A, ∀ i : Fin 3, c (wit L hL i) = i
  have hper_L : ∀ L ∈ A,
      Fintype.card Col ≤ 27 * (Finset.univ.filter (fun c : Col => goodLine c L)).card := by
    intro L hL
    let w := wit L hL
    let paint : Col → Col := fun c x =>
      if h : ∃ i : Fin 3, w i = x then Classical.choose h else c x
    have hpainted : ∀ c i, paint c (w i) = i := by
      intro c i
      have h : ∃ j : Fin 3, w j = w i := ⟨i, rfl⟩
      change (if h' : ∃ j : Fin 3, w j = w i then Classical.choose h' else c (w i)) = i
      rw [dif_pos h]
      exact w.injective (Classical.choose_spec h)
    let encode : Col → Col × (Fin 3 → Fin 3) := fun c => (paint c, fun i => c (w i))
    have hinj : Function.Injective encode := by
      intro c₁ c₂ heq
      have hp1 : paint c₁ = paint c₂ := congrArg Prod.fst heq
      have hp2 : (fun i => c₁ (w i)) = (fun i => c₂ (w i)) := congrArg Prod.snd heq
      funext x
      by_cases hx : ∃ i : Fin 3, w i = x
      · obtain ⟨i, rfl⟩ := hx; exact congrFun hp2 i
      · have hfx := congrFun hp1 x
        simp only [paint, dif_neg hx] at hfx
        exact hfx
    have himg : Finset.univ.image encode ⊆
        (Finset.univ.filter (fun c : Col => goodLine c L)) ×ˢ (Finset.univ : Finset (Fin 3 → Fin 3)) := by
      intro q hq
      obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hq
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hL, hpainted c⟩, Finset.mem_univ _⟩
    have hle := Finset.card_le_card himg
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Finset.card_product, Finset.card_univ] at hle
    have h33 : Fintype.card (Fin 3 → Fin 3) = 27 := by
      rw [Fintype.card_fun, Fintype.card_fin]; norm_num
    rw [h33] at hle
    linarith
  have hsum_le : Fintype.card Col * A.card ≤
      27 * ∑ c : Col, (A.filter (goodLine c)).card := by
    calc Fintype.card Col * A.card
        = ∑ _L ∈ A, Fintype.card Col := by simp [mul_comm]
      _ ≤ ∑ L ∈ A, 27 * (Finset.univ.filter (fun c : Col => goodLine c L)).card :=
          Finset.sum_le_sum fun L hL => hper_L L hL
      _ = 27 * ∑ L ∈ A, (Finset.univ.filter (fun c : Col => goodLine c L)).card := by
          rw [Finset.mul_sum]
      _ = 27 * ∑ c : Col, (A.filter (goodLine c)).card := by
          congr 1; simp only [Finset.card_filter]; exact Finset.sum_comm
  have hex : ∃ c : Col, A.card ≤ 27 * (A.filter (goodLine c)).card := by
    by_contra hall
    push Not at hall
    have hlt : 27 * ∑ c : Col, (A.filter (goodLine c)).card < Fintype.card Col * A.card := by
      calc 27 * ∑ c : Col, (A.filter (goodLine c)).card
          = ∑ c : Col, 27 * (A.filter (goodLine c)).card := by rw [Finset.mul_sum]
        _ < ∑ _c ∈ (Finset.univ : Finset Col), A.card :=
            Finset.sum_lt_sum_of_nonempty hCol_ne (fun c _ => hall c)
        _ = Fintype.card Col * A.card := by simp
    omega
  obtain ⟨c, hc⟩ := hex
  have hcls_sub : ∀ k, cls c k ⊆ U := fun k x hx => (hcls_mem c k x).mp hx |>.1
  have hcls_disj : ∀ i j : Fin 3, i ≠ j → Disjoint (cls c i) (cls c j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro x hxi hxj
    obtain ⟨_, h1⟩ := (hcls_mem c i x).mp hxi
    obtain ⟨_, h2⟩ := (hcls_mem c j x).mp hxj
    exact hij (h1.symm.trans h2)
  refine ⟨cls c 0, cls c 1, cls c 2, hcls_sub 0, hcls_sub 1, hcls_sub 2,
    hcls_disj 0 1 (by decide), hcls_disj 0 2 (by decide), hcls_disj 1 2 (by decide),
    A.filter (goodLine c), Finset.filter_subset _ _, hc, ?_⟩
  intro L hL
  obtain ⟨hLA, _, hgood⟩ := Finset.mem_filter.mp hL
  refine ⟨⟨((wit L hLA 0 : U) : ℝ²), Finset.mem_filter.mpr
      ⟨(hcls_mem c 0 _).mpr ⟨(wit L hLA 0).2, hgood 0⟩, hwit_on L hLA 0⟩⟩,
    ⟨((wit L hLA 1 : U) : ℝ²), Finset.mem_filter.mpr
      ⟨(hcls_mem c 1 _).mpr ⟨(wit L hLA 1).2, hgood 1⟩, hwit_on L hLA 1⟩⟩,
    ⟨((wit L hLA 2 : U) : ℝ²), Finset.mem_filter.mpr
      ⟨(hcls_mem c 2 _).mpr ⟨(wit L hLA 2).2, hgood 2⟩, hwit_on L hLA 2⟩⟩⟩

theorem h2 :
    ∀ ρ : ℝ, 0 < ρ → ∀ W W1 W2 W3 : Finset ℝ²,
      W1 ⊆ W → W2 ⊆ W → W3 ⊆ W →
      Disjoint W1 W2 → Disjoint W1 W3 → Disjoint W2 W3 →
      ∀ A1 : Finset (AffineSubspace ℝ ℝ²), ρ * (W.card : ℝ) ^ 2 ≤ (A1.card : ℝ) →
        (∀ L ∈ A1, (W1.filter (fun p => p ∈ L)).Nonempty ∧
          (W2.filter (fun p => p ∈ L)).Nonempty ∧
          (W3.filter (fun p => p ∈ L)).Nonempty) →
        ∃ U1 ⊆ W1, ∃ U2 ⊆ W2, ∃ U3 ⊆ W3, ∃ A2 ⊆ A1,
          (ρ / 2) * (W.card : ℝ) ^ 2 ≤ (A2.card : ℝ) ∧
          (∀ L ∈ A2, (U1.filter (fun p => p ∈ L)).Nonempty ∧
            (U2.filter (fun p => p ∈ L)).Nonempty ∧
            (U3.filter (fun p => p ∈ L)).Nonempty) ∧
          ∀ p ∈ U1 ∪ U2 ∪ U3, (ρ / 6) * (W.card : ℝ) ≤ ((A2.filter (fun L => p ∈ L)).card : ℝ) := by
  intro ρ hρ W W1 W2 W3 hW1 hW2 hW3 hd12 hd13 hd23 A1 hA1card hA1meet
  let τ : ℝ := (ρ / 6) * (W.card : ℝ)
  have hτ : 0 ≤ τ := by positivity
  have hpeel : ∀ m : ℕ, ∀ X1 X2 X3 : Finset ℝ²,
      X1.card + X2.card + X3.card = m →
      ∀ A : Finset (AffineSubspace ℝ ℝ²),
        (∀ L ∈ A, (X1.filter (fun p => p ∈ L)).Nonempty ∧
          (X2.filter (fun p => p ∈ L)).Nonempty ∧
          (X3.filter (fun p => p ∈ L)).Nonempty) →
        ∃ U1 ⊆ X1, ∃ U2 ⊆ X2, ∃ U3 ⊆ X3, ∃ B ⊆ A,
          (A.card : ℝ) - (m : ℝ) * τ ≤ (B.card : ℝ) ∧
          (∀ L ∈ B, (U1.filter (fun p => p ∈ L)).Nonempty ∧
            (U2.filter (fun p => p ∈ L)).Nonempty ∧
            (U3.filter (fun p => p ∈ L)).Nonempty) ∧
          ∀ p ∈ U1 ∪ U2 ∪ U3, τ ≤ ((B.filter (fun L => p ∈ L)).card : ℝ) := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro X1 X2 X3 hm A hAm
      by_cases hall : ∀ p ∈ X1 ∪ X2 ∪ X3, τ ≤ ((A.filter (fun L => p ∈ L)).card : ℝ)
      · refine ⟨X1, Finset.Subset.refl _, X2, Finset.Subset.refl _, X3, Finset.Subset.refl _,
          A, Finset.Subset.refl _, ?_, hAm, hall⟩
        have hm0 : (0 : ℝ) ≤ (m : ℝ) * τ := by positivity
        linarith
      · push Not at hall
        obtain ⟨p, hpU, hpdeg⟩ := hall
        let A' := A.filter (fun L => p ∉ L)
        let X1' := X1.erase p
        let X2' := X2.erase p
        let X3' := X3.erase p
        have hA'drop : (A.card : ℝ) - τ ≤ (A'.card : ℝ) := by
          have hsplit := Finset.card_filter_add_card_filter_not (s := A) (p := fun L => p ∈ L)
          have hreal : ((A.filter (fun L => p ∈ L)).card : ℝ) + (A'.card : ℝ) = (A.card : ℝ) := by
            exact_mod_cast hsplit
          linarith
        have hlt : X1'.card + X2'.card + X3'.card < m := by
          have h1 : X1'.card ≤ X1.card := Finset.card_erase_le
          have h2 : X2'.card ≤ X2.card := Finset.card_erase_le
          have h3 : X3'.card ≤ X3.card := Finset.card_erase_le
          simp only [Finset.mem_union] at hpU
          rcases hpU with (h | h) | h
          · have : X1'.card < X1.card := Finset.card_erase_lt_of_mem h; omega
          · have : X2'.card < X2.card := Finset.card_erase_lt_of_mem h; omega
          · have : X3'.card < X3.card := Finset.card_erase_lt_of_mem h; omega
        have hAm' : ∀ L ∈ A', (X1'.filter (fun q => q ∈ L)).Nonempty ∧
            (X2'.filter (fun q => q ∈ L)).Nonempty ∧
            (X3'.filter (fun q => q ∈ L)).Nonempty := by
          intro L hL
          obtain ⟨hLA, hpL⟩ := Finset.mem_filter.mp hL
          have hf : ∀ X : Finset ℝ², (X.erase p).filter (fun q => q ∈ L) =
              X.filter (fun q => q ∈ L) := by
            intro X; ext q; simp only [Finset.mem_filter, Finset.mem_erase]
            exact ⟨fun ⟨⟨_, hqX⟩, hqL⟩ => ⟨hqX, hqL⟩,
              fun ⟨hqX, hqL⟩ => ⟨⟨fun hqp => hpL (hqp ▸ hqL), hqX⟩, hqL⟩⟩
          rw [hf X1, hf X2, hf X3]
          exact hAm L hLA
        obtain ⟨U1, hU1, U2, hU2, U3, hU3, B, hBA', hBcard, hBm, hBdeg⟩ :=
          ih (X1'.card + X2'.card + X3'.card) hlt X1' X2' X3' rfl A' hAm'
        refine ⟨U1, hU1.trans (Finset.erase_subset _ _),
          U2, hU2.trans (Finset.erase_subset _ _),
          U3, hU3.trans (Finset.erase_subset _ _),
          B, hBA'.trans (Finset.filter_subset _ _), ?_, hBm, hBdeg⟩
        have hm' : ((X1'.card + X2'.card + X3'.card : ℕ) : ℝ) + 1 ≤ (m : ℝ) := by
          exact_mod_cast hlt
        nlinarith
  obtain ⟨U1, hU1, U2, hU2, U3, hU3, A2, hA2A1, hA2card, hA2m, hA2deg⟩ :=
    hpeel (W1.card + W2.card + W3.card) W1 W2 W3 rfl A1 hA1meet
  have hsum_le : W1.card + W2.card + W3.card ≤ 3 * W.card := by
    have h1 := Finset.card_le_card hW1
    have h2 := Finset.card_le_card hW2
    have h3 := Finset.card_le_card hW3
    omega
  have hWreal : ((W1.card + W2.card + W3.card : ℕ) : ℝ) ≤ 3 * (W.card : ℝ) := by
    exact_mod_cast hsum_le
  have hsub : ((W1.card + W2.card + W3.card : ℕ) : ℝ) * τ ≤ (3 * (W.card : ℝ)) * τ :=
    mul_le_mul_of_nonneg_right hWreal hτ
  have h3tau : (3 * (W.card : ℝ)) * τ = (ρ / 2) * (W.card : ℝ) ^ 2 := by
    dsimp only [τ]; ring
  exact ⟨U1, hU1, U2, hU2, U3, hU3, A2, hA2A1, by linarith, hA2m, hA2deg⟩

end ScratchR1H1R1H1R3H2R2

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R3_H2_R2.H1 := ScratchR1H1R1H1R3H2R2.h1
