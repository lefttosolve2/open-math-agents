import OMAReductions.R_Erdos101_erdos_101_R3_H2_R5

/-!
# Four-block anchor partitioning via uniform 4-coloring of B

For any four-point line `L ∈ A` of `U`, the four points `p_0, p_1, p_2, p_3 ∈ U ∩ L`
have pairwise disjoint 4-element witness sets `W(p_j) ⊆ B`, whose union `S16 ⊆ B`
has cardinality `16`. Any permutation `σ ∈ Equiv.Perm (Fin 4)` assigns a uniform color
`σ j` to all four elements of `W(p_j)` and leaves `B \ S16` free, yielding at least
`24 * 4^(|B| - 16)` good colorings `f : B → Fin 4` out of `4^|B| = 4^16 * 4^(|B| - 16)`.
Averaging over all 4-colorings of `B` extracts pairwise disjoint anchor blocks
`P 0, P 1, P 2, P 3 ⊆ B` and a subfamily `A' ⊆ A` of size at least `(3 / 536870912) * |A|`.
-/

open EuclideanGeometry
open scoped Classical

namespace Erdos101R3H2R5H1Proof

private lemma four_points {U : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (U : Set ℝ²)) :
    (U.filter (fun p => p ∈ L)).card = 4 := by
  have he : ((U.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ U := by
    ext p
    simp [and_comm]
  rw [← Set.ncard_coe_finset, he]
  exact hL.2

private lemma card_block_colorings (B : Finset ℝ²) (Q : Fin 4 → Finset ℝ²)
    (hQsub : ∀ j, Q j ⊆ B) (hQcard : ∀ j, (Q j).card = 4)
    (hQdisj : ∀ j1 j2, j1 ≠ j2 → Disjoint (Q j1) (Q j2)) :
    16 ≤ B.card ∧
    24 * 4 ^ (B.card - 16) ≤
      (Finset.univ.filter (fun f : B → Fin 4 =>
        ∀ i : Fin 4, (Finset.univ.filter (fun j : Fin 4 =>
          ∀ x ∈ Q j, ∃ h : x ∈ B, f ⟨x, h⟩ = i)).card = 1)).card := by
  let S16 : Finset ℝ² := Finset.univ.biUnion Q
  have hS16_sub : S16 ⊆ B := by
    intro x hx
    obtain ⟨j, _, hxj⟩ := Finset.mem_biUnion.mp hx
    exact hQsub j hxj
  have hS16_card : S16.card = 16 := by
    rw [Finset.card_biUnion (fun j1 _ j2 _ hne => hQdisj j1 j2 hne)]
    simp [hQcard]
  have hB16 : 16 ≤ B.card := hS16_card ▸ Finset.card_le_card hS16_sub
  let R : Finset ℝ² := B \ S16
  have hRcard : R.card = B.card - 16 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hS16_sub, hS16_card]
  have hidx_ex : ∀ x ∈ S16, ∃ j : Fin 4, x ∈ Q j := by
    intro x hx
    obtain ⟨j, _, hxj⟩ := Finset.mem_biUnion.mp hx
    exact ⟨j, hxj⟩
  have hidx_uniq : ∀ x (j1 j2 : Fin 4), x ∈ Q j1 → x ∈ Q j2 → j1 = j2 := by
    intro x j1 j2 h1 h2
    by_contra hne
    exact Finset.disjoint_left.mp (hQdisj j1 j2 hne) h1 h2
  let φ : Equiv.Perm (Fin 4) × (R → Fin 4) → (B → Fin 4) := fun ⟨σ, g⟩ ⟨x, hxB⟩ =>
    if hxS : x ∈ S16 then σ (hidx_ex x hxS).choose
    else g ⟨x, Finset.mem_sdiff.mpr ⟨hxB, hxS⟩⟩
  have hφ_Q : ∀ σ g (j : Fin 4) x (hxQ : x ∈ Q j),
      φ (σ, g) ⟨x, hQsub j hxQ⟩ = σ j := by
    intro σ g j x hxQ
    have hxS : x ∈ S16 := Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hxQ⟩
    simp only [φ, dif_pos hxS]
    have hj : (hidx_ex x hxS).choose = j := hidx_uniq x _ j (hidx_ex x hxS).choose_spec hxQ
    rw [hj]
  have hφ_inj : Function.Injective φ := by
    rintro ⟨σ1, g1⟩ ⟨σ2, g2⟩ heq
    have hσ : σ1 = σ2 := by
      refine Equiv.ext fun j => ?_
      obtain ⟨x, hxQ⟩ := Finset.card_pos.mp (by rw [hQcard j]; omega : 0 < (Q j).card)
      have h1 := congrFun heq ⟨x, hQsub j hxQ⟩
      rw [hφ_Q σ1 g1 j x hxQ, hφ_Q σ2 g2 j x hxQ] at h1
      exact h1
    have hg : g1 = g2 := by
      funext ⟨x, hxR⟩
      have hxB : x ∈ B := (Finset.mem_sdiff.mp hxR).1
      have hxNotS : x ∉ S16 := (Finset.mem_sdiff.mp hxR).2
      have h1 := congrFun heq ⟨x, hxB⟩
      simp only [φ, dif_neg hxNotS] at h1
      exact h1
    exact Prod.ext hσ hg
  have hφ_mem : ∀ z : Equiv.Perm (Fin 4) × (R → Fin 4),
      φ z ∈ Finset.univ.filter (fun f : B → Fin 4 =>
        ∀ i : Fin 4, (Finset.univ.filter (fun j : Fin 4 =>
          ∀ x ∈ Q j, ∃ h : x ∈ B, f ⟨x, h⟩ = i)).card = 1) := by
    rintro ⟨σ, g⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun i => ?_⟩
    have hfilt : Finset.univ.filter (fun j : Fin 4 =>
        ∀ x ∈ Q j, ∃ h : x ∈ B, φ (σ, g) ⟨x, h⟩ = i) = {σ.symm i} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hj
        obtain ⟨x, hxQ⟩ := Finset.card_pos.mp (by rw [hQcard j]; omega : 0 < (Q j).card)
        obtain ⟨_, hf⟩ := hj x hxQ
        rw [hφ_Q σ g j x hxQ] at hf
        apply σ.injective
        simpa using hf
      · rintro rfl x hxQ
        refine ⟨hQsub (σ.symm i) hxQ, ?_⟩
        rw [hφ_Q σ g (σ.symm i) x hxQ]
        simp
    rw [hfilt, Finset.card_singleton]
  have hle : Fintype.card (Equiv.Perm (Fin 4) × (R → Fin 4)) ≤
      (Finset.univ.filter (fun f : B → Fin 4 =>
        ∀ i : Fin 4, (Finset.univ.filter (fun j : Fin 4 =>
          ∀ x ∈ Q j, ∃ h : x ∈ B, f ⟨x, h⟩ = i)).card = 1)).card := by
    have himg : Finset.univ.image φ ⊆ Finset.univ.filter (fun f : B → Fin 4 =>
        ∀ i : Fin 4, (Finset.univ.filter (fun j : Fin 4 =>
          ∀ x ∈ Q j, ∃ h : x ∈ B, f ⟨x, h⟩ = i)).card = 1) := by
      intro f hf
      obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hf
      exact hφ_mem z
    calc Fintype.card (Equiv.Perm (Fin 4) × (R → Fin 4))
        = (Finset.univ : Finset (Equiv.Perm (Fin 4) × (R → Fin 4))).card := rfl
      _ = (Finset.univ.image φ).card := (Finset.card_image_of_injective _ hφ_inj).symm
      _ ≤ _ := Finset.card_le_card himg
  have hcard : Fintype.card (Equiv.Perm (Fin 4) × (R → Fin 4)) = 24 * 4 ^ (B.card - 16) := by
    rw [Fintype.card_prod, Fintype.card_perm, Fintype.card_fin, Fintype.card_fun,
        Fintype.card_fin, Fintype.card_coe, hRcard]
    norm_num [Nat.factorial]
  exact ⟨hB16, hcard ▸ hle⟩

end Erdos101R3H2R5H1Proof

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R5.H1 := by
  intro δ hδ
  let η : ℝ := 3 * δ / 536870912
  have hη : 0 < η := by positivity
  refine ⟨η, hη, 1, ?_⟩
  intro U B hU1 W hW A hAdense hA
  have hUpos : (0 : ℝ) < (U.card : ℝ) := by exact_mod_cast (show 0 < U.card by omega)
  have hAne : A.Nonempty := by
    have hpos : (0 : ℝ) < (A.card : ℝ) := lt_of_lt_of_le (by positivity) hAdense
    exact Finset.card_pos.mp (by exact_mod_cast hpos)
  let good : (B → Fin 4) → AffineSubspace ℝ ℝ² → Prop := fun f L =>
    ∀ i : Fin 4, (U.filter (fun p => p ∈ L ∧ ∀ x ∈ W p, ∃ h : x ∈ B, f ⟨x, h⟩ = i)).card = 1
  have hgood_line : ∀ L ∈ A,
      16 ≤ B.card ∧
      24 * 4 ^ (B.card - 16) ≤ (Finset.univ.filter (fun f : B → Fin 4 => good f L)).card := by
    intro L hL
    have hL4 := (hA L hL).1
    have hdisjL := (hA L hL).2
    let eP : U.filter (fun p => p ∈ L) ≃ Fin 4 :=
      Finset.equivFinOfCardEq (Erdos101R3H2R5H1Proof.four_points hL4)
    let Q : Fin 4 → Finset ℝ² := fun j => W (eP.symm j).1
    have hQsub : ∀ j, Q j ⊆ B := fun j => (hW _ (Finset.mem_filter.mp (eP.symm j).2).1).1
    have hQcard : ∀ j, (Q j).card = 4 := fun j => (hW _ (Finset.mem_filter.mp (eP.symm j).2).1).2
    have hQdisj : ∀ j1 j2, j1 ≠ j2 → Disjoint (Q j1) (Q j2) := by
      intro j1 j2 hne
      have hp1 := Finset.mem_filter.mp (eP.symm j1).2
      have hp2 := Finset.mem_filter.mp (eP.symm j2).2
      have hpne : (eP.symm j1).1 ≠ (eP.symm j2).1 := fun h => hne (eP.symm.injective (Subtype.ext h))
      exact hdisjL _ hp1.1 _ hp2.1 hp1.2 hp2.2 hpne
    obtain ⟨hB16, hcard_ge⟩ := Erdos101R3H2R5H1Proof.card_block_colorings B Q hQsub hQcard hQdisj
    refine ⟨hB16, hcard_ge.trans (Finset.card_le_card ?_)⟩
    intro f hf
    rw [Finset.mem_filter] at hf ⊢
    refine ⟨Finset.mem_univ _, fun i => ?_⟩
    have h1 := hf.2 i
    let S1 := Finset.univ.filter (fun j : Fin 4 => ∀ x ∈ Q j, ∃ h : x ∈ B, f ⟨x, h⟩ = i)
    let S2 := U.filter (fun p => p ∈ L ∧ ∀ x ∈ W p, ∃ h : x ∈ B, f ⟨x, h⟩ = i)
    have hbij : S1.image (fun j => (eP.symm j).1) = S2 := by
      ext p
      simp only [Finset.mem_image, S1, S2, Finset.mem_filter, Finset.mem_univ, true_and, Q]
      constructor
      · rintro ⟨j, hj, rfl⟩
        have hp := Finset.mem_filter.mp (eP.symm j).2
        exact ⟨hp.1, hp.2, hj⟩
      · rintro ⟨hpU, hpL, hWp⟩
        refine ⟨eP ⟨p, Finset.mem_filter.mpr ⟨hpU, hpL⟩⟩, ?_, ?_⟩
        · have heq : (eP.symm (eP ⟨p, Finset.mem_filter.mpr ⟨hpU, hpL⟩⟩)).1 = p :=
            congrArg Subtype.val (eP.symm_apply_apply _)
          simpa [heq] using hWp
        · exact congrArg Subtype.val (eP.symm_apply_apply _)
    have hinj : Function.Injective (fun j : Fin 4 => (eP.symm j).1) :=
      fun a b h => eP.symm.injective (Subtype.ext h)
    calc S2.card = (S1.image (fun j => (eP.symm j).1)).card := by rw [hbij]
      _ = S1.card := Finset.card_image_of_injective _ hinj
      _ = 1 := h1
  let F : Finset (B → Fin 4) := Finset.univ
  have hFne : F.Nonempty := ⟨fun _ => 0, Finset.mem_univ _⟩
  obtain ⟨L0, hL0⟩ := hAne
  have hB16 : 16 ≤ B.card := (hgood_line L0 hL0).1
  have hswap : (∑ f ∈ F, (A.filter (fun L => good f L)).card) =
      ∑ L ∈ A, (F.filter (fun f => good f L)).card :=
    Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun f L => good f L)
  have hsum_ge : A.card * (24 * 4 ^ (B.card - 16)) ≤
      ∑ f ∈ F, (A.filter (fun L => good f L)).card := by
    rw [hswap]
    calc A.card * (24 * 4 ^ (B.card - 16))
        = ∑ _L ∈ A, (24 * 4 ^ (B.card - 16)) := by simp
      _ ≤ ∑ L ∈ A, (F.filter (fun f => good f L)).card :=
          Finset.sum_le_sum fun L hL => (hgood_line L hL).2
  obtain ⟨f, _, hf_max⟩ := Finset.exists_max_image F (fun f => (A.filter (fun L => good f L)).card) hFne
  have hsum_le : (∑ g ∈ F, (A.filter (fun L => good g L)).card) ≤
      F.card * (A.filter (fun L => good f L)).card := by
    calc (∑ g ∈ F, (A.filter (fun L => good g L)).card)
        ≤ ∑ _g ∈ F, (A.filter (fun L => good f L)).card := Finset.sum_le_sum fun g hg => hf_max g hg
      _ = F.card * (A.filter (fun L => good f L)).card := by simp
  have hFcard : F.card = 4294967296 * 4 ^ (B.card - 16) := by
    have h1 : F.card = 4 ^ B.card := by simp [F]
    rw [h1]
    have hsplit : B.card = 16 + (B.card - 16) := by omega
    conv_lhs => rw [hsplit, pow_add]
    norm_num
  have hpow_pos : 0 < 4 ^ (B.card - 16) := by positivity
  have hA_le : 3 * A.card ≤ 536870912 * (A.filter (fun L => good f L)).card := by
    have h1 : A.card * (24 * 4 ^ (B.card - 16)) ≤
        (4294967296 * 4 ^ (B.card - 16)) * (A.filter (fun L => good f L)).card := by
      rw [← hFcard]
      exact hsum_ge.trans hsum_le
    have h2 : (8 * 4 ^ (B.card - 16)) * (3 * A.card) ≤
        (8 * 4 ^ (B.card - 16)) * (536870912 * (A.filter (fun L => good f L)).card) := by
      linarith
    exact Nat.le_of_mul_le_mul_left h2 (by positivity)
  let P : Fin 4 → Finset ℝ² := fun i => B.filter (fun x => ∃ h : x ∈ B, f ⟨x, h⟩ = i)
  refine ⟨P, fun i => Finset.filter_subset _ B, ?_, A.filter (fun L => good f L),
    Finset.filter_subset _ A, ?_, ?_⟩
  · intro i j hij
    refine Finset.disjoint_left.mpr fun x h1 h2 => ?_
    obtain ⟨_, _, hi⟩ := Finset.mem_filter.mp h1
    obtain ⟨_, _, hj⟩ := Finset.mem_filter.mp h2
    exact hij (hi.symm.trans hj)
  · have hA_leR : (3 : ℝ) * (A.card : ℝ) ≤ (536870912 : ℝ) * ((A.filter (fun L => good f L)).card : ℝ) := by
      exact_mod_cast hA_le
    dsimp [η]
    linarith
  · intro L hL i
    have hgoodL := (Finset.mem_filter.mp hL).2 i
    have heq : U.filter (fun p => p ∈ L ∧ W p ⊆ P i) =
        U.filter (fun p => p ∈ L ∧ ∀ x ∈ W p, ∃ h : x ∈ B, f ⟨x, h⟩ = i) := by
      ext p
      simp only [Finset.mem_filter, P, Finset.subset_iff]
      constructor
      · rintro ⟨hpU, hpL, hsub⟩
        exact ⟨hpU, hpL, fun x hx => (hsub hx).2⟩
      · rintro ⟨hpU, hpL, hfW⟩
        exact ⟨hpU, hpL, fun x hx => ⟨(hW p hpU).1 hx, hfW x hx⟩⟩
    rw [heq]
    exact hgoodL
