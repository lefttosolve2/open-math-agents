import OMAReductions.R_Erdos101_erdos_101_R2_H1_R4

/-!
# Tripartite collinear triple extraction on a high-degree core

Double counting incidences between `V` and its four-point lines yields at least
`(τ / 4) * |V|^2` four-point lines of `V`. Fixing a 3-point subset `U_L ⊆ V ∩ L`
on each four-point line `L`, averaging over all `3^|V|` colorings `f : V → Fin 3`
produces pairwise disjoint `V0, V1, V2 ⊆ V` and at least `(2/9) * (τ/4) * |V|^2 =
(τ / 18) * |V|^2` line-injective collinear triples in `V0 × V1 × V2`.
-/

open EuclideanGeometry
open scoped Classical

namespace Erdos101R2H1R4H1Proof

private lemma four_lines_finite (V : Finset ℝ²) :
    (linesWithPointsFor 4 (V : Set ℝ²)).Finite := by
  apply (V.finite_toSet.image2 (fun p q => line[ℝ, p, q]) V.finite_toSet).subset
  rintro L ⟨⟨p, hp, q, hq, _, he⟩, _⟩
  exact ⟨p, hp, q, hq, he⟩

private lemma four_points {V : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (V : Set ℝ²)) :
    (V.filter (fun p => p ∈ L)).card = 4 := by
  have he : ((V.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ V := by
    ext p
    simp [and_comm]
  rw [← Set.ncard_coe_finset, he]
  exact hL.2

private lemma card_rainbow3_colorings (V U : Finset ℝ²) (hUV : U ⊆ V) (hU : U.card = 3) :
    6 * 3 ^ (V.card - 3) ≤
      (Finset.univ.filter (fun f : V → Fin 3 =>
        ∀ i : Fin 3, (U.filter (fun p => ∃ h : p ∈ V, f ⟨p, h⟩ = i)).card = 1)).card := by
  let eU : U ≃ Fin 3 := Finset.equivFinOfCardEq hU
  let R : Finset ℝ² := V \ U
  have hRcard : R.card = V.card - 3 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hUV, hU]
  let φ : Equiv.Perm (Fin 3) × (R → Fin 3) → (V → Fin 3) := fun ⟨σ, g⟩ ⟨p, hp⟩ =>
    if hpU : p ∈ U then σ (eU ⟨p, hpU⟩) else g ⟨p, Finset.mem_sdiff.mpr ⟨hp, hpU⟩⟩
  have hφ_inj : Function.Injective φ := by
    rintro ⟨σ1, g1⟩ ⟨σ2, g2⟩ heq
    have hσ : σ1 = σ2 := by
      refine Equiv.ext fun j => ?_
      let x := eU.symm j
      have hxV : x.1 ∈ V := hUV x.2
      have h1 := congrFun heq ⟨x.1, hxV⟩
      simp only [φ, dif_pos x.2] at h1
      simpa [x] using h1
    have hg : g1 = g2 := by
      funext ⟨p, hpR⟩
      have hpV : p ∈ V := (Finset.mem_sdiff.mp hpR).1
      have hpNotU : p ∉ U := (Finset.mem_sdiff.mp hpR).2
      have h1 := congrFun heq ⟨p, hpV⟩
      simp only [φ, dif_neg hpNotU] at h1
      exact h1
    exact Prod.ext hσ hg
  have hφ_mem : ∀ z : Equiv.Perm (Fin 3) × (R → Fin 3),
      φ z ∈ Finset.univ.filter (fun f : V → Fin 3 =>
        ∀ i : Fin 3, (U.filter (fun p => ∃ h : p ∈ V, f ⟨p, h⟩ = i)).card = 1) := by
    rintro ⟨σ, g⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun i => ?_⟩
    let x := eU.symm (σ.symm i)
    have hfilt : U.filter (fun p => ∃ h : p ∈ V, φ (σ, g) ⟨p, h⟩ = i) = {x.1} := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hpU, _, hf⟩
        simp only [φ, dif_pos hpU] at hf
        have h1 : eU ⟨p, hpU⟩ = σ.symm i := by
          apply σ.injective
          simpa using hf
        have h2 : (⟨p, hpU⟩ : U) = x := by
          apply eU.injective
          simpa [x] using h1
        exact congrArg Subtype.val h2
      · rintro rfl
        refine ⟨x.2, hUV x.2, ?_⟩
        simp [φ, dif_pos x.2, x]
    rw [hfilt, Finset.card_singleton]
  have hle : Fintype.card (Equiv.Perm (Fin 3) × (R → Fin 3)) ≤
      (Finset.univ.filter (fun f : V → Fin 3 =>
        ∀ i : Fin 3, (U.filter (fun p => ∃ h : p ∈ V, f ⟨p, h⟩ = i)).card = 1)).card := by
    have himg : Finset.univ.image φ ⊆ Finset.univ.filter (fun f : V → Fin 3 =>
        ∀ i : Fin 3, (U.filter (fun p => ∃ h : p ∈ V, f ⟨p, h⟩ = i)).card = 1) := by
      intro f hf
      obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hf
      exact hφ_mem z
    calc Fintype.card (Equiv.Perm (Fin 3) × (R → Fin 3))
        = (Finset.univ : Finset (Equiv.Perm (Fin 3) × (R → Fin 3))).card := rfl
      _ = (Finset.univ.image φ).card := (Finset.card_image_of_injective _ hφ_inj).symm
      _ ≤ _ := Finset.card_le_card himg
  have hcard_prod : Fintype.card (Equiv.Perm (Fin 3) × (R → Fin 3)) = 6 * 3 ^ (V.card - 3) := by
    rw [Fintype.card_prod, Fintype.card_perm, Fintype.card_fin, Fintype.card_fun,
        Fintype.card_fin, Fintype.card_coe, hRcard]
    norm_num [Nat.factorial]
  omega

private lemma exists_rainbow3_coloring (V : Finset ℝ²) (hV3 : 3 ≤ V.card)
    (A : Finset (AffineSubspace ℝ ℝ²))
    (pick : AffineSubspace ℝ ℝ² → Finset ℝ²)
    (hpick : ∀ L ∈ A, pick L ⊆ V ∧ (pick L).card = 3) :
    ∃ f : V → Fin 3,
      2 * A.card ≤ 9 * (A.filter (fun L =>
        ∀ i : Fin 3, ((pick L).filter (fun p => ∃ h : p ∈ V, f ⟨p, h⟩ = i)).card = 1)).card := by
  let good : (V → Fin 3) → AffineSubspace ℝ ℝ² → Prop := fun f L =>
    ∀ i : Fin 3, ((pick L).filter (fun p => ∃ h : p ∈ V, f ⟨p, h⟩ = i)).card = 1
  let F : Finset (V → Fin 3) := Finset.univ
  have hFne : F.Nonempty := ⟨fun _ => 0, Finset.mem_univ _⟩
  have hswap : (∑ f ∈ F, (A.filter (fun L => good f L)).card) =
      ∑ L ∈ A, (F.filter (fun f => good f L)).card :=
    Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun f L => good f L)
  have hsum_ge : A.card * (6 * 3 ^ (V.card - 3)) ≤
      ∑ f ∈ F, (A.filter (fun L => good f L)).card := by
    rw [hswap]
    calc A.card * (6 * 3 ^ (V.card - 3))
        = ∑ _L ∈ A, (6 * 3 ^ (V.card - 3)) := by simp
      _ ≤ ∑ L ∈ A, (F.filter (fun f => good f L)).card :=
          Finset.sum_le_sum fun L hL =>
            card_rainbow3_colorings V (pick L) (hpick L hL).1 (hpick L hL).2
  obtain ⟨f, _, hf_max⟩ := Finset.exists_max_image F (fun f => (A.filter (fun L => good f L)).card) hFne
  have hsum_le : (∑ g ∈ F, (A.filter (fun L => good g L)).card) ≤
      F.card * (A.filter (fun L => good f L)).card := by
    calc (∑ g ∈ F, (A.filter (fun L => good g L)).card)
        ≤ ∑ _g ∈ F, (A.filter (fun L => good f L)).card := Finset.sum_le_sum fun g hg => hf_max g hg
      _ = F.card * (A.filter (fun L => good f L)).card := by simp
  have hFcard : F.card = 27 * 3 ^ (V.card - 3) := by
    have h1 : F.card = 3 ^ V.card := by simp [F]
    rw [h1]
    have hsplit : V.card = 3 + (V.card - 3) := by omega
    conv_lhs => rw [hsplit, pow_add]
    norm_num
  have hpow_pos : 0 < 3 ^ (V.card - 3) := by positivity
  have hineq : A.card * (6 * 3 ^ (V.card - 3)) ≤
      (27 * 3 ^ (V.card - 3)) * (A.filter (fun L => good f L)).card := by
    rw [← hFcard]
    exact hsum_ge.trans hsum_le
  have hineq2 : 3 * 3 ^ (V.card - 3) * (2 * A.card) ≤
      3 * 3 ^ (V.card - 3) * (9 * (A.filter (fun L => good f L)).card) := by
    linarith
  exact ⟨f, Nat.le_of_mul_le_mul_left hineq2 (by positivity)⟩

end Erdos101R2H1R4H1Proof

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R4.H1 := by
  intro τ hτ
  let ρ : ℝ := τ / 18
  have hρ : 0 < ρ := by positivity
  refine ⟨ρ, hρ, 4, ?_⟩
  intro V hV4 _hnc hdeg
  let A := (Erdos101R2H1R4H1Proof.four_lines_finite V).toFinset
  have hA_mem : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (V : Set ℝ²) :=
    fun L hL => (Set.Finite.mem_toFinset _).mp hL
  -- Double count incidences to get 4 * |A| ≥ τ * |V|^2.
  have hA_dense : τ * (V.card : ℝ) ^ 2 ≤ 4 * (A.card : ℝ) := by
    have hswap : (∑ L ∈ A, (V.filter (fun p => p ∈ L)).card) =
        ∑ p ∈ V, (A.filter (fun L => p ∈ L)).card :=
      Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun L p => p ∈ L)
    have hlhs : ∑ L ∈ A, (V.filter (fun p => p ∈ L)).card = 4 * A.card := by
      have : ∑ L ∈ A, (V.filter (fun p => p ∈ L)).card = ∑ _L ∈ A, 4 :=
        Finset.sum_congr rfl fun L hL => Erdos101R2H1R4H1Proof.four_points (hA_mem L hL)
      rw [this, Finset.sum_const, smul_eq_mul, mul_comm]
    have hrhs : τ * (V.card : ℝ) ^ 2 ≤ ∑ p ∈ V, ((A.filter (fun L => p ∈ L)).card : ℝ) := by
      calc τ * (V.card : ℝ) ^ 2
          = ∑ _p ∈ V, (τ * (V.card : ℝ)) := by simp [sq]; ring
        _ ≤ ∑ p ∈ V, ((A.filter (fun L => p ∈ L)).card : ℝ) := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hset : ((A.filter (fun L => p ∈ L) : Finset (AffineSubspace ℝ ℝ²)) : Set (AffineSubspace ℝ ℝ²)) =
                {L ∈ linesWithPointsFor 4 (V : Set ℝ²) | p ∈ L} := by
              ext L
              simp [A, Set.Finite.mem_toFinset]
            have hnc_eq : {L ∈ linesWithPointsFor 4 (V : Set ℝ²) | p ∈ L}.ncard =
                (A.filter (fun L => p ∈ L)).card := by
              rw [← hset, Set.ncard_coe_finset]
            rw [← hnc_eq]
            exact hdeg p hp
    have heqR : (4 : ℝ) * (A.card : ℝ) = ∑ p ∈ V, ((A.filter (fun L => p ∈ L)).card : ℝ) := by
      have h1 : 4 * A.card = ∑ p ∈ V, (A.filter (fun L => p ∈ L)).card := hlhs.symm.trans hswap
      exact_mod_cast h1
    linarith
  -- Pick 3 points per line and average over 3-colorings.
  have hpick_ex : ∀ L : AffineSubspace ℝ ℝ², L ∈ A →
      ∃ U : Finset ℝ², U ⊆ V.filter (fun p => p ∈ L) ∧ U.card = 3 := by
    intro L hL
    have h4 := Erdos101R2H1R4H1Proof.four_points (hA_mem L hL)
    exact Finset.exists_subset_card_eq (by omega : 3 ≤ (V.filter (fun p => p ∈ L)).card)
  let pick : AffineSubspace ℝ ℝ² → Finset ℝ² := fun L =>
    if hL : L ∈ A then (hpick_ex L hL).choose else ∅
  have hpick_spec : ∀ L ∈ A, pick L ⊆ V.filter (fun p => p ∈ L) ∧ (pick L).card = 3 := by
    intro L hL
    simpa only [pick, dif_pos hL] using (hpick_ex L hL).choose_spec
  obtain ⟨f, hf⟩ := Erdos101R2H1R4H1Proof.exists_rainbow3_coloring V (by omega) A pick
    (fun L hL => ⟨(hpick_spec L hL).1.trans (Finset.filter_subset _ V), (hpick_spec L hL).2⟩)
  let V0 := V.filter (fun p => ∃ h : p ∈ V, f ⟨p, h⟩ = 0)
  let V1 := V.filter (fun p => ∃ h : p ∈ V, f ⟨p, h⟩ = 1)
  let V2 := V.filter (fun p => ∃ h : p ∈ V, f ⟨p, h⟩ = 2)
  have hdisj : ∀ i j : Fin 3, i ≠ j →
      Disjoint (V.filter (fun p => ∃ h : p ∈ V, f ⟨p, h⟩ = i))
               (V.filter (fun p => ∃ h : p ∈ V, f ⟨p, h⟩ = j)) := by
    intro i j hij
    refine Finset.disjoint_left.mpr fun p h1 h2 => ?_
    obtain ⟨_, _, hi⟩ := Finset.mem_filter.mp h1
    obtain ⟨_, _, hj⟩ := Finset.mem_filter.mp h2
    exact hij (hi.symm.trans hj)
  let Ar := A.filter (fun L =>
    ∀ i : Fin 3, ((pick L).filter (fun p => ∃ h : p ∈ V, f ⟨p, h⟩ = i)).card = 1)
  have hex_pt : ∀ L (i : Fin 3), L ∈ Ar →
      ∃ p ∈ pick L, ∃ h : p ∈ V, f ⟨p, h⟩ = i := by
    intro L i hL
    have h1 := (Finset.mem_filter.mp hL).2 i
    obtain ⟨p, hp⟩ := Finset.card_pos.mp (by omega : 0 < ((pick L).filter (fun p => ∃ h : p ∈ V, f ⟨p, h⟩ = i)).card)
    obtain ⟨hpp, hfw⟩ := Finset.mem_filter.mp hp
    exact ⟨p, hpp, hfw⟩
  have hVne : V.Nonempty := Finset.card_pos.mp (by omega)
  let v0 : V := ⟨hVne.choose, hVne.choose_spec⟩
  let pt (i : Fin 3) (L : AffineSubspace ℝ ℝ²) : V :=
    if hL : L ∈ Ar then ⟨(hex_pt L i hL).choose, (hex_pt L i hL).choose_spec.2.choose⟩ else v0
  have hpt_spec : ∀ L (i : Fin 3) (hL : L ∈ Ar),
      (pt i L : ℝ²) ∈ pick L ∧ f (pt i L) = i := by
    intro L i hL
    have hs := (hex_pt L i hL).choose_spec
    refine ⟨?_, ?_⟩
    · simp only [pt, dif_pos hL]; exact hs.1
    · simp only [pt, dif_pos hL]; exact hs.2.choose_spec
  let mkTriple (L : AffineSubspace ℝ ℝ²) : V × V × V := (pt 0 L, pt 1 L, pt 2 L)
  have hspan_eq : ∀ L ∈ Ar, line[ℝ, (pt 0 L : ℝ²), (pt 1 L : ℝ²)] = L := by
    intro L hL
    have hLA : L ∈ A := (Finset.mem_filter.mp hL).1
    have h0 := hpt_spec L 0 hL
    have h1 := hpt_spec L 1 hL
    have hp0L : (pt 0 L : ℝ²) ∈ L := (Finset.mem_filter.mp ((hpick_spec L hLA).1 h0.1)).2
    have hp1L : (pt 1 L : ℝ²) ∈ L := (Finset.mem_filter.mp ((hpick_spec L hLA).1 h1.1)).2
    have hne : (pt 0 L : ℝ²) ≠ (pt 1 L : ℝ²) := by
      intro heq
      have hst : pt 0 L = pt 1 L := Subtype.ext heq
      have : (0 : Fin 3) = 1 := by rw [← h0.2, ← h1.2, hst]
      exact (by decide : (0 : Fin 3) ≠ 1) this
    obtain ⟨⟨a, _, b, _, _, rfl⟩, _⟩ := hA_mem L hLA
    exact affineSpan_pair_eq_of_mem_of_mem_of_ne hp0L hp1L hne
  have hmk_inj : (Ar : Set (AffineSubspace ℝ ℝ²)).InjOn mkTriple := by
    intro L1 hL1 L2 hL2 heq
    have h0 : pt 0 L1 = pt 0 L2 := congrArg Prod.fst heq
    have h1 : pt 1 L1 = pt 1 L2 := congrArg (fun x => x.2.1) heq
    rw [← hspan_eq L1 hL1, ← hspan_eq L2 hL2, h0, h1]
  let T : Finset (V × V × V) := Ar.image mkTriple
  have hT_card : T.card = Ar.card := Finset.card_image_of_injOn hmk_inj
  refine ⟨V0, V1, V2, Finset.filter_subset _ V, Finset.filter_subset _ V, Finset.filter_subset _ V,
    hdisj 0 1 (by decide), hdisj 0 2 (by decide), hdisj 1 2 (by decide), T, ?_, ?_, ?_⟩
  · have hfR : (2 : ℝ) * (A.card : ℝ) ≤ (9 : ℝ) * (Ar.card : ℝ) := by exact_mod_cast hf
    rw [hT_card]
    dsimp [ρ]
    linarith
  · intro e1 he1 e2 he2 hline
    obtain ⟨L1, hL1, rfl⟩ := Finset.mem_image.mp he1
    obtain ⟨L2, hL2, rfl⟩ := Finset.mem_image.mp he2
    have hL12 : L1 = L2 := by
      rw [← hspan_eq L1 hL1, ← hspan_eq L2 hL2]
      exact hline
    rw [hL12]
  · intro e he
    obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp he
    have hLA : L ∈ A := (Finset.mem_filter.mp hL).1
    have h0 := hpt_spec L 0 hL
    have h1 := hpt_spec L 1 hL
    have h2 := hpt_spec L 2 hL
    have hp2L : (pt 2 L : ℝ²) ∈ L := (Finset.mem_filter.mp ((hpick_spec L hLA).1 h2.1)).2
    refine ⟨Finset.mem_filter.mpr ⟨(pt 0 L).2, (pt 0 L).2, h0.2⟩,
            Finset.mem_filter.mpr ⟨(pt 1 L).2, (pt 1 L).2, h1.2⟩,
            Finset.mem_filter.mpr ⟨(pt 2 L).2, (pt 2 L).2, h2.2⟩, ?_, ?_⟩
    · rw [hspan_eq L hL]; exact hA_mem L hLA
    · rw [hspan_eq L hL]; exact hp2L
