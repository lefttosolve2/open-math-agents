import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R2

/-!
# Step Erdos101.erdos_101.R2.H1.R1.H1.R1.H1.R2.H1

Proof of hypothesis `H1` of reduction `Erdos101.erdos_101.R2.H1.R1.H1.R1.H1.R2`.
Credit: @ejh1919
-/

namespace OMA.StepR2H1R1H1R1H1R2H1

open EuclideanGeometry SimpleGraph.TripartiteFromTriangles
open scoped Classical Finset

private lemma four_lines_finite (S : Finset ℝ²) :
    (linesWithPointsFor 4 (S : Set ℝ²)).Finite := by
  apply (S.finite_toSet.image2 (fun p q => line[ℝ, p, q]) S.finite_toSet).subset
  rintro L ⟨⟨p, hp, q, hq, _, he⟩, _⟩
  exact ⟨p, hp, q, hq, he⟩

private lemma four_points {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (S.filter (fun p => p ∈ L)).card = 4 := by
  have he : ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ S := by
    ext p
    simp [and_comm]
  rw [← Set.ncard_coe_finset, he]
  exact hL.2

private lemma line_through {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) {p q : ℝ²}
    (hp : p ∈ L) (hq : q ∈ L) (hne : p ≠ q) : line[ℝ, p, q] = L := by
  obtain ⟨⟨a, _, b, _, _, rfl⟩, _⟩ := hL
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq hne

theorem prove_h1 : OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R2.H1 := by
  intro δ hδ
  refine ⟨δ / 27, by positivity, 0, ?_⟩
  intro S _ _ hnc
  let hfin := four_lines_finite S
  let A := hfin.toFinset
  have hnc_eq : (linesWithPointsFor 4 (S : Set ℝ²)).ncard = A.card :=
    Set.ncard_eq_toFinset_card _ hfin
  have hA_mem : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²) := fun L hL =>
    hfin.mem_toFinset.mp hL
  have hA3 : ∀ L ∈ A, 3 ≤ (S.filter (fun p => p ∈ L)).card := fun L hL => by
    rw [four_points (hA_mem L hL)]
    omega
  let pickP : ∀ L, L ∈ A → Finset ℝ² := fun L hL =>
    (Finset.exists_subset_card_eq (hA3 L hL)).choose
  have hPsub : ∀ L (hL : L ∈ A), pickP L hL ⊆ S.filter (fun p => p ∈ L) := fun L hL =>
    (Finset.exists_subset_card_eq (hA3 L hL)).choose_spec.1
  have hPcard : ∀ L (hL : L ∈ A), (pickP L hL).card = 3 := fun L hL =>
    (Finset.exists_subset_card_eq (hA3 L hL)).choose_spec.2
  let pickE : ∀ L (hL : L ∈ A), Fin 3 ≃ ↥(pickP L hL) := fun L hL =>
    (Fintype.equivOfCardEq (by rw [Fintype.card_coe, hPcard L hL, Fintype.card_fin])).symm
  have hpick_mem : ∀ L (hL : L ∈ A) (i : Fin 3),
      (pickE L hL i : ℝ²) ∈ S ∧ (pickE L hL i : ℝ²) ∈ L := fun L hL i =>
    Finset.mem_filter.mp (hPsub L hL (pickE L hL i).2)
  have hpick_ne : ∀ L (hL : L ∈ A) (i j : Fin 3), i ≠ j →
      (pickE L hL i : ℝ²) ≠ (pickE L hL j : ℝ²) := by
    intro L hL i j hij heq
    exact hij ((pickE L hL).injective (Subtype.ext heq))
  have hpick_line : ∀ L (hL : L ∈ A),
      line[ℝ, (pickE L hL 0 : ℝ²), (pickE L hL 1 : ℝ²)] = L := by
    intro L hL
    exact line_through (hA_mem L hL) (hpick_mem L hL 0).2 (hpick_mem L hL 1).2
      (hpick_ne L hL 0 1 (by decide))
  let good (f : ↥S → Fin 3) (L : AffineSubspace ℝ ℝ²) : Prop :=
    ∃ hL : L ∈ A,
      f ⟨(pickE L hL 0 : ℝ²), (hpick_mem L hL 0).1⟩ = 0 ∧
      f ⟨(pickE L hL 1 : ℝ²), (hpick_mem L hL 1).1⟩ = 1 ∧
      f ⟨(pickE L hL 2 : ℝ²), (hpick_mem L hL 2).1⟩ = 2
  have hL_cnt : ∀ L ∈ A,
      Fintype.card (↥S → Fin 3) ≤
        27 * (Finset.univ.filter (fun f : ↥S → Fin 3 => good f L)).card := by
    intro L hL
    let P := pickP L hL
    have hPS : P ⊆ S := (hPsub L hL).trans (Finset.filter_subset _ S)
    let e : Fin 3 ≃ ↥P := pickE L hL
    let ι : (↥(S \ P) → Fin 3) → (↥S → Fin 3) := fun g x =>
      if hx : (x : ℝ²) ∈ P then e.symm ⟨x, hx⟩
      else g ⟨x, Finset.mem_sdiff.mpr ⟨x.2, hx⟩⟩
    have hinj : Function.Injective ι := by
      intro g₁ g₂ h
      funext y
      have hy := Finset.mem_sdiff.mp y.2
      have hx := congr_fun h ⟨y.1, hy.1⟩
      simp only [ι, dif_neg hy.2] at hx
      exact hx
    have hgood : ∀ g : ↥(S \ P) → Fin 3, good (ι g) L := by
      intro g
      have hmem_i : ∀ i : Fin 3, ι g ⟨(e i : ℝ²), (hpick_mem L hL i).1⟩ = i := by
        intro i
        have hP : (e i : ℝ²) ∈ P := (e i).2
        simp only [ι, dif_pos hP]
        exact e.symm_apply_apply i
      exact ⟨hL, hmem_i 0, hmem_i 1, hmem_i 2⟩
    have hsub : Finset.univ.image ι ⊆ Finset.univ.filter (fun f : ↥S → Fin 3 => good f L) := by
      intro f hf
      obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hf
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgood g⟩
    have hle : Fintype.card (↥(S \ P) → Fin 3) ≤
        (Finset.univ.filter (fun f : ↥S → Fin 3 => good f L)).card := by
      calc Fintype.card (↥(S \ P) → Fin 3)
          = (Finset.univ : Finset (↥(S \ P) → Fin 3)).card := (Finset.card_univ).symm
        _ = (Finset.univ.image ι).card := (Finset.card_image_of_injective _ hinj).symm
        _ ≤ (Finset.univ.filter (fun f : ↥S → Fin 3 => good f L)).card := Finset.card_le_card hsub
    have hadd : (S \ P).card + 3 = S.card := by
      rw [← hPcard L hL]
      exact Finset.card_sdiff_add_card_eq_card hPS
    have hcards : Fintype.card (↥S → Fin 3) = 27 * Fintype.card (↥(S \ P) → Fin 3) := by
      simp only [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
      rw [← hadd, pow_add]
      norm_num
      ring
    omega
  have hsum :
      A.card * Fintype.card (↥S → Fin 3) ≤
        ∑ f : ↥S → Fin 3, 27 * (A.filter (fun L => good f L)).card := by
    calc A.card * Fintype.card (↥S → Fin 3)
        = ∑ _L ∈ A, Fintype.card (↥S → Fin 3) := by simp
      _ ≤ ∑ L ∈ A, 27 * (Finset.univ.filter (fun f : ↥S → Fin 3 => good f L)).card :=
          Finset.sum_le_sum fun L hL => hL_cnt L hL
      _ = 27 * ∑ L ∈ A, (Finset.univ.filter (fun f : ↥S → Fin 3 => good f L)).card := by
          rw [Finset.mul_sum]
      _ = 27 * ∑ f ∈ (Finset.univ : Finset (↥S → Fin 3)), (A.filter (fun L => good f L)).card := by
          congr 1
          exact Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun L f => good f L)
      _ = ∑ f : ↥S → Fin 3, 27 * (A.filter (fun L => good f L)).card := by
          rw [Finset.mul_sum]
  have hex : ∃ f : ↥S → Fin 3, A.card ≤ 27 * (A.filter (fun L => good f L)).card := by
    by_contra h
    push Not at h
    have hlt : ∑ f : ↥S → Fin 3, 27 * (A.filter (fun L => good f L)).card <
        ∑ _f : ↥S → Fin 3, A.card :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun f _ => h f)
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hlt
    rw [mul_comm (Fintype.card _)] at hlt
    omega
  obtain ⟨f, hf⟩ := hex
  let c : ℝ² → Fin 3 := fun p => if hp : p ∈ S then f ⟨p, hp⟩ else 0
  have hc_apply : ∀ y : ↥S, c (y : ℝ²) = f y := fun y => by
    simp only [c, dif_pos y.2, Subtype.eta]
  let B := A.filter (fun L => good f L)
  have hBsub : B ⊆ A := Finset.filter_subset _ A
  let mkTriple : ↥B → ↥S × ↥S × ↥S := fun x =>
    let hA := hBsub x.2
    (⟨(pickE x.1 hA 0 : ℝ²), (hpick_mem x.1 hA 0).1⟩,
     ⟨(pickE x.1 hA 1 : ℝ²), (hpick_mem x.1 hA 1).1⟩,
     ⟨(pickE x.1 hA 2 : ℝ²), (hpick_mem x.1 hA 2).1⟩)
  have hmk_line : ∀ x : ↥B, line[ℝ, ((mkTriple x).1 : ℝ²), ((mkTriple x).2.1 : ℝ²)] = x.1 :=
    fun x => hpick_line x.1 (hBsub x.2)
  have hmk_pts : ∀ x : ↥B,
      ((mkTriple x).1 : ℝ²) ∈ x.1 ∧
      ((mkTriple x).2.1 : ℝ²) ∈ x.1 ∧
      ((mkTriple x).2.2 : ℝ²) ∈ x.1 := fun x =>
    ⟨(hpick_mem x.1 (hBsub x.2) 0).2,
     (hpick_mem x.1 (hBsub x.2) 1).2,
     (hpick_mem x.1 (hBsub x.2) 2).2⟩
  have hmk_distinct : ∀ x : ↥B,
      (mkTriple x).1 ≠ (mkTriple x).2.1 ∧
      (mkTriple x).1 ≠ (mkTriple x).2.2 ∧
      (mkTriple x).2.1 ≠ (mkTriple x).2.2 := by
    intro x
    refine ⟨?_, ?_, ?_⟩
    · intro h
      have hv : ((mkTriple x).1 : ℝ²) = ((mkTriple x).2.1 : ℝ²) := congrArg Subtype.val h
      exact hpick_ne x.1 (hBsub x.2) 0 1 (by decide) hv
    · intro h
      have hv : ((mkTriple x).1 : ℝ²) = ((mkTriple x).2.2 : ℝ²) := congrArg Subtype.val h
      exact hpick_ne x.1 (hBsub x.2) 0 2 (by decide) hv
    · intro h
      have hv : ((mkTriple x).2.1 : ℝ²) = ((mkTriple x).2.2 : ℝ²) := congrArg Subtype.val h
      exact hpick_ne x.1 (hBsub x.2) 1 2 (by decide) hv
  have hmk_inj : Function.Injective mkTriple := by
    intro x y hxy
    apply Subtype.ext
    calc x.1 = line[ℝ, ((mkTriple x).1 : ℝ²), ((mkTriple x).2.1 : ℝ²)] := (hmk_line x).symm
      _ = line[ℝ, ((mkTriple y).1 : ℝ²), ((mkTriple y).2.1 : ℝ²)] := by rw [hxy]
      _ = y.1 := hmk_line y
  let T₀ : Finset (↥S × ↥S × ↥S) := B.attach.image mkTriple
  have hTcard : T₀.card = B.card := by
    rw [Finset.card_image_of_injective _ hmk_inj, Finset.card_attach]
  have hmemT : ∀ e ∈ T₀, ∃ x : ↥B, mkTriple x = e := by
    intro e he
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp he
    exact ⟨x, rfl⟩
  have hsame : ∀ x y : ↥B, ∀ u v : ℝ², u ≠ v → u ∈ x.1 → v ∈ x.1 → u ∈ y.1 → v ∈ y.1 →
      mkTriple x = mkTriple y := by
    intro x y u v huv hux hvx huy hvy
    have hxL : line[ℝ, u, v] = x.1 := line_through (hA_mem x.1 (hBsub x.2)) hux hvx huv
    have hyL : line[ℝ, u, v] = y.1 := line_through (hA_mem y.1 (hBsub y.2)) huy hvy huv
    have hxy : x = y := Subtype.ext (hxL.symm.trans hyL)
    rw [hxy]
  have hED : ExplicitDisjoint T₀ := by
    refine ⟨?_, ?_, ?_⟩
    · intro a₁ b₁ c₁ a₂ h₁ h₂
      obtain ⟨x, hx⟩ := hmemT _ h₁
      obtain ⟨y, hy⟩ := hmemT _ h₂
      have px := hmk_pts x
      have py := hmk_pts y
      have dx := (hmk_distinct x).2.2
      rw [hx] at px dx
      rw [hy] at py
      have heq := hsame x y (b₁ : ℝ²) (c₁ : ℝ²) (fun h => dx (Subtype.ext h))
        px.2.1 px.2.2 py.2.1 py.2.2
      rw [hx, hy] at heq
      exact (Prod.mk.inj heq).1
    · intro a₁ b₁ c₁ b₂ h₁ h₂
      obtain ⟨x, hx⟩ := hmemT _ h₁
      obtain ⟨y, hy⟩ := hmemT _ h₂
      have px := hmk_pts x
      have py := hmk_pts y
      have dx := (hmk_distinct x).2.1
      rw [hx] at px dx
      rw [hy] at py
      have heq := hsame x y (a₁ : ℝ²) (c₁ : ℝ²) (fun h => dx (Subtype.ext h))
        px.1 px.2.2 py.1 py.2.2
      rw [hx, hy] at heq
      exact (Prod.mk.inj (Prod.mk.inj heq).2).1
    · intro a₁ b₁ c₁ c₂ h₁ h₂
      obtain ⟨x, hx⟩ := hmemT _ h₁
      obtain ⟨y, hy⟩ := hmemT _ h₂
      have px := hmk_pts x
      have py := hmk_pts y
      have dx := (hmk_distinct x).1
      rw [hx] at px dx
      rw [hy] at py
      have heq := hsame x y (a₁ : ℝ²) (b₁ : ℝ²) (fun h => dx (Subtype.ext h))
        px.1 px.2.1 py.1 py.2.1
      rw [hx, hy] at heq
      exact (Prod.mk.inj (Prod.mk.inj heq).2).2
  let rho : (↥S × ↥S × ↥S) → ℝ := fun e =>
    if h : ∃ r : ℝ, r ≠ 0 ∧ r ≠ 1 ∧
      AffineMap.lineMap (e.1 : ℝ²) (e.2.1 : ℝ²) r = (e.2.2 : ℝ²) then Classical.choose h else 2
  have hrho : ∀ e, rho e ≠ 0 ∧ rho e ≠ 1 := by
    intro e
    by_cases h : ∃ r : ℝ, r ≠ 0 ∧ r ≠ 1 ∧
        AffineMap.lineMap (e.1 : ℝ²) (e.2.1 : ℝ²) r = (e.2.2 : ℝ²)
    · have hs := Classical.choose_spec h
      simp only [rho, dif_pos h]
      exact ⟨hs.1, hs.2.1⟩
    · simp only [rho, dif_neg h]
      norm_num
  let au : (↥S × ↥S × ↥S) → ℝˣ := fun e => Units.mk0 (1 - rho e) (sub_ne_zero.mpr (hrho e).2.symm)
  let bu : (↥S × ↥S × ↥S) → ℝˣ := fun e => Units.mk0 (rho e) (hrho e).1
  refine ⟨T₀, au, bu, ⟨hED, ?_, ?_, ⟨c, ?_⟩, ?_⟩, ?_⟩
  · intro e₁ he₁ e₂ he₂ heq
    obtain ⟨x₁, rfl⟩ := hmemT e₁ he₁
    obtain ⟨x₂, rfl⟩ := hmemT e₂ he₂
    dsimp only at heq
    rw [hmk_line x₁, hmk_line x₂] at heq
    rw [Subtype.ext heq]
  · intro e he
    obtain ⟨x, rfl⟩ := hmemT e he
    obtain ⟨h12, h13, h23⟩ := hmk_distinct x
    refine ⟨h12, h13, h23, ?_⟩
    rw [hmk_line x]
    exact hA_mem x.1 (hBsub x.2)
  · intro e he
    obtain ⟨x, rfl⟩ := hmemT e he
    obtain ⟨_, h0, h1, h2⟩ := (Finset.mem_filter.mp x.2).2
    rw [hc_apply, hc_apply, hc_apply]
    exact ⟨h0, h1, h2⟩
  · intro e he
    obtain ⟨x, rfl⟩ := hmemT e he
    obtain ⟨_, h13, h23⟩ := hmk_distinct x
    have hzL : ((mkTriple x).2.2 : ℝ²) ∈ line[ℝ, ((mkTriple x).1 : ℝ²), ((mkTriple x).2.1 : ℝ²)] := by
      rw [hmk_line x]
      exact (hmk_pts x).2.2
    obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hzL
    have hr0 : r ≠ 0 := by
      rintro rfl
      rw [AffineMap.lineMap_apply_zero] at hr
      exact h13 (Subtype.ext hr)
    have hr1 : r ≠ 1 := by
      rintro rfl
      rw [AffineMap.lineMap_apply_one] at hr
      exact h23 (Subtype.ext hr)
    have hex_r : ∃ r' : ℝ, r' ≠ 0 ∧ r' ≠ 1 ∧
        AffineMap.lineMap ((mkTriple x).1 : ℝ²) ((mkTriple x).2.1 : ℝ²) r' = ((mkTriple x).2.2 : ℝ²) :=
      ⟨r, hr0, hr1, hr⟩
    have hrho_eq : AffineMap.lineMap ((mkTriple x).1 : ℝ²) ((mkTriple x).2.1 : ℝ²) (rho (mkTriple x)) =
        ((mkTriple x).2.2 : ℝ²) := by
      simp only [rho, dif_pos hex_r]
      exact (Classical.choose_spec hex_r).2.2
    rw [AffineMap.lineMap_apply_module] at hrho_eq
    refine ⟨by simp [au, bu], ?_⟩
    simpa [au, bu] using hrho_eq.symm
  · rw [hTcard]
    rw [hnc_eq] at hnc
    have hfR : (A.card : ℝ) ≤ 27 * (B.card : ℝ) := by exact_mod_cast hf
    linarith

end OMA.StepR2H1R1H1R1H1R2H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R2.H1 :=
  OMA.StepR2H1R1H1R1H1R2H1.prove_h1
