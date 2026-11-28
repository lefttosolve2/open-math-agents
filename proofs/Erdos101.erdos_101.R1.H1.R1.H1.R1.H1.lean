import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R1

-- Problem: Erdos101.erdos_101.R1.H1.R1.H1.R1.H1
-- Credit: @mijuny

namespace Erdos101R1H1R1H1R1H1Aux

open EuclideanGeometry
open scoped Classical

lemma rainbow_averaging {α β : Type*} (S : Finset α) (A : Finset β) (k : ℕ) (hk : 0 < k)
    (pts : β → Fin k → S) (hinj : ∀ L ∈ A, Function.Injective (pts L)) :
    ∃ c : S → Fin k, A.card ≤ k ^ k * (A.filter (fun L => ∀ i : Fin k, c (pts L i) = i)).card := by
  haveI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hcount_L : ∀ L ∈ A,
      ((Finset.univ : Finset (S → Fin k)).filter (fun c => ∀ i : Fin k, c (pts L i) = i)).card =
        k ^ (S.card - k) := by
    intro L hL
    let U : Finset S := Finset.univ.image (pts L)
    have hUcard : U.card = k := by
      rw [Finset.card_image_of_injective _ (hinj L hL), Finset.card_univ, Fintype.card_fin]
    have hcompl : Fintype.card {x : S // x ∉ U} = S.card - k := by
      rw [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_coe, hUcard]
    let e : {c : S → Fin k // ∀ i : Fin k, c (pts L i) = i} ≃ ({x : S // x ∉ U} → Fin k) :=
      { toFun := fun c x => c.1 x.1
        invFun := fun g =>
          ⟨fun s => if h : ∃ i : Fin k, pts L i = s then Classical.choose h
            else g ⟨s, fun hs => h (by
              obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hs
              exact ⟨i, hi⟩)⟩,
           fun i => by
             dsimp only
             have hex : ∃ j : Fin k, pts L j = pts L i := ⟨i, rfl⟩
             rw [dif_pos hex]
             exact hinj L hL (Classical.choose_spec hex)⟩
        left_inv := fun c => by
          apply Subtype.ext
          funext s
          dsimp only
          by_cases h : ∃ i : Fin k, pts L i = s
          · rw [dif_pos h]
            exact (c.2 (Classical.choose h)).symm.trans (congrArg c.1 (Classical.choose_spec h))
          · rw [dif_neg h]
        right_inv := fun g => by
          funext x
          dsimp only
          have h : ¬ ∃ i : Fin k, pts L i = x.1 := by
            rintro ⟨i, hi⟩
            exact x.2 (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩)
          rw [dif_neg h] }
    rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun, hcompl, Fintype.card_fin]
  have hsum :
      k ^ k * ∑ c : S → Fin k, (A.filter (fun L => ∀ i : Fin k, c (pts L i) = i)).card =
        A.card * Fintype.card (S → Fin k) := by
    have hswap :
        (∑ c : S → Fin k, (A.filter (fun L => ∀ i : Fin k, c (pts L i) = i)).card) =
          ∑ L ∈ A, ((Finset.univ : Finset (S → Fin k)).filter
            (fun c => ∀ i : Fin k, c (pts L i) = i)).card :=
      Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
        (s := (Finset.univ : Finset (S → Fin k))) (t := A)
        (r := fun (c : S → Fin k) (L : β) => ∀ i : Fin k, c (pts L i) = i)
    rw [hswap, Finset.mul_sum]
    have hterm : ∀ L ∈ A,
        k ^ k * ((Finset.univ : Finset (S → Fin k)).filter
          (fun c => ∀ i : Fin k, c (pts L i) = i)).card = Fintype.card (S → Fin k) := by
      intro L hL
      rw [hcount_L L hL, ← pow_add]
      have hk_le : k ≤ S.card := by
        have := Fintype.card_le_of_injective (pts L) (hinj L hL)
        simpa using this
      rw [Nat.add_sub_of_le hk_le, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
  obtain ⟨c₀, _, hc₀⟩ := Finset.exists_max_image (Finset.univ : Finset (S → Fin k))
    (fun c => (A.filter (fun L => ∀ i : Fin k, c (pts L i) = i)).card) Finset.univ_nonempty
  refine ⟨c₀, ?_⟩
  have hle : ∑ c : S → Fin k, (A.filter (fun L => ∀ i : Fin k, c (pts L i) = i)).card ≤
      Fintype.card (S → Fin k) * (A.filter (fun L => ∀ i : Fin k, c₀ (pts L i) = i)).card := by
    calc ∑ c : S → Fin k, (A.filter (fun L => ∀ i : Fin k, c (pts L i) = i)).card
        ≤ ∑ _c : S → Fin k, (A.filter (fun L => ∀ i : Fin k, c₀ (pts L i) = i)).card :=
          Finset.sum_le_sum fun c _ => hc₀ c (Finset.mem_univ c)
      _ = Fintype.card (S → Fin k) * (A.filter (fun L => ∀ i : Fin k, c₀ (pts L i) = i)).card := by
          simp
  have hpos : 0 < Fintype.card (S → Fin k) := Fintype.card_pos
  have hmul : A.card * Fintype.card (S → Fin k) ≤
      (k ^ k * (A.filter (fun L => ∀ i : Fin k, c₀ (pts L i) = i)).card) * Fintype.card (S → Fin k) := by
    calc A.card * Fintype.card (S → Fin k)
        = k ^ k * ∑ c : S → Fin k, (A.filter (fun L => ∀ i : Fin k, c (pts L i) = i)).card := hsum.symm
      _ ≤ k ^ k * (Fintype.card (S → Fin k) *
            (A.filter (fun L => ∀ i : Fin k, c₀ (pts L i) = i)).card) := Nat.mul_le_mul_left _ hle
      _ = (k ^ k * (A.filter (fun L => ∀ i : Fin k, c₀ (pts L i) = i)).card) *
            Fintype.card (S → Fin k) := by ring
  exact Nat.le_of_mul_le_mul_right hmul hpos

end Erdos101R1H1R1H1R1H1Aux

open EuclideanGeometry

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1.H1 := by
  classical
  intro τ hτ
  refine ⟨τ / 27, by positivity, 0, ?_⟩
  intro W _ _ A hAcard hA _
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · refine ⟨∅, ∅, ∅, Finset.empty_subset _, Finset.empty_subset _, Finset.empty_subset _,
      Finset.disjoint_empty_left _, Finset.disjoint_empty_left _, Finset.disjoint_empty_left _,
      ∅, ?_, by simp, by simp⟩
    simp only [Finset.card_empty, Nat.cast_zero] at hAcard ⊢
    nlinarith
  have hWne : W.Nonempty := by
    obtain ⟨L, hL⟩ := hAne
    obtain ⟨⟨p, hpW, _⟩, _⟩ := hA L hL
    exact ⟨p, hpW⟩
  obtain ⟨w₀, hw₀⟩ := hWne
  have hex : ∀ L ∈ A, ∃ f : Fin 3 → W, Function.Injective f ∧ ∀ i : Fin 3, (f i).1 ∈ L := by
    intro L hL
    obtain ⟨Q, hQsub, hQcard⟩ := Finset.exists_subset_card_eq (hA L hL).2
    let e : Q ≃ Fin 3 := Q.equivFinOfCardEq hQcard
    let f : Fin 3 → W := fun i => ⟨(e.symm i).1, (Finset.mem_filter.mp (hQsub (e.symm i).2)).1⟩
    refine ⟨f, ?_, ?_⟩
    · intro i j hij
      have hv : (e.symm i).1 = (e.symm j).1 := congrArg (fun x : W => x.1) hij
      exact e.symm.injective (Subtype.ext hv)
    · intro i
      exact (Finset.mem_filter.mp (hQsub (e.symm i).2)).2
  let pts : AffineSubspace ℝ ℝ² → Fin 3 → W := fun L =>
    if hL : L ∈ A then Classical.choose (hex L hL) else fun _ => ⟨w₀, hw₀⟩
  have hpts : ∀ L ∈ A, Function.Injective (pts L) ∧ ∀ i : Fin 3, (pts L i).1 ∈ L := by
    intro L hL
    simp only [pts, dif_pos hL]
    exact Classical.choose_spec (hex L hL)
  obtain ⟨c, hc⟩ := Erdos101R1H1R1H1R1H1Aux.rainbow_averaging W A 3 (by omega) pts
    (fun L hL => (hpts L hL).1)
  let W1 := W.filter (fun p => ∃ hp : p ∈ W, c ⟨p, hp⟩ = 0)
  let W2 := W.filter (fun p => ∃ hp : p ∈ W, c ⟨p, hp⟩ = 1)
  let W3 := W.filter (fun p => ∃ hp : p ∈ W, c ⟨p, hp⟩ = 2)
  let B := A.filter (fun L => ∀ i : Fin 3, c (pts L i) = i)
  let trip : AffineSubspace ℝ ℝ² → ℝ² × ℝ² × ℝ² := fun L =>
    ((pts L 0).1, (pts L 1).1, (pts L 2).1)
  let T := B.image trip
  have hdisj : ∀ a b : Fin 3, a ≠ b →
      Disjoint (W.filter (fun p => ∃ hp : p ∈ W, c ⟨p, hp⟩ = a))
        (W.filter (fun p => ∃ hp : p ∈ W, c ⟨p, hp⟩ = b)) := by
    intro a b hab
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    obtain ⟨_, _, hc1⟩ := Finset.mem_filter.mp hp1
    obtain ⟨_, _, hc2⟩ := Finset.mem_filter.mp hp2
    exact hab (hc1.symm.trans hc2)
  have hline_eq : ∀ L ∈ A, line[ℝ, (pts L 0).1, (pts L 1).1] = L := by
    intro L hL
    obtain ⟨⟨a, _, b, _, _, hLab⟩, _⟩ := hA L hL
    obtain ⟨hinj, hmem⟩ := hpts L hL
    have hne : (pts L 0).1 ≠ (pts L 1).1 := fun h => by
      have := hinj (Subtype.ext h)
      simp at this
    exact OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1.line_eq_of_span ⟨a, b, hLab⟩
      (hmem 0) (hmem 1) hne
  have htrip_inj : Set.InjOn trip (B : Set (AffineSubspace ℝ ℝ²)) := by
    intro L₁ hL₁ L₂ hL₂ heq
    have h1 : (pts L₁ 0).1 = (pts L₂ 0).1 := congrArg Prod.fst heq
    have h2 : (pts L₁ 1).1 = (pts L₂ 1).1 := congrArg (fun x => x.2.1) heq
    have hLA₁ := (Finset.mem_filter.mp hL₁).1
    have hLA₂ := (Finset.mem_filter.mp hL₂).1
    calc L₁ = line[ℝ, (pts L₁ 0).1, (pts L₁ 1).1] := (hline_eq L₁ hLA₁).symm
      _ = line[ℝ, (pts L₂ 0).1, (pts L₂ 1).1] := by rw [h1, h2]
      _ = L₂ := hline_eq L₂ hLA₂
  refine ⟨W1, W2, W3,
    Finset.filter_subset _ _, Finset.filter_subset _ _, Finset.filter_subset _ _,
    hdisj 0 1 (by decide), hdisj 0 2 (by decide), hdisj 1 2 (by decide),
    T, ?_, ?_, ?_⟩
  · have hTcard : T.card = B.card := Finset.card_image_of_injOn htrip_inj
    have hcR : (A.card : ℝ) ≤ 27 * (B.card : ℝ) := by
      have : A.card ≤ 27 * B.card := by simpa using hc
      exact_mod_cast this
    rw [hTcard]
    linarith
  · intro e he
    obtain ⟨L, hLB, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨hLA, hcol⟩ := Finset.mem_filter.mp hLB
    refine ⟨Finset.mem_filter.mpr ⟨(pts L 0).2, (pts L 0).2, hcol 0⟩,
      Finset.mem_filter.mpr ⟨(pts L 1).2, (pts L 1).2, hcol 1⟩,
      Finset.mem_filter.mpr ⟨(pts L 2).2, (pts L 2).2, hcol 2⟩, ?_⟩
    rw [hline_eq L hLA]
    exact (hpts L hLA).2 2
  · intro e₁ he₁ e₂ he₂ hline
    obtain ⟨L₁, hLB₁, rfl⟩ := Finset.mem_image.mp he₁
    obtain ⟨L₂, hLB₂, rfl⟩ := Finset.mem_image.mp he₂
    have hLA₁ := (Finset.mem_filter.mp hLB₁).1
    have hLA₂ := (Finset.mem_filter.mp hLB₂).1
    have hLeq : L₁ = L₂ := by
      rw [← hline_eq L₁ hLA₁, ← hline_eq L₂ hLA₂]
      exact hline
    subst hLeq
    rfl
