import OMAReductions.R_Erdos101_erdos_101_R2_H1_R2

-- Problem: Erdos101.erdos_101.R2.H1.R2.H1
-- Credit: @mijuny

namespace Erdos101R2H1R2H1Aux

open EuclideanGeometry
open scoped Classical

lemma four_lines_finite (S : Finset ℝ²) :
    (linesWithPointsFor 4 (S : Set ℝ²)).Finite := by
  apply (S.finite_toSet.image2 (fun p q => line[ℝ, p, q]) S.finite_toSet).subset
  rintro L ⟨⟨p, hp, q, hq, _, he⟩, _⟩
  exact ⟨p, hp, q, hq, he⟩

lemma four_points {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (S.filter (fun p => p ∈ L)).card = 4 := by
  have he : ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ S := by
    ext p
    simp [and_comm]
  rw [← Set.ncard_coe_finset, he]
  exact hL.2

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

end Erdos101R2H1R2H1Aux

open EuclideanGeometry

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R2.H1 := by
  classical
  intro δ hδ
  refine ⟨δ / 256, by positivity, 0, ?_⟩
  intro S _ _ hdense
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · refine ⟨∅, ∅, ∅, ∅, Finset.Subset.rfl, Finset.Subset.rfl, Finset.Subset.rfl, Finset.Subset.rfl,
      Finset.disjoint_empty_left _, Finset.disjoint_empty_left _, Finset.disjoint_empty_left _,
      Finset.disjoint_empty_left _, Finset.disjoint_empty_left _, Finset.disjoint_empty_left _,
      ∅, by simp, by simp⟩
  obtain ⟨s₀, hs₀⟩ := hSne
  have hfin := Erdos101R2H1R2H1Aux.four_lines_finite S
  let Aall := hfin.toFinset
  have hAall : ∀ L ∈ Aall, L ∈ linesWithPointsFor 4 (S : Set ℝ²) := fun L hL =>
    hfin.mem_toFinset.mp hL
  have hAall_card : δ * (S.card : ℝ) ^ 2 ≤ (Aall.card : ℝ) := by
    have hnc : (linesWithPointsFor 4 (S : Set ℝ²)).ncard = Aall.card :=
      Set.ncard_eq_toFinset_card _ hfin
    rwa [← hnc]
  let pts : AffineSubspace ℝ ℝ² → Fin 4 → S := fun L =>
    if hL : L ∈ Aall then
      let e := (S.filter (fun p => p ∈ L)).equivFinOfCardEq
        (Erdos101R2H1R2H1Aux.four_points (hAall L hL))
      fun i => ⟨(e.symm i).1, (Finset.mem_filter.mp (e.symm i).2).1⟩
    else fun _ => ⟨s₀, hs₀⟩
  have hpts_inj : ∀ L ∈ Aall, Function.Injective (pts L) := by
    intro L hL i j hij
    simp only [pts, dif_pos hL] at hij
    let e := (S.filter (fun p => p ∈ L)).equivFinOfCardEq
      (Erdos101R2H1R2H1Aux.four_points (hAall L hL))
    have hv : (e.symm i).1 = (e.symm j).1 := congrArg (fun x : S => x.1) hij
    exact e.symm.injective (Subtype.ext hv)
  have hpts_mem : ∀ L ∈ Aall, ∀ i : Fin 4, (pts L i).1 ∈ L := by
    intro L hL i
    simp only [pts, dif_pos hL]
    let e := (S.filter (fun p => p ∈ L)).equivFinOfCardEq
      (Erdos101R2H1R2H1Aux.four_points (hAall L hL))
    exact (Finset.mem_filter.mp (e.symm i).2).2
  obtain ⟨c, hc⟩ := Erdos101R2H1R2H1Aux.rainbow_averaging S Aall 4 (by omega) pts hpts_inj
  let V0 := S.filter (fun p => ∃ hp : p ∈ S, c ⟨p, hp⟩ = 0)
  let V1 := S.filter (fun p => ∃ hp : p ∈ S, c ⟨p, hp⟩ = 1)
  let V2 := S.filter (fun p => ∃ hp : p ∈ S, c ⟨p, hp⟩ = 2)
  let V3 := S.filter (fun p => ∃ hp : p ∈ S, c ⟨p, hp⟩ = 3)
  let B := Aall.filter (fun L => ∀ i : Fin 4, c (pts L i) = i)
  have hdisj_color : ∀ (a b : Fin 4), a ≠ b →
      Disjoint (S.filter (fun p => ∃ hp : p ∈ S, c ⟨p, hp⟩ = a))
        (S.filter (fun p => ∃ hp : p ∈ S, c ⟨p, hp⟩ = b)) := by
    intro a b hab
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    obtain ⟨_, _, hc1⟩ := Finset.mem_filter.mp hp1
    obtain ⟨_, _, hc2⟩ := Finset.mem_filter.mp hp2
    exact hab (hc1.symm.trans hc2)
  refine ⟨V0, V1, V2, V3,
    Finset.filter_subset _ _, Finset.filter_subset _ _,
    Finset.filter_subset _ _, Finset.filter_subset _ _,
    hdisj_color 0 1 (by decide), hdisj_color 0 2 (by decide), hdisj_color 0 3 (by decide),
    hdisj_color 1 2 (by decide), hdisj_color 1 3 (by decide), hdisj_color 2 3 (by decide),
    B, ?_, ?_⟩
  · have hcR : (Aall.card : ℝ) ≤ 256 * (B.card : ℝ) := by
      have : Aall.card ≤ 256 * B.card := by simpa using hc
      exact_mod_cast this
    linarith
  · intro L hLB
    obtain ⟨hLA, hcol⟩ := Finset.mem_filter.mp hLB
    have hfour := Erdos101R2H1R2H1Aux.four_points (hAall L hLA)
    have hsub_im : Finset.univ.image (fun i : Fin 4 => (pts L i).1) = S.filter (fun p => p ∈ L) := by
      apply Finset.eq_of_subset_of_card_le
      · intro q hq
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hq
        exact Finset.mem_filter.mpr ⟨(pts L i).2, hpts_mem L hLA i⟩
      · rw [hfour, Finset.card_image_of_injective _ (fun i j h => hpts_inj L hLA (Subtype.ext h)),
          Finset.card_univ, Fintype.card_fin]
    have hmem_iff : ∀ p, p ∈ S ∧ p ∈ L ↔ ∃ i : Fin 4, (pts L i).1 = p := by
      intro p
      rw [← Finset.mem_filter, ← hsub_im, Finset.mem_image]
      simp
    have hcard_one : ∀ j : Fin 4,
        ((S.filter (fun p => ∃ hp : p ∈ S, c ⟨p, hp⟩ = j)).filter (fun p => p ∈ L)).card = 1 := by
      intro j
      have heq : (S.filter (fun p => ∃ hp : p ∈ S, c ⟨p, hp⟩ = j)).filter (fun p => p ∈ L) =
          {(pts L j).1} := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨hpS, _, hcp⟩, hpL⟩
          obtain ⟨i, rfl⟩ := (hmem_iff p).mp ⟨hpS, hpL⟩
          have hci : c (pts L i) = j := by simpa using hcp
          rw [(hcol i).symm.trans hci]
        · rintro rfl
          exact ⟨⟨(pts L j).2, (pts L j).2, hcol j⟩, hpts_mem L hLA j⟩
      rw [heq, Finset.card_singleton]
    exact ⟨hAall L hLA, hcard_one 0, hcard_one 1, hcard_one 2, hcard_one 3⟩
