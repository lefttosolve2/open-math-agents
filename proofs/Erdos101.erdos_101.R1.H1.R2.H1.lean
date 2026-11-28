import OMAReductions.R_Erdos101_erdos_101_R1_H1_R2

-- Problem: Erdos101.erdos_101.R1.H1.R2.H1
-- Credit: @mijuny

namespace Erdos101R1H1R2H1Aux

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

end Erdos101R1H1R2H1Aux

open EuclideanGeometry

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R2.H1 := by
  classical
  intro δ hδ
  refine ⟨δ / 256, by positivity, 0, ?_⟩
  intro S T _ hTS _ A hAcard hA
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · refine ⟨∅, ∅, ∅, ∅, Finset.empty_subset _, Finset.empty_subset _, Finset.empty_subset _,
      Finset.empty_subset _, Finset.disjoint_empty_left _, Finset.disjoint_empty_left _,
      Finset.disjoint_empty_left _, Finset.disjoint_empty_left _, Finset.disjoint_empty_left _,
      Finset.disjoint_empty_left _, ∅, Finset.Subset.rfl, ?_, by simp⟩
    simp only [Finset.card_empty, Nat.cast_zero] at hAcard ⊢
    nlinarith
  have hS_ne : S.Nonempty := by
    obtain ⟨L, hL⟩ := hAne
    obtain ⟨_, p, hpT, _⟩ := hA L hL
    exact ⟨p, hTS hpT⟩
  obtain ⟨s₀, hs₀⟩ := hS_ne
  have hex : ∀ L ∈ A, ∃ f : Fin 4 → S, Function.Injective f ∧ (f 0).1 ∈ T ∧
      ∀ i : Fin 4, (f i).1 ∈ L := by
    intro L hL
    obtain ⟨hfour, p₀, hp₀T, hp₀L⟩ := hA L hL
    have hp₀S : p₀ ∈ S := hTS hp₀T
    have hcard4 : (S.filter (fun p => p ∈ L)).card = 4 :=
      OMA.R_Erdos101_erdos_101_R1.four_points hfour
    let R := (S.filter (fun p => p ∈ L)).erase p₀
    have hRcard : R.card = 3 := by
      rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hp₀S, hp₀L⟩), hcard4]
    let e : R ≃ Fin 3 := R.equivFinOfCardEq hRcard
    let f : Fin 4 → S
      | ⟨0, _⟩ => ⟨p₀, hp₀S⟩
      | ⟨1, _⟩ => ⟨(e.symm 0).1, (Finset.mem_filter.mp (Finset.mem_erase.mp (e.symm 0).2).2).1⟩
      | ⟨2, _⟩ => ⟨(e.symm 1).1, (Finset.mem_filter.mp (Finset.mem_erase.mp (e.symm 1).2).2).1⟩
      | ⟨3, _⟩ => ⟨(e.symm 2).1, (Finset.mem_filter.mp (Finset.mem_erase.mp (e.symm 2).2).2).1⟩
    have hneq : ∀ a : Fin 3, (e.symm a).1 ≠ p₀ := fun a => (Finset.mem_erase.mp (e.symm a).2).1
    have heinj : ∀ a b : Fin 3, (e.symm a).1 = (e.symm b).1 → a = b := fun a b h =>
      e.symm.injective (Subtype.ext h)
    refine ⟨f, ?_, ?_, ?_⟩
    · intro i j hij
      have hv : (f i).1 = (f j).1 := congrArg Subtype.val hij
      fin_cases i <;> fin_cases j <;> dsimp [f] at hv ⊢
      · exfalso; exact hneq 0 hv.symm
      · exfalso; exact hneq 1 hv.symm
      · exfalso; exact hneq 2 hv.symm
      · exfalso; exact hneq 0 hv
      · exfalso; exact absurd (heinj 0 1 hv) (by decide)
      · exfalso; exact absurd (heinj 0 2 hv) (by decide)
      · exfalso; exact hneq 1 hv
      · exfalso; exact absurd (heinj 1 0 hv) (by decide)
      · exfalso; exact absurd (heinj 1 2 hv) (by decide)
      · exfalso; exact hneq 2 hv
      · exfalso; exact absurd (heinj 2 0 hv) (by decide)
      · exfalso; exact absurd (heinj 2 1 hv) (by decide)
    · exact hp₀T
    · intro i
      fin_cases i
      · exact hp₀L
      · exact (Finset.mem_filter.mp (Finset.mem_erase.mp (e.symm 0).2).2).2
      · exact (Finset.mem_filter.mp (Finset.mem_erase.mp (e.symm 1).2).2).2
      · exact (Finset.mem_filter.mp (Finset.mem_erase.mp (e.symm 2).2).2).2
  let pts : AffineSubspace ℝ ℝ² → Fin 4 → S := fun L =>
    if hL : L ∈ A then Classical.choose (hex L hL) else fun _ => ⟨s₀, hs₀⟩
  have hpts : ∀ L (hL : L ∈ A), Function.Injective (pts L) ∧ (pts L 0).1 ∈ T ∧
      ∀ i : Fin 4, (pts L i).1 ∈ L := by
    intro L hL
    simp only [pts, dif_pos hL]
    exact Classical.choose_spec (hex L hL)
  obtain ⟨c, hc⟩ := Erdos101R1H1R2H1Aux.rainbow_averaging S A 4 (by omega) pts
    (fun L hL => (hpts L hL).1)
  let V0 := S.filter (fun p => p ∈ T ∧ ∃ hp : p ∈ S, c ⟨p, hp⟩ = 0)
  let V1 := S.filter (fun p => ∃ hp : p ∈ S, c ⟨p, hp⟩ = 1)
  let V2 := S.filter (fun p => ∃ hp : p ∈ S, c ⟨p, hp⟩ = 2)
  let V3 := S.filter (fun p => ∃ hp : p ∈ S, c ⟨p, hp⟩ = 3)
  let B := A.filter (fun L => ∀ i : Fin 4, c (pts L i) = i)
  have hdisj_color : ∀ (a b : Fin 4), a ≠ b →
      Disjoint (S.filter (fun p => ∃ hp : p ∈ S, c ⟨p, hp⟩ = a))
        (S.filter (fun p => ∃ hp : p ∈ S, c ⟨p, hp⟩ = b)) := by
    intro a b hab
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    obtain ⟨_, hpS, hc1⟩ := Finset.mem_filter.mp hp1
    obtain ⟨_, _, hc2⟩ := Finset.mem_filter.mp hp2
    exact hab (hc1.symm.trans hc2)
  have hV0_sub : V0 ⊆ S.filter (fun p => ∃ hp : p ∈ S, c ⟨p, hp⟩ = 0) := by
    intro p hp
    obtain ⟨hpS, _, h0⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨hpS, h0⟩
  refine ⟨V0, V1, V2, V3,
    fun p hp => (Finset.mem_filter.mp hp).2.1,
    Finset.filter_subset _ _, Finset.filter_subset _ _, Finset.filter_subset _ _,
    (hdisj_color 0 1 (by decide)).mono_left hV0_sub,
    (hdisj_color 0 2 (by decide)).mono_left hV0_sub,
    (hdisj_color 0 3 (by decide)).mono_left hV0_sub,
    hdisj_color 1 2 (by decide),
    hdisj_color 1 3 (by decide),
    hdisj_color 2 3 (by decide),
    B, Finset.filter_subset _ _, ?_, ?_⟩
  · have hcR : (A.card : ℝ) ≤ 256 * (B.card : ℝ) := by
      have : A.card ≤ 256 * B.card := by simpa using hc
      exact_mod_cast this
    linarith
  · intro L hLB
    obtain ⟨hLA, hcol⟩ := Finset.mem_filter.mp hLB
    obtain ⟨hinj, hp0T, hmemL⟩ := hpts L hLA
    have hfour := OMA.R_Erdos101_erdos_101_R1.four_points (hA L hLA).1
    have hsub_im : Finset.univ.image (fun i : Fin 4 => (pts L i).1) = S.filter (fun p => p ∈ L) := by
      apply Finset.eq_of_subset_of_card_le
      · intro q hq
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hq
        exact Finset.mem_filter.mpr ⟨(pts L i).2, hmemL i⟩
      · rw [hfour, Finset.card_image_of_injective _ (fun i j h => hinj (Subtype.ext h)),
          Finset.card_univ, Fintype.card_fin]
    have hmem_iff : ∀ p, p ∈ S ∧ p ∈ L ↔ ∃ i : Fin 4, (pts L i).1 = p := by
      intro p
      rw [← Finset.mem_filter, ← hsub_im, Finset.mem_image]
      simp
    have hcard_one : ∀ (j : Fin 4) (U : Finset ℝ²),
        (∀ p, p ∈ U ↔ p ∈ S ∧ (j = 0 → p ∈ T) ∧ ∃ hp : p ∈ S, c ⟨p, hp⟩ = j) →
        (U.filter (fun p => p ∈ L)).card = 1 := by
      intro j U hU
      have heq : U.filter (fun p => p ∈ L) = {(pts L j).1} := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_singleton, hU]
        constructor
        · rintro ⟨⟨hpS, _, _, hcp⟩, hpL⟩
          obtain ⟨i, rfl⟩ := (hmem_iff p).mp ⟨hpS, hpL⟩
          have hci : c (pts L i) = j := by simpa using hcp
          have hij : i = j := (hcol i).symm.trans hci
          rw [hij]
        · rintro rfl
          refine ⟨⟨(pts L j).2, ?_, (pts L j).2, hcol j⟩, hmemL j⟩
          intro hj0
          subst hj0
          exact hp0T
      rw [heq, Finset.card_singleton]
    refine ⟨hcard_one 0 V0 (fun p => by simp [V0]),
      hcard_one 1 V1 (fun p => by simp [V1]),
      hcard_one 2 V2 (fun p => by simp [V2]),
      hcard_one 3 V3 (fun p => by simp [V3])⟩
