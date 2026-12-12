import OMAReductions.R_VizingConjecture_vizing_conjecture_R3_H2_R2

-- Step VizingConjecture.vizing_conjecture.R3.H2.R2.H1: hypothesis H1 of reduction VizingConjecture.vizing_conjecture.R3.H2.R2
-- Credit: @walterreade

namespace OMA.VizingDomTwo

open Classical SimpleGraph

private lemma exists_nonadj_of_dom_eq_two {α : Type} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (hG : G.dominationNumber = 2) (v : α) :
    ∃ w : α, w ≠ v ∧ ¬ G.Adj v w := by
  by_contra h
  push Not at h
  have hdom : G.IsDominating (({v} : Finset α) : Set α) := by
    intro w
    by_cases hw : w = v
    · left; simp [hw]
    · right; exact ⟨v, by simp, (h w hw).symm⟩
  have hle := dominationNumber_le_of_isDominating G {v} hdom
  simp only [Finset.card_singleton] at hle
  omega

private lemma nonempty_of_dom_eq_two {α : Type} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (hG : G.dominationNumber = 2) : Nonempty α := by
  by_contra hempty
  rw [not_nonempty_iff] at hempty
  have hdom : G.IsDominating ((∅ : Finset α) : Set α) := fun x => isEmptyElim x
  have hle := dominationNumber_le_of_isDominating G ∅ hdom
  simp only [Finset.card_empty] at hle
  omega

private lemma exists_complement_bipartition {α : Type} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (hG : G.dominationNumber = 2) :
    ∃ X : Finset α,
      X.Nonempty ∧ (∃ y : α, y ∉ X) ∧
      (∀ x ∈ X, ∃ y : α, y ∉ X ∧ ¬ G.Adj x y) ∧
      (∀ y : α, y ∉ X → ∃ x ∈ X, ¬ G.Adj y x) := by
  classical
  let nonN : Finset α → α → Finset α :=
    fun X x => Finset.univ.filter (fun y => y ∉ X ∧ ¬ G.Adj x y)
  let cutSize : Finset α → ℕ := fun X => ∑ x ∈ X, (nonN X x).card
  obtain ⟨X, _, hXmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Finset α)) cutSize
    Finset.univ_nonempty
  have hmax : ∀ Y : Finset α, cutSize Y ≤ cutSize X := fun Y => hXmax Y (Finset.mem_univ Y)
  have hX_out : ∀ x ∈ X, ∃ y : α, y ∉ X ∧ ¬ G.Adj x y := by
    intro x hx
    by_contra hno
    push Not at hno
    have hfx0 : (nonN X x).card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro y hy
      simp only [nonN, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      exact hy.2 (hno y hy.1)
    obtain ⟨w, hwx, hnw⟩ := exists_nonadj_of_dom_eq_two G hG x
    have hwX : w ∈ X := by
      by_contra hw
      exact hnw (hno w hw)
    have hwe : w ∈ X.erase x := Finset.mem_erase.mpr ⟨hwx, hwX⟩
    have hle_each : ∀ z ∈ X.erase x, (nonN X z).card ≤ (nonN (X.erase x) z).card := by
      intro z hz
      apply Finset.card_le_card
      intro y hy
      simp only [nonN, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      exact ⟨fun h => hy.1 (Finset.mem_of_mem_erase h), hy.2⟩
    have hlt_w : (nonN X w).card < (nonN (X.erase x) w).card := by
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun y hy => ?_, fun heq => ?_⟩
      · simp only [nonN, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        exact ⟨fun h => hy.1 (Finset.mem_of_mem_erase h), hy.2⟩
      · have hx_in : x ∈ nonN (X.erase x) w := by
          simp only [nonN, Finset.mem_filter, Finset.mem_univ, Finset.mem_erase,
            ne_eq, not_true_eq_false, false_and, not_false_eq_true, true_and]
          exact fun h => hnw h.symm
        rw [← heq] at hx_in
        simp only [nonN, Finset.mem_filter, Finset.mem_univ, true_and] at hx_in
        exact hx_in.1 hx
    have hsum_lt : ∑ z ∈ X.erase x, (nonN X z).card <
        ∑ z ∈ X.erase x, (nonN (X.erase x) z).card :=
      Finset.sum_lt_sum hle_each ⟨w, hwe, hlt_w⟩
    have hsum_eq : ∑ z ∈ X.erase x, (nonN X z).card = cutSize X := by
      dsimp only [cutSize]
      rw [← Finset.add_sum_erase X (fun z => (nonN X z).card) hx, hfx0, zero_add]
    have hcut_gt : cutSize X < cutSize (X.erase x) := by
      dsimp only [cutSize] at hsum_eq ⊢
      omega
    exact not_lt_of_ge (hmax (X.erase x)) hcut_gt
  have hY_in : ∀ y : α, y ∉ X → ∃ x ∈ X, ¬ G.Adj y x := by
    intro y hy
    by_contra hno
    push Not at hno
    obtain ⟨w, hwy, hnw⟩ := exists_nonadj_of_dom_eq_two G hG y
    have hw_notX : w ∉ X := by
      intro hwX
      exact hnw (hno w hwX)
    have hfy_pos : 0 < (nonN (insert y X) y).card := by
      rw [Finset.card_pos]
      refine ⟨w, ?_⟩
      simp only [nonN, Finset.mem_filter, Finset.mem_univ, Finset.mem_insert,
        not_or, true_and]
      exact ⟨⟨hwy, hw_notX⟩, hnw⟩
    have hsame : ∀ x ∈ X, nonN (insert y X) x = nonN X x := by
      intro x hx
      ext z
      simp only [nonN, Finset.mem_filter, Finset.mem_univ, Finset.mem_insert,
        not_or, true_and]
      constructor
      · rintro ⟨⟨_, hzX⟩, hadj⟩; exact ⟨hzX, hadj⟩
      · rintro ⟨hzX, hadj⟩
        refine ⟨⟨?_, hzX⟩, hadj⟩
        rintro rfl
        exact hadj (hno x hx).symm
    have hcut_eq : cutSize (insert y X) = (nonN (insert y X) y).card + cutSize X := by
      dsimp only [cutSize]
      rw [Finset.sum_insert hy]
      congr 1
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [hsame x hx]
    have hcut_gt : cutSize X < cutSize (insert y X) := by omega
    exact not_lt_of_ge (hmax (insert y X)) hcut_gt
  obtain ⟨v₀⟩ := nonempty_of_dom_eq_two G hG
  have hXne : X.Nonempty := by
    by_cases hv : v₀ ∈ X
    · exact ⟨v₀, hv⟩
    · obtain ⟨x, hx, _⟩ := hY_in v₀ hv
      exact ⟨x, hx⟩
  have hYne : ∃ y : α, y ∉ X := by
    obtain ⟨x, hx⟩ := hXne
    obtain ⟨y, hy, _⟩ := hX_out x hx
    exact ⟨y, hy⟩
  exact ⟨X, hXne, hYne, hX_out, hY_in⟩

theorem vizing_dom_eq_two {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (G : SimpleGraph α) (H : SimpleGraph β) (hG : G.dominationNumber = 2) :
    G.dominationNumber * H.dominationNumber ≤ (G □ H).dominationNumber := by
  classical
  obtain ⟨X, ⟨x₀, hx₀⟩, ⟨y₀, hy₀⟩, hX_out, hY_in⟩ := exists_complement_bipartition G hG
  obtain ⟨D, hD, hDcard⟩ := exists_isNDominatingSet_dominationNumber (G □ H)
  let col : β → Finset α := fun h => Finset.univ.filter (fun u => (u, h) ∈ D)
  let C2 : Finset β := Finset.univ.filter (fun h => 2 ≤ (col h).card)
  let A : Finset β := Finset.univ.filter (fun h => (col h).card = 1 ∧ ∃ u ∈ X, (u, h) ∈ D)
  let B : Finset β := Finset.univ.filter (fun h => (col h).card = 1 ∧ ∃ u : α, u ∉ X ∧ (u, h) ∈ D)
  let S1 : Finset β := A ∪ C2
  let S2 : Finset β := B ∪ C2
  have hmem_S1_of_X : ∀ {u : α} {z : β}, u ∈ X → (u, z) ∈ D → z ∈ S1 := by
    intro u z hu huz
    have hu_col : u ∈ col z := Finset.mem_filter.mpr ⟨Finset.mem_univ u, huz⟩
    have hpos : 1 ≤ (col z).card := Finset.card_pos.mpr ⟨u, hu_col⟩
    by_cases h2 : 2 ≤ (col z).card
    · exact Finset.mem_union_right A (Finset.mem_filter.mpr ⟨Finset.mem_univ z, h2⟩)
    · have h1 : (col z).card = 1 := by omega
      exact Finset.mem_union_left C2 (Finset.mem_filter.mpr ⟨Finset.mem_univ z, h1, u, hu, huz⟩)
  have hmem_S2_of_notX : ∀ {u : α} {z : β}, u ∉ X → (u, z) ∈ D → z ∈ S2 := by
    intro u z hu huz
    have hu_col : u ∈ col z := Finset.mem_filter.mpr ⟨Finset.mem_univ u, huz⟩
    have hpos : 1 ≤ (col z).card := Finset.card_pos.mpr ⟨u, hu_col⟩
    by_cases h2 : 2 ≤ (col z).card
    · exact Finset.mem_union_right B (Finset.mem_filter.mpr ⟨Finset.mem_univ z, h2⟩)
    · have h1 : (col z).card = 1 := by omega
      exact Finset.mem_union_left C2 (Finset.mem_filter.mpr ⟨Finset.mem_univ z, h1, u, hu, huz⟩)
  have hS1_dom : H.IsDominating (S1 : Set β) := by
    intro h
    by_cases h2 : 2 ≤ (col h).card
    · exact Or.inl (Finset.mem_coe.mpr (Finset.mem_union_right A (Finset.mem_filter.mpr ⟨Finset.mem_univ h, h2⟩)))
    · by_cases h1 : (col h).card = 1
      · obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp h1
        have huD : (u, h) ∈ D := by
          have : u ∈ col h := by rw [hu_eq]; simp
          exact (Finset.mem_filter.mp this).2
        by_cases huX : u ∈ X
        · exact Or.inl (Finset.mem_coe.mpr (hmem_S1_of_X huX huD))
        · obtain ⟨x, hxX, hnx⟩ := hY_in u huX
          have hxu : x ≠ u := fun heq => huX (heq ▸ hxX)
          rcases hD (x, h) with hmem | ⟨⟨v, z⟩, hvzD, hadj⟩
          · have hx_col : x ∈ col h := Finset.mem_filter.mpr ⟨Finset.mem_univ x, Finset.mem_coe.mp hmem⟩
            rw [hu_eq, Finset.mem_singleton] at hx_col
            exact absurd hx_col hxu
          · rw [boxProd_adj] at hadj
            rcases hadj with ⟨hxv, rfl⟩ | ⟨hhz, rfl⟩
            · have hv_col : v ∈ col h := Finset.mem_filter.mpr ⟨Finset.mem_univ v, Finset.mem_coe.mp hvzD⟩
              rw [hu_eq, Finset.mem_singleton] at hv_col
              subst hv_col
              exact absurd hxv.symm hnx
            · exact Or.inr ⟨z, Finset.mem_coe.mpr (hmem_S1_of_X hxX (Finset.mem_coe.mp hvzD)), hhz⟩
      · have h0 : col h = ∅ := Finset.card_eq_zero.mp (by omega)
        rcases hD (x₀, h) with hmem | ⟨⟨v, z⟩, hvzD, hadj⟩
        · have : x₀ ∈ col h := Finset.mem_filter.mpr ⟨Finset.mem_univ x₀, Finset.mem_coe.mp hmem⟩
          rw [h0] at this; exact absurd this (Finset.notMem_empty x₀)
        · rw [boxProd_adj] at hadj
          rcases hadj with ⟨_, rfl⟩ | ⟨hhz, rfl⟩
          · have : v ∈ col h := Finset.mem_filter.mpr ⟨Finset.mem_univ v, Finset.mem_coe.mp hvzD⟩
            rw [h0] at this; exact absurd this (Finset.notMem_empty v)
          · exact Or.inr ⟨z, Finset.mem_coe.mpr (hmem_S1_of_X hx₀ (Finset.mem_coe.mp hvzD)), hhz⟩
  have hS2_dom : H.IsDominating (S2 : Set β) := by
    intro h
    by_cases h2 : 2 ≤ (col h).card
    · exact Or.inl (Finset.mem_coe.mpr (Finset.mem_union_right B (Finset.mem_filter.mpr ⟨Finset.mem_univ h, h2⟩)))
    · by_cases h1 : (col h).card = 1
      · obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp h1
        have huD : (u, h) ∈ D := by
          have : u ∈ col h := by rw [hu_eq]; simp
          exact (Finset.mem_filter.mp this).2
        by_cases huX : u ∈ X
        · obtain ⟨y, hyX, hny⟩ := hX_out u huX
          have hyu : y ≠ u := fun heq => hyX (heq ▸ huX)
          rcases hD (y, h) with hmem | ⟨⟨v, z⟩, hvzD, hadj⟩
          · have hy_col : y ∈ col h := Finset.mem_filter.mpr ⟨Finset.mem_univ y, Finset.mem_coe.mp hmem⟩
            rw [hu_eq, Finset.mem_singleton] at hy_col
            exact absurd hy_col hyu
          · rw [boxProd_adj] at hadj
            rcases hadj with ⟨hyv, rfl⟩ | ⟨hhz, rfl⟩
            · have hv_col : v ∈ col h := Finset.mem_filter.mpr ⟨Finset.mem_univ v, Finset.mem_coe.mp hvzD⟩
              rw [hu_eq, Finset.mem_singleton] at hv_col
              subst hv_col
              exact absurd hyv.symm hny
            · exact Or.inr ⟨z, Finset.mem_coe.mpr (hmem_S2_of_notX hyX (Finset.mem_coe.mp hvzD)), hhz⟩
        · exact Or.inl (Finset.mem_coe.mpr (hmem_S2_of_notX huX huD))
      · have h0 : col h = ∅ := Finset.card_eq_zero.mp (by omega)
        rcases hD (y₀, h) with hmem | ⟨⟨v, z⟩, hvzD, hadj⟩
        · have : y₀ ∈ col h := Finset.mem_filter.mpr ⟨Finset.mem_univ y₀, Finset.mem_coe.mp hmem⟩
          rw [h0] at this; exact absurd this (Finset.notMem_empty y₀)
        · rw [boxProd_adj] at hadj
          rcases hadj with ⟨_, rfl⟩ | ⟨hhz, rfl⟩
          · have : v ∈ col h := Finset.mem_filter.mpr ⟨Finset.mem_univ v, Finset.mem_coe.mp hvzD⟩
            rw [h0] at this; exact absurd this (Finset.notMem_empty v)
          · exact Or.inr ⟨z, Finset.mem_coe.mpr (hmem_S2_of_notX hy₀ (Finset.mem_coe.mp hvzD)), hhz⟩
  have hS1_le : H.dominationNumber ≤ S1.card := dominationNumber_le_of_isDominating H S1 hS1_dom
  have hS2_le : H.dominationNumber ≤ S2.card := dominationNumber_le_of_isDominating H S2 hS2_dom
  have hdisj_AB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro h hA hB
    simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hA hB
    obtain ⟨h1, u1, hu1X, hu1D⟩ := hA
    obtain ⟨_, u2, hu2X, hu2D⟩ := hB
    obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp h1
    have h1eq : u1 = u := by
      have : u1 ∈ col h := Finset.mem_filter.mpr ⟨Finset.mem_univ u1, hu1D⟩
      rwa [hu_eq, Finset.mem_singleton] at this
    have h2eq : u2 = u := by
      have : u2 ∈ col h := Finset.mem_filter.mpr ⟨Finset.mem_univ u2, hu2D⟩
      rwa [hu_eq, Finset.mem_singleton] at this
    exact hu2X (h2eq ▸ h1eq ▸ hu1X)
  have hdisj_AC : Disjoint A C2 := by
    rw [Finset.disjoint_left]
    intro h hA hC
    simp only [A, C2, Finset.mem_filter, Finset.mem_univ, true_and] at hA hC
    omega
  have hdisj_BC : Disjoint B C2 := by
    rw [Finset.disjoint_left]
    intro h hB hC
    simp only [B, C2, Finset.mem_filter, Finset.mem_univ, true_and] at hB hC
    omega
  have hsum_S : S1.card + S2.card ≤ ∑ h : β, (col h).card := by
    have hcard_S1 : S1.card = A.card + C2.card := Finset.card_union_of_disjoint hdisj_AC
    have hcard_S2 : S2.card = B.card + C2.card := Finset.card_union_of_disjoint hdisj_BC
    have hA_eq : A.card = ∑ h : β, if h ∈ A then 1 else 0 := by simp
    have hB_eq : B.card = ∑ h : β, if h ∈ B then 1 else 0 := by simp
    have hC_eq : 2 * C2.card = ∑ h : β, if h ∈ C2 then 2 else 0 := by simp [mul_comm]
    have htot : S1.card + S2.card =
        ∑ h : β, ((if h ∈ A then 1 else 0) + (if h ∈ B then 1 else 0) + (if h ∈ C2 then 2 else 0)) := by
      rw [hcard_S1, hcard_S2]
      have : A.card + C2.card + (B.card + C2.card) = A.card + B.card + 2 * C2.card := by omega
      rw [this, hA_eq, hB_eq, hC_eq, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    rw [htot]
    refine Finset.sum_le_sum fun h _ => ?_
    by_cases hA : h ∈ A
    · have hB : h ∉ B := Finset.disjoint_left.mp hdisj_AB hA
      have hC : h ∉ C2 := Finset.disjoint_left.mp hdisj_AC hA
      have h1 : (col h).card = 1 := (Finset.mem_filter.mp hA).2.1
      simp [hA, hB, hC, h1]
    · by_cases hB : h ∈ B
      · have hC : h ∉ C2 := Finset.disjoint_left.mp hdisj_BC hB
        have h1 : (col h).card = 1 := (Finset.mem_filter.mp hB).2.1
        simp [hA, hB, hC, h1]
      · by_cases hC : h ∈ C2
        · have h2 : 2 ≤ (col h).card := (Finset.mem_filter.mp hC).2
          simp [hA, hB, hC, h2]
        · simp [hA, hB, hC]
  have hD_eq_sum : D.card = ∑ h : β, (col h).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun h _ => ?_
    refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
    · intro ⟨u, h'⟩ hp
      simp only [Finset.mem_filter] at hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, hp.2 ▸ hp.1⟩
    · intro ⟨u1, h1⟩ hp1 ⟨u2, h2⟩ hp2 heq
      simp only [Finset.mem_filter] at hp1 hp2
      exact Prod.ext heq (hp1.2.trans hp2.2.symm)
    · intro u hu
      exact ⟨(u, h), Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).2, rfl⟩, rfl⟩
  rw [hG]
  omega

end OMA.VizingDomTwo

theorem OMA.solution : OMA.R_VizingConjecture_vizing_conjecture_R3_H2_R2.H1 :=
  fun G H hG _ _ _ _ _ => OMA.VizingDomTwo.vizing_dom_eq_two G H hG
