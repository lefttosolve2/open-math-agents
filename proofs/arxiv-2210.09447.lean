import OMAStatements.S_arxiv_2210_09447

open Finset OMA.S_arxiv_2210_09447

namespace OMA.P_arxiv_2210_09447

private def embed4 (f : Fin 4 → Fin 4) : Fin 10 → ℕ :=
  fun i => if h : i.val < 4 then (f ⟨i.val, h⟩).val else 0

private def purePow (p : Fin 10 × ℕ) : Fin 10 → ℕ :=
  fun j => if j = p.1 then p.2 else 0

private def dom1 : Finset (Fin 4 → Fin 4) :=
  Finset.univ.filter fun f => ∑ i : Fin 4, (f i).val ≤ 3

private def dom2 : Finset (Fin 10 × ℕ) :=
  (Finset.univ.filter fun i : Fin 10 => 4 ≤ i.val) ×ˢ Finset.Icc 1 3

private def M1 : Finset (Fin 10 → ℕ) := dom1.image embed4
private def M2 : Finset (Fin 10 → ℕ) := dom2.image purePow
private def M : Finset (Fin 10 → ℕ) := M1 ∪ M2

private lemma embed4_inj : Function.Injective embed4 := by
  intro f g hfg
  ext i
  have h := congr_fun hfg ⟨i.val, by omega⟩
  simp only [embed4, i.isLt, dite_true] at h
  exact h

private lemma monDeg_embed4 (f : Fin 4 → Fin 4) :
    monDeg (embed4 f) = ∑ i : Fin 4, (f i).val := by
  unfold monDeg embed4
  have hsplit : (Finset.univ : Finset (Fin 10)) =
      (Finset.univ.filter fun i : Fin 10 => i.val < 4) ∪
      (Finset.univ.filter fun i : Fin 10 => ¬ i.val < 4) := by
    ext i; simp; omega
  have hdisj : Disjoint (Finset.univ.filter fun i : Fin 10 => i.val < 4)
      (Finset.univ.filter fun i : Fin 10 => ¬ i.val < 4) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
  rw [hsplit, Finset.sum_union hdisj]
  have hzero : (∑ i ∈ Finset.univ.filter (fun i : Fin 10 => ¬ i.val < 4),
      if h : i.val < 4 then (f ⟨i.val, h⟩).val else 0) = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [Finset.mem_filter] at hi
    simp [hi.2]
  rw [hzero, add_zero]
  refine Finset.sum_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro a _ b _ h
    exact Fin.ext (by simpa [Fin.ext_iff] using h)
  · intro j _
    refine ⟨⟨j.val, by omega⟩, ?_, by ext; rfl⟩
    simp [j.isLt]
  · intro i hi
    have hlt : i.val < 4 := (Finset.mem_filter.mp hi).2
    simp [hlt]

private lemma monDeg_purePow (p : Fin 10 × ℕ) : monDeg (purePow p) = p.2 := by
  unfold monDeg purePow
  rw [Finset.sum_eq_single p.1]
  · simp
  · intro j _ hne; simp [hne]
  · intro h; exact absurd (Finset.mem_univ p.1) h

private lemma purePow_injOn : Set.InjOn purePow (dom2 : Set (Fin 10 × ℕ)) := by
  intro p hp q hq hpq
  simp only [Finset.mem_coe, dom2, Finset.mem_product, Finset.mem_filter, Finset.mem_univ,
    true_and, Finset.mem_Icc] at hp hq
  have hp1 : purePow p p.1 = p.2 := by simp [purePow]
  have hq1 : purePow q p.1 = p.2 := by rw [← hpq, hp1]
  have hfst : p.1 = q.1 := by
    by_contra hne
    simp [purePow, hne] at hq1
    omega
  have hsnd : p.2 = q.2 := by
    rw [hfst] at hq1
    simp [purePow] at hq1
    exact hq1.symm
  exact Prod.ext hfst hsnd

private lemma mem_M1_iff (u : Fin 10 → ℕ) :
    u ∈ M1 ↔ monDeg u ≤ 3 ∧ ∀ i : Fin 10, 4 ≤ i.val → u i = 0 := by
  constructor
  · intro hu
    rcases Finset.mem_image.mp hu with ⟨f, hf, rfl⟩
    rw [dom1, Finset.mem_filter] at hf
    refine ⟨by rw [monDeg_embed4]; exact hf.2, fun i hi => ?_⟩
    have hlt : ¬ i.val < 4 := by omega
    simp [embed4, hlt]
  · rintro ⟨hdeg, hzero⟩
    have hle3 : ∀ i : Fin 4, u ⟨i.val, by omega⟩ < 4 := by
      intro i
      have hle : u ⟨i.val, by omega⟩ ≤ monDeg u :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
      omega
    let f : Fin 4 → Fin 4 := fun i => ⟨u ⟨i.val, by omega⟩, hle3 i⟩
    have hu_eq : embed4 f = u := by
      ext i
      by_cases hlt : i.val < 4
      · simp [embed4, f, hlt]
      · simp [embed4, hlt, hzero i (by omega)]
    rw [← hu_eq]
    refine Finset.mem_image.mpr ⟨f, ?_, rfl⟩
    rw [dom1, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [← monDeg_embed4, hu_eq]
    exact hdeg

private lemma mem_M2_iff (u : Fin 10 → ℕ) :
    u ∈ M2 ↔ ∃ i : Fin 10, 4 ≤ i.val ∧ ∃ c : ℕ, 1 ≤ c ∧ c ≤ 3 ∧ u = purePow (i, c) := by
  constructor
  · intro hu
    rcases Finset.mem_image.mp hu with ⟨⟨i, c⟩, hp, rfl⟩
    simp only [dom2, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_Icc] at hp
    exact ⟨i, hp.1, c, hp.2.1, hp.2.2, rfl⟩
  · rintro ⟨i, hi, c, hc1, hc3, rfl⟩
    refine Finset.mem_image.mpr ⟨(i, c), ?_, rfl⟩
    simp [dom2, hi, hc1, hc3]

private lemma M1_disjoint_M2 : Disjoint M1 M2 := by
  rw [Finset.disjoint_left]
  intro u hu1 hu2
  rw [mem_M1_iff] at hu1
  rw [mem_M2_iff] at hu2
  rcases hu2 with ⟨i, hi, c, hc1, _, rfl⟩
  have h0 := hu1.2 i hi
  simp [purePow] at h0
  omega

private lemma M_isPure : IsPureOrderIdeal M 3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- Nonempty: 0 ∈ M
    refine ⟨0, Finset.mem_union_left _ ((mem_M1_iff 0).mpr ⟨?_, fun _ _ => rfl⟩)⟩
    simp [monDeg]
  · -- Downward closed
    intro u hu v hvu
    rcases Finset.mem_union.mp hu with hu1 | hu2
    · rw [mem_M1_iff] at hu1
      refine Finset.mem_union_left _ ((mem_M1_iff v).mpr ⟨?_, ?_⟩)
      · exact (Finset.sum_le_sum fun i _ => hvu i).trans hu1.1
      · intro i hi
        have := hvu i
        rw [hu1.2 i hi] at this
        exact Nat.eq_zero_of_le_zero this
    · rw [mem_M2_iff] at hu2
      rcases hu2 with ⟨i, hi, c, hc1, hc3, rfl⟩
      by_cases hvi : v i = 0
      · refine Finset.mem_union_left _ ((mem_M1_iff v).mpr ⟨?_, ?_⟩)
        · have hv0 : ∀ j : Fin 10, v j = 0 := by
            intro j
            have hj := hvu j
            by_cases hji : j = i
            · subst hji; exact hvi
            · simp [purePow, hji] at hj; exact hj
          simp [monDeg, hv0]
        · intro j _
          have hj := hvu j
          by_cases hji : j = i
          · subst hji; exact hvi
          · simp [purePow, hji] at hj; exact hj
      · refine Finset.mem_union_right _ ((mem_M2_iff v).mpr ⟨i, hi, v i, by omega, ?_, ?_⟩)
        · have := hvu i; simp [purePow] at this; omega
        · ext j
          by_cases hji : j = i
          · subst hji; simp [purePow]
          · have hj := hvu j
            simp [purePow, hji] at hj ⊢
            exact hj
  · -- monDeg u ≤ 3
    intro u hu
    rcases Finset.mem_union.mp hu with hu1 | hu2
    · exact ((mem_M1_iff u).mp hu1).1
    · rcases (mem_M2_iff u).mp hu2 with ⟨i, _, c, _, hc3, rfl⟩
      rw [monDeg_purePow]; exact hc3
  · -- Every u divides some w ∈ M with monDeg w = 3
    intro u hu
    rcases Finset.mem_union.mp hu with hu1 | hu2
    · rw [mem_M1_iff] at hu1
      let w : Fin 10 → ℕ := fun j => if j = 0 then u 0 + (3 - monDeg u) else u j
      have hwu : u ≤ w := by
        intro j; dsimp [w]; split_ifs with h
        · subst h; omega
        · exact le_rfl
      have hwdeg : monDeg w = 3 := by
        unfold monDeg
        have hsum : (∑ j : Fin 10, w j) = (∑ j : Fin 10, u j) + (3 - monDeg u) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 10)),
            ← Finset.add_sum_erase _ u (Finset.mem_univ (0 : Fin 10))]
          have heq : ∑ j ∈ Finset.univ.erase (0 : Fin 10), w j =
              ∑ j ∈ Finset.univ.erase (0 : Fin 10), u j := by
            refine Finset.sum_congr rfl fun j hj => ?_
            have hne : j ≠ 0 := (Finset.mem_erase.mp hj).1
            simp [w, hne]
          rw [heq]; simp [w]; omega
        rw [hsum]; unfold monDeg at *; omega
      have hwM : w ∈ M := Finset.mem_union_left _ ((mem_M1_iff w).mpr ⟨by omega, fun j hj => by
        have hne : j ≠ 0 := by intro h; subst h; simp at hj
        simp [w, hne, hu1.2 j hj]⟩)
      exact ⟨w, hwM, hwu, hwdeg⟩
    · rcases (mem_M2_iff u).mp hu2 with ⟨i, hi, c, hc1, hc3, rfl⟩
      let w := purePow (i, 3)
      have hwM : w ∈ M := Finset.mem_union_right _ ((mem_M2_iff w).mpr ⟨i, hi, 3, by omega, le_rfl, rfl⟩)
      have hle : purePow (i, c) ≤ w := by
        intro j; dsimp [w, purePow]; split_ifs <;> omega
      exact ⟨w, hwM, hle, monDeg_purePow (i, 3)⟩
  · -- Every variable x_i belongs to M
    intro i
    by_cases hlt : i.val < 4
    · refine Finset.mem_union_left _ ((mem_M1_iff _).mpr ⟨?_, ?_⟩)
      · have hdeg : monDeg (fun j : Fin 10 => if j = i then 1 else 0) = 1 := by
          unfold monDeg
          rw [Finset.sum_eq_single i] <;> simp
        omega
      · intro j hj
        have hne : j ≠ i := by intro h; subst h; omega
        simp [hne]
    · refine Finset.mem_union_right _ ((mem_M2_iff _).mpr ⟨i, by omega, 1, le_rfl, by omega, rfl⟩)

private lemma card_M1_deg (d : ℕ) :
    (M1.filter fun u => monDeg u = d).card =
      (dom1.filter fun f => ∑ i : Fin 4, (f i).val = d).card := by
  have hfilter : M1.filter (fun u => monDeg u = d) =
      (dom1.filter fun f => ∑ i : Fin 4, (f i).val = d).image embed4 := by
    ext u
    simp only [M1, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨f, hf, rfl⟩, hd⟩
      exact ⟨f, ⟨hf, by rw [← monDeg_embed4]; exact hd⟩, rfl⟩
    · rintro ⟨f, ⟨hf, hd⟩, rfl⟩
      exact ⟨⟨f, hf, rfl⟩, by rw [monDeg_embed4]; exact hd⟩
  rw [hfilter, Finset.card_image_of_injective _ embed4_inj]

private lemma card_M2_deg (d : ℕ) :
    (M2.filter fun u => monDeg u = d).card =
      (dom2.filter fun p => p.2 = d).card := by
  have hfilter : M2.filter (fun u => monDeg u = d) =
      (dom2.filter fun p => p.2 = d).image purePow := by
    ext u
    simp only [M2, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨p, hp, rfl⟩, hd⟩
      exact ⟨p, ⟨hp, by rw [← monDeg_purePow]; exact hd⟩, rfl⟩
    · rintro ⟨p, ⟨hp, hd⟩, rfl⟩
      exact ⟨⟨p, hp, rfl⟩, by rw [monDeg_purePow]; exact hd⟩
  rw [hfilter, Finset.card_image_of_injOn (purePow_injOn.mono (by
    intro p hp; exact (Finset.mem_filter.mp hp).1))]

private lemma oSeq_M (d : ℕ) :
    oSeq M d =
      (dom1.filter fun f => ∑ i : Fin 4, (f i).val = d).card +
      (dom2.filter fun p => p.2 = d).card := by
  unfold oSeq M
  rw [Finset.filter_union, Finset.card_union_of_disjoint
    (M1_disjoint_M2.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
    card_M1_deg, card_M2_deg]

private lemma oSeq_M_1 : oSeq M 1 = 10 := by
  rw [oSeq_M]; decide

private lemma oSeq_M_2 : oSeq M 2 = 16 := by
  rw [oSeq_M]; decide

private lemma oSeq_M_3 : oSeq M 3 = 26 := by
  rw [oSeq_M]; decide

end OMA.P_arxiv_2210_09447

open OMA.P_arxiv_2210_09447 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2210_09447.main) := by
  intro h
  have hle := h 10 3 M M_isPure 2 (by norm_num) (by norm_num)
  norm_num [oSeq_M_1, oSeq_M_2, oSeq_M_3] at hle
