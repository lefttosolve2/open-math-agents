import OMAReductions.R_arxiv_2010_11112_R1

/-! For `n = 2`, `G₂(d)` is the path on `d + 1` vertices, so `indDom 2 d = gamma 2 d = (d + 3) / 3`. -/

namespace OMA.P_arxiv_2010_11112_R1_H1

open OMA.S_arxiv_2010_11112

private def pt (d a : ℕ) : Fin 2 → ℕ := ![a, d - a]

private lemma pt_mem_verts {d a : ℕ} (ha : a ≤ d) : pt d a ∈ verts 2 d := by
  unfold verts
  rw [Finset.mem_filter, Fintype.mem_piFinset]
  refine ⟨fun i => ?_, ?_⟩
  · fin_cases i <;> simp [pt, Finset.mem_range] <;> omega
  · simp [Fin.sum_univ_two, pt]; omega

private lemma eq_pt_of_mem_verts {d : ℕ} {v : Fin 2 → ℕ} (hv : v ∈ verts 2 d) :
    v 0 ≤ d ∧ v = pt d (v 0) := by
  unfold verts at hv
  rw [Finset.mem_filter] at hv
  have hsum : v 0 + v 1 = d := by simpa [Fin.sum_univ_two] using hv.2
  refine ⟨by omega, ?_⟩
  ext i
  fin_cases i <;> simp [pt] <;> omega

private lemma adj_iff {d : ℕ} {u v : Fin 2 → ℕ} (hu : u ∈ verts 2 d) (hv : v ∈ verts 2 d) :
    adj 2 d u v ↔ u 0 + 1 = v 0 ∨ v 0 + 1 = u 0 := by
  obtain ⟨hu0, hueq⟩ := eq_pt_of_mem_verts hu
  obtain ⟨hv0, hveq⟩ := eq_pt_of_mem_verts hv
  have hu1 : u 1 = d - u 0 := by rw [hueq]; rfl
  have hv1 : v 1 = d - v 0 := by rw [hveq]; rfl
  unfold adj
  rw [Fin.sum_univ_two, hu1, hv1]
  omega

private lemma card_verts (d : ℕ) : (verts 2 d).card = d + 1 := by
  have heq : verts 2 d = (Finset.range (d + 1)).image (pt d) := by
    ext v
    simp only [Finset.mem_image, Finset.mem_range]
    constructor
    · intro hv
      obtain ⟨hv0, hveq⟩ := eq_pt_of_mem_verts hv
      exact ⟨v 0, by omega, hveq.symm⟩
    · rintro ⟨a, ha, rfl⟩
      exact pt_mem_verts (by omega)
  rw [heq, Finset.card_image_of_injOn, Finset.card_range]
  intro a _ b _ hab
  exact congrFun hab 0

private lemma lower_bound (d : ℕ) {D : Finset (Fin 2 → ℕ)} (hD : IsDominating 2 d D) :
    (d + 3) / 3 ≤ D.card := by
  classical
  have hcov : verts 2 d ⊆ D.biUnion (fun u => {pt d (u 0), pt d (u 0 + 1), pt d (u 0 - 1)}) := by
    intro v hv
    obtain ⟨hv0, hveq⟩ := eq_pt_of_mem_verts hv
    rcases hD.2 v hv with hmem | ⟨u, huD, hadj⟩
    · refine Finset.mem_biUnion.mpr ⟨v, hmem, ?_⟩
      rw [hveq]; exact Finset.mem_insert_self _ _
    · have hu := hD.1 huD
      rw [adj_iff hu hv] at hadj
      refine Finset.mem_biUnion.mpr ⟨u, huD, ?_⟩
      rcases hadj with h1 | h2
      · rw [hveq, ← h1]
        exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      · have hsub : v 0 = u 0 - 1 := by omega
        rw [hveq, hsub]
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hle : (verts 2 d).card ≤ 3 * D.card := by
    calc (verts 2 d).card
        ≤ (D.biUnion (fun u => {pt d (u 0), pt d (u 0 + 1), pt d (u 0 - 1)})).card :=
          Finset.card_le_card hcov
      _ ≤ ∑ u ∈ D, ({pt d (u 0), pt d (u 0 + 1), pt d (u 0 - 1)} : Finset (Fin 2 → ℕ)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _u ∈ D, 3 := by
          apply Finset.sum_le_sum
          intro u _
          calc ({pt d (u 0), pt d (u 0 + 1), pt d (u 0 - 1)} : Finset (Fin 2 → ℕ)).card
              ≤ ({pt d (u 0 + 1), pt d (u 0 - 1)} : Finset (Fin 2 → ℕ)).card + 1 :=
                Finset.card_insert_le _ _
            _ ≤ ({pt d (u 0 - 1)} : Finset (Fin 2 → ℕ)).card + 1 + 1 :=
                Nat.add_le_add_right (Finset.card_insert_le _ _) 1
            _ = 3 := by simp
      _ = 3 * D.card := by simp [Nat.mul_comm]
  rw [card_verts] at hle
  omega

private lemma upper_witness (d : ℕ) :
    ∃ D : Finset (Fin 2 → ℕ), IsDominating 2 d D ∧ IsIndep 2 d D ∧ D.card = (d + 3) / 3 := by
  classical
  let k := (d + 3) / 3
  let f : ℕ → Fin 2 → ℕ := fun i => pt d (min (3 * i + 1) d)
  let D : Finset (Fin 2 → ℕ) := (Finset.range k).image f
  have hsep : ∀ i j : ℕ, i < j → j < k → min (3 * i + 1) d + 2 ≤ min (3 * j + 1) d := by
    intro i j hij hjk
    have : 3 * (i + 1) ≤ d := by omega
    omega
  have hsub : D ⊆ verts 2 d := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩
    exact pt_mem_verts (min_le_right _ _)
  have hdom : IsDominating 2 d D := by
    refine ⟨hsub, fun v hv => ?_⟩
    obtain ⟨hv0, hveq⟩ := eq_pt_of_mem_verts hv
    let i := v 0 / 3
    have hi : i < k := by omega
    have hfi : f i ∈ D := Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩
    have hdist : v 0 = min (3 * i + 1) d ∨
        min (3 * i + 1) d + 1 = v 0 ∨ v 0 + 1 = min (3 * i + 1) d := by omega
    rcases hdist with heq | h1 | h2
    · left
      have : v = f i := by rw [hveq, heq]
      rwa [this]
    · right
      refine ⟨f i, hfi, (adj_iff (hsub hfi) hv).mpr (Or.inl ?_)⟩
      simpa [f, pt] using h1
    · right
      refine ⟨f i, hfi, (adj_iff (hsub hfi) hv).mpr (Or.inr ?_)⟩
      simpa [f, pt] using h2
  have hind : IsIndep 2 d D := by
    intro u hu v hv hadj
    rw [adj_iff (hsub hu) (hsub hv)] at hadj
    rcases Finset.mem_image.mp hu with ⟨i, hi, rfl⟩
    rcases Finset.mem_image.mp hv with ⟨j, hj, rfl⟩
    rw [Finset.mem_range] at hi hj
    simp only [f, pt, Matrix.cons_val_zero] at hadj
    rcases lt_trichotomy i j with hij | rfl | hji
    · have := hsep i j hij hj; omega
    · omega
    · have := hsep j i hji hi; omega
  have hcard : D.card = k := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj heq
    rw [Finset.mem_coe, Finset.mem_range] at hi hj
    have h0 : min (3 * i + 1) d = min (3 * j + 1) d := by
      simpa [f, pt] using congrFun heq 0
    rcases lt_trichotomy i j with hij | rfl | hji
    · have := hsep i j hij hj; omega
    · rfl
    · have := hsep j i hji hi; omega
  exact ⟨D, hdom, hind, hcard⟩

end OMA.P_arxiv_2010_11112_R1_H1

theorem OMA.solution : OMA.R_arxiv_2010_11112_R1.H1 := by
  intro d
  obtain ⟨D, hdom, hind, hcard⟩ := OMA.P_arxiv_2010_11112_R1_H1.upper_witness d
  have hgamma_le : OMA.S_arxiv_2010_11112.gamma 2 d ≤ (d + 3) / 3 :=
    Nat.sInf_le ⟨D, hdom, hcard⟩
  have hind_le : OMA.S_arxiv_2010_11112.indDom 2 d ≤ (d + 3) / 3 :=
    Nat.sInf_le ⟨D, hdom, hind, hcard⟩
  have hle_gamma : (d + 3) / 3 ≤ OMA.S_arxiv_2010_11112.gamma 2 d :=
    le_csInf ⟨(d + 3) / 3, D, hdom, hcard⟩ (fun k hk => by
      rcases hk with ⟨D', hD, rfl⟩
      exact OMA.P_arxiv_2010_11112_R1_H1.lower_bound d hD)
  have hle_ind : (d + 3) / 3 ≤ OMA.S_arxiv_2010_11112.indDom 2 d :=
    le_csInf ⟨(d + 3) / 3, D, hdom, hind, hcard⟩ (fun k hk => by
      rcases hk with ⟨D', hD, _, rfl⟩
      exact OMA.P_arxiv_2010_11112_R1_H1.lower_bound d hD)
  omega
