import OMAStatements.S_arxiv_1907_01667

open OMA.S_arxiv_1907_01667

namespace OMA.P_arxiv_1907_01667

lemma two_mul_edges_le_three_mul_triangles {V : Type*} [DecidableEq V] (K : Finset (Finset V))
    (hedge : ∀ e ∈ K, e.card = 2 → 2 ≤ (K.filter (fun t => t.card = 3 ∧ e ⊆ t)).card) :
    2 * numSimplices K 1 ≤ 3 * numSimplices K 2 := by
  let K1 := K.filter (fun s => s.card = 2)
  let K2 := K.filter (fun s => s.card = 3)
  have hL : 2 * K1.card ≤ ∑ e ∈ K1, ∑ t ∈ K2, if e ⊆ t then (1 : ℕ) else 0 := by
    calc 2 * K1.card
        = ∑ _e ∈ K1, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ e ∈ K1, ∑ t ∈ K2, if e ⊆ t then (1 : ℕ) else 0 := by
        apply Finset.sum_le_sum
        intro e he
        rw [Finset.mem_filter] at he
        have h1 : (∑ t ∈ K2, if e ⊆ t then (1 : ℕ) else 0) = (K2.filter (fun t => e ⊆ t)).card := by
          rw [Finset.sum_boole, Nat.cast_id]
        rw [h1]
        have h2 : K2.filter (fun t => e ⊆ t) = K.filter (fun t => t.card = 3 ∧ e ⊆ t) := by
          ext t
          simp [K2, and_assoc]
        rw [h2]
        exact hedge e he.1 he.2
  have hR : (∑ t ∈ K2, ∑ e ∈ K1, if e ⊆ t then (1 : ℕ) else 0) ≤ 3 * K2.card := by
    calc (∑ t ∈ K2, ∑ e ∈ K1, if e ⊆ t then (1 : ℕ) else 0)
        ≤ ∑ _t ∈ K2, 3 := by
          apply Finset.sum_le_sum
          intro t ht
          rw [Finset.mem_filter] at ht
          have h1 : (∑ e ∈ K1, if e ⊆ t then (1 : ℕ) else 0) = (K1.filter (fun e => e ⊆ t)).card := by
            rw [Finset.sum_boole, Nat.cast_id]
          rw [h1]
          have hsub : K1.filter (fun e => e ⊆ t) ⊆ t.powersetCard 2 := by
            intro e he
            rw [Finset.mem_filter] at he
            rw [Finset.mem_powersetCard]
            exact ⟨he.2, (Finset.mem_filter.mp he.1).2⟩
          calc (K1.filter (fun e => e ⊆ t)).card
              ≤ (t.powersetCard 2).card := Finset.card_le_card hsub
            _ = t.card.choose 2 := Finset.card_powersetCard 2 t
            _ = 3 := by rw [ht.2]; rfl
      _ = 3 * K2.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hcomm : (∑ e ∈ K1, ∑ t ∈ K2, if e ⊆ t then (1 : ℕ) else 0) =
      ∑ t ∈ K2, ∑ e ∈ K1, if e ⊆ t then (1 : ℕ) else 0 := Finset.sum_comm
  change 2 * K1.card ≤ 3 * K2.card
  omega

lemma card_biUnion_eq_numSimplices_zero {V : Type*} [DecidableEq V] (K : Finset (Finset V))
    (hK : IsComplex K) :
    (K.biUnion id).card = numSimplices K 0 := by
  have himg : (K.biUnion id).image (fun v : V => ({v} : Finset V)) =
      K.filter (fun s => s.card = 1) := by
    ext s
    simp only [Finset.mem_image, Finset.mem_biUnion, id_eq, Finset.mem_filter]
    constructor
    · rintro ⟨v, ⟨t, htK, hvt⟩, rfl⟩
      exact ⟨hK.2 t htK {v} (Finset.singleton_subset_iff.mpr hvt) (Finset.singleton_nonempty v),
        Finset.card_singleton v⟩
    · rintro ⟨hsK, hscard⟩
      obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hscard
      exact ⟨v, ⟨{v}, hsK, Finset.mem_singleton_self v⟩, rfl⟩
  rw [numSimplices, ← himg, Finset.card_image_of_injective _ Finset.singleton_injective]

lemma two_mul_edges_le_verts_mul_pred {V : Type*} [DecidableEq V] (K : Finset (Finset V))
    (hK : IsComplex K) :
    2 * numSimplices K 1 ≤ numSimplices K 0 * (numSimplices K 0 - 1) := by
  let V0 := K.biUnion id
  have hV0 : V0.card = numSimplices K 0 := card_biUnion_eq_numSimplices_zero K hK
  have hsub : K.filter (fun s => s.card = 2) ⊆ V0.powersetCard 2 := by
    intro e he
    rw [Finset.mem_filter] at he
    rw [Finset.mem_powersetCard]
    refine ⟨?_, he.2⟩
    intro v hv
    exact Finset.mem_biUnion.mpr ⟨e, he.1, hv⟩
  have h1 : numSimplices K 1 ≤ (numSimplices K 0).choose 2 := by
    calc numSimplices K 1
        ≤ (V0.powersetCard 2).card := Finset.card_le_card hsub
      _ = V0.card.choose 2 := Finset.card_powersetCard 2 V0
      _ = (numSimplices K 0).choose 2 := by rw [hV0]
  rw [Nat.choose_two_right] at h1
  have h2 : 2 * (numSimplices K 0 * (numSimplices K 0 - 1) / 2) ≤
      numSimplices K 0 * (numSimplices K 0 - 1) := Nat.mul_div_le _ 2
  omega

lemma four_le_numSimplices_zero {V : Type*} [DecidableEq V] (K : Finset (Finset V))
    (hK : IsComplex K)
    (htri : ∃ s ∈ K, s.card = 3)
    (hedge : ∀ e ∈ K, e.card = 2 → 2 ≤ (K.filter (fun t => t.card = 3 ∧ e ⊆ t)).card) :
    4 ≤ numSimplices K 0 := by
  obtain ⟨s, hsK, hscard⟩ := htri
  obtain ⟨e, hes, hecard⟩ := Finset.exists_subset_card_eq (show 2 ≤ s.card by omega)
  have heK : e ∈ K := hK.2 s hsK e hes (Finset.card_pos.mp (by omega))
  have hdeg := hedge e heK hecard
  have h1lt : 1 < (K.filter (fun t => t.card = 3 ∧ e ⊆ t)).card := by omega
  obtain ⟨t1, ht1, t2, ht2, hne⟩ := Finset.one_lt_card.mp h1lt
  have hex : ∃ t ∈ K.filter (fun t => t.card = 3 ∧ e ⊆ t), t ≠ s := by
    by_cases h : t1 = s
    · exact ⟨t2, ht2, fun h2 => hne (h.trans h2.symm)⟩
    · exact ⟨t1, ht1, h⟩
  obtain ⟨t, ht, hts⟩ := hex
  rw [Finset.mem_filter] at ht
  have hnot : ¬ t ⊆ s := by
    intro hsub
    exact hts (Finset.eq_of_subset_of_card_le hsub (by omega))
  obtain ⟨w, hwt, hws⟩ := Finset.not_subset.mp hnot
  have hsub : insert w s ⊆ K.biUnion id := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hxs
    · exact Finset.mem_biUnion.mpr ⟨t, ht.1, hwt⟩
    · exact Finset.mem_biUnion.mpr ⟨s, hsK, hxs⟩
  have hcard : (insert w s).card = 4 := by
    rw [Finset.card_insert_of_notMem hws, hscard]
  rw [← card_biUnion_eq_numSimplices_zero K hK]
  calc 4 = (insert w s).card := hcard.symm
    _ ≤ (K.biUnion id).card := Finset.card_le_card hsub

end OMA.P_arxiv_1907_01667

theorem OMA.solution : type_of% @OMA.S_arxiv_1907_01667.main := by
  intro V _ K hK _ htri _ hedge hchi
  have h1 := OMA.P_arxiv_1907_01667.two_mul_edges_le_three_mul_triangles K hedge
  have h2 := OMA.P_arxiv_1907_01667.two_mul_edges_le_verts_mul_pred K hK
  have h4 := OMA.P_arxiv_1907_01667.four_le_numSimplices_zero K hK htri hedge
  have hchi_def : chi K = (numSimplices K 0 : ℤ) - numSimplices K 1 + numSimplices K 2 := rfl
  constructor
  · apply Int.ofNat_le.mpr
    rw [rho, Nat.ceil_le]
    have ha0 : (4 : ℝ) ≤ (numSimplices K 0 : ℝ) := by exact_mod_cast h4
    have h1r : (2 : ℝ) * (numSimplices K 1 : ℝ) ≤ 3 * (numSimplices K 2 : ℝ) := by
      exact_mod_cast h1
    have h2r : (2 : ℝ) * (numSimplices K 1 : ℝ) ≤
        (numSimplices K 0 : ℝ) * ((numSimplices K 0 : ℝ) - 1) := by
      have h2' : 2 * numSimplices K 1 + numSimplices K 0 ≤ numSimplices K 0 * numSimplices K 0 := by
        have hsub : numSimplices K 0 * (numSimplices K 0 - 1) + numSimplices K 0 =
            numSimplices K 0 * numSimplices K 0 := by
          cases hn : numSimplices K 0 with
          | zero => omega
          | succ m => simp [Nat.mul_succ]
        omega
      have h2r' : (2 : ℝ) * (numSimplices K 1 : ℝ) + (numSimplices K 0 : ℝ) ≤
          (numSimplices K 0 : ℝ) * (numSimplices K 0 : ℝ) := by exact_mod_cast h2'
      linarith
    have hchir : (chi K : ℝ) =
        (numSimplices K 0 : ℝ) - (numSimplices K 1 : ℝ) + (numSimplices K 2 : ℝ) := by
      exact_mod_cast hchi_def
    have hsqrt : Real.sqrt (49 - 24 * (chi K : ℝ)) ≤ 2 * (numSimplices K 0 : ℝ) - 7 := by
      rw [Real.sqrt_le_iff]
      constructor
      · linarith
      · nlinarith
    linarith
  · omega
