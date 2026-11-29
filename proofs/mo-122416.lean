import OMAStatements.S_mo_122416
open Finset SimpleGraph

namespace OMAZykov
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

lemma turan_mul {r : ℕ} (hr : 0 < r) (cf : G.CliqueFree (r+1)) :
    2 * r * (G.edgeFinset).card ≤ (r - 1) * Fintype.card V ^ 2 := by
  obtain ⟨H, hd, maxH⟩ := exists_isTuranMaximal (V := V) hr
  have h1 : (G.edgeFinset).card ≤ (H.edgeFinset).card := maxH.2 cf
  have hiso := ((isTuranMaximal_iff_nonempty_iso_turanGraph hr).mp maxH).some
  rw [hiso.card_edgeFinset_eq] at h1
  have h2 := mul_card_edgeFinset_turanGraph_le (n := Fintype.card V) (r := r)
  calc 2 * r * (G.edgeFinset).card ≤ 2 * r * ((turanGraph (Fintype.card V) r).edgeFinset).card := by gcongr
    _ ≤ _ := h2

lemma cf_nbr {R : ℕ} (h : G.CliqueFree (R+1)) (v : V) :
    (G.induce (G.neighborSet v)).CliqueFree R := by
  intro s hs
  apply h (insert v (s.map (Function.Embedding.subtype _)))
  have hv : v ∉ s.map (Function.Embedding.subtype _) := by
    simp
  rw [isNClique_iff]
  constructor
  · rw [coe_insert, isClique_insert]
    constructor
    · have hcl := hs.1
      intro a ha b hb hab
      simp only [coe_map, Set.mem_image, mem_coe] at ha hb
      obtain ⟨a', ha', rfl⟩ := ha
      obtain ⟨b', hb', rfl⟩ := hb
      have : a' ≠ b' := fun e => hab (by rw [e])
      exact hcl ha' hb' this
    · intro b hb _
      simp only [mem_coe, mem_map] at hb
      obtain ⟨b', _, rfl⟩ := hb
      exact b'.2
  · rw [card_insert_of_notMem hv, card_map, hs.2]

lemma tri_at {r : ℕ} (hr : 0 < r) (cf : G.CliqueFree (r+2)) (b : V) :
    2 * r * (((G.cliqueFinset 3).filter (fun s => b ∈ s))).card ≤ (r - 1) * (G.degree b) ^ 2 := by
  have hH := cf_nbr cf b
  have ht := turan_mul (G := G.induce (G.neighborSet b)) hr hH
  have hcard : Fintype.card (G.neighborSet b) = G.degree b := by
    rw [← card_neighborSet_eq_degree]
  rw [hcard] at ht
  have hsurj : (((G.cliqueFinset 3).filter (fun s => b ∈ s))).card ≤
      ((G.induce (G.neighborSet b)).edgeFinset).card := by
    let φ : Sym2 (G.neighborSet b) → Finset V :=
      Sym2.lift ⟨fun x y => ({b, x.1, y.1} : Finset V), by
        intro x y; ext z; simp; tauto⟩
    apply Finset.card_le_card_of_surjOn φ
    intro s hs
    simp only [coe_filter, Set.mem_setOf_eq, mem_cliqueFinset_iff, is3Clique_iff] at hs
    obtain ⟨⟨x, y, z, hxy, hxz, hyz, rfl⟩, hb⟩ := hs
    simp only [mem_insert, mem_singleton] at hb
    rcases hb with rfl | rfl | rfl
    · refine ⟨s(⟨y, hxy⟩, ⟨z, hxz⟩), ?_, ?_⟩
      · simp [hyz]
      · simp [φ]
    · refine ⟨s(⟨x, hxy.symm⟩, ⟨z, hyz⟩), ?_, ?_⟩
      · simp [hxz]
      · simp only [φ, Sym2.lift_mk]
        ext w; simp; tauto
    · refine ⟨s(⟨x, hxz.symm⟩, ⟨y, hyz.symm⟩), ?_, ?_⟩
      · simp [hxy]
      · simp only [φ, Sym2.lift_mk]
        ext w; simp; tauto
  calc 2 * r * (((G.cliqueFinset 3).filter (fun s => b ∈ s))).card
      ≤ 2 * r * ((G.induce (G.neighborSet b)).edgeFinset).card := by gcongr
    _ ≤ _ := ht

lemma inside_le (v : V) :
    (((G.cliqueFinset 3).filter (fun s => s ⊆ G.neighborFinset v))).card ≤
      (((G.induce (G.neighborSet v)).cliqueFinset 3)).card := by
  apply Finset.card_le_card_of_surjOn (fun t : Finset (G.neighborSet v) => t.map (Function.Embedding.subtype _))
  intro s hs
  simp only [coe_filter, Set.mem_setOf_eq, mem_cliqueFinset_iff, is3Clique_iff] at hs
  obtain ⟨⟨x, y, z, hxy, hxz, hyz, rfl⟩, hsub⟩ := hs
  have hx : x ∈ G.neighborFinset v := hsub (by simp)
  have hy : y ∈ G.neighborFinset v := hsub (by simp)
  have hz : z ∈ G.neighborFinset v := hsub (by simp)
  rw [mem_neighborFinset] at hx hy hz
  refine ⟨{⟨x, hx⟩, ⟨y, hy⟩, ⟨z, hz⟩}, ?_, ?_⟩
  · rw [mem_coe, mem_cliqueFinset_iff, is3Clique_iff]
    exact ⟨⟨x, hx⟩, ⟨y, hy⟩, ⟨z, hz⟩, hxy, hxz, hyz, rfl⟩
  · simp [Finset.map_insert]

lemma choose_three (r : ℕ) : (Nat.choose r 3 : ℝ) = r * (r - 1) * (r - 2) / 6 := by
  induction r with
  | zero => simp
  | succ k ih =>
    rw [Nat.choose_succ_succ', Nat.cast_add, ih, Nat.cast_choose_two]
    push_cast
    ring

theorem zykov : ∀ r : ℕ, 2 ≤ r → ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj], G.CliqueFree (r+1) →
    (((G.cliqueFinset 3)).card : ℝ) ≤ (r:ℝ) * (r - 1) * (r - 2) / 6 * (Fintype.card V / (r:ℝ)) ^ 3 := by
  intro r hr
  induction r, hr using Nat.le_induction with
  | base =>
    intro V _ _ G _ hcf
    have h0 : G.cliqueFinset 3 = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro s hs
      rw [mem_cliqueFinset_iff] at hs
      exact hcf s hs
    simp [h0]
  | succ r hr ih =>
    intro V _ _ G _ hcf
    rcases isEmpty_or_nonempty V with hV | hV
    · have h0 : G.cliqueFinset 3 = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro s hs
        rw [mem_cliqueFinset_iff] at hs
        have := hs.card_eq
        have : s = ∅ := Subsingleton.elim _ _
        simp_all
      simp [h0]
    obtain ⟨v, -, hv⟩ := Finset.exists_max_image (univ : Finset V) (fun x => G.degree x)
      Finset.univ_nonempty
    set d := G.degree v with hd
    set n := Fintype.card V with hn
    have hr0 : 0 < r := by omega
    -- split triangles
    have hsplit : ((G.cliqueFinset 3)).card =
        (((G.cliqueFinset 3).filter (fun s => s ⊆ G.neighborFinset v))).card +
        (((G.cliqueFinset 3).filter (fun s => ¬ s ⊆ G.neighborFinset v))).card :=
      (Finset.card_filter_add_card_filter_not _).symm
    have h1 : ((((G.cliqueFinset 3).filter (fun s => s ⊆ G.neighborFinset v))).card : ℝ) ≤
        (r:ℝ) * (r - 1) * (r - 2) / 6 * ((d : ℝ) / r) ^ 3 := by
      have hH := cf_nbr hcf v
      have := ih (G.neighborSet v) (G.induce (G.neighborSet v)) hH
      have hc : Fintype.card (G.neighborSet v) = d := by
        rw [hd, ← card_neighborSet_eq_degree]
      rw [hc] at this
      calc _ ≤ (((((G.induce (G.neighborSet v)).cliqueFinset 3)).card : ℕ) : ℝ) := by
            exact_mod_cast inside_le v
        _ ≤ _ := this
    have h2 : ((((G.cliqueFinset 3).filter (fun s => ¬ s ⊆ G.neighborFinset v))).card : ℝ) ≤
        ((n : ℝ) - d) * ((r - 1) * (d : ℝ) ^ 2 / (2 * r)) := by
      have hB : ((univ.filter (fun b : V => b ∉ G.neighborFinset v))).card = n - d := by
        have e1 := Finset.card_filter_add_card_filter_not (s := (univ : Finset V))
          (fun b => b ∈ G.neighborFinset v)
        have e2 : (univ.filter (fun b : V => b ∈ G.neighborFinset v)) = G.neighborFinset v := by
          ext; simp
        rw [e2, card_neighborFinset_eq_degree, Finset.card_univ] at e1
        omega
      have hsub : (G.cliqueFinset 3).filter (fun s => ¬ s ⊆ G.neighborFinset v) ⊆
          (univ.filter (fun b : V => b ∉ G.neighborFinset v)).biUnion
            (fun b => (G.cliqueFinset 3).filter (fun s => b ∈ s)) := by
        intro s hs
        rw [mem_filter] at hs
        obtain ⟨hs1, hs2⟩ := hs
        rw [Finset.not_subset] at hs2
        obtain ⟨b, hbs, hb⟩ := hs2
        simp only [mem_biUnion, mem_filter, mem_univ, true_and]
        exact ⟨b, hb, hs1, hbs⟩
      have hle : ((((G.cliqueFinset 3).filter (fun s => ¬ s ⊆ G.neighborFinset v))).card : ℝ) ≤
          ∑ b ∈ univ.filter (fun b : V => b ∉ G.neighborFinset v),
            ((((G.cliqueFinset 3).filter (fun s => b ∈ s))).card : ℝ) := by
        have := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
        exact_mod_cast this
      have hper : ∀ b ∈ univ.filter (fun b : V => b ∉ G.neighborFinset v),
          ((((G.cliqueFinset 3).filter (fun s => b ∈ s))).card : ℝ) ≤ (r - 1) * (d : ℝ) ^ 2 / (2 * r) := by
        intro b _
        have hta := tri_at hr0 hcf b
        have hdb : (G.degree b : ℝ) ≤ d := by exact_mod_cast hv b (mem_univ b)
        have hta' : 2 * (r:ℝ) * ((((G.cliqueFinset 3).filter (fun s => b ∈ s))).card : ℝ) ≤
            ((r:ℝ) - 1) * (G.degree b : ℝ) ^ 2 := by
          have := hta
          have h' : ((2 * r * (((G.cliqueFinset 3).filter (fun s => b ∈ s))).card : ℕ) : ℝ) ≤
              (((r - 1) * (G.degree b) ^ 2 : ℕ) : ℝ) := by exact_mod_cast this
          push_cast [Nat.cast_sub (show 1 ≤ r by omega)] at h'
          linarith
        have hr1 : (1:ℝ) ≤ r := by exact_mod_cast hr0
        rw [le_div_iff₀ (by positivity)]
        have : (G.degree b : ℝ) ^ 2 ≤ (d:ℝ) ^ 2 := by
          apply pow_le_pow_left₀ (by positivity) hdb
        nlinarith
      calc _ ≤ _ := hle
        _ ≤ ∑ b ∈ univ.filter (fun b : V => b ∉ G.neighborFinset v),
              ((r:ℝ) - 1) * (d : ℝ) ^ 2 / (2 * r) := Finset.sum_le_sum hper
        _ = _ := by
          rw [Finset.sum_const, nsmul_eq_mul, hB]
          have hdn : d ≤ n := (G.degree_lt_card_verts v).le
          push_cast [Nat.cast_sub hdn]
          ring
    have hfin : (r:ℝ) * (r - 1) * (r - 2) / 6 * ((d : ℝ) / r) ^ 3 +
        ((n : ℝ) - d) * ((r - 1) * (d : ℝ) ^ 2 / (2 * r)) ≤
        ((r + 1 : ℕ) : ℝ) * (((r + 1 : ℕ) : ℝ) - 1) * (((r + 1 : ℕ) : ℝ) - 2) / 6 *
          ((n : ℝ) / ((r + 1 : ℕ) : ℝ)) ^ 3 := by
      have hr1 : (2:ℝ) ≤ r := by exact_mod_cast hr
      push_cast
      have hdz : (0:ℝ) ≤ d := Nat.cast_nonneg _
      have key : ((r:ℝ) + 1) * ((r:ℝ) + 1 - 1) * ((r:ℝ) + 1 - 2) / 6 * ((n:ℝ) / ((r:ℝ) + 1)) ^ 3 -
          ((r:ℝ) * (r - 1) * (r - 2) / 6 * ((d : ℝ) / r) ^ 3 +
          ((n : ℝ) - d) * ((r - 1) * (d : ℝ) ^ 2 / (2 * r))) =
          ((r:ℝ) - 1) / (6 * ((r:ℝ) + 1) ^ 2 * (r:ℝ) ^ 2) *
          (((r:ℝ) * n - ((r:ℝ) + 1) * d) ^ 2 * ((r:ℝ) * n + 2 * ((r:ℝ) + 1) * d)) := by
        have : (r:ℝ) ≠ 0 := by positivity
        have : (r:ℝ) + 1 ≠ 0 := by positivity
        field_simp
        ring
      have hnn : (0:ℝ) ≤ n := Nat.cast_nonneg _
      have : 0 ≤ ((r:ℝ) - 1) / (6 * ((r:ℝ) + 1) ^ 2 * (r:ℝ) ^ 2) *
          (((r:ℝ) * n - ((r:ℝ) + 1) * d) ^ 2 * ((r:ℝ) * n + 2 * ((r:ℝ) + 1) * d)) := by
        apply mul_nonneg
        · apply div_nonneg <;> [linarith; positivity]
        · apply mul_nonneg (sq_nonneg _); positivity
      linarith
    have hsplitR : (((G.cliqueFinset 3)).card : ℝ) =
        ((((G.cliqueFinset 3).filter (fun s => s ⊆ G.neighborFinset v))).card : ℝ) +
        ((((G.cliqueFinset 3).filter (fun s => ¬ s ⊆ G.neighborFinset v))).card : ℝ) := by
      exact_mod_cast hsplit
    linarith

end OMAZykov

theorem OMA.solution : type_of% @OMA.S_mo_122416.main := by
  intro V _ _ G _ r hcf
  by_cases hr : 2 ≤ r
  · rw [OMAZykov.choose_three]
    exact OMAZykov.zykov r hr V G hcf
  · have h0 : G.cliqueFinset 3 = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro s hs
      rw [SimpleGraph.mem_cliqueFinset_iff] at hs
      exact (hcf.mono (by omega : r + 1 ≤ 3)) s hs
    rw [h0]
    simp only [Finset.card_empty, Nat.cast_zero]
    positivity
