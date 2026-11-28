import OMAReductions.R_Erdos101_erdos_101_R2_H1_R2_H2_R2

-- Problem: Erdos101.erdos_101.R2.H1.R2.H2.R2.H1
-- Credit: @mijuny

namespace Aux_45874

open EuclideanGeometry
open scoped Classical

private lemma card_filter_add_not {α : Type*} (s : Finset α) (p : α → Prop)
    [DecidablePred p] [DecidablePred (fun x => ¬ p x)] :
    (s.filter p).card + (s.filter (fun x => ¬ p x)).card = s.card := by
  have h := Finset.card_union_of_disjoint (s := s.filter p) (t := s.filter (fun x => ¬ p x))
    (Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1))
  rw [← h]
  congr 1
  ext x
  simp only [Finset.mem_union, Finset.mem_filter]
  tauto

private lemma line_eq_affineSpan_pair {S : Set ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 S) {p q : ℝ²} (hp : p ∈ L) (hq : q ∈ L) (hpq : p ≠ q) :
    L = affineSpan ℝ {p, q} := by
  rcases hL with ⟨⟨a, _, b, _, hab, rfl⟩, _⟩
  have hle : affineSpan ℝ {p, q} ≤ affineSpan ℝ {a, b} :=
    affineSpan_le.mpr (Set.pair_subset hp hq)
  have hdir1 : Module.finrank ℝ (affineSpan ℝ {p, q}).direction = 1 := by
    rw [direction_affineSpan, vectorSpan_pair, finrank_span_singleton (vsub_ne_zero.mpr hpq)]
  have hdir2 : Module.finrank ℝ (affineSpan ℝ {a, b}).direction = 1 := by
    rw [direction_affineSpan, vectorSpan_pair, finrank_span_singleton (vsub_ne_zero.mpr hab)]
  have hdir : (affineSpan ℝ {p, q}).direction = (affineSpan ℝ {a, b}).direction :=
    Submodule.eq_of_le_of_finrank_eq (AffineSubspace.direction_le hle) (by rw [hdir1, hdir2])
  apply le_antisymm _ hle
  intro x hx
  have hv : x -ᵥ p ∈ (affineSpan ℝ {a, b}).direction := AffineSubspace.vsub_mem_direction hx hp
  rw [← hdir] at hv
  have hmem := AffineSubspace.vadd_mem_of_mem_direction hv (left_mem_affineSpan_pair ℝ p q)
  simpa [vsub_vadd] using hmem

private lemma deg_le_part_card {S : Finset ℝ²} {Wi Wj : Finset ℝ²}
    {A' : Finset (AffineSubspace ℝ ℝ²)}
    (hdisj : Disjoint Wi Wj)
    (hA' : ∀ L ∈ A', L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      (Wj.filter (fun q => q ∈ L)).card = 1)
    {p : ℝ²} (hp : p ∈ Wi) :
    (A'.filter (fun L => p ∈ L)).card ≤ Wj.card := by
  have hex : ∀ L ∈ A'.filter (fun L => p ∈ L), ∃ q ∈ Wj, q ∈ L := by
    intro L hL
    have h1 := (hA' L (Finset.mem_filter.mp hL).1).2
    obtain ⟨q, hq⟩ := Finset.card_eq_one.mp h1
    have hqmem : q ∈ Wj.filter (fun r => r ∈ L) := by rw [hq]; simp
    exact ⟨q, (Finset.mem_filter.mp hqmem).1, (Finset.mem_filter.mp hqmem).2⟩
  let g : AffineSubspace ℝ ℝ² → ℝ² := fun L =>
    if h : ∃ q ∈ Wj, q ∈ L then Classical.choose h else p
  apply Finset.card_le_card_of_injOn g
  · intro L hL
    have h := hex L hL
    dsimp only [g]
    rw [dif_pos h]
    exact (Classical.choose_spec h).1
  · intro L1 hL1 L2 hL2 heq
    have h1 := hex L1 hL1
    have h2 := hex L2 hL2
    dsimp only [g] at heq
    rw [dif_pos h1, dif_pos h2] at heq
    set q := Classical.choose h1
    have hqWj : q ∈ Wj := (Classical.choose_spec h1).1
    have hqL1 : q ∈ L1 := (Classical.choose_spec h1).2
    have hqL2 : q ∈ L2 := heq ▸ (Classical.choose_spec h2).2
    have hpq : p ≠ q := fun h => Finset.disjoint_left.mp hdisj hp (h ▸ hqWj)
    have hpL1 : p ∈ L1 := (Finset.mem_filter.mp hL1).2
    have hpL2 : p ∈ L2 := (Finset.mem_filter.mp hL2).2
    have e1 := line_eq_affineSpan_pair (hA' L1 (Finset.mem_filter.mp hL1).1).1 hpL1 hqL1 hpq
    have e2 := line_eq_affineSpan_pair (hA' L2 (Finset.mem_filter.mp hL2).1).1 hpL2 hqL2 hpq
    rw [e1, e2]

private lemma exists_core (V : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²)) (d : ℝ) (hd : 0 ≤ d) :
    ∃ A' ⊆ A,
      (A.card : ℝ) - d * (V.card : ℝ) ≤ (A'.card : ℝ) ∧
      ∀ p ∈ V.filter (fun p => ∃ L ∈ A', p ∈ L), d ≤ ((A'.filter (fun L => p ∈ L)).card : ℝ) := by
  let Act : Finset (AffineSubspace ℝ ℝ²) → Finset ℝ² :=
    fun B => V.filter (fun p => ∃ L ∈ B, p ∈ L)
  let phi : Finset (AffineSubspace ℝ ℝ²) → ℝ :=
    fun B => (B.card : ℝ) - d * ((Act B).card : ℝ)
  have hne : A.powerset.Nonempty := ⟨A, Finset.mem_powerset_self A⟩
  obtain ⟨A', hA'mem, hmax⟩ := Finset.exists_max_image A.powerset phi hne
  have hA'sub : A' ⊆ A := Finset.mem_powerset.mp hA'mem
  have hphiA_le : phi A ≤ phi A' := hmax A (Finset.mem_powerset_self A)
  have hActA_le : ((Act A).card : ℝ) ≤ (V.card : ℝ) := by
    exact_mod_cast Finset.card_le_card (Finset.filter_subset _ V)
  have hA'card : (A.card : ℝ) - d * (V.card : ℝ) ≤ (A'.card : ℝ) := by
    have h1 : phi A' ≤ (A'.card : ℝ) := by
      dsimp only [phi]
      have hnn : (0 : ℝ) ≤ ((Act A').card : ℝ) := Nat.cast_nonneg _
      nlinarith
    have h2 : d * ((Act A).card : ℝ) ≤ d * (V.card : ℝ) :=
      mul_le_mul_of_nonneg_left hActA_le hd
    dsimp only [phi] at hphiA_le
    linarith
  refine ⟨A', hA'sub, hA'card, ?_⟩
  intro p hp
  by_contra hlt
  have hlt' : ((A'.filter (fun L => p ∈ L)).card : ℝ) < d := lt_of_not_ge hlt
  let B := A'.filter (fun L => p ∉ L)
  have hBsub : B ⊆ A' := Finset.filter_subset _ _
  have hBmem : B ∈ A.powerset := Finset.mem_powerset.mpr (hBsub.trans hA'sub)
  have hphiB : phi B ≤ phi A' := hmax B hBmem
  have hcard_eq : ((A'.filter (fun L => p ∈ L)).card : ℝ) + (B.card : ℝ) = (A'.card : ℝ) := by
    exact_mod_cast card_filter_add_not A' (fun L => p ∈ L)
  have hActB_sub : Act B ⊆ (Act A').erase p := by
    intro q hq
    obtain ⟨hqV, L, hLB, hqL⟩ := Finset.mem_filter.mp hq
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨hqV, L, hBsub hLB, hqL⟩⟩
    rintro rfl
    exact (Finset.mem_filter.mp hLB).2 hqL
  have hAct_lt : ((Act B).card : ℝ) + 1 ≤ ((Act A').card : ℝ) := by
    have h1 := Finset.card_le_card hActB_sub
    have h2 : ((Act A').erase p).card + 1 = (Act A').card := Finset.card_erase_add_one hp
    exact_mod_cast (show (Act B).card + 1 ≤ (Act A').card by omega)
  dsimp only [phi] at hphiB
  nlinarith

end Aux_45874

open EuclideanGeometry
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R2.H1 := by
  intro ρ hρ S hS _hcap V0 V1 V2 V3 hV0 hV1 hV2 hV3 h01 h02 h03 h12 h13 h23 A hAdense hA
  let V : Finset ℝ² := V0 ∪ V1 ∪ V2 ∪ V3
  have hVS : V ⊆ S := by
    intro p hp
    simp only [V, Finset.mem_union] at hp
    rcases hp with ((h | h) | h) | h
    · exact hV0 h
    · exact hV1 h
    · exact hV2 h
    · exact hV3 h
  let d : ℝ := (ρ / 2) * (S.card : ℝ)
  have hd_nonneg : 0 ≤ d := mul_nonneg (by linarith) (Nat.cast_nonneg _)
  obtain ⟨A', hA'sub, hA'card0, hdeg0⟩ := Aux_45874.exists_core V A d hd_nonneg
  have hVcard_le : (V.card : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast Finset.card_le_card hVS
  have hA'dense : (ρ / 2) * (S.card : ℝ) ^ 2 ≤ (A'.card : ℝ) := by
    have h1 : d * (V.card : ℝ) ≤ d * (S.card : ℝ) := mul_le_mul_of_nonneg_left hVcard_le hd_nonneg
    have h2 : d * (S.card : ℝ) = (ρ / 2) * (S.card : ℝ) ^ 2 := by dsimp only [d]; ring
    linarith
  let W0 : Finset ℝ² := V0.filter (fun p => ∃ L ∈ A', p ∈ L)
  let W1 : Finset ℝ² := V1.filter (fun p => ∃ L ∈ A', p ∈ L)
  let W2 : Finset ℝ² := V2.filter (fun p => ∃ L ∈ A', p ∈ L)
  let W3 : Finset ℝ² := V3.filter (fun p => ∃ L ∈ A', p ∈ L)
  have hW0sub : W0 ⊆ V0 := Finset.filter_subset _ _
  have hW1sub : W1 ⊆ V1 := Finset.filter_subset _ _
  have hW2sub : W2 ⊆ V2 := Finset.filter_subset _ _
  have hW3sub : W3 ⊆ V3 := Finset.filter_subset _ _
  have hWunion : W0 ∪ W1 ∪ W2 ∪ W3 = V.filter (fun p => ∃ L ∈ A', p ∈ L) := by
    ext p
    simp only [W0, W1, W2, W3, V, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (((⟨h, hex⟩ | ⟨h, hex⟩) | ⟨h, hex⟩) | ⟨h, hex⟩)
      · exact ⟨Or.inl (Or.inl (Or.inl h)), hex⟩
      · exact ⟨Or.inl (Or.inl (Or.inr h)), hex⟩
      · exact ⟨Or.inl (Or.inr h), hex⟩
      · exact ⟨Or.inr h, hex⟩
    · rintro ⟨(((h | h) | h) | h), hex⟩
      · exact Or.inl (Or.inl (Or.inl ⟨h, hex⟩))
      · exact Or.inl (Or.inl (Or.inr ⟨h, hex⟩))
      · exact Or.inl (Or.inr ⟨h, hex⟩)
      · exact Or.inr ⟨h, hex⟩
  have hA'rb : ∀ L ∈ A', L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      (W0.filter (fun p => p ∈ L)).card = 1 ∧
      (W1.filter (fun p => p ∈ L)).card = 1 ∧
      (W2.filter (fun p => p ∈ L)).card = 1 ∧
      (W3.filter (fun p => p ∈ L)).card = 1 := by
    intro L hL
    have hLA := hA L (hA'sub hL)
    have h0 : W0.filter (fun p => p ∈ L) = V0.filter (fun p => p ∈ L) := by
      ext p; simp only [W0, Finset.mem_filter]; exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, ⟨L, hL, h.2⟩⟩, h.2⟩⟩
    have h1 : W1.filter (fun p => p ∈ L) = V1.filter (fun p => p ∈ L) := by
      ext p; simp only [W1, Finset.mem_filter]; exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, ⟨L, hL, h.2⟩⟩, h.2⟩⟩
    have h2 : W2.filter (fun p => p ∈ L) = V2.filter (fun p => p ∈ L) := by
      ext p; simp only [W2, Finset.mem_filter]; exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, ⟨L, hL, h.2⟩⟩, h.2⟩⟩
    have h3 : W3.filter (fun p => p ∈ L) = V3.filter (fun p => p ∈ L) := by
      ext p; simp only [W3, Finset.mem_filter]; exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, ⟨L, hL, h.2⟩⟩, h.2⟩⟩
    refine ⟨hLA.1, ?_, ?_, ?_, ?_⟩
    · rw [h0]; exact hLA.2.1
    · rw [h1]; exact hLA.2.2.1
    · rw [h2]; exact hLA.2.2.2.1
    · rw [h3]; exact hLA.2.2.2.2
  have hdeg : ∀ p ∈ W0 ∪ W1 ∪ W2 ∪ W3, (ρ / 2) * (S.card : ℝ) ≤ (A'.filter (fun L => p ∈ L)).card := by
    intro p hp
    rw [hWunion] at hp
    exact hdeg0 p hp
  have hA'ne : A'.Nonempty := by
    apply Finset.card_pos.mp
    have hSpos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast (show 0 < S.card by omega)
    have hpos : (0 : ℝ) < (A'.card : ℝ) := lt_of_lt_of_le (by positivity) hA'dense
    exact_mod_cast hpos
  obtain ⟨L0, hL0⟩ := hA'ne
  have hW0ne : W0.Nonempty := by
    obtain ⟨p, hp⟩ := Finset.card_eq_one.mp (hA'rb L0 hL0).2.1
    have : p ∈ W0.filter (fun q => q ∈ L0) := by rw [hp]; simp
    exact ⟨p, (Finset.mem_filter.mp this).1⟩
  have hW1ne : W1.Nonempty := by
    obtain ⟨p, hp⟩ := Finset.card_eq_one.mp (hA'rb L0 hL0).2.2.1
    have : p ∈ W1.filter (fun q => q ∈ L0) := by rw [hp]; simp
    exact ⟨p, (Finset.mem_filter.mp this).1⟩
  obtain ⟨p0, hp0⟩ := hW0ne
  obtain ⟨p1, hp1⟩ := hW1ne
  have hp0u : p0 ∈ W0 ∪ W1 ∪ W2 ∪ W3 := by simp [hp0]
  have hp1u : p1 ∈ W0 ∪ W1 ∪ W2 ∪ W3 := by simp [hp1]
  have hW0card : (ρ / 2) * (S.card : ℝ) ≤ (W0.card : ℝ) := by
    have hle : (A'.filter (fun L => p1 ∈ L)).card ≤ W0.card :=
      Aux_45874.deg_le_part_card (h01.symm.mono hW1sub hW0sub)
        (fun L hL => ⟨(hA'rb L hL).1, (hA'rb L hL).2.1⟩) hp1
    exact (hdeg p1 hp1u).trans (by exact_mod_cast hle)
  have hW1card : (ρ / 2) * (S.card : ℝ) ≤ (W1.card : ℝ) := by
    have hle : (A'.filter (fun L => p0 ∈ L)).card ≤ W1.card :=
      Aux_45874.deg_le_part_card (h01.mono hW0sub hW1sub)
        (fun L hL => ⟨(hA'rb L hL).1, (hA'rb L hL).2.2.1⟩) hp0
    exact (hdeg p0 hp0u).trans (by exact_mod_cast hle)
  have hW2card : (ρ / 2) * (S.card : ℝ) ≤ (W2.card : ℝ) := by
    have hle : (A'.filter (fun L => p0 ∈ L)).card ≤ W2.card :=
      Aux_45874.deg_le_part_card (h02.mono hW0sub hW2sub)
        (fun L hL => ⟨(hA'rb L hL).1, (hA'rb L hL).2.2.2.1⟩) hp0
    exact (hdeg p0 hp0u).trans (by exact_mod_cast hle)
  have hW3card : (ρ / 2) * (S.card : ℝ) ≤ (W3.card : ℝ) := by
    have hle : (A'.filter (fun L => p0 ∈ L)).card ≤ W3.card :=
      Aux_45874.deg_le_part_card (h03.mono hW0sub hW3sub)
        (fun L hL => ⟨(hA'rb L hL).1, (hA'rb L hL).2.2.2.2⟩) hp0
    exact (hdeg p0 hp0u).trans (by exact_mod_cast hle)
  exact ⟨W0, W1, W2, W3, hW0sub, hW1sub, hW2sub, hW3sub,
    hW0card, hW1card, hW2card, hW3card, A', hA'sub, hA'dense, hA'rb, hdeg⟩
