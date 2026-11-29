import OMAReductions.R_Erdos101_erdos_101_R3_H2_R9_H2_R1_H2_R1
import Mathlib

/-!
Proof of `H1` of the reduction `Erdos101.erdos_101.R3.H2.R9.H2.R1.H2.R1`
(reduction by bennybuoy, PR 76368).

Average over all subsets `W` of `U`. Keep `V W`, the points of `W` that share no label with
another point of `W`; distinct points of `V W` have disjoint labels. For an edge `z ∈ A` let
`S z` be `edge z` together with every other point of `U` that shares a label with a point of
`edge z`. A point has at most `D` labels and each label sits on at most two points of `U`, so
`|S z| ≤ 4 + 4 * D`. If `W = C ∪ edge z` with `C ⊆ U \ S z`, then `edge z ⊆ V W`, and the map
`C ↦ C ∪ edge z` is injective, so at least `2 ^ |U \ S z| ≥ 2 ^ |U| / 2 ^ (4 + 4 * D)` sets `W`
keep `z`. Double counting gives `2 ^ |U| * |A| ≤ 2 ^ (4 + 4 * D) * Σ_W |F W|` with
`F W = {z ∈ A : edge z ⊆ V W}`, and some `W` has `|A| ≤ 2 ^ (4 + 4 * D) * |F W|`.
-/

open scoped BigOperators

theorem desk2_card_extend {α : Type} [DecidableEq α] (U S E : Finset α)
    (Q : Finset α → Prop) [DecidablePred Q] (hSU : S ⊆ U) (hES : E ⊆ S)
    (hQ : ∀ C ⊆ U \ S, Q (C ∪ E)) :
    2 ^ (U \ S).card ≤ (U.powerset.filter Q).card := by
  rw [← Finset.card_powerset]
  apply Finset.card_le_card_of_injOn (fun C => C ∪ E)
  · intro C hC
    have hC' : C ⊆ U \ S := Finset.mem_powerset.1 hC
    refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 ?_, hQ C hC'⟩
    exact Finset.union_subset (hC'.trans Finset.sdiff_subset) (hES.trans hSU)
  · intro C1 hC1 C2 hC2 heq
    have hd : ∀ C ∈ ((U \ S).powerset : Set (Finset α)), Disjoint C E := by
      intro C hC
      have hC' : C ⊆ U \ S := Finset.mem_powerset.1 hC
      rw [Finset.disjoint_left]
      intro a ha hat
      exact (Finset.mem_sdiff.1 (hC' ha)).2 (hES hat)
    have h1 := Finset.union_sdiff_cancel_right (hd C1 hC1)
    have h2 := Finset.union_sdiff_cancel_right (hd C2 hC2)
    simp only at heq
    rw [← h1, ← h2, heq]

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R9_H2_R1_H2_R1.H1 := by
  intro X Y Z D U A labels edge hdeg hload hA
  classical
  let V : Finset X → Finset X := fun W =>
    W.filter (fun p => ∀ q ∈ W, q ≠ p → Disjoint (labels p) (labels q))
  let S : Z → Finset X := fun z => edge z ∪ (edge z).biUnion (fun p =>
    (labels p).biUnion (fun m => (U.filter (fun q => m ∈ labels q)).erase p))
  have hSU : ∀ z ∈ A, S z ⊆ U := by
    intro z hz
    refine Finset.union_subset (hA z hz).1 ?_
    refine Finset.biUnion_subset.2 fun p _ => Finset.biUnion_subset.2 fun m _ => ?_
    exact (Finset.erase_subset _ _).trans (Finset.filter_subset _ _)
  have hScard : ∀ z ∈ A, (S z).card ≤ 4 + 4 * D := by
    intro z hz
    obtain ⟨hEU, hE4, -⟩ := hA z hz
    have hB : ((edge z).biUnion (fun p => (labels p).biUnion
        (fun m => (U.filter (fun q => m ∈ labels q)).erase p))).card ≤ ∑ p ∈ edge z, D := by
      refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun p hp => ?_)
      refine Finset.card_biUnion_le.trans ?_
      calc ∑ m ∈ labels p, ((U.filter (fun q => m ∈ labels q)).erase p).card
          ≤ ∑ m ∈ labels p, 1 := Finset.sum_le_sum fun m hm => by
            rw [Finset.card_erase_of_mem (Finset.mem_filter.2 ⟨hEU hp, hm⟩)]
            have := hload m
            omega
        _ = (labels p).card := by simp
        _ ≤ D := hdeg p (hEU hp)
    rw [Finset.sum_const, hE4, smul_eq_mul] at hB
    calc (S z).card ≤ (edge z).card + _ := Finset.card_union_le _ _
      _ ≤ 4 + 4 * D := by rw [hE4]; omega
  have hgood : ∀ z ∈ A, ∀ C ⊆ U \ S z, edge z ⊆ V (C ∪ edge z) := by
    intro z hz C hC p hp
    obtain ⟨-, -, hdis⟩ := hA z hz
    refine Finset.mem_filter.2 ⟨Finset.mem_union_right _ hp, fun q hq hqp => ?_⟩
    rcases Finset.mem_union.1 hq with hqC | hqE
    · have hqU := (Finset.mem_sdiff.1 (hC hqC)).1
      have hqS := (Finset.mem_sdiff.1 (hC hqC)).2
      rw [Finset.disjoint_left]
      intro m hmp hmq
      apply hqS
      apply Finset.mem_union_right
      refine Finset.mem_biUnion.2 ⟨p, hp, ?_⟩
      refine Finset.mem_biUnion.2 ⟨m, hmp, ?_⟩
      exact Finset.mem_erase.2 ⟨hqp, Finset.mem_filter.2 ⟨hqU, hmq⟩⟩
    · exact hdis p hp q hqE (Ne.symm hqp)
  have hloc : ∀ z ∈ A, 2 ^ U.card ≤
      2 ^ (4 + 4 * D) * (U.powerset.filter (fun W => edge z ⊆ V W)).card := by
    intro z hz
    have hSU' := hSU z hz
    have hsplit : 2 ^ U.card = 2 ^ (U \ S z).card * 2 ^ (S z).card := by
      rw [← pow_add, Finset.card_sdiff_of_subset hSU',
        Nat.sub_add_cancel (Finset.card_le_card hSU')]
    have hle := desk2_card_extend U (S z) (edge z) (fun W => edge z ⊆ V W) hSU'
      Finset.subset_union_left (hgood z hz)
    rw [hsplit, mul_comm (2 ^ (4 + 4 * D))]
    exact Nat.mul_le_mul hle (Nat.pow_le_pow_right (by norm_num) (hScard z hz))
  have hdc : ∑ W ∈ U.powerset, (A.filter (fun z => edge z ⊆ V W)).card
      = ∑ z ∈ A, (U.powerset.filter (fun W => edge z ⊆ V W)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have hsum : ∑ W ∈ U.powerset, A.card ≤
      ∑ W ∈ U.powerset, 2 ^ (4 + 4 * D) * (A.filter (fun z => edge z ⊆ V W)).card := by
    rw [Finset.sum_const, Finset.card_powerset, smul_eq_mul, ← Finset.mul_sum, hdc,
      Finset.mul_sum]
    calc 2 ^ U.card * A.card = ∑ z ∈ A, 2 ^ U.card := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ z ∈ A, 2 ^ (4 + 4 * D) * (U.powerset.filter (fun W => edge z ⊆ V W)).card :=
          Finset.sum_le_sum hloc
  obtain ⟨W, hW, hle⟩ := Finset.exists_le_of_sum_le ⟨∅, Finset.empty_mem_powerset U⟩ hsum
  refine ⟨V W, (Finset.filter_subset _ _).trans (Finset.mem_powerset.1 hW), ?_,
    A.filter (fun z => edge z ⊆ V W), Finset.filter_subset _ _,
    fun z hz => (Finset.mem_filter.1 hz).2, hle⟩
  intro p hp q hq hpq
  exact (Finset.mem_filter.1 hp).2 q (Finset.mem_filter.1 hq).1 (Ne.symm hpq)

