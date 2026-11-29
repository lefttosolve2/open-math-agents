import OMAReductions.R_Erdos101_erdos_101_R2_H1_R3_H2_R1_H2_R1_H3_R1
import Mathlib

/-!
# Proof of `Erdos101.erdos_101.R2.H1.R3.H2.R1.H2.R1.H3.R1.H1`

Take a maximum packing `M` of pairwise disjoint bad sets inside `U` and delete their union
`B`. Then `|B| <= 3 |M|` and `6 |M| <= |U|`, so `|U| <= 2 |U \ B|`. A bad set inside `U \ B` would be
disjoint from every member of `M` and could be added to it, contradicting maximality.
-/

namespace OMAProof54990H1

open scoped Classical

theorem core (V : Type) (U : Finset V) (bad : Finset V → Prop)
    (hbad : ∀ E, bad E → E.Nonempty ∧ E.card ≤ 3)
    (hpack : ∀ M : Finset (Finset V), (M : Set (Finset V)).Pairwise Disjoint →
      (∀ E ∈ M, E ⊆ U ∧ bad E) → 6 * M.card ≤ U.card) :
    ∃ T ⊆ U, U.card ≤ 2 * T.card ∧ ∀ E ⊆ T, ¬ bad E := by
  let P : Finset (Finset (Finset V)) := ((U.powerset.filter bad).powerset).filter
    (fun M => (M : Set (Finset V)).Pairwise Disjoint)
  have hP0 : (∅ : Finset (Finset V)) ∈ P := by
    simp [P]
  obtain ⟨M, hMP, hmax⟩ := P.exists_max_image Finset.card ⟨∅, hP0⟩
  obtain ⟨hMsub, hMdisj⟩ := Finset.mem_filter.mp hMP
  have hMsub' : ∀ E ∈ M, E ⊆ U ∧ bad E := by
    intro E hE
    have := Finset.mem_powerset.mp hMsub hE
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp this
    exact ⟨Finset.mem_powerset.mp h1, h2⟩
  set B : Finset V := M.biUnion id with hB
  refine ⟨U \ B, Finset.sdiff_subset, ?_, ?_⟩
  · have h6 := hpack M hMdisj hMsub'
    have hBc : B.card ≤ 3 * M.card := by
      calc B.card ≤ ∑ E ∈ M, (id E).card := Finset.card_biUnion_le
        _ ≤ ∑ _E ∈ M, 3 := Finset.sum_le_sum (fun E hE => (hbad E (hMsub' E hE).2).2)
        _ = 3 * M.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have hU := Finset.card_le_card_sdiff_add_card (s := U) (t := B)
    omega
  · intro E hET hEbad
    obtain ⟨hEne, _⟩ := hbad E hEbad
    have hEdisjB : Disjoint E B := by
      rw [Finset.disjoint_left]
      intro x hxE hxB
      exact (Finset.mem_sdiff.mp (hET hxE)).2 hxB
    have hEnotM : E ∉ M := by
      intro hEM
      obtain ⟨x, hx⟩ := hEne
      have hxB : x ∈ B := Finset.mem_biUnion.mpr ⟨E, hEM, hx⟩
      exact Finset.disjoint_left.mp hEdisjB hx hxB
    have hEU : E ⊆ U := fun x hx => (Finset.mem_sdiff.mp (hET hx)).1
    have hins : insert E M ∈ P := by
      refine Finset.mem_filter.mpr ⟨?_, ?_⟩
      · refine Finset.mem_powerset.mpr ?_
        intro F hF
        rcases Finset.mem_insert.mp hF with rfl | hFM
        · exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hEU, hEbad⟩
        · exact Finset.mem_powerset.mp hMsub hFM
      · rw [Finset.coe_insert, Set.pairwise_insert]
        refine ⟨hMdisj, fun F hF _ => ?_⟩
        have hFB : F ⊆ B := fun x hx => Finset.mem_biUnion.mpr ⟨F, hF, hx⟩
        have hEF : Disjoint E F := Finset.disjoint_of_subset_right hFB hEdisjB
        exact ⟨hEF, hEF.symm⟩
    have := hmax _ hins
    rw [Finset.card_insert_of_notMem hEnotM] at this
    omega

end OMAProof54990H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R1_H2_R1_H3_R1.H1 := fun V U bad h1 h2 => OMAProof54990H1.core V U bad h1 h2
