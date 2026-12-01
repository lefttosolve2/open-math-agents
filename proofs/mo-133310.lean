import OMAStatements.S_mo_133310
import Mathlib

open OMA.S_mo_133310

private theorem pairSumMem {p : ℕ} {B C : Finset (ZMod p)} {b c : ZMod p}
    (hb : b ∈ B) (hc : c ∈ C) : b + c ∈ sums B C :=
  Finset.mem_image.mpr ⟨(b,c), Finset.mem_product.mpr ⟨hb,hc⟩, rfl⟩

private theorem center_iff {p : ℕ} [NeZero p] {B U : Finset (ZMod p)} {c : ZMod p} :
    c ∈ centers B U ↔ ∀ b ∈ B, b + c ∈ U := by simp [centers]

theorem OMA.solution : type_of% @OMA.S_mo_133310.main := by
  intro p hp A r
  constructor
  · rintro ⟨B, C, hB, hC, h⟩
    obtain ⟨t, ht⟩ := Finset.card_pos.mp (show 0 < C.card by omega)
    let E := sums B C \ A
    let D := B.image (· + t)
    let F := C.image (· - t)
    have cancel (b c : ZMod p) : b + t + (c - t) = b + c := by abel
    have hcost : E.card + (A \ sums B C).card ≤ r := h
    have hU : sums B C ⊆ A ∪ E := by
      intro x hx
      by_cases ha : x ∈ A
      · exact Finset.mem_union_left _ ha
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx, ha⟩)
    have hD : D ⊆ A ∪ E := by
      intro x hx
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hx
      exact hU (pairSumMem hb ht)
    have hF : F ⊆ centers D (A ∪ E) := by
      intro x hx
      obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hx
      apply center_iff.mpr
      intro y hy
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hy
      simpa only [cancel] using hU (pairSumMem hb hc)
    have hcov : sums B C ⊆ sums D (centers D (A ∪ E)) := by
      intro x hx
      obtain ⟨⟨b,c⟩,hbc,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hb,hc⟩ := Finset.mem_product.mp hbc
      have hd : b + t ∈ D := Finset.mem_image_of_mem _ hb
      have hf : c - t ∈ F := Finset.mem_image_of_mem _ hc
      simpa only [cancel] using pairSumMem hd (hF hf)
    have hdcard : D.card = B.card := Finset.card_image_of_injective _ (fun _ _ h => add_right_cancel h)
    have hfcard : F.card = C.card := Finset.card_image_of_injective _ (fun _ _ h => sub_left_inj.mp h)
    refine ⟨E, Finset.mem_powerset.mpr ?_, by omega, D, Finset.mem_powerset.mpr hD, by omega, ?_, ?_⟩
    · intro x hx
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hx).2⟩
    · have := Finset.card_le_card hF
      omega
    · apply le_trans (Nat.add_le_add_left (Finset.card_le_card ?_) _) hcost
      intro x hx
      obtain ⟨ha,hn⟩ := Finset.mem_sdiff.mp hx
      exact Finset.mem_sdiff.mpr ⟨ha, fun hs => hn (hcov hs)⟩
  · rintro ⟨E, _, _, B, _, hB, hC, h⟩
    refine ⟨B, centers B (A ∪ E), hB, hC, ?_⟩
    unfold distance
    apply le_trans (Nat.add_le_add_right (Finset.card_le_card ?_) _) h
    intro x hx
    obtain ⟨hs, ha⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨⟨b,c⟩,hbc,rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨hb,hc⟩ := Finset.mem_product.mp hbc
    exact (Finset.mem_union.mp (center_iff.mp hc b hb)).resolve_left ha
