import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H2_R4
import Mathlib

/-!
# Proof of Erdos142.erdos_142.variants.lower.R1.H2.R1.H1.R2.H2.R4.H1

Consecutive-block density ceiling `k * S.card ≤ (k - 1) * (N + k - 1)` for `k`-AP-free sets.
-/

namespace OMA.Proof_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H2_R4_H1

private lemma main_proof : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H2_R4.H1 := by
  classical
  intro k N S hk hS hfree
  let S' : Finset ℕ := S.image (fun s => s + (k - 1))
  let W : Finset ℕ := Finset.Icc 1 (N + k - 1)
  have hupper : ∀ x ∈ W, ((Finset.range k).filter (fun i => x + i ∈ S')).card ≤ k - 1 := by
    intro x _
    by_contra hgt
    have hle : ((Finset.range k).filter (fun i => x + i ∈ S')).card ≤ (Finset.range k).card :=
      Finset.card_filter_le _ _
    rw [Finset.card_range] at hle
    have heq : ((Finset.range k).filter (fun i => x + i ∈ S')).card = k := by omega
    have hfilt_eq : (Finset.range k).filter (fun i => x + i ∈ S') = Finset.range k :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by rw [heq, Finset.card_range])
    have hall : ∀ i < k, x + i ∈ S' := by
      intro i hi
      have hmem : i ∈ (Finset.range k).filter (fun i => x + i ∈ S') := by
        rw [hfilt_eq]; exact Finset.mem_range.mpr hi
      exact (Finset.mem_filter.mp hmem).2
    rcases Finset.mem_image.mp (hall 0 (by omega)) with ⟨s₀, hs₀, hs₀eq⟩
    have hx_ge : k - 1 ≤ x := by omega
    apply hfree
    refine ⟨x - (k - 1), 1, by omega, fun i hi => ?_⟩
    rcases Finset.mem_image.mp (hall i hi) with ⟨si, hsi, hsieq⟩
    have : x - (k - 1) + i * 1 = si := by omega
    rwa [this]
  have hlower : ∀ i ∈ Finset.range k, S.card ≤ (W.filter (fun x => x + i ∈ S')).card := by
    intro i hi
    have hik : i < k := Finset.mem_range.mp hi
    have hsub : S.image (fun s => s + (k - 1) - i) ⊆ W.filter (fun x => x + i ∈ S') := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨s, hs, rfl⟩
      have hsIcc := Finset.mem_Icc.mp (hS hs)
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      refine Finset.mem_image.mpr ⟨s, hs, by omega⟩
    have hinj : Set.InjOn (fun s => s + (k - 1) - i) (S : Set ℕ) := by
      intro a _ b _ hab
      dsimp at hab
      omega
    calc
      S.card = (S.image (fun s => s + (k - 1) - i)).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (W.filter (fun x => x + i ∈ S')).card := Finset.card_le_card hsub
  have hdouble : ∑ i ∈ Finset.range k, (W.filter (fun x => x + i ∈ S')).card =
      ∑ x ∈ W, ((Finset.range k).filter (fun i => x + i ∈ S')).card := by
    simp_rw [Finset.card_filter]
    exact Finset.sum_comm
  have h1 : k * S.card ≤ ∑ i ∈ Finset.range k, (W.filter (fun x => x + i ∈ S')).card := by
    calc
      k * S.card = ∑ _i ∈ Finset.range k, S.card := by simp
      _ ≤ ∑ i ∈ Finset.range k, (W.filter (fun x => x + i ∈ S')).card := Finset.sum_le_sum hlower
  have h2 : ∑ x ∈ W, ((Finset.range k).filter (fun i => x + i ∈ S')).card ≤
      (N + k - 1) * (k - 1) := by
    calc
      ∑ x ∈ W, ((Finset.range k).filter (fun i => x + i ∈ S')).card
          ≤ ∑ _x ∈ W, (k - 1) := Finset.sum_le_sum hupper
      _ = W.card * (k - 1) := by simp
      _ = (N + k - 1) * (k - 1) := by simp [W, Nat.card_Icc]
  linarith

end OMA.Proof_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H2_R4_H1

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H2_R4.H1 :=
  OMA.Proof_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H2_R4_H1.main_proof
