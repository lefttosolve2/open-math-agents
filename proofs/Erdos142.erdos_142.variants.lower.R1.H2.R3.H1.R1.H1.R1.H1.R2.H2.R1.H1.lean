import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R1_H1_R2_H2_R1
import Mathlib

/-!
# Halving [1, 2N]: one half carries more than half of S

Step H1 of reduction R1.H2.R3.H1.R1.H1.R1.H1.R2.H2.R1 of Erdős 142 (reduction by @drdedge): if S ⊆
[1, 2N] has more than 2K elements, there is B ⊆ [1, N] with more than K elements such that every
progression a + i d, i < k, d > 0, inside B has a translate b + i d inside S. Elementary.

Proof. S splits into its part in [1, N] and its part in [N+1, 2N], and one of them has more than K
elements. In the first case take B to be that part and b = a; in the second take B to be that part
shifted down by N and b = a + N.
-/

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R1_H1_R2_H2_R1.H1 := by
  intro k N K S hS hK
  classical
  have hsplit : (S.filter (fun x => x ≤ N)).card + (S.filter (fun x => ¬ x ≤ N)).card = S.card :=
    Finset.card_filter_add_card_filter_not _
  rcases Nat.lt_or_ge K (S.filter (fun x => x ≤ N)).card with h | h
  · refine ⟨S.filter (fun x => x ≤ N), ?_, h, ?_⟩
    · intro x hx
      obtain ⟨hx1, hx2⟩ := Finset.mem_filter.mp hx
      have h3 := Finset.mem_Icc.mp (hS hx1)
      exact Finset.mem_Icc.mpr ⟨h3.1, hx2⟩
    · intro a d _ hall
      exact ⟨a, fun i hi => (Finset.mem_filter.mp (hall i hi)).1⟩
  · have h2 : K < (S.filter (fun x => ¬ x ≤ N)).card := by omega
    have hinj : Set.InjOn (fun x : ℕ => x - N) (S.filter (fun x => ¬ x ≤ N) : Set ℕ) := by
      intro x hx y hy hxy
      have h3 := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
      have h4 := (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2
      have h' : x - N = y - N := hxy
      omega
    refine ⟨(S.filter (fun x => ¬ x ≤ N)).image (fun x => x - N), ?_, ?_, ?_⟩
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨hx1, hx2⟩ := Finset.mem_filter.mp hx
      have h3 := Finset.mem_Icc.mp (hS hx1)
      show x - N ∈ Finset.Icc 1 N
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · rw [Finset.card_image_of_injOn hinj]
      exact h2
    · intro a d _ hall
      refine ⟨a + N, fun i hi => ?_⟩
      obtain ⟨x, hx, hxe⟩ := Finset.mem_image.mp (hall i hi)
      obtain ⟨hx1, hx2⟩ := Finset.mem_filter.mp hx
      have hxe' : x - N = a + i * d := hxe
      have e : a + N + i * d = x := by omega
      rw [e]
      exact hx1
