import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H1_R2_H2_R4

/-!
# Quadrupling bound r_4(4M) ≤ 4 r_4(M)

The covering lemmas are those of the merged proof of step lower.R1.H2.R2.H1.R1.H1.R2.H1
(credit below); only the final specialization q = 4, N = 4M is new.
-/

-- Credit: @DPS0340

-- card_le_r, exists_maximizer and r_add_le are cited from the reduction Erdos142.erdos_142.variants.lower.R3, an imported ancestor of this step.
open OMA.R_Erdos142_erdos_142_variants_lower_R3 (card_le_r exists_maximizer r_add_le)

namespace A

open Erdos142 Finset

lemma rm {k : ℕ} (hk : 1 < k) : Monotone (r k) := by
  intro M N hMN
  obtain ⟨S, hS, hf, zc⟩ := exists_maximizer hk M
  rw [zc]
  exact card_le_r (hS.trans (Icc_subset_Icc_right hMN)) hf

theorem rl {k q M N : ℕ} (hk : 2 ≤ k) (hN : N ≤ q * M) :
    r k N ≤ q * r k M := by
  have hk1 : 1 < k := by omega
  have zq : ∀ m : ℕ, r k (m * M) ≤ m * r k M := by
    intro m
    induction m with
    | zero =>
      simp
      obtain ⟨S, hS, -, zc⟩ := exists_maximizer hk1 0
      have hemp : S = ∅ := by
        ext x
        simp only [notMem_empty, iff_false]
        intro hx
        have := mem_Icc.1 (hS hx)
        omega
      rw [zc, hemp]
      rfl
    | succ m ih =>
      calc
        r k ((m + 1) * M) = r k (m * M + M) := by ring
        _ ≤ r k (m * M) + r k M := r_add_le hk1 (m * M) M
        _ ≤ m * r k M + r k M := Nat.add_le_add_right ih _
        _ = (m + 1) * r k M := by ring
  exact (rm hk1 hN).trans (zq q)

end A

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H1_R2_H2_R4.H2 :=
  fun M => A.rl (k := 4) (by omega) (le_refl (4 * M))
