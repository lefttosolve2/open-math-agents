import OMAReductions.R_Erdos101_erdos_101_R6_H2_R3_H2_R1
import Mathlib

-- Proof of Erdos101.erdos_101.R6.H2.R3.H2.R1.H1
-- Credit: @joffewilliam

/-!
# Proof of Dual Bipartite Incidence Double-Counting and Minimum-Degree Core Peeling

Original proof of `OMA.R_Erdos101_erdos_101_R6_H2_R3_H2_R1.H1`:

1. **Bipartite incidence double-counting on `(B, Q)`**:
   `c^2 * |A|^2 ≤ |B| * (c * |A|) ≤ ∑_{b ∈ B} deg_Q(b) = ∑_{q ∈ Q} |B ∩ q| ≤ 4 * |Q|`,
   yielding `(c^2 / 4) * |A|^2 ≤ |Q|`.
2. **Iterative complete-4-concurrency core peeling**: strong induction on `|S|` with threshold
   `τ = (c^2 / 8) * |A|` deletes any dual line `a₀ ∈ S` of degree `< τ` together with all incident
   vertices `q ∈ M`, preserving `A.filter (inc · q) ⊆ S` and `|Q| - |M| ≤ τ * (|A| - |S|)`.
3. **Surviving density and vertex-core lower bound**: at termination, `(c^2 / 8) * |A|^2 ≤ |Q'|`,
   every `q ∈ Q'` retains all 4 incident dual lines in `A'`, every `a ∈ A'` has degree `≥ τ`,
   and `dual_pair_packing` yields `12 * |Q'| ≤ |A'|^2`, giving `(3 * c^2 / 2) * |A|^2 ≤ |A'|^2`.
-/

namespace OMA.Proof_Erdos101_R6_H2_R3_H2_R1_H1

open EuclideanGeometry Finset
open scoped BigOperators Classical

lemma dual_peel_ind (A Q : Finset ℝ²) (τ : ℝ) :
    ∀ m : ℕ, ∀ (S M : Finset ℝ²),
      S.card = m → S ⊆ A → M ⊆ Q →
      (∀ q ∈ M, A.filter (fun a => q 1 = a 0 * q 0 - a 1) ⊆ S) →
      (Q.card : ℝ) - (M.card : ℝ) ≤ τ * ((A.card : ℝ) - (S.card : ℝ)) →
      ∃ (A' Q' : Finset ℝ²), A' ⊆ S ∧ Q' ⊆ M ∧
        (∀ q ∈ Q', A.filter (fun a => q 1 = a 0 * q 0 - a 1) ⊆ A') ∧
        (Q.card : ℝ) - (Q'.card : ℝ) ≤ τ * ((A.card : ℝ) - (A'.card : ℝ)) ∧
        ∀ a ∈ A', τ ≤ ((Q'.filter (fun q => q 1 = a 0 * q 0 - a 1)).card : ℝ) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro S M hm hSA hMQ htr hinv
    by_cases hlow : ∃ a ∈ S, ((M.filter (fun q => q 1 = a 0 * q 0 - a 1)).card : ℝ) < τ
    · obtain ⟨a₀, ha₀, hlt⟩ := hlow
      set S' := S.erase a₀
      set M' := M.filter (fun q => ¬ (q 1 = a₀ 0 * q 0 - a₀ 1))
      have hdrop : S'.card + 1 = S.card := Finset.card_erase_add_one ha₀
      have hm' : S'.card < m := by omega
      have hsplit : (M.filter (fun q => q 1 = a₀ 0 * q 0 - a₀ 1)).card + M'.card = M.card :=
        Finset.card_filter_add_card_filter_not (s := M) (p := fun q => q 1 = a₀ 0 * q 0 - a₀ 1)
      have hsplitR : ((M.filter (fun q => q 1 = a₀ 0 * q 0 - a₀ 1)).card : ℝ) + (M'.card : ℝ) = (M.card : ℝ) := by
        exact_mod_cast hsplit
      have hdropR : (S'.card : ℝ) + 1 = (S.card : ℝ) := by exact_mod_cast hdrop
      have hinv' : (Q.card : ℝ) - (M'.card : ℝ) ≤ τ * ((A.card : ℝ) - (S'.card : ℝ)) := by
        rw [← hdropR] at hinv; linarith
      have htr' : ∀ q ∈ M', A.filter (fun a => q 1 = a 0 * q 0 - a 1) ⊆ S' := by
        intro q hq a ha
        obtain ⟨hqM, hnot⟩ := Finset.mem_filter.mp hq
        have haq : q 1 = a 0 * q 0 - a 1 := (Finset.mem_filter.mp ha).2
        exact Finset.mem_erase.mpr ⟨fun h => hnot (h ▸ haq), htr q hqM ha⟩
      obtain ⟨A', Q', hA'S, hQ'M, htrf, hinvf, hdegf⟩ :=
        ih _ hm' S' M' rfl ((Finset.erase_subset a₀ S).trans hSA)
          ((Finset.filter_subset _ M).trans hMQ) htr' hinv'
      exact ⟨A', Q', hA'S.trans (Finset.erase_subset a₀ S),
        hQ'M.trans (Finset.filter_subset _ M), htrf, hinvf, hdegf⟩
    · push Not at hlow
      exact ⟨S, M, Finset.Subset.rfl, Finset.Subset.rfl, htr, hinv, hlow⟩

end OMA.Proof_Erdos101_R6_H2_R3_H2_R1_H1

open EuclideanGeometry Finset OMA.Proof_Erdos101_R6_H2_R3_H2_R1_H1
open scoped BigOperators Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R6_H2_R3_H2_R1.H1 := by
  intro c hc _ A Q B hBA hQ4 hBge hdeg
  dsimp only at *
  have hswap :
      (∑ b ∈ B, (Q.filter (fun q => q 1 = b 0 * q 0 - b 1)).card) =
      ∑ q ∈ Q, (B.filter (fun b => q 1 = b 0 * q 0 - b 1)).card := by
    simp_rw [Finset.card_filter]; exact Finset.sum_comm
  have hinc_le : ∑ q ∈ Q, (B.filter (fun b => q 1 = b 0 * q 0 - b 1)).card ≤ 4 * Q.card := by
    calc
      ∑ q ∈ Q, (B.filter (fun b => q 1 = b 0 * q 0 - b 1)).card
          ≤ ∑ q ∈ Q, (A.filter (fun a => q 1 = a 0 * q 0 - a 1)).card :=
        Finset.sum_le_sum fun q _ => Finset.card_le_card (Finset.filter_subset_filter _ hBA)
      _ = ∑ _q ∈ Q, 4 := Finset.sum_congr rfl hQ4
      _ = 4 * Q.card := by simp [mul_comm]
  have hQ_ge : (c ^ 2 / 4) * (A.card : ℝ) ^ 2 ≤ (Q.card : ℝ) := by
    have hsumR : (B.card : ℝ) * (c * (A.card : ℝ)) ≤ 4 * (Q.card : ℝ) := by
      calc
        (B.card : ℝ) * (c * (A.card : ℝ))
            = ∑ _b ∈ B, c * (A.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ b ∈ B, ((Q.filter (fun q => q 1 = b 0 * q 0 - b 1)).card : ℝ) := Finset.sum_le_sum hdeg
        _ = ((∑ b ∈ B, (Q.filter (fun q => q 1 = b 0 * q 0 - b 1)).card : ℕ) : ℝ) := by push_cast; rfl
        _ = ((∑ q ∈ Q, (B.filter (fun b => q 1 = b 0 * q 0 - b 1)).card : ℕ) : ℝ) := by rw [hswap]
        _ ≤ ((4 * Q.card : ℕ) : ℝ) := by exact_mod_cast hinc_le
        _ = 4 * (Q.card : ℝ) := by push_cast; ring
    have hcA : (0 : ℝ) ≤ c * (A.card : ℝ) := by positivity
    nlinarith
  set τ : ℝ := (c ^ 2 / 8) * (A.card : ℝ)
  have hinv0 : (Q.card : ℝ) - (Q.card : ℝ) ≤ τ * ((A.card : ℝ) - (A.card : ℝ)) := by simp
  obtain ⟨A', Q', hA'A, hQ'Q, htr, hinv', hdeg'⟩ :=
    dual_peel_ind A Q τ A.card A Q rfl Finset.Subset.rfl Finset.Subset.rfl
      (fun _ _ => Finset.filter_subset _ A) hinv0
  have hQ'4 : ∀ q ∈ Q', (A'.filter (fun a => q 1 = a 0 * q 0 - a 1)).card = 4 := by
    intro q hq
    have heq : A'.filter (fun a => q 1 = a 0 * q 0 - a 1) = A.filter (fun a => q 1 = a 0 * q 0 - a 1) := by
      ext a
      simp only [Finset.mem_filter]
      exact ⟨fun ⟨ha', hinc⟩ => ⟨hA'A ha', hinc⟩,
        fun ⟨ha, hinc⟩ => ⟨htr q hq (Finset.mem_filter.mpr ⟨ha, hinc⟩), hinc⟩⟩
    rw [heq]
    exact hQ4 q (hQ'Q hq)
  have hQ'ge : (c ^ 2 / 8) * (A.card : ℝ) ^ 2 ≤ (Q'.card : ℝ) := by
    have hτnn : (0 : ℝ) ≤ τ := by dsimp only [τ]; positivity
    have hprod_nn : (0 : ℝ) ≤ τ * (A'.card : ℝ) := mul_nonneg hτnn (Nat.cast_nonneg _)
    dsimp only [τ] at hinv' hprod_nn
    nlinarith
  have hpack := OMA.R_Erdos101_erdos_101_R6_H2_R3_H2_R1.dual_pair_packing hQ'4
  have hpack_sq : 12 * Q'.card ≤ A'.card ^ 2 := by
    rw [sq]
    exact hpack.trans (Nat.mul_le_mul_left A'.card (Nat.sub_le A'.card 1))
  have hpackR : (12 : ℝ) * (Q'.card : ℝ) ≤ (A'.card : ℝ) ^ 2 := by exact_mod_cast hpack_sq
  have hA'sq : (3 * c ^ 2 / 2) * (A.card : ℝ) ^ 2 ≤ (A'.card : ℝ) ^ 2 := by linarith
  exact ⟨A', Q', hA'A, hQ'Q, hQ'4, hQ'ge, hA'sq, hdeg'⟩
