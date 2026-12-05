import OMAStatements.S_oeis_a321612
import Mathlib.Tactic

open OMA.S_oeis_a321612

private lemma st (r : ℕ) : tri (r + 1) = tri r + (r + 1) := by
  simpa [tri, Nat.mul_comm] using Nat.triangle_succ (r + 1)

private lemma inc : StrictMono tri := strictMono_nat_of_lt_succ fun i => by rw [st]; omega

private lemma il : ∀ i, i ≤ tri i
  | 0 => le_rfl
  | i + 1 => by rw [st]; have := il i; omega

private lemma bd {k : ℕ} (h : inTerms k) : k ≤ 42 := by
  by_contra! hk
  have ex : ∃ s, k ≤ 2 * tri s := ⟨k, by have := il k; omega⟩
  have hs := Nat.find_spec ex
  have hs7 : 7 ≤ Nat.find ex := by
    by_contra! hsm; have := inc.monotone (show Nat.find ex ≤ 6 by omega)
    have : tri 6 = 21 := rfl; omega
  obtain ⟨u, hsu⟩ : ∃ u, Nat.find ex = u + 2 := ⟨_, (Nat.sub_add_cancel (by omega)).symm⟩
  have hp : 2 * tri (u + 1) < k := Nat.lt_of_not_ge (Nat.find_min ex (by omega))
  rw [hsu] at hs
  have hc : ∀ w, 5 ≤ w → 2 * w + 5 ≤ tri (w + 1) := by
    intro w hw; induction w, hw using Nat.le_induction with
    | base => decide
    | succ w _ ih => rw [st (w + 1)]; omega
  have := hc u (by omega); have := st u; have : tri (u + 2) = _ := st (u + 1); have : tri (u + 3) = _ := st (u + 2)
  obtain ⟨⟨b, _⟩, hb⟩ := h.2 ⟨tri (u + 2), by omega⟩ hs ⟨⟨_, Nat.lt_succ_of_le (il _)⟩, rfl⟩
  obtain ⟨⟨c, _⟩, hd⟩ := h.2 ⟨tri (u + 3), by omega⟩ (by dsimp; omega) ⟨⟨_, Nat.lt_succ_of_le (il _)⟩, rfl⟩
  change tri b = k - tri (u + 2) at hb; change tri c = k - tri (u + 3) at hd
  have := inc.le_iff_le.mp (show tri u ≤ tri b by omega)
  have := inc.le_iff_le.mp (show tri b ≤ tri (u + 2) by omega)
  have := inc.lt_iff_lt.mp (show tri c < tri b by omega)
  obtain rfl | hcv : b = c + 1 ∨ c + 2 ≤ b := by omega
  · rw [st] at hb; omega
  · obtain ⟨v, rfl⟩ : ∃ v, b = v + 2 := ⟨b - 2, by omega⟩
    have := inc.monotone (show c ≤ v by omega); rw [st (v + 1), st v] at hb; omega

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
private lemma ck : ∀ k : Fin 43, inTerms k ↔ k.val ∈ ({2, 4, 6, 7, 9, 13, 16, 21, 31} : Set ℕ) := by
  simp only [inTerms, triangular, Set.mem_insert_iff, Set.mem_singleton_iff]; decide

theorem OMA.solution : type_of% @OMA.S_oeis_a321612.main := by
  ext k; by_cases h : k < 43
  · exact ck ⟨k, h⟩
  · exact iff_of_false (fun ht => by have := bd ht; omega) fun m => by simp at m; omega
