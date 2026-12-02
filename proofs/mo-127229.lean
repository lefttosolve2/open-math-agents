import OMAStatements.S_mo_127229
import Mathlib

/-!
Proof of mo-127229. If `c i, c j ∈ S` with `i ≠ j`, independence of `S` and the hypothesis on
`c` give `CycAdj k i j`. Three distinct indices pairwise adjacent on a cycle of length `k ≥ 5`
are impossible (a linear arithmetic check on the indices), so at most two indices are mapped
into `S`.
-/

open OMA.S_mo_127229

theorem OMA.solution : type_of% @OMA.S_mo_127229.main := by
  intro V _ G k c hk _ _ hc S hS
  by_contra hlt
  push_neg at hlt
  obtain ⟨a, ha, b, hb, e, he, hab, hae, hbe⟩ := Finset.two_lt_card.1 hlt
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb he
  have adj : ∀ i j : Fin k, i ≠ j → c i ∈ S → c j ∈ S → CycAdj k i j := by
    intro i j hij hi hj
    by_contra hn
    exact hS _ hi _ hj ((hc i j hij).2 hn)
  have h1 := adj a b hab ha hb
  have h2 := adj a e hae ha he
  have h3 := adj b e hbe hb he
  have v1 : (a : ℕ) ≠ b := fun h => hab (Fin.ext h)
  have v2 : (a : ℕ) ≠ e := fun h => hae (Fin.ext h)
  have v3 : (b : ℕ) ≠ e := fun h => hbe (Fin.ext h)
  have := a.isLt
  have := b.isLt
  have := e.isLt
  unfold CycAdj at h1 h2 h3
  omega
