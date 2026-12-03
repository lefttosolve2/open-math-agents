import OMAStatements.S_arxiv_1905_07554

namespace OMA.P_arxiv_1905_07554
open OMA.S_arxiv_1905_07554

theorem solution : ∀ {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (G : ℕ → Submodule ℝ L) [DirectSum.Decomposition G],
    (∀ m n : ℕ, (0 < m ∨ 0 < n) →
      ∀ x ∈ G m, ∀ y ∈ G n, ⁅x, y⁆ ∈ G (m + n - 1)) →
    (∀ x ∈ G 0, ∀ y ∈ G 0, ⁅x, y⁆ = 0) →
    ∀ (n : ℕ) (xs : List L), xs.length = n + 1 →
    (∀ x ∈ xs, x ∈ G 0) → ∀ y : L, y ∈ G n →
    xs.foldr (fun x z => ⁅x, z⁆) y = 0 := by
  intro L _ _ G _ hbr h0
  have hmem : ∀ (zs : List L), (∀ x ∈ zs, x ∈ G 0) →
      ∀ (m : ℕ), zs.length ≤ m → ∀ y : L, y ∈ G m →
        zs.foldr (fun x z => ⁅x, z⁆) y ∈ G (m - zs.length) := by
    intro zs
    induction zs with
    | nil =>
      intro _ m _ y hy
      simpa using hy
    | cons x zs ih =>
      intro hxs m hm y hy
      have hlen : zs.length ≤ m := by simp at hm; omega
      have hzs : ∀ a ∈ zs, a ∈ G 0 := fun a ha => hxs a (List.mem_cons_of_mem x ha)
      have hz := ih hzs m hlen y hy
      have hpos : 0 < m - zs.length := by simp at hm; omega
      have hstep := hbr 0 (m - zs.length) (Or.inr hpos) x (hxs x List.mem_cons_self) _ hz
      have hdeg : 0 + (m - zs.length) - 1 = m - (x :: zs).length := by simp; omega
      rwa [hdeg] at hstep
  intro n xs hlen hxs y hy
  cases xs with
  | nil => simp at hlen
  | cons x zs =>
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    have hzs : ∀ a ∈ zs, a ∈ G 0 := fun a ha => hxs a (List.mem_cons_of_mem x ha)
    have hz := hmem zs hzs n (le_of_eq hlen) y hy
    rw [hlen, Nat.sub_self] at hz
    exact h0 x (hxs x List.mem_cons_self) _ hz

end OMA.P_arxiv_1905_07554

theorem OMA.solution : type_of% @OMA.S_arxiv_1905_07554.main := OMA.P_arxiv_1905_07554.solution
