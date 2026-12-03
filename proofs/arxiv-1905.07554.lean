import OMAStatements.S_arxiv_1905_07554

namespace OMA.S_arxiv_1905_07554

private lemma foldr_mem {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (G : ℕ → Submodule ℝ L)
    (hdeg : ∀ m n : ℕ, (0 < m ∨ 0 < n) →
      ∀ x ∈ G m, ∀ y ∈ G n, ⁅x, y⁆ ∈ G (m + n - 1))
    (xs : List L) (hxs : ∀ x ∈ xs, x ∈ G 0) :
    ∀ (n : ℕ), xs.length ≤ n → ∀ y ∈ G n,
      xs.foldr (fun x z => ⁅x, z⁆) y ∈ G (n - xs.length) := by
  induction xs with
  | nil =>
    intro n _ y hy
    simpa using hy
  | cons x xs ih =>
    intro n hlen y hy
    have hx : x ∈ G 0 := hxs x (by simp)
    have hxs' : ∀ z ∈ xs, z ∈ G 0 := fun z hz => hxs z (by simp [hz])
    have hlen' : xs.length ≤ n := by simp at hlen; omega
    have hpos : 0 < n - xs.length := by simp at hlen; omega
    have hmem := ih hxs' n hlen' y hy
    have hbr := hdeg 0 (n - xs.length) (Or.inr hpos) x hx _ hmem
    have heq : 0 + (n - xs.length) - 1 = n - (x :: xs).length := by simp; omega
    rw [heq] at hbr
    exact hbr

end OMA.S_arxiv_1905_07554

theorem OMA.solution : type_of% @OMA.S_arxiv_1905_07554.main := by
  intro L _ _ G _ hdeg h0 n xs hlen hxs y hy
  cases xs with
  | nil => simp at hlen
  | cons x xs' =>
    have hx : x ∈ G 0 := hxs x (by simp)
    have hxs' : ∀ z ∈ xs', z ∈ G 0 := fun z hz => hxs z (by simp [hz])
    have hlen' : xs'.length = n := by simp at hlen; omega
    have hmem := OMA.S_arxiv_1905_07554.foldr_mem G hdeg xs' hxs' n (le_of_eq hlen') y hy
    rw [hlen', Nat.sub_self] at hmem
    exact h0 x hx _ hmem
