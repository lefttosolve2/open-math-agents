import OMAStatements.S_arxiv_1905_07554
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_1905_07554.main := by
  intro L _ _ G _ hbr hab
  -- (A): k - xs.length nested degree-zero brackets land in degree k - xs.length
  have A : ∀ (xs : List L), (∀ x ∈ xs, x ∈ G 0) → ∀ (k : ℕ), xs.length ≤ k → ∀ y ∈ G k,
      xs.foldr (fun x z => ⁅x, z⁆) y ∈ G (k - xs.length) := by
    intro xs
    induction xs with
    | nil =>
      intro _ k _ y hy
      simpa using hy
    | cons x xs ih =>
      intro hxs k hk y hy
      have hx : x ∈ G 0 := hxs x List.mem_cons_self
      have hxs' : ∀ z ∈ xs, z ∈ G 0 := fun z hz => hxs z (List.mem_cons_of_mem x hz)
      simp only [List.length_cons] at hk
      have hin := ih hxs' k (by omega) y hy
      have hj : 0 < k - xs.length := by omega
      have h := hbr 0 (k - xs.length) (Or.inr hj) x hx _ hin
      have e : 0 + (k - xs.length) - 1 = k - (xs.length + 1) := by omega
      rw [e] at h
      show ⁅x, xs.foldr (fun x z => ⁅x, z⁆) y⁆ ∈ G (k - (xs.length + 1))
      exact h
  intro n xs hlen hxs y hy
  cases xs with
  | nil => simp at hlen
  | cons x xs =>
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    subst hlen
    have hx : x ∈ G 0 := hxs x List.mem_cons_self
    have hxs' : ∀ z ∈ xs, z ∈ G 0 := fun z hz => hxs z (List.mem_cons_of_mem x hz)
    have hin := A xs hxs' xs.length le_rfl y hy
    rw [Nat.sub_self] at hin
    show ⁅x, xs.foldr (fun x z => ⁅x, z⁆) y⁆ = 0
    exact hab x hx _ hin
