import OMAStatements.S_mo_221236
import Mathlib

-- Diagonalisation: if a cofinal family s had #s ≤ #κ, take a surjection g : κ → s and
-- h α := g α α + 1; then h lies below no member of s.

theorem OMA.solution : type_of% @OMA.S_mo_221236.main := by
  intro κ _
  have key : ∀ s : Set (κ → ℕ), IsCofinal s → Cardinal.mk κ < Cardinal.mk s := by
    intro s hs
    by_contra hle
    rw [not_lt] at hle
    obtain ⟨e⟩ := hle
    have hne : Nonempty s := by
      obtain ⟨y, hy, _⟩ := hs (fun _ => 0)
      exact ⟨⟨y, hy⟩⟩
    let g : κ → s := Function.invFun e
    have hg : Function.Surjective g := Function.invFun_surjective e.injective
    obtain ⟨y, hy, hhy⟩ := hs (fun α => (g α : κ → ℕ) α + 1)
    obtain ⟨α, hα⟩ := hg ⟨y, hy⟩
    have h1 : (g α : κ → ℕ) α + 1 ≤ y α := hhy α
    rw [hα] at h1
    exact absurd h1 (by simp)
  have h2 : Order.succ (Cardinal.mk κ) ≤ Order.cof (κ → ℕ) := by
    rw [Order.le_cof_iff]
    intro s hs
    exact Order.succ_le_of_lt (key s hs)
  exact lt_of_lt_of_le (Order.lt_succ _) h2
