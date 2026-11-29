import OMAStatements.S_mo_152578
import Mathlib

open OMA.S_mo_152578

theorem OMA.solution : type_of% @OMA.S_mo_152578.main := by
  intro V G n c e hχ i j
  constructor
  · rintro ⟨u, v, huv, rfl, rfl⟩ h
    exact c.valid huv (e.injective h)
  · intro hij
    by_contra hno
    set k := e.symm j with hk
    have hik : i ≠ k := by
      intro h; apply hij; rw [h, hk]; simp
    let f : V → {x : Fin n // x ≠ k} := fun v => if h : c v = k then ⟨i, hik⟩ else ⟨c v, h⟩
    have hf : ∀ {u v}, G.Adj u v → f u ≠ f v := by
      intro u v huv hfe
      simp only [f] at hfe
      split_ifs at hfe with h1 h2 h2
      · exact c.valid huv (h1.trans h2.symm)
      · have : c v = i := by simpa using (congrArg Subtype.val hfe).symm
        exact hno ⟨v, u, huv.symm, this, by rw [h1, hk]; simp⟩
      · have : c u = i := by simpa using congrArg Subtype.val hfe
        exact hno ⟨u, v, huv, this, by rw [h2, hk]; simp⟩
      · exact c.valid huv (by simpa using congrArg Subtype.val hfe)
    have hc : Fintype.card {x : Fin n // x ≠ k} = n - 1 := by simp
    have hcol : G.Colorable (n - 1) := by
      have := (SimpleGraph.Coloring.mk f hf).colorable
      rwa [hc] at this
    have h2 := hcol.chromaticNumber_le
    have hn : 0 < n := i.pos
    have h3 : (n : ℕ∞) ≤ ((n - 1 : ℕ) : ℕ∞) := hχ.trans h2
    norm_cast at h3
    omega
