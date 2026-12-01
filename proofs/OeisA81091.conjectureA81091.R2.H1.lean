import OMAReductions.R_OeisA81091_conjectureA81091_R2

/-!
# A081091 reduction R2, hypothesis H1

Unbounded prefix counts force infinitude: if for every `m` there is an `N` with at
least `m` elements of `S = {p | A p}` below `N`, then `S` is infinite. Indeed, a
finite `S` has `#(S ∩ [0,N)) ≤ #S` for every `N`, so the hypothesis fails at
`m = #S + 1`.
-/

open OeisA81091

theorem OMA.solution : OMA.R_OeisA81091_conjectureA81091_R2.H1 := by
  intro h
  by_contra hfin
  have hf : ({p : ℕ | A p} : Set ℕ).Finite := by
    by_contra hi
    exact hfin hi
  have key : ¬ ∃ N, ({p : ℕ | A p} : Set ℕ).ncard + 1 ≤
      (({p : ℕ | A p} : Set ℕ) ∩ Set.Iio N).ncard := by
    rintro ⟨N, hn⟩
    have sub : (({p : ℕ | A p} : Set ℕ) ∩ Set.Iio N) ⊆ {p : ℕ | A p} :=
      fun x hx => hx.1
    have le : (({p : ℕ | A p} : Set ℕ) ∩ Set.Iio N).ncard ≤ ({p : ℕ | A p} : Set ℕ).ncard :=
      Set.ncard_le_ncard sub hf
    omega
  exact key (h _)
