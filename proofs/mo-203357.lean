import OMAStatements.S_mo_203357
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_203357.main := by
  refine ⟨?_, ?_⟩
  · intro k ι _ _ _ r hr H hH
    have h0 : ∀ c : ι, H ⟨0, by omega⟩ c ≠ 0 := by
      intro c
      have := hH 1 (by omega) ⟨fun _ => c, fun a b _ => Subsingleton.elim a b⟩
      rw [Matrix.det_fin_one] at this
      exact this
    let g : ι → k := fun c => H ⟨1, by omega⟩ c / H ⟨0, by omega⟩ c
    have hg : Function.Injective g := by
      intro c c' hcc
      by_contra hne
      have hinj : Function.Injective ![c, c'] := by
        intro a b hab
        fin_cases a <;> fin_cases b <;> simp_all [eq_comm]
      have := hH 2 hr ⟨![c, c'], hinj⟩
      rw [Matrix.det_fin_two] at this
      apply this
      have e0 := h0 c
      have e1 := h0 c'
      simp only [g] at hcc
      rw [div_eq_div_iff e0 e1] at hcc
      simp [Matrix.submatrix, Fin.castLE]
      linear_combination -hcc
    exact Fintype.card_le_of_injective g hg
  · intro k _ _ r d hd c
    have : (Matrix.of (fun (i : Fin r) (x : k) => x ^ (i : ℕ))).submatrix (Fin.castLE hd) c
        = Matrix.transpose (Matrix.vandermonde (fun b => c b)) := by
      ext a b
      simp [Matrix.submatrix, Matrix.vandermonde, Fin.castLE]
    rw [this, Matrix.det_transpose]
    exact Matrix.det_vandermonde_ne_zero_iff.mpr c.injective
