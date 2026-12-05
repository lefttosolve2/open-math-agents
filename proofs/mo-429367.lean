import OMAStatements.S_mo_429367
open OMA.S_mo_429367
namespace OMAAux_S_mo_429367

theorem main_aux : ∀ (n : ℕ) (A : ℝ → Mat n) (B : Mat n) (t : ℝ),
    (∀ i j, HasDerivAt (fun s => A s i j) (B i j) t) →
    ∃ P : Polynomial ℝ,
      (∀ u : ℝ, P.eval u = (A t + u • B).det) ∧
      P.coeff 0 = (A t).det ∧
      P.coeff 1 = deriv (fun s => (A s).det) t ∧ P.coeff n = B.det  := by
  intro n A B t hA
  have hder : ∀ (D : ℝ → Mat n) (x : ℝ) (E : Mat n), (∀ i j, HasDerivAt (fun s => D s i j) (E i j) x) →
      HasDerivAt (fun s => (D s).det)
        (∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℝ) *
          ∑ i, (∏ j ∈ Finset.univ.erase i, D x (σ j) j) • E (σ i) i) x := by
    intro D x E h
    simp only [Matrix.det_apply']
    refine HasDerivAt.fun_sum (fun σ _ => HasDerivAt.const_mul _ ?_)
    exact HasDerivAt.fun_finset_prod (fun i _ => h (σ i) i)
  obtain ⟨P, hP⟩ : ∃ P : Polynomial ℝ,
      P = Matrix.det ((Polynomial.X : Polynomial ℝ) • B.map Polynomial.C + (A t).map Polynomial.C) := ⟨_, rfl⟩
  have heval : ∀ u, P.eval u = (A t + u • B).det := by
    intro u
    rw [hP, ← Polynomial.coe_evalRingHom, RingHom.map_det]
    congr 1
    ext i j
    simp
    ring
  refine ⟨P, heval, ?_, ?_, ?_⟩
  · rw [hP, Polynomial.coeff_det_X_add_C_zero]
  · have d1 := hder A t B hA
    have d2 := hder (fun u => A t + u • B) 0 B (fun i j => by
      have := ((hasDerivAt_id (0:ℝ)).mul_const (B i j)).const_add (A t i j)
      simpa using this)
    simp only [zero_smul, add_zero] at d2
    have d3 : HasDerivAt (fun u => P.eval u) (P.derivative.eval 0) 0 := P.hasDerivAt 0
    rw [funext heval] at d3
    have h1 := d3.unique d2
    rw [d1.deriv, ← h1, ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative]
    simp
  · have := Polynomial.coeff_det_X_add_C_card B (A t)
    rw [Fintype.card_fin] at this
    rw [hP]; exact this
end OMAAux_S_mo_429367

theorem OMA.solution : type_of% @OMA.S_mo_429367.main := by exact @OMAAux_S_mo_429367.main_aux
