import OMAStatements.S_mo_81741

open OMA.S_mo_81741
open scoped BigOperators Matrix

lemma mo81741_perm_conj_apply {n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ)
    (p : Equiv.Perm (Fin n)) (i j : Fin n) :
    (p.permMatrix ℂ * B * (p.permMatrix ℂ)ᵀ) i j = B (p i) (p j) := by
  change
    ((p.toPEquiv.toMatrix : Matrix (Fin n) (Fin n) ℂ) * B *
      (p.toPEquiv.toMatrix : Matrix (Fin n) (Fin n) ℂ)ᵀ) i j = B (p i) (p j)
  simp only [← PEquiv.toMatrix_symm, ← Equiv.toPEquiv_symm,
    PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv,
    Matrix.submatrix_apply, Equiv.symm_symm, id_eq]

lemma mo81741_loss_eq {n : ℕ} (T B : Matrix (Fin n) (Fin n) ℂ)
    (p : Equiv.Perm (Fin n)) :
    loss T B p =
      (∑ i, ∑ j, Complex.normSq (T i j)) +
        (∑ i, ∑ j, Complex.normSq (B i j)) - 2 * score T B p := by
  have hreindex :
      (∑ i, ∑ j, Complex.normSq (B (p i) (p j))) =
        ∑ i, ∑ j, Complex.normSq (B i j) := by
    calc
      _ = ∑ i, ∑ j, Complex.normSq (B (p i) j) :=
        Finset.sum_congr rfl fun i _ =>
          Equiv.sum_comp p (fun j => Complex.normSq (B (p i) j))
      _ = _ := Equiv.sum_comp p (fun i => ∑ j, Complex.normSq (B i j))
  simp only [loss, score, Complex.normSq_sub, Complex.star_def,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hreindex]

theorem OMA.solution : type_of% @OMA.S_mo_81741.main := by
  classical
  intro n Q B _ _
  let T := Q * B * Qᵀ
  have hcompare (p q : Equiv.Perm (Fin n)) :
      loss T B p ≤ loss T B q ↔ score T B q ≤ score T B p := by
    rw [mo81741_loss_eq T B p, mo81741_loss_eq T B q]
    constructor <;> intro h <;> linarith only [h]
  refine ⟨?_, hcompare, ?_⟩
  · intro p
    simp only [loss, mo81741_perm_conj_apply]
  · have hnonempty : (Finset.univ : Finset (Equiv.Perm (Fin n))).Nonempty :=
      ⟨Equiv.refl (Fin n), Finset.mem_univ _⟩
    obtain ⟨p, _, hp⟩ := Finset.exists_max_image Finset.univ (score T B) hnonempty
    exact ⟨p, fun q => (hcompare p q).2 (hp q (Finset.mem_univ q))⟩
