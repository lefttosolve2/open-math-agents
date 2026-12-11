import OMAStatements.S_mo_352727

open OMA.S_mo_352727

namespace OMA.P_mo_352727

open Set Module
open scoped Matrix InnerProductSpace

lemma graphMap_e {n k l : ℕ} (e : Fin k ⊕ Fin l ≃ Fin n)
    (A : Matrix (Fin l) (Fin k) ℂ) (x : Fin k → ℂ) (s : Fin k ⊕ Fin l) :
    graphMap e A x (e s) = Sum.elim x (A.mulVec x) s := by
  simp [graphMap]

lemma perp_perp {n k l : ℕ} (h : k + l = n) (h' : l + k = n) (V : Grass n k) :
    perp h' (perp h V) = V := by
  apply Subtype.ext
  simp [perp, Submodule.orthogonal_orthogonal]

lemma perp_inj {n k l : ℕ} (h : k + l = n) : Function.Injective (perp (l := l) h) := by
  intro V W hVW
  have h' : l + k = n := by omega
  rw [← perp_perp h h' V, ← perp_perp h h' W, hVW]

lemma key {n k l : ℕ} (h : k + l = n) (e : Fin k ⊕ Fin l ≃ Fin n)
    (A : Matrix (Fin l) (Fin k) ℂ) :
    perp h (graphChart e A) = graphChart ((Equiv.sumComm (Fin l) (Fin k)).trans e) (-Aᴴ) := by
  apply Subtype.ext
  symm
  apply Submodule.eq_of_le_of_finrank_eq
  · rintro v ⟨y, rfl⟩
    show _ ∈ (graphMap e A).rangeᗮ
    rw [Submodule.mem_orthogonal]
    rintro u ⟨x, rfl⟩
    rw [PiLp.inner_apply, ← Equiv.sum_comp e, Fintype.sum_sum_type]
    have h1 : ∀ s, graphMap ((Equiv.sumComm (Fin l) (Fin k)).trans e) (-Aᴴ) y (e s)
        = Sum.elim ((-Aᴴ).mulVec y) y s := by
      intro s
      have := graphMap_e ((Equiv.sumComm (Fin l) (Fin k)).trans e) (-Aᴴ) y s.swap
      cases s <;> simpa using this
    simp only [h1, graphMap_e, Sum.elim_inl, Sum.elim_inr]
    simp only [Matrix.mulVec, dotProduct, Matrix.neg_apply, Matrix.conjTranspose_apply,
      RCLike.inner_apply, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul, neg_mul,
      Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
    rw [neg_add_eq_zero]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    simp
    ring
  · rw [(graphChart _ _).2, (perp h (graphChart e A)).2]

noncomputable def T {k l : ℕ} (p : MvPolynomial (Fin l × Fin k) ℂ) : MvPolynomial (Fin k × Fin l) ℂ :=
  MvPolynomial.bind₁ (fun ij : Fin l × Fin k => -MvPolynomial.X (ij.2, ij.1))
    (MvPolynomial.map (starRingEnd ℂ) p)

lemma eval_T {k l : ℕ} (p : MvPolynomial (Fin l × Fin k) ℂ) (B : Matrix (Fin k) (Fin l) ℂ) :
    MvPolynomial.eval (fun ij => B ij.1 ij.2) (T p) =
      starRingEnd ℂ (MvPolynomial.eval (fun ij => (-Bᴴ) ij.1 ij.2) p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [T]
  | add p q hp hq => simp_all [T]
  | mul_X p ij hp => simp_all [T, Matrix.conjTranspose_apply]

lemma transfer {n k l : ℕ} (h : k + l = n) (S : Set (Grass n k)) (hS : chartClosed (l := l) S) :
    chartClosed (l := k) (perp h '' S) := by
  intro e'
  obtain ⟨eqs, heq⟩ := hS ((Equiv.sumComm (Fin k) (Fin l)).trans e')
  refine ⟨T '' eqs, fun B => ?_⟩
  have hB : graphChart e' B =
      perp h (graphChart ((Equiv.sumComm (Fin k) (Fin l)).trans e') (-Bᴴ)) := by
    rw [key]
    have he : (Equiv.sumComm (Fin l) (Fin k)).trans
        ((Equiv.sumComm (Fin k) (Fin l)).trans e') = e' := by
      ext s; cases s <;> rfl
    rw [he]
    simp [Matrix.conjTranspose_neg]
  rw [hB, (perp_inj h).mem_set_image, heq, Set.forall_mem_image]
  apply forall₂_congr
  intro p _
  rw [eval_T]
  simp

end OMA.P_mo_352727

open OMA.P_mo_352727 in
theorem OMA.solution : type_of% @OMA.S_mo_352727.main := by
  intro n k l h U hU
  have h' : l + k = n := by omega
  refine ⟨?_, ?_⟩
  · have : (perp h '' U)ᶜ = perp h '' Uᶜ := by
      ext W
      constructor
      · intro hW
        refine ⟨perp h' W, ?_, ?_⟩
        · intro hu
          apply hW
          exact ⟨_, hu, perp_perp h' h W⟩
        · exact perp_perp h' h W
      · rintro ⟨V, hV, rfl⟩ ⟨V', hV', hEq⟩
        exact hV (perp_inj h hEq ▸ hV')
    rw [this]
    exact transfer h _ hU.1
  · intro Z hZ hUZ
    have hpre : perp h ⁻¹' Z = perp h' '' Z := by
      ext V
      constructor
      · intro hV
        exact ⟨perp h V, hV, perp_perp h h' V⟩
      · rintro ⟨W, hW, rfl⟩
        show perp h (perp h' W) ∈ Z
        rwa [perp_perp h' h W]
    have hc : chartClosed (l := l) (perp h ⁻¹' Z) := by
      rw [hpre]; exact transfer h' Z hZ
    have huniv := hU.2 _ hc (fun V hV => hUZ ⟨V, hV, rfl⟩)
    apply Set.eq_univ_of_forall
    intro W
    have : perp h' W ∈ perp h ⁻¹' Z := by rw [huniv]; trivial
    simpa [perp_perp h' h W] using this
