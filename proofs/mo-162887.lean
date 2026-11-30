import OMAStatements.S_mo_162887

open InnerProductSpace Module Submodule OMA.S_mo_162887
open scoped InnerProductSpace

private theorem mem_initialSpan {N : ℕ} (q : OrthonormalBasis (Fin N) ℂ (Space N))
    (x : Space N) (j : Fin N) :
    x ∈ initialSpan q j ↔ ∀ i : Fin N, j < i → ⟪q i, x⟫_ℂ = 0 := by
  change x ∈ span ℂ (⇑q.toBasis '' Set.Iic j) ↔ _
  rw [q.toBasis.mem_span_image]
  constructor
  · intro h i hi
    have hz : q.toBasis.repr x i = 0 := by
      by_contra hn
      exact (not_le_of_gt hi) (h (Finsupp.mem_support_iff.mpr hn))
    simpa only [q.coe_toBasis_repr_apply, q.repr_apply_apply] using hz
  · intro h i hi
    change i ≤ j
    apply le_of_not_gt
    intro hlt
    exact (Finsupp.mem_support_iff.mp hi) (by simpa only [q.coe_toBasis_repr_apply, q.repr_apply_apply] using h i hlt)

theorem OMA.solution : type_of% @OMA.S_mo_162887.main := by
  classical
  intro N M A hA
  constructor
  · rintro ⟨q, hq⟩
    refine ⟨q.toBasis, fun k j l hjl => ?_⟩
    apply span_le.mpr
    rintro _ ⟨m, hm, rfl⟩
    change A k (q m) ∈ initialSpan q l
    apply (mem_initialSpan q _ _).mpr
    intro i hi
    have hm' : m.val ≤ j.val := hm
    have hi' : l.val < i.val := hi
    exact hq k i m (Or.inr (by omega))
  · rintro ⟨b, hb⟩
    let hdim : finrank ℂ (Space N) = Fintype.card (Fin N) := finrank_eq_card_basis b
    let q := gramSchmidtOrthonormalBasis hdim b
    have hq (i : Fin N) : q i = gramSchmidtNormed ℂ b i :=
      gramSchmidtOrthonormalBasis_apply hdim
        ((gramSchmidtNormed_linearIndependent b.linearIndependent).ne_zero i)
    have hspan (j : Fin N) : initialSpan q j = initialSpan b j := by
      unfold initialSpan
      rw [show (⇑q : Fin N → Space N) = gramSchmidtNormed ℂ b from funext hq,
        span_gramSchmidtNormed, span_gramSchmidt_Iic]
    have lower (k : Fin M) (i j : Fin N) (h : j.val + 1 < i.val) :
        ⟪q i, A k (q j)⟫_ℂ = 0 := by
      let l : Fin N := ⟨j.val + 1, lt_trans h i.isLt⟩
      have hm : q j ∈ initialSpan q j := subset_span ⟨j, Set.mem_Iic.mpr le_rfl, rfl⟩
      have him : A k (q j) ∈ initialSpan b l := hb k j l rfl (hspan j ▸ hm)
      exact (mem_initialSpan q _ _).mp ((hspan l).symm ▸ him) i h
    refine ⟨q, fun k i j h => ?_⟩
    rcases h with h | h
    · rw [← hA k, ← inner_conj_symm]
      simp [lower k j i h]
    · exact lower k i j h
