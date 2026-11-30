import OMAStatements.S_mo_118954

-- Credit: @Oceanswave
/-! Direct proof of `mo-118954`: singular parameters of `A + z B + z^2 D` are the roots of `determinantPoly`, whose distinct count over `ℂ` equals `(radical detPoly).natDegree`. -/

open Matrix Polynomial UniqueFactorizationMonoid

theorem OMA.solution : type_of% @OMA.S_mo_118954.main := by
  intro n k A B D
  set p := OMA.S_mo_118954.determinantPoly A B D
  have hker : ∀ z : ℂ, (∃ x : Fin n → ℂ, x ≠ 0 ∧ (A + z • B + z ^ 2 • D) *ᵥ x = 0) ↔ p.eval z = 0 := fun z => by
    have hmat : (Polynomial.evalRingHom z).mapMatrix
        (Matrix.of fun i j => C (A i j) + X * C (B i j) + X ^ 2 * C (D i j)) = A + z • B + z ^ 2 • D := by
      ext i j
      simp
      ring
    rw [Matrix.exists_mulVec_eq_zero_iff, ← hmat, ← RingHom.map_det, Polynomial.coe_evalRingHom]
    rfl
  have hcard : p ≠ 0 → (radical p).natDegree = p.roots.toFinset.card := fun hp0 => by
    have hr : (radical p).roots.toFinset = p.roots.toFinset := Finset.ext fun z => by
      simp only [Multiset.mem_toFinset, Polynomial.mem_roots radical_ne_zero, Polynomial.mem_roots hp0,
        ← Polynomial.dvd_iff_isRoot, dvd_radical_iff_of_irreducible (Polynomial.irreducible_X_sub_C z) hp0]
    rw [(IsAlgClosed.splits (radical p)).natDegree_eq_card_roots,
      ← Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots (PerfectField.separable_iff_squarefree.mpr squarefree_radical)), hr]
  refine ⟨fun ⟨s, hsc, hs⟩ => ?_, fun ⟨hp0, hdeg⟩ => ⟨p.roots.toFinset, (hcard hp0).symm.trans hdeg, fun z => by
    rw [hker z, Multiset.mem_toFinset, Polynomial.mem_roots hp0, Polynomial.IsRoot]⟩⟩
  have hp0 : p ≠ 0 := fun hp => Set.infinite_univ <| s.finite_toSet.subset fun z _ =>
    (hs z).mpr ((hker z).mpr (by rw [hp, Polynomial.eval_zero]))
  have hsp : s = p.roots.toFinset := Finset.ext fun z => by
    rw [hs z, hker z, Multiset.mem_toFinset, Polynomial.mem_roots hp0, Polynomial.IsRoot]
  exact ⟨hp0, (hcard hp0).trans (hsp ▸ hsc)⟩
