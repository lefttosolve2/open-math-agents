import OMAStatements.S_mo_365822

open Polynomial

private theorem interpolate {k B : Type} [Field k] [CommRing B] [Algebra k B]
    {m : ℕ} (q : Fin m → B →ₐ[k] k) (hq : Function.Injective q) (c : Fin m → k) :
    ∃ b : B, ∀ i, q i b = c i := by
  classical
  have hSep (i j : Fin m) (h : i ≠ j) : ∃ b : B, q i b ≠ q j b := by
    by_contra! H
    exact h (hq (AlgHom.ext H))
  choose d hd using hSep
  let v (i j : Fin m) : B :=
    if h : i ≠ j then d i j h - algebraMap k B (q j (d i j h)) else 0
  let w (i : Fin m) := ∏ j ∈ Finset.univ.erase i, v i j
  have hdiag (i : Fin m) : q i (w i) ≠ 0 := by
    rw [map_prod]
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    have hij := (Finset.mem_erase.mp hj).1.symm
    simpa [v, hij, sub_ne_zero] using hd i j hij
  have hoff (i j : Fin m) (hij : i ≠ j) : q j (w i) = 0 := by
    rw [map_prod]
    apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩)
    simp [v, hij]
  refine ⟨∑ i, algebraMap k B (c i / q i (w i)) * w i, fun j => ?_⟩
  simp only [map_sum, map_mul, AlgHom.commutes]
  rw [Finset.sum_eq_single j]
  · exact div_mul_cancel₀ _ (hdiag j)
  · intro i _ hij
    rw [hoff i j hij, mul_zero]
  · simp

theorem OMA.solution : type_of% @OMA.S_mo_365822.main := by
  classical
  intro k A B K L _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p m g
  let q (i : Fin m) : B →ₐ[k] k := (g i).val
  have hq : Function.Injective q := fun _ _ h => g.injective (Subtype.ext h)
  let c : Fin m ↪ k := (⟨Fin.val, Fin.val_injective⟩ : Fin m ↪ ℕ).trans (Infinite.natEmbedding k)
  obtain ⟨b, hb⟩ := interpolate q hq c
  have hi : IsIntegral A b := Algebra.IsIntegral.isIntegral b
  let P := minpoly A b
  let Q := P.map p.toRingHom
  have hm : P.Monic := minpoly.monic hi
  have hQ : Q.Monic := hm.map _
  have hPdeg : P.natDegree ≤ Module.finrank K L := by
    rw [← hm.natDegree_map (algebraMap A K), ← minpoly.isIntegrallyClosed_eq_field_fractions K L hi]
    exact minpoly.natDegree_le _
  have hRoot (i : Fin m) : c i ∈ Q.roots := by
    rw [← hb i, mem_roots hQ.ne_zero]
    change Q.eval (q i b) = 0
    have hcomp : (algebraMap k k).comp p.toRingHom =
        (q i).toRingHom.comp (algebraMap A B) := by
      ext a
      simpa using ((g i).property a).symm
    have h := Polynomial.map_aeval_eq_aeval_map hcomp P b
    rw [minpoly.aeval, map_zero] at h
    simpa [Q, ← eval_map_algebraMap] using h.symm
  have hcard : (Finset.univ.map c).card ≤ Q.natDegree := by
    apply card_le_degree_of_subset_roots
    intro x hx
    change x ∈ Finset.univ.map c at hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
    exact hRoot i
  simpa only [Finset.card_map, Finset.card_univ, Fintype.card_fin] using
    hcard.trans ((hm.natDegree_map p.toRingHom).trans_le hPdeg)
