import OMAStatements.S_arxiv_2309_01388

namespace OMA.P_arxiv_2309_01388

open OMA.S_arxiv_2309_01388
open LaurentPolynomial

theorem solution : type_of% @OMA.S_arxiv_2309_01388.main := by
  intro k A _ _ _ m g l r generates x x₀ orbit weights hasLimit limitValue fixed
  -- Choose N > max_i (-r i)
  let M : ℕ := Finset.univ.sup (fun i : Fin m => (-r i).toNat)
  let N : ℕ := M + 1
  refine ⟨N, fun n hn => ?_⟩
  -- For every i, orbit n (g i) lies in Polynomial.toLaurentAlg.range
  have hgen_mem : ∀ i : Fin m, ∃ p : Polynomial k, Polynomial.toLaurentAlg p = orbit n (g i) ∧
      Polynomial.aeval (0 : k) p = x₀ (g i) := by
    intro i
    by_cases hxg : x (g i) = 0
    · refine ⟨0, ?_, ?_⟩
      · rw [map_zero, weights n i, hxg, map_zero, zero_mul]
      · rw [map_zero, limitValue i, hxg, ite_self]
    · have hli : 0 ≤ l i := hasLimit i hxg
      by_cases hl0 : l i = 0
      · have hx0 : x₀ (g i) ≠ 0 := by
          rw [limitValue i, if_pos hl0]
          exact hxg
        have hri : r i = 0 := fixed i hx0
        refine ⟨Polynomial.C (x (g i)), ?_, ?_⟩
        · rw [weights n i, hl0, hri]
          simp [Polynomial.toLaurentAlg]
        · rw [limitValue i, if_pos hl0]
          simp
      · have hlpos : 1 ≤ l i := by omega
        have hr_le : -r i ≤ (M : ℤ) := by
          have h1 : (-r i).toNat ≤ M :=
            Finset.le_sup (f := fun j : Fin m => (-r j).toNat) (Finset.mem_univ i)
          omega
        have hexp_pos : 0 < (n : ℤ) * l i + r i := by
          have hnl : (N : ℤ) ≤ (n : ℤ) * l i := by nlinarith
          have hNM : (N : ℤ) = (M : ℤ) + 1 := by simp [N]
          omega
        set d : ℕ := ((n : ℤ) * l i + r i).toNat
        have hd_pos : 0 < d := by omega
        have hd_cast : (d : ℤ) = (n : ℤ) * l i + r i := by omega
        refine ⟨Polynomial.C (x (g i)) * Polynomial.X ^ d, ?_, ?_⟩
        · rw [weights n i, ← hd_cast, map_mul, map_pow]
          simp [Polynomial.toLaurentAlg, T_pow]
        · rw [limitValue i, if_neg hl0]
          simp [zero_pow (Nat.ne_of_gt hd_pos)]
  -- Show range(orbit n) ≤ Polynomial.toLaurentAlg.range
  have hrange : ∀ a : A, orbit n a ∈ Polynomial.toLaurentAlg.range := by
    intro a
    have ha : a ∈ Algebra.adjoin k (Set.range g) := by
      rw [generates]; trivial
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ ha
    · rintro _ ⟨i, rfl⟩
      rcases hgen_mem i with ⟨p, hp, _⟩
      exact ⟨p, hp⟩
    · intro c
      exact ⟨Polynomial.C c, by simp⟩
    · intro a b _ _ ha hb
      rw [map_add]
      exact add_mem ha hb
    · intro a b _ _ ha hb
      rw [map_mul]
      exact mul_mem ha hb
  -- Lift orbit n through injective Polynomial.toLaurentAlg
  have hinj : Function.Injective (Polynomial.toLaurentAlg (R := k)) :=
    Polynomial.toLaurent_injective
  let e : Polynomial k ≃ₐ[k] Polynomial.toLaurentAlg.range :=
    AlgEquiv.ofInjective Polynomial.toLaurentAlg hinj
  let extension : A →ₐ[k] Polynomial k :=
    e.symm.toAlgHom.comp ((orbit n).codRestrict Polynomial.toLaurentAlg.range hrange)
  have hcomp : Polynomial.toLaurentAlg.comp extension = orbit n := by
    apply AlgHom.ext
    intro a
    change Polynomial.toLaurentAlg (e.symm ⟨orbit n a, hrange a⟩) = orbit n a
    exact congrArg Subtype.val (e.apply_symm_apply ⟨orbit n a, hrange a⟩)
  refine ⟨extension, hcomp, ?_⟩
  -- Check agreement at 0 on generators g i
  have hsub : Algebra.adjoin k (Set.range g) ≤
      AlgHom.equalizer ((Polynomial.aeval (0 : k)).comp extension) x₀ := by
    rw [Algebra.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    change Polynomial.aeval (0 : k) (extension (g i)) = x₀ (g i)
    rcases hgen_mem i with ⟨p, hp, hp0⟩
    have hext_eq : extension (g i) = p := by
      apply hinj
      have := AlgHom.congr_fun hcomp (g i)
      simpa [AlgHom.comp_apply, hp] using this
    rw [hext_eq, hp0]
  rw [generates] at hsub
  ext a
  exact hsub (show a ∈ (⊤ : Subalgebra k A) by trivial)

end OMA.P_arxiv_2309_01388

theorem OMA.solution : type_of% @OMA.S_arxiv_2309_01388.main :=
  OMA.P_arxiv_2309_01388.solution
