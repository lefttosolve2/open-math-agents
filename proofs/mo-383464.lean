import OMAStatements.S_mo_383464

open Polynomial Set

namespace OMA.Aux

lemma pow_le_prod {X B : Type*} [NormedField B] (f : X → B) (β : B) (ε : ℝ) (hε : 0 ≤ ε) :
    ∀ m : Multiset X, (∀ a ∈ m, ε ≤ ‖β - f a‖) →
      ε ^ Multiset.card m ≤ ‖(m.map (fun a => β - f a)).prod‖ := by
  intro m
  induction m using Multiset.induction_on with
  | empty => intro _; simp
  | cons a m ih =>
    intro h
    simp only [Multiset.card_cons, Multiset.map_cons, Multiset.prod_cons, norm_mul, pow_succ]
    have h1 := h a (Multiset.mem_cons_self a m)
    have h2 := ih (fun b hb => h b (Multiset.mem_cons_of_mem hb))
    rw [mul_comm (ε ^ _)]
    exact mul_le_mul h1 h2 (by positivity) (norm_nonneg _)

lemma core {K L A B : Type*} [Field K] [NormedField L] [Field A] [NormedField B]
    [Algebra K L] [Algebra K A] [Algebra K B] [Algebra L B] [Algebra A B]
    [IsScalarTower K L B] [IsScalarTower K A B] [IsAlgClosed A]
    (hd : DenseRange (algebraMap K L)) (hn : ∀ x : L, ‖algebraMap L B x‖ = ‖x‖)
    (β : B) (hβ : IsIntegral L β) :
    β ∈ closure (Set.range (algebraMap A B)) := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  set p := minpoly L β with hp
  have hm : p.Monic := minpoly.monic hβ
  set n := p.natDegree with hndef
  set M : ℝ := ∑ i ∈ Finset.range n, ‖β‖ ^ i + 1 with hMdef
  have hM : 0 < M := by positivity
  set δ := ε ^ n / M with hδdef
  have hδ : 0 < δ := by positivity
  have hex : ∀ i : ℕ, ∃ k : K, dist (p.coeff i) (algebraMap K L k) < δ :=
    fun i => Metric.denseRange_iff.1 hd _ _ hδ
  choose k hk using hex
  set g : K[X] := X ^ n + ∑ i : Fin n, C (k i) * X ^ (i : ℕ) with hgdef
  have hg : g.Monic := monic_X_pow_add (degree_sum_fin_lt _)
  have hgn : g.natDegree = n := by
    rw [hgdef, natDegree_add_eq_left_of_degree_lt, natDegree_X_pow]
    rw [degree_X_pow]; exact degree_sum_fin_lt _
  set gA := g.map (algebraMap K A) with hgA
  have hsplit : gA.Splits := IsAlgClosed.splits gA
  have hgAm : gA.Monic := hg.map _
  have hcard : Multiset.card gA.roots = n := by
    rw [← hsplit.natDegree_eq_card_roots, hgA, natDegree_map, hgn]
  have heval : eval β (g.map (algebraMap K B)) =
      (gA.roots.map (fun a => β - algebraMap A B a)).prod := by
    have e1 : g.map (algebraMap K B) = gA.map (algebraMap A B) := by
      rw [hgA, Polynomial.map_map, IsScalarTower.algebraMap_eq K A B]
    have h2 := hsplit.eq_prod_roots_of_monic hgAm
    rw [e1]
    calc eval β (gA.map (algebraMap A B))
        = eval β ((gA.roots.map (fun a => X - C a)).prod.map (algebraMap A B)) := by
          rw [← h2]
      _ = _ := by
          rw [Polynomial.map_multiset_prod, eval_multiset_prod, Multiset.map_map,
            Multiset.map_map]
          congr 1
          apply Multiset.map_congr rfl
          intro a _
          simp
  have h0 : aeval β p = 0 := minpoly.aeval L β
  have hpexp : aeval β p = β ^ n + ∑ i ∈ Finset.range n, algebraMap L B (p.coeff i) * β ^ i := by
    conv_lhs => rw [hm.as_sum]
    simp [aeval_def, eval₂_finsetSum]
    rfl
  have hgexp : eval β (g.map (algebraMap K B)) =
      β ^ n + ∑ i ∈ Finset.range n, algebraMap K B (k i) * β ^ i := by
    rw [hgdef]
    simp only [Polynomial.map_add, Polynomial.map_pow, map_X, Polynomial.map_sum,
      Polynomial.map_mul, map_C, eval_add, eval_pow, eval_X, eval_finsetSum, eval_mul,
      eval_C]
    rw [Fin.sum_univ_eq_sum_range (fun i => algebraMap K B (k i) * β ^ i) n]
  have hdiff : eval β (g.map (algebraMap K B)) =
      ∑ i ∈ Finset.range n, algebraMap L B (algebraMap K L (k i) - p.coeff i) * β ^ i := by
    rw [hgexp, ← sub_zero (β ^ n + _), ← h0, hpexp, add_sub_add_left_eq_sub,
      ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_sub, ← IsScalarTower.algebraMap_apply, sub_mul]
  have hup : ‖eval β (g.map (algebraMap K B))‖ ≤ δ * (M - 1) := by
    rw [hdiff, hMdef, add_sub_cancel_right, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul, norm_pow, hn]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [← dist_eq_norm, dist_comm]; exact (hk i).le
  by_contra hcon
  push Not at hcon
  have hlow : ε ^ n ≤ ‖eval β (g.map (algebraMap K B))‖ := by
    rw [heval, ← hcard]
    apply pow_le_prod (algebraMap A B) β ε hε.le
    intro a _
    rw [← dist_eq_norm]
    exact hcon _ ⟨a, rfl⟩
  have : δ * (M - 1) < ε ^ n := by
    have : δ * M = ε ^ n := by rw [hδdef]; field_simp
    nlinarith
  linarith

end OMA.Aux

theorem OMA.solution : type_of% @OMA.S_mo_383464.main := by
  refine ⟨?_, ?_⟩
  · intro K L B _ _ _ _ _ _ _ _ _ _ hd hiso
    have hn := (AddMonoidHomClass.isometry_iff_norm _).1 hiso
    have : IsAlgClosed B := IsAlgClosure.isAlgClosed L
    have hcl : IsClosed (range (algebraMap L B)) :=
      hiso.isUniformInducing.isComplete_range.isClosed
    have hsurj : Function.Surjective (algebraMap L B) := fun β => by
      have hβ : IsIntegral L β :=
        ((IsAlgClosure.isAlgebraic (R := L) (K := B)).isAlgebraic β).isIntegral
      have hmem := OMA.Aux.core (A := K) hd hn β hβ
      have hsub : range (algebraMap K B) ⊆ range (algebraMap L B) := by
        rintro _ ⟨k, rfl⟩
        exact ⟨algebraMap K L k, (IsScalarTower.algebraMap_apply K L B k).symm⟩
      exact hcl.closure_subset_iff.2 hsub hmem
    refine IsAlgClosed.of_exists_root _ fun p _ hirr => ?_
    obtain ⟨β, hβ⟩ := IsAlgClosed.exists_aeval_eq_zero_of_injective (k := B)
      (algebraMap L B).injective p (degree_pos_of_irreducible hirr).ne'
    obtain ⟨x, rfl⟩ := hsurj β
    refine ⟨x, (algebraMap L B).injective ?_⟩
    rw [map_zero, ← hβ, aeval_algebraMap_apply, aeval_def, Algebra.algebraMap_self, eval₂_id]
  · intro K L A B _ _ _ _ _ _ _ _ _ _ _ _ _ _ hKL hd hKA hLB hAB
    have : IsAlgClosed A := IsAlgClosure.isAlgClosed K
    have hn := (AddMonoidHomClass.isometry_iff_norm _).1 hLB
    have hdense : DenseRange (algebraMap A B) := by
      intro β
      exact OMA.Aux.core hd hn β
        ((IsAlgClosure.isAlgebraic (R := L) (K := B)).isAlgebraic β).isIntegral
    refine ⟨hdense, ?_⟩
    have hφiso := hAB.isometry_mapRingHom
    have hcl : IsClosed (range hAB.mapRingHom) :=
      hφiso.isUniformInducing.isComplete_range.isClosed
    have hd2 : DenseRange ((↑) ∘ algebraMap A B : A → UniformSpace.Completion B) :=
      UniformSpace.Completion.denseRange_coe.comp hdense (UniformSpace.Completion.continuous_coe B)
    have hsub : range ((↑) ∘ algebraMap A B : A → UniformSpace.Completion B) ⊆
        range hAB.mapRingHom := by
      rintro _ ⟨a, rfl⟩
      exact ⟨a, hAB.mapRingHom_coe a⟩
    have hsurj : Function.Surjective hAB.mapRingHom := by
      intro y
      exact hcl.closure_subset_iff.2 hsub (hd2 y)
    exact ⟨RingEquiv.ofBijective hAB.mapRingHom ⟨hφiso.injective, hsurj⟩, hφiso,
      fun a => hAB.mapRingHom_coe a⟩
