import OMAStatements.S_arxiv_2408_09654
import Mathlib

open OMA.S_arxiv_2408_09654

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2408_09654.main) := by
  intro h
  obtain ⟨M, hE, hI⟩ : ∃ M : Matroid (Fin 2), M.E = Set.univ ∧
      ∀ I, M.Indep I ↔ I.Subsingleton := by
    refine ⟨(Matroid.freeOn (Set.univ : Set (Fin 1))).comap (fun _ => 0), by simp, fun I => ?_⟩
    rw [Matroid.comap_indep_iff, Matroid.freeOn_indep_iff]
    exact ⟨fun h a ha b hb => h.2 ha hb rfl,
      fun h => ⟨Set.subset_univ _, fun a ha b hb _ => h ha hb⟩⟩
  have two : ∀ e : Fin 2, ∃ f, e ≠ f := by decide
  have hb : ∀ (x : Fin 2) (S : Set (Fin 2)), x ∈ S → M.IsBasis {x} S := by
    intro x S hx
    refine ((hI _).2 Set.subsingleton_singleton).isBasis_of_forall_insert
      (Set.singleton_subset_iff.2 hx) (fun e he => ?_)
    refine ⟨fun h => he.2 ?_, by rw [hE]; exact Set.subset_univ _⟩
    exact (hI _).1 h (Set.mem_insert _ _) (Set.mem_insert_of_mem _ rfl)
  have h1 : ∀ (x : Fin 2) (S : Set (Fin 2)), x ∈ S → M.eRk S = 1 := by
    intro x S hx
    rw [← (hb x S hx).encard_eq_eRk, Set.encard_singleton]
  have eu : (M.eRk Set.univ).toNat = 1 :=
    (congrArg ENat.toNat (h1 0 _ (Set.mem_univ _))).trans rfl
  have hr : rank M = 1 := by
    have : M.eRank = 1 := by
      rw [← Matroid.eRk_ground, hE]
      exact h1 0 _ (Set.mem_univ _)
    exact (congrArg ENat.toNat this).trans rfl
  have hr0 : rank (M.restrict ∅) = 0 := by
    have : (M.restrict ∅).eRank = 0 := by
      rw [← Matroid.eRk_ground, Matroid.restrict_ground_eq]
      exact Matroid.eRk_empty _
    exact (congrArg ENat.toNat this).trans rfl
  have hc : rank (M.contract Set.univ) = 0 := by
    have : (M.contract Set.univ).eRank = 0 := by
      have hg : (M.contract Set.univ).E = ∅ := by simp [hE]
      rw [← Matroid.eRk_ground, hg]
      exact Matroid.eRk_empty _
    exact (congrArg ENat.toNat this).trans rfl
  have hres : M.restrict Set.univ = M := by
    rw [← hE]
    exact M.restrict_ground_eq_self
  have hg : ground M = Finset.univ := by
    ext
    simp [ground, hE]
  have c0 : characteristic (M.restrict ∅) = 1 := by
    have hg0 : ground (M.restrict ∅) = ∅ := by
      ext
      simp [ground]
    unfold characteristic
    rw [hg0, Finset.powerset_empty, Finset.sum_singleton, hr0]
    simp
  have c1 : characteristic M = Polynomial.monomial 1 1 - Polynomial.monomial 0 1 := by
    have hp : (Finset.univ : Finset (Fin 2)).powerset = {∅, {0}, {1}, Finset.univ} := by decide
    unfold characteristic
    rw [hg, hp, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    have e0 : (M.eRk ((∅ : Finset (Fin 2)) : Set (Fin 2))).toNat = 0 := by simp
    have e1 : ∀ (x : Fin 2) (S : Finset (Fin 2)), x ∈ S →
        (M.eRk (S : Set (Fin 2))).toNat = 1 := fun x S hx =>
      (congrArg ENat.toNat (h1 x _ (Finset.mem_coe.2 hx))).trans rfl
    rw [e0, e1 0 {0} (by decide), e1 1 {1} (by decide), e1 0 Finset.univ (by decide), hr]
    simp only [Finset.card_empty, Finset.card_singleton, Finset.card_univ, Fintype.card_fin,
      pow_zero, pow_one, neg_one_sq, Nat.sub_zero, Nat.sub_self, map_neg]
    abel
  have hf : flats M = {∅, Finset.univ} := by
    have hall : ∀ F : Finset (Fin 2), F = ∅ ∨ F = {0} ∨ F = {1} ∨ F = Finset.univ := by decide
    have f0 : M.IsFlat ∅ := ⟨fun I X hI0 hX x hx => by
      have hI' : I = ∅ := Set.subset_empty_iff.1 hI0.subset
      have := hX.eq_of_subset_indep ((hI {x}).2 Set.subsingleton_singleton) (by simp [hI'])
        (Set.singleton_subset_iff.2 hx)
      rw [hI'] at this
      exact absurd this.symm (Set.singleton_ne_empty x), Set.empty_subset _⟩
    have fu : M.IsFlat Set.univ := ⟨fun I X _ _ => Set.subset_univ _, by rw [hE]⟩
    have fs : ∀ x : Fin 2, ¬ M.IsFlat {x} := by
      intro x hx
      have := hx.subset_of_isBasis_of_isBasis (hb x {x} rfl) (hb x Set.univ (Set.mem_univ _))
      obtain ⟨y, hy⟩ := two x
      exact hy (this (Set.mem_univ y)).symm
    ext F
    unfold flats
    simp only [Finset.mem_filter, hg]
    rcases hall F with rfl | rfl | rfl | rfl
    · exact iff_of_true ⟨by simp, by simpa using f0⟩ (by simp)
    · exact iff_of_false (fun h => fs 0 (by simpa using h.2)) (by decide)
    · exact iff_of_false (fun h => fs 1 (by simpa using h.2)) (by decide)
    · exact iff_of_true ⟨by simp, by simpa using fu⟩ (by simp)
  have k : kazhdanLusztig M = 1 := by
    simp only [kazhdanLusztig, hr, kazhdanLusztigAux, one_ne_zero, ↓reduceIte, hf,
      Finset.filter_insert, Finset.filter_singleton, Finset.not_nonempty_empty,
      Finset.univ_nonempty, Finset.sum_singleton, Finset.coe_univ, hres, c1, mul_one,
      Nat.reduceAdd, Nat.reduceDiv, Finset.sum_range_one, Nat.sub_zero]
    simp [Polynomial.coeff_monomial, Polynomial.coeff_one]
  have kc : kazhdanLusztig (M.contract Set.univ) = 1 := by
    simp only [kazhdanLusztig, hc, kazhdanLusztigAux]
  have key : microlocalMultiplicity M = 0 := by
    have n : (∅ : Finset (Fin 2)) ≠ Finset.univ := by decide
    unfold microlocalMultiplicity
    rw [hf, Finset.sum_pair n]
    simp only [Finset.coe_empty, Finset.coe_univ, Matroid.contract_empty, hres, k, kc, c0, c1,
      hr, eu, Matroid.eRk_empty, ENat.toNat_zero]
    norm_num [Polynomial.eval₂_monomial, Polynomial.eval₂_sub]
  have hL : M.Loopless := by
    rw [Matroid.loopless_iff_forall_isNonloop]
    intro e _
    exact ((hI {e}).2 Set.subsingleton_singleton).isNonloop_of_mem rfl
  obtain ⟨e, he⟩ := (h 2 M hL).2.1 key
  obtain ⟨f, hef⟩ := two e
  have hB : M.IsBase {f} := by
    rw [← Matroid.isBasis_ground_iff, hE]
    exact hb f _ (Set.mem_univ _)
  exact hef (he.mem_of_isBase hB)
