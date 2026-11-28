import OMAStatements.S_arxiv_2601_03293

open Finset Polynomial OMA.S_arxiv_2601_03293

namespace OMA.P_arxiv_2601_03293

private lemma adj_inl_inl {i j : Fin 3} (h : i ≠ j) :
    (genPetersen 3 1).Adj (Sum.inl i) (Sum.inl j) := by
  refine ⟨h, ?_⟩
  fin_cases i <;> fin_cases j <;> simp_all

private lemma adj_inr_inr {i j : Fin 3} (h : i ≠ j) :
    (genPetersen 3 1).Adj (Sum.inr i) (Sum.inr j) := by
  refine ⟨h, ?_⟩
  fin_cases i <;> fin_cases j <;> simp_all

private lemma adj_inl_inr (i j : Fin 3) :
    (genPetersen 3 1).Adj (Sum.inl i) (Sum.inr j) ↔ i = j := Iff.rfl

private lemma adj_inr_inl (i j : Fin 3) :
    (genPetersen 3 1).Adj (Sum.inr i) (Sum.inl j) ↔ i = j := Iff.rfl

private def pairSet (p : Fin 3 × Fin 3) : Finset (Fin 3 ⊕ Fin 3) :=
  {Sum.inl p.1, Sum.inr p.2}

private lemma indep_classify (S : Finset (Fin 3 ⊕ Fin 3)) :
    (∀ u ∈ S, ∀ v ∈ S, ¬ (genPetersen 3 1).Adj u v) ↔
      S = ∅ ∨ (∃ v : Fin 3 ⊕ Fin 3, S = {v}) ∨
        (∃ i j : Fin 3, i ≠ j ∧ S = {Sum.inl i, Sum.inr j}) := by
  constructor
  · intro hS
    have hL : ∀ i j : Fin 3, Sum.inl i ∈ S → Sum.inl j ∈ S → i = j := by
      intro i j hi hj
      by_contra hne
      exact hS _ hi _ hj (adj_inl_inl hne)
    have hR : ∀ i j : Fin 3, Sum.inr i ∈ S → Sum.inr j ∈ S → i = j := by
      intro i j hi hj
      by_contra hne
      exact hS _ hi _ hj (adj_inr_inr hne)
    by_cases h1 : ∃ i : Fin 3, Sum.inl i ∈ S
    · obtain ⟨i, hi⟩ := h1
      by_cases h2 : ∃ j : Fin 3, Sum.inr j ∈ S
      · obtain ⟨j, hj⟩ := h2
        right; right
        refine ⟨i, j, ?_, ?_⟩
        · intro heq; subst heq; exact hS _ hi _ hj rfl
        · ext x
          simp only [Finset.mem_insert, Finset.mem_singleton]
          cases x with
          | inl a =>
            constructor
            · intro ha; left; exact congr_arg Sum.inl (hL a i ha hi)
            · rintro (h | h)
              · cases h; exact hi
              · cases h
          | inr b =>
            constructor
            · intro hb; right; exact congr_arg Sum.inr (hR b j hb hj)
            · rintro (h | h)
              · cases h
              · cases h; exact hj
      · right; left
        refine ⟨Sum.inl i, ?_⟩
        ext x
        simp only [Finset.mem_singleton]
        cases x with
        | inl a =>
          constructor
          · intro ha; exact congr_arg Sum.inl (hL a i ha hi)
          · intro h; cases h; exact hi
        | inr b =>
          constructor
          · intro hb; exact absurd ⟨b, hb⟩ h2
          · intro h; cases h
    · by_cases h2 : ∃ j : Fin 3, Sum.inr j ∈ S
      · obtain ⟨j, hj⟩ := h2
        right; left
        refine ⟨Sum.inr j, ?_⟩
        ext x
        simp only [Finset.mem_singleton]
        cases x with
        | inl a =>
          constructor
          · intro ha; exact absurd ⟨a, ha⟩ h1
          · intro h; cases h
        | inr b =>
          constructor
          · intro hb; exact congr_arg Sum.inr (hR b j hb hj)
          · intro h; cases h; exact hj
      · left
        ext x
        simp only [Finset.notMem_empty, iff_false]
        cases x with
        | inl a => intro ha; exact h1 ⟨a, ha⟩
        | inr b => intro hb; exact h2 ⟨b, hb⟩
  · rintro (rfl | ⟨v, rfl⟩ | ⟨i, j, hne, rfl⟩)
    · intro u hu; exact absurd hu (Finset.notMem_empty u)
    · intro u hu v' hv'
      rw [Finset.mem_singleton] at hu hv'
      subst hu; subst hv'
      exact (genPetersen 3 1).loopless.irrefl _
    · intro u hu v' hv'
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv'
      rcases hu with rfl | rfl <;> rcases hv' with rfl | rfl
      · exact (genPetersen 3 1).loopless.irrefl _
      · exact hne
      · exact hne.symm
      · exact (genPetersen 3 1).loopless.irrefl _

private lemma indepPoly_31 :
    indepPoly (genPetersen 3 1) = 1 + 6 * X + 6 * X ^ 2 := by
  classical
  unfold indepPoly
  set I0 : Finset (Finset (Fin 3 ⊕ Fin 3)) := {∅}
  set I1 : Finset (Finset (Fin 3 ⊕ Fin 3)) := Finset.univ.image (fun v : Fin 3 ⊕ Fin 3 => {v})
  set I2 : Finset (Finset (Fin 3 ⊕ Fin 3)) :=
    ((Finset.univ : Finset (Fin 3 × Fin 3)).filter fun p => p.1 ≠ p.2).image pairSet
  have hfilt :
      (Finset.univ : Finset (Finset (Fin 3 ⊕ Fin 3))).filter
        (fun S => ∀ u ∈ S, ∀ v ∈ S, ¬ (genPetersen 3 1).Adj u v) = I0 ∪ I1 ∪ I2 := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, indep_classify, Finset.mem_union,
      I0, I1, I2, Finset.mem_singleton, Finset.mem_image, pairSet]
    constructor
    · rintro (rfl | ⟨v, rfl⟩ | ⟨i, j, hne, rfl⟩)
      · left; left; rfl
      · left; right; exact ⟨v, rfl⟩
      · right; exact ⟨(i, j), hne, rfl⟩
    · rintro ((rfl | ⟨v, rfl⟩) | ⟨⟨i, j⟩, hne, rfl⟩)
      · left; rfl
      · right; left; exact ⟨v, rfl⟩
      · right; right; exact ⟨i, j, hne, rfl⟩
  have hd01 : Disjoint I0 I1 := by
    rw [Finset.disjoint_left]
    intro S h0 h1
    simp only [I0, Finset.mem_singleton] at h0
    simp only [I1, Finset.mem_image, Finset.mem_univ, true_and] at h1
    rcases h1 with ⟨v, hv⟩
    rw [h0] at hv
    exact Finset.singleton_ne_empty v hv
  have hd01_2 : Disjoint (I0 ∪ I1) I2 := by
    rw [Finset.disjoint_left]
    intro S h01 h2
    simp only [I2, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at h2
    rcases h2 with ⟨⟨i, j⟩, _, rfl⟩
    have hcard : (pairSet (i, j)).card = 2 := by
      simp [pairSet]
    simp only [Finset.mem_union, I0, I1, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_univ, true_and] at h01
    rcases h01 with h0 | ⟨v, hv⟩
    · rw [h0] at hcard; simp at hcard
    · rw [← hv] at hcard; simp at hcard
  rw [hfilt, Finset.sum_union hd01_2, Finset.sum_union hd01]
  have hsum0 : ∑ S ∈ I0, (X : ℝ[X]) ^ S.card = 1 := by simp [I0]
  have hsum1 : ∑ S ∈ I1, (X : ℝ[X]) ^ S.card = 6 * X := by
    have hcongr : ∑ S ∈ I1, (X : ℝ[X]) ^ S.card = ∑ _S ∈ I1, (X : ℝ[X]) := by
      refine Finset.sum_congr rfl fun S hS => ?_
      simp only [I1, Finset.mem_image, Finset.mem_univ, true_and] at hS
      rcases hS with ⟨v, rfl⟩
      simp
    have hcard1 : I1.card = 6 := by
      rw [Finset.card_image_of_injective _ Finset.singleton_injective, Finset.card_univ]
      decide
    rw [hcongr, Finset.sum_const, hcard1, nsmul_eq_mul]
    simp
  have hsum2 : ∑ S ∈ I2, (X : ℝ[X]) ^ S.card = 6 * X ^ 2 := by
    have hcongr : ∑ S ∈ I2, (X : ℝ[X]) ^ S.card = ∑ _S ∈ I2, (X : ℝ[X]) ^ 2 := by
      refine Finset.sum_congr rfl fun S hS => ?_
      simp only [I2, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hS
      rcases hS with ⟨⟨i, j⟩, _, rfl⟩
      simp [pairSet]
    have hinj2 : Function.Injective pairSet := by
      intro ⟨a, b⟩ ⟨c, d⟩ h
      have ha : Sum.inl a ∈ pairSet (c, d) := h ▸ Finset.mem_insert_self _ _
      have hb : Sum.inr b ∈ pairSet (c, d) := h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      simp only [pairSet, Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq, Sum.inr.injEq,
        reduceCtorEq, or_false, false_or] at ha hb
      exact Prod.ext ha hb
    have hcard2 : I2.card = 6 := by
      rw [Finset.card_image_of_injective _ hinj2]
      decide
    rw [hcongr, Finset.sum_const, hcard2, nsmul_eq_mul]
    simp
  rw [hsum0, hsum1, hsum2]

private lemma isRealRooted_31 : IsRealRooted (indepPoly (genPetersen 3 1)) := by
  rw [indepPoly_31]
  intro z hz
  simp only [Polynomial.map_add, Polynomial.map_one, Polynomial.map_mul, Polynomial.map_ofNat,
    Polynomial.map_X, Polynomial.map_pow, eval_add, eval_one, eval_mul, eval_ofNat, eval_X,
    eval_pow] at hz
  have hre := congr_arg Complex.re hz
  have him := congr_arg Complex.im hz
  simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
    Complex.add_im, Complex.one_im, Complex.mul_im, sq, Complex.zero_re, Complex.zero_im] at hre him
  have him' : z.im * (12 * z.re + 6) = 0 := by linarith
  rcases mul_eq_zero.mp him' with h | h
  · exact h
  · have hre_val : z.re = -(1 / 2 : ℝ) := by linarith
    rw [hre_val] at hre
    nlinarith [sq_nonneg z.im]

end OMA.P_arxiv_2601_03293

open OMA.P_arxiv_2601_03293 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2601_03293.main) := by
  intro h
  have hiff := h 3 1 (by norm_num) (by norm_num) (by norm_num)
  have heven : Even (1 : ℕ) := hiff.mp isRealRooted_31
  rcases heven with ⟨k, hk⟩
  omega
