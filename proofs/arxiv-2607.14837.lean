import OMAStatements.S_arxiv_2607_14837
import Mathlib

namespace OMA.S_arxiv_2607_14837

open MvPolynomial

section Proof

private def mdeg {n : ℕ} (m : Fin n →₀ ℕ) : ℕ :=
  m.sum fun _ e => e

private lemma mdeg_cons {n : ℕ} (j : ℕ) (m : Fin n →₀ ℕ) :
    mdeg (m.cons j) = j + mdeg m := by
  simp only [mdeg]
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl),
    Fin.sum_univ_succ]
  simp

private lemma mdeg_zero {n : ℕ} : mdeg (0 : Fin n →₀ ℕ) = 0 := by
  simp [mdeg]

private lemma mdeg_single {n : ℕ} (i : Fin n) (a : ℕ) :
    mdeg (Finsupp.single i a) = a := by
  simp [mdeg]

private lemma mdeg_add {n : ℕ} (m₁ m₂ : Fin n →₀ ℕ) :
    mdeg (m₁ + m₂) = mdeg m₁ + mdeg m₂ := by
  simp only [mdeg]
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl),
    Finsupp.sum_fintype _ _ (fun _ => rfl), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => rfl

private lemma prod_X_sub_X_homogeneous {n : ℕ} (s : Finset (Fin n × Fin n)) :
    ∀ m : Fin n →₀ ℕ,
      (∏ e ∈ s, (X e.1 - X e.2 : MvPolynomial (Fin n) ℚ)).coeff m ≠ 0 →
      mdeg m = s.card := by
  classical
  induction s using Finset.induction with
  | empty =>
    intro m hm
    simp only [Finset.prod_empty, Finset.card_empty] at hm ⊢
    rw [MvPolynomial.coeff_one] at hm
    split_ifs at hm with h
    · subst h; exact mdeg_zero
    · exact absurd rfl hm
  | insert e s he ih =>
    intro m hm
    rw [Finset.prod_insert he, Finset.card_insert_of_notMem he] at hm ⊢
    rw [sub_mul, MvPolynomial.coeff_sub] at hm
    have hcases : (X e.1 * ∏ e' ∈ s, (X e'.1 - X e'.2 : MvPolynomial (Fin n) ℚ)).coeff m ≠ 0 ∨
        (X e.2 * ∏ e' ∈ s, (X e'.1 - X e'.2 : MvPolynomial (Fin n) ℚ)).coeff m ≠ 0 := by
      by_contra h
      push_neg at h
      exact hm (by rw [h.1, h.2, sub_self])
    have hX : ∀ (v : Fin n) (P : MvPolynomial (Fin n) ℚ),
        (X v * P).coeff m ≠ 0 → ∃ m', P.coeff m' ≠ 0 ∧ m = Finsupp.single v 1 + m' := by
      intro v P hP
      rw [MvPolynomial.X, MvPolynomial.coeff_monomial_mul'] at hP
      split_ifs at hP with hle
      · refine ⟨m - Finsupp.single v 1, hP, ?_⟩
        exact (add_tsub_cancel_of_le hle).symm
      · exact absurd rfl hP
    rcases hcases with h1 | h2
    · obtain ⟨m', hm', rfl⟩ := hX e.1 _ h1
      rw [mdeg_add, mdeg_single, ih m' hm', add_comm]
    · obtain ⟨m', hm', rfl⟩ := hX e.2 _ h2
      rw [mdeg_add, mdeg_single, ih m' hm', add_comm]

private lemma comb_nullstellensatz :
    ∀ (n : ℕ) (P : MvPolynomial (Fin n) ℚ) (t : Fin n →₀ ℕ) (S : Fin n → Finset ℚ),
      (∀ m : Fin n →₀ ℕ, P.coeff m ≠ 0 → mdeg m ≤ mdeg t) →
      P.coeff t ≠ 0 →
      (∀ i, t i + 1 ≤ (S i).card) →
      ∃ x : Fin n → ℚ, (∀ i, x i ∈ S i) ∧ MvPolynomial.eval x P ≠ 0 := by
  intro n
  induction n with
  | zero =>
    intro P t S _ ht _
    refine ⟨Fin.elim0, fun i => Fin.elim0 i, ?_⟩
    have ht0 : t = 0 := Subsingleton.elim t 0
    have hPeq : P = MvPolynomial.C (P.coeff 0) := by
      ext m
      have hm0 : m = 0 := Subsingleton.elim m 0
      subst hm0
      simp
    rw [hPeq, MvPolynomial.eval_C]
    rwa [← ht0]
  | succ n ih =>
    intro P t S hdeg ht hS
    let k : ℕ := t 0
    let t' : Fin n →₀ ℕ := t.tail
    have ht_eq : t'.cons k = t := Finsupp.cons_tail t
    have hdeg_t : mdeg t = k + mdeg t' := by
      rw [← ht_eq, mdeg_cons]
    obtain ⟨S₀, hS₀_sub, hS₀_card⟩ := Finset.exists_subset_card_eq (hS 0)
    let g₀ : Polynomial ℚ := ∏ a ∈ S₀, (Polynomial.X - Polynomial.C a)
    have hg₀_monic : g₀.Monic :=
      Polynomial.monic_prod_of_monic S₀ _ fun a _ => Polynomial.monic_X_sub_C a
    have hg₀_deg : g₀.natDegree = k + 1 := by
      dsimp only [g₀]
      rw [Polynomial.natDegree_prod_of_monic _ _ (fun a _ => Polynomial.monic_X_sub_C a)]
      simp [Polynomial.natDegree_X_sub_C, hS₀_card, k]
    have hg₀_eval : ∀ a ∈ S₀, Polynomial.eval a g₀ = 0 := by
      intro a ha
      dsimp only [g₀]
      rw [Polynomial.eval_prod]
      exact Finset.prod_eq_zero ha (by simp)
    let Q : Polynomial (MvPolynomial (Fin n) ℚ) := MvPolynomial.finSuccEquiv ℚ n P
    let g : Polynomial (MvPolynomial (Fin n) ℚ) := g₀.map MvPolynomial.C
    have hg_monic : g.Monic := hg₀_monic.map MvPolynomial.C
    have hg_deg : g.natDegree = k + 1 := by
      dsimp only [g]
      rw [Polynomial.natDegree_map_eq_of_injective MvPolynomial.C_injective, hg₀_deg]
    have hg_ne_one : g ≠ 1 := by
      intro h1
      have := congrArg Polynomial.natDegree h1
      rw [hg_deg, Polynomial.natDegree_one] at this
      omega
    let R_poly : Polynomial (MvPolynomial (Fin n) ℚ) := Q %ₘ g
    let D_poly : Polynomial (MvPolynomial (Fin n) ℚ) := Q /ₘ g
    have hdiv : R_poly + g * D_poly = Q := Polynomial.modByMonic_add_div Q g
    have hR_deg : R_poly.natDegree < k + 1 := by
      rw [← hg_deg]
      exact Polynomial.natDegree_modByMonic_lt Q hg_monic hg_ne_one
    have hQ_deg : ∀ j (m : Fin n →₀ ℕ),
        (Q.coeff j).coeff m ≠ 0 → j + mdeg m ≤ mdeg t := by
      intro j m hm
      rw [MvPolynomial.finSuccEquiv_coeff_coeff] at hm
      have := hdeg (m.cons j) hm
      rwa [mdeg_cons] at this
    have hD_aux : ∀ s j, s = D_poly.natDegree + 1 - j →
        ∀ m : Fin n →₀ ℕ, (D_poly.coeff j).coeff m ≠ 0 → j + (k + 1) + mdeg m ≤ mdeg t := by
      intro s
      induction s using Nat.strong_induction_on with
      | _ s ihs =>
        intro j hs m hm
        by_cases hj : D_poly.natDegree < j
        · exact absurd (by rw [Polynomial.coeff_eq_zero_of_natDegree_lt hj, MvPolynomial.coeff_zero]) hm
        · push_neg at hj
          by_contra hlt
          push_neg at hlt
          have hQ0 : (Q.coeff (j + (k + 1))).coeff m = 0 := by
            by_contra hne
            have := hQ_deg (j + (k + 1)) m hne
            omega
          have hR0 : R_poly.coeff (j + (k + 1)) = 0 := by
            by_cases hRz : R_poly = 0
            · rw [hRz, Polynomial.coeff_zero]
            · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
          have hmul_coeff : ((g * D_poly).coeff (j + (k + 1))).coeff m = 0 := by
            have h1 := congrArg (fun F => (F.coeff (j + (k + 1))).coeff m) hdiv
            simp only [Polynomial.coeff_add, MvPolynomial.coeff_add, hR0,
              MvPolynomial.coeff_zero, zero_add] at h1
            rw [h1, hQ0]
          rw [Polynomial.coeff_mul, map_sum] at hmul_coeff
          have hsingle : ∀ x ∈ Finset.antidiagonal (j + (k + 1)),
              x ≠ (k + 1, j) → (g.coeff x.1 * D_poly.coeff x.2).coeff m = 0 := by
            intro x hx hne
            rcases x with ⟨a, b⟩
            have hab : a + b = j + (k + 1) := Finset.mem_antidiagonal.mp hx
            have hg_c : g.coeff a = MvPolynomial.C (g₀.coeff a) := Polynomial.coeff_map _ _
            rw [hg_c, MvPolynomial.coeff_C_mul]
            by_cases ha : k + 1 < a
            · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : g₀.natDegree < a), zero_mul]
            · have hb : j < b := by
                have hane : a ≠ k + 1 := by
                  intro haeq
                  apply hne
                  ext <;> dsimp only <;> omega
                omega
              have hDb : (D_poly.coeff b).coeff m = 0 := by
                by_contra hne'
                have hs' : D_poly.natDegree + 1 - b < s := by omega
                have hbd := ihs (D_poly.natDegree + 1 - b) hs' b rfl m hne'
                omega
              rw [hDb, mul_zero]
          rw [Finset.sum_eq_single (k + 1, j) hsingle
            (fun hmem => absurd (Finset.mem_antidiagonal.mpr (by omega)) hmem)] at hmul_coeff
          have hg_top : g.coeff (k + 1) = 1 := by
            rw [← hg_deg]
            exact hg_monic.coeff_natDegree
          rw [hg_top, one_mul] at hmul_coeff
          exact hm hmul_coeff
    have hD_deg : ∀ j (m : Fin n →₀ ℕ),
        (D_poly.coeff j).coeff m ≠ 0 → j + (k + 1) + mdeg m ≤ mdeg t := fun j m hm =>
      hD_aux (D_poly.natDegree + 1 - j) j rfl m hm
    have hgD_k_deg : ∀ m : Fin n →₀ ℕ,
        ((g * D_poly).coeff k).coeff m ≠ 0 → mdeg m < mdeg t' := by
      intro m hm
      rw [Polynomial.coeff_mul, map_sum] at hm
      obtain ⟨⟨a, b⟩, _, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
      have hg_c : g.coeff a = MvPolynomial.C (g₀.coeff a) := Polynomial.coeff_map _ _
      rw [hg_c, MvPolynomial.coeff_C_mul] at hterm
      have hDb : (D_poly.coeff b).coeff m ≠ 0 := right_ne_zero_of_mul hterm
      have := hD_deg b m hDb
      omega
    have hRk_t' : (R_poly.coeff k).coeff t' ≠ 0 := by
      have h1 := congrArg (fun F => (F.coeff k).coeff t') hdiv
      simp only [Polynomial.coeff_add, MvPolynomial.coeff_add] at h1
      have hgD0 : ((g * D_poly).coeff k).coeff t' = 0 := by
        by_contra hne
        have := hgD_k_deg t' hne
        omega
      rw [hgD0, add_zero] at h1
      rw [h1, MvPolynomial.finSuccEquiv_coeff_coeff, ht_eq]
      exact ht
    have hRk_deg : ∀ m : Fin n →₀ ℕ, (R_poly.coeff k).coeff m ≠ 0 → mdeg m ≤ mdeg t' := by
      intro m hm
      have h1 := congrArg (fun F => (F.coeff k).coeff m) hdiv
      simp only [Polynomial.coeff_add, MvPolynomial.coeff_add] at h1
      by_cases hgD0 : ((g * D_poly).coeff k).coeff m = 0
      · rw [hgD0, add_zero] at h1
        have hQm : (Q.coeff k).coeff m ≠ 0 := by rwa [← h1]
        have := hQ_deg k m hQm
        omega
      · exact le_of_lt (hgD_k_deg m hgD0)
    obtain ⟨x', hx'S, hx'eval⟩ :=
      ih (R_poly.coeff k) t' (fun i => S i.succ) hRk_deg hRk_t' (fun i => hS i.succ)
    let r : Polynomial ℚ := R_poly.map (MvPolynomial.eval x')
    have hr_ne : r ≠ 0 := by
      intro hr0
      have := congrArg (fun f : Polynomial ℚ => f.coeff k) hr0
      simp only [r, Polynomial.coeff_map, Polynomial.coeff_zero] at this
      exact hx'eval this
    have hr_deg : r.natDegree < S₀.card := by
      have h1 : r.natDegree ≤ R_poly.natDegree := Polynomial.natDegree_map_le
      omega
    have ha_ex : ∃ a ∈ S₀, Polynomial.eval a r ≠ 0 := by
      by_contra hall
      push_neg at hall
      have hsub : S₀.val ≤ r.roots := by
        rw [Multiset.le_iff_subset S₀.nodup]
        intro a ha
        exact (Polynomial.mem_roots hr_ne).mpr (hall a ha)
      have hcard_le : S₀.card ≤ r.roots.card := Multiset.card_le_card hsub
      have hroots_le : r.roots.card ≤ r.natDegree := Polynomial.card_roots' r
      omega
    obtain ⟨a, haS₀, hareval⟩ := ha_ex
    refine ⟨Fin.cons a x', ?_, ?_⟩
    · intro i
      refine Fin.cases (hS₀_sub haS₀) (fun j => hx'S j) i
    · rw [MvPolynomial.eval_eq_eval_mv_eval']
      change Polynomial.eval a (Q.map (MvPolynomial.eval x')) ≠ 0
      rw [← hdiv, Polynomial.map_add, Polynomial.map_mul, Polynomial.eval_add, Polynomial.eval_mul]
      have hg_map : g.map (MvPolynomial.eval x') = g₀ := by
        dsimp only [g]
        rw [Polynomial.map_map]
        have hid : (MvPolynomial.eval x').comp MvPolynomial.C = RingHom.id ℚ := by
          ext q; simp
        rw [hid, Polynomial.map_id]
      rw [hg_map, hg₀_eval a haS₀, zero_mul, add_zero]
      exact hareval

private theorem solution_aux :
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (t : Fin n →₀ ℕ),
      (graphPolynomial G).coeff t ≠ 0 →
      ∀ (C : Type) (L : Fin n → Finset C), (∀ i, t i + 1 ≤ (L i).card) →
      ∃ c : G.Coloring C, ∀ i, c i ∈ L i := by
  intro n G t ht C L hL
  classical
  let U : Finset C := Finset.univ.biUnion L
  let eU : U ≃ Fin U.card := U.equivFin
  let emb : C → ℚ := fun c => if h : c ∈ U then ((eU ⟨c, h⟩ : Fin U.card).val : ℚ) else 0
  have hemb_inj : ∀ {c₁ c₂ : C}, c₁ ∈ U → c₂ ∈ U → emb c₁ = emb c₂ → c₁ = c₂ := by
    intro c₁ c₂ h₁ h₂ heq
    simp only [emb, dif_pos h₁, dif_pos h₂] at heq
    have hval : (eU ⟨c₁, h₁⟩ : Fin U.card).val = (eU ⟨c₂, h₂⟩ : Fin U.card).val :=
      Nat.cast_injective heq
    have hfin : eU ⟨c₁, h₁⟩ = eU ⟨c₂, h₂⟩ := Fin.ext hval
    exact congrArg Subtype.val (eU.injective hfin)
  let S : Fin n → Finset ℚ := fun i => (L i).image emb
  have hS_card : ∀ i, t i + 1 ≤ (S i).card := by
    intro i
    have hinjOn : Set.InjOn emb (L i : Set C) := fun c₁ h₁ c₂ h₂ heq =>
      hemb_inj (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, h₁⟩)
        (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, h₂⟩) heq
    rw [Finset.card_image_of_injOn hinjOn]
    exact hL i
  have hdeg_t : mdeg t = (orderedEdges G).card :=
    prod_X_sub_X_homogeneous (orderedEdges G) t ht
  have hdeg : ∀ m : Fin n →₀ ℕ, (graphPolynomial G).coeff m ≠ 0 → mdeg m ≤ mdeg t := by
    intro m hm
    rw [hdeg_t]
    exact le_of_eq (prod_X_sub_X_homogeneous (orderedEdges G) m hm)
  obtain ⟨x, hxS, hxeval⟩ := comb_nullstellensatz n (graphPolynomial G) t S hdeg ht hS_card
  have hc_ex : ∀ i, ∃ c ∈ L i, emb c = x i := fun i => Finset.mem_image.mp (hxS i)
  let c : Fin n → C := fun i => Classical.choose (hc_ex i)
  have hc_mem : ∀ i, c i ∈ L i := fun i => (Classical.choose_spec (hc_ex i)).1
  have hc_emb : ∀ i, emb (c i) = x i := fun i => (Classical.choose_spec (hc_ex i)).2
  have hvalid : ∀ {u v : Fin n}, G.Adj u v → c u ≠ c v := by
    intro u v huv hceq
    have hne : u ≠ v := G.ne_of_adj huv
    have hxeval' : ∏ e ∈ orderedEdges G, (x e.1 - x e.2) ≠ 0 := by
      simpa [graphPolynomial, map_prod, map_sub, MvPolynomial.eval_X] using hxeval
    have hprod_ne : ∀ e ∈ orderedEdges G, x e.1 - x e.2 ≠ 0 :=
      Finset.prod_ne_zero_iff.mp hxeval'
    have hx_eq : x u = x v := by rw [← hc_emb u, ← hc_emb v, hceq]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hmem : (u, v) ∈ orderedEdges G := by
        simp [orderedEdges, hlt, huv]
      exact hprod_ne (u, v) hmem (sub_eq_zero.mpr hx_eq)
    · have hmem : (v, u) ∈ orderedEdges G := by
        simp [orderedEdges, hgt, G.symm huv]
      exact hprod_ne (v, u) hmem (sub_eq_zero.mpr hx_eq.symm)
  exact ⟨SimpleGraph.Coloring.mk c hvalid, hc_mem⟩

end Proof

end OMA.S_arxiv_2607_14837

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_14837.main :=
  OMA.S_arxiv_2607_14837.solution_aux
