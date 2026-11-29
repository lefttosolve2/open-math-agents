import OMAStatements.S_arxiv_2411_02667

/-!
# Proof of Question 6 of arXiv:2411.02667

We prove that for all `m ≥ 2` and `n ≥ 1`, on the complete bipartite graph `K_{m,n}` with sink in
the first part, `2 * |Sto(K_{m,n})| ≤ n^(m-1) * m^n`, with equality if and only if `m = 2`.

The proof uses the complement involution `c ↦ Fin.rev ∘ c` on stable configurations, together with
the total grain lower bound `(m - 1) * n ≤ ∑ v, c(v)` for every `c ∈ Sto(K_{m,n})`.
-/

namespace OMA.S_arxiv_2411_02667

open Finset

private abbrev sink {m n : ℕ} (hm : 2 ≤ m) : Fin m ⊕ Fin n :=
  Sum.inl ⟨0, by omega⟩

private lemma degree_inl (m n : ℕ) (i : Fin m) :
    (completeBipartiteGraph (Fin m) (Fin n)).degree (Sum.inl i) = n := by
  rw [SimpleGraph.degree]
  have h : (completeBipartiteGraph (Fin m) (Fin n)).neighborFinset (Sum.inl i) =
      univ.image Sum.inr := by
    ext w
    rw [SimpleGraph.mem_neighborFinset]
    cases w <;> simp [completeBipartiteGraph]
  rw [h, card_image_of_injective _ Sum.inr_injective, card_univ, Fintype.card_fin]

private lemma degree_inr (m n : ℕ) (j : Fin n) :
    (completeBipartiteGraph (Fin m) (Fin n)).degree (Sum.inr j) = m := by
  rw [SimpleGraph.degree]
  have h : (completeBipartiteGraph (Fin m) (Fin n)).neighborFinset (Sum.inr j) =
      univ.image Sum.inl := by
    ext w
    rw [SimpleGraph.mem_neighborFinset]
    cases w <;> simp [completeBipartiteGraph]
  rw [h, card_image_of_injective _ Sum.inl_injective, card_univ, Fintype.card_fin]

private def nonSinkEquiv (m n : ℕ) (hm : 2 ≤ m) :
    {v : Fin m ⊕ Fin n // v ≠ sink hm} ≃ {i : Fin m // i ≠ ⟨0, by omega⟩} ⊕ Fin n where
  toFun
    | ⟨Sum.inl i, h⟩ => Sum.inl ⟨i, fun hi => h (congrArg Sum.inl hi)⟩
    | ⟨Sum.inr j, _⟩ => Sum.inr j
  invFun
    | Sum.inl ⟨i, hi⟩ => ⟨Sum.inl i, fun h => hi (Sum.inl.inj h)⟩
    | Sum.inr j => ⟨Sum.inr j, Sum.inr_ne_inl⟩
  left_inv v := by
    rcases v with ⟨i | j, h⟩ <;> rfl
  right_inv x := by
    rcases x with ⟨i, hi⟩ | j <;> rfl

private lemma card_ne_zero (m : ℕ) (hm : 2 ≤ m) :
    Fintype.card {i : Fin m // i ≠ ⟨0, by omega⟩} = m - 1 := by
  rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]

private lemma card_stable (m n : ℕ) (hm : 2 ≤ m) :
    Fintype.card (Stable (completeBipartiteGraph (Fin m) (Fin n)) (sink hm)) =
      n ^ (m - 1) * m ^ n := by
  rw [Fintype.card_pi]
  simp only [Fintype.card_fin]
  rw [Fintype.prod_equiv (nonSinkEquiv m n hm) _ (fun x =>
    match x with
    | Sum.inl i => (completeBipartiteGraph (Fin m) (Fin n)).degree (Sum.inl i.1)
    | Sum.inr j => (completeBipartiteGraph (Fin m) (Fin n)).degree (Sum.inr j))]
  · rw [Fintype.prod_sum_type]
    simp only [degree_inl, degree_inr, prod_const, card_univ, card_ne_zero m hm, Fintype.card_fin]
  · rintro ⟨i | j, h⟩ <;> rfl

private lemma sum_degree_nonSink (m n : ℕ) (hm : 2 ≤ m) :
    ∑ v : {v : Fin m ⊕ Fin n // v ≠ sink hm},
      (completeBipartiteGraph (Fin m) (Fin n)).degree v.1 = (m - 1) * n + n * m := by
  rw [Fintype.sum_equiv (nonSinkEquiv m n hm) _ (fun x =>
    match x with
    | Sum.inl i => (completeBipartiteGraph (Fin m) (Fin n)).degree (Sum.inl i.1)
    | Sum.inr j => (completeBipartiteGraph (Fin m) (Fin n)).degree (Sum.inr j))]
  · rw [Fintype.sum_sum_type]
    simp only [degree_inl, degree_inr, sum_const, card_univ, card_ne_zero m hm, Fintype.card_fin,
      smul_eq_mul]
  · rintro ⟨i | j, h⟩ <;> rfl

private lemma sum_degree_sub_one_nonSink (m n : ℕ) (hm : 2 ≤ m) :
    ∑ v : {v : Fin m ⊕ Fin n // v ≠ sink hm},
      ((completeBipartiteGraph (Fin m) (Fin n)).degree v.1 - 1) =
        (m - 1) * (n - 1) + n * (m - 1) := by
  rw [Fintype.sum_equiv (nonSinkEquiv m n hm) _ (fun x =>
    match x with
    | Sum.inl i => (completeBipartiteGraph (Fin m) (Fin n)).degree (Sum.inl i.1) - 1
    | Sum.inr j => (completeBipartiteGraph (Fin m) (Fin n)).degree (Sum.inr j) - 1)]
  · rw [Fintype.sum_sum_type]
    simp only [degree_inl, degree_inr, sum_const, card_univ, card_ne_zero m hm, Fintype.card_fin,
      smul_eq_mul]
  · rintro ⟨i | j, h⟩ <;> rfl

private lemma indeg_inl (m n : ℕ) (O : (Fin m ⊕ Fin n) → (Fin m ⊕ Fin n) → Bool) (i : Fin m) :
    indeg (completeBipartiteGraph (Fin m) (Fin n)) O (Sum.inl i) =
      (univ.filter fun j : Fin n => O (Sum.inr j) (Sum.inl i) = true).card := by
  unfold indeg
  have h : (univ.filter fun u : Fin m ⊕ Fin n =>
      (completeBipartiteGraph (Fin m) (Fin n)).Adj u (Sum.inl i) ∧ O u (Sum.inl i) = true) =
      (univ.filter fun j : Fin n => O (Sum.inr j) (Sum.inl i) = true).image Sum.inr := by
    ext u
    cases u <;> simp [completeBipartiteGraph]
  rw [h, card_image_of_injective _ Sum.inr_injective]

private lemma indeg_inr (m n : ℕ) (O : (Fin m ⊕ Fin n) → (Fin m ⊕ Fin n) → Bool) (j : Fin n) :
    indeg (completeBipartiteGraph (Fin m) (Fin n)) O (Sum.inr j) =
      (univ.filter fun i : Fin m => O (Sum.inl i) (Sum.inr j) = true).card := by
  unfold indeg
  have h : (univ.filter fun u : Fin m ⊕ Fin n =>
      (completeBipartiteGraph (Fin m) (Fin n)).Adj u (Sum.inr j) ∧ O u (Sum.inr j) = true) =
      (univ.filter fun i : Fin m => O (Sum.inl i) (Sum.inr j) = true).image Sum.inl := by
    ext u
    cases u <;> simp [completeBipartiteGraph]
  rw [h, card_image_of_injective _ Sum.inl_injective]

private lemma sum_indeg_eq (m n : ℕ) (O : (Fin m ⊕ Fin n) → (Fin m ⊕ Fin n) → Bool)
    (hO : IsOrientation (completeBipartiteGraph (Fin m) (Fin n)) O) :
    ∑ v : Fin m ⊕ Fin n, indeg (completeBipartiteGraph (Fin m) (Fin n)) O v = m * n := by
  rw [Fintype.sum_sum_type]
  simp only [indeg_inl, indeg_inr]
  have hl : ∀ i : Fin m,
      (univ.filter fun j : Fin n => O (Sum.inr j) (Sum.inl i) = true).card =
        ∑ j : Fin n, if O (Sum.inr j) (Sum.inl i) = true then 1 else 0 :=
    fun i => Finset.card_filter _ _
  have hr : ∀ j : Fin n,
      (univ.filter fun i : Fin m => O (Sum.inl i) (Sum.inr j) = true).card =
        ∑ i : Fin m, if O (Sum.inl i) (Sum.inr j) = true then 1 else 0 :=
    fun j => Finset.card_filter _ _
  simp_rw [hl, hr]
  rw [Finset.sum_comm (s := (univ : Finset (Fin n)))]
  rw [← Finset.sum_add_distrib]
  have hterm : ∀ i : Fin m,
      ((∑ j : Fin n, if O (Sum.inr j) (Sum.inl i) = true then 1 else 0) +
        ∑ j : Fin n, if O (Sum.inl i) (Sum.inr j) = true then 1 else 0) = n := by
    intro i
    rw [← Finset.sum_add_distrib]
    have h1 : ∀ j : Fin n,
        (if O (Sum.inr j) (Sum.inl i) = true then 1 else 0) +
          (if O (Sum.inl i) (Sum.inr j) = true then 1 else 0) = 1 := by
      intro j
      have hadj : (completeBipartiteGraph (Fin m) (Fin n)).Adj (Sum.inl i) (Sum.inr j) := by
        simp [completeBipartiteGraph]
      have hdir := hO _ _ hadj
      cases h1 : O (Sum.inl i) (Sum.inr j) <;> cases h2 : O (Sum.inr j) (Sum.inl i) <;>
        simp_all
    simp_rw [h1]
    simp
  simp_rw [hterm]
  simp

private lemma sum_indeg_nonSink_le (m n : ℕ) (hm : 2 ≤ m)
    (O : (Fin m ⊕ Fin n) → (Fin m ⊕ Fin n) → Bool)
    (hO : IsOrientation (completeBipartiteGraph (Fin m) (Fin n)) O) :
    ∑ v : {v : Fin m ⊕ Fin n // v ≠ sink hm},
      indeg (completeBipartiteGraph (Fin m) (Fin n)) O v.1 ≤ m * n := by
  rw [← sum_indeg_eq m n O hO]
  have h := Fintype.sum_subtype_add_sum_subtype
    (fun v : Fin m ⊕ Fin n => v ≠ sink hm)
    (fun v => indeg (completeBipartiteGraph (Fin m) (Fin n)) O v)
  omega

private lemma sto_sum_ge {m n : ℕ} (hm : 2 ≤ m)
    {c : Stable (completeBipartiteGraph (Fin m) (Fin n)) (sink hm)}
    (hc : c ∈ Sto (completeBipartiteGraph (Fin m) (Fin n)) (sink hm)) :
    (m - 1) * n ≤ ∑ v, (c v).val := by
  simp only [Sto, mem_filter, mem_univ, true_and] at hc
  rcases hc with ⟨O, hO, hdeg⟩
  have hsum : ∑ v : {v : Fin m ⊕ Fin n // v ≠ sink hm},
      (completeBipartiteGraph (Fin m) (Fin n)).degree v.1 ≤
      ∑ v, (indeg (completeBipartiteGraph (Fin m) (Fin n)) O v.1 + (c v).val) :=
    Finset.sum_le_sum fun v _ => hdeg v
  rw [sum_degree_nonSink m n hm, Finset.sum_add_distrib] at hsum
  have hind := sum_indeg_nonSink_le m n hm O hO
  have hnm : n * m = m * n := Nat.mul_comm n m
  omega

private def rev {m n : ℕ} (hm : 2 ≤ m)
    (c : Stable (completeBipartiteGraph (Fin m) (Fin n)) (sink hm)) :
    Stable (completeBipartiteGraph (Fin m) (Fin n)) (sink hm) :=
  fun v => Fin.rev (c v)

private lemma rev_involutive {m n : ℕ} (hm : 2 ≤ m) :
    Function.Involutive (rev (m := m) (n := n) hm) := by
  intro c
  funext v
  exact Fin.rev_rev (c v)

private lemma sum_add_sum_rev {m n : ℕ} (hm : 2 ≤ m)
    (c : Stable (completeBipartiteGraph (Fin m) (Fin n)) (sink hm)) :
    (∑ v, (c v).val) + (∑ v, (rev hm c v).val) = (m - 1) * (n - 1) + n * (m - 1) := by
  rw [← Finset.sum_add_distrib, ← sum_degree_sub_one_nonSink m n hm]
  apply Finset.sum_congr rfl
  intro v _
  simp only [rev, Fin.val_rev]
  have hlt := (c v).isLt
  omega

private lemma sto_disjoint_image_rev {m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) :
    Disjoint (Sto (completeBipartiteGraph (Fin m) (Fin n)) (sink hm))
      ((Sto (completeBipartiteGraph (Fin m) (Fin n)) (sink hm)).image (rev hm)) := by
  rw [Finset.disjoint_left]
  intro c hc hrev
  rw [Finset.mem_image] at hrev
  rcases hrev with ⟨c', hc', rfl⟩
  have h1 := sto_sum_ge hm hc'
  have h2 := sto_sum_ge hm hc
  have hsum := sum_add_sum_rev hm c'
  have hmul : (m - 1) * (n - 1) + (m - 1) = (m - 1) * n := by
    cases n with
    | zero => omega
    | succ k => simp [Nat.mul_succ]
  have hnm : n * (m - 1) = (m - 1) * n := Nat.mul_comm n (m - 1)
  omega

private lemma two_mul_card_sto_eq_union {m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) :
    2 * (Sto (completeBipartiteGraph (Fin m) (Fin n)) (sink hm)).card =
      (Sto (completeBipartiteGraph (Fin m) (Fin n)) (sink hm) ∪
        (Sto (completeBipartiteGraph (Fin m) (Fin n)) (sink hm)).image (rev hm)).card := by
  rw [Finset.card_union_of_disjoint (sto_disjoint_image_rev hm hn),
    Finset.card_image_of_injective _ (rev_involutive hm).injective]
  omega

private lemma strict_lt_of_ge_three {m n : ℕ} (hm : 3 ≤ m) (hn : 1 ≤ n) :
    2 * (Sto (completeBipartiteGraph (Fin m) (Fin n)) (sink (by omega : 2 ≤ m))).card <
      n ^ (m - 1) * m ^ n := by
  have hm2 : 2 ≤ m := by omega
  rw [two_mul_card_sto_eq_union hm2 hn, ← card_stable m n hm2, ← Finset.card_univ]
  let c₀ : Stable (completeBipartiteGraph (Fin m) (Fin n)) (sink hm2) := fun v =>
    match v with
    | ⟨Sum.inl i, _⟩ => ⟨0, by rw [degree_inl]; omega⟩
    | ⟨Sum.inr j, _⟩ =>
      if j.val = 0 then ⟨m - 2, by rw [degree_inr]; omega⟩
      else ⟨m - 1, by rw [degree_inr]; omega⟩
  have hsum0 : (∑ v, (c₀ v).val) + 1 = (m - 1) * n := by
    have heq : ∑ v, (c₀ v).val =
        ∑ j : Fin n, if j.val = 0 then m - 2 else m - 1 := by
      rw [Fintype.sum_equiv (nonSinkEquiv m n hm2) _ (fun x =>
        match x with
        | Sum.inl _ => 0
        | Sum.inr j => if j.val = 0 then m - 2 else m - 1)]
      · rw [Fintype.sum_sum_type]
        simp
      · rintro ⟨i | j, h⟩
        · rfl
        · dsimp [c₀, nonSinkEquiv]
          split_ifs <;> rfl
    have h1 : (∑ j : Fin n, if j.val = 0 then 1 else 0) = 1 := by
      rw [Finset.sum_boole]
      have hfilt : (univ.filter fun j : Fin n => j.val = 0) = {⟨0, by omega⟩} := by
        ext j
        simp [Fin.ext_iff]
      simp [hfilt]
    have hadd : (∑ j : Fin n, if j.val = 0 then m - 2 else m - 1) +
        (∑ j : Fin n, if j.val = 0 then 1 else 0) = (m - 1) * n := by
      rw [← Finset.sum_add_distrib]
      have hterm : ∀ j : Fin n,
          (if j.val = 0 then m - 2 else m - 1) + (if j.val = 0 then 1 else 0) = m - 1 := by
        intro j
        split_ifs <;> omega
      simp_rw [hterm]
      simp [Nat.mul_comm]
    omega
  have hc0 : c₀ ∉ Sto (completeBipartiteGraph (Fin m) (Fin n)) (sink hm2) := by
    intro hmem
    have hge := sto_sum_ge hm2 hmem
    omega
  have hrevc0 : rev hm2 c₀ ∉ Sto (completeBipartiteGraph (Fin m) (Fin n)) (sink hm2) := by
    intro hmem
    have hge := sto_sum_ge hm2 hmem
    have htot := sum_add_sum_rev hm2 c₀
    have hmul : (m - 1) * (n - 1) + (m - 1) = (m - 1) * n := by
      cases n with
      | zero => omega
      | succ k => simp [Nat.mul_succ]
    have hnm : n * (m - 1) = (m - 1) * n := Nat.mul_comm n (m - 1)
    omega
  apply Finset.card_lt_card
  rw [Finset.ssubset_univ_iff]
  intro huniv
  have hmem : c₀ ∈ Sto (completeBipartiteGraph (Fin m) (Fin n)) (sink hm2) ∪
      (Sto (completeBipartiteGraph (Fin m) (Fin n)) (sink hm2)).image (rev hm2) := by
    rw [huniv]
    exact Finset.mem_univ c₀
  rcases Finset.mem_union.mp hmem with h | h
  · exact hc0 h
  · rcases Finset.mem_image.mp h with ⟨c', hc', hcc'⟩
    have : rev hm2 c₀ = c' := by rw [← hcc', rev_involutive hm2]
    rw [← this] at hc'
    exact hrevc0 hc'

private lemma mem_sto_of_m_eq_two {n : ℕ}
    {c : Stable (completeBipartiteGraph (Fin 2) (Fin n)) (sink (le_refl 2))}
    (hsum : n ≤ ∑ v, (c v).val) :
    c ∈ Sto (completeBipartiteGraph (Fin 2) (Fin n)) (sink (le_refl 2)) := by
  simp only [Sto, mem_filter, mem_univ, true_and]
  let R : Fin n → {v : Fin 2 ⊕ Fin n // v ≠ sink (le_refl 2)} :=
    fun j => ⟨Sum.inr j, Sum.inr_ne_inl⟩
  let L1 : {v : Fin 2 ⊕ Fin n // v ≠ sink (le_refl 2)} :=
    ⟨Sum.inl ⟨1, by decide⟩, by simp [sink]⟩
  let O : (Fin 2 ⊕ Fin n) → (Fin 2 ⊕ Fin n) → Bool := fun u v =>
    match u, v with
    | Sum.inl i, Sum.inr j => if i.val = 0 then true else decide ((c (R j)).val = 0)
    | Sum.inr j, Sum.inl i => if i.val = 0 then false else decide ((c (R j)).val ≠ 0)
    | _, _ => false
  refine ⟨O, ?_, ?_⟩
  · intro u v hadj
    rcases u with i | j <;> rcases v with i' | j'
    · simp [completeBipartiteGraph] at hadj
    · dsimp [O]
      split_ifs <;> simp
    · dsimp [O]
      split_ifs <;> simp
    · simp [completeBipartiteGraph] at hadj
  · intro v
    rcases v with ⟨i | j, hv⟩
    · have hi : i = ⟨1, by decide⟩ := by
        fin_cases i
        · exact absurd rfl hv
        · rfl
      subst hi
      have hcard : indeg (completeBipartiteGraph (Fin 2) (Fin n)) O (Sum.inl ⟨1, by decide⟩) =
          ∑ j : Fin n, (c (R j)).val := by
        rw [indeg_inl, Finset.card_filter]
        apply Finset.sum_congr rfl
        intro j _
        have hlt : (c (R j)).val < 2 := (c (R j)).isLt.trans_eq (degree_inr 2 n j)
        dsimp [O]
        simp only [decide_eq_true_eq]
        split_ifs <;> omega
      have hsplit : ∑ v, (c v).val = (c L1).val + ∑ j : Fin n, (c (R j)).val := by
        rw [Fintype.sum_equiv (nonSinkEquiv 2 n (le_refl 2)) _ (fun x =>
          match x with
          | Sum.inl i => (c ⟨Sum.inl i.1, fun h => i.2 (Sum.inl.inj h)⟩).val
          | Sum.inr j => (c (R j)).val)]
        · rw [Fintype.sum_sum_type]
          congr 1
        · rintro ⟨i | j, h⟩ <;> rfl
      have hdeg : (completeBipartiteGraph (Fin 2) (Fin n)).degree (Sum.inl ⟨1, by decide⟩) = n :=
        degree_inl 2 n ⟨1, by decide⟩
      have hcL1 : (c ⟨Sum.inl ⟨1, by decide⟩, hv⟩).val = (c L1).val := rfl
      change (completeBipartiteGraph (Fin 2) (Fin n)).degree (Sum.inl ⟨1, by decide⟩) ≤
        indeg (completeBipartiteGraph (Fin 2) (Fin n)) O (Sum.inl ⟨1, by decide⟩) +
          (c ⟨Sum.inl ⟨1, by decide⟩, hv⟩).val
      omega
    · have hind : indeg (completeBipartiteGraph (Fin 2) (Fin n)) O (Sum.inr j) =
          1 + if (c (R j)).val = 0 then 1 else 0 := by
        rw [indeg_inr, Finset.card_filter, Fin.sum_univ_two]
        dsimp [O]
        simp
      have hdeg : (completeBipartiteGraph (Fin 2) (Fin n)).degree (Sum.inr j) = 2 :=
        degree_inr 2 n j
      have hcR : (c ⟨Sum.inr j, hv⟩).val = (c (R j)).val := rfl
      change (completeBipartiteGraph (Fin 2) (Fin n)).degree (Sum.inr j) ≤
        indeg (completeBipartiteGraph (Fin 2) (Fin n)) O (Sum.inr j) + (c ⟨Sum.inr j, hv⟩).val
      split_ifs at hind <;> omega

private lemma eq_of_m_eq_two {n : ℕ} (hn : 1 ≤ n) :
    2 * (Sto (completeBipartiteGraph (Fin 2) (Fin n)) (sink (le_refl 2))).card =
      n ^ (2 - 1) * 2 ^ n := by
  have hm2 : 2 ≤ 2 := le_refl 2
  rw [two_mul_card_sto_eq_union hm2 hn, ← card_stable 2 n hm2, ← Finset.card_univ]
  congr 1
  ext c
  simp only [mem_union, mem_image, mem_univ, iff_true]
  have htot := sum_add_sum_rev hm2 c
  by_cases h : n ≤ ∑ v, (c v).val
  · exact Or.inl (mem_sto_of_m_eq_two h)
  · right
    refine ⟨rev hm2 c, mem_sto_of_m_eq_two ?_, rev_involutive hm2 c⟩
    omega

end OMA.S_arxiv_2411_02667

theorem OMA.solution : type_of% @OMA.S_arxiv_2411_02667.main := by
  intro m n hm hn
  refine ⟨?_, ?_⟩
  · rw [OMA.S_arxiv_2411_02667.two_mul_card_sto_eq_union hm hn,
      ← OMA.S_arxiv_2411_02667.card_stable m n hm]
    exact Finset.card_le_univ _
  · constructor
    · intro heq
      by_contra hne
      have hm3 : 3 ≤ m := by omega
      have hlt := OMA.S_arxiv_2411_02667.strict_lt_of_ge_three hm3 hn
      exact absurd heq (ne_of_lt hlt)
    · rintro rfl
      exact OMA.S_arxiv_2411_02667.eq_of_m_eq_two hn
