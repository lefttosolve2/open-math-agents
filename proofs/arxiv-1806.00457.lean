import OMAStatements.S_arxiv_1806_00457

open OMA.S_arxiv_1806_00457

private lemma preservesCut {n i : ℕ} (f : Fin n ↪o Fin (n + 1))
    (hf : ∀ j : Fin n, j.val < i → (f j).val = j.val) (j : Fin n) :
    i ≤ (f j).val ↔ i ≤ j.val := by
  constructor
  · intro h
    by_contra! h'
    rw [hf j h'] at h
    omega
  · intro h
    by_cases hi : i = 0
    · simp [hi]
    have hj : i - 1 < n := by omega
    let a : Fin n := ⟨i - 1, hj⟩
    have hlt : a < j := by change i - 1 < j.val; omega
    have hm : (f a).val < (f j).val := f.strictMono hlt
    rw [hf a (by change i - 1 < i; omega)] at hm
    change i - 1 < (f j).val at hm
    omega

private lemma rowWeightRename {c n i : ℕ} (k : Fin c) (f : Fin n ↪o Fin (n + 1))
    (hf : ∀ j : Fin n, j.val < i → (f j).val = j.val) (u : Exponents c n) :
    rowWeight i k (rename f u) = rowWeight i k u := by
  unfold rowWeight rename
  rw [Finsupp.support_embDomain, Finset.sup_map]
  apply congrArg (fun g => u.support.sup g)
  funext e
  let b := (Function.Embedding.refl (Fin c)).prodMap f.toEmbedding
  change (if e.1 = k ∧ i ≤ (f e.2).val then u.embDomain b (b e) else 0) = _
  rw [Finsupp.embDomain_apply_self]
  simp only [preservesCut f hf]

private lemma weightMono {c n i : ℕ} {u v : Exponents c n} (h : u ≤ v) :
    weight i u ≤ weight i v := by
  refine Finset.sup_le fun k hk => Finset.le_sup_of_le hk ?_
  unfold rowWeight
  refine Finset.sup_le fun e he => ?_
  by_cases hcut : e.1 = k ∧ i ≤ e.2.val
  · have huv : u e ≤ v e := h e
    have hv : e ∈ v.support := Finsupp.mem_support_iff.mpr (by
      have hu := Finsupp.mem_support_iff.mp he
      omega)
    simpa only [if_pos hcut] using
      (Finset.le_sup_of_le hv (f := fun e => if e.1 = k ∧ i ≤ e.2.val then v e else 0)
        (by simpa only [if_pos hcut] using huv))
  · simp [hcut]

theorem OMA.solution : type_of% @OMA.S_arxiv_1806_00457.main := by
  classical
  intro c n i G H _ minG minH step
  have origin : ∀ v ∈ H, ∃ u ∈ G, ∃ f : Fin n ↪o Fin (n + 1),
      (∀ j : Fin n, j.val < i → (f j).val = j.val) ∧ rename f u = v := by
    intro v hv
    obtain ⟨u, hu, f, hf, hle⟩ := (step v).mp ⟨v, hv, le_rfl⟩
    obtain ⟨w, hw, hwle⟩ := (step (rename f u)).mpr ⟨u, hu, f, hf, le_rfl⟩
    have he := minH w hw v hv (hwle.trans hle)
    exact ⟨u, hu, f, hf, le_antisymm hle (he ▸ hwle)⟩
  have allWeight : ∀ (u : Exponents c n) (f : Fin n ↪o Fin (n + 1)),
      (∀ j : Fin n, j.val < i → (f j).val = j.val) →
      weight i (rename f u) = weight i u := by
    intro u f hf
    simp only [weight, rowWeightRename _ f hf]
  have positiveRename : ∀ (u : Exponents c n) (f : Fin n ↪o Fin (n + 1)),
      (∀ j : Fin n, j.val < i → (f j).val = j.val) →
      ((rename f u ≠ 0 ∧ (∀ e ∈ (rename f u).support, i ≤ e.2.val)) ↔
        (u ≠ 0 ∧ (∀ e ∈ u.support, i ≤ e.2.val))) := by
    intro u f hf
    unfold rename
    simp only [ne_eq, Finsupp.embDomain_eq_zero, Finsupp.support_embDomain, Finset.forall_mem_map]
    refine and_congr Iff.rfl ?_
    apply forall_congr'
    intro e
    exact forall_congr' fun _ => preservesCut f hf e.2
  have hit : ∀ u ∈ G, u ≠ 0 → (∀ e ∈ u.support, i ≤ e.2.val) →
      ∃ v ∈ H, (v ≠ 0 ∧ ∀ e ∈ v.support, i ≤ e.2.val) ∧ weight i v ≤ weight i u := by
    intro u hu hu0 hupos
    let f : Fin n ↪o Fin (n + 1) := Fin.castSuccOrderEmb
    have hf : ∀ j : Fin n, j.val < i → (f j).val = j.val := fun _ _ => rfl
    obtain ⟨v, hv, hle⟩ := (step (rename f u)).mpr ⟨u, hu, f, hf, le_rfl⟩
    have hv0 : v ≠ 0 := by
      intro he0
      obtain ⟨w, hw, g, _, he⟩ := origin v hv
      have hw0 : w = 0 := Finsupp.embDomain_eq_zero.mp (he.trans he0)
      have hwu : w ≤ u := by rw [hw0]; exact bot_le
      exact hu0 ((minG w hw u hu hwu).symm.trans hw0)
    have hvpos : ∀ e ∈ v.support, i ≤ e.2.val := by
      intro e he
      apply ((positiveRename u f hf).mpr ⟨hu0, hupos⟩).2 e
      apply Finsupp.mem_support_iff.mpr
      have hve := Finsupp.mem_support_iff.mp he
      have hl := hle e
      omega
    have hm := weightMono (i := i) hle
    rw [allWeight u f hf] at hm
    exact ⟨v, hv, ⟨hv0, hvpos⟩, hm⟩
  constructor
  · intro k
    refine Finset.sup_le fun v hv => ?_
    obtain ⟨u, hu, f, hf, rfl⟩ := origin v hv
    rw [rowWeightRename k f hf]
    exact Finset.le_sup hu
  · unfold omegaWeight
    dsimp only
    split
    · next hH =>
      split
      · next hG =>
        refine Finset.le_inf' hG _ fun u hu => ?_
        obtain ⟨huG, hu0, hupos⟩ := Finset.mem_filter.mp hu
        obtain ⟨v, hv, hvpos, hm⟩ := hit u huG hu0 hupos
        exact (Finset.inf'_le _ (Finset.mem_filter.mpr ⟨hv, hvpos⟩)).trans hm
      · next _ =>
        obtain ⟨v, hv⟩ := hH
        obtain ⟨u, hu, f, hf, he⟩ := origin v (Finset.mem_filter.mp hv).1
        refine (Finset.inf'_le _ hv).trans ?_
        rw [← he, allWeight u f hf]
        exact Finset.le_sup hu
    · next hH =>
      split
      · next hG =>
        obtain ⟨u, hu⟩ := hG
        obtain ⟨huG, hu0, hupos⟩ := Finset.mem_filter.mp hu
        obtain ⟨v, hv, hvpos, _⟩ := hit u huG hu0 hupos
        exact (hH ⟨v, Finset.mem_filter.mpr ⟨hv, hvpos⟩⟩).elim
      · next _ =>
        refine Finset.sup_le fun v hv => ?_
        obtain ⟨u, hu, f, hf, rfl⟩ := origin v hv
        rw [allWeight u f hf]
        exact Finset.le_sup hu
