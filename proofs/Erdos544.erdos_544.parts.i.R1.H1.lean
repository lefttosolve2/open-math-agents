import OMAReductions.R_Erdos544_erdos_544_parts_i_R1

-- Credit: @Oceanswave
/-! Erdős–Szekeres finiteness `R(3, k) ≤ k * (k + 1) / 2`, `IsContained` unpacking, and
`Tendsto` bridge (`Erdos544.erdos_544.parts.i.R1.H1`). -/

open Filter SimpleGraph
open scoped Classical

private lemma erdos_szekeres_three :
    ∀ k : ℕ, ∀ {α : Type} [Fintype α] (C : SimpleGraph α),
      k * (k + 1) / 2 ≤ Fintype.card α →
      (∃ u v w : α, C.Adj u v ∧ C.Adj v w ∧ C.Adj u w) ∨
      (∃ S : Finset α, S.card = k ∧ ∀ u ∈ S, ∀ v ∈ S, ¬ C.Adj u v) := by
  intro k
  induction k with
  | zero =>
    intro α _ C _
    exact Or.inr ⟨∅, Finset.card_empty, by simp⟩
  | succ k ih =>
    intro α _ C hcard
    have htri : (k + 1) * (k + 1 + 1) / 2 = k * (k + 1) / 2 + (k + 1) := by
      have h1 : (k + 1) * (k + 1 + 1) = k * (k + 1) + 2 * (k + 1) := by ring
      rw [h1, Nat.add_mul_div_left _ _ (by omega : 0 < 2)]
    have hpos : 0 < Fintype.card α := by omega
    obtain ⟨v⟩ := Fintype.card_pos_iff.mp hpos
    let N : Finset α := Finset.univ.filter fun u => C.Adj v u
    let M : Finset α := Finset.univ.filter fun u => u ≠ v ∧ ¬ C.Adj v u
    have hpart : N.card + M.card + 1 = Fintype.card α := by
      have hdisj1 : Disjoint N M := by
        rw [Finset.disjoint_left]
        intro u huN huM
        exact (Finset.mem_filter.mp huM).2.2 (Finset.mem_filter.mp huN).2
      have hv_not : v ∉ N ∪ M := by
        simp [N, M]
      have hunion : insert v (N ∪ M) = Finset.univ := by
        ext u
        simp only [Finset.mem_insert, Finset.mem_union, N, M, Finset.mem_filter,
          Finset.mem_univ, true_and, iff_true]
        by_cases huv : u = v
        · exact Or.inl huv
        · by_cases hadj : C.Adj v u
          · exact Or.inr (Or.inl hadj)
          · exact Or.inr (Or.inr ⟨huv, hadj⟩)
      have hcard_eq : (insert v (N ∪ M)).card = Fintype.card α := by
        rw [hunion, Finset.card_univ]
      rw [Finset.card_insert_of_notMem hv_not, Finset.card_union_of_disjoint hdisj1] at hcard_eq
      omega
    by_cases hN : k + 1 ≤ N.card
    · by_cases hedge : ∃ x ∈ N, ∃ y ∈ N, C.Adj x y
      · obtain ⟨x, hx, y, hy, hxy⟩ := hedge
        exact Or.inl ⟨v, x, y, (Finset.mem_filter.mp hx).2, hxy, (Finset.mem_filter.mp hy).2⟩
      · push Not at hedge
        obtain ⟨S, hSN, hScard⟩ := Finset.exists_subset_card_eq hN
        exact Or.inr ⟨S, hScard, fun x hx y hy => hedge x (hSN hx) y (hSN hy)⟩
    · have hM : k * (k + 1) / 2 ≤ Fintype.card {u : α // u ∈ M} := by
        rw [Fintype.card_coe]
        omega
      rcases ih (C.induce (M : Set α)) hM with ⟨u, x, y, hux, hxy, huy⟩ | ⟨T, hTcard, hTind⟩
      · exact Or.inl ⟨u.1, x.1, y.1, hux, hxy, huy⟩
      · let S : Finset α := insert v (T.image Subtype.val)
        have hv_not : v ∉ T.image Subtype.val := by
          simp only [Finset.mem_image, not_exists, not_and]
          intro u _ huv
          have huM := (Finset.mem_filter.mp u.2).2.1
          exact huM huv
        have hScard : S.card = k + 1 := by
          rw [Finset.card_insert_of_notMem hv_not,
            Finset.card_image_of_injective _ Subtype.val_injective, hTcard]
        refine Or.inr ⟨S, hScard, fun x hx y hy => ?_⟩
        simp only [S, Finset.mem_insert, Finset.mem_image] at hx hy
        rcases hx with rfl | ⟨u, huT, rfl⟩ <;> rcases hy with rfl | ⟨w, hwT, rfl⟩
        · exact C.loopless.irrefl _
        · exact (Finset.mem_filter.mp w.2).2.2
        · intro h; exact (Finset.mem_filter.mp u.2).2.2 h.symm
        · exact hTind u huT w hwT

private lemma isContained_K3_iff {n : ℕ} (C : SimpleGraph (Fin n)) :
    (completeGraph (Fin 3)).IsContained C ↔
    ∃ u v w : Fin n, C.Adj u v ∧ C.Adj v w ∧ C.Adj u w := by
  constructor
  · rintro ⟨f⟩
    refine ⟨f.toHom 0, f.toHom 1, f.toHom 2, ?_, ?_, ?_⟩
    · exact f.toHom.map_rel (by decide : (completeGraph (Fin 3)).Adj 0 1)
    · exact f.toHom.map_rel (by decide : (completeGraph (Fin 3)).Adj 1 2)
    · exact f.toHom.map_rel (by decide : (completeGraph (Fin 3)).Adj 0 2)
  · rintro ⟨u, v, w, huv, hvw, huw⟩
    let fn : Fin 3 → Fin n := ![u, v, w]
    have hmap : ∀ {a b : Fin 3}, a ≠ b → C.Adj (fn a) (fn b) := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> dsimp [fn] at *
      all_goals try contradiction
      all_goals try exact huv
      all_goals try exact huv.symm
      all_goals try exact hvw
      all_goals try exact hvw.symm
      all_goals try exact huw
      all_goals try exact huw.symm
    have hinj : Function.Injective fn := by
      intro a b heq
      by_contra hne
      exact C.ne_of_adj (hmap hne) heq
    exact ⟨Copy.mk ⟨fn, fun h => hmap h⟩ hinj⟩

private lemma isContained_compl_Kk_iff {n k : ℕ} (C : SimpleGraph (Fin n)) :
    (completeGraph (Fin k)).IsContained Cᶜ ↔
    ∃ S : Finset (Fin n), S.card = k ∧ ∀ u ∈ S, ∀ v ∈ S, ¬ C.Adj u v := by
  constructor
  · rintro ⟨f⟩
    refine ⟨Finset.univ.image f.toHom, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ f.injective', Finset.card_univ, Fintype.card_fin]
    · intro u hu v hv
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hv
      by_cases hab : a = b
      · subst hab; exact C.loopless.irrefl _
      · exact (f.toHom.map_rel (show (completeGraph (Fin k)).Adj a b from hab)).2
  · rintro ⟨S, hScard, hind⟩
    have e : Fin k ≃ {x : Fin n // x ∈ S} :=
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hScard])).symm
    let fn : Fin k → Fin n := fun i => (e i).1
    have hinj : Function.Injective fn := Subtype.val_injective.comp e.injective
    refine ⟨Copy.mk ⟨fn, ?_⟩ hinj⟩
    intro a b hab
    exact ⟨fun h => hab (hinj h), hind _ (e a).2 _ (e b).2⟩

private lemma ramsey_set_nonempty (k : ℕ) :
    { n : ℕ | ∀ C : SimpleGraph (Fin n),
      (completeGraph (Fin 3)).IsContained C ∨ (completeGraph (Fin k)).IsContained Cᶜ }.Nonempty := by
  refine ⟨k * (k + 1) / 2, fun C => ?_⟩
  rcases erdos_szekeres_three k C (by rw [Fintype.card_fin]) with htri | hind
  · exact Or.inl ((isContained_K3_iff C).mpr htri)
  · exact Or.inr ((isContained_compl_Kk_iff C).mpr hind)

private lemma ramsey_three_pos {k : ℕ} (hk : 1 ≤ k) : 1 ≤ classicalRamsey 3 k := by
  unfold classicalRamsey graphRamsey
  have hmem := Nat.sInf_mem (ramsey_set_nonempty k)
  by_contra h0
  have hzero : sInf { n : ℕ | ∀ C : SimpleGraph (Fin n),
      (completeGraph (Fin 3)).IsContained C ∨ (completeGraph (Fin k)).IsContained Cᶜ } = 0 := by omega
  rw [hzero] at hmem
  rcases hmem (⊥ : SimpleGraph (Fin 0)) with h3 | hk'
  · obtain ⟨u, _, _, _⟩ := (isContained_K3_iff _).mp h3
    exact Fin.elim0 u
  · obtain ⟨S, hScard, _⟩ := (isContained_compl_Kk_iff _).mp hk'
    have hle : S.card ≤ 0 := by
      calc S.card ≤ (Finset.univ : Finset (Fin 0)).card := Finset.card_le_univ S
      _ = 0 := by simp
    omega

private lemma isContained_pullback_fin {m n : ℕ} (hmn : m ≤ n) (C : SimpleGraph (Fin n)) :
    let ι : Fin m ↪ Fin n := Fin.castLEEmb hmn
    let C' : SimpleGraph (Fin m) := C.comap ι
    ((completeGraph (Fin 3)).IsContained C' → (completeGraph (Fin 3)).IsContained C) ∧
    ((completeGraph (Fin k)).IsContained C'ᶜ → (completeGraph (Fin k)).IsContained Cᶜ) := by
  intro ι C'
  constructor
  · intro h
    obtain ⟨u, v, w, h1, h2, h3⟩ := (isContained_K3_iff C').mp h
    exact (isContained_K3_iff C).mpr ⟨ι u, ι v, ι w, h1, h2, h3⟩
  · intro h
    obtain ⟨S, hScard, hind⟩ := (isContained_compl_Kk_iff C').mp h
    refine (isContained_compl_Kk_iff C).mpr ⟨S.map ι, by rw [Finset.card_map, hScard], ?_⟩
    intro u hu v hv
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hu
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hv
    exact hind a ha b hb

theorem OMA.solution : OMA.R_Erdos544_erdos_544_parts_i_R1.H1 := by
  intro h2
  rw [tendsto_atTop_atTop]
  intro B
  obtain ⟨M, hM⟩ := exists_nat_gt B
  obtain ⟨K, hK⟩ := h2 M
  refine ⟨max K 1, fun k hk => ?_⟩
  have hkK : K ≤ k := (le_max_left K 1).trans hk
  have hk1 : 1 ≤ k := (le_max_right K 1).trans hk
  have hrk_pos : 1 ≤ classicalRamsey 3 k := ramsey_three_pos hk1
  let n := classicalRamsey 3 k - 1
  have hn_lt : n < classicalRamsey 3 k := by omega
  have hnot_mem : ¬ (∀ C : SimpleGraph (Fin n),
      (completeGraph (Fin 3)).IsContained C ∨ (completeGraph (Fin k)).IsContained Cᶜ) := by
    intro h
    have hle : classicalRamsey 3 k ≤ n := Nat.sInf_le h
    omega
  push Not at hnot_mem
  obtain ⟨G, hG3, hGk⟩ := hnot_mem
  have hG_tf : ∀ u v w : Fin n, ¬ (G.Adj u v ∧ G.Adj v w ∧ G.Adj u w) := by
    intro u v w h
    have hc : (completeGraph (Fin 3)).IsContained G := (isContained_K3_iff G).mpr ⟨u, v, w, h.1, h.2.1, h.2.2⟩
    exact hc.elim hG3.false
  have hG_noind : ∀ S : Finset (Fin n), S.card = k → ∃ u ∈ S, ∃ v ∈ S, G.Adj u v := by
    intro S hScard
    by_contra hno
    push Not at hno
    have hc : (completeGraph (Fin k)).IsContained Gᶜ := (isContained_compl_Kk_iff G).mpr ⟨S, hScard, hno⟩
    exact hc.elim hGk.false
  obtain ⟨H, hH_tf, hH_noind⟩ := hK k hkK n ⟨G, hG_tf, hG_noind⟩
  have hH_not : ¬ ((completeGraph (Fin 3)).IsContained H ∨ (completeGraph (Fin (k + 1))).IsContained Hᶜ) := by
    rintro (h3 | hk1')
    · obtain ⟨u, v, w, h1, h2', h3'⟩ := (isContained_K3_iff H).mp h3
      exact hH_tf u v w ⟨h1, h2', h3'⟩
    · obtain ⟨S, hScard, hind⟩ := (isContained_compl_Kk_iff H).mp hk1'
      obtain ⟨u, hu, v, hv, hadj⟩ := hH_noind S hScard
      exact hind u hu v hv hadj
  have hlt_rk1 : n + M < classicalRamsey 3 (k + 1) := by
    by_contra hle
    have hle' : classicalRamsey 3 (k + 1) ≤ n + M := by omega
    have hmem := Nat.sInf_mem (ramsey_set_nonempty (k + 1))
    let ι : Fin (classicalRamsey 3 (k + 1)) ↪ Fin (n + M) := Fin.castLEEmb hle'
    rcases hmem (H.comap ι) with h3 | hk1'
    · exact hH_not (Or.inl ((isContained_pullback_fin (k := k + 1) hle' H).1 h3))
    · exact hH_not (Or.inr ((isContained_pullback_fin (k := k + 1) hle' H).2 hk1'))
  have hdiff : M + classicalRamsey 3 k ≤ classicalRamsey 3 (k + 1) := by omega
  have hdiff_r : (M : ℝ) + (classicalRamsey 3 k : ℝ) ≤ (classicalRamsey 3 (k + 1) : ℝ) := by
    exact_mod_cast hdiff
  linarith
