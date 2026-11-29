import OMAReductions.R_Erdos544_erdos_544_parts_ii_R1

-- Credit: @Oceanswave
/-! Erdős–Szekeres finiteness, monotonicity `R(3, k) ≤ R(3, k + 1)`, and `=o[atTop]` bridge
(`Erdos544.erdos_544.parts.ii.R1.H1`). -/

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
          exact (Finset.mem_filter.mp u.2).2.1 huv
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

private lemma ramsey_three_mono (k : ℕ) : classicalRamsey 3 k ≤ classicalRamsey 3 (k + 1) := by
  unfold classicalRamsey graphRamsey
  refine Nat.sInf_le ?_
  have hmem := Nat.sInf_mem (ramsey_set_nonempty (k + 1))
  intro C
  rcases hmem C with h3 | hk1
  · exact Or.inl h3
  · obtain ⟨S, hScard, hind⟩ := (isContained_compl_Kk_iff C).mp hk1
    obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq (show k ≤ S.card by omega)
    exact Or.inr ((isContained_compl_Kk_iff C).mpr ⟨T, hTcard, fun u hu v hv => hind u (hTS hu) v (hTS hv)⟩)

theorem OMA.solution : OMA.R_Erdos544_erdos_544_parts_ii_R1.H1 := by
  intro h2
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / c)
  have hm_pos : 1 ≤ m := by
    have h1 : (0 : ℝ) < 1 / c := by positivity
    have h2' : (0 : ℝ) < (m : ℝ) := h1.trans hm
    have : 0 < m := by exact_mod_cast h2'
    omega
  obtain ⟨K, hK⟩ := h2 m hm_pos
  rw [eventually_atTop]
  refine ⟨K, fun k hk => ?_⟩
  have hmem_k := Nat.sInf_mem (ramsey_set_nonempty k)
  have hfor_rk : ∀ G : SimpleGraph (Fin (classicalRamsey 3 k)),
      (∀ u v w : Fin (classicalRamsey 3 k), ¬ (G.Adj u v ∧ G.Adj v w ∧ G.Adj u w)) →
      ∃ S : Finset (Fin (classicalRamsey 3 k)), S.card = k ∧ ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v := by
    intro G hGtf
    rcases hmem_k G with h3 | hk'
    · obtain ⟨u, v, w, h1, h2', h3'⟩ := (isContained_K3_iff G).mp h3
      exact (hGtf u v w ⟨h1, h2', h3'⟩).elim
    · exact (isContained_compl_Kk_iff G).mp hk'
  have hfor_next := hK k hk (classicalRamsey 3 k) hfor_rk
  have hrk1_le : classicalRamsey 3 (k + 1) ≤ classicalRamsey 3 k + k / m := by
    unfold classicalRamsey graphRamsey
    refine Nat.sInf_le fun H => ?_
    by_cases h3 : (completeGraph (Fin 3)).IsContained H
    · exact Or.inl h3
    · refine Or.inr ((isContained_compl_Kk_iff H).mpr (hfor_next H ?_))
      intro u v w h
      exact h3 ((isContained_K3_iff H).mpr ⟨u, v, w, h.1, h.2.1, h.2.2⟩)
  have hmono : classicalRamsey 3 k ≤ classicalRamsey 3 (k + 1) := ramsey_three_mono k
  have hnonneg : (0 : ℝ) ≤ (classicalRamsey 3 (k + 1) : ℝ) - (classicalRamsey 3 k : ℝ) := by
    have h : (classicalRamsey 3 k : ℝ) ≤ (classicalRamsey 3 (k + 1) : ℝ) := by exact_mod_cast hmono
    linarith
  rw [Real.norm_eq_abs, abs_of_nonneg hnonneg, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg k)]
  have hdiv_le : ((k / m : ℕ) : ℝ) ≤ (k : ℝ) / (m : ℝ) := by
    have hm_r : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    rw [le_div_iff₀ hm_r]
    exact_mod_cast Nat.div_mul_le_self k m
  have hle_div : (classicalRamsey 3 (k + 1) : ℝ) - (classicalRamsey 3 k : ℝ) ≤ (k : ℝ) / (m : ℝ) := by
    have h1 : (classicalRamsey 3 (k + 1) : ℝ) ≤ (classicalRamsey 3 k : ℝ) + ((k / m : ℕ) : ℝ) := by
      exact_mod_cast hrk1_le
    linarith
  have hm_inv : 1 / (m : ℝ) ≤ c := by
    have hm_r : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    rw [div_le_iff₀ hm_r]
    have h1 := (div_lt_iff₀ hc).mp hm
    linarith
  calc
    (classicalRamsey 3 (k + 1) : ℝ) - (classicalRamsey 3 k : ℝ) ≤ (k : ℝ) / (m : ℝ) := hle_div
    _ = (1 / (m : ℝ)) * (k : ℝ) := by ring
    _ ≤ c * (k : ℝ) := mul_le_mul_of_nonneg_right hm_inv (Nat.cast_nonneg k)
