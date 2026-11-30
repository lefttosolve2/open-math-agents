import OMAReductions.R_Erdos667_erdos_667_R1

-- Credit: @Oceanswave
/-! Induced-edge counting bijection, adjacent-step strict monotonicity, and `liminf`
rational-exponent separation for `Erdos667.erdos_667.R1.H1`. -/

open Filter SimpleGraph
open scoped Classical

private lemma induced_edge_card_eq {n : ℕ} (G : SimpleGraph (Fin n)) (s : Finset (Fin n)) :
    ((s ×ˢ s).filter fun e => e.1 < e.2 ∧ G.Adj e.1 e.2).card =
    (G.induce (s : Set (Fin n))).edgeSet.ncard := by
  let E := (s ×ˢ s).filter fun e => e.1 < e.2 ∧ G.Adj e.1 e.2
  have hfin : (G.induce (s : Set (Fin n))).edgeSet.Finite := Set.toFinite _
  let φ : E → (G.induce (s : Set (Fin n))).edgeSet := fun ⟨⟨u, v⟩, h⟩ =>
    ⟨s(⟨u, (Finset.mem_product.mp (Finset.mem_filter.mp h).1).1⟩,
       ⟨v, (Finset.mem_product.mp (Finset.mem_filter.mp h).1).2⟩),
     (Finset.mem_filter.mp h).2.2⟩
  have hbij : Function.Bijective φ := by
    constructor
    · rintro ⟨⟨u₁, v₁⟩, h₁⟩ ⟨⟨u₂, v₂⟩, h₂⟩ heq
      have hlt₁ : u₁ < v₁ := (Finset.mem_filter.mp h₁).2.1
      have hlt₂ : u₂ < v₂ := (Finset.mem_filter.mp h₂).2.1
      have hsym : s((⟨u₁, (Finset.mem_product.mp (Finset.mem_filter.mp h₁).1).1⟩ : (s : Set (Fin n))),
                    (⟨v₁, (Finset.mem_product.mp (Finset.mem_filter.mp h₁).1).2⟩ : (s : Set (Fin n)))) =
                  s((⟨u₂, (Finset.mem_product.mp (Finset.mem_filter.mp h₂).1).1⟩ : (s : Set (Fin n))),
                    (⟨v₂, (Finset.mem_product.mp (Finset.mem_filter.mp h₂).1).2⟩ : (s : Set (Fin n)))) :=
        congrArg Subtype.val heq
      rcases Sym2.eq_iff.mp hsym with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · exact Subtype.ext (Prod.ext (congrArg Subtype.val hu) (congrArg Subtype.val hv))
      · have h1 : u₁ = v₂ := congrArg Subtype.val hu
        have h2 : v₁ = u₂ := congrArg Subtype.val hv
        exact absurd (lt_trans hlt₁ (h2 ▸ hlt₂)) (h1 ▸ lt_irrefl _)
    · rintro ⟨e, he⟩
      induction e using Sym2.ind with
      | _ a b =>
        have hadj : G.Adj a.1 b.1 := he
        have hne : a.1 ≠ b.1 := G.ne_of_adj hadj
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · refine ⟨⟨(a.1, b.1), Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨a.2, b.2⟩, hlt, hadj⟩⟩, Subtype.ext rfl⟩
        · refine ⟨⟨(b.1, a.1), Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨b.2, a.2⟩, hgt, hadj.symm⟩⟩, Subtype.ext (Sym2.eq_swap)⟩
  have hcard : Nat.card E = Nat.card (G.induce (s : Set (Fin n))).edgeSet :=
    Nat.card_congr (Equiv.ofBijective φ hbij)
  rw [Nat.card_eq_fintype_card, Fintype.card_coe] at hcard
  rw [← Nat.card_coe_set_eq]
  exact hcard

private lemma strictMonoOn_Icc_of_step {f : ℕ → ℝ} {a b : ℕ}
    (hstep : ∀ k, a ≤ k → k + 1 ≤ b → f k < f (k + 1)) :
    StrictMonoOn f (Set.Icc a b) := by
  intro x hx y hy hxy
  have hx1 : a ≤ x := hx.1
  have hy2 : y ≤ b := hy.2
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hxy
  induction d with
  | zero => exact hstep x hx1 hy2
  | succ d ih =>
    have hy' : x + d + 1 ≤ b := by omega
    have hy'mem : x + d + 1 ∈ Set.Icc a b := ⟨by omega, hy'⟩
    exact lt_trans (ih hy'mem (by omega) hy') (hstep (x + d + 1) (by omega) hy2)

private lemma log_H_div_log_bounds (p q n : ℕ) :
    0 ≤ Real.log (Erdos667.H p q n : ℝ) / Real.log (n : ℝ) ∧
    Real.log (Erdos667.H p q n : ℝ) / Real.log (n : ℝ) ≤ 1 := by
  have hnn : 0 ≤ Real.log (Erdos667.H p q n : ℝ) / Real.log (n : ℝ) :=
    div_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _)
  refine ⟨hnn, ?_⟩
  by_cases hn2 : n ≤ 1
  · interval_cases n <;> simp
  · have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    rw [div_le_one hlogn]
    by_cases hH0 : Erdos667.H p q n = 0
    · rw [hH0]; simp; exact hlogn.le
    · exact Real.log_le_log (by exact_mod_cast (by omega : 0 < Erdos667.H p q n))
        (by exact_mod_cast (Nat.findGreatest_le _))

theorem OMA.solution : OMA.R_Erdos667_erdos_667_R1.H1 := by
  intro h2 p
  by_cases hp : p < 3
  · have hch : Nat.choose (p - 1) 2 = 0 := by interval_cases p <;> decide
    rw [hch, zero_add]
    intro x hx y hy hxy
    simp only [Set.mem_Icc] at hx hy
    omega
  · refine strictMonoOn_Icc_of_step fun q hq1 hq2 => ?_
    have hq_le : q ≤ Nat.choose (p - 1) 2 := by omega
    obtain ⟨a, b, hb, hupper, N₀, hlower⟩ := h2 p q (by omega) hq1 hq_le
    have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
    have hc_le : Erdos667.c p q ≤ (a : ℝ) / (b : ℝ) := by
      unfold Erdos667.c
      refine Filter.liminf_le_of_frequently_le ?_
        ⟨0, Filter.eventually_map.mpr (Filter.Eventually.of_forall fun n : ℕ =>
          (log_H_div_log_bounds p q n).1)⟩
      rw [Filter.frequently_atTop]
      intro N
      obtain ⟨n, hnN, m, hn2, hmb, G, hGdense, hGcf⟩ := hupper N
      refine ⟨n, hnN, ?_⟩
      have hGld : Erdos667.LocallyDense p q G := by
        intro s hs
        rw [← induced_edge_card_eq G s]
        exact hGdense s hs
      have hGcf' : G.CliqueFree (m + 1) := by
        intro t ht
        obtain ⟨u, hu, v, hv, hne, hnadj⟩ := hGcf t ht.2
        exact hnadj (ht.1 hu hv hne)
      have hH_le : Erdos667.H p q n ≤ m := by
        by_contra hgt
        have hge : m + 1 ≤ Erdos667.H p q n := by omega
        have hpos : 0 < Erdos667.H p q n := by omega
        have hspec : ∀ G : SimpleGraph (Fin n), Erdos667.LocallyDense p q G →
            ¬ G.CliqueFree (Erdos667.H p q n) :=
          ((Nat.findGreatest_eq_iff (P := fun k =>
            ∀ G : SimpleGraph (Fin n), Erdos667.LocallyDense p q G → ¬ G.CliqueFree k)
            (m := Erdos667.H p q n) (k := n)).mp rfl).2.1 hpos.ne'
        exact hspec G hGld (hGcf'.mono hge)
      have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      rw [div_le_div_iff₀ hlogn hb_pos]
      by_cases hH0 : Erdos667.H p q n = 0
      · rw [hH0, Nat.cast_zero, Real.log_zero, zero_mul]
        exact mul_nonneg (Nat.cast_nonneg a) hlogn.le
      · have hHb_le : (Erdos667.H p q n : ℝ) ^ b ≤ (n : ℝ) ^ a := by
          have h1 : (Erdos667.H p q n) ^ b ≤ n ^ a :=
            (Nat.pow_le_pow_left hH_le b).trans hmb
          exact_mod_cast h1
        have hlog_le := Real.log_le_log (pow_pos (by exact_mod_cast (by omega : 0 < Erdos667.H p q n)) b) hHb_le
        rw [Real.log_pow, Real.log_pow] at hlog_le
        linarith
    have hc_ge : ((a + 1 : ℕ) : ℝ) / (b : ℝ) ≤ Erdos667.c p (q + 1) := by
      unfold Erdos667.c
      refine Filter.le_liminf_of_le
        (Filter.IsBoundedUnder.isCoboundedUnder_ge
          ⟨1, Filter.eventually_map.mpr (Filter.Eventually.of_forall fun n : ℕ =>
            (log_H_div_log_bounds p (q + 1) n).2)⟩) ?_
      rw [eventually_atTop]
      refine ⟨max N₀ (max p 2), fun n hn => ?_⟩
      have hnN₀ : N₀ ≤ n := (le_max_left _ _).trans hn
      have hnp : p ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
      have hn2 : 2 ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
      obtain ⟨m, hna, hm_clq⟩ := hlower n hnN₀
      have hm_le_n : m ≤ n := by
        have htop_dense : ∀ s : Finset (Fin n), s.card = p →
            q + 1 ≤ ((s ×ˢ s).filter fun e => e.1 < e.2 ∧ (⊤ : SimpleGraph (Fin n)).Adj e.1 e.2).card := by
          intro s hs
          have hcnt : ((s ×ˢ s).filter fun e => e.1 < e.2 ∧ (⊤ : SimpleGraph (Fin n)).Adj e.1 e.2).card =
              p.choose 2 := by
            have h1 : ((s ×ˢ s).filter fun e => e.1 < e.2 ∧ (⊤ : SimpleGraph (Fin n)).Adj e.1 e.2) =
                (s ×ˢ s).filter fun e => e.1 < e.2 := by
              ext ⟨u, v⟩
              simp only [Finset.mem_filter, SimpleGraph.top_adj]
              constructor
              · rintro ⟨hp, hlt, _⟩; exact ⟨hp, hlt⟩
              · rintro ⟨hp, hlt⟩; exact ⟨hp, hlt, ne_of_lt hlt⟩
            rw [h1]
            have h2 : ((s ×ˢ s).filter fun e => e.1 < e.2).card = s.card.choose 2 := by
              have hbij := Finset.card_powersetCard 2 s
              rw [← hbij]
              refine Finset.card_bij (fun e _ => ({e.1, e.2} : Finset (Fin n))) ?_ ?_ ?_
              · intro e h
                rcases e with ⟨u, v⟩
                have ⟨huv, hlt⟩ := Finset.mem_filter.mp h
                have ⟨hu, hv⟩ := Finset.mem_product.mp huv
                refine Finset.mem_powersetCard.mpr ⟨?_, Finset.card_pair (ne_of_lt hlt)⟩
                intro x hx
                rcases Finset.mem_insert.mp hx with rfl | hx'
                · exact hu
                · exact (Finset.mem_singleton.mp hx') ▸ hv
              · intro e₁ h₁ e₂ h₂ heq
                rcases e₁ with ⟨u₁, v₁⟩
                rcases e₂ with ⟨u₂, v₂⟩
                have hlt₁ : u₁ < v₁ := (Finset.mem_filter.mp h₁).2
                have hlt₂ : u₂ < v₂ := (Finset.mem_filter.mp h₂).2
                have hu₁ : u₁ ∈ ({u₂, v₂} : Finset (Fin n)) := heq ▸ Finset.mem_insert_self u₁ _
                have hv₁ : v₁ ∈ ({u₂, v₂} : Finset (Fin n)) := heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v₁)
                have hu₂ : u₂ ∈ ({u₁, v₁} : Finset (Fin n)) := heq.symm ▸ Finset.mem_insert_self u₂ _
                simp only [Finset.mem_insert, Finset.mem_singleton] at hu₁ hv₁ hu₂
                rcases hu₁ with rfl | rfl <;> rcases hv₁ with rfl | rfl
                · exact absurd rfl (ne_of_lt hlt₁)
                · rfl
                · exact absurd (lt_trans hlt₁ hlt₂) (lt_irrefl _)
                · exact absurd rfl (ne_of_lt hlt₁)
              · intro t ht
                obtain ⟨hts, htcard⟩ := Finset.mem_powersetCard.mp ht
                obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp htcard
                rcases lt_or_gt_of_ne huv with hlt | hgt
                · exact ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
                    ⟨hts (Finset.mem_insert_self _ _), hts (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩, hlt⟩, rfl⟩
                · exact ⟨(v, u), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
                    ⟨hts (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)), hts (Finset.mem_insert_self _ _)⟩, hgt⟩,
                    Finset.pair_comm v u⟩
            rw [h2, hs]
          rw [hcnt]
          have hchoose : Nat.choose (p - 1) 2 + (p - 1) = Nat.choose p 2 := by
            have hp1 : p - 1 + 1 = p := by omega
            conv_rhs => rw [← hp1, Nat.choose_succ_succ, Nat.choose_one_right]
            ring
          omega
        obtain ⟨t, htcard, _⟩ := hm_clq ⊤ (by convert htop_dense)
        have : t.card ≤ Fintype.card (Fin n) := Finset.card_le_univ t
        rw [htcard, Fintype.card_fin] at this
        exact this
      have hm_le_H : m ≤ Erdos667.H p (q + 1) n := by
        unfold Erdos667.H
        refine Nat.le_findGreatest hm_le_n fun G hGld => ?_
        have hGdense : ∀ s : Finset (Fin n), s.card = p →
            q + 1 ≤ ((s ×ˢ s).filter fun e => e.1 < e.2 ∧ G.Adj e.1 e.2).card := by
          intro s hs
          rw [induced_edge_card_eq G s]
          exact hGld s hs
        obtain ⟨t, htcard, htclq⟩ := hm_clq G hGdense
        exact SimpleGraph.IsNClique.not_cliqueFree ⟨fun u hu v hv hne => htclq u hu v hv hne, htcard⟩
      have hna_H : (n : ℝ) ^ (a + 1) ≤ (Erdos667.H p (q + 1) n : ℝ) ^ b := by
        have h1 : n ^ (a + 1) ≤ (Erdos667.H p (q + 1) n) ^ b :=
          hna.trans (Nat.pow_le_pow_left hm_le_H b)
        exact_mod_cast h1
      have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      rw [div_le_div_iff₀ hb_pos hlogn]
      have hlog_le := Real.log_le_log (pow_pos (by exact_mod_cast (by omega : 0 < n)) (a + 1)) hna_H
      rw [Real.log_pow, Real.log_pow] at hlog_le
      push_cast at hlog_le ⊢
      linarith
    have hstrict : (a : ℝ) / (b : ℝ) < ((a + 1 : ℕ) : ℝ) / (b : ℝ) := by
      rw [div_lt_div_iff_of_pos_right hb_pos]
      push_cast
      linarith
    linarith
