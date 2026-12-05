import OMAStatements.S_mo_72411

namespace OMA.P_mo_72411

open OMA.S_mo_72411

-- Classical Erdős–Szekeres Ramsey theorem: for n ≥ (i + j).choose i,
-- every SimpleGraph on Fin n has either an (i+1)-clique or a (j+1)-independent set (clique in Gᶜ)!
private lemma ramsey_bound : ∀ (s : ℕ) (i j : ℕ), i + j = s →
    ∀ (n : ℕ), (i + j).choose i ≤ n →
    ∀ (G : SimpleGraph (Fin n)),
      (∃ A : Finset (Fin n), G.IsNClique (i + 1) A) ∨
      (∃ B : Finset (Fin n), Gᶜ.IsNClique (j + 1) B) := by
  intro s
  induction s with
  | zero =>
    intro i j hij n hn G
    have hi : i = 0 := by omega
    have hj : j = 0 := by omega
    subst hi; subst hj
    simp only [add_zero, Nat.choose_zero_right] at hn
    left
    refine ⟨{⟨0, hn⟩}, ?_, Finset.card_singleton _⟩
    simp [SimpleGraph.IsClique]
  | succ s ih =>
    intro i j hij n hn G
    classical
    rcases eq_or_ne i 0 with rfl | hi0
    · left
      have hn1 : 1 ≤ n := by simpa using hn
      refine ⟨{⟨0, hn1⟩}, ?_, Finset.card_singleton _⟩
      simp [SimpleGraph.IsClique]
    rcases eq_or_ne j 0 with rfl | hj0
    · right
      have hn1 : 1 ≤ n := by simpa using hn
      refine ⟨{⟨0, hn1⟩}, ?_, Finset.card_singleton _⟩
      simp [SimpleGraph.IsClique]
    have hpos : 0 < n := lt_of_lt_of_le (Nat.choose_pos (by omega)) hn
    let v : Fin n := ⟨0, hpos⟩
    let N1 : Finset (Fin n) := Finset.univ.filter (fun u => G.Adj v u)
    let N2 : Finset (Fin n) := Finset.univ.filter (fun u => u ≠ v ∧ ¬ G.Adj v u)
    have hdisj : Disjoint N1 N2 := by
      rw [Finset.disjoint_left]
      intro u h1 h2
      exact (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1).2
    have hunion : N1 ∪ N2 = Finset.univ.erase v := by
      ext u
      simp only [N1, N2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_erase, and_true]
      constructor
      · rintro (h | ⟨hne, _⟩)
        · exact h.ne'
        · exact hne
      · intro hne
        by_cases hadj : G.Adj v u
        · exact Or.inl hadj
        · exact Or.inr ⟨hne, hadj⟩
    have hsum : N1.card + N2.card = n - 1 := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_erase_of_mem (Finset.mem_univ v),
        Finset.card_univ, Fintype.card_fin]
    have hpascal : (i + j).choose i = (i - 1 + j).choose (i - 1) + (i + (j - 1)).choose i := by
      cases i with
      | zero => omega
      | succ i' =>
        cases j with
        | zero => omega
        | succ j' =>
          have h1 : i' + 1 + (j' + 1) = (i' + (j' + 1)) + 1 := by omega
          have h2 : i' + 1 - 1 + (j' + 1) = i' + (j' + 1) := by omega
          have h3 : i' + 1 + (j' + 1 - 1) = i' + (j' + 1) := by omega
          have h4 : i' + 1 - 1 = i' := by omega
          rw [h1, h2, h3, h4, Nat.choose_succ_succ]
    have hcase : (i - 1 + j).choose (i - 1) ≤ N1.card ∨ (i + (j - 1)).choose i ≤ N2.card := by
      omega
    rcases hcase with hN1 | hN2
    · -- Apply IH to G induced on N1 (via Fintype.equivFin N1)
      let e : Fin N1.card ≃ N1 := (Fintype.equivFinOfCardEq (Fintype.card_coe N1)).symm
      let G1 : SimpleGraph (Fin N1.card) := G.comap (fun x => (e x).1)
      rcases ih (i - 1) j (by omega) N1.card hN1 G1 with ⟨A, hA⟩ | ⟨B, hB⟩
      · left
        let A' : Finset (Fin n) := insert v (A.image (fun x => (e x).1))
        have hv_not : v ∉ A.image (fun x => (e x).1) := by
          rw [Finset.mem_image]
          rintro ⟨x, _, hx⟩
          have hadj : G.Adj v (e x).1 := (Finset.mem_filter.mp (e x).2).2
          rw [hx] at hadj
          exact G.loopless.irrefl v hadj
        refine ⟨A', ?_, ?_⟩
        · intro x hx y hy hxy
          simp only [A', Finset.coe_insert, Finset.coe_image, Set.mem_insert_iff, Set.mem_image] at hx hy
          rcases hx with rfl | ⟨a, ha, rfl⟩ <;> rcases hy with rfl | ⟨b, hb, rfl⟩
          · exact absurd rfl hxy
          · exact (Finset.mem_filter.mp (e b).2).2
          · exact ((Finset.mem_filter.mp (e a).2).2).symm
          · exact hA.1 ha hb (fun hab => hxy (by rw [hab]))
        · rw [Finset.card_insert_of_notMem hv_not,
            Finset.card_image_of_injective A (fun x y h => e.injective (Subtype.ext h)), hA.2]
          omega
      · right
        refine ⟨B.image (fun x => (e x).1), ?_, ?_⟩
        · intro x hx y hy hxy
          simp only [Finset.coe_image, Set.mem_image] at hx hy
          rcases hx with ⟨a, ha, rfl⟩
          rcases hy with ⟨b, hb, rfl⟩
          have hab : a ≠ b := fun h => hxy (by rw [h])
          have h1 := hB.1 ha hb hab
          exact ⟨hxy, h1.2⟩
        · rw [Finset.card_image_of_injective B (fun x y h => e.injective (Subtype.ext h)), hB.2]
    · -- Apply IH to G induced on N2
      let e : Fin N2.card ≃ N2 := (Fintype.equivFinOfCardEq (Fintype.card_coe N2)).symm
      let G2 : SimpleGraph (Fin N2.card) := G.comap (fun x => (e x).1)
      rcases ih i (j - 1) (by omega) N2.card hN2 G2 with ⟨A, hA⟩ | ⟨B, hB⟩
      · left
        refine ⟨A.image (fun x => (e x).1), ?_, ?_⟩
        · intro x hx y hy hxy
          simp only [Finset.coe_image, Set.mem_image] at hx hy
          rcases hx with ⟨a, ha, rfl⟩
          rcases hy with ⟨b, hb, rfl⟩
          exact hA.1 ha hb (fun h => hxy (by rw [h]))
        · rw [Finset.card_image_of_injective A (fun x y h => e.injective (Subtype.ext h)), hA.2]
      · right
        let B' : Finset (Fin n) := insert v (B.image (fun x => (e x).1))
        have hv_not : v ∉ B.image (fun x => (e x).1) := by
          rw [Finset.mem_image]
          rintro ⟨x, _, hx⟩
          exact (Finset.mem_filter.mp (e x).2).2.1 hx
        refine ⟨B', ?_, ?_⟩
        · intro x hx y hy hxy
          simp only [B', Finset.coe_insert, Finset.coe_image, Set.mem_insert_iff, Set.mem_image] at hx hy
          rcases hx with rfl | ⟨a, ha, rfl⟩ <;> rcases hy with rfl | ⟨b, hb, rfl⟩
          · exact absurd rfl hxy
          · exact ⟨hxy, (Finset.mem_filter.mp (e b).2).2.2⟩
          · exact ⟨hxy, fun h => (Finset.mem_filter.mp (e a).2).2.2 h.symm⟩
          · exact ⟨hxy, (hB.1 ha hb (fun h => hxy (by rw [h]))).2⟩
        · rw [Finset.card_insert_of_notMem hv_not,
            Finset.card_image_of_injective B (fun x y h => e.injective (Subtype.ext h)), hB.2]
          omega

theorem solution : type_of% @OMA.S_mo_72411.main := by
  intro i j
  dsimp only
  set R := (i + j).choose i
  have hzero : ∀ n ≥ R, count i j n = 0 := by
    intro n hn
    unfold count
    have hempty : {G : SimpleGraph (Fin n) |
        (∃ s, G.IsNClique i s) ∧ G.CliqueFree (i + 1) ∧
        (∃ t, Gᶜ.IsNClique j t) ∧ Gᶜ.CliqueFree (j + 1)} = ∅ := by
      ext G
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨_, hcf1, _, hcf2⟩
      rcases ramsey_bound (i + j) i j rfl n hn G with ⟨A, hA⟩ | ⟨B, hB⟩
      · exact hcf1 A hA
      · exact hcf2 B hB
    rw [hempty, Set.ncard_empty]
  refine ⟨hzero, ?_⟩
  have htsum : (∑' n : ℕ, count i j (n + 1)) = ∑ n ∈ Finset.range (R - 1), count i j (n + 1) := by
    rw [tsum_eq_sum]
    intro n hn
    rw [Finset.mem_range] at hn
    exact hzero (n + 1) (by omega)
  rw [htsum]
  refine Finset.sum_le_sum fun n _ => ?_
  classical
  unfold count
  calc {G : SimpleGraph (Fin (n + 1)) |
          (∃ s, G.IsNClique i s) ∧ G.CliqueFree (i + 1) ∧
          (∃ t, Gᶜ.IsNClique j t) ∧ Gᶜ.CliqueFree (j + 1)}.ncard
      ≤ (Set.univ : Set (SimpleGraph (Fin (n + 1)))).ncard :=
        Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
    _ = Fintype.card (SimpleGraph (Fin (n + 1))) := by
        rw [Set.ncard_univ, Nat.card_eq_fintype_card]
    _ = 2 ^ (n + 1).choose 2 := by
        -- SimpleGraph (Fin m) ≃ ({e : Sym2 (Fin m) // ¬ e.IsDiag} → Bool)
        let e : SimpleGraph (Fin (n + 1)) ≃ ({p : Fin (n + 1) × Fin (n + 1) // p.1 < p.2} → Bool) :=
          { toFun := fun G p => decide (G.Adj p.1.1 p.1.2)
            invFun := fun f =>
              { Adj := fun u v =>
                  if h : u < v then f ⟨(u, v), h⟩ = true
                  else if h' : v < u then f ⟨(v, u), h'⟩ = true
                  else False
                symm := ⟨fun u v huv => by
                  rcases lt_trichotomy u v with h | rfl | h
                  · rw [dif_pos h] at huv
                    rw [dif_neg (not_lt.mpr h.le), dif_pos h]
                    exact huv
                  · simp at huv
                  · rw [dif_neg (not_lt.mpr h.le), dif_pos h] at huv
                    rw [dif_pos h]
                    exact huv⟩
                loopless := ⟨fun u => by simp⟩ }
            left_inv := fun G => by
              ext u v
              rcases lt_trichotomy u v with h | rfl | h
              · simp [h]
              · simp
              · simp [not_lt.mpr h.le, h, G.adj_comm]
            right_inv := fun f => by
              ext ⟨⟨u, v⟩, huv⟩
              simp [huv] }
        rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_bool]
        congr 1
        -- Card of {p : Fin m × Fin m // p.1 < p.2} = m.choose 2
        have hcard : Fintype.card {p : Fin (n + 1) × Fin (n + 1) // p.1 < p.2} =
            ((Finset.univ : Finset (Fin (n + 1))).powersetCard 2).card := by
          rw [Fintype.card_subtype]
          refine Finset.card_bij (fun p _ => {p.1, p.2}) ?_ ?_ ?_
          · intro p hp
            rw [Finset.mem_filter] at hp
            rw [Finset.mem_powersetCard]
            exact ⟨Finset.subset_univ _, Finset.card_pair hp.2.ne⟩
          · intro p hp q hq heq
            rw [Finset.mem_filter] at hp hq
            have h1 : p.1 ∈ ({q.1, q.2} : Finset (Fin (n + 1))) := heq ▸ Finset.mem_insert_self _ _
            have h2 : p.2 ∈ ({q.1, q.2} : Finset (Fin (n + 1))) := heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
            simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
            rcases h1 with h11 | h12 <;> rcases h2 with h21 | h22
            · exfalso; exact hp.2.ne (h11.trans h21.symm)
            · exact Prod.ext h11 h22
            · exfalso; have := hp.2; have := hq.2; rw [h12, h21] at *; exact lt_asymm ‹_› ‹_›
            · exfalso; exact hp.2.ne (h12.trans h22.symm)
          · intro s hs
            rw [Finset.mem_powersetCard] at hs
            obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hs.2
            rcases lt_or_gt_of_ne hab with hlt | hgt
            · exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
            · exact ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, Finset.pair_comm b a⟩
        rw [hcard, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

end OMA.P_mo_72411

theorem OMA.solution : type_of% @OMA.S_mo_72411.main :=
  OMA.P_mo_72411.solution
