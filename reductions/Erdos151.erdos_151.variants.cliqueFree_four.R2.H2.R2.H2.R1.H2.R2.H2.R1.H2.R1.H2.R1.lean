import OMAReductions.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R2_H2_R1_H2_R1

/-!
Iterated 1-vertex-deletion ceiling KNS lift + 27*tau_3 <= 7n + 6t + alpha=0 Full-Link Peeling,
general Folkman-Transversal Bound, and Tutte-Berge 8*nu(G*) >= 2*e(G*) + e_cross(M) engine for
Erdos151.erdos_151.variants.cliqueFree_four.R2.H2.R2.H2.R1.H2.R2.H2.R1.H2.R1.H2.

1. Tightens tau(G_lone) >= n - 76 to tau(G_lone) >= n - 75 (closing m = n - |C| = 76
   at H(n) = 15 via m0 = 25, t0 = 21, emax = 30).
2. Upgrades the S = empty and |S| = 1 Folkman obstructions to the general Folkman-Transversal
   Bound for arbitrary S : Finset (Fin n) with H(n - |S|) = 15.
3. Proves and exports the Tutte-Berge dual matching bound 8*nu(G*) >= 2*e(G*) + e_cross(M).
4. Splits on n <= 75 (H1) vs 76 <= n (H2, where |C| >= n - 75 >= 1).
-/

open Finset SimpleGraph
open scoped BigOperators Classical

namespace OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1

/-! ## Part 1: Tutte-Berge via Lovasz involution argument -/

private lemma matched_card_even {m : ℕ} (f : Fin m → Fin m) (hinv : ∀ v, f (f v) = v) :
    Even (univ.filter (fun v => f v ≠ v)).card := by
  let S := univ.filter (fun v => f v ≠ v)
  have hcard : S.card = 2 * (S.filter (fun v => v < f v)).card := by
    have hpart : S = S.filter (fun v => v < f v) ∪ S.filter (fun v => f v < v) := by
      ext v
      simp only [mem_union, mem_filter]
      constructor
      · intro hv
        have hne : f v ≠ v := (mem_filter.mp hv).2
        rcases lt_or_gt_of_ne hne with h | h
        · exact Or.inr ⟨hv, h⟩
        · exact Or.inl ⟨hv, h⟩
      · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
    have hdisj : Disjoint (S.filter (fun v => v < f v)) (S.filter (fun v => f v < v)) := by
      rw [Finset.disjoint_left]
      intro v h1 h2
      have := (mem_filter.mp h1).2
      have := (mem_filter.mp h2).2
      omega
    have hbij : (S.filter (fun v => v < f v)).card = (S.filter (fun v => f v < v)).card := by
      refine Finset.card_bij (fun v _ => f v) ?_ ?_ ?_
      · intro v hv
        have hlt := (mem_filter.mp hv).2
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
        · rw [hinv]; exact ne_of_lt hlt
        · rw [hinv]; exact hlt
      · intro u _ v _ huv
        have := congrArg f huv
        simpa [hinv] using this
      · intro v hv
        have hlt := (mem_filter.mp hv).2
        refine ⟨f v, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩, hinv v⟩
        · rw [hinv]; exact ne_of_gt hlt
        · rw [hinv]; exact hlt
    conv_lhs => rw [hpart]
    rw [card_union_of_disjoint hdisj, ← hbij, two_mul]
  exact ⟨(S.filter (fun v => v < f v)).card, by rw [← two_mul]; exact hcard⟩

private lemma max_matching_exists {m : ℕ} (G : SimpleGraph (Fin m)) :
    ∃ f : Fin m → Fin m,
      (∀ v, f (f v) = v) ∧
      (∀ v, f v ≠ v → G.Adj v (f v)) ∧
      ∀ g : Fin m → Fin m, (∀ v, g (g v) = v) → (∀ v, g v ≠ v → G.Adj v (g v)) →
        (univ.filter (fun v => g v ≠ v)).card ≤ (univ.filter (fun v => f v ≠ v)).card := by
  let S : Finset (Fin m → Fin m) :=
    univ.filter (fun f => (∀ v, f (f v) = v) ∧ (∀ v, f v ≠ v → G.Adj v (f v)))
  have hne : S.Nonempty := ⟨id, mem_filter.mpr ⟨mem_univ _, fun _ => rfl, fun _ h => (h rfl).elim⟩⟩
  obtain ⟨f, hfS, hfmax⟩ := Finset.exists_max_image S (fun f => (univ.filter (fun v => f v ≠ v)).card) hne
  have hf := (mem_filter.mp hfS).2
  refine ⟨f, hf.1, hf.2, fun g hg1 hg2 => hfmax g (mem_filter.mpr ⟨mem_univ _, hg1, hg2⟩)⟩

private lemma exists_edge_maximal_same_nu {m : ℕ} (G : SimpleGraph (Fin m)) (ν2 : ℕ)
    (hν2_ex : ∃ f : Fin m → Fin m, (∀ v, f (f v) = v) ∧ (∀ v, f v ≠ v → G.Adj v (f v)) ∧
      (univ.filter (fun v => f v ≠ v)).card = ν2)
    (hν2_max : ∀ g : Fin m → Fin m, (∀ v, g (g v) = v) → (∀ v, g v ≠ v → G.Adj v (g v)) →
      (univ.filter (fun v => g v ≠ v)).card ≤ ν2) :
    ∃ G' : SimpleGraph (Fin m),
      G ≤ G' ∧
      (∀ g : Fin m → Fin m, (∀ v, g (g v) = v) → (∀ v, g v ≠ v → G'.Adj v (g v)) →
        (univ.filter (fun v => g v ≠ v)).card ≤ ν2) ∧
      (∀ x y : Fin m, x ≠ y → ¬ G'.Adj x y →
        ∃ f : Fin m → Fin m, (∀ v, f (f v) = v) ∧ (∀ v, f v ≠ v → G'.Adj v (f v)) ∧
          (univ.filter (fun v => f v ≠ v)).card = ν2 ∧ f x = x ∧ f y = y) := by
  let Gs : Finset (SimpleGraph (Fin m)) :=
    univ.filter (fun H => G ≤ H ∧
      ∀ g : Fin m → Fin m, (∀ v, g (g v) = v) → (∀ v, g v ≠ v → H.Adj v (g v)) →
        (univ.filter (fun v => g v ≠ v)).card ≤ ν2)
  have hne : Gs.Nonempty := ⟨G, mem_filter.mpr ⟨mem_univ _, le_rfl, hν2_max⟩⟩
  let ecard : SimpleGraph (Fin m) → ℕ :=
    fun H => (@Finset.filter (Fin m × Fin m) (fun p => H.Adj p.1 p.2) (fun _ => Classical.dec _) univ).card
  obtain ⟨G', hG'mem, hG'max⟩ := Finset.exists_max_image Gs ecard hne
  have hG' := (mem_filter.mp hG'mem).2
  refine ⟨G', hG'.1, hG'.2, ?_⟩
  intro x y hxy hnotadj
  let H : SimpleGraph (Fin m) := G' ⊔ SimpleGraph.fromEdgeSet {s(x, y)}
  have hG'H : G' ≤ H := le_sup_left
  have hxyH : H.Adj x y := Or.inr ⟨Set.mem_singleton _, hxy⟩
  have hcard_lt : ecard G' < ecard H := by
    dsimp only [ecard]
    refine Finset.card_lt_card ?_
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun p hp => ?_, fun heq => ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hG'H hp
    · have hmem : (x, y) ∈ @Finset.filter (Fin m × Fin m) (fun p => G'.Adj p.1 p.2) (fun _ => Classical.dec _) univ := by
        rw [heq]; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hxyH
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      exact hnotadj hmem
  have hnotmem : H ∉ Gs := fun hmem => not_lt.mpr (hG'max H hmem) hcard_lt
  have hGH : G ≤ H := le_trans hG'.1 hG'H
  have hgt : ∃ g : Fin m → Fin m, (∀ v, g (g v) = v) ∧ (∀ v, g v ≠ v → H.Adj v (g v)) ∧
      ν2 < (univ.filter (fun v => g v ≠ v)).card := by
    by_contra hall
    push Not at hall
    exact hnotmem (mem_filter.mpr ⟨mem_univ _, hGH, hall⟩)
  obtain ⟨g, hg1, hg2, hglen⟩ := hgt
  have hgxy : g x = y := by
    by_contra hne
    have hgG' : ∀ v, g v ≠ v → G'.Adj v (g v) := by
      intro v hv
      rcases hg2 v hv with h | ⟨heq, _⟩
      · exact h
      · change s(v, g v) ∈ ({s(x, y)} : Set (Sym2 (Fin m))) at heq
        rw [Set.mem_singleton_iff, Sym2.eq_iff] at heq
        rcases heq with ⟨hvx, hgvy⟩ | ⟨hvy, hgvx⟩
        · exact (hne (hvx ▸ hgvy)).elim
        · have : g x = y := by rw [← hgvx, hg1, hvy]
          exact (hne this).elim
    exact absurd (hG'.2 g hg1 hgG') (not_le.mpr hglen)
  have hgyx : g y = x := by rw [← hgxy, hg1]
  let f : Fin m → Fin m := fun v => if v = x ∨ v = y then v else g v
  have hf1 : ∀ v, f (f v) = v := by
    intro v
    dsimp only [f]
    by_cases hv : v = x ∨ v = y
    · simp [hv]
    · simp only [hv, ↓reduceIte]
      have hgv : ¬ (g v = x ∨ g v = y) := by
        rintro (h | h)
        · apply hv; right; have := congrArg g h; rw [hg1, hgxy] at this; exact this
        · apply hv; left; have := congrArg g h; rw [hg1, hgyx] at this; exact this
      simp [hgv, hg1]
  have hf2 : ∀ v, f v ≠ v → G'.Adj v (f v) := by
    intro v hv
    dsimp only [f] at hv ⊢
    by_cases hxyv : v = x ∨ v = y
    · simp [hxyv] at hv
    · simp only [hxyv, ↓reduceIte] at hv ⊢
      rcases hg2 v hv with h | ⟨heq, _⟩
      · exact h
      · change s(v, g v) ∈ ({s(x, y)} : Set (Sym2 (Fin m))) at heq
        rw [Set.mem_singleton_iff, Sym2.eq_iff] at heq
        rcases heq with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact (hxyv (Or.inl rfl)).elim
        · exact (hxyv (Or.inr rfl)).elim
  have hfilt : univ.filter (fun v => g v ≠ v) =
      insert x (insert y (univ.filter (fun v => f v ≠ v))) := by
    ext v
    simp only [mem_filter, mem_univ, true_and, mem_insert, f]
    constructor
    · intro hv
      by_cases hx : v = x
      · exact Or.inl hx
      · by_cases hy : v = y
        · exact Or.inr (Or.inl hy)
        · exact Or.inr (Or.inr (by simp [hx, hy, hv]))
    · rintro (rfl | rfl | hv)
      · rw [hgxy]; exact hxy.symm
      · rw [hgyx]; exact hxy
      · by_cases hxyv : v = x ∨ v = y
        · simp [hxyv] at hv
        · simpa [hxyv] using hv
  have hxnot : x ∉ insert y (univ.filter (fun v => f v ≠ v)) := by
    simp [hxy, f]
  have hynot : y ∉ univ.filter (fun v => f v ≠ v) := by
    simp [f]
  have hfcard_add : (univ.filter (fun v => g v ≠ v)).card =
      (univ.filter (fun v => f v ≠ v)).card + 2 := by
    rw [hfilt, card_insert_of_notMem hxnot, card_insert_of_notMem hynot]
  have hf_le : (univ.filter (fun v => f v ≠ v)).card ≤ ν2 := hG'.2 f hf1 hf2
  have hν2_even : Even ν2 := by
    obtain ⟨f0, hf01, _, hf0c⟩ := hν2_ex
    rw [← hf0c]; exact matched_card_even f0 hf01
  have hg_even : Even (univ.filter (fun v => g v ≠ v)).card := matched_card_even g hg1
  have hfcard : (univ.filter (fun v => f v ≠ v)).card = ν2 := by
    rcases hν2_even with ⟨a, ha⟩
    rcases hg_even with ⟨b, hb⟩
    omega
  exact ⟨f, hf1, hf2, hfcard, by simp [f], by simp [f]⟩

private lemma edge_maximal_nonuniv_trans {m : ℕ} (G' : SimpleGraph (Fin m)) (ν2 : ℕ)
    (hmax : ∀ g : Fin m → Fin m, (∀ v, g (g v) = v) → (∀ v, g v ≠ v → G'.Adj v (g v)) →
      (univ.filter (fun v => g v ≠ v)).card ≤ ν2)
    (hadd : ∀ x y : Fin m, x ≠ y → ¬ G'.Adj x y →
      ∃ f : Fin m → Fin m, (∀ v, f (f v) = v) ∧ (∀ v, f v ≠ v → G'.Adj v (f v)) ∧
        (univ.filter (fun v => f v ≠ v)).card = ν2 ∧ f x = x ∧ f y = y)
    {a b c : Fin m}
    (hb : ∃ d : Fin m, d ≠ b ∧ ¬ G'.Adj b d)
    (hab : G'.Adj a b) (hbc : G'.Adj b c) (hac_ne : a ≠ c) :
    G'.Adj a c := by
  by_contra hnotac
  obtain ⟨d, hdb, hnotbd⟩ := hb
  obtain ⟨f₁, hf₁1, hf₁2, hf₁c, hf₁a, hf₁c'⟩ := hadd a c hac_ne hnotac
  obtain ⟨f₂, hf₂1, hf₂2, hf₂c, hf₂b, _⟩ := hadd b d hdb.symm hnotbd
  -- Helper: adding edge uv to an involution missing u and v increases matched count by 2
  have haug : ∀ (f : Fin m → Fin m) (u v : Fin m),
      (∀ w, f (f w) = w) → (∀ w, f w ≠ w → G'.Adj w (f w)) →
      (univ.filter (fun w => f w ≠ w)).card = ν2 →
      f u = u → f v = v → G'.Adj u v → False := by
    intro f u v hf1 hf2 hfc hfu hfv huv
    let g : Fin m → Fin m := fun w => if w = u then v else if w = v then u else f w
    have hg1 : ∀ w, g (g w) = w := by
      intro w
      dsimp only [g]
      by_cases hwu : w = u
      · subst hwu; simp [huv.ne.symm]
      · by_cases hwv : w = v
        · subst hwv; simp [huv.ne]
        · simp only [hwu, hwv, ↓reduceIte]
          have hfuw : f w ≠ u := fun h => hwu (by rw [← hfu, ← h, hf1])
          have hfvw : f w ≠ v := fun h => hwv (by rw [← hfv, ← h, hf1])
          simp [hfuw, hfvw, hf1]
    have hg2 : ∀ w, g w ≠ w → G'.Adj w (g w) := by
      intro w hw
      dsimp only [g] at hw ⊢
      by_cases hwu : w = u
      · subst hwu; simp [huv]
      · by_cases hwv : w = v
        · subst hwv; simp [hwu, huv.symm]
        · simp only [hwu, hwv, ↓reduceIte] at hw ⊢
          exact hf2 w hw
    have hfilt : univ.filter (fun w => g w ≠ w) =
        insert u (insert v (univ.filter (fun w => f w ≠ w))) := by
      ext w
      simp only [mem_filter, mem_univ, true_and, mem_insert, g]
      constructor
      · intro hw
        by_cases hwu : w = u
        · exact Or.inl hwu
        · by_cases hwv : w = v
          · exact Or.inr (Or.inl hwv)
          · exact Or.inr (Or.inr (by simpa [hwu, hwv] using hw))
      · rintro (rfl | rfl | hw)
        · simp [huv.ne.symm]
        · simp [huv.ne.symm, huv.ne]
        · by_cases hwu : w = u
          · subst hwu; exact (hw hfu).elim
          · by_cases hwv : w = v
            · subst hwv; exact (hw hfv).elim
            · simpa [hwu, hwv] using hw
    have hunot : u ∉ insert v (univ.filter (fun w => f w ≠ w)) := by simp [huv.ne, hfu]
    have hvnot : v ∉ univ.filter (fun w => f w ≠ w) := by simp [hfv]
    have hgc : (univ.filter (fun w => g w ≠ w)).card = ν2 + 2 := by
      rw [hfilt, card_insert_of_notMem hunot, card_insert_of_notMem hvnot, hfc]
    have := hmax g hg1 hg2
    omega
  -- Alternating sequence starting at b: seq 0 = b, odd steps use f₁, even steps use f₂
  let step : ℕ → Fin m → Fin m := fun k x => if k % 2 = 0 then f₁ x else f₂ x
  let seq : ℕ → Fin m := fun k => Nat.rec b (fun i prev => step i prev) k
  have hseq0 : seq 0 = b := rfl
  have hseq_succ : ∀ k, seq (k + 1) = step k (seq k) := fun _ => rfl
  have hstep_inv : ∀ k x, step k (step k x) = x := by
    intro k x; dsimp only [step]; split_ifs <;> [exact hf₁1 x; exact hf₂1 x]
  have hseq_prev : ∀ k, 0 < k → seq k = step (k - 1) (seq (k - 1)) := by
    intro k hk
    have h1 : k = (k - 1) + 1 := by omega
    conv_lhs => rw [h1]
  have hseq_even_step : ∀ k, k % 2 = 0 → f₁ (seq k) = seq (k + 1) := by
    intro k hk; rw [hseq_succ]; dsimp only [step]; simp [hk]
  have hseq_odd_step : ∀ k, k % 2 = 1 → f₂ (seq k) = seq (k + 1) := by
    intro k hk; rw [hseq_succ]; dsimp only [step]; simp [hk]
  have hseq_odd_back : ∀ k, k % 2 = 1 → f₁ (seq k) = seq (k - 1) := by
    intro k hk
    have h1 := hseq_even_step (k - 1) (by omega)
    rw [show k - 1 + 1 = k by omega] at h1
    rw [← h1, hf₁1]
  have hseq_even_back : ∀ k, 0 < k → k % 2 = 0 → f₂ (seq k) = seq (k - 1) := by
    intro k hk0 hk
    have h1 := hseq_odd_step (k - 1) (by omega)
    rw [show k - 1 + 1 = k by omega] at h1
    rw [← h1, hf₂1]
  -- If no k <= m satisfies seq (k + 1) = seq k, then seq is injective on 0..m, impossible!
  have hstop_ex : ∃ r, r ≤ m ∧ seq (r + 1) = seq r := by
    classical
    by_contra hno
    push Not at hno
    have hinj : ∀ j ≤ m, ∀ i < j, seq i ≠ seq j := by
      intro j
      induction j using Nat.strong_induction_on with
      | h j ih =>
        intro hjm i hij heq
        by_cases hi0 : i = 0
        · subst hi0
          have hj1 : j ≠ 1 := fun h => by subst h; exact hno 0 (Nat.zero_le m) heq.symm
          rcases Nat.even_or_odd j with ⟨t, ht⟩ | ⟨t, ht⟩
          · have hprev : seq (j - 1) = seq 0 := by
              rw [← hseq_even_back j (by omega) (by omega), ← heq, hseq0, hf₂b]
            exact ih (j - 1) (by omega) (by omega) 0 (by omega) hprev.symm
          · have hprev : seq (j - 1) = seq 1 := by
              have h1 := hseq_odd_back j (by omega)
              have h0 := hseq_even_step 0 (by omega)
              rw [hseq0] at h0
              rw [← h1, ← heq, hseq0, h0]
              rfl
            exact ih (j - 1) (by omega) (by omega) 1 (by omega) hprev.symm
        · by_cases hpar : i % 2 = j % 2
          · have hmod : (i - 1) % 2 = (j - 1) % 2 := by omega
            have hprev : seq (i - 1) = seq (j - 1) := by
              have h1 : step (i - 1) (seq (i - 1)) = step (i - 1) (seq (j - 1)) := by
                have hstepeq : step (j - 1) = step (i - 1) := by funext x; dsimp only [step]; rw [hmod]
                rw [← hseq_prev i (by omega), heq, hseq_prev j (by omega), hstepeq]
              have := congrArg (step (i - 1)) h1
              simpa [hstep_inv] using this
            exact ih (j - 1) (by omega) (by omega) (i - 1) (by omega) hprev
          · have hmod : i % 2 = (j - 1) % 2 := by omega
            have hnext : seq (i + 1) = seq (j - 1) := by
              have hstepeq : step i = step (j - 1) := by funext x; dsimp only [step]; rw [hmod]
              rw [hseq_succ, heq, hseq_prev j (by omega), hstepeq, hstep_inv]
            by_cases hlt : i + 1 < j - 1
            · exact ih (j - 1) (by omega) (by omega) (i + 1) hlt hnext
            · have : i + 1 = j := by omega
              rw [← this] at heq
              exact hno i (by omega) heq.symm
    have hinj_fin : Function.Injective (fun k : Fin (m + 1) => seq k.val) := by
      intro x y hxy
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
      · exact hinj y.val (by omega) x.val hlt hxy
      · exact hinj x.val (by omega) y.val hlt hxy.symm
    have := Fintype.card_le_of_injective _ hinj_fin
    simp at this
  have hstop_ex' : ∃ r, r ≤ m ∧ seq (r + 1) = seq r := hstop_ex
  let r := @Nat.find (fun r => r ≤ m ∧ seq (r + 1) = seq r) (fun _ => Classical.dec _) hstop_ex'
  have hr_spec : r ≤ m ∧ seq (r + 1) = seq r := @Nat.find_spec _ (fun _ => Classical.dec _) hstop_ex'
  have hr_min : ∀ k < r, seq (k + 1) ≠ seq k := fun k hk => by
    have hnot := @Nat.find_min _ (fun _ => Classical.dec _) hstop_ex' k hk
    push Not at hnot
    exact hnot (by omega)
  have hseq_inj : ∀ j ≤ r, ∀ i < j, seq i ≠ seq j := by
    intro j
    induction j using Nat.strong_induction_on with
    | h j ih =>
      intro hjr i hij heq
      by_cases hi0 : i = 0
      · subst hi0
        have hj1 : j ≠ 1 := fun h => by subst h; exact hr_min 0 (by omega) heq.symm
        rcases Nat.even_or_odd j with ⟨t, ht⟩ | ⟨t, ht⟩
        · have hprev : seq (j - 1) = seq 0 := by
            rw [← hseq_even_back j (by omega) (by omega), ← heq, hseq0, hf₂b]
          exact ih (j - 1) (by omega) (by omega) 0 (by omega) hprev.symm
        · have hprev : seq (j - 1) = seq 1 := by
            have h1 := hseq_odd_back j (by omega)
            have h0 := hseq_even_step 0 (by omega)
            rw [hseq0] at h0
            rw [← h1, ← heq, hseq0, h0]
            rfl
          exact ih (j - 1) (by omega) (by omega) 1 (by omega) hprev.symm
      · by_cases hpar : i % 2 = j % 2
        · have hmod : (i - 1) % 2 = (j - 1) % 2 := by omega
          have hprev : seq (i - 1) = seq (j - 1) := by
            have h1 : step (i - 1) (seq (i - 1)) = step (i - 1) (seq (j - 1)) := by
              have hstepeq : step (j - 1) = step (i - 1) := by funext x; dsimp only [step]; rw [hmod]
              rw [← hseq_prev i (by omega), heq, hseq_prev j (by omega), hstepeq]
            have := congrArg (step (i - 1)) h1
            simpa [hstep_inv] using this
          exact ih (j - 1) (by omega) (by omega) (i - 1) (by omega) hprev
        · have hmod : i % 2 = (j - 1) % 2 := by omega
          have hnext : seq (i + 1) = seq (j - 1) := by
            have hstepeq : step i = step (j - 1) := by funext x; dsimp only [step]; rw [hmod]
            rw [hseq_succ, heq, hseq_prev j (by omega), hstepeq, hstep_inv]
          by_cases hlt : i + 1 < j - 1
          · exact ih (j - 1) (by omega) (by omega) (i + 1) hlt hnext
          · have : i + 1 = j := by omega
            rw [← this] at heq
            exact hr_min i (by omega) heq.symm
  let P : Finset (Fin m) := (Finset.range (r + 1)).image seq
  rcases Nat.even_or_odd r with ⟨t, ht⟩ | ⟨t, ht⟩
  · have hf₁_r : f₁ (seq r) = seq r := by rw [hseq_even_step r (by omega)]; exact hr_spec.2
    have hf₁_P : ∀ x ∈ P, f₁ x ∈ P := by
      intro x hx
      obtain ⟨k, hk, rfl⟩ := mem_image.mp hx
      have hkr : k ≤ r := by rw [mem_range] at hk; omega
      by_cases hkeq : k = r
      · subst hkeq; rw [hf₁_r]; exact mem_image.mpr ⟨r, mem_range.mpr (by omega), rfl⟩
      · rcases Nat.even_or_odd k with ⟨s, hs⟩ | ⟨s, hs⟩
        · rw [hseq_even_step k (by omega)]; exact mem_image.mpr ⟨k + 1, mem_range.mpr (by omega), rfl⟩
        · rw [hseq_odd_back k (by omega)]; exact mem_image.mpr ⟨k - 1, mem_range.mpr (by omega), rfl⟩
    have hf₂_P : ∀ x ∈ P, f₂ x ∈ P := by
      intro x hx
      obtain ⟨k, hk, rfl⟩ := mem_image.mp hx
      have hkr : k ≤ r := by rw [mem_range] at hk; omega
      by_cases hk0 : k = 0
      · subst hk0; rw [hseq0, hf₂b]; exact mem_image.mpr ⟨0, mem_range.mpr (by omega), hseq0⟩
      · rcases Nat.even_or_odd k with ⟨s, hs⟩ | ⟨s, hs⟩
        · rw [hseq_even_back k (by omega) (by omega)]; exact mem_image.mpr ⟨k - 1, mem_range.mpr (by omega), rfl⟩
        · rw [hseq_odd_step k (by omega)]; exact mem_image.mpr ⟨k + 1, mem_range.mpr (by omega), rfl⟩
    let f₃ : Fin m → Fin m := fun x => if x ∈ P then f₂ x else f₁ x
    have hf₃1 : ∀ x, f₃ (f₃ x) = x := by
      intro x; dsimp only [f₃]
      by_cases hx : x ∈ P
      · simp [hx, hf₂_P x hx, hf₂1]
      · have hfx : f₁ x ∉ P := fun hmem => hx (by rw [← hf₁1 x]; exact hf₁_P _ hmem)
        simp [hx, hfx, hf₁1]
    have hf₃2 : ∀ x, f₃ x ≠ x → G'.Adj x (f₃ x) := by
      intro x hx; dsimp only [f₃] at hx ⊢
      by_cases hxP : x ∈ P
      · simp only [hxP, ↓reduceIte] at hx ⊢; exact hf₂2 x hx
      · simp only [hxP, ↓reduceIte] at hx ⊢; exact hf₁2 x hx
    have hf₁_in_P : ∀ k < r, f₁ (seq k) ≠ seq k := by
      intro k hk
      rcases Nat.even_or_odd k with ⟨s, hs⟩ | ⟨s, hs⟩
      · rw [hseq_even_step k (by omega)]; exact hr_min k hk
      · rw [hseq_odd_back k (by omega)]
        have h1 := hr_min (k - 1) (by omega)
        rw [show k - 1 + 1 = k by omega] at h1; exact h1.symm
    have hf₂_in_P : ∀ k ≤ r, 0 < k → f₂ (seq k) ≠ seq k := by
      intro k hkr hk0
      rcases Nat.even_or_odd k with ⟨s, hs⟩ | ⟨s, hs⟩
      · rw [hseq_even_back k hk0 (by omega)]
        have h1 := hr_min (k - 1) (by omega)
        rw [show k - 1 + 1 = k by omega] at h1; exact h1.symm
      · rw [hseq_odd_step k (by omega)]; exact hr_min k (by omega)
    have hf₃c : (univ.filter (fun x => f₃ x ≠ x)).card = ν2 := by
      have hP1 : P.filter (fun x => f₁ x ≠ x) = P.erase (seq r) := by
        ext x; simp only [mem_filter, mem_erase]
        constructor
        · rintro ⟨hxP, hne⟩; exact ⟨fun h => hne (by rw [h, hf₁_r]), hxP⟩
        · rintro ⟨hne, hxP⟩
          obtain ⟨k, hk, rfl⟩ := mem_image.mp hxP
          have hkr : k < r := by rw [mem_range] at hk; by_contra hge; apply hne; congr 1; omega
          exact ⟨hxP, hf₁_in_P k hkr⟩
      have hP2 : P.filter (fun x => f₂ x ≠ x) = P.erase b := by
        ext x; simp only [mem_filter, mem_erase]
        constructor
        · rintro ⟨hxP, hne⟩; exact ⟨fun h => hne (by rw [h, hf₂b]), hxP⟩
        · rintro ⟨hne, hxP⟩
          obtain ⟨k, hk, rfl⟩ := mem_image.mp hxP
          have hk0 : 0 < k := by
            by_contra h0; apply hne
            have hk0' : k = 0 := by omega
            subst hk0'; exact hseq0
          exact ⟨hxP, hf₂_in_P k (by rw [mem_range] at hk; omega) hk0⟩
      have hbP : b ∈ P := mem_image.mpr ⟨0, mem_range.mpr (by omega), hseq0⟩
      have hrP : seq r ∈ P := mem_image.mpr ⟨r, mem_range.mpr (by omega), rfl⟩
      have hsplit : ∀ (f : Fin m → Fin m),
          (univ.filter (fun x => f x ≠ x)).card =
            (P.filter (fun x => f x ≠ x)).card + ((univ \ P).filter (fun x => f x ≠ x)).card := by
        intro f
        rw [← card_union_of_disjoint (Disjoint.mono (filter_subset _ _) (filter_subset _ _) disjoint_sdiff)]
        congr 1; ext x; simp only [mem_union, mem_filter, mem_univ, true_and, mem_sdiff]; tauto
      have hout : (univ \ P).filter (fun x => f₃ x ≠ x) = (univ \ P).filter (fun x => f₁ x ≠ x) := by
        ext x; simp only [mem_filter, mem_sdiff, mem_univ, true_and, f₃]
        constructor <;> (rintro ⟨hx, h⟩; exact ⟨hx, by simpa [hx] using h⟩)
      have hin : P.filter (fun x => f₃ x ≠ x) = P.filter (fun x => f₂ x ≠ x) := by
        ext x; simp only [mem_filter, f₃]
        constructor <;> (rintro ⟨hx, h⟩; exact ⟨hx, by simpa [hx] using h⟩)
      rw [hsplit f₃, hin, hout, hP2, card_erase_of_mem hbP]
      have h1 := hsplit f₁
      rw [hP1, card_erase_of_mem hrP, hf₁c] at h1
      omega
    have hf₃b : f₃ b = b := by
      have hbP : b ∈ P := mem_image.mpr ⟨0, mem_range.mpr (by omega), hseq0⟩
      simp [f₃, hbP, hf₂b]
    have ha_not_lt : ∀ k < r, seq k ≠ a := fun k hk heq => (heq ▸ hf₁_in_P k hk) hf₁a
    have hc_not_lt : ∀ k < r, seq k ≠ c := fun k hk heq => (heq ▸ hf₁_in_P k hk) hf₁c'
    rcases eq_or_ne (seq r) a with ha_eq | ha_eq
    · have hcnotP : c ∉ P := by
        intro hcP
        obtain ⟨k, hk, hkc⟩ := mem_image.mp hcP
        have hkr : k ≤ r := by rw [mem_range] at hk; omega
        by_cases hlt : k < r
        · exact hc_not_lt k hlt hkc
        · have hkeq : k = r := by omega
          subst hkeq; exact hac_ne (ha_eq.symm.trans hkc)
      have hf₃c'' : f₃ c = c := by simp [f₃, hcnotP, hf₁c']
      exact haug f₃ b c hf₃1 hf₃2 hf₃c hf₃b hf₃c'' hbc
    · have hanotP : a ∉ P := by
        intro haP
        obtain ⟨k, hk, hka⟩ := mem_image.mp haP
        have hkr : k ≤ r := by rw [mem_range] at hk; omega
        by_cases hlt : k < r
        · exact ha_not_lt k hlt hka
        · have hkeq : k = r := by omega
          subst hkeq; exact ha_eq hka
      have hf₃a : f₃ a = a := by simp [f₃, hanotP, hf₁a]
      exact haug f₃ a b hf₃1 hf₃2 hf₃c hf₃a hf₃b hab
  · have hf₂_r : f₂ (seq r) = seq r := by rw [hseq_odd_step r (by omega)]; exact hr_spec.2
    have hf₁_P : ∀ x ∈ P, f₁ x ∈ P := by
      intro x hx
      obtain ⟨k, hk, rfl⟩ := mem_image.mp hx
      have hkr : k ≤ r := by rw [mem_range] at hk; omega
      rcases Nat.even_or_odd k with ⟨s, hs⟩ | ⟨s, hs⟩
      · rw [hseq_even_step k (by omega)]; exact mem_image.mpr ⟨k + 1, mem_range.mpr (by omega), rfl⟩
      · rw [hseq_odd_back k (by omega)]; exact mem_image.mpr ⟨k - 1, mem_range.mpr (by omega), rfl⟩
    have hf₂_P : ∀ x ∈ P, f₂ x ∈ P := by
      intro x hx
      obtain ⟨k, hk, rfl⟩ := mem_image.mp hx
      have hkr : k ≤ r := by rw [mem_range] at hk; omega
      by_cases hk0 : k = 0
      · subst hk0; rw [hseq0, hf₂b]; exact mem_image.mpr ⟨0, mem_range.mpr (by omega), hseq0⟩
      · by_cases hkr' : k = r
        · subst hkr'; rw [hf₂_r]; exact mem_image.mpr ⟨r, mem_range.mpr (by omega), rfl⟩
        · rcases Nat.even_or_odd k with ⟨s, hs⟩ | ⟨s, hs⟩
          · rw [hseq_even_back k (by omega) (by omega)]; exact mem_image.mpr ⟨k - 1, mem_range.mpr (by omega), rfl⟩
          · rw [hseq_odd_step k (by omega)]; exact mem_image.mpr ⟨k + 1, mem_range.mpr (by omega), rfl⟩
    let f₃ : Fin m → Fin m := fun x => if x ∈ P then f₁ x else f₂ x
    have hf₃1 : ∀ x, f₃ (f₃ x) = x := by
      intro x; dsimp only [f₃]
      by_cases hx : x ∈ P
      · simp [hx, hf₁_P x hx, hf₁1]
      · have hfx : f₂ x ∉ P := fun hmem => hx (by rw [← hf₂1 x]; exact hf₂_P _ hmem)
        simp [hx, hfx, hf₂1]
    have hf₃2 : ∀ x, f₃ x ≠ x → G'.Adj x (f₃ x) := by
      intro x hx; dsimp only [f₃] at hx ⊢
      by_cases hxP : x ∈ P
      · simp only [hxP, ↓reduceIte] at hx ⊢; exact hf₁2 x hx
      · simp only [hxP, ↓reduceIte] at hx ⊢; exact hf₂2 x hx
    have hP1 : P.filter (fun x => f₁ x ≠ x) = P := by
      rw [filter_eq_self]
      intro x hx
      obtain ⟨k, hk, rfl⟩ := mem_image.mp hx
      have hkr : k ≤ r := by rw [mem_range] at hk; omega
      rcases Nat.even_or_odd k with ⟨s, hs⟩ | ⟨s, hs⟩
      · rw [hseq_even_step k (by omega)]; exact hr_min k (by omega)
      · rw [hseq_odd_back k (by omega)]
        have h1 := hr_min (k - 1) (by omega)
        rw [show k - 1 + 1 = k by omega] at h1; exact h1.symm
    have hP2_sub : P.filter (fun x => f₂ x ≠ x) ⊆ (P.erase b).erase (seq r) := by
      intro x hx
      have hxP := (mem_filter.mp hx).1
      have hne := (mem_filter.mp hx).2
      refine mem_erase.mpr ⟨fun h => hne (by rw [h, hf₂_r]),
        mem_erase.mpr ⟨fun h => hne (by rw [h, hf₂b]), hxP⟩⟩
    have hbP : b ∈ P := mem_image.mpr ⟨0, mem_range.mpr (by omega), hseq0⟩
    have hrP : seq r ∈ P := mem_image.mpr ⟨r, mem_range.mpr (by omega), rfl⟩
    have hbr_ne : seq r ≠ b := (hseq_inj r le_rfl 0 (by omega)).symm
    have hP2_card : (P.filter (fun x => f₂ x ≠ x)).card + 2 ≤ P.card := by
      have h1 := Finset.card_le_card hP2_sub
      rw [card_erase_of_mem (mem_erase.mpr ⟨hbr_ne, hrP⟩), card_erase_of_mem hbP] at h1
      have h2 : 2 ≤ P.card := by
        have hpair : ({b, seq r} : Finset (Fin m)) ⊆ P := by
          intro x hx; simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have := Finset.card_le_card hpair
        rw [card_pair hbr_ne.symm] at this
        exact this
      omega
    have hsplit : ∀ (f : Fin m → Fin m),
        (univ.filter (fun x => f x ≠ x)).card =
          (P.filter (fun x => f x ≠ x)).card + ((univ \ P).filter (fun x => f x ≠ x)).card := by
      intro f
      rw [← card_union_of_disjoint (Disjoint.mono (filter_subset _ _) (filter_subset _ _) disjoint_sdiff)]
      congr 1; ext x; simp only [mem_union, mem_filter, mem_univ, true_and, mem_sdiff]; tauto
    have hout : (univ \ P).filter (fun x => f₃ x ≠ x) = (univ \ P).filter (fun x => f₂ x ≠ x) := by
      ext x; simp only [mem_filter, mem_sdiff, mem_univ, true_and, f₃]
      constructor <;> (rintro ⟨hx, h⟩; exact ⟨hx, by simpa [hx] using h⟩)
    have hin : P.filter (fun x => f₃ x ≠ x) = P.filter (fun x => f₁ x ≠ x) := by
      ext x; simp only [mem_filter, f₃]
      constructor <;> (rintro ⟨hx, h⟩; exact ⟨hx, by simpa [hx] using h⟩)
    have hf₃_gt : ν2 + 2 ≤ (univ.filter (fun x => f₃ x ≠ x)).card := by
      have h3 := hsplit f₃; rw [hin, hout, hP1] at h3
      have h2 := hsplit f₂; rw [hf₂c] at h2
      omega
    have := hmax f₃ hf₃1 hf₃2
    omega

private lemma clique_matching {m : ℕ} (G : SimpleGraph (Fin m)) (S : Finset (Fin m))
    (hclique : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → G.Adj x y) :
    ∃ f : Fin m → Fin m,
      (∀ v, f (f v) = v) ∧
      (∀ v, f v ≠ v → G.Adj v (f v)) ∧
      (∀ v, v ∉ S → f v = v) ∧
      (S.filter (fun v => f v = v)).card ≤ 1 ∧
      (Even S.card → (S.filter (fun v => f v = v)).card = 0) := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | h k ih =>
    by_cases hk : k ≤ 1
    · refine ⟨id, fun _ => rfl, fun _ h => (h rfl).elim, fun _ _ => rfl, ?_, ?_⟩
      · calc (S.filter (fun v => id v = v)).card ≤ S.card := card_filter_le _ _
          _ = k := hn
          _ ≤ 1 := hk
      · rintro ⟨t, ht⟩
        have hk0 : k = 0 := by omega
        rw [hk0] at hn
        simp [Finset.card_eq_zero.mp hn]
    · have h2 : 1 < S.card := by omega
      obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp h2
      let S' := (S.erase x).erase y
      have hS'sub : S' ⊆ S := Subset.trans (erase_subset _ _) (erase_subset _ _)
      have hy_in : y ∈ S.erase x := mem_erase.mpr ⟨hxy.symm, hy⟩
      have hS'card : S'.card = k - 2 := by
        rw [card_erase_of_mem hy_in, card_erase_of_mem hx, hn]; omega
      obtain ⟨f', hf'1, hf'2, hf'out, hf'le, hf'even⟩ :=
        ih (k - 2) (by omega) S' (fun a ha b hb => hclique a (hS'sub ha) b (hS'sub hb)) hS'card
      let f : Fin m → Fin m := fun v => if v = x then y else if v = y then x else f' v
      have hxnotS' : x ∉ S' := fun h => (mem_erase.mp (mem_erase.mp h).2).1 rfl
      have hynotS' : y ∉ S' := fun h => (mem_erase.mp h).1 rfl
      have hf1 : ∀ v, f (f v) = v := by
        intro v; dsimp only [f]
        by_cases hvx : v = x
        · subst hvx; simp [hxy.symm]
        · by_cases hvy : v = y
          · subst hvy; simp [hxy]
          · simp only [hvx, hvy, ↓reduceIte]
            have hfx : f' v ≠ x := fun h => hvx (by rw [← hf'out x hxnotS', ← h, hf'1])
            have hfy : f' v ≠ y := fun h => hvy (by rw [← hf'out y hynotS', ← h, hf'1])
            simp [hfx, hfy, hf'1]
      have hf2 : ∀ v, f v ≠ v → G.Adj v (f v) := by
        intro v hv; dsimp only [f] at hv ⊢
        by_cases hvx : v = x
        · subst hvx; simp [hclique v hx y hy hxy]
        · by_cases hvy : v = y
          · subst hvy; simp [hvx, hclique v hy x hx hxy.symm]
          · simp only [hvx, hvy, ↓reduceIte] at hv ⊢; exact hf'2 v hv
      have hfout : ∀ v, v ∉ S → f v = v := by
        intro v hv
        have hvx : v ≠ x := fun h => hv (h ▸ hx)
        have hvy : v ≠ y := fun h => hv (h ▸ hy)
        have hvS' : v ∉ S' := fun h => hv (hS'sub h)
        simp [f, hvx, hvy, hf'out v hvS']
      have hfilt : S.filter (fun v => f v = v) = S'.filter (fun v => f' v = v) := by
        ext v; simp only [mem_filter, f]
        constructor
        · rintro ⟨hvS, hfv⟩
          by_cases hvx : v = x
          · subst hvx; simp at hfv; exact (hxy hfv.symm).elim
          · by_cases hvy : v = y
            · subst hvy; simp [hvx] at hfv; exact (hxy hfv).elim
            · simp only [hvx, hvy, ↓reduceIte] at hfv
              exact ⟨mem_erase.mpr ⟨hvy, mem_erase.mpr ⟨hvx, hvS⟩⟩, hfv⟩
        · rintro ⟨hvS', hfv⟩
          have hvx : v ≠ x := fun h => hxnotS' (h ▸ hvS')
          have hvy : v ≠ y := fun h => hynotS' (h ▸ hvS')
          exact ⟨hS'sub hvS', by simpa [hvx, hvy] using hfv⟩
      refine ⟨f, hf1, hf2, hfout, by rw [hfilt]; exact hf'le, fun hev => ?_⟩
      rw [hfilt]
      apply hf'even
      rcases hev with ⟨t, ht⟩
      exact ⟨t - 1, by omega⟩

private lemma bipartite_matching {m : ℕ} (G : SimpleGraph (Fin m)) (A B : Finset (Fin m))
    (hdisj : Disjoint A B) (hadj : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b) :
    ∃ f : Fin m → Fin m,
      (∀ v, f (f v) = v) ∧
      (∀ v, f v ≠ v → G.Adj v (f v)) ∧
      (∀ v, v ∉ A ∪ B → f v = v) ∧
      (∀ v ∈ A, f v ≠ v → f v ∈ B) ∧
      (∀ v ∈ B, f v ≠ v → f v ∈ A) ∧
      ((A ∪ B).filter (fun v => f v ≠ v)).card = 2 * min A.card B.card := by
  induction hn : A.card generalizing A B with
  | zero =>
    have hA : A = ∅ := Finset.card_eq_zero.mp hn
    subst hA
    refine ⟨id, fun _ => rfl, fun _ h => (h rfl).elim, fun _ _ => rfl,
      fun _ h => by simp at h, fun _ _ h => (h rfl).elim, by simp⟩
  | succ k ih =>
    by_cases hB0 : B = ∅
    · subst hB0
      refine ⟨id, fun _ => rfl, fun _ h => (h rfl).elim, fun _ _ => rfl,
        fun _ _ h => (h rfl).elim, fun _ h => by simp at h, by simp⟩
    · obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
      obtain ⟨b, hb⟩ := Finset.nonempty_iff_ne_empty.mpr hB0
      have hab : a ≠ b := fun h => Finset.disjoint_left.mp hdisj ha (h ▸ hb)
      let A' := A.erase a
      let B' := B.erase b
      have hdisj' : Disjoint A' B' := Disjoint.mono (erase_subset _ _) (erase_subset _ _) hdisj
      have hA'c : A'.card = k := by rw [card_erase_of_mem ha, hn]; omega
      obtain ⟨f', hf'1, hf'2, hf'out, hf'AB, hf'BA, hf'c⟩ :=
        ih A' B' hdisj' (fun x hx y hy => hadj x (mem_of_mem_erase hx) y (mem_of_mem_erase hy)) hA'c
      let f : Fin m → Fin m := fun v => if v = a then b else if v = b then a else f' v
      have hanot : a ∉ A' ∪ B' := by
        simp only [mem_union, A', B', mem_erase, not_or]
        exact ⟨fun h => h.1 rfl, fun h => Finset.disjoint_left.mp hdisj ha h.2⟩
      have hbnot : b ∉ A' ∪ B' := by
        simp only [mem_union, A', B', mem_erase, not_or]
        exact ⟨fun h => Finset.disjoint_right.mp hdisj hb h.2, fun h => h.1 rfl⟩
      have hf1 : ∀ v, f (f v) = v := by
        intro v; dsimp only [f]
        by_cases hva : v = a
        · subst hva; simp [hab.symm]
        · by_cases hvb : v = b
          · subst hvb; simp [hab]
          · simp only [hva, hvb, ↓reduceIte]
            have hfa : f' v ≠ a := fun h => hva (by rw [← hf'out a hanot, ← h, hf'1])
            have hfb : f' v ≠ b := fun h => hvb (by rw [← hf'out b hbnot, ← h, hf'1])
            simp [hfa, hfb, hf'1]
      have hf2 : ∀ v, f v ≠ v → G.Adj v (f v) := by
        intro v hv; dsimp only [f] at hv ⊢
        by_cases hva : v = a
        · subst hva; simp [hadj v ha b hb]
        · by_cases hvb : v = b
          · subst hvb; simp [hva, (hadj a ha v hb).symm]
          · simp only [hva, hvb, ↓reduceIte] at hv ⊢; exact hf'2 v hv
      have hfout : ∀ v, v ∉ A ∪ B → f v = v := by
        intro v hv
        have hva : v ≠ a := fun h => hv (mem_union_left _ (h ▸ ha))
        have hvb : v ≠ b := fun h => hv (mem_union_right _ (h ▸ hb))
        have hv' : v ∉ A' ∪ B' := fun h => hv (by
          rcases mem_union.mp h with h1 | h2
          · exact mem_union_left _ (mem_of_mem_erase h1)
          · exact mem_union_right _ (mem_of_mem_erase h2))
        simp [f, hva, hvb, hf'out v hv']
      have hfAB : ∀ v ∈ A, f v ≠ v → f v ∈ B := by
        intro v hv hne; dsimp only [f] at hne ⊢
        by_cases hva : v = a
        · subst hva; simp [hb]
        · have hvb : v ≠ b := fun h => Finset.disjoint_left.mp hdisj hv (h ▸ hb)
          simp only [hva, hvb, ↓reduceIte] at hne ⊢
          exact mem_of_mem_erase (hf'AB v (mem_erase.mpr ⟨hva, hv⟩) hne)
      have hfBA : ∀ v ∈ B, f v ≠ v → f v ∈ A := by
        intro v hv hne; dsimp only [f] at hne ⊢
        have hva : v ≠ a := fun h => Finset.disjoint_right.mp hdisj hv (h ▸ ha)
        by_cases hvb : v = b
        · subst hvb; simp [hva, ha]
        · simp only [hva, hvb, ↓reduceIte] at hne ⊢
          exact mem_of_mem_erase (hf'BA v (mem_erase.mpr ⟨hvb, hv⟩) hne)
      have hfilt : (A ∪ B).filter (fun v => f v ≠ v) =
          insert a (insert b ((A' ∪ B').filter (fun v => f' v ≠ v))) := by
        ext v; simp only [mem_filter, mem_insert, mem_union, f]
        constructor
        · rintro ⟨hvAB, hne⟩
          by_cases hva : v = a
          · exact Or.inl hva
          · by_cases hvb : v = b
            · exact Or.inr (Or.inl hvb)
            · simp only [hva, hvb, ↓reduceIte] at hne
              refine Or.inr (Or.inr ⟨?_, hne⟩)
              rcases hvAB with hvA | hvB
              · exact Or.inl (mem_erase.mpr ⟨hva, hvA⟩)
              · exact Or.inr (mem_erase.mpr ⟨hvb, hvB⟩)
        · rintro (rfl | rfl | ⟨hv', hne⟩)
          · exact ⟨Or.inl ha, by simp [hab.symm]⟩
          · exact ⟨Or.inr hb, by simp [hab.symm, hab]⟩
          · have hva : v ≠ a := fun h => hanot (mem_union.mpr (h ▸ hv'))
            have hvb : v ≠ b := fun h => hbnot (mem_union.mpr (h ▸ hv'))
            refine ⟨?_, by simpa [hva, hvb] using hne⟩
            rcases hv' with h1 | h2
            · exact Or.inl (mem_of_mem_erase h1)
            · exact Or.inr (mem_of_mem_erase h2)
      have ha_not : a ∉ insert b ((A' ∪ B').filter (fun v => f' v ≠ v)) := by
        simp only [mem_insert, mem_filter, not_or]
        exact ⟨hab, fun h => hanot h.1⟩
      have hb_not : b ∉ (A' ∪ B').filter (fun v => f' v ≠ v) := fun h => hbnot (mem_filter.mp h).1
      have hcard : ((A ∪ B).filter (fun v => f v ≠ v)).card = 2 * min (k + 1) B.card := by
        rw [hfilt, card_insert_of_notMem ha_not, card_insert_of_notMem hb_not, hf'c]
        have hBc : B'.card = B.card - 1 := card_erase_of_mem hb
        have hBpos : 1 ≤ B.card := Finset.card_pos.mpr ⟨b, hb⟩
        omega
      exact ⟨f, hf1, hf2, hfout, hfAB, hfBA, hcard⟩

private lemma tutte_berge {m : ℕ} (G : SimpleGraph (Fin m)) :
    ∃ (f : Fin m → Fin m) (X : Finset (Fin m)),
      (∀ v, f (f v) = v) ∧
      (∀ v, f v ≠ v → G.Adj v (f v)) ∧
      (∀ g : Fin m → Fin m, (∀ v, g (g v) = v) → (∀ v, g v ≠ v → G.Adj v (g v)) →
        (univ.filter (fun v => g v ≠ v)).card ≤ (univ.filter (fun v => f v ≠ v)).card) ∧
      m + X.card ≤ (univ.filter (fun v => f v ≠ v)).card +
        (univ.filter (fun C : (G.induce (↑(univ \ X) : Set (Fin m))).ConnectedComponent =>
          Odd (univ.filter (fun v : ↥(univ \ X) =>
            (G.induce (↑(univ \ X) : Set (Fin m))).connectedComponentMk v = C)).card)).card := by
  obtain ⟨f0, hf01, hf02, hf0max⟩ := max_matching_exists G
  let ν2 := (univ.filter (fun v => f0 v ≠ v)).card
  obtain ⟨G', hGG', hG'max, hG'add⟩ :=
    exists_edge_maximal_same_nu G ν2 ⟨f0, hf01, hf02, rfl⟩ hf0max
  -- Universal vertices of G'
  let U : Finset (Fin m) := univ.filter (fun v => ∀ w, w ≠ v → G'.Adj v w)
  -- On V \ U, G' is a disjoint union of cliques!
  have htrans : ∀ a b c : Fin m, a ∉ U → b ∉ U → c ∉ U →
      G'.Adj a b → G'.Adj b c → a ≠ c → G'.Adj a c := by
    intro a b c _ hb _ hab hbc hac
    have hbd : ∃ d : Fin m, d ≠ b ∧ ¬ G'.Adj b d := by
      simp only [U, mem_filter, mem_univ, true_and, not_forall] at hb
      obtain ⟨d, hdne, hnot⟩ := hb
      exact ⟨d, hdne, hnot⟩
    exact edge_maximal_nonuniv_trans G' ν2 hG'max hG'add hbd hab hbc hac
  -- Helper: odd components of G' - X are at most odd components of G - X
  have hodd_mono : ∀ X : Finset (Fin m),
      (univ.filter (fun C : (G'.induce (↑(univ \ X) : Set (Fin m))).ConnectedComponent =>
        Odd (univ.filter (fun v : ↥(univ \ X) =>
          (G'.induce (↑(univ \ X) : Set (Fin m))).connectedComponentMk v = C)).card)).card ≤
      (univ.filter (fun C : (G.induce (↑(univ \ X) : Set (Fin m))).ConnectedComponent =>
        Odd (univ.filter (fun v : ↥(univ \ X) =>
          (G.induce (↑(univ \ X) : Set (Fin m))).connectedComponentMk v = C)).card)).card := by
    intro X
    let H1 := G.induce (↑(univ \ X) : Set (Fin m))
    let H2 := G'.induce (↑(univ \ X) : Set (Fin m))
    have hH12 : H1 ≤ H2 := fun u v huv => hGG' huv
    let φ : H1.ConnectedComponent → H2.ConnectedComponent :=
      SimpleGraph.ConnectedComponent.map ⟨id, fun huv => hH12 huv⟩
    refine Finset.card_le_card_of_surjOn φ ?_
    intro C' hC'
    have hoddC' : Odd (univ.filter (fun v : ↥(univ \ X) => H2.connectedComponentMk v = C')).card :=
      (mem_filter.mp hC').2
    -- Partition the fiber over C' by H1.connectedComponentMk
    have hsum : (univ.filter (fun v : ↥(univ \ X) => H2.connectedComponentMk v = C')).card =
        ∑ C ∈ univ.filter (fun C : H1.ConnectedComponent => φ C = C'),
          (univ.filter (fun v : ↥(univ \ X) => H1.connectedComponentMk v = C)).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext v
        simp only [mem_filter, mem_univ, true_and, mem_biUnion]
        constructor
        · intro hv
          refine ⟨H1.connectedComponentMk v, ?_, rfl⟩
          simpa [φ] using hv
        · rintro ⟨C, hC, rfl⟩
          simpa [φ] using hC
      · intro C1 _ C2 _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro v h1 h2
        exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
    -- If all summands were even, the sum would be even, contradicting hoddC'!
    have hex_odd : ∃ C ∈ univ.filter (fun C : H1.ConnectedComponent => φ C = C'),
        Odd (univ.filter (fun v : ↥(univ \ X) => H1.connectedComponentMk v = C)).card := by
      by_contra hall
      push Not at hall
      have heven_sum : Even (∑ C ∈ univ.filter (fun C : H1.ConnectedComponent => φ C = C'),
          (univ.filter (fun v : ↥(univ \ X) => H1.connectedComponentMk v = C)).card) := by
        have haux : ∀ (s : Finset H1.ConnectedComponent) (w : H1.ConnectedComponent → ℕ),
            (∀ x ∈ s, Even (w x)) → Even (∑ x ∈ s, w x) := by
          intro s w
          induction s using Finset.induction_on with
          | empty => intro _; exact ⟨0, by simp⟩
          | @insert x s hx ih =>
            intro hs
            rw [Finset.sum_insert hx]
            exact (hs x (mem_insert_self _ _)).add (ih fun y hy => hs y (mem_insert_of_mem hy))
        exact haux _ _ fun C hC => Nat.not_odd_iff_even.mp (hall C hC)
      rw [← hsum] at heven_sum
      exact (Nat.not_odd_iff_even.mpr heven_sum) hoddC'
    obtain ⟨C, hCmem, hCodd⟩ := hex_odd
    exact ⟨C, mem_filter.mpr ⟨mem_univ _, hCodd⟩, (mem_filter.mp hCmem).2⟩
  -- Build a matching in G' on each component of G' - U, then pair leftover vertices with U
  let H' := G'.induce (↑(univ \ U) : Set (Fin m))
  let compV : H'.ConnectedComponent → Finset (Fin m) := fun C =>
    (univ.filter (fun v : ↥(univ \ U) => H'.connectedComponentMk v = C)).image Subtype.val
  have hcomp_sub : ∀ C, compV C ⊆ univ \ U := by
    intro C x hx
    obtain ⟨v, _, rfl⟩ := mem_image.mp hx
    exact v.property
  have hcomp_clique : ∀ C, ∀ x ∈ compV C, ∀ y ∈ compV C, x ≠ y → G'.Adj x y := by
    intro C x hx y hy hxy
    obtain ⟨vx, hvx, rfl⟩ := mem_image.mp hx
    obtain ⟨vy, hvy, rfl⟩ := mem_image.mp hy
    have hreach : H'.Reachable vx vy :=
      SimpleGraph.ConnectedComponent.exact ((mem_filter.mp hvx).2.trans (mem_filter.mp hvy).2.symm)
    obtain ⟨p⟩ := hreach
    -- Induction on walk p: since adjacency on V \ U is transitive, any walk between distinct vertices gives an edge!
    have hwalk : ∀ {u v : ↥(univ \ U)} (w : H'.Walk u v), u ≠ v → G'.Adj u.val v.val := by
      intro u v w
      induction w with
      | nil => intro h; exact (h rfl).elim
      | @cons a b c hab w' ih =>
        intro hac
        by_cases hbc : b = c
        · subst hbc; exact hab
        · exact htrans a.val b.val c.val
            (mem_sdiff.mp a.property).2 (mem_sdiff.mp b.property).2 (mem_sdiff.mp c.property).2
            hab (ih hbc) (Subtype.coe_ne_coe.mpr hac)
    exact hwalk p (fun h => hxy (congrArg Subtype.val h))
  -- For each component C, pick a near-perfect matching f_C on compV C
  have hcomp_match : ∀ C : H'.ConnectedComponent,
      ∃ f : Fin m → Fin m,
        (∀ v, f (f v) = v) ∧
        (∀ v, f v ≠ v → G'.Adj v (f v)) ∧
        (∀ v, v ∉ compV C → f v = v) ∧
        ((compV C).filter (fun v => f v = v)).card ≤ 1 ∧
        (Even (compV C).card → ((compV C).filter (fun v => f v = v)).card = 0) :=
    fun C => clique_matching G' (compV C) (hcomp_clique C)
  choose fc hfc1 hfc2 hfcout hfcle hfceven using hcomp_match
  -- Combine all fc into a single matching f_rest on univ \ U
  have hcomp_disj : ∀ C1 C2 : H'.ConnectedComponent, C1 ≠ C2 → Disjoint (compV C1) (compV C2) := by
    intro C1 C2 hne
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    obtain ⟨v1, hv1, rfl⟩ := mem_image.mp hx1
    obtain ⟨v2, hv2, heq⟩ := mem_image.mp hx2
    have : v1 = v2 := Subtype.ext heq.symm
    subst this
    exact hne ((mem_filter.mp hv1).2.symm.trans (mem_filter.mp hv2).2)
  let frest : Fin m → Fin m := fun v =>
    if hv : v ∈ univ \ U then fc (H'.connectedComponentMk ⟨v, hv⟩) v else v
  have hfrest_in : ∀ (v : Fin m) (hv : v ∈ univ \ U),
      v ∈ compV (H'.connectedComponentMk ⟨v, hv⟩) := fun v hv =>
    mem_image.mpr ⟨⟨v, hv⟩, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩
  have hfrest_pres : ∀ (C : H'.ConnectedComponent) (v : Fin m), v ∈ compV C → fc C v ∈ compV C := by
    intro C v hv
    by_contra hnot
    have h1 := hfcout C (fc C v) hnot
    rw [hfc1 C v] at h1
    exact hnot (h1 ▸ hv)
  have hfrest1 : ∀ v, frest (frest v) = v := by
    intro v; dsimp only [frest]
    by_cases hv : v ∈ univ \ U
    · simp only [hv, ↓reduceDIte]
      let C := H'.connectedComponentMk ⟨v, hv⟩
      have hfv_in : fc C v ∈ compV C := hfrest_pres C v (hfrest_in v hv)
      have hfv_sdiff : fc C v ∈ univ \ U := hcomp_sub C hfv_in
      have hCeq : H'.connectedComponentMk ⟨fc C v, hfv_sdiff⟩ = C := by
        obtain ⟨u, hu, heq⟩ := mem_image.mp hfv_in
        have : (⟨fc C v, hfv_sdiff⟩ : ↥(univ \ U)) = u := Subtype.ext heq.symm
        rw [this]
        exact (mem_filter.mp hu).2
      rw [dif_pos hfv_sdiff, hCeq, hfc1]
    · simp [hv]
  have hfrest2 : ∀ v, frest v ≠ v → G'.Adj v (frest v) := by
    intro v hv; dsimp only [frest] at hv ⊢
    by_cases hv' : v ∈ univ \ U
    · simp only [hv', ↓reduceDIte] at hv ⊢; exact hfc2 _ v hv
    · simp [hv'] at hv
  -- Unmatched vertices in univ \ U
  let R : Finset (Fin m) := (univ \ U).filter (fun v => frest v = v)
  let oddC := univ.filter (fun C : H'.ConnectedComponent =>
    Odd (univ.filter (fun v : ↥(univ \ U) => H'.connectedComponentMk v = C)).card)
  have hR_le : R.card ≤ oddC.card := by
    have hR_part : R = (univ : Finset H'.ConnectedComponent).biUnion
        (fun C => (compV C).filter (fun v => fc C v = v)) := by
      ext v
      simp only [R, mem_filter, mem_biUnion, mem_univ, true_and]
      constructor
      · rintro ⟨hv, hfv⟩
        refine ⟨H'.connectedComponentMk ⟨v, hv⟩, hfrest_in v hv, ?_⟩
        dsimp only [frest] at hfv; rw [dif_pos hv] at hfv; exact hfv
      · rintro ⟨C, hvC, hfv⟩
        have hv : v ∈ univ \ U := hcomp_sub C hvC
        have hCeq : H'.connectedComponentMk ⟨v, hv⟩ = C := by
          obtain ⟨u, hu, heq⟩ := mem_image.mp hvC
          have : (⟨v, hv⟩ : ↥(univ \ U)) = u := Subtype.ext heq.symm
          rw [this]; exact (mem_filter.mp hu).2
        exact ⟨hv, by dsimp only [frest]; rw [dif_pos hv, hCeq, hfv]⟩
    rw [hR_part, card_biUnion (fun C1 _ C2 _ hne =>
      Disjoint.mono (filter_subset _ _) (filter_subset _ _) (hcomp_disj C1 C2 hne))]
    calc ∑ C : H'.ConnectedComponent, ((compV C).filter (fun v => fc C v = v)).card
        = ∑ C ∈ oddC, ((compV C).filter (fun v => fc C v = v)).card := by
          symm; refine Finset.sum_subset (subset_univ _) ?_
          intro C _ hnot
          have hev : Even (univ.filter (fun v : ↥(univ \ U) => H'.connectedComponentMk v = C)).card :=
            Nat.not_odd_iff_even.mp (fun h => hnot (mem_filter.mpr ⟨mem_univ _, h⟩))
          have hcardeq : (compV C).card =
              (univ.filter (fun v : ↥(univ \ U) => H'.connectedComponentMk v = C)).card :=
            Finset.card_image_of_injective _ Subtype.val_injective
          exact hfceven C (hcardeq.symm ▸ hev)
      _ ≤ ∑ _C ∈ oddC, 1 := Finset.sum_le_sum fun C _ => hfcle C
      _ = oddC.card := by simp
  -- Pair U with R via bipartite_matching, and pair remaining vertices of U via clique_matching!
  have hUR_disj : Disjoint U R := Disjoint.mono_right (Subset.trans (filter_subset _ _) Subset.rfl)
    disjoint_sdiff_self_right
  have hUR_adj : ∀ u ∈ U, ∀ r ∈ R, G'.Adj u r := fun u hu r hr =>
    (mem_filter.mp hu).2 r (fun h => Finset.disjoint_left.mp hUR_disj hu (h ▸ hr))
  obtain ⟨fbip, hfb1, hfb2, hfbout, hfbUR, hfbRU, hfbc⟩ :=
    bipartite_matching G' U R hUR_disj hUR_adj
  let Urem := U.filter (fun u => fbip u = u)
  have hUrem_clique : ∀ x ∈ Urem, ∀ y ∈ Urem, x ≠ y → G'.Adj x y := fun x hx y hy hxy =>
    (mem_filter.mp (mem_filter.mp hx).1).2 y hxy.symm
  obtain ⟨fu, hfu1, hfu2, hfuout, hfule, hfueven⟩ := clique_matching G' Urem hUrem_clique
  -- Combine frest (on (univ \ U) \ R), fbip (on U ∪ R minus Urem), and fu (on Urem)
  let ftot : Fin m → Fin m := fun v =>
    if v ∈ Urem then fu v
    else if v ∈ U ∪ R then fbip v
    else frest v
  have hfu_in : ∀ v ∈ Urem, fu v ∈ Urem := by
    intro v hv; by_contra hnot
    have h1 := hfuout (fu v) hnot
    rw [hfu1 v] at h1; exact hnot (h1 ▸ hv)
  have hfb_in : ∀ v ∈ U ∪ R, v ∉ Urem → fbip v ∈ U ∪ R ∧ fbip v ∉ Urem := by
    intro v hv hvnot
    have hfbv_in : fbip v ∈ U ∪ R := by
      by_contra hnot
      have h1 := hfbout (fbip v) hnot
      rw [hfb1 v] at h1; exact hnot (h1 ▸ hv)
    refine ⟨hfbv_in, fun hmem => ?_⟩
    have hfix := (mem_filter.mp hmem).2
    rw [hfb1 v] at hfix
    have hvU : v ∈ U := by
      have : fbip v ∈ U := (mem_filter.mp hmem).1
      rw [← hfix] at this; exact this
    exact hvnot (mem_filter.mpr ⟨hvU, hfix.symm⟩)
  have hfrest_in2 : ∀ v, v ∉ U ∪ R → frest v ∉ U ∪ R := by
    intro v hv hmem
    have hv_sdiff : v ∈ univ \ U := mem_sdiff.mpr ⟨mem_univ _, fun h => hv (mem_union_left _ h)⟩
    have hfv_ne : frest v ≠ v := fun h => hv (mem_union_right _ (mem_filter.mpr ⟨hv_sdiff, h⟩))
    have hfv_sdiff : frest v ∈ univ \ U := by
      let C := H'.connectedComponentMk ⟨v, hv_sdiff⟩
      have : frest v = fc C v := dif_pos hv_sdiff
      rw [this]; exact hcomp_sub C (hfrest_pres C v (hfrest_in v hv_sdiff))
    rcases mem_union.mp hmem with hU | hR
    · exact (mem_sdiff.mp hfv_sdiff).2 hU
    · have hfix := (mem_filter.mp hR).2
      rw [hfrest1 v] at hfix
      exact hfv_ne hfix.symm
  have hftot1 : ∀ v, ftot (ftot v) = v := by
    intro v; dsimp only [ftot]
    by_cases h1 : v ∈ Urem
    · simp [h1, hfu_in v h1, hfu1]
    · by_cases h2 : v ∈ U ∪ R
      · have hfb := hfb_in v h2 h1
        simp [h1, h2, hfb.1, hfb.2, hfb1]
      · have hfr := hfrest_in2 v h2
        have hfr1 : frest v ∉ Urem := fun h => hfr (mem_union_left _ (mem_filter.mp h).1)
        simp [h1, h2, hfr, hfr1, hfrest1]
  have hftot2 : ∀ v, ftot v ≠ v → G'.Adj v (ftot v) := by
    intro v hv; dsimp only [ftot] at hv ⊢
    by_cases h1 : v ∈ Urem
    · simp only [h1, ↓reduceIte] at hv ⊢; exact hfu2 v hv
    · by_cases h2 : v ∈ U ∪ R
      · simp only [h1, h2, ↓reduceIte] at hv ⊢; exact hfb2 v hv
      · simp only [h1, h2, ↓reduceIte] at hv ⊢; exact hfrest2 v hv
  -- Count unmatched vertices of ftot: every v ∉ U ∪ R is matched!
  have hunm_sub : univ.filter (fun v => ftot v = v) ⊆
      Urem.filter (fun v => fu v = v) ∪ R.filter (fun v => fbip v = v) := by
    intro v hv
    have hfix := (mem_filter.mp hv).2
    dsimp only [ftot] at hfix
    by_cases h1 : v ∈ Urem
    · simp only [h1, ↓reduceIte] at hfix
      exact mem_union_left _ (mem_filter.mpr ⟨h1, hfix⟩)
    · by_cases h2 : v ∈ U ∪ R
      · simp only [h1, h2, ↓reduceIte] at hfix
        rcases mem_union.mp h2 with hU | hR
        · exact (h1 (mem_filter.mpr ⟨hU, hfix⟩)).elim
        · exact mem_union_right _ (mem_filter.mpr ⟨hR, hfix⟩)
      · simp only [h1, h2, ↓reduceIte] at hfix
        have hv_sdiff : v ∈ univ \ U := mem_sdiff.mpr ⟨mem_univ _, fun h => h2 (mem_union_left _ h)⟩
        exact (h2 (mem_union_right _ (mem_filter.mpr ⟨hv_sdiff, hfix⟩))).elim
  have hU_matched : (U.filter (fun v => fbip v ≠ v)).card = min U.card R.card := by
    have hpart : (U ∪ R).filter (fun v => fbip v ≠ v) =
        U.filter (fun v => fbip v ≠ v) ∪ R.filter (fun v => fbip v ≠ v) := by
      ext v; simp only [mem_filter, mem_union]; tauto
    have hbij : (U.filter (fun v => fbip v ≠ v)).card = (R.filter (fun v => fbip v ≠ v)).card := by
      refine Finset.card_bij (fun v _ => fbip v) ?_ ?_ ?_
      · intro v hv
        refine mem_filter.mpr ⟨hfbUR v (mem_filter.mp hv).1 (mem_filter.mp hv).2, ?_⟩
        rw [hfb1]; exact (mem_filter.mp hv).2.symm
      · intro u _ v _ huv; have := congrArg fbip huv; simpa [hfb1] using this
      · intro v hv
        refine ⟨fbip v, mem_filter.mpr ⟨hfbRU v (mem_filter.mp hv).1 (mem_filter.mp hv).2, ?_⟩, hfb1 v⟩
        rw [hfb1]; exact (mem_filter.mp hv).2.symm
    have hdisjUR' : Disjoint (U.filter (fun v => fbip v ≠ v)) (R.filter (fun v => fbip v ≠ v)) :=
      Disjoint.mono (filter_subset _ _) (filter_subset _ _) hUR_disj
    rw [hpart, card_union_of_disjoint hdisjUR', ← hbij] at hfbc
    omega
  have hR_matched : (R.filter (fun v => fbip v ≠ v)).card = min U.card R.card := by
    have hpart : (U ∪ R).filter (fun v => fbip v ≠ v) =
        U.filter (fun v => fbip v ≠ v) ∪ R.filter (fun v => fbip v ≠ v) := by
      ext v; simp only [mem_filter, mem_union]; tauto
    have hdisjUR' : Disjoint (U.filter (fun v => fbip v ≠ v)) (R.filter (fun v => fbip v ≠ v)) :=
      Disjoint.mono (filter_subset _ _) (filter_subset _ _) hUR_disj
    rw [hpart, card_union_of_disjoint hdisjUR', hU_matched] at hfbc
    omega
  have hUrem_card : Urem.card = U.card - min U.card R.card := by
    have h := Finset.card_filter_add_card_filter_not (s := U) (p := fun v => fbip v = v)
    simp only [Urem] at h ⊢
    simp only [ne_eq] at hU_matched
    omega
  have hRunm_card : (R.filter (fun v => fbip v = v)).card = R.card - min U.card R.card := by
    have h := Finset.card_filter_add_card_filter_not (s := R) (p := fun v => fbip v = v)
    simp only [ne_eq] at hR_matched
    omega
  have htot_card : (univ.filter (fun v => ftot v ≠ v)).card +
      (univ.filter (fun v => ftot v = v)).card = m := by
    have h := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin m)))
      (p := fun v => ftot v ≠ v)
    simpa [not_not, Fintype.card_fin] using h
  have hftot_le : (univ.filter (fun v => ftot v ≠ v)).card ≤ ν2 := hG'max ftot hftot1 hftot2
  by_cases hUR_le : U.card ≤ R.card
  · -- Case 1: |U| <= |R|: Urem is empty, so unmatched <= |R| - |U| <= oddC - |U|!
    have hUrem0 : Urem.card = 0 := by omega
    have hUrem_unm0 : (Urem.filter (fun v => fu v = v)).card = 0 := by
      have := card_filter_le Urem (fun v => fu v = v); omega
    have hunm_le : (univ.filter (fun v => ftot v = v)).card ≤ R.card - U.card := by
      calc (univ.filter (fun v => ftot v = v)).card
          ≤ (Urem.filter (fun v => fu v = v) ∪ R.filter (fun v => fbip v = v)).card :=
            Finset.card_le_card hunm_sub
        _ ≤ (Urem.filter (fun v => fu v = v)).card + (R.filter (fun v => fbip v = v)).card :=
            card_union_le _ _
        _ = R.card - U.card := by rw [hUrem_unm0, hRunm_card]; omega
    refine ⟨f0, U, hf01, hf02, hf0max, ?_⟩
    have hmono := hodd_mono U
    change oddC.card ≤ _ at hmono
    change m + U.card ≤ ν2 + _
    omega
  · -- Case 2: |R| < |U|: R is completely matched, so unmatched <= 1; take X = ∅!
    have hRunm0 : (R.filter (fun v => fbip v = v)).card = 0 := by omega
    have hunm_le1 : (univ.filter (fun v => ftot v = v)).card ≤ 1 := by
      calc (univ.filter (fun v => ftot v = v)).card
          ≤ (Urem.filter (fun v => fu v = v) ∪ R.filter (fun v => fbip v = v)).card :=
            Finset.card_le_card hunm_sub
        _ ≤ (Urem.filter (fun v => fu v = v)).card + (R.filter (fun v => fbip v = v)).card :=
            card_union_le _ _
        _ ≤ 1 := by omega
    refine ⟨f0, ∅, hf01, hf02, hf0max, ?_⟩
    change m + (∅ : Finset (Fin m)).card ≤ ν2 + _
    simp only [card_empty, add_zero]
    rcases Nat.even_or_odd m with ⟨t, ht⟩ | ⟨t, ht⟩
    · have hν2_even : Even ν2 := matched_card_even f0 hf01
      rcases hν2_even with ⟨s, hs⟩
      omega
    · -- m is odd, so G has at least 1 odd connected component!
      have hodd_pos : 1 ≤ (univ.filter (fun C : (G.induce (↑(univ \ (∅ : Finset (Fin m))) : Set (Fin m))).ConnectedComponent =>
          Odd (univ.filter (fun v : ↥(univ \ (∅ : Finset (Fin m))) =>
            (G.induce (↑(univ \ (∅ : Finset (Fin m))) : Set (Fin m))).connectedComponentMk v = C)).card)).card := by
        let H0 := G.induce (↑(univ \ (∅ : Finset (Fin m))) : Set (Fin m))
        have hsum_m : ∑ C : H0.ConnectedComponent,
            (univ.filter (fun v : ↥(univ \ (∅ : Finset (Fin m))) => H0.connectedComponentMk v = C)).card = m := by
          rw [← Finset.card_biUnion]
          · have : (univ : Finset H0.ConnectedComponent).biUnion
                (fun C => univ.filter (fun v : ↥(univ \ (∅ : Finset (Fin m))) => H0.connectedComponentMk v = C)) = univ := by
              ext v; simp
            rw [this, Finset.card_univ, Fintype.card_coe]
            simp
          · intro C1 _ C2 _ hne
            change Disjoint _ _
            rw [Finset.disjoint_left]; intro v h1 h2
            exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
        have hex : ∃ C : H0.ConnectedComponent,
            Odd (univ.filter (fun v : ↥(univ \ (∅ : Finset (Fin m))) => H0.connectedComponentMk v = C)).card := by
          by_contra hall; push Not at hall
          have hev : Even (∑ C : H0.ConnectedComponent,
              (univ.filter (fun v : ↥(univ \ (∅ : Finset (Fin m))) => H0.connectedComponentMk v = C)).card) := by
            have haux : ∀ (s : Finset H0.ConnectedComponent) (w : H0.ConnectedComponent → ℕ),
                (∀ x ∈ s, Even (w x)) → Even (∑ x ∈ s, w x) := by
              intro s w
              induction s using Finset.induction_on with
              | empty => intro _; exact ⟨0, by simp⟩
              | @insert x s hx ih =>
                intro hs; rw [Finset.sum_insert hx]
                exact (hs x (mem_insert_self _ _)).add (ih fun y hy => hs y (mem_insert_of_mem hy))
            exact haux _ _ fun C _ => Nat.not_odd_iff_even.mp (hall C)
          rw [hsum_m] at hev
          rcases hev with ⟨s, hs⟩; omega
        obtain ⟨C, hC⟩ := hex
        exact Finset.card_pos.mpr ⟨C, mem_filter.mpr ⟨mem_univ _, hC⟩⟩
      omega

/-! ## Part 2: Subcubic C_3^+-free multigraph matching bound 7 * nu >= 2 * e* -/

private lemma sym_sum_even {m : ℕ} (w : Fin m → Fin m → ℕ)
    (hzero : ∀ i, w i i = 0) (hsym : ∀ i j, w i j = w j i) (S : Finset (Fin m)) :
    Even (∑ i ∈ S, ∑ j ∈ S, w i j) := by
  have h1 : ∑ i ∈ S, ∑ j ∈ S, w i j =
      (∑ i ∈ S, ∑ j ∈ S.filter (fun j => i < j), w i j) +
      (∑ i ∈ S, ∑ j ∈ S.filter (fun j => j < i), w i j) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i hi
    have hsplit : ∑ j ∈ S, w i j =
        (∑ j ∈ S.filter (fun j => i < j), w i j) +
        (∑ j ∈ S.filter (fun j => j < i), w i j) + w i i := by
      have hpart : S = S.filter (fun j => i < j) ∪ S.filter (fun j => j < i) ∪ {i} := by
        ext j; simp only [mem_union, mem_filter, mem_singleton]
        constructor
        · intro hj
          rcases lt_trichotomy i j with h | rfl | h
          · exact Or.inl (Or.inl ⟨hj, h⟩)
          · exact Or.inr rfl
          · exact Or.inl (Or.inr ⟨hj, h⟩)
        · rintro ((⟨hj, _⟩ | ⟨hj, _⟩) | rfl) <;> assumption
      have hd1 : Disjoint (S.filter (fun j => i < j)) (S.filter (fun j => j < i)) := by
        rw [Finset.disjoint_left]; intro j h1 h2
        have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
      have hd2 : Disjoint (S.filter (fun j => i < j) ∪ S.filter (fun j => j < i)) ({i} : Finset (Fin m)) := by
        rw [Finset.disjoint_left]; intro j h1 h2
        rw [mem_singleton] at h2; subst h2
        rcases mem_union.mp h1 with h | h <;> exact lt_irrefl _ (mem_filter.mp h).2
      conv_lhs => rw [hpart]
      rw [Finset.sum_union hd2, Finset.sum_union hd1, Finset.sum_singleton]
    rw [hsplit, hzero i, add_zero]
  have h2 : ∑ i ∈ S, ∑ j ∈ S.filter (fun j => j < i), w i j =
      ∑ i ∈ S, ∑ j ∈ S.filter (fun j => i < j), w i j := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    rw [hsym j i]
  rw [h1, h2]
  exact ⟨∑ i ∈ S, ∑ j ∈ S.filter (fun j => i < j), w i j, by omega⟩

private lemma dual_matching_7_2_aux {m : ℕ} (G : SimpleGraph (Fin m)) (mult : Fin m → Fin m → ℕ)
    (hG : ∀ i j, G.Adj i j ↔ 0 < mult i j)
    (hzero : ∀ i, mult i i = 0)
    (hsym : ∀ i j, mult i j = mult j i)
    (hdeg : ∀ i, ∑ j : Fin m, mult i j ≤ 3)
    (hnoC3 : ∀ i j k : Fin m, i ≠ j → j ≠ k → i ≠ k → mult i j + mult j k + mult i k ≤ 3) :
    ∃ f : Fin m → Fin m,
      (∀ v, f (f v) = v) ∧
      (∀ v, f v ≠ v → 0 < mult v (f v)) ∧
      (∀ g : Fin m → Fin m, (∀ v, g (g v) = v) → (∀ v, g v ≠ v → 0 < mult v (g v)) →
        (univ.filter (fun v => g v ≠ v)).card ≤ (univ.filter (fun v => f v ≠ v)).card) ∧
      2 * (∑ i : Fin m, ∑ j : Fin m, mult i j) ≤ 7 * (univ.filter (fun v => f v ≠ v)).card := by
  obtain ⟨f, X, hf1, hf2, hfmax, htb⟩ := tutte_berge G
  refine ⟨f, hf1, fun v hv => (hG v (f v)).mp (hf2 v hv),
    fun g hg1 hg2 => hfmax g hg1 (fun v hv => (hG v (g v)).mpr (hg2 v hv)), ?_⟩
  let H := G.induce (↑(univ \ X) : Set (Fin m))
  let compV : H.ConnectedComponent → Finset (Fin m) := fun C =>
    (univ.filter (fun v : ↥(univ \ X) => H.connectedComponentMk v = C)).image Subtype.val
  have hcomp_card : ∀ C, (compV C).card =
      (univ.filter (fun v : ↥(univ \ X) => H.connectedComponentMk v = C)).card := fun C =>
    Finset.card_image_of_injective _ Subtype.val_injective
  have hcomp_disj : ∀ C1 C2 : H.ConnectedComponent, C1 ≠ C2 → Disjoint (compV C1) (compV C2) := by
    intro C1 C2 hne
    rw [Finset.disjoint_left]; intro x hx1 hx2
    obtain ⟨v1, hv1, rfl⟩ := mem_image.mp hx1
    obtain ⟨v2, hv2, heq⟩ := mem_image.mp hx2
    have : v1 = v2 := Subtype.ext heq.symm; subst this
    exact hne ((mem_filter.mp hv1).2.symm.trans (mem_filter.mp hv2).2)
  have hcomp_part : univ \ X = (univ : Finset H.ConnectedComponent).biUnion compV := by
    ext x; simp only [mem_biUnion, mem_univ, true_and, compV, mem_image, mem_filter]
    constructor
    · intro hx; exact ⟨H.connectedComponentMk ⟨x, hx⟩, ⟨x, hx⟩, rfl, rfl⟩
    · rintro ⟨_, ⟨y, hy⟩, _, rfl⟩; exact hy
  have hcomp_no_cross : ∀ C1 C2 : H.ConnectedComponent, C1 ≠ C2 →
      ∀ i ∈ compV C1, ∀ j ∈ compV C2, mult i j = 0 := by
    intro C1 C2 hne i hi j hj
    by_contra hpos
    have hadj : G.Adj i j := (hG i j).mpr (Nat.pos_of_ne_zero hpos)
    obtain ⟨vi, hvi, rfl⟩ := mem_image.mp hi
    obtain ⟨vj, hvj, rfl⟩ := mem_image.mp hj
    have hreach : H.Reachable vi vj := SimpleGraph.Adj.reachable hadj
    exact hne ((mem_filter.mp hvi).2.symm.trans
      ((SimpleGraph.ConnectedComponent.eq.mpr hreach).trans (mem_filter.mp hvj).2))
  -- Define twoEX, twoE(C), c(C)
  let twoEX := ∑ i ∈ X, ∑ j ∈ X, mult i j
  let twoEC : H.ConnectedComponent → ℕ := fun C => ∑ i ∈ compV C, ∑ j ∈ compV C, mult i j
  let cC : H.ConnectedComponent → ℕ := fun C => ∑ i ∈ compV C, ∑ j ∈ X, mult i j
  -- Partition total sum
  have hsum_split : ∀ (g : Fin m → ℕ), ∑ i : Fin m, g i = (∑ i ∈ X, g i) + (∑ i ∈ univ \ X, g i) := by
    intro g
    rw [← Finset.sum_union disjoint_sdiff_self_right]
    congr 1; ext x; simp only [mem_union, mem_sdiff, mem_univ, true_and]; tauto
  have hsum_biUnion : ∀ (g : Fin m → ℕ),
      ∑ i ∈ univ \ X, g i = ∑ C : H.ConnectedComponent, ∑ i ∈ compV C, g i := by
    intro g
    conv_lhs => rw [hcomp_part]
    rw [Finset.sum_biUnion (fun C1 _ C2 _ hne => hcomp_disj C1 C2 hne)]
  have hX_deg : twoEX + ∑ C : H.ConnectedComponent, cC C ≤ 3 * X.card := by
    have hc_sym : ∑ C : H.ConnectedComponent, cC C = ∑ i ∈ X, ∑ j ∈ univ \ X, mult i j := by
      simp_rw [cC]
      rw [← hsum_biUnion (fun i => ∑ j ∈ X, mult i j), Finset.sum_comm]
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _
      exact hsym j i
    rw [hc_sym]; dsimp only [twoEX]; rw [← Finset.sum_add_distrib]
    calc ∑ i ∈ X, ((∑ j ∈ X, mult i j) + ∑ j ∈ univ \ X, mult i j)
        = ∑ i ∈ X, ∑ j : Fin m, mult i j := by
          apply Finset.sum_congr rfl; intro i _; exact (hsum_split (mult i)).symm
      _ ≤ ∑ _i ∈ X, 3 := Finset.sum_le_sum fun i _ => hdeg i
      _ = 3 * X.card := by simp [mul_comm]
  have hC_deg : ∀ C : H.ConnectedComponent, twoEC C + cC C ≤ 3 * (compV C).card := by
    intro C
    dsimp only [twoEC, cC]
    rw [← Finset.sum_add_distrib]
    calc ∑ i ∈ compV C, ((∑ j ∈ compV C, mult i j) + ∑ j ∈ X, mult i j)
        ≤ ∑ i ∈ compV C, ∑ j : Fin m, mult i j := by
          apply Finset.sum_le_sum; intro i _
          have hdisj : Disjoint (compV C) X := by
            rw [Finset.disjoint_left]; intro x hx1 hx2
            have : x ∈ univ \ X := by rw [hcomp_part]; exact mem_biUnion.mpr ⟨C, mem_univ _, hx1⟩
            exact (mem_sdiff.mp this).2 hx2
          rw [← Finset.sum_union hdisj]
          exact Finset.sum_le_sum_of_subset (subset_univ _)
      _ ≤ ∑ _i ∈ compV C, 3 := Finset.sum_le_sum fun i _ => hdeg i
      _ = 3 * (compV C).card := by simp [mul_comm]
  have htwoE_eq : ∑ i : Fin m, ∑ j : Fin m, mult i j =
      twoEX + ∑ C : H.ConnectedComponent, (twoEC C + 2 * cC C) := by
    rw [hsum_split (fun i => ∑ j : Fin m, mult i j)]
    have h1 : ∑ i ∈ X, ∑ j : Fin m, mult i j = twoEX + ∑ C : H.ConnectedComponent, cC C := by
      have : ∀ i ∈ X, ∑ j : Fin m, mult i j = (∑ j ∈ X, mult i j) + ∑ j ∈ univ \ X, mult i j :=
        fun i _ => hsum_split (mult i)
      rw [Finset.sum_congr rfl this, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_comm, hsum_biUnion]
      apply Finset.sum_congr rfl; intro C _
      apply Finset.sum_congr rfl; intro j _
      apply Finset.sum_congr rfl; intro i _
      exact hsym i j
    have h2 : ∑ i ∈ univ \ X, ∑ j : Fin m, mult i j =
        ∑ C : H.ConnectedComponent, (twoEC C + cC C) := by
      rw [hsum_biUnion]
      apply Finset.sum_congr rfl; intro C _
      have hinner : ∀ i ∈ compV C, ∑ j : Fin m, mult i j =
          (∑ j ∈ compV C, mult i j) + ∑ j ∈ X, mult i j := by
        intro i hi
        rw [hsum_split (mult i), add_comm]
        congr 1
        rw [hsum_biUnion]
        rw [Finset.sum_eq_single C]
        · intro C2 _ hne
          exact Finset.sum_eq_zero fun j hj => hcomp_no_cross C C2 hne.symm i hi j hj
        · intro h; exact (h (mem_univ C)).elim
      rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib]
    rw [h1, h2]
    have h3 : ∑ C : H.ConnectedComponent, (twoEC C + 2 * cC C) =
        (∑ C : H.ConnectedComponent, cC C) + ∑ C : H.ConnectedComponent, (twoEC C + cC C) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro C _; omega
    omega
  -- Per-component bound: 6 * twoEC C <= 21 * (|C| - odd_ind(C)) + 2 * cC C
  let isOdd : H.ConnectedComponent → ℕ := fun C => if Odd (compV C).card then 1 else 0
  have hcomp_bound : ∀ C : H.ConnectedComponent,
      6 * twoEC C ≤ 21 * ((compV C).card - isOdd C) + 2 * cC C := by
    intro C
    have hd := hC_deg C
    have hev : Even (twoEC C) := sym_sum_even mult hzero hsym (compV C)
    by_cases hodd : Odd (compV C).card
    · simp only [isOdd, hodd, ↓reduceIte]
      have hcard_pos : 1 ≤ (compV C).card := by rcases hodd with ⟨t, ht⟩; omega
      by_cases hc1 : (compV C).card = 1
      · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hc1
        have h0 : twoEC C = 0 := by simp [twoEC, ha, hzero]
        omega
      by_cases hc3 : (compV C).card = 3
      · obtain ⟨a, b, c, hab, hac, hbc, habc⟩ := Finset.card_eq_three.mp hc3
        have hle6 : twoEC C ≤ 6 := by
          have hsum3 : twoEC C = 2 * (mult a b + mult b c + mult a c) := by
            dsimp only [twoEC]; rw [habc]
            have ha_not : a ∉ ({b, c} : Finset (Fin m)) := by simp [hab, hac]
            have hb_not : b ∉ ({c} : Finset (Fin m)) := by simp [hbc]
            rw [Finset.sum_insert ha_not, Finset.sum_insert hb_not, Finset.sum_singleton]
            simp only [Finset.sum_insert ha_not, Finset.sum_insert hb_not, Finset.sum_singleton,
              hzero, hsym b a, hsym c a, hsym c b]
            omega
          have := hnoC3 a b c hab hbc hac
          omega
        omega
      by_cases hc5 : (compV C).card = 5
      · by_cases hcc0 : cC C = 0
        · rcases hev with ⟨t, ht⟩; omega
        · omega
      · -- Odd and >= 7
        rcases hodd with ⟨t, ht⟩
        have h7 : 7 ≤ (compV C).card := by omega
        omega
    · simp only [isOdd, hodd, ↓reduceIte, Nat.sub_zero]
      omega
  -- Sum the per-component bounds and combine with Tutte-Berge!
  have hm_eq : m = X.card + ∑ C : H.ConnectedComponent, (compV C).card := by
    have h1 : X.card + (univ \ X).card = m := by
      rw [card_sdiff_of_subset (subset_univ X), Finset.card_univ, Fintype.card_fin]
      have := X.card_le_univ; rw [Fintype.card_fin] at this; omega
    have h2 : (univ \ X).card = ∑ C : H.ConnectedComponent, (compV C).card := by
      conv_lhs => rw [hcomp_part]
      rw [card_biUnion (fun C1 _ C2 _ hne => hcomp_disj C1 C2 hne)]
    omega
  have hodd_eq : (univ.filter (fun C : H.ConnectedComponent =>
      Odd (univ.filter (fun v : ↥(univ \ X) => H.connectedComponentMk v = C)).card)).card =
      ∑ C : H.ConnectedComponent, isOdd C := by
    rw [Finset.card_filter]
    apply Finset.sum_congr rfl; intro C _
    dsimp only [isOdd]
    rw [hcomp_card C]
  have hsum_sub : ∑ C : H.ConnectedComponent, ((compV C).card - isOdd C) =
      (∑ C : H.ConnectedComponent, (compV C).card) - ∑ C : H.ConnectedComponent, isOdd C := by
    have hle : ∀ C : H.ConnectedComponent, isOdd C ≤ (compV C).card := by
      intro C; dsimp only [isOdd]; split_ifs with h
      · rcases h with ⟨t, ht⟩; omega
      · omega
    have hadd : (∑ C : H.ConnectedComponent, ((compV C).card - isOdd C)) +
        (∑ C : H.ConnectedComponent, isOdd C) = ∑ C : H.ConnectedComponent, (compV C).card := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro C _; have := hle C; omega
    omega
  have hsum_bound : 6 * (∑ C : H.ConnectedComponent, twoEC C) ≤
      21 * (∑ C : H.ConnectedComponent, ((compV C).card - isOdd C)) +
      2 * (∑ C : H.ConnectedComponent, cC C) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun C _ => hcomp_bound C
  have htwoE_expand : ∑ i : Fin m, ∑ j : Fin m, mult i j =
      twoEX + (∑ C : H.ConnectedComponent, twoEC C) + 2 * (∑ C : H.ConnectedComponent, cC C) := by
    rw [htwoE_eq, Finset.sum_add_distrib, ← Finset.mul_sum]; omega
  have htb' : m + X.card ≤ (univ.filter (fun v => f v ≠ v)).card + ∑ C : H.ConnectedComponent, isOdd C := by
    rw [← hodd_eq]
    exact htb
  have hodd_le_sum : ∑ C : H.ConnectedComponent, isOdd C ≤ ∑ C : H.ConnectedComponent, (compV C).card := by
    apply Finset.sum_le_sum; intro C _; dsimp only [isOdd]; split_ifs with h
    · rcases h with ⟨t, ht⟩; omega
    · omega
  rw [hsum_sub] at hsum_bound
  have hfinal : ∀ (a b c d e f0 g h : ℕ),
      a + c ≤ 3 * d →
      g = d + e →
      h ≤ e →
      6 * b ≤ 21 * (e - h) + 2 * c →
      g + d ≤ f0 + h →
      2 * (a + b + 2 * c) ≤ 7 * f0 := by
    intros; omega
  rw [htwoE_expand]
  exact hfinal twoEX (∑ C : H.ConnectedComponent, twoEC C) (∑ C : H.ConnectedComponent, cC C)
    X.card (∑ C : H.ConnectedComponent, (compV C).card) (univ.filter (fun v => f v ≠ v)).card m
    (∑ C : H.ConnectedComponent, isOdd C) hX_deg hm_eq hodd_le_sum hsum_bound htb'

private lemma dual_matching_7_2 {m : ℕ} (mult : Fin m → Fin m → ℕ)
    (hzero : ∀ i, mult i i = 0)
    (hsym : ∀ i j, mult i j = mult j i)
    (hdeg : ∀ i, ∑ j : Fin m, mult i j ≤ 3)
    (hnoC3 : ∀ i j k : Fin m, i ≠ j → j ≠ k → i ≠ k → mult i j + mult j k + mult i k ≤ 3) :
    ∃ f : Fin m → Fin m,
      (∀ v, f (f v) = v) ∧
      (∀ v, f v ≠ v → 0 < mult v (f v)) ∧
      (∀ g : Fin m → Fin m, (∀ v, g (g v) = v) → (∀ v, g v ≠ v → 0 < mult v (g v)) →
        (univ.filter (fun v => g v ≠ v)).card ≤ (univ.filter (fun v => f v ≠ v)).card) ∧
      2 * (∑ i : Fin m, ∑ j : Fin m, mult i j) ≤ 7 * (univ.filter (fun v => f v ≠ v)).card :=
  dual_matching_7_2_aux
    { Adj := fun i j => 0 < mult i j
      symm := ⟨fun i j h => by simpa [hsym i j] using h⟩
      loopless := ⟨fun i h => by rw [hzero i] at h; omega⟩ }
    mult (fun _ _ => Iff.rfl) hzero hsym hdeg hnoC3

/- ## Part 3: Product-space hitting bound for degree-3 vertices -/

private lemma card_filter_eq_on {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Finset ι) (g : ι → Fin 3) :
    3 ^ A.card * (univ.filter (fun ω : ι → Fin 3 => ∀ i ∈ A, ω i = g i)).card =
      3 ^ Fintype.card ι := by
  have hbij : (univ.filter (fun ω : ι → Fin 3 => ∀ i ∈ A, ω i = g i)).card =
      Fintype.card (↥(univ \ A) → Fin 3) := by
    rw [← Finset.card_univ]
    refine Finset.card_bij (fun ω _ x => ω x.val) ?_ ?_ ?_
    · intro _ _; exact mem_univ _
    · intro ω₁ h₁ ω₂ h₂ heq
      funext i
      by_cases hi : i ∈ A
      · rw [(mem_filter.mp h₁).2 i hi, (mem_filter.mp h₂).2 i hi]
      · exact congrFun heq ⟨i, mem_sdiff.mpr ⟨mem_univ _, hi⟩⟩
    · intro f _
      refine ⟨fun i => if hi : i ∈ A then g i else f ⟨i, mem_sdiff.mpr ⟨mem_univ _, hi⟩⟩,
        mem_filter.mpr ⟨mem_univ _, fun i hi => by simp [hi]⟩, ?_⟩
      funext ⟨i, hi⟩
      have hnot : i ∉ A := (mem_sdiff.mp hi).2
      simp [hnot]
  rw [hbij, Fintype.card_pi]
  simp only [Fintype.card_fin, Finset.prod_const, Finset.card_univ, Fintype.card_coe]
  rw [card_sdiff_of_subset (subset_univ A), Finset.card_univ, ← pow_add]
  congr 1
  have := A.card_le_univ
  omega

private lemma card_filter_eq_ne {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Finset ι) (b : ι) (hb : b ∉ A) (g : ι → Fin 3) :
    3 ^ (A.card + 1) * (univ.filter (fun ω : ι → Fin 3 => (∀ i ∈ A, ω i = g i) ∧ ω b ≠ g b)).card =
      2 * 3 ^ Fintype.card ι := by
  have hpart : (univ.filter (fun ω : ι → Fin 3 => ∀ i ∈ A, ω i = g i)).card =
      (univ.filter (fun ω : ι → Fin 3 => ∀ i ∈ insert b A, ω i = g i)).card +
      (univ.filter (fun ω : ι → Fin 3 => (∀ i ∈ A, ω i = g i) ∧ ω b ≠ g b)).card := by
    rw [← card_union_of_disjoint]
    · congr 1; ext ω; simp only [mem_filter, mem_univ, true_and, mem_union, mem_insert]
      constructor
      · intro h
        by_cases hwb : ω b = g b
        · exact Or.inl (fun i hi => by rcases hi with rfl | hiA; exact hwb; exact h i hiA)
        · exact Or.inr ⟨h, hwb⟩
      · rintro (h | ⟨h, _⟩)
        · exact fun i hi => h i (Or.inr hi)
        · exact h
    · rw [Finset.disjoint_left]; intro ω h1 h2
      exact (mem_filter.mp h2).2.2 ((mem_filter.mp h1).2 b (mem_insert_self _ _))
  have h1 := card_filter_eq_on A g
  have h2 := card_filter_eq_on (insert b A) g
  rw [card_insert_of_notMem hb] at h2
  have h3 : 3 ^ (A.card + 1) = 3 * 3 ^ A.card := by rw [pow_succ, mul_comm]
  rw [h3] at h2 ⊢
  have h4 := congrArg (fun t => 3 * 3 ^ A.card * t) hpart
  simp only [mul_add] at h4
  have h5 : 3 * 3 ^ A.card * (univ.filter (fun ω : ι → Fin 3 => ∀ i ∈ A, ω i = g i)).card =
      3 * 3 ^ Fintype.card ι := by
    rw [mul_assoc, h1]
  omega

set_option maxHeartbeats 1600000 in
private lemma local_hit_bound {n : ℕ} {G : SimpleGraph (Fin n)} (h4 : G.CliqueFree 4)
    (U : Finset (Finset (Fin n)))
    (hU_tri : ∀ T ∈ U, T ∈ G.cliqueFinset 3)
    (hU_disj : ∀ T₁ ∈ U, ∀ T₂ ∈ U, T₁ ≠ T₂ → Disjoint T₁ T₂)
    (pick : ↥U → Fin 3 → Fin n)
    (hpick_mem : ∀ T i, pick T i ∈ T.val)
    (hpick_inj : ∀ T, Function.Injective (pick T))
    (VM U0 : Finset (Fin n))
    (v a₁ b₁ a₂ b₂ a₃ b₃ : Fin n)
    (h1 : G.Adj v a₁ ∧ G.Adj v b₁ ∧ G.Adj a₁ b₁)
    (h2 : G.Adj v a₂ ∧ G.Adj v b₂ ∧ G.Adj a₂ b₂)
    (h3 : G.Adj v a₃ ∧ G.Adj v b₃ ∧ G.Adj a₃ b₃)
    (hcov : ∀ x ∈ ({a₁, b₁, a₂, b₂, a₃, b₃} : Finset (Fin n)),
      x ∈ VM ∨ x ∈ U0 ∨ ∃ T : ↥U, ∃ i : Fin 3, pick T i = x) :
    let X : (↥U → Fin 3) → Finset (Fin n) := fun ω =>
      VM ∪ (univ.image (fun T : ↥U => pick T (ω T)))
    let hit : (↥U → Fin 3) → Prop := fun ω =>
      (a₁ ∈ X ω ∨ b₁ ∈ X ω) ∧ (a₂ ∈ X ω ∨ b₂ ∈ X ω) ∧ (a₃ ∈ X ω ∨ b₃ ∈ X ω)
    let inc0 := (if a₁ ∈ U0 then 1 else 0) + (if b₁ ∈ U0 then 1 else 0) +
                (if a₂ ∈ U0 then 1 else 0) + (if b₂ ∈ U0 then 1 else 0) +
                (if a₃ ∈ U0 then 1 else 0) + (if b₃ ∈ U0 then 1 else 0)
    (inc0 = 0 → 2 * 3 ^ U.card ≤ 27 * (univ.filter (fun ω : ↥U → Fin 3 => hit ω)).card) ∧
    (inc0 = 1 → 3 ^ U.card ≤ 27 * (univ.filter (fun ω : ↥U → Fin 3 => hit ω)).card) := by
  intro X hit inc0
  -- Key K4-free properties:
  -- (a) If x, y ∈ {a₁..b₃} are distinct and in the same T ∈ U, then G.Adj x y.
  have hT_adj : ∀ (T : ↥U) (x y : Fin n), x ∈ T.val → y ∈ T.val → x ≠ y → G.Adj x y := by
    intro T x y hx hy hne
    have hcl := SimpleGraph.mem_cliqueFinset_iff.mp (hU_tri T.val T.property)
    exact hcl.1 hx hy hne
  -- (b) Every T ∈ U contains at most 2 vertices adjacent to v (else {v} ∪ T is a K_4!)
  have hT_le2 : ∀ (T : ↥U) (x y z : Fin n),
      G.Adj v x → G.Adj v y → G.Adj v z →
      x ∈ T.val → y ∈ T.val → z ∈ T.val → x = y ∨ x = z ∨ y = z := by
    intro T x y z hvx hvy hvz hx hy hz
    by_contra hne
    push Not at hne
    have hcl : G.IsNClique 4 ({v, x, y, z} : Finset (Fin n)) := by
      refine ⟨?_, ?_⟩
      · intro p hp q hq hpq
        simp only [mem_coe, mem_insert, mem_singleton] at hp hq
        rcases hp with rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl
        · exact (hpq rfl).elim
        · exact hvx
        · exact hvy
        · exact hvz
        · exact hvx.symm
        · exact (hpq rfl).elim
        · exact hT_adj T _ _ hx hy hne.1
        · exact hT_adj T _ _ hx hz hne.2.1
        · exact hvy.symm
        · exact hT_adj T _ _ hy hx hne.1.symm
        · exact (hpq rfl).elim
        · exact hT_adj T _ _ hy hz hne.2.2
        · exact hvz.symm
        · exact hT_adj T _ _ hz hx hne.2.1.symm
        · exact hT_adj T _ _ hz hy hne.2.2.symm
        · exact (hpq rfl).elim
      · rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
        · simp [hne.2.2]
        · simp [hne.1, hne.2.1]
        · simp [hvx.ne, hvy.ne, hvz.ne]
    exact h4 _ hcl
  -- (c) No K_4 on {v, w, x, y}
  have hnoK4 : ∀ (w x y : Fin n),
      G.Adj v w → G.Adj v x → G.Adj v y → G.Adj w x → G.Adj w y → G.Adj x y → False := by
    intro w x y hvw hvx hvy hwx hwy hxy
    have hcl : G.IsNClique 4 ({v, w, x, y} : Finset (Fin n)) := by
      refine ⟨?_, ?_⟩
      · intro p hp q hq hpq
        simp only [mem_coe, mem_insert, mem_singleton] at hp hq
        rcases hp with rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl
        · exact (hpq rfl).elim
        · exact hvw
        · exact hvx
        · exact hvy
        · exact hvw.symm
        · exact (hpq rfl).elim
        · exact hwx
        · exact hwy
        · exact hvx.symm
        · exact hwx.symm
        · exact (hpq rfl).elim
        · exact hxy
        · exact hvy.symm
        · exact hwy.symm
        · exact hxy.symm
        · exact (hpq rfl).elim
      · rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
        · simp [hxy.ne]
        · simp [hwx.ne, hwy.ne]
        · simp [hvw.ne, hvx.ne, hvy.ne]
    exact h4 _ hcl
  -- Define conflict relation: two vertices conflict if they are distinct and share a T ∈ U
  let conf : Fin n → Fin n → Prop := fun x y => x ≠ y ∧ ∃ T : ↥U, x ∈ T.val ∧ y ∈ T.val
  have hconf_sym : ∀ x y, conf x y → conf y x := fun x y ⟨hne, T, hx, hy⟩ => ⟨hne.symm, T, hy, hx⟩
  -- Every vertex in N(v) conflicts with at most ONE other vertex in N(v)!
  have hconf_uniq : ∀ x y z, G.Adj v x → G.Adj v y → G.Adj v z →
      conf x y → conf x z → y = z := by
    intro x y z hvx hvy hvz ⟨hxy, T1, hx1, hy1⟩ ⟨hxz, T2, hx2, hz2⟩
    have hTeq : T1 = T2 := by
      by_contra hne
      have hdisj := hU_disj T1.val T1.property T2.val T2.property (Subtype.coe_ne_coe.mpr hne)
      exact Finset.disjoint_left.mp hdisj hx1 hx2
    subst hTeq
    rcases hT_le2 T1 x y z hvx hvy hvz hx1 hy1 hz2 with h | h | h
    · exact (hxy h).elim
    · exact (hxz h).elim
    · exact h
  -- Helper: given a valid set C ⊆ {a₁..b₃} of size <= 3 with no conf and no U0, bound |hit|!
  have hcard_U : Fintype.card ↥U = U.card := Fintype.card_coe U
  -- For any x ∈ VM ∪ ⋃ U, either x ∈ VM or ∃! (T, i), pick T i = x
  have hpick_uniq : ∀ (T₁ T₂ : ↥U) (i₁ i₂ : Fin 3), pick T₁ i₁ = pick T₂ i₂ → T₁ = T₂ ∧ i₁ = i₂ := by
    intro T₁ T₂ i₁ i₂ heq
    have hTeq : T₁ = T₂ := by
      by_contra hne
      have hdisj := hU_disj T₁.val T₁.property T₂.val T₂.property (Subtype.coe_ne_coe.mpr hne)
      exact Finset.disjoint_left.mp hdisj (hpick_mem T₁ i₁) (heq ▸ hpick_mem T₂ i₂)
    subst hTeq
    exact ⟨rfl, hpick_inj T₁ heq⟩
  -- For any finite set C of vertices in {a₁..b₃} \ U0 with no internal conf:
  -- construct A_C ⊆ U and g_C : U → Fin 3 such that (∀ T ∈ A_C, ω T = g_C T) → ∀ x ∈ C, x ∈ X ω
  have hvalid_event : ∀ (C : Finset (Fin n)),
      (∀ x ∈ C, x ∈ ({a₁, b₁, a₂, b₂, a₃, b₃} : Finset (Fin n)) ∧ x ∉ U0) →
      (∀ x ∈ C, ∀ y ∈ C, ¬ conf x y) →
      ∃ (A : Finset ↥U) (g : ↥U → Fin 3),
        A.card ≤ C.card ∧
        (∀ x ∈ C, x ∈ VM → A.card + 1 ≤ C.card) ∧
        (∀ T ∈ A, ∃ x ∈ C, pick T (g T) = x) ∧
        (∀ ω : ↥U → Fin 3, (∀ T ∈ A, ω T = g T) → ∀ x ∈ C, x ∈ X ω) := by
    intro C hC hnoC
    let CU := C.filter (fun x => x ∉ VM)
    have hCU_ex : ∀ x ∈ CU, ∃ p : ↥U × Fin 3, pick p.1 p.2 = x := by
      intro x hx
      have hxC := (mem_filter.mp hx).1
      have hxnotVM := (mem_filter.mp hx).2
      rcases hcov x (hC x hxC).1 with hVM | hU0 | ⟨T, i, hi⟩
      · exact (hxnotVM hVM).elim
      · exact ((hC x hxC).2 hU0).elim
      · exact ⟨(T, i), hi⟩
    let A : Finset ↥U := univ.filter (fun T : ↥U => ∃ x ∈ CU, x ∈ T.val)
    have hA_uniq : ∀ T ∈ A, ∃ x ∈ CU, ∃ i : Fin 3, pick T i = x := by
      intro T hT
      obtain ⟨x, hxCU, hxT⟩ := (mem_filter.mp hT).2
      obtain ⟨⟨T', i⟩, hi⟩ := hCU_ex x hxCU
      have hTeq : T' = T := by
        by_contra hne
        have hdisj := hU_disj T'.val T'.property T.val T.property (Subtype.coe_ne_coe.mpr hne)
        exact Finset.disjoint_left.mp hdisj (hi ▸ hpick_mem T' i) hxT
      subst hTeq
      exact ⟨x, hxCU, i, hi⟩
    let g : ↥U → Fin 3 := fun T =>
      if hT : T ∈ A then Classical.choose (Classical.choose_spec (hA_uniq T hT)).2 else 0
    have hg_spec : ∀ T (hT : T ∈ A), ∃ x ∈ CU, pick T (g T) = x := by
      intro T hT
      dsimp only [g]; rw [dif_pos hT]
      exact ⟨Classical.choose (hA_uniq T hT), (Classical.choose_spec (hA_uniq T hT)).1,
        Classical.choose_spec (Classical.choose_spec (hA_uniq T hT)).2⟩
    have hA_le_CU : A.card ≤ CU.card := by
      refine Finset.card_le_card_of_injOn (fun T => if hT : T ∈ A then pick T (g T) else v) ?_ ?_
      · intro T hT
        rw [Finset.mem_coe] at hT ⊢
        dsimp only; rw [dif_pos hT]
        obtain ⟨x, hxCU, hpx⟩ := hg_spec T hT
        exact hpx ▸ hxCU
      · intro T₁ hT₁ T₂ hT₂ heq
        rw [Finset.mem_coe] at hT₁ hT₂
        dsimp only at heq; rw [dif_pos hT₁, dif_pos hT₂] at heq
        exact (hpick_uniq T₁ T₂ (g T₁) (g T₂) heq).1
    refine ⟨A, g, le_trans hA_le_CU (card_filter_le _ _), ?_, ?_, ?_⟩
    · intro x hxC hxVM
      have hsub : CU ⊆ C.erase x := fun y hy =>
        mem_erase.mpr ⟨fun h => (mem_filter.mp hy).2 (h ▸ hxVM), (mem_filter.mp hy).1⟩
      have h1 := Finset.card_le_card hsub
      rw [card_erase_of_mem hxC] at h1
      have hpos : 1 ≤ C.card := Finset.card_pos.mpr ⟨x, hxC⟩
      omega
    · intro T hT
      obtain ⟨x, hxCU, hpx⟩ := hg_spec T hT
      exact ⟨x, (mem_filter.mp hxCU).1, hpx⟩
    · intro ω hω x hxC
      by_cases hxVM : x ∈ VM
      · exact mem_union_left _ hxVM
      · have hxCU : x ∈ CU := mem_filter.mpr ⟨hxC, hxVM⟩
        obtain ⟨⟨T, i⟩, hi⟩ := hCU_ex x hxCU
        have hTA : T ∈ A := mem_filter.mpr ⟨mem_univ _, x, hxCU, hi ▸ hpick_mem T i⟩
        obtain ⟨y, hyCU, hpy⟩ := hg_spec T hTA
        have hxy : x = y := by
          by_contra hne
          exact hnoC x hxC y (mem_filter.mp hyCU).1
            ⟨hne, T, hi ▸ hpick_mem T i, hpy ▸ hpick_mem T (g T)⟩
        have hieq : i = g T := (hpick_uniq T T i (g T) (hi.trans (hxy.trans hpy.symm))).2
        refine mem_union_right _ (mem_image.mpr ⟨T, mem_univ _, ?_⟩)
        rw [hω T hTA, ← hieq, hi]
  -- Useful corollaries of hvalid_event:
  -- (1) Any valid hitting set C of size <= 3 gives 3^|U| <= 27 * |hit|
  have h1_of_valid : ∀ (C : Finset (Fin n)),
      C.card ≤ 3 →
      (∀ x ∈ C, x ∈ ({a₁, b₁, a₂, b₂, a₃, b₃} : Finset (Fin n)) ∧ x ∉ U0) →
      (∀ x ∈ C, ∀ y ∈ C, ¬ conf x y) →
      (a₁ ∈ C ∨ b₁ ∈ C) → (a₂ ∈ C ∨ b₂ ∈ C) → (a₃ ∈ C ∨ b₃ ∈ C) →
      3 ^ U.card ≤ 27 * (univ.filter (fun ω : ↥U → Fin 3 => hit ω)).card := by
    intro C hC3 hC hnoC hhit1 hhit2 hhit3
    obtain ⟨A, g, hAle, _, _, hAω⟩ := hvalid_event C hC hnoC
    have hsub : univ.filter (fun ω : ↥U → Fin 3 => ∀ T ∈ A, ω T = g T) ⊆
        univ.filter (fun ω : ↥U → Fin 3 => hit ω) := by
      intro ω hω
      refine mem_filter.mpr ⟨mem_univ _, ?_, ?_, ?_⟩
      · rcases hhit1 with h | h <;> [exact Or.inl (hAω ω (mem_filter.mp hω).2 _ h);
          exact Or.inr (hAω ω (mem_filter.mp hω).2 _ h)]
      · rcases hhit2 with h | h <;> [exact Or.inl (hAω ω (mem_filter.mp hω).2 _ h);
          exact Or.inr (hAω ω (mem_filter.mp hω).2 _ h)]
      · rcases hhit3 with h | h <;> [exact Or.inl (hAω ω (mem_filter.mp hω).2 _ h);
          exact Or.inr (hAω ω (mem_filter.mp hω).2 _ h)]
    have h1 := card_filter_eq_on A g
    rw [hcard_U] at h1
    have hle := Finset.card_le_card hsub
    have hpow : 3 ^ A.card ≤ 27 := by
      calc 3 ^ A.card ≤ 3 ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
        _ = 27 := by norm_num
    nlinarith
  -- (2) Any valid hitting set C with |C| <= 2 (or |C| <= 3 and C meets VM) gives 2 * 3^|U| <= 27 * |hit|
  have h2_of_small : ∀ (C : Finset (Fin n)),
      (C.card ≤ 2 ∨ (C.card ≤ 3 ∧ ∃ x ∈ C, x ∈ VM)) →
      (∀ x ∈ C, x ∈ ({a₁, b₁, a₂, b₂, a₃, b₃} : Finset (Fin n)) ∧ x ∉ U0) →
      (∀ x ∈ C, ∀ y ∈ C, ¬ conf x y) →
      (a₁ ∈ C ∨ b₁ ∈ C) → (a₂ ∈ C ∨ b₂ ∈ C) → (a₃ ∈ C ∨ b₃ ∈ C) →
      2 * 3 ^ U.card ≤ 27 * (univ.filter (fun ω : ↥U → Fin 3 => hit ω)).card := by
    intro C hCsmall hC hnoC hhit1 hhit2 hhit3
    obtain ⟨A, g, hAle, hAVM, _, hAω⟩ := hvalid_event C hC hnoC
    have hA2 : A.card ≤ 2 := by
      rcases hCsmall with h | ⟨h3, x, hxC, hxVM⟩
      · omega
      · have := hAVM x hxC hxVM; omega
    have hsub : univ.filter (fun ω : ↥U → Fin 3 => ∀ T ∈ A, ω T = g T) ⊆
        univ.filter (fun ω : ↥U → Fin 3 => hit ω) := by
      intro ω hω
      refine mem_filter.mpr ⟨mem_univ _, ?_, ?_, ?_⟩
      · rcases hhit1 with h | h <;> [exact Or.inl (hAω ω (mem_filter.mp hω).2 _ h);
          exact Or.inr (hAω ω (mem_filter.mp hω).2 _ h)]
      · rcases hhit2 with h | h <;> [exact Or.inl (hAω ω (mem_filter.mp hω).2 _ h);
          exact Or.inr (hAω ω (mem_filter.mp hω).2 _ h)]
      · rcases hhit3 with h | h <;> [exact Or.inl (hAω ω (mem_filter.mp hω).2 _ h);
          exact Or.inr (hAω ω (mem_filter.mp hω).2 _ h)]
    have h1 := card_filter_eq_on A g
    rw [hcard_U] at h1
    have hle := Finset.card_le_card hsub
    have hpow : 3 ^ A.card ≤ 9 := by
      calc 3 ^ A.card ≤ 3 ^ 2 := Nat.pow_le_pow_right (by omega) hA2
        _ = 9 := by norm_num
    nlinarith
  -- (3) Two valid hitting sets C₁, C₂ of size <= 3 with a conflicting pair x ∈ C₁, y ∈ C₂ give 2 * 3^|U| <= 27 * |hit|
  have h2_of_two : ∀ (C₁ C₂ : Finset (Fin n)),
      C₁.card ≤ 3 → C₂.card ≤ 3 →
      (∀ x ∈ C₁, x ∈ ({a₁, b₁, a₂, b₂, a₃, b₃} : Finset (Fin n)) ∧ x ∉ U0) →
      (∀ x ∈ C₂, x ∈ ({a₁, b₁, a₂, b₂, a₃, b₃} : Finset (Fin n)) ∧ x ∉ U0) →
      (∀ x ∈ C₁, ∀ y ∈ C₁, ¬ conf x y) →
      (∀ x ∈ C₂, ∀ y ∈ C₂, ¬ conf x y) →
      (a₁ ∈ C₁ ∨ b₁ ∈ C₁) → (a₂ ∈ C₁ ∨ b₂ ∈ C₁) → (a₃ ∈ C₁ ∨ b₃ ∈ C₁) →
      (a₁ ∈ C₂ ∨ b₁ ∈ C₂) → (a₂ ∈ C₂ ∨ b₂ ∈ C₂) → (a₃ ∈ C₂ ∨ b₃ ∈ C₂) →
      (∃ x ∈ C₁, ∃ y ∈ C₂, x ∉ VM ∧ y ∉ VM ∧ conf x y) →
      2 * 3 ^ U.card ≤ 27 * (univ.filter (fun ω : ↥U → Fin 3 => hit ω)).card := by
    intro C₁ C₂ hC₁3 hC₂3 hC₁ hC₂ hnoC₁ hnoC₂ h11 h12 h13 h21 h22 h23 ⟨x, hxC₁, y, hyC₂, hxVM, hyVM, hxy_conf⟩
    obtain ⟨A₁, g₁, hA₁le, _, hA₁p, hA₁ω⟩ := hvalid_event C₁ hC₁ hnoC₁
    obtain ⟨A₂, g₂, hA₂le, _, hA₂p, hA₂ω⟩ := hvalid_event C₂ hC₂ hnoC₂
    let E₁ := univ.filter (fun ω : ↥U → Fin 3 => ∀ T ∈ A₁, ω T = g₁ T)
    let E₂ := univ.filter (fun ω : ↥U → Fin 3 => ∀ T ∈ A₂, ω T = g₂ T)
    have hdisjE : Disjoint E₁ E₂ := by
      rw [Finset.disjoint_left]
      intro ω hω1 hω2
      obtain ⟨hxy_ne, T, hxT, hyT⟩ := hxy_conf
      have hxX := hA₁ω ω (mem_filter.mp hω1).2 x hxC₁
      have hyX := hA₂ω ω (mem_filter.mp hω2).2 y hyC₂
      rcases mem_union.mp hxX with h | hximg
      · exact hxVM h
      rcases mem_union.mp hyX with h | hyimg
      · exact hyVM h
      obtain ⟨T₁, _, hT₁eq⟩ := mem_image.mp hximg
      obtain ⟨T₂, _, hT₂eq⟩ := mem_image.mp hyimg
      have hT₁ : T₁ = T := by
        by_contra hne
        exact Finset.disjoint_left.mp (hU_disj T₁.val T₁.property T.val T.property (Subtype.coe_ne_coe.mpr hne))
          (hT₁eq ▸ hpick_mem T₁ (ω T₁)) hxT
      have hT₂ : T₂ = T := by
        by_contra hne
        exact Finset.disjoint_left.mp (hU_disj T₂.val T₂.property T.val T.property (Subtype.coe_ne_coe.mpr hne))
          (hT₂eq ▸ hpick_mem T₂ (ω T₂)) hyT
      subst hT₁; subst hT₂
      exact hxy_ne (hT₁eq.symm.trans hT₂eq)
    have hsub : E₁ ∪ E₂ ⊆ univ.filter (fun ω : ↥U → Fin 3 => hit ω) := by
      intro ω hω
      rcases mem_union.mp hω with hω1 | hω2
      · refine mem_filter.mpr ⟨mem_univ _, ?_, ?_, ?_⟩
        · rcases h11 with h | h <;> [exact Or.inl (hA₁ω ω (mem_filter.mp hω1).2 _ h);
            exact Or.inr (hA₁ω ω (mem_filter.mp hω1).2 _ h)]
        · rcases h12 with h | h <;> [exact Or.inl (hA₁ω ω (mem_filter.mp hω1).2 _ h);
            exact Or.inr (hA₁ω ω (mem_filter.mp hω1).2 _ h)]
        · rcases h13 with h | h <;> [exact Or.inl (hA₁ω ω (mem_filter.mp hω1).2 _ h);
            exact Or.inr (hA₁ω ω (mem_filter.mp hω1).2 _ h)]
      · refine mem_filter.mpr ⟨mem_univ _, ?_, ?_, ?_⟩
        · rcases h21 with h | h <;> [exact Or.inl (hA₂ω ω (mem_filter.mp hω2).2 _ h);
            exact Or.inr (hA₂ω ω (mem_filter.mp hω2).2 _ h)]
        · rcases h22 with h | h <;> [exact Or.inl (hA₂ω ω (mem_filter.mp hω2).2 _ h);
            exact Or.inr (hA₂ω ω (mem_filter.mp hω2).2 _ h)]
        · rcases h23 with h | h <;> [exact Or.inl (hA₂ω ω (mem_filter.mp hω2).2 _ h);
            exact Or.inr (hA₂ω ω (mem_filter.mp hω2).2 _ h)]
    have h1 := card_filter_eq_on A₁ g₁
    have h2 := card_filter_eq_on A₂ g₂
    rw [hcard_U] at h1 h2
    have hle := Finset.card_le_card hsub
    rw [card_union_of_disjoint hdisjE] at hle
    have hp1 : 3 ^ A₁.card ≤ 27 := le_trans (Nat.pow_le_pow_right (by omega) (show A₁.card ≤ 3 by omega)) (by norm_num)
    have hp2 : 3 ^ A₂.card ≤ 27 := le_trans (Nat.pow_le_pow_right (by omega) (show A₂.card ≤ 3 by omega)) (by norm_num)
    nlinarith
  -- Helper to pick a non-conflicting pair from two edges {x1,y1} and {x2,y2}
  have hpick_pair : ∀ (x₁ y₁ x₂ y₂ : Fin n),
      G.Adj v x₁ → G.Adj v y₁ → G.Adj v x₂ → G.Adj v y₂ → x₂ ≠ y₂ →
      ∃ z₁ ∈ ({x₁, y₁} : Finset (Fin n)), ∃ z₂ ∈ ({x₂, y₂} : Finset (Fin n)), ¬ conf z₁ z₂ := by
    intro x₁ y₁ x₂ y₂ hvx₁ _ hvx₂ hvy₂ hne2
    by_cases hc : conf x₁ x₂
    · refine ⟨x₁, by simp, y₂, by simp, fun hc2 => hne2 (hconf_uniq x₁ x₂ y₂ hvx₁ hvx₂ hvy₂ hc hc2)⟩
    · exact ⟨x₁, by simp, x₂, by simp, hc⟩
  -- Helper for Part (2) (inc0 = 1): given one fixed vertex w (outside U0) and two remaining pairs (p,q) and (r,s) (all outside U0)
  have hinc1_aux : ∀ (w p q r s : Fin n),
      G.Adj v w → G.Adj v p → G.Adj v q → G.Adj p q →
      G.Adj v r → G.Adj v s → G.Adj r s →
      ∃ C : Finset (Fin n), C ⊆ ({w, p, q, r, s} : Finset (Fin n)) ∧ C.card ≤ 3 ∧
        w ∈ C ∧ (p ∈ C ∨ q ∈ C) ∧ (r ∈ C ∨ s ∈ C) ∧ ∀ x ∈ C, ∀ y ∈ C, ¬ conf x y := by
    intro w p q r s hvw hvp hvq hpq hvr hvs hrs
    -- First check if {p,q} and {r,s} share a vertex!
    have hshare : ∀ (u x y : Fin n), G.Adj v u → G.Adj v x → G.Adj v y → G.Adj u x → G.Adj u y →
        ∃ C : Finset (Fin n), C ⊆ ({w, u, x, y} : Finset (Fin n)) ∧ C.card ≤ 3 ∧
          w ∈ C ∧ (u ∈ C ∨ x ∈ C) ∧ (u ∈ C ∨ y ∈ C) ∧ ∀ a ∈ C, ∀ b ∈ C, ¬ conf a b := by
      intro u x y hvu hvx hvy hux huy
      by_cases hwu : conf w u
      · -- w conflicts with u, so w cannot conflict with x or y! And x, y cannot conflict (else K4 on {v,u,x,y})!
        have hwx : ¬ conf w x := fun h => hux.ne (hconf_uniq w u x hvw hvu hvx hwu h)
        have hwy : ¬ conf w y := fun h => huy.ne (hconf_uniq w u y hvw hvu hvy hwu h)
        have hxy : ¬ conf x y := fun ⟨hne, T, hxT, hyT⟩ =>
          hnoK4 u x y hvu hvx hvy hux huy (hT_adj T x y hxT hyT hne)
        refine ⟨{w, x, y}, by intro a ha; simp only [mem_insert, mem_singleton] at ha ⊢; rcases ha with rfl | rfl | rfl | rfl | rfl <;> simp,
          le_trans (card_insert_le _ _) (Nat.succ_le_succ (card_le_two)),
          by simp, Or.inr (by simp), Or.inr (by simp), ?_⟩
        intro a ha b hb
        simp only [mem_insert, mem_singleton] at ha hb
        rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
        all_goals first | exact fun h => h.1 rfl | exact hwx | exact hwy | exact hxy | exact fun h => hwx (hconf_sym _ _ h) | exact fun h => hwy (hconf_sym _ _ h) | exact fun h => hxy (hconf_sym _ _ h)
      · refine ⟨{w, u}, by intro a ha; simp only [mem_insert, mem_singleton] at ha ⊢; rcases ha with rfl | rfl | rfl | rfl | rfl <;> simp,
          le_trans card_le_two (by omega), by simp, Or.inl (by simp), Or.inl (by simp), ?_⟩
        intro a ha b hb
        simp only [mem_insert, mem_singleton] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        all_goals first | exact fun h => h.1 rfl | exact hwu | exact fun h => hwu (hconf_sym _ _ h)
    by_cases hpr : p = r
    · subst hpr; obtain ⟨C, hCsub, hC3, hwC, h1C, h2C, hnoC⟩ := hshare p q s hvp hvq hvs hpq hrs
      exact ⟨C, Subset.trans hCsub (by intro a ha; simp only [mem_insert, mem_singleton] at ha ⊢; rcases ha with rfl | rfl | rfl | rfl | rfl <;> simp), hC3, hwC, h1C, h2C, hnoC⟩
    by_cases hps : p = s
    · subst hps; obtain ⟨C, hCsub, hC3, hwC, h1C, h2C, hnoC⟩ := hshare p q r hvp hvq hvr hpq hrs.symm
      exact ⟨C, Subset.trans hCsub (by intro a ha; simp only [mem_insert, mem_singleton] at ha ⊢; rcases ha with rfl | rfl | rfl | rfl | rfl <;> simp), hC3, hwC, h1C, h2C.symm, hnoC⟩
    by_cases hqr : q = r
    · subst hqr; obtain ⟨C, hCsub, hC3, hwC, h1C, h2C, hnoC⟩ := hshare q p s hvq hvp hvs hpq.symm hrs
      exact ⟨C, Subset.trans hCsub (by intro a ha; simp only [mem_insert, mem_singleton] at ha ⊢; rcases ha with rfl | rfl | rfl | rfl | rfl <;> simp), hC3, hwC, h1C.symm, h2C, hnoC⟩
    by_cases hqs : q = s
    · subst hqs; obtain ⟨C, hCsub, hC3, hwC, h1C, h2C, hnoC⟩ := hshare q p r hvq hvp hvr hpq.symm hrs.symm
      exact ⟨C, Subset.trans hCsub (by intro a ha; simp only [mem_insert, mem_singleton] at ha ⊢; rcases ha with rfl | rfl | rfl | rfl | rfl <;> simp), hC3, hwC, h1C.symm, h2C.symm, hnoC⟩
    -- Now {p, q} and {r, s} are disjoint! w conflicts with at most 1 of {p, q, r, s}.
    have hdisj_case : ∀ (x₁ y₁ x₂ y₂ : Fin n),
        G.Adj v x₁ → G.Adj v y₁ → G.Adj v x₂ → G.Adj v y₂ → x₁ ≠ y₁ → x₂ ≠ y₂ →
        ¬ conf w x₁ → ¬ conf w y₁ → ¬ conf w x₂ →
        ∃ C : Finset (Fin n), C ⊆ ({w, x₁, y₁, x₂, y₂} : Finset (Fin n)) ∧ C.card ≤ 3 ∧
          w ∈ C ∧ (x₁ ∈ C ∨ y₁ ∈ C) ∧ (x₂ ∈ C ∨ y₂ ∈ C) ∧ ∀ a ∈ C, ∀ b ∈ C, ¬ conf a b := by
      intro x₁ y₁ x₂ y₂ hvx₁ hvy₁ hvx₂ _ hne1 _ hwx₁ hwy₁ hwx₂
      by_cases hc : conf x₂ x₁
      · have hcy₁ : ¬ conf x₂ y₁ := fun h => hne1 (hconf_uniq x₂ x₁ y₁ hvx₂ hvx₁ hvy₁ hc h)
        refine ⟨{w, y₁, x₂}, by intro a ha; simp only [mem_insert, mem_singleton] at ha ⊢; rcases ha with rfl | rfl | rfl | rfl | rfl <;> simp,
          le_trans (card_insert_le _ _) (Nat.succ_le_succ card_le_two),
          by simp, Or.inr (by simp), Or.inl (by simp), ?_⟩
        intro a ha b hb; simp only [mem_insert, mem_singleton] at ha hb
        rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
        all_goals first | exact fun h => h.1 rfl | exact hwy₁ | exact hwx₂ | exact hcy₁ | exact fun h => hwy₁ (hconf_sym _ _ h) | exact fun h => hwx₂ (hconf_sym _ _ h) | exact fun h => hcy₁ (hconf_sym _ _ h)
      · refine ⟨{w, x₁, x₂}, by intro a ha; simp only [mem_insert, mem_singleton] at ha ⊢; rcases ha with rfl | rfl | rfl | rfl | rfl <;> simp,
          le_trans (card_insert_le _ _) (Nat.succ_le_succ card_le_two),
          by simp, Or.inl (by simp), Or.inl (by simp), ?_⟩
        intro a ha b hb; simp only [mem_insert, mem_singleton] at ha hb
        rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
        all_goals first | exact fun h => h.1 rfl | exact hwx₁ | exact hwx₂ | exact hc | exact fun h => hwx₁ (hconf_sym _ _ h) | exact fun h => hwx₂ (hconf_sym _ _ h) | exact fun h => hc (hconf_sym _ _ h)
    by_cases hwp : conf w p
    · have hwq : ¬ conf w q := fun h => hpq.ne (hconf_uniq w p q hvw hvp hvq hwp h)
      have hwr : ¬ conf w r := fun h => hpr (hconf_uniq w p r hvw hvp hvr hwp h)
      have hws : ¬ conf w s := fun h => hps (hconf_uniq w p s hvw hvp hvs hwp h)
      obtain ⟨C, hCsub, hC3, hwC, h1C, h2C, hnoC⟩ := hdisj_case r s q p hvr hvs hvq hvp hrs.ne hpq.ne.symm hwr hws hwq
      exact ⟨C, Subset.trans hCsub (by intro a ha; simp only [mem_insert, mem_singleton] at ha ⊢; rcases ha with rfl | rfl | rfl | rfl | rfl <;> simp), hC3, hwC, h2C.symm, h1C, hnoC⟩
    by_cases hwq : conf w q
    · have hwr : ¬ conf w r := fun h => hqr (hconf_uniq w q r hvw hvq hvr hwq h)
      have hws : ¬ conf w s := fun h => hqs (hconf_uniq w q s hvw hvq hvs hwq h)
      obtain ⟨C, hCsub, hC3, hwC, h1C, h2C, hnoC⟩ := hdisj_case r s p q hvr hvs hvp hvq hrs.ne hpq.ne hwr hws hwp
      exact ⟨C, Subset.trans hCsub (by intro a ha; simp only [mem_insert, mem_singleton] at ha ⊢; rcases ha with rfl | rfl | rfl | rfl | rfl <;> simp), hC3, hwC, h2C, h1C, hnoC⟩
    by_cases hwr : conf w r
    · have hws : ¬ conf w s := fun h => hrs.ne (hconf_uniq w r s hvw hvr hvs hwr h)
      obtain ⟨C, hCsub, hC3, hwC, h1C, h2C, hnoC⟩ := hdisj_case p q s r hvp hvq hvs hvr hpq.ne hrs.ne.symm hwp hwq hws
      exact ⟨C, Subset.trans hCsub (by intro a ha; simp only [mem_insert, mem_singleton] at ha ⊢; rcases ha with rfl | rfl | rfl | rfl | rfl <;> simp), hC3, hwC, h1C, h2C.symm, hnoC⟩
    · exact hdisj_case p q r s hvp hvq hvr hvs hpq.ne hrs.ne hwp hwq hwr
  constructor
  · -- Part 1: inc0 = 0
    intro hinc0
    have hnotU0 : ∀ x ∈ ({a₁, b₁, a₂, b₂, a₃, b₃} : Finset (Fin n)), x ∉ U0 := by
      intro x hx
      dsimp only [inc0] at hinc0
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> (split_ifs at hinc0 <;> omega)
    -- Case A: any two of the 3 pairs share a vertex -> valid hitting set of size <= 2!
    have hshare_inc0 : ∀ (u x y p q : Fin n),
        ({u, x, y, p, q} : Finset (Fin n)) ⊆ {a₁, b₁, a₂, b₂, a₃, b₃} →
        G.Adj v u → G.Adj v p → G.Adj v q → p ≠ q →
        (∀ C : Finset (Fin n), u ∈ C → (p ∈ C ∨ q ∈ C) →
          (a₁ ∈ C ∨ b₁ ∈ C) ∧ (a₂ ∈ C ∨ b₂ ∈ C) ∧ (a₃ ∈ C ∨ b₃ ∈ C)) →
        2 * 3 ^ U.card ≤ 27 * (univ.filter (fun ω : ↥U → Fin 3 => hit ω)).card := by
      intro u x y p q hsub hvu hvp hvq hpq hhits
      by_cases hup : conf u p
      · have huq : ¬ conf u q := fun h => hpq (hconf_uniq u p q hvu hvp hvq hup h)
        have hh := hhits {u, q} (by simp) (Or.inr (by simp))
        refine h2_of_small {u, q} (Or.inl card_le_two) ?_ ?_ hh.1 hh.2.1 hh.2.2
        · intro z hz; have hz' : z ∈ ({a₁, b₁, a₂, b₂, a₃, b₃} : Finset (Fin n)) :=
            hsub (by simp only [mem_insert, mem_singleton] at hz ⊢; tauto)
          exact ⟨hz', hnotU0 z hz'⟩
        · intro z₁ hz₁ z₂ hz₂; simp only [mem_insert, mem_singleton] at hz₁ hz₂
          rcases hz₁ with rfl | rfl <;> rcases hz₂ with rfl | rfl
          all_goals first | exact fun h => h.1 rfl | exact huq | exact fun h => huq (hconf_sym _ _ h)
      · have hh := hhits {u, p} (by simp) (Or.inl (by simp))
        refine h2_of_small {u, p} (Or.inl card_le_two) ?_ ?_ hh.1 hh.2.1 hh.2.2
        · intro z hz; have hz' : z ∈ ({a₁, b₁, a₂, b₂, a₃, b₃} : Finset (Fin n)) :=
            hsub (by simp only [mem_insert, mem_singleton] at hz ⊢; tauto)
          exact ⟨hz', hnotU0 z hz'⟩
        · intro z₁ hz₁ z₂ hz₂; simp only [mem_insert, mem_singleton] at hz₁ hz₂
          rcases hz₁ with rfl | rfl <;> rcases hz₂ with rfl | rfl
          all_goals first | exact fun h => h.1 rfl | exact hup | exact fun h => hup (hconf_sym _ _ h)
    by_cases h12 : a₁ = a₂ ∨ a₁ = b₂ ∨ b₁ = a₂ ∨ b₁ = b₂
    · rcases h12 with rfl | rfl | rfl | rfl
      · exact hshare_inc0 a₁ b₁ b₂ a₃ b₃ (by intro z hz; simp only [mem_insert, mem_singleton] at hz ⊢; rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> simp) h1.1 h3.1 h3.2.1 h3.2.2.ne
          (fun C hu h3C => ⟨Or.inl hu, Or.inl hu, h3C⟩)
      · exact hshare_inc0 a₁ b₁ a₂ a₃ b₃ (by intro z hz; simp only [mem_insert, mem_singleton] at hz ⊢; rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> simp) h1.1 h3.1 h3.2.1 h3.2.2.ne
          (fun C hu h3C => ⟨Or.inl hu, Or.inr hu, h3C⟩)
      · exact hshare_inc0 b₁ a₁ b₂ a₃ b₃ (by intro z hz; simp only [mem_insert, mem_singleton] at hz ⊢; rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> simp) h1.2.1 h3.1 h3.2.1 h3.2.2.ne
          (fun C hu h3C => ⟨Or.inr hu, Or.inl hu, h3C⟩)
      · exact hshare_inc0 b₁ a₁ a₂ a₃ b₃ (by intro z hz; simp only [mem_insert, mem_singleton] at hz ⊢; rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> simp) h1.2.1 h3.1 h3.2.1 h3.2.2.ne
          (fun C hu h3C => ⟨Or.inr hu, Or.inr hu, h3C⟩)
    by_cases h13 : a₁ = a₃ ∨ a₁ = b₃ ∨ b₁ = a₃ ∨ b₁ = b₃
    · rcases h13 with rfl | rfl | rfl | rfl
      · exact hshare_inc0 a₁ b₁ b₃ a₂ b₂ (by intro z hz; simp only [mem_insert, mem_singleton] at hz ⊢; rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> simp) h1.1 h2.1 h2.2.1 h2.2.2.ne
          (fun C hu h2C => ⟨Or.inl hu, h2C, Or.inl hu⟩)
      · exact hshare_inc0 a₁ b₁ a₃ a₂ b₂ (by intro z hz; simp only [mem_insert, mem_singleton] at hz ⊢; rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> simp) h1.1 h2.1 h2.2.1 h2.2.2.ne
          (fun C hu h2C => ⟨Or.inl hu, h2C, Or.inr hu⟩)
      · exact hshare_inc0 b₁ a₁ b₃ a₂ b₂ (by intro z hz; simp only [mem_insert, mem_singleton] at hz ⊢; rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> simp) h1.2.1 h2.1 h2.2.1 h2.2.2.ne
          (fun C hu h2C => ⟨Or.inr hu, h2C, Or.inl hu⟩)
      · exact hshare_inc0 b₁ a₁ a₃ a₂ b₂ (by intro z hz; simp only [mem_insert, mem_singleton] at hz ⊢; rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> simp) h1.2.1 h2.1 h2.2.1 h2.2.2.ne
          (fun C hu h2C => ⟨Or.inr hu, h2C, Or.inr hu⟩)
    by_cases h23 : a₂ = a₃ ∨ a₂ = b₃ ∨ b₂ = a₃ ∨ b₂ = b₃
    · rcases h23 with rfl | rfl | rfl | rfl
      · exact hshare_inc0 a₂ b₂ b₃ a₁ b₁ (by intro z hz; simp only [mem_insert, mem_singleton] at hz ⊢; rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> simp) h2.1 h1.1 h1.2.1 h1.2.2.ne
          (fun C hu h1C => ⟨h1C, Or.inl hu, Or.inl hu⟩)
      · exact hshare_inc0 a₂ b₂ a₃ a₁ b₁ (by intro z hz; simp only [mem_insert, mem_singleton] at hz ⊢; rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> simp) h2.1 h1.1 h1.2.1 h1.2.2.ne
          (fun C hu h1C => ⟨h1C, Or.inl hu, Or.inr hu⟩)
      · exact hshare_inc0 b₂ a₂ b₃ a₁ b₁ (by intro z hz; simp only [mem_insert, mem_singleton] at hz ⊢; rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> simp) h2.2.1 h1.1 h1.2.1 h1.2.2.ne
          (fun C hu h1C => ⟨h1C, Or.inr hu, Or.inl hu⟩)
      · exact hshare_inc0 b₂ a₂ a₃ a₁ b₁ (by intro z hz; simp only [mem_insert, mem_singleton] at hz ⊢; rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> simp) h2.2.1 h1.1 h1.2.1 h1.2.2.ne
          (fun C hu h1C => ⟨h1C, Or.inr hu, Or.inr hu⟩)
    -- Case B: all 6 vertices are distinct! Check if any of them is in VM!
    by_cases hVM : ∃ x ∈ ({a₁, b₁, a₂, b₂, a₃, b₃} : Finset (Fin n)), x ∈ VM
    · obtain ⟨x, hx6, hxVM⟩ := hVM
      have hVM_aux : ∀ (w p q r s : Fin n), w ∈ VM →
          ({w, p, q, r, s} : Finset (Fin n)) ⊆ {a₁, b₁, a₂, b₂, a₃, b₃} →
          G.Adj v w → G.Adj v p → G.Adj v q → G.Adj p q →
          G.Adj v r → G.Adj v s → G.Adj r s →
          (∀ C : Finset (Fin n), w ∈ C → (p ∈ C ∨ q ∈ C) → (r ∈ C ∨ s ∈ C) →
            (a₁ ∈ C ∨ b₁ ∈ C) ∧ (a₂ ∈ C ∨ b₂ ∈ C) ∧ (a₃ ∈ C ∨ b₃ ∈ C)) →
          2 * 3 ^ U.card ≤ 27 * (univ.filter (fun ω : ↥U → Fin 3 => hit ω)).card := by
        intro w p q r s hwVM hsub hvw hvp hvq hpq hvr hvs hrs hhits
        obtain ⟨C, hCsub, hC3, hwC, h1C, h2C, hnoC⟩ := hinc1_aux w p q r s hvw hvp hvq hpq hvr hvs hrs
        have hh := hhits C hwC h1C h2C
        refine h2_of_small C (Or.inr ⟨hC3, w, hwC, hwVM⟩) ?_ hnoC hh.1 hh.2.1 hh.2.2
        intro z hz; have hz' := hsub (hCsub hz); exact ⟨hz', hnotU0 z hz'⟩
      simp only [mem_insert, mem_singleton] at hx6
      rcases hx6 with hx | hx | hx | hx | hx | hx
      · rw [hx] at hxVM; exact hVM_aux a₁ a₂ b₂ a₃ b₃ hxVM (by intro z hz; simp only [mem_insert, mem_singleton] at hz ⊢; rcases hz with rfl | rfl | rfl | rfl | rfl <;> simp) h1.1 h2.1 h2.2.1 h2.2.2 h3.1 h3.2.1 h3.2.2
          (fun C hw h2C h3C => ⟨Or.inl hw, h2C, h3C⟩)
      · rw [hx] at hxVM; exact hVM_aux b₁ a₂ b₂ a₃ b₃ hxVM (by intro z hz; simp only [mem_insert, mem_singleton] at hz ⊢; rcases hz with rfl | rfl | rfl | rfl | rfl <;> simp) h1.2.1 h2.1 h2.2.1 h2.2.2 h3.1 h3.2.1 h3.2.2
          (fun C hw h2C h3C => ⟨Or.inr hw, h2C, h3C⟩)
      · rw [hx] at hxVM; exact hVM_aux a₂ a₁ b₁ a₃ b₃ hxVM (by intro z hz; simp only [mem_insert, mem_singleton] at hz ⊢; rcases hz with rfl | rfl | rfl | rfl | rfl <;> simp) h2.1 h1.1 h1.2.1 h1.2.2 h3.1 h3.2.1 h3.2.2
          (fun C hw h1C h3C => ⟨h1C, Or.inl hw, h3C⟩)
      · rw [hx] at hxVM; exact hVM_aux b₂ a₁ b₁ a₃ b₃ hxVM (by intro z hz; simp only [mem_insert, mem_singleton] at hz ⊢; rcases hz with rfl | rfl | rfl | rfl | rfl <;> simp) h2.2.1 h1.1 h1.2.1 h1.2.2 h3.1 h3.2.1 h3.2.2
          (fun C hw h1C h3C => ⟨h1C, Or.inr hw, h3C⟩)
      · rw [hx] at hxVM; exact hVM_aux a₃ a₁ b₁ a₂ b₂ hxVM (by intro z hz; simp only [mem_insert, mem_singleton] at hz ⊢; rcases hz with rfl | rfl | rfl | rfl | rfl <;> simp) h3.1 h1.1 h1.2.1 h1.2.2 h2.1 h2.2.1 h2.2.2
          (fun C hw h1C h2C => ⟨h1C, h2C, Or.inl hw⟩)
      · rw [hx] at hxVM; exact hVM_aux b₃ a₁ b₁ a₂ b₂ hxVM (by intro z hz; simp only [mem_insert, mem_singleton] at hz ⊢; rcases hz with rfl | rfl | rfl | rfl | rfl <;> simp) h3.2.1 h1.1 h1.2.1 h1.2.2 h2.1 h2.2.1 h2.2.2
          (fun C hw h1C h2C => ⟨h1C, h2C, Or.inr hw⟩)
    -- Case C: all 6 vertices are distinct and ALL are in ⋃ U (none in VM or U0)!
    push Not at hVM
    have hpair_same : ∀ (x₁ y₁ x₂ y₂ x₃ y₃ : Fin n),
        ({x₁, y₁, x₂, y₂, x₃, y₃} : Finset (Fin n)) ⊆ {a₁, b₁, a₂, b₂, a₃, b₃} →
        G.Adj v x₁ → G.Adj v y₁ → G.Adj v x₂ → G.Adj v y₂ → G.Adj v x₃ → G.Adj v y₃ →
        x₂ ≠ y₂ → x₃ ≠ y₃ →
        x₁ ≠ x₂ → x₁ ≠ y₂ → x₁ ≠ x₃ → x₁ ≠ y₃ →
        y₁ ≠ x₂ → y₁ ≠ y₂ → y₁ ≠ x₃ → y₁ ≠ y₃ →
        conf x₁ y₁ →
        (∀ C : Finset (Fin n), (x₁ ∈ C ∨ y₁ ∈ C) → (x₂ ∈ C ∨ y₂ ∈ C) → (x₃ ∈ C ∨ y₃ ∈ C) →
          (a₁ ∈ C ∨ b₁ ∈ C) ∧ (a₂ ∈ C ∨ b₂ ∈ C) ∧ (a₃ ∈ C ∨ b₃ ∈ C)) →
        2 * 3 ^ U.card ≤ 27 * (univ.filter (fun ω : ↥U → Fin 3 => hit ω)).card := by
      intro x₁ y₁ x₂ y₂ x₃ y₃ hsub hvx₁ hvy₁ hvx₂ hvy₂ hvx₃ hvy₃ hne2 hne3
        h1x2 h1y2 h1x3 h1y3 h2x2 h2y2 h2x3 h2y3 hconf1 hhits
      obtain ⟨z₂, hz₂, z₃, hz₃, hno23⟩ := hpick_pair x₂ y₂ x₃ y₃ hvx₂ hvy₂ hvx₃ hvy₃ hne3
      have hz₂_adj : G.Adj v z₂ := by simp at hz₂; rcases hz₂ with rfl | rfl <;> assumption
      have hz₃_adj : G.Adj v z₃ := by simp at hz₃; rcases hz₃ with rfl | rfl <;> assumption
      have hno_x₁ : ∀ z, G.Adj v z → z ≠ y₁ → ¬ conf x₁ z := fun z hvz hzy hc =>
        hzy (hconf_uniq x₁ y₁ z hvx₁ hvy₁ hvz hconf1 hc).symm
      have hno_y₁ : ∀ z, G.Adj v z → z ≠ x₁ → ¬ conf y₁ z := fun z hvz hzx hc =>
        hzx (hconf_uniq y₁ x₁ z hvy₁ hvx₁ hvz (hconf_sym _ _ hconf1) hc).symm
      have hz₂_ney₁ : z₂ ≠ y₁ := by simp at hz₂; rcases hz₂ with rfl | rfl <;> exact Ne.symm ‹_›
      have hz₃_ney₁ : z₃ ≠ y₁ := by simp at hz₃; rcases hz₃ with rfl | rfl <;> exact Ne.symm ‹_›
      have hz₂_nex₁ : z₂ ≠ x₁ := by simp at hz₂; rcases hz₂ with rfl | rfl <;> exact Ne.symm ‹_›
      have hz₃_nex₁ : z₃ ≠ x₁ := by simp at hz₃; rcases hz₃ with rfl | rfl <;> exact Ne.symm ‹_›
      have hh1 := hhits {x₁, z₂, z₃} (Or.inl (by simp))
        (by simp at hz₂; rcases hz₂ with rfl | rfl <;> simp)
        (by simp at hz₃; rcases hz₃ with rfl | rfl <;> simp)
      have hh2 := hhits {y₁, z₂, z₃} (Or.inr (by simp))
        (by simp at hz₂; rcases hz₂ with rfl | rfl <;> simp)
        (by simp at hz₃; rcases hz₃ with rfl | rfl <;> simp)
      refine h2_of_two {x₁, z₂, z₃} {y₁, z₂, z₃}
        (le_trans (card_insert_le _ _) (Nat.succ_le_succ card_le_two))
        (le_trans (card_insert_le _ _) (Nat.succ_le_succ card_le_two))
        ?_ ?_ ?_ ?_ hh1.1 hh1.2.1 hh1.2.2 hh2.1 hh2.2.1 hh2.2.2
        ⟨x₁, by simp, y₁, by simp, hVM x₁ (hsub (by simp)), hVM y₁ (hsub (by simp)), hconf1⟩
      · intro z hz; have hz' : z ∈ ({a₁, b₁, a₂, b₂, a₃, b₃} : Finset (Fin n)) :=
          hsub (by simp only [mem_insert, mem_singleton] at hz hz₂ hz₃ ⊢; rcases hz with rfl | rfl | rfl <;> (try rcases hz₂ with rfl | rfl) <;> (try rcases hz₃ with rfl | rfl) <;> simp)
        exact ⟨hz', hnotU0 z hz'⟩
      · intro z hz; have hz' : z ∈ ({a₁, b₁, a₂, b₂, a₃, b₃} : Finset (Fin n)) :=
          hsub (by simp only [mem_insert, mem_singleton] at hz hz₂ hz₃ ⊢; rcases hz with rfl | rfl | rfl <;> (try rcases hz₂ with rfl | rfl) <;> (try rcases hz₃ with rfl | rfl) <;> simp)
        exact ⟨hz', hnotU0 z hz'⟩
      · intro u hu w hw; simp only [mem_insert, mem_singleton] at hu hw
        rcases hu with hu | hu | hu <;> rcases hw with hw | hw | hw <;> rw [hu, hw]
        · exact fun h => h.1 rfl
        · exact hno_x₁ z₂ hz₂_adj hz₂_ney₁
        · exact hno_x₁ z₃ hz₃_adj hz₃_ney₁
        · exact fun h => hno_x₁ z₂ hz₂_adj hz₂_ney₁ (hconf_sym _ _ h)
        · exact fun h => h.1 rfl
        · exact hno23
        · exact fun h => hno_x₁ z₃ hz₃_adj hz₃_ney₁ (hconf_sym _ _ h)
        · exact fun h => hno23 (hconf_sym _ _ h)
        · exact fun h => h.1 rfl
      · intro u hu w hw; simp only [mem_insert, mem_singleton] at hu hw
        rcases hu with hu | hu | hu <;> rcases hw with hw | hw | hw <;> rw [hu, hw]
        · exact fun h => h.1 rfl
        · exact hno_y₁ z₂ hz₂_adj hz₂_nex₁
        · exact hno_y₁ z₃ hz₃_adj hz₃_nex₁
        · exact fun h => hno_y₁ z₂ hz₂_adj hz₂_nex₁ (hconf_sym _ _ h)
        · exact fun h => h.1 rfl
        · exact hno23
        · exact fun h => hno_y₁ z₃ hz₃_adj hz₃_nex₁ (hconf_sym _ _ h)
        · exact fun h => hno23 (hconf_sym _ _ h)
        · exact fun h => h.1 rfl
    -- Subcase C1: some pair has an internal conflict
    by_cases hc1 : conf a₁ b₁
    · exact hpair_same a₁ b₁ a₂ b₂ a₃ b₃ (Subset.refl _) h1.1 h1.2.1 h2.1 h2.2.1 h3.1 h3.2.1
        h2.2.2.ne h3.2.2.ne (fun h => h12 (Or.inl h)) (fun h => h12 (Or.inr (Or.inl h)))
        (fun h => h13 (Or.inl h)) (fun h => h13 (Or.inr (Or.inl h)))
        (fun h => h12 (Or.inr (Or.inr (Or.inl h)))) (fun h => h12 (Or.inr (Or.inr (Or.inr h))))
        (fun h => h13 (Or.inr (Or.inr (Or.inl h)))) (fun h => h13 (Or.inr (Or.inr (Or.inr h))))
        hc1 (fun _ x y z => ⟨x, y, z⟩)
    by_cases hc2 : conf a₂ b₂
    · exact hpair_same a₂ b₂ a₁ b₁ a₃ b₃ (by intro z hz; simp only [mem_insert, mem_singleton] at hz ⊢; rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> simp) h2.1 h2.2.1 h1.1 h1.2.1 h3.1 h3.2.1
        h1.2.2.ne h3.2.2.ne (fun h => h12 (Or.inl h.symm)) (fun h => h12 (Or.inr (Or.inr (Or.inl h.symm))))
        (fun h => h23 (Or.inl h)) (fun h => h23 (Or.inr (Or.inl h)))
        (fun h => h12 (Or.inr (Or.inl h.symm))) (fun h => h12 (Or.inr (Or.inr (Or.inr h.symm))))
        (fun h => h23 (Or.inr (Or.inr (Or.inl h)))) (fun h => h23 (Or.inr (Or.inr (Or.inr h))))
        hc2 (fun _ y x z => ⟨x, y, z⟩)
    by_cases hc3 : conf a₃ b₃
    · exact hpair_same a₃ b₃ a₁ b₁ a₂ b₂ (by intro z hz; simp only [mem_insert, mem_singleton] at hz ⊢; rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> simp) h3.1 h3.2.1 h1.1 h1.2.1 h2.1 h2.2.1
        h1.2.2.ne h2.2.2.ne (fun h => h13 (Or.inl h.symm)) (fun h => h13 (Or.inr (Or.inr (Or.inl h.symm))))
        (fun h => h23 (Or.inl h.symm)) (fun h => h23 (Or.inr (Or.inr (Or.inl h.symm))))
        (fun h => h13 (Or.inr (Or.inl h.symm))) (fun h => h13 (Or.inr (Or.inr (Or.inr h.symm))))
        (fun h => h23 (Or.inr (Or.inl h.symm))) (fun h => h23 (Or.inr (Or.inr (Or.inr h.symm))))
        hc3 (fun _ z x y => ⟨x, y, z⟩)
    -- Subcase C2: some cross-pair conflict exists!
    have hcross_aux : ∀ (x₁ y₁ x₂ y₂ x₃ y₃ : Fin n),
        ({x₁, y₁, x₂, y₂, x₃, y₃} : Finset (Fin n)) ⊆ {a₁, b₁, a₂, b₂, a₃, b₃} →
        G.Adj v x₁ → G.Adj v y₁ → G.Adj v x₂ → G.Adj v y₂ → G.Adj v x₃ → G.Adj v y₃ →
        x₁ ≠ y₁ → x₂ ≠ y₂ → x₃ ≠ y₃ →
        x₁ ≠ x₂ → x₁ ≠ y₂ → x₁ ≠ x₃ → x₁ ≠ y₃ →
        y₁ ≠ x₂ → y₁ ≠ y₂ → y₁ ≠ x₃ → y₁ ≠ y₃ →
        x₂ ≠ x₃ → x₂ ≠ y₃ → y₂ ≠ x₃ → y₂ ≠ y₃ →
        conf x₁ x₂ →
        (∀ C : Finset (Fin n), (x₁ ∈ C ∨ y₁ ∈ C) → (x₂ ∈ C ∨ y₂ ∈ C) → (x₃ ∈ C ∨ y₃ ∈ C) →
          (a₁ ∈ C ∨ b₁ ∈ C) ∧ (a₂ ∈ C ∨ b₂ ∈ C) ∧ (a₃ ∈ C ∨ b₃ ∈ C)) →
        2 * 3 ^ U.card ≤ 27 * (univ.filter (fun ω : ↥U → Fin 3 => hit ω)).card := by
      intro x₁ y₁ x₂ y₂ x₃ y₃ hsub hvx₁ hvy₁ hvx₂ hvy₂ hvx₃ hvy₃ hne1 hne2 hne3
        h1x2 h1y2 h1x3 h1y3 h2x2 h2y2 h2x3 h2y3 hx2x3 hx2y3 hy2x3 hy2y3 hc12 hhits
      have hno_x₁ : ∀ z, G.Adj v z → z ≠ x₂ → ¬ conf x₁ z := fun z hvz hzx hc =>
        hzx (hconf_uniq x₁ x₂ z hvx₁ hvx₂ hvz hc12 hc).symm
      have hno_x₂ : ∀ z, G.Adj v z → z ≠ x₁ → ¬ conf x₂ z := fun z hvz hzx hc =>
        hzx (hconf_uniq x₂ x₁ z hvx₂ hvx₁ hvz (hconf_sym _ _ hc12) hc).symm
      -- Pick z₃ ∈ {x₃, y₃} not conflicting with y₂, and w₃ ∈ {x₃, y₃} not conflicting with y₁!
      have hex_z₃ : ∃ z₃ ∈ ({x₃, y₃} : Finset (Fin n)), ¬ conf y₂ z₃ := by
        by_cases h : conf y₂ x₃
        · exact ⟨y₃, by simp, fun h2 => hne3 (hconf_uniq y₂ x₃ y₃ hvy₂ hvx₃ hvy₃ h h2)⟩
        · exact ⟨x₃, by simp, h⟩
      have hex_w₃ : ∃ w₃ ∈ ({x₃, y₃} : Finset (Fin n)), ¬ conf y₁ w₃ := by
        by_cases h : conf y₁ x₃
        · exact ⟨y₃, by simp, fun h2 => hne3 (hconf_uniq y₁ x₃ y₃ hvy₁ hvx₃ hvy₃ h h2)⟩
        · exact ⟨x₃, by simp, h⟩
      obtain ⟨z₃, hz₃, hnoy₂z₃⟩ := hex_z₃
      obtain ⟨w₃, hw₃, hnoy₁w₃⟩ := hex_w₃
      have hz₃_adj : G.Adj v z₃ := by simp at hz₃; rcases hz₃ with rfl | rfl <;> assumption
      have hw₃_adj : G.Adj v w₃ := by simp at hw₃; rcases hw₃ with rfl | rfl <;> assumption
      have hz₃_nex₂ : z₃ ≠ x₂ := by simp at hz₃; rcases hz₃ with rfl | rfl <;> exact Ne.symm ‹_›
      have hw₃_nex₁ : w₃ ≠ x₁ := by simp at hw₃; rcases hw₃ with rfl | rfl <;> exact Ne.symm ‹_›
      have hh1 := hhits {x₁, y₂, z₃} (Or.inl (by simp)) (Or.inr (by simp))
        (by simp at hz₃; rcases hz₃ with rfl | rfl <;> simp)
      have hh2 := hhits {y₁, x₂, w₃} (Or.inr (by simp)) (Or.inl (by simp))
        (by simp at hw₃; rcases hw₃ with rfl | rfl <;> simp)
      refine h2_of_two {x₁, y₂, z₃} {y₁, x₂, w₃}
        (le_trans (card_insert_le _ _) (Nat.succ_le_succ card_le_two))
        (le_trans (card_insert_le _ _) (Nat.succ_le_succ card_le_two))
        ?_ ?_ ?_ ?_ hh1.1 hh1.2.1 hh1.2.2 hh2.1 hh2.2.1 hh2.2.2
        ⟨x₁, by simp, x₂, by simp, hVM x₁ (hsub (by simp)), hVM x₂ (hsub (by simp)), hc12⟩
      · intro z hz; have hz' : z ∈ ({a₁, b₁, a₂, b₂, a₃, b₃} : Finset (Fin n)) :=
          hsub (by simp only [mem_insert, mem_singleton] at hz hz₃ ⊢; rcases hz with rfl | rfl | rfl <;> (try rcases hz₃ with rfl | rfl) <;> simp)
        exact ⟨hz', hnotU0 z hz'⟩
      · intro z hz; have hz' : z ∈ ({a₁, b₁, a₂, b₂, a₃, b₃} : Finset (Fin n)) :=
          hsub (by simp only [mem_insert, mem_singleton] at hz hw₃ ⊢; rcases hz with rfl | rfl | rfl <;> (try rcases hw₃ with rfl | rfl) <;> simp)
        exact ⟨hz', hnotU0 z hz'⟩
      · intro u hu w hw; simp only [mem_insert, mem_singleton] at hu hw
        rcases hu with hu | hu | hu <;> rcases hw with hw | hw | hw <;> rw [hu, hw]
        · exact fun h => h.1 rfl
        · exact hno_x₁ y₂ hvy₂ hne2.symm
        · exact hno_x₁ z₃ hz₃_adj hz₃_nex₂
        · exact fun h => hno_x₁ y₂ hvy₂ hne2.symm (hconf_sym _ _ h)
        · exact fun h => h.1 rfl
        · exact hnoy₂z₃
        · exact fun h => hno_x₁ z₃ hz₃_adj hz₃_nex₂ (hconf_sym _ _ h)
        · exact fun h => hnoy₂z₃ (hconf_sym _ _ h)
        · exact fun h => h.1 rfl
      · intro u hu w hw; simp only [mem_insert, mem_singleton] at hu hw
        rcases hu with hu | hu | hu <;> rcases hw with hw | hw | hw <;> rw [hu, hw]
        · exact fun h => h.1 rfl
        · exact fun h => hno_x₂ y₁ hvy₁ hne1.symm (hconf_sym _ _ h)
        · exact hnoy₁w₃
        · exact hno_x₂ y₁ hvy₁ hne1.symm
        · exact fun h => h.1 rfl
        · exact hno_x₂ w₃ hw₃_adj hw₃_nex₁
        · exact fun h => hnoy₁w₃ (hconf_sym _ _ h)
        · exact fun h => hno_x₂ w₃ hw₃_adj hw₃_nex₁ (hconf_sym _ _ h)
        · exact fun h => h.1 rfl
    by_cases hca1a2 : conf a₁ a₂
    · exact hcross_aux a₁ b₁ a₂ b₂ a₃ b₃ (Subset.refl _) h1.1 h1.2.1 h2.1 h2.2.1 h3.1 h3.2.1
        h1.2.2.ne h2.2.2.ne h3.2.2.ne
        (fun h => h12 (Or.inl h)) (fun h => h12 (Or.inr (Or.inl h)))
        (fun h => h13 (Or.inl h)) (fun h => h13 (Or.inr (Or.inl h)))
        (fun h => h12 (Or.inr (Or.inr (Or.inl h)))) (fun h => h12 (Or.inr (Or.inr (Or.inr h))))
        (fun h => h13 (Or.inr (Or.inr (Or.inl h)))) (fun h => h13 (Or.inr (Or.inr (Or.inr h))))
        (fun h => h23 (Or.inl h)) (fun h => h23 (Or.inr (Or.inl h)))
        (fun h => h23 (Or.inr (Or.inr (Or.inl h)))) (fun h => h23 (Or.inr (Or.inr (Or.inr h))))
        hca1a2 (fun _ x y z => ⟨x, y, z⟩)
    by_cases hca1b2 : conf a₁ b₂
    · exact hcross_aux a₁ b₁ b₂ a₂ a₃ b₃ (by intro z hz; simp only [mem_insert, mem_singleton] at hz ⊢; rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> simp) h1.1 h1.2.1 h2.2.1 h2.1 h3.1 h3.2.1
        h1.2.2.ne h2.2.2.ne.symm h3.2.2.ne
        (fun h => h12 (Or.inr (Or.inl h))) (fun h => h12 (Or.inl h))
        (fun h => h13 (Or.inl h)) (fun h => h13 (Or.inr (Or.inl h)))
        (fun h => h12 (Or.inr (Or.inr (Or.inr h)))) (fun h => h12 (Or.inr (Or.inr (Or.inl h))))
        (fun h => h13 (Or.inr (Or.inr (Or.inl h)))) (fun h => h13 (Or.inr (Or.inr (Or.inr h))))
        (fun h => h23 (Or.inr (Or.inr (Or.inl h)))) (fun h => h23 (Or.inr (Or.inr (Or.inr h))))
        (fun h => h23 (Or.inl h)) (fun h => h23 (Or.inr (Or.inl h)))
        hca1b2 (fun _ x y z => ⟨x, y.symm, z⟩)
    by_cases hcb1a2 : conf b₁ a₂
    · exact hcross_aux b₁ a₁ a₂ b₂ a₃ b₃ (by intro z hz; simp only [mem_insert, mem_singleton] at hz ⊢; rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> simp) h1.2.1 h1.1 h2.1 h2.2.1 h3.1 h3.2.1
        h1.2.2.ne.symm h2.2.2.ne h3.2.2.ne
        (fun h => h12 (Or.inr (Or.inr (Or.inl h)))) (fun h => h12 (Or.inr (Or.inr (Or.inr h))))
        (fun h => h13 (Or.inr (Or.inr (Or.inl h)))) (fun h => h13 (Or.inr (Or.inr (Or.inr h))))
        (fun h => h12 (Or.inl h)) (fun h => h12 (Or.inr (Or.inl h)))
        (fun h => h13 (Or.inl h)) (fun h => h13 (Or.inr (Or.inl h)))
        (fun h => h23 (Or.inl h)) (fun h => h23 (Or.inr (Or.inl h)))
        (fun h => h23 (Or.inr (Or.inr (Or.inl h)))) (fun h => h23 (Or.inr (Or.inr (Or.inr h))))
        hcb1a2 (fun _ x y z => ⟨x.symm, y, z⟩)
    by_cases hcb1b2 : conf b₁ b₂
    · exact hcross_aux b₁ a₁ b₂ a₂ a₃ b₃ (by intro z hz; simp only [mem_insert, mem_singleton] at hz ⊢; rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> simp) h1.2.1 h1.1 h2.2.1 h2.1 h3.1 h3.2.1
        h1.2.2.ne.symm h2.2.2.ne.symm h3.2.2.ne
        (fun h => h12 (Or.inr (Or.inr (Or.inr h)))) (fun h => h12 (Or.inr (Or.inr (Or.inl h))))
        (fun h => h13 (Or.inr (Or.inr (Or.inl h)))) (fun h => h13 (Or.inr (Or.inr (Or.inr h))))
        (fun h => h12 (Or.inr (Or.inl h))) (fun h => h12 (Or.inl h))
        (fun h => h13 (Or.inl h)) (fun h => h13 (Or.inr (Or.inl h)))
        (fun h => h23 (Or.inr (Or.inr (Or.inl h)))) (fun h => h23 (Or.inr (Or.inr (Or.inr h))))
        (fun h => h23 (Or.inl h)) (fun h => h23 (Or.inr (Or.inl h)))
        hcb1b2 (fun _ x y z => ⟨x.symm, y.symm, z⟩)
    -- Also check conflicts with a₃, b₃: actually we only need that T(a₁), T(b₁), T(a₂), T(b₂), T(a₃) are distinct!
    by_cases hca1a3 : conf a₁ a₃
    · exact hcross_aux a₁ b₁ a₃ b₃ a₂ b₂ (by intro z hz; simp only [mem_insert, mem_singleton] at hz ⊢; rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> simp) h1.1 h1.2.1 h3.1 h3.2.1 h2.1 h2.2.1
        h1.2.2.ne h3.2.2.ne h2.2.2.ne
        (fun h => h13 (Or.inl h)) (fun h => h13 (Or.inr (Or.inl h)))
        (fun h => h12 (Or.inl h)) (fun h => h12 (Or.inr (Or.inl h)))
        (fun h => h13 (Or.inr (Or.inr (Or.inl h)))) (fun h => h13 (Or.inr (Or.inr (Or.inr h))))
        (fun h => h12 (Or.inr (Or.inr (Or.inl h)))) (fun h => h12 (Or.inr (Or.inr (Or.inr h))))
        (fun h => h23 (Or.inl h.symm)) (fun h => h23 (Or.inr (Or.inr (Or.inl h.symm))))
        (fun h => h23 (Or.inr (Or.inl h.symm))) (fun h => h23 (Or.inr (Or.inr (Or.inr h.symm))))
        hca1a3 (fun _ x z y => ⟨x, y, z⟩)
    by_cases hcb1a3 : conf b₁ a₃
    · exact hcross_aux b₁ a₁ a₃ b₃ a₂ b₂ (by intro z hz; simp only [mem_insert, mem_singleton] at hz ⊢; rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> simp) h1.2.1 h1.1 h3.1 h3.2.1 h2.1 h2.2.1
        h1.2.2.ne.symm h3.2.2.ne h2.2.2.ne
        (fun h => h13 (Or.inr (Or.inr (Or.inl h)))) (fun h => h13 (Or.inr (Or.inr (Or.inr h))))
        (fun h => h12 (Or.inr (Or.inr (Or.inl h)))) (fun h => h12 (Or.inr (Or.inr (Or.inr h))))
        (fun h => h13 (Or.inl h)) (fun h => h13 (Or.inr (Or.inl h)))
        (fun h => h12 (Or.inl h)) (fun h => h12 (Or.inr (Or.inl h)))
        (fun h => h23 (Or.inl h.symm)) (fun h => h23 (Or.inr (Or.inr (Or.inl h.symm))))
        (fun h => h23 (Or.inr (Or.inl h.symm))) (fun h => h23 (Or.inr (Or.inr (Or.inr h.symm))))
        hcb1a3 (fun _ x z y => ⟨x.symm, y, z⟩)
    by_cases hca2a3 : conf a₂ a₃
    · exact hcross_aux a₂ b₂ a₃ b₃ a₁ b₁ (by intro z hz; simp only [mem_insert, mem_singleton] at hz ⊢; rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> simp) h2.1 h2.2.1 h3.1 h3.2.1 h1.1 h1.2.1
        h2.2.2.ne h3.2.2.ne h1.2.2.ne
        (fun h => h23 (Or.inl h)) (fun h => h23 (Or.inr (Or.inl h)))
        (fun h => h12 (Or.inl h.symm)) (fun h => h12 (Or.inr (Or.inr (Or.inl h.symm))))
        (fun h => h23 (Or.inr (Or.inr (Or.inl h)))) (fun h => h23 (Or.inr (Or.inr (Or.inr h))))
        (fun h => h12 (Or.inr (Or.inl h.symm))) (fun h => h12 (Or.inr (Or.inr (Or.inr h.symm))))
        (fun h => h13 (Or.inl h.symm)) (fun h => h13 (Or.inr (Or.inr (Or.inl h.symm))))
        (fun h => h13 (Or.inr (Or.inl h.symm))) (fun h => h13 (Or.inr (Or.inr (Or.inr h.symm))))
        hca2a3 (fun _ y z x => ⟨x, y, z⟩)
    by_cases hcb2a3 : conf b₂ a₃
    · exact hcross_aux b₂ a₂ a₃ b₃ a₁ b₁ (by intro z hz; simp only [mem_insert, mem_singleton] at hz ⊢; rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> simp) h2.2.1 h2.1 h3.1 h3.2.1 h1.1 h1.2.1
        h2.2.2.ne.symm h3.2.2.ne h1.2.2.ne
        (fun h => h23 (Or.inr (Or.inr (Or.inl h)))) (fun h => h23 (Or.inr (Or.inr (Or.inr h))))
        (fun h => h12 (Or.inr (Or.inl h.symm))) (fun h => h12 (Or.inr (Or.inr (Or.inr h.symm))))
        (fun h => h23 (Or.inl h)) (fun h => h23 (Or.inr (Or.inl h)))
        (fun h => h12 (Or.inl h.symm)) (fun h => h12 (Or.inr (Or.inr (Or.inl h.symm))))
        (fun h => h13 (Or.inl h.symm)) (fun h => h13 (Or.inr (Or.inr (Or.inl h.symm))))
        (fun h => h13 (Or.inr (Or.inl h.symm))) (fun h => h13 (Or.inr (Or.inr (Or.inr h.symm))))
        hcb2a3 (fun _ y z x => ⟨x, y.symm, z⟩)
    -- Subcase C3: a₁, b₁, a₂, b₂, a₃ lie in 5 DISTINCT triangles of U!
    -- Count 3 disjoint events:
    --   E1: (a₁, a₂, a₃) -> 1/27 = 3/81
    --   E2: (¬a₁, b₁, a₂, a₃) -> 2/81
    --   E3: (a₁, ¬a₂, b₂, a₃) -> 2/81
    -- Total = 7/81 > 6/81 = 2/27!
    have hget : ∀ x ∈ ({a₁, b₁, a₂, b₂, a₃, b₃} : Finset (Fin n)), ∃ T : ↥U, ∃ i : Fin 3, pick T i = x := by
      intro x hx
      rcases hcov x hx with h | h | h
      · exact (hVM x hx h).elim
      · exact (hnotU0 x hx h).elim
      · exact h
    obtain ⟨Ta1, ia1, hpa1⟩ := hget a₁ (by simp)
    obtain ⟨Tb1, ib1, hpb1⟩ := hget b₁ (by simp)
    obtain ⟨Ta2, ia2, hpa2⟩ := hget a₂ (by simp)
    obtain ⟨Tb2, ib2, hpb2⟩ := hget b₂ (by simp)
    obtain ⟨Ta3, ia3, hpa3⟩ := hget a₃ (by simp)
    have hTne : ∀ (x y : Fin n) (Tx Ty : ↥U) (ix iy : Fin 3),
        pick Tx ix = x → pick Ty iy = y → x ≠ y → ¬ conf x y → Tx ≠ Ty := by
      intro x y Tx Ty ix iy hx hy hne hnc heq
      subst heq
      exact hnc ⟨hne, Tx, hx ▸ hpick_mem Tx ix, hy ▸ hpick_mem Tx iy⟩
    have h1_b1 : Ta1 ≠ Tb1 := hTne a₁ b₁ Ta1 Tb1 ia1 ib1 hpa1 hpb1 h1.2.2.ne hc1
    have h1_a2 : Ta1 ≠ Ta2 := hTne a₁ a₂ Ta1 Ta2 ia1 ia2 hpa1 hpa2 (fun h => h12 (Or.inl h)) hca1a2
    have h1_b2 : Ta1 ≠ Tb2 := hTne a₁ b₂ Ta1 Tb2 ia1 ib2 hpa1 hpb2 (fun h => h12 (Or.inr (Or.inl h))) hca1b2
    have h1_a3 : Ta1 ≠ Ta3 := hTne a₁ a₃ Ta1 Ta3 ia1 ia3 hpa1 hpa3 (fun h => h13 (Or.inl h)) hca1a3
    have hb1_a2 : Tb1 ≠ Ta2 := hTne b₁ a₂ Tb1 Ta2 ib1 ia2 hpb1 hpa2 (fun h => h12 (Or.inr (Or.inr (Or.inl h)))) hcb1a2
    have hb1_b2 : Tb1 ≠ Tb2 := hTne b₁ b₂ Tb1 Tb2 ib1 ib2 hpb1 hpb2 (fun h => h12 (Or.inr (Or.inr (Or.inr h)))) hcb1b2
    have hb1_a3 : Tb1 ≠ Ta3 := hTne b₁ a₃ Tb1 Ta3 ib1 ia3 hpb1 hpa3 (fun h => h13 (Or.inr (Or.inr (Or.inl h)))) hcb1a3
    have ha2_b2 : Ta2 ≠ Tb2 := hTne a₂ b₂ Ta2 Tb2 ia2 ib2 hpa2 hpb2 h2.2.2.ne hc2
    have ha2_a3 : Ta2 ≠ Ta3 := hTne a₂ a₃ Ta2 Ta3 ia2 ia3 hpa2 hpa3 (fun h => h23 (Or.inl h)) hca2a3
    have hb2_a3 : Tb2 ≠ Ta3 := hTne b₂ a₃ Tb2 Ta3 ib2 ia3 hpb2 hpa3 (fun h => h23 (Or.inr (Or.inr (Or.inl h)))) hcb2a3
    let g5 : ↥U → Fin 3 := fun T =>
      if T = Ta1 then ia1 else if T = Tb1 then ib1 else if T = Ta2 then ia2
      else if T = Tb2 then ib2 else ia3
    let A1 : Finset ↥U := {Ta1, Ta2, Ta3}
    let A2 : Finset ↥U := {Tb1, Ta2, Ta3}
    let A3 : Finset ↥U := {Ta1, Tb2, Ta3}
    let E1 := univ.filter (fun ω : ↥U → Fin 3 => ∀ T ∈ A1, ω T = g5 T)
    let E2 := univ.filter (fun ω : ↥U → Fin 3 => (∀ T ∈ A2, ω T = g5 T) ∧ ω Ta1 ≠ g5 Ta1)
    let E3 := univ.filter (fun ω : ↥U → Fin 3 => (∀ T ∈ A3, ω T = g5 T) ∧ ω Ta2 ≠ g5 Ta2)
    have hdisj12 : Disjoint E1 E2 := by
      rw [Finset.disjoint_left]; intro ω h1' h2'
      exact (mem_filter.mp h2').2.2 ((mem_filter.mp h1').2 Ta1 (by simp [A1]))
    have hdisj13 : Disjoint E1 E3 := by
      rw [Finset.disjoint_left]; intro ω h1' h3'
      exact (mem_filter.mp h3').2.2 ((mem_filter.mp h1').2 Ta2 (by simp [A1]))
    have hdisj23 : Disjoint E2 E3 := by
      rw [Finset.disjoint_left]; intro ω h2' h3'
      exact (mem_filter.mp h2').2.2 ((mem_filter.mp h3').2.1 Ta1 (by simp [A3]))
    have hmemX : ∀ (ω : ↥U → Fin 3) (T : ↥U) (i : Fin 3) (x : Fin n),
        pick T i = x → ω T = i → x ∈ X ω := fun ω T i x hp hω =>
      mem_union_right _ (mem_image.mpr ⟨T, mem_univ _, by rw [hω, hp]⟩)
    have hsub : E1 ∪ E2 ∪ E3 ⊆ univ.filter (fun ω : ↥U → Fin 3 => hit ω) := by
      intro ω hω
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      rcases mem_union.mp hω with h12' | h3'
      · rcases mem_union.mp h12' with h1' | h2'
        · have h := (mem_filter.mp h1').2
          have hwa1 : ω Ta1 = ia1 := by simpa [g5] using h Ta1 (by simp [A1])
          have hwa2 : ω Ta2 = ia2 := by simpa [g5, h1_a2.symm, hb1_a2.symm] using h Ta2 (by simp [A1])
          have hwa3 : ω Ta3 = ia3 := by simpa [g5, h1_a3.symm, hb1_a3.symm, ha2_a3.symm, hb2_a3.symm] using h Ta3 (by simp [A1])
          exact ⟨Or.inl (hmemX ω Ta1 ia1 a₁ hpa1 hwa1), Or.inl (hmemX ω Ta2 ia2 a₂ hpa2 hwa2),
            Or.inl (hmemX ω Ta3 ia3 a₃ hpa3 hwa3)⟩
        · have h := (mem_filter.mp h2').2.1
          have hwb1 : ω Tb1 = ib1 := by simpa [g5, h1_b1.symm] using h Tb1 (by simp [A2])
          have hwa2 : ω Ta2 = ia2 := by simpa [g5, h1_a2.symm, hb1_a2.symm] using h Ta2 (by simp [A2])
          have hwa3 : ω Ta3 = ia3 := by simpa [g5, h1_a3.symm, hb1_a3.symm, ha2_a3.symm, hb2_a3.symm] using h Ta3 (by simp [A2])
          exact ⟨Or.inr (hmemX ω Tb1 ib1 b₁ hpb1 hwb1), Or.inl (hmemX ω Ta2 ia2 a₂ hpa2 hwa2),
            Or.inl (hmemX ω Ta3 ia3 a₃ hpa3 hwa3)⟩
      · have h := (mem_filter.mp h3').2.1
        have hwa1 : ω Ta1 = ia1 := by simpa [g5] using h Ta1 (by simp [A3])
        have hwb2 : ω Tb2 = ib2 := by simpa [g5, h1_b2.symm, hb1_b2.symm, ha2_b2.symm] using h Tb2 (by simp [A3])
        have hwa3 : ω Ta3 = ia3 := by simpa [g5, h1_a3.symm, hb1_a3.symm, ha2_a3.symm, hb2_a3.symm] using h Ta3 (by simp [A3])
        exact ⟨Or.inl (hmemX ω Ta1 ia1 a₁ hpa1 hwa1), Or.inr (hmemX ω Tb2 ib2 b₂ hpb2 hwb2),
          Or.inl (hmemX ω Ta3 ia3 a₃ hpa3 hwa3)⟩
    have hcA1 : A1.card = 3 := by
      rw [card_insert_of_notMem (by simp [h1_a2, h1_a3]), card_insert_of_notMem (by simp [ha2_a3]), card_singleton]
    have hcA2 : A2.card = 3 := by
      rw [card_insert_of_notMem (by simp [hb1_a2, hb1_a3]), card_insert_of_notMem (by simp [ha2_a3]), card_singleton]
    have hcA3 : A3.card = 3 := by
      rw [card_insert_of_notMem (by simp [h1_b2, h1_a3]), card_insert_of_notMem (by simp [hb2_a3]), card_singleton]
    have hE1 : 27 * E1.card = 3 ^ U.card := by
      have h := card_filter_eq_on A1 g5
      rw [hcA1, hcard_U] at h; simpa [E1] using h
    have hE2 : 81 * E2.card = 2 * 3 ^ U.card := by
      have h := card_filter_eq_ne A2 Ta1 (by simp [A2, h1_b1, h1_a2, h1_a3]) g5
      rw [hcA2, hcard_U] at h; simpa [E2] using h
    have hE3 : 81 * E3.card = 2 * 3 ^ U.card := by
      have h := card_filter_eq_ne A3 Ta2 (by simp [A3, h1_a2.symm, ha2_b2, ha2_a3]) g5
      rw [hcA3, hcard_U] at h; simpa [E3] using h
    have hle := Finset.card_le_card hsub
    rw [card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj13, hdisj23⟩),
        card_union_of_disjoint hdisj12] at hle
    omega
  · -- Part 2: inc0 = 1
    intro hinc1
    -- Identify which of the 6 slots is in U0, fix its partner w, and apply hinc1_aux!
    have hrun : ∀ (w p q r s : Fin n),
        ({w, p, q, r, s} : Finset (Fin n)) ⊆ {a₁, b₁, a₂, b₂, a₃, b₃} →
        w ∉ U0 → p ∉ U0 → q ∉ U0 → r ∉ U0 → s ∉ U0 →
        G.Adj v w → G.Adj v p → G.Adj v q → G.Adj p q →
        G.Adj v r → G.Adj v s → G.Adj r s →
        (∀ C : Finset (Fin n), w ∈ C → (p ∈ C ∨ q ∈ C) → (r ∈ C ∨ s ∈ C) →
          (a₁ ∈ C ∨ b₁ ∈ C) ∧ (a₂ ∈ C ∨ b₂ ∈ C) ∧ (a₃ ∈ C ∨ b₃ ∈ C)) →
        3 ^ U.card ≤ 27 * (univ.filter (fun ω : ↥U → Fin 3 => hit ω)).card := by
      intro w p q r s hsub hw0 hp0 hq0 hr0 hs0 hvw hvp hvq hpq hvr hvs hrs hhits
      obtain ⟨C, hCsub, hC3, hwC, h1C, h2C, hnoC⟩ := hinc1_aux w p q r s hvw hvp hvq hpq hvr hvs hrs
      have hh := hhits C hwC h1C h2C
      refine h1_of_valid C hC3 ?_ hnoC hh.1 hh.2.1 hh.2.2
      intro z hz
      have hz5 := hCsub hz
      refine ⟨hsub hz5, ?_⟩
      simp only [mem_insert, mem_singleton] at hz5
      rcases hz5 with rfl | rfl | rfl | rfl | rfl <;> assumption
    dsimp only [inc0] at hinc1
    by_cases ha1 : a₁ ∈ U0
    · simp only [ha1, ↓reduceIte] at hinc1
      have hb1 : b₁ ∉ U0 := by by_contra h; simp only [h, ↓reduceIte] at hinc1; split_ifs at hinc1 <;> omega
      have ha2 : a₂ ∉ U0 := by by_contra h; simp only [h, ↓reduceIte] at hinc1; split_ifs at hinc1 <;> omega
      have hb2 : b₂ ∉ U0 := by by_contra h; simp only [h, ↓reduceIte] at hinc1; split_ifs at hinc1 <;> omega
      have ha3 : a₃ ∉ U0 := by by_contra h; simp only [h, ↓reduceIte] at hinc1; split_ifs at hinc1 <;> omega
      have hb3 : b₃ ∉ U0 := by by_contra h; simp only [h, ↓reduceIte] at hinc1; split_ifs at hinc1 <;> omega
      exact hrun b₁ a₂ b₂ a₃ b₃ (by intro z hz; simp only [mem_insert, mem_singleton] at hz ⊢; rcases hz with rfl | rfl | rfl | rfl | rfl <;> simp) hb1 ha2 hb2 ha3 hb3
        h1.2.1 h2.1 h2.2.1 h2.2.2 h3.1 h3.2.1 h3.2.2 (fun C hw h2C h3C => ⟨Or.inr hw, h2C, h3C⟩)
    by_cases hb1 : b₁ ∈ U0
    · simp only [ha1, hb1, ↓reduceIte] at hinc1
      have ha2 : a₂ ∉ U0 := by by_contra h; simp only [h, ↓reduceIte] at hinc1; split_ifs at hinc1 <;> omega
      have hb2 : b₂ ∉ U0 := by by_contra h; simp only [h, ↓reduceIte] at hinc1; split_ifs at hinc1 <;> omega
      have ha3 : a₃ ∉ U0 := by by_contra h; simp only [h, ↓reduceIte] at hinc1; split_ifs at hinc1 <;> omega
      have hb3 : b₃ ∉ U0 := by by_contra h; simp only [h, ↓reduceIte] at hinc1; split_ifs at hinc1 <;> omega
      exact hrun a₁ a₂ b₂ a₃ b₃ (by intro z hz; simp only [mem_insert, mem_singleton] at hz ⊢; rcases hz with rfl | rfl | rfl | rfl | rfl <;> simp) ha1 ha2 hb2 ha3 hb3
        h1.1 h2.1 h2.2.1 h2.2.2 h3.1 h3.2.1 h3.2.2 (fun C hw h2C h3C => ⟨Or.inl hw, h2C, h3C⟩)
    by_cases ha2 : a₂ ∈ U0
    · simp only [ha1, hb1, ha2, ↓reduceIte] at hinc1
      have hb2 : b₂ ∉ U0 := by by_contra h; simp only [h, ↓reduceIte] at hinc1; split_ifs at hinc1 <;> omega
      have ha3 : a₃ ∉ U0 := by by_contra h; simp only [h, ↓reduceIte] at hinc1; split_ifs at hinc1 <;> omega
      have hb3 : b₃ ∉ U0 := by by_contra h; simp only [h, ↓reduceIte] at hinc1; split_ifs at hinc1 <;> omega
      exact hrun b₂ a₁ b₁ a₃ b₃ (by intro z hz; simp only [mem_insert, mem_singleton] at hz ⊢; rcases hz with rfl | rfl | rfl | rfl | rfl <;> simp) hb2 ha1 hb1 ha3 hb3
        h2.2.1 h1.1 h1.2.1 h1.2.2 h3.1 h3.2.1 h3.2.2 (fun C hw h1C h3C => ⟨h1C, Or.inr hw, h3C⟩)
    by_cases hb2 : b₂ ∈ U0
    · simp only [ha1, hb1, ha2, hb2, ↓reduceIte] at hinc1
      have ha3 : a₃ ∉ U0 := by by_contra h; simp only [h, ↓reduceIte] at hinc1; split_ifs at hinc1 <;> omega
      have hb3 : b₃ ∉ U0 := by by_contra h; simp only [h, ↓reduceIte] at hinc1; split_ifs at hinc1 <;> omega
      exact hrun a₂ a₁ b₁ a₃ b₃ (by intro z hz; simp only [mem_insert, mem_singleton] at hz ⊢; rcases hz with rfl | rfl | rfl | rfl | rfl <;> simp) ha2 ha1 hb1 ha3 hb3
        h2.1 h1.1 h1.2.1 h1.2.2 h3.1 h3.2.1 h3.2.2 (fun C hw h1C h3C => ⟨h1C, Or.inl hw, h3C⟩)
    by_cases ha3 : a₃ ∈ U0
    · simp only [ha1, hb1, ha2, hb2, ha3, ↓reduceIte] at hinc1
      have hb3 : b₃ ∉ U0 := by by_contra h; simp only [h, ↓reduceIte] at hinc1; omega
      exact hrun b₃ a₁ b₁ a₂ b₂ (by intro z hz; simp only [mem_insert, mem_singleton] at hz ⊢; rcases hz with rfl | rfl | rfl | rfl | rfl <;> simp) hb3 ha1 hb1 ha2 hb2
        h3.2.1 h1.1 h1.2.1 h1.2.2 h2.1 h2.2.1 h2.2.2 (fun C hw h1C h2C => ⟨h1C, h2C, Or.inr hw⟩)
    · have hb3 : b₃ ∈ U0 := by by_contra h; simp [ha1, hb1, ha2, hb2, ha3, h] at hinc1
      exact hrun a₃ a₁ b₁ a₂ b₂ (by intro z hz; simp only [mem_insert, mem_singleton] at hz ⊢; rcases hz with rfl | rfl | rfl | rfl | rfl <;> simp) ha3 ha1 hb1 ha2 hb2
        h3.1 h1.1 h1.2.1 h1.2.2 h2.1 h2.2.1 h2.2.2 (fun C hw h1C h2C => ⟨h1C, h2C, Or.inl hw⟩)

/- ## Part 4: Main Theorem 27 * tau_3(G) <= 7 * n + 6 * t(G) -/

set_option maxHeartbeats 1600000 in
private lemma transversal_27_7_6_hypergraph {n : ℕ} {G : SimpleGraph (Fin n)} (h4 : G.CliqueFree 4) :
    ∀ (V : Finset (Fin n)) (E : Finset (Finset (Fin n))),
      (∀ e ∈ E, e ∈ G.cliqueFinset 3 ∧ e ⊆ V) →
      ∃ X ⊆ V, (∀ e ∈ E, (e ∩ X).Nonempty) ∧ 27 * X.card ≤ 7 * V.card + 6 * E.card := by
  intro V E
  induction hsz : V.card + E.card using Nat.strong_induction_on generalizing V E with
  | h sz ih =>
    intro hE
    -- Step 1a: If any vertex v ∈ V has degree 0 in E, delete v and apply IH.
    by_cases hdeg0 : ∃ v ∈ V, (E.filter (fun e => v ∈ e)).card = 0
    · obtain ⟨v, hvV, hv0⟩ := hdeg0
      have hE' : ∀ e ∈ E, e ∈ G.cliqueFinset 3 ∧ e ⊆ V.erase v := by
        intro e he
        refine ⟨(hE e he).1, fun x hx => mem_erase.mpr ⟨?_, (hE e he).2 hx⟩⟩
        intro hxv; subst hxv
        have : 0 < (E.filter (fun e => x ∈ e)).card := Finset.card_pos.mpr ⟨e, mem_filter.mpr ⟨he, hx⟩⟩
        omega
      have hVpos : 1 ≤ V.card := Finset.card_pos.mpr ⟨v, hvV⟩
      have hsz' : (V.erase v).card + E.card < sz := by rw [card_erase_of_mem hvV]; omega
      obtain ⟨X, hXV, hXhit, hXcard⟩ := ih ((V.erase v).card + E.card) hsz' (V.erase v) E rfl hE'
      rw [card_erase_of_mem hvV] at hXcard
      exact ⟨X, Subset.trans hXV (erase_subset _ _), hXhit, by omega⟩
    -- Step 1b: If any vertex v ∈ V has degree >= 4 in E, put v in X and apply IH.
    by_cases hdeg4 : ∃ v ∈ V, 4 ≤ (E.filter (fun e => v ∈ e)).card
    · obtain ⟨v, hvV, hv4⟩ := hdeg4
      let E' := E.filter (fun e => v ∉ e)
      have hE' : ∀ e ∈ E', e ∈ G.cliqueFinset 3 ∧ e ⊆ V.erase v := by
        intro e he
        have heE := (mem_filter.mp he).1
        have hvnot := (mem_filter.mp he).2
        exact ⟨(hE e heE).1, fun x hx => mem_erase.mpr ⟨fun h => hvnot (h ▸ hx), (hE e heE).2 hx⟩⟩
      have hEsplit := Finset.card_filter_add_card_filter_not (s := E) (p := fun e => v ∈ e)
      change (E.filter (fun e => v ∈ e)).card + E'.card = E.card at hEsplit
      have hVpos : 1 ≤ V.card := Finset.card_pos.mpr ⟨v, hvV⟩
      have hsz' : (V.erase v).card + E'.card < sz := by rw [card_erase_of_mem hvV]; omega
      obtain ⟨X', hX'V, hX'hit, hX'card⟩ := ih ((V.erase v).card + E'.card) hsz' (V.erase v) E' rfl hE'
      rw [card_erase_of_mem hvV] at hX'card
      refine ⟨insert v X', insert_subset hvV (Subset.trans hX'V (erase_subset _ _)), ?_, ?_⟩
      · intro e he
        by_cases hve : v ∈ e
        · exact ⟨v, mem_inter.mpr ⟨hve, mem_insert_self _ _⟩⟩
        · obtain ⟨x, hx⟩ := hX'hit e (mem_filter.mpr ⟨he, hve⟩)
          exact ⟨x, mem_inter.mpr ⟨(mem_inter.mp hx).1, mem_insert_of_mem (mem_inter.mp hx).2⟩⟩
      · have hcard : (insert v X').card ≤ X'.card + 1 := card_insert_le _ _
        omega
    -- Now every vertex v ∈ V has 1 <= deg_E(v) <= 3!
    push Not at hdeg0 hdeg4
    have hdeg13 : ∀ v ∈ V, 1 ≤ (E.filter (fun e => v ∈ e)).card ∧ (E.filter (fun e => v ∈ e)).card ≤ 3 := by
      intro v hv; have h0 := hdeg0 v hv; have h4' := hdeg4 v hv; omega
    -- Step 2: Maximal independent set S ⊆ V3 (no two vertices of S share a hyperedge of E)
    let V3 := V.filter (fun v => (E.filter (fun e => v ∈ e)).card = 3)
    let isInd : Finset (Fin n) → Prop := fun S =>
      ∀ u ∈ S, ∀ v ∈ S, u ≠ v → ∀ e ∈ E, ¬ (u ∈ e ∧ v ∈ e)
    let indSets := @Finset.filter _ isInd (fun _ => Classical.dec _) V3.powerset
    have hmem_ind : ∀ T : Finset (Fin n), T ∈ indSets ↔ T ⊆ V3 ∧ isInd T := fun T => by
      dsimp only [indSets]; simp only [Finset.mem_filter, Finset.mem_powerset]
    have hind_ne : indSets.Nonempty := ⟨∅, (hmem_ind ∅).mpr ⟨empty_subset _, by simp [isInd]⟩⟩
    obtain ⟨S, hSmem, hSmax⟩ := Finset.exists_max_image indSets Finset.card hind_ne
    have hS_sub_V3 : S ⊆ V3 := ((hmem_ind S).mp hSmem).1
    have hS_sub_V : S ⊆ V := Subset.trans hS_sub_V3 (filter_subset _ _)
    have hS_ind : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → ∀ e ∈ E, ¬ (u ∈ e ∧ v ∈ e) := ((hmem_ind S).mp hSmem).2
    let E' := E.filter (fun e => Disjoint e S)
    let V' := (V \ S).filter (fun u => ∃ e ∈ E', u ∈ e)
    let Z := (V \ S) \ V'
    -- Exact cardinality identities for Step 2:
    have hE_part : E'.card + 3 * S.card = E.card := by
      have hcomp : E \ E' = S.biUnion (fun v => E.filter (fun e => v ∈ e)) := by
        ext e; simp only [E', mem_sdiff, mem_filter, mem_biUnion]
        constructor
        · rintro ⟨heE, hnot⟩
          have hnotd : ¬ Disjoint e S := fun hd => hnot ⟨heE, hd⟩
          rw [Finset.not_disjoint_iff] at hnotd
          obtain ⟨v, hve, hvS⟩ := hnotd
          exact ⟨v, hvS, heE, hve⟩
        · rintro ⟨v, hvS, heE, hve⟩
          refine ⟨heE, fun h => Finset.disjoint_left.mp h.2 hve hvS⟩
      have hdisjS : ∀ u ∈ S, ∀ v ∈ S, u ≠ v →
          Disjoint (E.filter (fun e => u ∈ e)) (E.filter (fun e => v ∈ e)) := by
        intro u hu v hv huv
        rw [Finset.disjoint_left]; intro e he1 he2
        exact hS_ind u hu v hv huv e (mem_filter.mp he1).1 ⟨(mem_filter.mp he1).2, (mem_filter.mp he2).2⟩
      have hEsdiff : (E \ E').card = 3 * S.card := by
        rw [hcomp, card_biUnion (fun u hu v hv huv => hdisjS u hu v hv huv)]
        calc ∑ v ∈ S, (E.filter (fun e => v ∈ e)).card
            = ∑ _v ∈ S, 3 := Finset.sum_congr rfl fun v hv => (mem_filter.mp (hS_sub_V3 hv)).2
          _ = 3 * S.card := by simp [mul_comm]
      have hsub : E' ⊆ E := filter_subset _ _
      have := card_sdiff_add_card_eq_card hsub
      omega
    have hV_part : V'.card + S.card + Z.card = V.card := by
      have h1 := card_sdiff_add_card_eq_card hS_sub_V
      have h2 := card_sdiff_add_card_eq_card (filter_subset (fun u => ∃ e ∈ E', u ∈ e) (V \ S))
      change Z.card + V'.card = (V \ S).card at h2
      omega
    -- Every u ∈ V' has 1 <= deg_{E'}(u) <= 2!
    have hdeg_H' : ∀ u ∈ V', 1 ≤ (E'.filter (fun e => u ∈ e)).card ∧ (E'.filter (fun e => u ∈ e)).card ≤ 2 := by
      intro u hu
      have huVS := (mem_filter.mp hu).1
      obtain ⟨e0, he0E', hue0⟩ := (mem_filter.mp hu).2
      have hpos : 1 ≤ (E'.filter (fun e => u ∈ e)).card :=
        Finset.card_pos.mpr ⟨e0, mem_filter.mpr ⟨he0E', hue0⟩⟩
      have hle3 : (E'.filter (fun e => u ∈ e)).card ≤ 3 :=
        le_trans (Finset.card_le_card (filter_subset_filter _ (filter_subset _ _)))
          (hdeg13 u (mem_sdiff.mp huVS).1).2
      refine ⟨hpos, ?_⟩
      by_contra hgt2
      have heq3 : (E'.filter (fun e => u ∈ e)).card = 3 := by omega
      have heqE : (E.filter (fun e => u ∈ e)).card = 3 := by
        have h1 : (E'.filter (fun e => u ∈ e)).card ≤ (E.filter (fun e => u ∈ e)).card :=
          Finset.card_le_card (filter_subset_filter (fun e => u ∈ e) (filter_subset (fun e => Disjoint e S) E))
        have h2 := (hdeg13 u (mem_sdiff.mp huVS).1).2
        omega
      have hfilt_eq : E'.filter (fun e => u ∈ e) = E.filter (fun e => u ∈ e) :=
        Finset.eq_of_subset_of_card_le (filter_subset_filter _ (filter_subset _ _)) (by omega)
      -- Then insert u S ∈ indSets, contradicting maximality of S!
      have huV3 : u ∈ V3 := mem_filter.mpr ⟨(mem_sdiff.mp huVS).1, heqE⟩
      have hunotS : u ∉ S := (mem_sdiff.mp huVS).2
      have hins_mem : insert u S ∈ indSets := by
        refine (hmem_ind (insert u S)).mpr ⟨insert_subset huV3 hS_sub_V3, ?_⟩
        intro a ha b hb hab e heE ⟨hae, hbe⟩
        rcases mem_insert.mp ha with rfl | haS <;> rcases mem_insert.mp hb with rfl | hbS
        · exact hab rfl
        · have heE' : e ∈ E' := (mem_filter.mp (hfilt_eq ▸ mem_filter.mpr ⟨heE, hae⟩)).1
          exact Finset.disjoint_left.mp (mem_filter.mp heE').2 hbe hbS
        · have heE' : e ∈ E' := (mem_filter.mp (hfilt_eq ▸ mem_filter.mpr ⟨heE, hbe⟩)).1
          exact Finset.disjoint_left.mp (mem_filter.mp heE').2 hae haS
        · exact hS_ind a haS b hbS hab e heE ⟨hae, hbe⟩
      have hle := hSmax (insert u S) hins_mem
      rw [card_insert_of_notMem hunotS] at hle
      omega
    -- Every e ∈ E' is a subset of V'
    have hE'_sub_V' : ∀ e ∈ E', e ⊆ V' := by
      intro e he x hx
      refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨(hE e (mem_filter.mp he).1).2 hx,
        fun hxS => Finset.disjoint_left.mp (mem_filter.mp he).2 hx hxS⟩, e, he, hx⟩
    -- Step 3: Dual subcubic multigraph G* = (H')* on Fin m'
    let m' := E'.card
    let eE : Fin m' ≃ ↥E' := (finCongr (Fintype.card_coe E').symm).trans (Fintype.equivFin ↥E').symm
    let tri : Fin m' → Finset (Fin n) := fun i => (eE i).val
    have htri_mem : ∀ i, tri i ∈ E' := fun i => (eE i).property
    have htri_inj : Function.Injective tri := fun i j h => eE.injective (Subtype.ext h)
    have htri_card : ∀ i, (tri i).card = 3 := fun i =>
      (SimpleGraph.mem_cliqueFinset_iff.mp (hE _ (mem_filter.mp (htri_mem i)).1).1).2
    have htri_adj : ∀ i x y, x ∈ tri i → y ∈ tri i → x ≠ y → G.Adj x y := fun i x y hx hy hne =>
      (SimpleGraph.mem_cliqueFinset_iff.mp (hE _ (mem_filter.mp (htri_mem i)).1).1).1 hx hy hne
    let V2 := V'.filter (fun u => (E'.filter (fun e => u ∈ e)).card = 2)
    let mult : Fin m' → Fin m' → ℕ := fun i j =>
      if i = j then 0 else ((tri i ∩ tri j) ∩ V2).card
    have hmult_zero : ∀ i, mult i i = 0 := fun i => by simp [mult]
    have hmult_sym : ∀ i j, mult i j = mult j i := by
      intro i j; dsimp only [mult]
      by_cases h : i = j
      · subst h; simp
      · have h' : j ≠ i := Ne.symm h
        simp only [h, h', ↓reduceIte, Finset.inter_comm (tri i) (tri j)]
    -- Each u ∈ V2 lies in EXACTLY 2 distinct indices i, j : Fin m'
    have hV2_two : ∀ u ∈ V2, (univ.filter (fun i : Fin m' => u ∈ tri i)).card = 2 := by
      intro u hu
      have h2 := (mem_filter.mp hu).2
      have hbij : (univ.filter (fun i : Fin m' => u ∈ tri i)).card = (E'.filter (fun e => u ∈ e)).card := by
        refine Finset.card_bij (fun i _ => tri i) ?_ ?_ ?_
        · intro i hi; exact mem_filter.mpr ⟨htri_mem i, (mem_filter.mp hi).2⟩
        · intro i _ j _ h; exact htri_inj h
        · intro e he
          exact ⟨eE.symm ⟨e, (mem_filter.mp he).1⟩,
            mem_filter.mpr ⟨mem_univ _, by simpa [tri] using (mem_filter.mp he).2⟩, by simp [tri]⟩
      omega
    -- Double-count sum_j mult i j = |(tri i) ∩ V2| <= 3
    have hmult_row : ∀ i : Fin m', ∑ j : Fin m', mult i j = (tri i ∩ V2).card := by
      intro i
      have h1 : ∑ j : Fin m', mult i j =
          ∑ j ∈ univ.erase i, ((tri i ∩ V2).filter (fun u => u ∈ tri j)).card := by
        rw [← Finset.sum_erase_add _ _ (mem_univ i), hmult_zero i, add_zero]
        apply Finset.sum_congr rfl; intro j hj
        have hne : i ≠ j := (mem_erase.mp hj).1.symm
        simp only [mult, hne, ↓reduceIte]
        congr 1; ext u; simp only [mem_inter, mem_filter]; tauto
      rw [h1]
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm]
      calc ∑ u ∈ tri i ∩ V2, ∑ j ∈ univ.erase i, (if u ∈ tri j then 1 else 0)
          = ∑ _u ∈ tri i ∩ V2, 1 := by
            apply Finset.sum_congr rfl; intro u hu
            have hui : u ∈ tri i := (mem_inter.mp hu).1
            have huV2 : u ∈ V2 := (mem_inter.mp hu).2
            rw [← Finset.card_filter]
            have hfilt : (univ.erase i).filter (fun j => u ∈ tri j) =
                (univ.filter (fun j => u ∈ tri j)).erase i := by
              ext j; simp only [mem_filter, mem_erase, mem_univ, true_and]; tauto
            have h2 := hV2_two u huV2
            rw [hfilt, card_erase_of_mem (s := univ.filter (fun j => u ∈ tri j)) (mem_filter.mpr ⟨mem_univ _, hui⟩)]
            omega
        _ = (tri i ∩ V2).card := by simp
    have hmult_deg : ∀ i : Fin m', ∑ j : Fin m', mult i j ≤ 3 := fun i => by
      rw [hmult_row i]
      exact le_trans (Finset.card_le_card inter_subset_left) (by rw [htri_card i])
    -- Total sum of mult = 2 * V2.card
    have hmult_tot : ∑ i : Fin m', ∑ j : Fin m', mult i j = 2 * V2.card := by
      simp_rw [hmult_row]
      have : ∀ i : Fin m', (tri i ∩ V2).card = ∑ u ∈ V2, if u ∈ tri i then 1 else 0 := by
        intro i; rw [← Finset.card_filter]; congr 1; ext u; simp [and_comm]
      simp_rw [this]
      rw [Finset.sum_comm]
      calc ∑ u ∈ V2, ∑ i : Fin m', (if u ∈ tri i then 1 else 0)
          = ∑ _u ∈ V2, 2 := by
            apply Finset.sum_congr rfl; intro u hu
            rw [← Finset.card_filter]; exact hV2_two u hu
        _ = 2 * V2.card := by simp [mul_comm]
    -- No C_3^+: mult i j + mult j k + mult i k <= 3 for distinct i, j, k!
    have hmult_noC3 : ∀ i j k : Fin m', i ≠ j → j ≠ k → i ≠ k →
        mult i j + mult j k + mult i k ≤ 3 := by
      intro i j k hij hjk hik
      have hle2 : ∀ p q : Fin m', p ≠ q → mult p q ≤ 2 := by
        intro p q hpq
        simp only [mult, hpq, ↓reduceIte]
        by_contra hgt2
        have h3 : 3 ≤ (tri p ∩ tri q).card := by
          have := Finset.card_le_card (inter_subset_left : tri p ∩ tri q ∩ V2 ⊆ tri p ∩ tri q); omega
        have heq1 : tri p ∩ tri q = tri p :=
          Finset.eq_of_subset_of_card_le inter_subset_left (by rw [htri_card p]; exact h3)
        have heq2 : tri p ∩ tri q = tri q :=
          Finset.eq_of_subset_of_card_le inter_subset_right (by rw [htri_card q]; exact h3)
        exact hpq (htri_inj (heq1.symm.trans heq2))
      -- Helper: if mult p q = 2, mult p r >= 1, mult q r >= 1 for distinct p, q, r -> K_4!
      have hno211 : ∀ p q r : Fin m', p ≠ q → q ≠ r → p ≠ r →
          mult p q = 2 → 1 ≤ mult p r → 1 ≤ mult q r → False := by
        intro p q r hpq hqr hpr hpq2 hpr1 hqr1
        simp only [mult, hpq, hqr, hpr, ↓reduceIte] at hpq2 hpr1 hqr1
        obtain ⟨a, b, hab, hab_eq⟩ := Finset.card_eq_two.mp hpq2
        have ha : a ∈ tri p ∩ tri q ∩ V2 := hab_eq ▸ by simp
        have hb : b ∈ tri p ∩ tri q ∩ V2 := hab_eq ▸ by simp
        -- Neither a nor b can be in tri r (since a, b ∈ V2 only belong to tri p and tri q!)
        have hnot_r : ∀ u, u ∈ tri p → u ∈ tri q → u ∈ V2 → u ∉ tri r := by
          intro u hup huq huV2 hur
          have hsub3 : ({p, q, r} : Finset (Fin m')) ⊆ univ.filter (fun t => u ∈ tri t) := by
            intro t ht; simp only [mem_insert, mem_singleton] at ht
            rcases ht with rfl | rfl | rfl <;> exact mem_filter.mpr ⟨mem_univ _, ‹_›⟩
          have hc3 : ({p, q, r} : Finset (Fin m')).card = 3 := by
            rw [card_insert_of_notMem (by simp [hpq, hpr]), card_insert_of_notMem (by simp [hqr]), card_singleton]
          have := Finset.card_le_card hsub3
          rw [hc3, hV2_two u huV2] at this
          omega
        have hanot : a ∉ tri r := hnot_r a (mem_inter.mp (mem_inter.mp ha).1).1 (mem_inter.mp (mem_inter.mp ha).1).2 (mem_inter.mp ha).2
        have hbnot : b ∉ tri r := hnot_r b (mem_inter.mp (mem_inter.mp hb).1).1 (mem_inter.mp (mem_inter.mp hb).1).2 (mem_inter.mp hb).2
        obtain ⟨c, hc⟩ := Finset.card_pos.mp (by omega : 0 < (tri p ∩ tri r ∩ V2).card)
        obtain ⟨d, hd⟩ := Finset.card_pos.mp (by omega : 0 < (tri q ∩ tri r ∩ V2).card)
        have hcp : c ∈ tri p := (mem_inter.mp (mem_inter.mp hc).1).1
        have hcr : c ∈ tri r := (mem_inter.mp (mem_inter.mp hc).1).2
        have hdq : d ∈ tri q := (mem_inter.mp (mem_inter.mp hd).1).1
        have hdr : d ∈ tri r := (mem_inter.mp (mem_inter.mp hd).1).2
        have hca : c ≠ a := fun h => hanot (h ▸ hcr)
        have hcb : c ≠ b := fun h => hbnot (h ▸ hcr)
        have hda : d ≠ a := fun h => hanot (h ▸ hdr)
        have hdb : d ≠ b := fun h => hbnot (h ▸ hdr)
        have hcd : c ≠ d := by
          intro h; subst h
          have hcV2 : c ∈ V2 := (mem_inter.mp hc).2
          exact hnot_r c hcp hdq hcV2 hcr
        have hcl4 : G.IsNClique 4 ({a, b, c, d} : Finset (Fin n)) := by
          refine ⟨?_, ?_⟩
          · intro x hx y hy hxy
            simp only [mem_coe, mem_insert, mem_singleton] at hx hy
            rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
            · exact (hxy rfl).elim
            · exact htri_adj p _ _ (mem_inter.mp (mem_inter.mp ha).1).1 (mem_inter.mp (mem_inter.mp hb).1).1 hab
            · exact htri_adj p _ _ (mem_inter.mp (mem_inter.mp ha).1).1 hcp hca.symm
            · exact htri_adj q _ _ (mem_inter.mp (mem_inter.mp ha).1).2 hdq hda.symm
            · exact htri_adj p _ _ (mem_inter.mp (mem_inter.mp hb).1).1 (mem_inter.mp (mem_inter.mp ha).1).1 hab.symm
            · exact (hxy rfl).elim
            · exact htri_adj p _ _ (mem_inter.mp (mem_inter.mp hb).1).1 hcp hcb.symm
            · exact htri_adj q _ _ (mem_inter.mp (mem_inter.mp hb).1).2 hdq hdb.symm
            · exact htri_adj p _ _ hcp (mem_inter.mp (mem_inter.mp ha).1).1 hca
            · exact htri_adj p _ _ hcp (mem_inter.mp (mem_inter.mp hb).1).1 hcb
            · exact (hxy rfl).elim
            · exact htri_adj r _ _ hcr hdr hcd
            · exact htri_adj q _ _ hdq (mem_inter.mp (mem_inter.mp ha).1).2 hda
            · exact htri_adj q _ _ hdq (mem_inter.mp (mem_inter.mp hb).1).2 hdb
            · exact htri_adj r _ _ hdr hcr hcd.symm
            · exact (hxy rfl).elim
          · rw [card_insert_of_notMem (by simp [hab, hca.symm, hda.symm]),
                card_insert_of_notMem (by simp [hcb.symm, hdb.symm]),
                card_insert_of_notMem (by simp [hcd]), card_singleton]
        exact h4 _ hcl4
      have hdeg_pair : ∀ a b c : Fin m', b ≠ c → mult a b + mult a c ≤ 3 := by
        intro a b c hbc
        have hpair : ({b, c} : Finset (Fin m')) ⊆ univ := subset_univ _
        have h1 := Finset.sum_le_sum_of_subset (f := mult a) hpair
        rw [Finset.sum_pair hbc] at h1
        have h2 := hmult_deg a; omega
      have h1 := hle2 i j hij; have h2 := hle2 j k hjk; have h3 := hle2 i k hik
      have hdi := hdeg_pair i j k hjk
      have hdj : mult i j + mult j k ≤ 3 := by rw [hmult_sym i j]; exact hdeg_pair j i k hik
      have hdk : mult j k + mult i k ≤ 3 := by rw [hmult_sym j k, hmult_sym i k]; exact hdeg_pair k j i hij.symm
      by_contra hgt3
      by_cases hij2 : mult i j = 2
      · by_cases hik1 : 1 ≤ mult i k
        · by_cases hjk1 : 1 ≤ mult j k
          · exact hno211 i j k hij hjk hik hij2 hik1 hjk1
          · omega
        · omega
      by_cases hjk2 : mult j k = 2
      · by_cases hij1 : 1 ≤ mult i j
        · by_cases hik1 : 1 ≤ mult i k
          · exact hno211 j k i hjk hik.symm hij.symm hjk2 (by rw [hmult_sym]; exact hij1) (by rw [hmult_sym]; exact hik1)
          · omega
        · omega
      by_cases hik2 : mult i k = 2
      · by_cases hij1 : 1 ≤ mult i j
        · by_cases hjk1 : 1 ≤ mult j k
          · exact hno211 i k j hik hjk.symm hij hik2 hij1 (by rw [hmult_sym]; exact hjk1)
          · omega
        · omega
      · omega
    -- Apply dual_matching_7_2!
    obtain ⟨f, hf1, hf2, hfmax, hf72⟩ := dual_matching_7_2 mult hmult_zero hmult_sym hmult_deg hmult_noC3
    rw [hmult_tot] at hf72
    obtain ⟨ν, hν_eq⟩ := matched_card_even f hf1
    have h7nu : 2 * V2.card ≤ 7 * ν := by omega
    -- Step 4: Construct VM, U, U0 and prove Berge bound e_cross <= 2 * ν and charging bound!
    let Mpairs := univ.filter (fun i : Fin m' => i < f i)
    have hMpairs_card : Mpairs.card = ν := by
      have hpart : univ.filter (fun i : Fin m' => f i ≠ i) =
          Mpairs ∪ univ.filter (fun i : Fin m' => f i < i) := by
        ext i; simp only [Mpairs, mem_union, mem_filter, mem_univ, true_and]
        constructor
        · intro h; rcases lt_or_gt_of_ne h with h1 | h1; exact Or.inr h1; exact Or.inl h1
        · rintro (h | h); exact ne_of_gt h; exact ne_of_lt h
      have hdisj : Disjoint Mpairs (univ.filter (fun i : Fin m' => f i < i)) := by
        rw [Finset.disjoint_left]; intro i h1 h2
        have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
      have hbij : Mpairs.card = (univ.filter (fun i : Fin m' => f i < i)).card := by
        refine Finset.card_bij (fun i _ => f i) ?_ ?_ ?_
        · intro i hi; exact mem_filter.mpr ⟨mem_univ _, by rw [hf1]; exact (mem_filter.mp hi).2⟩
        · intro i _ j _ h; have := congrArg f h; simpa [hf1] using this
        · intro i hi; exact ⟨f i, mem_filter.mpr ⟨mem_univ _, by rw [hf1]; exact (mem_filter.mp hi).2⟩, hf1 i⟩
      have h2nu := hν_eq
      rw [hpart, card_union_of_disjoint hdisj, ← hbij] at h2nu
      omega
    have hpair_ex : ∀ i ∈ Mpairs, ∃ u, u ∈ tri i ∩ tri (f i) ∩ V2 := by
      intro i hi
      have hlt := (mem_filter.mp hi).2
      have hpos := hf2 i (ne_of_gt hlt)
      have hne : i ≠ f i := ne_of_lt hlt
      simp only [mult, hne, ↓reduceIte] at hpos
      exact Finset.card_pos.mp hpos
    let vmatch : ↥Mpairs → Fin n := fun i => Classical.choose (hpair_ex i.val i.property)
    have hvmatch_spec : ∀ i : ↥Mpairs, vmatch i ∈ tri i.val ∩ tri (f i.val) ∩ V2 := fun i =>
      Classical.choose_spec (hpair_ex i.val i.property)
    let VM := (univ : Finset ↥Mpairs).image vmatch
    have hVM_sub_V2 : VM ⊆ V2 := by
      intro u hu; obtain ⟨i, _, rfl⟩ := mem_image.mp hu; exact (mem_inter.mp (hvmatch_spec i)).2
    have hVM_card : VM.card = ν := by
      rw [← hMpairs_card, ← Fintype.card_coe Mpairs, ← Finset.card_univ]
      refine Finset.card_image_of_injective _ ?_
      intro i j heq
      by_contra hne
      have hne' : i.val ≠ j.val := fun h => hne (Subtype.ext h)
      have huV2 := (mem_inter.mp (hvmatch_spec i)).2
      have hiu : vmatch i ∈ tri i.val := (mem_inter.mp (mem_inter.mp (hvmatch_spec i)).1).1
      have hfiu : vmatch i ∈ tri (f i.val) := (mem_inter.mp (mem_inter.mp (hvmatch_spec i)).1).2
      have hju : vmatch i ∈ tri j.val := heq ▸ (mem_inter.mp (mem_inter.mp (hvmatch_spec j)).1).1
      have hlti := (mem_filter.mp i.property).2
      have hltj := (mem_filter.mp j.property).2
      have hfij : f i.val ≠ j.val := by
        intro h; rw [← h, hf1] at hltj; omega
      have hsub3 : ({i.val, f i.val, j.val} : Finset (Fin m')) ⊆ univ.filter (fun t => vmatch i ∈ tri t) := by
        intro t ht; simp only [mem_insert, mem_singleton] at ht
        rcases ht with rfl | rfl | rfl <;> exact mem_filter.mpr ⟨mem_univ _, ‹_›⟩
      have hc3 : ({i.val, f i.val, j.val} : Finset (Fin m')).card = 3 := by
        rw [card_insert_of_notMem (by simp [ne_of_lt hlti, hne']), card_insert_of_notMem (by simp [hfij]), card_singleton]
      have := Finset.card_le_card hsub3; rw [hc3, hV2_two _ huV2] at this; omega
    let Uidx := univ.filter (fun i : Fin m' => f i = i)
    have hUidx_card : Uidx.card + 2 * ν = m' := by
      have h := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin m'))) (p := fun i => f i ≠ i)
      simp only [not_not, Finset.card_univ, Fintype.card_fin] at h
      have h2 : (univ.filter (fun i : Fin m' => f i = i)).card = Uidx.card := rfl
      rw [hν_eq, h2] at h
      omega
    -- By maximality of f, no two distinct i, j ∈ Uidx have mult i j > 0!
    have hUidx_ind : ∀ i ∈ Uidx, ∀ j ∈ Uidx, i ≠ j → mult i j = 0 := by
      intro i hi j hj hij
      by_contra hpos
      have hgt : 0 < mult i j := Nat.pos_of_ne_zero hpos
      have hfi := (mem_filter.mp hi).2
      have hfj := (mem_filter.mp hj).2
      let g : Fin m' → Fin m' := fun x => if x = i then j else if x = j then i else f x
      have hg1 : ∀ x, g (g x) = x := by
        intro x; dsimp only [g]
        by_cases hxi : x = i; · subst hxi; simp [hij.symm]
        by_cases hxj : x = j; · subst hxj; simp [hij]
        simp only [hxi, hxj, ↓reduceIte]
        have hfx1 : f x ≠ i := fun h => hxi (by rw [← hfi, ← h, hf1])
        have hfx2 : f x ≠ j := fun h => hxj (by rw [← hfj, ← h, hf1])
        simp [hfx1, hfx2, hf1]
      have hg2 : ∀ x, g x ≠ x → 0 < mult x (g x) := by
        intro x hx; dsimp only [g] at hx ⊢
        by_cases hxi : x = i; · subst hxi; simp [hgt]
        by_cases hxj : x = j; · subst hxj; simp [hxi, hmult_sym, hgt]
        simp only [hxi, hxj, ↓reduceIte] at hx ⊢; exact hf2 x hx
      have hfilt : univ.filter (fun x => g x ≠ x) =
          insert i (insert j (univ.filter (fun x => f x ≠ x))) := by
        ext x; simp only [mem_filter, mem_univ, true_and, mem_insert, g]
        constructor
        · intro hx
          by_cases hxi : x = i; · exact Or.inl hxi
          by_cases hxj : x = j; · exact Or.inr (Or.inl hxj)
          exact Or.inr (Or.inr (by simpa [hxi, hxj] using hx))
        · rintro (rfl | rfl | hx)
          · simp [hij.symm]
          · simp [hij.symm, hij]
          · by_cases hxi : x = i; · subst hxi; exact (hx hfi).elim
            by_cases hxj : x = j; · subst hxj; exact (hx hfj).elim
            simpa [hxi, hxj] using hx
      have hinot : i ∉ insert j (univ.filter (fun x => f x ≠ x)) := by simp [hij, hfi]
      have hjnot : j ∉ univ.filter (fun x => f x ≠ x) := by simp [hfj]
      have hle := hfmax g hg1 hg2
      rw [hfilt, card_insert_of_notMem hinot, card_insert_of_notMem hjnot] at hle
      omega
    -- Therefore the unmatched triangles U = Uidx.image tri are pairwise disjoint and disjoint from VM!
    let U := Uidx.image tri
    have hU_card : U.card = Uidx.card := Finset.card_image_of_injective _ htri_inj
    have hU_tri : ∀ T ∈ U, T ∈ G.cliqueFinset 3 := by
      intro T hT; obtain ⟨i, _, rfl⟩ := mem_image.mp hT
      exact (hE _ (mem_filter.mp (htri_mem i)).1).1
    have hU_disj : ∀ T₁ ∈ U, ∀ T₂ ∈ U, T₁ ≠ T₂ → Disjoint T₁ T₂ := by
      intro T₁ hT₁ T₂ hT₂ hne
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hT₁
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hT₂
      have hij : i ≠ j := fun h => hne (congrArg tri h)
      rw [Finset.disjoint_left]; intro u hui huj
      have huV' : u ∈ V' := hE'_sub_V' _ (htri_mem i) hui
      have huV2 : u ∈ V2 := by
        have hle := (hdeg_H' u huV').2
        have hpair : ({tri i, tri j} : Finset (Finset (Fin n))) ⊆ E'.filter (fun e => u ∈ e) := by
          intro e he; simp only [mem_insert, mem_singleton] at he
          rcases he with rfl | rfl <;> exact mem_filter.mpr ⟨htri_mem _, ‹_›⟩
        have hc2 := Finset.card_le_card hpair; rw [card_pair hne] at hc2
        exact mem_filter.mpr ⟨huV', by omega⟩
      have hpos : 0 < mult i j := by
        simp only [mult, hij, ↓reduceIte]
        exact Finset.card_pos.mpr ⟨u, mem_inter.mpr ⟨mem_inter.mpr ⟨hui, huj⟩, huV2⟩⟩
      have := hUidx_ind i hi j hj hij
      omega
    let Uverts := U.biUnion id
    have hUverts_card : Uverts.card = 3 * U.card := by
      dsimp only [Uverts]
      rw [card_biUnion (t := id) (fun T₁ hT₁ T₂ hT₂ hne => hU_disj T₁ hT₁ T₂ hT₂ hne)]
      calc ∑ T ∈ U, T.card = ∑ _T ∈ U, 3 := Finset.sum_congr rfl fun T hT =>
            (SimpleGraph.mem_cliqueFinset_iff.mp (hU_tri T hT)).2
        _ = 3 * U.card := by simp [mul_comm]
    have hVM_disj_U : Disjoint VM Uverts := by
      rw [Finset.disjoint_left]; intro u huVM huU
      obtain ⟨i, _, rfl⟩ := mem_image.mp huVM
      obtain ⟨T, hTU, huT⟩ := mem_biUnion.mp huU
      obtain ⟨k, hk, rfl⟩ := mem_image.mp hTU
      have hlti := (mem_filter.mp i.property).2
      have hfk := (mem_filter.mp hk).2
      have hik : i.val ≠ k := fun h => by rw [← h] at hfk; rw [hfk] at hlti; exact lt_irrefl _ hlti
      have hfik : f i.val ≠ k := fun h => by
        rw [← h, hf1] at hfk
        exact ne_of_lt hlti hfk
      have hsub3 : ({i.val, f i.val, k} : Finset (Fin m')) ⊆ univ.filter (fun t => vmatch i ∈ tri t) := by
        intro t ht; simp only [mem_insert, mem_singleton] at ht
        rcases ht with rfl | rfl | rfl
        · exact mem_filter.mpr ⟨mem_univ _, (mem_inter.mp (mem_inter.mp (hvmatch_spec i)).1).1⟩
        · exact mem_filter.mpr ⟨mem_univ _, (mem_inter.mp (mem_inter.mp (hvmatch_spec i)).1).2⟩
        · exact mem_filter.mpr ⟨mem_univ _, huT⟩
      have hc3 : ({i.val, f i.val, k} : Finset (Fin m')).card = 3 := by
        rw [card_insert_of_notMem (by simp [ne_of_lt hlti, hik]), card_insert_of_notMem (by simp [hfik]), card_singleton]
      have := Finset.card_le_card hsub3
      rw [hc3, hV2_two _ (mem_inter.mp (hvmatch_spec i)).2] at this; omega
    -- Berge bound: for each matched pair (i, f i), ∑ k ∈ Uidx, (mult i k + mult (f i) k) <= 2!
    have hberge_pair : ∀ i ∈ Mpairs, ∑ k ∈ Uidx, (mult i k + mult (f i) k) ≤ 2 := by
      intro i hi
      let j := f i
      have hlt := (mem_filter.mp hi).2
      have hij : i ≠ j := ne_of_lt hlt
      have hfj : f j = i := hf1 i
      have hmult_ij : 1 ≤ mult i j := hf2 i hij.symm
      -- No two distinct k₁, k₂ ∈ Uidx with mult i k₁ > 0 and mult j k₂ > 0!
      have hno_aug : ∀ k₁ ∈ Uidx, ∀ k₂ ∈ Uidx, k₁ ≠ k₂ → 0 < mult i k₁ → 0 < mult j k₂ → False := by
        intro k₁ hk₁ k₂ hk₂ hk12 hm1 hm2
        have hfk1 := (mem_filter.mp hk₁).2
        have hfk2 := (mem_filter.mp hk₂).2
        have hik1 : i ≠ k₁ := fun h => by rw [← h] at hfk1; rw [hfk1] at hlt; exact lt_irrefl _ hlt
        have hik2 : i ≠ k₂ := fun h => by rw [← h] at hfk2; rw [hfk2] at hlt; exact lt_irrefl _ hlt
        have hjk1 : j ≠ k₁ := fun h => by rw [← h, hfj] at hfk1; exact hij hfk1
        have hjk2 : j ≠ k₂ := fun h => by rw [← h, hfj] at hfk2; exact hij hfk2
        let g : Fin m' → Fin m' := fun x =>
          if x = i then k₁ else if x = k₁ then i
          else if x = j then k₂ else if x = k₂ then j else f x
        have hg1 : ∀ x, g (g x) = x := by
          intro x; dsimp only [g]
          by_cases h1 : x = i; · rw [h1]; simp [hik1.symm]
          by_cases h2 : x = k₁; · rw [h2]; simp [hik1]
          by_cases h3 : x = j; · rw [h3]; simp [hij.symm, hjk1, hjk2.symm, hik2.symm, hk12.symm]
          by_cases h4' : x = k₂; · rw [h4']; simp [hik2.symm, hk12.symm, hjk2.symm, hij.symm, hjk1]
          simp only [h1, h2, h3, h4', ↓reduceIte]
          have hfxi : f x ≠ i := fun h => h3 (by have := congrArg f h; rw [hf1] at this; exact this)
          have hfxj : f x ≠ j := fun h => h1 (by have := congrArg f h; rw [hf1, hfj] at this; exact this)
          have hfxk1 : f x ≠ k₁ := fun h => h2 (by have := congrArg f h; rw [hf1, hfk1] at this; exact this)
          have hfxk2 : f x ≠ k₂ := fun h => h4' (by have := congrArg f h; rw [hf1, hfk2] at this; exact this)
          simp [hfxi, hfxj, hfxk1, hfxk2, hf1]
        have hg2 : ∀ x, g x ≠ x → 0 < mult x (g x) := by
          intro x hx; dsimp only [g] at hx ⊢
          by_cases h1 : x = i; · rw [h1]; simp [hm1]
          by_cases h2 : x = k₁; · rw [h2]; simp [hik1.symm, hmult_sym, hm1]
          by_cases h3 : x = j; · rw [h3]; simp [hij.symm, hjk1, hm2]
          by_cases h4' : x = k₂; · subst h4'; simp only [hik2.symm, hk12.symm, hjk2.symm, ↓reduceIte]; rw [hmult_sym]; exact hm2
          simp only [h1, h2, h3, h4', ↓reduceIte] at hx ⊢; exact hf2 x hx
        have hfilt : univ.filter (fun x => g x ≠ x) =
            insert k₁ (insert k₂ (univ.filter (fun x => f x ≠ x))) := by
          ext x; simp only [mem_filter, mem_univ, true_and, mem_insert, g]
          constructor
          · intro hx
            by_cases h2 : x = k₁; · exact Or.inl h2
            by_cases h4' : x = k₂; · exact Or.inr (Or.inl h4')
            refine Or.inr (Or.inr ?_)
            by_cases h1 : x = i; · rw [h1]; exact hij.symm
            by_cases h3 : x = j; · rw [h3, hfj]; exact hij
            simpa [h1, h2, h3, h4'] using hx
          · rintro (rfl | rfl | hx)
            · simp [hik1.symm, hik1]
            · simp [hik2.symm, hk12.symm, hjk2.symm, hjk2]
            · by_cases h1 : x = i; · rw [h1]; simp [hik1.symm]
              by_cases h2 : x = k₁; · rw [h2] at hx; exact (hx hfk1).elim
              by_cases h3 : x = j; · rw [h3]; simp [hij.symm, hjk1, hjk2.symm]
              by_cases h4' : x = k₂; · rw [h4'] at hx; exact (hx hfk2).elim
              simpa [h1, h2, h3, h4'] using hx
        have hle := hfmax g hg1 hg2
        rw [hfilt, card_insert_of_notMem (by simp [hk12, hfk1]), card_insert_of_notMem (by simp [hfk2])] at hle
        omega
      change ∑ k ∈ Uidx, (mult i k + mult j k) ≤ 2
      by_cases hi0 : ∀ k ∈ Uidx, mult i k = 0
      · have hsum_j : ∑ k ∈ Uidx, mult j k + mult j i ≤ ∑ t : Fin m', mult j t := by
          have hinot : i ∉ Uidx := fun h => ne_of_lt hlt ((mem_filter.mp h).2).symm
          rw [add_comm, ← Finset.sum_insert hinot]
          exact Finset.sum_le_sum_of_subset (subset_univ _)
        have h1 : ∑ k ∈ Uidx, (mult i k + mult j k) = ∑ k ∈ Uidx, mult j k :=
          Finset.sum_congr rfl fun k hk => by rw [hi0 k hk, zero_add]
        have := hmult_deg j; rw [hmult_sym j i] at hsum_j; omega
      by_cases hj0 : ∀ k ∈ Uidx, mult j k = 0
      · have hsum_i : ∑ k ∈ Uidx, mult i k + mult i j ≤ ∑ t : Fin m', mult i t := by
          have hjnot : j ∉ Uidx := fun h => hij ((mem_filter.mp h).2.symm.trans hfj).symm
          rw [add_comm, ← Finset.sum_insert hjnot]
          exact Finset.sum_le_sum_of_subset (subset_univ _)
        have h1 : ∑ k ∈ Uidx, (mult i k + mult j k) = ∑ k ∈ Uidx, mult i k :=
          Finset.sum_congr rfl fun k hk => by rw [hj0 k hk, add_zero]
        have := hmult_deg i; omega
      · push Not at hi0 hj0
        obtain ⟨k₁, hk₁, hm1⟩ := hi0
        obtain ⟨k₂, hk₂, hm2⟩ := hj0
        have hk12 : k₁ = k₂ := by
          by_contra hne; exact hno_aug k₁ hk₁ k₂ hk₂ hne (Nat.pos_of_ne_zero hm1) (Nat.pos_of_ne_zero hm2)
        subst hk12
        have huniq : ∀ k ∈ Uidx, k ≠ k₁ → mult i k + mult j k = 0 := by
          intro k hk hne
          have h1 : mult i k = 0 := by
            by_contra h; exact hno_aug k hk k₁ hk₁ hne (Nat.pos_of_ne_zero h) (Nat.pos_of_ne_zero hm2)
          have h2 : mult j k = 0 := by
            by_contra h; exact hno_aug k₁ hk₁ k hk hne.symm (Nat.pos_of_ne_zero hm1) (Nat.pos_of_ne_zero h)
          omega
        rw [Finset.sum_eq_single k₁ (fun k hk hne => huniq k hk hne) (fun h => (h hk₁).elim)]
        have hfk1 := (mem_filter.mp hk₁).2
        have hik1 : i ≠ k₁ := fun h => by rw [← h] at hfk1; rw [hfk1] at hlt; exact lt_irrefl _ hlt
        have hjk1 : j ≠ k₁ := fun h => by rw [← h, hfj] at hfk1; exact hij hfk1
        have := hmult_noC3 i j k₁ hij hjk1 hik1
        omega
    -- Partition V2 into VM, V2_in, V2_cross
    let V2_cross := V2.filter (fun u => u ∈ Uverts)
    let V2_in := (V2 \ VM) \ V2_cross
    have hV2_part : VM.card + V2_in.card + V2_cross.card = V2.card := by
      have h1 : Disjoint VM V2_cross := Disjoint.mono_right (fun u hu => (mem_filter.mp hu).2) hVM_disj_U
      have h2 : V2_cross ⊆ V2 \ VM := fun u hu =>
        mem_sdiff.mpr ⟨(mem_filter.mp hu).1, fun huVM => Finset.disjoint_left.mp h1 huVM hu⟩
      have h3 := card_sdiff_add_card_eq_card h2
      have h4 := card_sdiff_add_card_eq_card hVM_sub_V2
      change V2_in.card + V2_cross.card = (V2 \ VM).card at h3
      omega
    -- e_cross = V2_cross.card <= 2 * ν
    have he_cross_le : V2_cross.card ≤ 2 * ν := by
      have heq : V2_cross.card = ∑ i ∈ Mpairs, ∑ k ∈ Uidx, (mult i k + mult (f i) k) := by
        have h1 : ∑ i ∈ Mpairs, ∑ k ∈ Uidx, (mult i k + mult (f i) k) =
            ∑ t ∈ univ.filter (fun t : Fin m' => f t ≠ t), ∑ k ∈ Uidx, mult t k := by
          have hpart : univ.filter (fun t : Fin m' => f t ≠ t) =
              Mpairs ∪ Mpairs.image f := by
            ext t; simp only [Mpairs, mem_union, mem_filter, mem_univ, true_and, mem_image]
            constructor
            · intro h; rcases lt_or_gt_of_ne h with h1 | h1
              · exact Or.inr ⟨f t, by rw [hf1]; exact h1, hf1 t⟩
              · exact Or.inl h1
            · rintro (h | ⟨s, hs, rfl⟩)
              · exact ne_of_gt h
              · rw [hf1]; exact ne_of_lt hs
          have hdisj : Disjoint Mpairs (Mpairs.image f) := by
            rw [Finset.disjoint_left]; intro t h1 h2
            obtain ⟨s, hs, rfl⟩ := mem_image.mp h2
            have := (mem_filter.mp h1).2; rw [hf1] at this
            have := (mem_filter.mp hs).2; omega
          rw [hpart, Finset.sum_union hdisj, Finset.sum_image (fun a _ b _ h => by have := congrArg f h; simpa [hf1] using this)]
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro i _
          rw [Finset.sum_add_distrib]
        rw [h1, Finset.sum_comm]
        -- For each k ∈ Uidx, ∑_{t matched} mult t k = ∑_t mult t k = |(tri k) ∩ V2|
        have h2 : ∑ k ∈ Uidx, ∑ t ∈ univ.filter (fun t : Fin m' => f t ≠ t), mult t k =
            ∑ k ∈ Uidx, (tri k ∩ V2).card := by
          apply Finset.sum_congr rfl; intro k hk
          rw [← hmult_row k]
          trans ∑ t ∈ univ.filter (fun t : Fin m' => f t ≠ t), mult k t
          · apply Finset.sum_congr rfl; intro t _; exact hmult_sym t k
          · refine Finset.sum_subset (subset_univ _) ?_
            intro t _ htnot
            have hft : f t = t := by by_contra h; exact htnot (mem_filter.mpr ⟨mem_univ _, h⟩)
            by_cases hkt : k = t
            · subst hkt; exact hmult_zero k
            · exact hUidx_ind k hk t (mem_filter.mpr ⟨mem_univ _, hft⟩) hkt
        rw [h2]
        -- And ∑_{k ∈ Uidx} |(tri k) ∩ V2| = |Uverts ∩ V2| = V2_cross.card!
        have h3 : V2_cross = Uidx.biUnion (fun k => tri k ∩ V2) := by
          ext u; simp only [V2_cross, Uverts, U, mem_filter, mem_biUnion, mem_image, mem_inter]
          constructor
          · rintro ⟨huV2, T, ⟨k, hk, rfl⟩, huT⟩; exact ⟨k, hk, huT, huV2⟩
          · rintro ⟨k, hk, huk, huV2⟩; exact ⟨huV2, tri k, ⟨k, hk, rfl⟩, huk⟩
        rw [h3, card_biUnion]
        intro k₁ hk₁ k₂ hk₂ hne
        exact Disjoint.mono inter_subset_left inter_subset_left
          (hU_disj _ (mem_image.mpr ⟨k₁, hk₁, rfl⟩) _ (mem_image.mpr ⟨k₂, hk₂, rfl⟩) (fun h => hne (htri_inj h)))
      rw [heq]
      calc ∑ i ∈ Mpairs, ∑ k ∈ Uidx, (mult i k + mult (f i) k)
          ≤ ∑ _i ∈ Mpairs, 2 := Finset.sum_le_sum fun i hi => hberge_pair i hi
        _ = 2 * ν := by simp [hMpairs_card, mul_comm]
    -- Count V'.card = 3 * m' - V2.card
    have hV'_card_eq : V'.card + V2.card = 3 * m' := by
      have h1 : ∑ u ∈ V', (E'.filter (fun e => u ∈ e)).card = 3 * m' := by
        simp_rw [Finset.card_filter]
        rw [Finset.sum_comm]
        calc ∑ e ∈ E', ∑ u ∈ V', (if u ∈ e then 1 else 0)
            = ∑ _e ∈ E', 3 := by
              apply Finset.sum_congr rfl; intro e he
              rw [← Finset.card_filter]
              have : V'.filter (fun u => u ∈ e) = e := by
                ext u; simp only [mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hE'_sub_V' e he h, h⟩⟩
              rw [this]; exact (SimpleGraph.mem_cliqueFinset_iff.mp (hE e (mem_filter.mp he).1).1).2
          _ = 3 * m' := by simp [m', mul_comm]
      have h2 : ∑ u ∈ V', (E'.filter (fun e => u ∈ e)).card = V'.card + V2.card := by
        have hpart := Finset.sum_filter_add_sum_filter_not (s := V')
          (p := fun u => (E'.filter (fun e => u ∈ e)).card = 2)
          (f := fun u => (E'.filter (fun e => u ∈ e)).card)
        have hA : ∑ u ∈ V2, (E'.filter (fun e => u ∈ e)).card = 2 * V2.card := by
          calc ∑ u ∈ V2, (E'.filter (fun e => u ∈ e)).card
              = ∑ _u ∈ V2, 2 := Finset.sum_congr rfl fun u hu => (mem_filter.mp hu).2
            _ = 2 * V2.card := by simp [mul_comm]
        have hB : ∑ u ∈ V'.filter (fun u => ¬ (E'.filter (fun e => u ∈ e)).card = 2),
            (E'.filter (fun e => u ∈ e)).card = (V'.filter (fun u => ¬ (E'.filter (fun e => u ∈ e)).card = 2)).card := by
          calc _ = ∑ _u ∈ V'.filter (fun u => ¬ (E'.filter (fun e => u ∈ e)).card = 2), 1 := by
                apply Finset.sum_congr rfl; intro u hu
                have hd := hdeg_H' u (mem_filter.mp hu).1
                have hne := (mem_filter.mp hu).2; omega
            _ = _ := by simp
        have hV2_add := Finset.card_filter_add_card_filter_not (s := V')
          (p := fun u => (E'.filter (fun e => u ∈ e)).card = 2)
        change V2.card + (V'.filter (fun u => ¬ (E'.filter (fun e => u ∈ e)).card = 2)).card = V'.card at hV2_add
        change (∑ u ∈ V2, _) + _ = _ at hpart
        omega
      omega
    -- Define U0 = V' \ (VM ∪ Uverts), and prove inc(S, U0) + 7 * V2.card <= 27 * ν!
    let U0 := V' \ (VM ∪ Uverts)
    have hVM_sub_V' : VM ⊆ V' := Subset.trans hVM_sub_V2 (filter_subset _ _)
    have hUverts_sub_V' : Uverts ⊆ V' := by
      intro u hu; obtain ⟨T, hTU, huT⟩ := mem_biUnion.mp hu
      obtain ⟨k, _, rfl⟩ := mem_image.mp hTU
      exact hE'_sub_V' _ (htri_mem k) huT
    have hU0_card : U0.card + ν + 3 * (m' - 2 * ν) = V'.card := by
      have hsub : VM ∪ Uverts ⊆ V' := union_subset hVM_sub_V' hUverts_sub_V'
      have h1 := card_sdiff_add_card_eq_card hsub
      change U0.card + (VM ∪ Uverts).card = V'.card at h1
      rw [card_union_of_disjoint hVM_disj_U, hVM_card, hUverts_card, hU_card] at h1
      have : Uidx.card = m' - 2 * ν := by omega
      omega
    have hV2in_sub_U0 : V2_in ⊆ U0 := by
      intro u hu
      have hu1 := (mem_sdiff.mp hu).1
      have huV2 := (mem_sdiff.mp hu1).1
      have hunotVM := (mem_sdiff.mp hu1).2
      have hunotC := (mem_sdiff.mp hu).2
      refine mem_sdiff.mpr ⟨(mem_filter.mp huV2).1, fun h => ?_⟩
      rcases mem_union.mp h with hVM | hU
      · exact hunotVM hVM
      · exact hunotC (mem_filter.mpr ⟨huV2, hU⟩)
    -- Define incidences between S and any set W ⊆ V \ S:
    -- inc(v, W) = ∑ e ∈ E.filter (v ∈ ·), (e ∩ W).card
    let inc : Fin n → Finset (Fin n) → ℕ := fun v W =>
      ∑ e ∈ E.filter (fun e => v ∈ e), (e ∩ W).card
    -- Double-counting: ∑ v ∈ S, inc v W = ∑ u ∈ W, (E \ E').filter (u ∈ ·) .card
    have hinc_eq : ∀ W : Finset (Fin n), W ⊆ V \ S →
        ∑ v ∈ S, inc v W = ∑ u ∈ W, ((E \ E').filter (fun e => u ∈ e)).card := by
      intro W hW
      have hL : ∑ v ∈ S, inc v W =
          ∑ v ∈ S, ∑ e ∈ E.filter (fun e => v ∈ e), ∑ u ∈ W, if u ∈ e then 1 else 0 := by
        apply Finset.sum_congr rfl; intro v _
        apply Finset.sum_congr rfl; intro e _
        rw [← Finset.card_filter]; congr 1; ext u; simp [and_comm]
      rw [hL]
      have h1 : ∀ v ∈ S, ∑ e ∈ E.filter (fun e => v ∈ e), ∑ u ∈ W, (if u ∈ e then 1 else 0) =
          ∑ u ∈ W, ∑ e ∈ E.filter (fun e => v ∈ e), (if u ∈ e then 1 else 0) :=
        fun _ _ => Finset.sum_comm
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      apply Finset.sum_congr rfl; intro u _
      have hcomp : E \ E' = S.biUnion (fun v => E.filter (fun e => v ∈ e)) := by
        ext e; simp only [E', mem_sdiff, mem_filter, mem_biUnion]
        constructor
        · rintro ⟨heE, hnot⟩
          have hnotd : ¬ Disjoint e S := fun hd => hnot ⟨heE, hd⟩
          rw [Finset.not_disjoint_iff] at hnotd
          obtain ⟨v, hve, hvS⟩ := hnotd
          exact ⟨v, hvS, heE, hve⟩
        · rintro ⟨v, hvS, heE, hve⟩
          refine ⟨heE, fun h => Finset.disjoint_left.mp h.2 hve hvS⟩
      have hdisjS : ∀ a ∈ S, ∀ b ∈ S, a ≠ b →
          Disjoint (E.filter (fun e => a ∈ e)) (E.filter (fun e => b ∈ e)) := by
        intro a ha b hb hab
        rw [Finset.disjoint_left]; intro e he1 he2
        exact hS_ind a ha b hb hab e (mem_filter.mp he1).1 ⟨(mem_filter.mp he1).2, (mem_filter.mp he2).2⟩
      rw [Finset.card_filter, hcomp, Finset.sum_biUnion (fun a ha b hb hab => hdisjS a ha b hb hab)]
    have hinc_U0 : ∑ v ∈ S, inc v U0 ≤ 2 * (U0.card - V2_in.card) + V2_in.card := by
      rw [hinc_eq U0 (Subset.trans (sdiff_subset) (filter_subset _ _))]
      have hsplit : U0 = V2_in ∪ (U0 \ V2_in) := (Finset.union_sdiff_of_subset hV2in_sub_U0).symm
      conv_lhs => rw [hsplit]
      rw [Finset.sum_union disjoint_sdiff_self_right]
      have hA : ∑ u ∈ V2_in, ((E \ E').filter (fun e => u ∈ e)).card ≤ V2_in.card := by
        calc _ ≤ ∑ _u ∈ V2_in, 1 := by
              refine Finset.sum_le_sum fun u hu => ?_
              have huV2 : u ∈ V2 := (mem_sdiff.mp (mem_sdiff.mp hu).1).1
              have huV : u ∈ V := (mem_sdiff.mp (mem_filter.mp (mem_filter.mp huV2).1).1).1
              have hle3 := (hdeg13 u huV).2
              have heq2 := (mem_filter.mp huV2).2
              have hpart : ((E \ E').filter (fun e => u ∈ e)).card + (E'.filter (fun e => u ∈ e)).card =
                  (E.filter (fun e => u ∈ e)).card := by
                rw [← card_union_of_disjoint (Disjoint.mono (filter_subset _ _) (filter_subset _ _) disjoint_sdiff_self_left)]
                congr 1; ext e; simp only [mem_union, mem_filter, mem_sdiff]
                constructor
                · rintro (⟨⟨heE, _⟩, hue⟩ | ⟨heE', hue⟩)
                  · exact ⟨heE, hue⟩
                  · exact ⟨(mem_filter.mp heE').1, hue⟩
                · rintro ⟨heE, hue⟩
                  by_cases h : e ∈ E'
                  · exact Or.inr ⟨h, hue⟩
                  · exact Or.inl ⟨⟨heE, h⟩, hue⟩
              omega
          _ = V2_in.card := by simp
      have hB : ∑ u ∈ U0 \ V2_in, ((E \ E').filter (fun e => u ∈ e)).card ≤ 2 * (U0 \ V2_in).card := by
        calc _ ≤ ∑ _u ∈ U0 \ V2_in, 2 := by
              refine Finset.sum_le_sum fun u hu => ?_
              have huV' : u ∈ V' := (mem_sdiff.mp (mem_sdiff.mp hu).1).1
              have huV : u ∈ V := (mem_sdiff.mp (mem_filter.mp huV').1).1
              have hle3 := (hdeg13 u huV).2
              have hge1 := (hdeg_H' u huV').1
              have hpart : ((E \ E').filter (fun e => u ∈ e)).card + (E'.filter (fun e => u ∈ e)).card =
                  (E.filter (fun e => u ∈ e)).card := by
                rw [← card_union_of_disjoint (Disjoint.mono (filter_subset _ _) (filter_subset _ _) disjoint_sdiff_self_left)]
                congr 1; ext e; simp only [mem_union, mem_filter, mem_sdiff]
                constructor
                · rintro (⟨⟨heE, _⟩, hue⟩ | ⟨heE', hue⟩)
                  · exact ⟨heE, hue⟩
                  · exact ⟨(mem_filter.mp heE').1, hue⟩
                · rintro ⟨heE, hue⟩
                  by_cases h : e ∈ E'
                  · exact Or.inr ⟨h, hue⟩
                  · exact Or.inl ⟨⟨heE, h⟩, hue⟩
              omega
          _ = 2 * (U0 \ V2_in).card := by simp [mul_comm]
      rw [card_sdiff_of_subset hV2in_sub_U0] at hB
      omega
    have hV2in_le_U0 : V2_in.card ≤ U0.card := Finset.card_le_card hV2in_sub_U0
    have hcharge_U0 : (∑ v ∈ S, inc v U0) + 7 * V2.card ≤ 27 * ν := by
      have hm'_ge : 2 * ν ≤ m' := by omega
      omega
    have hinc_Z : ∑ v ∈ S, inc v Z ≤ 3 * Z.card := by
      rw [hinc_eq Z sdiff_subset]
      calc _ ≤ ∑ _u ∈ Z, 3 := by
            refine Finset.sum_le_sum fun u hu => ?_
            have huV : u ∈ V := (mem_sdiff.mp (mem_sdiff.mp hu).1).1
            exact le_trans (Finset.card_le_card (filter_subset_filter _ sdiff_subset)) (hdeg13 u huV).2
        _ = 3 * Z.card := by simp [mul_comm]
    -- Step 5: Finite product-space averaging over Ω = (↥U → Fin 3)!
    have hU_pick_ex : ∀ T : ↥U, ∃ p : Fin 3 → Fin n, (∀ i, p i ∈ T.val) ∧ Function.Injective p := by
      intro T
      have hc3 : T.val.card = 3 := (SimpleGraph.mem_cliqueFinset_iff.mp (hU_tri T.val T.property)).2
      let eqv : Fin 3 ≃ ↥T.val := (Equiv.cast (by simp [hc3])).trans (Fintype.equivFin ↥T.val).symm
      exact ⟨fun i => (eqv i).val, fun i => (eqv i).property, fun i j h => eqv.injective (Subtype.ext h)⟩
    choose pick hpick_mem hpick_inj using hU_pick_ex
    let Xω : (↥U → Fin 3) → Finset (Fin n) := fun ω => VM ∪ (univ.image (fun T : ↥U => pick T (ω T)))
    let Shit : (↥U → Fin 3) → Finset (Fin n) := fun ω =>
      S.filter (fun v => ∀ e ∈ E.filter (fun e => v ∈ e), ((e.erase v) ∩ Xω ω).Nonempty)
    -- Per-vertex bound for each v ∈ S:
    have hper_v : ∀ v ∈ S,
        6 * 3 ^ U.card ≤
          (3 * inc v U0 + 7 * inc v Z) * 3 ^ U.card +
          3 * 27 * (univ.filter (fun ω : ↥U → Fin 3 => v ∈ Shit ω)).card := by
      intro v hvS
      have h3pos : 0 < 3 ^ U.card := by positivity
      by_cases hZpos : 1 ≤ inc v Z
      · nlinarith
      by_cases hU0ge2 : 2 ≤ inc v U0
      · nlinarith
      have hZ0 : inc v Z = 0 := by omega
      -- Extract the 3 hyperedges containing v: e1, e2, e3
      have hv3 : (E.filter (fun e => v ∈ e)).card = 3 := (mem_filter.mp (hS_sub_V3 hvS)).2
      obtain ⟨e₁, e₂, e₃, h12, h13, h23, hE3⟩ := Finset.card_eq_three.mp hv3
      have he_mem : ∀ e, e ∈ ({e₁, e₂, e₃} : Finset (Finset (Fin n))) → e ∈ E ∧ v ∈ e := fun e he =>
        mem_filter.mp (hE3 ▸ he)
      have hpair_of : ∀ e, e ∈ ({e₁, e₂, e₃} : Finset (Finset (Fin n))) →
          ∃ a b : Fin n, e.erase v = {a, b} ∧ G.Adj v a ∧ G.Adj v b ∧ G.Adj a b := by
        intro e he
        obtain ⟨heE, hve⟩ := he_mem e he
        have hcl := SimpleGraph.mem_cliqueFinset_iff.mp (hE e heE).1
        have hc2 : (e.erase v).card = 2 := by rw [card_erase_of_mem hve, hcl.2]
        obtain ⟨a, b, hab, hab_eq⟩ := Finset.card_eq_two.mp hc2
        have ha : a ∈ e.erase v := hab_eq ▸ by simp
        have hb : b ∈ e.erase v := hab_eq ▸ by simp
        exact ⟨a, b, hab_eq,
          hcl.1 hve (mem_of_mem_erase ha) (ne_of_mem_erase ha).symm,
          hcl.1 hve (mem_of_mem_erase hb) (ne_of_mem_erase hb).symm,
          hcl.1 (mem_of_mem_erase ha) (mem_of_mem_erase hb) hab⟩
      obtain ⟨a₁, b₁, heq1, hadj1⟩ := hpair_of e₁ (by simp)
      obtain ⟨a₂, b₂, heq2, hadj2⟩ := hpair_of e₂ (by simp)
      obtain ⟨a₃, b₃, heq3, hadj3⟩ := hpair_of e₃ (by simp)
      -- Every vertex in {a₁,b₁,a₂,b₂,a₃,b₃} is in V' = VM ∪ U0 ∪ Uverts (since inc v Z = 0 and S is independent!)
      have hcov : ∀ x ∈ ({a₁, b₁, a₂, b₂, a₃, b₃} : Finset (Fin n)),
          x ∈ VM ∨ x ∈ U0 ∨ ∃ T : ↥U, ∃ i : Fin 3, pick T i = x := by
        intro x hx
        have hx_in_e : ∃ e ∈ E.filter (fun e => v ∈ e), x ∈ e.erase v := by
          simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨e₁, hE3 ▸ by simp, heq1 ▸ by simp⟩
          · exact ⟨e₁, hE3 ▸ by simp, heq1 ▸ by simp⟩
          · exact ⟨e₂, hE3 ▸ by simp, heq2 ▸ by simp⟩
          · exact ⟨e₂, hE3 ▸ by simp, heq2 ▸ by simp⟩
          · exact ⟨e₃, hE3 ▸ by simp, heq3 ▸ by simp⟩
          · exact ⟨e₃, hE3 ▸ by simp, heq3 ▸ by simp⟩
        obtain ⟨e, heF, hxe⟩ := hx_in_e
        have hxV : x ∈ V := (hE e (mem_filter.mp heF).1).2 (mem_of_mem_erase hxe)
        have hxnotS : x ∉ S := fun hxS =>
          hS_ind v hvS x hxS (ne_of_mem_erase hxe).symm e (mem_filter.mp heF).1 ⟨(mem_filter.mp heF).2, mem_of_mem_erase hxe⟩
        have hxnotZ : x ∉ Z := by
          intro hxZ
          have hpos : 0 < (e ∩ Z).card := Finset.card_pos.mpr ⟨x, mem_inter.mpr ⟨mem_of_mem_erase hxe, hxZ⟩⟩
          have hle := Finset.single_le_sum (f := fun e => (e ∩ Z).card) (fun _ _ => Nat.zero_le _) heF
          change (e ∩ Z).card ≤ inc v Z at hle
          omega
        have hxV' : x ∈ V' := by
          by_contra hnot
          exact hxnotZ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hxV, hxnotS⟩, hnot⟩)
        by_cases hxVM : x ∈ VM
        · exact Or.inl hxVM
        by_cases hxU : x ∈ Uverts
        · obtain ⟨T, hTU, hxT⟩ := mem_biUnion.mp hxU
          -- Since pick ⟨T, hTU⟩ : Fin 3 → T is injective and |T| = 3, it is surjective!
          have hsurj : (univ.image (pick ⟨T, hTU⟩)) = T :=
            Finset.eq_of_subset_of_card_le
              (fun y hy => by obtain ⟨i, _, rfl⟩ := mem_image.mp hy; exact hpick_mem ⟨T, hTU⟩ i)
              (by rw [Finset.card_image_of_injective _ (hpick_inj ⟨T, hTU⟩), Finset.card_univ, Fintype.card_fin]
                  have := (SimpleGraph.mem_cliqueFinset_iff.mp (hU_tri T hTU)).2; omega)
          rw [← hsurj] at hxT
          obtain ⟨i, _, hi⟩ := mem_image.mp hxT
          exact Or.inr (Or.inr ⟨⟨T, hTU⟩, i, hi⟩)
        · exact Or.inr (Or.inl (mem_sdiff.mpr ⟨hxV', fun h => by rcases mem_union.mp h with h1 | h2; exact hxVM h1; exact hxU h2⟩))
      -- Show inc v U0 equals the 6-slot sum!
      have hinc_eq6 : inc v U0 =
          (if a₁ ∈ U0 then 1 else 0) + (if b₁ ∈ U0 then 1 else 0) +
          (if a₂ ∈ U0 then 1 else 0) + (if b₂ ∈ U0 then 1 else 0) +
          (if a₃ ∈ U0 then 1 else 0) + (if b₃ ∈ U0 then 1 else 0) := by
        dsimp only [inc]; rw [hE3]
        have hnot1 : e₁ ∉ ({e₂, e₃} : Finset (Finset (Fin n))) := by simp [h12, h13]
        have hnot2 : e₂ ∉ ({e₃} : Finset (Finset (Fin n))) := by simp [h23]
        rw [Finset.sum_insert hnot1, Finset.sum_insert hnot2, Finset.sum_singleton]
        have hvnotU0 : v ∉ U0 := fun hv0 => (mem_sdiff.mp (mem_filter.mp (mem_sdiff.mp hv0).1).1).2 hvS
        have hpair_card : ∀ (e : Finset (Fin n)) (a b : Fin n), v ∈ e → e.erase v = {a, b} → a ≠ b →
            (e ∩ U0).card = (if a ∈ U0 then 1 else 0) + (if b ∈ U0 then 1 else 0) := by
          intro e a b hve heq hab
          have h1 : e ∩ U0 = (e.erase v) ∩ U0 := by
            ext x; simp only [mem_inter, mem_erase]
            exact ⟨fun ⟨hx, hx0⟩ => ⟨⟨fun h => hvnotU0 (h ▸ hx0), hx⟩, hx0⟩, fun ⟨⟨_, hx⟩, hx0⟩ => ⟨hx, hx0⟩⟩
          rw [h1, heq]
          by_cases ha : a ∈ U0 <;> by_cases hb : b ∈ U0
          · have : ({a, b} : Finset (Fin n)) ∩ U0 = {a, b} := by ext x; simp [ha, hb]
            rw [this, card_pair hab]; simp [ha, hb]
          · have : ({a, b} : Finset (Fin n)) ∩ U0 = {a} := by ext x; simp [ha, hb]
            rw [this, card_singleton]; simp [ha, hb]
          · have : ({a, b} : Finset (Fin n)) ∩ U0 = {b} := by ext x; simp [ha, hb]
            rw [this, card_singleton]; simp [ha, hb]
          · have : ({a, b} : Finset (Fin n)) ∩ U0 = ∅ := by ext x; simp [ha, hb]
            rw [this, card_empty]; simp [ha, hb]
        rw [hpair_card e₁ a₁ b₁ (he_mem e₁ (by simp)).2 heq1 hadj1.2.2.ne,
            hpair_card e₂ a₂ b₂ (he_mem e₂ (by simp)).2 heq2 hadj2.2.2.ne,
            hpair_card e₃ a₃ b₃ (he_mem e₃ (by simp)).2 heq3 hadj3.2.2.ne]
        omega
      -- Show hit ω ↔ v ∈ Shit ω!
      have hhit_iff : ∀ ω : ↥U → Fin 3,
          ((a₁ ∈ Xω ω ∨ b₁ ∈ Xω ω) ∧ (a₂ ∈ Xω ω ∨ b₂ ∈ Xω ω) ∧ (a₃ ∈ Xω ω ∨ b₃ ∈ Xω ω)) →
          v ∈ Shit ω := by
        intro ω ⟨hh1, hh2, hh3⟩
        refine mem_filter.mpr ⟨hvS, fun e he => ?_⟩
        rw [hE3] at he; simp only [mem_insert, mem_singleton] at he
        rcases he with rfl | rfl | rfl
        · rw [heq1]; rcases hh1 with h | h
          · exact ⟨a₁, mem_inter.mpr ⟨by simp, h⟩⟩
          · exact ⟨b₁, mem_inter.mpr ⟨by simp, h⟩⟩
        · rw [heq2]; rcases hh2 with h | h
          · exact ⟨a₂, mem_inter.mpr ⟨by simp, h⟩⟩
          · exact ⟨b₂, mem_inter.mpr ⟨by simp, h⟩⟩
        · rw [heq3]; rcases hh3 with h | h
          · exact ⟨a₃, mem_inter.mpr ⟨by simp, h⟩⟩
          · exact ⟨b₃, mem_inter.mpr ⟨by simp, h⟩⟩
      have hloc := local_hit_bound h4 U hU_tri hU_disj pick hpick_mem hpick_inj VM U0
        v a₁ b₁ a₂ b₂ a₃ b₃ hadj1 hadj2 hadj3 hcov
      have hcard_le : (univ.filter (fun ω : ↥U → Fin 3 =>
          (a₁ ∈ Xω ω ∨ b₁ ∈ Xω ω) ∧ (a₂ ∈ Xω ω ∨ b₂ ∈ Xω ω) ∧ (a₃ ∈ Xω ω ∨ b₃ ∈ Xω ω))).card ≤
          (univ.filter (fun ω : ↥U → Fin 3 => v ∈ Shit ω)).card :=
        Finset.card_le_card fun ω hω => mem_filter.mpr ⟨mem_univ _, hhit_iff ω (mem_filter.mp hω).2⟩
      by_cases hU0_0 : inc v U0 = 0
      · have hb0 := hloc.1 (hinc_eq6.symm.trans hU0_0)
        dsimp only at hb0; change 2 * 3 ^ U.card ≤ 27 * (univ.filter (fun ω : ↥U → Fin 3 =>
          (a₁ ∈ Xω ω ∨ b₁ ∈ Xω ω) ∧ (a₂ ∈ Xω ω ∨ b₂ ∈ Xω ω) ∧ (a₃ ∈ Xω ω ∨ b₃ ∈ Xω ω))).card at hb0
        rw [hU0_0, hZ0]; omega
      · have hU0_1 : inc v U0 = 1 := by omega
        have hb1 := hloc.2 (hinc_eq6.symm.trans hU0_1)
        dsimp only at hb1; change 3 ^ U.card ≤ 27 * (univ.filter (fun ω : ↥U → Fin 3 =>
          (a₁ ∈ Xω ω ∨ b₁ ∈ Xω ω) ∧ (a₂ ∈ Xω ω ∨ b₂ ∈ Xω ω) ∧ (a₃ ∈ Xω ω ∨ b₃ ∈ Xω ω))).card at hb1
        rw [hU0_1, hZ0]; omega
    -- Sum hper_v over v ∈ S and apply pigeonhole over ω : ↥U → Fin 3!
    have hsum_all : 6 * S.card * 3 ^ U.card ≤
        (3 * (∑ v ∈ S, inc v U0) + 7 * (∑ v ∈ S, inc v Z)) * 3 ^ U.card +
        3 * 27 * ∑ ω : ↥U → Fin 3, (Shit ω).card := by
      have h1 := Finset.sum_le_sum fun v hv => hper_v v hv
      have hL : ∑ _v ∈ S, 6 * 3 ^ U.card = 6 * S.card * 3 ^ U.card := by simp; ring
      have hR1 : ∑ v ∈ S, (3 * inc v U0 + 7 * inc v Z) * 3 ^ U.card =
          (3 * (∑ v ∈ S, inc v U0) + 7 * (∑ v ∈ S, inc v Z)) * 3 ^ U.card := by
        rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      have hR2 : ∑ v ∈ S, 3 * 27 * (univ.filter (fun ω : ↥U → Fin 3 => v ∈ Shit ω)).card =
          3 * 27 * ∑ ω : ↥U → Fin 3, (Shit ω).card := by
        rw [← Finset.mul_sum]
        congr 1
        simp_rw [Finset.card_filter]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro ω _
        rw [← Finset.card_filter]
        congr 1; ext v; simp only [mem_filter, Shit]; tauto
      rw [hL, Finset.sum_add_distrib, hR1, hR2] at h1
      exact h1
    -- Combine with hcharge_U0 and hinc_Z:
    have hsum_clean : (2 * S.card + 7 * V2.card) * 3 ^ U.card ≤
        (27 * ν + 7 * Z.card) * 3 ^ U.card + ∑ ω : ↥U → Fin 3, 27 * (Shit ω).card := by
      rw [← Finset.mul_sum]
      have h3pow : 0 < 3 ^ U.card := by positivity
      have hmul : 3 * ((2 * S.card + 7 * V2.card) * 3 ^ U.card) ≤
          3 * ((27 * ν + 7 * Z.card) * 3 ^ U.card + 27 * ∑ ω : ↥U → Fin 3, (Shit ω).card) := by
        have hstep1 : 3 * (∑ v ∈ S, inc v U0) + 21 * V2.card ≤ 81 * ν := by omega
        have hstep2 : 7 * (∑ v ∈ S, inc v Z) ≤ 21 * Z.card := by omega
        nlinarith
      omega
    -- Pigeonhole: there exists ω₀ : ↥U → Fin 3 achieving at least the average!
    have hex_ω : ∃ ω₀ : ↥U → Fin 3,
        2 * S.card + 7 * V2.card ≤ 27 * ν + 7 * Z.card + 27 * (Shit ω₀).card := by
      by_contra hall
      push Not at hall
      have hlt : ∑ ω : ↥U → Fin 3, (27 * ν + 7 * Z.card + 27 * (Shit ω).card) <
          ∑ _ω : ↥U → Fin 3, (2 * S.card + 7 * V2.card) := by
        refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun ω _ => hall ω
      have hcard_Ω : (univ : Finset (↥U → Fin 3)).card = 3 ^ U.card := by
        rw [Finset.card_univ, Fintype.card_pi]
        simp only [Fintype.card_fin, Finset.prod_const, Finset.card_univ, Fintype.card_coe]
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Finset.sum_const, smul_eq_mul, hcard_Ω] at hlt
      nlinarith
    obtain ⟨ω₀, hω₀⟩ := hex_ω
    -- Construct the final transversal X = Xω ω₀ ∪ (S \ Shit ω₀)!
    refine ⟨Xω ω₀ ∪ (S \ Shit ω₀), ?_, ?_, ?_⟩
    · refine union_subset (union_subset (Subset.trans hVM_sub_V' (Subset.trans (filter_subset _ _) sdiff_subset)) ?_)
        (Subset.trans sdiff_subset hS_sub_V)
      intro x hx; obtain ⟨T, _, rfl⟩ := mem_image.mp hx
      exact (mem_sdiff.mp (mem_filter.mp (hUverts_sub_V' (mem_biUnion.mpr ⟨T.val, T.property, hpick_mem T (ω₀ T)⟩))).1).1
    · intro e heE
      by_cases heE' : e ∈ E'
      · let i := eE.symm ⟨e, heE'⟩
        have htri_i : tri i = e := by simp [tri, i]
        by_cases hfi : f i = i
        · have hiU : i ∈ Uidx := mem_filter.mpr ⟨mem_univ _, hfi⟩
          have hTU : tri i ∈ U := mem_image.mpr ⟨i, hiU, rfl⟩
          refine ⟨pick ⟨tri i, hTU⟩ (ω₀ ⟨tri i, hTU⟩), mem_inter.mpr ⟨?_, ?_⟩⟩
          · rw [← htri_i]; exact hpick_mem ⟨tri i, hTU⟩ _
          · exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨⟨tri i, hTU⟩, mem_univ _, rfl⟩))
        · rcases lt_or_gt_of_ne hfi with hlt | hlt
          · have hfiM : f i ∈ Mpairs := mem_filter.mpr ⟨mem_univ _, by rw [hf1]; exact hlt⟩
            have hspec := hvmatch_spec ⟨f i, hfiM⟩
            dsimp only at hspec; rw [hf1] at hspec
            refine ⟨vmatch ⟨f i, hfiM⟩, mem_inter.mpr ⟨?_, ?_⟩⟩
            · rw [← htri_i]; exact (mem_inter.mp (mem_inter.mp hspec).1).2
            · exact mem_union_left _ (mem_union_left _ (mem_image.mpr ⟨⟨f i, hfiM⟩, mem_univ _, rfl⟩))
          · have hiM : i ∈ Mpairs := mem_filter.mpr ⟨mem_univ _, hlt⟩
            have hspec := hvmatch_spec ⟨i, hiM⟩
            refine ⟨vmatch ⟨i, hiM⟩, mem_inter.mpr ⟨?_, ?_⟩⟩
            · rw [← htri_i]; exact (mem_inter.mp (mem_inter.mp hspec).1).1
            · exact mem_union_left _ (mem_union_left _ (mem_image.mpr ⟨⟨i, hiM⟩, mem_univ _, rfl⟩))
      · have hnotd : ¬ Disjoint e S := fun hd => heE' (mem_filter.mpr ⟨heE, hd⟩)
        rw [Finset.not_disjoint_iff] at hnotd
        obtain ⟨v, hve, hvS⟩ := hnotd
        by_cases hvhit : v ∈ Shit ω₀
        · obtain ⟨x, hx⟩ := (mem_filter.mp hvhit).2 e (mem_filter.mpr ⟨heE, hve⟩)
          exact ⟨x, mem_inter.mpr ⟨mem_of_mem_erase (mem_inter.mp hx).1, mem_union_left _ (mem_inter.mp hx).2⟩⟩
        · exact ⟨v, mem_inter.mpr ⟨hve, mem_union_right _ (mem_sdiff.mpr ⟨hvS, hvhit⟩)⟩⟩
    · -- Size bound: |X| <= ν + |U| + (|S| - |Shit ω₀|) = m' - ν + |S| - |Shit ω₀|
      have hX_le : (Xω ω₀ ∪ (S \ Shit ω₀)).card ≤ ν + U.card + (S.card - (Shit ω₀).card) := by
        calc (Xω ω₀ ∪ (S \ Shit ω₀)).card
            ≤ (Xω ω₀).card + (S \ Shit ω₀).card := card_union_le _ _
          _ ≤ (VM.card + (univ.image (fun T : ↥U => pick T (ω₀ T))).card) + (S.card - (Shit ω₀).card) := by
              have h1 : (Xω ω₀).card ≤ VM.card + (univ.image (fun T : ↥U => pick T (ω₀ T))).card :=
                card_union_le VM (univ.image (fun T : ↥U => pick T (ω₀ T)))
              have h2 : (S \ Shit ω₀).card = S.card - (Shit ω₀).card :=
                card_sdiff_of_subset (filter_subset _ S)
              omega
          _ ≤ ν + U.card + (S.card - (Shit ω₀).card) := by
              have h3 : (univ.image (fun T : ↥U => pick T (ω₀ T))).card ≤ U.card := by
                calc _ ≤ (univ : Finset ↥U).card := Finset.card_image_le
                  _ = U.card := by rw [Finset.card_univ, Fintype.card_coe]
              rw [hVM_card]; omega
      have hShit_le : (Shit ω₀).card ≤ S.card := card_filter_le _ _
      omega

private lemma transversal_27_7_6 {n : ℕ} {G : SimpleGraph (Fin n)} (h4 : G.CliqueFree 4) :
    ∃ X : Finset (Fin n),
      (∀ a b c : Fin n, G.Adj a b → G.Adj a c → G.Adj b c → a ∈ X ∨ b ∈ X ∨ c ∈ X) ∧
      27 * X.card ≤ 7 * n + 6 * (G.cliqueFinset 3).card := by
  obtain ⟨X, _, hhit, hcard⟩ := transversal_27_7_6_hypergraph h4 univ (G.cliqueFinset 3)
    (fun e he => ⟨he, subset_univ e⟩)
  rw [Finset.card_univ, Fintype.card_fin] at hcard
  refine ⟨X, ?_, hcard⟩
  intro a b c hab hac hbc
  have hcl : ({a, b, c} : Finset (Fin n)) ∈ G.cliqueFinset 3 := by
    rw [SimpleGraph.mem_cliqueFinset_iff]
    refine ⟨?_, ?_⟩
    · intro x hx y hy hxy
      simp only [mem_coe, mem_insert, mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact (hxy rfl).elim
      · exact hab
      · exact hac
      · exact hab.symm
      · exact (hxy rfl).elim
      · exact hbc
      · exact hac.symm
      · exact hbc.symm
      · exact (hxy rfl).elim
    · rw [card_insert_of_notMem (by simp [hab.ne, hac.ne]), card_insert_of_notMem (by simp [hbc.ne]), card_singleton]
  obtain ⟨x, hx⟩ := hhit _ hcl
  have hx1 := (mem_inter.mp hx).1
  have hx2 := (mem_inter.mp hx).2
  simp only [mem_insert, mem_singleton] at hx1
  rcases hx1 with rfl | rfl | rfl
  · exact Or.inl hx2
  · exact Or.inr (Or.inl hx2)
  · exact Or.inr (Or.inr hx2)

private lemma card_filter_add_not {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x => ¬ p x)).card = s.card := by
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr (fun _ _ hp hnp => hnp hp))]
  congr 1
  ext x
  simp only [mem_union, mem_filter]
  tauto

private lemma sum_filter_adj_even {m : ℕ} (G : SimpleGraph (Fin m)) (S : Finset (Fin m)) :
    Even (∑ v ∈ S, (S.filter (G.Adj v)).card) := by
  let P := (S ×ˢ S).filter (fun p => G.Adj p.1 p.2)
  have hcard : ∑ v ∈ S, (S.filter (G.Adj v)).card = P.card := by
    rw [Finset.card_filter, Finset.sum_product]
    apply Finset.sum_congr rfl
    intro v _
    rw [Finset.card_filter]
  rw [hcard]
  let P1 := P.filter (fun p => p.1.val < p.2.val)
  let P2 := P.filter (fun p => p.2.val < p.1.val)
  have hdisj : Disjoint P1 P2 := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have h1 := (mem_filter.mp hp1).2
    have h2 := (mem_filter.mp hp2).2
    omega
  have hunion : P1 ∪ P2 = P := by
    ext p
    simp only [P1, P2, mem_union, mem_filter]
    constructor
    · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
    · intro hp
      have hadj : G.Adj p.1 p.2 := (mem_filter.mp hp).2
      have hne : p.1.val ≠ p.2.val := fun h => hadj.ne (Fin.ext h)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl ⟨hp, hlt⟩
      · exact Or.inr ⟨hp, hgt⟩
  have hbij : P1.card = P2.card := by
    apply Finset.card_bij (fun p _ => (p.2, p.1))
    · intro p hp
      simp only [P1, P2, P, mem_filter, mem_product] at hp ⊢
      exact ⟨⟨⟨hp.1.1.2, hp.1.1.1⟩, hp.1.2.symm⟩, hp.2⟩
    · intro p₁ _ p₂ _ heq
      cases p₁; cases p₂; simp only [Prod.mk.injEq] at heq; exact Prod.ext heq.2 heq.1
    · intro p hp
      refine ⟨(p.2, p.1), ?_, by simp⟩
      simp only [P1, P2, P, mem_filter, mem_product] at hp ⊢
      exact ⟨⟨⟨hp.1.1.2, hp.1.1.1⟩, hp.1.2.symm⟩, hp.2⟩
  rw [← hunion, Finset.card_union_of_disjoint hdisj, hbij]
  exact ⟨P2.card, rfl⟩

private lemma no_tri_of_adj_cliqueFree4 {m : ℕ} {G : SimpleGraph (Fin m)}
    (h4 : G.CliqueFree 4) (v : Fin m) {S : Finset (Fin m)}
    (hS : ∀ x ∈ S, G.Adj v x) :
    ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c) := by
  intro a ha b hb c hc ⟨hab, hac, hbc⟩
  have hva := hS a ha
  have hvb := hS b hb
  have hvc := hS c hc
  apply h4 {v, a, b, c}
  refine ⟨?_, ?_⟩
  · intro x hx y hy hxy
    simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
    · exact absurd rfl hxy
    · exact hva
    · exact hvb
    · exact hvc
    · exact hva.symm
    · exact absurd rfl hxy
    · exact hab
    · exact hac
    · exact hvb.symm
    · exact hab.symm
    · exact absurd rfl hxy
    · exact hbc
    · exact hvc.symm
    · exact hac.symm
    · exact hbc.symm
    · exact absurd rfl hxy
  · rw [card_insert_of_notMem (by simp [hva.ne, hvb.ne, hvc.ne]),
      card_insert_of_notMem (by simp [hab.ne, hac.ne]), card_pair hbc.ne]

private lemma ramsey_4_1 {m : ℕ} (G : SimpleGraph (Fin m)) (S : Finset (Fin m))
    (hS : 1 ≤ S.card) :
    ∃ I ⊆ S, I.card = 1 ∧ ∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b := by
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  refine ⟨{v}, singleton_subset_iff.mpr hv, card_singleton v, ?_⟩
  intro a ha b hb
  rw [mem_singleton.mp ha, mem_singleton.mp hb]
  exact G.loopless.irrefl _

private lemma ramsey_4_2 {m : ℕ} {G : SimpleGraph (Fin m)} (h4 : G.CliqueFree 4)
    (S : Finset (Fin m)) (hS : 4 ≤ S.card) :
    ∃ I ⊆ S, I.card = 2 ∧ ∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b := by
  by_contra hno
  push Not at hno
  obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq hS
  apply h4 T
  refine ⟨?_, hTcard⟩
  intro a ha b hb hab
  by_contra hna
  have hsub : ({a, b} : Finset (Fin m)) ⊆ S := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hTS ha
    · exact hTS hb
  obtain ⟨x, hx, y, hy, hxy⟩ := hno {a, b} hsub (card_pair hab)
  simp only [mem_insert, mem_singleton] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact G.loopless.irrefl _ hxy
  · exact hna hxy
  · exact hna hxy.symm
  · exact G.loopless.irrefl _ hxy

private lemma ramsey_3_3 {m : ℕ} {G : SimpleGraph (Fin m)} (S : Finset (Fin m))
    (h3 : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c))
    (hS : 6 ≤ S.card) :
    ∃ I ⊆ S, I.card = 3 ∧ ∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b := by
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  let N := (S.erase v).filter (G.Adj v)
  let M := (S.erase v).filter (fun u => ¬ G.Adj v u)
  have hNM : N.card + M.card = S.card - 1 := by
    rw [card_filter_add_not, card_erase_of_mem hv]
  by_cases hN : 3 ≤ N.card
  · obtain ⟨I, hIN, hIcard⟩ := Finset.exists_subset_card_eq hN
    refine ⟨I, hIN.trans ((filter_subset _ _).trans (erase_subset _ _)), hIcard, ?_⟩
    intro a ha b hb hab
    have haN := mem_filter.mp (hIN ha)
    have hbN := mem_filter.mp (hIN hb)
    exact h3 v hv a (mem_of_mem_erase haN.1) b (mem_of_mem_erase hbN.1) ⟨haN.2, hbN.2, hab⟩
  · have hM : 3 ≤ M.card := by omega
    by_cases hne : ∃ a ∈ M, ∃ b ∈ M, a ≠ b ∧ ¬ G.Adj a b
    · obtain ⟨a, ha, b, hb, hab, hnab⟩ := hne
      have haM := mem_filter.mp ha
      have hbM := mem_filter.mp hb
      have hva : v ≠ a := (mem_erase.mp haM.1).1.symm
      have hvb : v ≠ b := (mem_erase.mp hbM.1).1.symm
      refine ⟨{v, a, b}, ?_, ?_, ?_⟩
      · intro x hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact hv
        · exact mem_of_mem_erase haM.1
        · exact mem_of_mem_erase hbM.1
      · rw [card_insert_of_notMem (by simp [hva, hvb]), card_pair hab]
      · intro x hx y hy hxy
        simp only [mem_insert, mem_singleton] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
        · exact G.loopless.irrefl _ hxy
        · exact haM.2 hxy
        · exact hbM.2 hxy
        · exact haM.2 hxy.symm
        · exact G.loopless.irrefl _ hxy
        · exact hnab hxy
        · exact hbM.2 hxy.symm
        · exact hnab hxy.symm
        · exact G.loopless.irrefl _ hxy
    · push Not at hne
      obtain ⟨T, hTM, hTcard⟩ := Finset.exists_subset_card_eq hM
      obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ :
          ∃ a ∈ T, ∃ b ∈ T, ∃ c ∈ T, a ≠ b ∧ a ≠ c ∧ b ≠ c := by
        obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
        obtain ⟨b, hb⟩ := Finset.card_pos.mp (by rw [card_erase_of_mem ha]; omega : 0 < (T.erase a).card)
        obtain ⟨c, hc⟩ := Finset.card_pos.mp
          (by rw [card_erase_of_mem hb, card_erase_of_mem ha]; omega : 0 < ((T.erase a).erase b).card)
        exact ⟨a, ha, b, mem_of_mem_erase hb, c, mem_of_mem_erase (mem_of_mem_erase hc),
          (mem_erase.mp hb).1.symm, (mem_erase.mp (mem_of_mem_erase hc)).1.symm,
          (mem_erase.mp hc).1.symm⟩
      have haM := hTM ha; have hbM := hTM hb; have hcM := hTM hc
      exact (h3 a (mem_of_mem_erase (mem_filter.mp haM).1)
        b (mem_of_mem_erase (mem_filter.mp hbM).1)
        c (mem_of_mem_erase (mem_filter.mp hcM).1)
        ⟨hne a haM b hbM hab, hne a haM c hcM hac, hne b hbM c hcM hbc⟩).elim

private lemma ramsey_4_3 {m : ℕ} {G : SimpleGraph (Fin m)} (h4 : G.CliqueFree 4)
    (S : Finset (Fin m)) (hS : 9 ≤ S.card) :
    ∃ I ⊆ S, I.card = 3 ∧ ∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b := by
  by_cases hdeg6 : ∃ v ∈ S, 6 ≤ (S.filter (G.Adj v)).card
  · obtain ⟨v, _, hN6⟩ := hdeg6
    let N := S.filter (G.Adj v)
    obtain ⟨I, hIN, hIcard, hIind⟩ := ramsey_3_3 N
      (no_tri_of_adj_cliqueFree4 h4 v (fun x hx => (mem_filter.mp hx).2)) hN6
    exact ⟨I, hIN.trans (filter_subset _ _), hIcard, hIind⟩
  · push Not at hdeg6
    have hex : ∃ v ∈ S, 4 ≤ ((S.erase v).filter (fun u => ¬ G.Adj v u)).card := by
      by_cases h10 : 10 ≤ S.card
      · obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
        have hlt := hdeg6 v hv
        have hNle : ((S.erase v).filter (G.Adj v)).card ≤ (S.filter (G.Adj v)).card :=
          Finset.card_le_card (Finset.filter_subset_filter _ (erase_subset _ _))
        have hNM : ((S.erase v).filter (G.Adj v)).card +
            ((S.erase v).filter (fun u => ¬ G.Adj v u)).card = S.card - 1 := by
          rw [card_filter_add_not, card_erase_of_mem hv]
        exact ⟨v, hv, by omega⟩
      · have hS9 : S.card = 9 := by omega
        by_contra hno
        push Not at hno
        have hall5 : ∀ v ∈ S, (S.filter (G.Adj v)).card = 5 := by
          intro v hv
          have hlt := hdeg6 v hv
          have hM := hno v hv
          have hNeq : (S.erase v).filter (G.Adj v) = S.filter (G.Adj v) := by
            ext u
            simp only [mem_filter, mem_erase]
            exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨h.2.ne.symm, h.1⟩, h.2⟩⟩
          have hNM : ((S.erase v).filter (G.Adj v)).card +
              ((S.erase v).filter (fun u => ¬ G.Adj v u)).card = S.card - 1 := by
            rw [card_filter_add_not, card_erase_of_mem hv]
          rw [hNeq] at hNM
          omega
        have hsum : ∑ v ∈ S, (S.filter (G.Adj v)).card = 45 := by
          rw [Finset.sum_congr rfl hall5, Finset.sum_const, smul_eq_mul, hS9]
        obtain ⟨k, hk⟩ := sum_filter_adj_even G S
        omega
    obtain ⟨v, hv, hM4⟩ := hex
    let M := (S.erase v).filter (fun u => ¬ G.Adj v u)
    obtain ⟨J, hJM, hJcard, hJind⟩ := ramsey_4_2 h4 M hM4
    have hvJ : v ∉ J := fun hv' => (mem_erase.mp (mem_filter.mp (hJM hv')).1).1 rfl
    refine ⟨insert v J, insert_subset hv (hJM.trans ((filter_subset _ _).trans (erase_subset _ _))),
      by rw [card_insert_of_notMem hvJ, hJcard], ?_⟩
    intro a ha b hb
    rcases mem_insert.mp ha with rfl | haJ <;> rcases mem_insert.mp hb with rfl | hbJ
    · exact G.loopless.irrefl _
    · exact (mem_filter.mp (hJM hbJ)).2
    · exact fun h => (mem_filter.mp (hJM haJ)).2 h.symm
    · exact hJind a haJ b hbJ

private lemma ramsey_3_4 {m : ℕ} {G : SimpleGraph (Fin m)} (S : Finset (Fin m))
    (h3 : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c))
    (hS : 9 ≤ S.card) :
    ∃ I ⊆ S, I.card = 4 ∧ ∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b := by
  by_cases hdeg4 : ∃ v ∈ S, 4 ≤ (S.filter (G.Adj v)).card
  · obtain ⟨v, hv, hN4⟩ := hdeg4
    let N := S.filter (G.Adj v)
    obtain ⟨I, hIN, hIcard⟩ := Finset.exists_subset_card_eq hN4
    refine ⟨I, hIN.trans (filter_subset _ _), hIcard, ?_⟩
    intro a ha b hb hab
    have haN := mem_filter.mp (hIN ha)
    have hbN := mem_filter.mp (hIN hb)
    exact h3 v hv a haN.1 b hbN.1 ⟨haN.2, hbN.2, hab⟩
  · push Not at hdeg4
    have hex : ∃ v ∈ S, 6 ≤ ((S.erase v).filter (fun u => ¬ G.Adj v u)).card := by
      by_cases h10 : 10 ≤ S.card
      · obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
        have hlt := hdeg4 v hv
        have hNle : ((S.erase v).filter (G.Adj v)).card ≤ (S.filter (G.Adj v)).card :=
          Finset.card_le_card (Finset.filter_subset_filter _ (erase_subset _ _))
        have hNM : ((S.erase v).filter (G.Adj v)).card +
            ((S.erase v).filter (fun u => ¬ G.Adj v u)).card = S.card - 1 := by
          rw [card_filter_add_not, card_erase_of_mem hv]
        exact ⟨v, hv, by omega⟩
      · have hS9 : S.card = 9 := by omega
        by_contra hno
        push Not at hno
        have hall3 : ∀ v ∈ S, (S.filter (G.Adj v)).card = 3 := by
          intro v hv
          have hlt := hdeg4 v hv
          have hM := hno v hv
          have hNeq : (S.erase v).filter (G.Adj v) = S.filter (G.Adj v) := by
            ext u
            simp only [mem_filter, mem_erase]
            exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨h.2.ne.symm, h.1⟩, h.2⟩⟩
          have hNM : ((S.erase v).filter (G.Adj v)).card +
              ((S.erase v).filter (fun u => ¬ G.Adj v u)).card = S.card - 1 := by
            rw [card_filter_add_not, card_erase_of_mem hv]
          rw [hNeq] at hNM
          omega
        have hsum : ∑ v ∈ S, (S.filter (G.Adj v)).card = 27 := by
          rw [Finset.sum_congr rfl hall3, Finset.sum_const, smul_eq_mul, hS9]
        obtain ⟨k, hk⟩ := sum_filter_adj_even G S
        omega
    obtain ⟨v, hv, hM6⟩ := hex
    let M := (S.erase v).filter (fun u => ¬ G.Adj v u)
    have hMsub : M ⊆ S := (filter_subset _ _).trans (erase_subset _ _)
    obtain ⟨J, hJM, hJcard, hJind⟩ := ramsey_3_3 M
      (fun a ha b hb c hc => h3 a (hMsub ha) b (hMsub hb) c (hMsub hc)) hM6
    have hvJ : v ∉ J := fun hv' => (mem_erase.mp (mem_filter.mp (hJM hv')).1).1 rfl
    refine ⟨insert v J, insert_subset hv (hJM.trans hMsub),
      by rw [card_insert_of_notMem hvJ, hJcard], ?_⟩
    intro a ha b hb
    rcases mem_insert.mp ha with rfl | haJ <;> rcases mem_insert.mp hb with rfl | hbJ
    · exact G.loopless.irrefl _
    · exact (mem_filter.mp (hJM hbJ)).2
    · exact fun h => (mem_filter.mp (hJM haJ)).2 h.symm
    · exact hJind a haJ b hbJ

private lemma ramsey_4_4 {m : ℕ} {G : SimpleGraph (Fin m)} (h4 : G.CliqueFree 4)
    (S : Finset (Fin m)) (hS : 18 ≤ S.card) :
    ∃ I ⊆ S, I.card = 4 ∧ ∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b := by
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  let N := (S.erase v).filter (G.Adj v)
  let M := (S.erase v).filter (fun u => ¬ G.Adj v u)
  have hNM : N.card + M.card = S.card - 1 := by
    rw [card_filter_add_not, card_erase_of_mem hv]
  by_cases hN9 : 9 ≤ N.card
  · obtain ⟨I, hIN, hIcard, hIind⟩ := ramsey_3_4 N
      (no_tri_of_adj_cliqueFree4 h4 v (fun x hx => (mem_filter.mp hx).2)) hN9
    exact ⟨I, hIN.trans ((filter_subset _ _).trans (erase_subset _ _)), hIcard, hIind⟩
  · have hM9 : 9 ≤ M.card := by omega
    obtain ⟨J, hJM, hJcard, hJind⟩ := ramsey_4_3 h4 M hM9
    have hvJ : v ∉ J := fun hv' => (mem_erase.mp (mem_filter.mp (hJM hv')).1).1 rfl
    refine ⟨insert v J, insert_subset hv (hJM.trans ((filter_subset _ _).trans (erase_subset _ _))),
      by rw [card_insert_of_notMem hvJ, hJcard], ?_⟩
    intro a ha b hb
    rcases mem_insert.mp ha with rfl | haJ <;> rcases mem_insert.mp hb with rfl | hbJ
    · exact G.loopless.irrefl _
    · exact (mem_filter.mp (hJM hbJ)).2
    · exact fun h => (mem_filter.mp (hJM haJ)).2 h.symm
    · exact hJind a haJ b hbJ

private lemma mantel_ordered_edges {m : ℕ} (G : SimpleGraph (Fin m)) (N : Finset (Fin m))
    (h3 : ∀ a ∈ N, ∀ b ∈ N, ∀ c ∈ N, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c)) :
    2 * (∑ a ∈ N, (N.filter (G.Adj a)).card) ≤ N.card ^ 2 := by
  let d : Fin m → ℕ := fun a => (N.filter (G.Adj a)).card
  let E : ℕ := ∑ a ∈ N, d a
  by_cases hE0 : E = 0
  · simp only [E, d] at hE0 ⊢; omega
  have hpair : ∀ a ∈ N, ∀ b ∈ N.filter (G.Adj a), d a + d b ≤ N.card := by
    intro a ha b hb
    have hbN := (mem_filter.mp hb).1
    have hab := (mem_filter.mp hb).2
    have hdisj : Disjoint (N.filter (G.Adj a)) (N.filter (G.Adj b)) := by
      rw [Finset.disjoint_left]
      intro c hca hcb
      exact h3 a ha b hbN c (mem_filter.mp hca).1 ⟨hab, (mem_filter.mp hca).2, (mem_filter.mp hcb).2⟩
    have hunion : N.filter (G.Adj a) ∪ N.filter (G.Adj b) ⊆ N :=
      union_subset (filter_subset _ _) (filter_subset _ _)
    calc d a + d b
        = (N.filter (G.Adj a) ∪ N.filter (G.Adj b)).card :=
          (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ N.card := Finset.card_le_card hunion
  have hsum_pair : ∑ a ∈ N, ∑ b ∈ N.filter (G.Adj a), (d a + d b) ≤ E * N.card := by
    calc ∑ a ∈ N, ∑ b ∈ N.filter (G.Adj a), (d a + d b)
        ≤ ∑ a ∈ N, ∑ _b ∈ N.filter (G.Adj a), N.card :=
          Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => hpair a ha b hb
      _ = ∑ a ∈ N, d a * N.card := by
          apply Finset.sum_congr rfl; intro a _; rw [Finset.sum_const, smul_eq_mul]
      _ = E * N.card := by rw [← Finset.sum_mul]
  have hsum_eq : ∑ a ∈ N, ∑ b ∈ N.filter (G.Adj a), (d a + d b) = 2 * ∑ a ∈ N, d a ^ 2 := by
    have h1 : ∑ a ∈ N, ∑ b ∈ N.filter (G.Adj a), d a = ∑ a ∈ N, d a ^ 2 := by
      apply Finset.sum_congr rfl; intro a _
      rw [Finset.sum_const, smul_eq_mul, sq]
    have h2 : ∑ a ∈ N, ∑ b ∈ N.filter (G.Adj a), d b = ∑ a ∈ N, d a ^ 2 := by
      trans (∑ a ∈ N, ∑ b ∈ N, if G.Adj a b then d b else 0)
      · apply Finset.sum_congr rfl; intro a _; rw [Finset.sum_filter]
      · rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro b _
        have hsym : (∑ a ∈ N, if G.Adj a b then d b else 0) =
            ∑ a ∈ N.filter (G.Adj b), d b := by
          rw [Finset.sum_filter]
          apply Finset.sum_congr rfl; intro a _
          by_cases h : G.Adj a b
          · simp [h, h.symm]
          · have h' : ¬ G.Adj b a := fun hba => h hba.symm
            simp [h, h']
        rw [hsym, Finset.sum_const, smul_eq_mul, sq]
    simp_rw [Finset.sum_add_distrib]
    rw [h1, h2, two_mul]
  have hcs : E ^ 2 ≤ N.card * ∑ a ∈ N, d a ^ 2 := by
    have hnn : (0 : ℤ) ≤ ∑ a ∈ N, ∑ b ∈ N, ((d a : ℤ) - (d b : ℤ)) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hexp : ∑ a ∈ N, ∑ b ∈ N, ((d a : ℤ) - (d b : ℤ)) ^ 2 =
        2 * (N.card : ℤ) * (∑ a ∈ N, (d a : ℤ) ^ 2) - 2 * (∑ a ∈ N, (d a : ℤ)) ^ 2 := by
      simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
      rw [← Finset.mul_sum]
      ring
    have hle : (∑ a ∈ N, (d a : ℤ)) ^ 2 ≤ (N.card : ℤ) * ∑ a ∈ N, (d a : ℤ) ^ 2 := by linarith
    exact_mod_cast hle
  have hmul : 2 * E ^ 2 ≤ N.card ^ 2 * E := by
    calc 2 * E ^ 2
        ≤ 2 * (N.card * ∑ a ∈ N, d a ^ 2) := Nat.mul_le_mul_left 2 hcs
      _ = N.card * (2 * ∑ a ∈ N, d a ^ 2) := by ring
      _ ≤ N.card * (E * N.card) := Nat.mul_le_mul_left N.card (hsum_eq ▸ hsum_pair)
      _ = N.card ^ 2 * E := by ring
  have hEpos : 0 < E := Nat.pos_of_ne_zero hE0
  exact Nat.le_of_mul_le_mul_right (by linarith [sq E] : 2 * E * E ≤ N.card ^ 2 * E) hEpos

private lemma full_link_peeling {m k r4 : ℕ} {G : SimpleGraph (Fin m)}
    (h4 : G.CliqueFree 4)
    (hdeg : ∀ v, (univ.filter (G.Adj v)).card ≤ k)
    (halpha : ∀ U : Finset (Fin m), U.card = k + 1 →
      ∃ a ∈ U, ∃ b ∈ U, ∃ c ∈ U, G.Adj a b ∧ G.Adj a c ∧ G.Adj b c)
    (w : Fin m)
    (hram : ∀ S : Finset (Fin m), r4 ≤ S.card →
      ∃ I ⊆ S, I.card = k + 1 - (univ.filter (G.Adj w)).card ∧
        ∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b) :
    let N := univ.filter (G.Adj w)
    2 * m + ∑ a ∈ N, (N.filter (G.Adj a)).card ≤ N.card * (k + 1) + 2 * r4 := by
  intro N
  set d := N.card
  have hdk : d ≤ k := hdeg w
  let R := (univ.erase w) \ N
  have hwN : w ∉ N := by simp [N]
  have hNR_disj : Disjoint N R := disjoint_sdiff_self_right
  have hRcard : R.card + d + 1 = m := by
    have hsub : N ⊆ univ.erase w := by
      intro x hx
      have hwx : G.Adj w x := (mem_filter.mp hx).2
      exact mem_erase.mpr ⟨hwx.ne.symm, mem_univ x⟩
    have h1 : R.card = (univ.erase w).card - N.card := card_sdiff_of_subset hsub
    have h2 : (univ.erase w).card = m - 1 := by simp [card_erase_of_mem]
    have h3 : 1 ≤ m := by have := w.isLt; omega
    have h4' : d ≤ m - 1 := by
      have := Finset.card_le_card hsub
      omega
    omega
  let A := R.filter (fun u => ∃ a ∈ N, ∃ b ∈ N, G.Adj a b ∧ G.Adj u a ∧ G.Adj u b)
  have hRA : (R \ A).card < r4 := by
    by_contra hge
    push Not at hge
    obtain ⟨I, hIRA, hIcard, hIind⟩ := hram (R \ A) hge
    have hNI_disj : Disjoint N I :=
      Disjoint.mono_right (hIRA.trans sdiff_subset) hNR_disj
    have hUcard : (N ∪ I).card = k + 1 := by
      rw [card_union_of_disjoint hNI_disj, hIcard]
      omega
    obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := halpha (N ∪ I) hUcard
    have hN3 := no_tri_of_adj_cliqueFree4 h4 w (S := N) (fun x hx => (mem_filter.mp hx).2)
    rcases mem_union.mp ha with haN | haI <;>
    rcases mem_union.mp hb with hbN | hbI <;>
    rcases mem_union.mp hc with hcN | hcI
    · exact hN3 a haN b hbN c hcN ⟨hab, hac, hbc⟩
    · have hcR := (mem_sdiff.mp (hIRA hcI)).1
      have hcnotA := (mem_sdiff.mp (hIRA hcI)).2
      exact hcnotA (mem_filter.mpr ⟨hcR, a, haN, b, hbN, hab, hac.symm, hbc.symm⟩)
    · have hbR := (mem_sdiff.mp (hIRA hbI)).1
      have hbnotA := (mem_sdiff.mp (hIRA hbI)).2
      exact hbnotA (mem_filter.mpr ⟨hbR, a, haN, c, hcN, hac, hab.symm, hbc⟩)
    · exact hIind b hbI c hcI hbc
    · have haR := (mem_sdiff.mp (hIRA haI)).1
      have hanotA := (mem_sdiff.mp (hIRA haI)).2
      exact hanotA (mem_filter.mpr ⟨haR, b, hbN, c, hcN, hbc, hab, hac⟩)
    · exact hIind a haI c hcI hac
    · exact hIind a haI b hbI hab
    · exact hIind a haI b hbI hab
  have hAcard : m ≤ d + A.card + r4 := by
    have hAs : A ⊆ R := filter_subset _ _
    have hsd : (R \ A).card = R.card - A.card := card_sdiff_of_subset hAs
    have hAle : A.card ≤ R.card := Finset.card_le_card hAs
    omega
  have hAdeg : ∀ u ∈ A, 2 ≤ (N.filter (G.Adj u)).card := by
    intro u hu
    obtain ⟨a, haN, b, hbN, hab, hua, hub⟩ := (mem_filter.mp hu).2
    have hsub : ({a, b} : Finset (Fin m)) ⊆ N.filter (G.Adj u) := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact mem_filter.mpr ⟨haN, hua⟩
      · exact mem_filter.mpr ⟨hbN, hub⟩
    calc 2 = ({a, b} : Finset (Fin m)).card := (card_pair hab.ne).symm
      _ ≤ (N.filter (G.Adj u)).card := Finset.card_le_card hsub
  have hcross1 : 2 * A.card ≤ ∑ u ∈ R, (N.filter (G.Adj u)).card := by
    calc 2 * A.card
        = ∑ _u ∈ A, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ u ∈ A, (N.filter (G.Adj u)).card := Finset.sum_le_sum hAdeg
      _ ≤ ∑ u ∈ R, (N.filter (G.Adj u)).card :=
          Finset.sum_le_sum_of_subset (filter_subset _ _)
  have hcross2 : ∑ u ∈ R, (N.filter (G.Adj u)).card = ∑ a ∈ N, (R.filter (G.Adj a)).card := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro u _
    by_cases h : G.Adj u a
    · simp [h, h.symm]
    · have h' : ¬ G.Adj a u := fun hau => h hau.symm
      simp [h, h']
  have hNdeg : ∀ a ∈ N,
      (R.filter (G.Adj a)).card + (N.filter (G.Adj a)).card + 1 ≤ k := by
    intro a haN
    have hwa : G.Adj w a := (mem_filter.mp haN).2
    have hdisj1 : Disjoint (R.filter (G.Adj a)) (N.filter (G.Adj a)) :=
      Disjoint.mono (filter_subset _ _) (filter_subset _ _) hNR_disj.symm
    have hw_not_mem : w ∉ R.filter (G.Adj a) ∪ N.filter (G.Adj a) := by
      simp only [mem_union, mem_filter, not_or]
      exact ⟨fun h => (mem_erase.mp (mem_sdiff.mp h.1).1).1 rfl, fun h => hwN h.1⟩
    have hsub : insert w (R.filter (G.Adj a) ∪ N.filter (G.Adj a)) ⊆ univ.filter (G.Adj a) := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx'
      · exact mem_filter.mpr ⟨mem_univ _, hwa.symm⟩
      · rcases mem_union.mp hx' with h1 | h2
        · exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp h1).2⟩
        · exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp h2).2⟩
    have hle := Finset.card_le_card hsub
    rw [card_insert_of_notMem hw_not_mem, card_union_of_disjoint hdisj1] at hle
    exact hle.trans (hdeg a)
  have hsumN : ∑ a ∈ N, (R.filter (G.Adj a)).card +
      ∑ a ∈ N, (N.filter (G.Adj a)).card + d ≤ d * k := by
    have h := Finset.sum_le_sum hNdeg
    simp_rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] at h
    exact h
  have hdk1 : d * (k + 1) = d * k + d := by ring
  omega

private lemma sum_link_ordered_edges_eq_six_tri {m : ℕ} (G : SimpleGraph (Fin m)) :
    ∑ w : Fin m, ∑ a ∈ univ.filter (G.Adj w),
      ((univ.filter (G.Adj w)).filter (G.Adj a)).card =
    6 * (G.cliqueFinset 3).card := by
  let P := (univ ×ˢ univ ×ˢ univ : Finset (Fin m × Fin m × Fin m)).filter
    (fun t => G.Adj t.1 t.2.1 ∧ G.Adj t.1 t.2.2 ∧ G.Adj t.2.1 t.2.2)
  have hLHS : ∑ w : Fin m, ∑ a ∈ univ.filter (G.Adj w),
      ((univ.filter (G.Adj w)).filter (G.Adj a)).card = P.card := by
    rw [Finset.card_filter, Finset.sum_product]
    simp_rw [Finset.sum_product]
    apply Finset.sum_congr rfl; intro w _
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl; intro a _
    by_cases hwa : G.Adj w a
    · simp only [hwa, ↓reduceIte, true_and]
      rw [Finset.card_filter, Finset.sum_filter]
      apply Finset.sum_congr rfl; intro b _
      by_cases hwb : G.Adj w b <;> by_cases hab : G.Adj a b <;> simp [hwb, hab]
    · simp [hwa]
  rw [hLHS]
  let f : Fin m × Fin m × Fin m → Finset (Fin m) := fun t => {t.1, t.2.1, t.2.2}
  have hf : ∀ t ∈ P, f t ∈ G.cliqueFinset 3 := by
    intro t ht
    obtain ⟨h12, h13, h23⟩ := (mem_filter.mp ht).2
    rw [mem_cliqueFinset_iff]
    refine ⟨?_, ?_⟩
    · intro x hx y hy hxy
      simp only [f, coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact absurd rfl hxy
      · exact h12
      · exact h13
      · exact h12.symm
      · exact absurd rfl hxy
      · exact h23
      · exact h13.symm
      · exact h23.symm
      · exact absurd rfl hxy
    · simp only [f]
      rw [card_insert_of_notMem (by simp [h12.ne, h13.ne]), card_pair h23.ne]
  have hfiber : ∀ T ∈ G.cliqueFinset 3, (P.filter (fun t => f t = T)).card = 6 := by
    intro T hT
    obtain ⟨hTcl, hTcard⟩ := mem_cliqueFinset_iff.mp hT
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ :
        ∃ a b c : Fin m, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ T = {a, b, c} := by
      obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
      obtain ⟨b, hb⟩ := Finset.card_pos.mp (by rw [card_erase_of_mem ha]; omega : 0 < (T.erase a).card)
      obtain ⟨c, hc⟩ := Finset.card_pos.mp
        (by rw [card_erase_of_mem hb, card_erase_of_mem ha]; omega : 0 < ((T.erase a).erase b).card)
      have hba : b ≠ a := (mem_erase.mp hb).1
      have hcb : c ≠ b := (mem_erase.mp hc).1
      have hca : c ≠ a := (mem_erase.mp (mem_of_mem_erase hc)).1
      refine ⟨a, b, c, hba.symm, hca.symm, hcb.symm, ?_⟩
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        by_contra hnot
        have hx' : x ∈ ((T.erase a).erase b).erase c := by
          simp only [mem_erase, mem_insert, mem_singleton, not_or] at hnot ⊢
          exact ⟨hnot.2.2, hnot.2.1, hnot.1, hx⟩
        have hpos : 0 < (((T.erase a).erase b).erase c).card := Finset.card_pos.mpr ⟨x, hx'⟩
        rw [card_erase_of_mem hc, card_erase_of_mem hb, card_erase_of_mem ha, hTcard] at hpos
        omega
      · rw [card_insert_of_notMem (by simp [hba.symm, hca.symm]), card_pair hcb.symm, hTcard]
    have h_ab : G.Adj a b := hTcl (by simp) (by simp) hab
    have h_ac : G.Adj a c := hTcl (by simp) (by simp) hac
    have h_bc : G.Adj b c := hTcl (by simp) (by simp) hbc
    let S6 : Finset (Fin m × Fin m × Fin m) :=
      {(a, b, c), (a, c, b), (b, a, c), (b, c, a), (c, a, b), (c, b, a)}
    have hEq : P.filter (fun t => f t = {a, b, c}) = S6 := by
      ext ⟨x, y, z⟩
      simp only [S6, P, f, mem_filter, mem_product, mem_univ, true_and,
        mem_insert, mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hxy, hxz, hyz⟩, hset⟩
        have hx : x ∈ ({a, b, c} : Finset (Fin m)) := hset ▸ by simp
        have hy : y ∈ ({a, b, c} : Finset (Fin m)) := hset ▸ by simp
        have hz : z ∈ ({a, b, c} : Finset (Fin m)) := hset ▸ by simp
        simp only [mem_insert, mem_singleton] at hx hy hz
        rcases hx with rfl | rfl | rfl <;>
        rcases hy with rfl | rfl | rfl <;>
        rcases hz with rfl | rfl | rfl <;>
        first
        | exact absurd rfl hxy.ne
        | exact absurd rfl hxz.ne
        | exact absurd rfl hyz.ne
        | simp
      · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
                ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
        · exact ⟨⟨h_ab, h_ac, h_bc⟩, by ext u; simp⟩
        · exact ⟨⟨h_ac, h_ab, h_bc.symm⟩, by ext u; simp; tauto⟩
        · exact ⟨⟨h_ab.symm, h_bc, h_ac⟩, by ext u; simp; tauto⟩
        · exact ⟨⟨h_bc, h_ab.symm, h_ac.symm⟩, by ext u; simp; tauto⟩
        · exact ⟨⟨h_ac.symm, h_bc.symm, h_ab⟩, by ext u; simp; tauto⟩
        · exact ⟨⟨h_bc.symm, h_ac.symm, h_ab.symm⟩, by ext u; simp; tauto⟩
    rw [hEq]
    simp only [S6]
    rw [card_insert_of_notMem (by simp [hab, hac, hbc, hab.symm, hac.symm, hbc.symm]),
      card_insert_of_notMem (by simp [hab, hac, hbc, hab.symm, hac.symm, hbc.symm]),
      card_insert_of_notMem (by simp [hab, hac, hbc, hab.symm, hac.symm, hbc.symm]),
      card_insert_of_notMem (by simp [hab, hbc, hac.symm, hbc.symm]),
      card_pair (by simp [hab])]
  rw [Finset.card_eq_sum_card_fiberwise hf]
  rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul, mul_comm]


/-! ## Part 3: Iterated 1-Vertex-Deletion Ceiling KNS Lift + alpha = 0 Full-Link Peeling -/

private lemma tri_step_lift {m t0 : ℕ} (hm : 3 ≤ m) (G : SimpleGraph (Fin (m + 1)))
    (hsub : ∀ v : Fin (m + 1), t0 ≤ ((G.cliqueFinset 3).filter (fun T => v ∉ T)).card) :
    ((m + 1) * t0 + (m - 3)) / (m - 2) ≤ (G.cliqueFinset 3).card := by
  set C := G.cliqueFinset 3
  have hdouble : ∑ v : Fin (m + 1), (C.filter (fun T => v ∉ T)).card =
      ∑ T ∈ C, (univ.filter (fun v : Fin (m + 1) => v ∉ T)).card := by
    simp_rw [Finset.card_filter]
    exact Finset.sum_comm
  have hTcard : ∀ T ∈ C, (univ.filter (fun v : Fin (m + 1) => v ∉ T)).card = m - 2 := by
    intro T hT
    have hTc : T.card = 3 := (SimpleGraph.mem_cliqueFinset_iff.mp hT).2
    have heq : univ.filter (fun v : Fin (m + 1) => v ∉ T) = univ \ T := by
      ext v; simp
    rw [heq, card_sdiff_of_subset (subset_univ T), Finset.card_univ, Fintype.card_fin, hTc]
    omega
  have hRHS : ∑ T ∈ C, (univ.filter (fun v : Fin (m + 1) => v ∉ T)).card = C.card * (m - 2) := by
    rw [Finset.sum_congr rfl hTcard, Finset.sum_const, smul_eq_mul]
  have hLHS : (m + 1) * t0 ≤ ∑ v : Fin (m + 1), (C.filter (fun T => v ∉ T)).card := by
    calc (m + 1) * t0
        = ∑ _v : Fin (m + 1), t0 := by simp
      _ ≤ ∑ v : Fin (m + 1), (C.filter (fun T => v ∉ T)).card :=
          Finset.sum_le_sum fun v _ => hsub v
  have hmul : (m + 1) * t0 ≤ C.card * (m - 2) := by omega
  rw [Nat.div_le_iff_le_mul_add_pred (by omega : 0 < m - 2)]
  rw [mul_comm (m - 2) C.card]
  omega

private lemma iter_lift_27_7_6 {k m0 t0 : ℕ} (hm0 : 3 ≤ m0)
    (ht0 : ∀ t, 20 * m0 ≤ 27 * k + 6 * t → t0 ≤ t) :
    ∀ (d : ℕ) (G : SimpleGraph (Fin (m0 + d))),
      G.CliqueFree 4 →
      (∀ U : Finset (Fin (m0 + d)), U.card = k + 1 →
        ∃ a ∈ U, ∃ b ∈ U, ∃ c ∈ U, G.Adj a b ∧ G.Adj a c ∧ G.Adj b c) →
      Nat.rec t0 (fun i prev => ((m0 + i + 1) * prev + (m0 + i - 3)) / (m0 + i - 2)) d ≤
        (G.cliqueFinset 3).card := by
  intro d
  induction d with
  | zero =>
    intro G h4 hno
    change t0 ≤ (G.cliqueFinset 3).card
    by_cases hmk : m0 ≤ k
    · exact ht0 (G.cliqueFinset 3).card (by omega)
    · obtain ⟨X, hXhit, hXcard⟩ := transversal_27_7_6 h4
      have hXlb : m0 - k ≤ X.card := by
        by_contra hlt
        push Not at hlt
        have hcomp : k + 1 ≤ (univ \ X).card := by
          rw [card_sdiff_of_subset (subset_univ X), Finset.card_univ, Fintype.card_fin]
          omega
        obtain ⟨U, hUsub, hUcard⟩ := Finset.exists_subset_card_eq hcomp
        obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := hno U hUcard
        rcases hXhit a b c hab hac hbc with haX | hbX | hcX
        · exact (mem_sdiff.mp (hUsub ha)).2 haX
        · exact (mem_sdiff.mp (hUsub hb)).2 hbX
        · exact (mem_sdiff.mp (hUsub hc)).2 hcX
      exact ht0 (G.cliqueFinset 3).card (by omega)
  | succ d ih =>
    intro G h4 hno
    change ((m0 + d + 1) *
        Nat.rec t0 (fun i prev => ((m0 + i + 1) * prev + (m0 + i - 3)) / (m0 + i - 2)) d +
        (m0 + d - 3)) / (m0 + d - 2) ≤ (G.cliqueFinset 3).card
    refine tri_step_lift (m := m0 + d) (by omega) G (fun v => ?_)
    let G' : SimpleGraph (Fin (m0 + d)) := G.comap v.succAbove
    have h4' : G'.CliqueFree 4 := by
      intro s hs
      apply h4 (s.map v.succAboveEmb)
      refine ⟨?_, by simp [hs.2]⟩
      intro x hx y hy hxy
      rw [mem_coe, mem_map] at hx hy
      obtain ⟨a, ha, rfl⟩ := hx
      obtain ⟨b, hb, rfl⟩ := hy
      have hab : a ≠ b := fun h => hxy (by rw [h])
      exact hs.1 ha hb hab
    have hno' : ∀ U : Finset (Fin (m0 + d)), U.card = k + 1 →
        ∃ a ∈ U, ∃ b ∈ U, ∃ c ∈ U, G'.Adj a b ∧ G'.Adj a c ∧ G'.Adj b c := by
      intro U hUc
      obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := hno (U.map v.succAboveEmb) (by simp [hUc])
      rw [mem_map] at ha hb hc
      obtain ⟨a', ha', rfl⟩ := ha
      obtain ⟨b', hb', rfl⟩ := hb
      obtain ⟨c', hc', rfl⟩ := hc
      exact ⟨a', ha', b', hb', c', hc', hab, hac, hbc⟩
    have hih := ih G' h4' hno'
    have hinj : (G'.cliqueFinset 3).card ≤ ((G.cliqueFinset 3).filter (fun T => v ∉ T)).card := by
      refine Finset.card_le_card_of_injOn (fun T => T.map v.succAboveEmb) ?_ ?_
      · intro T hT
        have hT' := SimpleGraph.mem_cliqueFinset_iff.mp hT
        refine mem_filter.mpr ⟨SimpleGraph.mem_cliqueFinset_iff.mpr ⟨?_, by simp [hT'.2]⟩, ?_⟩
        · intro x hx y hy hxy
          rw [mem_coe, mem_map] at hx hy
          obtain ⟨a, ha, rfl⟩ := hx
          obtain ⟨b, hb, rfl⟩ := hy
          have hab : a ≠ b := fun h => hxy (by rw [h])
          exact hT'.1 ha hb hab
        · intro hvmem
          rw [mem_map] at hvmem
          obtain ⟨a, _, ha⟩ := hvmem
          exact Fin.succAbove_ne v a ha
      · intro T1 _ T2 _ heq
        exact Finset.map_injective v.succAboveEmb heq
    exact le_trans hih hinj

private lemma no_k4free_iter_flp {n k m0 t0 emax : ℕ}
    (hm0 : 3 ≤ m0) (hmn : m0 ≤ n)
    (ht0 : ∀ t, 20 * m0 ≤ 27 * k + 6 * t → t0 ≤ t)
    (hloc : ∀ d ≤ k,
      (d * d ≤ 4 * emax + 3) ∨
      (d = k ∧ k * (k + 1) + 2 ≤ 2 * n + 2 * emax + 1) ∨
      (d + 1 = k ∧ d * (k + 1) + 8 ≤ 2 * n + 2 * emax + 1) ∨
      (d + 2 = k ∧ d * (k + 1) + 18 ≤ 2 * n + 2 * emax + 1) ∨
      (d + 3 = k ∧ d * (k + 1) + 36 ≤ 2 * n + 2 * emax + 1))
    (hwin : n * emax <
      3 * Nat.rec t0 (fun i prev => ((m0 + i + 1) * prev + (m0 + i - 3)) / (m0 + i - 2)) (n - m0))
    (G : SimpleGraph (Fin n)) (h4 : G.CliqueFree 4)
    (hdeg : ∀ v, (univ.filter (G.Adj v)).card ≤ k) :
    ∃ I : Finset (Fin n), I.card = k + 1 ∧
      ∀ a ∈ I, ∀ b ∈ I, ∀ c ∈ I, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c) := by
  by_contra hno
  push Not at hno
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [Nat.add_sub_cancel_left] at hwin
  have hlb := iter_lift_27_7_6 hm0 ht0 d G h4 hno
  have hlocal : ∀ w : Fin (m0 + d),
      ∑ a ∈ univ.filter (G.Adj w), ((univ.filter (G.Adj w)).filter (G.Adj a)).card ≤ 2 * emax := by
    intro w
    set N := univ.filter (G.Adj w)
    set dw := N.card
    set twoT := ∑ a ∈ N, (N.filter (G.Adj a)).card
    have hdk : dw ≤ k := hdeg w
    have hev : Even twoT := sum_filter_adj_even G N
    rcases hev with ⟨e, he⟩
    rcases hloc dw hdk with hM | ⟨h0, hb⟩ | ⟨h1, hb⟩ | ⟨h2, hb⟩ | ⟨h3, hb⟩
    · have hmantel := mantel_ordered_edges G N
        (no_tri_of_adj_cliqueFree4 h4 w (S := N) (fun x hx => (mem_filter.mp hx).2))
      rw [sq] at hmantel
      change 2 * twoT ≤ dw * dw at hmantel
      omega
    · have hflp := full_link_peeling (r4 := 1) h4 hdeg hno w
        (fun S hS => by
          have : k + 1 - dw = 1 := by omega
          rw [this]; exact ramsey_4_1 G S hS)
      change 2 * (m0 + d) + twoT ≤ dw * (k + 1) + 2 * 1 at hflp
      rw [h0] at hflp
      omega
    · have hflp := full_link_peeling (r4 := 4) h4 hdeg hno w
        (fun S hS => by
          have : k + 1 - dw = 2 := by omega
          rw [this]; exact ramsey_4_2 h4 S hS)
      change 2 * (m0 + d) + twoT ≤ dw * (k + 1) + 2 * 4 at hflp
      omega
    · have hflp := full_link_peeling (r4 := 9) h4 hdeg hno w
        (fun S hS => by
          have : k + 1 - dw = 3 := by omega
          rw [this]; exact ramsey_4_3 h4 S hS)
      change 2 * (m0 + d) + twoT ≤ dw * (k + 1) + 2 * 9 at hflp
      omega
    · have hflp := full_link_peeling (r4 := 18) h4 hdeg hno w
        (fun S hS => by
          have : k + 1 - dw = 4 := by omega
          rw [this]; exact ramsey_4_4 h4 S hS)
      change 2 * (m0 + d) + twoT ≤ dw * (k + 1) + 2 * 18 at hflp
      omega
  have hsum := sum_link_ordered_edges_eq_six_tri G
  have hub : 6 * (G.cliqueFinset 3).card ≤ (m0 + d) * (2 * emax) := by
    rw [← hsum]
    calc ∑ w : Fin (m0 + d), ∑ a ∈ univ.filter (G.Adj w),
            ((univ.filter (G.Adj w)).filter (G.Adj a)).card
        ≤ ∑ _w : Fin (m0 + d), (2 * emax) := Finset.sum_le_sum fun w _ => hlocal w
      _ = (m0 + d) * (2 * emax) := by simp
  have hring : (m0 + d) * (2 * emax) = 2 * ((m0 + d) * emax) := by ring
  omega

private lemma no_k4free_ge {n0 n k : ℕ} (hle : n0 ≤ n)
    (hbase : ∀ (G0 : SimpleGraph (Fin n0)), G0.CliqueFree 4 →
      (∀ v, (univ.filter (G0.Adj v)).card ≤ k) →
      ∃ I : Finset (Fin n0), I.card = k + 1 ∧
        ∀ a ∈ I, ∀ b ∈ I, ∀ c ∈ I, ¬ (G0.Adj a b ∧ G0.Adj a c ∧ G0.Adj b c))
    (G : SimpleGraph (Fin n)) (h4 : G.CliqueFree 4)
    (hdeg : ∀ v, (univ.filter (G.Adj v)).card ≤ k) :
    ∃ I : Finset (Fin n), I.card = k + 1 ∧
      ∀ a ∈ I, ∀ b ∈ I, ∀ c ∈ I, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c) := by
  let f : Fin n0 ↪ Fin n := Fin.castLEEmb hle
  let G0 : SimpleGraph (Fin n0) := G.comap f
  have h40 : G0.CliqueFree 4 := by
    intro s hs
    apply h4 (s.map f)
    refine ⟨?_, by simp [hs.2]⟩
    intro x hx y hy hxy
    rw [mem_coe, mem_map] at hx hy
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, rfl⟩ := hy
    exact hs.1 ha hb (fun h => hxy (by rw [h]))
  have hdeg0 : ∀ v : Fin n0, (univ.filter (G0.Adj v)).card ≤ k := by
    intro v
    calc (univ.filter (G0.Adj v)).card
        ≤ (univ.filter (G.Adj (f v))).card := by
          refine Finset.card_le_card_of_injOn f ?_ (fun _ _ _ _ h => f.injective h)
          intro u hu
          exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hu).2⟩
      _ ≤ k := hdeg (f v)
  obtain ⟨I0, hI0c, hI0free⟩ := hbase G0 h40 hdeg0
  refine ⟨I0.map f, by simp [hI0c], ?_⟩
  intro a ha b hb c hc
  rw [mem_map] at ha hb hc
  obtain ⟨a', ha', rfl⟩ := ha
  obtain ⟨b', hb', rfl⟩ := hb
  obtain ⟨c', hc', rfl⟩ := hc
  exact hI0free a' ha' b' hb' c' hc'


private lemma no_k4free_k14_ge76 {n : ℕ} (hn : 76 ≤ n) (G : SimpleGraph (Fin n))
    (h4 : G.CliqueFree 4) (hdeg : ∀ v, (univ.filter (G.Adj v)).card ≤ 14) :
    ∃ I : Finset (Fin n), I.card = 15 ∧
      ∀ a ∈ I, ∀ b ∈ I, ∀ c ∈ I, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c) :=
  no_k4free_ge hn (fun G0 h40 hdeg0 =>
    no_k4free_iter_flp (n := 76) (k := 14) (m0 := 25) (t0 := 21) (emax := 30)
      (by omega) (by omega) (fun t ht => by omega)
      (fun d hd => by interval_cases d <;> omega)
      (by decide) G0 h40 hdeg0) G h4 hdeg

private lemma card5_deg14_matching {m : ℕ} (mult : Fin m → Fin m → ℕ)
    (hzero : ∀ i, mult i i = 0)
    (hsym : ∀ i j, mult i j = mult j i)
    (C : Finset (Fin m))
    (hC5 : C.card = 5)
    (hC14 : ∑ i ∈ C, ∑ j ∈ C, mult i j = 14)
    (hCdeg : ∀ i ∈ C, ∑ j ∈ C, mult i j ≤ 3) :
    ∃ (g : Fin m → Fin m) (u0 : Fin m),
      u0 ∈ C ∧
      (∀ v, g (g v) = v) ∧
      (∀ v, g v ≠ v → 0 < mult v (g v)) ∧
      (∀ v, v ∉ C → g v = v) ∧
      (∀ v, v ∈ C → g v ∈ C) ∧
      g u0 = u0 ∧
      (∀ v ∈ C, v ≠ u0 → g v ≠ v) ∧
      ∑ j ∈ C, mult u0 j ≤ 2 := by
  have hu0_ex : ∃ u0 ∈ C, ∑ j ∈ C, mult u0 j ≤ 2 := by
    by_contra hall
    push Not at hall
    have hge : 15 ≤ ∑ i ∈ C, ∑ j ∈ C, mult i j := by
      calc 15 = ∑ _i ∈ C, 3 := by simp [hC5]
        _ ≤ ∑ i ∈ C, ∑ j ∈ C, mult i j := Finset.sum_le_sum fun i hi => hall i hi
    omega
  obtain ⟨u0, hu0C, hu0_le2⟩ := hu0_ex
  let S4 := C.erase u0
  have hS4_card : S4.card = 4 := by rw [card_erase_of_mem hu0C, hC5]
  have hsplit_u0 : ∑ i ∈ C, ∑ j ∈ C, mult i j =
      (∑ j ∈ C, mult u0 j) + ∑ i ∈ S4, ∑ j ∈ C, mult i j := by
    rw [← Finset.add_sum_erase C (fun i => ∑ j ∈ C, mult i j) hu0C]
  have hS4_sum_le : ∑ i ∈ S4, ∑ j ∈ C, mult i j ≤ 12 := by
    calc ∑ i ∈ S4, ∑ j ∈ C, mult i j
        ≤ ∑ _i ∈ S4, 3 := Finset.sum_le_sum fun i hi => hCdeg i (mem_of_mem_erase hi)
      _ = 12 := by simp [hS4_card]
  have hu0_eq2 : ∑ j ∈ C, mult u0 j = 2 := by omega
  have hS4_sum_eq12 : ∑ i ∈ S4, ∑ j ∈ C, mult i j = 12 := by omega
  have hS4_deg3 : ∀ i ∈ S4, ∑ j ∈ C, mult i j = 3 := by
    intro i hi
    have hle := hCdeg i (mem_of_mem_erase hi)
    by_contra hne
    have hlt : ∑ j ∈ C, mult i j ≤ 2 := by omega
    have hrest : ∑ x ∈ S4.erase i, ∑ j ∈ C, mult x j ≤ 9 := by
      calc ∑ x ∈ S4.erase i, ∑ j ∈ C, mult x j
          ≤ ∑ _x ∈ S4.erase i, 3 := Finset.sum_le_sum fun x hx =>
            hCdeg x (mem_of_mem_erase (mem_of_mem_erase hx))
        _ = 9 := by simp [card_erase_of_mem hi, hS4_card]
    have hsp := Finset.add_sum_erase S4 (fun x => ∑ j ∈ C, mult x j) hi
    omega
  -- Peel 4 distinct elements a, b, c, d from S4
  have hS4_ne : S4.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨a, haS4⟩ := hS4_ne
  have h3card : (S4.erase a).card = 3 := by rw [card_erase_of_mem haS4, hS4_card]
  obtain ⟨b, c, d, hbc, hbd, hcd, h3eq⟩ := Finset.card_eq_three.mp h3card
  have ha_not3 : a ∉ ({b, c, d} : Finset (Fin m)) := by
    rw [← h3eq]; exact notMem_erase a S4
  have hab : a ≠ b := fun h => ha_not3 (by simp [h])
  have hac : a ≠ c := fun h => ha_not3 (by simp [h])
  have had : a ≠ d := fun h => ha_not3 (by simp [h])
  have hS4_eq : S4 = {a, b, c, d} := by
    rw [← insert_erase haS4, h3eq]
  have hu0_notS4 : u0 ∉ S4 := notMem_erase u0 C
  have hC_eq : C = insert u0 S4 := (insert_erase hu0C).symm
  have hu0_S4 : ∑ x ∈ S4, mult u0 x = 2 := by
    have h := Finset.add_sum_erase C (fun j => mult u0 j) hu0C
    rw [hzero u0, zero_add] at h
    dsimp only [S4]
    omega
  have hS4_deg_int : ∀ x ∈ S4, mult x u0 + ∑ j ∈ S4, mult x j = 3 := by
    intro x hx
    have h := Finset.add_sum_erase C (fun j => mult x j) hu0C
    rw [hS4_deg3 x hx] at h
    exact h
  have hS4_deg_ge1 : ∀ x ∈ S4, 1 ≤ ∑ j ∈ S4, mult x j := by
    intro x hx
    have h1 := hS4_deg_int x hx
    have h2 : mult x u0 ≤ ∑ y ∈ S4, mult u0 y := by
      rw [hsym x u0]
      exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hx
    omega
  have hsum_S4 : ∑ x ∈ S4, ∑ j ∈ S4, mult x j = 10 := by
    have h1 : (∑ x ∈ S4, mult x u0) + ∑ x ∈ S4, ∑ j ∈ S4, mult x j = 12 := by
      rw [← Finset.sum_add_distrib]
      calc ∑ x ∈ S4, (mult x u0 + ∑ j ∈ S4, mult x j)
          = ∑ _x ∈ S4, 3 := Finset.sum_congr rfl fun x hx => hS4_deg_int x hx
        _ = 12 := by simp [hS4_card]
    have h2 : ∑ x ∈ S4, mult x u0 = 2 := by
      calc ∑ x ∈ S4, mult x u0 = ∑ x ∈ S4, mult u0 x :=
            Finset.sum_congr rfl fun x _ => hsym x u0
        _ = 2 := hu0_S4
    omega
  have ha_not : a ∉ ({b, c, d} : Finset (Fin m)) := ha_not3
  have hb_not : b ∉ ({c, d} : Finset (Fin m)) := by simp [hbc, hbd]
  have hc_not : c ∉ ({d} : Finset (Fin m)) := by simp [hcd]
  have hdeg_a : ∑ j ∈ S4, mult a j = mult a b + mult a c + mult a d := by
    rw [hS4_eq, Finset.sum_insert ha_not, Finset.sum_insert hb_not, Finset.sum_insert hc_not,
      Finset.sum_singleton, hzero a]; omega
  have hdeg_b : ∑ j ∈ S4, mult b j = mult a b + mult b c + mult b d := by
    rw [hS4_eq, Finset.sum_insert ha_not, Finset.sum_insert hb_not, Finset.sum_insert hc_not,
      Finset.sum_singleton, hzero b, hsym b a]; omega
  have hdeg_c : ∑ j ∈ S4, mult c j = mult a c + mult b c + mult c d := by
    rw [hS4_eq, Finset.sum_insert ha_not, Finset.sum_insert hb_not, Finset.sum_insert hc_not,
      Finset.sum_singleton, hzero c, hsym c a, hsym c b]; omega
  have hdeg_d : ∑ j ∈ S4, mult d j = mult a d + mult b d + mult c d := by
    rw [hS4_eq, Finset.sum_insert ha_not, Finset.sum_insert hb_not, Finset.sum_insert hc_not,
      Finset.sum_singleton, hzero d, hsym d a, hsym d b, hsym d c]; omega
  have hsum_expand : ∑ x ∈ S4, ∑ j ∈ S4, mult x j =
      (∑ j ∈ S4, mult a j) + (∑ j ∈ S4, mult b j) + (∑ j ∈ S4, mult c j) + (∑ j ∈ S4, mult d j) := by
    rw [show ∑ x ∈ S4, ∑ j ∈ S4, mult x j = ∑ x ∈ ({a, b, c, d} : Finset (Fin m)), ∑ j ∈ S4, mult x j by rw [hS4_eq]]
    rw [Finset.sum_insert ha_not, Finset.sum_insert hb_not, Finset.sum_insert hc_not,
      Finset.sum_singleton]
    omega
  have ha1 : 1 ≤ mult a b + mult a c + mult a d := by
    rw [← hdeg_a]; exact hS4_deg_ge1 a (by rw [hS4_eq]; simp)
  have hb1 : 1 ≤ mult a b + mult b c + mult b d := by
    rw [← hdeg_b]; exact hS4_deg_ge1 b (by rw [hS4_eq]; simp)
  have hc1 : 1 ≤ mult a c + mult b c + mult c d := by
    rw [← hdeg_c]; exact hS4_deg_ge1 c (by rw [hS4_eq]; simp)
  have hd1 : 1 ≤ mult a d + mult b d + mult c d := by
    rw [← hdeg_d]; exact hS4_deg_ge1 d (by rw [hS4_eq]; simp)
  have ha3 : mult a b + mult a c + mult a d ≤ 3 := by
    have := hS4_deg_int a (by rw [hS4_eq]; simp); omega
  have hb3 : mult a b + mult b c + mult b d ≤ 3 := by
    have := hS4_deg_int b (by rw [hS4_eq]; simp); omega
  have hc3 : mult a c + mult b c + mult c d ≤ 3 := by
    have := hS4_deg_int c (by rw [hS4_eq]; simp); omega
  have hd3 : mult a d + mult b d + mult c d ≤ 3 := by
    have := hS4_deg_int d (by rw [hS4_eq]; simp); omega
  have htot5 : mult a b + mult c d + mult a c + mult b d + mult a d + mult b c = 5 := by
    omega
  have hpair : (0 < mult a b ∧ 0 < mult c d) ∨
      (0 < mult a c ∧ 0 < mult b d) ∨
      (0 < mult a d ∧ 0 < mult b c) := by
    by_contra hno
    push Not at hno
    obtain ⟨h1, h2, h3⟩ := hno
    have h1' : mult a b = 0 ∨ mult c d = 0 := by by_cases h : mult a b = 0; exact Or.inl h; exact Or.inr (Nat.le_zero.mp (h1 (Nat.pos_of_ne_zero h)))
    have h2' : mult a c = 0 ∨ mult b d = 0 := by by_cases h : mult a c = 0; exact Or.inl h; exact Or.inr (Nat.le_zero.mp (h2 (Nat.pos_of_ne_zero h)))
    have h3' : mult a d = 0 ∨ mult b c = 0 := by by_cases h : mult a d = 0; exact Or.inl h; exact Or.inr (Nat.le_zero.mp (h3 (Nat.pos_of_ne_zero h)))
    rcases h1' with h1' | h1' <;> rcases h2' with h2' | h2' <;> rcases h3' with h3' | h3' <;> omega
  have hbuild : ∀ (p1 q1 p2 q2 : Fin m),
      p1 ≠ q1 → p1 ≠ p2 → p1 ≠ q2 → q1 ≠ p2 → q1 ≠ q2 → p2 ≠ q2 →
      ({p1, q1, p2, q2} : Finset (Fin m)) = S4 →
      0 < mult p1 q1 → 0 < mult p2 q2 →
      ∃ (g : Fin m → Fin m) (u0 : Fin m),
        u0 ∈ C ∧ (∀ v, g (g v) = v) ∧ (∀ v, g v ≠ v → 0 < mult v (g v)) ∧
        (∀ v, v ∉ C → g v = v) ∧ (∀ v, v ∈ C → g v ∈ C) ∧
        g u0 = u0 ∧ (∀ v ∈ C, v ≠ u0 → g v ≠ v) ∧ ∑ j ∈ C, mult u0 j ≤ 2 := by
    intro p1 q1 p2 q2 h12 h13 h14 h23 h24 h34 hset he1 he2
    let g : Fin m → Fin m := fun v =>
      if v = p1 then q1 else if v = q1 then p1 else if v = p2 then q2 else if v = q2 then p2 else v
    have hp1S4 : p1 ∈ S4 := by rw [← hset]; simp
    have hq1S4 : q1 ∈ S4 := by rw [← hset]; simp
    have hp2S4 : p2 ∈ S4 := by rw [← hset]; simp
    have hq2S4 : q2 ∈ S4 := by rw [← hset]; simp
    have hp1C : p1 ∈ C := mem_of_mem_erase hp1S4
    have hq1C : q1 ∈ C := mem_of_mem_erase hq1S4
    have hp2C : p2 ∈ C := mem_of_mem_erase hp2S4
    have hq2C : q2 ∈ C := mem_of_mem_erase hq2S4
    have hu0_ne : u0 ≠ p1 ∧ u0 ≠ q1 ∧ u0 ≠ p2 ∧ u0 ≠ q2 := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;> apply hu0_notS4 <;> rw [← hset, h] <;> simp
    refine ⟨g, u0, hu0C, ?_, ?_, ?_, ?_, ?_, ?_, hu0_le2⟩
    · intro v; dsimp only [g]
      by_cases h1 : v = p1; · rw [h1]; simp [h12.symm]
      by_cases h2 : v = q1; · rw [h2]; simp [h12.symm]
      by_cases h3 : v = p2; · rw [h3]; simp [h13.symm, h23.symm, h14.symm, h24.symm, h34.symm]
      by_cases h4 : v = q2; · rw [h4]; simp [h14.symm, h24.symm, h13.symm, h23.symm, h34.symm]
      simp [h1, h2, h3, h4]
    · intro v hv; dsimp only [g] at hv ⊢
      by_cases h1 : v = p1; · rw [h1]; simpa using he1
      by_cases h2 : v = q1; · rw [h2]; simp only [h12.symm, ↓reduceIte, hsym q1 p1]; exact he1
      by_cases h3 : v = p2; · rw [h3]; simp only [h13.symm, h23.symm, ↓reduceIte]; exact he2
      by_cases h4 : v = q2; · rw [h4]; simp only [h14.symm, h24.symm, h34.symm, ↓reduceIte, hsym q2 p2]; exact he2
      simp [h1, h2, h3, h4] at hv
    · intro v hv; dsimp only [g]
      have h1 : v ≠ p1 := fun h => hv (h ▸ hp1C)
      have h2 : v ≠ q1 := fun h => hv (h ▸ hq1C)
      have h3 : v ≠ p2 := fun h => hv (h ▸ hp2C)
      have h4 : v ≠ q2 := fun h => hv (h ▸ hq2C)
      simp [h1, h2, h3, h4]
    · intro v hv; dsimp only [g]
      by_cases h1 : v = p1; · rw [h1]; simp [hq1C]
      by_cases h2 : v = q1; · rw [h2]; simp [h12.symm, hp1C]
      by_cases h3 : v = p2; · rw [h3]; simp [h13.symm, h23.symm, hq2C]
      by_cases h4 : v = q2; · rw [h4]; simp [h14.symm, h24.symm, h34.symm, hp2C]
      simp [h1, h2, h3, h4, hv]
    · dsimp only [g]; simp [hu0_ne.1, hu0_ne.2.1, hu0_ne.2.2.1, hu0_ne.2.2.2]
    · intro v hvC hvu0
      have hvS4 : v ∈ S4 := mem_erase.mpr ⟨hvu0, hvC⟩
      rw [← hset] at hvS4
      simp only [mem_insert, mem_singleton] at hvS4
      dsimp only [g]
      rcases hvS4 with rfl | rfl | rfl | rfl
      · simp [h12.symm]
      · simp [h12, h12.symm]
      · simp [h13.symm, h23.symm, h34.symm]
      · simp [h14.symm, h24.symm, h34, h34.symm]
  rcases hpair with ⟨he1, he2⟩ | ⟨he1, he2⟩ | ⟨he1, he2⟩
  · exact hbuild a b c d hab hac had hbc hbd hcd hS4_eq.symm he1 he2
  · exact hbuild a c b d hac hab had hbc.symm hcd hbd (by rw [hS4_eq]; ext x; simp; tauto) he1 he2
  · exact hbuild a d b c had hab hac hbd.symm hcd.symm hbc (by rw [hS4_eq]; ext x; simp; tauto) he1 he2

private lemma tutte_berge_tight {m : ℕ} (G : SimpleGraph (Fin m)) :
    ∃ (f0 : Fin m → Fin m) (X : Finset (Fin m)),
      (∀ v, f0 (f0 v) = v) ∧
      (∀ v, f0 v ≠ v → G.Adj v (f0 v)) ∧
      (∀ g : Fin m → Fin m, (∀ v, g (g v) = v) → (∀ v, g v ≠ v → G.Adj v (g v)) →
        (univ.filter (fun v => g v ≠ v)).card ≤ (univ.filter (fun v => f0 v ≠ v)).card) ∧
      (∀ x ∈ X, f0 x ≠ x) ∧
      (∀ C : (G.induce (↑(univ \ X) : Set (Fin m))).ConnectedComponent,
        let compV := (univ.filter (fun v : ↥(univ \ X) =>
          (G.induce (↑(univ \ X) : Set (Fin m))).connectedComponentMk v = C)).image Subtype.val
        (compV.filter (fun v => f0 v = v)).card + (compV.filter (fun v => f0 v ∈ X)).card =
          if Odd compV.card then 1 else 0) ∧
      (∑ C : (G.induce (↑(univ \ X) : Set (Fin m))).ConnectedComponent,
        (((univ.filter (fun v : ↥(univ \ X) =>
          (G.induce (↑(univ \ X) : Set (Fin m))).connectedComponentMk v = C)).image Subtype.val).filter
          (fun v => f0 v ∈ X)).card = X.card) := by
  obtain ⟨f0, X, hf01, hf02, hf0max, htb⟩ := tutte_berge G
  let H := G.induce (↑(univ \ X) : Set (Fin m))
  let compV : H.ConnectedComponent → Finset (Fin m) := fun C =>
    (univ.filter (fun v : ↥(univ \ X) => H.connectedComponentMk v = C)).image Subtype.val
  have hcomp_card : ∀ C, (compV C).card =
      (univ.filter (fun v : ↥(univ \ X) => H.connectedComponentMk v = C)).card := fun C =>
    Finset.card_image_of_injective _ Subtype.val_injective
  have hcomp_disj : ∀ C1 C2 : H.ConnectedComponent, C1 ≠ C2 → Disjoint (compV C1) (compV C2) := by
    intro C1 C2 hne
    rw [Finset.disjoint_left]; intro x hx1 hx2
    obtain ⟨v1, hv1, rfl⟩ := mem_image.mp hx1
    obtain ⟨v2, hv2, heq⟩ := mem_image.mp hx2
    have : v1 = v2 := Subtype.ext heq.symm; subst this
    exact hne ((mem_filter.mp hv1).2.symm.trans (mem_filter.mp hv2).2)
  have hcomp_part : univ \ X = (univ : Finset H.ConnectedComponent).biUnion compV := by
    ext x; simp only [mem_biUnion, mem_univ, true_and, compV, mem_image, mem_filter]
    constructor
    · intro hx; exact ⟨H.connectedComponentMk ⟨x, hx⟩, ⟨x, hx⟩, rfl, rfl⟩
    · rintro ⟨_, ⟨y, hy⟩, _, rfl⟩; exact hy
  have hcomp_disj_X : ∀ C : H.ConnectedComponent, Disjoint (compV C) X := by
    intro C; rw [Finset.disjoint_left]; intro x hxC hxX
    have : x ∈ univ \ X := by rw [hcomp_part]; exact mem_biUnion.mpr ⟨C, mem_univ _, hxC⟩
    exact (mem_sdiff.mp this).2 hxX
  have hcomp_mem_mk : ∀ (v : Fin m) (hv : v ∈ univ \ X), v ∈ compV (H.connectedComponentMk ⟨v, hv⟩) := by
    intro v hv; exact mem_image.mpr ⟨⟨v, hv⟩, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩
  have hcomp_eq_mk : ∀ (C : H.ConnectedComponent) (v : Fin m) (hv : v ∈ univ \ X),
      v ∈ compV C ↔ H.connectedComponentMk ⟨v, hv⟩ = C := by
    intro C v hv
    constructor
    · intro hvC
      obtain ⟨w, hw, heq⟩ := mem_image.mp hvC
      have : w = ⟨v, hv⟩ := Subtype.ext heq; subst this
      exact (mem_filter.mp hw).2
    · intro heq; rw [← heq]; exact hcomp_mem_mk v hv
  let isOdd : H.ConnectedComponent → ℕ := fun C => if Odd (compV C).card then 1 else 0
  let u0 : H.ConnectedComponent → ℕ := fun C => ((compV C).filter (fun v => f0 v = v)).card
  let x0 : H.ConnectedComponent → ℕ := fun C => ((compV C).filter (fun v => f0 v ∈ X)).card
  have hf0_stay : ∀ C : H.ConnectedComponent, ∀ v ∈ compV C, f0 v ≠ v → f0 v ∉ X → f0 v ∈ compV C := by
    intro C v hvC hne hnotX
    have hv_sdiff : v ∈ univ \ X := by rw [hcomp_part]; exact mem_biUnion.mpr ⟨C, mem_univ _, hvC⟩
    have hfv_sdiff : f0 v ∈ univ \ X := mem_sdiff.mpr ⟨mem_univ _, hnotX⟩
    have hadj : G.Adj v (f0 v) := hf02 v hne
    have hreach : H.Reachable ⟨v, hv_sdiff⟩ ⟨f0 v, hfv_sdiff⟩ := SimpleGraph.Adj.reachable hadj
    rw [hcomp_eq_mk C (f0 v) hfv_sdiff]
    exact (SimpleGraph.ConnectedComponent.eq.mpr hreach.symm).trans ((hcomp_eq_mk C v hv_sdiff).mp hvC)
  have hm0_even : ∀ C : H.ConnectedComponent,
      Even ((compV C).filter (fun v => f0 v ≠ v ∧ f0 v ∉ X)).card := by
    intro C
    let S := (compV C).filter (fun v => f0 v ≠ v ∧ f0 v ∉ X)
    have hS_closed : ∀ v ∈ S, f0 v ∈ S := by
      intro v hv
      have ⟨hvC, hne, hnotX⟩ := mem_filter.mp hv
      have hfvC : f0 v ∈ compV C := hf0_stay C v hvC hne hnotX
      refine mem_filter.mpr ⟨hfvC, ?_, ?_⟩
      · intro h; rw [hf01 v] at h; exact hne h.symm
      · rw [hf01 v]; exact Finset.disjoint_left.mp (hcomp_disj_X C) hvC
    have hpart : S = S.filter (fun v => v < f0 v) ∪ S.filter (fun v => f0 v < v) := by
      ext v; simp only [mem_union, mem_filter]
      constructor
      · intro hv
        have hne : f0 v ≠ v := (mem_filter.mp hv).2.1
        rcases lt_or_gt_of_ne hne with h | h
        · exact Or.inr ⟨hv, h⟩
        · exact Or.inl ⟨hv, h⟩
      · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
    have hdisj : Disjoint (S.filter (fun v => v < f0 v)) (S.filter (fun v => f0 v < v)) := by
      rw [Finset.disjoint_left]; intro v h1 h2
      have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
    have hbij : (S.filter (fun v => v < f0 v)).card = (S.filter (fun v => f0 v < v)).card := by
      refine Finset.card_bij (fun v _ => f0 v) ?_ ?_ ?_
      · intro v hv
        have ⟨hvS, hlt⟩ := mem_filter.mp hv
        exact mem_filter.mpr ⟨hS_closed v hvS, by rw [hf01]; exact hlt⟩
      · intro a _ b _ hab; have := congrArg f0 hab; simpa [hf01] using this
      · intro v hv
        have ⟨hvS, hlt⟩ := mem_filter.mp hv
        exact ⟨f0 v, mem_filter.mpr ⟨hS_closed v hvS, by rw [hf01]; exact hlt⟩, hf01 v⟩
    refine ⟨(S.filter (fun v => v < f0 v)).card, ?_⟩
    change S.card = _
    conv_lhs => rw [hpart]
    rw [card_union_of_disjoint hdisj, ← hbij]
  have hcomp_split_card : ∀ C : H.ConnectedComponent,
      (compV C).card = u0 C + x0 C + ((compV C).filter (fun v => f0 v ≠ v ∧ f0 v ∉ X)).card := by
    intro C
    have hd1 : Disjoint ((compV C).filter (fun v => f0 v = v)) ((compV C).filter (fun v => f0 v ∈ X)) := by
      rw [Finset.disjoint_left]; intro v h1 h2
      have hvC := (mem_filter.mp h1).1
      have hfv := (mem_filter.mp h1).2
      have hfvX := (mem_filter.mp h2).2
      rw [hfv] at hfvX
      exact Finset.disjoint_left.mp (hcomp_disj_X C) hvC hfvX
    have hd2 : Disjoint (((compV C).filter (fun v => f0 v = v)) ∪ ((compV C).filter (fun v => f0 v ∈ X)))
        ((compV C).filter (fun v => f0 v ≠ v ∧ f0 v ∉ X)) := by
      rw [Finset.disjoint_left]; intro v h1 h2
      have ⟨_, hne, hnotX⟩ := mem_filter.mp h2
      rcases mem_union.mp h1 with h | h
      · exact hne (mem_filter.mp h).2
      · exact hnotX (mem_filter.mp h).2
    have hunion : compV C =
        ((compV C).filter (fun v => f0 v = v)) ∪ ((compV C).filter (fun v => f0 v ∈ X)) ∪
        ((compV C).filter (fun v => f0 v ≠ v ∧ f0 v ∉ X)) := by
      ext v; simp only [mem_union, mem_filter]
      constructor
      · intro hv
        by_cases h1 : f0 v = v
        · exact Or.inl (Or.inl ⟨hv, h1⟩)
        · by_cases h2 : f0 v ∈ X
          · exact Or.inl (Or.inr ⟨hv, h2⟩)
          · exact Or.inr ⟨hv, h1, h2⟩
      · rintro ((⟨hv, _⟩ | ⟨hv, _⟩) | ⟨hv, _, _⟩) <;> exact hv
    conv_lhs => rw [hunion]
    rw [card_union_of_disjoint hd2, card_union_of_disjoint hd1]
  have hisOdd_le : ∀ C : H.ConnectedComponent, isOdd C ≤ u0 C + x0 C := by
    intro C; dsimp only [isOdd]
    split_ifs with hodd
    · have hsp := hcomp_split_card C
      obtain ⟨k, hk⟩ := hm0_even C
      obtain ⟨t, ht⟩ := hodd
      omega
    · omega
  have hcard_eq_ne : ∀ (s : Finset (Fin m)) (φ : Fin m → Fin m),
      (s.filter (fun v => φ v = v)).card + (s.filter (fun v => φ v ≠ v)).card = s.card := by
    intro s φ
    have hd : Disjoint (s.filter (fun v => φ v = v)) (s.filter (fun v => φ v ≠ v)) := by
      rw [Finset.disjoint_left]; intro v h1 h2; exact (mem_filter.mp h2).2 (mem_filter.mp h1).2
    rw [← card_union_of_disjoint hd]
    congr 1; ext v; simp only [mem_union, mem_filter]
    by_cases h : φ v = v <;> simp [h]
  have hsum_u0_le : ∑ C : H.ConnectedComponent, u0 C ≤ (univ.filter (fun v => f0 v = v)).card := by
    have heq : ∑ C : H.ConnectedComponent, u0 C = ((univ \ X).filter (fun v => f0 v = v)).card := by
      dsimp only [u0]
      rw [← Finset.card_biUnion (fun C1 _ C2 _ hne =>
        Disjoint.mono (filter_subset _ _) (filter_subset _ _) (hcomp_disj C1 C2 hne))]
      congr 1; ext v; simp only [mem_biUnion, mem_univ, true_and, mem_filter]
      constructor
      · rintro ⟨C, hvC, hne⟩
        exact ⟨by rw [hcomp_part]; exact mem_biUnion.mpr ⟨C, mem_univ _, hvC⟩, hne⟩
      · rintro ⟨hv, hne⟩
        exact ⟨H.connectedComponentMk ⟨v, hv⟩, hcomp_mem_mk v hv, hne⟩
    rw [heq]
    exact Finset.card_le_card (Finset.filter_subset_filter _ (subset_univ _))
  have hsum_x0_le : ∑ C : H.ConnectedComponent, x0 C ≤ X.card := by
    have heq : ∑ C : H.ConnectedComponent, x0 C = ((univ \ X).filter (fun v => f0 v ∈ X)).card := by
      dsimp only [x0]
      rw [← Finset.card_biUnion (fun C1 _ C2 _ hne =>
        Disjoint.mono (filter_subset _ _) (filter_subset _ _) (hcomp_disj C1 C2 hne))]
      congr 1; ext v; simp only [mem_biUnion, mem_univ, true_and, mem_filter]
      constructor
      · rintro ⟨C, hvC, hne⟩
        exact ⟨by rw [hcomp_part]; exact mem_biUnion.mpr ⟨C, mem_univ _, hvC⟩, hne⟩
      · rintro ⟨hv, hne⟩
        exact ⟨H.connectedComponentMk ⟨v, hv⟩, hcomp_mem_mk v hv, hne⟩
    rw [heq]
    refine Finset.card_le_card_of_injOn f0 (fun v hv => (mem_filter.mp hv).2) ?_
    intro a _ b _ hab; have := congrArg f0 hab; simpa [hf01] using this
  have hodd_eq : (univ.filter (fun C : H.ConnectedComponent =>
      Odd (univ.filter (fun v : ↥(univ \ X) => H.connectedComponentMk v = C)).card)).card =
      ∑ C : H.ConnectedComponent, isOdd C := by
    rw [Finset.card_filter]
    apply Finset.sum_congr rfl; intro C _
    dsimp only [isOdd]; rw [hcomp_card C]
  have htb' : m + X.card ≤ (univ.filter (fun v => f0 v ≠ v)).card + ∑ C : H.ConnectedComponent, isOdd C := by
    rw [← hodd_eq]; exact htb
  have hU_W_card : (univ.filter (fun v => f0 v = v)).card + (univ.filter (fun v => f0 v ≠ v)).card = m := by
    have := hcard_eq_ne univ f0
    simpa [Fintype.card_fin] using this
  have hsum_odd_le : ∑ C : H.ConnectedComponent, isOdd C ≤
      (∑ C : H.ConnectedComponent, u0 C) + ∑ C : H.ConnectedComponent, x0 C := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun C _ => hisOdd_le C
  -- All inequalities are tight!
  have htight_sum : ∑ C : H.ConnectedComponent, isOdd C =
      ∑ C : H.ConnectedComponent, (u0 C + x0 C) := by
    rw [Finset.sum_add_distrib]; omega
  have htight_C : ∀ C : H.ConnectedComponent, u0 C + x0 C = isOdd C := by
    intro C
    have hle := hisOdd_le C
    by_contra hne
    have hlt : isOdd C < u0 C + x0 C := by omega
    have hrest : ∑ C' ∈ univ.erase C, isOdd C' ≤ ∑ C' ∈ univ.erase C, (u0 C' + x0 C') :=
      Finset.sum_le_sum fun C' _ => hisOdd_le C'
    have h1 := Finset.add_sum_erase univ isOdd (mem_univ C)
    have h2 := Finset.add_sum_erase univ (fun C' => u0 C' + x0 C') (mem_univ C)
    omega
  have hsum_x0_eq : ∑ C : H.ConnectedComponent, x0 C = X.card := by
    rw [Finset.sum_add_distrib] at htight_sum; omega
  have hsum_u0_eq : ∑ C : H.ConnectedComponent, u0 C = (univ.filter (fun v => f0 v = v)).card := by
    rw [Finset.sum_add_distrib] at htight_sum; omega
  have hX_matched : ∀ x ∈ X, f0 x ≠ x := by
    intro x hxX hfx
    have h1 : ((univ \ X).filter (fun v => f0 v = v)).card = (univ.filter (fun v => f0 v = v)).card := by
      have heq : ∑ C : H.ConnectedComponent, u0 C = ((univ \ X).filter (fun v => f0 v = v)).card := by
        dsimp only [u0]
        rw [← Finset.card_biUnion (fun C1 _ C2 _ hne =>
          Disjoint.mono (filter_subset _ _) (filter_subset _ _) (hcomp_disj C1 C2 hne))]
        congr 1; ext v; simp only [mem_biUnion, mem_univ, true_and, mem_filter]
        constructor
        · rintro ⟨C, hvC, hne⟩
          exact ⟨by rw [hcomp_part]; exact mem_biUnion.mpr ⟨C, mem_univ _, hvC⟩, hne⟩
        · rintro ⟨hv, hne⟩
          exact ⟨H.connectedComponentMk ⟨v, hv⟩, hcomp_mem_mk v hv, hne⟩
      omega
    have hsub : (univ \ X).filter (fun v => f0 v = v) ⊆ univ.filter (fun v => f0 v = v) :=
      Finset.filter_subset_filter _ (subset_univ _)
    have heqset := Finset.eq_of_subset_of_card_le hsub (le_of_eq h1.symm)
    have hxmem : x ∈ univ.filter (fun v => f0 v = v) := mem_filter.mpr ⟨mem_univ _, hfx⟩
    rw [← heqset] at hxmem
    exact (mem_sdiff.mp (mem_filter.mp hxmem).1).2 hxX
  exact ⟨f0, X, hf01, hf02, hf0max, hX_matched, htight_C, hsum_x0_eq⟩

private lemma dual_matching_8_2_1_aux {m : ℕ} (G : SimpleGraph (Fin m)) (mult : Fin m → Fin m → ℕ)
    (hG : ∀ i j, G.Adj i j ↔ 0 < mult i j)
    (hzero : ∀ i, mult i i = 0)
    (hsym : ∀ i j, mult i j = mult j i)
    (hdeg : ∀ i, ∑ j : Fin m, mult i j ≤ 3)
    (hnoC3 : ∀ i j k : Fin m, i ≠ j → j ≠ k → i ≠ k → mult i j + mult j k + mult i k ≤ 3) :
    ∃ f : Fin m → Fin m,
      (∀ v, f (f v) = v) ∧
      (∀ v, f v ≠ v → 0 < mult v (f v)) ∧
      (∀ g : Fin m → Fin m, (∀ v, g (g v) = v) → (∀ v, g v ≠ v → 0 < mult v (g v)) →
        (univ.filter (fun v => g v ≠ v)).card ≤ (univ.filter (fun v => f v ≠ v)).card) ∧
      (∑ i : Fin m, ∑ j : Fin m, mult i j) +
        (∑ u ∈ univ.filter (fun v => f v = v),
          ∑ w ∈ univ.filter (fun v => f v ≠ v), mult u w) ≤
        4 * (univ.filter (fun v => f v ≠ v)).card := by
  obtain ⟨f0, X, hf01, hf02, hf0max, hX_matched, htight_C0, hsum_x0_eq0⟩ := tutte_berge_tight G
  let H := G.induce (↑(univ \ X) : Set (Fin m))
  let compV : H.ConnectedComponent → Finset (Fin m) := fun C =>
    (univ.filter (fun v : ↥(univ \ X) => H.connectedComponentMk v = C)).image Subtype.val
  have hcomp_disj : ∀ C1 C2 : H.ConnectedComponent, C1 ≠ C2 → Disjoint (compV C1) (compV C2) := by
    intro C1 C2 hne
    rw [Finset.disjoint_left]; intro x hx1 hx2
    obtain ⟨v1, hv1, rfl⟩ := mem_image.mp hx1
    obtain ⟨v2, hv2, heq⟩ := mem_image.mp hx2
    have : v1 = v2 := Subtype.ext heq.symm; subst this
    exact hne ((mem_filter.mp hv1).2.symm.trans (mem_filter.mp hv2).2)
  have hcomp_part : univ \ X = (univ : Finset H.ConnectedComponent).biUnion compV := by
    ext x; simp only [mem_biUnion, mem_univ, true_and, compV, mem_image, mem_filter]
    constructor
    · intro hx; exact ⟨H.connectedComponentMk ⟨x, hx⟩, ⟨x, hx⟩, rfl, rfl⟩
    · rintro ⟨_, ⟨y, hy⟩, _, rfl⟩; exact hy
  have hcomp_disj_X : ∀ C : H.ConnectedComponent, Disjoint (compV C) X := by
    intro C; rw [Finset.disjoint_left]; intro x hxC hxX
    have : x ∈ univ \ X := by rw [hcomp_part]; exact mem_biUnion.mpr ⟨C, mem_univ _, hxC⟩
    exact (mem_sdiff.mp this).2 hxX
  have hcomp_mem_mk : ∀ (v : Fin m) (hv : v ∈ univ \ X), v ∈ compV (H.connectedComponentMk ⟨v, hv⟩) := by
    intro v hv; exact mem_image.mpr ⟨⟨v, hv⟩, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩
  have hcomp_eq_mk : ∀ (C : H.ConnectedComponent) (v : Fin m) (hv : v ∈ univ \ X),
      v ∈ compV C ↔ H.connectedComponentMk ⟨v, hv⟩ = C := by
    intro C v hv
    constructor
    · intro hvC
      obtain ⟨w, hw, heq⟩ := mem_image.mp hvC
      have : w = ⟨v, hv⟩ := Subtype.ext heq; subst this
      exact (mem_filter.mp hw).2
    · intro heq; rw [← heq]; exact hcomp_mem_mk v hv
  have hcomp_no_cross : ∀ C1 C2 : H.ConnectedComponent, C1 ≠ C2 →
      ∀ i ∈ compV C1, ∀ j ∈ compV C2, mult i j = 0 := by
    intro C1 C2 hne i hi j hj
    by_contra hpos
    have hadj : G.Adj i j := (hG i j).mpr (Nat.pos_of_ne_zero hpos)
    obtain ⟨vi, hvi, rfl⟩ := mem_image.mp hi
    obtain ⟨vj, hvj, rfl⟩ := mem_image.mp hj
    have hreach : H.Reachable vi vj := SimpleGraph.Adj.reachable hadj
    exact hne ((mem_filter.mp hvi).2.symm.trans
      ((SimpleGraph.ConnectedComponent.eq.mpr hreach).trans (mem_filter.mp hvj).2))
  let twoEX := ∑ i ∈ X, ∑ j ∈ X, mult i j
  let twoEC : H.ConnectedComponent → ℕ := fun C => ∑ i ∈ compV C, ∑ j ∈ compV C, mult i j
  let cC : H.ConnectedComponent → ℕ := fun C => ∑ i ∈ compV C, ∑ j ∈ X, mult i j
  let isOdd : H.ConnectedComponent → ℕ := fun C => if Odd (compV C).card then 1 else 0
  let u0 : H.ConnectedComponent → ℕ := fun C => ((compV C).filter (fun v => f0 v = v)).card
  let x0 : H.ConnectedComponent → ℕ := fun C => ((compV C).filter (fun v => f0 v ∈ X)).card
  have htight_C : ∀ C : H.ConnectedComponent, u0 C + x0 C = isOdd C := htight_C0
  have hsum_x0_eq : ∑ C : H.ConnectedComponent, x0 C = X.card := hsum_x0_eq0
  have hsum_split : ∀ (g : Fin m → ℕ), ∑ i : Fin m, g i = (∑ i ∈ X, g i) + (∑ i ∈ univ \ X, g i) := by
    intro g
    rw [← Finset.sum_union disjoint_sdiff_self_right]
    congr 1; ext x; simp only [mem_union, mem_sdiff, mem_univ, true_and]
    by_cases hx : x ∈ X <;> simp [hx]
  have hsum_biUnion : ∀ (g : Fin m → ℕ),
      ∑ i ∈ univ \ X, g i = ∑ C : H.ConnectedComponent, ∑ i ∈ compV C, g i := by
    intro g
    conv_lhs => rw [hcomp_part]
    rw [Finset.sum_biUnion (fun C1 _ C2 _ hne => hcomp_disj C1 C2 hne)]
  have hX_deg : twoEX + ∑ C : H.ConnectedComponent, cC C ≤ 3 * X.card := by
    have hc_sym : ∑ C : H.ConnectedComponent, cC C = ∑ i ∈ X, ∑ j ∈ univ \ X, mult i j := by
      simp_rw [cC]
      rw [← hsum_biUnion (fun i => ∑ j ∈ X, mult i j), Finset.sum_comm]
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _
      exact hsym j i
    rw [hc_sym]; dsimp only [twoEX]; rw [← Finset.sum_add_distrib]
    calc ∑ i ∈ X, ((∑ j ∈ X, mult i j) + ∑ j ∈ univ \ X, mult i j)
        = ∑ i ∈ X, ∑ j : Fin m, mult i j := by
          apply Finset.sum_congr rfl; intro i _; exact (hsum_split (mult i)).symm
      _ ≤ ∑ _i ∈ X, 3 := Finset.sum_le_sum fun i _ => hdeg i
      _ = 3 * X.card := by simp [mul_comm]
  have hdeg_comp_split : ∀ (C : H.ConnectedComponent) (i : Fin m), i ∈ compV C →
      ∑ j : Fin m, mult i j = (∑ j ∈ compV C, mult i j) + ∑ j ∈ X, mult i j := by
    intro C i hi
    rw [hsum_split (mult i), add_comm]
    congr 1
    rw [hsum_biUnion]
    rw [Finset.sum_eq_single C]
    · intro C2 _ hne
      exact Finset.sum_eq_zero fun j hj => hcomp_no_cross C C2 hne.symm i hi j hj
    · intro h; exact (h (mem_univ C)).elim
  have hC_deg : ∀ C : H.ConnectedComponent, twoEC C + cC C ≤ 3 * (compV C).card := by
    intro C
    dsimp only [twoEC, cC]
    rw [← Finset.sum_add_distrib]
    calc ∑ i ∈ compV C, ((∑ j ∈ compV C, mult i j) + ∑ j ∈ X, mult i j)
        = ∑ i ∈ compV C, ∑ j : Fin m, mult i j :=
          Finset.sum_congr rfl fun i hi => (hdeg_comp_split C i hi).symm
      _ ≤ ∑ _i ∈ compV C, 3 := Finset.sum_le_sum fun i _ => hdeg i
      _ = 3 * (compV C).card := by simp [mul_comm]
  have hf0_stay : ∀ C : H.ConnectedComponent, ∀ v ∈ compV C, f0 v ≠ v → f0 v ∉ X → f0 v ∈ compV C := by
    intro C v hvC hne hnotX
    have hv_sdiff : v ∈ univ \ X := by rw [hcomp_part]; exact mem_biUnion.mpr ⟨C, mem_univ _, hvC⟩
    have hfv_sdiff : f0 v ∈ univ \ X := mem_sdiff.mpr ⟨mem_univ _, hnotX⟩
    have hadj : G.Adj v (f0 v) := hf02 v hne
    have hreach : H.Reachable ⟨v, hv_sdiff⟩ ⟨f0 v, hfv_sdiff⟩ := SimpleGraph.Adj.reachable hadj
    rw [hcomp_eq_mk C (f0 v) hfv_sdiff]
    exact (SimpleGraph.ConnectedComponent.eq.mpr hreach.symm).trans ((hcomp_eq_mk C v hv_sdiff).mp hvC)
  have hcard_eq_ne : ∀ (s : Finset (Fin m)) (φ : Fin m → Fin m),
      (s.filter (fun v => φ v = v)).card + (s.filter (fun v => φ v ≠ v)).card = s.card := by
    intro s φ
    have hd : Disjoint (s.filter (fun v => φ v = v)) (s.filter (fun v => φ v ≠ v)) := by
      rw [Finset.disjoint_left]; intro v h1 h2; exact (mem_filter.mp h2).2 (mem_filter.mp h1).2
    rw [← card_union_of_disjoint hd]
    congr 1; ext v; simp only [mem_union, mem_filter]
    by_cases h : φ v = v <;> simp [h]
  -- Partition components into M_odd, U_odd, E_comp
  let M_odd : Finset H.ConnectedComponent := univ.filter (fun C => x0 C = 1)
  let U_odd : Finset H.ConnectedComponent := univ.filter (fun C => u0 C = 1)
  let E_comp : Finset H.ConnectedComponent := univ.filter (fun C => ¬ Odd (compV C).card)
  have hM_card : M_odd.card = X.card := by
    have h1 : ∑ C : H.ConnectedComponent, x0 C = M_odd.card := by
      rw [Finset.card_filter]
      apply Finset.sum_congr rfl; intro C _
      have hC := htight_C C
      have hle : isOdd C ≤ 1 := by dsimp only [isOdd]; split_ifs <;> omega
      by_cases hx : x0 C = 1
      · simp [hx]
      · have hx0 : x0 C = 0 := by omega
        simp [hx0]
    omega
  have hM_cC_ge1 : ∀ C ∈ M_odd, 1 ≤ cC C := by
    intro C hCM
    have hx1 : x0 C = 1 := (mem_filter.mp hCM).2
    have hne : ((compV C).filter (fun v => f0 v ∈ X)).Nonempty :=
      Finset.card_pos.mp (by dsimp only [x0] at hx1; omega)
    obtain ⟨v, hv⟩ := hne
    have ⟨hvC, hfvX⟩ := mem_filter.mp hv
    have hfv_ne : f0 v ≠ v := fun h => by
      rw [h] at hfvX; exact Finset.disjoint_left.mp (hcomp_disj_X C) hvC hfvX
    have hpos : 0 < mult v (f0 v) := (hG v (f0 v)).mp (hf02 v hfv_ne)
    have hle1 : mult v (f0 v) ≤ ∑ j ∈ X, mult v j :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) hfvX
    have hle2 : ∑ j ∈ X, mult v j ≤ cC C := by
      dsimp only [cC]
      exact Finset.single_le_sum (f := fun i => ∑ j ∈ X, mult i j) (fun _ _ => Nat.zero_le _) hvC
    omega
  have hX_le_M_cC : X.card ≤ ∑ C ∈ M_odd, cC C := by
    calc X.card = M_odd.card := hM_card.symm
      _ = ∑ _C ∈ M_odd, 1 := by simp
      _ ≤ ∑ C ∈ M_odd, cC C := Finset.sum_le_sum fun C hC => hM_cC_ge1 C hC
  -- Construct tweaked matching f on Bad components
  let Bad : Finset H.ConnectedComponent :=
    U_odd.filter (fun C => (compV C).card = 5 ∧ twoEC C = 14 ∧ cC C = 0)
  have hBad_ex : ∀ C ∈ Bad,
      ∃ (g : Fin m → Fin m) (u0 : Fin m),
        u0 ∈ compV C ∧ (∀ v, g (g v) = v) ∧ (∀ v, g v ≠ v → 0 < mult v (g v)) ∧
        (∀ v, v ∉ compV C → g v = v) ∧ (∀ v, v ∈ compV C → g v ∈ compV C) ∧
        g u0 = u0 ∧ (∀ v ∈ compV C, v ≠ u0 → g v ≠ v) ∧ ∑ j ∈ compV C, mult u0 j ≤ 2 := by
    intro C hCBad
    have ⟨_, h5, h14, _⟩ := mem_filter.mp hCBad
    refine card5_deg14_matching mult hzero hsym (compV C) h5 h14 ?_
    intro i hi
    have hsp := hdeg_comp_split C i hi
    have hd := hdeg i
    omega
  let f : Fin m → Fin m := fun v =>
    if h : ∃ C ∈ Bad, v ∈ compV C then (hBad_ex h.choose h.choose_spec.1).choose v else f0 v
  have hf_on_Bad : ∀ (C : H.ConnectedComponent) (hBad : C ∈ Bad) (v : Fin m), v ∈ compV C →
      f v = (hBad_ex C hBad).choose v := by
    intro C hBad v hvC
    have hex : ∃ C' ∈ Bad, v ∈ compV C' := ⟨C, hBad, hvC⟩
    dsimp only [f]
    rw [dif_pos hex]
    have hCeq : hex.choose = C := by
      by_contra hne
      exact Finset.disjoint_left.mp (hcomp_disj hex.choose C hne) hex.choose_spec.2 hvC
    cases hCeq
    rfl
  have hf_not_Bad : ∀ (v : Fin m),
      (∀ C ∈ Bad, v ∉ compV C) → f v = f0 v := by
    intro v hnot
    dsimp only [f]
    have hno : ¬ ∃ C ∈ Bad, v ∈ compV C := by
      rintro ⟨C, hCB, hvC⟩; exact hnot C hCB hvC
    rw [dif_neg hno]
  have hf0_not_into_Bad : ∀ (v : Fin m), (∀ C ∈ Bad, v ∉ compV C) →
      ∀ C ∈ Bad, f0 v ∉ compV C := by
    intro v hnot C hCBad hfvC
    have hCU : C ∈ U_odd := (mem_filter.mp hCBad).1
    have hu1 : u0 C = 1 := (mem_filter.mp hCU).2
    have hC := htight_C C
    have hx0 : x0 C = 0 := by
      have : isOdd C ≤ 1 := by dsimp only [isOdd]; split_ifs <;> omega
      omega
    have hfv_notX : f0 (f0 v) ∉ X := by
      intro hmem
      have hpos : 0 < x0 C := Finset.card_pos.mpr ⟨f0 v, mem_filter.mpr ⟨hfvC, hmem⟩⟩
      omega
    by_cases heq : f0 (f0 v) = f0 v
    · rw [hf01 v] at heq; exact hnot C hCBad (heq ▸ hfvC)
    · have := hf0_stay C (f0 v) hfvC heq hfv_notX
      rw [hf01 v] at this
      exact hnot C hCBad this
  have hf1 : ∀ v, f (f v) = v := by
    intro v
    by_cases hBad_v : ∃ C ∈ Bad, v ∈ compV C
    · obtain ⟨C, hCBad, hvC⟩ := hBad_v
      have hspec := (hBad_ex C hCBad).choose_spec
      obtain ⟨_, _, hg_inv, _, _, hg_in, _, _, _⟩ := hspec
      rw [hf_on_Bad C hCBad v hvC]
      rw [hf_on_Bad C hCBad _ (hg_in v hvC)]
      exact hg_inv v
    · push Not at hBad_v
      rw [hf_not_Bad v hBad_v]
      rw [hf_not_Bad (f0 v) (hf0_not_into_Bad v hBad_v)]
      exact hf01 v
  have hf2 : ∀ v, f v ≠ v → 0 < mult v (f v) := by
    intro v hv
    by_cases hBad_v : ∃ C ∈ Bad, v ∈ compV C
    · obtain ⟨C, hCBad, hvC⟩ := hBad_v
      rw [hf_on_Bad C hCBad v hvC] at hv ⊢
      obtain ⟨_, _, _, hg_adj, _, _, _, _, _⟩ := (hBad_ex C hCBad).choose_spec
      exact hg_adj v hv
    · push Not at hBad_v
      rw [hf_not_Bad v hBad_v] at hv ⊢
      exact (hG v (f0 v)).mp (hf02 v hv)
  -- Compare matched count of f and f0 per component
  have hf_W_comp : ∀ C : H.ConnectedComponent,
      ((compV C).filter (fun v => f v ≠ v)).card = ((compV C).filter (fun v => f0 v ≠ v)).card := by
    intro C
    by_cases hCBad : C ∈ Bad
    · obtain ⟨u_b, hu_bC, _, _, _, _, hg_fix, hg_other, _⟩ := (hBad_ex C hCBad).choose_spec
      have h1 : (compV C).filter (fun v => f v ≠ v) = (compV C).erase u_b := by
        ext v; simp only [mem_filter, mem_erase]
        constructor
        · rintro ⟨hvC, hne⟩
          refine ⟨fun h => ?_, hvC⟩
          rw [h] at hne; rw [hf_on_Bad C hCBad u_b (h ▸ hvC)] at hne; exact hne hg_fix
        · rintro ⟨hne, hvC⟩
          refine ⟨hvC, ?_⟩
          rw [hf_on_Bad C hCBad v hvC]
          exact hg_other v hvC hne
      have hCU : C ∈ U_odd := (mem_filter.mp hCBad).1
      have hu1 : u0 C = 1 := (mem_filter.mp hCU).2
      have hsp := hcard_eq_ne (compV C) f0
      have hcard_f : ((compV C).filter (fun v => f v ≠ v)).card = (compV C).card - 1 := by
        rw [h1, card_erase_of_mem hu_bC]
      have hpos : 1 ≤ (compV C).card := Finset.card_pos.mpr ⟨u_b, hu_bC⟩
      dsimp only [u0] at hu1
      omega
    · congr 1; ext v; simp only [mem_filter]
      constructor
      · rintro ⟨hvC, hne⟩
        have hnot : ∀ C' ∈ Bad, v ∉ compV C' := fun C' hC' hvC' => by
          have : C = C' := by
            by_contra hneC; exact Finset.disjoint_left.mp (hcomp_disj C C' hneC) hvC hvC'
          exact hCBad (this ▸ hC')
        rw [hf_not_Bad v hnot] at hne
        exact ⟨hvC, hne⟩
      · rintro ⟨hvC, hne⟩
        have hnot : ∀ C' ∈ Bad, v ∉ compV C' := fun C' hC' hvC' => by
          have : C = C' := by
            by_contra hneC; exact Finset.disjoint_left.mp (hcomp_disj C C' hneC) hvC hvC'
          exact hCBad (this ▸ hC')
        rw [hf_not_Bad v hnot]
        exact ⟨hvC, hne⟩
  have hf_W_eq : (univ.filter (fun v => f v ≠ v)).card = (univ.filter (fun v => f0 v ≠ v)).card := by
    have hsplit_W : ∀ (φ : Fin m → Fin m),
        (univ.filter (fun v => φ v ≠ v)).card =
          (X.filter (fun v => φ v ≠ v)).card +
          ∑ C : H.ConnectedComponent, ((compV C).filter (fun v => φ v ≠ v)).card := by
      intro φ
      have h1 : (univ.filter (fun v => φ v ≠ v)).card =
          (X.filter (fun v => φ v ≠ v)).card + ((univ \ X).filter (fun v => φ v ≠ v)).card := by
        rw [← card_union_of_disjoint (Disjoint.mono (filter_subset _ _) (filter_subset _ _) disjoint_sdiff_self_right)]
        congr 1; ext v; simp only [mem_union, mem_filter, mem_sdiff, mem_univ, true_and]
        by_cases hvX : v ∈ X <;> simp [hvX]
      rw [h1]; congr 1
      rw [← Finset.card_biUnion (fun C1 _ C2 _ hne =>
        Disjoint.mono (filter_subset _ _) (filter_subset _ _) (hcomp_disj C1 C2 hne))]
      congr 1; ext v; simp only [mem_biUnion, mem_univ, true_and, mem_filter]
      constructor
      · rintro ⟨hv, hne⟩
        exact ⟨H.connectedComponentMk ⟨v, hv⟩, hcomp_mem_mk v hv, hne⟩
      · rintro ⟨C, hvC, hne⟩
        exact ⟨by rw [hcomp_part]; exact mem_biUnion.mpr ⟨C, mem_univ _, hvC⟩, hne⟩
    rw [hsplit_W f, hsplit_W f0]
    have hXeq : X.filter (fun v => f v ≠ v) = X.filter (fun v => f0 v ≠ v) := by
      ext v; simp only [mem_filter]
      constructor
      · rintro ⟨hxX, hne⟩
        have hnot : ∀ C ∈ Bad, v ∉ compV C := fun C _ hvC =>
          Finset.disjoint_left.mp (hcomp_disj_X C) hvC hxX
        rw [hf_not_Bad v hnot] at hne; exact ⟨hxX, hne⟩
      · rintro ⟨hxX, hne⟩
        have hnot : ∀ C ∈ Bad, v ∉ compV C := fun C _ hvC =>
          Finset.disjoint_left.mp (hcomp_disj_X C) hvC hxX
        rw [hf_not_Bad v hnot]; exact ⟨hxX, hne⟩
    rw [hXeq, Finset.sum_congr rfl fun C _ => hf_W_comp C]
  have hfmax : ∀ g : Fin m → Fin m, (∀ v, g (g v) = v) → (∀ v, g v ≠ v → 0 < mult v (g v)) →
      (univ.filter (fun v => g v ≠ v)).card ≤ (univ.filter (fun v => f v ≠ v)).card := by
    intro g hg1 hg2
    rw [hf_W_eq]
    exact hf0max g hg1 (fun v hv => (hG v (g v)).mpr (hg2 v hv))
  refine ⟨f, hf1, hf2, hfmax, ?_⟩
  -- Unmatched vertices of f are independent!
  let U := univ.filter (fun v => f v = v)
  let W := univ.filter (fun v => f v ≠ v)
  have hU_indep : ∀ u ∈ U, ∀ w ∈ U, mult u w = 0 := by
    intro u hu w hw
    by_cases huw : u = w
    · subst huw; exact hzero u
    · by_contra hpos
      have hmult : 0 < mult u w := Nat.pos_of_ne_zero hpos
      have hfu : f u = u := (mem_filter.mp hu).2
      have hfw : f w = w := (mem_filter.mp hw).2
      let g : Fin m → Fin m := fun v => if v = u then w else if v = w then u else f v
      have hg1 : ∀ v, g (g v) = v := by
        intro v; dsimp only [g]
        by_cases h1 : v = u; · rw [h1]; simp [Ne.symm huw]
        by_cases h2 : v = w; · rw [h2]; simp [Ne.symm huw]
        simp only [h1, h2, ↓reduceIte]
        have hfu' : f v ≠ u := fun h => h1 (by rw [← hfu, ← h, hf1])
        have hfw' : f v ≠ w := fun h => h2 (by rw [← hfw, ← h, hf1])
        simp [hfu', hfw', hf1]
      have hg2 : ∀ v, g v ≠ v → 0 < mult v (g v) := by
        intro v hv; dsimp only [g] at hv ⊢
        by_cases h1 : v = u; · rw [h1]; simpa using hmult
        by_cases h2 : v = w; · rw [h2]; simp only [Ne.symm huw, ↓reduceIte, hsym w u]; exact hmult
        simp only [h1, h2, ↓reduceIte] at hv ⊢
        exact hf2 v hv
      have hfilt : univ.filter (fun v => g v ≠ v) = insert u (insert w W) := by
        ext v; simp only [mem_filter, mem_univ, true_and, mem_insert, W, g]
        constructor
        · intro hv
          by_cases h1 : v = u; · exact Or.inl h1
          by_cases h2 : v = w; · exact Or.inr (Or.inl h2)
          exact Or.inr (Or.inr (by simpa [h1, h2] using hv))
        · rintro (rfl | rfl | hv)
          · simp [Ne.symm huw]
          · simp [Ne.symm huw, huw]
          · by_cases h1 : v = u; · subst h1; exact (hv hfu).elim
            by_cases h2 : v = w; · subst h2; exact (hv hfw).elim
            simpa [h1, h2] using hv
      have hunot : u ∉ insert w W := by simp [huw, W, hfu]
      have hwnot : w ∉ W := by simp [W, hfw]
      have hgc : (univ.filter (fun v => g v ≠ v)).card = W.card + 2 := by
        rw [hfilt, card_insert_of_notMem hunot, card_insert_of_notMem hwnot]
      have hle := hfmax g hg1 hg2
      dsimp only [W] at hgc
      omega
  have hecross_eq : ∑ u ∈ U, ∑ w ∈ W, mult u w = ∑ u ∈ U, ∑ j : Fin m, mult u j := by
    apply Finset.sum_congr rfl; intro u hu
    have hUW : (univ : Finset (Fin m)) = U ∪ W := by
      ext v; simp only [mem_univ, mem_union, mem_filter, true_and, U, W]
      by_cases h : f v = v <;> simp [h]
    have hdUW : Disjoint U W := by
      rw [Finset.disjoint_left]; intro v h1 h2
      exact (mem_filter.mp h2).2 (mem_filter.mp h1).2
    conv_rhs => rw [hUW, Finset.sum_union hdUW]
    have h0 : ∑ w ∈ U, mult u w = 0 := Finset.sum_eq_zero fun w hw => hU_indep u hu w hw
    omega
  -- Rewrite LHS as sum over X and components
  let deg : Fin m → ℕ := fun v => ∑ j : Fin m, mult v j
  have hLHS_eq : (∑ i : Fin m, ∑ j : Fin m, mult i j) + (∑ u ∈ U, ∑ w ∈ W, mult u w) =
      (∑ x ∈ X, deg x) + ∑ C : H.ConnectedComponent,
        ((∑ v ∈ compV C, deg v) + ∑ u ∈ (compV C).filter (fun v => f v = v), deg u) := by
    rw [hecross_eq]
    have h1 : ∑ i : Fin m, deg i = (∑ x ∈ X, deg x) + ∑ C : H.ConnectedComponent, ∑ v ∈ compV C, deg v := by
      rw [hsum_split deg, hsum_biUnion deg]
    have h2 : ∑ u ∈ U, deg u = ∑ C : H.ConnectedComponent, ∑ u ∈ (compV C).filter (fun v => f v = v), deg u := by
      have hU_sub : U ⊆ univ \ X := by
        intro u hu
        refine mem_sdiff.mpr ⟨mem_univ _, fun huX => ?_⟩
        have hnot : ∀ C ∈ Bad, u ∉ compV C := fun C _ huC =>
          Finset.disjoint_left.mp (hcomp_disj_X C) huC huX
        have hfu : f u = u := (mem_filter.mp hu).2
        rw [hf_not_Bad u hnot] at hfu
        exact hX_matched u huX hfu
      have hU_eq : U = (univ : Finset H.ConnectedComponent).biUnion
          (fun C => (compV C).filter (fun v => f v = v)) := by
        ext v; simp only [mem_biUnion, mem_univ, true_and, mem_filter, U]
        constructor
        · intro hv
          have hvs : v ∈ univ \ X := hU_sub (mem_filter.mpr ⟨mem_univ _, hv⟩)
          exact ⟨H.connectedComponentMk ⟨v, hvs⟩, hcomp_mem_mk v hvs, hv⟩
        · rintro ⟨_, _, hv⟩; exact hv
      conv_lhs => rw [hU_eq]
      rw [Finset.sum_biUnion (fun C1 _ C2 _ hne =>
        Disjoint.mono (filter_subset _ _) (filter_subset _ _) (hcomp_disj C1 C2 hne))]
    rw [h1, h2, Finset.sum_add_distrib]
    omega
  -- Per-component bounds on S(C) = (∑ v ∈ compV C, deg v) + (∑ u ∈ compV C ∩ U, deg u)
  let SC : H.ConnectedComponent → ℕ := fun C =>
    (∑ v ∈ compV C, deg v) + ∑ u ∈ (compV C).filter (fun v => f v = v), deg u
  have hsum_deg_C : ∀ C : H.ConnectedComponent, ∑ v ∈ compV C, deg v = twoEC C + cC C := by
    intro C; dsimp only [deg, twoEC, cC]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i hi => hdeg_comp_split C i hi
  have hM_bound : ∀ C ∈ M_odd, SC C + 4 ≤ 4 * (compV C).card + cC C := by
    intro C hCM
    have hx1 : x0 C = 1 := (mem_filter.mp hCM).2
    have hC := htight_C C
    have hodd : Odd (compV C).card := by
      by_contra hno; dsimp only [isOdd] at hC; simp [hno] at hC; omega
    have hu0_zero : u0 C = 0 := by
      dsimp only [isOdd] at hC; simp [hodd] at hC; omega
    have hC_not_Bad : C ∉ Bad := fun hB => by
      have hCU : C ∈ U_odd := (mem_filter.mp hB).1
      have : u0 C = 1 := (mem_filter.mp hCU).2
      omega
    have hU_empty : (compV C).filter (fun v => f v = v) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro v hv
      have ⟨hvC, hfv⟩ := mem_filter.mp hv
      have hnot : ∀ C' ∈ Bad, v ∉ compV C' := fun C' hC' hvC' => by
        have : C = C' := by
          by_contra hneC; exact Finset.disjoint_left.mp (hcomp_disj C C' hneC) hvC hvC'
        exact hC_not_Bad (this ▸ hC')
      rw [hf_not_Bad v hnot] at hfv
      have hpos : 0 < u0 C := Finset.card_pos.mpr ⟨v, mem_filter.mpr ⟨hvC, hfv⟩⟩
      omega
    have hSC_eq : SC C = twoEC C + cC C := by
      dsimp only [SC]; rw [hU_empty, Finset.sum_empty, add_zero, hsum_deg_C C]
    rw [hSC_eq]
    have hd := hC_deg C
    have hc1 := hM_cC_ge1 C hCM
    by_cases h1 : (compV C).card = 1
    · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1
      have h0 : twoEC C = 0 := by simp [twoEC, ha, hzero]
      omega
    · obtain ⟨t, ht⟩ := hodd
      omega
  have hE_bound : ∀ C ∈ E_comp, SC C ≤ 4 * (compV C).card := by
    intro C hCE
    have hnotodd : ¬ Odd (compV C).card := (mem_filter.mp hCE).2
    have hC := htight_C C
    have hu0_zero : u0 C = 0 := by
      dsimp only [isOdd] at hC; simp [hnotodd] at hC; omega
    have hC_not_Bad : C ∉ Bad := fun hB => by
      have hCU : C ∈ U_odd := (mem_filter.mp hB).1
      have : u0 C = 1 := (mem_filter.mp hCU).2
      omega
    have hU_empty : (compV C).filter (fun v => f v = v) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro v hv
      have ⟨hvC, hfv⟩ := mem_filter.mp hv
      have hnot : ∀ C' ∈ Bad, v ∉ compV C' := fun C' hC' hvC' => by
        have : C = C' := by
          by_contra hneC; exact Finset.disjoint_left.mp (hcomp_disj C C' hneC) hvC hvC'
        exact hC_not_Bad (this ▸ hC')
      rw [hf_not_Bad v hnot] at hfv
      have hpos : 0 < u0 C := Finset.card_pos.mpr ⟨v, mem_filter.mpr ⟨hvC, hfv⟩⟩
      omega
    dsimp only [SC]; rw [hU_empty, Finset.sum_empty, add_zero, hsum_deg_C C]
    have := hC_deg C; omega
  have hU_bound : ∀ C ∈ U_odd, SC C ≤ 4 * ((compV C).card - 1) + 2 * cC C := by
    intro C hCU
    have hu1 : u0 C = 1 := (mem_filter.mp hCU).2
    have hC := htight_C C
    have hodd : Odd (compV C).card := by
      by_contra hno; dsimp only [isOdd] at hC; simp [hno] at hC; omega
    have hx0_zero : x0 C = 0 := by
      dsimp only [isOdd] at hC; simp [hodd] at hC; omega
    -- Unique unmatched vertex u_C of f in compV C
    have hU_card1 : ((compV C).filter (fun v => f v = v)).card = 1 := by
      have h1 := hf_W_comp C
      have h2 := hcard_eq_ne (compV C) f
      have h3 := hcard_eq_ne (compV C) f0
      dsimp only [u0] at hu1
      omega
    obtain ⟨u_C, hu_C_eq⟩ := Finset.card_eq_one.mp hU_card1
    have hu_C_mem : u_C ∈ (compV C).filter (fun v => f v = v) := by rw [hu_C_eq]; simp
    have ⟨hu_C_in, hfu_C⟩ := mem_filter.mp hu_C_mem
    have hSC_eq : SC C = twoEC C + cC C + deg u_C := by
      dsimp only [SC]; rw [hu_C_eq, Finset.sum_singleton, hsum_deg_C C]
    rw [hSC_eq]
    have hdeg_u_sp : deg u_C = (∑ j ∈ compV C, mult u_C j) + ∑ j ∈ X, mult u_C j :=
      hdeg_comp_split C u_C hu_C_in
    have hdegX_le : ∑ j ∈ X, mult u_C j ≤ cC C := by
      dsimp only [cC]
      exact Finset.single_le_sum (f := fun i => ∑ j ∈ X, mult i j) (fun _ _ => Nat.zero_le _) hu_C_in
    have hdeg_u_le3 : deg u_C ≤ 3 := hdeg u_C
    have hd := hC_deg C
    have hev : Even (twoEC C) := sym_sum_even mult hzero hsym (compV C)
    by_cases h1 : (compV C).card = 1
    · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1
      have h0 : twoEC C = 0 := by simp [twoEC, ha, hzero]
      have hu_a : u_C = a := by rw [ha, mem_singleton] at hu_C_in; exact hu_C_in
      have h0u : ∑ j ∈ compV C, mult u_C j = 0 := by simp [ha, hu_a, hzero]
      omega
    by_cases h3 : (compV C).card = 3
    · have h2card : ((compV C).erase u_C).card = 2 := by rw [card_erase_of_mem hu_C_in, h3]
      obtain ⟨v1, v2, hv12, h2eq⟩ := Finset.card_eq_two.mp h2card
      have hu_not : u_C ∉ ({v1, v2} : Finset (Fin m)) := by rw [← h2eq]; exact notMem_erase u_C (compV C)
      have huv1 : u_C ≠ v1 := fun h => hu_not (by simp [h])
      have huv2 : u_C ≠ v2 := fun h => hu_not (by simp [h])
      have hC_eq3 : compV C = {u_C, v1, v2} := by rw [← insert_erase hu_C_in, h2eq]
      have hv1C : v1 ∈ compV C := by rw [hC_eq3]; simp
      have hv2C : v2 ∈ compV C := by rw [hC_eq3]; simp
      -- v1 must be matched to v2 by f!
      have hC_not_Bad : C ∉ Bad := fun hB => by
        have := (mem_filter.mp hB).2.1; omega
      have hnot_v1 : ∀ C' ∈ Bad, v1 ∉ compV C' := fun C' hC' hv1C' => by
        have : C = C' := by
          by_contra hneC; exact Finset.disjoint_left.mp (hcomp_disj C C' hneC) hv1C hv1C'
        exact hC_not_Bad (this ▸ hC')
      have hfv1_ne : f v1 ≠ v1 := fun h => by
        have : v1 ∈ (compV C).filter (fun v => f v = v) := mem_filter.mpr ⟨hv1C, h⟩
        rw [hu_C_eq, mem_singleton] at this; exact huv1 this.symm
      have hf0v1_ne : f0 v1 ≠ v1 := by rw [← hf_not_Bad v1 hnot_v1]; exact hfv1_ne
      have hf0v1_notX : f0 v1 ∉ X := fun hmem => by
        have hpos : 0 < x0 C := Finset.card_pos.mpr ⟨v1, mem_filter.mpr ⟨hv1C, hmem⟩⟩
        omega
      have hfv1_inC : f v1 ∈ compV C := by
        rw [hf_not_Bad v1 hnot_v1]; exact hf0_stay C v1 hv1C hf0v1_ne hf0v1_notX
      have hfv1_ne_u : f v1 ≠ u_C := fun h => by
        have := congrArg f h; rw [hf1 v1, hfu_C] at this; exact huv1 this.symm
      have hfv1_eq_v2 : f v1 = v2 := by
        rw [hC_eq3] at hfv1_inC
        simp only [mem_insert, mem_singleton] at hfv1_inC
        rcases hfv1_inC with h | h | h
        · exact (hfv1_ne_u h).elim
        · exact (hfv1_ne h).elim
        · exact h
      have hv1v2_pos : 0 < mult v1 v2 := by rw [← hfv1_eq_v2]; exact hf2 v1 hfv1_ne
      have hv1_not : v1 ∉ ({v2} : Finset (Fin m)) := by simp [hv12]
      have htwoEC3 : twoEC C = 2 * (mult u_C v1 + mult u_C v2 + mult v1 v2) := by
        dsimp only [twoEC]; rw [hC_eq3]
        rw [Finset.sum_insert hu_not, Finset.sum_insert hv1_not, Finset.sum_singleton]
        simp only [Finset.sum_insert hu_not, Finset.sum_insert hv1_not, Finset.sum_singleton,
          hzero, hsym v1 u_C, hsym v2 u_C, hsym v2 v1]
        omega
      have hdeg_u3 : ∑ j ∈ compV C, mult u_C j = mult u_C v1 + mult u_C v2 := by
        rw [hC_eq3, Finset.sum_insert hu_not, Finset.sum_insert hv1_not, Finset.sum_singleton,
          hzero u_C]; omega
      have hno := hnoC3 u_C v1 v2 huv1 hv12 huv2
      omega
    by_cases h5 : (compV C).card = 5
    · by_cases h14 : twoEC C = 14
      · by_cases hc0 : cC C = 0
        · have hCBad : C ∈ Bad := mem_filter.mpr ⟨hCU, h5, h14, hc0⟩
          obtain ⟨u_b, hu_bC, _, _, _, _, hg_fix, hg_other, hu_b_deg⟩ := (hBad_ex C hCBad).choose_spec
          have hu_eq : u_C = u_b := by
            by_contra hne
            have := hg_other u_C hu_C_in hne
            rw [← hf_on_Bad C hCBad u_C hu_C_in] at this
            exact this hfu_C
          rw [hu_eq] at hdeg_u_sp hdegX_le
          have hfin : twoEC C + cC C + deg u_b ≤ 4 * ((compV C).card - 1) + 2 * cC C := by
            clear * - h5 h14 hc0 hdeg_u_sp hdegX_le hu_b_deg
            omega
          rw [hu_eq]
          exact hfin
        · clear * - h5 h14 hc0 hd hdeg_u_le3; omega
      · obtain ⟨t, ht⟩ := hev
        clear * - h5 h14 ht hd hdeg_u_le3; omega
    · obtain ⟨t, ht⟩ := hodd
      clear * - h1 h3 h5 ht hd hdeg_u_le3; omega
  -- Partition univ of ConnectedComponent into M_odd, U_odd, E_comp
  have hpart_comp : (univ : Finset H.ConnectedComponent) = M_odd ∪ U_odd ∪ E_comp := by
    ext C; simp only [mem_univ, mem_union, mem_filter, true_and, true_iff, M_odd, U_odd, E_comp]
    have hC := htight_C C
    by_cases hodd : Odd (compV C).card
    · dsimp only [isOdd] at hC; simp [hodd] at hC
      omega
    · exact Or.inr hodd
  have hd_MU : Disjoint M_odd U_odd := by
    rw [Finset.disjoint_left]; intro C h1 h2
    have hC := htight_C C
    have hx1 := (mem_filter.mp h1).2
    have hu1 := (mem_filter.mp h2).2
    have : isOdd C ≤ 1 := by dsimp only [isOdd]; split_ifs <;> omega
    omega
  have hd_MUE : Disjoint (M_odd ∪ U_odd) E_comp := by
    rw [Finset.disjoint_left]; intro C h1 h2
    have hC := htight_C C
    have hnotodd := (mem_filter.mp h2).2
    dsimp only [isOdd] at hC; simp [hnotodd] at hC
    rcases mem_union.mp h1 with h | h
    · have := (mem_filter.mp h).2; omega
    · have := (mem_filter.mp h).2; omega
  have hsum_comp_part : ∀ (φ : H.ConnectedComponent → ℕ),
      ∑ C : H.ConnectedComponent, φ C =
        (∑ C ∈ M_odd, φ C) + (∑ C ∈ U_odd, φ C) + (∑ C ∈ E_comp, φ C) := by
    intro φ
    conv_lhs => rw [hpart_comp]
    rw [Finset.sum_union hd_MUE, Finset.sum_union hd_MU]
  -- Compute W.card via components
  have hW_card_eq : W.card = X.card + (∑ C ∈ M_odd, (compV C).card) +
      (∑ C ∈ U_odd, ((compV C).card - 1)) + (∑ C ∈ E_comp, (compV C).card) := by
    have h1 : W.card = (X.filter (fun v => f v ≠ v)).card +
        ∑ C : H.ConnectedComponent, ((compV C).filter (fun v => f v ≠ v)).card := by
      dsimp only [W]
      have hsp : (univ.filter (fun v => f v ≠ v)).card =
          (X.filter (fun v => f v ≠ v)).card + ((univ \ X).filter (fun v => f v ≠ v)).card := by
        rw [← card_union_of_disjoint (Disjoint.mono (filter_subset _ _) (filter_subset _ _) disjoint_sdiff_self_right)]
        congr 1; ext v; simp only [mem_union, mem_filter, mem_sdiff, mem_univ, true_and]
        by_cases hvX : v ∈ X <;> simp [hvX]
      rw [hsp]; congr 1
      rw [← Finset.card_biUnion (fun C1 _ C2 _ hne =>
        Disjoint.mono (filter_subset _ _) (filter_subset _ _) (hcomp_disj C1 C2 hne))]
      congr 1; ext v; simp only [mem_biUnion, mem_univ, true_and, mem_filter]
      constructor
      · rintro ⟨hv, hne⟩
        exact ⟨H.connectedComponentMk ⟨v, hv⟩, hcomp_mem_mk v hv, hne⟩
      · rintro ⟨C, hvC, hne⟩
        exact ⟨by rw [hcomp_part]; exact mem_biUnion.mpr ⟨C, mem_univ _, hvC⟩, hne⟩
    have hX_W : (X.filter (fun v => f v ≠ v)).card = X.card := by
      rw [Finset.filter_true_of_mem]
      intro x hxX
      have hnot : ∀ C ∈ Bad, x ∉ compV C := fun C _ hxC =>
        Finset.disjoint_left.mp (hcomp_disj_X C) hxC hxX
      rw [hf_not_Bad x hnot]; exact hX_matched x hxX
    have hW_M : ∀ C ∈ M_odd, ((compV C).filter (fun v => f v ≠ v)).card = (compV C).card := by
      intro C hCM
      rw [hf_W_comp C]
      have hx1 : x0 C = 1 := (mem_filter.mp hCM).2
      have hC := htight_C C
      have hu0z : u0 C = 0 := by
        have : isOdd C ≤ 1 := by dsimp only [isOdd]; split_ifs <;> omega
        omega
      have hsp := hcard_eq_ne (compV C) f0
      dsimp only [u0] at hu0z; omega
    have hW_E : ∀ C ∈ E_comp, ((compV C).filter (fun v => f v ≠ v)).card = (compV C).card := by
      intro C hCE
      rw [hf_W_comp C]
      have hnotodd := (mem_filter.mp hCE).2
      have hC := htight_C C
      have hu0z : u0 C = 0 := by dsimp only [isOdd] at hC; simp [hnotodd] at hC; omega
      have hsp := hcard_eq_ne (compV C) f0
      dsimp only [u0] at hu0z; omega
    have hW_U : ∀ C ∈ U_odd, ((compV C).filter (fun v => f v ≠ v)).card = (compV C).card - 1 := by
      intro C hCU
      rw [hf_W_comp C]
      have hu1 : u0 C = 1 := (mem_filter.mp hCU).2
      have hsp := hcard_eq_ne (compV C) f0
      dsimp only [u0] at hu1; omega
    rw [h1, hX_W, hsum_comp_part]
    rw [Finset.sum_congr rfl hW_M, Finset.sum_congr rfl hW_U, Finset.sum_congr rfl hW_E]
    omega
  -- Sum the per-component bounds
  have hsum_M : (∑ C ∈ M_odd, SC C) + 4 * M_odd.card ≤
      4 * (∑ C ∈ M_odd, (compV C).card) + ∑ C ∈ M_odd, cC C := by
    rw [show 4 * M_odd.card = ∑ _C ∈ M_odd, 4 by simp [mul_comm], ← Finset.sum_add_distrib,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun C hC => hM_bound C hC
  have hsum_E : ∑ C ∈ E_comp, SC C ≤ 4 * ∑ C ∈ E_comp, (compV C).card := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun C hC => hE_bound C hC
  have hsum_U : ∑ C ∈ U_odd, SC C ≤
      4 * (∑ C ∈ U_odd, ((compV C).card - 1)) + 2 * ∑ C ∈ U_odd, cC C := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun C hC => hU_bound C hC
  have hX_sum_eq : ∑ x ∈ X, deg x = twoEX + ∑ C : H.ConnectedComponent, cC C := by
    dsimp only [deg, twoEX]
    have h1 : ∀ x ∈ X, ∑ j : Fin m, mult x j = (∑ j ∈ X, mult x j) + ∑ j ∈ univ \ X, mult x j :=
      fun x _ => hsum_split (mult x)
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_comm, hsum_biUnion]
    apply Finset.sum_congr rfl; intro C _
    apply Finset.sum_congr rfl; intro j _
    apply Finset.sum_congr rfl; intro i _
    exact hsym i j
  rw [hLHS_eq, hX_sum_eq, hsum_comp_part SC, hsum_comp_part cC, hW_card_eq]
  rw [hsum_comp_part cC] at hX_deg
  clear * - hsum_M hsum_E hsum_U hX_deg hX_le_M_cC hM_card
  omega

private lemma dual_matching_8_2_1 {m : ℕ} (mult : Fin m → Fin m → ℕ)
    (hzero : ∀ i, mult i i = 0)
    (hsym : ∀ i j, mult i j = mult j i)
    (hdeg : ∀ i, ∑ j : Fin m, mult i j ≤ 3)
    (hnoC3 : ∀ i j k : Fin m, i ≠ j → j ≠ k → i ≠ k → mult i j + mult j k + mult i k ≤ 3) :
    ∃ f : Fin m → Fin m,
      (∀ v, f (f v) = v) ∧
      (∀ v, f v ≠ v → 0 < mult v (f v)) ∧
      (∀ g : Fin m → Fin m, (∀ v, g (g v) = v) → (∀ v, g v ≠ v → 0 < mult v (g v)) →
        (univ.filter (fun v => g v ≠ v)).card ≤ (univ.filter (fun v => f v ≠ v)).card) ∧
      (∑ i : Fin m, ∑ j : Fin m, mult i j) +
        (∑ u ∈ univ.filter (fun v => f v = v),
          ∑ w ∈ univ.filter (fun v => f v ≠ v), mult u w) ≤
        4 * (univ.filter (fun v => f v ≠ v)).card :=
  dual_matching_8_2_1_aux
    { Adj := fun i j => 0 < mult i j
      symm := ⟨fun i j h => by simpa [hsym i j] using h⟩
      loopless := ⟨fun i h => by rw [hzero i] at h; omega⟩ }
    mult (fun _ _ => Iff.rfl) hzero hsym hdeg hnoC3

private lemma folkman_free_set_exists {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (G' : SimpleGraph (Fin n))
    (hG'_le : G' ≤ G)
    (hG'_tf : G'.CliqueFree 3)
    (hG'_hit : ∀ a b c : Fin n, a ∉ S → b ∉ S → c ∉ S →
      G.Adj a b → G.Adj a c → G.Adj b c →
      G'.Adj a b ∨ G'.Adj a c ∨ G'.Adj b c) :
    ∃ I : Finset (Fin n),
      Disjoint I S ∧
      I.card = Erdos151.H (n - S.card) ∧
      G.IsCliqueTransversal Iᶜ := by
  have hcard : Fintype.card ↥(univ \ S) = n - S.card := by
    rw [Fintype.card_coe, card_sdiff_of_subset (subset_univ S), Finset.card_univ, Fintype.card_fin]
  let e : ↥(univ \ S) ≃ Fin (n - S.card) := Fintype.equivFinOfCardEq hcard
  let Gstar : SimpleGraph (Fin (n - S.card)) :=
    { Adj := fun x y =>
        (G.Adj (e.symm x).val (e.symm y).val ∧
          ¬ ∃ w : Fin n, G.Adj (e.symm x).val w ∧ G.Adj (e.symm y).val w) ∨
        G'.Adj (e.symm x).val (e.symm y).val
      symm := ⟨fun x y h => by
        rcases h with ⟨hadj, hno⟩ | h'
        · exact Or.inl ⟨hadj.symm, fun ⟨w, hw1, hw2⟩ => hno ⟨w, hw2, hw1⟩⟩
        · exact Or.inr h'.symm⟩
      loopless := ⟨fun x h => by
        rcases h with ⟨hadj, _⟩ | h'
        · exact G.loopless.irrefl _ hadj
        · exact G'.loopless.irrefl _ h'⟩ }
  have hGstar_tf : Gstar.CliqueFree 3 := by
    intro t ht
    obtain ⟨hclique, htcard⟩ := ht
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp htcard
    have h1 : Gstar.Adj x y := hclique (by simp) (by simp) hxy
    have h2 : Gstar.Adj x z := hclique (by simp) (by simp) hxz
    have h3 : Gstar.Adj y z := hclique (by simp) (by simp) hyz
    have hG1 : G.Adj (e.symm x).val (e.symm y).val := by
      rcases h1 with ⟨h, _⟩ | h; exact h; exact hG'_le h
    have hG2 : G.Adj (e.symm x).val (e.symm z).val := by
      rcases h2 with ⟨h, _⟩ | h; exact h; exact hG'_le h
    have hG3 : G.Adj (e.symm y).val (e.symm z).val := by
      rcases h3 with ⟨h, _⟩ | h; exact h; exact hG'_le h
    have hG'1 : G'.Adj (e.symm x).val (e.symm y).val := by
      rcases h1 with ⟨_, hno⟩ | h
      · exact (hno ⟨(e.symm z).val, hG2, hG3⟩).elim
      · exact h
    have hG'2 : G'.Adj (e.symm x).val (e.symm z).val := by
      rcases h2 with ⟨_, hno⟩ | h
      · exact (hno ⟨(e.symm y).val, hG1, hG3.symm⟩).elim
      · exact h
    have hG'3 : G'.Adj (e.symm y).val (e.symm z).val := by
      rcases h3 with ⟨_, hno⟩ | h
      · exact (hno ⟨(e.symm x).val, hG1.symm, hG2.symm⟩).elim
      · exact h
    exact hG'_tf {(e.symm x).val, (e.symm y).val, (e.symm z).val}
      (is3Clique_triple_iff.mpr ⟨hG'1, hG'2, hG'3⟩)
  have ⟨Istar, hIstar_indep, hIstar_card⟩ :=
    (Nat.sSup_mem ⟨0, fun _ _ => ⟨∅, by simp, rfl⟩⟩
      ⟨_, fun _ h => let ⟨s, hs⟩ := h Gstar hGstar_tf; hs.2 ▸ s.card_le_univ⟩ :
      Erdos151.H (n - S.card) ∈ _) Gstar hGstar_tf
  let φ : Fin (n - S.card) → Fin n := fun x => (e.symm x).val
  have hφ_inj : Function.Injective φ := Subtype.val_injective.comp e.symm.injective
  let I : Finset (Fin n) := Istar.image φ
  have hI_disj : Disjoint I S := by
    rw [Finset.disjoint_left]
    intro v hvI hvS
    obtain ⟨x, _, rfl⟩ := mem_image.mp hvI
    exact (mem_sdiff.mp (e.symm x).property).2 hvS
  have hI_card : I.card = Erdos151.H (n - S.card) := by
    rw [Finset.card_image_of_injective _ hφ_inj, hIstar_card]; rfl
  refine ⟨I, hI_disj, hI_card, ?_⟩
  intro t ⟨⟨hclique, hmax⟩, htcard⟩
  simp only [mem_compl]
  by_contra! htI_neg
  have htI : t ⊆ I := fun v hv => htI_neg v hv
  by_cases h2 : t.card = 2
  · obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp h2
    have huI : u ∈ I := htI (by simp)
    have hvI : v ∈ I := htI (by simp)
    obtain ⟨x, hx, rfl⟩ := mem_image.mp huI
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hvI
    have hxy : x ≠ y := fun h => huv (congrArg φ h)
    have hadj : G.Adj (φ x) (φ y) := hclique (by simp) (by simp) huv
    have hno : ¬ ∃ w : Fin n, G.Adj (φ x) w ∧ G.Adj (φ y) w := by
      rintro ⟨w, hwx, hwy⟩
      have hwx_ne : w ≠ φ x := hwx.ne.symm
      have hwy_ne : w ≠ φ y := hwy.ne.symm
      let s3 : Finset (Fin n) := insert w {φ x, φ y}
      have hcl : G.IsClique (s3 : Set (Fin n)) := by
        intro a ha b hb hab
        simp only [s3, mem_coe, mem_insert, mem_singleton] at ha hb
        rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
        · exact (hab rfl).elim
        · exact hwx.symm
        · exact hwy.symm
        · exact hwx
        · exact (hab rfl).elim
        · exact hadj
        · exact hwy
        · exact hadj.symm
        · exact (hab rfl).elim
      have hle := hmax hcl (subset_insert w {φ x, φ y})
      have hwmem : w ∈ ({φ x, φ y} : Finset (Fin n)) := hle (mem_insert_self w _)
      simp only [mem_insert, mem_singleton] at hwmem
      rcases hwmem with rfl | rfl
      · exact hwx_ne rfl
      · exact hwy_ne rfl
    exact hIstar_indep hx hy hxy (Or.inl ⟨hadj, hno⟩)
  · have h3 : 3 ≤ t.card := by omega
    obtain ⟨s, hs_sub, hs_card⟩ := Finset.exists_subset_card_eq h3
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hs_card
    have haI : a ∈ I := htI (hs_sub (by simp))
    have hbI : b ∈ I := htI (hs_sub (by simp))
    have hcI : c ∈ I := htI (hs_sub (by simp))
    obtain ⟨x, hx, rfl⟩ := mem_image.mp haI
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hbI
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hcI
    have hxy : x ≠ y := fun h => hab (congrArg φ h)
    have hxz : x ≠ z := fun h => hac (congrArg φ h)
    have hyz : y ≠ z := fun h => hbc (congrArg φ h)
    have hxS : φ x ∉ S := (mem_sdiff.mp (e.symm x).property).2
    have hyS : φ y ∉ S := (mem_sdiff.mp (e.symm y).property).2
    have hzS : φ z ∉ S := (mem_sdiff.mp (e.symm z).property).2
    have hGab : G.Adj (φ x) (φ y) := hclique (hs_sub (by simp)) (hs_sub (by simp)) hab
    have hGac : G.Adj (φ x) (φ z) := hclique (hs_sub (by simp)) (hs_sub (by simp)) hac
    have hGbc : G.Adj (φ y) (φ z) := hclique (hs_sub (by simp)) (hs_sub (by simp)) hbc
    rcases hG'_hit (φ x) (φ y) (φ z) hxS hyS hzS hGab hGac hGbc with h' | h' | h'
    · exact hIstar_indep hx hy hxy (Or.inr h')
    · exact hIstar_indep hx hz hxz (Or.inr h')
    · exact hIstar_indep hy hz hyz (Or.inr h')

private lemma folkman_transversal_bound {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (G' : SimpleGraph (Fin n))
    (hG'_le : G' ≤ G)
    (hG'_tf : G'.CliqueFree 3)
    (hG'_hit : ∀ a b c : Fin n, a ∉ S → b ∉ S → c ∉ S →
      G.Adj a b → G.Adj a c → G.Adj b c →
      G'.Adj a b ∨ G'.Adj a c ∨ G'.Adj b c) :
    G.cliqueTransversalNumber ≤ n - Erdos151.H (n - S.card) := by
  obtain ⟨I, _, hI_card, hI_hit⟩ := folkman_free_set_exists G S G' hG'_le hG'_tf hG'_hit
  refine Nat.sInf_le ⟨Iᶜ, hI_hit, ?_⟩
  simp [I.card_compl, hI_card]

private lemma transversal_of_free {n : ℕ} {G : SimpleGraph (Fin n)}
    (S : Finset (Fin n))
    (hTri : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c))
    (hLone : ∀ a ∈ S, ∀ b ∈ S, G.Adj a b → ∃ z, G.Adj z a ∧ G.Adj z b) :
    cliqueTransversalNumber G ≤ n - S.card := by
  have htrans : G.IsCliqueTransversal Sᶜ := by
    intro K ⟨hMax, hCard⟩
    by_contra hnone
    push Not at hnone
    have hKS : K ⊆ S := fun v hv => by
      have := hnone v hv
      simpa using this
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (by omega : 1 < K.card)
    have hG_ab : G.Adj a b := hMax.prop ha hb hab
    by_cases hK2 : K.card = 2
    · obtain ⟨z, hza, hzb⟩ := hLone a (hKS ha) b (hKS hb) hG_ab
      have hKeq : K = {a, b} := by
        symm
        apply Finset.eq_of_subset_of_card_le
        · intro x hx
          simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        · rw [hK2, card_pair hab]
      have hzK : z ∉ K := by
        rw [hKeq]
        simp only [mem_insert, mem_singleton, not_or]
        exact ⟨hza.ne, hzb.ne⟩
      have hcl : G.IsClique ((insert z K : Finset (Fin n)) : Set (Fin n)) := by
        rw [hKeq]
        intro x hx y hy hxy
        simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
        · exact absurd rfl hxy
        · exact hza
        · exact hzb
        · exact hza.symm
        · exact absurd rfl hxy
        · exact hG_ab
        · exact hzb.symm
        · exact hG_ab.symm
        · exact absurd rfl hxy
      have hle := hMax.le_of_ge hcl (subset_insert z K)
      exact hzK (hle (mem_insert_self z K))
    · have hK3 : 3 ≤ K.card := by omega
      have hpos : 0 < ((K.erase a).erase b).card := by
        rw [card_erase_of_mem (mem_erase.mpr ⟨hab.symm, hb⟩), card_erase_of_mem ha]
        omega
      obtain ⟨c, hc⟩ := card_pos.mp hpos
      have hcb : c ≠ b := (mem_erase.mp hc).1
      have hca : c ≠ a := (mem_erase.mp (mem_erase.mp hc).2).1
      have hcK : c ∈ K := (mem_erase.mp (mem_erase.mp hc).2).2
      exact hTri a (hKS ha) b (hKS hb) c (hKS hcK)
        ⟨hG_ab, hMax.prop ha hcK hca.symm, hMax.prop hb hcK hcb.symm⟩
  refine Nat.sInf_le ⟨Sᶜ, htrans, ?_⟩
  simp [card_compl, Fintype.card_fin]

private lemma lone_cover_of_no_k4free {n m0 h : ℕ} {G : SimpleGraph (Fin n)}
    (h4 : G.CliqueFree 4)
    (hdeg : ∀ v, (univ.filter (G.Adj v)).card < h)
    (hfail : ¬ cliqueTransversalNumber G ≤ n - h)
    (hno : ∀ {m : ℕ}, m0 ≤ m → ∀ (G' : SimpleGraph (Fin m)),
      G'.CliqueFree 4 → (∀ v, (univ.filter (G'.Adj v)).card ≤ h - 1) →
      ∃ I : Finset (Fin m), I.card = h ∧
        ∀ a ∈ I, ∀ b ∈ I, ∀ c ∈ I, ¬ (G'.Adj a b ∧ G'.Adj a c ∧ G'.Adj b c))
    (C : Finset (Fin n))
    (hC : ∀ u v, G.Adj u v → (¬ ∃ z, G.Adj z u ∧ G.Adj z v) → u ∈ C ∨ v ∈ C) :
    n - (m0 - 1) ≤ C.card := by
  by_contra hlt
  push Not at hlt
  let W : Finset (Fin n) := univ \ C
  have hWcard : W.card = n - C.card := by
    rw [card_sdiff_of_subset (subset_univ C), card_univ, Fintype.card_fin]
  have hWm : m0 ≤ W.card := by omega
  let e : {x : Fin n // x ∈ W} ≃ Fin W.card := W.equivFin
  let emb : Fin W.card ↪ Fin n :=
    ⟨fun i => (e.symm i).val, fun i j hij => e.symm.injective (Subtype.ext hij)⟩
  let G' : SimpleGraph (Fin W.card) :=
    { Adj := fun i j => G.Adj (emb i) (emb j)
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun i h => G.loopless.irrefl (emb i) h⟩ }
  obtain ⟨I, hIcard, hItri⟩ := hno hWm G'
    (fun T hT => by
      apply h4 (T.map emb)
      refine ⟨?_, by rw [card_map, hT.2]⟩
      intro x hx y hy hxy
      simp only [coe_map, Set.mem_image, Finset.mem_coe] at hx hy
      obtain ⟨i, hi, rfl⟩ := hx
      obtain ⟨j, hj, rfl⟩ := hy
      exact hT.1 hi hj (fun h => hxy (congrArg emb h)))
    (fun i => by
      have hle : (univ.filter (G'.Adj i)).card ≤ (univ.filter (G.Adj (emb i))).card :=
        Finset.card_le_card_of_injOn (fun j => emb j)
          (fun j hj => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2⟩)
          (fun j1 _ j2 _ hEq => emb.injective hEq)
      have := hdeg (emb i); omega)
  have htr := transversal_of_free (G := G) (I.map emb)
    (fun a ha b hb c hc ⟨hab, hac, hbc⟩ => by
      obtain ⟨i, hi, rfl⟩ := mem_map.mp ha
      obtain ⟨j, hj, rfl⟩ := mem_map.mp hb
      obtain ⟨k, hk, rfl⟩ := mem_map.mp hc
      exact hItri i hi j hj k hk ⟨hab, hac, hbc⟩)
    (fun a ha b hb hab => by
      by_contra hnolone
      obtain ⟨i, _, rfl⟩ := mem_map.mp ha
      obtain ⟨j, _, rfl⟩ := mem_map.mp hb
      rcases hC (emb i) (emb j) hab hnolone with hiC | hjC
      · exact (mem_sdiff.mp (e.symm i).property).2 hiC
      · exact (mem_sdiff.mp (e.symm j).property).2 hjC)
  rw [card_map, hIcard] at htr
  exact hfail htr

/-- Residual case 1: lone-edge K_4-free graphs at H(n) = 15 with n <= 75,
tau(G_lone) >= n - 75, general Folkman-Transversal bound, and 8*nu >= 2*e + e_cross engine. -/
def H1 : Prop :=
  ∀ (n : ℕ), Erdos151.H n = 15 → n ≤ 75 → ∀ (G : SimpleGraph (Fin n)),
    G.CliqueFree 4 →
    (∀ v, (univ.filter (G.Adj v)).card < 15) →
    (∃ x y, G.Adj x y ∧ 3 ≤ (univ.filter fun z => G.Adj x z ∧ G.Adj y z).card) →
    (∃ u v, G.Adj u v ∧ ¬ ∃ z, G.Adj z u ∧ G.Adj z v) →
    (∀ x y, G.Adj x y → ∀ S : Finset (Fin n),
      (∀ u ∈ S, (G.Adj x u ∧ ¬ ∃ w, G.Adj w x ∧ G.Adj w u) ∨
                (G.Adj y u ∧ ¬ ∃ w, G.Adj w y ∧ G.Adj w u)) →
      (∀ a ∈ S, ∀ b ∈ S, G.Adj a b → ∃ w, G.Adj w a ∧ G.Adj w b) →
      S.card + (univ.filter fun z => G.Adj x z ∧ G.Adj y z).card < 15) →
    (∀ S : Finset (Fin n), Erdos151.H (n - S.card) = 15 →
      ¬ ∃ R : SimpleGraph (Fin n), R ≤ G ∧ R.CliqueFree 3 ∧
        ∀ a b c, a ∉ S → b ∉ S → c ∉ S →
          G.Adj a b → G.Adj a c → G.Adj b c → R.Adj a b ∨ R.Adj a c ∨ R.Adj b c) →
    (∀ C : Finset (Fin n),
      (∀ u v, G.Adj u v → (¬ ∃ z, G.Adj z u ∧ G.Adj z v) → u ∈ C ∨ v ∈ C) →
      n - 75 ≤ C.card ∧
      ∀ m0 t0, 3 ≤ m0 → m0 ≤ n - C.card → (∀ t, 20 * m0 ≤ 27 * 14 + 6 * t → t0 ≤ t) →
        t0 * (n - C.card).choose 3 ≤
          m0.choose 3 * ((G.cliqueFinset 3).filter fun T => Disjoint T C).card) →
    (∀ (m : ℕ) (mult : Fin m → Fin m → ℕ),
      (∀ i, mult i i = 0) →
      (∀ i j, mult i j = mult j i) →
      (∀ i, ∑ j : Fin m, mult i j ≤ 3) →
      (∀ i j k : Fin m, i ≠ j → j ≠ k → i ≠ k → mult i j + mult j k + mult i k ≤ 3) →
      ∃ f : Fin m → Fin m,
        (∀ v, f (f v) = v) ∧
        (∀ v, f v ≠ v → 0 < mult v (f v)) ∧
        (∀ g : Fin m → Fin m, (∀ v, g (g v) = v) → (∀ v, g v ≠ v → 0 < mult v (g v)) →
          (univ.filter (fun v => g v ≠ v)).card ≤ (univ.filter (fun v => f v ≠ v)).card) ∧
        (∑ i : Fin m, ∑ j : Fin m, mult i j) +
          (∑ u ∈ univ.filter (fun v => f v = v),
            ∑ w ∈ univ.filter (fun v => f v ≠ v), mult u w) ≤
          4 * (univ.filter (fun v => f v ≠ v)).card) →
    cliqueTransversalNumber G ≤ n - 15

/-- Residual case 2: lone-edge K_4-free graphs at H(n) = 15 with 76 <= n,
tau(G_lone) >= n - 75, general Folkman-Transversal bound, and 8*nu >= 2*e + e_cross engine. -/
def H2 : Prop :=
  ∀ (n : ℕ), Erdos151.H n = 15 → 76 ≤ n → ∀ (G : SimpleGraph (Fin n)),
    G.CliqueFree 4 →
    (∀ v, (univ.filter (G.Adj v)).card < 15) →
    (∃ x y, G.Adj x y ∧ 3 ≤ (univ.filter fun z => G.Adj x z ∧ G.Adj y z).card) →
    (∃ u v, G.Adj u v ∧ ¬ ∃ z, G.Adj z u ∧ G.Adj z v) →
    (∀ x y, G.Adj x y → ∀ S : Finset (Fin n),
      (∀ u ∈ S, (G.Adj x u ∧ ¬ ∃ w, G.Adj w x ∧ G.Adj w u) ∨
                (G.Adj y u ∧ ¬ ∃ w, G.Adj w y ∧ G.Adj w u)) →
      (∀ a ∈ S, ∀ b ∈ S, G.Adj a b → ∃ w, G.Adj w a ∧ G.Adj w b) →
      S.card + (univ.filter fun z => G.Adj x z ∧ G.Adj y z).card < 15) →
    (∀ S : Finset (Fin n), Erdos151.H (n - S.card) = 15 →
      ¬ ∃ R : SimpleGraph (Fin n), R ≤ G ∧ R.CliqueFree 3 ∧
        ∀ a b c, a ∉ S → b ∉ S → c ∉ S →
          G.Adj a b → G.Adj a c → G.Adj b c → R.Adj a b ∨ R.Adj a c ∨ R.Adj b c) →
    (∀ C : Finset (Fin n),
      (∀ u v, G.Adj u v → (¬ ∃ z, G.Adj z u ∧ G.Adj z v) → u ∈ C ∨ v ∈ C) →
      n - 75 ≤ C.card ∧
      ∀ m0 t0, 3 ≤ m0 → m0 ≤ n - C.card → (∀ t, 20 * m0 ≤ 27 * 14 + 6 * t → t0 ≤ t) →
        t0 * (n - C.card).choose 3 ≤
          m0.choose 3 * ((G.cliqueFinset 3).filter fun T => Disjoint T C).card) →
    (∀ (m : ℕ) (mult : Fin m → Fin m → ℕ),
      (∀ i, mult i i = 0) →
      (∀ i j, mult i j = mult j i) →
      (∀ i, ∑ j : Fin m, mult i j ≤ 3) →
      (∀ i j k : Fin m, i ≠ j → j ≠ k → i ≠ k → mult i j + mult j k + mult i k ≤ 3) →
      ∃ f : Fin m → Fin m,
        (∀ v, f (f v) = v) ∧
        (∀ v, f v ≠ v → 0 < mult v (f v)) ∧
        (∀ g : Fin m → Fin m, (∀ v, g (g v) = v) → (∀ v, g v ≠ v → 0 < mult v (g v)) →
          (univ.filter (fun v => g v ≠ v)).card ≤ (univ.filter (fun v => f v ≠ v)).card) ∧
        (∑ i : Fin m, ∑ j : Fin m, mult i j) +
          (∑ u ∈ univ.filter (fun v => f v = v),
            ∑ w ∈ univ.filter (fun v => f v ≠ v), mult u w) ≤
          4 * (univ.filter (fun v => f v ≠ v)).card) →
    cliqueTransversalNumber G ≤ n - 15

theorem main :
    H1 → H2 → OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hH15 G h4 hdeg hcod hHasLone hbip _hfolk _htau2 hCbound
  by_contra hfail
  have hfolk_gen : ∀ S : Finset (Fin n), Erdos151.H (n - S.card) = 15 →
      ¬ ∃ R : SimpleGraph (Fin n), R ≤ G ∧ R.CliqueFree 3 ∧
        ∀ a b c, a ∉ S → b ∉ S → c ∉ S →
          G.Adj a b → G.Adj a c → G.Adj b c → R.Adj a b ∨ R.Adj a c ∨ R.Adj b c := by
    intro S hHS ⟨R, hRle, hRtf, hRhit⟩
    have htr := folkman_transversal_bound G S R hRle hRtf hRhit
    rw [hHS] at htr
    exact hfail htr
  have hCnew : ∀ C : Finset (Fin n),
      (∀ u v, G.Adj u v → (¬ ∃ z, G.Adj z u ∧ G.Adj z v) → u ∈ C ∨ v ∈ C) →
      n - 75 ≤ C.card ∧
      ∀ m0 t0, 3 ≤ m0 → m0 ≤ n - C.card → (∀ t, 20 * m0 ≤ 27 * 14 + 6 * t → t0 ≤ t) →
        t0 * (n - C.card).choose 3 ≤
          m0.choose 3 * ((G.cliqueFinset 3).filter fun T => Disjoint T C).card := by
    intro C hC
    refine ⟨?_, (hCbound C hC).2⟩
    exact lone_cover_of_no_k4free (m0 := 76) (h := 15) h4 hdeg hfail
      (fun hm G' h4' hd' => no_k4free_k14_ge76 hm G' h4' hd') C hC
  have hdual : ∀ (m : ℕ) (mult : Fin m → Fin m → ℕ),
      (∀ i, mult i i = 0) →
      (∀ i j, mult i j = mult j i) →
      (∀ i, ∑ j : Fin m, mult i j ≤ 3) →
      (∀ i j k : Fin m, i ≠ j → j ≠ k → i ≠ k → mult i j + mult j k + mult i k ≤ 3) →
      ∃ f : Fin m → Fin m,
        (∀ v, f (f v) = v) ∧
        (∀ v, f v ≠ v → 0 < mult v (f v)) ∧
        (∀ g : Fin m → Fin m, (∀ v, g (g v) = v) → (∀ v, g v ≠ v → 0 < mult v (g v)) →
          (univ.filter (fun v => g v ≠ v)).card ≤ (univ.filter (fun v => f v ≠ v)).card) ∧
        (∑ i : Fin m, ∑ j : Fin m, mult i j) +
          (∑ u ∈ univ.filter (fun v => f v = v),
            ∑ w ∈ univ.filter (fun v => f v ≠ v), mult u w) ≤
          4 * (univ.filter (fun v => f v ≠ v)).card :=
    fun _ mult h0 hs hd hc => dual_matching_8_2_1 mult h0 hs hd hc
  by_cases hn75 : n ≤ 75
  · exact hfail (h1 n hH15 hn75 G h4 hdeg hcod hHasLone hbip hfolk_gen hCnew hdual)
  · exact hfail (h2 n hH15 (by omega) G h4 hdeg hcod hHasLone hbip hfolk_gen hCnew hdual)

end OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1
