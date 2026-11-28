import OMAStatements.S_mo_278548

open OMA.S_mo_278548

private lemma exists_pow_two_bound (r : ℕ) (hr : 0 < r) :
    ∃ m : ℕ, 2 ^ m ≤ r ∧ r < 2 ^ (m + 1) := by
  induction r with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => exact ⟨0, by omega, by omega⟩
    | succ k =>
      obtain ⟨m, hm1, hm2⟩ := ih (by omega)
      by_cases h : k + 2 < 2 ^ (m + 1)
      · exact ⟨m, by omega, h⟩
      · refine ⟨m + 1, by omega, ?_⟩
        rw [Nat.pow_succ]
        omega

private lemma card_ball_le {r : ℕ} (u : Grid r) (R : ℕ) :
    (Finset.univ.filter fun v : Grid r => gridDistance v u ≤ R).card ≤
      (2 * R + 1) * (2 * R + 1) := by
  have hle :
      (Finset.univ.filter fun v : Grid r => gridDistance v u ≤ R).card ≤
        (Finset.range (2 * R + 1) ×ˢ Finset.range (2 * R + 1)).card := by
    refine Finset.card_le_card_of_injOn
      (fun v => (v.1.val - (u.1.val - R), v.2.val - (u.2.val - R))) ?_ ?_
    · intro v hv
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_product, Finset.mem_range] at hv ⊢
      unfold gridDistance at hv
      rw [Nat.dist_eq_max_sub_min, Nat.dist_eq_max_sub_min] at hv
      omega
    · intro v₁ hv₁ v₂ hv₂ heq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hv₁ hv₂
      unfold gridDistance at hv₁ hv₂
      rw [Nat.dist_eq_max_sub_min, Nat.dist_eq_max_sub_min] at hv₁ hv₂
      have h1 : v₁.1.val - (u.1.val - R) = v₂.1.val - (u.1.val - R) := congrArg Prod.fst heq
      have h2 : v₁.2.val - (u.2.val - R) = v₂.2.val - (u.2.val - R) := congrArg Prod.snd heq
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  simpa [Finset.card_product, Finset.card_range] using hle

private lemma card_filter_product_ge {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Finset α) (t : Finset β) (P : α → β → Prop) [DecidableRel P] (c : ℕ)
    (hc : ∀ a ∈ s, c ≤ (t.filter (P a)).card) :
    s.card * c ≤ ((s ×ˢ t).filter fun p => P p.1 p.2).card := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hih : s.card * c ≤ ((s ×ˢ t).filter fun p => P p.1 p.2).card :=
      ih fun x hx => hc x (Finset.mem_insert_of_mem hx)
    have ha_c : c ≤ (t.filter (P a)).card := hc a (Finset.mem_insert_self a s)
    let leftSet := ({a} ×ˢ t).filter fun p => P p.1 p.2
    let rightSet := (s ×ˢ t).filter fun p => P p.1 p.2
    have hdisj : Disjoint leftSet rightSet := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [leftSet, rightSet, Finset.mem_filter, Finset.mem_product,
        Finset.mem_singleton] at hp1 hp2
      exact ha (hp1.1.1 ▸ hp2.1.1)
    have hsub : leftSet ∪ rightSet ⊆ ((insert a s) ×ˢ t).filter fun p => P p.1 p.2 := by
      intro p hp
      simp only [leftSet, rightSet, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
        Finset.mem_singleton, Finset.mem_insert] at hp ⊢
      rcases hp with ⟨⟨rfl, ht⟩, hP⟩ | ⟨⟨hs, ht⟩, hP⟩
      · exact ⟨⟨Or.inl rfl, ht⟩, hP⟩
      · exact ⟨⟨Or.inr hs, ht⟩, hP⟩
    have hleft : (t.filter (P a)).card ≤ leftSet.card := by
      refine Finset.card_le_card_of_injOn (fun b => (a, b)) ?_ ?_
      · intro b hb
        simp only [leftSet, Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
          Finset.mem_singleton, true_and] at hb ⊢
        exact ⟨hb.1, hb.2⟩
      · intro b₁ _ b₂ _ heq
        exact congrArg Prod.snd heq
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj] at hcard
    dsimp only [rightSet] at hcard
    rw [Finset.card_insert_of_notMem ha, Nat.succ_mul]
    omega

private lemma card_filter_product_le {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Finset α) (t : Finset β) (P : α → β → Prop) [DecidableRel P] (C : ℕ)
    (hC : ∀ b ∈ t, (s.filter fun a => P a b).card ≤ C) :
    ((s ×ˢ t).filter fun p => P p.1 p.2).card ≤ t.card * C := by
  induction t using Finset.induction_on with
  | empty => simp
  | @insert b t hb ih =>
    have hih : ((s ×ˢ t).filter fun p => P p.1 p.2).card ≤ t.card * C :=
      ih fun y hy => hC y (Finset.mem_insert_of_mem hy)
    have hb_C : (s.filter fun a => P a b).card ≤ C := hC b (Finset.mem_insert_self b t)
    let leftSet := (s ×ˢ {b}).filter fun p => P p.1 p.2
    let rightSet := (s ×ˢ t).filter fun p => P p.1 p.2
    have hsub : ((s ×ˢ insert b t).filter fun p => P p.1 p.2) ⊆ leftSet ∪ rightSet := by
      intro p hp
      simp only [leftSet, rightSet, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
        Finset.mem_singleton, Finset.mem_insert] at hp ⊢
      rcases hp.1.2 with rfl | ht
      · exact Or.inl ⟨⟨hp.1.1, rfl⟩, hp.2⟩
      · exact Or.inr ⟨⟨hp.1.1, ht⟩, hp.2⟩
    have hleft : leftSet.card ≤ (s.filter fun a => P a b).card := by
      refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
      · intro p hp
        simp only [leftSet, Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
          Finset.mem_singleton] at hp ⊢
        rcases hp with ⟨⟨hs, hb'⟩, hP⟩
        exact ⟨hs, hb' ▸ hP⟩
      · intro p₁ hp₁ p₂ hp₂ heq
        simp only [leftSet, Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
          Finset.mem_singleton] at hp₁ hp₂
        exact Prod.ext heq (hp₁.1.2.trans hp₂.1.2.symm)
    have hcard := le_trans (Finset.card_le_card hsub) (Finset.card_union_le leftSet rightSet)
    dsimp only [rightSet] at hcard
    rw [Finset.card_insert_of_notMem hb, Nat.succ_mul]
    omega

private lemma card_bad_le {r : ℕ} (red : Finset (Grid r)) (k : ℕ) :
    (Finset.univ.filter fun v : Grid r => 2 ^ k < annularRedCount red v (2 ^ k)).card ≤
      9 * red.card * 2 ^ k := by
  let P : Grid r → Grid r → Prop :=
    fun v u => 2 ^ k / 2 < gridDistance v u ∧ gridDistance v u ≤ 2 ^ k
  let bad := Finset.univ.filter fun v : Grid r => 2 ^ k < annularRedCount red v (2 ^ k)
  have hlow : bad.card * 2 ^ k ≤ ((bad ×ˢ red).filter fun p => P p.1 p.2).card := by
    refine card_filter_product_ge bad red P (2 ^ k) fun v hv => ?_
    simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    exact Nat.le_of_lt hv
  have hmid : ((bad ×ˢ red).filter fun p => P p.1 p.2).card ≤
      ((Finset.univ ×ˢ red).filter fun p => P p.1 p.2).card := by
    refine Finset.card_le_card fun p hp => ?_
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp ⊢
    exact ⟨hp.1.2, hp.2⟩
  have hhigh : ((Finset.univ ×ˢ red).filter fun p => P p.1 p.2).card ≤
      red.card * ((2 * 2 ^ k + 1) * (2 * 2 ^ k + 1)) := by
    refine card_filter_product_le Finset.univ red P ((2 * 2 ^ k + 1) * (2 * 2 ^ k + 1))
      fun u _ => ?_
    refine le_trans (Finset.card_le_card ?_) (card_ball_le u (2 ^ k))
    intro v hv
    simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    exact hv.2
  have h4 : (2 * 2 ^ k + 1) * (2 * 2 ^ k + 1) ≤ (9 * 2 ^ k) * 2 ^ k := by
    have hpow : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by omega)
    have hle3 : 2 * 2 ^ k + 1 ≤ 3 * 2 ^ k := by omega
    calc
      (2 * 2 ^ k + 1) * (2 * 2 ^ k + 1) ≤ (3 * 2 ^ k) * (3 * 2 ^ k) :=
        Nat.mul_le_mul hle3 hle3
      _ = (3 * 3) * (2 ^ k * 2 ^ k) := by
        rw [Nat.mul_assoc, Nat.mul_left_comm (2 ^ k) 3 (2 ^ k), ← Nat.mul_assoc]
      _ = (9 * 2 ^ k) * 2 ^ k := by
        rw [← Nat.mul_assoc]
  have h5 : bad.card * 2 ^ k ≤ (9 * red.card * 2 ^ k) * 2 ^ k := by
    calc
      bad.card * 2 ^ k ≤ red.card * ((2 * 2 ^ k + 1) * (2 * 2 ^ k + 1)) :=
        le_trans hlow (le_trans hmid hhigh)
      _ ≤ red.card * ((9 * 2 ^ k) * 2 ^ k) := Nat.mul_le_mul_left _ h4
      _ = (9 * red.card * 2 ^ k) * 2 ^ k := by
        rw [← Nat.mul_assoc, Nat.mul_left_comm red.card 9 (2 ^ k), ← Nat.mul_assoc]
  exact Nat.le_of_mul_le_mul_right h5 (Nat.pow_pos (by omega))

private lemma card_biUnion_bad_le {r : ℕ} (red : Finset (Grid r)) (m : ℕ) :
    ((Finset.range (m + 1)).biUnion
      (fun k => Finset.univ.filter fun v : Grid r => 2 ^ k < annularRedCount red v (2 ^ k))).card ≤
      9 * red.card * (2 ^ (m + 1) - 1) := by
  let bad : ℕ → Finset (Grid r) :=
    fun k => Finset.univ.filter fun v : Grid r => 2 ^ k < annularRedCount red v (2 ^ k)
  change ((Finset.range (m + 1)).biUnion bad).card ≤ 9 * red.card * (2 ^ (m + 1) - 1)
  induction m with
  | zero =>
    simpa [bad] using card_bad_le red 0
  | succ n ih =>
    have hbi : (Finset.range (n + 1 + 1)).biUnion bad =
        bad (n + 1) ∪ (Finset.range (n + 1)).biUnion bad := by
      rw [Finset.range_add_one, Finset.biUnion_insert]
    rw [hbi]
    have hcard := Finset.card_union_le (bad (n + 1)) ((Finset.range (n + 1)).biUnion bad)
    have hstep : (bad (n + 1)).card ≤ 9 * red.card * 2 ^ (n + 1) := card_bad_le red (n + 1)
    have hpow : 1 ≤ 2 ^ (n + 1) := Nat.one_le_pow _ _ (by omega)
    have harith : 9 * red.card * 2 ^ (n + 1) + 9 * red.card * (2 ^ (n + 1) - 1) =
        9 * red.card * (2 ^ (n + 1 + 1) - 1) := by
      rw [← Nat.mul_add]
      congr 1
      rw [Nat.pow_succ 2 (n + 1)]
      omega
    omega

theorem OMA.solution : type_of% @OMA.S_mo_278548.main := by
  intro r hr red hred
  obtain ⟨m, hm1, hm2⟩ := exists_pow_two_bound r hr
  let bad : ℕ → Finset (Grid r) :=
    fun k => Finset.univ.filter fun v : Grid r => 2 ^ k < annularRedCount red v (2 ^ k)
  let allBad : Finset (Grid r) := (Finset.range (m + 1)).biUnion bad
  have hcard_allBad : allBad.card < (Finset.univ : Finset (Grid r)).card := by
    have hle1 : allBad.card ≤ 9 * red.card * (2 ^ (m + 1) - 1) :=
      card_biUnion_bad_le red m
    have hgeo : 2 ^ (m + 1) - 1 ≤ 2 * r := by
      rw [Nat.pow_succ]
      omega
    have hle2 : allBad.card ≤ 18 * red.card * r := by
      calc
        allBad.card ≤ 9 * red.card * (2 ^ (m + 1) - 1) := hle1
        _ ≤ 9 * red.card * (2 * r) := Nat.mul_le_mul_left _ hgeo
        _ = 18 * red.card * r := by
          rw [Nat.mul_left_comm (9 * red.card) 2 r, ← Nat.mul_assoc]
          have : 2 * (9 * red.card) = 18 * red.card := by omega
          rw [this]
    have hlt : 18 * red.card * r < r * r :=
      Nat.mul_lt_mul_of_pos_right (by omega) hr
    have huniv : (Finset.univ : Finset (Grid r)).card = r * r := by
      simp [Grid]
    omega
  have hne : (Finset.univ \ allBad).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : (Finset.univ : Finset (Grid r)) ⊆ allBad :=
      Finset.sdiff_eq_empty_iff_subset.mp hemp
    have hle := Finset.card_le_card hsub
    omega
  obtain ⟨v, hv⟩ := hne
  refine ⟨v, fun k _ hk => ?_⟩
  have hkm : k ∈ Finset.range (m + 1) := by
    rw [Finset.mem_range]
    by_contra hge
    have h1 : m + 1 ≤ k := by omega
    have h2 : 2 ^ (m + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) h1
    omega
  have hv_not : v ∉ allBad := (Finset.mem_sdiff.mp hv).2
  have hv_not_k : v ∉ bad k := fun h => hv_not (Finset.mem_biUnion.mpr ⟨k, hkm, h⟩)
  simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and] at hv_not_k
  omega
