import OMAStatements.S_arxiv_1810_07326

open scoped BigOperators

namespace OMA.P_arxiv_1810_07326

open OMA.S_arxiv_1810_07326

/-! ### Part 1: Basic multicomplex helpers -/

private lemma exists_sub_one_of_degree_pos {m : ℕ →₀ ℕ} (hdeg : 0 < m.degree) :
    ∃ x : ℕ, 0 < m x ∧ (m - Finsupp.single x 1) + Finsupp.single x 1 = m ∧
      (m - Finsupp.single x 1).degree + 1 = m.degree := by
  have hm0 : m ≠ 0 := by
    intro h
    rw [h, map_zero] at hdeg
    exact Nat.lt_irrefl 0 hdeg
  obtain ⟨x, hx⟩ := Finsupp.support_nonempty_iff.mpr hm0
  have hmx : 0 < m x := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hx)
  have hadd : (m - Finsupp.single x 1) + Finsupp.single x 1 = m := by
    ext y
    simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
    by_cases hy : x = y
    · subst hy; simp; omega
    · simp [hy]
  have hd : (m - Finsupp.single x 1).degree + 1 = m.degree := by
    have := congrArg Finsupp.degree hadd
    rw [map_add, Finsupp.degree_single] at this
    exact this
  exact ⟨x, hmx, hadd, hd⟩

private lemma exists_mem_degree_le {Δ : Finset (ℕ →₀ ℕ)} (hΔ : IsMulticomplex Δ)
    {m : ℕ →₀ ℕ} (hm : m ∈ Δ) :
    ∀ d ≤ m.degree, ∃ m' ∈ Δ, m'.degree = d := by
  intro d hd
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hd
  induction k generalizing m with
  | zero =>
    exact ⟨m, hm, by omega⟩
  | succ k ih =>
    have hpos : 0 < m.degree := by omega
    obtain ⟨x, _, hadd, hdeg⟩ := exists_sub_one_of_degree_pos hpos
    have hle : m - Finsupp.single x 1 ≤ m := by
      intro y; simp [Finsupp.tsub_apply]
    have hm' : m - Finsupp.single x 1 ∈ Δ := hΔ m hm _ hle
    exact ih hm' (by omega) (by omega)

private lemma fVector_zero {Δ : Finset (ℕ →₀ ℕ)} (hne : Δ.Nonempty) (hΔ : IsMulticomplex Δ) :
    fVector Δ 0 = 1 := by
  obtain ⟨m, hm⟩ := hne
  have h0 : (0 : ℕ →₀ ℕ) ∈ Δ := hΔ m hm 0 (fun _ => Nat.zero_le _)
  have hfilt : Δ.filter (fun m => m.degree = 0) = {0} := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_singleton, Finsupp.degree_eq_zero_iff]
    constructor
    · exact And.right
    · rintro rfl; exact ⟨h0, rfl⟩
  unfold fVector
  rw [hfilt, Finset.card_singleton]

private lemma fVector_eq_zero_of_ge_card {Δ : Finset (ℕ →₀ ℕ)} (hΔ : IsMulticomplex Δ)
    {i : ℕ} (hi : Δ.card ≤ i) : fVector Δ i = 0 := by
  unfold fVector
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro m hm hdeg
  have hex : ∀ d ∈ Finset.range (i + 1), ∃ m' ∈ Δ, m'.degree = d := by
    intro d hd
    exact exists_mem_degree_le hΔ hm d (by rw [hdeg]; exact Nat.le_of_lt_succ (Finset.mem_range.mp hd))
  have hcard : i + 1 ≤ (Δ.image Finsupp.degree).card := by
    have hsub : Finset.range (i + 1) ⊆ Δ.image Finsupp.degree := by
      intro d hd
      obtain ⟨m', hm', hdm'⟩ := hex d hd
      exact Finset.mem_image.mpr ⟨m', hm', hdm'⟩
    calc i + 1 = (Finset.range (i + 1)).card := (Finset.card_range _).symm
      _ ≤ (Δ.image Finsupp.degree).card := Finset.card_le_card hsub
  have hle := Finset.card_image_le (f := Finsupp.degree) (s := Δ)
  omega

private lemma sum_fVector_eq_card {Δ : Finset (ℕ →₀ ℕ)} (hΔ : IsMulticomplex Δ) :
    ∑ i ∈ Finset.range Δ.card, fVector Δ i = Δ.card := by
  unfold fVector
  rw [← Finset.card_biUnion]
  · congr 1
    ext m
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
    constructor
    · rintro ⟨_, _, hm, _⟩; exact hm
    · intro hm
      have hlt : m.degree < Δ.card := by
        by_contra hge
        push Not at hge
        have h0 := fVector_eq_zero_of_ge_card hΔ hge
        unfold fVector at h0
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h0
        exact h0 hm rfl
      exact ⟨m.degree, hlt, hm, rfl⟩
  · intro i _ j _ hij
    refine Finset.disjoint_left.mpr fun m hm1 hm2 => hij ?_
    rw [← (Finset.mem_filter.mp hm1).2, (Finset.mem_filter.mp hm2).2]

/-! ### Part 2: Key elementary monotonicity lemma (`fVector Δ d ≤ d → fVector Δ (d + 1) ≤ fVector Δ d`) -/

private noncomputable def usedVars (Δ : Finset (ℕ →₀ ℕ)) : Finset ℕ :=
  Δ.biUnion Finsupp.support

private lemma fVector_succ_le_of_le {d : ℕ} (hd : 1 ≤ d) :
    ∀ (v : ℕ) (Δ : Finset (ℕ →₀ ℕ)),
      (usedVars Δ).card ≤ v → IsMulticomplex Δ → fVector Δ d ≤ d →
      fVector Δ (d + 1) ≤ fVector Δ d := by
  induction d using Nat.strong_induction_on with
  | h d ih_d =>
    intro v
    induction v with
    | zero =>
      intro Δ hv _ _
      have h0 : fVector Δ (d + 1) = 0 := by
        unfold fVector
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro m hm hdeg
        have hpos : 0 < m.degree := by omega
        obtain ⟨x, hmx, _, _⟩ := exists_sub_one_of_degree_pos hpos
        have hx : x ∈ usedVars Δ :=
          Finset.mem_biUnion.mpr ⟨m, hm, Finsupp.mem_support_iff.mpr (Nat.ne_of_gt hmx)⟩
        have hcard : 0 < (usedVars Δ).card := Finset.card_pos.mpr ⟨x, hx⟩
        omega
      omega
    | succ v ih_v =>
      intro Δ hv hΔ hle
      by_cases hd1 : d = 1
      · subst hd1
        by_cases h1 : fVector Δ 1 = 0
        · have h2 : fVector Δ 2 = 0 := by
            unfold fVector at h1 ⊢
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h1 ⊢
            intro m hm hdeg
            obtain ⟨m', hm', hdm'⟩ := exists_mem_degree_le hΔ hm 1 (by omega)
            exact h1 hm' hdm'
          rw [show (1 : ℕ) + 1 = 2 from rfl, h2]
          exact Nat.zero_le _
        · have h1eq : fVector Δ 1 = 1 := by omega
          unfold fVector at h1eq
          obtain ⟨u, hu⟩ := Finset.card_eq_one.mp h1eq
          have hu_mem : u ∈ Δ.filter (fun m => m.degree = 1) := by rw [hu]; exact Finset.mem_singleton_self _
          have hu_deg : u.degree = 1 := (Finset.mem_filter.mp hu_mem).2
          obtain ⟨x, hux, hadd, hdeg'⟩ := exists_sub_one_of_degree_pos (by omega : 0 < u.degree)
          have hu_single : u = Finsupp.single x 1 := by
            have h0 : u - Finsupp.single x 1 = 0 := by
              rw [← Finsupp.degree_eq_zero_iff]; omega
            rw [← hadd, h0, zero_add]
          have hsub : Δ.filter (fun m => m.degree = 2) ⊆ {Finsupp.single x 2} := by
            intro m hm
            rw [Finset.mem_filter] at hm
            rw [Finset.mem_singleton]
            have hsupp : ∀ y ∈ m.support, y = x := by
              intro y hy
              have hmy : 1 ≤ m y := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hy)
              have hsy : Finsupp.single y 1 ≤ m := by
                intro z
                simp only [Finsupp.single_apply]
                split_ifs with hzy
                · subst hzy; exact hmy
                · exact Nat.zero_le _
              have hmem1 : Finsupp.single y 1 ∈ Δ.filter (fun m => m.degree = 1) :=
                Finset.mem_filter.mpr ⟨hΔ m hm.1 _ hsy, Finsupp.degree_single y 1⟩
              rw [hu, Finset.mem_singleton, hu_single] at hmem1
              have := congrArg (fun f : ℕ →₀ ℕ => f y) hmem1
              simp only [Finsupp.single_apply, ↓reduceIte] at this
              by_contra hne
              rw [if_neg (Ne.symm hne)] at this
              omega
            have hmx2 : m x = 2 := by
              have hsum : m.degree = ∑ y ∈ m.support, m y := rfl
              rw [hm.2] at hsum
              have hsub_s : m.support ⊆ {x} := fun y hy => Finset.mem_singleton.mpr (hsupp y hy)
              have hne_s : m.support.Nonempty := Finsupp.support_nonempty_iff.mpr (by
                intro h0; rw [h0, map_zero] at hm; omega)
              have hseq : m.support = {x} := by
                obtain ⟨y, hy⟩ := hne_s
                have hyx := hsupp y hy
                subst hyx
                exact Finset.Subset.antisymm hsub_s (Finset.singleton_subset_iff.mpr hy)
              rw [hseq, Finset.sum_singleton] at hsum
              omega
            ext y
            simp only [Finsupp.single_apply]
            by_cases hy : y = x
            · subst hy; simp [hmx2]
            · rw [if_neg (Ne.symm hy)]
              by_contra hne0
              exact hy (hsupp y (Finsupp.mem_support_iff.mpr hne0))
          unfold fVector
          calc (Δ.filter (fun m => m.degree = 2)).card
              ≤ ({Finsupp.single x 2} : Finset (ℕ →₀ ℕ)).card := Finset.card_le_card hsub
            _ = 1 := Finset.card_singleton _
            _ = fVector Δ 1 := by unfold fVector; omega
      · have hd2 : 2 ≤ d := by omega
        by_cases hemp : (Δ.filter (fun m => m.degree = d + 1)).card = 0
        · unfold fVector; omega
        · obtain ⟨m₀, hm₀⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hemp)
          rw [Finset.mem_filter] at hm₀
          obtain ⟨x, hmx₀, _, _⟩ := exists_sub_one_of_degree_pos (by omega : 0 < m₀.degree)
          let A : Finset (ℕ →₀ ℕ) := Δ.filter (fun m => m x = 0)
          let B : Finset (ℕ →₀ ℕ) :=
            (Δ.filter (fun m => 0 < m x)).image (fun m => m - Finsupp.single x 1)
          have hA_mc : IsMulticomplex A := by
            intro m hm m' hm'
            rw [Finset.mem_filter] at hm ⊢
            refine ⟨hΔ m hm.1 m' hm', ?_⟩
            have := hm' x
            omega
          have hB_mc : IsMulticomplex B := by
            intro n hn n' hn'
            rw [Finset.mem_image] at hn ⊢
            obtain ⟨m, hm, rfl⟩ := hn
            rw [Finset.mem_filter] at hm
            refine ⟨n' + Finsupp.single x 1, Finset.mem_filter.mpr ⟨?_, ?_⟩, ?_⟩
            · refine hΔ m hm.1 _ ?_
              intro y
              have hy := hn' y
              simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply] at hy ⊢
              split_ifs with hxy
              · subst hxy; simp only [↓reduceIte] at hy ⊢; have := hm.2; omega
              · omega
            · simp [Finsupp.add_apply]
            · ext y
              simp only [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_apply]
              split_ifs <;> omega
          have hA_vars : (usedVars A).card ≤ v := by
            have hsub : usedVars A ⊆ (usedVars Δ).erase x := by
              intro y hy
              rw [Finset.mem_erase]
              obtain ⟨m, hmA, hym⟩ := Finset.mem_biUnion.mp hy
              rw [Finset.mem_filter] at hmA
              refine ⟨?_, Finset.mem_biUnion.mpr ⟨m, hmA.1, hym⟩⟩
              intro hyx; subst hyx
              exact Finsupp.mem_support_iff.mp hym hmA.2
            have hx_in : x ∈ usedVars Δ :=
              Finset.mem_biUnion.mpr ⟨m₀, hm₀.1, Finsupp.mem_support_iff.mpr (Nat.ne_of_gt hmx₀)⟩
            have hcard_er : ((usedVars Δ).erase x).card + 1 = (usedVars Δ).card :=
              Finset.card_erase_add_one hx_in
            have := Finset.card_le_card hsub
            omega
          have hsplit : ∀ k : ℕ, 1 ≤ k → fVector Δ k = fVector A k + fVector B (k - 1) := by
            intro k hk
            unfold fVector
            have hpart : (Δ.filter (fun m => m.degree = k)).card =
                ((Δ.filter (fun m => m.degree = k)).filter (fun m => m x = 0)).card +
                ((Δ.filter (fun m => m.degree = k)).filter (fun m => ¬ m x = 0)).card := by
              have hdisj : Disjoint ((Δ.filter (fun m => m.degree = k)).filter (fun m => m x = 0))
                  ((Δ.filter (fun m => m.degree = k)).filter (fun m => ¬ m x = 0)) :=
                Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
              have hunion : (Δ.filter (fun m => m.degree = k)).filter (fun m => m x = 0) ∪
                  (Δ.filter (fun m => m.degree = k)).filter (fun m => ¬ m x = 0) =
                  Δ.filter (fun m => m.degree = k) := by
                ext m; simp only [Finset.mem_union, Finset.mem_filter]; tauto
              calc (Δ.filter (fun m => m.degree = k)).card
                  = ((Δ.filter (fun m => m.degree = k)).filter (fun m => m x = 0) ∪
                      (Δ.filter (fun m => m.degree = k)).filter (fun m => ¬ m x = 0)).card := by
                    rw [hunion]
                _ = ((Δ.filter (fun m => m.degree = k)).filter (fun m => m x = 0)).card +
                    ((Δ.filter (fun m => m.degree = k)).filter (fun m => ¬ m x = 0)).card :=
                  Finset.card_union_of_disjoint hdisj
            rw [hpart]
            congr 1
            · congr 1; ext m; simp only [A, Finset.mem_filter]; tauto
            · refine Finset.card_bij (fun m _ => m - Finsupp.single x 1) ?_ ?_ ?_
              · intro m hm
                simp only [B, Finset.mem_filter, Finset.mem_image] at hm ⊢
                have hpos : 0 < m x := Nat.pos_of_ne_zero hm.2
                have hadd : (m - Finsupp.single x 1) + Finsupp.single x 1 = m := by
                  ext y
                  simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
                  split_ifs with hxy
                  · subst hxy; omega
                  · omega
                have hdeg : (m - Finsupp.single x 1).degree + 1 = m.degree := by
                  have := congrArg Finsupp.degree hadd
                  rw [map_add, Finsupp.degree_single] at this
                  exact this
                exact ⟨⟨m, ⟨hm.1.1, hpos⟩, rfl⟩, by omega⟩
              · intro m₁ hm₁ m₂ hm₂ heq
                simp only [Finset.mem_filter] at hm₁ hm₂
                ext y
                have h1 := congrArg (fun f : ℕ →₀ ℕ => f y) heq
                simp only [Finsupp.tsub_apply, Finsupp.single_apply] at h1
                by_cases hxy : x = y
                · subst hxy; simp only [↓reduceIte] at h1; have := hm₁.2; have := hm₂.2; omega
                · simp only [if_neg hxy] at h1; omega
              · intro n hn
                simp only [B, Finset.mem_filter, Finset.mem_image] at hn ⊢
                obtain ⟨⟨m, ⟨hmΔ, hmx⟩, rfl⟩, hndeg⟩ := hn
                have hadd : (m - Finsupp.single x 1) + Finsupp.single x 1 = m := by
                  ext y
                  simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
                  split_ifs with hxy
                  · subst hxy; omega
                  · omega
                have hdeg : (m - Finsupp.single x 1).degree + 1 = m.degree := by
                  have := congrArg Finsupp.degree hadd
                  rw [map_add, Finsupp.degree_single] at this
                  exact this
                exact ⟨m, ⟨⟨hmΔ, by omega⟩, Nat.ne_of_gt hmx⟩, rfl⟩
          have hd_split : fVector Δ d = fVector A d + fVector B (d - 1) := hsplit d hd
          have hd1_split : fVector Δ (d + 1) = fVector A (d + 1) + fVector B d := by
            simpa using hsplit (d + 1) (by omega)
          by_cases hB_le : fVector B (d - 1) ≤ d - 1
          · have hA_step : fVector A (d + 1) ≤ fVector A d :=
              ih_v A hA_vars hA_mc (by omega)
            have hB_step : fVector B d ≤ fVector B (d - 1) := by
              have := ih_d (d - 1) (by omega) (by omega) (usedVars B).card B le_rfl hB_mc hB_le
              rwa [Nat.sub_add_cancel hd] at this
            omega
          · have hA0 : fVector A d = 0 := by omega
            have hA1 : fVector A (d + 1) = 0 := by
              unfold fVector at hA0 ⊢
              rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hA0 ⊢
              intro m hm hdeg
              obtain ⟨m', hm', hdm'⟩ := exists_mem_degree_le hA_mc hm d (by omega)
              exact hA0 hm' hdm'
            have hB_sub : B ⊆ Δ := by
              intro n hn
              obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hn
              rw [Finset.mem_filter] at hm
              exact hΔ m hm.1 _ (fun y => by simp [Finsupp.tsub_apply])
            have hBd_le : fVector B d ≤ fVector Δ d := by
              unfold fVector
              exact Finset.card_le_card (Finset.filter_subset_filter _ hB_sub)
            omega

private lemma fVector_antitone_tail {Δ : Finset (ℕ →₀ ℕ)} (hΔ : IsMulticomplex Δ)
    {d₀ : ℕ} (hd₀ : 1 ≤ d₀) (hle : fVector Δ d₀ ≤ d₀) :
    ∀ k : ℕ, d₀ ≤ k → fVector Δ (k + 1) ≤ fVector Δ k := by
  intro k hk
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hbound : ∀ t : ℕ, fVector Δ (d₀ + t) ≤ d₀ + t := by
    intro t
    induction t with
    | zero => simpa using hle
    | succ t ih =>
      have hstep := fVector_succ_le_of_le (by omega : 1 ≤ d₀ + t) (usedVars Δ).card Δ le_rfl hΔ ih
      have : d₀ + (t + 1) = d₀ + t + 1 := by omega
      rw [this]
      omega
  exact fVector_succ_le_of_le (by omega) (usedVars Δ).card Δ le_rfl hΔ (hbound t)

/-! ### Part 3: Lower bound `exp (c₁ * √n) ≤ L n` -/

private noncomputable def subsetToOSeq (n : ℕ) (S : Finset ℕ) : ℕ → ℕ :=
  let L := S.sort (· ≥ ·)
  fun i =>
    if i = 0 then 1
    else if i = 1 then n - 1 - S.sum id
    else L.getD (i - 2) 0

private lemma subsetToOSeq_isOSequence {n t : ℕ} (hn : 3 ≤ n) (ht : t * (t + 3) / 2 ≤ n - 1)
    {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 t) :
    IsOSequence n (subsetToOSeq n S) := by
  let L := S.sort (· ≥ ·)
  have hsum_le : S.sum id ≤ t * (t + 1) / 2 := by
    calc S.sum id ≤ (Finset.Icc 1 t).sum id :=
          Finset.sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => Nat.zero_le _)
      _ = ∑ i ∈ Finset.range (t + 1), i := by
          have : Finset.range (t + 1) = insert 0 (Finset.Icc 1 t) := by
            ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
          rw [this, Finset.sum_insert (by simp)]
          simp
      _ = (t + 1) * t / 2 := Finset.sum_range_id (t + 1)
      _ = t * (t + 1) / 2 := by rw [Nat.mul_comm]
  have h1_ge : t ≤ n - 1 - S.sum id := by
    have hmul : t * (t + 1) / 2 + t = t * (t + 3) / 2 := by
      have : t * (t + 3) = t * (t + 1) + t * 2 := by ring
      rw [this, Nat.add_mul_div_right _ _ zero_lt_two]
    omega
  have hL_mem : ∀ x ∈ L, 1 ≤ x ∧ x ≤ t := by
    intro x hx
    have hxS : x ∈ S := (Finset.mem_sort (· ≥ ·)).mp hx
    exact Finset.mem_Icc.mp (hS hxS)
  have hL_sorted : L.Pairwise (· ≥ ·) := Finset.pairwise_sort S (· ≥ ·)
  have hL_sum : L.sum = S.sum id := by
    have hto : L.toFinset = S := by
      ext x
      simp [L]
    have h1 : S.sum id = (L.map id).sum := by
      rw [← hto]
      exact List.sum_toFinset id (Finset.sort_nodup S (· ≥ ·))
    simpa only [List.map_id] using h1.symm
  have hmono : ∀ i j : ℕ, 1 ≤ i → i ≤ j → subsetToOSeq n S j ≤ subsetToOSeq n S i := by
    intro i j hi hij
    unfold subsetToOSeq
    have hi0 : i ≠ 0 := by omega
    have hj0 : j ≠ 0 := by omega
    simp only [hi0, hj0, ↓reduceIte]
    by_cases hi1 : i = 1
    · subst hi1
      by_cases hj1 : j = 1
      · subst hj1; exact le_rfl
      · simp only [↓reduceIte, hj1]
        by_cases hlt : j - 2 < L.length
        · rw [List.getD_eq_getElem _ _ hlt]
          have hmem : L[j - 2] ∈ L := List.getElem_mem hlt
          exact le_trans (hL_mem _ hmem).2 h1_ge
        · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hlt)]
          exact Nat.zero_le _
    · have hj1 : j ≠ 1 := by omega
      simp only [hi1, hj1, ↓reduceIte]
      by_cases hjlt : j - 2 < L.length
      · have hilt : i - 2 < L.length := by omega
        rw [List.getD_eq_getElem _ _ hilt, List.getD_eq_getElem _ _ hjlt]
        rcases eq_or_lt_of_le (show i - 2 ≤ j - 2 by omega) with heq | hlt
        · simp [heq]
        · exact List.pairwise_iff_getElem.mp hL_sorted (i - 2) (j - 2) hilt hjlt hlt
      · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hjlt)]
        exact Nat.zero_le _
  -- Build the pure-power multicomplex Δ
  let K := L.length + 2
  let Δ : Finset (ℕ →₀ ℕ) :=
    insert 0 ((Finset.Icc 1 K).biUnion fun i =>
      (Finset.range (subsetToOSeq n S i)).image fun j => Finsupp.single j i)
  have hzero_not_in : (0 : ℕ →₀ ℕ) ∉ (Finset.Icc 1 K).biUnion fun i =>
      (Finset.range (subsetToOSeq n S i)).image fun j => Finsupp.single j i := by
    intro h
    obtain ⟨i, hi, hm⟩ := Finset.mem_biUnion.mp h
    obtain ⟨j, _, heq⟩ := Finset.mem_image.mp hm
    have hdeg := congrArg Finsupp.degree heq
    rw [Finsupp.degree_single, map_zero] at hdeg
    have := (Finset.mem_Icc.mp hi).1
    omega
  have hΔ_mc : IsMulticomplex Δ := by
    intro m hm m' hm'
    rw [Finset.mem_insert] at hm ⊢
    rcases hm with rfl | hm
    · left; exact le_antisymm hm' (fun _ => Nat.zero_le _)
    · obtain ⟨i, hi, hm⟩ := Finset.mem_biUnion.mp hm
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hm
      by_cases hm'0 : m' = 0
      · left; exact hm'0
      · right
        have hmj : m' j ≤ i := by
          have := hm' j
          simpa [Finsupp.single_apply] using this
        have hm'_other : ∀ y ≠ j, m' y = 0 := by
          intro y hy
          have := hm' y
          simp only [Finsupp.single_apply, if_neg (Ne.symm hy)] at this
          omega
        have hpos : 0 < m' j := by
          by_contra h0
          apply hm'0
          ext y
          by_cases hy : y = j
          · subst hy; simp only [Finsupp.coe_zero, Pi.zero_apply]; omega
          · exact hm'_other y hy
        have hm'_eq : m' = Finsupp.single j (m' j) := by
          ext y
          simp only [Finsupp.single_apply]
          by_cases hy : y = j
          · subst hy; simp
          · rw [if_neg (Ne.symm hy)]; exact hm'_other y hy
        rw [hm'_eq]
        refine Finset.mem_biUnion.mpr ⟨m' j, Finset.mem_Icc.mpr ⟨hpos, le_trans hmj (Finset.mem_Icc.mp hi).2⟩, ?_⟩
        refine Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr ?_, rfl⟩
        exact lt_of_lt_of_le (Finset.mem_range.mp hj) (hmono (m' j) i hpos hmj)
  have hf_eq : ∀ i, subsetToOSeq n S i = fVector Δ i := by
    intro i
    by_cases hi0 : i = 0
    · subst hi0
      rw [fVector_zero (Finset.insert_nonempty _ _) hΔ_mc]
      simp [subsetToOSeq]
    · by_cases hiK : i ≤ K
      · have hfilt : Δ.filter (fun m => m.degree = i) =
            (Finset.range (subsetToOSeq n S i)).image fun j => Finsupp.single j i := by
          ext m
          simp only [Δ, Finset.mem_filter, Finset.mem_insert, Finset.mem_biUnion,
            Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
          constructor
          · rintro ⟨rfl | ⟨i', hi', j, hj, rfl⟩, hdeg⟩
            · rw [map_zero] at hdeg; omega
            · rw [Finsupp.degree_single] at hdeg
              subst hdeg
              exact ⟨j, hj, rfl⟩
          · rintro ⟨j, hj, rfl⟩
            exact ⟨Or.inr ⟨i, ⟨by omega, hiK⟩, j, hj, rfl⟩, Finsupp.degree_single j i⟩
        unfold fVector
        rw [hfilt, Finset.card_image_of_injective]
        · rw [Finset.card_range]
        · intro j₁ j₂ heq
          have := congrArg (fun f : ℕ →₀ ℕ => f j₁) heq
          simp only [Finsupp.single_apply, ↓reduceIte] at this
          by_contra hne
          rw [if_neg (Ne.symm hne)] at this
          omega
      · have hzero : subsetToOSeq n S i = 0 := by
          unfold subsetToOSeq
          have hi1 : i ≠ 1 := by omega
          simp only [hi0, hi1, ↓reduceIte]
          change L.getD (i - 2) 0 = 0
          rw [List.getD_eq_default _ _ (by omega)]
        rw [hzero]
        symm
        unfold fVector
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro m hm hdeg
        rw [Finset.mem_insert] at hm
        rcases hm with rfl | hm
        · rw [map_zero] at hdeg; omega
        · obtain ⟨i', hi', hm'⟩ := Finset.mem_biUnion.mp hm
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hm'
          rw [Finsupp.degree_single] at hdeg
          have := (Finset.mem_Icc.mp hi').2
          omega
  have hcard : Δ.card = n := by
    have hdisj : Set.PairwiseDisjoint (Finset.Icc 1 K : Set ℕ)
        (fun i => (Finset.range (subsetToOSeq n S i)).image fun j => Finsupp.single j i) := by
      intro i₁ hi₁ i₂ hi₂ hne
      refine Finset.disjoint_left.mpr fun m hm₁ hm₂ => hne ?_
      obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.mp hm₁
      obtain ⟨j₂, _, heq⟩ := Finset.mem_image.mp hm₂
      have := congrArg Finsupp.degree heq
      rw [Finsupp.degree_single, Finsupp.degree_single] at this
      exact this.symm
    have hcard_bi : ((Finset.Icc 1 K).biUnion fun i =>
        (Finset.range (subsetToOSeq n S i)).image fun j => Finsupp.single j i).card =
        ∑ i ∈ Finset.Icc 1 K, subsetToOSeq n S i := by
      rw [Finset.card_biUnion hdisj]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi0 : i ≠ 0 := by have := (Finset.mem_Icc.mp hi).1; omega
      rw [Finset.card_image_of_injective, Finset.card_range]
      intro j₁ j₂ heq
      have := congrArg (fun f : ℕ →₀ ℕ => f j₁) heq
      simp only [Finsupp.single_apply, ↓reduceIte] at this
      by_contra hne
      rw [if_neg (Ne.symm hne)] at this
      omega
    have hsum_K : ∑ i ∈ Finset.Icc 1 K, subsetToOSeq n S i = n - 1 := by
      have hsplit1 : Finset.Icc 1 K = insert 1 (Finset.Icc 2 K) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit1, Finset.sum_insert (by simp)]
      have h1 : subsetToOSeq n S 1 = n - 1 - S.sum id := by simp [subsetToOSeq]
      rw [h1]
      have hrest : ∑ i ∈ Finset.Icc 2 K, subsetToOSeq n S i = S.sum id := by
        have hbij : ∑ i ∈ Finset.Icc 2 K, subsetToOSeq n S i =
            ∑ j ∈ Finset.range L.length, L.getD j 0 := by
          have hsub : Finset.Icc 2 K = (Finset.range (L.length + 1)).image (· + 2) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range, K]
            constructor
            · intro ⟨h2, hK⟩; exact ⟨x - 2, by omega, by omega⟩
            · rintro ⟨j, hj, rfl⟩; omega
          rw [hsub, Finset.sum_image (fun _ _ _ _ h => by omega), Finset.sum_range_succ]
          have hlast : subsetToOSeq n S (L.length + 2) = 0 := by
            unfold subsetToOSeq
            simp only [show L.length + 2 ≠ 0 by omega, show L.length + 2 ≠ 1 by omega, ↓reduceIte]
            change L.getD (L.length + 2 - 2) 0 = 0
            rw [List.getD_eq_default _ _ (by omega)]
          rw [hlast, add_zero]
          refine Finset.sum_congr rfl fun j _ => ?_
          unfold subsetToOSeq
          simp only [show j + 2 ≠ 0 by omega, show j + 2 ≠ 1 by omega, ↓reduceIte,
            Nat.add_sub_cancel]
          rfl
        rw [hbij, ← hL_sum]
        have hlist : ∑ j ∈ Finset.range L.length, L.getD j 0 =
            ∑ j : Fin L.length, L[j.val] := by
          have hget : ∑ j : Fin L.length, L[j.val] = ∑ j : Fin L.length, L.getD j.val 0 :=
            Finset.sum_congr rfl fun j _ => (List.getD_eq_getElem _ _ j.isLt).symm
          rw [hget, Fin.sum_univ_eq_sum_range (fun j => L.getD j 0)]
        rw [hlist, ← List.sum_ofFn]
        simp
      rw [hrest]
      have hmul_le : t * (t + 1) ≤ t * (t + 3) := Nat.mul_le_mul_left t (by omega)
      have hdiv_le : t * (t + 1) / 2 ≤ t * (t + 3) / 2 := Nat.div_le_div_right hmul_le
      omega
    simp only [Δ, Finset.card_insert_of_notMem hzero_not_in, hcard_bi, hsum_K]
    omega
  exact ⟨Δ, Finset.insert_nonempty _ _, hΔ_mc, hcard, hf_eq⟩

private lemma subsetToOSeq_injOn {n t : ℕ} :
    Set.InjOn (subsetToOSeq n) {S : Finset ℕ | S ⊆ Finset.Icc 1 t} := by
  intro S₁ hS₁ S₂ hS₂ heq
  ext x
  have hmem : ∀ (S : Finset ℕ), S ⊆ Finset.Icc 1 t →
      (x ∈ S ↔ ∃ i ≥ 2, subsetToOSeq n S i = x ∧ 0 < x) := by
    intro S hS
    constructor
    · intro hxS
      have hxpos : 0 < x := (Finset.mem_Icc.mp (hS hxS)).1
      have hxL : x ∈ S.sort (· ≥ ·) := (Finset.mem_sort (· ≥ ·)).mpr hxS
      obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp hxL
      refine ⟨j + 2, by omega, ?_, hxpos⟩
      unfold subsetToOSeq
      simp only [show j + 2 ≠ 0 by omega, show j + 2 ≠ 1 by omega, ↓reduceIte, Nat.add_sub_cancel]
      rw [List.getD_eq_getElem _ _ hj, hget]
    · rintro ⟨i, hi, hval, hxpos⟩
      unfold subsetToOSeq at hval
      simp only [show i ≠ 0 by omega, show i ≠ 1 by omega, ↓reduceIte] at hval
      by_cases hlt : i - 2 < (S.sort (· ≥ ·)).length
      · rw [List.getD_eq_getElem _ _ hlt] at hval
        rw [← hval]
        exact (Finset.mem_sort (· ≥ ·)).mp (List.getElem_mem hlt)
      · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hlt)] at hval
        omega
  rw [hmem S₁ hS₁, hmem S₂ hS₂, heq]

private lemma card_L_ge_pow {n : ℕ} (hn : 3 ≤ n) :
    2 ^ (Nat.sqrt (n / 3)) ≤ L n := by
  classical
  set t := Nat.sqrt (n / 3)
  have ht1 : 1 ≤ t := by
    have : 1 ≤ n / 3 := by omega
    exact Nat.le_sqrt.mpr (by omega)
  have ht_bound : t * (t + 3) / 2 ≤ n - 1 := by
    have hsq : t * t ≤ n / 3 := Nat.sqrt_le (n / 3)
    have h3 : 3 * (t * t) ≤ n := by omega
    by_cases ht1' : t = 1
    · rw [ht1']; omega
    · have ht2 : 2 ≤ t := by omega
      have hle : t * (t + 3) ≤ 3 * (t * t) := by nlinarith
      omega
  have hfin : {h : ℕ → ℕ | IsOSequence n h}.Finite := by
    let emb : {h : ℕ → ℕ | IsOSequence n h} → (Fin n → Fin (n + 1)) := fun h i =>
      ⟨h.val i.val, by
        obtain ⟨Δ, _, hΔ, hcard, hf⟩ := h.property
        rw [hf i.val]
        unfold fVector
        have := Finset.card_filter_le Δ (fun m => m.degree = i.val)
        omega⟩
    have hinj : Function.Injective emb := by
      intro h₁ h₂ heq
      apply Subtype.ext
      ext i
      by_cases hi : i < n
      · have := congrFun heq ⟨i, hi⟩
        exact congrArg Fin.val this
      · obtain ⟨Δ₁, _, hΔ₁, hc₁, hf₁⟩ := h₁.property
        obtain ⟨Δ₂, _, hΔ₂, hc₂, hf₂⟩ := h₂.property
        rw [hf₁, hf₂, fVector_eq_zero_of_ge_card hΔ₁ (by omega),
          fVector_eq_zero_of_ge_card hΔ₂ (by omega)]
    exact Finite.of_injective emb hinj
  let P : Finset (Finset ℕ) := (Finset.Icc 1 t).powerset
  have hsub : (P.image (subsetToOSeq n) : Set (ℕ → ℕ)) ⊆ {h : ℕ → ℕ | IsOSequence n h} := by
    intro h hh
    rw [Finset.coe_image] at hh
    obtain ⟨S, hS, rfl⟩ := hh
    exact subsetToOSeq_isOSequence hn ht_bound (Finset.mem_powerset.mp (Finset.mem_coe.mp hS))
  have hcard_img : (P.image (subsetToOSeq n)).card = 2 ^ t := by
    rw [Finset.card_image_of_injOn]
    · simp [P]
    · intro S₁ hS₁ S₂ hS₂ heq
      exact subsetToOSeq_injOn (t := t) (Finset.mem_powerset.mp hS₁)
        (Finset.mem_powerset.mp hS₂) heq
  unfold L
  rw [← hcard_img, ← Set.ncard_coe_finset]
  exact Set.ncard_le_ncard hsub hfin

private lemma lower_bound {n : ℕ} (hn : 2 < n) :
    Real.exp ((Real.log 2 / 4) * Real.sqrt n) ≤ (L n : ℝ) := by
  have h3 : 3 ≤ n := by omega
  set t := Nat.sqrt (n / 3)
  have ht1 : 1 ≤ t := Nat.le_sqrt.mpr (by omega)
  have htsq : n < 12 * t * t := by
    have hlt : n / 3 < (t + 1) * (t + 1) := Nat.lt_succ_sqrt (n / 3)
    have h3n : n < 3 * (n / 3 + 1) := by omega
    have hle : t + 1 ≤ 2 * t := by omega
    have hmul : (t + 1) * (t + 1) ≤ (2 * t) * (2 * t) := Nat.mul_le_mul hle hle
    nlinarith
  have hsqrt : Real.sqrt n ≤ 4 * (t : ℝ) := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have hcast : (n : ℝ) < 12 * (t : ℝ) * (t : ℝ) := by exact_mod_cast htsq
    nlinarith
  have hexp : Real.exp ((Real.log 2 / 4) * Real.sqrt n) ≤ (2 : ℝ) ^ t := by
    rw [← Real.rpow_natCast (2 : ℝ) t, Real.rpow_def_of_pos two_pos]
    apply Real.exp_le_exp.mpr
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    nlinarith
  have hL : (2 : ℝ) ^ t ≤ (L n : ℝ) := by
    have h := card_L_ge_pow h3
    exact_mod_cast h
  exact hexp.trans hL

/-! ### Part 4: Upper bound `L n ≤ exp (12 * √n * log n)` -/

private lemma antitone_eq_of_counts_eq {n r : ℕ} {f g : ℕ → ℕ}
    (hf_anti : Antitone f) (hg_anti : Antitone g)
    (hf_zero : ∀ j ≥ n, f j = 0) (hg_zero : ∀ j ≥ n, g j = 0)
    (hf_le : ∀ j, f j ≤ r) (hg_le : ∀ j, g j ≤ r)
    (hcnt : ∀ v : Fin r,
      ((Finset.range n).filter (fun j => f j = v.val + 1)).card =
      ((Finset.range n).filter (fun j => g j = v.val + 1)).card) :
    f = g := by
  have hge_card : ∀ w : ℕ, 1 ≤ w →
      ((Finset.range n).filter (fun j => w ≤ f j)).card =
      ((Finset.range n).filter (fun j => w ≤ g j)).card := by
    intro w hw
    have hsplit : ∀ h : ℕ → ℕ, (∀ j, h j ≤ r) →
        ((Finset.range n).filter (fun j => w ≤ h j)).card =
        ∑ v ∈ (Finset.univ : Finset (Fin r)).filter (fun v => w ≤ v.val + 1),
          ((Finset.range n).filter (fun j => h j = v.val + 1)).card := by
      intro h hh
      rw [← Finset.card_biUnion]
      · congr 1
        ext j
        simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
        constructor
        · intro ⟨hjn, hge⟩
          have hle := hh j
          refine ⟨⟨h j - 1, by omega⟩, ?_, hjn, ?_⟩ <;> dsimp only <;> omega
        · rintro ⟨v, hv, hjn, heq⟩
          exact ⟨hjn, by omega⟩
      · intro v₁ _ v₂ _ hne
        refine Finset.disjoint_left.mpr fun j hj₁ hj₂ => hne ?_
        have h1 := (Finset.mem_filter.mp hj₁).2
        have h2 := (Finset.mem_filter.mp hj₂).2
        ext; omega
    rw [hsplit f hf_le, hsplit g hg_le]
    exact Finset.sum_congr rfl fun v _ => hcnt v
  have hge_iff : ∀ (h : ℕ → ℕ), Antitone h → (∀ j ≥ n, h j = 0) →
      ∀ (j w : ℕ), 1 ≤ w → (w ≤ h j ↔ j < ((Finset.range n).filter (fun t => w ≤ h t)).card) := by
    intro h hanti hzero j w hw
    constructor
    · intro hj
      have hjn : j < n := by
        by_contra hge
        have := hzero j (Nat.le_of_not_lt hge)
        omega
      have hsub : Finset.range (j + 1) ⊆ (Finset.range n).filter (fun t => w ≤ h t) := by
        intro t ht
        rw [Finset.mem_range] at ht
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), le_trans hj (hanti (by omega))⟩
      have := Finset.card_le_card hsub
      rw [Finset.card_range] at this
      omega
    · intro hlt
      by_contra hnot
      have hsub : (Finset.range n).filter (fun t => w ≤ h t) ⊆ Finset.range j := by
        intro t ht
        rw [Finset.mem_filter] at ht
        rw [Finset.mem_range]
        by_contra hge
        have : h t ≤ h j := hanti (Nat.le_of_not_lt hge)
        omega
      have := Finset.card_le_card hsub
      rw [Finset.card_range] at this
      omega
  ext j
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hpos : 1 ≤ g j := by omega
    have h1 := (hge_iff g hg_anti hg_zero j (g j) hpos).mp le_rfl
    rw [← hge_card (g j) hpos] at h1
    have h2 := (hge_iff f hf_anti hf_zero j (g j) hpos).mpr h1
    omega
  · have hpos : 1 ≤ f j := by omega
    have h1 := (hge_iff f hf_anti hf_zero j (f j) hpos).mp le_rfl
    rw [hge_card (f j) hpos] at h1
    have h2 := (hge_iff g hg_anti hg_zero j (f j) hpos).mpr h1
    omega

private lemma oSeq_tail_antitone {n : ℕ} {h : ℕ → ℕ} (hh : IsOSequence n h) :
    let k := Nat.sqrt (2 * n) + 1
    Antitone (fun j => h (k + j)) := by
  intro k
  obtain ⟨Δ, hne, hΔ, hcard, hf⟩ := hh
  have hex : ∃ d₀ ∈ Finset.Icc 1 k, fVector Δ d₀ ≤ d₀ := by
    by_contra hno
    push Not at hno
    have hsum_ge : ∑ d ∈ Finset.Icc 1 k, (d + 1) ≤ ∑ d ∈ Finset.Icc 1 k, fVector Δ d :=
      Finset.sum_le_sum fun d hd => hno d hd
    have hsum_val : 2 * ∑ d ∈ Finset.Icc 1 k, (d + 1) = k * (k + 3) := by
      have : ∑ d ∈ Finset.Icc 1 k, (d + 1) = (∑ d ∈ Finset.range (k + 1), d) + k := by
        have h1 : Finset.range (k + 1) = insert 0 (Finset.Icc 1 k) := by
          ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
        rw [h1, Finset.sum_insert (by simp), zero_add, Finset.sum_add_distrib]
        simp
      rw [this, Nat.mul_add, mul_comm 2 (∑ d ∈ Finset.range (k + 1), d), Finset.sum_range_id_mul_two]
      rw [Nat.add_sub_cancel]
      ring
    have htot : 1 + ∑ d ∈ Finset.Icc 1 k, fVector Δ d ≤ n := by
      have h0 : fVector Δ 0 = 1 := fVector_zero hne hΔ
      have hsub : insert 0 (Finset.Icc 1 k) ⊆ Finset.range (max Δ.card (k + 1)) := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_Icc, Finset.mem_range] at hx ⊢
        omega
      have hsum_all : ∑ d ∈ Finset.range (max Δ.card (k + 1)), fVector Δ d = Δ.card := by
        have hsplit : Finset.range (max Δ.card (k + 1)) =
            Finset.range Δ.card ∪ (Finset.range (max Δ.card (k + 1)) \ Finset.range Δ.card) :=
          (Finset.union_sdiff_of_subset (Finset.range_mono (le_max_left _ _))).symm
        rw [hsplit, Finset.sum_union Finset.disjoint_sdiff, sum_fVector_eq_card hΔ]
        have hz : ∑ d ∈ Finset.range (max Δ.card (k + 1)) \ Finset.range Δ.card, fVector Δ d = 0 := by
          refine Finset.sum_eq_zero fun d hd => ?_
          rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hd
          exact fVector_eq_zero_of_ge_card hΔ (Nat.le_of_not_lt hd.2)
        rw [hz, add_zero]
      calc 1 + ∑ d ∈ Finset.Icc 1 k, fVector Δ d
          = fVector Δ 0 + ∑ d ∈ Finset.Icc 1 k, fVector Δ d := by rw [h0]
        _ = ∑ d ∈ insert 0 (Finset.Icc 1 k), fVector Δ d :=
            (Finset.sum_insert (by simp : (0 : ℕ) ∉ Finset.Icc 1 k)).symm
        _ ≤ ∑ d ∈ Finset.range (max Δ.card (k + 1)), fVector Δ d :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
        _ = Δ.card := hsum_all
        _ = n := hcard
    have hk_sq : 2 * n < k * k := Nat.lt_succ_sqrt (2 * n)
    have : k * k < k * (k + 3) := by nlinarith
    omega
  obtain ⟨d₀, hd₀_mem, hd₀_le⟩ := hex
  have hd₀_ge1 : 1 ≤ d₀ := (Finset.mem_Icc.mp hd₀_mem).1
  have hd₀_lek : d₀ ≤ k := (Finset.mem_Icc.mp hd₀_mem).2
  have hstep : ∀ j : ℕ, h (k + (j + 1)) ≤ h (k + j) := by
    intro j
    rw [hf, hf, show k + (j + 1) = (k + j) + 1 by omega]
    exact fVector_antitone_tail hΔ hd₀_ge1 hd₀_le (k + j) (by omega)
  exact antitone_nat_of_succ_le hstep

private lemma card_L_le_pow {n : ℕ} (_hn : 3 ≤ n) :
    L n ≤ (n + 1) ^ (Nat.sqrt (2 * n) + 1 + 2 * (Nat.sqrt n + 1)) := by
  set k := Nat.sqrt (2 * n) + 1
  set r := Nat.sqrt n + 1
  let Code := (Fin k → Fin (n + 1)) × (Fin r → Fin (n + 1)) × (Fin r → Fin (n + 1))
  have hcard_code : Fintype.card Code = (n + 1) ^ (k + 2 * r) := by
    simp only [Code, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  have hle_n : ∀ {h : ℕ → ℕ}, IsOSequence n h → ∀ i, h i ≤ n := by
    intro h ⟨Δ, _, _, hcard, hf⟩ i
    rw [hf i]
    unfold fVector
    have := Finset.card_filter_le Δ (fun m => m.degree = i)
    omega
  let enc : {h : ℕ → ℕ | IsOSequence n h} → Code := fun h =>
    (fun i => ⟨h.val i.val, Nat.lt_succ_of_le (hle_n h.property i.val)⟩,
     fun j => ⟨h.val (k + j.val), Nat.lt_succ_of_le (hle_n h.property (k + j.val))⟩,
     fun v => ⟨((Finset.range n).filter (fun j => h.val (k + r + j) = v.val + 1)).card,
       Nat.lt_succ_of_le (le_trans (Finset.card_filter_le _ _) (by rw [Finset.card_range]))⟩)
  have hinj : Function.Injective enc := by
    intro h₁ h₂ heq
    have hp1 : ∀ i : Fin k, h₁.val i.val = h₂.val i.val := fun i =>
      congrArg Fin.val (congrFun (congrArg Prod.fst heq) i)
    have hp2 : ∀ j : Fin r, h₁.val (k + j.val) = h₂.val (k + j.val) := fun j =>
      congrArg Fin.val (congrFun (congrArg (fun p => p.2.1) heq) j)
    have hp3 : ∀ v : Fin r,
        ((Finset.range n).filter (fun j => h₁.val (k + r + j) = v.val + 1)).card =
        ((Finset.range n).filter (fun j => h₂.val (k + r + j) = v.val + 1)).card := fun v =>
      congrArg Fin.val (congrFun (congrArg (fun p => p.2.2) heq) v)
    have htail_props : ∀ h : {h : ℕ → ℕ | IsOSequence n h},
        Antitone (fun j => h.val (k + r + j)) ∧
        (∀ j ≥ n, h.val (k + r + j) = 0) ∧
        (∀ j, h.val (k + r + j) ≤ r) := by
      intro ⟨h, hh⟩
      have hanti0 : Antitone (fun j => h (k + j)) := oSeq_tail_antitone hh
      have hanti : Antitone (fun j => h (k + r + j)) := fun a b hab => by
        simpa [Nat.add_assoc] using hanti0 (show r + a ≤ r + b by omega)
      obtain ⟨Δ, _, hΔ, hcard, hf⟩ := hh
      have hzero : ∀ j ≥ n, h (k + r + j) = 0 := fun j hj => by
        rw [hf]; exact fVector_eq_zero_of_ge_card hΔ (by omega)
      have hle_r : ∀ j, h (k + r + j) ≤ r := by
        intro j
        by_contra hgt
        have hge : r + 1 ≤ h (k + r + j) := by omega
        have hall : ∀ t ∈ Finset.range (r + 1), r + 1 ≤ h (k + t) := by
          intro t ht
          have ht_le : t ≤ r + j := by rw [Finset.mem_range] at ht; omega
          exact le_trans hge (by simpa [Nat.add_assoc] using hanti0 ht_le)
        have hsum_ge : (r + 1) * (r + 1) ≤ ∑ t ∈ Finset.range (r + 1), h (k + t) := by
          calc (r + 1) * (r + 1) = ∑ _t ∈ Finset.range (r + 1), (r + 1) := by simp
            _ ≤ ∑ t ∈ Finset.range (r + 1), h (k + t) := Finset.sum_le_sum hall
        have hsum_le : ∑ t ∈ Finset.range (r + 1), h (k + t) ≤ n := by
          have hsub : (Finset.range (r + 1)).image (fun t => k + t) ⊆
              Finset.range (max n (k + r + 1)) := by
            intro x hx
            obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
            rw [Finset.mem_range] at ht ⊢; omega
          have hsum_all : ∑ x ∈ Finset.range (max n (k + r + 1)), h x = n := by
            have hsplit : Finset.range (max n (k + r + 1)) =
                Finset.range n ∪ (Finset.range (max n (k + r + 1)) \ Finset.range n) :=
              (Finset.union_sdiff_of_subset (Finset.range_mono (le_max_left _ _))).symm
            rw [hsplit, Finset.sum_union Finset.disjoint_sdiff]
            have h1 : ∑ x ∈ Finset.range n, h x = n := by
              calc ∑ x ∈ Finset.range n, h x
                  = ∑ x ∈ Finset.range Δ.card, fVector Δ x := by
                    rw [hcard]
                    exact Finset.sum_congr rfl fun x _ => hf x
                _ = Δ.card := sum_fVector_eq_card hΔ
                _ = n := hcard
            have h2 : ∑ x ∈ Finset.range (max n (k + r + 1)) \ Finset.range n, h x = 0 := by
              refine Finset.sum_eq_zero fun x hx => ?_
              rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hx
              rw [hf]; exact fVector_eq_zero_of_ge_card hΔ (by omega)
            rw [h1, h2, add_zero]
          rw [← hsum_all, ← Finset.sum_image (f := h) (g := fun t => k + t)
            (fun a _ b _ hab => by dsimp only at hab; omega)]
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
        have hr_sq : n < r * r := Nat.lt_succ_sqrt n
        have : r * r < (r + 1) * (r + 1) := by nlinarith
        omega
      exact ⟨hanti, hzero, hle_r⟩
    obtain ⟨ha1, hz1, hl1⟩ := htail_props h₁
    obtain ⟨ha2, hz2, hl2⟩ := htail_props h₂
    have htail_eq : (fun j => h₁.val (k + r + j)) = (fun j => h₂.val (k + r + j)) :=
      antitone_eq_of_counts_eq ha1 ha2 hz1 hz2 hl1 hl2 hp3
    apply Subtype.ext
    ext i
    by_cases hi1 : i < k
    · exact hp1 ⟨i, hi1⟩
    · by_cases hi2 : i < k + r
      · have := hp2 ⟨i - k, by omega⟩
        simpa [Nat.add_sub_of_le (Nat.le_of_not_lt hi1)] using this
      · have := congrFun htail_eq (i - (k + r))
        simpa [Nat.add_sub_of_le (Nat.le_of_not_lt hi2)] using this
  have hfin : {h : ℕ → ℕ | IsOSequence n h}.Finite := Finite.of_injective enc hinj
  let _ : Fintype {h : ℕ → ℕ | IsOSequence n h} := hfin.fintype
  unfold L
  rw [Set.ncard_eq_toFinset_card' {h : ℕ → ℕ | IsOSequence n h}, Set.toFinset_card]
  calc Fintype.card {h : ℕ → ℕ | IsOSequence n h}
      ≤ Fintype.card Code := Fintype.card_le_of_injective enc hinj
    _ = (n + 1) ^ (k + 2 * r) := hcard_code

private lemma upper_bound {n : ℕ} (hn : 2 < n) :
    (L n : ℝ) ≤ Real.exp (14 * Real.sqrt n * Real.log n) := by
  have h3 : 3 ≤ n := by omega
  set k := Nat.sqrt (2 * n) + 1
  set r := Nat.sqrt n + 1
  have hk_le : (k : ℝ) ≤ 2 * Real.sqrt n + 1 := by
    have hsq : (Nat.sqrt (2 * n) : ℝ) ^ 2 ≤ (2 * n : ℝ) := by
      have := Nat.sqrt_le (2 * n)
      exact_mod_cast (by nlinarith : Nat.sqrt (2 * n) ^ 2 ≤ 2 * n)
    have h1 : (Nat.sqrt (2 * n) : ℝ) ≤ 2 * Real.sqrt n := by
      have hs : 0 ≤ Real.sqrt n := Real.sqrt_nonneg n
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ n by positivity)]
    push_cast [k]; linarith
  have hr_le : (r : ℝ) ≤ Real.sqrt n + 1 := by
    have hsq : (Nat.sqrt n : ℝ) ^ 2 ≤ (n : ℝ) := by
      have := Nat.sqrt_le n
      exact_mod_cast (by nlinarith : Nat.sqrt n ^ 2 ≤ n)
    have h1 : (Nat.sqrt n : ℝ) ≤ Real.sqrt n := by
      have hs : 0 ≤ Real.sqrt n := Real.sqrt_nonneg n
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ n by positivity)]
    push_cast [r]; linarith
  have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt n := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    exact_mod_cast (by omega : 1 ≤ n)
  have hexp_le : ((k + 2 * r : ℕ) : ℝ) ≤ 7 * Real.sqrt n := by
    push_cast
    nlinarith
  have hn1_le : (n : ℝ) + 1 ≤ (n : ℝ) ^ 2 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast h3
    nlinarith
  have hlog_le : Real.log ((n : ℝ) + 1) ≤ 2 * Real.log (n : ℝ) := by
    have h1 : Real.log ((n : ℝ) + 1) ≤ Real.log ((n : ℝ) ^ 2) :=
      Real.log_le_log (by positivity) hn1_le
    rw [Real.log_pow] at h1
    simpa using h1
  have hlog_pos : 0 ≤ Real.log (n : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hL_le : (L n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ (k + 2 * r) := by
    exact_mod_cast card_L_le_pow h3
  have hpow_eq : ((n + 1 : ℕ) : ℝ) ^ (k + 2 * r) =
      Real.exp (((k + 2 * r : ℕ) : ℝ) * Real.log ((n : ℝ) + 1)) := by
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 by push_cast; ring,
      ← Real.rpow_natCast, Real.rpow_def_of_pos hpos, mul_comm]
  calc (L n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ (k + 2 * r) := hL_le
    _ = Real.exp (((k + 2 * r : ℕ) : ℝ) * Real.log ((n : ℝ) + 1)) := hpow_eq
    _ ≤ Real.exp (14 * Real.sqrt n * Real.log n) := by
        apply Real.exp_le_exp.mpr
        nlinarith [Real.log_nonneg (show (1 : ℝ) ≤ (n : ℝ) + 1 by linarith)]

end OMA.P_arxiv_1810_07326

theorem OMA.solution : type_of% @OMA.S_arxiv_1810_07326.main :=
  ⟨Real.log 2 / 4, 14, by positivity [Real.log_pos one_lt_two], by norm_num,
    fun _ hn => ⟨OMA.P_arxiv_1810_07326.lower_bound hn, OMA.P_arxiv_1810_07326.upper_bound hn⟩⟩
