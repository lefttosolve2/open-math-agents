import OMAReductions.R_mo_114646_R2

/-!
# Upper bound on triangulations of a convex n-gon

Proves `OMA.R_mo_114646_R2.H1`: any finite family `S` of triangulations of a convex `n`-gon
(`n ≥ 3`) satisfies `S.card ≤ catalan (n - 2)`.

By strong induction on `n`:
1. Any pairwise non-crossing set of diagonals of an `m`-gon (`m ≥ 3`) has cardinality at most
   `m - 3`, proved by splitting along an arbitrary diagonal.
2. For `n ≥ 4` and any triangulation `T`, let `k = max ({1} ∪ {b | (0, b) ∈ T})`. No diagonal
   of `T` crosses `(0, k)` or extends past `k` from `0`, so every diagonal lies in `{0, …, k}`
   or `{k, …, n - 1}`. Cardinality forces `(0, k) ∈ T` iff `2 ≤ k`, `(k, n - 1) ∈ T` iff
   `k ≤ n - 3`, and the two residual parts to be triangulations of a `(k + 1)`-gon and an
   `(n - k)`-gon (or empty at the degenerate ends `k = 1` and `k = n - 2`).
3. Partitioning `S` by `k ∈ {1, …, n - 2}` and injecting each piece into pairs of left and
   right sub-triangulations yields `S.card ≤ ∑ j < n - 2, catalan j * catalan (n - 3 - j) =
   catalan (n - 2)`.
-/

namespace OMA.Mo114646H1

open OMA.S_mo_114646 Finset

private lemma no_diagonal_three (d : ℕ × ℕ) : ¬ IsDiagonal 3 d := by
  rintro ⟨h1, h2, h3, h4⟩
  omega

private lemma cross_of_strictMonoOn {V : Set ℕ} {f : ℕ → ℕ} (hf : StrictMonoOn f V)
    {d e : ℕ × ℕ} (hd1 : d.1 ∈ V) (hd2 : d.2 ∈ V) (he1 : e.1 ∈ V) (he2 : e.2 ∈ V)
    (hc : Cross (f d.1, f d.2) (f e.1, f e.2)) : Cross d e := by
  have hlt : ∀ {x y}, x ∈ V → y ∈ V → f x < f y → x < y := fun hx hy hxy => by
    by_contra! hle
    exact (not_le_of_gt hxy) (hf.monotoneOn hy hx hle)
  rcases hc with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact Or.inl ⟨hlt hd1 he1 h1, hlt he1 hd2 h2, hlt hd2 he2 h3⟩
  · exact Or.inr ⟨hlt he1 hd1 h1, hlt hd1 he2 h2, hlt he2 hd2 h3⟩

/-- Any pairwise non-crossing set of diagonals of a convex `m`-gon has at most `m - 3` elements. -/
private theorem card_noncrossing_le :
    ∀ m : ℕ, 3 ≤ m → ∀ U : Finset (ℕ × ℕ),
      (∀ d ∈ U, IsDiagonal m d) → (∀ d ∈ U, ∀ e ∈ U, ¬ Cross d e) → U.card ≤ m - 3 := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm U hdiag hncr
    classical
    by_cases hU : U = ∅
    · simp [hU]
    obtain ⟨c, hcU⟩ := Finset.nonempty_iff_ne_empty.mpr hU
    rcases c with ⟨a, b⟩
    have hcab : IsDiagonal m (a, b) := hdiag (a, b) hcU
    obtain ⟨hab, hbm, hab1, hwrap⟩ := hcab
    change a < b at hab
    change b < m at hbm
    change a + 1 ≠ b at hab1
    change ¬ (a = 0 ∧ b = m - 1) at hwrap
    set U' := U.erase (a, b)
    set UL := U'.filter (fun d => a ≤ d.1 ∧ d.2 ≤ b)
    set UR := U'.filter (fun d => ¬ (a ≤ d.1 ∧ d.2 ≤ b))
    have hpart : U'.card = UL.card + UR.card := by
      have hunion : UL ∪ UR = U' := by
        ext x; simp only [UL, UR, Finset.mem_union, Finset.mem_filter]; tauto
      have hdisj : Disjoint UL UR := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        exact (Finset.mem_filter.mp hx2).2 (Finset.mem_filter.mp hx1).2
      rw [← hunion, Finset.card_union_of_disjoint hdisj]
    have hUcard : U.card = U'.card + 1 := (Finset.card_erase_add_one hcU).symm
    -- Left side: vertices {a, ..., b}, size mL = b - a + 1
    set mL := b - a + 1
    have hmL3 : 3 ≤ mL := by omega
    have hmLlt : mL < m := by omega
    let gL : ℕ × ℕ → ℕ × ℕ := fun d => (d.1 - a, d.2 - a)
    have hgL_inj : Set.InjOn gL (UL : Set (ℕ × ℕ)) := by
      intro d hd e he hEq
      have hd' := (Finset.mem_filter.mp hd).2
      have he' := (Finset.mem_filter.mp he).2
      have hdd := hdiag d (Finset.mem_of_mem_erase (Finset.mem_filter.mp hd).1)
      have hed := hdiag e (Finset.mem_of_mem_erase (Finset.mem_filter.mp he).1)
      have hd12 : d.1 < d.2 := hdd.1
      have he12 : e.1 < e.2 := hed.1
      simp only [gL, Prod.mk.injEq] at hEq
      exact Prod.ext (by omega) (by omega)
    have hUL_le : UL.card ≤ mL - 3 := by
      rw [← Finset.card_image_of_injOn hgL_inj]
      apply ih mL hmLlt hmL3 (UL.image gL)
      · intro x hx
        obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hx
        have hmem := Finset.mem_filter.mp hd
        have hdne : d ≠ (a, b) := Finset.ne_of_mem_erase hmem.1
        have hdd := hdiag d (Finset.mem_of_mem_erase hmem.1)
        have h12 : d.1 < d.2 := hdd.1
        have hne1 : d.1 + 1 ≠ d.2 := hdd.2.2.1
        dsimp only [gL]
        refine ⟨by omega, by omega, by omega, ?_⟩
        rintro ⟨h1, h2⟩
        apply hdne
        exact Prod.ext (by omega) (by omega)
      · intro x hx y hy hcr
        obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hy
        have hdm := Finset.mem_filter.mp hd
        have hem := Finset.mem_filter.mp he
        have hdd := hdiag d (Finset.mem_of_mem_erase hdm.1)
        have hed := hdiag e (Finset.mem_of_mem_erase hem.1)
        have hd12 : d.1 < d.2 := hdd.1
        have he12 : e.1 < e.2 := hed.1
        have hsm : StrictMonoOn (fun z => z - a) {z : ℕ | a ≤ z} := by
          intro p hp q _ hpq; change a ≤ p at hp; dsimp only; omega
        exact hncr d (Finset.mem_of_mem_erase hdm.1) e (Finset.mem_of_mem_erase hem.1)
          (cross_of_strictMonoOn hsm hdm.2.1 (by show a ≤ d.2; omega) hem.2.1 (by show a ≤ e.2; omega) hcr)
    -- Right side: vertices {0, ..., a} ∪ {b, ..., m-1}, size mR = m - (b - a - 1)
    set mR := m - (b - a - 1)
    have hmR3 : 3 ≤ mR := by omega
    have hmRlt : mR < m := by omega
    let j : ℕ → ℕ := fun z => if z ≤ a then z else z - (b - a - 1)
    let gR : ℕ × ℕ → ℕ × ℕ := fun d => (j d.1, j d.2)
    have hO : ∀ d ∈ UR, (d.1 ≤ a ∨ b ≤ d.1) ∧ (d.2 ≤ a ∨ b ≤ d.2) := by
      intro d hd
      have hmem := Finset.mem_filter.mp hd
      have hdd := hdiag d (Finset.mem_of_mem_erase hmem.1)
      have hnc := hncr (a, b) hcU d (Finset.mem_of_mem_erase hmem.1)
      have hnot := hmem.2
      change ¬ ((a < d.1 ∧ d.1 < b ∧ b < d.2) ∨ (d.1 < a ∧ a < d.2 ∧ d.2 < b)) at hnc
      have h12 : d.1 < d.2 := hdd.1
      omega
    have hj_mono : StrictMonoOn j {z : ℕ | z ≤ a ∨ b ≤ z} := by
      intro p hp q hq hpq
      change p ≤ a ∨ b ≤ p at hp
      change q ≤ a ∨ b ≤ q at hq
      dsimp only [j]
      split_ifs <;> omega
    have hgR_inj : Set.InjOn gR (UR : Set (ℕ × ℕ)) := by
      intro d hd e he hEq
      have hdO := hO d hd
      have heO := hO e he
      simp only [gR, Prod.mk.injEq] at hEq
      exact Prod.ext (hj_mono.injOn hdO.1 heO.1 hEq.1) (hj_mono.injOn hdO.2 heO.2 hEq.2)
    have hUR_le : UR.card ≤ mR - 3 := by
      rw [← Finset.card_image_of_injOn hgR_inj]
      apply ih mR hmRlt hmR3 (UR.image gR)
      · intro x hx
        obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hx
        have hmem := Finset.mem_filter.mp hd
        have hdne : d ≠ (a, b) := Finset.ne_of_mem_erase hmem.1
        have hdd := hdiag d (Finset.mem_of_mem_erase hmem.1)
        have hdO := hO d hd
        have h12 : d.1 < d.2 := hdd.1
        have h2m : d.2 < m := hdd.2.1
        have hne1 : d.1 + 1 ≠ d.2 := hdd.2.2.1
        have hnw : ¬ (d.1 = 0 ∧ d.2 = m - 1) := hdd.2.2.2
        have hjlt : j d.1 < j d.2 := hj_mono hdO.1 hdO.2 h12
        refine ⟨hjlt, ?_, ?_, ?_⟩
        · dsimp only [gR, j]; split_ifs <;> omega
        · dsimp only [gR, j]
          split_ifs with h1 h2
          · omega
          · intro heq
            have : d.1 = a ∧ d.2 = b := by omega
            exact hdne (Prod.ext this.1 this.2)
          · omega
          · omega
        · dsimp only [gR, j]
          rintro ⟨h1, h2⟩
          split_ifs at h1 h2 <;> omega
      · intro x hx y hy hcr
        obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hy
        have hdm := Finset.mem_filter.mp hd
        have hem := Finset.mem_filter.mp he
        have hdO := hO d hd
        have heO := hO e he
        exact hncr d (Finset.mem_of_mem_erase hdm.1) e (Finset.mem_of_mem_erase hem.1)
          (cross_of_strictMonoOn hj_mono hdO.1 hdO.2 heO.1 heO.2 hcr)
    omega

/-- The apex vertex `k ∈ {1, ..., n - 2}` forming the base triangle `(0, k, n - 1)`. -/
private def apex (T : Finset (ℕ × ℕ)) : ℕ :=
  (insert 1 ((T.filter (fun d => d.1 = 0)).image Prod.snd)).max' (Finset.insert_nonempty _ _)

private def leftPart (k : ℕ) (T : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
  T.filter (fun d => d.2 ≤ k ∧ d ≠ (0, k))

private def rightRaw (n k : ℕ) (T : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
  T.filter (fun d => k ≤ d.1 ∧ d ≠ (k, n - 1))

private def rightPart (n k : ℕ) (T : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
  (rightRaw n k T).image (fun d => (d.1 - k, d.2 - k))

private lemma apex_bounds {n : ℕ} (hn : 4 ≤ n) {T : Finset (ℕ × ℕ)} (hT : IsTriangulation n T) :
    1 ≤ apex T ∧ apex T ≤ n - 2 ∧ (2 ≤ apex T → (0, apex T) ∈ T) := by
  set S0 := insert 1 ((T.filter (fun d => d.1 = 0)).image Prod.snd)
  have h1 : 1 ≤ apex T := Finset.le_max' S0 1 (Finset.mem_insert_self _ _)
  have hle : apex T ≤ n - 2 := by
    apply Finset.max'_le
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy'
    · omega
    · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hy'
      have hdm := Finset.mem_filter.mp hd
      have hdd := hT.2.1 d hdm.1
      have h0 : d.1 = 0 := hdm.2
      have hlt : d.2 < n := hdd.2.1
      have hnw : ¬ (d.1 = 0 ∧ d.2 = n - 1) := hdd.2.2.2
      omega
  refine ⟨h1, hle, fun h2 => ?_⟩
  have hmem := Finset.max'_mem S0 (Finset.insert_nonempty _ _)
  rcases Finset.mem_insert.mp hmem with h | h
  · change apex T = 1 at h; omega
  · obtain ⟨d, hd, hdeq⟩ := Finset.mem_image.mp h
    have hdm := Finset.mem_filter.mp hd
    have hpair : d = (0, apex T) := Prod.ext hdm.2 hdeq
    exact hpair ▸ hdm.1

private lemma split_by_apex {n : ℕ} (hn : 4 ≤ n) {T : Finset (ℕ × ℕ)} (hT : IsTriangulation n T)
    {d : ℕ × ℕ} (hd : d ∈ T) : d.2 ≤ apex T ∨ apex T ≤ d.1 := by
  set k := apex T
  have hdd := hT.2.1 d hd
  have h12 : d.1 < d.2 := hdd.1
  have hne1 : d.1 + 1 ≠ d.2 := hdd.2.2.1
  have ⟨hk1, _, hkmem⟩ := apex_bounds hn hT
  by_cases hd0 : d.1 = 0
  · left
    have hmem : d.2 ∈ insert 1 ((T.filter (fun e => e.1 = 0)).image Prod.snd) :=
      Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨d, Finset.mem_filter.mpr ⟨hd, hd0⟩, rfl⟩)
    exact Finset.le_max' _ _ hmem
  · by_cases hk2 : 2 ≤ k
    · have h0k : (0, k) ∈ T := hkmem hk2
      have hnc := hT.2.2 (0, k) h0k d hd
      change ¬ ((0 < d.1 ∧ d.1 < k ∧ k < d.2) ∨ (d.1 < 0 ∧ 0 < d.2 ∧ d.2 < k)) at hnc
      omega
    · omega

private lemma decompose_triangulation {n : ℕ} (hn : 4 ≤ n) {T : Finset (ℕ × ℕ)}
    (hT : IsTriangulation n T) :
    let k := apex T
    ((2 ≤ k → IsTriangulation (k + 1) (leftPart k T)) ∧ (k = 1 → leftPart k T = ∅)) ∧
    ((k ≤ n - 3 → IsTriangulation (n - k) (rightPart n k T)) ∧ (k = n - 2 → rightPart n k T = ∅)) ∧
    (∀ d, d ∈ T ↔ d ∈ leftPart k T ∨ (2 ≤ k ∧ d = (0, k)) ∨ (k ≤ n - 3 ∧ d = (k, n - 1)) ∨
      (k ≤ d.1 ∧ k ≤ d.2 ∧ (d.1 - k, d.2 - k) ∈ rightPart n k T)) := by
  classical
  dsimp only
  set k := apex T
  obtain ⟨hk1, hkn2, hkmem⟩ := apex_bounds hn hT
  -- Left part properties
  have hL_empty : k = 1 → leftPart k T = ∅ := by
    intro hk
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro d hd
    have hdm := Finset.mem_filter.mp hd
    obtain ⟨h1, _, h3, _⟩ := hT.2.1 d hdm.1
    omega
  have hL_diag : 2 ≤ k → ∀ d ∈ leftPart k T, IsDiagonal (k + 1) d := by
    intro hk2 d hd
    have hdm := Finset.mem_filter.mp hd
    obtain ⟨h1, _, h3, _⟩ := hT.2.1 d hdm.1
    refine ⟨h1, by omega, h3, ?_⟩
    rintro ⟨ha, hb⟩
    exact hdm.2.2 (Prod.ext ha (by omega))
  have hL_ncr : ∀ d ∈ leftPart k T, ∀ e ∈ leftPart k T, ¬ Cross d e := fun d hd e he =>
    hT.2.2 d (Finset.mem_filter.mp hd).1 e (Finset.mem_filter.mp he).1
  have hL_card : (leftPart k T).card ≤ if 2 ≤ k then k - 2 else 0 := by
    split_ifs with hk2
    · have := card_noncrossing_le (k + 1) (by omega) (leftPart k T) (hL_diag hk2) hL_ncr
      omega
    · rw [hL_empty (by omega)]; simp
  -- Right part properties
  have hR_raw_empty : k = n - 2 → rightRaw n k T = ∅ := by
    intro hk
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro d hd
    have hdm := Finset.mem_filter.mp hd
    obtain ⟨h1, h2, h3, _⟩ := hT.2.1 d hdm.1
    omega
  have hR_empty : k = n - 2 → rightPart n k T = ∅ := fun hk => by
    simp [rightPart, hR_raw_empty hk]
  have hR_inj : Set.InjOn (fun d : ℕ × ℕ => (d.1 - k, d.2 - k)) (rightRaw n k T : Set (ℕ × ℕ)) := by
    intro d hd e he hEq
    have hd1 := (Finset.mem_filter.mp hd).2.1
    have he1 := (Finset.mem_filter.mp he).2.1
    obtain ⟨hdlt, _, _, _⟩ := hT.2.1 d (Finset.mem_filter.mp hd).1
    obtain ⟨helt, _, _, _⟩ := hT.2.1 e (Finset.mem_filter.mp he).1
    simp only [Prod.mk.injEq] at hEq
    exact Prod.ext (by omega) (by omega)
  have hR_card_eq : (rightPart n k T).card = (rightRaw n k T).card :=
    Finset.card_image_of_injOn hR_inj
  have hR_diag : k ≤ n - 3 → ∀ x ∈ rightPart n k T, IsDiagonal (n - k) x := by
    intro hkn3 x hx
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hx
    have hdm := Finset.mem_filter.mp hd
    obtain ⟨h1, h2, h3, _⟩ := hT.2.1 d hdm.1
    refine ⟨by omega, by omega, by omega, ?_⟩
    rintro ⟨ha, hb⟩
    exact hdm.2.2 (Prod.ext (by omega) (by omega))
  have hR_ncr : ∀ x ∈ rightPart n k T, ∀ y ∈ rightPart n k T, ¬ Cross x y := by
    intro x hx y hy hcr
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hy
    have hdm := Finset.mem_filter.mp hd
    have hem := Finset.mem_filter.mp he
    obtain ⟨hdlt, _, _, _⟩ := hT.2.1 d hdm.1
    obtain ⟨helt, _, _, _⟩ := hT.2.1 e hem.1
    have hsm : StrictMonoOn (fun z => z - k) {z : ℕ | k ≤ z} := by
      intro p hp q _ hpq; change k ≤ p at hp; dsimp only; omega
    exact hT.2.2 d hdm.1 e hem.1
      (cross_of_strictMonoOn hsm hdm.2.1 (by show k ≤ d.2; omega) hem.2.1 (by show k ≤ e.2; omega) hcr)
  have hR_card : (rightRaw n k T).card ≤ if k ≤ n - 3 then n - k - 3 else 0 := by
    rw [← hR_card_eq]
    split_ifs with hkn3
    · exact card_noncrossing_le (n - k) (by omega) (rightPart n k T) (hR_diag hkn3) hR_ncr
    · rw [hR_empty (by omega)]; simp
  -- Partition T into 4 disjoint parts: leftPart, {(0,k)} ∩ T, {(k,n-1)} ∩ T, rightRaw
  set B1 := T.filter (fun d => d = (0, k))
  set B2 := T.filter (fun d => d = (k, n - 1))
  have hB1_le : B1.card ≤ if 2 ≤ k then 1 else 0 := by
    split_ifs with hk2
    · exact (Finset.card_le_card (show B1 ⊆ {(0, k)} by
        intro d hd; simp [(Finset.mem_filter.mp hd).2])).trans (by simp)
    · have : B1 = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun d hd => by
        have hdm := Finset.mem_filter.mp hd
        have hdd := hT.2.1 d hdm.1
        rw [hdm.2] at hdd
        obtain ⟨_, _, h3, _⟩ := hdd
        dsimp only at h3; omega
      simp [this]
  have hB2_le : B2.card ≤ if k ≤ n - 3 then 1 else 0 := by
    split_ifs with hkn3
    · exact (Finset.card_le_card (show B2 ⊆ {(k, n - 1)} by
        intro d hd; simp [(Finset.mem_filter.mp hd).2])).trans (by simp)
    · have : B2 = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun d hd => by
        have hdm := Finset.mem_filter.mp hd
        have hdd := hT.2.1 d hdm.1
        rw [hdm.2] at hdd
        obtain ⟨_, _, h3, _⟩ := hdd
        dsimp only at h3; omega
      simp [this]
  have hcover : T ⊆ leftPart k T ∪ B1 ∪ B2 ∪ rightRaw n k T := by
    intro d hd
    have hsp := split_by_apex hn hT hd
    simp only [Finset.mem_union, leftPart, B1, B2, rightRaw, Finset.mem_filter]
    rcases hsp with hle | hge
    · by_cases h0k : d = (0, k)
      · exact Or.inl (Or.inl (Or.inr ⟨hd, h0k⟩))
      · exact Or.inl (Or.inl (Or.inl ⟨hd, hle, h0k⟩))
    · by_cases hkn : d = (k, n - 1)
      · exact Or.inl (Or.inr ⟨hd, hkn⟩)
      · exact Or.inr ⟨hd, hge, hkn⟩
  have hT_le : T.card ≤ (leftPart k T).card + B1.card + B2.card + (rightRaw n k T).card := by
    calc T.card ≤ (leftPart k T ∪ B1 ∪ B2 ∪ rightRaw n k T).card := Finset.card_le_card hcover
      _ ≤ (leftPart k T ∪ B1 ∪ B2).card + (rightRaw n k T).card := Finset.card_union_le _ _
      _ ≤ (leftPart k T ∪ B1).card + B2.card + (rightRaw n k T).card := by
        linarith [Finset.card_union_le (leftPart k T ∪ B1) B2]
      _ ≤ (leftPart k T).card + B1.card + B2.card + (rightRaw n k T).card := by
        linarith [Finset.card_union_le (leftPart k T) B1]
  have hT_eq : T.card = n - 3 := hT.1
  -- All four bounds must be tight!
  have hL_tight : 2 ≤ k → (leftPart k T).card = k - 2 := fun hk2 => by
    by_cases hkn3 : k ≤ n - 3 <;>
      simp only [hk2, hkn3, ↓reduceIte] at hL_card hB1_le hR_card hB2_le <;> omega
  have hR_tight : k ≤ n - 3 → (rightPart n k T).card = n - k - 3 := fun hkn3 => by
    rw [hR_card_eq]
    by_cases hk2 : 2 ≤ k <;>
      simp only [hk2, hkn3, ↓reduceIte] at hL_card hB1_le hR_card hB2_le <;> omega
  have hB2_tight : k ≤ n - 3 → (k, n - 1) ∈ T := fun hkn3 => by
    have hB2_pos : 0 < B2.card := by
      by_cases hk2 : 2 ≤ k <;>
        simp only [hk2, hkn3, ↓reduceIte] at hL_card hB1_le hR_card hB2_le <;> omega
    obtain ⟨d, hd⟩ := Finset.card_pos.mp hB2_pos
    have hdm := Finset.mem_filter.mp hd
    exact hdm.2 ▸ hdm.1
  refine ⟨⟨fun hk2 => ⟨by rw [hL_tight hk2]; omega, hL_diag hk2, hL_ncr⟩, hL_empty⟩,
    ⟨fun hkn3 => ⟨hR_tight hkn3, hR_diag hkn3, hR_ncr⟩, hR_empty⟩, ?_⟩
  intro d
  constructor
  · intro hd
    have hsp := split_by_apex hn hT hd
    obtain ⟨hd1, hd2, hd3, _⟩ := hT.2.1 d hd
    rcases hsp with hle | hge
    · by_cases h0k : d = (0, k)
      · right; left; subst h0k; dsimp only at hd3; exact ⟨by omega, rfl⟩
      · left; exact Finset.mem_filter.mpr ⟨hd, hle, h0k⟩
    · by_cases hkn : d = (k, n - 1)
      · right; right; left; subst hkn; dsimp only at hd3; exact ⟨by omega, rfl⟩
      · right; right; right
        exact ⟨hge, by omega, Finset.mem_image.mpr ⟨d, Finset.mem_filter.mpr ⟨hd, hge, hkn⟩, rfl⟩⟩
  · rintro (hL | ⟨hk2, rfl⟩ | ⟨hkn3, rfl⟩ | ⟨hge1, hge2, hR⟩)
    · exact (Finset.mem_filter.mp hL).1
    · exact hkmem hk2
    · exact hB2_tight hkn3
    · obtain ⟨e, he, hEq⟩ := Finset.mem_image.mp hR
      have hem := Finset.mem_filter.mp he
      have he1 := hem.2.1
      obtain ⟨helt, _, _, _⟩ := hT.2.1 e hem.1
      simp only [Prod.mk.injEq] at hEq
      have hde : d = e := Prod.ext (by omega) (by omega)
      exact hde ▸ hem.1

private lemma catalan_succ_sum (m : ℕ) :
    catalan (m + 1) = ∑ j ∈ Finset.range (m + 1), catalan j * catalan (m - j) := by
  rw [catalan_succ', Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => catalan i * catalan j) m]

private theorem card_triangulations_le :
    ∀ n : ℕ, 3 ≤ n → ∀ S : Finset (Finset (ℕ × ℕ)),
      (∀ T ∈ S, IsTriangulation n T) → S.card ≤ catalan (n - 2) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn S hS
    classical
    by_cases hn3 : n = 3
    · subst hn3
      have hsub : S ⊆ {∅} := by
        intro T hT
        have htri := hS T hT
        have : T.card = 0 := by simpa using htri.1
        simp [Finset.card_eq_zero.mp this]
      calc S.card ≤ ({∅} : Finset (Finset (ℕ × ℕ))).card := Finset.card_le_card hsub
        _ = 1 := by simp
        _ = catalan 1 := by simp [catalan_one]
    have hn4 : 4 ≤ n := by omega
    have hmap : ∀ T ∈ S, apex T - 1 ∈ Finset.range (n - 2) := by
      intro T hT
      have ⟨h1, h2, _⟩ := apex_bounds hn4 (hS T hT)
      exact Finset.mem_range.mpr (by omega)
    rw [Finset.card_eq_sum_card_fiberwise hmap]
    have hcat : catalan (n - 2) = ∑ j ∈ Finset.range (n - 2), catalan j * catalan (n - 3 - j) := by
      have h := catalan_succ_sum (n - 3)
      rwa [show n - 3 + 1 = n - 2 by omega] at h
    rw [hcat]
    apply Finset.sum_le_sum
    intro j hj
    have hjlt : j < n - 2 := Finset.mem_range.mp hj
    set k := j + 1
    set Sk := S.filter (fun T => apex T - 1 = j)
    have hSk_apex : ∀ T ∈ Sk, apex T = k := by
      intro T hT
      have hTm := Finset.mem_filter.mp hT
      have ⟨h1, _, _⟩ := apex_bounds hn4 (hS T hTm.1)
      omega
    set SL := Sk.image (leftPart k)
    set SR := Sk.image (rightPart n k)
    have hinj : Set.InjOn (fun T => (leftPart k T, rightPart n k T)) (Sk : Set (Finset (ℕ × ℕ))) := by
      intro T1 hT1 T2 hT2 hEq
      simp only [Prod.mk.injEq] at hEq
      have ha1 := hSk_apex T1 hT1
      have ha2 := hSk_apex T2 hT2
      have hd1 := (decompose_triangulation hn4 (hS T1 (Finset.mem_filter.mp hT1).1)).2.2
      have hd2 := (decompose_triangulation hn4 (hS T2 (Finset.mem_filter.mp hT2).1)).2.2
      rw [ha1] at hd1
      rw [ha2] at hd2
      ext d
      rw [hd1 d, hd2 d, hEq.1, hEq.2]
    have hprod_le : Sk.card ≤ SL.card * SR.card := by
      rw [← Finset.card_product]
      exact Finset.card_le_card_of_injOn (fun T => (leftPart k T, rightPart n k T))
        (fun T hT => Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hT, Finset.mem_image_of_mem _ hT⟩)
        hinj
    have hSL_le : SL.card ≤ catalan j := by
      by_cases hk2 : 2 ≤ k
      · have h := ih (k + 1) (by omega) (by omega) SL (fun L hL => by
          obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hL
          have ha := hSk_apex T hT
          have hd := (decompose_triangulation hn4 (hS T (Finset.mem_filter.mp hT).1)).1.1
          rw [ha] at hd
          exact hd hk2)
        simpa [k] using h
      · have hj0 : j = 0 := by omega
        have hk1 : k = 1 := by omega
        have hsub : SL ⊆ {∅} := by
          intro L hL
          obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hL
          have ha := hSk_apex T hT
          have hd := (decompose_triangulation hn4 (hS T (Finset.mem_filter.mp hT).1)).1.2
          rw [ha] at hd
          simp [hd hk1]
        calc SL.card ≤ ({∅} : Finset (Finset (ℕ × ℕ))).card := Finset.card_le_card hsub
          _ = 1 := by simp
          _ = catalan j := by rw [hj0, catalan_zero]
    have hSR_le : SR.card ≤ catalan (n - 3 - j) := by
      by_cases hkn3 : k ≤ n - 3
      · have h := ih (n - k) (by omega) (by omega) SR (fun R hR => by
          obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hR
          have ha := hSk_apex T hT
          have hd := (decompose_triangulation hn4 (hS T (Finset.mem_filter.mp hT).1)).2.1.1
          rw [ha] at hd
          exact hd hkn3)
        simpa [show n - k - 2 = n - 3 - j by omega] using h
      · have hkn2 : k = n - 2 := by omega
        have hsub : SR ⊆ {∅} := by
          intro R hR
          obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hR
          have ha := hSk_apex T hT
          have hd := (decompose_triangulation hn4 (hS T (Finset.mem_filter.mp hT).1)).2.1.2
          rw [ha] at hd
          simp [hd hkn2]
        calc SR.card ≤ ({∅} : Finset (Finset (ℕ × ℕ))).card := Finset.card_le_card hsub
          _ = 1 := by simp
          _ = catalan (n - 3 - j) := by rw [show n - 3 - j = 0 by omega, catalan_zero]
    exact hprod_le.trans (Nat.mul_le_mul hSL_le hSR_le)

end OMA.Mo114646H1

theorem OMA.solution : OMA.R_mo_114646_R2.H1 :=
  OMA.Mo114646H1.card_triangulations_le
