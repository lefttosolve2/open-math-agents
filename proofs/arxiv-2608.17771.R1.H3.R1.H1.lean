import OMAReductions.R_arxiv_2608_17771_R1_H3_R1

-- Proof of OMA.R_arxiv_2608_17771_R1_H3_R1.H1:
-- Explicit polynomial attainment for the affine largest-intersection conjecture in degree >= 2.

open Finset MvPolynomial OMA.S_arxiv_2608_17771
open scoped Classical

/-! ### Part 1: Lexicographic order and cardinality of exponentBox -/

private lemma lexGreater_irrefl {m d : ℕ} (a : Exponents m d) : ¬ lexGreater a a := by
  rintro ⟨j, _, hj⟩
  exact lt_irrefl _ hj

private lemma lexGreater_trans {m d : ℕ} {a b c : Exponents m d}
    (hab : lexGreater a b) (hbc : lexGreater b c) : lexGreater a c := by
  rcases hab with ⟨j₁, heq₁, hlt₁⟩
  rcases hbc with ⟨j₂, heq₂, hlt₂⟩
  rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
  · refine ⟨j₁, fun i hi => ?_, ?_⟩
    · rw [heq₁ i hi, heq₂ i (lt_trans hi hlt)]
    · rw [← heq₂ j₁ hlt]
      exact hlt₁
  · refine ⟨j₁, fun i hi => (heq₁ i hi).trans (heq₂ i hi), lt_trans hlt₂ hlt₁⟩
  · refine ⟨j₂, fun i hi => ?_, ?_⟩
    · rw [heq₁ i (lt_trans hi hgt), heq₂ i hi]
    · rw [heq₁ j₂ hgt]
      exact hlt₂

private lemma lexGreater_trichotomy {m d : ℕ} (a b : Exponents m d) :
    lexGreater a b ∨ a = b ∨ lexGreater b a := by
  classical
  by_cases h : a = b
  · exact Or.inr (Or.inl h)
  · have hne : (univ.filter fun j : Fin m => a j ≠ b j).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      apply h
      funext j
      by_contra hj
      have : j ∈ univ.filter (fun j : Fin m => a j ≠ b j) := by simp [hj]
      rw [hempty] at this
      simp at this
    let j₀ := (univ.filter fun j : Fin m => a j ≠ b j).min' hne
    have hj₀_mem : j₀ ∈ univ.filter (fun j : Fin m => a j ≠ b j) := min'_mem _ hne
    have hj₀_ne : a j₀ ≠ b j₀ := (mem_filter.mp hj₀_mem).2
    have hj₀_min : ∀ i : Fin m, i < j₀ → a i = b i := by
      intro i hi
      by_contra hne_i
      have hi_mem : i ∈ univ.filter (fun j : Fin m => a j ≠ b j) := by simp [hne_i]
      exact not_lt_of_ge (min'_le _ _ hi_mem) hi
    rcases lt_or_gt_of_ne hj₀_ne with hlt | hgt
    · exact Or.inr (Or.inr ⟨j₀, fun i hi => (hj₀_min i hi).symm, hlt⟩)
    · exact Or.inl ⟨j₀, hj₀_min, hgt⟩

private lemma exists_unique_lexRank {m d : ℕ} (A : Finset (Exponents m d)) (t : ℕ)
    (ht1 : 1 ≤ t) (ht2 : t ≤ A.card) :
    ∃! a ∈ A, (A.filter fun b => lexGreater b a).card + 1 = t := by
  classical
  let rank : Exponents m d → ℕ := fun a => (A.filter fun b => lexGreater b a).card
  have hlt_of_gt : ∀ a₁ ∈ A, ∀ a₂ ∈ A, lexGreater a₁ a₂ → rank a₁ < rank a₂ := by
    intro a₁ ha₁ a₂ ha₂ hgt
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨a₁, mem_filter.mpr ⟨ha₁, hgt⟩, ?_⟩
      simp [lexGreater_irrefl]
    · intro x hx
      rcases mem_filter.mp hx with ⟨hxA, hxgt⟩
      exact mem_filter.mpr ⟨hxA, lexGreater_trans hxgt hgt⟩
  have hinj : Set.InjOn rank A := by
    intro a₁ ha₁ a₂ ha₂ heq
    rcases lexGreater_trichotomy a₁ a₂ with h1 | h2 | h3
    · exact absurd heq (ne_of_lt (hlt_of_gt a₁ ha₁ a₂ ha₂ h1))
    · exact h2
    · exact absurd heq.symm (ne_of_lt (hlt_of_gt a₂ ha₂ a₁ ha₁ h3))
  have hlt_card : ∀ a ∈ A, rank a < A.card := by
    intro a ha
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset (filter_subset _ _)]
    exact ⟨a, ha, by simp [lexGreater_irrefl]⟩
  have himg : A.image rank = Finset.range A.card := by
    apply Finset.eq_of_subset_of_card_le
    · intro n hn
      rcases mem_image.mp hn with ⟨a, ha, rfl⟩
      exact mem_range.mpr (hlt_card a ha)
    · rw [Finset.card_range, Finset.card_image_of_injOn hinj]
  have ht_mem : t - 1 ∈ A.image rank := by
    rw [himg, mem_range]
    omega
  rcases mem_image.mp ht_mem with ⟨a, haA, harank⟩
  have harank' : (A.filter fun b => lexGreater b a).card = t - 1 := harank
  refine ⟨a, ⟨haA, by omega⟩, ?_⟩
  rintro a' ⟨ha'A, ha'rank⟩
  have h1 : rank a' = t - 1 := by dsimp [rank]; omega
  exact hinj ha'A haA (h1.trans harank.symm)

private lemma sum_range_add_choose_eq (m d : ℕ) :
    ∑ s ∈ Finset.range (d + 1), Nat.choose (m + s) s = Nat.choose (m + 1 + d) d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : m + 1 + (d + 1) = (m + 1 + d) + 1 := by omega
    have h2 : m + (d + 1) = m + 1 + d := by omega
    rw [h1, h2, Nat.choose_succ_succ]

private lemma card_exponents_sum_le (m d : ℕ) :
    ((univ : Finset (Exponents m d)).filter fun a => (∑ j : Fin m, (a j).val) ≤ d).card =
      Nat.choose (m + d) d := by
  classical
  induction m generalizing d with
  | zero =>
    have hsub : (univ : Finset (Exponents 0 d)).filter (fun a => (∑ j : Fin 0, (a j).val) ≤ d) = univ := by
      ext a; simp
    rw [hsub, Finset.card_univ, Fintype.card_fun]
    simp
  | succ m ih =>
    let S := (univ : Finset (Exponents (m + 1) d)).filter fun a => (∑ j : Fin (m + 1), (a j).val) ≤ d
    have hpart : S.card = ∑ t ∈ Finset.range (d + 1),
        (S.filter fun a => (a 0).val = t).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext a
        simp only [mem_biUnion, mem_range, mem_filter]
        exact ⟨fun ha => ⟨(a 0).val, (a 0).isLt, ha, rfl⟩, fun ⟨_, _, ha, _⟩ => ha⟩
      · intro t₁ _ t₂ _ hne
        exact Finset.disjoint_left.mpr fun a h1 h2 =>
          hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
    rw [hpart]
    have hfiber : ∀ t ∈ Finset.range (d + 1),
        (S.filter fun a => (a 0).val = t).card = Nat.choose (m + (d - t)) (d - t) := by
      intro t ht
      have htd : t ≤ d := Nat.lt_succ_iff.mp (mem_range.mp ht)
      rw [← ih (d - t)]
      refine Finset.card_bij
        (fun a ha => fun j : Fin m =>
          ⟨(a j.succ).val, by
            have hsum : (∑ i : Fin (m + 1), (a i).val) ≤ d := (mem_filter.mp (mem_filter.mp ha).1).2
            have ha0 : (a 0).val = t := (mem_filter.mp ha).2
            rw [Fin.sum_univ_succ, ha0] at hsum
            have hjle : (a j.succ).val ≤ ∑ i : Fin m, (a i.succ).val :=
              Finset.single_le_sum (f := fun i : Fin m => (a i.succ).val) (fun _ _ => Nat.zero_le _) (mem_univ j)
            omega⟩)
        ?_ ?_ ?_
      · intro a ha
        simp only [mem_filter, mem_univ, true_and]
        have hsum : (∑ i : Fin (m + 1), (a i).val) ≤ d := (mem_filter.mp (mem_filter.mp ha).1).2
        have ha0 : (a 0).val = t := (mem_filter.mp ha).2
        rw [Fin.sum_univ_succ, ha0] at hsum
        omega
      · intro a₁ ha₁ a₂ ha₂ heq
        funext i
        refine Fin.cases ?_ ?_ i
        · exact Fin.ext ((mem_filter.mp ha₁).2.trans (mem_filter.mp ha₂).2.symm)
        · intro j
          have hthis := congrFun heq j
          have hval : (a₁ j.succ).val = (a₂ j.succ).val :=
            congrArg (Fin.val : Fin (d - t + 1) → ℕ) hthis
          exact Fin.ext hval
      · intro b hb
        have hbsum : (∑ j : Fin m, (b j).val) ≤ d - t := (mem_filter.mp hb).2
        refine ⟨Fin.cons ⟨t, by omega⟩ (fun j => ⟨(b j).val, by have := (b j).isLt; omega⟩), ?_, ?_⟩
        · simp only [S, mem_filter, mem_univ, true_and, Fin.cons_zero, and_true]
          rw [Fin.sum_univ_succ]
          simp only [Fin.cons_zero, Fin.cons_succ]
          omega
        · funext j
          ext
          simp
    rw [Finset.sum_congr rfl hfiber]
    have hrev : ∑ t ∈ Finset.range (d + 1), Nat.choose (m + (d - t)) (d - t) =
        ∑ s ∈ Finset.range (d + 1), Nat.choose (m + s) s := by
      rw [← Finset.sum_range_reflect (fun s => Nat.choose (m + s) s) (d + 1)]
      refine Finset.sum_congr rfl fun t ht => ?_
      have htd : t ≤ d := Nat.lt_succ_iff.mp (mem_range.mp ht)
      have : d + 1 - 1 - t = d - t := by omega
      rw [this]
    rw [hrev, sum_range_add_choose_eq]

private lemma card_exponentBox_add (m d k : ℕ) (hd : 1 ≤ d) (hkm : k < m) :
    (exponentBox m d k).card + (m - k) = Nat.choose (m + d) d := by
  classical
  let M := (univ : Finset (Exponents m d)).filter fun a => (∑ j : Fin m, (a j).val) ≤ d
  let pure : Fin (m - k) → Exponents m d := fun j i =>
    if i.val = j.val then ⟨d, Nat.lt_succ_self d⟩ else ⟨0, Nat.succ_pos d⟩
  let P : Finset (Exponents m d) := univ.image pure
  have hpure_inj : Function.Injective pure := by
    intro j₁ j₂ h
    have hval := congrArg Fin.val (congrFun h ⟨j₁.val, by omega⟩)
    simp only [pure, ↓reduceIte] at hval
    split_ifs at hval with heq
    · exact Fin.ext heq
    · dsimp at hval; omega
  have hP_card : P.card = m - k := by
    rw [Finset.card_image_of_injective _ hpure_inj, Finset.card_univ, Fintype.card_fin]
  have hdisj : Disjoint (exponentBox m d k) P := by
    rw [Finset.disjoint_left]
    intro a ha hP
    rcases mem_image.mp hP with ⟨j, _, rfl⟩
    have hlt := (mem_filter.mp ha).2.2 ⟨j.val, by omega⟩ j.isLt
    simp [pure] at hlt
  have hunion : exponentBox m d k ∪ P = M := by
    ext a
    simp only [mem_union, exponentBox, M, P, mem_filter, mem_univ, true_and, mem_image]
    constructor
    · rintro (⟨hsum, _⟩ | ⟨j, rfl⟩)
      · exact hsum
      · have : ∑ i : Fin m, (pure j i).val = d := by
          rw [Finset.sum_eq_single ⟨j.val, by omega⟩]
          · simp [pure]
          · intro i _ hne
            have hnev : i.val ≠ j.val := fun h => hne (Fin.ext h)
            simp [pure, hnev]
          · intro h; exact absurd (mem_univ _) h
        omega
    · intro hsum
      by_cases hall : ∀ j : Fin m, j.val < m - k → (a j).val < d
      · exact Or.inl ⟨hsum, hall⟩
      · right
        push Not at hall
        rcases hall with ⟨j₀, hj₀lt, hj₀ge⟩
        refine ⟨⟨j₀.val, hj₀lt⟩, ?_⟩
        have hj₀eq : (a j₀).val = d := by have := (a j₀).isLt; omega
        funext i
        by_cases hi : i = j₀
        · subst hi; simp [pure, Fin.ext_iff, hj₀eq]
        · have hne : i.val ≠ j₀.val := fun h => hi (Fin.ext h)
          have hpair : (a i).val + (a j₀).val ≤ ∑ t : Fin m, (a t).val := by
            have hsub : ({i, j₀} : Finset (Fin m)) ⊆ univ := subset_univ _
            have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun t : Fin m => (a t).val)
              hsub (fun _ _ _ => Nat.zero_le _)
            rwa [Finset.sum_pair hi] at this
          have hizero : (a i).val = 0 := by omega
          exact Fin.ext (by simp [pure, hne, hizero])
  rw [← hP_card, ← Finset.card_union_of_disjoint hdisj, hunion]
  exact card_exponents_sum_le m d

/-! ### Part 2: Falling-product polynomials, degree, coefficients, linear independence, evaluation -/

private noncomputable def factor {K : Type} [Field K] {m : ℕ} (α : ℕ → K) (j : Fin m) (n : ℕ) :
    MvPolynomial (Fin m) K :=
  ∏ t ∈ Finset.range n, (MvPolynomial.X j - MvPolynomial.C (α t))

private noncomputable def polyOfExp {K : Type} [Field K] {m : ℕ} (α : ℕ → K) (e : Fin m →₀ ℕ) :
    MvPolynomial (Fin m) K :=
  ∏ j : Fin m, factor α j (e j)

private lemma totalDegree_X_sub_C {K : Type} [Field K] {m : ℕ} (j : Fin m) (c : K) :
    (MvPolynomial.X j - MvPolynomial.C c : MvPolynomial (Fin m) K).totalDegree ≤ 1 := by
  calc (MvPolynomial.X j - MvPolynomial.C c : MvPolynomial (Fin m) K).totalDegree
      ≤ max (MvPolynomial.X j : MvPolynomial (Fin m) K).totalDegree
          (MvPolynomial.C c : MvPolynomial (Fin m) K).totalDegree :=
        MvPolynomial.totalDegree_sub _ _
    _ ≤ max 1 0 := by
        apply max_le_max
        · exact le_of_eq (MvPolynomial.totalDegree_X j)
        · simp [MvPolynomial.totalDegree_C]
    _ = 1 := by simp

private lemma totalDegree_factor {K : Type} [Field K] {m : ℕ} (α : ℕ → K) (j : Fin m) (n : ℕ) :
    (factor α j n).totalDegree ≤ n := by
  induction n with
  | zero => simp [factor]
  | succ n ih =>
    unfold factor
    rw [Finset.prod_range_succ]
    exact (MvPolynomial.totalDegree_mul _ _).trans
      (Nat.add_le_add ih (totalDegree_X_sub_C j (α n)))

private lemma totalDegree_polyOfExp {K : Type} [Field K] {m : ℕ} (α : ℕ → K) (e : Fin m →₀ ℕ) :
    (polyOfExp α e).totalDegree ≤ ∑ j : Fin m, e j := by
  unfold polyOfExp
  calc (∏ j : Fin m, factor α j (e j)).totalDegree
      ≤ ∑ j : Fin m, (factor α j (e j)).totalDegree := MvPolynomial.totalDegree_finsetProd _ _
    _ ≤ ∑ j : Fin m, e j := Finset.sum_le_sum fun j _ => totalDegree_factor α j (e j)

private lemma coeff_factor_props {K : Type} [Field K] {m : ℕ} (α : ℕ → K) (j : Fin m) (n : ℕ) :
    MvPolynomial.coeff (Finsupp.single j n) (factor α j n) = 1 ∧
    ∀ u : Fin m →₀ ℕ, MvPolynomial.coeff u (factor α j n) ≠ 0 →
      (∀ i : Fin m, i ≠ j → u i = 0) ∧ u j ≤ n := by
  induction n with
  | zero =>
    refine ⟨by simp [factor], ?_⟩
    intro u hu
    simp only [factor, Finset.range_zero, Finset.prod_empty, MvPolynomial.coeff_one] at hu
    have hu0 : u = 0 := by
      by_contra hne
      simp [Ne.symm hne] at hu
    subst hu0
    simp
  | succ n ih =>
    rcases ih with ⟨ih_self, ih_supp⟩
    have hfac : factor α j (n + 1) =
        factor α j n * MvPolynomial.X j - MvPolynomial.C (α n) * factor α j n := by
      unfold factor
      rw [Finset.prod_range_succ]
      ring
    have hsupp : ∀ u : Fin m →₀ ℕ, MvPolynomial.coeff u (factor α j (n + 1)) ≠ 0 →
        (∀ i : Fin m, i ≠ j → u i = 0) ∧ u j ≤ n + 1 := by
      intro u hu
      rw [hfac, MvPolynomial.coeff_sub, MvPolynomial.coeff_C_mul] at hu
      by_cases h1 : MvPolynomial.coeff u (factor α j n * MvPolynomial.X j) ≠ 0
      · rw [MvPolynomial.coeff_mul_X'] at h1
        split_ifs at h1 with hle
        · have ⟨hi, hj⟩ := ih_supp (u - Finsupp.single j 1) h1
          refine ⟨fun i hne => ?_, ?_⟩
          · have := hi i hne
            simp [Finsupp.single_eq_of_ne hne] at this
            exact this
          · have hle_j : 1 ≤ u j := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hle)
            have hsub_j : (u - Finsupp.single j 1 : Fin m →₀ ℕ) j = u j - 1 := by simp
            omega
        · exact absurd rfl h1
      · push Not at h1
        rw [h1, zero_sub, neg_ne_zero] at hu
        have h2 : MvPolynomial.coeff u (factor α j n) ≠ 0 := right_ne_zero_of_mul hu
        have ⟨hi, hj⟩ := ih_supp u h2
        exact ⟨hi, by omega⟩
    refine ⟨?_, hsupp⟩
    rw [hfac, MvPolynomial.coeff_sub, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_mul_X']
    have hmem : j ∈ (Finsupp.single j (n + 1)).support := by simp
    have hsub : Finsupp.single j (n + 1) - Finsupp.single j 1 = Finsupp.single j n := by
      ext i
      by_cases hi : i = j
      · subst hi; simp
      · simp [Finsupp.single_eq_of_ne hi]
    have hzero : MvPolynomial.coeff (Finsupp.single j (n + 1)) (factor α j n) = 0 := by
      by_contra hne
      have := (ih_supp _ hne).2
      simp at this
    rw [if_pos hmem, hsub, ih_self, hzero, mul_zero, sub_zero]

private lemma coeff_prod_factor_props {K : Type} [Field K] {m : ℕ} (α : ℕ → K) (e : Fin m →₀ ℕ)
    (s : Finset (Fin m)) :
    MvPolynomial.coeff (∑ j ∈ s, Finsupp.single j (e j)) (∏ j ∈ s, factor α j (e j)) = 1 ∧
    ∀ u : Fin m →₀ ℕ, MvPolynomial.coeff u (∏ j ∈ s, factor α j (e j)) ≠ 0 →
      (∀ j : Fin m, j ∉ s → u j = 0) ∧ (∀ j ∈ s, u j ≤ e j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨by simp, ?_⟩
    intro u hu
    simp only [Finset.prod_empty, MvPolynomial.coeff_one] at hu
    have hu0 : u = 0 := by
      by_contra hne
      simp [Ne.symm hne] at hu
    subst hu0
    simp
  | insert j₀ s hj₀ ih =>
    rcases ih with ⟨ih_self, ih_supp⟩
    rw [Finset.sum_insert hj₀, Finset.prod_insert hj₀]
    have hfac := coeff_factor_props α j₀ (e j₀)
    have hsupp : ∀ u : Fin m →₀ ℕ,
        MvPolynomial.coeff u (factor α j₀ (e j₀) * ∏ j ∈ s, factor α j (e j)) ≠ 0 →
        (∀ j : Fin m, j ∉ insert j₀ s → u j = 0) ∧ (∀ j ∈ insert j₀ s, u j ≤ e j) := by
      intro u hu
      rw [MvPolynomial.coeff_mul] at hu
      obtain ⟨⟨a, b⟩, hab, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu
      have hab_eq : a + b = u := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
      have ha := hfac.2 a (left_ne_zero_of_mul hterm)
      have hb := ih_supp b (right_ne_zero_of_mul hterm)
      refine ⟨fun j hj => ?_, fun j hj => ?_⟩
      · have hj1 : j ≠ j₀ := fun h => hj (by simp [h])
        have hj2 : j ∉ s := fun h => hj (Finset.mem_insert_of_mem h)
        rw [← hab_eq, Finsupp.add_apply, ha.1 j hj1, hb.1 j hj2, add_zero]
      · rcases Finset.mem_insert.mp hj with rfl | hjs
        · rw [← hab_eq, Finsupp.add_apply, hb.1 j hj₀, add_zero]
          exact ha.2
        · have hj1 : j ≠ j₀ := fun h => hj₀ (h ▸ hjs)
          rw [← hab_eq, Finsupp.add_apply, ha.1 j hj1, zero_add]
          exact hb.2 j hjs
    refine ⟨?_, hsupp⟩
    rw [MvPolynomial.coeff_mul]
    let a₀ := Finsupp.single j₀ (e j₀)
    let b₀ := ∑ j ∈ s, Finsupp.single j (e j)
    rw [Finset.sum_eq_single (a₀, b₀)]
    · rw [hfac.1, ih_self, mul_one]
    · rintro ⟨a, b⟩ hab hne
      by_contra hterm
      have hab_eq : a + b = a₀ + b₀ := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
      have ha := hfac.2 a (left_ne_zero_of_mul hterm)
      have hb := ih_supp b (right_ne_zero_of_mul hterm)
      have ha_eq : a = a₀ := by
        ext i
        by_cases hi : i = j₀
        · subst hi
          have h1 := congrArg (fun f : Fin m →₀ ℕ => f i) hab_eq
          simp only [Finsupp.add_apply, a₀, b₀, Finsupp.finsetSum_apply] at h1
          have hb0 : b i = 0 := hb.1 i hj₀
          have hsum0 : (∑ j ∈ s, (Finsupp.single j (e j)) i) = 0 :=
            Finset.sum_eq_zero fun j hj => Finsupp.single_eq_of_ne (fun h => hj₀ (h ▸ hj))
          simp only [Finsupp.single_eq_same, hb0, hsum0, add_zero] at h1
          simpa [a₀] using h1
        · rw [ha.1 i hi]
          simp [a₀, Finsupp.single_eq_of_ne hi]
      have hb_eq : b = b₀ := by
        rw [ha_eq] at hab_eq
        exact add_left_cancel hab_eq
      exact hne (Prod.ext ha_eq hb_eq)
    · intro hnot
      have hmem : (a₀, b₀) ∈ Finset.HasAntidiagonal.antidiagonal (a₀ + b₀) :=
        Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl
      exact False.elim (hnot hmem)

private lemma coeff_polyOfExp_props {K : Type} [Field K] {m : ℕ} (α : ℕ → K) (e : Fin m →₀ ℕ) :
    MvPolynomial.coeff e (polyOfExp α e) = 1 ∧
    ∀ u : Fin m →₀ ℕ, MvPolynomial.coeff u (polyOfExp α e) ≠ 0 → ∀ j : Fin m, u j ≤ e j := by
  have h := coeff_prod_factor_props α e Finset.univ
  have he : ∑ j : Fin m, Finsupp.single j (e j) = e := by
    ext i
    simp
  rw [he] at h
  exact ⟨h.1, fun u hu j => (h.2 u hu).2 j (Finset.mem_univ j)⟩

private lemma linearIndependent_polyOfExp {K : Type} [Field K] {m r : ℕ} (α : ℕ → K)
    (ι : Fin r → (Fin m →₀ ℕ)) (hι : Function.Injective ι) :
    LinearIndependent K (fun i : Fin r => polyOfExp α (ι i)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc
  by_contra hnot
  push Not at hnot
  let s : Finset (Fin r) := Finset.univ.filter fun i => c i ≠ 0
  have hs : s.Nonempty := by
    rcases hnot with ⟨i, hi⟩
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  obtain ⟨i₀, hi₀s, hi₀max⟩ := Finset.exists_max_image s (fun i => ∑ j : Fin m, ι i j) hs
  have hci₀ : c i₀ ≠ 0 := (Finset.mem_filter.mp hi₀s).2
  have hcoeff := congrArg (MvPolynomial.coeff (ι i₀)) hc
  rw [MvPolynomial.coeff_zero, MvPolynomial.coeff_sum] at hcoeff
  simp only [MvPolynomial.coeff_smul, smul_eq_mul] at hcoeff
  rw [Finset.sum_eq_single i₀] at hcoeff
  · rw [(coeff_polyOfExp_props α (ι i₀)).1, mul_one] at hcoeff
    exact hci₀ hcoeff
  · intro i _ hne
    by_cases hci : c i = 0
    · simp [hci]
    · have his : i ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hci⟩
      have hmax : ∑ j : Fin m, ι i j ≤ ∑ j : Fin m, ι i₀ j := hi₀max i his
      have hcz : MvPolynomial.coeff (ι i₀) (polyOfExp α (ι i)) = 0 := by
        by_contra hnz
        have hle : ∀ j : Fin m, ι i₀ j ≤ ι i j := (coeff_polyOfExp_props α (ι i)).2 _ hnz
        have heq_j : ∀ j : Fin m, ι i₀ j = ι i j := by
          intro j
          by_contra hnej
          have hlt : ι i₀ j < ι i j := lt_of_le_of_ne (hle j) hnej
          have hsum_lt : ∑ t : Fin m, ι i₀ t < ∑ t : Fin m, ι i t :=
            Finset.sum_lt_sum (fun t _ => hle t) ⟨j, Finset.mem_univ j, hlt⟩
          omega
        exact hne (hι (Finsupp.ext fun j => (heq_j j).symm))
      rw [hcz, mul_zero]
  · intro h; exact absurd (Finset.mem_univ i₀) h

private lemma eval_polyOfExp_eq_zero_iff {K : Type} [Field K] {m q : ℕ} (α : ℕ → K)
    (hα_inj : ∀ a b, a < q → b < q → α a = α b → a = b)
    (e : Fin m →₀ ℕ) (he : ∀ j : Fin m, e j ≤ q)
    (c : Fin m → Fin q) :
    MvPolynomial.eval (fun j => α (c j).val) (polyOfExp α e) = 0 ↔
      ∃ j : Fin m, (c j).val < e j := by
  unfold polyOfExp factor
  simp only [map_prod, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C,
    Finset.prod_eq_zero_iff, Finset.mem_univ, true_and, Finset.mem_range, sub_eq_zero]
  constructor
  · rintro ⟨j, t, ht, heq⟩
    have htq : t < q := lt_of_lt_of_le ht (he j)
    have hct : (c j).val = t := hα_inj (c j).val t (c j).isLt htq heq
    exact ⟨j, hct ▸ ht⟩
  · rintro ⟨j, hlt⟩
    exact ⟨j, (c j).val, hlt, rfl⟩

/-! ### Part 3: Krull dimension bound via prime-chain pullback -/

private lemma ringKrullDim_quotient_le_of_g_mem {K : Type} [Field K] {m d k : ℕ}
    (hkm : k < m) (α : ℕ → K) (I : Ideal (MvPolynomial (Fin m) K))
    (hI : ∀ j : Fin m, j.val < m - k → factor α j d ∈ I) :
    ringKrullDim (MvPolynomial (Fin m) K ⧸ I) ≤ ((k : ℕ∞) : WithBot ℕ∞) := by
  classical
  have hdim_k : ringKrullDim (MvPolynomial (Fin k) K) = ((k : ℕ∞) : WithBot ℕ∞) := by
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field,
      zero_add, Nat.card_eq_fintype_card, Fintype.card_fin]
    rfl
  rw [← hdim_k]
  unfold ringKrullDim Order.krullDim
  refine iSup_le fun s => ?_
  let qmap := Ideal.Quotient.mk I
  let P : Fin (s.length + 1) → Ideal (MvPolynomial (Fin m) K) :=
    fun i => (s i).asIdeal.comap qmap
  have hP_prime : ∀ i, (P i).IsPrime := fun i => Ideal.IsPrime.comap qmap
  have hP_strict : StrictMono P := by
    intro a b hab
    have hlt : (s a).asIdeal < (s b).asIdeal := s.strictMono hab
    refine lt_of_le_of_ne (Ideal.comap_mono hlt.le) ?_
    intro heq
    apply hlt.ne
    apply Ideal.ext
    intro x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact Ideal.ext_iff.mp heq y
  have hI_le : I ≤ P 0 := by
    intro x hx
    change qmap x ∈ (s 0).asIdeal
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx]
    exact (s 0).asIdeal.zero_mem
  have hex_root : ∀ j : Fin (m - k), ∃ t ∈ Finset.range d,
      MvPolynomial.X ⟨j.val, by omega⟩ - MvPolynomial.C (α t) ∈ P 0 := by
    intro j
    have hmem : factor α ⟨j.val, by omega⟩ d ∈ P 0 := hI_le (hI ⟨j.val, by omega⟩ j.isLt)
    exact (hP_prime 0).prod_mem_iff.mp hmem
  choose root hroot_mem hroot_in using hex_root
  let ι : MvPolynomial (Fin k) K →+* MvPolynomial (Fin m) K :=
    (MvPolynomial.rename (fun i : Fin k => (⟨(m - k) + i.val, by omega⟩ : Fin m))).toRingHom
  let φ : MvPolynomial (Fin m) K →+* MvPolynomial (Fin k) K :=
    MvPolynomial.eval₂Hom MvPolynomial.C (fun j : Fin m =>
      if h : j.val < m - k then MvPolynomial.C (α (root ⟨j.val, h⟩))
      else MvPolynomial.X ⟨j.val - (m - k), by omega⟩)
  have hdiff_mem : ∀ p : MvPolynomial (Fin m) K, p - ι (φ p) ∈ P 0 := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C c =>
      have h1 : φ (MvPolynomial.C c) = MvPolynomial.C c := by simp [φ]
      have h2 : ι (MvPolynomial.C c) = MvPolynomial.C c := by simp [ι]
      rw [h1, h2, sub_self]
      exact (P 0).zero_mem
    | add p q hp hq =>
      have hrew : (p + q) - ι (φ (p + q)) = (p - ι (φ p)) + (q - ι (φ q)) := by
        rw [map_add, map_add]; ring
      rw [hrew]
      exact (P 0).add_mem hp hq
    | mul_X p j hp =>
      have hX : MvPolynomial.X j - ι (φ (MvPolynomial.X j)) ∈ P 0 := by
        by_cases hj : j.val < m - k
        · have h1 : φ (MvPolynomial.X j) = MvPolynomial.C (α (root ⟨j.val, hj⟩)) := by
            simp [φ, hj]
          have h2 : ι (MvPolynomial.C (α (root ⟨j.val, hj⟩))) =
              MvPolynomial.C (α (root ⟨j.val, hj⟩)) := by simp [ι]
          rw [h1, h2]
          exact hroot_in ⟨j.val, hj⟩
        · have h1 : φ (MvPolynomial.X j) = MvPolynomial.X ⟨j.val - (m - k), by omega⟩ := by
            simp [φ, hj]
          have h2 : ι (MvPolynomial.X ⟨j.val - (m - k), by omega⟩) = MvPolynomial.X j := by
            simp only [ι, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.rename_X]
            congr 1
            ext
            dsimp
            omega
          rw [h1, h2, sub_self]
          exact (P 0).zero_mem
      have hrew : p * MvPolynomial.X j - ι (φ (p * MvPolynomial.X j)) =
          p * (MvPolynomial.X j - ι (φ (MvPolynomial.X j))) +
            (p - ι (φ p)) * ι (φ (MvPolynomial.X j)) := by
        rw [map_mul, map_mul]; ring
      rw [hrew]
      exact (P 0).add_mem ((P 0).mul_mem_left p hX) ((P 0).mul_mem_right _ hp)
  let s' : LTSeries (PrimeSpectrum (MvPolynomial (Fin k) K)) :=
    { length := s.length
      toFun := fun i => ⟨(P i).comap ι, Ideal.IsPrime.comap ι⟩
      step := fun i => by
        have hlt : P i.castSucc < P i.succ := hP_strict Fin.castSucc_lt_succ
        change (P i.castSucc).comap ι < (P i.succ).comap ι
        refine lt_of_le_of_ne (Ideal.comap_mono hlt.le) ?_
        intro heq
        apply hlt.ne
        refine le_antisymm hlt.le ?_
        intro p hp
        have h0a : P 0 ≤ P i.castSucc := hP_strict.monotone (Fin.zero_le _)
        have h0b : P 0 ≤ P i.succ := hP_strict.monotone (Fin.zero_le _)
        have hdiff_a : p - ι (φ p) ∈ P i.castSucc := h0a (hdiff_mem p)
        have hdiff_b : p - ι (φ p) ∈ P i.succ := h0b (hdiff_mem p)
        have hιφ_b : ι (φ p) ∈ P i.succ := by
          have := (P i.succ).sub_mem hp hdiff_b
          simpa using this
        have hφ_a : φ p ∈ (P i.castSucc).comap ι := by
          rw [heq]
          exact hιφ_b
        have hιφ_a : ι (φ p) ∈ P i.castSucc := hφ_a
        have := (P i.castSucc).add_mem hdiff_a hιφ_a
        simpa using this }
  exact le_iSup (fun t : LTSeries (PrimeSpectrum (MvPolynomial (Fin k) K)) => (t.length : WithBot ℕ∞)) s'

/-! ### Part 4: Combinatorial zero-locus characterization and point counting -/

private lemma lex_zero_iff {m d k q : ℕ} (hd : 1 ≤ d) (a : Exponents m d)
    (ha : a ∈ exponentBox m d k) (c : Fin m → Fin q)
    (hc : ∀ j : Fin m, j.val < m - k → (c j).val < d) :
    (∀ b ∈ exponentBox m d k, (lexGreater b a ∨ b = a) → ∃ j : Fin m, (c j).val < (b j).val) ↔
      ∃ j : Fin m, (∀ i : Fin m, i < j → (c i).val = (a i).val) ∧ (c j).val < (a j).val := by
  constructor
  · intro hall
    by_contra hnot
    by_cases heq_all : ∀ j : Fin m, (c j).val = (a j).val
    · obtain ⟨j, hj⟩ := hall a ha (Or.inr rfl)
      rw [heq_all j] at hj
      exact lt_irrefl _ hj
    · push Not at heq_all
      have hne_set : (univ.filter fun j : Fin m => (c j).val ≠ (a j).val).Nonempty := by
        rcases heq_all with ⟨j, hj⟩
        exact ⟨j, mem_filter.mpr ⟨mem_univ j, hj⟩⟩
      let j₀ := (univ.filter fun j : Fin m => (c j).val ≠ (a j).val).min' hne_set
      have hj₀_ne : (c j₀).val ≠ (a j₀).val := (mem_filter.mp (min'_mem _ hne_set)).2
      have hj₀_min : ∀ i : Fin m, i < j₀ → (c i).val = (a i).val := by
        intro i hi
        by_contra hne_i
        have := min'_le (univ.filter fun j : Fin m => (c j).val ≠ (a j).val) i
          (mem_filter.mpr ⟨mem_univ i, hne_i⟩)
        exact not_lt_of_ge this hi
      have hj₀_gt : (a j₀).val < (c j₀).val := by
        rcases lt_or_gt_of_ne hj₀_ne with hlt | hgt
        · exact absurd ⟨j₀, hj₀_min, hlt⟩ hnot
        · exact hgt
      have ha_props := (mem_filter.mp ha).2
      have hsum_prefix_le : (∑ i ∈ univ.filter (fun i : Fin m => i ≤ j₀), (a i).val) ≤ d :=
        (Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)).trans
          ha_props.1
      by_cases hfull : ∑ i ∈ univ.filter (fun i : Fin m => i ≤ j₀), (a i).val = d
      · have htail_zero : ∀ i : Fin m, j₀ < i → (a i).val = 0 := by
          intro i hi
          have hsub : insert i (univ.filter fun t : Fin m => t ≤ j₀) ⊆ univ := subset_univ _
          have hnotmem : i ∉ univ.filter (fun t : Fin m => t ≤ j₀) := by
            simp [not_le_of_gt hi]
          have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun t : Fin m => (a t).val)
            hsub (fun _ _ _ => Nat.zero_le _)
          rw [Finset.sum_insert hnotmem, hfull] at hle
          have := ha_props.1
          omega
        obtain ⟨j, hj⟩ := hall a ha (Or.inr rfl)
        rcases lt_trichotomy j j₀ with hlt | rfl | hgt
        · rw [hj₀_min j hlt] at hj; exact lt_irrefl _ hj
        · omega
        · rw [htail_zero j hgt] at hj; exact Nat.not_lt_zero _ hj
      · have hprefix_lt : ∑ i ∈ univ.filter (fun i : Fin m => i ≤ j₀), (a i).val < d := by omega
        have haj₀_lt : (a j₀).val + 1 ≤ d := by
          have hj₀_mem : j₀ ∈ univ.filter (fun i : Fin m => i ≤ j₀) := by simp
          have hsingle := Finset.single_le_sum (f := fun i : Fin m => (a i).val)
            (fun _ _ => Nat.zero_le _) hj₀_mem
          omega
        let b : Exponents m d := fun i =>
          if i < j₀ then a i
          else if i = j₀ then ⟨(a j₀).val + 1, by omega⟩
          else ⟨0, by omega⟩
        have hb_box : b ∈ exponentBox m d k := by
          simp only [exponentBox, mem_filter, mem_univ, true_and]
          refine ⟨?_, ?_⟩
          · have hsum_b : ∑ i : Fin m, (b i).val =
                (∑ i ∈ univ.filter (fun i : Fin m => i ≤ j₀), (a i).val) + 1 := by
              rw [← Finset.sum_filter_add_sum_filter_not univ (fun i : Fin m => i ≤ j₀)]
              have hright : ∑ i ∈ univ.filter (fun i : Fin m => ¬ i ≤ j₀), (b i).val = 0 := by
                refine Finset.sum_eq_zero fun i hi => ?_
                have hgt : j₀ < i := lt_of_not_ge (mem_filter.mp hi).2
                have h1 : ¬ i < j₀ := not_lt_of_gt hgt
                have h2 : i ≠ j₀ := ne_of_gt hgt
                simp [b, h1, h2]
              rw [hright, add_zero]
              have hj₀_in : j₀ ∈ univ.filter (fun i : Fin m => i ≤ j₀) := by simp
              rw [← Finset.add_sum_erase _ _ hj₀_in, ← Finset.add_sum_erase _ _ hj₀_in]
              have herase : ∑ i ∈ (univ.filter (fun i : Fin m => i ≤ j₀)).erase j₀, (b i).val =
                  ∑ i ∈ (univ.filter (fun i : Fin m => i ≤ j₀)).erase j₀, (a i).val := by
                refine Finset.sum_congr rfl fun i hi => ?_
                have hne : i ≠ j₀ := (mem_erase.mp hi).1
                have hle : i ≤ j₀ := (mem_filter.mp (mem_erase.mp hi).2).2
                have hlt : i < j₀ := lt_of_le_of_ne hle hne
                simp [b, hlt]
              rw [herase]
              have hbj₀ : (b j₀).val = (a j₀).val + 1 := by simp [b]
              rw [hbj₀]
              omega
            omega
          · intro j hj
            by_cases h1 : j < j₀
            · simp only [b, h1, ↓reduceIte]
              exact ha_props.2 j hj
            · by_cases h2 : j = j₀
              · subst h2
                simp only [b, lt_irrefl, ↓reduceIte]
                have := hc j₀ hj
                omega
              · simp only [b, h1, h2, ↓reduceIte]
                omega
        have hb_gt : lexGreater b a := by
          refine ⟨j₀, fun i hi => ?_, ?_⟩
          · simp [b, hi]
          · change (a j₀).val < (b j₀).val
            simp [b]
        obtain ⟨j, hj⟩ := hall b hb_box (Or.inl hb_gt)
        by_cases h1 : j < j₀
        · simp only [b, h1, ↓reduceIte] at hj
          rw [hj₀_min j h1] at hj
          exact lt_irrefl _ hj
        · by_cases h2 : j = j₀
          · subst h2
            simp only [b, lt_irrefl, ↓reduceIte] at hj
            omega
          · simp only [b, h1, h2, ↓reduceIte] at hj
            exact Nat.not_lt_zero _ hj
  · rintro ⟨j₀, hj₀_eq, hj₀_lt⟩ b _ hba
    rcases hba with ⟨j₁, hj₁_eq, hj₁_lt⟩ | rfl
    · rcases le_or_gt j₁ j₀ with hle | hgt
      · refine ⟨j₁, ?_⟩
        rcases lt_or_eq_of_le hle with hlt | rfl
        · rw [hj₀_eq j₁ hlt]
          exact hj₁_lt
        · exact lt_trans hj₀_lt hj₁_lt
      · refine ⟨j₀, ?_⟩
        rw [hj₁_eq j₀ hgt]
        exact hj₀_lt
    · exact ⟨j₀, hj₀_lt⟩

private lemma card_prod_box {m k d q : ℕ} (hkm : k < m) (hdq : d ≤ q) (j_start : ℕ)
    (hj_start : j_start ≤ m) :
    ((univ : Finset (Fin m → Fin q)).filter fun c =>
      ∀ i : Fin m, j_start ≤ i.val → i.val < m - k → (c i).val < d).card =
    q ^ j_start *
      (if j_start < m - k then d ^ (m - k - j_start) * q ^ k else q ^ (m - j_start)) := by
  classical
  let dom : Fin m → Finset (Fin q) := fun i =>
    if j_start ≤ i.val ∧ i.val < m - k then univ.filter (fun x : Fin q => x.val < d) else univ
  have hfilt : (univ : Finset (Fin m → Fin q)).filter (fun c =>
      ∀ i : Fin m, j_start ≤ i.val → i.val < m - k → (c i).val < d) =
      Fintype.piFinset dom := by
    ext c
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, dom]
    constructor
    · intro h i
      split_ifs with hi
      · exact mem_filter.mpr ⟨mem_univ _, h i hi.1 hi.2⟩
      · exact mem_univ _
    · intro h i h1 h2
      have := h i
      simp only [h1, h2, and_self, ↓reduceIte, mem_filter, mem_univ, true_and] at this
      exact this
  rw [hfilt, Fintype.card_piFinset]
  have hcard_dom : ∀ i : Fin m, (dom i).card =
      if j_start ≤ i.val ∧ i.val < m - k then d else q := by
    intro i
    simp only [dom]
    split_ifs
    · conv_rhs => rw [← Finset.card_range d]
      refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
      · intro x hx; exact mem_range.mpr (mem_filter.mp hx).2
      · intro x₁ _ x₂ _ h; exact Fin.ext h
      · intro n hn; exact ⟨⟨n, lt_of_lt_of_le (mem_range.mp hn) hdq⟩,
          mem_filter.mpr ⟨mem_univ _, mem_range.mp hn⟩, rfl⟩
    · simp
  rw [Finset.prod_congr rfl fun i _ => hcard_dom i]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  have hc1 : (univ.filter fun i : Fin m => j_start ≤ i.val ∧ i.val < m - k).card =
      if j_start < m - k then m - k - j_start else 0 := by
    split_ifs with hlt
    · rw [← Finset.card_range (m - k - j_start)]
      refine Finset.card_bij (fun i _ => i.val - j_start) ?_ ?_ ?_
      · intro i hi
        have := (mem_filter.mp hi).2
        exact mem_range.mpr (by omega)
      · intro i₁ hi₁ i₂ hi₂ heq
        have h1 := (mem_filter.mp hi₁).2
        have h2 := (mem_filter.mp hi₂).2
        exact Fin.ext (by omega)
      · intro n hn
        have hnlt := mem_range.mp hn
        exact ⟨⟨j_start + n, by omega⟩, mem_filter.mpr ⟨mem_univ _, by dsimp; omega, by dsimp; omega⟩, by dsimp; omega⟩
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i _ h; omega
  have hc2 : (univ.filter fun i : Fin m => ¬ (j_start ≤ i.val ∧ i.val < m - k)).card =
      m - (univ.filter fun i : Fin m => j_start ≤ i.val ∧ i.val < m - k).card := by
    have hsum := Finset.card_filter_add_card_filter_not
      (s := (univ : Finset (Fin m))) (p := fun i : Fin m => j_start ≤ i.val ∧ i.val < m - k)
    simp only [Finset.card_univ, Fintype.card_fin] at hsum
    omega
  rw [hc2, hc1]
  split_ifs with hlt
  · have heq : m - (m - k - j_start) = j_start + k := by omega
    rw [heq, pow_add]
    ring
  · simp only [pow_zero, one_mul, Nat.sub_zero]
    have heq : m = j_start + (m - j_start) := by omega
    conv_lhs => rw [heq]
    rw [pow_add]

private lemma card_lex_lt_eq_mixedRadixValue {m d k q : ℕ} (hkm : k < m) (hdq : d + 1 ≤ q)
    (a : Exponents m d) (ha : a ∈ exponentBox m d k) :
    ((univ : Finset (Fin m → Fin q)).filter fun c =>
      (∀ j : Fin m, j.val < m - k → (c j).val < d) ∧
      ∃ j : Fin m, (∀ i : Fin m, i < j → (c i).val = (a i).val) ∧ (c j).val < (a j).val).card =
    mixedRadixValue k q a := by
  classical
  have ha_props := (mem_filter.mp ha).2
  let fiber : Fin m → Finset (Fin m → Fin q) := fun j =>
    univ.filter fun c =>
      (∀ i : Fin m, i < j → (c i).val = (a i).val) ∧
      (c j).val < (a j).val ∧
      (∀ i : Fin m, j < i → i.val < m - k → (c i).val < d)
  have hdisj : Set.PairwiseDisjoint (↑(univ : Finset (Fin m))) fiber := by
    intro j₁ _ j₂ _ hne
    refine Finset.disjoint_left.mpr fun c h1 h2 => ?_
    have p1 := (mem_filter.mp h1).2
    have p2 := (mem_filter.mp h2).2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [p2.1 j₁ hlt] at p1
      exact lt_irrefl _ p1.2.1
    · rw [p1.1 j₂ hgt] at p2
      exact lt_irrefl _ p2.2.1
  have hunion : ((univ : Finset (Fin m → Fin q)).filter fun c =>
      (∀ j : Fin m, j.val < m - k → (c j).val < d) ∧
      ∃ j : Fin m, (∀ i : Fin m, i < j → (c i).val = (a i).val) ∧ (c j).val < (a j).val) =
      univ.biUnion fiber := by
    ext c
    simp only [mem_filter, mem_univ, true_and, mem_biUnion, fiber]
    constructor
    · rintro ⟨hc, j, hj_eq, hj_lt⟩
      exact ⟨j, hj_eq, hj_lt, fun i _ hi => hc i hi⟩
    · rintro ⟨j, hj_eq, hj_lt, hj_tail⟩
      refine ⟨fun i hi => ?_, j, hj_eq, hj_lt⟩
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · rw [hj_eq i hlt]
        exact ha_props.2 i hi
      · exact lt_trans hj_lt (ha_props.2 i hi)
      · exact hj_tail i hgt hi
  rw [hunion, Finset.card_biUnion hdisj]
  unfold mixedRadixValue
  refine Finset.sum_congr rfl fun j _ => ?_
  let dom : Fin m → Finset (Fin q) := fun i =>
    if i < j then {⟨(a i).val, lt_of_lt_of_le (a i).isLt hdq⟩}
    else if i = j then univ.filter fun x : Fin q => x.val < (a j).val
    else if i.val < m - k then univ.filter fun x : Fin q => x.val < d
    else univ
  have hfib_eq : fiber j = Fintype.piFinset dom := by
    ext c
    simp only [fiber, mem_filter, mem_univ, true_and, Fintype.mem_piFinset, dom]
    constructor
    · rintro ⟨h1, h2, h3⟩ i
      by_cases hi1 : i < j
      · simp only [hi1, ↓reduceIte, mem_singleton]
        exact Fin.ext (h1 i hi1)
      · by_cases hi2 : i = j
        · subst hi2
          simp only [lt_irrefl, ↓reduceIte, mem_filter, mem_univ, true_and]
          exact h2
        · have hgt : j < i := lt_of_le_of_ne (le_of_not_gt hi1) (Ne.symm hi2)
          simp only [hi1, hi2, ↓reduceIte]
          split_ifs with himk
          · exact mem_filter.mpr ⟨mem_univ _, h3 i hgt himk⟩
          · exact mem_univ _
    · intro h
      refine ⟨fun i hi => ?_, ?_, fun i hgt himk => ?_⟩
      · have := h i
        simp only [hi, ↓reduceIte, mem_singleton] at this
        exact congrArg Fin.val this
      · have := h j
        simp only [lt_irrefl, ↓reduceIte, mem_filter, mem_univ, true_and] at this
        exact this
      · have h1 : ¬ i < j := not_lt_of_gt hgt
        have h2 : i ≠ j := ne_of_gt hgt
        have := h i
        simp only [h1, h2, himk, ↓reduceIte, mem_filter, mem_univ, true_and] at this
        exact this
  rw [hfib_eq, Fintype.card_piFinset]
  have hcard_lt : ∀ n : ℕ, n ≤ q → (univ.filter fun x : Fin q => x.val < n).card = n := by
    intro n hn
    conv_rhs => rw [← Finset.card_range n]
    refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
    · intro x hx; exact mem_range.mpr (mem_filter.mp hx).2
    · intro x₁ _ x₂ _ h; exact Fin.ext h
    · intro t ht; exact ⟨⟨t, lt_of_lt_of_le (mem_range.mp ht) hn⟩,
        mem_filter.mpr ⟨mem_univ _, mem_range.mp ht⟩, rfl⟩
  have hcard_dom : ∀ i : Fin m, (dom i).card =
      if i < j then 1
      else if i = j then (a j).val
      else if i.val < m - k then d
      else q := by
    intro i
    simp only [dom]
    split_ifs
    · simp
    · exact hcard_lt (a j).val (le_of_lt (lt_of_lt_of_le (a j).isLt hdq))
    · exact hcard_lt d (by omega)
    · simp
  rw [Finset.prod_congr rfl fun i _ => hcard_dom i]
  rw [← Finset.mul_prod_erase univ _ (mem_univ j)]
  simp only [lt_irrefl, ↓reduceIte]
  congr 1
  have htail_val : ∀ i ∈ univ.erase j,
      (if i < j then 1 else if i = j then (a j).val else if i.val < m - k then d else q) =
      (if j < i then if i.val < m - k then d else q else 1) := by
    intro i hi
    have hne : i ≠ j := (mem_erase.mp hi).1
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hng : ¬ j < i := not_lt_of_gt hlt
      simp [hlt, hng]
    · have hnl : ¬ i < j := not_lt_of_gt hgt
      simp [hnl, hne, hgt]
  rw [Finset.prod_congr rfl htail_val]
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
  have hfilt_gt : (univ.erase j).filter (fun i : Fin m => j < i) =
      univ.filter (fun i : Fin m => j < i) := by
    ext i
    simp only [mem_filter, mem_erase, mem_univ, and_true, true_and]
    exact ⟨fun h => h.2, fun h => ⟨ne_of_gt h, h⟩⟩
  rw [hfilt_gt, Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  have hc1 : ((univ.filter fun i : Fin m => j < i).filter fun i => i.val < m - k).card =
      if j.val + 1 < m - k then m - k - (j.val + 1) else 0 := by
    split_ifs with hlt
    · conv_rhs => rw [← Finset.card_range (m - k - (j.val + 1))]
      refine Finset.card_bij (fun i _ => i.val - (j.val + 1)) ?_ ?_ ?_
      · intro i hi
        have h1 : j.val < i.val := (mem_filter.mp (mem_filter.mp hi).1).2
        have h2 : i.val < m - k := (mem_filter.mp hi).2
        exact mem_range.mpr (by omega)
      · intro i₁ hi₁ i₂ hi₂ heq
        have h1 : j.val < i₁.val := (mem_filter.mp (mem_filter.mp hi₁).1).2
        have h2 : j.val < i₂.val := (mem_filter.mp (mem_filter.mp hi₂).1).2
        exact Fin.ext (by omega)
      · intro n hn
        have hnlt := mem_range.mp hn
        exact ⟨⟨j.val + 1 + n, by omega⟩,
          mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, show j.val < j.val + 1 + n by omega⟩,
            by dsimp; omega⟩, by dsimp; omega⟩
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i hi hlt2
      have h1 : j.val < i.val := (mem_filter.mp hi).2
      omega
  have hc_all : (univ.filter fun i : Fin m => j < i).card = m - (j.val + 1) := by
    conv_rhs => rw [← Finset.card_range (m - (j.val + 1))]
    refine Finset.card_bij (fun i _ => i.val - (j.val + 1)) ?_ ?_ ?_
    · intro i hi
      have h1 : j.val < i.val := (mem_filter.mp hi).2
      have h2 := i.isLt
      exact mem_range.mpr (by omega)
    · intro i₁ hi₁ i₂ hi₂ heq
      have h1 : j.val < i₁.val := (mem_filter.mp hi₁).2
      have h2 : j.val < i₂.val := (mem_filter.mp hi₂).2
      exact Fin.ext (by omega)
    · intro n hn
      have hnlt := mem_range.mp hn
      exact ⟨⟨j.val + 1 + n, by omega⟩,
        mem_filter.mpr ⟨mem_univ _, show j.val < j.val + 1 + n by omega⟩, by dsimp; omega⟩
  have hc2 : ((univ.filter fun i : Fin m => j < i).filter fun i => ¬ i.val < m - k).card =
      (m - (j.val + 1)) - ((univ.filter fun i : Fin m => j < i).filter fun i => i.val < m - k).card := by
    have hsum := Finset.card_filter_add_card_filter_not
      (s := univ.filter fun i : Fin m => j < i) (p := fun i : Fin m => i.val < m - k)
    rw [hc_all] at hsum
    omega
  rw [hc2, hc1]
  split_ifs with hlt
  · have : m - (j.val + 1) - (m - k - (j.val + 1)) = k := by omega
    rw [this]
  · simp

theorem OMA.solution : OMA.R_arxiv_2608_17771_R1_H3_R1.H1 := by
  classical
  intro K instField instFintype d m k r hd hkm hkr hr hq
  let q := Fintype.card K
  have hq' : d + 1 ≤ q := hq
  let eK : Fin q ≃ K := (Fintype.equivFin K).symm
  let α : ℕ → K := fun n => if h : n < q then eK ⟨n, h⟩ else 0
  have hα_inj : ∀ a b, a < q → b < q → α a = α b → a = b := by
    intro a b ha hb heq
    simp only [α, ha, hb, ↓reduceDIte] at heq
    have := eK.injective heq
    exact congrArg Fin.val this
  have hcoord : ∀ x : Fin m → K, ∃ c : Fin m → Fin q, ∀ j, x j = α (c j).val := by
    intro x
    refine ⟨fun j => eK.symm (x j), fun j => ?_⟩
    simp only [α, (eK.symm (x j)).isLt, ↓reduceDIte, Fin.eta, Equiv.apply_symm_apply]
  by_cases hreq : r = m - k
  · -- Case r = m - k: complete intersection of g_j for j < m - k
    let ι : Fin r → (Fin m →₀ ℕ) := fun j => Finsupp.single ⟨j.val, by omega⟩ d
    let f : Fin r → MvPolynomial (Fin m) K := fun j => polyOfExp α (ι j)
    have hι_inj : Function.Injective ι := by
      intro j₁ j₂ heq
      have hval := congrArg (fun g : Fin m →₀ ℕ => g ⟨j₁.val, by omega⟩) heq
      simp only [ι, Finsupp.single_eq_same] at hval
      by_contra hne
      have hne' : (⟨j₂.val, by omega⟩ : Fin m) ≠ ⟨j₁.val, by omega⟩ :=
        fun h => hne (Fin.ext (congrArg Fin.val h).symm)
      simp only [Finsupp.single_apply, if_neg hne'] at hval
      omega
    have hpoly_eq : ∀ j : Fin r, f j = factor α ⟨j.val, by omega⟩ d := by
      intro j
      unfold f polyOfExp
      rw [Finset.prod_eq_single ⟨j.val, by omega⟩]
      · simp [ι]
      · intro i _ hne
        simp [ι, Ne.symm hne, factor]
      · intro h; exact absurd (mem_univ _) h
    refine ⟨f, ⟨linearIndependent_polyOfExp α ι hι_inj, ?_, ?_⟩, ?_⟩
    · intro j
      calc (f j).totalDegree ≤ ∑ i : Fin m, ι j i := totalDegree_polyOfExp α (ι j)
        _ = d := by simp [ι, Finsupp.single_apply]
    · apply ringKrullDim_quotient_le_of_g_mem hkm α
      intro j hj
      have hjr : j.val < r := by omega
      have hmem : f ⟨j.val, hjr⟩ ∈ Ideal.span (Set.range f) :=
        Ideal.subset_span ⟨⟨j.val, hjr⟩, rfl⟩
      rwa [hpoly_eq ⟨j.val, hjr⟩] at hmem
    · unfold rationalPointCount predictedMaximum
      rw [if_pos hreq]
      have hbij : (univ.filter fun x : Fin m → K => ∀ i : Fin r, MvPolynomial.eval x (f i) = 0).card =
          (univ.filter fun c : Fin m → Fin q => ∀ j : Fin m, j.val < m - k → (c j).val < d).card := by
        refine Finset.card_bij (fun x _ => fun j => eK.symm (x j)) ?_ ?_ ?_
        · intro x hx
          have hxf : ∀ i : Fin r, MvPolynomial.eval x (f i) = 0 := (mem_filter.mp hx).2
          refine mem_filter.mpr ⟨mem_univ _, fun j hj => ?_⟩
          have hi : MvPolynomial.eval (fun t => α (eK.symm (x t)).val) (polyOfExp α (ι ⟨j.val, by omega⟩)) = 0 := by
            have hxeq : (fun t => α (eK.symm (x t)).val) = x := by
              funext t; simp [α, (eK.symm (x t)).isLt]
            rw [hxeq]
            exact hxf ⟨j.val, by omega⟩
          rw [eval_polyOfExp_eq_zero_iff α hα_inj (ι ⟨j.val, by omega⟩)
            (fun t => by simp only [ι, Finsupp.single_apply]; split_ifs <;> omega)] at hi
          rcases hi with ⟨t, ht⟩
          simp only [ι, Finsupp.single_apply] at ht
          split_ifs at ht with htj
          · subst htj; exact ht
          · exact absurd ht (Nat.not_lt_zero _)
        · intro x₁ _ x₂ _ heq
          funext j
          exact eK.symm.injective (congrFun heq j)
        · intro c hc
          refine ⟨fun j => α (c j).val, mem_filter.mpr ⟨mem_univ _, fun i => ?_⟩, ?_⟩
          · rw [eval_polyOfExp_eq_zero_iff α hα_inj (ι i)
              (fun t => by simp only [ι, Finsupp.single_apply]; split_ifs <;> omega)]
            refine ⟨⟨i.val, by omega⟩, ?_⟩
            simp only [ι, Finsupp.single_eq_same]
            exact (mem_filter.mp hc).2 ⟨i.val, by omega⟩ (by dsimp; have := i.isLt; omega)
          · funext j
            simp [α, (c j).isLt]
      rw [hbij]
      have h0 := card_prod_box (m := m) (k := k) (d := d) (q := q) hkm (by omega) 0 (by omega)
      simp only [zero_le, true_implies, pow_zero, one_mul, Nat.sub_zero] at h0
      rw [if_pos (by omega)] at h0
      exact h0
  · -- Case m - k < r: add top r - (m - k) polynomials from exponentBox m d k
    have hlt_r : m - k < r := by omega
    let A := exponentBox m d k
    have hA_card : A.card + (m - k) = Nat.choose (m + d) d :=
      card_exponentBox_add m d k (by omega) hkm
    have ht1 : 1 ≤ r - (m - k) := by omega
    have ht2 : r - (m - k) ≤ A.card := by omega
    obtain ⟨a, ⟨haA, ha_rank⟩, ha_uniq⟩ := exists_unique_lexRank A (r - (m - k)) ht1 ht2
    let S : Finset (Exponents m d) := A.filter fun b => lexGreater b a ∨ b = a
    have hS_eq : S = insert a (A.filter fun b => lexGreater b a) := by
      ext b
      simp only [S, mem_filter, mem_insert]
      constructor
      · rintro ⟨hbA, hgt | rfl⟩
        · exact Or.inr ⟨hbA, hgt⟩
        · exact Or.inl rfl
      · rintro (rfl | ⟨hbA, hgt⟩)
        · exact ⟨haA, Or.inr rfl⟩
        · exact ⟨hbA, Or.inl hgt⟩
    have hS_card : S.card = r - (m - k) := by
      rw [hS_eq, Finset.card_insert_of_notMem (by simp [lexGreater_irrefl])]
      exact ha_rank
    have hsum_card : (m - k) + S.card = r := by omega
    let eS : Fin S.card ≃ {b // b ∈ S} := (Fintype.equivFinOfCardEq (by simp)).symm
    let eIdx : Fin r ≃ Fin (m - k) ⊕ {b // b ∈ S} :=
      ((finCongr hsum_card.symm).trans finSumFinEquiv.symm).trans (Equiv.sumCongr (Equiv.refl _) eS)
    let ι : Fin r → (Fin m →₀ ℕ) := fun i =>
      match eIdx i with
      | Sum.inl j => Finsupp.single ⟨j.val, by omega⟩ d
      | Sum.inr b => Finsupp.equivFunOnFinite.symm (fun j : Fin m => (b.1 j).val)
    let f : Fin r → MvPolynomial (Fin m) K := fun i => polyOfExp α (ι i)
    have hι_inj : Function.Injective ι := by
      intro i₁ i₂ heq
      apply eIdx.injective
      rcases h1 : eIdx i₁ with j₁ | b₁ <;> rcases h2 : eIdx i₂ with j₂ | b₂
      · simp only [ι, h1, h2] at heq
        congr 1
        have hval := congrArg (fun g : Fin m →₀ ℕ => g ⟨j₁.val, by omega⟩) heq
        simp only [Finsupp.single_eq_same] at hval
        by_contra hne
        have hne' : (⟨j₂.val, by omega⟩ : Fin m) ≠ ⟨j₁.val, by omega⟩ :=
          fun h => hne (Fin.ext (congrArg Fin.val h).symm)
        simp only [Finsupp.single_apply, if_neg hne'] at hval
        omega
      · simp only [ι, h1, h2] at heq
        have hval := congrArg (fun g : Fin m →₀ ℕ => g ⟨j₁.val, by omega⟩) heq
        simp only [Finsupp.single_eq_same] at hval
        change d = (b₂.1 ⟨j₁.val, by omega⟩).val at hval
        have hbA : b₂.1 ∈ A := (mem_filter.mp b₂.2).1
        have hlt := (mem_filter.mp hbA).2.2 ⟨j₁.val, by omega⟩ j₁.isLt
        omega
      · simp only [ι, h1, h2] at heq
        have hval := congrArg (fun g : Fin m →₀ ℕ => g ⟨j₂.val, by omega⟩) heq
        simp only [Finsupp.single_eq_same] at hval
        change (b₁.1 ⟨j₂.val, by omega⟩).val = d at hval
        have hbA : b₁.1 ∈ A := (mem_filter.mp b₁.2).1
        have hlt := (mem_filter.mp hbA).2.2 ⟨j₂.val, by omega⟩ j₂.isLt
        omega
      · simp only [ι, h1, h2] at heq
        congr 1
        apply Subtype.ext
        funext j
        have hval := congrArg (fun g : Fin m →₀ ℕ => g j) heq
        exact Fin.ext hval
    have hι_le_d : ∀ i : Fin r, ∑ j : Fin m, ι i j ≤ d := by
      intro i
      rcases h1 : eIdx i with j | b
      · simp [ι, h1, Finsupp.single_apply]
      · simp only [ι, h1]
        exact (mem_filter.mp (mem_filter.mp b.2).1).2.1
    have hι_le_q : ∀ i : Fin r, ∀ j : Fin m, ι i j ≤ q := by
      intro i j
      have h1 : ι i j ≤ ∑ t : Fin m, ι i t :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ j)
      have h2 := hι_le_d i
      omega
    refine ⟨f, ⟨linearIndependent_polyOfExp α ι hι_inj, ?_, ?_⟩, ?_⟩
    · intro i
      exact (totalDegree_polyOfExp α (ι i)).trans (hι_le_d i)
    · apply ringKrullDim_quotient_le_of_g_mem hkm α
      intro j hj
      let i := eIdx.symm (Sum.inl ⟨j.val, hj⟩)
      have hfi : f i = factor α j d := by
        unfold f polyOfExp
        have hιi : ι i = Finsupp.single j d := by
          simp [ι, i]
        rw [hιi, Finset.prod_eq_single j]
        · simp
        · intro t _ hne
          simp [Ne.symm hne, factor]
        · intro h; exact absurd (mem_univ j) h
      rw [← hfi]
      exact Ideal.subset_span ⟨i, rfl⟩
    · unfold rationalPointCount predictedMaximum
      rw [if_neg hreq]
      have hfilt_a : A.filter (fun x => (A.filter fun b => lexGreater b x).card + 1 = r - (m - k)) = {a} := by
        ext x
        simp only [mem_filter, mem_singleton]
        exact ⟨fun hx => ha_uniq x hx, fun hx => hx ▸ ⟨haA, ha_rank⟩⟩
      rw [hfilt_a, Finset.sum_singleton]
      have hbij : (univ.filter fun x : Fin m → K => ∀ i : Fin r, MvPolynomial.eval x (f i) = 0).card =
          ((univ : Finset (Fin m → Fin q)).filter fun c =>
            (∀ j : Fin m, j.val < m - k → (c j).val < d) ∧
            ∃ j : Fin m, (∀ i : Fin m, i < j → (c i).val = (a i).val) ∧ (c j).val < (a j).val).card := by
        refine Finset.card_bij (fun x _ => fun j => eK.symm (x j)) ?_ ?_ ?_
        · intro x hx
          have hxf : ∀ i : Fin r, MvPolynomial.eval x (f i) = 0 := (mem_filter.mp hx).2
          have hxeq : (fun t => α (eK.symm (x t)).val) = x := by
            funext t; simp [α, (eK.symm (x t)).isLt]
          have hc_base : ∀ j : Fin m, j.val < m - k → (eK.symm (x j)).val < d := by
            intro j hj
            let i := eIdx.symm (Sum.inl ⟨j.val, hj⟩)
            have hi := hxf i
            rw [← hxeq] at hi
            rw [eval_polyOfExp_eq_zero_iff α hα_inj (ι i) (hι_le_q i)] at hi
            rcases hi with ⟨t, ht⟩
            simp only [ι, i, Equiv.apply_symm_apply, Finsupp.single_apply] at ht
            split_ifs at ht with htj
            · subst htj; exact ht
            · exact absurd ht (Nat.not_lt_zero _)
          refine mem_filter.mpr ⟨mem_univ _, hc_base, ?_⟩
          rw [← lex_zero_iff (by omega) a haA _ hc_base]
          intro b hbA hba
          let i := eIdx.symm (Sum.inr ⟨b, mem_filter.mpr ⟨hbA, hba⟩⟩)
          have hi := hxf i
          rw [← hxeq] at hi
          rw [eval_polyOfExp_eq_zero_iff α hα_inj (ι i) (hι_le_q i)] at hi
          rcases hi with ⟨j, hj⟩
          simp only [ι, i, Equiv.apply_symm_apply] at hj
          exact ⟨j, hj⟩
        · intro x₁ _ x₂ _ heq
          funext j
          exact eK.symm.injective (congrFun heq j)
        · intro c hc
          rcases (mem_filter.mp hc).2 with ⟨hc_base, hc_lex⟩
          refine ⟨fun j => α (c j).val, mem_filter.mpr ⟨mem_univ _, fun i => ?_⟩, ?_⟩
          · rw [eval_polyOfExp_eq_zero_iff α hα_inj (ι i) (hι_le_q i)]
            rcases h1 : eIdx i with j | b
            · refine ⟨⟨j.val, by omega⟩, ?_⟩
              simp only [ι, h1, Finsupp.single_eq_same]
              exact hc_base ⟨j.val, by omega⟩ j.isLt
            · have hall := (lex_zero_iff (by omega) a haA c hc_base).mpr hc_lex
              rcases mem_filter.mp b.2 with ⟨hbA, hba⟩
              obtain ⟨j, hj⟩ := hall b.1 hbA hba
              refine ⟨j, ?_⟩
              simp only [ι, h1]
              exact hj
          · funext j
            simp [α, (c j).isLt]
      rw [hbij]
      exact card_lex_lt_eq_mixedRadixValue hkm hq' a haA
