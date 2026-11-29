import OMAStatements.S_oeis_a241938

/-!
# Proof of OEIS A241938

We establish the exact degree-6 polynomial closed form
`360 * a(n) = 53*n^6 + 450*n^5 + 1535*n^4 + 2730*n^3 + 2732*n^2 + 1500*n + 360`
for all `n : ℕ`, by factoring out the two endpoints `(x 0, x 5)` given the sum `s`
of the four middle entries `(x 1, x 2, x 3, x 4)`, counting bounded 4-tuples summing
to `s` via disjoint bad events for `n < s ≤ 2 * n`, and evaluating the resulting
polynomial sum over `ℚ`. Both the 7th-order recurrence and the rational generating
function follow immediately.
-/

section Helpers

open OMA.S_oeis_a241938

private def countTuple (k m s : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin k → Fin (m + 1))).filter (fun y => ∑ i, (y i : ℕ) = s)).card

private lemma good_iff {n : ℕ} (x : Fin 6 → Fin (n + 1)) :
    good x = true ↔
      (x 0 : ℕ) + ((x 1 : ℕ) + (x 2 : ℕ) + (x 3 : ℕ) + (x 4 : ℕ)) ≤ 2 * n ∧
      ((x 1 : ℕ) + (x 2 : ℕ) + (x 3 : ℕ) + (x 4 : ℕ)) + (x 5 : ℕ) ≤ 2 * n := by
  unfold good
  rw [decide_eq_true_eq]
  have h0 : ∑ t ∈ Finset.range 5, OMA.S_oeis_a241938.get x (0 + t) =
      (x 0 : ℕ) + ((x 1 : ℕ) + (x 2 : ℕ) + (x 3 : ℕ) + (x 4 : ℕ)) := by
    simp [Finset.sum_range_succ, OMA.S_oeis_a241938.get]
    omega
  have h1 : ∑ t ∈ Finset.range 5, OMA.S_oeis_a241938.get x (1 + t) =
      ((x 1 : ℕ) + (x 2 : ℕ) + (x 3 : ℕ) + (x 4 : ℕ)) + (x 5 : ℕ) := by
    simp [Finset.sum_range_succ, OMA.S_oeis_a241938.get]
  constructor
  · intro h
    exact ⟨h0 ▸ h 0 (by omega), h1 ▸ h 1 (by omega)⟩
  · rintro ⟨ha, hb⟩ i hi
    interval_cases i
    · rw [h0]; exact ha
    · rw [h1]; exact hb

private lemma card_fin_le_sub (n s : ℕ) (hs : s ≤ 2 * n) :
    ((Finset.univ : Finset (Fin (n + 1))).filter (fun u : Fin (n + 1) => (u : ℕ) + s ≤ 2 * n)).card =
      min n (2 * n - s) + 1 := by
  rw [← Finset.card_range (min n (2 * n - s) + 1)]
  refine Finset.card_bij (fun u _ => (u : ℕ)) ?_ ?_ ?_
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    simp only [Finset.mem_range]
    omega
  · intro u₁ _ u₂ _ h
    exact Fin.ext h
  · intro k hk
    simp only [Finset.mem_range] at hk
    refine ⟨⟨k, by omega⟩, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega

private lemma card_fin_le_sub_gt (n s : ℕ) (hs : 2 * n < s) :
    ((Finset.univ : Finset (Fin (n + 1))).filter (fun u : Fin (n + 1) => (u : ℕ) + s ≤ 2 * n)).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro u _
  omega

private lemma a_nat_eq_sum (n : ℕ) :
    ((Finset.univ : Finset (Fin 6 → Fin (n + 1))).filter (fun x => good x)).card =
      ∑ s ∈ Finset.range (2 * n + 1), countTuple 4 n s * (min n (2 * n - s) + 1) ^ 2 := by
  let P : (Fin 4 → Fin (n + 1)) × Fin (n + 1) × Fin (n + 1) → Prop := fun p =>
    (p.2.1 : ℕ) + (∑ i : Fin 4, (p.1 i : ℕ)) ≤ 2 * n ∧
    (∑ i : Fin 4, (p.1 i : ℕ)) + (p.2.2 : ℕ) ≤ 2 * n
  have hbij :
      ((Finset.univ : Finset (Fin 6 → Fin (n + 1))).filter (fun x => good x)).card =
      ((Finset.univ : Finset ((Fin 4 → Fin (n + 1)) × Fin (n + 1) × Fin (n + 1))).filter P).card := by
    refine Finset.card_bij
      (fun x _ => (fun j : Fin 4 => x ⟨j.1 + 1, by omega⟩, x 0, x 5)) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rw [good_iff] at hx
      have hsum : ∑ i : Fin 4, (x ⟨i.1 + 1, by omega⟩ : ℕ) =
          (x 1 : ℕ) + (x 2 : ℕ) + (x 3 : ℕ) + (x 4 : ℕ) := by
        simp [Fin.sum_univ_four]
      simpa [P, hsum] using hx
    · intro x₁ _ x₂ _ h
      have h1 : ∀ j : Fin 4, x₁ ⟨j.1 + 1, by omega⟩ = x₂ ⟨j.1 + 1, by omega⟩ :=
        fun j => congrFun (congrArg Prod.fst h) j
      have h0 : x₁ 0 = x₂ 0 := congrArg (fun p => p.2.1) h
      have h5 : x₁ 5 = x₂ 5 := congrArg (fun p => p.2.2) h
      funext i
      fin_cases i
      · exact h0
      · exact h1 0
      · exact h1 1
      · exact h1 2
      · exact h1 3
      · exact h5
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      let x : Fin 6 → Fin (n + 1) := ![p.2.1, p.1 0, p.1 1, p.1 2, p.1 3, p.2.2]
      refine ⟨x, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [good_iff]
        have hsum : ∑ i : Fin 4, (p.1 i : ℕ) =
            (p.1 0 : ℕ) + (p.1 1 : ℕ) + (p.1 2 : ℕ) + (p.1 3 : ℕ) := by
          simp [Fin.sum_univ_four]
        simpa [x, P, hsum] using hp
      · refine Prod.ext ?_ (Prod.ext rfl rfl)
        funext j
        fin_cases j <;> rfl
  rw [hbij]
  have hprod :
      ((Finset.univ : Finset ((Fin 4 → Fin (n + 1)) × Fin (n + 1) × Fin (n + 1))).filter P).card =
      ∑ y : Fin 4 → Fin (n + 1),
        if ∑ i, (y i : ℕ) ≤ 2 * n then (min n (2 * n - ∑ i, (y i : ℕ)) + 1) ^ 2 else 0 := by
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun y _ => ?_
    set s := ∑ i : Fin 4, (y i : ℕ)
    have hinner :
        (∑ u : Fin (n + 1), ∑ v : Fin (n + 1),
          if (u : ℕ) + s ≤ 2 * n ∧ s + (v : ℕ) ≤ 2 * n then 1 else 0) =
        ((Finset.univ : Finset (Fin (n + 1))).filter (fun u : Fin (n + 1) => (u : ℕ) + s ≤ 2 * n)).card ^ 2 := by
      have h1 : ∀ u : Fin (n + 1),
          (∑ v : Fin (n + 1), if (u : ℕ) + s ≤ 2 * n ∧ s + (v : ℕ) ≤ 2 * n then 1 else 0) =
          (if (u : ℕ) + s ≤ 2 * n then 1 else 0) *
          ((Finset.univ : Finset (Fin (n + 1))).filter (fun v : Fin (n + 1) => (v : ℕ) + s ≤ 2 * n)).card := by
        intro u
        by_cases hu : (u : ℕ) + s ≤ 2 * n
        · simp only [hu, true_and, ↓reduceIte, one_mul]
          rw [Finset.card_eq_sum_ones, Finset.sum_filter]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [add_comm]
        · simp [hu]
      simp_rw [h1, ← Finset.sum_mul]
      rw [sq]
      congr 1
      rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    have hEq :
        (∑ p : Fin (n + 1) × Fin (n + 1), if P (y, p) then 1 else 0) =
        ∑ u : Fin (n + 1), ∑ v : Fin (n + 1),
          if (u : ℕ) + s ≤ 2 * n ∧ s + (v : ℕ) ≤ 2 * n then 1 else 0 := by
      rw [Fintype.sum_prod_type]
    rw [hEq, hinner]
    by_cases hs : s ≤ 2 * n
    · simp [hs, card_fin_le_sub n s hs]
    · simp [hs, card_fin_le_sub_gt n s (by omega)]
  rw [hprod]
  have hfilt :
      (∑ y : Fin 4 → Fin (n + 1),
        if ∑ i, (y i : ℕ) ≤ 2 * n then (min n (2 * n - ∑ i, (y i : ℕ)) + 1) ^ 2 else 0) =
      ∑ y ∈ (Finset.univ : Finset (Fin 4 → Fin (n + 1))).filter (fun y => ∑ i, (y i : ℕ) ≤ 2 * n),
        (min n (2 * n - ∑ i, (y i : ℕ)) + 1) ^ 2 := by
    rw [Finset.sum_filter]
  rw [hfilt]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun y : Fin 4 → Fin (n + 1) => ∑ i, (y i : ℕ))
    (t := Finset.range (2 * n + 1))]
  · refine Finset.sum_congr rfl fun s hs => ?_
    have hs' : s ≤ 2 * n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    have hset :
        ((Finset.univ : Finset (Fin 4 → Fin (n + 1))).filter
          (fun y => ∑ i, (y i : ℕ) ≤ 2 * n)).filter (fun y => ∑ i, (y i : ℕ) = s) =
        (Finset.univ : Finset (Fin 4 → Fin (n + 1))).filter (fun y => ∑ i, (y i : ℕ) = s) := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · exact fun h => h.2
      · intro h; exact ⟨h ▸ hs', h⟩
    rw [hset]
    calc ∑ y ∈ (Finset.univ : Finset (Fin 4 → Fin (n + 1))).filter (fun y => ∑ i, (y i : ℕ) = s),
            (min n (2 * n - ∑ i, (y i : ℕ)) + 1) ^ 2
        = ∑ _y ∈ (Finset.univ : Finset (Fin 4 → Fin (n + 1))).filter (fun y => ∑ i, (y i : ℕ) = s),
            (min n (2 * n - s) + 1) ^ 2 := by
          refine Finset.sum_congr rfl fun y hy => ?_
          rw [(Finset.mem_filter.mp hy).2]
      _ = countTuple 4 n s * (min n (2 * n - s) + 1) ^ 2 := by
          rw [Finset.sum_const, smul_eq_mul, countTuple]
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    exact Finset.mem_range.mpr (by omega)

private lemma countTuple_zero (m s : ℕ) :
    countTuple 0 m s = if s = 0 then 1 else 0 := by
  unfold countTuple
  by_cases hs : s = 0
  · subst hs; simp
  · simp [hs, eq_comm]

private lemma countTuple_succ (k m s : ℕ) (hsm : s ≤ m) :
    countTuple (k + 1) m s = ∑ t ∈ Finset.range (s + 1), countTuple k m t := by
  unfold countTuple
  rw [Finset.card_eq_sum_card_fiberwise
    (f := fun y : Fin (k + 1) → Fin (m + 1) => ∑ i : Fin k, (y i.succ : ℕ))
    (t := Finset.range (s + 1))]
  · refine Finset.sum_congr rfl fun t ht => ?_
    have ht' : t ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    refine Finset.card_bij (fun y _ => fun i : Fin k => y i.succ) ?_ ?_ ?_
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      exact hy.2
    · intro y₁ hy₁ y₂ hy₂ h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy₁ hy₂
      rw [Fin.sum_univ_succ] at hy₁ hy₂
      funext i
      refine Fin.cases ?_ (fun j => congrFun h j) i
      ext
      omega
    · intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
      let y : Fin (k + 1) → Fin (m + 1) := Fin.cons ⟨s - t, by omega⟩ z
      refine ⟨y, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨?_, ?_⟩
        · rw [Fin.sum_univ_succ]
          simp only [y, Fin.cons_zero, Fin.cons_succ]
          omega
        · simp only [y, Fin.cons_succ]
          exact hz
      · funext j; rfl
  · intro y hy
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hy
    rw [Fin.sum_univ_succ] at hy
    exact Finset.mem_coe.mpr (Finset.mem_range.mpr (by dsimp only; omega))

private lemma sum_range_add_choose (k s : ℕ) :
    ∑ t ∈ Finset.range (s + 1), (t + k).choose k = (s + k + 1).choose (k + 1) := by
  induction s with
  | zero => simp [Nat.choose_self]
  | succ s ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : s + 1 + k + 1 = (s + k + 1) + 1 := by omega
    have h2 : s + 1 + k = s + k + 1 := by omega
    rw [h1, h2, Nat.choose_succ_succ (s + k + 1) k]
    rw [add_comm]

private lemma countTuple_le (k m s : ℕ) (hsm : s ≤ m) :
    countTuple (k + 1) m s = (s + k).choose k := by
  induction k generalizing s with
  | zero =>
    rw [countTuple_succ 0 m s hsm]
    simp_rw [countTuple_zero]
    rw [Finset.sum_ite_eq']
    simp
  | succ k ih =>
    rw [countTuple_succ (k + 1) m s hsm]
    have hcongr : ∑ t ∈ Finset.range (s + 1), countTuple (k + 1) m t =
        ∑ t ∈ Finset.range (s + 1), (t + k).choose k := by
      refine Finset.sum_congr rfl fun t ht => ih t (by
        have := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht); omega)
    rw [hcongr, sum_range_add_choose, add_assoc]

private lemma countTuple_4_le (n s : ℕ) (hsn : s ≤ n) :
    countTuple 4 n s = (s + 3).choose 3 :=
  countTuple_le 3 n s hsn

private lemma countTuple_4_gt (n s : ℕ) (hns : n < s) (hs2n : s ≤ 2 * n) :
    countTuple 4 n s + 4 * (s - n + 2).choose 3 = (s + 3).choose 3 := by
  let S : Finset (Fin 4 → Fin (s + 1)) :=
    (Finset.univ : Finset (Fin 4 → Fin (s + 1))).filter (fun y => ∑ i, (y i : ℕ) = s)
  have hS : S.card = (s + 3).choose 3 := countTuple_4_le s s (le_refl s)
  have hsplit := Finset.card_filter_add_card_filter_not (s := S)
    (p := fun y => ∀ i : Fin 4, (y i : ℕ) ≤ n)
  have hgood : (S.filter (fun y => ∀ i : Fin 4, (y i : ℕ) ≤ n)).card = countTuple 4 n s := by
    unfold countTuple
    refine Finset.card_bij
      (fun y hy => fun i : Fin 4 =>
        ⟨(y i : ℕ), Nat.lt_succ_of_le ((Finset.mem_filter.mp hy).2 i)⟩) ?_ ?_ ?_
    · intro y hy
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      exact hy.1
    · intro y₁ _ y₂ _ h
      funext i
      have hi := congrFun h i
      exact Fin.ext (Fin.mk.inj hi)
    · intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
      refine ⟨fun i => ⟨(z i : ℕ), by have := (z i).isLt; omega⟩, ?_, ?_⟩
      · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨hz, fun i => by have := (z i).isLt; omega⟩
      · funext i; ext; rfl
  let Bad (j : Fin 4) : Finset (Fin 4 → Fin (s + 1)) := S.filter (fun y => n < (y j : ℕ))
  have hbad_eq : S.filter (fun y => ¬ ∀ i : Fin 4, (y i : ℕ) ≤ n) =
      (Finset.univ : Finset (Fin 4)).biUnion Bad := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and, Bad, not_forall,
      not_le]
    exact ⟨fun ⟨hy, i, hi⟩ => ⟨i, hy, hi⟩, fun ⟨i, hy, hi⟩ => ⟨hy, i, hi⟩⟩
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin 4))) Bad := by
    intro j₁ _ j₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro y hy₁ hy₂
    simp only [Bad, S, Finset.mem_filter, Finset.mem_univ, true_and] at hy₁ hy₂
    have hsum_ge : (y j₁ : ℕ) + (y j₂ : ℕ) ≤ ∑ i : Fin 4, (y i : ℕ) := by
      have hsub : ({j₁, j₂} : Finset (Fin 4)) ⊆ Finset.univ := Finset.subset_univ _
      have := Finset.sum_le_sum_of_subset (f := fun i : Fin 4 => (y i : ℕ)) hsub
      simpa [Finset.sum_pair hne] using this
    omega
  have hbad_card : ∀ j : Fin 4, (Bad j).card = (s - n + 2).choose 3 := by
    intro j
    have htarget : countTuple 4 (s - (n + 1)) (s - (n + 1)) = (s - n + 2).choose 3 := by
      rw [countTuple_4_le _ _ (le_refl _)]
      congr 1; omega
    rw [← htarget]
    unfold countTuple
    refine Finset.card_bij
      (fun y hy => fun i : Fin 4 =>
        if hij : i = j then ⟨(y j : ℕ) - (n + 1), by
          have hy' := (Finset.mem_filter.mp hy).1
          have := (Finset.mem_filter.mp hy').2
          have hle : (y j : ℕ) ≤ ∑ k : Fin 4, (y k : ℕ) :=
            Finset.single_le_sum (f := fun k : Fin 4 => (y k : ℕ))
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
          omega⟩
        else ⟨(y i : ℕ), by
          have hy' := Finset.mem_filter.mp hy
          have hsum := (Finset.mem_filter.mp hy'.1).2
          have hj := hy'.2
          have hpair : (y i : ℕ) + (y j : ℕ) ≤ ∑ k : Fin 4, (y k : ℕ) := by
            have hsub : ({i, j} : Finset (Fin 4)) ⊆ Finset.univ := Finset.subset_univ _
            have := Finset.sum_le_sum_of_subset (f := fun k : Fin 4 => (y k : ℕ)) hsub
            simpa [Finset.sum_pair hij] using this
          omega⟩) ?_ ?_ ?_
    · intro y hy
      simp only [Bad, S, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      have hsum_split := Finset.add_sum_erase Finset.univ (fun i : Fin 4 => (y i : ℕ))
        (Finset.mem_univ j)
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      simp only [↓reduceDIte]
      have herase :
          ∑ x ∈ Finset.univ.erase j,
            (if hij : x = j then (⟨(y j : ℕ) - (n + 1), by
                have hle : (y j : ℕ) ≤ ∑ k : Fin 4, (y k : ℕ) :=
                  Finset.single_le_sum (f := fun k : Fin 4 => (y k : ℕ))
                    (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
                omega⟩ : Fin (s - (n + 1) + 1))
              else (⟨(y x : ℕ), by
                have hpair : (y x : ℕ) + (y j : ℕ) ≤ ∑ k : Fin 4, (y k : ℕ) := by
                  have hsub : ({x, j} : Finset (Fin 4)) ⊆ Finset.univ := Finset.subset_univ _
                  have := Finset.sum_le_sum_of_subset (f := fun k : Fin 4 => (y k : ℕ)) hsub
                  simpa [Finset.sum_pair hij] using this
                omega⟩ : Fin (s - (n + 1) + 1))).val =
          ∑ x ∈ Finset.univ.erase j, (y x : ℕ) := by
        refine Finset.sum_congr rfl fun x hx => ?_
        have hne : x ≠ j := (Finset.mem_erase.mp hx).1
        simp [hne]
      rw [herase]
      omega
    · intro y₁ hy₁ y₂ hy₂ h
      simp only [Bad, S, Finset.mem_filter, Finset.mem_univ, true_and] at hy₁ hy₂
      funext i
      have hi := congrArg Fin.val (congrFun h i)
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceDIte] at hi
        ext; omega
      · simp only [hij, ↓reduceDIte] at hi
        exact Fin.ext hi
    · intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
      let y : Fin 4 → Fin (s + 1) := fun i =>
        if i = j then ⟨(z j : ℕ) + (n + 1), by have := (z j).isLt; omega⟩
        else ⟨(z i : ℕ), by have := (z i).isLt; omega⟩
      refine ⟨y, ?_, ?_⟩
      · simp only [Bad, S, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨?_, ?_⟩
        · have h1 := Finset.add_sum_erase Finset.univ (fun i : Fin 4 => (z i : ℕ))
            (Finset.mem_univ j)
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
          have herase : ∑ x ∈ Finset.univ.erase j, (y x : ℕ) =
              ∑ x ∈ Finset.univ.erase j, (z x : ℕ) := by
            refine Finset.sum_congr rfl fun x hx => ?_
            simp [y, (Finset.mem_erase.mp hx).1]
          rw [herase]
          simp only [y, ↓reduceIte]
          omega
        · simp only [y, ↓reduceIte]; omega
      · funext i
        by_cases hij : i = j
        · subst hij; ext; simp [y]
        · ext; simp [y, hij]
  rw [hgood, hbad_eq, Finset.card_biUnion hdisj, hS] at hsplit
  simp_rw [hbad_card] at hsplit
  simpa using hsplit

private lemma choose_three_rat (m : ℕ) :
    ((m + 3).choose 3 : ℚ) = ((m : ℚ) + 3) * ((m : ℚ) + 2) * ((m : ℚ) + 1) / 6 := by
  have h : 6 * (m + 3).choose 3 = (m + 3) * (m + 2) * (m + 1) := by
    have h1 := Nat.descFactorial_eq_factorial_mul_choose (m + 3) 3
    simp [Nat.descFactorial_succ, Nat.factorial] at h1
    linarith
  have hq : (6 : ℚ) * ((m + 3).choose 3 : ℚ) = ((m : ℚ) + 3) * ((m : ℚ) + 2) * ((m : ℚ) + 1) := by
    exact_mod_cast h
  linarith

private lemma sum_pow0 (n : ℕ) : ∑ _k ∈ Finset.range n, (1 : ℚ) = n := by
  simp

private lemma sum_pow1 (n : ℕ) :
    ∑ k ∈ Finset.range n, (k : ℚ) = (n : ℚ) * ((n : ℚ) - 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private lemma sum_pow2 (n : ℕ) :
    ∑ k ∈ Finset.range n, (k : ℚ) ^ 2 = (n : ℚ) * ((n : ℚ) - 1) * (2 * n - 1) / 6 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private lemma sum_pow3 (n : ℕ) :
    ∑ k ∈ Finset.range n, (k : ℚ) ^ 3 = ((n : ℚ) * ((n : ℚ) - 1) / 2) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private lemma sum_pow4 (n : ℕ) :
    ∑ k ∈ Finset.range n, (k : ℚ) ^ 4 =
      (n : ℚ) * ((n : ℚ) - 1) * (2 * n - 1) * (3 * n ^ 2 - 3 * n - 1) / 30 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private lemma sum_pow5 (n : ℕ) :
    ∑ k ∈ Finset.range n, (k : ℚ) ^ 5 =
      (n : ℚ) ^ 2 * ((n : ℚ) - 1) ^ 2 * (2 * n ^ 2 - 2 * n - 1) / 12 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private lemma sum_choose3_range (n : ℕ) :
    ∑ s ∈ Finset.range (n + 1), ((s + 3).choose 3 : ℚ) =
      ((n : ℚ) + 4) * ((n : ℚ) + 3) * ((n : ℚ) + 2) * ((n : ℚ) + 1) / 24 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, choose_three_rat]
    push_cast
    ring

private lemma a_closed (n : ℕ) :
    360 * (a n : ℚ) =
      53 * (n : ℚ) ^ 6 + 450 * (n : ℚ) ^ 5 + 1535 * (n : ℚ) ^ 4 +
      2730 * (n : ℚ) ^ 3 + 2732 * (n : ℚ) ^ 2 + 1500 * (n : ℚ) + 360 := by
  have ha_nat : (a n : ℚ) =
      ((∑ s ∈ Finset.range (2 * n + 1),
        countTuple 4 n s * (min n (2 * n - s) + 1) ^ 2 : ℕ) : ℚ) := by
    unfold a
    rw [a_nat_eq_sum]
    norm_cast
  rw [ha_nat]
  have h2n : 2 * n + 1 = (n + 1) + n := by omega
  rw [h2n, Finset.sum_range_add, Nat.cast_add, Nat.cast_sum, Nat.cast_sum]
  have hpart1 :
      ∑ s ∈ Finset.range (n + 1),
        ((countTuple 4 n s * (min n (2 * n - s) + 1) ^ 2 : ℕ) : ℚ) =
      ((n : ℚ) + 1) ^ 2 *
        (((n : ℚ) + 4) * ((n : ℚ) + 3) * ((n : ℚ) + 2) * ((n : ℚ) + 1) / 24) := by
    rw [← sum_choose3_range, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hsn : s ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    rw [countTuple_4_le n s hsn, Nat.min_eq_left (by omega)]
    push_cast
    ring
  have hpart2 :
      ∑ k ∈ Finset.range n,
        ((countTuple 4 n (n + 1 + k) * (min n (2 * n - (n + 1 + k)) + 1) ^ 2 : ℕ) : ℚ) =
      ∑ k ∈ Finset.range n,
        (((n : ℚ) ^ 5 + 9 * (n : ℚ) ^ 4 + 26 * (n : ℚ) ^ 3) / 6 * (1 : ℚ) +
         (((n : ℚ) ^ 4 - 70 * (n : ℚ) ^ 2) / 6 * (k : ℚ) +
         (((-2 * (n : ℚ) ^ 3 - 42 * (n : ℚ) ^ 2 + 62 * (n : ℚ)) / 6) * (k : ℚ) ^ 2 +
         (((-6 * (n : ℚ) ^ 2 + 48 * (n : ℚ) - 18) / 6) * (k : ℚ) ^ 3 +
         (((9 * (n : ℚ) - 15) / 6) * (k : ℚ) ^ 4 +
         ((-3 : ℚ) / 6) * (k : ℚ) ^ 5))))) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkn : k < n := Finset.mem_range.mp hk
    have hgt := countTuple_4_gt n (n + 1 + k) (by omega) (by omega)
    have hgt_q : (countTuple 4 n (n + 1 + k) : ℚ) +
        4 * (((n + 1 + k) - n + 2).choose 3 : ℚ) = ((n + 1 + k + 3).choose 3 : ℚ) := by
      exact_mod_cast hgt
    have hsub1 : (n + 1 + k) - n + 2 = k + 3 := by omega
    rw [hsub1, choose_three_rat, choose_three_rat] at hgt_q
    have hc : (countTuple 4 n (n + 1 + k) : ℚ) =
        (((n + 1 + k : ℕ) : ℚ) + 3) * (((n + 1 + k : ℕ) : ℚ) + 2) *
          (((n + 1 + k : ℕ) : ℚ) + 1) / 6 -
        4 * (((k : ℚ) + 3) * ((k : ℚ) + 2) * ((k : ℚ) + 1) / 6) := by
      linarith
    have hmin : min n (2 * n - (n + 1 + k)) + 1 = n - k := by omega
    rw [hmin, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub (by omega : k ≤ n), hc]
    push_cast
    ring
  rw [hpart1, hpart2]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, sum_pow0, sum_pow1, sum_pow2,
    sum_pow3, sum_pow4, sum_pow5]
  ring

private lemma a_recurrence (n : ℕ) (hn : 8 ≤ n) :
    (a n : ℚ) = 7 * a (n - 1) - 21 * a (n - 2) + 35 * a (n - 3) - 35 * a (n - 4) +
      21 * a (n - 5) - 7 * a (n - 6) + a (n - 7) := by
  have h0 := a_closed n
  have h1 := a_closed (n - 1)
  have h2 := a_closed (n - 2)
  have h3 := a_closed (n - 3)
  have h4 := a_closed (n - 4)
  have h5 := a_closed (n - 5)
  have h6 := a_closed (n - 6)
  have h7 := a_closed (n - 7)
  rw [Nat.cast_sub (by omega : 1 ≤ n)] at h1
  rw [Nat.cast_sub (by omega : 2 ≤ n)] at h2
  rw [Nat.cast_sub (by omega : 3 ≤ n)] at h3
  rw [Nat.cast_sub (by omega : 4 ≤ n)] at h4
  rw [Nat.cast_sub (by omega : 5 ≤ n)] at h5
  rw [Nat.cast_sub (by omega : 6 ≤ n)] at h6
  rw [Nat.cast_sub (by omega : 7 ≤ n)] at h7
  push_cast at h1 h2 h3 h4 h5 h6 h7
  linarith

private lemma a_val_1 : (a 1 : ℚ) = 26 := by have := a_closed 1; norm_num at this; linarith
private lemma a_val_2 : (a 2 : ℚ) = 218 := by have := a_closed 2; norm_num at this; linarith
private lemma a_val_3 : (a 3 : ℚ) = 1043 := by have := a_closed 3; norm_num at this; linarith
private lemma a_val_4 : (a 4 : ℚ) = 3599 := by have := a_closed 4; norm_num at this; linarith
private lemma a_val_5 : (a 5 : ℚ) = 10031 := by have := a_closed 5; norm_num at this; linarith
private lemma a_val_6 : (a 6 : ℚ) = 24052 := by have := a_closed 6; norm_num at this; linarith
private lemma a_val_7 : (a 7 : ℚ) = 51570 := by have := a_closed 7; norm_num at this; linarith

end Helpers

open PowerSeries OMA.S_oeis_a241938 in
theorem OMA.solution : type_of% @OMA.S_oeis_a241938.main := by
  refine ⟨?_, a_recurrence⟩
  set F : PowerSeries ℚ := PowerSeries.mk (fun n => if n < 1 then 0 else (a n : ℚ))
  have hmul :
      F * ((1 - X) ^ 7 : PowerSeries ℚ) =
      F - (7 : ℚ) • (X ^ 1 * F) + (21 : ℚ) • (X ^ 2 * F) - (35 : ℚ) • (X ^ 3 * F) +
        (35 : ℚ) • (X ^ 4 * F) - (21 : ℚ) • (X ^ 5 * F) + (7 : ℚ) • (X ^ 6 * F) - X ^ 7 * F := by
    simp only [Algebra.smul_def, map_ofNat]
    ring
  have hrhs :
      (X * (26 + 36 * X + 63 * X ^ 2 - 34 * X ^ 3 + 21 * X ^ 4 - 7 * X ^ 5 + X ^ 6) :
        PowerSeries ℚ) =
      (26 : ℚ) • X ^ 1 + (36 : ℚ) • X ^ 2 + (63 : ℚ) • X ^ 3 - (34 : ℚ) • X ^ 4 +
        (21 : ℚ) • X ^ 5 - (7 : ℚ) • X ^ 6 + X ^ 7 := by
    simp only [Algebra.smul_def, map_ofNat]
    ring
  rw [hmul, hrhs]
  ext m
  simp only [map_sub, map_add, map_smul, smul_eq_mul, coeff_X_pow, coeff_X_pow_mul']
  rcases m with _ | _ | _ | _ | _ | _ | _ | _ | m
  · simp [F]
  · simp [F, a_val_1]
  · simp [F, a_val_1, a_val_2]; norm_num
  · simp [F, a_val_1, a_val_2, a_val_3]; norm_num
  · simp [F, a_val_1, a_val_2, a_val_3, a_val_4]; norm_num
  · simp [F, a_val_1, a_val_2, a_val_3, a_val_4, a_val_5]; norm_num
  · simp [F, a_val_1, a_val_2, a_val_3, a_val_4, a_val_5, a_val_6]; norm_num
  · simp [F, a_val_1, a_val_2, a_val_3, a_val_4, a_val_5, a_val_6, a_val_7]; norm_num
  · have hr := a_recurrence (m + 8) (by omega)
    have h1 : m + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 = m + 8 := by omega
    rw [h1]
    simp only [F, coeff_mk, show 1 ≤ m + 8 by omega, show 2 ≤ m + 8 by omega,
      show 3 ≤ m + 8 by omega, show 4 ≤ m + 8 by omega, show 5 ≤ m + 8 by omega,
      show 6 ≤ m + 8 by omega, show 7 ≤ m + 8 by omega,
      show m + 8 ≠ 1 by omega, show m + 8 ≠ 2 by omega, show m + 8 ≠ 3 by omega,
      show m + 8 ≠ 4 by omega, show m + 8 ≠ 5 by omega, show m + 8 ≠ 6 by omega,
      show m + 8 ≠ 7 by omega,
      show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega,
      show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega,
      show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega,
      show m + 8 - 7 = m + 1 by omega,
      show ¬ (m + 8 < 1) by omega, show ¬ (m + 7 < 1) by omega,
      show ¬ (m + 6 < 1) by omega, show ¬ (m + 5 < 1) by omega,
      show ¬ (m + 4 < 1) by omega, show ¬ (m + 3 < 1) by omega,
      show ¬ (m + 2 < 1) by omega, show ¬ (m + 1 < 1) by omega,
      ↓reduceIte] at hr ⊢
    linarith
