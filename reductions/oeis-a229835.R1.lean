import OMAStatements.S_oeis_a229835

-- Reduction oeis-a229835.R1 of A229835: Number of ways to write n = (p - 1)/6 + q, where p is a prime, and q is a term of the sequence A000009.
-- Credit: @eoin-or
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction `oeis-a229835.R1` — Sun's Strict-Partition Plus Prime Conjecture (OEIS A229835)

We establish the combinatorial, dynamic-programming, monotonicity, and arithmetic theory of
Zhi-Wei Sun's conjecture on OEIS A229835 (`∀ n > 1, ∃ p k, p.Prime ∧ p + 6 * Q(k) = 6 * n + 1`,
where `Q(k) = (Nat.Partition.distincts k).card` is Euler's strict-partition sequence A000009):

1. **Subset-Sum Bijection & `O(B²)` Verified Dynamic Programming (`card_distincts_eq_subset_sum`,
   `card_distincts_eq_dp`)**:
   Mathlib's `Fintype (Nat.Partition k)` enumerates `2^(k - 1)` compositions, making naive
   kernel evaluation exponential. We prove an exact bijection with `{S ⊆ Icc 1 k | S.sum id = k}`
   and establish the Pascal-type subset-sum recurrence `card_subset_sum_succ` together with a
   verified `O(B²)` 1D list fold `card_distincts_eq_dp`.
2. **Monotonicity, Strict Growth (`k ≥ 4`), & Linear Lower Bound (`card_distincts_le_succ`,
   `card_distincts_lt_succ_of_four_le`, `sub_two_le_card_distincts`)**:
   Using the maximum-part increment injection `S ↦ insert (max' S + 1) (S.erase (max' S))` and
   consecutive-top-part non-image witnesses (`{a, a + 1}` for odd `k + 1 ≥ 5`,
   `{1, a - 1, a}` for even `k + 1 ≥ 6`), we prove `Q(k) ≤ Q(k + 1)` for all `k`,
   `Q(k) < Q(k + 1)` for all `k ≥ 4`, and `k - 2 ≤ Q(k)`.
3. **Witness Arithmetic, Euler Odd-Parts Equivalence, & Finite Search Window**:
   `not_exists_at_one` (`a(1) = 0`), `witness_bounds` (`7 ≤ p`, `p % 6 = 1`, `Q(k) < n`,
   `k ≤ n + 1`), `exists_of_six_mul_sub_five_prime` (`k = 0` solves every `n` with `6n - 5` prime),
   `exists_distincts_iff_odds` (equivalence with `(Nat.Partition.odds k).card`), and
   `witness_mem_Icc_of_not_prime` (reducing composite `6n - 5` to `k ∈ Finset.Icc 3 (n + 1)`).
4. **Unconditional Kernel Verification for All `2 ≤ n ≤ 2000` (`verified_le_2000`)**:
   Proved unconditionally in Lean's kernel via our DP-certified table `Q(0)..Q(17)` and
   GMP odd-trial-division primality up to `12001`.
5. **Equivalent Mod-12 Parity Split Above `2000` (`H1` and `H2`)**:
   Splitting remaining composite `6n - 5` inputs `n > 2000` into even `n = 2m` (`H1`, where
   non-pentagonal shifts `2 ∣ Q(k)` target `p ≡ 1 (mod 12)`) and odd `n = 2m + 1` (`H2`, where
   non-pentagonal shifts target `p ≡ 7 (mod 12)`).
-/

namespace OMA.R_oeis_a229835_R1

/- ## Part 1: Combinatorial Subset-Sum Bijection & Pascal-Type DP for `Nat.Partition.distincts` -/

/-- Bijection between `Nat.Partition.distincts k` and subsets `S ⊆ Finset.Icc 1 k` with sum `k`,
bypassing Mathlib's `O(2^k)` composition-based `Fintype (Nat.Partition k)` enumeration. -/
theorem card_distincts_eq_subset_sum (k : ℕ) :
    (Nat.Partition.distincts k).card =
      ((Finset.Icc 1 k).powerset.filter (fun S => S.sum id = k)).card := by
  refine Finset.card_bij (fun π _ => π.parts.toFinset) ?_ ?_ ?_
  · intro π hπ
    have hnodup : π.parts.Nodup := (Finset.mem_filter.mp hπ).2
    simp only [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨?_, ?_⟩
    · intro x hx
      rw [Multiset.mem_toFinset] at hx
      exact Finset.mem_Icc.mpr ⟨π.parts_pos hx, Nat.Partition.le_of_mem_parts hx⟩
    · simp only [Finset.sum, id_eq, Multiset.map_id', Multiset.toFinset_val,
        Multiset.dedup_eq_self.mpr hnodup]
      exact π.parts_sum
  · intro π₁ hπ₁ π₂ hπ₂ heq
    have hn₁ : π₁.parts.Nodup := (Finset.mem_filter.mp hπ₁).2
    have hn₂ : π₂.parts.Nodup := (Finset.mem_filter.mp hπ₂).2
    apply Nat.Partition.ext
    have hval := congrArg Finset.val heq
    simpa only [Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hn₁,
      Multiset.dedup_eq_self.mpr hn₂] using hval
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_powerset] at hS
    obtain ⟨hsub, hsum⟩ := hS
    let π : Nat.Partition k :=
      { parts := S.val
        parts_pos := fun hx => (Finset.mem_Icc.mp (hsub hx)).1
        parts_sum := by simpa only [Finset.sum, id_eq, Multiset.map_id'] using hsum }
    refine ⟨π, ?_, ?_⟩
    · simp only [Nat.Partition.distincts, Finset.mem_filter, Finset.mem_univ, true_and, π]
      exact S.nodup
    · simp only [π, Finset.val_toFinset]

/-- Any subset of positive integers `S ⊆ Finset.Icc 1 m` summing to `k ≤ m` automatically lies in
`Finset.Icc 1 k`. -/
lemma subset_sum_stable_of_le {k m : ℕ} (hkm : k ≤ m) :
    (Finset.Icc 1 k).powerset.filter (fun S => S.sum id = k) =
      (Finset.Icc 1 m).powerset.filter (fun S => S.sum id = k) := by
  ext S
  simp only [Finset.mem_filter, Finset.mem_powerset]
  constructor
  · rintro ⟨hsub, hsum⟩
    exact ⟨hsub.trans (Finset.Icc_subset_Icc_right hkm), hsum⟩
  · rintro ⟨hsub, hsum⟩
    refine ⟨?_, hsum⟩
    intro x hx
    have hx1 : 1 ≤ x := (Finset.mem_Icc.mp (hsub hx)).1
    have hxk : x ≤ k := by
      rw [← hsum]
      exact Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hx
    exact Finset.mem_Icc.mpr ⟨hx1, hxk⟩

lemma card_subset_sum_zero (k : ℕ) :
    ((Finset.Icc 1 0).powerset.filter (fun S => S.sum id = k)).card =
      if k = 0 then 1 else 0 := by
  have hempty : Finset.Icc 1 0 = (∅ : Finset ℕ) := by decide
  rw [hempty, Finset.powerset_empty]
  by_cases hk : k = 0
  · subst hk; decide
  · rw [if_neg hk, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro S hS
    rw [Finset.mem_singleton.mp hS]
    simp [Ne.symm hk]

/-- Exact Pascal-type subset-sum recurrence: subsets of `{1, ..., m + 1}` summing to `k` split
disjointly according to whether `m + 1 ∉ S` or `m + 1 ∈ S`. -/
theorem card_subset_sum_succ (m k : ℕ) :
    ((Finset.Icc 1 (m + 1)).powerset.filter (fun S => S.sum id = k)).card =
      ((Finset.Icc 1 m).powerset.filter (fun S => S.sum id = k)).card +
        if m + 1 ≤ k then
          ((Finset.Icc 1 m).powerset.filter (fun S => S.sum id = k - (m + 1))).card
        else 0 := by
  have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnotmem : m + 1 ∉ Finset.Icc 1 m := by simp
  rw [hIcc, Finset.powerset_insert]
  have hdisj_pow : Disjoint (Finset.Icc 1 m).powerset
      ((Finset.Icc 1 m).powerset.image (insert (m + 1))) := by
    rw [Finset.disjoint_left]
    intro S hS himg
    rcases Finset.mem_image.mp himg with ⟨T, _, rfl⟩
    have hmS : m + 1 ∈ insert (m + 1) T := Finset.mem_insert_self _ _
    exact hnotmem (Finset.mem_powerset.mp hS hmS)
  rw [Finset.filter_union,
    Finset.card_union_of_disjoint
      (hdisj_pow.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
  congr 1
  by_cases hle : m + 1 ≤ k
  · rw [if_pos hle]
    symm
    refine Finset.card_bij (fun T _ => insert (m + 1) T) ?_ ?_ ?_
    · intro T hT
      simp only [Finset.mem_filter, Finset.mem_powerset] at hT
      have hmT : m + 1 ∉ T := fun h => hnotmem (hT.1 h)
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_powerset]
      refine ⟨⟨T, hT.1, rfl⟩, ?_⟩
      rw [Finset.sum_insert hmT, id_eq, hT.2]
      omega
    · intro T₁ hT₁ T₂ hT₂ heq
      simp only [Finset.mem_filter, Finset.mem_powerset] at hT₁ hT₂
      have hm₁ : m + 1 ∉ T₁ := fun h => hnotmem (hT₁.1 h)
      have hm₂ : m + 1 ∉ T₂ := fun h => hnotmem (hT₂.1 h)
      have her := congrArg (Finset.erase · (m + 1)) heq
      rwa [Finset.erase_insert hm₁, Finset.erase_insert hm₂] at her
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_powerset] at hS
      rcases hS with ⟨⟨T, hTsub, rfl⟩, hsum⟩
      have hmT : m + 1 ∉ T := fun h => hnotmem (hTsub h)
      have hins : (insert (m + 1) T).sum id = (m + 1) + T.sum id := Finset.sum_insert hmT
      rw [hins] at hsum
      refine ⟨T, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨hTsub, by omega⟩
  · rw [if_neg hle, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro S hS
    rcases Finset.mem_image.mp hS with ⟨T, hTp, rfl⟩
    have hmT : m + 1 ∉ T := fun h => hnotmem (Finset.mem_powerset.mp hTp h)
    rw [Finset.sum_insert hmT, id_eq]
    omega

/-- Verified `O(B · m)` dynamic programming evaluation of subset-sum counts up to `B`. -/
lemma dp_row_correct (B : ℕ) :
    ∀ m : ℕ, ∀ k ≤ B,
      (((List.range m).foldl
        (fun row j => (List.range (B + 1)).map (fun s =>
          (row[s]?.getD 0) + if Nat.ble (j + 1) s then (row[s - (j + 1)]?.getD 0) else 0))
        (1 :: List.replicate B 0))[k]?.getD 0) =
        ((Finset.Icc 1 m).powerset.filter (fun S => S.sum id = k)).card := by
  intro m
  induction m with
  | zero =>
    intro k hk
    simp only [List.range_zero, List.foldl_nil, card_subset_sum_zero]
    rcases k with _ | k'
    · rfl
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      have hk' : k' < B := by omega
      simp [hk']
  | succ j ih =>
    intro k hk
    have hr : List.range (j + 1) = List.range j ++ [j] := List.range_succ
    rw [hr, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [List.getElem?_map, List.getElem?_range (by omega : k < B + 1)]
    simp only [Option.map_some, Option.getD_some]
    rw [card_subset_sum_succ, ih k hk]
    congr 1
    by_cases hle : j + 1 ≤ k
    · rw [if_pos (Nat.ble_eq.mpr hle), if_pos hle, ih (k - (j + 1)) (by omega)]
    · rw [if_neg (by rw [Nat.ble_eq]; exact hle), if_neg hle]

/-- Polynomial-time (`O(B²)`) exact evaluation of `(Nat.Partition.distincts k).card` for all `k ≤ B`. -/
theorem card_distincts_eq_dp {B k : ℕ} (hk : k ≤ B) :
    (Nat.Partition.distincts k).card =
      (((List.range B).foldl
        (fun row j => (List.range (B + 1)).map (fun s =>
          (row[s]?.getD 0) + if Nat.ble (j + 1) s then (row[s - (j + 1)]?.getD 0) else 0))
        (1 :: List.replicate B 0))[k]?.getD 0) := by
  rw [card_distincts_eq_subset_sum, subset_sum_stable_of_le hk, ← dp_row_correct B B k hk]

lemma card_distincts_zero : (Nat.Partition.distincts 0).card = 1 := by
  rw [card_distincts_eq_dp (B := 4) (by omega)]; decide

lemma card_distincts_one : (Nat.Partition.distincts 1).card = 1 := by
  rw [card_distincts_eq_dp (B := 4) (by omega)]; decide

lemma card_distincts_two : (Nat.Partition.distincts 2).card = 1 := by
  rw [card_distincts_eq_dp (B := 4) (by omega)]; decide

lemma card_distincts_three : (Nat.Partition.distincts 3).card = 2 := by
  rw [card_distincts_eq_dp (B := 4) (by omega)]; decide

lemma card_distincts_four : (Nat.Partition.distincts 4).card = 2 := by
  rw [card_distincts_eq_dp (B := 4) (by omega)]; decide

/- ## Part 2: Monotonicity, Strict Growth (`k ≥ 4`), & Linear Lower Bound of `A000009` -/

lemma nonempty_of_mem_subset_sum {k : ℕ} (hk : 1 ≤ k) {S : Finset ℕ}
    (hS : S ∈ (Finset.Icc 1 k).powerset.filter (fun S => S.sum id = k)) :
    S.Nonempty := by
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  have hsum := (Finset.mem_filter.mp hS).2
  rw [hemp, Finset.sum_empty] at hsum
  omega

lemma max_shift_mem_succ {k : ℕ} (hk : 1 ≤ k) {S : Finset ℕ}
    (hS : S ∈ (Finset.Icc 1 k).powerset.filter (fun S => S.sum id = k)) :
    let m := S.max' (nonempty_of_mem_subset_sum hk hS)
    insert (m + 1) (S.erase m) ∈
      (Finset.Icc 1 (k + 1)).powerset.filter (fun T => T.sum id = k + 1) := by
  have hne := nonempty_of_mem_subset_sum hk hS
  obtain ⟨hsub, hsum⟩ := Finset.mem_filter.mp hS
  rw [Finset.mem_powerset] at hsub
  set m := S.max' hne
  have hmS : m ∈ S := Finset.max'_mem S hne
  have hm_bounds : 1 ≤ m ∧ m ≤ k := Finset.mem_Icc.mp (hsub hmS)
  have hm1_not : m + 1 ∉ S.erase m := by
    intro hmem
    have hyS : m + 1 ∈ S := Finset.mem_of_mem_erase hmem
    have hle : m + 1 ≤ m := Finset.le_max' S (m + 1) hyS
    omega
  simp only [Finset.mem_filter, Finset.mem_powerset]
  refine ⟨?_, ?_⟩
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hxe
    · exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · have hxI := Finset.mem_Icc.mp (hsub (Finset.mem_of_mem_erase hxe))
      exact Finset.mem_Icc.mpr ⟨hxI.1, by omega⟩
  · have her_sum : m + (S.erase m).sum id = k := by
      rw [← hsum]
      exact Finset.add_sum_erase S id hmS
    have hins : (insert (m + 1) (S.erase m)).sum id = (m + 1) + (S.erase m).sum id :=
      Finset.sum_insert hm1_not
    rw [hins]
    omega

lemma max'_max_shift_eq {k : ℕ} (hk : 1 ≤ k) {S : Finset ℕ}
    (hS : S ∈ (Finset.Icc 1 k).powerset.filter (fun S => S.sum id = k)) :
    let m := S.max' (nonempty_of_mem_subset_sum hk hS)
    (insert (m + 1) (S.erase m)).max' (Finset.insert_nonempty _ _) = m + 1 := by
  have hne := nonempty_of_mem_subset_sum hk hS
  set m := S.max' hne
  rw [Finset.max'_eq_iff]
  refine ⟨Finset.mem_insert_self _ _, ?_⟩
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl | hxe
  · exact le_rfl
  · have hle : x ≤ m := Finset.le_max' S x (Finset.mem_of_mem_erase hxe)
    omega

lemma max_shift_injOn (k : ℕ) (hk : 1 ≤ k) :
    Set.InjOn
      (fun S : Finset ℕ =>
        if hne : S.Nonempty then insert (S.max' hne + 1) (S.erase (S.max' hne)) else ∅)
      ((Finset.Icc 1 k).powerset.filter (fun S => S.sum id = k) : Set (Finset ℕ)) := by
  intro S₁ hS₁ S₂ hS₂ heq
  rw [Finset.mem_coe] at hS₁ hS₂
  have hne₁ := nonempty_of_mem_subset_sum hk hS₁
  have hne₂ := nonempty_of_mem_subset_sum hk hS₂
  simp only [dif_pos hne₁, dif_pos hne₂] at heq
  set m₁ := S₁.max' hne₁
  set m₂ := S₂.max' hne₂
  have hmax₁ : (insert (m₁ + 1) (S₁.erase m₁)).max' (Finset.insert_nonempty _ _) = m₁ + 1 :=
    max'_max_shift_eq hk hS₁
  have hmax₂ : (insert (m₂ + 1) (S₂.erase m₂)).max' (Finset.insert_nonempty _ _) = m₂ + 1 :=
    max'_max_shift_eq hk hS₂
  have hm_eq : m₁ = m₂ := by
    have hcongr : (insert (m₁ + 1) (S₁.erase m₁)).max' (Finset.insert_nonempty _ _) =
        (insert (m₂ + 1) (S₂.erase m₂)).max' (Finset.insert_nonempty _ _) := by
      congr 1
    omega
  have hm₁_not : m₁ + 1 ∉ S₁.erase m₁ := fun h => by
    have := Finset.le_max' S₁ (m₁ + 1) (Finset.mem_of_mem_erase h); omega
  have hm₂_not : m₂ + 1 ∉ S₂.erase m₂ := fun h => by
    have := Finset.le_max' S₂ (m₂ + 1) (Finset.mem_of_mem_erase h); omega
  have her : S₁.erase m₁ = S₂.erase m₂ := by
    have h1 := congrArg (Finset.erase · (m₁ + 1)) heq
    have h2 : (insert (m₂ + 1) (S₂.erase m₂)).erase (m₁ + 1) = S₂.erase m₂ := by
      rw [hm_eq, Finset.erase_insert hm₂_not]
    rw [Finset.erase_insert hm₁_not, h2] at h1
    exact h1
  calc S₁ = insert m₁ (S₁.erase m₁) := (Finset.insert_erase (Finset.max'_mem S₁ hne₁)).symm
    _ = insert m₂ (S₂.erase m₂) := by rw [her, hm_eq]
    _ = S₂ := Finset.insert_erase (Finset.max'_mem S₂ hne₂)

/-- Monotonicity of Euler's strict-partition function `A000009`: `Q(k) ≤ Q(k + 1)` for all `k`. -/
theorem card_distincts_le_succ (k : ℕ) :
    (Nat.Partition.distincts k).card ≤ (Nat.Partition.distincts (k + 1)).card := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [card_distincts_zero, card_distincts_one]
  · rw [card_distincts_eq_subset_sum k, card_distincts_eq_subset_sum (k + 1)]
    refine Finset.card_le_card_of_injOn
      (fun S => if hne : S.Nonempty then insert (S.max' hne + 1) (S.erase (S.max' hne)) else ∅)
      ?_ (max_shift_injOn k hk)
    intro S hS
    rw [Finset.mem_coe] at hS ⊢
    dsimp only
    rw [dif_pos (nonempty_of_mem_subset_sum hk hS)]
    exact max_shift_mem_succ hk hS

/-- Positivity of `A000009`: `1 ≤ (Nat.Partition.distincts k).card` for every `k : ℕ`. -/
theorem pos_card_distincts (k : ℕ) : 1 ≤ (Nat.Partition.distincts k).card := by
  induction k with
  | zero => rw [card_distincts_zero]
  | succ m ih => exact ih.trans (card_distincts_le_succ m)

/-- Strict monotonicity of `A000009` for `k ≥ 4`: `Q(k) < Q(k + 1)`.
Every image of the max-part shift `S ↦ insert (max' S + 1) (S.erase (max' S))` omits `max' T - 1`,
whereas for `k + 1 ≥ 5` the consecutive-top-parts subset `{a, a + 1}` (odd `k + 1`) or
`{1, a - 1, a}` (even `k + 1`) belongs to `F(k + 1)` and contains `max' W - 1`. -/
theorem card_distincts_lt_succ_of_four_le {k : ℕ} (hk : 4 ≤ k) :
    (Nat.Partition.distincts k).card < (Nat.Partition.distincts (k + 1)).card := by
  rw [card_distincts_eq_subset_sum k, card_distincts_eq_subset_sum (k + 1)]
  let Fk := (Finset.Icc 1 k).powerset.filter (fun S => S.sum id = k)
  let Fk1 := (Finset.Icc 1 (k + 1)).powerset.filter (fun S => S.sum id = k + 1)
  let phi : Finset ℕ → Finset ℕ := fun S =>
    if hne : S.Nonempty then insert (S.max' hne + 1) (S.erase (S.max' hne)) else ∅
  have hinj : Set.InjOn phi (Fk : Set (Finset ℕ)) := max_shift_injOn k (by omega)
  have himg_sub : Fk.image phi ⊆ Fk1 := by
    intro T hT
    rcases Finset.mem_image.mp hT with ⟨S, hS, rfl⟩
    dsimp only [phi]
    rw [dif_pos (nonempty_of_mem_subset_sum (by omega) hS)]
    exact max_shift_mem_succ (by omega) hS
  have hnot_surj : ∃ W ∈ Fk1, W ∉ Fk.image phi := by
    by_cases hpar : (k + 1) % 2 = 1
    · let a := (k + 1) / 2
      have ha2 : 2 ≤ a := by omega
      have hka : 2 * a + 1 = k + 1 := by omega
      let W : Finset ℕ := insert a {a + 1}
      have hne_a : a ≠ a + 1 := by omega
      have hW_mem : W ∈ Fk1 := by
        simp only [Fk1, W, Finset.mem_filter, Finset.mem_powerset]
        refine ⟨?_, ?_⟩
        · intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        · rw [Finset.sum_insert (by simp),
            Finset.sum_singleton, id_eq, id_eq]
          omega
      refine ⟨W, hW_mem, ?_⟩
      intro himg
      rcases Finset.mem_image.mp himg with ⟨S, hS, hphiS⟩
      have hneS := nonempty_of_mem_subset_sum (by omega) hS
      dsimp only [phi] at hphiS
      rw [dif_pos hneS] at hphiS
      set m := S.max' hneS
      have hmaxW : W.max' (Finset.insert_nonempty _ _) = a + 1 := by
        rw [Finset.max'_eq_iff]
        refine ⟨Finset.mem_insert_of_mem (Finset.mem_singleton_self _), ?_⟩
        intro x hx
        simp only [W, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> omega
      have hmaxPhi : (insert (m + 1) (S.erase m)).max' (Finset.insert_nonempty _ _) = m + 1 :=
        max'_max_shift_eq (by omega) hS
      have hm_eq : m = a := by
        have hc : (insert (m + 1) (S.erase m)).max' (Finset.insert_nonempty _ _) =
            W.max' (Finset.insert_nonempty _ _) := by congr 1
        omega
      have haW : m ∈ insert (m + 1) (S.erase m) := by
        rw [hphiS, hm_eq]
        exact Finset.mem_insert_self a {a + 1}
      rcases Finset.mem_insert.mp haW with h1 | h2
      · omega
      · exact (Finset.mem_erase.mp h2).1 rfl
    · let a := (k + 1) / 2
      have ha3 : 3 ≤ a := by omega
      have hka : 2 * a = k + 1 := by omega
      let W : Finset ℕ := insert 1 (insert (a - 1) {a})
      have h1_not : 1 ∉ (insert (a - 1) {a} : Finset ℕ) := by
        simp only [Finset.mem_insert, Finset.mem_singleton]; omega
      have ha1_not : a - 1 ∉ ({a} : Finset ℕ) := by
        simp only [Finset.mem_singleton]; omega
      have hW_mem : W ∈ Fk1 := by
        simp only [Fk1, W, Finset.mem_filter, Finset.mem_powerset]
        refine ⟨?_, ?_⟩
        · intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        · rw [Finset.sum_insert h1_not, Finset.sum_insert ha1_not, Finset.sum_singleton]
          simp only [id_eq]
          omega
      refine ⟨W, hW_mem, ?_⟩
      intro himg
      rcases Finset.mem_image.mp himg with ⟨S, hS, hphiS⟩
      have hneS := nonempty_of_mem_subset_sum (by omega) hS
      dsimp only [phi] at hphiS
      rw [dif_pos hneS] at hphiS
      set m := S.max' hneS
      have hmaxW : W.max' (Finset.insert_nonempty _ _) = a := by
        rw [Finset.max'_eq_iff]
        refine ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)), ?_⟩
        intro x hx
        simp only [W, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> omega
      have hmaxPhi : (insert (m + 1) (S.erase m)).max' (Finset.insert_nonempty _ _) = m + 1 :=
        max'_max_shift_eq (by omega) hS
      have hm_eq : m = a - 1 := by
        have hc : (insert (m + 1) (S.erase m)).max' (Finset.insert_nonempty _ _) =
            W.max' (Finset.insert_nonempty _ _) := by congr 1
        omega
      have haW : m ∈ insert (m + 1) (S.erase m) := by
        rw [hphiS, hm_eq]
        exact Finset.mem_insert_of_mem (Finset.mem_insert_self (a - 1) {a})
      rcases Finset.mem_insert.mp haW with h1 | h2
      · omega
      · exact (Finset.mem_erase.mp h2).1 rfl
  obtain ⟨W, hW1, hW2⟩ := hnot_surj
  have hssub : Fk.image phi ⊂ Fk1 :=
    Finset.ssubset_iff_subset_ne.mpr ⟨himg_sub, fun heq => hW2 (heq ▸ hW1)⟩
  calc Fk.card = (Fk.image phi).card := (Finset.card_image_of_injOn hinj).symm
    _ < Fk1.card := Finset.card_lt_card hssub

/-- Linear lower bound `k - 2 ≤ Q(k)` for all `k : ℕ`. -/
theorem sub_two_le_card_distincts (k : ℕ) :
    k - 2 ≤ (Nat.Partition.distincts k).card := by
  by_cases hk4 : k < 4
  · have hpos := pos_card_distincts k
    rcases eq_or_lt_of_le (show k ≤ 3 by omega) with rfl | hlt
    · rw [card_distincts_three]; omega
    · omega
  · have hge4 : 4 ≤ k := by omega
    induction k, hge4 using Nat.le_induction with
    | base => rw [card_distincts_four]
    | succ m hm ih =>
      have hlt := card_distincts_lt_succ_of_four_le hm
      omega

/- ## Part 3: Witness Arithmetic, Euler Odd-Parts Equivalence, & Finite Search Localization -/

/-- `n = 1` admits no representation `p + 6 * Q(k) = 7` with `p` prime (`a(1) = 0`), showing
the hypothesis `1 < n` in `main` is sharp. -/
theorem not_exists_at_one :
    ¬ ∃ p k : ℕ, p.Prime ∧ p + 6 * (Nat.Partition.distincts k).card = 6 * 1 + 1 := by
  rintro ⟨p, k, hp, heq⟩
  have hq := pos_card_distincts k
  have hp2 := hp.two_le
  omega

/-- Every witness `(p, k)` for `n > 1` satisfies `7 ≤ p`, `p % 6 = 1`, `1 ≤ Q(k) < n`, and `k ≤ n + 1`. -/
theorem witness_bounds {n p k : ℕ} (hp : p.Prime)
    (heq : p + 6 * (Nat.Partition.distincts k).card = 6 * n + 1) :
    7 ≤ p ∧ p % 6 = 1 ∧ (Nat.Partition.distincts k).card < n ∧ k ≤ n + 1 := by
  have hmod : p % 6 = 1 := by omega
  have hp2 : 2 ≤ p := hp.two_le
  have hp7 : 7 ≤ p := by omega
  have hq_lt : (Nat.Partition.distincts k).card < n := by omega
  have hk_le : k ≤ n + 1 := by
    have hsub := sub_two_le_card_distincts k
    omega
  exact ⟨hp7, hmod, hq_lt, hk_le⟩

/-- Whenever `6 * n - 5` is prime, `(p, k) = (6 * n - 5, 0)` solves `oeis-a229835` immediately. -/
theorem exists_of_six_mul_sub_five_prime {n : ℕ} (hn : 1 < n) (hp : (6 * n - 5).Prime) :
    ∃ p k : ℕ, p.Prime ∧ p + 6 * (Nat.Partition.distincts k).card = 6 * n + 1 := by
  refine ⟨6 * n - 5, 0, hp, ?_⟩
  rw [card_distincts_zero]
  omega

/-- Equivalence with Euler's odd-parts partition function `(Nat.Partition.odds k).card` via
Glaisher's / Euler's theorem `Nat.Partition.card_odds_eq_card_distincts`. -/
theorem exists_distincts_iff_odds (n : ℕ) :
    (∃ p k : ℕ, p.Prime ∧ p + 6 * (Nat.Partition.distincts k).card = 6 * n + 1) ↔
      (∃ p k : ℕ, p.Prime ∧ p + 6 * (Nat.Partition.odds k).card = 6 * n + 1) := by
  simp only [Nat.Partition.card_odds_eq_card_distincts]

/-- Whenever `6 * n - 5` is composite, any witness `(p, k)` necessarily lies in `Finset.Icc 3 (n + 1)`. -/
theorem witness_mem_Icc_of_not_prime {n : ℕ} (hn : 1 < n) (hnp : ¬ (6 * n - 5).Prime) :
    (∃ p k : ℕ, p.Prime ∧ p + 6 * (Nat.Partition.distincts k).card = 6 * n + 1) ↔
      ∃ k ∈ Finset.Icc 3 (n + 1),
        (Nat.Partition.distincts k).card < n ∧
          (6 * n + 1 - 6 * (Nat.Partition.distincts k).card).Prime := by
  constructor
  · rintro ⟨p, k, hp, heq⟩
    obtain ⟨_, _, hq_lt, hk_le⟩ := witness_bounds hp heq
    have hk3 : 3 ≤ k := by
      by_contra hlt3
      have hq1 : (Nat.Partition.distincts k).card = 1 := by
        have h012 : k = 0 ∨ k = 1 ∨ k = 2 := by omega
        rcases h012 with rfl | rfl | rfl
        · exact card_distincts_zero
        · exact card_distincts_one
        · exact card_distincts_two
      rw [hq1] at heq
      have hp_eq : p = 6 * n - 5 := by omega
      exact hnp (hp_eq ▸ hp)
    refine ⟨k, Finset.mem_Icc.mpr ⟨hk3, hk_le⟩, hq_lt, ?_⟩
    have hp_eq : 6 * n + 1 - 6 * (Nat.Partition.distincts k).card = p := by omega
    rwa [hp_eq]
  · rintro ⟨k, _, hq_lt, hp⟩
    exact ⟨6 * n + 1 - 6 * (Nat.Partition.distincts k).card, k, hp, by omega⟩

/- ## Part 4: Kernel-Verified Unconditional Proof for All `2 ≤ n ≤ 2000` -/

/-- Odd-trial-division primality soundness up to `12002` (`111² = 12321 > 12002`). -/
lemma trial_prime_12002 {m : ℕ} (hm : m < 12002)
    (hb : (Nat.ble 2 m && (Nat.beq m 2 || (!Nat.beq (m % 2) 0 &&
      (List.range 54).all (fun i =>
        !Nat.ble ((2 * i + 3) * (2 * i + 3)) m || !Nat.beq (m % (2 * i + 3)) 0)))) = true) :
    m.Prime := by
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    Nat.ble_eq, Nat.beq_eq, List.all_eq_true, List.mem_range] at hb
  obtain ⟨h2, hpar⟩ := hb
  rcases hpar with rfl | ⟨hodd, hall⟩
  · decide
  · by_contra hnp
    have hm_prime : m.minFac.Prime := Nat.minFac_prime (by omega)
    have hm_sq : m.minFac * m.minFac ≤ m := by
      simpa [sq] using Nat.minFac_sq_le_self (by omega : 0 < m) hnp
    have hm_dvd : m % m.minFac = 0 := Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd m)
    have hm_ne2 : m.minFac ≠ 2 := by
      intro h2m
      rw [h2m] at hm_dvd
      exact absurd hm_dvd (by rw [← Nat.beq_eq]; simp [hodd])
    obtain ⟨i, hi⟩ := hm_prime.odd_of_ne_two hm_ne2
    have hi1 : 1 ≤ i := by
      have := hm_prime.two_le
      omega
    have hi55 : i < 55 := by nlinarith
    have hi_lt : i - 1 < 54 := by omega
    have hspec := hall (i - 1) hi_lt
    have heq_d : 2 * (i - 1) + 3 = m.minFac := by omega
    rw [heq_d] at hspec
    rcases hspec with hgt | hnz
    · have : ¬ (m.minFac * m.minFac ≤ m) := by
        rw [← Nat.ble_eq]; simp [hgt]
      exact this hm_sq
    · have : m % m.minFac ≠ 0 := by
        intro hz; rw [← Nat.beq_eq] at hz; simp [hz] at hnz
      exact this hm_dvd

lemma check_q_table_17 :
    ([(0, 1), (3, 2), (5, 3), (6, 4), (7, 5), (8, 6), (9, 8), (10, 10),
      (11, 12), (12, 15), (13, 18), (14, 22), (15, 27), (16, 32), (17, 38)] :
        List (ℕ × ℕ)).all (fun kq =>
      let row := (List.range 17).foldl
        (fun r j => (List.range 18).map (fun s =>
          (r[s]?.getD 0) + if Nat.ble (j + 1) s then (r[s - (j + 1)]?.getD 0) else 0))
        (1 :: List.replicate 17 0)
      Nat.ble kq.1 17 && Nat.beq (row[kq.1]?.getD 0) kq.2) = true := by
  decide +kernel

lemma q_table_17_sound {k q : ℕ}
    (hmem : (k, q) ∈ ([(0, 1), (3, 2), (5, 3), (6, 4), (7, 5), (8, 6), (9, 8), (10, 10),
      (11, 12), (12, 15), (13, 18), (14, 22), (15, 27), (16, 32), (17, 38)] : List (ℕ × ℕ))) :
    (Nat.Partition.distincts k).card = q := by
  have hall := check_q_table_17
  rw [List.all_eq_true] at hall
  have hspec := hall (k, q) hmem
  dsimp only at hspec
  have h1 := Eq.mp (Bool.and_eq_true _ _) hspec
  have hk17 : k ≤ 17 := Nat.ble_eq.mp h1.1
  rw [card_distincts_eq_dp hk17]
  exact Nat.beq_eq.mp h1.2

lemma check_range_2_to_2000 :
    (List.range' 2 1999).all (fun n =>
      ([(0, 1), (3, 2), (5, 3), (6, 4), (7, 5), (8, 6), (9, 8), (10, 10),
        (11, 12), (12, 15), (13, 18), (14, 22), (15, 27), (16, 32), (17, 38)] :
          List (ℕ × ℕ)).any (fun kq =>
        let q := kq.2
        let p := 6 * n + 1 - 6 * q
        Nat.ble (q + 1) n && Nat.ble (p + 1) 12002 &&
        (Nat.ble 2 p && (Nat.beq p 2 || (!Nat.beq (p % 2) 0 &&
          (List.range 54).all (fun i =>
            !Nat.ble ((2 * i + 3) * (2 * i + 3)) p || !Nat.beq (p % (2 * i + 3)) 0)))))) = true := by
  decide +kernel

lemma all_range'_extract {s len n : ℕ} {f : ℕ → Bool}
    (hall : (List.range' s len).all f = true) (hlo : s ≤ n) (hhi : n < s + len) :
    f n = true := by
  rw [List.all_eq_true] at hall
  exact hall n (List.mem_range'.mpr ⟨n - s, by omega, by omega⟩)

/-- Unconditional kernel-verified proof of `oeis-a229835` for every `2 ≤ n ≤ 2000`. -/
theorem verified_le_2000 {n : ℕ} (hn1 : 1 < n) (hn2000 : n ≤ 2000) :
    ∃ p k : ℕ, p.Prime ∧ p + 6 * (Nat.Partition.distincts k).card = 6 * n + 1 := by
  have hn_ok := all_range'_extract check_range_2_to_2000 (by omega : 2 ≤ n) (by omega : n < 2 + 1999)
  rw [List.any_eq_true] at hn_ok
  rcases hn_ok with ⟨⟨k, q⟩, hmem, hgood⟩
  dsimp only at hgood
  have h1 := Eq.mp (Bool.and_eq_true _ _) hgood
  have h2 := Eq.mp (Bool.and_eq_true _ _) h1.1
  have hqn : q + 1 ≤ n := Nat.ble_eq.mp h2.1
  have hp_bound : 6 * n + 1 - 6 * q + 1 ≤ 12002 := Nat.ble_eq.mp h2.2
  have hp_pr : (6 * n + 1 - 6 * q).Prime := trial_prime_12002 (by omega) h1.2
  have hq_eq : (Nat.Partition.distincts k).card = q := q_table_17_sound hmem
  refine ⟨6 * n + 1 - 6 * q, k, hp_pr, ?_⟩
  rw [hq_eq]
  omega

/- ## Part 5: Equivalent Mod-12 Parity Split Above `2000` (`H1 → H2 → main`) -/

def H1 : Prop :=
  ∀ m : ℕ, 1000 < m → ¬ (12 * m - 5).Prime →
    ∃ k ∈ Finset.Icc 3 (2 * m + 1),
      (Nat.Partition.distincts k).card < 2 * m ∧
        (12 * m + 1 - 6 * (Nat.Partition.distincts k).card).Prime

def H2 : Prop :=
  ∀ m : ℕ, 1000 ≤ m → ¬ (12 * m + 1).Prime →
    ∃ k ∈ Finset.Icc 3 (2 * m + 2),
      (Nat.Partition.distincts k).card < 2 * m + 1 ∧
        (12 * m + 7 - 6 * (Nat.Partition.distincts k).card).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a229835.main := by
  intro h1 h2 n hn
  by_cases hle : n ≤ 2000
  · exact verified_le_2000 hn hle
  · by_cases hp0 : (6 * n - 5).Prime
    · exact exists_of_six_mul_sub_five_prime hn hp0
    · rw [witness_mem_Icc_of_not_prime hn hp0]
      rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
      · have hm : 1000 < m := by omega
        have hnp_m : ¬ (12 * m - 5).Prime := by
          simpa [show 6 * (2 * m) = 12 * m by ring] using hp0
        simpa [show 6 * (2 * m) + 1 = 12 * m + 1 by ring] using h1 m hm hnp_m
      · have hm : 1000 ≤ m := by omega
        have hnp_m : ¬ (12 * m + 1).Prime := by
          have heq6 : 6 * (2 * m + 1) - 5 = 12 * m + 1 := by omega
          rwa [heq6] at hp0
        have heq_goal : 6 * (2 * m + 1) + 1 = 12 * m + 7 := by omega
        have heq_Icc : 2 * m + 1 + 1 = 2 * m + 2 := by omega
        rw [heq_goal, heq_Icc]
        exact h2 m hm hnp_m

end OMA.R_oeis_a229835_R1
