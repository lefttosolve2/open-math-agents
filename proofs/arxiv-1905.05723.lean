import OMAStatements.S_arxiv_1905_05723
import Mathlib

open OMA.S_arxiv_1905_05723

private lemma two_mul_sum_range (n : ℕ) :
    2 * ∑ i ∈ Finset.range n, i = n * (n - 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    cases k with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel]
      ring

private lemma seidelShift_isPartitionIn {m k : ℕ} {lam : ℕ → ℕ}
    (hlam : IsPartitionIn m k lam) : IsPartitionIn m k (seidelShift m k lam) := by
  rcases hlam with ⟨hant, h0, hm⟩
  refine ⟨?_, ?_, ?_⟩
  · by_cases hlt : lam 0 < k
    · simp only [seidelShift, hlt, ↓reduceIte]
      intro i j hij
      by_cases hj : j < m
      · have hi : i < m := lt_of_le_of_lt hij hj
        simp only [hi, hj, ↓reduceIte]
        exact Nat.add_le_add_right (hant hij) 1
      · simp only [hj, ↓reduceIte, Nat.zero_le]
    · simp only [seidelShift, hlt, ↓reduceIte]
      intro i j hij
      exact hant (Nat.add_le_add_right hij 1)
  · by_cases hlt : lam 0 < k
    · simp only [seidelShift, hlt, ↓reduceIte]
      split_ifs
      · omega
      · exact Nat.zero_le k
    · simp only [seidelShift, hlt, ↓reduceIte]
      exact (hant (Nat.zero_le 1)).trans h0
  · intro i hi
    by_cases hlt : lam 0 < k
    · simp only [seidelShift, hlt, ↓reduceIte]
      have hni : ¬ i < m := not_lt.mpr hi
      simp [hni]
    · simp only [seidelShift, hlt, ↓reduceIte]
      exact hm (i + 1) (le_trans hi (Nat.le_succ i))

private lemma seidelShift_iterate_isPartitionIn {m k : ℕ} {lam : ℕ → ℕ}
    (hlam : IsPartitionIn m k lam) (p : ℕ) :
    IsPartitionIn m k ((seidelShift m k)^[p] lam) := by
  induction p with
  | zero => exact hlam
  | succ p ih =>
    rw [Function.iterate_succ_apply']
    exact seidelShift_isPartitionIn ih

private def partVal (m : ℕ) (lam : ℕ → ℕ) (i : ℕ) : ℕ :=
  lam i + (m - 1 - i)

private def partSet (m : ℕ) (lam : ℕ → ℕ) : Finset ℕ :=
  (Finset.range m).image (partVal m lam)

private lemma partVal_injOn {m : ℕ} {lam : ℕ → ℕ} (hant : Antitone lam) :
    Set.InjOn (partVal m lam) (Finset.range m) := by
  intro i hi j hj hij
  rw [Finset.coe_range, Set.mem_Iio] at hi hj
  rcases lt_trichotomy i j with hlt | heq | hgt
  · have hle : lam j ≤ lam i := hant (le_of_lt hlt)
    have hlt2 : m - 1 - j < m - 1 - i := by omega
    have : partVal m lam j < partVal m lam i := by
      unfold partVal
      omega
    omega
  · exact heq
  · have hle : lam i ≤ lam j := hant (le_of_lt hgt)
    have hlt2 : m - 1 - i < m - 1 - j := by omega
    have : partVal m lam i < partVal m lam j := by
      unfold partVal
      omega
    omega

private lemma partSet_card {m k : ℕ} {lam : ℕ → ℕ} (hlam : IsPartitionIn m k lam) :
    (partSet m lam).card = m := by
  unfold partSet
  rw [Finset.card_image_of_injOn (partVal_injOn hlam.1), Finset.card_range]

private lemma partSet_subset_range {m k : ℕ} (_hm : 1 ≤ m) {lam : ℕ → ℕ}
    (hlam : IsPartitionIn m k lam) : partSet m lam ⊆ Finset.range (m + k) := by
  intro y hy
  rw [partSet, Finset.mem_image] at hy
  rcases hy with ⟨i, hi, rfl⟩
  rw [Finset.mem_range] at hi ⊢
  have hle : lam i ≤ k := (hlam.1 (Nat.zero_le i)).trans hlam.2.1
  unfold partVal
  omega

private lemma sum_partSet {m k : ℕ} {lam : ℕ → ℕ} (hlam : IsPartitionIn m k lam) :
    ∑ y ∈ partSet m lam, y = size m lam + ∑ i ∈ Finset.range m, i := by
  unfold partSet
  rw [Finset.sum_image (fun i hi j hj hij => partVal_injOn hlam.1 hi hj hij)]
  unfold partVal size
  rw [Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_range_reflect (fun i => i) m

private lemma partSet_seidelShift {m k : ℕ} (hm : 1 ≤ m) (_hk : 1 ≤ k) {lam : ℕ → ℕ}
    (hlam : IsPartitionIn m k lam) :
    partSet m (seidelShift m k lam) = (partSet m lam).image (fun x => (x + 1) % (m + k)) := by
  rw [partSet, partSet, Finset.image_image]
  ext y
  simp only [Finset.mem_image, Finset.mem_range, Function.comp_apply]
  by_cases hlt : lam 0 < k
  · constructor
    · rintro ⟨i, hi, rfl⟩
      refine ⟨i, hi, ?_⟩
      have hlam_i : lam i < k := lt_of_le_of_lt (hlam.1 (Nat.zero_le i)) hlt
      unfold partVal seidelShift
      simp only [hlt, ↓reduceIte, hi]
      have hlt_n : lam i + (m - 1 - i) + 1 < m + k := by omega
      rw [Nat.mod_eq_of_lt hlt_n]
      omega
    · rintro ⟨i, hi, rfl⟩
      refine ⟨i, hi, ?_⟩
      have hlam_i : lam i < k := lt_of_le_of_lt (hlam.1 (Nat.zero_le i)) hlt
      unfold partVal seidelShift
      simp only [hlt, ↓reduceIte, hi]
      have hlt_n : lam i + (m - 1 - i) + 1 < m + k := by omega
      rw [Nat.mod_eq_of_lt hlt_n]
      omega
  · have hlam0 : lam 0 = k := le_antisymm hlam.2.1 (not_lt.mp hlt)
    constructor
    · rintro ⟨i, hi, rfl⟩
      by_cases him : i + 1 < m
      · refine ⟨i + 1, him, ?_⟩
        unfold partVal seidelShift
        simp only [hlt, ↓reduceIte]
        have hlam_i : lam (i + 1) ≤ k := (hlam.1 (Nat.zero_le _)).trans hlam.2.1
        have hlt_n : lam (i + 1) + (m - 1 - (i + 1)) + 1 < m + k := by omega
        rw [Nat.mod_eq_of_lt hlt_n]
        omega
      · have him_eq : i = m - 1 := by omega
        subst him_eq
        refine ⟨0, hm, ?_⟩
        unfold partVal seidelShift
        simp only [hlt, ↓reduceIte]
        have h1 : m - 1 + 1 = m := Nat.sub_add_cancel hm
        rw [h1, hlam.2.2 m (le_refl m), hlam0, Nat.sub_self, Nat.sub_zero, Nat.zero_add]
        have hsum_eq : k + (m - 1) + 1 = m + k := by omega
        rw [hsum_eq, Nat.mod_self]
    · rintro ⟨j, hj, rfl⟩
      by_cases hj0 : j = 0
      · subst hj0
        refine ⟨m - 1, Nat.sub_lt hm zero_lt_one, ?_⟩
        unfold partVal seidelShift
        simp only [hlt, ↓reduceIte]
        have h1 : m - 1 + 1 = m := Nat.sub_add_cancel hm
        rw [h1, hlam.2.2 m (le_refl m), hlam0, Nat.sub_self, Nat.sub_zero, Nat.zero_add]
        have hsum_eq : k + (m - 1) + 1 = m + k := by omega
        rw [hsum_eq, Nat.mod_self]
      · refine ⟨j - 1, by omega, ?_⟩
        unfold partVal seidelShift
        simp only [hlt, ↓reduceIte]
        have h1 : j - 1 + 1 = j := Nat.sub_add_cancel (Nat.pos_of_ne_zero hj0)
        rw [h1]
        have hlam_j : lam j ≤ k := (hlam.1 (Nat.zero_le j)).trans hlam.2.1
        have hlt_n : lam j + (m - 1 - j) + 1 < m + k := by omega
        rw [Nat.mod_eq_of_lt hlt_n]
        omega

private lemma partSet_seidelShift_iterate {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) {lam : ℕ → ℕ}
    (hlam : IsPartitionIn m k lam) (p : ℕ) :
    partSet m ((seidelShift m k)^[p] lam) =
      (partSet m lam).image (fun x => (x + p) % (m + k)) := by
  induction p with
  | zero =>
    simp only [Function.iterate_zero, id_eq, add_zero]
    ext y
    simp only [Finset.mem_image]
    constructor
    · intro hy
      have hyr := partSet_subset_range hm hlam hy
      rw [Finset.mem_range] at hyr
      exact ⟨y, hy, Nat.mod_eq_of_lt hyr⟩
    · rintro ⟨x, hx, rfl⟩
      have hxr := partSet_subset_range hm hlam hx
      rw [Finset.mem_range] at hxr
      rwa [Nat.mod_eq_of_lt hxr]
  | succ p ih =>
    rw [Function.iterate_succ_apply']
    rw [partSet_seidelShift hm hk (seidelShift_iterate_isPartitionIn hlam p), ih,
      Finset.image_image]
    congr 1
    ext x
    simp only [Function.comp_apply]
    rw [Nat.add_mod ((x + p) % (m + k)) 1 (m + k), Nat.mod_mod, ← Nat.add_mod, add_assoc]

private lemma add_mod_injOn (n p : ℕ) :
    Set.InjOn (fun x => (x + p) % n) (Finset.range n) := by
  intro x hx y hy hxy
  rw [Finset.coe_range, Set.mem_Iio] at hx hy
  have hmod : Nat.ModEq n (x + p) (y + p) := hxy
  have hmod' : Nat.ModEq n x y := hmod.add_right_cancel' p
  change x % n = y % n at hmod'
  rwa [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at hmod'

private lemma sum_add_mod_range {n x : ℕ} (hx : x < n) :
    ∑ p ∈ Finset.range n, (x + p) % n = ∑ r ∈ Finset.range n, r := by
  have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le x) hx
  refine Finset.sum_bij (fun p _ => (x + p) % n) ?_ ?_ ?_ ?_
  · intro p _
    rw [Finset.mem_range]
    exact Nat.mod_lt _ hn
  · intro p₁ hp₁ p₂ hp₂ hp
    rw [Finset.mem_range] at hp₁ hp₂
    have hmod : Nat.ModEq n (x + p₁) (x + p₂) := hp
    have hmod' : Nat.ModEq n p₁ p₂ := hmod.add_left_cancel' x
    change p₁ % n = p₂ % n at hmod'
    rwa [Nat.mod_eq_of_lt hp₁, Nat.mod_eq_of_lt hp₂] at hmod'
  · intro r hr
    rw [Finset.mem_range] at hr
    refine ⟨(r + n - x) % n, Finset.mem_range.mpr (Nat.mod_lt _ hn), ?_⟩
    rw [Nat.add_mod x ((r + n - x) % n) n, Nat.mod_mod, ← Nat.add_mod]
    have hsum : x + (r + n - x) = r + n := by omega
    rw [hsum, Nat.add_mod_right]
    exact Nat.mod_eq_of_lt hr
  · intro p _; rfl

private lemma lemma16_nat (m k : ℕ) (lam : ℕ → ℕ) (hlam : IsPartitionIn m k lam) :
    2 * ∑ p ∈ Finset.range (m + k), size m ((seidelShift m k)^[p] lam) = k * m * (m + k) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [size]
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · have h0 : ∀ p, size m ((seidelShift m 0)^[p] lam) = 0 := by
        intro p
        have hp := seidelShift_iterate_isPartitionIn hlam p
        have hzero : ∀ i, (seidelShift m 0)^[p] lam i = 0 := by
          intro i
          exact Nat.eq_zero_of_le_zero ((hp.1 (Nat.zero_le i)).trans hp.2.1)
        simp [size, hzero]
      simp [h0]
    · have hpart_sum : ∀ p,
          ∑ y ∈ partSet m ((seidelShift m k)^[p] lam), y =
            size m ((seidelShift m k)^[p] lam) + ∑ i ∈ Finset.range m, i :=
        fun p => sum_partSet (seidelShift_iterate_isPartitionIn hlam p)
      have hrhs_sum : ∀ p,
          ∑ y ∈ partSet m ((seidelShift m k)^[p] lam), y =
            ∑ x ∈ partSet m lam, (x + p) % (m + k) := by
        intro p
        rw [partSet_seidelShift_iterate hm hk hlam p]
        exact Finset.sum_image (fun x hx y hy hxy =>
          add_mod_injOn (m + k) p (partSet_subset_range hm hlam hx)
            (partSet_subset_range hm hlam hy) hxy)
      have htot :
          (∑ p ∈ Finset.range (m + k), size m ((seidelShift m k)^[p] lam)) +
            (m + k) * ∑ i ∈ Finset.range m, i =
              m * ∑ r ∈ Finset.range (m + k), r := by
        calc (∑ p ∈ Finset.range (m + k), size m ((seidelShift m k)^[p] lam)) +
                (m + k) * ∑ i ∈ Finset.range m, i
            = ∑ p ∈ Finset.range (m + k),
                (size m ((seidelShift m k)^[p] lam) + ∑ i ∈ Finset.range m, i) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]
          _ = ∑ p ∈ Finset.range (m + k), ∑ x ∈ partSet m lam, (x + p) % (m + k) := by
              refine Finset.sum_congr rfl fun p _ => ?_
              rw [← hpart_sum p, hrhs_sum p]
          _ = ∑ x ∈ partSet m lam, ∑ p ∈ Finset.range (m + k), (x + p) % (m + k) :=
              Finset.sum_comm
          _ = ∑ x ∈ partSet m lam, ∑ r ∈ Finset.range (m + k), r := by
              refine Finset.sum_congr rfl fun x hx => ?_
              exact sum_add_mod_range (Finset.mem_range.mp (partSet_subset_range hm hlam hx))
          _ = m * ∑ r ∈ Finset.range (m + k), r := by
              rw [Finset.sum_const, partSet_card hlam, smul_eq_mul]
      have h2 :
          2 * ∑ p ∈ Finset.range (m + k), size m ((seidelShift m k)^[p] lam) +
            (m + k) * (m * (m - 1)) = m * ((m + k) * (m + k - 1)) := by
        calc 2 * ∑ p ∈ Finset.range (m + k), size m ((seidelShift m k)^[p] lam) +
                (m + k) * (m * (m - 1))
            = 2 * ∑ p ∈ Finset.range (m + k), size m ((seidelShift m k)^[p] lam) +
                (m + k) * (2 * ∑ i ∈ Finset.range m, i) := by rw [two_mul_sum_range m]
          _ = 2 * ((∑ p ∈ Finset.range (m + k), size m ((seidelShift m k)^[p] lam)) +
                (m + k) * ∑ i ∈ Finset.range m, i) := by ring
          _ = 2 * (m * ∑ r ∈ Finset.range (m + k), r) := by rw [htot]
          _ = m * (2 * ∑ r ∈ Finset.range (m + k), r) := by ring
          _ = m * ((m + k) * (m + k - 1)) := by rw [two_mul_sum_range (m + k)]
      have hm1 : 1 ≤ m := hm
      have hk1 : 1 ≤ k := hk
      zify [hm1, hk1, show 1 ≤ m + k by omega] at h2
      have h2' : (2 * ∑ p ∈ Finset.range (m + k), size m ((seidelShift m k)^[p] lam) : ℤ) =
          (k * m * (m + k) : ℕ) := by
        push_cast
        linarith
      exact_mod_cast h2'

theorem OMA.solution : type_of% @OMA.S_arxiv_1905_05723.main := by
  intro m k
  refine ⟨?_, ?_⟩
  · intro lam hlam
    have hnat := lemma16_nat m k lam hlam
    have hq : ((2 * ∑ p ∈ Finset.range (m + k), size m ((seidelShift m k)^[p] lam) : ℕ) : ℚ) =
        ((k * m * (m + k) : ℕ) : ℚ) := congrArg Nat.cast hnat
    push_cast at hq ⊢
    linarith
  · intro lam mu hlam hmu hlt
    by_contra hno
    push Not at hno
    have hsum_le :
        ∑ p ∈ Finset.range (m + k), size m ((seidelShift m k)^[p] mu) <
          ∑ p ∈ Finset.range (m + k), size m ((seidelShift m k)^[p] lam) := by
      have hkpos : 0 < m + k := by
        by_contra h0
        have hm0 : m = 0 := by omega
        subst hm0
        simp [size] at hlt
      apply Finset.sum_lt_sum (fun p _ => hno p)
      refine ⟨0, Finset.mem_range.mpr hkpos, ?_⟩
      simpa using hlt
    have h1 := lemma16_nat m k lam hlam
    have h2 := lemma16_nat m k mu hmu
    omega
