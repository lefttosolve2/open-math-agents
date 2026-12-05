import OMAStatements.S_arxiv_1905_05723
import Mathlib

/-!
# Proof of arXiv:1905.05723 (Lemma 16 & Corollary 17): Seidel shift sum of a partition

To each partition `λ ⊂ m × k`, associate the `m`-element subset
`partSet m λ = {λ_i + (m - 1 - i) | 0 ≤ i < m} ⊆ {0, …, m + k - 1}`.
Its element sum is `|λ| + m(m - 1)/2`, and the Seidel shift `λ↑1` acts on `partSet m λ` simply by
cyclic translation `x ↦ (x + 1) mod (m + k)`. Thus iterating `p` times translates `partSet m λ` by
`+p mod (m + k)`. Summing over `p = 0, …, m + k - 1` and swapping sums lets each of the `m`
elements sweep `{0, …, m + k - 1}` once, yielding `2 ∑ |λ↑p| = k m (m + k)`.
Corollary 17 follows immediately: if `|μ| < |λ|`, then equality of the two orbit sums forces
`|λ↑p| < |μ↑p|` for some `p < m + k`.
-/

-- Credit: @Oceanswave

open OMA.S_arxiv_1905_05723

private def partSet (m : ℕ) (lam : ℕ → ℕ) : Finset ℕ :=
  (Finset.range m).image (fun i => lam i + (m - 1 - i))

private lemma seidelShift_isPartitionIn {m k : ℕ} {lam : ℕ → ℕ}
    (hlam : IsPartitionIn m k lam) : IsPartitionIn m k (seidelShift m k lam) := by
  rcases hlam with ⟨hanti, h0, hzero⟩
  unfold seidelShift
  split_ifs with hlt
  · refine ⟨?_, ?_, ?_⟩
    · intro i j hij
      dsimp only
      split_ifs with hj hi
      · exact Nat.add_le_add_right (hanti hij) 1
      · omega
      · exact Nat.zero_le _
      · exact le_rfl
    · dsimp only
      split_ifs <;> omega
    · intro i hi
      dsimp only
      rw [if_neg (by omega)]
  · refine ⟨?_, ?_, ?_⟩
    · intro i j hij
      exact hanti (Nat.add_le_add_right hij 1)
    · exact le_trans (hanti (Nat.zero_le 1)) h0
    · intro i hi
      exact hzero (i + 1) (by omega)

private lemma add_mod_eq_ite {n u v : ℕ} (hu : u < n) (hv : v < n) :
    (u + v) % n = if u + v < n then u + v else u + v - n := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · have hsum : u + v = (u + v - n) + n := by omega
    conv_lhs => rw [hsum]
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private lemma add_mod_inj {n a b c : ℕ} (ha : a < n) (hb : b < n) (hc : c < n)
    (heq : (a + c) % n = (b + c) % n) : a = b := by
  rw [add_mod_eq_ite ha hc, add_mod_eq_ite hb hc] at heq
  split_ifs at heq <;> omega

private lemma sum_mod_range {n x : ℕ} (hx : x < n) :
    (∑ p ∈ Finset.range n, (x + p) % n) = ∑ y ∈ Finset.range n, y := by
  have hn : 0 < n := Nat.zero_lt_of_lt hx
  have himg : (Finset.range n).image (fun p => (x + p) % n) = Finset.range n := by
    ext y
    simp only [Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨p, _, rfl⟩
      exact Nat.mod_lt _ hn
    · intro hy
      by_cases hxy : x ≤ y
      · refine ⟨y - x, by omega, ?_⟩
        rw [Nat.add_sub_of_le hxy, Nat.mod_eq_of_lt hy]
      · refine ⟨y + n - x, by omega, ?_⟩
        have hsum : x + (y + n - x) = y + n := by omega
        rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hy]
  have hinj : Set.InjOn (fun p => (x + p) % n) (Finset.range n : Set ℕ) := by
    intro p₁ hp₁ p₂ hp₂ heq
    dsimp only at heq
    have h1 : p₁ < n := Finset.mem_range.mp hp₁
    have h2 : p₂ < n := Finset.mem_range.mp hp₂
    rw [add_comm x p₁, add_comm x p₂] at heq
    exact add_mod_inj h1 h2 hx heq
  rw [← Finset.sum_image (f := fun y => y) (fun p₁ hp₁ p₂ hp₂ h => hinj hp₁ hp₂ h), himg]

private lemma partSet_injOn {m k : ℕ} {lam : ℕ → ℕ} (hlam : IsPartitionIn m k lam) :
    Set.InjOn (fun i => lam i + (m - 1 - i)) (Finset.range m : Set ℕ) := by
  intro i hi j hj heq
  dsimp only at heq
  have hi' : i < m := Finset.mem_range.mp hi
  have hj' : j < m := Finset.mem_range.mp hj
  rcases lt_trichotomy i j with hij | rfl | hji
  · have hle : lam j ≤ lam i := hlam.1 (le_of_lt hij)
    omega
  · rfl
  · have hle : lam i ≤ lam j := hlam.1 (le_of_lt hji)
    omega

private lemma partSet_lt {m k : ℕ} {lam : ℕ → ℕ} (hlam : IsPartitionIn m k lam)
    {x : ℕ} (hx : x ∈ partSet m lam) : x < m + k := by
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
  have hi' : i < m := Finset.mem_range.mp hi
  have hle : lam i ≤ k := le_trans (hlam.1 (Nat.zero_le i)) hlam.2.1
  omega

private lemma partSet_sum {m k : ℕ} {lam : ℕ → ℕ} (hlam : IsPartitionIn m k lam) :
    (∑ x ∈ partSet m lam, x) = size m lam + ∑ i ∈ Finset.range m, i := by
  have hinj := partSet_injOn hlam
  rw [partSet, Finset.sum_image (fun i hi j hj h => hinj hi hj h), Finset.sum_add_distrib, size,
    Finset.sum_range_reflect (fun i => i) m]

private lemma partSet_seidelShift {m k : ℕ} (hm : 0 < m) {lam : ℕ → ℕ}
    (hlam : IsPartitionIn m k lam) :
    partSet m (seidelShift m k lam) = (partSet m lam).image (fun x => (x + 1) % (m + k)) := by
  rcases hlam with ⟨hanti, h0, hzero⟩
  unfold seidelShift
  split_ifs with hlt
  · ext y
    simp only [partSet, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨i, hi, rfl⟩
      refine ⟨lam i + (m - 1 - i), ⟨i, hi, rfl⟩, ?_⟩
      have hle : lam i ≤ lam 0 := hanti (Nat.zero_le i)
      rw [if_pos hi, Nat.mod_eq_of_lt (by omega)]
      omega
    · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
      refine ⟨i, hi, ?_⟩
      have hle : lam i ≤ lam 0 := hanti (Nat.zero_le i)
      rw [if_pos hi, Nat.mod_eq_of_lt (by omega)]
      omega
  · have hlam0 : lam 0 = k := by omega
    ext y
    simp only [partSet, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨i, hi, rfl⟩
      by_cases hilast : i = m - 1
      · refine ⟨lam 0 + (m - 1 - 0), ⟨0, hm, rfl⟩, ?_⟩
        have hlm : lam (i + 1) = 0 := hzero (i + 1) (by omega)
        have hsum : lam 0 + (m - 1 - 0) + 1 = m + k := by omega
        rw [hlm, hsum, Nat.mod_self]
        omega
      · refine ⟨lam (i + 1) + (m - 1 - (i + 1)), ⟨i + 1, by omega, rfl⟩, ?_⟩
        have hle : lam (i + 1) ≤ k := le_trans (hanti (Nat.zero_le _)) h0
        rw [Nat.mod_eq_of_lt (by omega)]
        omega
    · rintro ⟨_, ⟨j, hj, rfl⟩, rfl⟩
      by_cases hj0 : j = 0
      · subst hj0
        refine ⟨m - 1, by omega, ?_⟩
        have hlm : lam (m - 1 + 1) = 0 := hzero (m - 1 + 1) (by omega)
        have hsum : lam 0 + (m - 1 - 0) + 1 = m + k := by omega
        rw [hlm, hsum, Nat.mod_self]
        omega
      · refine ⟨j - 1, by omega, ?_⟩
        have hle : lam j ≤ k := le_trans (hanti (Nat.zero_le j)) h0
        have hj1 : j - 1 + 1 = j := by omega
        rw [hj1, Nat.mod_eq_of_lt (by omega)]
        omega

private lemma partSet_iter {m k : ℕ} (hm : 0 < m) {lam : ℕ → ℕ}
    (hlam : IsPartitionIn m k lam) (p : ℕ) :
    IsPartitionIn m k ((seidelShift m k)^[p] lam) ∧
      partSet m ((seidelShift m k)^[p] lam) =
        (partSet m lam).image (fun x => (x + p) % (m + k)) := by
  induction p with
  | zero =>
    refine ⟨hlam, ?_⟩
    ext y
    simp only [Function.iterate_zero, id_eq, Finset.mem_image, add_zero]
    constructor
    · intro hy
      exact ⟨y, hy, Nat.mod_eq_of_lt (partSet_lt hlam hy)⟩
    · rintro ⟨x, hx, rfl⟩
      rwa [Nat.mod_eq_of_lt (partSet_lt hlam hx)]
  | succ p ih =>
    rw [Function.iterate_succ_apply']
    refine ⟨seidelShift_isPartitionIn ih.1, ?_⟩
    rw [partSet_seidelShift hm ih.1, ih.2, Finset.image_image]
    refine Finset.image_congr fun x _ => ?_
    dsimp only [Function.comp_apply]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]

private lemma sum_seidelShift_nat (m k : ℕ) {lam : ℕ → ℕ} (hlam : IsPartitionIn m k lam) :
    (∑ p ∈ Finset.range (m + k), size m ((seidelShift m k)^[p] lam)) * 2 = k * m * (m + k) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [size]
  · have hstep : ∀ p ∈ Finset.range (m + k),
        size m ((seidelShift m k)^[p] lam) + (∑ i ∈ Finset.range m, i) =
          ∑ x ∈ partSet m lam, (x + p) % (m + k) := by
      intro p hp
      have hp' : p < m + k := Finset.mem_range.mp hp
      have hiter := partSet_iter hm hlam p
      rw [← partSet_sum hiter.1, hiter.2]
      refine Finset.sum_image fun x hx y hy heq => ?_
      exact add_mod_inj (partSet_lt hlam hx) (partSet_lt hlam hy) hp' heq
    have hcard : (partSet m lam).card = m := by
      rw [partSet, Finset.card_image_of_injOn (partSet_injOn hlam), Finset.card_range]
    have hsum :
        (∑ p ∈ Finset.range (m + k), size m ((seidelShift m k)^[p] lam)) +
            (m + k) * (∑ i ∈ Finset.range m, i) =
          m * (∑ y ∈ Finset.range (m + k), y) := by
      calc (∑ p ∈ Finset.range (m + k), size m ((seidelShift m k)^[p] lam)) +
              (m + k) * (∑ i ∈ Finset.range m, i)
          = ∑ p ∈ Finset.range (m + k),
              (size m ((seidelShift m k)^[p] lam) + ∑ i ∈ Finset.range m, i) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]
        _ = ∑ p ∈ Finset.range (m + k), ∑ x ∈ partSet m lam, (x + p) % (m + k) :=
            Finset.sum_congr rfl hstep
        _ = ∑ x ∈ partSet m lam, ∑ p ∈ Finset.range (m + k), (x + p) % (m + k) :=
            Finset.sum_comm
        _ = ∑ _ ∈ partSet m lam, ∑ y ∈ Finset.range (m + k), y :=
            Finset.sum_congr rfl fun x hx => sum_mod_range (partSet_lt hlam hx)
        _ = m * (∑ y ∈ Finset.range (m + k), y) := by
            rw [Finset.sum_const, hcard, smul_eq_mul]
    have h2 := congrArg (· * 2) hsum
    rw [add_mul, mul_assoc, mul_assoc, Finset.sum_range_id_mul_two m,
      Finset.sum_range_id_mul_two (m + k)] at h2
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
    have hsub1 : m' + 1 - 1 = m' := by omega
    have hsub2 : m' + 1 + k - 1 = m' + k := by omega
    rw [hsub1, hsub2] at h2
    have hring :
        k * (m' + 1) * (m' + 1 + k) + (m' + 1 + k) * ((m' + 1) * m') =
          (m' + 1) * ((m' + 1 + k) * (m' + k)) := by ring
    exact Nat.add_right_cancel (h2.trans hring.symm)

theorem OMA.solution : type_of% @OMA.S_arxiv_1905_05723.main := by
  intro m k
  constructor
  · intro lam hlam
    have hq : ((∑ p ∈ Finset.range (m + k), size m ((seidelShift m k)^[p] lam) : ℕ) : ℚ) * 2 =
        (k : ℚ) * (m : ℚ) * ((m : ℚ) + (k : ℚ)) := by
      exact_mod_cast sum_seidelShift_nat m k hlam
    linarith
  · intro lam mu hlam hmu hlt
    by_contra h
    push Not at h
    have hpos : 0 < m + k := by
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp [size] at hlt
      · omega
    have hstrict :
        (∑ p ∈ Finset.range (m + k), size m ((seidelShift m k)^[p] mu)) <
          ∑ p ∈ Finset.range (m + k), size m ((seidelShift m k)^[p] lam) := by
      refine Finset.sum_lt_sum (fun p _ => h p) ⟨0, Finset.mem_range.mpr hpos, ?_⟩
      simpa using hlt
    have heq :
        (∑ p ∈ Finset.range (m + k), size m ((seidelShift m k)^[p] lam)) * 2 =
          (∑ p ∈ Finset.range (m + k), size m ((seidelShift m k)^[p] mu)) * 2 :=
      (sum_seidelShift_nat m k hlam).trans (sum_seidelShift_nat m k hmu).symm
    omega
