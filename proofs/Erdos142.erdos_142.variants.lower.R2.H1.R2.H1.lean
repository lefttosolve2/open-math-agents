import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R2

/-! Step H1 of reduction Erdos142.erdos_142.variants.lower.R2.H1.R2.

If A lives on the blocks (4 * 4^j, 5 * 4^j] and has divergent reciprocal sum, then the block
slices B j = {b in [1, 4^j] : 4 * 4^j + b in A} have divergent density sum, because every
element of the j-th block is larger than 4^j. Comparing with the convergent series of 2 / j^3
gives arbitrarily large j with 2 * 4^j < |B j| * j^3. For such j, with L = log (4^j) = j log 4
and q = (ceil L + 1)^4, we get 2 * 4^j * L < q * |B j|, which is exactly the hypothesis of the
random shift covering lemma: choose q shifts in [0, 2 * 4^j) uniformly; a fixed target x + 4^j is
missed by one shift with probability at most 1 - |B j| / (2 * 4^j), so the expected number of
uncovered targets is below 4^j * exp (- q |B j| / (2 * 4^j)) < 1. The covering lemma is run as a
counting argument on the finite set of shift tuples.

Credit: the covering count follows the proof of step H2 of reduction R1.H2.R2 of the same
problem, and the slice transfer lemmas follow reduction R2.H1.R3 by other participants. -/

namespace OMA.ShiftCover

open Finset

/-- The union bound: N bad events, each of probability (1 - s / 2N)^q, cover less than everything. -/
theorem count_bound (N q s : ℕ) (hN : 0 < N) (hsN : s ≤ N)
    (h : 2 * (N : ℝ) * Real.log (N : ℝ) < (q : ℝ) * (s : ℝ)) :
    N * (2 * N - s) ^ q < (2 * N) ^ q := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hsr : (s : ℝ) ≤ N := by exact_mod_cast hsN
  have hMpos : (0 : ℝ) < 2 * N := by positivity
  set a : ℝ := (s : ℝ) / (2 * N) with ha
  have ha1 : a ≤ 1 := by
    rw [ha, div_le_one hMpos]
    linarith
  have hcast : (((2 * N - s : ℕ)) : ℝ) = (2 * N) * (1 - a) := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    rw [ha]
    field_simp
  have hexp : (1 - a) ^ q ≤ Real.exp (-(q * a)) := by
    calc (1 - a) ^ q ≤ Real.exp (-a) ^ q := by
          apply pow_le_pow_left₀ (by linarith)
          linarith [Real.add_one_le_exp (-a)]
      _ = Real.exp (-(q * a)) := by
          rw [← Real.exp_nat_mul]
          ring_nf
  have hlog : Real.log N < q * a := by
    rw [ha, mul_div_assoc', lt_div_iff₀ hMpos]
    linarith
  have hlt : Real.exp (-(q * a)) < 1 / N := by
    rw [one_div, ← Real.exp_log hNr, ← Real.exp_neg, Real.exp_lt_exp]
    linarith
  have hkey : (N : ℝ) * (1 - a) ^ q < 1 := by
    calc (N : ℝ) * (1 - a) ^ q ≤ N * Real.exp (-(q * a)) :=
          mul_le_mul_of_nonneg_left hexp hNr.le
      _ < N * (1 / N) := mul_lt_mul_of_pos_left hlt hNr
      _ = 1 := by field_simp
  have hreal : ((N * (2 * N - s) ^ q : ℕ) : ℝ) < (((2 * N) ^ q : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_pow, hcast, mul_pow, Nat.cast_pow]
    have hpow : (0 : ℝ) < (2 * N) ^ q := by positivity
    have e2 : (((2 * N : ℕ)) : ℝ) = 2 * (N : ℝ) := by push_cast; ring
    rw [e2]
    calc (N : ℝ) * ((2 * N) ^ q * (1 - a) ^ q) = (2 * N) ^ q * ((N : ℝ) * (1 - a) ^ q) := by ring
      _ < (2 * N) ^ q * 1 := mul_lt_mul_of_pos_left hkey hpow
      _ = (2 * N) ^ q := mul_one _
  exact_mod_cast hreal

/-- Random shift covering: if q |S| > 2 N log N then q shifts of S cover [N + 1, 2N]. -/
theorem cover (N q : ℕ) (S : Finset ℕ) (hN : 0 < N) (hS : S ⊆ Icc 1 N)
    (h : 2 * (N : ℝ) * Real.log (N : ℝ) < (q : ℝ) * (S.card : ℝ)) :
    ∃ shifts : Fin q → ℕ, ∀ x ∈ Icc 1 N, ∃ t : Fin q, ∃ b ∈ S, x + N = shifts t + b := by
  have hsN : S.card ≤ N := by
    have := card_le_card hS
    simpa using this
  let A : ℕ → Finset (Fin (2 * N)) := fun x =>
    univ.filter (fun r : Fin (2 * N) => ∀ b ∈ S, r.val + b ≠ x + N)
  have hA : ∀ x ∈ Icc 1 N, (A x).card ≤ 2 * N - S.card := by
    intro x hx
    obtain ⟨hx1, hx2⟩ := mem_Icc.mp hx
    let C := univ.filter (fun r : Fin (2 * N) => ¬ ∀ b ∈ S, r.val + b ≠ x + N)
    have hC : S.card ≤ C.card := by
      apply card_le_card_of_injOn
        (fun b => (⟨(x + N - b) % (2 * N), Nat.mod_lt _ (by omega)⟩ : Fin (2 * N)))
      · intro b hb
        rw [mem_coe] at hb
        have hb' := mem_Icc.mp (hS hb)
        rw [mem_coe, mem_filter]
        refine ⟨mem_univ _, ?_⟩
        intro hall
        apply hall b hb
        simp only
        rw [Nat.mod_eq_of_lt (by omega)]
        omega
      · intro b hb b' hb' heq
        rw [mem_coe] at hb hb'
        have h1 := mem_Icc.mp (hS hb)
        have h2 := mem_Icc.mp (hS hb')
        have hv := congrArg Fin.val heq
        simp only at hv
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv
        omega
    have hsum := card_filter_add_card_filter_not (s := (univ : Finset (Fin (2 * N))))
      (fun r : Fin (2 * N) => ∀ b ∈ S, r.val + b ≠ x + N)
    rw [card_univ, Fintype.card_fin] at hsum
    change (A x).card + C.card = 2 * N at hsum
    omega
  let Bad : ℕ → Finset (Fin q → Fin (2 * N)) := fun x => Fintype.piFinset (fun _ => A x)
  let U := (Icc 1 N).biUnion Bad
  have hU : U.card < (univ : Finset (Fin q → Fin (2 * N))).card := by
    calc U.card ≤ ∑ x ∈ Icc 1 N, (Bad x).card := card_biUnion_le
      _ ≤ ∑ x ∈ Icc 1 N, (2 * N - S.card) ^ q := by
          apply sum_le_sum
          intro x hx
          change (Fintype.piFinset fun _ : Fin q => A x).card ≤ _
          rw [Fintype.card_piFinset_const]
          exact Nat.pow_le_pow_left (hA x hx) q
      _ = N * (2 * N - S.card) ^ q := by
          rw [sum_const, Nat.card_Icc, smul_eq_mul]
          simp
      _ < (2 * N) ^ q := count_bound N q S.card hN hsN h
      _ = (univ : Finset (Fin q → Fin (2 * N))).card := by
          rw [card_univ]
          simp
  obtain ⟨f, -, hf⟩ := exists_mem_notMem_of_card_lt_card hU
  refine ⟨fun t => (f t).val, ?_⟩
  intro x hx
  have hnot : f ∉ Bad x := fun hmem => hf (mem_biUnion.mpr ⟨x, hx, hmem⟩)
  rw [Fintype.mem_piFinset] at hnot
  push Not at hnot
  obtain ⟨t, ht⟩ := hnot
  simp only [A, mem_filter, mem_univ, true_and, not_forall, not_not] at ht
  obtain ⟨b, hb, hbeq⟩ := ht
  exact ⟨t, b, hb, hbeq.symm⟩

/-- Reciprocals over the union of the first N shifted slices are bounded by the slice densities. -/
theorem sum_biUnion_image_inv_le (N : ℕ) (B : ℕ → Finset ℕ) :
    ∑ n ∈ (Finset.range N).biUnion (fun j => (B j).image (fun b : ℕ => 4 * 4 ^ j + b)),
        (n : ℝ)⁻¹ ≤
      ∑ j ∈ Finset.range N, ((B j).card : ℝ) / (4 : ℝ) ^ j := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.range_add_one, Finset.biUnion_insert, Finset.sum_insert Finset.notMem_range_self]
    have hunion :
        ∑ n ∈ (B N).image (fun b : ℕ => 4 * 4 ^ N + b) ∪
            (Finset.range N).biUnion (fun j => (B j).image (fun b : ℕ => 4 * 4 ^ j + b)),
              (n : ℝ)⁻¹ ≤
          (∑ n ∈ (B N).image (fun b : ℕ => 4 * 4 ^ N + b), (n : ℝ)⁻¹) +
            ∑ n ∈ (Finset.range N).biUnion (fun j => (B j).image (fun b : ℕ => 4 * 4 ^ j + b)),
              (n : ℝ)⁻¹ := by
      let s := (B N).image (fun b : ℕ => 4 * 4 ^ N + b)
      let t := (Finset.range N).biUnion (fun j => (B j).image (fun b : ℕ => 4 * 4 ^ j + b))
      change ∑ n ∈ s ∪ t, (n : ℝ)⁻¹ ≤ (∑ n ∈ s, (n : ℝ)⁻¹) + ∑ n ∈ t, (n : ℝ)⁻¹
      rw [← Finset.union_sdiff_self_eq_union, Finset.sum_union disjoint_sdiff_self_right]
      have hsub : ∑ n ∈ t \ s, (n : ℝ)⁻¹ ≤ ∑ n ∈ t, (n : ℝ)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun _ _ _ => by positivity)
      linarith
    have himg : ∑ n ∈ (B N).image (fun b : ℕ => 4 * 4 ^ N + b), (n : ℝ)⁻¹ ≤
        ((B N).card : ℝ) / (4 : ℝ) ^ N := by
      calc
        ∑ n ∈ (B N).image (fun b : ℕ => 4 * 4 ^ N + b), (n : ℝ)⁻¹
          ≤ ∑ b ∈ B N, ((4 * 4 ^ N + b : ℕ) : ℝ)⁻¹ :=
            Finset.sum_image_le_of_nonneg (fun _ _ => by positivity)
        _ ≤ ∑ _b ∈ B N, ((4 : ℝ) ^ N)⁻¹ := by
            refine Finset.sum_le_sum fun b _ => ?_
            have hpos : (0 : ℝ) < (4 : ℝ) ^ N := by positivity
            have h1 : 4 ^ N ≤ 4 * 4 ^ N + b := by omega
            exact inv_anti₀ hpos (by exact_mod_cast h1)
        _ = ((B N).card : ℝ) / (4 : ℝ) ^ N := by simp [div_eq_mul_inv]
    linarith

/-- Divergence of the reciprocal sum of A passes to the densities of its block slices. -/
theorem not_summable_slices_of_not_summable_indicator
    {A : Set ℕ}
    (hdiv : ¬ Summable (A.indicator (fun n : ℕ => (n : ℝ)⁻¹)))
    (B : ℕ → Finset ℕ)
    (hB_mem : ∀ x ∈ A, ∃ j : ℕ, ∃ b ∈ B j, x = 4 * 4 ^ j + b) :
    ¬ Summable (fun j : ℕ => ((B j).card : ℝ) / (4 : ℝ) ^ j) := by
  classical
  intro hsum
  apply hdiv
  refine summable_of_sum_range_le (c := ∑' j : ℕ, ((B j).card : ℝ) / (4 : ℝ) ^ j)
    (fun n => Set.indicator_nonneg (fun _ _ => by positivity) n) (fun N => ?_)
  let U : Finset ℕ :=
    (Finset.range N).biUnion (fun j => (B j).image (fun b : ℕ => 4 * 4 ^ j + b))
  have hpt : ∀ n ∈ Finset.range N,
      A.indicator (fun m : ℕ => (m : ℝ)⁻¹) n ≤ if n ∈ U then (n : ℝ)⁻¹ else 0 := by
    intro n hnN
    by_cases hnA : n ∈ A
    · obtain ⟨j, b, hb, hneq⟩ := hB_mem n hnA
      have hjlt : j < 4 ^ j := Nat.lt_pow_self (by decide : 1 < 4)
      have hnlt : n < N := Finset.mem_range.mp hnN
      have hjN : j < N := by omega
      have hnU : n ∈ U := Finset.mem_biUnion.mpr
        ⟨j, Finset.mem_range.mpr hjN, hneq ▸ Finset.mem_image_of_mem _ hb⟩
      simp [Set.indicator_of_mem hnA, hnU]
    · simp only [Set.indicator_of_notMem hnA]
      split_ifs <;> positivity
  calc
    ∑ n ∈ Finset.range N, A.indicator (fun m : ℕ => (m : ℝ)⁻¹) n
      ≤ ∑ n ∈ Finset.range N, (if n ∈ U then (n : ℝ)⁻¹ else 0) :=
        Finset.sum_le_sum hpt
    _ = ∑ n ∈ (Finset.range N).filter (· ∈ U), (n : ℝ)⁻¹ :=
        (Finset.sum_filter (· ∈ U) (fun n : ℕ => (n : ℝ)⁻¹)).symm
    _ ≤ ∑ n ∈ U, (n : ℝ)⁻¹ := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
        intro x hx
        exact (Finset.mem_filter.mp hx).2
    _ ≤ ∑ j ∈ Finset.range N, ((B j).card : ℝ) / (4 : ℝ) ^ j :=
        sum_biUnion_image_inv_le N B
    _ ≤ ∑' j : ℕ, ((B j).card : ℝ) / (4 : ℝ) ^ j :=
        hsum.sum_le_tsum (Finset.range N) (fun _ _ => by positivity)

/-- A nonnegative divergent sequence beats any multiple of a summable one infinitely often. -/
theorem exists_large_index_of_not_summable
    {d w : ℕ → ℝ} (hd_nonneg : ∀ j, 0 ≤ d j) (hd_div : ¬ Summable d)
    (hw : Summable w) (K : ℝ) (J₀ : ℕ) :
    ∃ j : ℕ, J₀ ≤ j ∧ K * w j < d j := by
  by_contra! hle
  apply hd_div
  refine Summable.of_norm_bounded_eventually_nat (hw.mul_left K) ?_
  filter_upwards [Filter.eventually_ge_atTop J₀] with j hj
  rw [Real.norm_of_nonneg (hd_nonneg j)]
  exact hle j hj

/-- Density above 2 / j^3 at scale 4^j gives the hypothesis of the covering lemma with
(ceil (log (4^j)) + 1)^4 shifts. -/
theorem key_ineq (j : ℕ) (hj : 1 ≤ j) (c : ℝ) (hc : 0 ≤ c)
    (h : 2 * (1 / (j : ℝ) ^ 3) < c / (4 : ℝ) ^ j) :
    2 * ((4 ^ j : ℕ) : ℝ) * Real.log ((4 ^ j : ℕ) : ℝ) <
      (((⌈Real.log ((4 ^ j : ℕ) : ℝ)⌉₊ + 1) ^ 4 : ℕ) : ℝ) * c := by
  have hjr : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  have hlog4 : 1 < Real.log 4 := by
    have h4 : Real.exp 1 < (4 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) h4
  have hL : Real.log ((4 ^ j : ℕ) : ℝ) = (j : ℝ) * Real.log 4 := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  have hLj : (j : ℝ) ≤ Real.log ((4 ^ j : ℕ) : ℝ) := by
    rw [hL]
    nlinarith
  have hceil := Nat.le_ceil (Real.log ((4 ^ j : ℕ) : ℝ))
  generalize Real.log ((4 ^ j : ℕ) : ℝ) = L at hLj hceil ⊢
  have hLpos : 0 < L := by linarith
  have h4pos : (0 : ℝ) < (4 : ℝ) ^ j := by positivity
  have hj3pos : (0 : ℝ) < (j : ℝ) ^ 3 := by positivity
  have h1 : 2 * (4 : ℝ) ^ j < c * (j : ℝ) ^ 3 := by
    rw [lt_div_iff₀ h4pos] at h
    have h2 := mul_lt_mul_of_pos_right h hj3pos
    have e : 2 * (1 / (j : ℝ) ^ 3) * (4 : ℝ) ^ j * (j : ℝ) ^ 3 = 2 * (4 : ℝ) ^ j := by
      field_simp
    linarith
  have hj3L : (j : ℝ) ^ 3 ≤ L ^ 3 := pow_le_pow_left₀ (by linarith) hLj 3
  have hL4 : L ^ 4 ≤ ((⌈L⌉₊ : ℝ) + 1) ^ 4 := pow_le_pow_left₀ hLpos.le (by linarith) 4
  push_cast
  calc 2 * (4 : ℝ) ^ j * L < c * (j : ℝ) ^ 3 * L := mul_lt_mul_of_pos_right h1 hLpos
    _ ≤ c * L ^ 3 * L :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hj3L hc) hLpos.le
    _ = L ^ 4 * c := by ring
    _ ≤ ((⌈L⌉₊ : ℝ) + 1) ^ 4 * c := mul_le_mul_of_nonneg_right hL4 hc

end OMA.ShiftCover

open OMA.ShiftCover in
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R2.H1 := by
  classical
  intro A hsupp hdiv J
  let B : ℕ → Finset ℕ := fun j => (Finset.Icc 1 (4 ^ j)).filter (fun b => 4 * 4 ^ j + b ∈ A)
  have hB_mem : ∀ x ∈ A, ∃ j : ℕ, ∃ b ∈ B j, x = 4 * 4 ^ j + b := by
    intro x hx
    obtain ⟨j, hlo, hhi⟩ := hsupp x hx
    refine ⟨j, x - 4 * 4 ^ j, ?_, by omega⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    simpa [Nat.add_sub_of_le hlo.le] using hx
  have hd_div := not_summable_slices_of_not_summable_indicator hdiv B hB_mem
  have hw : Summable (fun j : ℕ => 1 / (j : ℝ) ^ 3) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  obtain ⟨j, hj, hdense⟩ := exists_large_index_of_not_summable
    (fun j => by positivity) hd_div hw 2 (max J 1)
  have hJj : J ≤ j := (le_max_left _ _).trans hj
  have hj1 : 1 ≤ j := (le_max_right _ _).trans hj
  have hkey := key_ineq j hj1 ((B j).card : ℝ) (Nat.cast_nonneg _) hdense
  obtain ⟨shifts, hsh⟩ := cover (4 ^ j) ((⌈Real.log ((4 ^ j : ℕ) : ℝ)⌉₊ + 1) ^ 4) (B j)
    (by positivity) (Finset.filter_subset _ _) hkey
  refine ⟨j, hJj, shifts, fun x hx => ?_⟩
  obtain ⟨t, b, hb, hEq⟩ := hsh x hx
  exact ⟨t, b, (Finset.mem_filter.mp hb).1, (Finset.mem_filter.mp hb).2, hEq⟩

