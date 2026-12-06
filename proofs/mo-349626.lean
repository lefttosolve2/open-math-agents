import OMAStatements.S_mo_349626
import Mathlib

/-!
# Disproof for mo-349626: Increasing union of closed disks need not be locally compact

We instantiate `c n = r n = n + 1`, so each disk is tangent to the y-axis at `(0, 0)`.
The nested union is `{(0, 0)} ∪ {(x, y) | 0 < x}`, which is not locally compact at `(0, 0)`:
any compact neighborhood of `(0, 0)` contains `(δ / (2 * (m + 2)), δ / 2)` for all `m`, whose
limit `(0, δ / 2)` lies outside the union.
-/

open OMA.S_mo_349626 (circleDisk)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_349626.main) := by
  intro h
  let c : ℕ → ℝ := fun n => (n : ℝ) + 1
  let r : ℕ → ℝ := fun n => (n : ℝ) + 1
  have hr : ∀ n, 0 < r n := fun n => by dsimp [r]; positivity
  have hsub : ∀ n, circleDisk (c n) (r n) ⊆ circleDisk (c (n + 1)) (r (n + 1)) := by
    intro n p hp
    simp only [circleDisk, Set.mem_ofPred_eq, c, r, Nat.cast_add, Nat.cast_one] at hp ⊢
    have hx : 0 ≤ p.1 := by
      by_contra hlt
      push Not at hlt
      have hpos : 0 < p.1 * (p.1 - 2 * ((n : ℝ) + 1)) :=
        mul_pos_of_neg_of_neg hlt (by linarith)
      nlinarith [sq_nonneg p.2]
    nlinarith
  have : WeaklyLocallyCompactSpace {p : ℝ × ℝ // p ∈ ⋃ n, circleDisk (c n) (r n)} :=
    h c r hr hsub
  have h0_mem : (0, 0) ∈ ⋃ n, circleDisk (c n) (r n) :=
    Set.mem_iUnion.mpr ⟨0, by simp [circleDisk, c, r]⟩
  let p0 : {p : ℝ × ℝ // p ∈ ⋃ n, circleDisk (c n) (r n)} := ⟨(0, 0), h0_mem⟩
  obtain ⟨K, hKc, hKnhds⟩ := exists_compact_mem_nhds p0
  obtain ⟨t, ht_sub, ht_open, hp0t⟩ := mem_nhds_iff.mp hKnhds
  obtain ⟨V, hV_open, hVt⟩ := isOpen_induced_iff.mp ht_open
  have h0V : (0, 0) ∈ V := by
    have hp0V : p0 ∈ Subtype.val ⁻¹' V := hVt ▸ hp0t
    exact hp0V
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hV_open (0, 0) h0V
  let seq : ℕ → ℝ × ℝ := fun m => (δ / (2 * ((m : ℝ) + 2)), δ / 2)
  have hseq_ball : ∀ m : ℕ, seq m ∈ Metric.ball (0, 0) δ := fun m => by
    rw [Metric.mem_ball, Prod.dist_eq, dist_zero_right, dist_zero_right, Real.norm_eq_abs,
      Real.norm_eq_abs]
    have hm : (2 : ℝ) ≤ (m : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    have h1 : |δ / (2 * ((m : ℝ) + 2))| < δ := by
      rw [abs_of_pos (by positivity)]
      calc
        δ / (2 * ((m : ℝ) + 2)) ≤ δ / 4 := by gcongr; linarith
        _ < δ := by linarith
    have h2 : |δ / 2| < δ := by
      rw [abs_of_pos (by positivity)]
      linarith
    exact max_lt h1 h2
  have hseq_union : ∀ m : ℕ, seq m ∈ ⋃ n, circleDisk (c n) (r n) := fun m => by
    let x : ℝ := (seq m).1
    let y : ℝ := (seq m).2
    have hx : 0 < x := by dsimp [x, seq]; positivity
    let n : ℕ := Nat.ceil ((x ^ 2 + y ^ 2) / (2 * x))
    refine Set.mem_iUnion.mpr ⟨n, ?_⟩
    simp only [circleDisk, Set.mem_ofPred_eq, c, r]
    have hn : (x ^ 2 + y ^ 2) / (2 * x) ≤ (n : ℝ) + 1 :=
      (Nat.le_ceil _).trans (by linarith)
    have hmul : x ^ 2 + y ^ 2 ≤ 2 * ((n : ℝ) + 1) * x := by
      have h2x : 0 < 2 * x := by positivity
      calc
        x ^ 2 + y ^ 2 = ((x ^ 2 + y ^ 2) / (2 * x)) * (2 * x) := by field_simp [h2x.ne']
        _ ≤ ((n : ℝ) + 1) * (2 * x) := mul_le_mul_of_nonneg_right hn h2x.le
        _ = 2 * ((n : ℝ) + 1) * x := by ring
    change (x - ((n : ℝ) + 1)) ^ 2 + y ^ 2 ≤ ((n : ℝ) + 1) ^ 2
    linarith
  have hseq_K : ∀ m : ℕ, seq m ∈ Subtype.val '' K := fun m => by
    have hV : (⟨seq m, hseq_union m⟩ : {p : ℝ × ℝ // p ∈ ⋃ n, circleDisk (c n) (r n)}) ∈
        Subtype.val ⁻¹' V := hball (hseq_ball m)
    have hpt : (⟨seq m, hseq_union m⟩ : {p : ℝ × ℝ // p ∈ ⋃ n, circleDisk (c n) (r n)}) ∈ K :=
      ht_sub (hVt ▸ hV)
    exact ⟨⟨seq m, hseq_union m⟩, hpt, rfl⟩
  have hclosed : IsClosed (Subtype.val '' K) :=
    (hKc.image continuous_subtype_val).isClosed
  have htend : Filter.Tendsto seq Filter.atTop (nhds (0, δ / 2)) := by
    rw [Prod.tendsto_iff]
    refine ⟨?_, tendsto_const_nhds⟩
    have hden : Filter.Tendsto (fun m : ℕ => 2 * ((m : ℝ) + 2)) Filter.atTop Filter.atTop := by
      rw [Filter.tendsto_atTop_atTop]
      intro B
      refine ⟨Nat.ceil B, fun m hm => ?_⟩
      have hB : B ≤ (m : ℝ) := (Nat.le_ceil B).trans (Nat.cast_le.mpr hm)
      linarith
    exact tendsto_const_nhds.div_atTop hden
  have hlim : (0, δ / 2) ∈ Subtype.val '' K :=
    hclosed.mem_of_tendsto htend (Filter.Eventually.of_forall hseq_K)
  obtain ⟨⟨q, hq_mem⟩, _, hq_eq⟩ := hlim
  change q = (0, δ / 2) at hq_eq
  rw [hq_eq] at hq_mem
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hq_mem
  simp only [circleDisk, Set.mem_ofPred_eq, c, r] at hn
  nlinarith [sq_pos_of_pos (half_pos hδ)]
