import OMAStatements.S_mo_349626

namespace OMA.P_mo_349626

open OMA.S_mo_349626 Filter Topology

private noncomputable def rad (n : ℕ) : ℝ := 1 - 1 / ((n : ℝ) + 2)

private lemma rad_pos (n : ℕ) : 0 < rad n := by
  unfold rad
  have h : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hdiv : 1 / ((n : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h
  linarith

private lemma rad_lt_one (n : ℕ) : rad n < 1 := by
  unfold rad
  have h : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
  linarith

private lemma rad_mono (n : ℕ) : rad n ≤ rad (n + 1) := by
  unfold rad
  have h1 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have h2 : (n : ℝ) + 2 ≤ ((n + 1 : ℕ) : ℝ) + 2 := by push_cast; linarith
  have hdiv : 1 / (((n + 1 : ℕ) : ℝ) + 2) ≤ 1 / ((n : ℝ) + 2) :=
    one_div_le_one_div_of_le h1 h2
  linarith

private lemma mem_disk_iff (n : ℕ) (p : ℝ × ℝ) :
    p ∈ circleDisk (rad n) (rad n) ↔ p.1 ^ 2 + p.2 ^ 2 ≤ 2 * rad n * p.1 := by
  simp only [circleDisk, Set.mem_ofPred_eq]
  constructor <;> intro h <;> nlinarith

theorem disproof : ¬ (type_of% @OMA.S_mo_349626.main) := by
  intro hmain
  have hsub : ∀ n, circleDisk (rad n) (rad n) ⊆ circleDisk (rad (n + 1)) (rad (n + 1)) := by
    intro n p hp
    rw [mem_disk_iff] at hp ⊢
    have hr := rad_pos n
    have hp1 : 0 ≤ p.1 := by nlinarith [sq_nonneg p.1, sq_nonneg p.2]
    have hrm := rad_mono n
    nlinarith
  have hloc : WeaklyLocallyCompactSpace
      {p : ℝ × ℝ // p ∈ ⋃ n, circleDisk (rad n) (rad n)} :=
    hmain rad rad rad_pos hsub
  let U : Set (ℝ × ℝ) := ⋃ n, circleDisk (rad n) (rad n)
  have h0U : ((0 : ℝ), (0 : ℝ)) ∈ U := by
    refine Set.mem_iUnion.mpr ⟨0, ?_⟩
    rw [mem_disk_iff]
    norm_num
  have hU_lt : ∀ p ∈ U, p ≠ (0, 0) → p.1 ^ 2 + p.2 ^ 2 < 2 * p.1 := by
    intro p hp hne
    rcases Set.mem_iUnion.mp hp with ⟨n, hpn⟩
    rw [mem_disk_iff] at hpn
    have hr_pos := rad_pos n
    have hr_lt := rad_lt_one n
    have hpos_sq : 0 < p.1 ^ 2 + p.2 ^ 2 := by
      by_contra hle
      push Not at hle
      have h1 : p.1 = 0 := by nlinarith [sq_nonneg p.1, sq_nonneg p.2]
      have h2 : p.2 = 0 := by nlinarith [sq_nonneg p.1, sq_nonneg p.2]
      exact hne (Prod.ext h1 h2)
    have hp1 : 0 < p.1 := by nlinarith
    nlinarith
  obtain ⟨K, hKcomp, hKnhds⟩ := @exists_compact_mem_nhds _ _ hloc ⟨(0, 0), h0U⟩
  rw [Metric.mem_nhds_iff] at hKnhds
  obtain ⟨ε, hε, hball⟩ := hKnhds
  let x₁ : ℝ := min (ε / 4) (min (ε ^ 2 / 16) (1 / 4))
  have hx₁_pos : 0 < x₁ := by
    refine lt_min (by linarith) (lt_min (by positivity) (by norm_num))
  have hx₁_eps : x₁ ≤ ε / 4 := min_le_left _ _
  have hx₁_sq : x₁ ≤ ε ^ 2 / 16 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hx₁_qtr : x₁ ≤ 1 / 4 := le_trans (min_le_right _ _) (min_le_right _ _)
  let y₁ : ℝ := Real.sqrt (2 * x₁ - x₁ ^ 2)
  have hy₁_sq : y₁ ^ 2 = 2 * x₁ - x₁ ^ 2 := Real.sq_sqrt (by nlinarith)
  have hy₁_nonneg : 0 ≤ y₁ := Real.sqrt_nonneg _
  have hy₁_lt : y₁ < ε / 2 := by
    have hsq : y₁ ^ 2 < (ε / 2) ^ 2 := by nlinarith
    nlinarith [sq_nonneg (ε / 2 - y₁)]
  let q : ℝ × ℝ := (x₁, y₁)
  have hq_notU : q ∉ U := by
    intro hqU
    have hne : q ≠ (0, 0) := fun h => by
      have : x₁ = 0 := congrArg Prod.fst h
      linarith
    have hlt := hU_lt q hqU hne
    change x₁ ^ 2 + y₁ ^ 2 < 2 * x₁ at hlt
    linarith
  let δ : ℝ := min (ε / 4) (1 / 4)
  have hδ_pos : 0 < δ := lt_min (by linarith) (by norm_num)
  let seq : ℕ → ℝ × ℝ := fun m => (x₁ + δ / ((m : ℝ) + 2), y₁)
  have hseq_mem : ∀ m : ℕ, seq m ∈ Subtype.val '' K := by
    intro m
    let t : ℝ := δ / ((m : ℝ) + 2)
    have ht_pos : 0 < t := by positivity
    have ht_lt : t < δ := by
      have h2 : (1 : ℝ) < (m : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) m]
      exact div_lt_self hδ_pos h2
    have ht_eps : t < ε / 4 := lt_of_lt_of_le ht_lt (min_le_left _ _)
    have ht_qtr : t < 1 / 4 := lt_of_lt_of_le ht_lt (min_le_right _ _)
    have hgap : 0 < 2 * (x₁ + t) - ((x₁ + t) ^ 2 + y₁ ^ 2) := by
      have : 2 * (x₁ + t) - ((x₁ + t) ^ 2 + y₁ ^ 2) = t * (2 - 2 * x₁ - t) := by linarith
      rw [this]
      have : 0 < 2 - 2 * x₁ - t := by linarith
      positivity
    obtain ⟨n, hn⟩ := exists_nat_gt (2 * (x₁ + t) / (2 * (x₁ + t) - ((x₁ + t) ^ 2 + y₁ ^ 2)))
    have hmemU : seq m ∈ U := by
      refine Set.mem_iUnion.mpr ⟨n, ?_⟩
      rw [mem_disk_iff]
      change (x₁ + t) ^ 2 + y₁ ^ 2 ≤ 2 * rad n * (x₁ + t)
      unfold rad
      have hn_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have hn_gt : 2 * (x₁ + t) / (2 * (x₁ + t) - ((x₁ + t) ^ 2 + y₁ ^ 2)) < (n : ℝ) + 2 := by
        linarith
      have hmul : 2 * (x₁ + t) < ((n : ℝ) + 2) * (2 * (x₁ + t) - ((x₁ + t) ^ 2 + y₁ ^ 2)) :=
        (div_lt_iff₀ hgap).mp hn_gt
      have hdiv : 2 * (x₁ + t) / ((n : ℝ) + 2) < 2 * (x₁ + t) - ((x₁ + t) ^ 2 + y₁ ^ 2) :=
        (div_lt_iff₀ hn_pos).mpr (by linarith)
      have heq : 2 * (1 - 1 / ((n : ℝ) + 2)) * (x₁ + t) =
          2 * (x₁ + t) - 2 * (x₁ + t) / ((n : ℝ) + 2) := by ring
      linarith
    have hdist : dist (⟨seq m, hmemU⟩ : {p : ℝ × ℝ // p ∈ U}) ⟨(0, 0), h0U⟩ < ε := by
      change dist (seq m) (0, 0) < ε
      rw [Prod.dist_eq, max_lt_iff]
      constructor
      · simp only [seq, Real.dist_eq, sub_zero]
        rw [abs_of_pos (by linarith)]
        linarith
      · simp only [seq, Real.dist_eq, sub_zero]
        rw [abs_of_nonneg hy₁_nonneg]
        linarith
    exact ⟨⟨seq m, hmemU⟩, hball hdist, rfl⟩
  have hclosed : IsClosed (Subtype.val '' K) :=
    (hKcomp.image continuous_subtype_val).isClosed
  have htend : Tendsto seq atTop (𝓝 q) := by
    have h1 : Tendsto (fun m : ℕ => x₁ + δ / ((m : ℝ) + 2)) atTop (𝓝 (x₁ + 0)) := by
      refine tendsto_const_nhds.add ?_
      have hnat : Tendsto (fun m : ℕ => (m : ℝ) + 2) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      exact tendsto_const_nhds.div_atTop hnat
    rw [add_zero] at h1
    exact h1.prodMk_nhds tendsto_const_nhds
  have hq_in : q ∈ Subtype.val '' K :=
    hclosed.mem_of_tendsto htend (Eventually.of_forall hseq_mem)
  rcases hq_in with ⟨⟨p, hpU⟩, _, hpq⟩
  subst hpq
  exact hq_notU hpU

end OMA.P_mo_349626

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_349626.main) :=
  OMA.P_mo_349626.disproof
