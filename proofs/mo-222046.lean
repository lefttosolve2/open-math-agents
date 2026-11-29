import OMAStatements.S_mo_222046

open Filter Topology

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_222046.main) := by
  intro hmain
  let m : ℕ → ℕ := fun n => Nat.sqrt n
  let r : ℕ → ℕ := fun n => n - m n * m n
  let a : ℕ → ℝ := fun n => (r n : ℝ) / (2 * (m n : ℝ) + 1)
  let b : ℕ → ℝ := fun n => ((r n : ℝ) + 1) / (2 * (m n : ℝ) + 1)
  let f : ℕ → ℝ → ℝ := fun n x => if a n ≤ Int.fract x ∧ Int.fract x < b n then 1 else 0
  have ha_mem : ∀ n : ℕ, a n ∈ Set.Icc (0 : ℝ) 1 := by
    intro n
    refine ⟨by dsimp only [a]; positivity, ?_⟩
    have h1 : m n * m n ≤ n := Nat.sqrt_le n
    have h2 : n < (m n + 1) * (m n + 1) := Nat.lt_succ_sqrt n
    have hr : r n ≤ 2 * m n + 1 := by
      dsimp only [r]
      have hsq : (m n + 1) * (m n + 1) = m n * m n + (2 * m n + 1) := by ring
      omega
    have hrr : (r n : ℝ) ≤ 2 * (m n : ℝ) + 1 := by exact_mod_cast hr
    exact div_le_one_of_le₀ hrr (by positivity)
  have hsub : ∀ φ : ℕ → ℕ, StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ D : Set ℝ, Dense D ∧
      ∀ x ∈ D, Tendsto (fun j => f (φ (ψ j)) x) atTop (𝓝 0) := by
    intro φ hφ
    obtain ⟨y₀, _, ψ, hψ, ha_lim⟩ := isCompact_Icc.tendsto_subseq (fun k => ha_mem (φ k))
    let D : Set ℝ := {x : ℝ | Int.fract x ≠ y₀}
    have hD : Dense D := by
      rw [Metric.dense_iff]
      intro x ε hε
      by_cases hx : Int.fract x = y₀
      · let δ : ℝ := min (ε / 2) (1 / 2)
        have hδ_pos : 0 < δ := lt_min (half_pos hε) (by norm_num)
        have hδ_lt1 : δ < 1 := (min_le_right _ _).trans_lt (by norm_num)
        have hδ_ltε : δ < ε := (min_le_left _ _).trans_lt (by linarith)
        refine ⟨x + δ, ?_, ?_⟩
        · rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ_pos]
          exact hδ_ltε
        · intro hfr
          have hdiff : δ = ((⌊x + δ⌋ - ⌊x⌋ : ℤ) : ℝ) := by
            have h1 : Int.fract (x + δ) = Int.fract x := hfr.trans hx.symm
            simp only [Int.fract] at h1
            push_cast
            linarith
          have h0 : (0 : ℤ) < ⌊x + δ⌋ - ⌊x⌋ := by
            rw [hdiff] at hδ_pos
            exact_mod_cast hδ_pos
          have h1 : ⌊x + δ⌋ - ⌊x⌋ < (1 : ℤ) := by
            rw [hdiff] at hδ_lt1
            exact_mod_cast hδ_lt1
          omega
      · exact ⟨x, Metric.mem_ball_self hε, hx⟩
    have hcomp_mono : StrictMono (fun j => φ (ψ j)) := hφ.comp hψ
    have hid_le : ∀ j : ℕ, j ≤ φ (ψ j) := by
      intro j
      induction j with
      | zero => exact Nat.zero_le _
      | succ k ih => exact Nat.succ_le_of_lt (ih.trans_lt (hcomp_mono (Nat.lt_succ_self k)))
    refine ⟨ψ, hψ, D, hD, fun x hx => ?_⟩
    let δ : ℝ := |Int.fract x - y₀|
    have hδ : 0 < δ := abs_pos.mpr (sub_ne_zero.mpr hx)
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp ha_lim (δ / 2) (half_pos hδ)
    obtain ⟨M, hM⟩ := exists_nat_gt (2 / δ)
    let N : ℕ := max N₁ (M * M)
    rw [Metric.tendsto_atTop]
    intro ε hε
    refine ⟨N, fun j hj => ?_⟩
    have hj1 : N₁ ≤ j := (le_max_left _ _).trans hj
    have hj2 : M * M ≤ φ (ψ j) := ((le_max_right _ _).trans hj).trans (hid_le j)
    have ha_close : |a (φ (ψ j)) - y₀| < δ / 2 := by
      simpa only [Function.comp_apply, Real.dist_eq] using hN₁ j hj1
    have hm_ge : M ≤ m (φ (ψ j)) := Nat.le_sqrt.mpr hj2
    have hlen : b (φ (ψ j)) - a (φ (ψ j)) < δ / 2 := by
      have hba : b (φ (ψ j)) - a (φ (ψ j)) = 1 / (2 * (m (φ (ψ j)) : ℝ) + 1) := by
        dsimp only [a, b]
        rw [← sub_div, add_sub_cancel_left]
      rw [hba, div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (m (φ (ψ j)) : ℝ) + 1)]
      have h2 : 2 < (M : ℝ) * δ := (div_lt_iff₀ hδ).mp hM
      have hmr : (M : ℝ) ≤ (m (φ (ψ j)) : ℝ) := by exact_mod_cast hm_ge
      nlinarith
    have hf0 : f (φ (ψ j)) x = 0 := by
      dsimp only [f]
      refine if_neg fun ⟨hle, hlt⟩ => ?_
      have habs : |Int.fract x - y₀| < δ := by
        rw [abs_lt]
        have ⟨hlo, hhi⟩ := abs_lt.mp ha_close
        exact ⟨by linarith, by linarith⟩
      exact lt_irrefl δ habs
    rw [hf0, dist_self]
    exact hε
  obtain ⟨D, hD, hconv⟩ := hmain f (fun _ => 0) hsub
  obtain ⟨x, hxD⟩ := hD.nonempty
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hconv x hxD) (1 / 2) (by norm_num)
  let M : ℕ := N + 1
  let k : ℕ := ⌊Int.fract x * (2 * (M : ℝ) + 1)⌋₊
  have hfr0 : 0 ≤ Int.fract x := Int.fract_nonneg x
  have hfr1 : Int.fract x < 1 := Int.fract_lt_one x
  have hk_lt : k < 2 * M + 1 := by
    have hmul : Int.fract x * (2 * (M : ℝ) + 1) < ((2 * M + 1 : ℕ) : ℝ) := by
      push_cast
      nlinarith
    exact (Nat.floor_lt (by positivity)).mpr hmul
  let n : ℕ := M * M + k
  have hnN : N ≤ n := by
    dsimp only [n, M]
    nlinarith
  have hmn : m n = M := by
    have hle : M ≤ m n := Nat.le_sqrt.mpr (Nat.le_add_right _ _)
    have hlt : m n < M + 1 := by
      rw [Nat.sqrt_lt]
      dsimp only [n]
      have hsq : (M + 1) * (M + 1) = M * M + (2 * M + 1) := by ring
      omega
    omega
  have hrn : r n = k := by
    dsimp only [r]
    rw [hmn]
    exact Nat.add_sub_cancel_left (M * M) k
  have hfn : f n x = 1 := by
    dsimp only [f]
    refine if_pos ⟨?_, ?_⟩
    · dsimp only [a]
      rw [hmn, hrn, div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (M : ℝ) + 1)]
      exact Nat.floor_le (by positivity)
    · dsimp only [b]
      rw [hmn, hrn, lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * (M : ℝ) + 1)]
      exact Nat.lt_floor_add_one _
  have hdist := hN n hnN
  rw [hfn, Real.dist_eq] at hdist
  norm_num at hdist
