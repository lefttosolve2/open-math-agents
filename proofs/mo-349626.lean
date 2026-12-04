import OMAStatements.S_mo_349626
import Mathlib


open OMA.S_mo_349626 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_349626.main) := by
  intro H
  set c : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 2) with hc
  set r : ℕ → ℝ := fun n => 1 - c n with hr
  have hc0 : ∀ n, 0 < c n := fun n => by simp only [hc]; positivity
  have hc1 : ∀ n, c n ≤ 1 / 2 := fun n => by
    simp only [hc]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hmono : ∀ n, c (n + 1) < c n := fun n => by
    simp only [hc]; apply one_div_lt_one_div_of_lt (by positivity); push_cast; linarith
  have hrpos : ∀ n, 0 < r n := fun n => by simp only [hr]; linarith [hc1 n]
  have hnest : ∀ n, circleDisk (c n) (r n) ⊆ circleDisk (c (n + 1)) (r (n + 1)) := by
    intro n x hx
    simp only [circleDisk, Set.mem_setOf_eq, hr] at hx ⊢
    have hx1 : x.1 ≤ 1 := by
      have h1 : (x.1 - c n) ^ 2 ≤ (1 - c n) ^ 2 := by nlinarith [sq_nonneg x.2]
      have h2 : 0 ≤ 1 - c n := by linarith [hc1 n]
      linarith [(abs_le_of_sq_le_sq' h1 h2).2]
    have hab := hmono n
    nlinarith [hab, hx1]
  have W := H c r hrpos hnest
  set S := ⋃ n, circleDisk (c n) (r n) with hS
  have memS : ∀ z : ℝ × ℝ, z ∈ S ↔ ∃ n, (z.1 - c n) ^ 2 + z.2 ^ 2 ≤ (1 - c n) ^ 2 := by
    intro z; simp [hS, circleDisk, hr]
  have hp : ((1 : ℝ), (0 : ℝ)) ∈ S := (memS _).mpr ⟨0, by simp⟩
  -- interior points
  have hin : ∀ z : ℝ × ℝ, z.1 ^ 2 + z.2 ^ 2 < 1 → z ∈ S := by
    intro z hz
    obtain ⟨n, hn⟩ := exists_nat_gt (4 / (1 - (z.1 ^ 2 + z.2 ^ 2)))
    refine (memS z).mpr ⟨n, ?_⟩
    have hcn : c n * 4 < 1 - (z.1 ^ 2 + z.2 ^ 2) := by
      simp only [hc]
      have hpos : 0 < 1 - (z.1 ^ 2 + z.2 ^ 2) := by linarith
      rw [div_lt_iff₀ hpos] at hn
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith
    have hz1 : z.1 ≤ 1 := by nlinarith [sq_nonneg z.2, sq_nonneg (z.1 - 1)]
    have hz1' : -1 ≤ z.1 := by nlinarith [sq_nonneg z.2, sq_nonneg (z.1 + 1)]
    nlinarith [hc0 n]
  -- boundary points off p are not in S
  have hout : ∀ z : ℝ × ℝ, z.1 ^ 2 + z.2 ^ 2 = 1 → z.1 < 1 → z ∉ S := by
    intro z hz hz1 hzS
    obtain ⟨n, hn⟩ := (memS z).mp hzS
    nlinarith [hc0 n]
  obtain ⟨K, hK, hKn⟩ := W.exists_compact_mem_nhds (⟨(1, 0), hp⟩ : S)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hKn
  have hKc : IsClosed (Subtype.val '' K) := (hK.image continuous_subtype_val).isClosed
  set s : ℝ := min (δ / 2) (1 / 2) with hsdef
  have hs0 : 0 < s := by positivity
  have hs1 : s ≤ 1 / 2 := min_le_right _ _
  have hsδ : s ≤ δ / 2 := min_le_left _ _
  set x0 : ℝ := Real.sqrt (1 - s ^ 2) with hx0
  have hx0sq : x0 ^ 2 = 1 - s ^ 2 := Real.sq_sqrt (by nlinarith)
  have hx0n : 0 ≤ x0 := Real.sqrt_nonneg _
  have hx0lt : x0 < 1 := by nlinarith
  have hx0ge : 1 - s ^ 2 ≤ x0 := by
    rw [hx0]; apply Real.le_sqrt_of_sq_le; nlinarith
  have hq : ((x0, s) : ℝ × ℝ) ∈ Subtype.val '' K := by
    rw [← hKc.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    set m : ℝ := min (min ε (δ / 4)) (1 / 2) with hmdef
    have hm0 : 0 < m := by positivity
    have hmε : m ≤ ε := (min_le_left _ _).trans (min_le_left _ _)
    have hmδ : m ≤ δ / 4 := (min_le_left _ _).trans (min_le_right _ _)
    have hmh : m ≤ 1 / 2 := min_le_right _ _
    set t : ℝ := 1 - m / 2 with ht
    have ht1 : t < 1 := by linarith
    have ht0 : 3 / 4 ≤ t := by linarith
    have hnorm : (t * x0) ^ 2 + (t * s) ^ 2 = t ^ 2 := by
      rw [mul_pow, mul_pow, ← mul_add, hx0sq]; ring
    have hzS : ((t * x0, t * s) : ℝ × ℝ) ∈ S := hin _ (by simp only; rw [hnorm]; nlinarith)
    have hzK : (⟨(t * x0, t * s), hzS⟩ : S) ∈ K := by
      apply hball
      rw [Metric.mem_ball, Subtype.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      simp only
      apply max_lt
      · rw [abs_lt]; constructor
        · nlinarith
        · nlinarith
      · rw [sub_zero, abs_of_pos (by positivity)]; nlinarith
    refine ⟨(t * x0, t * s), ⟨_, hzK, rfl⟩, ?_⟩
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    simp only
    apply max_lt
    · rw [abs_lt]; constructor <;> nlinarith
    · rw [abs_lt]; constructor <;> nlinarith
  obtain ⟨w, hwK, hw⟩ := hq
  have := w.2
  rw [hw] at this
  exact hout _ (by simp only; nlinarith) hx0lt this
