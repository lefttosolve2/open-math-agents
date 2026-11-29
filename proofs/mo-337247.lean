import OMAStatements.S_mo_337247
import Mathlib

/-!
MO 337247. Take the Lipschitz regularizations from above,
`φ_k(x) = sup_y (f y - k * dist x y)`. Each is bounded by `‖f‖`, `k`-Lipschitz, at least `f x`
(take `y = x`) and decreasing in `k`. By continuity at `x`, for `k * δ ≥ 2 ‖f‖` every term is at
most `f x + ε/2`, so `φ_k(x) → f(x)`.
-/

open Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_337247.main := by
  intro X _ _ f
  have hb : ∀ y, |f y| ≤ ‖f‖ := fun y => by
    have := f.norm_coe_le_norm y
    rwa [Real.norm_eq_abs] at this
  set M := ‖f‖ with hM
  have hbdd : ∀ (k : ℕ) (x : X),
      BddAbove (Set.range fun y : X => f y - (k : ℝ) * dist x y) := by
    intro k x
    refine ⟨M, ?_⟩
    rintro _ ⟨y, rfl⟩
    have h1 := (abs_le.1 (hb y)).2
    have h2 : 0 ≤ (k : ℝ) * dist x y := mul_nonneg (Nat.cast_nonneg k) dist_nonneg
    show f y - (k : ℝ) * dist x y ≤ M
    linarith
  have hle : ∀ (k : ℕ) (x : X), (⨆ y : X, (f y - (k : ℝ) * dist x y)) ≤ M := by
    intro k x
    apply ciSup_le
    intro y
    have h1 := (abs_le.1 (hb y)).2
    have h2 : 0 ≤ (k : ℝ) * dist x y := mul_nonneg (Nat.cast_nonneg k) dist_nonneg
    show f y - (k : ℝ) * dist x y ≤ M
    linarith
  have hge : ∀ (k : ℕ) (x : X), f x ≤ ⨆ y : X, (f y - (k : ℝ) * dist x y) := by
    intro k x
    have h : f x - (k : ℝ) * dist x x ≤ ⨆ y : X, (f y - (k : ℝ) * dist x y) :=
      le_ciSup (hbdd k x) x
    simpa using h
  refine ⟨fun k x => ⨆ y : X, (f y - (k : ℝ) * dist x y),
    fun k => ⟨⟨M, fun x => ?_⟩, ⟨(k : NNReal), ?_⟩⟩, fun x => ⟨?_, ?_⟩⟩
  · show |⨆ y : X, (f y - (k : ℝ) * dist x y)| ≤ M
    rw [abs_le]
    have := (abs_le.1 (hb x)).1
    constructor
    · linarith [hge k x]
    · exact hle k x
  · apply LipschitzWith.of_le_add_mul
    intro x x'
    have hk : ((k : NNReal) : ℝ) = (k : ℝ) := NNReal.coe_natCast k
    rw [hk]
    show (⨆ y : X, (f y - (k : ℝ) * dist x y)) ≤
      (⨆ y : X, (f y - (k : ℝ) * dist x' y)) + (k : ℝ) * dist x x'
    apply ciSup_le
    intro y
    have hy : f y - (k : ℝ) * dist x' y ≤ ⨆ y : X, (f y - (k : ℝ) * dist x' y) :=
      le_ciSup (hbdd k x') y
    have htri := dist_triangle x' x y
    have hc : dist x' x = dist x x' := dist_comm x' x
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hmul : (k : ℝ) * dist x' y ≤ (k : ℝ) * (dist x x' + dist x y) := by
      apply mul_le_mul_of_nonneg_left _ hk0
      linarith
    show f y - (k : ℝ) * dist x y ≤
      (⨆ y : X, (f y - (k : ℝ) * dist x' y)) + (k : ℝ) * dist x x'
    nlinarith
  · intro k k' hkk'
    show (⨆ y : X, (f y - (k' : ℝ) * dist x y)) ≤ ⨆ y : X, (f y - (k : ℝ) * dist x y)
    apply ciSup_le
    intro y
    have hy : f y - (k : ℝ) * dist x y ≤ ⨆ y : X, (f y - (k : ℝ) * dist x y) :=
      le_ciSup (hbdd k x) y
    have h1 : (k : ℝ) ≤ k' := Nat.cast_le.mpr hkk'
    have h2 : (k : ℝ) * dist x y ≤ (k' : ℝ) * dist x y :=
      mul_le_mul_of_nonneg_right h1 dist_nonneg
    show f y - (k' : ℝ) * dist x y ≤ ⨆ y : X, (f y - (k : ℝ) * dist x y)
    linarith
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨δ, hδ, hδf⟩ := Metric.continuous_iff.1 f.continuous x (ε / 2) (by linarith)
    obtain ⟨N, hN⟩ := exists_nat_gt (2 * M / δ)
    refine ⟨N, fun k hk => ?_⟩
    have hkN : (N : ℝ) ≤ k := Nat.cast_le.mpr hk
    have hup : (⨆ y : X, (f y - (k : ℝ) * dist x y)) ≤ f x + ε / 2 := by
      apply ciSup_le
      intro y
      show f y - (k : ℝ) * dist x y ≤ f x + ε / 2
      by_cases hy : dist y x < δ
      · have h1 := hδf y hy
        rw [Real.dist_eq] at h1
        have h2 : 0 ≤ (k : ℝ) * dist x y := mul_nonneg (Nat.cast_nonneg k) dist_nonneg
        have h3 := (abs_lt.1 h1).2
        linarith
      · have hy' : δ ≤ dist y x := le_of_not_gt hy
        have hxy : δ ≤ dist x y := by rw [dist_comm]; exact hy'
        have hkδ : 2 * M ≤ (k : ℝ) * δ := by
          have h4 : 2 * M / δ < k := lt_of_lt_of_le hN hkN
          rw [div_lt_iff₀ hδ] at h4
          linarith
        have h5 : (k : ℝ) * δ ≤ (k : ℝ) * dist x y :=
          mul_le_mul_of_nonneg_left hxy (Nat.cast_nonneg k)
        have h1 := (abs_le.1 (hb y)).2
        have h2 := (abs_le.1 (hb x)).1
        linarith
    have hlow := hge k x
    show dist (⨆ y : X, (f y - (k : ℝ) * dist x y)) (f x) < ε
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
