import OMAReductions.R_Erdos911_erdos_911_R1

-- Credit: @Oceanswave
/-! Step-function synthesis and average-degree reduction (`Erdos911.erdos_911.R1.H1`). -/

open Filter SimpleGraph
open scoped Classical

private def sched911 (Craw : ℕ → ℕ) : ℕ → ℕ
  | 0 => max 1 (Craw 0)
  | m + 1 => max (sched911 Craw m + 1) (Craw (m + 1))

theorem OMA.solution : OMA.R_Erdos911_erdos_911_R1.H1 := by
  intro h2
  let Craw : ℕ → ℕ := fun M => (h2 M).choose
  have hCraw : ∀ M : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 0 < n →
      Craw M * n ≤ G.edgeSet.ncard →
      M * (G.edgeSet.ncard) ^ 2 < n * SimpleGraph.sizeRamsey G G :=
    fun M => (h2 M).choose_spec
  let T : ℕ → ℕ := sched911 Craw
  have hT_ge : ∀ m : ℕ, m ≤ T m := by
    intro m
    induction m with
    | zero => exact Nat.zero_le _
    | succ m ih =>
      have : T m + 1 ≤ T (m + 1) := le_max_left (sched911 Craw m + 1) (Craw (m + 1))
      omega
  have hT_ge_Craw : ∀ m : ℕ, Craw m ≤ T m := by
    intro m
    cases m with
    | zero => exact le_max_right 1 (Craw 0)
    | succ m => exact le_max_right (sched911 Craw m + 1) (Craw (m + 1))
  have hT_pos : ∀ m : ℕ, 1 ≤ T m := by
    intro m
    induction m with
    | zero => exact le_max_left 1 (Craw 0)
    | succ m ih =>
      have : T m + 1 ≤ T (m + 1) := le_max_left (sched911 Craw m + 1) (Craw (m + 1))
      omega
  let idx : ℝ → ℕ := fun x => Nat.findGreatest (fun m => T m ≤ ⌊x⌋₊) ⌊x⌋₊
  let f : ℝ → ℝ := fun x => (idx x : ℝ) * x
  refine ⟨f, ?_, (T 1 : ℝ), ?_⟩
  · rw [Filter.tendsto_atTop_atTop]
    intro A
    let M : ℕ := ⌈max A 0⌉₊ + 1
    refine ⟨(T M : ℝ), fun x hx => ?_⟩
    have hxpos : 0 < x := lt_of_lt_of_le (by exact_mod_cast hT_pos M) hx
    have hfloor_ge : T M ≤ ⌊x⌋₊ := Nat.le_floor hx
    have hM_le_idx : M ≤ idx x :=
      Nat.le_findGreatest ((hT_ge M).trans hfloor_ge) hfloor_ge
    have hdiv : f x / x = (idx x : ℝ) := by
      dsimp only [f]
      field_simp [hxpos.ne']
    rw [hdiv]
    have hA_le : A ≤ (M : ℝ) :=
      le_trans (le_max_left A 0) (le_trans (Nat.le_ceil _) (by exact_mod_cast (show ⌈max A 0⌉₊ ≤ M by omega)))
    exact hA_le.trans (by exact_mod_cast hM_le_idx)
  · intro C hC n G hn hedge
    have hCpos : 0 < C := lt_of_lt_of_le (by exact_mod_cast hT_pos 1) hC
    have hfloor_ge1 : T 1 ≤ ⌊C⌋₊ := Nat.le_floor hC
    have h1_le_floor : 1 ≤ ⌊C⌋₊ := (hT_ge 1).trans hfloor_ge1
    have h1_le_idx : 1 ≤ idx C :=
      Nat.le_findGreatest h1_le_floor hfloor_ge1
    have hTidx_le : T (idx C) ≤ ⌊C⌋₊ :=
      Nat.findGreatest_spec (P := fun m => T m ≤ ⌊C⌋₊) (n := ⌊C⌋₊) (m := 1) h1_le_floor hfloor_ge1
    have hTidx_le_C : (T (idx C) : ℝ) ≤ C :=
      le_trans (by exact_mod_cast hTidx_le) (Nat.floor_le hCpos.le)
    have hCraw_le : Craw (idx C) * n ≤ G.edgeSet.ncard := by
      have h1 : (Craw (idx C) : ℝ) ≤ (T (idx C) : ℝ) := by exact_mod_cast hT_ge_Craw (idx C)
      have h2' : ((Craw (idx C) * n : ℕ) : ℝ) ≤ (G.edgeSet.ncard : ℝ) := by
        push_cast
        have hnR : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        have : (Craw (idx C) : ℝ) * (n : ℝ) ≤ C * (n : ℝ) :=
          mul_le_mul_of_nonneg_right (h1.trans hTidx_le_C) hnR
        exact this.trans hedge
      exact_mod_cast h2'
    have hstrict : idx C * (G.edgeSet.ncard) ^ 2 < n * SimpleGraph.sizeRamsey G G :=
      hCraw (idx C) n G hn hCraw_le
    have hstrictR : ((idx C : ℝ) * (G.edgeSet.ncard : ℝ) ^ 2) <
        (n : ℝ) * (SimpleGraph.sizeRamsey G G : ℝ) := by
      exact_mod_cast hstrict
    have hn_posR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hmul : (n : ℝ) * (f C * (G.edgeSet.ncard : ℝ)) ≤
        (idx C : ℝ) * (G.edgeSet.ncard : ℝ) ^ 2 := by
      have he_nonneg : (0 : ℝ) ≤ (G.edgeSet.ncard : ℝ) := Nat.cast_nonneg _
      have hidx_nonneg : (0 : ℝ) ≤ (idx C : ℝ) := Nat.cast_nonneg _
      have h1 : (C * (n : ℝ)) * ((idx C : ℝ) * (G.edgeSet.ncard : ℝ)) ≤
          (G.edgeSet.ncard : ℝ) * ((idx C : ℝ) * (G.edgeSet.ncard : ℝ)) :=
        mul_le_mul_of_nonneg_right hedge (mul_nonneg hidx_nonneg he_nonneg)
      dsimp only [f]
      linarith
    have hlt_mul : (n : ℝ) * (f C * (G.edgeSet.ncard : ℝ)) <
        (n : ℝ) * (SimpleGraph.sizeRamsey G G : ℝ) :=
      lt_of_le_of_lt hmul hstrictR
    exact lt_of_mul_lt_mul_left hlt_mul hn_posR.le
