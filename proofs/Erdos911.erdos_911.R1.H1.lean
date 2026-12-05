import OMAReductions.R_Erdos911_erdos_911_R1

-- Step Erdos911.erdos_911.R1.H1: hypothesis H1 of reduction Erdos911.erdos_911.R1
-- Credit: @xor2k

open Filter SimpleGraph
open scoped Classical

private def makeT (C₀ : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | M + 1 => max (makeT C₀ M + 1) (C₀ (M + 1))

private lemma makeT_strictMono (C₀ : ℕ → ℕ) : StrictMono (makeT C₀) :=
  strictMono_nat_of_lt_succ fun M =>
    lt_of_lt_of_le (Nat.lt_succ_self (makeT C₀ M)) (le_max_left _ _)

private lemma makeT_ge (C₀ : ℕ → ℕ) : ∀ M : ℕ, M + 1 ≤ makeT C₀ M
  | 0 => le_rfl
  | M + 1 => by
    have ih := makeT_ge C₀ M
    have hlt : makeT C₀ M < makeT C₀ (M + 1) := makeT_strictMono C₀ (by omega)
    omega

private lemma le_makeT (C₀ : ℕ → ℕ) (M : ℕ) (hM : 1 ≤ M) : C₀ M ≤ makeT C₀ M := by
  cases M with
  | zero => omega
  | succ m => exact le_max_right _ _

theorem OMA.solution : OMA.R_Erdos911_erdos_911_R1.H1 := by
  intro h
  choose C₀ hC₀ using h
  let idx : ℝ → ℕ := fun x => sSup {M : ℕ | (Nat.cast (makeT C₀ M) : ℝ) ≤ x}
  have hbdd : ∀ x : ℝ, BddAbove {M : ℕ | (Nat.cast (makeT C₀ M) : ℝ) ≤ x} := by
    intro x
    refine ⟨⌈max x 0⌉₊, fun M hM => ?_⟩
    have hMle : (M : ℝ) ≤ (Nat.cast (makeT C₀ M) : ℝ) := by
      exact_mod_cast (show M ≤ makeT C₀ M by have := makeT_ge C₀ M; omega)
    have hMx : (M : ℝ) ≤ max x 0 := (hMle.trans hM).trans (le_max_left x 0)
    exact_mod_cast hMx.trans (Nat.le_ceil (max x 0))
  have hidx_mem : ∀ x : ℝ, (1 : ℝ) ≤ x → (Nat.cast (makeT C₀ (idx x)) : ℝ) ≤ x := by
    intro x hx
    have hne : {M : ℕ | (Nat.cast (makeT C₀ M) : ℝ) ≤ x}.Nonempty :=
      ⟨0, by simpa [makeT] using hx⟩
    exact Nat.sSup_mem hne (hbdd x)
  have hle_idx : ∀ (x : ℝ) (M : ℕ), (Nat.cast (makeT C₀ M) : ℝ) ≤ x → M ≤ idx x := fun x M hM =>
    le_csSup (hbdd x) hM
  let f : ℝ → ℝ := fun x => (idx x : ℝ) * x
  refine ⟨f, ?_, (Nat.cast (makeT C₀ 1) : ℝ), ?_⟩
  · rw [tendsto_atTop_atTop]
    intro b
    let M : ℕ := ⌈max b 0⌉₊
    refine ⟨(Nat.cast (makeT C₀ M) : ℝ), fun x hx => ?_⟩
    have hx_pos : 0 < x := by
      have h1 : (1 : ℝ) ≤ (Nat.cast (makeT C₀ M) : ℝ) := by
        exact_mod_cast (show 1 ≤ makeT C₀ M by have := makeT_ge C₀ M; omega)
      linarith
    have hM_le : M ≤ idx x := hle_idx x M hx
    have hfx : f x / x = (idx x : ℝ) := by
      dsimp only [f]
      field_simp
    rw [hfx]
    have hb_le : b ≤ (M : ℝ) := (le_max_left b 0).trans (Nat.le_ceil (max b 0))
    exact hb_le.trans (by exact_mod_cast hM_le)
  · intro C hC n G hn hCn
    have hT1_ge : (1 : ℝ) ≤ (Nat.cast (makeT C₀ 1) : ℝ) := by
      exact_mod_cast (show 1 ≤ makeT C₀ 1 by have := makeT_ge C₀ 1; omega)
    have hC1 : (1 : ℝ) ≤ C := hT1_ge.trans hC
    set M := idx C with hM_def
    have hM1 : 1 ≤ M := hle_idx C 1 hC
    have hTM_le : (Nat.cast (makeT C₀ M) : ℝ) ≤ C := hidx_mem C hC1
    have hC0M_le : (C₀ M : ℝ) ≤ C :=
      (by exact_mod_cast le_makeT C₀ M hM1 : (C₀ M : ℝ) ≤ (Nat.cast (makeT C₀ M) : ℝ)).trans hTM_le
    have hC0n_le : C₀ M * n ≤ G.edgeSet.ncard := by
      have hR : ((C₀ M * n : ℕ) : ℝ) ≤ (G.edgeSet.ncard : ℝ) := by
        push_cast
        exact (mul_le_mul_of_nonneg_right hC0M_le (Nat.cast_nonneg n)).trans hCn
      exact_mod_cast hR
    have hram := hC₀ M n G hn hC0n_le
    have hramR : (M : ℝ) * (G.edgeSet.ncard : ℝ) ^ 2 < (n : ℝ) * (SimpleGraph.sizeRamsey G G : ℝ) := by
      exact_mod_cast hram
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have he_nonneg : (0 : ℝ) ≤ (G.edgeSet.ncard : ℝ) := Nat.cast_nonneg _
    have hM_nonneg : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg _
    dsimp only [f]
    nlinarith
