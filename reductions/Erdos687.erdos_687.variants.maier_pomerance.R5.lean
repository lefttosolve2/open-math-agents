import FormalConjectures.ErdosProblems.«687»

-- Reduction Erdos687.erdos_687.variants.maier_pomerance.R5 of Erdős Problem 687 (Maier–Pomerance)
-- Credit: @DiscoCharlie
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# CRT Shift-Coprime & Pure-`ℕ` Log-Power Reduction of the Maier–Pomerance Conjecture (Erdős #687)

Reduces the Maier–Pomerance conjecture
(`∀ ε > 0, (Erdos687.Y x : ℝ) =O[atTop] (x : ℝ) * Real.log x ^ (2 + ε)`)
to pure-`ℕ` bounds on consecutive non-coprime runs modulo `primorial x`:

1. `H1`: **Exact CRT Shift-Coprime Equivalence** — for all `x y : ℕ`,
   `Green46.IsCoveredByResidues x y ↔ ∃ M < primorial x, ∀ m ∈ Finset.Icc 1 y, ¬ Nat.Coprime (M + m) (primorial x)`.
2. `H2`: **Pure-`ℕ` Maier–Pomerance Primorial-Run Core** — eliminates `Erdos687.Y`, `sSup`,
   `Green46.IsCoveredByResidues`, `Real.log`, `Real.rpow`, and `=O[atTop]`: for every `k ≥ 1`,
   eventually every non-coprime run of length `y` modulo `primorial x` satisfies
   `y ^ k ≤ C * x ^ k * (Nat.log 2 x + 1) ^ (2 * k + 1)`.
-/

namespace OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R5

open Filter Real

/-- Exact CRT shift-coprime equivalence between `Green46.IsCoveredByResidues x y` and consecutive
non-coprime runs modulo `primorial x`. -/
def H1 : Prop :=
  ∀ x y : ℕ, Green46.IsCoveredByResidues x y ↔
    ∃ M < primorial x, ∀ m ∈ Finset.Icc 1 y, ¬ Nat.Coprime (M + m) (primorial x)

/-- Pure-`ℕ` Maier–Pomerance primorial-run core: for every `k ≥ 1`, there exist `C, X : ℕ` such
that for all `x ≥ X`, every non-coprime run of length `y` modulo `primorial x` satisfies
`y ^ k ≤ C * x ^ k * (Nat.log 2 x + 1) ^ (2 * k + 1)`. -/
def H2 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ C X : ℕ, ∀ x ≥ X, ∀ y : ℕ,
    (∃ M < primorial x, ∀ m ∈ Finset.Icc 1 y, ¬ Nat.Coprime (M + m) (primorial x)) →
    y ^ k ≤ C * x ^ k * (Nat.log 2 x + 1) ^ (2 * k + 1)

theorem main : H1 → H2 → type_of% @Erdos687.erdos_687.variants.maier_pomerance := by
  intro h1 h2 ε hε
  obtain ⟨k, hk_gt⟩ := exists_nat_gt (1 / ε)
  have hk1 : 1 ≤ k := by
    by_contra hk0
    have hk_eq : k = 0 := by omega
    subst hk_eq
    have : (0 : ℝ) < 1 / ε := div_pos one_pos hε
    linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hinv_le : (1 : ℝ) / (k : ℝ) ≤ ε := by
    rw [div_le_iff₀ hk_pos]
    have h1' : 1 < (k : ℝ) * ε := (div_lt_iff₀ hε).mp hk_gt
    linarith [mul_comm (k : ℝ) ε]
  obtain ⟨C, X, hCX⟩ := h2 k hk1
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  let M : ℝ := 2 / Real.log 2
  have hM_pos : 0 < M := by dsimp [M]; positivity
  let Kconst : ℝ := ((max C 1 : ℕ) : ℝ) * M ^ (2 * k + 1)
  have hlog_tend : Tendsto (fun x : ℕ => Real.log (x : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlog_ev : ∀ᶠ x : ℕ in atTop, max 1 (Real.log 2) ≤ Real.log (x : ℝ) :=
    hlog_tend.eventually_ge_atTop _
  rw [Asymptotics.isBigO_iff]
  refine ⟨Kconst, ?_⟩
  filter_upwards [hlog_ev, eventually_ge_atTop (max X 2)] with x hxlog hxge
  have hxX : X ≤ x := (le_max_left _ _).trans hxge
  have hx2 : 2 ≤ x := (le_max_right _ _).trans hxge
  have h0_mem : 0 ∈ {y : ℕ | Green46.IsCoveredByResidues x y} :=
    ⟨fun _ => 0, fun m hm => by simp at hm⟩
  have hbdd : BddAbove {y : ℕ | Green46.IsCoveredByResidues x y} :=
    ⟨primorial x, fun y hy => (Erdos687.lt_primorial_of_isCoveredByResidues hy).le⟩
  have hY_mem : Erdos687.Y x ∈ {y : ℕ | Green46.IsCoveredByResidues x y} := by
    rw [Erdos687.Y]
    exact Nat.sSup_mem ⟨0, h0_mem⟩ hbdd
  have hY_nat : (Erdos687.Y x) ^ k ≤ C * x ^ k * (Nat.log 2 x + 1) ^ (2 * k + 1) :=
    hCX x hxX (Erdos687.Y x) ((h1 x (Erdos687.Y x)).mp hY_mem)
  have hnatlog_le : ((Nat.log 2 x + 1 : ℕ) : ℝ) ≤ M * Real.log (x : ℝ) := by
    have h1' : (Nat.log 2 x : ℝ) ≤ Real.log (x : ℝ) / Real.log 2 := by
      rw [le_div_iff₀ hlog2_pos, ← Real.log_pow]
      exact Real.log_le_log (by positivity)
        (by exact_mod_cast Nat.pow_log_le_self 2 (by omega : x ≠ 0))
    have h2' : (1 : ℝ) ≤ Real.log (x : ℝ) / Real.log 2 :=
      (le_div_iff₀ hlog2_pos).mpr (by simpa using (le_max_right 1 (Real.log 2)).trans hxlog)
    push_cast
    dsimp [M]
    calc (Nat.log 2 x : ℝ) + 1
        ≤ Real.log (x : ℝ) / Real.log 2 + Real.log (x : ℝ) / Real.log 2 := add_le_add h1' h2'
      _ = 2 / Real.log 2 * Real.log (x : ℝ) := by ring
  have hlogx_ge1 : (1 : ℝ) ≤ Real.log (x : ℝ) := (le_max_left 1 (Real.log 2)).trans hxlog
  have hlogx_nonneg : 0 ≤ Real.log (x : ℝ) := by linarith
  have hKconst_ge1 : (1 : ℝ) ≤ Kconst := by
    have hC1 : (1 : ℝ) ≤ ((max C 1 : ℕ) : ℝ) := by exact_mod_cast le_max_right C 1
    have hM1 : (1 : ℝ) ≤ M := by
      dsimp [M]
      rw [le_div_iff₀ hlog2_pos]
      have := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num)
      linarith
    have hMpow : (1 : ℝ) ≤ M ^ (2 * k + 1) := one_le_pow₀ hM1
    dsimp [Kconst]
    nlinarith
  have hpow_le : ((Erdos687.Y x : ℝ)) ^ k ≤
      (Kconst * ((x : ℝ) * Real.log (x : ℝ) ^ (2 + 1 / (k : ℝ)))) ^ k := by
    have hcast : ((Erdos687.Y x : ℝ)) ^ k ≤
        (C : ℝ) * (x : ℝ) ^ k * ((Nat.log 2 x + 1 : ℕ) : ℝ) ^ (2 * k + 1) := by
      exact_mod_cast hY_nat
    have hC_le : (C : ℝ) ≤ ((max C 1 : ℕ) : ℝ) := by exact_mod_cast le_max_left C 1
    have hK_le_pow : Kconst ≤ Kconst ^ k := le_self_pow₀ hKconst_ge1 (by omega)
    have hlog_rpow : (Real.log (x : ℝ) ^ (2 + 1 / (k : ℝ))) ^ k =
        Real.log (x : ℝ) ^ (2 * k + 1) := by
      rw [← Real.rpow_natCast (Real.log (x : ℝ) ^ _) k, ← Real.rpow_mul hlogx_nonneg]
      have hexp : (2 + 1 / (k : ℝ)) * (k : ℝ) = ((2 * k + 1 : ℕ) : ℝ) := by
        push_cast; field_simp [hk_pos.ne']
      rw [hexp, Real.rpow_natCast]
    calc ((Erdos687.Y x : ℝ)) ^ k
        ≤ (C : ℝ) * (x : ℝ) ^ k * ((Nat.log 2 x + 1 : ℕ) : ℝ) ^ (2 * k + 1) := hcast
      _ ≤ ((max C 1 : ℕ) : ℝ) * (x : ℝ) ^ k * (M * Real.log (x : ℝ)) ^ (2 * k + 1) := by
          gcongr
      _ = Kconst * (x : ℝ) ^ k * Real.log (x : ℝ) ^ (2 * k + 1) := by
          dsimp [Kconst]; rw [mul_pow]; ring
      _ ≤ Kconst ^ k * (x : ℝ) ^ k * Real.log (x : ℝ) ^ (2 * k + 1) := by
          gcongr
      _ = (Kconst * ((x : ℝ) * Real.log (x : ℝ) ^ (2 + 1 / (k : ℝ)))) ^ k := by
          rw [mul_pow (a := Kconst), mul_pow (a := (x : ℝ)), hlog_rpow]
          ring
  have hY_le_inv : (Erdos687.Y x : ℝ) ≤
      Kconst * ((x : ℝ) * Real.log (x : ℝ) ^ (2 + 1 / (k : ℝ))) :=
    le_of_pow_le_pow_left₀ (by omega : k ≠ 0) (by positivity) hpow_le
  have hY_le : (Erdos687.Y x : ℝ) ≤ Kconst * ((x : ℝ) * Real.log (x : ℝ) ^ (2 + ε)) := by
    calc (Erdos687.Y x : ℝ)
        ≤ Kconst * ((x : ℝ) * Real.log (x : ℝ) ^ (2 + 1 / (k : ℝ))) := hY_le_inv
      _ ≤ Kconst * ((x : ℝ) * Real.log (x : ℝ) ^ (2 + ε)) := by
          gcongr
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  exact hY_le

end OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R5
