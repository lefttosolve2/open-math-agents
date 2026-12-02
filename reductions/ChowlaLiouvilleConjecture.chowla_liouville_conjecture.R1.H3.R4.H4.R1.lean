import OMAReductions.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H3_R4

/-!
# Tao–Teräväinen `W`-Coprime Turán–Kubilius Split for the Cesàro Prime-Comparison Step

Decomposes `ChowlaLiouvilleConjecture.chowla_liouville_conjecture.R1.H3.R4.H4` (Tao–Teräväinen
2018, equation (11), comparison of single and double prime-weighted Cesàro Liouville averages)
along the exact two-stage structure of Tao–Teräväinen (2018):

* `H1`: the unconditional elementary logarithmic `W`-coprime Turán–Kubilius inequality for any
  1-bounded sequence `a : ℕ → ℝ` (`|a m| ≤ 1`), comparing the `W`-coprime logarithmic average
  on `(H₃, H₄]` to its `1 / q`-weighted average over primes `q ∈ (H₁, H₂]` of `q`-dilated
  `W`-coprime averages.
* `H2`: Gowers-uniformity replacement (Tao–Teräväinen Theorem 3.2) of prime-weighted averages
  over `p ∈ (H₃, H₄]` by `W`-coprime integer averages over `m ∈ (H₃, H₄]` for even `k ≥ 2`.

`main` handles `k = 0` directly (both averages are constant and cancel identically) and combines
`H1` and `H2` uniformly over the finite set `insert 1 P₁` via `finset_uniform` for `2 ≤ k`.
-/

namespace OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H3_R4_H4_R1

open OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H3_R4

private lemma coprime_of_prime_gt {p W : ℕ} (hp : p.Prime) (hW : 1 ≤ W) (hlt : W < p) :
    Nat.Coprime p W :=
  hp.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by omega) hd) (by omega)

private lemma abs_corr_le_one {k : ℕ} (g : Fin k → ℕ) (m N : ℕ) :
    |(∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.liouville n : ℝ) *
      ∏ i : Fin k, (ArithmeticFunction.liouville (n + m * g i) : ℝ)) / (N : ℝ)| ≤ 1 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have hNr : (0 : ℝ) < N := by exact_mod_cast hN
    rw [abs_div, Nat.abs_cast, div_le_one hNr]
    exact abs_sum_Icc_le _ (fun n => abs_term_le_one (fun i => m * g i) n) N

/-- Unconditional logarithmic `W`-coprime Turán–Kubilius comparison for any 1-bounded sequence. -/
def H1 : Prop :=
  ∀ W : ℕ, 1 ≤ W → ∀ ε : ℝ, 0 < ε → ∀ H₁ : ℕ, W ≤ H₁ →
    ∃ L₂ : ℕ, ∀ H₂ : ℕ, L₂ ≤ H₂ → ∀ H₃ : ℕ, 1 ≤ H₃ →
      ∃ L₄ : ℕ, ∀ H₄ : ℕ, L₄ ≤ H₄ →
        ∀ a : ℕ → ℝ, (∀ m, |a m| ≤ 1) →
          |(∑ m ∈ (Finset.Ioc H₃ H₄).filter (fun m => Nat.Coprime m W), a m / (m : ℝ)) /
              (∑ m ∈ (Finset.Ioc H₃ H₄).filter (fun m => Nat.Coprime m W), 1 / (m : ℝ)) -
            (∑ q ∈ (Finset.Ioc H₁ H₂).filter Nat.Prime,
              ((∑ m ∈ (Finset.Ioc H₃ H₄).filter (fun m => Nat.Coprime m W), a (q * m) / (m : ℝ)) /
                (∑ m ∈ (Finset.Ioc H₃ H₄).filter (fun m => Nat.Coprime m W), 1 / (m : ℝ))) / q) /
              (∑ q ∈ (Finset.Ioc H₁ H₂).filter Nat.Prime, 1 / (q : ℝ))| ≤ ε

/-- Gowers-uniformity replacement of prime averages by `W`-coprime logarithmic integer averages
for even `k ≥ 2` and any dilation `c ≥ 1` coprime to `W` (Tao–Teräväinen 2018, Theorem 3.2). -/
def H2 : Prop :=
  ∀ k : ℕ, 2 ≤ k → Even k → ∀ g : Fin k → ℕ, StrictMono g → (∀ i, 0 < g i) →
    ∀ ε : ℝ, 0 < ε → ∃ W : ℕ, 1 ≤ W ∧
      ∀ c : ℕ, 1 ≤ c → Nat.Coprime c W →
        ∃ L₃ : ℕ, ∀ H₃ : ℕ, L₃ ≤ H₃ → ∃ L₄ : ℕ, ∀ H₄ : ℕ, L₄ ≤ H₄ →
          ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
            |(∑ p ∈ (Finset.Ioc H₃ H₄).filter Nat.Prime,
                ((∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.liouville n : ℝ) *
                  ∏ i : Fin k, (ArithmeticFunction.liouville (n + c * p * g i) : ℝ)) / (N : ℝ)) / p) /
                (∑ p ∈ (Finset.Ioc H₃ H₄).filter Nat.Prime, 1 / (p : ℝ)) -
              (∑ m ∈ (Finset.Ioc H₃ H₄).filter (fun m => Nat.Coprime m W),
                ((∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.liouville n : ℝ) *
                  ∏ i : Fin k, (ArithmeticFunction.liouville (n + c * m * g i) : ℝ)) / (N : ℝ)) / m) /
                (∑ m ∈ (Finset.Ioc H₃ H₄).filter (fun m => Nat.Coprime m W), 1 / (m : ℝ))| ≤ ε

theorem main : H1 → H2 →
    OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H3_R4.H4 := by
  intro htk hrep k hke g hg hpos ε hε
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · refine ⟨1, fun H₁ hH₁ => ⟨2 * H₁, fun H₂ hH₂ => ⟨1, fun H₃ hH₃ =>
      ⟨2 * H₃, fun H₄ hH₄ => ⟨1, fun N _ => ?_⟩⟩⟩⟩⟩
    have hW₁ : (∑ q ∈ (Finset.Ioc H₁ H₂).filter Nat.Prime, 1 / (q : ℝ)) ≠ 0 :=
      (wsum_pos hH₁ hH₂).ne'
    have hW₂ : (∑ p ∈ (Finset.Ioc H₃ H₄).filter Nat.Prime, 1 / (p : ℝ)) ≠ 0 :=
      (wsum_pos hH₃ hH₄).ne'
    simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one]
    rw [wavg_const _ _ hW₂, wavg_const _ _ hW₁, sub_self, abs_zero]
    exact hε.le
  · have hk2 : 2 ≤ k := by
      obtain ⟨m, rfl⟩ := hke
      omega
    obtain ⟨W, hW, hWrep⟩ := hrep k hk2 hke g hg hpos (ε / 3) (by positivity)
    refine ⟨max W 1, fun H₁ hH₁ => ?_⟩
    have hH₁W : W ≤ H₁ := le_trans (le_max_left _ _) hH₁
    have hH₁1 : 1 ≤ H₁ := le_trans (le_max_right _ _) hH₁
    obtain ⟨L₂_tk, hL₂_tk⟩ := htk W hW (ε / 3) (by positivity) H₁ hH₁W
    refine ⟨max L₂_tk (2 * H₁), fun H₂ hH₂ => ?_⟩
    set P₁ := (Finset.Ioc H₁ H₂).filter Nat.Prime
    have hW₁_pos : 0 < ∑ q ∈ P₁, 1 / (q : ℝ) := wsum_pos hH₁1 (le_trans (le_max_right _ _) hH₂)
    have hq_ok : ∀ c ∈ insert 1 P₁, 1 ≤ c ∧ Nat.Coprime c W := by
      intro c hc
      rcases Finset.mem_insert.mp hc with rfl | hcP
      · exact ⟨le_rfl, Nat.coprime_one_left W⟩
      · have hcf := Finset.mem_filter.mp hcP
        have hlt : H₁ < c := (Finset.mem_Ioc.mp hcf.1).1
        exact ⟨hcf.2.one_lt.le, coprime_of_prime_gt hcf.2 hW (by omega)⟩
    obtain ⟨L₃, hL₃⟩ := finset_uniform (insert 1 P₁)
      (fun c H₃ => ∃ L₄ : ℕ, ∀ H₄ : ℕ, L₄ ≤ H₄ → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        |(∑ p ∈ (Finset.Ioc H₃ H₄).filter Nat.Prime,
            ((∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.liouville n : ℝ) *
              ∏ i : Fin k, (ArithmeticFunction.liouville (n + c * p * g i) : ℝ)) / (N : ℝ)) / p) /
            (∑ p ∈ (Finset.Ioc H₃ H₄).filter Nat.Prime, 1 / (p : ℝ)) -
          (∑ m ∈ (Finset.Ioc H₃ H₄).filter (fun m => Nat.Coprime m W),
            ((∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.liouville n : ℝ) *
              ∏ i : Fin k, (ArithmeticFunction.liouville (n + c * m * g i) : ℝ)) / (N : ℝ)) / m) /
            (∑ m ∈ (Finset.Ioc H₃ H₄).filter (fun m => Nat.Coprime m W), 1 / (m : ℝ))| ≤ ε / 3)
      (fun c hc => hWrep c (hq_ok c hc).1 (hq_ok c hc).2)
    refine ⟨max L₃ 1, fun H₃ hH₃ => ?_⟩
    have hH₃L : L₃ ≤ H₃ := le_trans (le_max_left _ _) hH₃
    have hH₃1 : 1 ≤ H₃ := le_trans (le_max_right _ _) hH₃
    obtain ⟨L₄_tk, hL₄_tk⟩ := hL₂_tk H₂ (le_trans (le_max_left _ _) hH₂) H₃ hH₃1
    obtain ⟨L₄_rep, hL₄_rep⟩ := finset_uniform (insert 1 P₁)
      (fun c H₄ => ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        |(∑ p ∈ (Finset.Ioc H₃ H₄).filter Nat.Prime,
            ((∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.liouville n : ℝ) *
              ∏ i : Fin k, (ArithmeticFunction.liouville (n + c * p * g i) : ℝ)) / (N : ℝ)) / p) /
            (∑ p ∈ (Finset.Ioc H₃ H₄).filter Nat.Prime, 1 / (p : ℝ)) -
          (∑ m ∈ (Finset.Ioc H₃ H₄).filter (fun m => Nat.Coprime m W),
            ((∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.liouville n : ℝ) *
              ∏ i : Fin k, (ArithmeticFunction.liouville (n + c * m * g i) : ℝ)) / (N : ℝ)) / m) /
            (∑ m ∈ (Finset.Ioc H₃ H₄).filter (fun m => Nat.Coprime m W), 1 / (m : ℝ))| ≤ ε / 3)
      (fun c hc => hL₃ c hc H₃ hH₃L)
    refine ⟨max L₄_tk L₄_rep, fun H₄ hH₄ => ?_⟩
    obtain ⟨N₀, hN₀⟩ := finset_uniform (insert 1 P₁)
      (fun c N =>
        |(∑ p ∈ (Finset.Ioc H₃ H₄).filter Nat.Prime,
            ((∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.liouville n : ℝ) *
              ∏ i : Fin k, (ArithmeticFunction.liouville (n + c * p * g i) : ℝ)) / (N : ℝ)) / p) /
            (∑ p ∈ (Finset.Ioc H₃ H₄).filter Nat.Prime, 1 / (p : ℝ)) -
          (∑ m ∈ (Finset.Ioc H₃ H₄).filter (fun m => Nat.Coprime m W),
            ((∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.liouville n : ℝ) *
              ∏ i : Fin k, (ArithmeticFunction.liouville (n + c * m * g i) : ℝ)) / (N : ℝ)) / m) /
            (∑ m ∈ (Finset.Ioc H₃ H₄).filter (fun m => Nat.Coprime m W), 1 / (m : ℝ))| ≤ ε / 3)
      (fun c hc => hL₄_rep c hc H₄ (le_trans (le_max_right _ _) hH₄))
    refine ⟨N₀, fun N hN => ?_⟩
    let a : ℕ → ℝ := fun m =>
      (∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.liouville n : ℝ) *
        ∏ i : Fin k, (ArithmeticFunction.liouville (n + m * g i) : ℝ)) / (N : ℝ)
    set P₂ := (Finset.Ioc H₃ H₄).filter Nat.Prime
    set M₂ := (Finset.Ioc H₃ H₄).filter (fun m => Nat.Coprime m W)
    set W₁ := ∑ q ∈ P₁, 1 / (q : ℝ)
    set W₂ := ∑ p ∈ P₂, 1 / (p : ℝ)
    set S := ∑ m ∈ M₂, 1 / (m : ℝ)
    have hb1 : |(∑ p ∈ P₂, a p / p) / W₂ - (∑ m ∈ M₂, a m / m) / S| ≤ ε / 3 := by
      have h := hN₀ 1 (Finset.mem_insert_self 1 P₁) N hN
      simpa only [a, one_mul] using h
    have hb2 : |(∑ m ∈ M₂, a m / m) / S -
        (∑ q ∈ P₁, ((∑ m ∈ M₂, a (q * m) / m) / S) / q) / W₁| ≤ ε / 3 :=
      hL₄_tk H₄ (le_trans (le_max_left _ _) hH₄) a (fun m => abs_corr_le_one g m N)
    have hb3 : |(∑ q ∈ P₁, ((∑ m ∈ M₂, a (q * m) / m) / S) / q) / W₁ -
        (∑ q ∈ P₁, ((∑ p ∈ P₂, a (q * p) / p) / W₂) / q) / W₁| ≤ ε / 3 := by
      have hdiff : (∑ q ∈ P₁, ((∑ m ∈ M₂, a (q * m) / m) / S) / q) / W₁ -
          (∑ q ∈ P₁, ((∑ p ∈ P₂, a (q * p) / p) / W₂) / q) / W₁ =
          (∑ q ∈ P₁, (((∑ m ∈ M₂, a (q * m) / m) / S) - ((∑ p ∈ P₂, a (q * p) / p) / W₂)) / q) / W₁ := by
        rw [← sub_div, ← Finset.sum_sub_distrib]
        congr 1
        refine Finset.sum_congr rfl fun q _ => (sub_div _ _ _).symm
      rw [hdiff]
      refine (abs_wavg_le P₁ _).trans (wavg_le P₁ _ (ε / 3) hW₁_pos fun q hq => ?_)
      rw [abs_sub_comm]
      exact hN₀ q (Finset.mem_insert_of_mem hq) N hN
    set X := (∑ p ∈ P₂, a p / p) / W₂
    set Y := (∑ m ∈ M₂, a m / m) / S
    set Z := (∑ q ∈ P₁, ((∑ m ∈ M₂, a (q * m) / m) / S) / q) / W₁
    set U := (∑ q ∈ P₁, ((∑ p ∈ P₂, a (q * p) / p) / W₂) / q) / W₁
    have hsplit : X - U = (X - Y) + (Y - Z) + (Z - U) := by ring
    change |X - U| ≤ ε
    rw [hsplit]
    have t1 := abs_add_le ((X - Y) + (Y - Z)) (Z - U)
    have t2 := abs_add_le (X - Y) (Y - Z)
    linarith

end OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H3_R4_H4_R1
