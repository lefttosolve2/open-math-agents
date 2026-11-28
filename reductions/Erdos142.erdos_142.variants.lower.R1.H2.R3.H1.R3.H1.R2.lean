import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3
import Mathlib

-- Reduction Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R3.H1.R2 of step Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R3.H1
-- Credit: @Saschadss

/-!
# Dense-regime base case + sparse iterated density-increment reduction for 4-APs in ZMod p

Reduces the prime-cyclic stretched-exponential 4-AP-free bound
  `(A.card : ℝ) ≤ C * p * exp (-c * (log p) ^ ε)`
to two genuinely distinct components:
1. `H1`: Constant-density Szemeredi base case for 4-APs (`|A| >= N / 2` forces a 4-AP for `N >= N₀`).
2. `H2`: One-step polylogarithmic density increment on an arithmetic sub-progression for sparse
   4-AP-free subsets `A ⊆ [0, N)` with `0 < |A| < N / 2`.

Inside `main`, we prove:
- Canonical `ZMod.val` lift from `ZMod p` to `Finset.range p` preserving 4-AP-freeness.
- Affine pullback invariance of 4-AP-freeness along arithmetic sub-progressions.
- An inductive density-increment iteration engine that maintains `N_t >= N₀` throughout all
  `T = O((2 + log (p / |A|))^(q + 1))` steps so `H1` enforces `|A_t| < N_t / 2` at every step,
  allowing `H2` to double density via Bernoulli's inequality until `|A_T| / N_T > 1`.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H1_R2

open Finset Real

/-- Constant-density Szemeredi base case for 4-APs on `[0, N)`. -/
def H1 : Prop :=
  ∃ N₀ : ℕ, ∀ (N : ℕ) (A : Finset ℕ),
    N₀ ≤ N → A ⊆ Finset.range N → (N : ℝ) / 2 ≤ (A.card : ℝ) →
    ∃ a d : ℕ, 0 < d ∧ ∀ i : Fin 4, a + i.val * d ∈ A

/-- One-step polylogarithmic density increment for sparse (`|A| < N / 2`) 4-AP-free subsets of `[0, N)`. -/
def H2 : Prop :=
  ∃ (C c : ℝ) (B q : ℕ), 1 ≤ C ∧ 0 < c ∧ c ≤ 1 ∧ 0 < B ∧
    ∀ (N : ℕ) (A : Finset ℕ),
      A ⊆ Finset.range N → 0 < A.card → (A.card : ℝ) < (N : ℝ) / 2 →
      C * (2 + Real.log ((N : ℝ) / (A.card : ℝ))) ^ B ≤ Real.log (N : ℝ) →
      (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i : Fin 4, a + i.val * d ∈ A) →
      ∃ (a d N' : ℕ), 0 < d ∧ 0 < N' ∧
        a + (N' - 1) * d < N ∧
        Real.log (N : ℝ) - C * (2 + Real.log ((N : ℝ) / (A.card : ℝ))) ^ B ≤ Real.log (N' : ℝ) ∧
        (1 + c / (2 + Real.log ((N : ℝ) / (A.card : ℝ))) ^ q) * ((A.card : ℝ) / (N : ℝ)) ≤
          (((Finset.range N').filter (fun i => a + i * d ∈ A)).card : ℝ) / (N' : ℝ)

lemma lift_zmod_to_range_four {p : ℕ} (hp : p.Prime) (A : Finset (ZMod p))
    (hfree : ¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < 4 → a + (i : ZMod p) * d ∈ A) :
    ∃ A₀ : Finset ℕ, A₀ ⊆ Finset.range p ∧ A₀.card = A.card ∧
      ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i : Fin 4, a + i.val * d ∈ A₀ := by
  classical
  have : NeZero p := ⟨hp.ne_zero⟩
  let A₀ : Finset ℕ := A.image ZMod.val
  have hsub : A₀ ⊆ Finset.range p := by
    intro x hx
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_range.mpr (ZMod.val_lt y)
  have hcard : A₀.card = A.card := Finset.card_image_of_injective A (ZMod.val_injective p)
  refine ⟨A₀, hsub, hcard, ?_⟩
  rintro ⟨a, d, hd, hmem⟩
  have h1 : a + 1 * d ∈ Finset.range p := hsub (hmem ⟨1, by omega⟩)
  have hdp : d < p := by
    have := Finset.mem_range.mp h1
    omega
  have hd_ne : (d : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ d := (ZMod.natCast_eq_zero_iff d p).mp h0
    exact (Nat.le_of_dvd hd hdvd).not_gt hdp
  apply hfree
  refine ⟨(a : ZMod p), (d : ZMod p), hd_ne, fun i hi => ?_⟩
  obtain ⟨y, hyA, hyval⟩ := Finset.mem_image.mp (hmem ⟨i, hi⟩)
  have hy_eq : y = (a : ZMod p) + (i : ZMod p) * (d : ZMod p) := by
    have hcast : ((y.val : ℕ) : ZMod p) = ((a + i * d : ℕ) : ZMod p) :=
      congrArg (fun n : ℕ => (n : ZMod p)) hyval
    simpa [ZMod.natCast_zmod_val, Nat.cast_add, Nat.cast_mul] using hcast
  rwa [← hy_eq]

lemma pullback_ap_free_four {a d N' : ℕ} {A : Finset ℕ}
    (hd : 0 < d)
    (hfree : ¬ ∃ x y : ℕ, 0 < y ∧ ∀ i : Fin 4, x + i.val * y ∈ A) :
    ¬ ∃ x y : ℕ, 0 < y ∧
      ∀ i : Fin 4, x + i.val * y ∈ (Finset.range N').filter (fun j => a + j * d ∈ A) := by
  rintro ⟨x, y, hy, hmem⟩
  apply hfree
  refine ⟨a + x * d, y * d, Nat.mul_pos hy hd, fun i => ?_⟩
  have hi := (Finset.mem_filter.mp (hmem i)).2
  have heq : a + x * d + i.val * (y * d) = a + (x + i.val * y) * d := by ring
  rwa [heq]

lemma nat_ge_of_log_ge {N N₀ : ℕ} (hlog : max (Real.log (N₀ : ℝ)) 0 + 1 ≤ Real.log (N : ℝ)) :
    N₀ ≤ N := by
  by_contra! hlt
  by_cases hN0 : N = 0
  · rw [hN0, Nat.cast_zero, Real.log_zero] at hlog
    linarith [le_max_right (Real.log (N₀ : ℝ)) 0]
  · have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hN0
    have hle : (N : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast hlt.le
    have hmono : Real.log (N : ℝ) ≤ Real.log (N₀ : ℝ) := Real.log_le_log hNpos hle
    linarith [le_max_left (Real.log (N₀ : ℝ)) 0]

lemma iterate_sparse_increment {N₀ : ℕ} {C c : ℝ} {B q : ℕ}
    (hdense_base : ∀ (N : ℕ) (A : Finset ℕ),
      N₀ ≤ N → A ⊆ Finset.range N → (N : ℝ) / 2 ≤ (A.card : ℝ) →
      ∃ a d : ℕ, 0 < d ∧ ∀ i : Fin 4, a + i.val * d ∈ A)
    (hC : 1 ≤ C) (hc : 0 < c)
    (hstep : ∀ (N : ℕ) (A : Finset ℕ),
      A ⊆ Finset.range N → 0 < A.card → (A.card : ℝ) < (N : ℝ) / 2 →
      C * (2 + Real.log ((N : ℝ) / (A.card : ℝ))) ^ B ≤ Real.log (N : ℝ) →
      (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i : Fin 4, a + i.val * d ∈ A) →
      ∃ (a d N' : ℕ), 0 < d ∧ 0 < N' ∧
        a + (N' - 1) * d < N ∧
        Real.log (N : ℝ) - C * (2 + Real.log ((N : ℝ) / (A.card : ℝ))) ^ B ≤ Real.log (N' : ℝ) ∧
        (1 + c / (2 + Real.log ((N : ℝ) / (A.card : ℝ))) ^ q) * ((A.card : ℝ) / (N : ℝ)) ≤
          (((Finset.range N').filter (fun i => a + i * d ∈ A)).card : ℝ) / (N' : ℝ))
    {Ninit : ℕ} (hNinit : 0 < Ninit) {A₀ : Finset ℕ}
    (hsub₀ : A₀ ⊆ Finset.range Ninit) (hA₀ : 0 < A₀.card)
    (hfree₀ : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i : Fin 4, a + i.val * d ∈ A₀)
    (t : ℕ)
    (ht : ((t : ℝ) + 1) * C * (2 + Real.log ((Ninit : ℝ) / (A₀.card : ℝ))) ^ B +
      (max (Real.log (N₀ : ℝ)) 0 + 1) ≤ Real.log (Ninit : ℝ)) :
    ∃ (N : ℕ) (A : Finset ℕ),
      0 < N ∧ A ⊆ Finset.range N ∧
      (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i : Fin 4, a + i.val * d ∈ A) ∧
      Real.log (Ninit : ℝ) - (t : ℝ) * C * (2 + Real.log ((Ninit : ℝ) / (A₀.card : ℝ))) ^ B ≤
        Real.log (N : ℝ) ∧
      (1 + c / (2 + Real.log ((Ninit : ℝ) / (A₀.card : ℝ))) ^ q) ^ t *
          ((A₀.card : ℝ) / (Ninit : ℝ)) ≤
        (A.card : ℝ) / (N : ℝ) := by
  let M₀ : ℝ := max (Real.log (N₀ : ℝ)) 0 + 1
  have hM₀_pos : 0 < M₀ := by dsimp [M₀]; linarith [le_max_right (Real.log (N₀ : ℝ)) 0]
  let R : ℝ := (Ninit : ℝ) / (A₀.card : ℝ)
  let L : ℝ := 2 + Real.log R
  have hNinitR : (0 : ℝ) < (Ninit : ℝ) := by exact_mod_cast hNinit
  have hA₀R : (0 : ℝ) < (A₀.card : ℝ) := by exact_mod_cast hA₀
  have hA₀_le : (A₀.card : ℝ) ≤ (Ninit : ℝ) := by
    have := Finset.card_le_card hsub₀
    rw [Finset.card_range] at this
    exact_mod_cast this
  have hR_ge1 : (1 : ℝ) ≤ R := (one_le_div hA₀R).mpr hA₀_le
  have hL2 : 2 ≤ L := by dsimp [L]; linarith [Real.log_nonneg hR_ge1]
  have hLpos : 0 < L := by linarith
  have hCpos : 0 < C := by linarith
  have hCLB_nn : 0 ≤ C * L ^ B := by positivity
  have hη_nn : 0 ≤ c / L ^ q := by positivity
  induction t with
  | zero =>
    refine ⟨Ninit, A₀, hNinit, hsub₀, hfree₀, ?_, ?_⟩
    · simp
    · simp
  | succ t ih =>
    have ht_prev : ((t : ℝ) + 1) * C * L ^ B + M₀ ≤ Real.log (Ninit : ℝ) := by
      have hcast : ((t + 1 : ℕ) : ℝ) = (t : ℝ) + 1 := by push_cast; ring
      have ht' : (((t : ℝ) + 1) + 1) * C * L ^ B + M₀ ≤ Real.log (Ninit : ℝ) := by
        simpa [L, R, M₀, hcast] using ht
      nlinarith
    obtain ⟨N, A, hNpos, hsub, hfree, hlogN, hdens⟩ := ih ht_prev
    have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
    have hpow_ge1 : (1 : ℝ) ≤ (1 + c / L ^ q) ^ t := one_le_pow₀ (by linarith)
    have hdens_ge0 : (A₀.card : ℝ) / (Ninit : ℝ) ≤ (A.card : ℝ) / (N : ℝ) := by
      calc
        (A₀.card : ℝ) / (Ninit : ℝ) = 1 * ((A₀.card : ℝ) / (Ninit : ℝ)) := by ring
        _ ≤ (1 + c / L ^ q) ^ t * ((A₀.card : ℝ) / (Ninit : ℝ)) :=
          mul_le_mul_of_nonneg_right hpow_ge1 (by positivity)
        _ ≤ (A.card : ℝ) / (N : ℝ) := hdens
    have hAposR : (0 : ℝ) < (A.card : ℝ) := by
      have hpos : (0 : ℝ) < (A.card : ℝ) / (N : ℝ) := lt_of_lt_of_le (by positivity) hdens_ge0
      exact (div_pos_iff_of_pos_right hNposR).mp hpos
    have hApos : 0 < A.card := by exact_mod_cast hAposR
    have hcard_le : (A.card : ℝ) ≤ (N : ℝ) := by
      have := Finset.card_le_card hsub
      rw [Finset.card_range] at this
      exact_mod_cast this
    have hratio_ge1 : (1 : ℝ) ≤ (N : ℝ) / (A.card : ℝ) := (one_le_div hAposR).mpr hcard_le
    have hratio_le : (N : ℝ) / (A.card : ℝ) ≤ R := by
      dsimp [R]
      rw [div_le_div_iff₀ hAposR hA₀R]
      have h2 := (div_le_div_iff₀ hNinitR hNposR).mp hdens_ge0
      linarith
    let LA : ℝ := 2 + Real.log ((N : ℝ) / (A.card : ℝ))
    have hLA_ge2 : 2 ≤ LA := by
      dsimp [LA]
      linarith [Real.log_nonneg hratio_ge1]
    have hLA_le : LA ≤ L := by
      dsimp [LA, L]
      linarith [Real.log_le_log (by positivity) hratio_le]
    have hLA_pos : 0 < LA := by linarith
    have hCLA_le : C * LA ^ B ≤ C * L ^ B :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hLA_pos.le hLA_le B) hCpos.le
    have hlogN_ge_both : C * L ^ B + M₀ ≤ Real.log (N : ℝ) := by
      have hcast : ((t + 1 : ℕ) : ℝ) = (t : ℝ) + 1 := by push_cast; ring
      have ht' : (((t : ℝ) + 1) + 1) * C * L ^ B + M₀ ≤ Real.log (Ninit : ℝ) := by
        simpa [L, R, M₀, hcast] using ht
      change Real.log (Ninit : ℝ) - (t : ℝ) * C * L ^ B ≤ Real.log (N : ℝ) at hlogN
      linarith
    have hN_ge_N₀ : N₀ ≤ N := nat_ge_of_log_ge (by dsimp [M₀] at hlogN_ge_both; linarith)
    have hsparse : (A.card : ℝ) < (N : ℝ) / 2 := by
      by_contra! hhalf
      exact hfree (hdense_base N A hN_ge_N₀ hsub hhalf)
    have hlogN_ge_CLA : C * LA ^ B ≤ Real.log (N : ℝ) := by linarith
    obtain ⟨a, d, N', hd, hN'pos, _, hlogN', hdens'⟩ :=
      hstep N A hsub hApos hsparse hlogN_ge_CLA hfree
    let A' := (Finset.range N').filter (fun i => a + i * d ∈ A)
    refine ⟨N', A', hN'pos, Finset.filter_subset _ _, pullback_ap_free_four hd hfree, ?_, ?_⟩
    · have hcast : ((t + 1 : ℕ) : ℝ) = (t : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      change Real.log (Ninit : ℝ) - (t : ℝ) * C * L ^ B ≤ Real.log (N : ℝ) at hlogN
      change Real.log (N : ℝ) - C * LA ^ B ≤ Real.log (N' : ℝ) at hlogN'
      change Real.log (Ninit : ℝ) - ((t : ℝ) + 1) * C * L ^ B ≤ Real.log (N' : ℝ)
      linarith
    · have hpow_LA : LA ^ q ≤ L ^ q := pow_le_pow_left₀ hLA_pos.le hLA_le q
      have hdiv_ge : c / L ^ q ≤ c / LA ^ q :=
        div_le_div_of_nonneg_left hc.le (pow_pos hLA_pos q) hpow_LA
      have hstep_ge : 1 + c / L ^ q ≤ 1 + c / LA ^ q := by linarith
      change (1 + c / LA ^ q) * ((A.card : ℝ) / (N : ℝ)) ≤ (A'.card : ℝ) / (N' : ℝ) at hdens'
      calc
        (1 + c / L ^ q) ^ (t + 1) * ((A₀.card : ℝ) / (Ninit : ℝ))
            = (1 + c / L ^ q) * ((1 + c / L ^ q) ^ t * ((A₀.card : ℝ) / (Ninit : ℝ))) := by
              rw [pow_succ]; ring
        _ ≤ (1 + c / LA ^ q) * ((A.card : ℝ) / (N : ℝ)) :=
            mul_le_mul hstep_ge hdens (by positivity) (by positivity)
        _ ≤ (A'.card : ℝ) / (N' : ℝ) := hdens'

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3.H1 := by
  intro hbase hinc
  obtain ⟨N₀, hdense_base⟩ := hbase
  obtain ⟨C, c, B, q, hC, hc, hc1, hB, hstep⟩ := hinc
  let M₀ : ℝ := max (Real.log (N₀ : ℝ)) 0 + 1
  have hM₀_pos : 0 < M₀ := by dsimp [M₀]; linarith [le_max_right (Real.log (N₀ : ℝ)) 0]
  let D : ℕ := B + q + 1
  have hDpos : 0 < D := by dsimp [D]; omega
  have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hDpos
  let K : ℝ := 9 * C / c + M₀
  have hKpos : 0 < K := by dsimp [K]; positivity
  let ε : ℝ := 1 / (D : ℝ)
  have hε : 0 < ε := by dsimp [ε]; positivity
  let c' : ℝ := (K ^ ε)⁻¹
  have hc' : 0 < c' := by dsimp [c']; positivity
  refine ⟨Real.exp 2, c', ε, Real.exp_pos 2, hc', hε, fun p hp A hfree => ?_⟩
  by_cases hA0 : A.card = 0
  · rw [hA0, Nat.cast_zero]
    positivity
  have hApos : 0 < A.card := Nat.pos_of_ne_zero hA0
  obtain ⟨A₀, hsub₀, hcard₀, hfree₀⟩ := lift_zmod_to_range_four hp A hfree
  have hA₀pos : 0 < A₀.card := by omega
  have hp2 : 2 ≤ p := hp.two_le
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hA₀R : (0 : ℝ) < (A₀.card : ℝ) := by exact_mod_cast hA₀pos
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < p by omega))
  let R : ℝ := (p : ℝ) / (A₀.card : ℝ)
  let L : ℝ := 2 + Real.log R
  have hA₀_le : (A₀.card : ℝ) ≤ (p : ℝ) := by
    have := Finset.card_le_card hsub₀
    rw [Finset.card_range] at this
    exact_mod_cast this
  have hR_ge1 : (1 : ℝ) ≤ R := (one_le_div hA₀R).mpr hA₀_le
  have hR_pos : 0 < R := by linarith
  have hL2 : 2 ≤ L := by dsimp [L]; linarith [Real.log_nonneg hR_ge1]
  have hLpos : 0 < L := by linarith
  have hlogp_lt : Real.log (p : ℝ) < K * L ^ D := by
    by_contra! hbig
    let m : ℕ := ⌈L ^ q / c⌉₊
    let s : ℕ := ⌈L⌉₊
    let T : ℕ := 2 * s * m
    have hLq_ge1 : (1 : ℝ) ≤ L ^ q := one_le_pow₀ (by linarith)
    have hLq_div_ge1 : (1 : ℝ) ≤ L ^ q / c := (one_le_div hc).mpr (hc1.trans hLq_ge1)
    have hm_ge : L ^ q / c ≤ (m : ℝ) := Nat.le_ceil _
    have hm_le : (m : ℝ) ≤ 2 * (L ^ q / c) := by
      have := Nat.ceil_lt_add_one (by positivity : 0 ≤ L ^ q / c)
      dsimp [m]
      linarith
    have hs_ge : L ≤ (s : ℝ) := Nat.le_ceil _
    have hs_le : (s : ℝ) ≤ 2 * L := by
      have := Nat.ceil_lt_add_one (by positivity : 0 ≤ L)
      dsimp [s]
      linarith
    have hs_pos : 0 < s := by
      have : (0 : ℝ) < (s : ℝ) := lt_of_lt_of_le hLpos hs_ge
      exact_mod_cast this
    have hT_le : (T : ℝ) + 1 ≤ 9 / c * L ^ (q + 1) := by
      have hTm : (T : ℝ) = 2 * (s : ℝ) * (m : ℝ) := by dsimp [T]; push_cast; ring
      have hmul : (s : ℝ) * (m : ℝ) ≤ (2 * L) * (2 * (L ^ q / c)) :=
        mul_le_mul hs_le hm_le (by positivity) (by positivity)
      have h1 : (1 : ℝ) ≤ 1 / c * L ^ (q + 1) := by
        rw [one_div, ← div_eq_inv_mul, one_le_div hc]
        have : (1 : ℝ) ≤ L ^ (q + 1) := one_le_pow₀ (by linarith)
        linarith
      have hring : 2 * ((2 * L) * (2 * (L ^ q / c))) = 8 / c * L ^ (q + 1) := by
        rw [pow_succ]
        field_simp [hc.ne']
        ring
      have hring2 : 8 / c * L ^ (q + 1) + 1 / c * L ^ (q + 1) = 9 / c * L ^ (q + 1) := by ring
      linarith
    have hLD_ge1 : (1 : ℝ) ≤ L ^ D := one_le_pow₀ (by linarith)
    have hbudget : ((T : ℝ) + 1) * C * L ^ B + M₀ ≤ Real.log (p : ℝ) := by
      have hCpos : 0 < C := by linarith
      have hterm1 : ((T : ℝ) + 1) * C * L ^ B ≤ (9 * C / c) * L ^ D := by
        calc
          ((T : ℝ) + 1) * C * L ^ B ≤ (9 / c * L ^ (q + 1)) * C * L ^ B := by
            apply mul_le_mul_of_nonneg_right
            · exact mul_le_mul_of_nonneg_right hT_le hCpos.le
            · positivity
          _ = (9 * C / c) * L ^ D := by
            dsimp [D]
            rw [show B + q + 1 = (q + 1) + B by omega, pow_add]
            ring
      have hterm2 : M₀ ≤ M₀ * L ^ D := by nlinarith
      have hsum : (9 * C / c) * L ^ D + M₀ * L ^ D = K * L ^ D := by dsimp [K]; ring
      linarith
    obtain ⟨N', A', hN'pos, hsub', _, _, hdens'⟩ :=
      iterate_sparse_increment hdense_base hC hc hstep hp.pos hsub₀ hA₀pos hfree₀ T hbudget
    have hη_nn : 0 ≤ c / L ^ q := by positivity
    have hdouble : (2 : ℝ) ≤ (1 + c / L ^ q) ^ m := by
      have hbern : 1 + (m : ℝ) * (c / L ^ q) ≤ (1 + c / L ^ q) ^ m :=
        one_add_mul_le_pow (by linarith) m
      have hmη : 1 ≤ (m : ℝ) * (c / L ^ q) := by
        have := mul_le_mul_of_nonneg_right hm_ge hη_nn
        have hcancel : (L ^ q / c) * (c / L ^ q) = 1 := by
          field_simp [hc.ne', (pow_pos hLpos q).ne']
        linarith
      linarith
    have hpow_gt_R : R < (1 + c / L ^ q) ^ T := by
      have hexp1 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have h1 : R < Real.exp L := by
        rw [← Real.exp_log hR_pos]
        exact Real.exp_lt_exp.mpr (by dsimp [L]; linarith)
      have h2 : Real.exp L ≤ Real.exp (s : ℝ) := Real.exp_le_exp.mpr hs_ge
      have h3 : Real.exp (s : ℝ) < (4 : ℝ) ^ s := by
        have hEq : Real.exp (s : ℝ) = (Real.exp 1) ^ s := by
          rw [← Real.exp_nat_mul]; simp
        rw [hEq]
        exact pow_lt_pow_left₀ hexp1 (Real.exp_pos 1).le hs_pos.ne'
      have h4 : (4 : ℝ) ^ s = (2 : ℝ) ^ (2 * s) := by
        rw [pow_mul]
        norm_num
      have h5 : (2 : ℝ) ^ (2 * s) ≤ (1 + c / L ^ q) ^ T := by
        have hTpow : (1 + c / L ^ q) ^ T = ((1 + c / L ^ q) ^ m) ^ (2 * s) := by
          dsimp [T]
          rw [mul_comm (2 * s) m, pow_mul]
        rw [hTpow]
        exact pow_le_pow_left₀ (by norm_num) hdouble (2 * s)
      linarith
    have hgt1 : (1 : ℝ) < (A'.card : ℝ) / (N' : ℝ) := by
      have hmul_gt : (1 : ℝ) < (1 + c / L ^ q) ^ T * ((A₀.card : ℝ) / (p : ℝ)) := by
        have h1 := mul_lt_mul_of_pos_right hpow_gt_R (by positivity : (0 : ℝ) < (A₀.card : ℝ) / (p : ℝ))
        have hRmul : R * ((A₀.card : ℝ) / (p : ℝ)) = 1 := by
          dsimp [R]
          field_simp [hpR.ne', hA₀R.ne']
        linarith
      exact lt_of_lt_of_le hmul_gt hdens'
    have hle1 : (A'.card : ℝ) / (N' : ℝ) ≤ 1 := by
      have hN'posR : (0 : ℝ) < (N' : ℝ) := by exact_mod_cast hN'pos
      rw [div_le_one hN'posR]
      have hcard := Finset.card_le_card hsub'
      rw [Finset.card_range] at hcard
      exact_mod_cast hcard
    linarith
  have hrpow : Real.log (p : ℝ) ^ ε ≤ K ^ ε * L := by
    have h1 := Real.rpow_le_rpow hlogp_pos.le hlogp_lt.le hε.le
    rw [Real.mul_rpow hKpos.le (pow_nonneg hLpos.le D), ← Real.rpow_natCast L D,
      ← Real.rpow_mul hLpos.le] at h1
    have hDε : (D : ℝ) * ε = 1 := by
      dsimp [ε]
      exact mul_one_div_cancel hDposR.ne'
    rwa [hDε, Real.rpow_one] at h1
  have hlog_bound : c' * Real.log (p : ℝ) ^ ε ≤ L := by
    dsimp [c']
    have hKε : 0 < K ^ ε := Real.rpow_pos_of_pos hKpos ε
    rw [← div_eq_inv_mul, div_le_iff₀ hKε]
    linarith
  have hL_eq : L = 2 + Real.log (p : ℝ) - Real.log (A₀.card : ℝ) := by
    dsimp [L, R]
    rw [Real.log_div hpR.ne' hA₀R.ne']
    ring
  have hlogA_le : Real.log (A₀.card : ℝ) ≤ 2 + Real.log (p : ℝ) - c' * Real.log (p : ℝ) ^ ε := by
    linarith
  have hexp_le := Real.exp_le_exp.mpr hlogA_le
  rw [Real.exp_log hA₀R, Real.exp_sub, Real.exp_add, Real.exp_log hpR, div_eq_mul_inv,
    ← Real.exp_neg] at hexp_le
  have hcard_eqR : (A.card : ℝ) = (A₀.card : ℝ) := by exact_mod_cast hcard₀.symm
  rw [hcard_eqR]
  simpa only [neg_mul] using hexp_le

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H1_R2
