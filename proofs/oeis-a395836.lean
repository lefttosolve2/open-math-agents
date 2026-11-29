import OMAStatements.S_oeis_a395836
import Mathlib

/-!
# Proof of OEIS A395836

For every `n ≥ 2`, the formal power series `F ∈ ℤ⟦X⟧` with constant coefficient `1` satisfying
`F = 1 + X * F ^ 2 - X ^ n * F ^ (2 * n)` has a negative coefficient.

If all coefficients were nonnegative, then `F(x) = ∑' k, a k * x ^ k` would converge for
`x ∈ [0, 1 / 4)` by comparison with Catalan numbers and satisfy `1 ≤ F(x) < 2` wherever it
converges. A uniform Catalan-type majorant for the shifted Taylor coefficients at `x < R` shows
convergence extends beyond any finite radius `R`, so `F(x)` converges with `F(x) < 2` for all
`x ≥ 0`. Evaluating at `x = 3` gives `4 = 1 + 3 ≤ F(3) < 2`, a contradiction.
-/

namespace OMA.OeisA395836Proof

open PowerSeries Finset

section RealSeries

private def NonnegPS (G : PowerSeries ℝ) : Prop :=
  ∀ k : ℕ, 0 ≤ G.coeff k

private def EvalSummable (G : PowerSeries ℝ) (x : ℝ) : Prop :=
  Summable fun k : ℕ => G.coeff k * x ^ k

private noncomputable def evalPS (G : PowerSeries ℝ) (x : ℝ) : ℝ :=
  ∑' k : ℕ, G.coeff k * x ^ k

private lemma nonnegPS_one : NonnegPS (1 : PowerSeries ℝ) := by
  intro k
  cases k <;> simp

private lemma nonnegPS_C {c : ℝ} (hc : 0 ≤ c) : NonnegPS (PowerSeries.C c) := by
  intro k
  cases k with
  | zero => simp [hc]
  | succ k => simp

private lemma nonnegPS_X : NonnegPS (X : PowerSeries ℝ) := by
  intro k
  rw [coeff_X]
  split_ifs <;> norm_num

private lemma nonnegPS_add {G₁ G₂ : PowerSeries ℝ}
    (h₁ : NonnegPS G₁) (h₂ : NonnegPS G₂) : NonnegPS (G₁ + G₂) := by
  intro k
  rw [map_add]
  exact add_nonneg (h₁ k) (h₂ k)

private lemma nonnegPS_mul {G₁ G₂ : PowerSeries ℝ}
    (h₁ : NonnegPS G₁) (h₂ : NonnegPS G₂) : NonnegPS (G₁ * G₂) := by
  intro k
  rw [coeff_mul]
  exact Finset.sum_nonneg fun p _ => mul_nonneg (h₁ p.1) (h₂ p.2)

private lemma nonnegPS_pow {G : PowerSeries ℝ} (h : NonnegPS G) :
    ∀ r : ℕ, NonnegPS (G ^ r)
  | 0 => by simpa using nonnegPS_one
  | r + 1 => by
      rw [pow_succ]
      exact nonnegPS_mul (nonnegPS_pow h r) h

private lemma evalSummable_mono {G : PowerSeries ℝ} (hG : NonnegPS G)
    {x y : ℝ} (hy : 0 ≤ y) (hyx : y ≤ x) (hx : EvalSummable G x) :
    EvalSummable G y := by
  refine Summable.of_nonneg_of_le (fun k => mul_nonneg (hG k) (pow_nonneg hy k)) ?_ hx
  intro k
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy hyx k) (hG k)

private lemma evalSummable_add {G₁ G₂ : PowerSeries ℝ} {x : ℝ}
    (h₁ : EvalSummable G₁ x) (h₂ : EvalSummable G₂ x) :
    EvalSummable (G₁ + G₂) x := by
  unfold EvalSummable
  have h : (fun k => (G₁ + G₂).coeff k * x ^ k) =
      fun k => G₁.coeff k * x ^ k + G₂.coeff k * x ^ k := by
    ext k
    rw [map_add, add_mul]
  rw [h]
  exact h₁.add h₂

private lemma evalPS_add {G₁ G₂ : PowerSeries ℝ} {x : ℝ}
    (h₁ : EvalSummable G₁ x) (h₂ : EvalSummable G₂ x) :
    evalPS (G₁ + G₂) x = evalPS G₁ x + evalPS G₂ x := by
  unfold evalPS
  have h : (fun k => (G₁ + G₂).coeff k * x ^ k) =
      fun k => G₁.coeff k * x ^ k + G₂.coeff k * x ^ k := by
    ext k
    rw [map_add, add_mul]
  rw [h, h₁.tsum_add h₂]

private lemma evalSummable_mul {G₁ G₂ : PowerSeries ℝ}
    (h₁ : NonnegPS G₁) (h₂ : NonnegPS G₂) {x : ℝ} (hx : 0 ≤ x)
    (hs₁ : EvalSummable G₁ x) (hs₂ : EvalSummable G₂ x) :
    EvalSummable (G₁ * G₂) x := by
  unfold EvalSummable at hs₁ hs₂ ⊢
  have hn₁ : Summable fun k => ‖G₁.coeff k * x ^ k‖ := by
    simpa [Real.norm_of_nonneg (mul_nonneg (h₁ _) (pow_nonneg hx _))] using hs₁
  have hn₂ : Summable fun k => ‖G₂.coeff k * x ^ k‖ := by
    simpa [Real.norm_of_nonneg (mul_nonneg (h₂ _) (pow_nonneg hx _))] using hs₂
  have hsum := summable_sum_mul_antidiagonal_of_summable_norm' hn₁ hs₁ hn₂ hs₂
  have hcongr : (fun k => ∑ kl ∈ HasAntidiagonal.antidiagonal k,
      (G₁.coeff kl.1 * x ^ kl.1) * (G₂.coeff kl.2 * x ^ kl.2)) =
      fun k => (G₁ * G₂).coeff k * x ^ k := by
    ext k
    rw [coeff_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun kl hkl => ?_
    have hkl_eq : kl.1 + kl.2 = k := HasAntidiagonal.mem_antidiagonal.mp hkl
    calc
      (G₁.coeff kl.1 * x ^ kl.1) * (G₂.coeff kl.2 * x ^ kl.2)
          = (G₁.coeff kl.1 * G₂.coeff kl.2) * (x ^ kl.1 * x ^ kl.2) := by ring
      _ = G₁.coeff kl.1 * G₂.coeff kl.2 * x ^ k := by rw [← pow_add, hkl_eq]
  rw [← hcongr]
  exact hsum

private lemma evalPS_mul {G₁ G₂ : PowerSeries ℝ}
    (h₁ : NonnegPS G₁) (h₂ : NonnegPS G₂) {x : ℝ} (hx : 0 ≤ x)
    (hs₁ : EvalSummable G₁ x) (hs₂ : EvalSummable G₂ x) :
    evalPS (G₁ * G₂) x = evalPS G₁ x * evalPS G₂ x := by
  unfold EvalSummable at hs₁ hs₂
  have hn₁ : Summable fun k => ‖G₁.coeff k * x ^ k‖ := by
    simpa [Real.norm_of_nonneg (mul_nonneg (h₁ _) (pow_nonneg hx _))] using hs₁
  have hn₂ : Summable fun k => ‖G₂.coeff k * x ^ k‖ := by
    simpa [Real.norm_of_nonneg (mul_nonneg (h₂ _) (pow_nonneg hx _))] using hs₂
  have hprod := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hn₁ hn₂
  have hcongr : (fun k => ∑ kl ∈ HasAntidiagonal.antidiagonal k,
      (G₁.coeff kl.1 * x ^ kl.1) * (G₂.coeff kl.2 * x ^ kl.2)) =
      fun k => (G₁ * G₂).coeff k * x ^ k := by
    ext k
    rw [coeff_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun kl hkl => ?_
    have hkl_eq : kl.1 + kl.2 = k := HasAntidiagonal.mem_antidiagonal.mp hkl
    calc
      (G₁.coeff kl.1 * x ^ kl.1) * (G₂.coeff kl.2 * x ^ kl.2)
          = (G₁.coeff kl.1 * G₂.coeff kl.2) * (x ^ kl.1 * x ^ kl.2) := by ring
      _ = G₁.coeff kl.1 * G₂.coeff kl.2 * x ^ k := by rw [← pow_add, hkl_eq]
  rw [hcongr] at hprod
  exact hprod.symm

private lemma evalSummable_one (x : ℝ) : EvalSummable (1 : PowerSeries ℝ) x := by
  refine summable_of_ne_finset_zero (s := {0}) fun k hk => ?_
  simp only [Finset.mem_singleton] at hk
  simp [hk]

private lemma evalPS_one (x : ℝ) : evalPS (1 : PowerSeries ℝ) x = 1 := by
  unfold evalPS
  rw [tsum_eq_single 0]
  · simp
  · intro k hk
    simp [hk]

private lemma evalSummable_pow {G : PowerSeries ℝ} (hG : NonnegPS G) {x : ℝ} (hx : 0 ≤ x)
    (hs : EvalSummable G x) : ∀ r : ℕ, EvalSummable (G ^ r) x
  | 0 => by simpa using evalSummable_one x
  | r + 1 => by
      rw [pow_succ]
      exact evalSummable_mul (nonnegPS_pow hG r) hG hx (evalSummable_pow hG hx hs r) hs

private lemma evalPS_pow {G : PowerSeries ℝ} (hG : NonnegPS G) {x : ℝ} (hx : 0 ≤ x)
    (hs : EvalSummable G x) : ∀ r : ℕ, evalPS (G ^ r) x = evalPS G x ^ r
  | 0 => by simpa using evalPS_one x
  | r + 1 => by
      rw [pow_succ, pow_succ, evalPS_mul (nonnegPS_pow hG r) hG hx
        (evalSummable_pow hG hx hs r) hs, evalPS_pow hG hx hs r]

private lemma evalSummable_X_pow_mul {G : PowerSeries ℝ} {x : ℝ}
    (hs : EvalSummable G x) (r : ℕ) : EvalSummable (X ^ r * G) x := by
  rw [EvalSummable, ← summable_nat_add_iff r]
  have h : (fun k => (X ^ r * G).coeff (k + r) * x ^ (k + r)) =
      fun k => x ^ r * (G.coeff k * x ^ k) := by
    ext k
    rw [coeff_X_pow_mul, pow_add]
    ring
  rw [h]
  exact hs.mul_left (x ^ r)

private lemma evalPS_X_pow_mul {G : PowerSeries ℝ} {x : ℝ}
    (hs : EvalSummable G x) (r : ℕ) : evalPS (X ^ r * G) x = x ^ r * evalPS G x := by
  unfold evalPS
  have hs' := evalSummable_X_pow_mul hs r
  rw [← Summable.sum_add_tsum_nat_add r hs']
  have hzero : ∑ k ∈ Finset.range r, (X ^ r * G).coeff k * x ^ k = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [Finset.mem_range] at hk
    rw [coeff_X_pow_mul', if_neg (by omega), zero_mul]
  have htail : (fun k => (X ^ r * G).coeff (k + r) * x ^ (k + r)) =
      fun k => x ^ r * (G.coeff k * x ^ k) := by
    ext k
    rw [coeff_X_pow_mul, pow_add]
    ring
  rw [hzero, zero_add, htail, hs.tsum_mul_left (x ^ r)]

end RealSeries

section ShiftAndMajorant

private noncomputable def shiftCoeff (G : PowerSeries ℝ) (x : ℝ) (m : ℕ) : ℝ :=
  ∑' j : ℕ, (Nat.choose (m + j) m : ℝ) * G.coeff (m + j) * x ^ j

private noncomputable def shiftPS (G : PowerSeries ℝ) (x : ℝ) : PowerSeries ℝ :=
  PowerSeries.mk (shiftCoeff G x)

private lemma shift_term_le {m j : ℕ} {x R : ℝ} (hx : 0 ≤ x) (hxR : x < R) :
    (Nat.choose (m + j) m : ℝ) * x ^ j * (R - x) ^ m ≤ R ^ (m + j) := by
  have hRx : 0 ≤ R - x := sub_nonneg.mpr hxR.le
  have hadd : x + (R - x) = R := by ring
  calc
    (Nat.choose (m + j) m : ℝ) * x ^ j * (R - x) ^ m
        = (Nat.choose (m + j) j : ℝ) * x ^ j * (R - x) ^ (m + j - j) := by
          rw [← Nat.choose_symm (by omega : j ≤ m + j), Nat.add_sub_cancel]
    _ ≤ ∑ t ∈ Finset.range (m + j + 1),
          x ^ t * (R - x) ^ (m + j - t) * (Nat.choose (m + j) t : ℝ) := by
          have hmem : j ∈ Finset.range (m + j + 1) := Finset.mem_range.mpr (by omega)
          have hle := Finset.single_le_sum (f := fun t =>
              x ^ t * (R - x) ^ (m + j - t) * (Nat.choose (m + j) t : ℝ))
            (fun t _ => mul_nonneg (mul_nonneg (pow_nonneg hx t) (pow_nonneg hRx _))
              (Nat.cast_nonneg _)) hmem
          linarith
    _ = (x + (R - x)) ^ (m + j) := (add_pow x (R - x) (m + j)).symm
    _ = R ^ (m + j) := by rw [hadd]

private lemma shift_summable {G : PowerSeries ℝ} (hG : NonnegPS G)
    {x R : ℝ} (hx : 0 ≤ x) (hxR : x < R) (hs : EvalSummable G R) (m : ℕ) :
    Summable fun j : ℕ => (Nat.choose (m + j) m : ℝ) * G.coeff (m + j) * x ^ j := by
  have hpos : 0 < (R - x) ^ m := pow_pos (sub_pos.mpr hxR) m
  have hs_shift : Summable fun j : ℕ => ((R - x) ^ m)⁻¹ * (G.coeff (m + j) * R ^ (m + j)) := by
    have h1 : Summable fun j : ℕ => G.coeff (j + m) * R ^ (j + m) :=
      (summable_nat_add_iff m).mpr hs
    have h2 : Summable fun j : ℕ => G.coeff (m + j) * R ^ (m + j) := by
      simpa [add_comm] using h1
    exact h2.mul_left _
  refine Summable.of_nonneg_of_le
    (fun j => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hG (m + j))) (pow_nonneg hx j))
    (fun j => ?_) hs_shift
  have htle := shift_term_le (m := m) (j := j) hx hxR
  have hmul : (Nat.choose (m + j) m : ℝ) * G.coeff (m + j) * x ^ j * (R - x) ^ m ≤
      G.coeff (m + j) * R ^ (m + j) := by
    calc
      (Nat.choose (m + j) m : ℝ) * G.coeff (m + j) * x ^ j * (R - x) ^ m
          = G.coeff (m + j) * ((Nat.choose (m + j) m : ℝ) * x ^ j * (R - x) ^ m) := by ring
      _ ≤ G.coeff (m + j) * R ^ (m + j) := mul_le_mul_of_nonneg_left htle (hG (m + j))
  exact (le_inv_mul_iff₀ hpos).mpr (by linarith)

private lemma shiftPS_nonneg {G : PowerSeries ℝ} (hG : NonnegPS G) {x : ℝ} (hx : 0 ≤ x) :
    NonnegPS (shiftPS G x) := by
  intro m
  unfold shiftPS shiftCoeff
  rw [coeff_mk]
  exact tsum_nonneg fun j =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hG (m + j))) (pow_nonneg hx j)

private lemma shiftPS_zero_coeff (G : PowerSeries ℝ) (x : ℝ) :
    (shiftPS G x).coeff 0 = evalPS G x := by
  unfold shiftPS shiftCoeff evalPS
  rw [coeff_mk]
  simp

private lemma shiftPS_one (x : ℝ) : shiftPS (1 : PowerSeries ℝ) x = 1 := by
  ext m
  unfold shiftPS shiftCoeff
  rw [coeff_mk]
  cases m with
  | zero =>
    rw [tsum_eq_single 0]
    · simp
    · intro j hj
      simp [hj]
  | succ m =>
    simp

private lemma shiftPS_X (x : ℝ) : shiftPS (X : PowerSeries ℝ) x = PowerSeries.C x + X := by
  ext m
  unfold shiftPS shiftCoeff
  rw [coeff_mk, map_add, coeff_C, coeff_X]
  cases m with
  | zero =>
    rw [tsum_eq_single 1]
    · simp
    · intro j hj
      rw [zero_add, coeff_X, if_neg hj, mul_zero, zero_mul]
  | succ m =>
    cases m with
    | zero =>
      rw [tsum_eq_single 0]
      · simp
      · intro j hj
        rw [coeff_X, if_neg (by omega), mul_zero, zero_mul]
    | succ m =>
      have hz : ∀ j : ℕ, (Nat.choose (m + 1 + 1 + j) (m + 1 + 1) : ℝ) *
          (X : PowerSeries ℝ).coeff (m + 1 + 1 + j) * x ^ j = 0 := by
        intro j
        rw [coeff_X, if_neg (by omega), mul_zero, zero_mul]
      rw [if_neg (by omega), if_neg (by omega), add_zero]
      simp [hz]

private lemma shiftPS_add {G₁ G₂ : PowerSeries ℝ} (h₁ : NonnegPS G₁) (h₂ : NonnegPS G₂)
    {x R : ℝ} (hx : 0 ≤ x) (hxR : x < R)
    (hs₁ : EvalSummable G₁ R) (hs₂ : EvalSummable G₂ R) :
    shiftPS (G₁ + G₂) x = shiftPS G₁ x + shiftPS G₂ x := by
  ext m
  unfold shiftPS shiftCoeff
  rw [map_add, coeff_mk, coeff_mk, coeff_mk]
  have hs1 := shift_summable h₁ hx hxR hs₁ m
  have hs2 := shift_summable h₂ hx hxR hs₂ m
  have hfun : (fun j => (Nat.choose (m + j) m : ℝ) * (G₁ + G₂).coeff (m + j) * x ^ j) =
      fun j => (Nat.choose (m + j) m : ℝ) * G₁.coeff (m + j) * x ^ j +
        (Nat.choose (m + j) m : ℝ) * G₂.coeff (m + j) * x ^ j := by
    ext j
    rw [map_add]
    ring
  rw [hfun, hs1.tsum_add hs2]

private lemma choose_antidiag_identity (m j : ℕ) (g₁ g₂ : ℕ → ℝ) :
    (Nat.choose (m + j) m : ℝ) *
        (∑ k ∈ HasAntidiagonal.antidiagonal (m + j), g₁ k.1 * g₂ k.2) =
      ∑ p ∈ HasAntidiagonal.antidiagonal m, ∑ q ∈ HasAntidiagonal.antidiagonal j,
        ((Nat.choose (p.1 + q.1) p.1 : ℝ) * g₁ (p.1 + q.1)) *
          ((Nat.choose (p.2 + q.2) p.2 : ℝ) * g₂ (p.2 + q.2)) := by
  rw [Finset.mul_sum]
  have hlhs : ∑ k ∈ HasAntidiagonal.antidiagonal (m + j),
        (Nat.choose (m + j) m : ℝ) * (g₁ k.1 * g₂ k.2) =
      ∑ k ∈ HasAntidiagonal.antidiagonal (m + j), ∑ p ∈ HasAntidiagonal.antidiagonal m,
        ((Nat.choose k.1 p.1 : ℝ) * g₁ k.1) * ((Nat.choose k.2 p.2 : ℝ) * g₂ k.2) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkeq : k.1 + k.2 = m + j := HasAntidiagonal.mem_antidiagonal.mp hk
    rw [← hkeq, Nat.add_choose_eq, Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Nat.cast_mul]
    ring
  rw [hlhs, Finset.sum_comm]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hpeq : p.1 + p.2 = m := HasAntidiagonal.mem_antidiagonal.mp hp
  let f : ℕ × ℕ → ℕ × ℕ := fun q => (p.1 + q.1, p.2 + q.2)
  let img := (HasAntidiagonal.antidiagonal j).image f
  have hinj : ∀ q₁ ∈ HasAntidiagonal.antidiagonal j, ∀ q₂ ∈ HasAntidiagonal.antidiagonal j,
      f q₁ = f q₂ → q₁ = q₂ := by
    intro q₁ _ q₂ _ hq
    ext <;> [exact add_left_cancel (congrArg Prod.fst hq);
      exact add_left_cancel (congrArg Prod.snd hq)]
  have himg_sub : img ⊆ HasAntidiagonal.antidiagonal (m + j) := by
    intro k hk
    rw [Finset.mem_image] at hk
    obtain ⟨q, hq, rfl⟩ := hk
    have hqeq : q.1 + q.2 = j := HasAntidiagonal.mem_antidiagonal.mp hq
    exact HasAntidiagonal.mem_antidiagonal.mpr (by simp [f]; omega)
  have hsum_img : ∑ q ∈ HasAntidiagonal.antidiagonal j,
        ((Nat.choose (p.1 + q.1) p.1 : ℝ) * g₁ (p.1 + q.1)) *
          ((Nat.choose (p.2 + q.2) p.2 : ℝ) * g₂ (p.2 + q.2)) =
      ∑ k ∈ img, ((Nat.choose k.1 p.1 : ℝ) * g₁ k.1) * ((Nat.choose k.2 p.2 : ℝ) * g₂ k.2) := by
    symm
    exact Finset.sum_image hinj
  rw [hsum_img]
  symm
  refine Finset.sum_subset himg_sub fun k hk hknot => ?_
  have hkeq : k.1 + k.2 = m + j := HasAntidiagonal.mem_antidiagonal.mp hk
  have hlt : k.1 < p.1 ∨ k.2 < p.2 := by
    by_contra hge
    rw [not_or, not_lt, not_lt] at hge
    apply hknot
    rw [Finset.mem_image]
    refine ⟨(k.1 - p.1, k.2 - p.2), HasAntidiagonal.mem_antidiagonal.mpr (by omega), ?_⟩
    ext <;> simp [f] <;> omega
  rcases hlt with h1 | h2
  · rw [Nat.choose_eq_zero_of_lt h1, Nat.cast_zero, zero_mul, zero_mul]
  · rw [Nat.choose_eq_zero_of_lt h2, Nat.cast_zero, zero_mul, mul_zero]

private noncomputable def shiftTerm (G : PowerSeries ℝ) (x : ℝ) (k j : ℕ) : ℝ :=
  (Nat.choose (k + j) k : ℝ) * G.coeff (k + j) * x ^ j

private lemma shiftPS_mul {G₁ G₂ : PowerSeries ℝ} (h₁ : NonnegPS G₁) (h₂ : NonnegPS G₂)
    {x R : ℝ} (hx : 0 ≤ x) (hxR : x < R)
    (hs₁ : EvalSummable G₁ R) (hs₂ : EvalSummable G₂ R) :
    shiftPS (G₁ * G₂) x = shiftPS G₁ x * shiftPS G₂ x := by
  ext m
  have hs_term : ∀ p ∈ HasAntidiagonal.antidiagonal m,
      Summable fun j => ∑ q ∈ HasAntidiagonal.antidiagonal j,
        shiftTerm G₁ x p.1 q.1 * shiftTerm G₂ x p.2 q.2 := by
    intro p _
    have hs1 : Summable (shiftTerm G₁ x p.1) := shift_summable h₁ hx hxR hs₁ p.1
    have hs2 : Summable (shiftTerm G₂ x p.2) := shift_summable h₂ hx hxR hs₂ p.2
    have hn1 : Summable fun j => ‖shiftTerm G₁ x p.1 j‖ := by
      refine hs1.congr fun j => (Real.norm_of_nonneg ?_).symm
      exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (h₁ _)) (pow_nonneg hx _)
    have hn2 : Summable fun j => ‖shiftTerm G₂ x p.2 j‖ := by
      refine hs2.congr fun j => (Real.norm_of_nonneg ?_).symm
      exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (h₂ _)) (pow_nonneg hx _)
    exact summable_sum_mul_antidiagonal_of_summable_norm' hn1 hs1 hn2 hs2
  have hrhs_p : ∀ p ∈ HasAntidiagonal.antidiagonal m,
      (shiftPS G₁ x).coeff p.1 * (shiftPS G₂ x).coeff p.2 =
      ∑' j : ℕ, ∑ q ∈ HasAntidiagonal.antidiagonal j,
        shiftTerm G₁ x p.1 q.1 * shiftTerm G₂ x p.2 q.2 := by
    intro p _
    have hL : (shiftPS G₁ x).coeff p.1 = ∑' j, shiftTerm G₁ x p.1 j := by
      unfold shiftPS shiftCoeff
      rw [coeff_mk]
      rfl
    have hR : (shiftPS G₂ x).coeff p.2 = ∑' j, shiftTerm G₂ x p.2 j := by
      unfold shiftPS shiftCoeff
      rw [coeff_mk]
      rfl
    rw [hL, hR]
    have hs1 : Summable (shiftTerm G₁ x p.1) := shift_summable h₁ hx hxR hs₁ p.1
    have hs2 : Summable (shiftTerm G₂ x p.2) := shift_summable h₂ hx hxR hs₂ p.2
    have hn1 : Summable fun j => ‖shiftTerm G₁ x p.1 j‖ := by
      refine hs1.congr fun j => (Real.norm_of_nonneg ?_).symm
      exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (h₁ _)) (pow_nonneg hx _)
    have hn2 : Summable fun j => ‖shiftTerm G₂ x p.2 j‖ := by
      refine hs2.congr fun j => (Real.norm_of_nonneg ?_).symm
      exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (h₂ _)) (pow_nonneg hx _)
    exact tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hn1 hn2
  have hrhs_sum : (shiftPS G₁ x * shiftPS G₂ x).coeff m =
      ∑' j : ℕ, ∑ p ∈ HasAntidiagonal.antidiagonal m, ∑ q ∈ HasAntidiagonal.antidiagonal j,
        shiftTerm G₁ x p.1 q.1 * shiftTerm G₂ x p.2 q.2 := by
    rw [coeff_mul, Finset.sum_congr rfl hrhs_p]
    exact (Summable.tsum_finsetSum hs_term).symm
  rw [hrhs_sum]
  unfold shiftPS shiftCoeff
  rw [coeff_mk]
  refine tsum_congr fun j => ?_
  have hmul_x : ∑ p ∈ HasAntidiagonal.antidiagonal m, ∑ q ∈ HasAntidiagonal.antidiagonal j,
        shiftTerm G₁ x p.1 q.1 * shiftTerm G₂ x p.2 q.2 =
      (∑ p ∈ HasAntidiagonal.antidiagonal m, ∑ q ∈ HasAntidiagonal.antidiagonal j,
        ((Nat.choose (p.1 + q.1) p.1 : ℝ) * G₁.coeff (p.1 + q.1)) *
          ((Nat.choose (p.2 + q.2) p.2 : ℝ) * G₂.coeff (p.2 + q.2))) * x ^ j := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun q hq => ?_
    have hqeq : q.1 + q.2 = j := HasAntidiagonal.mem_antidiagonal.mp hq
    unfold shiftTerm
    calc
      ((Nat.choose (p.1 + q.1) p.1 : ℝ) * G₁.coeff (p.1 + q.1) * x ^ q.1) *
            ((Nat.choose (p.2 + q.2) p.2 : ℝ) * G₂.coeff (p.2 + q.2) * x ^ q.2)
          = (((Nat.choose (p.1 + q.1) p.1 : ℝ) * G₁.coeff (p.1 + q.1)) *
              ((Nat.choose (p.2 + q.2) p.2 : ℝ) * G₂.coeff (p.2 + q.2))) * (x ^ q.1 * x ^ q.2) := by ring
      _ = _ := by rw [← pow_add, hqeq]
  rw [hmul_x, ← choose_antidiag_identity m j (fun k => G₁.coeff k) (fun k => G₂.coeff k), ← coeff_mul]

private lemma shiftPS_pow {G : PowerSeries ℝ} (hG : NonnegPS G) {x R : ℝ}
    (hx : 0 ≤ x) (hxR : x < R) (hs : EvalSummable G R) :
    ∀ r : ℕ, shiftPS (G ^ r) x = (shiftPS G x) ^ r
  | 0 => by simpa using shiftPS_one x
  | r + 1 => by
      rw [pow_succ, pow_succ, shiftPS_mul (nonnegPS_pow hG r) hG hx hxR
        (evalSummable_pow hG (hx.trans hxR.le) hs r) hs, shiftPS_pow hG hx hxR hs r]

private lemma poly_deriv_lower {n : ℕ} (hn : 2 ≤ n) {v : ℝ} (hv : 0 ≤ v) :
    (1 : ℝ) / (2 * (n : ℝ)) ≤ 1 - v + (2 * (n : ℝ) - 1) * v ^ n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  by_cases hv1 : 1 ≤ v
  · have hvn : v ≤ v ^ n := by
      simpa using le_self_pow₀ hv1 (by omega : n ≠ 0)
    have h3 : (3 : ℝ) ≤ 2 * (n : ℝ) - 1 := by linarith
    have h4 : 3 * v ≤ (2 * (n : ℝ) - 1) * v ^ n := by nlinarith
    have h5 : (1 : ℝ) / (2 * (n : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    linarith
  · push Not at hv1
    by_cases hvc : v ≤ 1 - 1 / (2 * (n : ℝ))
    · have hvn_nonneg : 0 ≤ (2 * (n : ℝ) - 1) * v ^ n :=
        mul_nonneg (by linarith) (pow_nonneg hv n)
      linarith
    · push Not at hvc
      have hc_ge : (-2 : ℝ) ≤ -1 / (2 * (n : ℝ)) := by
        have h1le : -1 ≤ -1 / (2 * (n : ℝ)) := by
          rw [neg_div, neg_le_neg_iff, div_le_one (by positivity)]
          linarith
        linarith
      have hbern := one_add_mul_le_pow hc_ge n
      have hhalf : (1 / 2 : ℝ) ≤ (1 - 1 / (2 * (n : ℝ))) ^ n := by
        have h1 : (n : ℝ) * (-1 / (2 * (n : ℝ))) = -(1 / 2 : ℝ) := by
          field_simp
        have h2 : 1 + (-1 / (2 * (n : ℝ))) = 1 - 1 / (2 * (n : ℝ)) := by ring
        rw [h2, h1] at hbern
        linarith
      have hbase_nonneg : 0 ≤ 1 - 1 / (2 * (n : ℝ)) := by
        rw [sub_nonneg, div_le_one (by positivity)]
        linarith
      have hvn_ge : (1 / 2 : ℝ) ≤ v ^ n :=
        hhalf.trans (pow_le_pow_left₀ hbase_nonneg hvc.le n)
      have hprod : (3 / 2 : ℝ) ≤ (2 * (n : ℝ) - 1) * v ^ n := by
        nlinarith
      have h5 : (1 : ℝ) / (2 * (n : ℝ)) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      linarith

private lemma pow_C_add_X_split {x : ℝ} (hx : 0 ≤ x) :
    ∀ r : ℕ, ∃ P : PowerSeries ℝ, NonnegPS P ∧ (PowerSeries.C x + X) ^ r = PowerSeries.C (x ^ r) + P
  | 0 => ⟨0, fun _ => by simp, by simp⟩
  | r + 1 => by
      obtain ⟨P, hP, hEq⟩ := pow_C_add_X_split hx r
      refine ⟨PowerSeries.C (x ^ r) * X + P * (PowerSeries.C x + X), ?_, ?_⟩
      · exact nonnegPS_add (nonnegPS_mul (nonnegPS_C (pow_nonneg hx r)) nonnegPS_X)
          (nonnegPS_mul hP (nonnegPS_add (nonnegPS_C hx) nonnegPS_X))
      · rw [pow_succ, hEq, pow_succ, map_mul]
        ring

private lemma pow_add_nonneg_split {b₀ : ℝ} (hb₀ : 0 ≤ b₀) {Bplus : PowerSeries ℝ}
    (hB : NonnegPS Bplus) :
    ∀ r : ℕ, 1 ≤ r → ∃ P : PowerSeries ℝ, NonnegPS P ∧
      (PowerSeries.C b₀ + Bplus) ^ r =
        PowerSeries.C (b₀ ^ r) + PowerSeries.C ((r : ℝ) * b₀ ^ (r - 1)) * Bplus + P
  | 0, hr => by omega
  | 1, _ => ⟨0, fun _ => by simp, by simp⟩
  | r + 2, _ => by
      obtain ⟨P, hP, hEq⟩ := pow_add_nonneg_split hb₀ hB (r + 1) (by omega)
      refine ⟨PowerSeries.C (((r + 1 : ℕ) : ℝ) * b₀ ^ r) * Bplus ^ 2 + P * (PowerSeries.C b₀ + Bplus), ?_, ?_⟩
      · refine nonnegPS_add ?_ ?_
        · exact nonnegPS_mul (nonnegPS_C (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hb₀ r)))
            (nonnegPS_pow hB 2)
        · exact nonnegPS_mul hP (nonnegPS_add (nonnegPS_C hb₀) hB)
      · rw [pow_succ, hEq]
        simp only [Nat.add_sub_cancel]
        have hc1 : PowerSeries.C (b₀ ^ (r + 1)) * Bplus +
              PowerSeries.C (((r + 1 : ℕ) : ℝ) * b₀ ^ r) * Bplus * PowerSeries.C b₀ =
            PowerSeries.C (((r + 2 : ℕ) : ℝ) * b₀ ^ (r + 1)) * Bplus := by
          rw [mul_right_comm (PowerSeries.C (((r + 1 : ℕ) : ℝ) * b₀ ^ r)) Bplus (PowerSeries.C b₀),
            ← map_mul, ← add_mul, ← map_add]
          congr 1
          congr 1
          push_cast
          ring
        have hc2 : PowerSeries.C (b₀ ^ (r + 1)) * PowerSeries.C b₀ = PowerSeries.C (b₀ ^ (r + 2)) := by
          rw [← map_mul, ← pow_succ]
        calc
          (PowerSeries.C (b₀ ^ (r + 1)) + PowerSeries.C (((r + 1 : ℕ) : ℝ) * b₀ ^ r) * Bplus + P) *
                (PowerSeries.C b₀ + Bplus)
              = PowerSeries.C (b₀ ^ (r + 1)) * PowerSeries.C b₀ +
                  (PowerSeries.C (b₀ ^ (r + 1)) * Bplus +
                    PowerSeries.C (((r + 1 : ℕ) : ℝ) * b₀ ^ r) * Bplus * PowerSeries.C b₀) +
                  (PowerSeries.C (((r + 1 : ℕ) : ℝ) * b₀ ^ r) * (Bplus * Bplus) +
                    P * (PowerSeries.C b₀ + Bplus)) := by ring
          _ = PowerSeries.C (b₀ ^ (r + 2)) +
                PowerSeries.C (((r + 2 : ℕ) : ℝ) * b₀ ^ (r + 1)) * Bplus +
                (PowerSeries.C (((r + 1 : ℕ) : ℝ) * b₀ ^ r) * Bplus ^ 2 +
                  P * (PowerSeries.C b₀ + Bplus)) := by rw [hc1, hc2, ← pow_two]

end ShiftAndMajorant

section MainProof

private lemma catalan_le_four_pow (k : ℕ) : (catalan k : ℝ) ≤ (4 : ℝ) ^ k := by
  exact_mod_cast (by
    rw [catalan_eq_centralBinom_div]
    exact le_trans (Nat.div_le_self _ _) (Nat.centralBinom_le_four_pow k))

private lemma catalan_le_succ (k : ℕ) : catalan k ≤ catalan (k + 1) := by
  rw [catalan_succ]
  have h0 := Finset.single_le_sum (s := Finset.univ)
    (f := fun i : Fin (k + 1) => catalan i * catalan (k - i))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ ⟨0, Nat.zero_lt_succ k⟩)
  simpa using h0

private lemma tendsto_range_sum_le {g : ℕ → ℝ} (hg : ∀ j : ℕ, 0 ≤ g j)
    {R B : ℝ} (hR : 0 < R)
    (hle : ∀ x : ℝ, 0 ≤ x → x < R → Summable (fun j => g j * x ^ j) ∧ ∑' j, g j * x ^ j ≤ B) :
    Summable (fun j => g j * R ^ j) ∧ ∑' j, g j * R ^ j ≤ B := by
  let x : ℕ → ℝ := fun t => R * (1 - 1 / ((t : ℝ) + 2))
  have hx_nonneg : ∀ t : ℕ, 0 ≤ x t := by
    intro t
    refine mul_nonneg hR.le ?_
    rw [sub_nonneg, div_le_one (by positivity)]
    linarith
  have hx_lt : ∀ t : ℕ, x t < R := by
    intro t
    have hlt1 : 1 - 1 / ((t : ℝ) + 2) < 1 := by
      have hpos : 0 < 1 / ((t : ℝ) + 2) := by positivity
      linarith
    simpa [x] using mul_lt_mul_of_pos_left hlt1 hR
  have hx_tend : Filter.Tendsto x Filter.atTop (nhds R) := by
    have hnat : Filter.Tendsto (fun t : ℕ => (t : ℝ) + 2) Filter.atTop Filter.atTop :=
      (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds
    have h0 : Filter.Tendsto (fun t : ℕ => 1 / ((t : ℝ) + 2)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hnat
    have h1 : Filter.Tendsto (fun t : ℕ => 1 - 1 / ((t : ℝ) + 2)) Filter.atTop (nhds (1 - 0)) :=
      tendsto_const_nhds.sub h0
    simpa [x] using tendsto_const_nhds.mul h1
  have hrange : ∀ N : ℕ, ∑ j ∈ Finset.range N, g j * R ^ j ≤ B := by
    intro N
    let φ : ℝ → ℝ := fun y => ∑ j ∈ Finset.range N, g j * y ^ j
    have hcont : Continuous φ :=
      continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_pow j)
    have hle_t : ∀ t : ℕ, φ (x t) ≤ B := by
      intro t
      obtain ⟨hs, htsum⟩ := hle (x t) (hx_nonneg t) (hx_lt t)
      have hsum_le := hs.sum_le_tsum (Finset.range N)
        (fun j _ => mul_nonneg (hg j) (pow_nonneg (hx_nonneg t) j))
      exact hsum_le.trans htsum
    exact le_of_tendsto (hcont.continuousAt.tendsto.comp hx_tend) (Filter.Eventually.of_forall hle_t)
  exact ⟨summable_of_sum_range_le (fun j => mul_nonneg (hg j) (pow_nonneg hR.le j)) hrange,
    Real.tsum_le_of_sum_range_le (fun j => mul_nonneg (hg j) (pow_nonneg hR.le j)) hrange⟩

private lemma summable_add_of_shift {a : ℕ → ℝ} (ha : ∀ k : ℕ, 0 ≤ a k)
    {R h : ℝ} (hR : 0 ≤ R) (hh : 0 ≤ h)
    (hshift : ∀ m : ℕ, Summable fun j : ℕ => (Nat.choose (m + j) m : ℝ) * a (m + j) * R ^ j)
    (houter : Summable fun m : ℕ =>
      (∑' j : ℕ, (Nat.choose (m + j) m : ℝ) * a (m + j) * R ^ j) * h ^ m) :
    Summable fun k : ℕ => a k * (R + h) ^ k := by
  refine summable_of_sum_range_le
    (c := ∑' m : ℕ, (∑' j : ℕ, (Nat.choose (m + j) m : ℝ) * a (m + j) * R ^ j) * h ^ m)
    (fun k => mul_nonneg (ha k) (pow_nonneg (add_nonneg hR hh) k)) fun N => ?_
  let f : ℕ → ℕ → ℝ := fun k m =>
    if m ≤ k then (Nat.choose k m : ℝ) * a k * R ^ (k - m) * h ^ m else 0
  have hf_nonneg : ∀ k m : ℕ, 0 ≤ f k m := by
    intro k m
    dsimp only [f]
    split_ifs
    · exact mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (ha k))
        (pow_nonneg hR _)) (pow_nonneg hh m)
    · exact le_rfl
  have hrow : ∀ k ∈ Finset.range N, a k * (R + h) ^ k = ∑ m ∈ Finset.range N, f k m := by
    intro k hk
    rw [Finset.mem_range] at hk
    have hsub : Finset.range (k + 1) ⊆ Finset.range N := Finset.range_mono (by omega)
    have hcut : ∑ m ∈ Finset.range N, f k m = ∑ m ∈ Finset.range (k + 1), f k m := by
      symm
      refine Finset.sum_subset hsub fun m _ hm => ?_
      rw [Finset.mem_range, not_lt] at hm
      dsimp only [f]
      exact if_neg (by omega)
    rw [hcut]
    have hbin : a k * (R + h) ^ k = ∑ m ∈ Finset.range (k + 1),
        (Nat.choose k m : ℝ) * a k * R ^ (k - m) * h ^ m := by
      rw [add_comm R h, add_pow h R k, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      ring
    rw [hbin]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finset.mem_range] at hm
    dsimp only [f]
    exact (if_pos (by omega)).symm
  have hcol : ∀ m ∈ Finset.range N, ∑ k ∈ Finset.range N, f k m ≤
      (∑' j : ℕ, (Nat.choose (m + j) m : ℝ) * a (m + j) * R ^ j) * h ^ m := by
    intro m _
    have hle1 : ∑ k ∈ Finset.range N, f k m ≤ ∑ k ∈ Finset.range (m + N), f k m :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
        fun k _ _ => hf_nonneg k m
    have hsplit : ∑ k ∈ Finset.range (m + N), f k m =
        ∑ j ∈ Finset.range N, (Nat.choose (m + j) m : ℝ) * a (m + j) * R ^ j * h ^ m := by
      rw [Finset.sum_range_add]
      have hzero : ∑ k ∈ Finset.range m, f k m = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        rw [Finset.mem_range] at hk
        dsimp only [f]
        exact if_neg (by omega)
      rw [hzero, zero_add]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [f]
      rw [if_pos (by omega), Nat.add_sub_cancel_left]
    have hts : ∑ j ∈ Finset.range N, (Nat.choose (m + j) m : ℝ) * a (m + j) * R ^ j ≤
        ∑' j : ℕ, (Nat.choose (m + j) m : ℝ) * a (m + j) * R ^ j :=
      (hshift m).sum_le_tsum (Finset.range N) fun j _ =>
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (ha _)) (pow_nonneg hR j)
    rw [hsplit, ← Finset.sum_mul] at hle1
    exact hle1.trans (mul_le_mul_of_nonneg_right hts (pow_nonneg hh m))
  calc
    ∑ k ∈ Finset.range N, a k * (R + h) ^ k
        = ∑ k ∈ Finset.range N, ∑ m ∈ Finset.range N, f k m := Finset.sum_congr rfl hrow
    _ = ∑ m ∈ Finset.range N, ∑ k ∈ Finset.range N, f k m := Finset.sum_comm
    _ ≤ ∑ m ∈ Finset.range N,
          (∑' j : ℕ, (Nat.choose (m + j) m : ℝ) * a (m + j) * R ^ j) * h ^ m :=
        Finset.sum_le_sum hcol
    _ ≤ ∑' m : ℕ, (∑' j : ℕ, (Nat.choose (m + j) m : ℝ) * a (m + j) * R ^ j) * h ^ m :=
        houter.sum_le_tsum (Finset.range N) fun m _ =>
          mul_nonneg (tsum_nonneg fun j =>
            mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (ha _)) (pow_nonneg hR j))
            (pow_nonneg hh m)

private noncomputable def majSeq (eps B : ℝ) (m : ℕ) : ℝ :=
  if m = 0 then 2 else eps * B ^ m * (catalan (m - 1) : ℝ)

private lemma majSeq_nonneg {eps B : ℝ} (heps : 0 ≤ eps) (hB : 0 ≤ B) (m : ℕ) :
    0 ≤ majSeq eps B m := by
  unfold majSeq
  split_ifs
  · norm_num
  · positivity

private lemma shift_le_majorant {n : ℕ} (hn : 2 ≤ n) {F_r : PowerSeries ℝ}
    (hFr_nonneg : NonnegPS F_r)
    (hFr_eq : F_r + X ^ n * F_r ^ (2 * n) = 1 + X * F_r ^ 2)
    (hFr_eval_eq : ∀ x : ℝ, 0 ≤ x → EvalSummable F_r x →
      evalPS F_r x + x ^ n * (evalPS F_r x) ^ (2 * n) = 1 + x * (evalPS F_r x) ^ 2)
    (hFr_lt_two : ∀ x : ℝ, 0 ≤ x → EvalSummable F_r x →
      1 ≤ evalPS F_r x ∧ evalPS F_r x < 2)
    {R : ℝ} (hR_pos : 0 < R)
    (hIco_summable : ∀ x : ℝ, 0 ≤ x → x < R → EvalSummable F_r x ∧ evalPS F_r x ≤ 2)
    (hR_sum : EvalSummable F_r R) :
    ∀ x : ℝ, 0 ≤ x → x < R → ∀ m : ℕ,
      (shiftPS F_r x).coeff m ≤ majSeq (1 / (2 * (4 * (n : ℝ) * R + 1)))
        (2 * (4 * (n : ℝ)) * (4 + 1 / (2 * (4 * (n : ℝ) * R + 1))) +
          8 * (4 * (n : ℝ)) / (1 / (2 * (4 * (n : ℝ) * R + 1))) + 1) m := by
  let K : ℝ := 4 * (n : ℝ)
  let eps : ℝ := 1 / (2 * (K * R + 1))
  let B : ℝ := 2 * K * (4 + eps) + 8 * K / eps + 1
  have hK_pos : 0 < K := by positivity
  have heps_pos : 0 < eps := by positivity
  have hB_pos : 1 ≤ B := by
    have : 0 ≤ 2 * K * (4 + eps) + 8 * K / eps := by positivity
    linarith
  have hM_nonneg : ∀ m : ℕ, 0 ≤ majSeq eps B m := majSeq_nonneg heps_pos.le (by linarith)
  intro x hx hxR m
  have hsx := (hIco_summable x hx hxR).1
  have hbd := hFr_lt_two x hx hsx
  let Bx : PowerSeries ℝ := shiftPS F_r x
  have hBx_nonneg : NonnegPS Bx := shiftPS_nonneg hFr_nonneg hx
  have hBx0 : Bx.coeff 0 = evalPS F_r x := shiftPS_zero_coeff F_r x
  have hBx_eq : Bx + (PowerSeries.C x + X) ^ n * Bx ^ (2 * n) =
      1 + (PowerSeries.C x + X) * Bx ^ 2 := by
    have hF2 : EvalSummable (F_r ^ 2) R := evalSummable_pow hFr_nonneg hR_pos.le hR_sum 2
    have hF2n : EvalSummable (F_r ^ (2 * n)) R :=
      evalSummable_pow hFr_nonneg hR_pos.le hR_sum (2 * n)
    have hX2 : EvalSummable (X * F_r ^ 2) R := by
      simpa [pow_one] using evalSummable_X_pow_mul hF2 1
    have hXn2n : EvalSummable (X ^ n * F_r ^ (2 * n)) R :=
      evalSummable_X_pow_mul hF2n n
    have hs1 := congrArg (fun G => shiftPS G x) hFr_eq
    rw [shiftPS_add hFr_nonneg (nonnegPS_mul (nonnegPS_pow nonnegPS_X n)
        (nonnegPS_pow hFr_nonneg (2 * n))) hx hxR hR_sum hXn2n,
      shiftPS_add nonnegPS_one (nonnegPS_mul nonnegPS_X (nonnegPS_pow hFr_nonneg 2))
        hx hxR (evalSummable_one R) hX2,
      shiftPS_one,
      shiftPS_mul nonnegPS_X (nonnegPS_pow hFr_nonneg 2) hx hxR
        (by simpa [pow_one] using evalSummable_X_pow_mul (evalSummable_one R) 1) hF2,
      shiftPS_mul (nonnegPS_pow nonnegPS_X n) (nonnegPS_pow hFr_nonneg (2 * n)) hx hxR
        (by simpa using evalSummable_X_pow_mul (evalSummable_one R) n) hF2n,
      shiftPS_X,
      shiftPS_pow nonnegPS_X hx hxR
        (by simpa [pow_one] using evalSummable_X_pow_mul (evalSummable_one R) 1) n,
      shiftPS_X,
      shiftPS_pow hFr_nonneg hx hxR hR_sum 2,
      shiftPS_pow hFr_nonneg hx hxR hR_sum (2 * n)] at hs1
    exact hs1
  let Bzero : PowerSeries ℝ := PowerSeries.C (Bx.coeff 0)
  let Bplus : PowerSeries ℝ := Bx - Bzero
  have hBplus_nonneg : NonnegPS Bplus := by
    intro k
    cases k with
    | zero => simp [Bplus, Bzero]
    | succ k =>
      rw [map_sub, show Bzero.coeff (k + 1) = 0 from by simp [Bzero]]
      rw [sub_zero]
      exact hBx_nonneg (k + 1)
  have hBplus_zero : Bplus.coeff 0 = 0 := by simp [Bplus, Bzero]
  have hBplus_succ : ∀ k : ℕ, Bplus.coeff (k + 1) = Bx.coeff (k + 1) := by
    intro k
    simp [Bplus, Bzero]
  have hBx_split : Bx = Bzero + Bplus := by simp [Bplus]
  obtain ⟨P₁, hP₁, hC_split⟩ := pow_C_add_X_split hx n
  obtain ⟨P₂, hP₂, hB_pow_split⟩ :=
    pow_add_nonneg_split (hBx_nonneg 0) hBplus_nonneg (2 * n) (by omega)
  have hC_split' : (PowerSeries.C x + X) ^ n * Bx ^ (2 * n) =
      PowerSeries.C (x ^ n) * Bzero ^ (2 * n) +
        PowerSeries.C (2 * (n : ℝ) * x ^ n * Bx.coeff 0 ^ (2 * n - 1)) * Bplus +
        (PowerSeries.C (x ^ n) * P₂ + P₁ * Bx ^ (2 * n)) := by
    have h1 : Bzero ^ (2 * n) = PowerSeries.C (Bx.coeff 0 ^ (2 * n)) := by simp [Bzero]
    have hc_eq : PowerSeries.C (x ^ n) * (PowerSeries.C (((2 * n : ℕ) : ℝ) * Bx.coeff 0 ^ (2 * n - 1)) * Bplus) =
        PowerSeries.C (2 * (n : ℝ) * x ^ n * Bx.coeff 0 ^ (2 * n - 1)) * Bplus := by
      rw [← mul_assoc, ← map_mul]
      congr 2
      push_cast
      ring
    have hfirst : PowerSeries.C (x ^ n) * Bx ^ (2 * n) =
        PowerSeries.C (x ^ n) * Bzero ^ (2 * n) +
          PowerSeries.C (2 * (n : ℝ) * x ^ n * Bx.coeff 0 ^ (2 * n - 1)) * Bplus +
          PowerSeries.C (x ^ n) * P₂ := by
      conv_lhs => rw [hBx_split, hB_pow_split, mul_add, mul_add, hc_eq]
      rw [← h1]
    rw [hC_split, add_mul, hfirst]
    ring
  have hR_split' : (PowerSeries.C x + X) * Bx ^ 2 =
      PowerSeries.C x * Bzero ^ 2 + PowerSeries.C (2 * x * Bx.coeff 0) * Bplus +
        PowerSeries.C x * Bplus ^ 2 + X * Bx ^ 2 := by
    have hR1 : PowerSeries.C x * (2 * Bzero * Bplus) =
        PowerSeries.C (2 * x * Bx.coeff 0) * Bplus := by
      simp only [Bzero, show (2 : PowerSeries ℝ) = PowerSeries.C 2 from (map_ofNat _ 2).symm]
      rw [← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul]
      congr 2
      ring
    have hfirstR : PowerSeries.C x * Bx ^ 2 =
        PowerSeries.C x * Bzero ^ 2 + PowerSeries.C (2 * x * Bx.coeff 0) * Bplus +
          PowerSeries.C x * Bplus ^ 2 := by
      conv_lhs => rw [hBx_split, add_sq Bzero Bplus, mul_add, mul_add, hR1]
    rw [add_mul, hfirstR]
  have hderiv_pos : 1 / K ≤ 1 - 2 * x * Bx.coeff 0 + 2 * (n : ℝ) * x ^ n * Bx.coeff 0 ^ (2 * n - 1) := by
    let t := Bx.coeff 0
    have ht1 : 1 ≤ t := by
      change 1 ≤ Bx.coeff 0
      rw [hBx0]
      exact hbd.1
    have ht2 : t < 2 := by
      change Bx.coeff 0 < 2
      rw [hBx0]
      exact hbd.2
    have hlow := poly_deriv_lower hn (mul_nonneg hx (sq_nonneg t))
    have heq_t : t * (1 - 2 * x * t + 2 * (n : ℝ) * x ^ n * t ^ (2 * n - 1)) =
        1 - x * t ^ 2 + (2 * (n : ℝ) - 1) * (x * t ^ 2) ^ n := by
      have heval := hFr_eval_eq x hx hsx
      have hpow1 : t * t ^ (2 * n - 1) = t ^ (2 * n) := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      have hxn_eq : x ^ n * t ^ (2 * n) = (x * t ^ 2) ^ n := by
        rw [mul_pow, ← pow_mul, mul_comm 2 n]
      have hts : t = 1 + x * t ^ 2 - x ^ n * t ^ (2 * n) := by
        have hev : t + x ^ n * t ^ (2 * n) = 1 + x * t ^ 2 := by
          change Bx.coeff 0 + x ^ n * (Bx.coeff 0) ^ (2 * n) = 1 + x * (Bx.coeff 0) ^ 2
          rw [hBx0]
          exact heval
        linarith
      rw [hxn_eq] at hts
      have hlhs : t * (1 - 2 * x * t + 2 * (n : ℝ) * x ^ n * t ^ (2 * n - 1)) =
          t - 2 * (x * t ^ 2) + 2 * (n : ℝ) * (x * t ^ 2) ^ n := by
        rw [← hxn_eq, ← hpow1]
        ring
      linarith
    have hlow2 : 1 / (2 * (n : ℝ)) ≤ t * (1 - 2 * x * t + 2 * (n : ℝ) * x ^ n * t ^ (2 * n - 1)) := by
      linarith
    have hn0 : (0 : ℝ) < 1 / (2 * (n : ℝ)) := by positivity
    have hpos_lhs : 0 < 1 - 2 * x * t + 2 * (n : ℝ) * x ^ n * t ^ (2 * n - 1) := by
      nlinarith
    have hmul2 : 1 / (2 * (n : ℝ)) ≤ 2 * (1 - 2 * x * t + 2 * (n : ℝ) * x ^ n * t ^ (2 * n - 1)) :=
      hlow2.trans (by nlinarith)
    calc
      1 / K = (1 / (2 * (n : ℝ))) / 2 := by unfold K; ring
      _ ≤ 1 - 2 * x * t + 2 * (n : ℝ) * x ^ n * t ^ (2 * n - 1) := by linarith
  have hstep : ∀ k : ℕ, 1 ≤ k →
      Bx.coeff k ≤ K * (R * (Bplus ^ 2).coeff k + (Bx ^ 2).coeff (k - 1)) := by
    intro k hk
    have hk_eq := congrArg (coeff k) hBx_eq
    rw [map_add, map_add, hC_split', hR_split'] at hk_eq
    have h0_1 : (PowerSeries.C (x ^ n) * Bzero ^ (2 * n)).coeff k = 0 := by
      rw [show PowerSeries.C (x ^ n) * Bzero ^ (2 * n) =
          PowerSeries.C (x ^ n * Bx.coeff 0 ^ (2 * n)) by simp [Bzero]]
      rw [coeff_C, if_neg (by omega)]
    have h0_2 : (1 : PowerSeries ℝ).coeff k = 0 := by
      rw [PowerSeries.coeff_one, if_neg (by omega)]
    have h0_3 : (PowerSeries.C x * Bzero ^ 2).coeff k = 0 := by
      rw [show PowerSeries.C x * Bzero ^ 2 = PowerSeries.C (x * Bx.coeff 0 ^ 2) by simp [Bzero]]
      rw [coeff_C, if_neg (by omega)]
    have hnonneg_rest : 0 ≤ (PowerSeries.C (x ^ n) * P₂ + P₁ * Bx ^ (2 * n)).coeff k :=
      nonnegPS_add (nonnegPS_mul (nonnegPS_C (pow_nonneg hx n)) hP₂)
        (nonnegPS_mul hP₁ (nonnegPS_pow hBx_nonneg (2 * n))) k
    rw [map_add, coeff_C_mul] at hnonneg_rest
    have hBplusk : Bplus.coeff k = Bx.coeff k := by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
      exact hBplus_succ j
    have hXk : (X * Bx ^ 2).coeff k = (Bx ^ 2).coeff (k - 1) := by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
      rw [coeff_succ_X_mul, Nat.add_sub_cancel]
    simp only [map_add] at hk_eq
    rw [h0_1, zero_add, h0_2, zero_add, h0_3, zero_add,
      coeff_C_mul, coeff_C_mul, coeff_C_mul, coeff_C_mul, hBplusk, hXk] at hk_eq
    have hmain_le : (1 - 2 * x * Bx.coeff 0 + 2 * (n : ℝ) * x ^ n * Bx.coeff 0 ^ (2 * n - 1)) * Bx.coeff k ≤
        x * (Bplus ^ 2).coeff k + (Bx ^ 2).coeff (k - 1) := by
      linarith
    have hxR_le : x * (Bplus ^ 2).coeff k ≤ R * (Bplus ^ 2).coeff k :=
      mul_le_mul_of_nonneg_right hxR.le (nonnegPS_pow hBplus_nonneg 2 k)
    have h1K : (1 / K) * Bx.coeff k ≤ R * (Bplus ^ 2).coeff k + (Bx ^ 2).coeff (k - 1) :=
      (mul_le_mul_of_nonneg_right hderiv_pos (hBx_nonneg k)).trans (hmain_le.trans (by linarith))
    have hmulK := mul_le_mul_of_nonneg_left h1K hK_pos.le
    rw [← mul_assoc, mul_one_div_cancel hK_pos.ne', one_mul] at hmulK
    exact hmulK
  change Bx.coeff m ≤ majSeq eps B m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    cases m with
    | zero =>
      rw [hBx0]
      simpa [majSeq] using hbd.2.le
    | succ m =>
      have hst := hstep (m + 1) (by omega)
      rw [Nat.add_sub_cancel] at hst
      cases m with
      | zero =>
        have hBplus1 : (Bplus ^ 2).coeff 1 = 0 := by
          rw [pow_two, coeff_mul,
            Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => Bplus.coeff i * Bplus.coeff j),
            Finset.sum_range_succ, Finset.sum_range_one]
          simp [hBplus_zero]
        have hBx0_sq : (Bx ^ 2).coeff 0 ≤ 4 := by
          rw [pow_two, coeff_mul]
          simp only [Nat.antidiagonal_zero, Finset.sum_singleton]
          nlinarith [ih 0 (by omega), hBx_nonneg 0]
        have hK4 : Bx.coeff 1 ≤ 4 * K := by
          rw [hBplus1, mul_zero, zero_add] at hst
          have hle : K * (Bx ^ 2).coeff 0 ≤ K * 4 := mul_le_mul_of_nonneg_left hBx0_sq hK_pos.le
          linarith
        have hM1 : majSeq eps B 1 = eps * B := by simp [majSeq]
        rw [hM1]
        have hepsB : 4 * K ≤ eps * B := by
          have hB_def : B = 2 * K * (4 + eps) + 8 * K / eps + 1 := rfl
          rw [hB_def, mul_add, mul_add, mul_div_cancel₀ _ heps_pos.ne']
          have hrest_nonneg : 0 ≤ eps * (2 * K * (4 + eps)) + eps * 1 := by positivity
          linarith
        exact hK4.trans hepsB
      | succ m' =>
        rw [show m' + 1 + 1 = m' + 2 from rfl] at hst
        have hBplus_sum : (Bplus ^ 2).coeff (m' + 2) ≤ eps ^ 2 * B ^ (m' + 2) * (catalan (m' + 1) : ℝ) := by
          rw [pow_two, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => Bplus.coeff i * Bplus.coeff j)]
          have hzero0 : Bplus.coeff 0 * Bplus.coeff (m' + 2) = 0 := by simp [hBplus_zero]
          have hzerom : Bplus.coeff (m' + 2) * Bplus.coeff 0 = 0 := by simp [hBplus_zero]
          have hsplit : ∑ i ∈ Finset.range (m' + 3), Bplus.coeff i * Bplus.coeff (m' + 2 - i) =
              ∑ i ∈ Finset.range (m' + 1), Bplus.coeff (i + 1) * Bplus.coeff (m' + 1 - i) := by
            rw [Finset.sum_range_succ, Nat.sub_self, hzerom, add_zero, Finset.sum_range_succ',
              Nat.sub_zero, hzero0, add_zero]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [show m' + 2 - (i + 1) = m' + 1 - i by omega]
          rw [hsplit]
          have hterm : ∀ i ∈ Finset.range (m' + 1),
              Bplus.coeff (i + 1) * Bplus.coeff (m' + 1 - i) ≤
                eps ^ 2 * B ^ (m' + 2) * ((catalan i : ℝ) * (catalan (m' - i) : ℝ)) := by
            intro i hi
            rw [Finset.mem_range] at hi
            have hi1 : Bplus.coeff (i + 1) ≤ majSeq eps B (i + 1) := by
              rw [hBplus_succ]
              exact ih (i + 1) (by omega)
            have hi2 : Bplus.coeff (m' + 1 - i) ≤ majSeq eps B (m' + 1 - i) := by
              rw [show m' + 1 - i = (m' - i) + 1 by omega, hBplus_succ]
              exact ih ((m' - i) + 1) (by omega)
            have hmul := mul_le_mul hi1 hi2 (hBplus_nonneg _) (hM_nonneg _)
            have hM1 : majSeq eps B (i + 1) = eps * B ^ (i + 1) * (catalan i : ℝ) := by simp [majSeq]
            have hM2 : majSeq eps B (m' + 1 - i) = eps * B ^ (m' + 1 - i) * (catalan (m' - i) : ℝ) := by
              rw [show m' + 1 - i = (m' - i) + 1 by omega]
              simp [majSeq]
            rw [hM1, hM2] at hmul
            refine hmul.trans (le_of_eq ?_)
            have hexp : (i + 1) + (m' + 1 - i) = m' + 2 := by omega
            calc
              eps * B ^ (i + 1) * (catalan i : ℝ) * (eps * B ^ (m' + 1 - i) * (catalan (m' - i) : ℝ))
                  = eps ^ 2 * (B ^ (i + 1) * B ^ (m' + 1 - i)) * ((catalan i : ℝ) * (catalan (m' - i) : ℝ)) := by ring
              _ = eps ^ 2 * B ^ (m' + 2) * ((catalan i : ℝ) * (catalan (m' - i) : ℝ)) := by
                  rw [← pow_add, hexp]
          refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
          rw [← Finset.mul_sum, ← Nat.sum_antidiagonal_eq_sum_range_succ
            (fun u v => (catalan u : ℝ) * (catalan v : ℝ))]
          rw [show (∑ p ∈ HasAntidiagonal.antidiagonal m', (catalan p.1 : ℝ) * (catalan p.2 : ℝ)) =
              (catalan (m' + 1) : ℝ) by rw [catalan_succ', Nat.cast_sum]; simp]
        have hBx2_sum : (Bx ^ 2).coeff (m' + 1) ≤
            (4 * eps + eps ^ 2) * B ^ (m' + 1) * (catalan (m' + 1) : ℝ) := by
          rw [pow_two, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => Bx.coeff i * Bx.coeff j)]
          rw [Finset.sum_range_succ', Finset.sum_range_succ, Nat.sub_zero, Nat.sub_self]
          have h0_le : Bx.coeff 0 ≤ 2 := by simpa [majSeq] using ih 0 (by omega)
          have hm1_le : Bx.coeff (m' + 1) ≤ eps * B ^ (m' + 1) * (catalan m' : ℝ) := by
            simpa [majSeq] using ih (m' + 1) (by omega)
          have hc_mono : (catalan m' : ℝ) ≤ (catalan (m' + 1) : ℝ) := by
            exact_mod_cast catalan_le_succ m'
          have h0_prod : Bx.coeff 0 * Bx.coeff (m' + 1) ≤
              2 * eps * B ^ (m' + 1) * (catalan (m' + 1) : ℝ) := by
            have h1 := mul_le_mul h0_le hm1_le (hBx_nonneg (m' + 1)) (by norm_num)
            have h2 : 2 * (eps * B ^ (m' + 1) * (catalan m' : ℝ)) ≤
                2 * eps * B ^ (m' + 1) * (catalan (m' + 1) : ℝ) := by
              have : 0 ≤ 2 * eps * B ^ (m' + 1) := by positivity
              nlinarith
            exact h1.trans h2
          have hm_prod : Bx.coeff (m' + 1) * Bx.coeff 0 ≤
              2 * eps * B ^ (m' + 1) * (catalan (m' + 1) : ℝ) := by
            rw [mul_comm]
            exact h0_prod
          have hmid : ∑ i ∈ Finset.range m', Bx.coeff (i + 1) * Bx.coeff (m' + 1 - (i + 1)) ≤
              eps ^ 2 * B ^ (m' + 1) * (catalan (m' + 1) : ℝ) := by
            cases m' with
            | zero =>
              simp only [Finset.range_zero, Finset.sum_empty]
              positivity
            | succ m'' =>
              have hterm2 : ∀ i ∈ Finset.range (m'' + 1),
                  Bx.coeff (i + 1) * Bx.coeff (m'' + 2 - (i + 1)) ≤
                    eps ^ 2 * B ^ (m'' + 2) * ((catalan i : ℝ) * (catalan (m'' - i) : ℝ)) := by
                intro i hi
                rw [Finset.mem_range] at hi
                have hi1 : Bx.coeff (i + 1) ≤ eps * B ^ (i + 1) * (catalan i : ℝ) := by
                  simpa [majSeq] using ih (i + 1) (by omega)
                have hi2 : Bx.coeff (m'' + 2 - (i + 1)) ≤
                    eps * B ^ (m'' + 2 - (i + 1)) * (catalan (m'' - i) : ℝ) := by
                  rw [show m'' + 2 - (i + 1) = (m'' - i) + 1 by omega]
                  simpa [majSeq] using ih ((m'' - i) + 1) (by omega)
                have hmul := mul_le_mul hi1 hi2 (hBx_nonneg _) (by positivity)
                refine hmul.trans (le_of_eq ?_)
                have hexp : (i + 1) + (m'' + 2 - (i + 1)) = m'' + 2 := by omega
                calc
                  eps * B ^ (i + 1) * (catalan i : ℝ) *
                        (eps * B ^ (m'' + 2 - (i + 1)) * (catalan (m'' - i) : ℝ))
                      = eps ^ 2 * (B ^ (i + 1) * B ^ (m'' + 2 - (i + 1))) *
                          ((catalan i : ℝ) * (catalan (m'' - i) : ℝ)) := by ring
                  _ = eps ^ 2 * B ^ (m'' + 2) * ((catalan i : ℝ) * (catalan (m'' - i) : ℝ)) := by
                      rw [← pow_add, hexp]
              have hsum2 : ∑ i ∈ Finset.range (m'' + 1),
                    Bx.coeff (i + 1) * Bx.coeff (m'' + 2 - (i + 1)) ≤
                  eps ^ 2 * B ^ (m'' + 2) * (catalan (m'' + 1) : ℝ) := by
                refine (Finset.sum_le_sum hterm2).trans (le_of_eq ?_)
                rw [← Finset.mul_sum, ← Nat.sum_antidiagonal_eq_sum_range_succ
                  (fun u v => (catalan u : ℝ) * (catalan v : ℝ))]
                rw [show (∑ p ∈ HasAntidiagonal.antidiagonal m'', (catalan p.1 : ℝ) * (catalan p.2 : ℝ)) =
                    (catalan (m'' + 1) : ℝ) by rw [catalan_succ', Nat.cast_sum]; simp]
              have hc2 : (catalan (m'' + 1) : ℝ) ≤ (catalan (m'' + 2) : ℝ) := by
                exact_mod_cast catalan_le_succ (m'' + 1)
              have hmul_c : eps ^ 2 * B ^ (m'' + 2) * (catalan (m'' + 1) : ℝ) ≤
                  eps ^ 2 * B ^ (m'' + 2) * (catalan (m'' + 2) : ℝ) :=
                mul_le_mul_of_nonneg_left hc2 (by positivity)
              exact hsum2.trans hmul_c
          have hstep_sum : (∑ i ∈ Finset.range m', Bx.coeff (i + 1) * Bx.coeff (m' + 1 - (i + 1))) +
                Bx.coeff (m' + 1) * Bx.coeff 0 + Bx.coeff 0 * Bx.coeff (m' + 1) ≤
              (4 * eps + eps ^ 2) * B ^ (m' + 1) * (catalan (m' + 1) : ℝ) := by
            linarith
          simpa [Finset.sum_range_succ, Nat.sub_self] using hstep_sum
        have hM2 : majSeq eps B (m' + 2) = eps * B ^ (m' + 2) * (catalan (m' + 1) : ℝ) := by
          simp [majSeq]
        rw [hM2]
        have hcomb : K * (R * (Bplus ^ 2).coeff (m' + 2) + (Bx ^ 2).coeff (m' + 1)) ≤
            K * (R * (eps ^ 2 * B ^ (m' + 2) * (catalan (m' + 1) : ℝ)) +
              (4 * eps + eps ^ 2) * B ^ (m' + 1) * (catalan (m' + 1) : ℝ)) := by
          refine mul_le_mul_of_nonneg_left (add_le_add ?_ hBx2_sum) hK_pos.le
          exact mul_le_mul_of_nonneg_left hBplus_sum hR_pos.le
        have hcoeff_bound : K * R * eps ^ 2 * B + K * (4 * eps + eps ^ 2) ≤ eps * B := by
          have h1 : K * R * eps ≤ 1 / 2 := by
            have hKR_pos : 0 < K * R + 1 := by positivity
            have heps_def : eps = 1 / (2 * (K * R + 1)) := rfl
            rw [heps_def]
            calc
              K * R * (1 / (2 * (K * R + 1))) = (K * R) / (2 * (K * R + 1)) := by ring
              _ ≤ (K * R + 1) / (2 * (K * R + 1)) :=
                  div_le_div_of_nonneg_right (by linarith) (by positivity)
              _ = 1 / 2 := by field_simp
          have h2 : K * (4 + eps) ≤ B / 2 := by
            have hB_def : B = 2 * K * (4 + eps) + 8 * K / eps + 1 := rfl
            have hpos2 : 0 ≤ 8 * K / eps + 1 := by positivity
            linarith
          have h1' : K * R * eps ^ 2 * B ≤ (1 / 2) * (eps * B) := by
            have heB : 0 ≤ eps * B := by positivity
            calc
              K * R * eps ^ 2 * B = (K * R * eps) * (eps * B) := by ring
              _ ≤ (1 / 2) * (eps * B) := mul_le_mul_of_nonneg_right h1 heB
          have h2' : K * (4 * eps + eps ^ 2) ≤ (1 / 2) * (eps * B) := by
            calc
              K * (4 * eps + eps ^ 2) = eps * (K * (4 + eps)) := by ring
              _ ≤ eps * (B / 2) := mul_le_mul_of_nonneg_left h2 heps_pos.le
              _ = (1 / 2) * (eps * B) := by ring
          linarith
        have hbc : 0 ≤ B ^ (m' + 1) * (catalan (m' + 1) : ℝ) := by positivity
        have hprod_le : (K * R * eps ^ 2 * B + K * (4 * eps + eps ^ 2)) *
              (B ^ (m' + 1) * (catalan (m' + 1) : ℝ)) ≤
            (eps * B) * (B ^ (m' + 1) * (catalan (m' + 1) : ℝ)) :=
          mul_le_mul_of_nonneg_right hcoeff_bound hbc
        have heq_l : K * (R * (eps ^ 2 * B ^ (m' + 2) * (catalan (m' + 1) : ℝ)) +
              (4 * eps + eps ^ 2) * B ^ (m' + 1) * (catalan (m' + 1) : ℝ)) =
            (K * R * eps ^ 2 * B + K * (4 * eps + eps ^ 2)) *
              (B ^ (m' + 1) * (catalan (m' + 1) : ℝ)) := by
          rw [pow_succ]
          ring
        have heq_r : (eps * B) * (B ^ (m' + 1) * (catalan (m' + 1) : ℝ)) =
            eps * B ^ (m' + 2) * (catalan (m' + 1) : ℝ) := by
          rw [pow_succ]
          ring
        rw [← heq_l, heq_r] at hprod_le
        change Bx.coeff (m' + 2) ≤ eps * B ^ (m' + 2) * (catalan (m' + 1) : ℝ)
        exact hst.trans (hcomb.trans hprod_le)

private theorem main_proof : ∀ n : ℕ, 2 ≤ n → ∀ F : PowerSeries ℤ, constantCoeff F = 1 →
    F = 1 + X * F ^ 2 - X ^ n * F ^ (2 * n) → ∃ M : ℕ, coeff M F < 0 := by
  intro n hn F hcc hFeq
  by_contra hno
  push Not at hno
  let F_r : PowerSeries ℝ := PowerSeries.map (Int.castRingHom ℝ) F
  have hFr_nonneg : NonnegPS F_r := by
    intro k
    rw [coeff_map]
    change 0 ≤ ((F.coeff k : ℤ) : ℝ)
    exact_mod_cast hno k
  have hFr_cc : constantCoeff F_r = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff]
    change (Int.castRingHom ℝ) (coeff 0 F) = 1
    rw [PowerSeries.coeff_zero_eq_constantCoeff, hcc, map_one]
  have hFr_eq : F_r + X ^ n * F_r ^ (2 * n) = 1 + X * F_r ^ 2 := by
    have hZ : F + X ^ n * F ^ (2 * n) = 1 + X * F ^ 2 := by
      linear_combination hFeq
    have hR := congrArg (PowerSeries.map (Int.castRingHom ℝ)) hZ
    simpa [F_r] using hR
  have hFr_1 : F_r.coeff 1 = 1 := by
    have h1 := congrArg (coeff 1) hFr_eq
    have hxn : (X ^ n * F_r ^ (2 * n)).coeff 1 = 0 := by
      rw [coeff_X_pow_mul', if_neg (by omega)]
    rw [map_add, map_add, hxn, add_zero, PowerSeries.coeff_one, if_neg (by omega), zero_add,
      show (1 : ℕ) = 0 + 1 from rfl, coeff_succ_X_mul, coeff_zero_eq_constantCoeff, pow_two,
      map_mul, hFr_cc, mul_one] at h1
    exact h1
  have hFr_eval_eq : ∀ x : ℝ, 0 ≤ x → EvalSummable F_r x →
      evalPS F_r x + x ^ n * (evalPS F_r x) ^ (2 * n) = 1 + x * (evalPS F_r x) ^ 2 := by
    intro x hx hs
    have h2 : EvalSummable (F_r ^ 2) x := evalSummable_pow hFr_nonneg hx hs 2
    have h2n : EvalSummable (F_r ^ (2 * n)) x := evalSummable_pow hFr_nonneg hx hs (2 * n)
    have hX2 : EvalSummable (X ^ 1 * F_r ^ 2) x := evalSummable_X_pow_mul h2 1
    have hXn2n : EvalSummable (X ^ n * F_r ^ (2 * n)) x := evalSummable_X_pow_mul h2n n
    have heq := congrArg (fun G => evalPS G x) hFr_eq
    rw [evalPS_add hs hXn2n, show (X * F_r ^ 2 : PowerSeries ℝ) = X ^ 1 * F_r ^ 2 by rw [pow_one],
      evalPS_add (evalSummable_one x) hX2, evalPS_one, evalPS_X_pow_mul h2 1,
      evalPS_X_pow_mul h2n n, pow_one, evalPS_pow hFr_nonneg hx hs 2,
      evalPS_pow hFr_nonneg hx hs (2 * n)] at heq
    exact heq
  have hFr_lt_two : ∀ x : ℝ, 0 ≤ x → EvalSummable F_r x →
      1 ≤ evalPS F_r x ∧ evalPS F_r x < 2 := by
    intro x hx hs
    have h1 : 1 ≤ evalPS F_r x := by
      have hle := hs.le_tsum 0 fun k _ => mul_nonneg (hFr_nonneg k) (pow_nonneg hx k)
      simpa [evalPS, hFr_cc] using hle
    have heq := hFr_eval_eq x hx hs
    let t := evalPS F_r x
    let v := x * t ^ 2
    have hv : 0 ≤ v := mul_nonneg hx (sq_nonneg t)
    have hvn : x ^ n * t ^ (2 * n) = v ^ n := by
      calc
        x ^ n * t ^ (2 * n) = x ^ n * (t ^ 2) ^ n := by rw [← pow_mul, mul_comm 2 n]
        _ = (x * t ^ 2) ^ n := by rw [← mul_pow]
    have htv : t = 1 + v - v ^ n := by linarith
    refine ⟨h1, ?_⟩
    by_cases hv0 : v = 0
    · linarith [show v ^ n = 0 by rw [hv0, zero_pow (by omega)]]
    · by_cases hv1 : v ≤ 1
      · have hv_pos : 0 < v ^ n := pow_pos (lt_of_le_of_ne hv (Ne.symm hv0)) n
        linarith
      · push Not at hv1
        have hvn_ge : v ≤ v ^ n := by
          simpa using le_self_pow₀ hv1.le (by omega : n ≠ 0)
        linarith
  have hFr_cat : ∀ k : ℕ, F_r.coeff k ≤ (catalan k : ℝ) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      cases k with
      | zero => simp [hFr_cc]
      | succ k =>
        have hk := congrArg (coeff (k + 1)) hFr_eq
        rw [map_add] at hk
        have hxn_nonneg : 0 ≤ (X ^ n * F_r ^ (2 * n)).coeff (k + 1) :=
          nonnegPS_mul (nonnegPS_pow nonnegPS_X n) (nonnegPS_pow hFr_nonneg (2 * n)) (k + 1)
        have hle : F_r.coeff (k + 1) ≤ (1 + X * F_r ^ 2).coeff (k + 1) := by linarith
        rw [map_add, PowerSeries.coeff_one, if_neg (by omega), zero_add,
          coeff_succ_X_mul, pow_two, coeff_mul,
          Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => F_r.coeff i * F_r.coeff j)] at hle
        rw [catalan_succ', Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => catalan i * catalan j),
          Nat.cast_sum]
        refine hle.trans (Finset.sum_le_sum fun i hi => ?_)
        rw [Finset.mem_range] at hi
        push_cast
        exact mul_le_mul (ih i hi) (ih (k - i) (by omega)) (hFr_nonneg _) (Nat.cast_nonneg _)
  have hall_summable : ∀ x : ℝ, 0 ≤ x → EvalSummable F_r x := by
    by_contra hnot
    push Not at hnot
    obtain ⟨x₀, hx0_nonneg, hx0_not⟩ := hnot
    let S_set : Set ℝ := { x : ℝ | 0 ≤ x ∧ EvalSummable F_r x }
    have h18_mem : (1 / 8 : ℝ) ∈ S_set := by
      refine ⟨by norm_num, ?_⟩
      refine Summable.of_nonneg_of_le
        (fun k => mul_nonneg (hFr_nonneg k) (pow_nonneg (by norm_num) k))
        (fun k => ?_) (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1))
      calc
        F_r.coeff k * (1 / 8 : ℝ) ^ k ≤ (catalan k : ℝ) * (1 / 8 : ℝ) ^ k :=
          mul_le_mul_of_nonneg_right (hFr_cat k) (pow_nonneg (by norm_num) k)
        _ ≤ (4 : ℝ) ^ k * (1 / 8 : ℝ) ^ k :=
          mul_le_mul_of_nonneg_right (catalan_le_four_pow k) (pow_nonneg (by norm_num) k)
        _ = (1 / 2 : ℝ) ^ k := by rw [← mul_pow]; norm_num
    have hbdd : BddAbove S_set := by
      refine ⟨x₀, fun x hx => ?_⟩
      by_contra hlt
      push Not at hlt
      exact hx0_not (evalSummable_mono hFr_nonneg hx0_nonneg hlt.le hx.2)
    let R : ℝ := sSup S_set
    have hR_ge : (1 / 8 : ℝ) ≤ R := le_csSup hbdd h18_mem
    have hR_pos : 0 < R := by linarith
    have hIco_summable : ∀ x : ℝ, 0 ≤ x → x < R → EvalSummable F_r x ∧ evalPS F_r x ≤ 2 := by
      intro x hx hxR
      obtain ⟨y, hy, hxy⟩ := exists_lt_of_lt_csSup ⟨1 / 8, h18_mem⟩ hxR
      have hsx := evalSummable_mono hFr_nonneg hx hxy.le hy.2
      exact ⟨hsx, (hFr_lt_two x hx hsx).2.le⟩
    have hR_sum_pair := tendsto_range_sum_le hFr_nonneg hR_pos hIco_summable
    have hR_sum : EvalSummable F_r R := hR_sum_pair.1
    let K : ℝ := 4 * (n : ℝ)
    let eps : ℝ := 1 / (2 * (K * R + 1))
    let B : ℝ := 2 * K * (4 + eps) + 8 * K / eps + 1
    have hK_pos : 0 < K := by positivity
    have heps_pos : 0 < eps := by positivity
    have hB_pos : 1 ≤ B := by
      have : 0 ≤ 2 * K * (4 + eps) + 8 * K / eps := by positivity
      linarith
    have hshift_le_M := shift_le_majorant hn hFr_nonneg hFr_eq hFr_eval_eq hFr_lt_two
      hR_pos hIco_summable hR_sum
    have hR_shift : ∀ m : ℕ,
        Summable (fun j => (Nat.choose (m + j) m : ℝ) * F_r.coeff (m + j) * R ^ j) ∧
          ∑' j, (Nat.choose (m + j) m : ℝ) * F_r.coeff (m + j) * R ^ j ≤ majSeq eps B m := by
      intro m
      refine tendsto_range_sum_le
        (g := fun j => (Nat.choose (m + j) m : ℝ) * F_r.coeff (m + j))
        (fun j => mul_nonneg (Nat.cast_nonneg _) (hFr_nonneg (m + j))) hR_pos
        (fun x hx hxR => ?_)
      refine ⟨shift_summable hFr_nonneg hx hxR hR_sum m, ?_⟩
      have hsc := hshift_le_M x hx hxR m
      simpa [shiftPS, shiftCoeff, K, eps, B] using hsc
    let h : ℝ := 1 / (8 * B)
    have hh_pos : 0 < h := by positivity
    have houter_sum : Summable fun m : ℕ =>
        (∑' j : ℕ, (Nat.choose (m + j) m : ℝ) * F_r.coeff (m + j) * R ^ j) * h ^ m := by
      rw [← summable_nat_add_iff 1]
      let g : ℕ → ℝ := fun k =>
        (∑' j : ℕ, (Nat.choose ((k + 1) + j) (k + 1) : ℝ) * F_r.coeff ((k + 1) + j) * R ^ j) * h ^ (k + 1)
      change Summable g
      refine Summable.of_nonneg_of_le (fun k => mul_nonneg (tsum_nonneg fun j =>
          mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hFr_nonneg _)) (pow_nonneg hR_pos.le j))
        (pow_nonneg hh_pos.le _)) (fun k => ?_)
        ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left eps)
      have hterm1 : (∑' j : ℕ, (Nat.choose ((k + 1) + j) (k + 1) : ℝ) * F_r.coeff ((k + 1) + j) * R ^ j) ≤
          majSeq eps B (k + 1) := (hR_shift (k + 1)).2
      have hterm2 : majSeq eps B (k + 1) * h ^ (k + 1) ≤ eps * (1 / 2 : ℝ) ^ k := by
        simp only [majSeq, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
        have hc4 := catalan_le_four_pow k
        have hBh : B * h = 1 / 8 := by
          unfold h
          field_simp
        have hmul_pow : eps * B ^ (k + 1) * (catalan k : ℝ) * h ^ (k + 1) =
            eps * (catalan k : ℝ) * (1 / 8 : ℝ) ^ (k + 1) := by
          calc
            eps * B ^ (k + 1) * (catalan k : ℝ) * h ^ (k + 1)
                = eps * (catalan k : ℝ) * (B ^ (k + 1) * h ^ (k + 1)) := by ring
            _ = eps * (catalan k : ℝ) * (B * h) ^ (k + 1) := by rw [← mul_pow]
            _ = eps * (catalan k : ℝ) * (1 / 8 : ℝ) ^ (k + 1) := by rw [hBh]
        have hle1 : eps * (catalan k : ℝ) * (1 / 8 : ℝ) ^ (k + 1) ≤
            eps * (4 : ℝ) ^ k * (1 / 8 : ℝ) ^ (k + 1) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc4 heps_pos.le) (by positivity)
        have hpow_eq : eps * (4 : ℝ) ^ k * (1 / 8 : ℝ) ^ (k + 1) =
            (eps / 8) * (1 / 2 : ℝ) ^ k := by
          have h48 : (4 : ℝ) * (1 / 8 : ℝ) = 1 / 2 := by norm_num
          have h12 : (4 : ℝ) ^ k * (1 / 8 : ℝ) ^ k = (1 / 2 : ℝ) ^ k := by
            rw [← mul_pow, h48]
          calc
            eps * (4 : ℝ) ^ k * (1 / 8 : ℝ) ^ (k + 1)
                = (eps / 8) * ((4 : ℝ) ^ k * (1 / 8 : ℝ) ^ k) := by rw [pow_succ']; ring
            _ = (eps / 8) * (1 / 2 : ℝ) ^ k := by rw [h12]
        have hle2 : (eps / 8) * (1 / 2 : ℝ) ^ k ≤ eps * (1 / 2 : ℝ) ^ k :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        rw [hmul_pow]
        exact hle1.trans (hpow_eq ▸ hle2)
      exact (mul_le_mul_of_nonneg_right hterm1 (pow_nonneg hh_pos.le _)).trans hterm2
    have hRh_sum : EvalSummable F_r (R + h) :=
      summable_add_of_shift hFr_nonneg hR_pos.le hh_pos.le (fun m => (hR_shift m).1) houter_sum
    have hRh_mem : R + h ∈ S_set := ⟨by linarith, hRh_sum⟩
    have hle_R : R + h ≤ R := le_csSup hbdd hRh_mem
    linarith
  -- Final contradiction at x = 3
  have hs3 := hall_summable 3 (by norm_num)
  have hlt2 := (hFr_lt_two 3 (by norm_num) hs3).2
  unfold evalPS at hlt2
  have hge4 : (4 : ℝ) ≤ ∑' k : ℕ, F_r.coeff k * (3 : ℝ) ^ k := by
    have hsum_le := hs3.sum_le_tsum (Finset.range 2)
      (fun k _ => mul_nonneg (hFr_nonneg k) (pow_nonneg (by norm_num) k))
    have hval : ∑ k ∈ Finset.range 2, F_r.coeff k * (3 : ℝ) ^ k = 4 := by
      rw [Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one, mul_one,
        coeff_zero_eq_constantCoeff, hFr_cc, hFr_1]
      norm_num
    linarith
  linarith

end MainProof

end OMA.OeisA395836Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a395836.main :=
  OMA.OeisA395836Proof.main_proof
