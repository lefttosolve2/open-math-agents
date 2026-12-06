import OMAStatements.S_mo_196087
import Mathlib

/-!
# Proof of MO 196087: Doubly exponential generating function F(x) = ∑' i, x ^ (2 ^ i)

1. For `|x| < 1`, `2 ^ i ≥ i` bounds `‖x ^ (2 ^ i)‖ ≤ |x| ^ i`, proving summability of `F(x)`.
2. Shifting `i ↦ i + 1` via `tsum_eq_zero_add` gives `F(x ^ 2) = F(x) - x`.
3. Every positive integer factors uniquely as `(2 * m + 1) * 2 ^ i` (`splitTwo`), reindexing
   `∑' (m, i), (x ^ (2 * m + 1)) ^ (2 ^ i)` to `∑' n : ℕ+, x ^ (n : ℕ) = x / (1 - x)`.
-/

private def splitTwo : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | n + 1 =>
    if (n + 1) % 2 = 0 then
      let r := splitTwo ((n + 1) / 2)
      (r.1, r.2 + 1)
    else ((n + 1 - 1) / 2, 0)
termination_by n => n
decreasing_by omega

private lemma splitTwo_spec : ∀ n : ℕ, 0 < n →
    (2 * (splitTwo n).1 + 1) * 2 ^ (splitTwo n).2 = n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    rcases n with _ | n
    · omega
    · rw [splitTwo]
      split_ifs with heven
      · have hpos : 0 < (n + 1) / 2 := Nat.div_pos (by omega) (by norm_num)
        have hlt : (n + 1) / 2 < n + 1 := by omega
        have hr := ih ((n + 1) / 2) hlt hpos
        dsimp only
        rw [pow_succ, ← mul_assoc, hr]
        omega
      · dsimp only
        simp only [pow_zero, mul_one]
        omega

private lemma splitTwo_inv (m i : ℕ) : splitTwo ((2 * m + 1) * 2 ^ i) = (m, i) := by
  induction i with
  | zero =>
    have hpos : 0 < 2 * m + 1 := by omega
    have hodd : (2 * m + 1) % 2 ≠ 0 := by omega
    conv_lhs =>
      rw [pow_zero, mul_one, show 2 * m + 1 = (2 * m) + 1 by omega, splitTwo]
    simp
  | succ i ih =>
    have hpos : 0 < (2 * m + 1) * 2 ^ (i + 1) := by positivity
    have hsucc : (2 * m + 1) * 2 ^ (i + 1) = ((2 * m + 1) * 2 ^ (i + 1) - 1) + 1 := by omega
    have heven : ((2 * m + 1) * 2 ^ (i + 1)) % 2 = 0 := by
      rw [pow_succ, ← mul_assoc]
      omega
    have hdiv : ((2 * m + 1) * 2 ^ (i + 1)) / 2 = (2 * m + 1) * 2 ^ i := by
      rw [pow_succ, ← mul_assoc, Nat.mul_div_cancel _ (by norm_num)]
    conv_lhs => rw [hsucc, splitTwo]
    rw [if_pos (by omega)]
    have hsub : ((2 * m + 1) * 2 ^ (i + 1) - 1 + 1) / 2 = (2 * m + 1) * 2 ^ i := by omega
    dsimp only
    rw [hsub, ih]

private def idx (p : ℕ × ℕ) : ℕ+ := ⟨(2 * p.1 + 1) * 2 ^ p.2, by positivity⟩

private lemma idx_val (p : ℕ × ℕ) : ((idx p : ℕ+) : ℕ) = (2 * p.1 + 1) * 2 ^ p.2 := rfl

private lemma idx_bijective : Function.Bijective idx := by
  refine ⟨fun a b h => ?_, fun n => ⟨splitTwo n.1, Subtype.ext ?_⟩⟩
  · have h1 : splitTwo ((idx a : ℕ+) : ℕ) = splitTwo ((idx b : ℕ+) : ℕ) := by rw [h]
    rw [idx_val, idx_val, splitTwo_inv, splitTwo_inv] at h1
    exact h1
  · exact splitTwo_spec n.1 n.2

private noncomputable def idxEquiv : ℕ × ℕ ≃ ℕ+ := Equiv.ofBijective idx idx_bijective

private lemma idxEquiv_apply (p : ℕ × ℕ) : idxEquiv p = idx p := rfl

theorem OMA.solution : type_of% @OMA.S_mo_196087.main := by
  intro x hx
  have hnorm_lt : ‖x‖ < 1 := by simpa [Real.norm_eq_abs] using hx
  have hsum_F : ∀ y : ℝ, |y| < 1 → Summable (fun i : ℕ => y ^ (2 ^ i)) := by
    intro y hy
    refine Summable.of_norm_bounded (summable_geometric_of_lt_one (abs_nonneg y) hy) fun i => ?_
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_of_le_one (abs_nonneg y) hy.le (Nat.lt_two_pow_self).le
  have hFx := hsum_F x hx
  have hshift : ∑' i : ℕ, (x ^ 2) ^ (2 ^ i) = ∑' i : ℕ, x ^ (2 ^ i) - x := by
    have hpow : (fun i : ℕ => (x ^ 2) ^ (2 ^ i)) = (fun i : ℕ => x ^ (2 ^ (i + 1))) := by
      ext i; rw [← pow_mul, mul_comm 2, ← pow_succ]
    rw [hpow]
    have h0 := hFx.tsum_eq_zero_add
    have h0' : ∑' i : ℕ, x ^ (2 ^ i) = x + ∑' i : ℕ, x ^ (2 ^ (i + 1)) := by
      simpa using h0
    linarith
  have hsum_geom : Summable (fun n : ℕ => x ^ n) := summable_geometric_of_norm_lt_one hnorm_lt
  have hsum_pnat : Summable (fun n : ℕ+ => x ^ (n : ℕ)) :=
    hsum_geom.comp_injective PNat.coe_injective
  have hfun : (fun p : ℕ × ℕ => (x ^ (2 * p.1 + 1)) ^ (2 ^ p.2)) =
      (fun n : ℕ+ => x ^ (n : ℕ)) ∘ idxEquiv := by
    funext p
    rw [Function.comp_apply, idxEquiv_apply, idx_val, pow_mul]
  have h1 : HasSum (fun p : ℕ × ℕ => (x ^ (2 * p.1 + 1)) ^ (2 ^ p.2))
      (∑' n : ℕ+, x ^ (n : ℕ)) := by
    rw [hfun]
    exact idxEquiv.hasSum_iff.mpr hsum_pnat.hasSum
  have hfib : ∀ m : ℕ, HasSum (fun i : ℕ => (x ^ (2 * m + 1)) ^ (2 ^ i))
      (∑' i : ℕ, (x ^ (2 * m + 1)) ^ (2 ^ i)) := by
    intro m
    have hinj : Function.Injective (fun i : ℕ => ((m, i) : ℕ × ℕ)) := by
      intro a b h
      simpa using h
    have hs0 := h1.summable.comp_injective hinj
    have hs : Summable (fun i : ℕ => (x ^ (2 * m + 1)) ^ (2 ^ i)) := by
      simpa only [Function.comp_def] using hs0
    exact hs.hasSum
  have hhas : HasSum (fun m : ℕ => ∑' i : ℕ, (x ^ (2 * m + 1)) ^ (2 ^ i))
      (∑' n : ℕ+, x ^ (n : ℕ)) :=
    h1.prod_fiberwise (fun m => by have h := hfib m; simpa only using h)
  have hpnat_sum : ∑' n : ℕ+, x ^ (n : ℕ) = x / (1 - x) := by
    have h1 : ∑' n : ℕ+, x ^ (n : ℕ) = ∑' n : ℕ, x ^ (n + 1) :=
      (Equiv.tsum_eq Equiv.pnatEquivNat.symm _).symm
    have h2 : (fun n : ℕ => x ^ (n + 1)) = (fun n : ℕ => x * x ^ n) := by
      ext n; rw [pow_succ']
    rw [h1, h2, tsum_mul_left, tsum_geometric_of_norm_lt_one hnorm_lt, div_eq_mul_inv]
  refine ⟨hFx, hshift, hhas.summable, ?_⟩
  rw [hhas.tsum_eq, hpnat_sum]
