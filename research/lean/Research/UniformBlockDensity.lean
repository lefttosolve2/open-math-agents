import Mathlib

/-!
# Uniform upper density from translated block counts

Cover an interval of length at least L by at most twice its length divided by L
many blocks of length L. The initial point of the interval is arbitrary.
-/

open Filter Finset
open scoped Topology

namespace UniformBlockDensity

/-- Number of marked integers in the half-open interval [b,b+N). -/
noncomputable def count (F : Set ℕ) (b N : ℕ) : ℕ := by
  classical
  exact ((range N).filter fun i => b+i ∈ F).card

def ZeroDensity (F : Set ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ b N : ℕ, N₀ ≤ N → (count F b N : ℝ) ≤ ε * N

private theorem count_mono (F : Set ℕ) (b : ℕ) {M N : ℕ} (h : M ≤ N) :
    count F b M ≤ count F b N := by
  classical
  exact card_le_card (filter_subset_filter _ (range_mono h))

private theorem count_add (F : Set ℕ) (b M N : ℕ) :
    count F b (M+N) = count F b M + count F (b+M) N := by
  classical
  simp only [count, card_filter, sum_range_add, Nat.add_assoc]

private theorem count_mul {F : Set ℕ} {L C : ℕ} (h : ∀ b, count F b L ≤ C) (q b : ℕ) :
    count F b (q*L) ≤ q*C := by
  induction q with
  | zero => simp [count]
  | succ q ih =>
    rw [Nat.succ_mul,Nat.succ_mul,count_add]
    exact Nat.add_le_add ih (h _)

/-- A single uniform block estimate also bounds all longer translated intervals. -/
theorem from_one_block {F : Set ℕ} {L C : ℕ} (hL : 0 < L)
    (h : ∀ b, count F b L ≤ C) (b N : ℕ) (hN : L ≤ N) :
    (count F b N : ℝ) ≤ 2 * ((C : ℝ) / L) * N := by
  let q := N/L
  have hq : 0 < q := Nat.div_pos hN hL
  have hfull : q*L ≤ N := Nat.div_mul_le_self N L
  have hcover : N ≤ (q+1)*L := by
    have hd := Nat.mod_add_div N L
    have hr := Nat.mod_lt N hL
    change N % L + L*q = N at hd
    nlinarith
  have hnat : count F b N ≤ (2*q)*C :=
    (count_mono F b hcover).trans ((count_mul h (q+1) b).trans
      (Nat.mul_le_mul_right C (by omega)))
  have hcnt : (count F b N : ℝ) ≤ (2*(q : ℝ))*C := by exact_mod_cast hnat
  have hlen : (q : ℝ)*L ≤ N := by exact_mod_cast hfull
  have hL' : 0 < (L : ℝ) := by exact_mod_cast hL
  calc
    _ ≤ (2*(q : ℝ))*C := hcnt
    _ = (2*((C : ℝ)/L)) * ((q : ℝ)*L) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hlen (by positivity)

/-- Block lengths can be arbitrary positive integers, and need not be nested. -/
theorem of_tendsto {F : Set ℕ} (L C : ℕ → ℕ) (hL : ∀ k, 0 < L k)
    (hblock : ∀ k b, count F b (L k) ≤ C k)
    (hlim : Tendsto (fun k => (C k : ℝ) / L k) atTop (𝓝 0)) : ZeroDensity F := by
  intro ε hε
  obtain ⟨k,hk⟩ := (hlim.eventually_lt_const (half_pos hε)).exists
  refine ⟨L k,fun b N hN => (from_one_block (hL k) (hblock k) b N hN).trans ?_⟩
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  linarith

/-- An eventual fixed-power times geometric bound suffices, including r = 9/10. -/
theorem of_power_geometric {F : Set ℕ} (L C : ℕ → ℕ) (hL : ∀ k, 0 < L k)
    (hblock : ∀ k b, count F b (L k) ≤ C k)
    (A : ℝ) (d : ℕ) {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1)
    (hdecay : ∀ᶠ k in atTop, (C k : ℝ) / L k ≤ A * (k : ℝ)^d * r^k) :
    ZeroDensity F := by
  apply of_tendsto L C hL hblock
  have ht := (tendsto_pow_const_mul_const_pow_of_lt_one d hr hr').const_mul A
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds _ _ hdecay
  · simpa only [mul_zero, mul_assoc] using ht
  · exact Eventually.of_forall fun _ => by positivity

/-- The same criterion accepts any fixed real polynomial, with any constant
factor absorbed into its coefficients. -/
theorem of_polynomial_geometric {F : Set ℕ} (L C : ℕ → ℕ) (hL : ∀ k, 0 < L k)
    (hblock : ∀ k b, count F b (L k) ≤ C k)
    (P : Polynomial ℝ) {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1)
    (hdecay : ∀ᶠ k in atTop, (C k : ℝ) / L k ≤ P.eval (k : ℝ) * r^k) :
    ZeroDensity F := by
  apply of_tendsto L C hL hblock
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds _ _ hdecay
  · have hterm (i : ℕ) : Tendsto (fun k : ℕ => P.coeff i * (k : ℝ)^i * r^k) atTop (𝓝 0) := by
      simpa only [mul_zero,mul_assoc] using
        (tendsto_pow_const_mul_const_pow_of_lt_one i hr hr').const_mul (P.coeff i)
    have hs := tendsto_finsetSum (range (P.natDegree+1)) (fun i _ => hterm i)
    simpa only [Polynomial.eval_eq_sum_range, sum_mul, sum_const_zero] using hs
  · exact Eventually.of_forall fun _ => by positivity

end UniformBlockDensity

#print axioms UniformBlockDensity.of_tendsto
#print axioms UniformBlockDensity.of_polynomial_geometric
#print axioms UniformBlockDensity.of_power_geometric
