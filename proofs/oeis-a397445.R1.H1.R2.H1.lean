import OMAReductions.R_oeis_a397445_R1_H1_R2

-- Step oeis-a397445.R1.H1.R2.H1: hypothesis H1 of reduction oeis-a397445.R1.H1.R2

/-! RESEARCH ATTEMPT (local). Proof from the earlier solve2 session, re-checked here against origin/main: nonvanishing of the Krawtchouk-matrix permanent in dimensions m*2^r (m odd, log2(m-1) + r <= 2^(r-1) + 1), argued through the 2-adic valuations of the binomial-coefficient entries. -/

/-!
RESEARCH ATTEMPT (local): exact proof of the stronger explicit large-two-part hypothesis.
For the updated proposed H1 of reduction oeis-a397445.R1.H1.R2, once merged.
The complete theorem was checked separately against pinned Mathlib and the exact statement definition.
-/

namespace OMA.A397445LargeTwoPart
open Finset Polynomial
open OMA.S_oeis_a397445 OMA.R_oeis_a397445_R1

theorem krawtchouk_lower_expansion (n : ℕ) (i j : Fin n) :
    krawtchouk n i j = ∑ k ∈ Finset.range (min i.val j.val + 1),
      (-2 : ℤ)^k * (j.val.choose k : ℤ) * ((n-1-k).choose (i.val-k) : ℤ) := by
  unfold krawtchouk
  rw [← coeff_explicit]
  have hpoly : ((1+X : ℤ[X])^(n-1-j.val)) * (1-X)^j.val =
      ∑ k ∈ Finset.range (j.val+1), C ((-2 : ℤ)^k * (j.val.choose k : ℤ)) *
        (X^k * (1+X)^(n-1-k)) := by
    have hC : C (-2 : ℤ) = (-2 : ℤ[X]) := by norm_num
    rw [show (1-X : ℤ[X]) = C (-2) * X + (1+X) by rw [hC]; ring,
      add_pow (C (-2) * X) (1+X) j.val, mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    have hkj : k ≤ j.val := by simp only [mem_range] at hk; omega
    have hexp : n-1-j.val + (j.val-k) = n-1-k := by omega
    rw [mul_pow, ← C_pow]
    calc
      _ = C ((-2 : ℤ)^k) * C (j.val.choose k : ℤ) *
          (X^k * ((1+X)^(n-1-j.val) * (1+X)^(j.val-k))) := by
        simp only [map_natCast]
        ring
      _ = _ := by rw [← pow_add, hexp, ← map_mul]
  rw [hpoly, finsetSum_coeff]
  calc
    _ = ∑ k ∈ Finset.range (j.val+1), if k ≤ i.val then
      (-2 : ℤ)^k * (j.val.choose k : ℤ) * ((n-1-k).choose (i.val-k) : ℤ) else 0 := by
        apply Finset.sum_congr rfl
        intro k hk
        rw [coeff_C_mul]
        rw [coeff_X_pow_mul']
        by_cases hi : k ≤ i.val
        · simp [hi, coeff_one_add_X_pow]
        · simp [hi]
    _ = _ := by
      rw [Finset.sum_ite]
      simp only [Finset.sum_const_zero, add_zero]
      congr 1
      ext k
      simp [Finset.mem_filter, Finset.mem_range]
      omega

end OMA.A397445LargeTwoPart



/-! RESEARCH ATTEMPT (local): auxiliary power-of-two valuation lemmas for Krawtchouk nonvanishing. -/
namespace OMA.A397445LargeTwoPart

open Finset Nat

instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

theorem choose_odd_pow_sub_one (r k : ℕ) (hk : k < 2 ^ r) :
    (2 ^ r - 1).choose k % 2 = 1 := by
  induction r generalizing k with
  | zero =>
    have : k = 0 := by simpa using hk
    simp [this]
  | succ r ih =>
    have hp : 0 < 2 ^ r := by positivity
    have hN : (2 ^ (r + 1) - 1) / 2 = 2 ^ r - 1 := by
      rw [pow_succ]; omega
    have hmod : (2 ^ (r + 1) - 1) % 2 = 1 := by
      rw [pow_succ]; omega
    have hk' : k / 2 < 2 ^ r := by rw [pow_succ] at hk; omega
    have key := Choose.choose_modEq_choose_mod_mul_choose_div_nat
      (n := 2 ^ (r + 1) - 1) (k := k) (p := 2)
    change (2 ^ (r + 1) - 1).choose k % 2 =
      (( (2 ^ (r + 1) - 1) % 2).choose (k % 2) *
        ((2 ^ (r + 1) - 1) / 2).choose (k / 2)) % 2 at key
    rw [hN, hmod, Nat.mul_mod, ih _ hk'] at key
    have hkm : (1 : ℕ).choose (k % 2) = 1 := by
      have := Nat.mod_lt k (by decide : 0 < 2)
      interval_cases k % 2 <;> decide
    simpa [hkm] using key

theorem choose_valuation_pow_two (r h : ℕ) (hh : 0 < h) (hh' : h ≤ 2 ^ r) :
    padicValNat 2 ((2 ^ r).choose h) + padicValNat 2 h = r := by
  have hp : 0 < 2 ^ r := by positivity
  have hpos : 0 < (2 ^ r).choose h := Nat.choose_pos hh'
  have hodd : padicValNat 2 ((2 ^ r - 1).choose (h - 1)) = 0 := by
    apply padicValNat.eq_zero_of_not_dvd
    rw [Nat.dvd_iff_mod_eq_zero, choose_odd_pow_sub_one r (h - 1) (by omega)]
    decide
  have heq := Nat.add_one_mul_choose_eq (2 ^ r - 1) (h - 1)
  rw [show 2 ^ r - 1 + 1 = 2 ^ r by omega, show h - 1 + 1 = h by omega] at heq
  have hval := congrArg (padicValNat 2) heq
  rw [padicValNat.mul hp.ne' (Nat.choose_pos (by omega : h - 1 ≤ 2 ^ r - 1)).ne',
    padicValNat.mul hpos.ne' hh.ne', padicValNat.prime_pow, hodd, add_zero] at hval
  exact hval.symm

def deficit (x : ℕ) := x - padicValNat 2 x.factorial

theorem deficit_succ_pow_bound (x r : ℕ) (hx : x < 2 ^ r) : deficit x ≤ r := by
  induction r generalizing x with
  | zero =>
    have : x = 0 := by simpa using hx
    simp [this, deficit]
  | succ r ih =>
    have hp : x / 2 < 2 ^ r := by rw [pow_succ] at hx; omega
    have h := ih _ hp
    have hr := padicValNat_factorial_mul (p := 2) (x / 2)
    rw [padicValNat_mul_div_factorial] at hr
    have hm := Nat.mod_lt x (by decide : 0 < 2)
    have hd := Nat.mod_add_div x 2
    have hle := padicValNat_factorial_le (p := 2) (x / 2)
    unfold deficit at *
    omega

theorem deficit_log_bound (x y : ℕ) (hxy : x < y) : deficit x ≤ Nat.log 2 y := by
  -- sharpen the weak bit-length bound by observing that x < y ≤ 2^(L+1)
  -- and x cannot have L+1 one-bits unless x = 2^(L+1)-1.
  have helper : ∀ r x : ℕ, x + 1 < 2 ^ (r + 1) → deficit x ≤ r := by
    intro r
    induction r with
    | zero =>
      intro x hx
      have : x = 0 := by simpa using hx
      simp [this, deficit]
    | succ r ih =>
      intro x hx
      have hd := Nat.mod_add_div x 2
      have hm := Nat.mod_lt x (by decide : 0 < 2)
      have hr := padicValNat_factorial_mul (p := 2) (x / 2)
      rw [padicValNat_mul_div_factorial] at hr
      have hle := padicValNat_factorial_le (p := 2) (x / 2)
      by_cases hodd : x % 2 = 0
      · have hxb : x / 2 < 2 ^ (r + 1) := by
          rw [show r + 1 + 1 = (r + 1) + 1 by rfl, pow_succ] at hx
          omega
        have hh := deficit_succ_pow_bound (x / 2) (r + 1) hxb
        unfold deficit at *; omega
      · have hxb : x / 2 + 1 < 2 ^ (r + 1) := by
          rw [pow_succ] at hx
          omega
        have hh := ih _ hxb
        unfold deficit at *; omega
  have hy := Nat.lt_pow_succ_log_self (b := 2) (by decide : 1 < 2) y
  exact helper _ _ (by omega)

theorem log_numerical_bound (k : ℕ) (hk : 0 < k) :
    2 * Nat.log 2 (k + 1) + 2 * Nat.log 2 k ≤ k + 4 := by
  by_cases hs : k < 16
  · interval_cases k <;> decide
  have ha : 4 ≤ Nat.log 2 k := (Nat.le_log_iff_pow_le (by decide : 1 < 2) hk.ne').2 (by omega)
  let a := Nat.log 2 k
  have ha0 : 4 ≤ a := ha
  have hlow : 2 ^ a ≤ k := Nat.pow_log_le_self 2 hk.ne'
  have hhigh : k < 2 ^ (a + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) k
  have expBound : ∀ t : ℕ, 4 ≤ t → 4 * t ≤ 2 ^ t := by
    intro t ht
    induction t with
    | zero => omega
    | succ t ih =>
      by_cases h : t = 3
      · subst t; decide
      · have := ih (by omega : 4 ≤ t)
        rw [pow_succ]
        omega
  have hlarge := expBound a ha0
  have hlog : Nat.log 2 (k+1) ≤ a+1 := by
    have h := Nat.log_mono_right (b := 2) (show k+1 ≤ 2^(a+1) by omega)
    rwa [Nat.log_pow (by decide : 1 < 2)] at h
  change 2 * Nat.log 2 (k+1) + 2 * a ≤ k + 4
  omega


theorem choose_combination_dvd (r d : ℕ) (c : ℕ → ℤ) (hc0 : c 0 = 0) :
    (2 : ℤ) ^ (r - Nat.log 2 d) ∣ ∑ k ∈ Finset.range (d + 1), c k * ((2 ^ r).choose k : ℤ) := by
  apply Finset.dvd_sum
  intro k hk
  by_cases hz : k = 0
  · simp [hz, hc0]
  by_cases hkn : k ≤ 2 ^ r
  · have hv := choose_valuation_pow_two r k (Nat.pos_of_ne_zero hz) hkn
    have hlog := (padicValNat_le_nat_log (p := 2) k).trans (Nat.log_mono_right (by simpa [mem_range] using hk : k ≤ d))
    have hdiv : 2 ^ (r - Nat.log 2 d) ∣ (2 ^ r).choose k :=
      (padicValNat_dvd_iff_le (p := 2) (Nat.choose_pos hkn).ne').2 (by omega)
    exact dvd_mul_of_dvd_right (by exact_mod_cast hdiv) _
  · simp [Nat.choose_eq_zero_of_lt (by omega : 2 ^ r < k)]

theorem twice_deficit_le (x : ℕ) : 2 * deficit x ≤ x + 1 := by
  have h := padicValNat_factorial_mul (p := 2) (x / 2)
  rw [padicValNat_mul_div_factorial] at h
  have hm := Nat.mod_lt x (by decide : 0 < 2)
  have hd := Nat.mod_add_div x 2
  unfold deficit
  omega

theorem deficit_pos {x : ℕ} (hx : 0 < x) : 0 < deficit x := by
  unfold deficit
  exact Nat.sub_pos_of_lt (padicValNat_factorial_lt_of_ne_zero (p := 2) hx.ne')

theorem log_half_bound (k : ℕ) (hk : 0 < k) :
    2 * Nat.log 2 (2*k) ≤ k/2 + 4 := by
  by_cases hs : k < 16
  · interval_cases k <;> decide
  have ha : 4 ≤ Nat.log 2 k := (Nat.le_log_iff_pow_le (by decide : 1 < 2) hk.ne').2 (by omega)
  let a := Nat.log 2 k
  have ha0 : 4 ≤ a := ha
  have hlow : 2 ^ a ≤ k := Nat.pow_log_le_self 2 hk.ne'
  have expBound : ∀ t : ℕ, 4 ≤ t → 4 * t ≤ 2 ^ t := by
    intro t ht
    induction t with
    | zero => omega
    | succ t ih =>
      by_cases h : t = 3
      · subst t; decide
      · have := ih (by omega : 4 ≤ t)
        rw [pow_succ]
        omega
  have hlarge := expBound a ha0
  rw [mul_comm 2 k, Nat.log_mul_base (by decide : 1 < 2) hk.ne']
  change 2 * (a + 1) ≤ k / 2 + 4
  omega
end OMA.A397445LargeTwoPart




/-! RESEARCH ATTEMPT (local): generic symmetric permanent expansion. -/
open Finset Equiv

namespace OMA.A397445LargeTwoPart

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]

noncomputable def gramWeighted (B : α → β → ℚ) (w : β → ℚ) : Matrix α α ℚ :=
  fun i j => ∑ k : β, w k * B i k * B j k

/-- A weighted Gram matrix's permanent is a sum of weighted squares of permutation sums.
This is a purely algebraic identity; no positivity assertion is made for signed weights. -/
theorem permanent_square_sum (B : α → β → ℚ) (w : β → ℚ) :
    (Fintype.card (Perm α) : ℚ) * (gramWeighted B w).permanent =
      ∑ f : α → β, (∏ i, w (f i)) * (∑ σ : Perm α, ∏ i, B (σ i) (f i)) ^ 2 := by
  classical
  let A := gramWeighted B w
  let T := fun (f : α → β) (σ τ : Perm α) =>
    (∏ i, w (f i)) * (∏ i, B (σ i) (f i)) * (∏ i, B (τ i) (f i))
  have one (f : α → β) : (∏ i, w (f i)) * (∑ σ : Perm α, ∏ i, B (σ i) (f i)) ^ 2 =
      ∑ σ : Perm α, ∑ τ : Perm α, T f σ τ := by
    simp only [T, pow_two, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
  have two (σ τ : Perm α) : (∑ f : α → β, T f σ τ) = ∏ i, A (σ i) (τ i) := by
    unfold A gramWeighted
    rw [Fintype.prod_sum]
    apply Finset.sum_congr rfl
    intro f _
    simp only [T, Finset.prod_mul_distrib]
  have three (τ : Perm α) : (∑ σ : Perm α, ∏ i, A (σ i) (τ i)) = A.permanent := by
    unfold Matrix.permanent
    calc
      _ = ∑ σ : Perm α, ∏ i, A ((σ * τ⁻¹) i) i := by
        apply Finset.sum_congr rfl
        intro σ _
        have h := Equiv.prod_comp τ (fun i => A ((σ * τ⁻¹) i) i)
        simpa [mul_apply] using h
      _ = _ := by
        exact Equiv.sum_comp (Equiv.mulRight τ⁻¹) (fun σ : Perm α => ∏ i, A (σ i) i)
  symm
  simp_rw [one]
  rw [Finset.sum_comm]
  calc
    (∑ σ : Perm α, ∑ f : α → β, ∑ τ : Perm α, T f σ τ) =
        ∑ σ : Perm α, ∑ τ : Perm α, ∑ f : α → β, T f σ τ := by
      apply Finset.sum_congr rfl
      intro σ _
      rw [Finset.sum_comm]
    _ = ∑ σ : Perm α, ∑ τ : Perm α, ∏ i, A (σ i) (τ i) := by simp_rw [two]
    _ = ∑ τ : Perm α, A.permanent := by rw [Finset.sum_comm]; simp_rw [three]
    _ = _ := by simp [A, nsmul_eq_mul]

end OMA.A397445LargeTwoPart

/-! RESEARCH ATTEMPT (local): apply the weighted Gram identity to Krawtchouk matrices. -/
namespace OMA.A397445LargeTwoPart
open Finset Equiv
open OMA.S_oeis_a397445

noncomputable def weight (n : ℕ) (k : Fin n) : ℚ :=
  (-2 : ℚ)^k.val / ((n-1).choose k.val : ℚ)

def binomMat (n : ℕ) (i k : Fin n) : ℚ := i.val.choose k.val

theorem krawtchouk_gram (n : ℕ) (i j : Fin n) :
    (krawtchouk n i j : ℚ) = ((n-1).choose i.val : ℚ) * gramWeighted (binomMat n) (weight n) i j := by
  have hi : i.val ≤ n-1 := by omega
  have hj : j.val ≤ n-1 := by omega
  rw [krawtchouk_lower_expansion]
  push_cast
  unfold gramWeighted weight binomMat
  rw [Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun k : ℕ => 
    ((n-1).choose i.val : ℚ) * ((-2 : ℚ)^k / ((n-1).choose k : ℚ) * (i.val.choose k : ℚ) * (j.val.choose k : ℚ))) n]
  symm
  calc
    _ = ∑ k ∈ Finset.range n, if k ≤ min i.val j.val then
        (-2 : ℚ)^k * (j.val.choose k : ℚ) * ((n-1-k).choose (i.val-k) : ℚ) else 0 := by
      apply Finset.sum_congr rfl
      intro k hk
      have hkn : k ≤ n-1 := by simp only [mem_range] at hk; omega
      by_cases h : k ≤ min i.val j.val
      · rw [if_pos h]
        have hki : k ≤ i.val := le_trans h (min_le_left _ _)
        have key : ((n-1).choose i.val : ℚ) * (i.val.choose k : ℚ) =
            ((n-1).choose k : ℚ) * ((n-1-k).choose (i.val-k) : ℚ) := by
          exact_mod_cast Nat.choose_mul (n := n-1) (k := i.val) (s := k) hki
        have hden : ((n-1).choose k : ℚ) ≠ 0 := by exact_mod_cast Nat.choose_ne_zero hkn
        field_simp
        linear_combination (j.val.choose k : ℚ) * key
      · rw [if_neg h]
        by_cases hki : k ≤ i.val
        · have hkj : j.val < k := by omega
          simp [Nat.choose_eq_zero_of_lt hkj]
        · simp [Nat.choose_eq_zero_of_lt (lt_of_not_ge hki)]
    _ = _ := by
      rw [Finset.sum_ite]
      simp only [Finset.sum_const_zero, add_zero]
      congr 1
      ext k
      simp [Finset.mem_filter, Finset.mem_range]
      omega

theorem krawtchouk_square_identity (n : ℕ) :
    (n.factorial : ℚ) * ((krawtchouk n).permanent : ℚ) =
      (∏ i : Fin n, ((n-1).choose i.val : ℚ)) *
        ∑ f : Fin n → Fin n, (∏ i, weight n (f i)) *
          (∑ σ : Perm (Fin n), ∏ i, binomMat n (σ i) (f i)) ^ 2 := by
  classical
  have hperm : ((krawtchouk n).permanent : ℚ) =
      (∏ i : Fin n, ((n-1).choose i.val : ℚ)) * (gramWeighted (binomMat n) (weight n)).permanent := by
    unfold Matrix.permanent
    push_cast
    simp_rw [krawtchouk_gram, Finset.prod_mul_distrib, Finset.mul_sum]
    apply sum_congr rfl
    intro σ _
    rw [Equiv.prod_comp σ (fun i : Fin n => ((n-1).choose i.val : ℚ))]
  rw [hperm, mul_left_comm]
  congr 1
  simpa [Fintype.card_perm] using permanent_square_sum (binomMat n) (weight n)

end OMA.A397445LargeTwoPart



/-! RESEARCH ATTEMPT (local): integer binomial-basis algebra. This supports the simpler
proof of occupancy-coefficient divisibility without formalizing cycle partitions. -/
namespace OMA.A397445LargeTwoPart
open Finset

def HasBinDegree (d : ℕ) (f : ℕ → ℤ) : Prop :=
  ∃ c : ℕ → ℤ, ∀ n, f n = ∑ k ∈ Finset.range (d+1), c k * (n.choose k : ℤ)

theorem hasBinDegree_mono {d e : ℕ} {f : ℕ → ℤ} (h : d ≤ e) (hf : HasBinDegree d f) : HasBinDegree e f := by
  obtain ⟨c,hc⟩ := hf
  refine ⟨fun k => if k ≤ d then c k else 0, fun n => ?_⟩
  rw [hc]
  calc
    _ = ∑ k ∈ Finset.range (d+1), (if k ≤ d then c k else 0) * (n.choose k : ℤ) := by
      apply sum_congr rfl
      intro k hk
      have : k ≤ d := by simpa using hk
      simp [this]
    _ = _ := by
      apply Finset.sum_subset (range_mono (by omega))
      intro k hk hk'
      have : ¬k ≤ d := by simpa using hk'
      simp [this]

theorem hasBinDegree_choose (k : ℕ) : HasBinDegree k (fun n => (n.choose k : ℤ)) := by
  refine ⟨fun j => if j = k then 1 else 0, fun n => ?_⟩
  symm
  rw [sum_eq_single k]
  · simp
  · intro b hb hne
    simp [hne]
  · simp

theorem hasBinDegree_add {d : ℕ} {f g : ℕ → ℤ} (hf : HasBinDegree d f) (hg : HasBinDegree d g) :
    HasBinDegree d (fun n => f n + g n) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  refine ⟨fun k => a k + b k, fun n => ?_⟩
  simp only [ha, hb, add_mul, sum_add_distrib]

theorem hasBinDegree_scale {d : ℕ} {f : ℕ → ℤ} (hf : HasBinDegree d f) (a : ℤ) :
    HasBinDegree d (fun n => a * f n) := by
  obtain ⟨c,hc⟩ := hf
  refine ⟨fun k => a*c k, fun n => ?_⟩
  change a * f n = _
  rw [hc, mul_sum]
  simp only [mul_assoc]

theorem hasBinDegree_sum {α : Type*} {s : Finset α} {d : ℕ} {f : α → ℕ → ℤ}
    (hf : ∀ a ∈ s, HasBinDegree d (f a)) : HasBinDegree d (fun n => ∑ a ∈ s, f a n) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp⟩
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact hasBinDegree_add (hf a (by simp)) (ih (fun x hx => hf x (by simp [hx])))

theorem hockey_stick (n k : ℕ) : ∑ i ∈ range n, (i.choose k : ℤ) = (n.choose (k+1) : ℤ) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih, Nat.choose_succ_succ', Nat.cast_add]; ring

theorem hasBinDegree_antiderivative {d : ℕ} {f : ℕ → ℤ} (hf : HasBinDegree d f) (a : ℤ) :
    HasBinDegree (d+1) (fun n => a + ∑ i ∈ range n, f i) := by
  obtain ⟨c,hc⟩ := hf
  refine ⟨fun k => if k = 0 then a else c (k-1), fun n => ?_⟩
  change a + ∑ i ∈ range n, f i = _
  calc
    _ = a + ∑ k ∈ range (d+1), c k * (n.choose (k+1) : ℤ) := by
      simp_rw [hc]
      rw [sum_comm]
      simp_rw [← mul_sum, hockey_stick]
    _ = _ := by
      conv_rhs => rw [Finset.sum_range_succ']
      simp [add_comm]

theorem choose_product_degree (a b : ℕ) :
    HasBinDegree (a+b) (fun n => (n.choose a : ℤ) * (n.choose b : ℤ)) := by
  have aux : ∀ d a b : ℕ, a+b=d → HasBinDegree d (fun n => (n.choose a : ℤ) * (n.choose b : ℤ)) := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro a b hd
      cases a with
      | zero =>
        simp at hd
        subst d
        simpa using hasBinDegree_choose b
      | succ a =>
        cases b with
        | zero =>
          simp at hd
          subst d
          simpa using hasBinDegree_choose (a+1)
        | succ b =>
          let g : ℕ → ℤ := fun n => (n.choose a : ℤ)*(n.choose (b+1) : ℤ) +
            (n.choose (a+1) : ℤ)*(n.choose b : ℤ) + (n.choose a : ℤ)*(n.choose b : ℤ)
          have h1 := ih (a+(b+1)) (by omega) a (b+1) rfl
          have h2 := ih ((a+1)+b) (by omega) (a+1) b rfl
          have h3 := ih (a+b) (by omega) a b rfl
          have hg : HasBinDegree (d-1) g := hasBinDegree_add
            (hasBinDegree_add (hasBinDegree_mono (by omega) h1) (hasBinDegree_mono (by omega) h2))
            (hasBinDegree_mono (by omega) h3)
          have h := hasBinDegree_antiderivative hg 0
          rw [show d-1+1=d by omega] at h
          have htel (n : ℕ) : (n.choose (a+1) : ℤ) * (n.choose (b+1) : ℤ) = 0 + ∑ i ∈ range n, g i := by
            induction n with
            | zero => simp
            | succ n ih =>
              rw [sum_range_succ, ← add_assoc, ← ih, Nat.choose_succ_succ', Nat.choose_succ_succ']
              push_cast
              unfold g
              ring
          rw [← funext htel] at h
          exact h
  exact aux _ _ _ rfl

theorem hasBinDegree_mul {d e : ℕ} {f g : ℕ → ℤ} (hf : HasBinDegree d f) (hg : HasBinDegree e g) :
    HasBinDegree (d+e) (fun n => f n*g n) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  have heq : (fun n => f n*g n) = fun n => ∑ i ∈ range (d+1), ∑ j ∈ range (e+1),
      (a i * b j) * ((n.choose i : ℤ) * (n.choose j : ℤ)) := by
    funext n
    rw [ha, hb, sum_mul_sum]
    apply sum_congr rfl
    intro i hi
    apply sum_congr rfl
    intro j hj
    ring
  rw [heq]
  apply hasBinDegree_sum
  intro i hi
  apply hasBinDegree_sum
  intro j hj
  have hij : i+j ≤ d+e := by simp only [mem_range] at hi hj; omega
  exact hasBinDegree_scale (hasBinDegree_mono hij (choose_product_degree i j)) _

end OMA.A397445LargeTwoPart



/-! RESEARCH ATTEMPT (local): permutation occupancy fiber cardinality. -/
namespace OMA.A397445LargeTwoPart
open Equiv Finset

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

noncomputable def permFiberEquiv (f g : α → β) :
    {σ : Perm α // ∀ i, f (σ i) = g i} ≃
      (∀ k : β, {i : α // g i = k} ≃ {i : α // f i = k}) := by
  classical
  refine ⟨fun σ k => ?_, fun e => ⟨Equiv.ofFiberEquiv e, Equiv.ofFiberEquiv_map e⟩, ?_, ?_⟩
  · refine ⟨fun i => ⟨σ.1 i, (σ.2 i).trans i.2⟩,
      fun i => ⟨σ.1.symm i, ?_⟩, ?_, ?_⟩
    · rw [← σ.2, Equiv.apply_symm_apply, i.2]
    · intro i; ext; simp
    · intro i; ext; simp
  · intro σ
    apply Subtype.ext
    ext i
    rfl
  · intro e
    funext k
    ext i
    rcases i with ⟨i,hi⟩
    subst k
    rfl

noncomputable def occ (f : α → β) (k : β) : ℕ := Fintype.card {i : α // f i = k}

theorem perm_fiber_card (f g : α → β) (h : ∀ k, occ f k = occ g k) :
    Fintype.card {σ : Perm α // ∀ i, f (σ i) = g i} = ∏ k, (occ f k).factorial := by
  classical
  rw [Fintype.card_congr (permFiberEquiv f g), Fintype.card_pi]
  apply Finset.prod_congr rfl
  intro k _
  have e := Fintype.equivOfCardEq (h k).symm
  rw [Fintype.card_equiv e]
  change (occ g k).factorial = (occ f k).factorial
  rw [← h k]

end OMA.A397445LargeTwoPart

/-! RESEARCH ATTEMPT (local): recurrence for occupancy coefficient and binomial degree bound. -/
namespace OMA.A397445LargeTwoPart
open Finset

noncomputable def occCoeff (b : ℕ) (m : Fin b → ℕ) : ℕ → ℤ
  | 0 => if m = fun _ => 0 then 1 else 0
  | n+1 => occCoeff b m n + ∑ k : Fin b, if 0 < m k then
      (n.choose (k.val+1) : ℤ) * occCoeff b (Function.update m k (m k-1)) n else 0

def occDegree (b : ℕ) (m : Fin b → ℕ) : ℕ := ∑ k : Fin b, (k.val+2) * m k

theorem occCoeff_zero (b n : ℕ) : occCoeff b (fun _ => 0) n = 1 := by
  induction n with
  | zero => simp [occCoeff]
  | succ n ih => simp [occCoeff, ih]

theorem occDegree_update (b : ℕ) (m : Fin b → ℕ) (k : Fin b) (hk : 0 < m k) :
    occDegree b (Function.update m k (m k-1)) + (k.val+2) = occDegree b m := by
  unfold occDegree
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ k), ← Finset.sum_erase_add _ _ (Finset.mem_univ k)]
  have hs : ∑ l ∈ (Finset.univ : Finset (Fin b)).erase k, (l.val+2) * Function.update m k (m k-1) l =
      ∑ l ∈ (Finset.univ : Finset (Fin b)).erase k, (l.val+2) * m l := by
    apply Finset.sum_congr rfl
    intro l hl
    rw [Function.update_of_ne (Finset.mem_erase.mp hl).1]
  rw [hs, Function.update_self]
  have : m k = (m k - 1) + 1 := by omega
  conv_rhs => rw [this, Nat.mul_add, Nat.mul_one, ← add_assoc]

theorem occCoeff_has_degree (b : ℕ) (m : Fin b → ℕ) :
    HasBinDegree (occDegree b m) (occCoeff b m) := by
  classical
  have aux : ∀ d (m : Fin b → ℕ), occDegree b m = d → HasBinDegree d (occCoeff b m) := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro m hd
      by_cases hm : m = (fun _ => 0)
      · subst m
        simp [occDegree] at hd
        subst d
        exact ⟨fun _ => 1, by simp [occCoeff_zero]⟩
      have hdpos : 0 < d := by
        by_contra! hz
        apply hm
        funext k
        have he := Finset.single_le_sum (f := fun k : Fin b => (k.val+2)*m k)
          (fun l _ => Nat.zero_le _) (Finset.mem_univ k)
        change (k.val+2)*m k ≤ occDegree b m at he
        rw [hd] at he
        have hk : 0 < k.val+2 := by omega
        nlinarith
      let g : ℕ → ℤ := fun n => ∑ k : Fin b, if 0 < m k then
        (n.choose (k.val+1) : ℤ) * occCoeff b (Function.update m k (m k-1)) n else 0
      have hg : HasBinDegree (d-1) g := by
        unfold g
        apply hasBinDegree_sum
        intro k _
        by_cases hk : 0 < m k
        · simp only [hk, if_true]
          have hdeg := occDegree_update b m k hk
          rw [hd] at hdeg
          have hlt : occDegree b (Function.update m k (m k-1)) < d := by omega
          have h1 := ih _ hlt _ rfl
          have h2 := hasBinDegree_mul (hasBinDegree_choose (k.val+1)) h1
          exact hasBinDegree_mono (by omega) h2
        · simp only [hk, if_false]
          exact ⟨fun _ => 0, by simp⟩
      have ht : occCoeff b m = fun n => 0 + ∑ i ∈ range n, g i := by
        funext n
        induction n with
        | zero => simp [occCoeff, hm]
        | succ n hn =>
          rw [occCoeff, sum_range_succ, ← add_assoc, ← hn]
      rw [ht, ← show d-1+1 = d by omega]
      exact hasBinDegree_antiderivative hg 0
  exact aux _ _ rfl

theorem occCoeff_pow_two_dvd (b r : ℕ) (m : Fin b → ℕ) (hm : m ≠ fun _ => 0) :
    (2 : ℤ) ^ (r - Nat.log 2 (occDegree b m)) ∣ occCoeff b m (2^r) := by
  obtain ⟨c,hc⟩ := occCoeff_has_degree b m
  have hc0 : c 0 = 0 := by
    have h := hc 0
    simp [occCoeff, hm, Finset.sum_range_succ'] at h
    exact h.symm
  rw [hc]
  exact choose_combination_dvd r _ c hc0

end OMA.A397445LargeTwoPart


/-! RESEARCH ATTEMPT (local): connect recursive occupancy coefficients to explicit sums. -/
namespace OMA.A397445LargeTwoPart
open Finset Equiv

def labelCount {n b : ℕ} (f : Fin n → Fin b) (k : Fin b) : ℕ :=
  ∑ i, if f i = k then 1 else 0

noncomputable def exactCoeff (b : ℕ) (m : Fin b → ℕ) (n : ℕ) : ℤ :=
  ∑ f : Fin n → Fin (b+1), if ∀ k : Fin b, labelCount f k.succ = m k then
    ∏ i : Fin n, (i.val.choose (f i).val : ℤ) else 0

theorem labelCount_snoc {n b : ℕ} (f : Fin n → Fin b) (z k : Fin b) :
    labelCount (Fin.snoc f z) k = labelCount f k + if z = k then 1 else 0 := by
  simp only [labelCount, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]

theorem exactCoeff_succ (b : ℕ) (m : Fin b → ℕ) (n : ℕ) :
    exactCoeff b m (n+1) = exactCoeff b m n + ∑ k : Fin b, if 0 < m k then
      (n.choose (k.val+1) : ℤ) * exactCoeff b (Function.update m k (m k-1)) n else 0 := by
  classical
  have hp (f : Fin n → Fin (b+1)) (z : Fin (b+1)) :
      (∏ i : Fin (n+1), (i.val.choose (Fin.snoc (α := fun _ : Fin (n+1) => Fin (b+1)) f z i).val : ℤ)) =
        (∏ i : Fin n, (i.val.choose (f i).val : ℤ)) * (n.choose z.val : ℤ) := by
    simp [Fin.prod_univ_castSucc]
  have hzero (f : Fin n → Fin (b+1)) :
      (∀ k : Fin b, labelCount (Fin.snoc f (0 : Fin (b+1))) k.succ = m k) ↔
      ∀ k : Fin b, labelCount f k.succ = m k := by
    have hz : ∀ k : Fin b, (0 : Fin (b+1)) ≠ k.succ := fun k => Ne.symm (Fin.succ_ne_zero k)
    simp [labelCount_snoc, hz]
  have hsucc (f : Fin n → Fin (b+1)) (k : Fin b) :
      (∀ l : Fin b, labelCount (Fin.snoc f k.succ) l.succ = m l) ↔
      0 < m k ∧ ∀ l : Fin b, labelCount f l.succ = Function.update m k (m k-1) l := by
    simp only [labelCount_snoc, Fin.succ_inj]
    constructor
    · intro h
      have hk := h k
      simp at hk
      refine ⟨by omega, fun l => ?_⟩
      by_cases hl : l=k
      · subst l; rw [Function.update_self]; omega
      · simpa [hl, Ne.symm hl, Function.update_of_ne] using h l
    · rintro ⟨hk,h⟩ l
      by_cases hl : l=k
      · subst l
        have hh := h k
        rw [Function.update_self] at hh
        simp; omega
      · simpa [hl, Ne.symm hl, Function.update_of_ne] using h l
  unfold exactCoeff
  let H : (Fin (n+1) → Fin (b+1)) → ℤ := fun f =>
    if ∀ k : Fin b, labelCount f k.succ = m k then ∏ i : Fin (n+1), (i.val.choose (f i).val : ℤ) else 0
  change (∑ f : Fin (n+1) → Fin (b+1), H f) = _
  rw [← Equiv.sum_comp (Fin.snocEquiv (fun _ : Fin (n+1) => Fin (b+1))) H, Fintype.sum_prod_type, Fin.sum_univ_succ]
  have hs (z : Fin (b+1)) (f : Fin n → Fin (b+1)) :
      Fin.snocEquiv (fun _ : Fin (n+1) => Fin (b+1)) (z,f) = Fin.snoc f z := rfl
  simp only [H, hs, hp, hzero, hsucc, Fin.val_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, Fin.val_succ]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  by_cases hk : 0 < m k
  · simp only [hk, true_and, if_true, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro f _
    split_ifs <;> ring
  · simp [hk]

theorem occCoeff_exact (b n : ℕ) (m : Fin b → ℕ) : exactCoeff b m n = occCoeff b m n := by
  induction n generalizing m with
  | zero =>
    unfold exactCoeff
    have hu : (∀ k : Fin b, (0 : ℕ) = m k) ↔ m = (fun _ => 0) := by
      constructor
      · intro h; funext k; exact (h k).symm
      · intro h k; simp [h]
    simp [labelCount, hu, occCoeff]
  | succ n ih => rw [exactCoeff_succ, occCoeff]; simp_rw [ih]

end OMA.A397445LargeTwoPart

/-! RESEARCH ATTEMPT (local): group permutation sums by occupancy. -/
namespace OMA.A397445LargeTwoPart
open Finset Equiv
variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

noncomputable def weightedCoeff (B : α → β → ℚ) (m : β → ℕ) : ℚ :=
  ∑ g : α → β, if occ g = m then ∏ i, B i (g i) else 0

noncomputable def multiplicityFactor (m : β → ℕ) : ℕ := ∏ k, (m k).factorial

theorem comp_fiber_card (f g : α → β) :
    Fintype.card {σ : Perm α // f ∘ σ = g} =
      if occ f = occ g then multiplicityFactor (occ f) else 0 := by
  classical
  let e : {σ : Perm α // f ∘ σ = g} ≃ {σ : Perm α // ∀ i, f (σ i) = g i} :=
    Equiv.subtypeEquivRight (fun σ => ⟨fun h i => congrFun h i, fun h => funext h⟩)
  rw [Fintype.card_congr e]
  by_cases h : occ f = occ g
  · rw [if_pos h, perm_fiber_card f g (congrFun h)]
    rfl
  · rw [if_neg h]
    have : IsEmpty {σ : Perm α // ∀ i, f (σ i) = g i} := ⟨fun σ => h (funext fun k =>
      Fintype.card_congr (((permFiberEquiv f g) σ k).symm))⟩
    exact Fintype.card_eq_zero

theorem perm_sum_by_occupancy (B : α → β → ℚ) (f : α → β) :
    (∑ σ : Perm α, ∏ i, B (σ i) (f i)) =
      (multiplicityFactor (occ f) : ℚ) * weightedCoeff B (occ f) := by
  classical
  let F (g : α→β) : ℚ := ∏ i, B i (g i)
  have he (σ : Perm α) : (∏ i, B (σ i) (f i)) = F (f ∘ σ.symm) := by
    unfold F
    have h := Equiv.prod_comp σ (fun j => B j (f (σ.symm j)))
    simpa using h
  simp_rw [he]
  have hmap : (∑ σ : Perm α, F (f ∘ σ.symm)) = ∑ σ : Perm α, F (f ∘ σ) := by
    exact Equiv.sum_comp (Equiv.inv (Perm α)) (fun σ => F (f ∘ σ))
  rw [hmap, ← Fintype.sum_fiberwise' (fun σ : Perm α => f ∘ σ) F]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  unfold weightedCoeff
  rw [mul_sum]
  apply Finset.sum_congr rfl
  intro g _
  rw [comp_fiber_card f g]
  by_cases h : occ g = occ f
  · rw [if_pos h.symm, if_pos h]
  · rw [if_neg (Ne.symm h), if_neg h]
    simp

end OMA.A397445LargeTwoPart

/-! RESEARCH ATTEMPT (local): arithmetic closure for each nonconstant occupancy term. -/
namespace OMA.A397445LargeTwoPart
open Finset

def occCount (b : ℕ) (m : Fin b → ℕ) : ℕ := ∑ k, m k
def occWeight (b : ℕ) (m : Fin b → ℕ) : ℕ := ∑ k, (k.val+1)*m k

theorem occDegree_eq (b : ℕ) (m : Fin b → ℕ) : occDegree b m = occCount b m + occWeight b m := by
  unfold occDegree occCount occWeight
  rw [← Finset.sum_add_distrib]
  apply sum_congr rfl
  intro k _
  ring

theorem occCount_le_weight (b : ℕ) (m : Fin b → ℕ) : occCount b m ≤ occWeight b m := by
  unfold occCount occWeight
  apply Finset.sum_le_sum
  intro k _
  nlinarith

theorem occCount_pos (b : ℕ) (m : Fin b → ℕ) (hm : m ≠ fun _ => 0) : 0 < occCount b m := by
  by_contra! hz
  apply hm
  funext k
  have h := Finset.single_le_sum (f := m) (fun j _ => Nat.zero_le _) (Finset.mem_univ k)
  unfold occCount at hz
  omega

theorem occ_deficit_relation (b : ℕ) (m : Fin b → ℕ) :
    (∑ k, deficit (m k)) + (∑ k, padicValNat 2 (m k).factorial) = occCount b m := by
  unfold occCount
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro k _
  unfold deficit
  have h := padicValNat_factorial_le (p := 2) (m k)
  omega

theorem occ_twice_deficits (b : ℕ) (m : Fin b → ℕ) :
    2 * (∑ k, deficit (m k)) ≤ occWeight b m + 1 := by
  cases b with
  | zero => simp [occWeight]
  | succ b =>
    unfold occWeight
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, mul_add]
    simp only [Fin.val_zero, zero_add, one_mul]
    have hfirst := twice_deficit_le (m 0)
    have hrest : 2 * (∑ k : Fin b, deficit (m k.succ)) ≤ ∑ k : Fin b, (k.succ.val+1)*m k.succ := by
      rw [mul_sum]
      apply sum_le_sum
      intro k _
      have hle : deficit (m k.succ) ≤ m k.succ := Nat.sub_le ..
      simp only [Fin.val_succ]
      nlinarith
    omega

theorem log_double_le (k : ℕ) (hk : 0 < k) : 2 * Nat.log 2 k ≤ k := by
  have hpow : ∀ a : ℕ, 2*a ≤ 2^a := by
    intro a
    induction a with
    | zero => decide
    | succ a ih =>
      by_cases h : a=0
      · subst a; decide
      · rw [pow_succ]; omega
  exact (hpow _).trans (Nat.pow_log_le_self 2 hk.ne')

theorem occupancy_valuation (r b : ℕ) (m : Fin b → ℕ) (hr : 3 ≤ r)
    (hm : m ≠ fun _ => 0) (hc : occCoeff b m (2^r) ≠ 0) :
    r + padicValNat 2 (occCount b m - 1).factorial + 1 ≤
      2 * padicValInt 2 (occCoeff b m (2^r)) + occWeight b m +
        ∑ k, padicValNat 2 (m k).factorial := by
  have hdvd := occCoeff_pow_two_dvd b r m hm
  have hv := ((padicValInt_dvd_iff (p := 2) _ _).mp hdvd).resolve_left hc
  rw [occDegree_eq] at hv
  have ht := occCount_pos b m hm
  have hw := occCount_le_weight b m
  have hrel := occ_deficit_relation b m
  have hsum := occ_twice_deficits b m
  have hfac := padicValNat_factorial_le (p := 2) (occCount b m - 1)
  by_cases h1 : occCount b m = 1
  · have hv1 : r - Nat.log 2 (1 + occWeight b m) ≤ padicValInt 2 (occCoeff b m (2^r)) := by
      simpa only [h1] using hv
    have hz : padicValNat 2 (occCount b m-1).factorial = 0 := by rw [h1]; simp
    rw [hz]
    have hl : 2 * Nat.log 2 (1 + occWeight b m) ≤ 1 + occWeight b m := by apply log_double_le; omega
    omega
  · have hdef : 0 < deficit (occCount b m-1) := deficit_pos (by omega)
    unfold deficit at hdef
    have hw0 : 0 < occWeight b m := by omega
    have hlog := Nat.log_mono_right (b := 2) (show occCount b m+occWeight b m ≤ 2*occWeight b m by omega)
    have hlog2 := log_half_bound (occWeight b m) hw0
    omega

end OMA.A397445LargeTwoPart

/-! RESEARCH ATTEMPT (local): exact occupancy-grouped permanent identity. -/
namespace OMA.A397445LargeTwoPart
open Finset Equiv
variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

noncomputable def weightOcc (w : β → ℚ) (m : β → ℕ) : ℚ := ∏ k, w k ^ (m k)

noncomputable def realizedOcc (α β : Type*) [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] : Finset (β → ℕ) := by
  classical
  exact (Finset.univ : Finset (α → β)).image occ

omit [DecidableEq α] in
theorem weight_by_occ (w : β → ℚ) (f : α → β) :
    (∏ i, w (f i)) = weightOcc w (occ f) := by
  classical
  rw [← Fintype.prod_fiberwise' f w]
  simp [weightOcc, occ]

theorem countOcc_factorial (f : α → β) :
    (Fintype.card (Perm α) : ℚ) = (multiplicityFactor (occ f) : ℚ) *
      ((Finset.univ.filter (fun g : α → β => occ g = occ f)).card : ℚ) := by
  classical
  have h := perm_sum_by_occupancy (fun (_ : α) (_ : β) => (1 : ℚ)) f
  simpa [weightedCoeff, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul] using h

theorem permanent_grouped (B : α → β → ℚ) (w : β → ℚ) :
    (gramWeighted B w).permanent = ∑ m ∈ realizedOcc α β,
      weightOcc w m * (multiplicityFactor m : ℚ) * weightedCoeff B m ^ 2 := by
  classical
  have hcard : (Fintype.card (Perm α) : ℚ) ≠ 0 := by positivity
  apply mul_left_cancel₀ hcard
  rw [permanent_square_sum, Finset.mul_sum]
  simp_rw [perm_sum_by_occupancy, weight_by_occ]
  have hmaps : ∀ f ∈ (Finset.univ : Finset (α→β)), occ f ∈ realizedOcc α β := by
    intro f hf
    exact mem_image_of_mem occ hf
  rw [← Finset.sum_fiberwise_of_maps_to' hmaps (fun m => weightOcc w m * ((multiplicityFactor m : ℚ) * weightedCoeff B m)^2)]
  apply Finset.sum_congr rfl
  intro m hm
  have hm' : m ∈ (Finset.univ : Finset (α→β)).image occ := hm
  obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp hm'
  rw [Finset.sum_const, nsmul_eq_mul]
  have hcount := countOcc_factorial f
  rw [hcount]
  ring

end OMA.A397445LargeTwoPart

/-! RESEARCH ATTEMPT (local): connect exact realized occupancy to the recurrence and valuations. -/
namespace OMA.A397445LargeTwoPart
open Finset Equiv

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]

theorem occ_sum (f : α → β) : (∑ k, occ f k) = Fintype.card α := by
  classical
  unfold occ
  rw [← Fintype.card_sigma]
  exact Fintype.card_congr (Equiv.sigmaFiberEquiv f)

theorem occ_eq_labelCount {n b : ℕ} (f : Fin n → Fin b) (k : Fin b) : occ f k = labelCount f k := by
  unfold occ labelCount
  rw [Fintype.card_subtype]
  simp

def posOcc (b : ℕ) (m : Fin (b+1) → ℕ) : Fin b → ℕ := fun k => m k.succ

theorem realized_count (b : ℕ) (m : Fin (b+1) → ℕ)
    (hm : m ∈ realizedOcc (Fin (b+1)) (Fin (b+1))) :
    m 0 + occCount b (posOcc b m) = b+1 := by
  classical
  obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp hm
  have h := occ_sum f
  rw [Fin.sum_univ_succ, Fintype.card_fin] at h
  exact h

theorem weightedCoeff_exact (b : ℕ) (m : Fin (b+1) → ℕ)
    (hm : m ∈ realizedOcc (Fin (b+1)) (Fin (b+1))) :
    weightedCoeff (binomMat (b+1)) m = (occCoeff b (posOcc b m) (b+1) : ℚ) := by
  classical
  rw [← occCoeff_exact]
  unfold weightedCoeff exactCoeff
  push_cast
  apply Finset.sum_congr rfl
  intro g _
  have hiff : occ g = m ↔ ∀ k : Fin b, labelCount g k.succ = posOcc b m k := by
    constructor
    · intro h k
      rw [← occ_eq_labelCount, h]
      rfl
    · intro h
      have hs : ∀ k : Fin b, occ g k.succ = m k.succ := by
        intro k
        rw [occ_eq_labelCount]
        exact h k
      have hsum := occ_sum g
      rw [Fin.sum_univ_succ, Fintype.card_fin] at hsum
      have hcount := realized_count b m hm
      unfold occCount posOcc at hcount
      simp_rw [hs] at hsum
      have hzero : occ g 0 = m 0 := by omega
      funext k
      refine Fin.cases ?_ ?_ k
      · exact hzero
      · exact hs
  simp [hiff, binomMat]

theorem factorial_split_valuation (r t : ℕ) (ht : 0 < t) (hle : t ≤ 2^r) :
    padicValNat 2 (2^r).factorial = padicValNat 2 (2^r-t).factorial + r + padicValNat 2 (t-1).factorial := by
  have hc := choose_valuation_pow_two r t ht hle
  have heq := congrArg (padicValNat 2) (Nat.choose_mul_factorial_mul_factorial hle)
  rw [padicValNat.mul (Nat.mul_ne_zero (Nat.choose_ne_zero hle) (Nat.factorial_ne_zero _)) (Nat.factorial_ne_zero _),
    padicValNat.mul (Nat.choose_ne_zero hle) (Nat.factorial_ne_zero _)] at heq
  have ht' : t = t-1+1 := by omega
  have hf := congrArg (padicValNat 2) (show t.factorial = t*(t-1).factorial by
    conv_lhs => rw [ht', Nat.factorial_succ]
    rw [← ht'])
  rw [padicValNat.mul ht.ne' (Nat.factorial_ne_zero _)] at hf
  omega

theorem valRat_prod {ι : Type*} (s : Finset ι) (f : ι → ℚ) (h : ∀ i ∈ s, f i ≠ 0) :
    padicValRat 2 (∏ i ∈ s, f i) = ∑ i ∈ s, padicValRat 2 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi, sum_insert hi, padicValRat.mul]
    · rw [ih]; intro j hj; exact h j (by simp [hj])
    · exact h i (by simp)
    · exact Finset.prod_ne_zero_iff.mpr (fun j hj => h j (by simp [hj]))

theorem weight_ne_zero (n : ℕ) (k : Fin n) : weight n k ≠ 0 := by
  unfold weight
  apply div_ne_zero (pow_ne_zero _ (by norm_num))
  exact_mod_cast Nat.choose_ne_zero (by omega : k.val ≤ n-1)

theorem weight_valuation (b r : ℕ) (hb : b+1=2^r) (k : Fin (b+1)) :
    padicValRat 2 (weight (b+1) k) = k.val := by
  unfold weight
  have hkey : b+1-1 = 2^r-1 := by omega
  have hk : k.val < 2^r := by omega
  have hv : padicValNat 2 ((b+1-1).choose k.val) = 0 := by
    rw [hkey]
    apply padicValNat.eq_zero_of_not_dvd
    rw [Nat.dvd_iff_mod_eq_zero, choose_odd_pow_sub_one r k.val hk]
    decide
  rw [padicValRat.div (p := 2) (pow_ne_zero _ (by norm_num)) (by exact_mod_cast Nat.choose_ne_zero (by omega : k.val ≤ b+1-1)),
    padicValRat.pow, padicValRat.of_nat, hv]
  have hval : padicValRat 2 (-2 : ℚ) = 1 := by
    rw [show (-2 : ℚ) = -(2 : ℚ) by rfl, padicValRat.neg]
    exact padicValRat.self (p := 2) (by decide : 1 < 2)
  simp [hval]

theorem highVal_sum {ι : Type*} (s : Finset ι) (f : ι → ℚ) (v : ℤ)
    (h : ∀ i ∈ s, f i = 0 ∨ v < padicValRat 2 (f i)) :
    (∑ i ∈ s, f i) = 0 ∨ v < padicValRat 2 (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi]
    have h1 := h i (by simp)
    have h2 := ih (fun j hj => h j (by simp [hj]))
    rcases h1 with hz|hv
    · simp [hz, h2]
    rcases h2 with hz|hv2
    · simp [hz, hv]
    by_cases he : f i + ∑ j ∈ s, f j = 0
    · exact Or.inl he
    · exact Or.inr (lt_of_lt_of_le (lt_min hv hv2) (padicValRat.min_le_padicValRat_add he))

end OMA.A397445LargeTwoPart

/-! RESEARCH ATTEMPT (local): nonvanishing of Krawtchouk permanents in power-of-two dimensions. -/
namespace OMA.A397445LargeTwoPart
open Finset Equiv
open OMA.S_oeis_a397445

noncomputable def groupedTerm (b : ℕ) (m : Fin (b+1) → ℕ) : ℚ :=
  weightOcc (weight (b+1)) m * (multiplicityFactor m : ℚ) *
    (weightedCoeff (binomMat (b+1)) m)^2

theorem multiplicity_factor_ne {β : Type*} [Fintype β] (m : β → ℕ) : multiplicityFactor m ≠ 0 := by
  unfold multiplicityFactor
  exact Finset.prod_ne_zero_iff.mpr (fun _ _ => Nat.factorial_ne_zero _)

theorem mulFactor_valuation {β : Type*} [Fintype β] (m : β → ℕ) :
    padicValRat 2 (multiplicityFactor m : ℚ) = ∑ k, (padicValNat 2 (m k).factorial : ℤ) := by
  unfold multiplicityFactor
  push_cast
  rw [valRat_prod]
  intro k _
  exact_mod_cast Nat.factorial_ne_zero _

theorem weightOcc_ne_zero (b : ℕ) (m : Fin (b+1) → ℕ) : weightOcc (weight (b+1)) m ≠ 0 := by
  unfold weightOcc
  exact Finset.prod_ne_zero_iff.mpr fun k _ => pow_ne_zero _ (weight_ne_zero _ k)

theorem weightOcc_valuation (b r : ℕ) (hb : b+1=2^r) (m : Fin (b+1) → ℕ) :
    padicValRat 2 (weightOcc (weight (b+1)) m) = (occWeight b (posOcc b m) : ℤ) := by
  unfold weightOcc
  rw [valRat_prod]
  · simp_rw [padicValRat.pow, weight_valuation b r hb]
    rw [Fin.sum_univ_succ]
    simp [occWeight, posOcc, mul_comm]
  · intro k _
    exact pow_ne_zero _ (weight_ne_zero _ k)

theorem term_high (b r : ℕ) (hb : b+1=2^r) (hr : 3 ≤ r) (m : Fin (b+1) → ℕ)
    (hm : m ∈ realizedOcc (Fin (b+1)) (Fin (b+1))) (hpos : posOcc b m ≠ fun _ => 0) :
    groupedTerm b m = 0 ∨
      (padicValNat 2 (b+1).factorial : ℤ) < padicValRat 2 (groupedTerm b m) := by
  let C := occCoeff b (posOcc b m) (b+1)
  have hC : weightedCoeff (binomMat (b+1)) m = (C : ℚ) := weightedCoeff_exact b m hm
  by_cases hz : C=0
  · left
    simp [groupedTerm, hC, hz]
  right
  have hCq : (C : ℚ) ≠ 0 := by exact_mod_cast hz
  have hmul : (multiplicityFactor m : ℚ) ≠ 0 := by exact_mod_cast multiplicity_factor_ne m
  have hw := weightOcc_ne_zero b m
  unfold groupedTerm
  rw [hC, padicValRat.mul (p := 2) (mul_ne_zero hw hmul) (pow_ne_zero _ hCq),
    padicValRat.mul (p := 2) hw hmul, padicValRat.pow, padicValRat.of_int,
    weightOcc_valuation b r hb, mulFactor_valuation]
  rw [Fin.sum_univ_succ]
  have hin := occupancy_valuation r b (posOcc b m) hr hpos (by simpa [← hb, C] using hz)
  have hcount := realized_count b m hm
  have ht := occCount_pos b (posOcc b m) hpos
  have hle : occCount b (posOcc b m) ≤ 2^r := by omega
  have hsplit := factorial_split_valuation r _ ht hle
  have hz0 : 2^r-occCount b (posOcc b m)= m 0 := by omega
  rw [hz0, ← hb] at hsplit
  have hval : padicValInt 2 (occCoeff b (posOcc b m) (2^r)) = padicValInt 2 C := by simp [← hb, C]
  rw [hval] at hin
  change r + padicValNat 2 (occCount b (posOcc b m)-1).factorial + 1 ≤
      2 * padicValInt 2 C + occWeight b (posOcc b m) + ∑ k : Fin b, padicValNat 2 (m k.succ).factorial at hin
  have hn : padicValNat 2 (b+1).factorial < occWeight b (posOcc b m) +
      (padicValNat 2 (m 0).factorial + ∑ k : Fin b, padicValNat 2 (m k.succ).factorial) + 2 * padicValInt 2 C := by omega
  exact_mod_cast hn

noncomputable def zeroOcc (b : ℕ) : Fin (b+1) → ℕ := occ (fun _ : Fin (b+1) => (0 : Fin (b+1)))

theorem zeroOcc_mem (b : ℕ) : zeroOcc b ∈ realizedOcc (Fin (b+1)) (Fin (b+1)) := by
  classical
  apply mem_image_of_mem
  simp

theorem zeroOcc_pos (b : ℕ) : posOcc b (zeroOcc b) = fun _ => 0 := by
  funext k
  unfold posOcc zeroOcc
  rw [occ_eq_labelCount]
  have h : (0 : Fin (b+1)) ≠ k.succ := Ne.symm (Fin.succ_ne_zero k)
  simp [labelCount, h]

theorem zeroOcc_zero (b : ℕ) : zeroOcc b 0 = b+1 := by
  have h := realized_count b (zeroOcc b) (zeroOcc_mem b)
  rw [zeroOcc_pos] at h
  simpa [occCount] using h

theorem term_zeroOcc (b : ℕ) : groupedTerm b (zeroOcc b) = ((b+1).factorial : ℚ) := by
  classical
  have hweight : weightOcc (weight (b+1)) (zeroOcc b) = 1 := by
    unfold weightOcc
    rw [Fin.prod_univ_succ]
    have hs : ∀ k : Fin b, zeroOcc b k.succ = 0 := fun k => congrFun (zeroOcc_pos b) k
    simp [hs, weight]
  have hμ : multiplicityFactor (zeroOcc b) = (b+1).factorial := by
    unfold multiplicityFactor
    rw [Fin.prod_univ_succ, zeroOcc_zero]
    have hs : ∀ k : Fin b, zeroOcc b k.succ = 0 := fun k => congrFun (zeroOcc_pos b) k
    simp [hs]
  unfold groupedTerm
  rw [hweight, hμ, weightedCoeff_exact b _ (zeroOcc_mem b), zeroOcc_pos, occCoeff_zero]
  simp

theorem posOcc_ne_zero (b : ℕ) (m : Fin (b+1) → ℕ)
    (hm : m ∈ realizedOcc (Fin (b+1)) (Fin (b+1))) (hne : m ≠ zeroOcc b) :
    posOcc b m ≠ fun _ => 0 := by
  intro hz
  have hcount := realized_count b m hm
  rw [hz] at hcount
  have h0 : m 0=b+1 := by simpa [occCount] using hcount
  apply hne
  funext k
  refine Fin.cases ?_ ?_ k
  · rw [h0, zeroOcc_zero]
  · intro l
    exact (congrFun hz l).trans (congrFun (zeroOcc_pos b) l).symm

theorem gram_nonzero_power (b r : ℕ) (hb : b+1=2^r) (hr : 3 ≤ r) :
    (gramWeighted (binomMat (b+1)) (weight (b+1))).permanent ≠ 0 := by
  classical
  have h := permanent_grouped (binomMat (b+1)) (weight (b+1))
  change _ = ∑ m ∈ realizedOcc (Fin (b+1)) (Fin (b+1)), groupedTerm b m at h
  rw [← Finset.sum_erase_add _ _ (zeroOcc_mem b), term_zeroOcc] at h
  let s := (realizedOcc (Fin (b+1)) (Fin (b+1))).erase (zeroOcc b)
  let rest := ∑ m ∈ s, groupedTerm b m
  have hs : rest=0 ∨ (padicValNat 2 (b+1).factorial : ℤ) < padicValRat 2 rest := by
    apply highVal_sum
    intro m hm
    have hmem := Finset.mem_erase.mp hm
    exact term_high b r hb hr m hmem.2 (posOcc_ne_zero b m hmem.2 hmem.1)
  intro hzero
  rw [hzero] at h
  change 0=rest+((b+1).factorial : ℚ) at h
  have hrneg : rest = -((b+1).factorial : ℚ) := by linarith
  rcases hs with hz|hv
  · rw [hz] at h
    have hp : (0 : ℚ)<(b+1).factorial := by positivity
    linarith
  · rw [hrneg, padicValRat.neg, padicValRat.of_nat] at hv
    omega

theorem krawtchouk_nonvanishing_large_power (r : ℕ) (hr : 3 ≤ r) :
    (krawtchouk (2^r)).permanent ≠ 0 := by
  let b := 2^r-1
  have hb : b+1=2^r := by
    dsimp [b]
    have hp : 0 < 2^r := by positivity
    omega
  rw [← hb]
  have hgram := gram_nonzero_power b r hb hr
  have h := krawtchouk_square_identity (b+1)
  rw [← permanent_square_sum (binomMat (b+1)) (weight (b+1))] at h
  intro hzero
  rw [hzero, Int.cast_zero, mul_zero] at h
  have hrow : (∏ i : Fin (b+1), ((b+1-1).choose i.val : ℚ)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    exact_mod_cast Nat.choose_ne_zero (by omega : i.val ≤ b+1-1)
  have hp : ((Fintype.card (Perm (Fin (b+1)))) : ℚ) ≠ 0 := by positivity
  exact (mul_ne_zero hrow (mul_ne_zero hp hgram)) h.symm

end OMA.A397445LargeTwoPart

/-! RESEARCH ATTEMPT (local): small kernel-checked bases and all positive power-of-two dimensions. -/
namespace OMA.A397445LargeTwoPart
open OMA.S_oeis_a397445

theorem krawtchouk_zero : (krawtchouk 0).permanent ≠ 0 := by
  rw [Matrix.permanent_isEmpty]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem krawtchouk_four : (krawtchouk 4).permanent ≠ 0 := by
  decide +kernel

theorem krawtchouk_nonvanishing_power (r : ℕ) (hr : 2 ≤ r) :
    (krawtchouk (2^r)).permanent ≠ 0 := by
  by_cases h : 3 ≤ r
  · exact krawtchouk_nonvanishing_large_power r h
  · have : r=2 := by omega
    subst r
    exact krawtchouk_four

end OMA.A397445LargeTwoPart

/-! RESEARCH ATTEMPT (local): general binomial valuations for Krawtchouk extension. -/
namespace OMA.A397445LargeTwoPart
open Finset Nat

theorem factorial_val_half (x : ℕ) : padicValNat 2 x.factorial = x/2 + padicValNat 2 (x/2).factorial := by
  have h := padicValNat_factorial_mul (p := 2) (x/2)
  rw [padicValNat_mul_div_factorial] at h
  simpa [add_comm] using h

theorem choose_val_add_factorials {n k : ℕ} (hk : k ≤ n) :
    padicValNat 2 (n.choose k) + padicValNat 2 k.factorial + padicValNat 2 (n-k).factorial =
      padicValNat 2 n.factorial := by
  have h := congrArg (padicValNat 2) (Nat.choose_mul_factorial_mul_factorial hk)
  rwa [padicValNat.mul (Nat.mul_ne_zero (Nat.choose_ne_zero hk) (Nat.factorial_ne_zero _)) (Nat.factorial_ne_zero _),
    padicValNat.mul (Nat.choose_ne_zero hk) (Nat.factorial_ne_zero _)] at h

theorem choose_odd_halve_val (N k : ℕ) (hk : k ≤ 2*N+1) :
    padicValNat 2 ((2*N+1).choose k) = padicValNat 2 (N.choose (k/2)) := by
  have h1 := choose_val_add_factorials hk
  have h2 := choose_val_add_factorials (by omega : k/2 ≤ N)
  have hhalf1 : (2*N+1)/2 = N := by omega
  have hhalf2 : (2*N+1-k)/2 = N-k/2 := by omega
  rw [factorial_val_half (2*N+1), hhalf1, factorial_val_half k, factorial_val_half (2*N+1-k), hhalf2] at h1
  omega

theorem choose_two_part_eq (m r k : ℕ) (hm : 0 < m) (hk : k < m*2^r) :
    padicValNat 2 ((m*2^r-1).choose k) = padicValNat 2 ((m-1).choose (k/2^r)) := by
  induction r generalizing k with
  | zero => simp
  | succ r ih =>
    have hp : 0 < m*2^r := by positivity
    have he : m*2^(r+1)-1 = 2*(m*2^r-1)+1 := by
      rw [pow_succ, ← Nat.mul_assoc]; omega
    have hk2 : k≤2*(m*2^r-1)+1 := by omega
    have hdiv : k/2< m*2^r := by omega
    rw [he, choose_odd_halve_val _ _ hk2, ih _ hdiv, Nat.div_div_eq_div_mul, mul_comm 2 (2^r), ← pow_succ]

theorem choose_val_le_log {n k : ℕ} (hk : k≤n) : padicValNat 2 (n.choose k) ≤ Nat.log 2 n := by
  rw [padicValNat_choose (p := 2) hk (b := Nat.log 2 n +1) (by omega)]
  exact (Finset.card_filter_le _ _).trans (by simp)

theorem choose_val_lower {n r h : ℕ} (hn : 0<n) (hrn : padicValNat 2 n=r)
    (hh : 0<h) (hh' : h≤n) : r ≤ padicValNat 2 (n.choose h)+padicValNat 2 h := by
  have heq := Nat.add_one_mul_choose_eq (n-1) (h-1)
  rw [show n-1+1=n by omega, show h-1+1=h by omega] at heq
  have hval := congrArg (padicValNat 2) heq
  rw [padicValNat.mul hn.ne' (Nat.choose_pos (by omega : h-1≤n-1)).ne',
    padicValNat.mul (Nat.choose_pos hh').ne' hh.ne', hrn] at hval
  omega

theorem choose_combination_general_dvd (n r d : ℕ) (hn : 0<n) (hrn : padicValNat 2 n=r)
    (c : ℕ → ℤ) (hc0 : c 0=0) :
    (2 : ℤ)^(r-Nat.log 2 d) ∣ ∑ k ∈ Finset.range (d+1), c k*(n.choose k : ℤ) := by
  apply Finset.dvd_sum
  intro k hk
  by_cases hz : k=0
  · simp [hz,hc0]
  by_cases hkn : k≤n
  · have hv := choose_val_lower hn hrn (Nat.pos_of_ne_zero hz) hkn
    have hlog := (padicValNat_le_nat_log (p := 2) k).trans (Nat.log_mono_right (by simpa [mem_range] using hk : k≤d))
    have hdiv : 2^(r-Nat.log 2 d) ∣ n.choose k :=
      (padicValNat_dvd_iff_le (p := 2) (Nat.choose_pos hkn).ne').2 (by omega)
    exact dvd_mul_of_dvd_right (by exact_mod_cast hdiv) _
  · simp [Nat.choose_eq_zero_of_lt (by omega : n<k)]

theorem occCoeff_general_dvd (b n r : ℕ) (m : Fin b → ℕ) (hm : m≠ fun _=>0)
    (hn : 0<n) (hrn : padicValNat 2 n=r) :
    (2 : ℤ)^(r-Nat.log 2 (occDegree b m)) ∣ occCoeff b m n := by
  obtain ⟨c,hc⟩ := occCoeff_has_degree b m
  have hc0 : c 0=0 := by
    have h := hc 0
    simp [occCoeff, hm, Finset.sum_range_succ'] at h
    exact h.symm
  rw [hc]
  exact choose_combination_general_dvd n r _ hn hrn c hc0

theorem factorial_split_general (n r t : ℕ) (hn : 0<n) (hrn : padicValNat 2 n=r)
    (ht : 0<t) (hle : t≤n) :
    padicValNat 2 n.factorial = padicValNat 2 (n-t).factorial + r +
      padicValNat 2 (t-1).factorial + padicValNat 2 ((n-1).choose (t-1)) := by
  have h1 := choose_val_add_factorials (by omega : t-1≤n-1)
  rw [show n-1-(t-1)=n-t by omega] at h1
  have hfac : n.factorial = n*(n-1).factorial := by
    have he : n=n-1+1 := by omega
    conv_lhs => rw [he, Nat.factorial_succ]
    rw [← he]
  have h2 := congrArg (padicValNat 2) hfac
  rw [padicValNat.mul hn.ne' (Nat.factorial_ne_zero _), hrn] at h2
  omega

end OMA.A397445LargeTwoPart

/-! RESEARCH ATTEMPT (local): occupancy inequalities with denominator losses. -/
namespace OMA.A397445LargeTwoPart
open Finset Nat

def denLoss (b : ℕ) (m : Fin b → ℕ) : ℕ :=
  ∑ k, m k * padicValNat 2 (b.choose (k.val+1))

theorem power_split (r : ℕ) (hr : 0<r) : 2^r=2^(r-1)*2 := by
  conv_lhs => rw [show r=r-1+1 by omega, pow_succ]

theorem large_budgets (r B : ℕ) (hr : 3≤r) (ht : B+r≤2^(r-1)+1) :
    2*(B+1)≤2^r := by
  rw [power_split r (by omega)]
  omega

theorem weighted_deficit_bound (b r B : ℕ) (m : Fin b → ℕ) (hr : 3≤r)
    (ht : B+r≤2^(r-1)+1)
    (hbound : ∀ k≤b, padicValNat 2 (b.choose k)≤B)
    (hsmall : ∀ k<2^r, padicValNat 2 (b.choose k)=0) :
    2*((∑ k, deficit (m k)) + denLoss b m) ≤ occWeight b m+1 := by
  cases b with
  | zero => simp [denLoss, occWeight]
  | succ b =>
    have hpow : 8≤2^r := by simpa using (Nat.pow_le_pow_right (by decide : 0<2) hr)
    have hfirst : padicValNat 2 ((b+1).choose 1)=0 := hsmall 1 (by omega)
    unfold denLoss occWeight
    rw [← sum_add_distrib, mul_sum, Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [Fin.val_zero, zero_add, one_mul, hfirst, mul_zero, add_zero]
    have h0 := twice_deficit_le (m 0)
    have hrest : (∑ k : Fin b, 2*(deficit (m k.succ) + m k.succ * padicValNat 2 ((b+1).choose (k.succ.val+1)))) ≤
        ∑ k : Fin b, (k.succ.val+1)*m k.succ := by
      apply sum_le_sum
      intro k _
      have hdef : deficit (m k.succ)≤ m k.succ := Nat.sub_le ..
      by_cases hs : k.succ.val+1<2^r
      · rw [hsmall _ hs, mul_zero, add_zero]
        simp only [Fin.val_succ]
        nlinarith
      · have hb := hbound (k.succ.val+1) (by omega)
        have hbudget := large_budgets r B hr ht
        have hbig : 2*(B+1)≤k.succ.val+1 := by omega
        calc
          _ ≤ 2*(m k.succ + m k.succ*B) := by gcongr
          _ = (2*(B+1))*m k.succ := by ring
          _ ≤ _ := Nat.mul_le_mul_right _ hbig
    omega

theorem occ_deficits_pos (b : ℕ) (m : Fin b → ℕ) (hm : m≠fun _=>0) :
    0 < ∑ k, deficit (m k) := by
  by_contra! hz
  apply hm
  funext k
  have hsingle := Finset.single_le_sum (f := fun k => deficit (m k)) (fun l _ => Nat.zero_le _) (Finset.mem_univ k)
  by_contra hne
  have hp := deficit_pos (Nat.pos_of_ne_zero hne)
  omega

theorem log_single_half_bound (K : ℕ) (hK : 0<K) :
    2*Nat.log 2 (K+1) ≤ K/2+3 := by
  by_cases hs : K<16
  · interval_cases K <;> decide
  let a := Nat.log 2 (K+1)
  have ha : 4≤a := (Nat.le_log_iff_pow_le (by decide : 1<2) (by omega : K+1≠0)).2 (by omega)
  have he : 2^a≤K+1 := Nat.pow_log_le_self 2 (by omega)
  have expBound : ∀ t : ℕ, 4≤t → 4*t≤2^t := by
    intro t ht
    induction t with
    | zero => omega
    | succ t ih =>
      by_cases h : t=3
      · subst t; decide
      · have h' := ih (by omega : 4≤t)
        rw [pow_succ]
        omega
  have hlarge := expBound a ha
  change 2*a≤K/2+3
  omega

theorem occupancy_valuation_general (b r B : ℕ) (m : Fin b → ℕ)
    (hr : 3≤r) (hrn : padicValNat 2 (b+1)=r) (ht : B+r≤2^(r-1)+1)
    (hbound : ∀ k≤b, padicValNat 2 (b.choose k)≤B)
    (hsmall : ∀ k<2^r, padicValNat 2 (b.choose k)=0)
    (hm : m≠fun _=>0) (hc : occCoeff b m (b+1)≠0) (htle : occCount b m≤b+1) :
    r + padicValNat 2 (occCount b m-1).factorial + padicValNat 2 (b.choose (occCount b m-1)) +
      denLoss b m + 1 ≤ 2*padicValInt 2 (occCoeff b m (b+1)) + occWeight b m +
        ∑ k, padicValNat 2 (m k).factorial := by
  have hdvd := occCoeff_general_dvd b (b+1) r m hm (by omega) hrn
  have hv := ((padicValInt_dvd_iff (p := 2) _ _).mp hdvd).resolve_left hc
  rw [occDegree_eq] at hv
  have htp := occCount_pos b m hm
  have hw := occCount_le_weight b m
  have hrel := occ_deficit_relation b m
  have hsum := weighted_deficit_bound b r B m hr ht hbound hsmall
  have hfac := padicValNat_factorial_le (p := 2) (occCount b m-1)
  have hE := hbound (occCount b m-1) (by omega)
  have hKpos : 0<occWeight b m := by omega
  by_cases h1 : occCount b m=1
  · have hv1 : r-Nat.log 2 (1+occWeight b m) ≤ padicValInt 2 (occCoeff b m (b+1)) := by simpa only [h1] using hv
    have hz1 : padicValNat 2 (occCount b m-1).factorial=0 := by rw [h1]; simp
    have hz2 : padicValNat 2 (b.choose (occCount b m-1))=0 := by rw [h1]; simp
    rw [hz1,hz2]
    have hl := log_single_half_bound (occWeight b m) hKpos
    have hlog : Nat.log 2 (1+occWeight b m)=Nat.log 2 (occWeight b m+1) := by rw [add_comm]
    rw [hlog] at hv1
    have hD := occ_deficits_pos b m hm
    omega
  · have hdef : 0<deficit (occCount b m-1) := deficit_pos (by omega)
    unfold deficit at hdef
    by_cases hts : occCount b m≤2^r
    · have hEz := hsmall (occCount b m-1) (by omega)
      rw [hEz]
      have hlog := Nat.log_mono_right (b := 2) (show occCount b m+occWeight b m≤2*occWeight b m by omega)
      have hlog2 := log_half_bound (occWeight b m) hKpos
      omega
    · have hp := power_split r (by omega)
      omega

end OMA.A397445LargeTwoPart

/-! RESEARCH ATTEMPT (local): nonvanishing for dimensions with sufficiently large two-part. -/
namespace OMA.A397445LargeTwoPart
open Finset Equiv
open OMA.S_oeis_a397445

theorem weight_valuation_general (b : ℕ) (k : Fin (b+1)) :
    padicValRat 2 (weight (b+1) k) = (k.val : ℤ)-padicValNat 2 (b.choose k.val) := by
  unfold weight
  have hk : k.val≤b := by omega
  rw [show b+1-1=b by omega]
  rw [padicValRat.div (p := 2) (pow_ne_zero _ (by norm_num)) (by exact_mod_cast Nat.choose_ne_zero hk),
      padicValRat.pow, padicValRat.of_nat]
  have hval : padicValRat 2 (-2 : ℚ)=1 := by
    rw [show (-2 : ℚ)=-(2 : ℚ) by rfl, padicValRat.neg]
    exact padicValRat.self (p := 2) (by decide : 1<2)
  simp [hval]

theorem weightOcc_valuation_general (b : ℕ) (m : Fin (b+1) → ℕ) :
    padicValRat 2 (weightOcc (weight (b+1)) m) = (occWeight b (posOcc b m) : ℤ)-denLoss b (posOcc b m) := by
  unfold weightOcc
  rw [valRat_prod]
  · simp_rw [padicValRat.pow, weight_valuation_general b]
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.cast_zero, Nat.choose_zero_right, padicValNat_one_right, zero_sub, neg_zero, mul_zero, zero_add, Fin.val_succ]
    unfold occWeight denLoss posOcc
    push_cast
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    ring
  · intro k _
    exact pow_ne_zero _ (weight_ne_zero _ k)

theorem term_high_general (b r B : ℕ) (hr : 3≤r) (hrn : padicValNat 2 (b+1)=r)
    (ht : B+r≤2^(r-1)+1)
    (hbound : ∀ k≤b, padicValNat 2 (b.choose k)≤B)
    (hsmall : ∀ k<2^r, padicValNat 2 (b.choose k)=0)
    (m : Fin (b+1) → ℕ) (hm : m ∈ realizedOcc (Fin (b+1)) (Fin (b+1)))
    (hpos : posOcc b m ≠ fun _=>0) :
    groupedTerm b m=0 ∨ (padicValNat 2 (b+1).factorial : ℤ)<padicValRat 2 (groupedTerm b m) := by
  let C := occCoeff b (posOcc b m) (b+1)
  have hC : weightedCoeff (binomMat (b+1)) m=(C : ℚ) := weightedCoeff_exact b m hm
  by_cases hz : C=0
  · left
    simp [groupedTerm,hC,hz]
  right
  have hCq : (C : ℚ)≠0 := by exact_mod_cast hz
  have hmul : (multiplicityFactor m : ℚ)≠0 := by exact_mod_cast multiplicity_factor_ne m
  have hw := weightOcc_ne_zero b m
  unfold groupedTerm
  rw [hC, padicValRat.mul (p := 2) (mul_ne_zero hw hmul) (pow_ne_zero _ hCq),
    padicValRat.mul (p := 2) hw hmul, padicValRat.pow, padicValRat.of_int,
    weightOcc_valuation_general b, mulFactor_valuation]
  rw [Fin.sum_univ_succ]
  have hcount := realized_count b m hm
  have htp := occCount_pos b (posOcc b m) hpos
  have hle : occCount b (posOcc b m)≤b+1 := by omega
  have hin := occupancy_valuation_general b r B (posOcc b m) hr hrn ht hbound hsmall hpos hz hle
  have hsplit := factorial_split_general (b+1) r _ (by omega) hrn htp hle
  have hz0 : b+1-occCount b (posOcc b m)=m 0 := by omega
  rw [hz0, show b+1-1=b by omega] at hsplit
  change r + padicValNat 2 (occCount b (posOcc b m)-1).factorial + padicValNat 2 (b.choose (occCount b (posOcc b m)-1)) +
      denLoss b (posOcc b m) + 1 ≤ 2*padicValInt 2 C+occWeight b (posOcc b m) + ∑ k : Fin b, padicValNat 2 (m k.succ).factorial at hin
  have hn : padicValNat 2 (b+1).factorial + denLoss b (posOcc b m) < occWeight b (posOcc b m)+
      (padicValNat 2 (m 0).factorial+∑ k : Fin b, padicValNat 2 (m k.succ).factorial)+2*padicValInt 2 C := by omega
  have hi : (padicValNat 2 (b+1).factorial : ℤ)+(denLoss b (posOcc b m) : ℤ)<(occWeight b (posOcc b m) : ℤ)+
      ((padicValNat 2 (m 0).factorial : ℤ)+∑ k : Fin b, (padicValNat 2 (m k.succ).factorial : ℤ))+2*padicValInt 2 C := by exact_mod_cast hn
  omega

theorem gram_nonzero_general (b r B : ℕ) (hr : 3≤r) (hrn : padicValNat 2 (b+1)=r)
    (ht : B+r≤2^(r-1)+1)
    (hbound : ∀ k≤b, padicValNat 2 (b.choose k)≤B)
    (hsmall : ∀ k<2^r, padicValNat 2 (b.choose k)=0) :
    (gramWeighted (binomMat (b+1)) (weight (b+1))).permanent≠0 := by
  classical
  have h := permanent_grouped (binomMat (b+1)) (weight (b+1))
  change _=∑ m ∈ realizedOcc (Fin (b+1)) (Fin (b+1)), groupedTerm b m at h
  rw [← Finset.sum_erase_add _ _ (zeroOcc_mem b), term_zeroOcc] at h
  let s := (realizedOcc (Fin (b+1)) (Fin (b+1))).erase (zeroOcc b)
  let rest := ∑ m ∈ s, groupedTerm b m
  have hs : rest=0 ∨ (padicValNat 2 (b+1).factorial : ℤ)<padicValRat 2 rest := by
    apply highVal_sum
    intro m hm
    have hmem := Finset.mem_erase.mp hm
    exact term_high_general b r B hr hrn ht hbound hsmall m hmem.2 (posOcc_ne_zero b m hmem.2 hmem.1)
  intro hzero
  rw [hzero] at h
  change 0=rest+((b+1).factorial : ℚ) at h
  have hrneg : rest=-((b+1).factorial : ℚ) := by linarith
  rcases hs with hz|hv
  · rw [hz] at h
    have hp : (0 : ℚ)<(b+1).factorial := by positivity
    linarith
  · rw [hrneg,padicValRat.neg,padicValRat.of_nat] at hv
    omega

theorem krawtchouk_nonvanishing_general (b r B : ℕ) (hr : 3≤r) (hrn : padicValNat 2 (b+1)=r)
    (ht : B+r≤2^(r-1)+1)
    (hbound : ∀ k≤b, padicValNat 2 (b.choose k)≤B)
    (hsmall : ∀ k<2^r, padicValNat 2 (b.choose k)=0) :
    (krawtchouk (b+1)).permanent≠0 := by
  have hgram := gram_nonzero_general b r B hr hrn ht hbound hsmall
  have h := krawtchouk_square_identity (b+1)
  rw [← permanent_square_sum (binomMat (b+1)) (weight (b+1))] at h
  intro hzero
  rw [hzero,Int.cast_zero,mul_zero] at h
  have hrow : (∏ i : Fin (b+1), ((b+1-1).choose i.val : ℚ))≠0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    exact_mod_cast Nat.choose_ne_zero (by omega : i.val≤b+1-1)
  have hp : ((Fintype.card (Perm (Fin (b+1)))) : ℚ)≠0 := by positivity
  exact (mul_ne_zero hrow (mul_ne_zero hp hgram)) h.symm

theorem krawtchouk_nonvanishing_large_two_part (m r : ℕ) (hm : 0 < m) (hodd : Odd m)
    (hr : 3≤r) (ht : Nat.log 2 (m-1)+r≤2^(r-1)+1) :
    (krawtchouk (m*2^r)).permanent≠0 := by
  let b := m*2^r-1
  have hn : 0 < m*2^r := by positivity
  have hb : b+1=m*2^r := by dsimp [b]; omega
  rw [← hb]
  have hrn : padicValNat 2 (b+1)=r := by
    rw [hb,padicValNat.mul hm.ne' (pow_ne_zero _ (by decide : (2 : ℕ)≠0)),padicValNat.prime_pow]
    have hval : padicValNat 2 m=0 := by
      apply padicValNat.eq_zero_of_not_dvd
      rw [Nat.dvd_iff_mod_eq_zero, Nat.odd_iff.mp hodd]
      decide
    omega
  have hbound : ∀ k ≤ b, padicValNat 2 (b.choose k) ≤ Nat.log 2 (m-1) := by
    intro k hk
    change k ≤ m*2^r-1 at hk
    have hklt : k < m*2^r := by omega
    change padicValNat 2 ((m*2^r-1).choose k) ≤ _
    rw [choose_two_part_eq m r k hm hklt]
    apply choose_val_le_log
    have hdiv : k/2^r < m := (Nat.div_lt_iff_lt_mul (by positivity : 0<2^r)).2 (by simpa [mul_comm] using hklt)
    omega
  have hsmall : ∀ k < 2^r, padicValNat 2 (b.choose k)=0 := by
    intro k hk
    have hle : 2^r ≤ m*2^r := by simpa using Nat.mul_le_mul_right (2^r) (by omega : 1≤ m)
    have hklt : k < m*2^r := by omega
    change padicValNat 2 ((m*2^r-1).choose k)=0
    rw [choose_two_part_eq m r k hm hklt, Nat.div_eq_of_lt hk]
    simp
  exact krawtchouk_nonvanishing_general b r (Nat.log 2 (m-1)) hr hrn ht hbound hsmall

end OMA.A397445LargeTwoPart

theorem OMA.solution : OMA.R_oeis_a397445_R1_H1_R2.H1 := by
  exact OMA.A397445LargeTwoPart.krawtchouk_nonvanishing_large_two_part
