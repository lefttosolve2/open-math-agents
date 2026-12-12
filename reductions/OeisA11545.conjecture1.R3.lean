import FormalConjectures.OEIS.«11545»

/-!
# A dyadic discrepancy criterion for square prefixes of pi

Count the decimal zeros in two nested prefixes of a square root. A square
would make the combined frequency at least one third on a dyadic scale.
This only needs a frequency estimate at powers of two, with no information
on the ordering of the digits.
Credit: @billylubanski
-/

namespace OMA.R_OeisA11545_conjecture1_R3
open Real Finset

def H1 : Prop :=
  ∀ t : ℕ, 2 ≤ t →
    let C := fun m : ℕ => ((Ioc 0 m).filter fun j => ⌊√π * 10^j⌋₊ % 10 = 0).card
    C (2^t) + C (2 * 2^t) < 2^t

def H2 : Prop :=
  ∀ t : ℕ, 2 ≤ t →
    let C := fun m : ℕ => ((Ioc 0 m).filter fun j => ⌊√(π * 10) * 10^j⌋₊ % 10 = 0).card
    C (2^t) + C (2 * 2^t) < 2^t

lemma zero_digit {x : ℝ} (hx : 1 ≤ x) {k j : ℕ}
    (hs : IsSquare ⌊(x * 10^k)^2⌋₊) (hkj : k < j) (hjk : j ≤ 2*k) :
    ⌊x * 10^j⌋₊ % 10 = 0 := by
  obtain ⟨y, hy⟩ := hs
  have h := (Nat.floor_eq_iff (sq_nonneg (x * 10^k))).mp hy
  push_cast at h
  have hb : (0 : ℝ) < 10^k := by positivity
  have hy0 : (0 : ℝ) ≤ y := by positivity
  have hxk : (10 : ℝ)^k ≤ x * 10^k := le_mul_of_one_le_left hb.le hx
  have hlow : (y : ℝ) ≤ x * 10^k := by
    nlinarith [h.1]
  have herr : (x * 10^k - y) * 10^k < 1 := by
    nlinarith [h.2, mul_nonneg (sub_nonneg.mpr hlow)
      (show 0 ≤ x * 10^k + (y : ℝ) - 10^k by linarith)]
  have hp : (10 : ℝ)^(j-k) ≤ 10^k :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have hscale : x * 10^j = (x * 10^k) * 10^(j-k) := by
    rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hkj.le]
  have hf : ⌊x * 10^j⌋₊ = y * 10^(j-k) := by
    rw [hscale]
    apply (Nat.floor_eq_iff (by positivity)).mpr
    push_cast
    refine ⟨mul_le_mul_of_nonneg_right hlow (by positivity), ?_⟩
    linarith [mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr hlow)]
  rw [hf]
  exact Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right (dvd_pow_self 10 (by omega)) y)

lemma exclude {x : ℝ} (hx : 1 ≤ x) (k : ℕ) (hk : 2 ≤ k)
    (hc : ∀ t : ℕ, 2 ≤ t →
      let C := fun m : ℕ => ((Ioc 0 m).filter fun j => ⌊x * 10^j⌋₊ % 10 = 0).card
      C (2^t) + C (2 * 2^t) < 2^t) :
    ¬ IsSquare ⌊(x * 10^k)^2⌋₊ := by
  intro hs
  let t := Nat.log 2 (2*k)
  let m := 2^t
  have ht : 2 ≤ t := Nat.le_log_of_pow_le (by decide) (by norm_num; omega)
  have hm : m ≤ 2*k := Nat.pow_log_le_self 2 (by omega)
  have hkm : k < m := by
    have h := Nat.lt_pow_succ_log_self (show 1 < 2 by decide) (2*k)
    rw [pow_succ] at h
    change 2*k < m*2 at h
    omega
  let C := fun n : ℕ => ((Ioc 0 n).filter fun j => ⌊x * 10^j⌋₊ % 10 = 0).card
  have count (u v : ℕ) (hu : u ≤ 2*k) (hv : u ≤ v) : u-k ≤ C v := by
    rw [← Nat.card_Ioc]
    apply card_le_card
    intro j hj
    obtain ⟨hj₁, hj₂⟩ := mem_Ioc.mp hj
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, hj₂.trans hv⟩,
      zero_digit hx hs hj₁ (hj₂.trans hu)⟩
  have hsmall : C m + C (2*m) < m := hc t ht
  have h₁ := count m m hm le_rfl
  have h₂ := count (2*k) (2*m) le_rfl (by omega)
  omega

lemma between {n : ℕ} (a : ℕ) (hl : a*a < n) (hr : n < (a+1)*(a+1)) :
    ¬ IsSquare n := by
  rintro ⟨y, rfl⟩
  rcases le_or_gt y a with h | h
  · exact hl.not_ge (Nat.mul_le_mul h h)
  · exact hr.not_ge (Nat.mul_le_mul (Nat.succ_le_of_lt h) (Nat.succ_le_of_lt h))

theorem main : H1 → H2 → type_of% @OeisA11545.conjecture1 := by
  intro h₁ h₂ n
  by_cases hn : n < 4
  · interval_cases n
    · rw [OeisA11545.a_0]
      exact between 1 (by decide) (by decide)
    · rw [OeisA11545.a_1]
      exact between 5 (by decide) (by decide)
    · rw [OeisA11545.a_2]
      exact between 17 (by decide) (by decide)
    · rw [OeisA11545.a_3]
      exact between 56 (by decide) (by decide)
  unfold OeisA11545.a
  rw [Int.floor_toNat]
  change ¬ IsSquare ⌊π * 10^n⌋₊
  let k := n / 2
  have hk : 2 ≤ k := by unfold k; omega
  rcases show n = k+k ∨ n = k+k+1 by unfold k; omega with he | ho
  · have heq : π * 10^n = (√π * 10^k)^2 := by
      rw [he, pow_add, mul_pow, Real.sq_sqrt pi_pos.le, sq]
    rw [heq]
    exact exclude (Real.one_le_sqrt.mpr (by linarith [pi_gt_three])) k hk h₁
  · have heq : π * 10^n = (√(π * 10) * 10^k)^2 := by
      rw [ho, pow_succ, pow_add, mul_pow, Real.sq_sqrt (by positivity)]
      ring
    rw [heq]
    exact exclude (Real.one_le_sqrt.mpr (by linarith [pi_gt_three])) k hk h₂

end OMA.R_OeisA11545_conjecture1_R3
