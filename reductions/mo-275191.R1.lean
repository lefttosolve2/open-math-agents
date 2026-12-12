import OMAStatements.S_mo_275191

-- Reduction mo-275191.R1 of Number of prime factors in a very short interval
-- Credit: @para1lel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_275191_R1

open Filter
open scoped BigOperators

private theorem large_prime_count {x : ℝ} {n r : ℕ} (hl : 1 < Real.log x)
    (hn : 0 < n) (hnx : (n : ℝ) ≤ x ^ 2) (hr : 0 < r) :
    ((n.primeFactors.filter fun (p : ℕ) => Real.log x ^ r < (p : ℝ)).card : ℝ) ≤
      (2 / (r : ℝ)) * (Real.log x / Real.log (Real.log x)) := by
  let s := n.primeFactors.filter fun (p : ℕ) => Real.log x ^ r < (p : ℝ)
  have hlog_pos : 0 < Real.log (Real.log x) := Real.log_pos hl
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast hr
  have hbase : 0 < Real.log x ^ r := pow_pos (by linarith) _
  have hprod : (Real.log x ^ r) ^ s.card ≤ (n : ℝ) := by
    calc
      (Real.log x ^ r) ^ s.card = ∏ _p ∈ s, Real.log x ^ r := by simp
      _ ≤ ∏ p ∈ s, ((p : ℕ) : ℝ) := by
        apply Finset.prod_le_prod (fun _ _ => hbase.le)
        exact fun p hp => (Finset.mem_filter.mp hp).2.le
      _ ≤ (n : ℝ) := by
        have hdiv : (∏ p ∈ s, (p : ℕ)) ∣ n :=
          (Finset.prod_dvd_prod_of_subset s n.primeFactors id (Finset.filter_subset _ _)).trans
            (Nat.prod_primeFactors_dvd n)
        rw [← Nat.cast_prod]
        exact_mod_cast Nat.le_of_dvd hn hdiv
  have hbound := (Real.log_le_log (pow_pos hbase _) (hprod.trans hnx))
  rw [Real.log_pow, Real.log_pow, Real.log_pow] at hbound
  change (s.card : ℝ) ≤ _
  rw [div_mul_div_comm]
  apply (le_div_iff₀ (mul_pos hr_pos hlog_pos)).2
  simpa [mul_assoc] using hbound

private theorem count_partition (s : Finset ℕ) {a b : ℝ} (hab : a ≤ b) :
    s.card = (s.filter fun (p : ℕ) => (p : ℝ) ≤ a).card +
      (s.filter fun (p : ℕ) => a < (p : ℝ) ∧ (p : ℝ) ≤ b).card +
      (s.filter fun (p : ℕ) => b < (p : ℝ)).card := by
  have hfirst := Finset.card_filter_add_card_filter_not (s := s) (fun (p : ℕ) => (p : ℝ) ≤ a)
  have hrest := Finset.card_filter_add_card_filter_not
    (s := s.filter fun (p : ℕ) => a < (p : ℝ)) (fun (p : ℕ) => (p : ℝ) ≤ b)
  have hlarge : ((s.filter fun (p : ℕ) => a < (p : ℝ)).filter fun (p : ℕ) => ¬ (p : ℝ) ≤ b) =
      s.filter fun (p : ℕ) => b < (p : ℝ) := by
    ext p
    simp only [Finset.mem_filter, not_le]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hab.trans_lt h.2⟩, h.2⟩⟩
  rw [hlarge, Finset.filter_filter] at hrest
  simp only [not_le] at hfirst
  omega

/-- A strict majority in each sufficiently late window has few prime factors between
`(log x)^2` and `(log x)^r`, for every fixed upper exponent `r`. -/
def H1 : Prop :=
  ∃ k : ℕ, 3 ≤ k ∧ ∀ r : ℕ, 2 ≤ r → ∀ δ : ℝ, 0 < δ → ∀ᶠ x : ℝ in atTop,
    let w := Finset.Icc ⌈x⌉₊ ⌊min (x + Real.log x ^ k) (x ^ 2)⌋₊
    w.card < 2 * (w.filter fun n =>
      ((n.primeFactors.filter fun (p : ℕ) => Real.log x ^ 2 < (p : ℝ) ∧
        (p : ℝ) ≤ Real.log x ^ r).card : ℝ) ≤ δ * (Real.log x / Real.log (Real.log x))).card

/-- At least half the integers in a window have few prime factors up to `(log x)^2`.
This part can be treated by counting multiples of each small prime. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ δ : ℝ, 0 < δ → ∀ᶠ x : ℝ in atTop,
    let w := Finset.Icc ⌈x⌉₊ ⌊min (x + Real.log x ^ k) (x ^ 2)⌋₊
    w.card ≤ 2 * (w.filter fun n =>
      ((n.primeFactors.filter fun (p : ℕ) => (p : ℝ) ≤ Real.log x ^ 2).card : ℝ) ≤
        δ * (Real.log x / Real.log (Real.log x))).card

theorem main : H1 → H2 → type_of% @OMA.S_mo_275191.main := by
  rintro ⟨k, hk, hmedium⟩ hsmall
  refine ⟨k, hk, fun ε hε => ?_⟩
  obtain ⟨r₀, hr₀⟩ := exists_nat_gt (6 / ε)
  let r := max 2 r₀
  have hr : 2 ≤ r := le_max_left _ _
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hrε : 6 / ε < (r : ℝ) := hr₀.trans_le (by exact_mod_cast le_max_right 2 r₀)
  have hcoef : 2 / (r : ℝ) ≤ ε / 3 := by
    have hm := (div_lt_iff₀ hε).1 hrε
    apply (div_le_iff₀ hr_pos).2
    nlinarith
  have hδ : 0 < ε / 3 := by positivity
  filter_upwards [hmedium r hr (ε / 3) hδ, hsmall k hk (ε / 3) hδ,
    Real.tendsto_log_atTop.eventually_gt_atTop 1, eventually_ge_atTop (1 : ℝ)]
    with x hM hS hxlog hx
  let w := Finset.Icc ⌈x⌉₊ ⌊min (x + Real.log x ^ k) (x ^ 2)⌋₊
  let S := w.filter fun n =>
    ((n.primeFactors.filter fun (p : ℕ) => (p : ℝ) ≤ Real.log x ^ 2).card : ℝ) ≤
      (ε / 3) * (Real.log x / Real.log (Real.log x))
  let M := w.filter fun n =>
    ((n.primeFactors.filter fun (p : ℕ) => Real.log x ^ 2 < (p : ℝ) ∧
      (p : ℝ) ≤ Real.log x ^ r).card : ℝ) ≤ (ε / 3) * (Real.log x / Real.log (Real.log x))
  change w.card < 2 * M.card at hM
  change w.card ≤ 2 * S.card at hS
  have hU : (S ∪ M).card ≤ w.card :=
    Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  have hcard := Finset.card_union_add_card_inter S M
  have hinter : (S ∩ M).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨n, hn⟩ := hinter
  obtain ⟨hs, hm⟩ := Finset.mem_inter.mp hn
  obtain ⟨hw, hsmall_count⟩ := Finset.mem_filter.mp hs
  have hmedium_count := (Finset.mem_filter.mp hm).2
  obtain ⟨hn₁, hn₂⟩ := Finset.mem_Icc.mp hw
  have hxn : x ≤ (n : ℝ) := (Nat.le_ceil x).trans (by exact_mod_cast hn₁)
  have hxpos : 0 < x := by linarith
  have hnpos : 0 < n := by exact_mod_cast hxpos.trans_le hxn
  have hnx : (n : ℝ) ≤ min (x + Real.log x ^ k) (x ^ 2) :=
    (show (n : ℝ) ≤ (⌊min (x + Real.log x ^ k) (x ^ 2)⌋₊ : ℕ) by exact_mod_cast hn₂).trans
      (Nat.floor_le (le_min (by positivity) (sq_nonneg x)))
  have hl : (0 : ℝ) ≤ Real.log x / Real.log (Real.log x) :=
    div_nonneg (by linarith) (Real.log_pos hxlog).le
  have hlarge := (large_prime_count hxlog hnpos (hnx.trans (min_le_right _ _))
    (show 0 < r by omega)).trans (mul_le_mul_of_nonneg_right hcoef hl)
  have hcut : Real.log x ^ 2 ≤ Real.log x ^ r := pow_le_pow_right₀ hxlog.le hr
  have hparts := count_partition n.primeFactors hcut
  have hparts_real : (n.primeFactors.card : ℝ) = _ := congrArg (Nat.cast : ℕ → ℝ) hparts
  push_cast at hparts_real
  refine ⟨n, ⟨hxn, hnx.trans (min_le_left _ _)⟩, ?_⟩
  linarith

end OMA.R_mo_275191_R1
