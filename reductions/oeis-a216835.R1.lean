import OMAStatements.S_oeis_a216835
import Mathlib

-- Reduction oeis-a216835.R1 of the Fibonacci–Goldbach ratio conjecture.
-- Credit: @para1lel

namespace OMA.R_oeis_a216835_R1

open Filter Topology
open OMA.S_oeis_a216835 (IsLargestGoldbachSummand)

/-- Doubled primes have a Goldbach partition with unequal summands. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 7 ≤ p →
    ∃ q : ℕ, p < q ∧ q < 2 * p ∧ q.Prime ∧ (2 * p - q).Prime

/-- Large even integers have a Goldbach partition with a relatively small summand. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ s : ℕ in atTop, Even s →
    ∃ q : ℕ, q < s ∧ q.Prime ∧ (s - q).Prime ∧ (q : ℝ) ≤ ε * s

theorem nonempty_partition_max {s : ℕ}
    (h : ∃ p : ℕ, p < s ∧ p.Prime ∧ (s - p).Prime) :
    IsLargestGoldbachSummand s (sSup {q : ℕ | q < s ∧ q.Prime ∧ (s - q).Prime}) := by
  let S := {q : ℕ | q < s ∧ q.Prime ∧ (s - q).Prime}
  have hfin : S.Finite := (Set.finite_lt_nat s).subset fun _ hq => hq.1
  have hne : S.Nonempty := h
  exact ⟨hne.csSup_mem hfin, fun _ hq => le_csSup hfin.bddAbove hq⟩

private theorem vanishing_error_contraction (e d : ℕ → ℝ) {ρ M : ℝ}
    (hρ : 0 ≤ ρ) (hρ' : ρ < 1) (he : ∀ n, 0 ≤ e n) (hM : ∀ n, e n ≤ M)
    (hd : Tendsto d atTop (𝓝 0)) (hstep : ∀ n, e (n + 1) ≤ ρ * e n + |d n|) :
    Tendsto e atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hη : 0 < (1 - ρ) * (ε / 2) := mul_pos (sub_pos.mpr hρ') (by positivity)
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp hd) _ hη)
  have hN' (n : ℕ) (hn : N ≤ n) : |d n| ≤ (1 - ρ) * (ε / 2) := by
    simpa [Real.dist_eq] using (hN n hn).le
  have hp : Tendsto (fun k : ℕ => ρ ^ k * M) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ hρ').mul_const M
  obtain ⟨K, hK⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp hp) (ε / 2) (by positivity))
  have hpow : ρ ^ K * M < ε / 2 := by
    have hk := hK K le_rfl
    rw [Real.dist_eq, sub_zero, abs_lt] at hk
    exact hk.2
  have hiter (j : ℕ) (hj : N ≤ j) (k : ℕ) : e (j + k) ≤ ρ ^ k * M + ε / 2 := by
    induction k with
    | zero => simpa using (hM j).trans (le_add_of_nonneg_right (by positivity : 0 ≤ ε / 2))
    | succ k ih =>
      calc
        e (j + k + 1) ≤ ρ * e (j + k) + |d (j + k)| := hstep _
        _ ≤ ρ * (ρ ^ k * M + ε / 2) + (1 - ρ) * (ε / 2) :=
          add_le_add (mul_le_mul_of_nonneg_left ih hρ) (hN' _ (by omega))
        _ = ρ ^ (k + 1) * M + ε / 2 := by rw [pow_succ]; ring
  filter_upwards [eventually_ge_atTop (N + K)] with n hn
  have h := hiter (n - K) (by omega) K
  rw [Nat.sub_add_cancel (by omega : K ≤ n)] at h
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (he n)]
  linarith

private theorem converges_to_golden_ratio (r d : ℕ → ℝ)
    (hr : ∀ n, 1 ≤ r n ∧ r n ≤ 2) (hd : Tendsto d atTop (𝓝 0))
    (hrec : ∀ n, r (n + 1) = 1 + 1 / r n - d n) :
    Tendsto r atTop (𝓝 ((1 + Real.sqrt 5) / 2)) := by
  let φ := (1 + Real.sqrt 5) / 2
  have hsq : (Real.sqrt 5)^2 = 5 := Real.sq_sqrt (by norm_num)
  have hsqrt : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg _
  have hφ : 1 < φ := by dsimp [φ]; nlinarith
  have hφ₀ : 0 < φ := by linarith
  have hφsq : φ ^ 2 = φ + 1 := by dsimp [φ]; nlinarith
  have hfix : 1 + 1 / φ = φ := by field_simp; nlinarith
  have hρ : 0 ≤ φ⁻¹ := by positivity
  have hρ' : φ⁻¹ < 1 := by
    rw [← one_div]
    exact (div_lt_iff₀ hφ₀).mpr (by simpa using hφ)
  let e (n : ℕ) := |r n - φ|
  have hstep (n : ℕ) : e (n + 1) ≤ φ⁻¹ * e n + |d n| := by
    have hr₀ : 0 < r n := by linarith [(hr n).1]
    have hfrac : 1 + 1 / r n - φ = (φ - r n) / (r n * φ) := by
      calc
        _ = 1 / r n - 1 / φ := by linarith only [hfix]
        _ = _ := by field_simp
    have hmul : φ ≤ r n * φ := by
      simpa using mul_le_mul_of_nonneg_right (hr n).1 hφ₀.le
    have hcon : |1 + 1 / r n - φ| ≤ φ⁻¹ * e n := by
      rw [hfrac, abs_div, abs_of_pos (mul_pos hr₀ hφ₀), abs_sub_comm φ (r n)]
      change e n / (r n * φ) ≤ _
      rw [mul_comm φ⁻¹, ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_left (abs_nonneg _) hφ₀ hmul
    calc
      e (n + 1) = |(1 + 1 / r n - φ) - d n| := by dsimp [e]; rw [hrec]; congr 1; ring
      _ ≤ |1 + 1 / r n - φ| + |d n| := abs_sub _ _
      _ ≤ _ := add_le_add_left hcon _
  have hM (n : ℕ) : e n ≤ 2 + φ := by
    have hr₀ : 0 ≤ r n := by linarith [(hr n).1]
    exact (abs_sub (r n) φ).trans (by rw [abs_of_nonneg hr₀, abs_of_pos hφ₀]; linarith [(hr n).2])
  have h := vanishing_error_contraction e d hρ hρ' (fun _ => abs_nonneg _) hM hd hstep
  simpa only [Metric.tendsto_nhds, Real.dist_eq, sub_zero, e, abs_abs] using h

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a216835.main := by
  intro hsplit hsmall
  let st (n : ℕ) : ℕ × ℕ := Nat.rec (5, 7) (fun _ p =>
    (p.2, sSup {q : ℕ | q < p.1 + p.2 ∧ q.Prime ∧ (p.1 + p.2 - q).Prime})) n
  let a (n : ℕ) := (st n).1
  have h0 : a 0 = 5 := rfl
  have h1 : a 1 = 7 := rfl
  have hselect (n : ℕ) (hpn : (a n).Prime) (hps : (a (n + 1)).Prime) :
      IsLargestGoldbachSummand (a n + a (n + 1)) (a (n + 2)) := by
    change IsLargestGoldbachSummand (a n + a (n + 1))
      (sSup {q : ℕ | q < a n + a (n + 1) ∧ q.Prime ∧ (a n + a (n + 1) - q).Prime})
    apply nonempty_partition_max
    refine ⟨a (n + 1), by have := hpn.pos; omega, hps, ?_⟩
    simpa using hpn
  have hpairs (n : ℕ) : (a n).Prime ∧ (a (n + 1)).Prime ∧ a n ≤ a (n + 1) := by
    induction n with
    | zero => rw [h0, show 0 + 1 = 1 by rfl, h1]; decide
    | succ n ih =>
      obtain ⟨hp, hq, _⟩ := ih
      have hm := hselect n hp hq
      have hqmem : a (n + 1) ∈ {q : ℕ | q < a n + a (n + 1) ∧ q.Prime ∧
          (a n + a (n + 1) - q).Prime} := ⟨by have := hp.pos; omega, hq, by simpa using hp⟩
      exact ⟨hq, hm.1.2.1, hm.2 hqmem⟩
  have hstep (n : ℕ) := hselect n (hpairs n).1 (hpairs n).2.1
  have hmono : Monotone a := monotone_nat_of_le_succ fun n => (hpairs n).2.2
  have hodd (n : ℕ) : Odd (a n) := (hpairs n).1.odd_iff.mpr (by have := hmono (Nat.zero_le n); omega)
  have hstrict (n : ℕ) : a n < a (n + 2) := by
    rcases lt_or_eq_of_le ((hpairs n).2.2) with hlt | heq
    · exact hlt.trans_le ((hpairs (n + 1)).2.2)
    · have hn : 1 ≤ n := by
        by_contra! hn
        have hn' : n = 0 := by omega
        subst n
        rw [h0, show 0 + 1 = 1 by rfl, h1] at heq
        omega
      obtain ⟨q, hq, hqs, hp, hcomp⟩ := hsplit (a n) (hpairs n).1 (by have := hmono hn; omega)
      have hs : a n + a (n + 1) = 2 * a n := by omega
      exact hq.trans_le ((hstep n).2 (by simpa only [Set.mem_ofPred_eq, hs] using
        (show q < 2 * a n ∧ q.Prime ∧ (2 * a n - q).Prime from ⟨hqs, hp, hcomp⟩)))
  have hlarge (k : ℕ) : k ≤ a (2 * k) := by
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have hk := hstrict (2 * k)
      rw [show 2 * (k + 1) = 2 * k + 2 by omega]
      omega
  have ha : Tendsto a atTop atTop := tendsto_atTop_atTop_of_monotone hmono fun k => ⟨2 * k, hlarge k⟩
  have hsumtop : Tendsto (fun n => a n + a (n + 1)) atTop atTop :=
    tendsto_atTop_mono (fun _ => Nat.le_add_right _ _) ha
  have hpos (n : ℕ) : 0 < (a n : ℝ) := by exact_mod_cast (hpairs n).1.pos
  let r (n : ℕ) := (a (n + 1) : ℝ) / a n
  let d (n : ℕ) := ((a n : ℝ) + a (n + 1) - a (n + 2)) / a (n + 1)
  have hgap (n : ℕ) : a (n + 2) < a n + a (n + 1) := (hstep n).1.1
  have hr (n : ℕ) : 1 ≤ r n ∧ r n ≤ 2 := by
    dsimp [r]
    constructor
    · exact (one_le_div (hpos n)).mpr (by exact_mod_cast (hpairs n).2.2)
    · apply (div_le_iff₀ (hpos n)).mpr
      cases n with
      | zero => norm_num [h0, h1]
      | succ n =>
        have hlt : a (n + 2) ≤ 2 * a (n + 1) := by
          have := hgap n
          have := (hpairs n).2.2
          omega
        exact_mod_cast hlt
  have hd : Tendsto d atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hsumtop.eventually (hsmall (ε / 3) (by positivity))] with n hn
    obtain ⟨q, hq, hqp, hcomp, hqsmall⟩ := hn ((hodd n).add_odd (hodd (n + 1)))
    have hmem : (a n + a (n + 1) - q) ∈ {j : ℕ | j < a n + a (n + 1) ∧
        j.Prime ∧ (a n + a (n + 1) - j).Prime} := by
      refine ⟨by have := hqp.pos; omega, hcomp, ?_⟩
      simpa [show a n + a (n + 1) - (a n + a (n + 1) - q) = q by omega] using hqp
    have hmax := (hstep n).2 hmem
    have hbound : a n + a (n + 1) ≤ a (n + 2) + q := by omega
    have hbound' : (a n : ℝ) + a (n + 1) ≤ (a (n + 2) : ℝ) + q := by exact_mod_cast hbound
    have hgap' : (a (n + 2) : ℝ) ≤ (a n : ℝ) + a (n + 1) := by exact_mod_cast (hgap n).le
    have hmono' : (a n : ℝ) ≤ a (n + 1) := by exact_mod_cast (hpairs n).2.2
    push_cast at hqsmall
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by dsimp [d]; positivity)]
    apply (div_lt_iff₀ (hpos (n + 1))).mpr
    nlinarith [mul_le_mul_of_nonneg_left hmono' (show 0 ≤ ε / 3 by positivity),
      mul_pos hε (hpos (n + 1))]
  have hrec (n : ℕ) : r (n + 1) = 1 + 1 / r n - d n := by
    dsimp [r, d]
    field_simp [(hpos n).ne', (hpos (n + 1)).ne']
    ring
  exact ⟨a, h0, h1, hstep, converges_to_golden_ratio r d hr hd hrec⟩

end OMA.R_oeis_a216835_R1
