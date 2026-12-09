import OMAStatements.S_mo_363061
import Mathlib

/-!
# Atomless compactly supported measure with positive-measure polar set

We prove `OMA.S_mo_363061.main` by pushing forward Lebesgue measure on `[0, 1)`
along `φ(t) = ∑' n, (bit n t) * (1/4)^(4^n)` into `ℝ ⊂ ℂ`. Because the weights decay
super-exponentially (`c(N) > ∑_{k > N} c(k)`), `φ` is injective on `[0, 1)`, so
the pushforward measure `μ` is atomless, finite, and supported on `[0, 1]`. Moreover,
agreeing on the first `N` binary digits restricts `s` to a dyadic interval of length
`2^(-N)` around `t` where `‖φ t - φ s‖ ≤ (4/3) * (1/4)^(4^N)`, forcing the
logarithmic potential energy to be infinite at every point of `φ([0, 1))`.
-/

namespace OMA.P_mo_363061

open MeasureTheory Set Filter

private noncomputable def c (n : ℕ) : ℝ :=
  (1 / 4 : ℝ) ^ (4 ^ n)

private lemma c_pos (n : ℕ) : 0 < c n := by
  dsimp [c]
  positivity

private lemma c_le_geom (k N : ℕ) : c (k + N) ≤ c N * (1 / 4 : ℝ) ^ k := by
  have h14 : (0 : ℝ) < 1 / 4 := by norm_num
  have h14_le : (1 / 4 : ℝ) ≤ 1 := by norm_num
  have h4k : k + 1 ≤ 4 ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
        rw [pow_succ]
        omega
  have h4N : 1 ≤ 4 ^ N := Nat.one_le_pow N 4 (by norm_num)
  have hexp : 4 ^ N + k ≤ 4 ^ (k + N) := by
    rw [add_comm k N, pow_add]
    calc
      4 ^ N + k ≤ 4 ^ N + 4 ^ N * k := by nlinarith
      _ = 4 ^ N * (k + 1) := by ring
      _ ≤ 4 ^ N * 4 ^ k := Nat.mul_le_mul_left _ h4k
  calc
    c (k + N) = (1 / 4 : ℝ) ^ (4 ^ (k + N)) := rfl
    _ ≤ (1 / 4 : ℝ) ^ (4 ^ N + k) := pow_le_pow_of_le_one h14.le h14_le hexp
    _ = c N * (1 / 4 : ℝ) ^ k := by rw [pow_add]; rfl

private lemma summable_c : Summable c := by
  have hgeom : Summable (fun k : ℕ => c 0 * (1 / 4 : ℝ) ^ k) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (c 0)
  refine Summable.of_nonneg_of_le (fun n => (c_pos n).le) (fun k => ?_) hgeom
  simpa using c_le_geom k 0

private lemma tsum_c_tail_le (N : ℕ) :
    (∑' k : ℕ, c (k + N)) ≤ (4 / 3 : ℝ) * c N := by
  have hgeom : Summable (fun k : ℕ => c N * (1 / 4 : ℝ) ^ k) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (c N)
  have hsum : Summable (fun k : ℕ => c (k + N)) :=
    (summable_nat_add_iff N).mpr summable_c
  calc
    ∑' k : ℕ, c (k + N)
        ≤ ∑' k : ℕ, c N * (1 / 4 : ℝ) ^ k :=
          Summable.tsum_le_tsum (fun k => c_le_geom k N) hsum hgeom
    _ = c N * ∑' k : ℕ, (1 / 4 : ℝ) ^ k := tsum_mul_left
    _ = c N * (1 - 1 / 4 : ℝ)⁻¹ := by rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    _ = (4 / 3 : ℝ) * c N := by ring

private lemma tsum_c_strict_tail_lt (N : ℕ) :
    (∑' k : ℕ, c (k + (N + 1))) ≤ (1 / 48 : ℝ) * c N := by
  have h1 := tsum_c_tail_le (N + 1)
  have hc1 : c (N + 1) = (c N) ^ 4 := by
    dsimp [c]
    rw [pow_succ, pow_mul]
  have hcN_le : c N ≤ 1 / 4 := by
    dsimp [c]
    have h4 : 1 ≤ 4 ^ N := Nat.one_le_pow N 4 (by norm_num)
    simpa using pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num) h4
  have hcN_pos := c_pos N
  have hpow3 : (c N) ^ 3 ≤ (1 / 4 : ℝ) ^ 3 := by
    nlinarith [sq_nonneg (c N), sq_nonneg (c N - 1 / 4)]
  calc
    ∑' k : ℕ, c (k + (N + 1)) ≤ (4 / 3 : ℝ) * c (N + 1) := h1
    _ = (4 / 3 : ℝ) * ((c N) ^ 3 * c N) := by rw [hc1]; ring
    _ ≤ (4 / 3 : ℝ) * ((1 / 4 : ℝ) ^ 3 * c N) := by gcongr
    _ = (1 / 48 : ℝ) * c N := by ring

private noncomputable def term (n : ℕ) (t : ℝ) : ℝ :=
  if ⌊(2 : ℝ) ^ (n + 1) * t⌋ % 2 = 1 then c n else 0

private lemma measurable_term (n : ℕ) : Measurable (term n) := by
  have hset : MeasurableSet {t : ℝ | ⌊(2 : ℝ) ^ (n + 1) * t⌋ % 2 = 1} :=
    ((measurable_const.mul measurable_id).floor)
      (Set.to_countable {m : ℤ | m % 2 = 1}).measurableSet
  exact Measurable.ite hset measurable_const measurable_const

private lemma abs_term_le (n : ℕ) (t : ℝ) : |term n t| ≤ c n := by
  dsimp [term]
  split_ifs
  · exact le_of_eq (abs_of_pos (c_pos n))
  · simp [(c_pos n).le]

private lemma term_nonneg (n : ℕ) (t : ℝ) : 0 ≤ term n t := by
  dsimp [term]
  split_ifs
  · exact (c_pos n).le
  · exact le_rfl

private lemma summable_c_add (N : ℕ) : Summable (fun k => c (k + N)) :=
  (summable_nat_add_iff (f := c) N).mpr summable_c

private lemma summable_term (t : ℝ) : Summable (fun n => term n t) :=
  Summable.of_nonneg_of_le (term_nonneg · t) (fun n => by
    have := abs_term_le n t
    rwa [abs_of_nonneg (term_nonneg n t)] at this) summable_c

private lemma summable_term_add (N : ℕ) (t : ℝ) : Summable (fun k => term (k + N) t) :=
  (summable_nat_add_iff (f := fun n => term n t) N).mpr (summable_term t)

private noncomputable def phiReal (t : ℝ) : ℝ :=
  ∑' n : ℕ, term n t

private noncomputable def phi (t : ℝ) : ℂ :=
  (phiReal t : ℂ)

private lemma measurable_phiReal : Measurable phiReal := by
  refine measurable_of_tendsto_metrizable
    (f := fun N t => ∑ k ∈ Finset.range N, term k t)
    (fun N => Finset.measurable_sum _ fun n _ => measurable_term n) ?_
  rw [tendsto_pi_nhds]
  intro t
  exact (summable_term t).hasSum.tendsto_sum_nat

private lemma measurable_phi : Measurable phi :=
  Complex.continuous_ofReal.measurable.comp measurable_phiReal

private lemma phiReal_nonneg (t : ℝ) : 0 ≤ phiReal t :=
  tsum_nonneg (fun n => term_nonneg n t)

private lemma phiReal_le_one (t : ℝ) : phiReal t ≤ 1 := by
  have hle : phiReal t ≤ ∑' n : ℕ, c n :=
    Summable.tsum_le_tsum (fun n => by
      have := abs_term_le n t
      rwa [abs_of_nonneg (term_nonneg n t)] at this) (summable_term t) summable_c
  have h0 : (∑' n : ℕ, c n) ≤ (4 / 3 : ℝ) * c 0 := by
    simpa using tsum_c_tail_le 0
  have hc0 : (4 / 3 : ℝ) * c 0 = 1 / 3 := by
    dsimp [c]; norm_num
  linarith

private lemma floor_div_pow_two (x : ℝ) (r : ℕ) :
    ⌊x / (2 : ℝ) ^ r⌋ = ⌊x⌋ / ((2 : ℤ) ^ r) := by
  set d : ℤ := (2 : ℤ) ^ r
  have hd_pos : (0 : ℤ) < d := by positivity
  have hd_real : ((d : ℤ) : ℝ) = (2 : ℝ) ^ r := by
    dsimp [d]
    push_cast
    rfl
  have hd_real_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
  set q : ℤ := ⌊x⌋ / d
  have h1 : d * q ≤ ⌊x⌋ := by
    have h := Int.mul_ediv_add_emod ⌊x⌋ d
    have hrem := Int.emod_nonneg ⌊x⌋ hd_pos.ne'
    linarith
  have h2 : ⌊x⌋ + 1 ≤ d * (q + 1) := by
    have h := Int.mul_ediv_add_emod ⌊x⌋ d
    have hrem := Int.emod_lt_of_pos ⌊x⌋ hd_pos
    linarith
  have hx1 : (q : ℝ) ≤ x / (2 : ℝ) ^ r := by
    rw [← hd_real, le_div_iff₀ hd_real_pos]
    have hxlo : ((⌊x⌋ : ℤ) : ℝ) ≤ x := Int.floor_le x
    have h1r : ((q : ℤ) : ℝ) * ((d : ℤ) : ℝ) ≤ ((⌊x⌋ : ℤ) : ℝ) := by
      exact_mod_cast (by linarith : q * d ≤ ⌊x⌋)
    linarith
  have hx2 : x / (2 : ℝ) ^ r < ((q + 1 : ℤ) : ℝ) := by
    rw [← hd_real, div_lt_iff₀ hd_real_pos]
    have hxhi : x < ((⌊x⌋ + 1 : ℤ) : ℝ) := by push_cast; exact Int.lt_floor_add_one x
    have h2r : ((⌊x⌋ + 1 : ℤ) : ℝ) ≤ ((q + 1 : ℤ) : ℝ) * ((d : ℤ) : ℝ) := by
      exact_mod_cast (by linarith : ⌊x⌋ + 1 ≤ (q + 1) * d)
    linarith
  exact Int.floor_eq_iff.mpr ⟨hx1, by push_cast at hx2 ⊢; exact hx2⟩

private lemma term_eq_of_floor_eq {s t : ℝ} {N : ℕ}
    (hfl : ⌊(2 : ℝ) ^ N * s⌋ = ⌊(2 : ℝ) ^ N * t⌋) :
    ∀ k < N, term k s = term k t := by
  intro k hk
  dsimp [term]
  have hdiv : ∀ x : ℝ, (2 : ℝ) ^ (k + 1) * x = ((2 : ℝ) ^ N * x) / (2 : ℝ) ^ (N - (k + 1)) := by
    intro x
    have hpow : (2 : ℝ) ^ N = (2 : ℝ) ^ (k + 1) * (2 : ℝ) ^ (N - (k + 1)) := by
      rw [← pow_add, Nat.add_sub_cancel' hk]
    rw [hpow]
    have hne : (2 : ℝ) ^ (N - (k + 1)) ≠ 0 := by positivity
    field_simp [hne]
  rw [hdiv s, hdiv t, floor_div_pow_two, floor_div_pow_two, hfl]

private lemma phi_injOn_Ico : Set.InjOn phi (Set.Ico (0 : ℝ) 1) := by
  intro s hs t ht hphi
  by_contra hst
  have hpow_unb : ∃ N : ℕ, 2 ≤ (2 : ℝ) ^ N * |s - t| := by
    obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (2 / |s - t|) (by norm_num : (1 : ℝ) < 2)
    refine ⟨N, ?_⟩
    rw [div_lt_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hst))] at hN
    linarith
  have hex : ∃ N : ℕ, ⌊(2 : ℝ) ^ N * s⌋ ≠ ⌊(2 : ℝ) ^ N * t⌋ := by
    obtain ⟨N, hN⟩ := hpow_unb
    refine ⟨N, fun heq => ?_⟩
    have h1 : |((2 : ℝ) ^ N * s) - ((2 : ℝ) ^ N * t)| < 1 := by
      have hs1 := Int.floor_le ((2 : ℝ) ^ N * s)
      have hs2 := Int.lt_floor_add_one ((2 : ℝ) ^ N * s)
      have ht1 := Int.floor_le ((2 : ℝ) ^ N * t)
      have ht2 := Int.lt_floor_add_one ((2 : ℝ) ^ N * t)
      rw [heq] at hs1 hs2
      rw [abs_lt]
      constructor <;> linarith
    have h2 : (2 : ℝ) ^ N * |s - t| = |((2 : ℝ) ^ N * s) - ((2 : ℝ) ^ N * t)| := by
      rw [← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ N)]
    linarith
  let N₀ := Nat.find hex
  have hN₀_spec : ⌊(2 : ℝ) ^ N₀ * s⌋ ≠ ⌊(2 : ℝ) ^ N₀ * t⌋ := Nat.find_spec hex
  have hN₀_pos : 0 < N₀ := by
    by_contra h0
    have hN0 : N₀ = 0 := by omega
    rw [hN0, pow_zero, one_mul, one_mul] at hN₀_spec
    have hfs : ⌊s⌋ = 0 := Int.floor_eq_zero_iff.mpr hs
    have hft : ⌊t⌋ = 0 := Int.floor_eq_zero_iff.mpr ht
    exact hN₀_spec (hfs.trans hft.symm)
  obtain ⟨n₀, hn₀⟩ := Nat.exists_eq_succ_of_ne_zero hN₀_pos.ne'
  have hprev : ⌊(2 : ℝ) ^ n₀ * s⌋ = ⌊(2 : ℝ) ^ n₀ * t⌋ := by
    by_contra hne
    exact Nat.find_min hex (by omega : n₀ < N₀) hne
  have hcur : ⌊(2 : ℝ) ^ (n₀ + 1) * s⌋ ≠ ⌊(2 : ℝ) ^ (n₀ + 1) * t⌋ := by
    simpa [hn₀] using hN₀_spec
  have hdiv_s : ⌊(2 : ℝ) ^ (n₀ + 1) * s⌋ / 2 = ⌊(2 : ℝ) ^ n₀ * s⌋ := by
    have hpow : (2 : ℝ) ^ n₀ * s = ((2 : ℝ) ^ (n₀ + 1) * s) / (2 : ℝ) ^ 1 := by
      rw [pow_succ]; ring
    rw [hpow, floor_div_pow_two]
    simp
  have hdiv_t : ⌊(2 : ℝ) ^ (n₀ + 1) * t⌋ / 2 = ⌊(2 : ℝ) ^ n₀ * t⌋ := by
    have hpow : (2 : ℝ) ^ n₀ * t = ((2 : ℝ) ^ (n₀ + 1) * t) / (2 : ℝ) ^ 1 := by
      rw [pow_succ]; ring
    rw [hpow, floor_div_pow_two]
    simp
  have hmod_ne : ⌊(2 : ℝ) ^ (n₀ + 1) * s⌋ % 2 ≠ ⌊(2 : ℝ) ^ (n₀ + 1) * t⌋ % 2 := by
    intro hmeq
    apply hcur
    have hs_eq := Int.mul_ediv_add_emod ⌊(2 : ℝ) ^ (n₀ + 1) * s⌋ 2
    have ht_eq := Int.mul_ediv_add_emod ⌊(2 : ℝ) ^ (n₀ + 1) * t⌋ 2
    rw [hdiv_s] at hs_eq
    rw [hdiv_t, ← hprev] at ht_eq
    linarith
  have hterm_diff : |term n₀ s - term n₀ t| = c n₀ := by
    dsimp [term]
    rcases Int.emod_two_eq_zero_or_one ⌊(2 : ℝ) ^ (n₀ + 1) * s⌋ with hs0 | hs1 <;>
    rcases Int.emod_two_eq_zero_or_one ⌊(2 : ℝ) ^ (n₀ + 1) * t⌋ with ht0 | ht1
    · exact False.elim (hmod_ne (hs0.trans ht0.symm))
    · rw [if_neg (by omega), if_pos ht1, zero_sub, abs_neg, abs_of_pos (c_pos n₀)]
    · rw [if_pos hs1, if_neg (by omega), sub_zero, abs_of_pos (c_pos n₀)]
    · exact False.elim (hmod_ne (hs1.trans ht1.symm))
  have hphi_eq : phiReal s = phiReal t := Complex.ofReal_injective hphi
  have hsplit : ∀ x : ℝ, phiReal x =
      (∑ k ∈ Finset.range (n₀ + 1), term k x) + ∑' k : ℕ, term (k + (n₀ + 1)) x := fun x =>
    (Summable.sum_add_tsum_nat_add (n₀ + 1) (summable_term x)).symm
  have hprefix_eq : (∑ k ∈ Finset.range n₀, term k s) = ∑ k ∈ Finset.range n₀, term k t := by
    refine Finset.sum_congr rfl fun k hk => ?_
    exact term_eq_of_floor_eq hprev k (Finset.mem_range.mp hk)
  have hdiff_eq : term n₀ s - term n₀ t =
      (∑' k : ℕ, term (k + (n₀ + 1)) t) - ∑' k : ℕ, term (k + (n₀ + 1)) s := by
    have hs := hsplit s
    have ht := hsplit t
    rw [hphi_eq] at hs
    rw [Finset.sum_range_succ] at hs ht
    rw [hprefix_eq] at hs
    linarith
  have htail_bound : ∀ x : ℝ, |∑' k : ℕ, term (k + (n₀ + 1)) x| ≤ (1 / 48 : ℝ) * c n₀ := by
    intro x
    have hsumx : Summable (fun k => term (k + (n₀ + 1)) x) :=
      summable_term_add (n₀ + 1) x
    have hnn : 0 ≤ ∑' k : ℕ, term (k + (n₀ + 1)) x := tsum_nonneg (fun k => term_nonneg _ x)
    rw [abs_of_nonneg hnn]
    calc
      ∑' k : ℕ, term (k + (n₀ + 1)) x
          ≤ ∑' k : ℕ, c (k + (n₀ + 1)) :=
            Summable.tsum_le_tsum (fun k => by
              have := abs_term_le (k + (n₀ + 1)) x
              rwa [abs_of_nonneg (term_nonneg _ x)] at this)
              hsumx (summable_c_add (n₀ + 1))
      _ ≤ (1 / 48 : ℝ) * c n₀ := tsum_c_strict_tail_lt n₀
  have habs_le : |term n₀ s - term n₀ t| ≤ (2 / 48 : ℝ) * c n₀ := by
    rw [hdiff_eq]
    calc
      |(∑' k : ℕ, term (k + (n₀ + 1)) t) - ∑' k : ℕ, term (k + (n₀ + 1)) s|
          ≤ |∑' k : ℕ, term (k + (n₀ + 1)) t| + |∑' k : ℕ, term (k + (n₀ + 1)) s| := abs_sub _ _
      _ ≤ (1 / 48 : ℝ) * c n₀ + (1 / 48 : ℝ) * c n₀ := add_le_add (htail_bound t) (htail_bound s)
      _ = (2 / 48 : ℝ) * c n₀ := by ring
  rw [hterm_diff] at habs_le
  linarith [c_pos n₀]

private lemma norm_phi_sub_le_of_floor_eq {s t : ℝ} {N : ℕ}
    (hfl : ⌊(2 : ℝ) ^ N * s⌋ = ⌊(2 : ℝ) ^ N * t⌋) :
    ‖phi t - phi s‖ ≤ (4 / 3 : ℝ) * c N := by
  have hsplit : ∀ x : ℝ, phiReal x =
      (∑ k ∈ Finset.range N, term k x) + ∑' k : ℕ, term (k + N) x := fun x =>
    (Summable.sum_add_tsum_nat_add N (summable_term x)).symm
  have hprefix : (∑ k ∈ Finset.range N, term k t) = ∑ k ∈ Finset.range N, term k s :=
    Finset.sum_congr rfl fun k hk => (term_eq_of_floor_eq hfl k (Finset.mem_range.mp hk)).symm
  have hdiff : phiReal t - phiReal s =
      (∑' k : ℕ, term (k + N) t) - ∑' k : ℕ, term (k + N) s := by
    rw [hsplit t, hsplit s, hprefix]
    ring
  have hnorm : ‖phi t - phi s‖ = |phiReal t - phiReal s| := by
    dsimp [phi]
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm, hdiff]
  have htail_bound : ∀ x : ℝ, 0 ≤ ∑' k : ℕ, term (k + N) x ∧
      (∑' k : ℕ, term (k + N) x) ≤ (4 / 3 : ℝ) * c N := by
    intro x
    have hsumx : Summable (fun k => term (k + N) x) :=
      summable_term_add N x
    refine ⟨tsum_nonneg (fun k => term_nonneg _ x), ?_⟩
    calc
      ∑' k : ℕ, term (k + N) x
          ≤ ∑' k : ℕ, c (k + N) :=
            Summable.tsum_le_tsum (fun k => by
              have := abs_term_le (k + N) x
              rwa [abs_of_nonneg (term_nonneg _ x)] at this)
              hsumx (summable_c_add N)
      _ ≤ (4 / 3 : ℝ) * c N := tsum_c_tail_le N
  have ht := htail_bound t
  have hs := htail_bound s
  rw [abs_le]
  constructor <;> linarith

private lemma solution_aux : type_of% @OMA.S_mo_363061.main := by
  let ν : Measure ℝ := volume.restrict (Set.Ico (0 : ℝ) 1)
  let μ : Measure ℂ := Measure.map phi ν
  have : IsFiniteMeasure ν := by
    refine ⟨?_⟩
    simp [ν]
  have : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    rw [Measure.map_apply measurable_phi MeasurableSet.univ]
    exact measure_lt_top ν _
  refine ⟨μ, inferInstance, ?_, ?_, ?_⟩
  · refine ⟨Complex.ofReal '' Set.Icc 0 1, isCompact_Icc.image Complex.continuous_ofReal, ?_⟩
    rw [Measure.map_apply measurable_phi (isCompact_Icc.image Complex.continuous_ofReal).measurableSet.compl]
    have hsub : phi ⁻¹' (Complex.ofReal '' Set.Icc (0 : ℝ) 1)ᶜ = ∅ := by
      ext t
      simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_image, Set.mem_Icc,
        Set.mem_empty_iff_false, iff_false, not_not]
      exact ⟨phiReal t, ⟨phiReal_nonneg t, phiReal_le_one t⟩, rfl⟩
    rw [hsub, measure_empty]
  · intro z
    rw [Measure.map_apply measurable_phi (measurableSet_singleton z)]
    have hsub : (phi ⁻¹' {z} ∩ Set.Ico (0 : ℝ) 1).Subsingleton := by
      intro x hx y hy
      exact phi_injOn_Ico hx.2 hy.2 (hx.1.trans hy.1.symm)
    rw [Measure.restrict_apply (measurableSet_singleton z |>.preimage measurable_phi)]
    exact hsub.measure_zero volume
  · let P : Set ℂ := {z : ℂ | ∫⁻ w, ENNReal.ofReal (-Real.log ‖z - w‖) ∂μ = ⊤}
    have hIco_sub : Set.Ico (0 : ℝ) 1 ⊆ phi ⁻¹' P := by
      intro t ht
      change ∫⁻ w, ENNReal.ofReal (-Real.log ‖phi t - w‖) ∂μ = ⊤
      have hmeas_g : Measurable (fun w : ℂ => ENNReal.ofReal (-Real.log ‖phi t - w‖)) :=
        (((measurable_const.sub measurable_id).norm).log.neg).ennreal_ofReal
      rw [lintegral_map hmeas_g measurable_phi]
      by_contra hne
      obtain ⟨K, hK⟩ := ENNReal.exists_nat_gt hne
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt ((K : ℝ) / Real.log 2) (by norm_num : (1 : ℝ) < 2)
      let M : ℕ := N + 1
      have hKM : (K : ℝ) < (2 : ℝ) ^ M * Real.log 2 := by
        have h1 : (K : ℝ) / Real.log 2 < (2 : ℝ) ^ N := hN
        have h2 : (2 : ℝ) ^ N ≤ (2 : ℝ) ^ M := by
          dsimp [M]
          rw [pow_succ]
          nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) N]
        rw [div_lt_iff₀ hlog2] at h1
        nlinarith
      let m : ℤ := ⌊(2 : ℝ) ^ M * t⌋
      have h2M_pos : (0 : ℝ) < (2 : ℝ) ^ M := by positivity
      have hm_nn : 0 ≤ m := Int.floor_nonneg.mpr (mul_nonneg h2M_pos.le ht.1)
      have hm_lt : m < (2 : ℤ) ^ M := by
        refine Int.floor_lt.mpr ?_
        push_cast
        exact (mul_lt_iff_lt_one_right h2M_pos).mpr ht.2
      let a₀ : ℝ := (m : ℝ) / (2 : ℝ) ^ M
      let b₀ : ℝ := ((m + 1 : ℤ) : ℝ) / (2 : ℝ) ^ M
      let A : Set ℝ := Set.Ico a₀ b₀ \ {t}
      have hA_sub : A ⊆ Set.Ico 0 1 := by
        intro s hs
        rcases hs.1 with ⟨hsa, hsb⟩
        refine ⟨?_, ?_⟩
        · have ha0 : 0 ≤ a₀ := div_nonneg (by exact_mod_cast hm_nn) h2M_pos.le
          exact ha0.trans hsa
        · have hb1 : b₀ ≤ 1 := by
            dsimp [b₀]
            rw [div_le_one h2M_pos]
            exact_mod_cast (by omega : m + 1 ≤ (2 : ℤ) ^ M)
          exact hsb.trans_le hb1
      have hA_meas : MeasurableSet A := measurableSet_Ico.diff (measurableSet_singleton t)
      have hA_vol : volume A = ENNReal.ofReal ((2 : ℝ) ^ M)⁻¹ := by
        have hdiff : b₀ - a₀ = ((2 : ℝ) ^ M)⁻¹ := by
          dsimp [a₀, b₀]
          push_cast
          field_simp [h2M_pos.ne']
          ring
        rw [measure_sdiff_null (measure_singleton t), Real.volume_Ico, hdiff]
      have hpow_exp : 2 ^ M * 2 ^ M ≤ 2 * 4 ^ M - 1 := by
        have h4 : 4 ^ M = 2 ^ M * 2 ^ M := by
          rw [show (4 : ℕ) = 2 * 2 by norm_num, mul_pow]
        have h4_ge : 4 ≤ 4 ^ M := by
          dsimp [M]
          rw [pow_succ]
          have : 1 ≤ 4 ^ N := Nat.one_le_pow N 4 (by norm_num)
          omega
        omega
      have hc_bound : (4 / 3 : ℝ) * c M ≤ ((2 : ℝ) ^ (2 ^ M * 2 ^ M))⁻¹ := by
        have hcM_eq : (4 / 3 : ℝ) * c M ≤ (1 / 2 : ℝ) ^ (2 * 4 ^ M - 1) := by
          have hc_eq : c M = (1 / 2 : ℝ) ^ (2 * 4 ^ M) := by
            dsimp [c]
            rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, ← pow_mul, mul_comm]
          have hpos_4M : 1 ≤ 2 * 4 ^ M := by
            have := Nat.one_le_pow M 4 (by norm_num)
            omega
          calc
            (4 / 3 : ℝ) * c M ≤ 2 * c M := by linarith [c_pos M]
            _ = 2 * (1 / 2 : ℝ) ^ (2 * 4 ^ M) := by rw [hc_eq]
            _ = 2 * (1 / 2 : ℝ) ^ ((2 * 4 ^ M - 1) + 1) := by
                congr 2
                omega
            _ = (1 / 2 : ℝ) ^ (2 * 4 ^ M - 1) := by rw [pow_succ]; ring
        have hpow_le : (1 / 2 : ℝ) ^ (2 * 4 ^ M - 1) ≤ (1 / 2 : ℝ) ^ (2 ^ M * 2 ^ M) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hpow_exp
        have hinv : (1 / 2 : ℝ) ^ (2 ^ M * 2 ^ M) = ((2 : ℝ) ^ (2 ^ M * 2 ^ M))⁻¹ := by
          rw [one_div, inv_pow]
        exact hcM_eq.trans (hpow_le.trans hinv.le)
      have hpt_bound : ∀ s ∈ A,
          ENNReal.ofReal ((2 : ℝ) ^ M * ((2 : ℝ) ^ M * Real.log 2)) ≤
            ENNReal.ofReal (-Real.log ‖phi t - phi s‖) := by
        intro s hs
        have hs_Ico : s ∈ Set.Ico (0 : ℝ) 1 := hA_sub hs
        have hst_ne : s ≠ t := fun h => hs.2 (by simp [h])
        have hphi_ne : phi t ≠ phi s := fun h => hst_ne (phi_injOn_Ico hs_Ico ht h.symm)
        have hnorm_pos : 0 < ‖phi t - phi s‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hphi_ne)
        have hfl_s : ⌊(2 : ℝ) ^ M * s⌋ = m := by
          refine Int.floor_eq_iff.mpr ⟨?_, ?_⟩
          · have hsa : (m : ℝ) / (2 : ℝ) ^ M ≤ s := hs.1.1
            rw [div_le_iff₀ h2M_pos, mul_comm] at hsa
            exact hsa
          · have hsb : s < ((m + 1 : ℤ) : ℝ) / (2 : ℝ) ^ M := hs.1.2
            rw [lt_div_iff₀ h2M_pos, mul_comm] at hsb
            push_cast at hsb ⊢
            exact hsb
        have hnorm_le : ‖phi t - phi s‖ ≤ ((2 : ℝ) ^ (2 ^ M * 2 ^ M))⁻¹ :=
          (norm_phi_sub_le_of_floor_eq hfl_s).trans hc_bound
        have hlog_le : Real.log ‖phi t - phi s‖ ≤
            Real.log (((2 : ℝ) ^ (2 ^ M * 2 ^ M))⁻¹) :=
          Real.log_le_log hnorm_pos hnorm_le
        have hlog_rhs : Real.log (((2 : ℝ) ^ (2 ^ M * 2 ^ M))⁻¹) =
            -((2 : ℝ) ^ M * ((2 : ℝ) ^ M * Real.log 2)) := by
          rw [Real.log_inv, Real.log_pow]
          push_cast
          ring
        rw [hlog_rhs] at hlog_le
        exact ENNReal.ofReal_le_ofReal (by linarith)
      have hint_ge : (K : ENNReal) ≤ ∫⁻ s, ENNReal.ofReal (-Real.log ‖phi t - phi s‖) ∂ν := by
        have hK_enn : (K : ENNReal) ≤
            ENNReal.ofReal ((2 : ℝ) ^ M * ((2 : ℝ) ^ M * Real.log 2)) * volume A := by
          rw [hA_vol, ← ENNReal.ofReal_mul (by positivity)]
          have hsimp : (2 : ℝ) ^ M * ((2 : ℝ) ^ M * Real.log 2) * ((2 : ℝ) ^ M)⁻¹ =
              (2 : ℝ) ^ M * Real.log 2 := by
            field_simp [h2M_pos.ne']
          rw [hsimp]
          simpa using ENNReal.ofReal_le_ofReal hKM.le
        have hmono1 : ENNReal.ofReal ((2 : ℝ) ^ M * ((2 : ℝ) ^ M * Real.log 2)) * volume A =
            ∫⁻ _s in A, ENNReal.ofReal ((2 : ℝ) ^ M * ((2 : ℝ) ^ M * Real.log 2)) := by
          rw [setLIntegral_const]
        have hmono2 : ∫⁻ _s in A, ENNReal.ofReal ((2 : ℝ) ^ M * ((2 : ℝ) ^ M * Real.log 2)) ≤
            ∫⁻ s in A, ENNReal.ofReal (-Real.log ‖phi t - phi s‖) :=
          setLIntegral_mono' hA_meas hpt_bound
        have hmono3 : ∫⁻ s in A, ENNReal.ofReal (-Real.log ‖phi t - phi s‖) ≤
            ∫⁻ s in Set.Ico (0 : ℝ) 1, ENNReal.ofReal (-Real.log ‖phi t - phi s‖) :=
          lintegral_mono_set hA_sub
        have hnu : ∫⁻ s in Set.Ico (0 : ℝ) 1, ENNReal.ofReal (-Real.log ‖phi t - phi s‖) =
            ∫⁻ s, ENNReal.ofReal (-Real.log ‖phi t - phi s‖) ∂ν := rfl
        exact hK_enn.trans ((hmono1 ▸ hmono2).trans (hmono3.trans hnu.le))
      exact not_lt_of_ge hint_ge hK
    have hmap_ge : ν (Set.Ico (0 : ℝ) 1) ≤ μ P :=
      (measure_mono hIco_sub).trans (Measure.le_map_apply measurable_phi.aemeasurable P)
    have hnu1 : ν (Set.Ico (0 : ℝ) 1) = 1 := by
      rw [Measure.restrict_apply measurableSet_Ico, Set.inter_self, Real.volume_Ico]
      simp
    rw [hnu1] at hmap_ge
    exact lt_of_lt_of_le zero_lt_one hmap_ge

end OMA.P_mo_363061

theorem OMA.solution : type_of% @OMA.S_mo_363061.main := OMA.P_mo_363061.solution_aux
