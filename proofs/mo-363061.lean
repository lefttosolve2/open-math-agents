import OMAStatements.S_mo_363061

/-!
# Proof of `mo-363061`: Compactly supported atomless measure with positive-measure polar set

Push forward Lebesgue measure `ν = volume.restrict (Set.Ico (0 : ℝ) 1)` along the measurable map
`φ : ℝ → ℂ`,
  `φ(x) = ∑' k : ℕ, (⌊2^(k + 1) * x⌋ % 2 : ℝ) * (1 / 2)^(4^(k + 1))`
(embedded in `ℝ ⊆ ℂ`).

- `φ(x) ∈ Complex.ofReal '' Set.Icc 0 1` for all `x`, so `μ = Measure.map φ ν` is a compactly
  supported finite (probability) measure.
- Rapid decay `r_k = (1/2)^(4^(k+1))` (`2 * r_{k+1} < r_k`) makes `φ` injective on `[0, 1)`,
  hence `μ {z} = 0` for every `z : ℂ`.
- For every `x ∈ [0, 1)` and `n : ℕ`, on the dyadic interval `I_n(x) ⊆ [0, 1)` of length `2^{-n}`
  containing `x`, every `y ∈ I_n(x) \ {x}` agrees with `x` in the first `n` binary digits, so
  `0 < ‖φ x - φ y‖ ≤ 2 * r_n = (1/2)^(4^(n+1) - 1)`. Hence
  `∫⁻ w, ENNReal.ofReal (-Real.log ‖φ x - w‖) ∂μ ≥ ENNReal.ofReal ((2^n : ℝ) * Real.log 2)`
  for all `n`, forcing the lintegral to equal `⊤` on `φ '' Set.Ico 0 1`, which has `μ`-measure `1`.
-/

namespace OMA.Mo363061Proof

open MeasureTheory

private noncomputable def r (k : ℕ) : ℝ :=
  (1 / 2 : ℝ) ^ (4 ^ (k + 1))

private lemma r_pos (k : ℕ) : 0 < r k := by
  unfold r
  positivity

private lemma r_nonneg (k : ℕ) : 0 ≤ r k := le_of_lt (r_pos k)

private lemma four_pow_add_le (n j : ℕ) : 4 ^ (n + 1) + j ≤ 4 ^ (n + j + 1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 : 4 ^ (n + j + 1) ≥ 1 := Nat.one_le_pow _ _ (by norm_num)
    have h2 : 4 ^ (n + (j + 1) + 1) = 4 * 4 ^ (n + j + 1) := by
      have : n + (j + 1) + 1 = (n + j + 1) + 1 := by omega
      rw [this, pow_succ']
    omega

private lemma r_le_geom (n j : ℕ) : r (j + n) ≤ r n * (1 / 2 : ℝ) ^ j := by
  unfold r
  rw [← pow_add, Nat.add_comm j n]
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (four_pow_add_le n j)

private lemma summable_r : Summable r := by
  refine Summable.of_nonneg_of_le r_nonneg (fun k => ?_)
    ((summable_geometric_two).mul_left (r 0))
  simpa using r_le_geom 0 k

private lemma tsum_r_tail_le (n : ℕ) : (∑' j : ℕ, r (j + n)) ≤ 2 * r n := by
  have hsum : Summable (fun j : ℕ => r (j + n)) :=
    summable_r.comp_injective (add_left_injective n)
  have hgeom : Summable (fun j : ℕ => r n * (1 / 2 : ℝ) ^ j) :=
    (summable_geometric_two).mul_left (r n)
  calc (∑' j : ℕ, r (j + n))
      ≤ ∑' j : ℕ, r n * (1 / 2 : ℝ) ^ j := hsum.tsum_le_tsum (r_le_geom n) hgeom
    _ = r n * ∑' j : ℕ, (1 / 2 : ℝ) ^ j := tsum_mul_left
    _ = r n * 2 := by rw [tsum_geometric_two]
    _ = 2 * r n := mul_comm _ _

private lemma two_mul_r_succ_lt (k : ℕ) : 2 * r (k + 1) < r k := by
  unfold r
  have hpow : 4 ^ (k + 1) + 2 ≤ 4 ^ (k + 1 + 1) := by
    have h1 : 4 ≤ 4 ^ (k + 1) := by
      calc 4 = 4 ^ 1 := by norm_num
        _ ≤ 4 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [pow_succ']
    omega
  have hle : (1 / 2 : ℝ) ^ (4 ^ (k + 1 + 1)) ≤ (1 / 2 : ℝ) ^ (4 ^ (k + 1) + 2) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hpow
  have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ (4 ^ (k + 1)) := by positivity
  calc 2 * (1 / 2 : ℝ) ^ (4 ^ (k + 1 + 1))
      ≤ 2 * (1 / 2 : ℝ) ^ (4 ^ (k + 1) + 2) := by linarith
    _ = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (4 ^ (k + 1)) := by rw [pow_add]; ring
    _ < (1 / 2 : ℝ) ^ (4 ^ (k + 1)) := by linarith

private noncomputable def bit (x : ℝ) (k : ℕ) : ℕ :=
  Nat.floor ((2 : ℝ) ^ (k + 1) * x) % 2

private lemma bit_le_one (x : ℝ) (k : ℕ) : bit x k ≤ 1 := by
  unfold bit
  omega

private lemma floor_two_mul {u : ℝ} (hu : 0 ≤ u) :
    Nat.floor (2 * u) = 2 * Nat.floor u + Nat.floor (2 * u) % 2 := by
  set q := Nat.floor u
  have hq1 : (q : ℝ) ≤ u := Nat.floor_le hu
  have hq2 : u < (q : ℝ) + 1 := Nat.lt_floor_add_one u
  have h1 : 2 * q ≤ Nat.floor (2 * u) := by
    rw [Nat.le_floor_iff (by linarith)]
    push_cast
    linarith
  have h2 : Nat.floor (2 * u) < 2 * q + 2 := by
    rw [Nat.floor_lt (by linarith)]
    push_cast
    linarith
  omega

private lemma floor_pow_succ {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    Nat.floor ((2 : ℝ) ^ (n + 1) * x) = 2 * Nat.floor ((2 : ℝ) ^ n * x) + bit x n := by
  have hrew : (2 : ℝ) ^ (n + 1) * x = 2 * ((2 : ℝ) ^ n * x) := by
    rw [pow_succ']; ring
  unfold bit
  rw [hrew]
  exact floor_two_mul (by positivity)

private noncomputable def phiRe (x : ℝ) : ℝ :=
  ∑' k : ℕ, (bit x k : ℝ) * r k

private noncomputable def phi (x : ℝ) : ℂ :=
  (phiRe x : ℂ)

private lemma summable_term (x : ℝ) : Summable (fun k : ℕ => (bit x k : ℝ) * r k) := by
  refine Summable.of_nonneg_of_le (fun k => mul_nonneg (Nat.cast_nonneg _) (r_nonneg k))
    (fun k => ?_) summable_r
  have hb : (bit x k : ℝ) ≤ 1 := by exact_mod_cast bit_le_one x k
  calc (bit x k : ℝ) * r k ≤ 1 * r k := mul_le_mul_of_nonneg_right hb (r_nonneg k)
    _ = r k := one_mul _

private lemma tail_nonneg (x : ℝ) (n : ℕ) :
    0 ≤ ∑' j : ℕ, (bit x (j + n) : ℝ) * r (j + n) :=
  tsum_nonneg fun _j => mul_nonneg (Nat.cast_nonneg _) (r_nonneg _)

private lemma tail_le (x : ℝ) (n : ℕ) :
    (∑' j : ℕ, (bit x (j + n) : ℝ) * r (j + n)) ≤ 2 * r n := by
  have hsum : Summable (fun j : ℕ => (bit x (j + n) : ℝ) * r (j + n)) :=
    (summable_term x).comp_injective (add_left_injective n)
  have hsumr : Summable (fun j : ℕ => r (j + n)) :=
    summable_r.comp_injective (add_left_injective n)
  calc (∑' j : ℕ, (bit x (j + n) : ℝ) * r (j + n))
      ≤ ∑' j : ℕ, r (j + n) := hsum.tsum_le_tsum (fun j => by
        have hb : (bit x (j + n) : ℝ) ≤ 1 := by exact_mod_cast bit_le_one x (j + n)
        nlinarith [r_nonneg (j + n)]) hsumr
    _ ≤ 2 * r n := tsum_r_tail_le n

private lemma phiRe_mem_Icc (x : ℝ) : phiRe x ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · exact tsum_nonneg fun k => mul_nonneg (Nat.cast_nonneg _) (r_nonneg k)
  · have h := tail_le x 0
    simp only [add_zero] at h
    calc phiRe x ≤ 2 * r 0 := h
      _ ≤ 1 := by unfold r; norm_num

private lemma measurable_bit (k : ℕ) : Measurable (fun x : ℝ => bit x k) := by
  unfold bit
  have h1 : Measurable (fun x : ℝ => (2 : ℝ) ^ (k + 1) * x) :=
    measurable_id.const_mul _
  have h2 : Measurable (fun x : ℝ => Nat.floor ((2 : ℝ) ^ (k + 1) * x)) :=
    h1.nat_floor
  exact (measurable_from_top (f := fun m : ℕ => m % 2)).comp h2

private lemma measurable_phiRe : Measurable phiRe := by
  refine measurable_of_tendsto_metrizable
    (f := fun n x => ∑ k ∈ Finset.range n, (bit x k : ℝ) * r k) ?_ ?_
  · intro n
    refine Finset.measurable_sum (Finset.range n) fun k _ => ?_
    exact ((measurable_from_top (f := fun m : ℕ => (m : ℝ))).comp (measurable_bit k)).mul_const (r k)
  · rw [tendsto_pi_nhds]
    intro x
    exact (summable_term x).hasSum.tendsto_sum_nat

private lemma measurable_phi : Measurable phi :=
  Complex.continuous_ofReal.measurable.comp measurable_phiRe

private lemma phiRe_diff_le {x y : ℝ} {n : ℕ} (hbits : ∀ k < n, bit x k = bit y k) :
    |phiRe x - phiRe y| ≤ 2 * r n := by
  have hx := (summable_term x).sum_add_tsum_nat_add n
  have hy := (summable_term y).sum_add_tsum_nat_add n
  have hfin : ∑ k ∈ Finset.range n, (bit x k : ℝ) * r k =
      ∑ k ∈ Finset.range n, (bit y k : ℝ) * r k := by
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [hbits k (Finset.mem_range.mp hk)]
  have hdiff : phiRe x - phiRe y =
      (∑' j : ℕ, (bit x (j + n) : ℝ) * r (j + n)) -
      (∑' j : ℕ, (bit y (j + n) : ℝ) * r (j + n)) := by
    unfold phiRe
    linarith
  rw [hdiff]
  have hx0 := tail_nonneg x n
  have hx1 := tail_le x n
  have hy0 := tail_nonneg y n
  have hy1 := tail_le y n
  rw [abs_sub_le_iff]
  constructor <;> linarith

private lemma bit_eq_of_phiRe_eq {x y : ℝ} (h : phiRe x = phiRe y) :
    ∀ k, bit x k = bit y k := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have hx := (summable_term x).sum_add_tsum_nat_add (k + 1)
    have hy := (summable_term y).sum_add_tsum_nat_add (k + 1)
    rw [Finset.sum_range_succ] at hx hy
    have hfin : ∑ j ∈ Finset.range k, (bit x j : ℝ) * r j =
        ∑ j ∈ Finset.range k, (bit y j : ℝ) * r j := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [ih j (Finset.mem_range.mp hj)]
    have hdiff : ((bit x k : ℝ) - (bit y k : ℝ)) * r k =
        (∑' j : ℕ, (bit y (j + (k + 1)) : ℝ) * r (j + (k + 1))) -
        (∑' j : ℕ, (bit x (j + (k + 1)) : ℝ) * r (j + (k + 1))) := by
      unfold phiRe at h
      linarith
    have hx0 := tail_nonneg x (k + 1)
    have hx1 := tail_le x (k + 1)
    have hy0 := tail_nonneg y (k + 1)
    have hy1 := tail_le y (k + 1)
    have hlt := two_mul_r_succ_lt k
    have hbx := bit_le_one x k
    have hby := bit_le_one y k
    have hrpos := r_pos k
    by_contra hne
    have h1 : bit x k = 0 ∧ bit y k = 1 ∨ bit x k = 1 ∧ bit y k = 0 := by omega
    rcases h1 with ⟨hxk, hyk⟩ | ⟨hxk, hyk⟩
    · rw [hxk, hyk] at hdiff
      simp at hdiff
      linarith
    · rw [hxk, hyk] at hdiff
      simp at hdiff
      linarith

private lemma phi_injOn_Ico : Set.InjOn phi (Set.Ico (0 : ℝ) 1) := by
  intro x hx y hy hxy
  have hre : phiRe x = phiRe y := Complex.ofReal_injective hxy
  have hbits : ∀ k, bit x k = bit y k := bit_eq_of_phiRe_eq hre
  have hfloor : ∀ n, Nat.floor ((2 : ℝ) ^ n * x) = Nat.floor ((2 : ℝ) ^ n * y) := by
    intro n
    induction n with
    | zero =>
      simp only [pow_zero, one_mul]
      rw [Nat.floor_eq_zero.mpr hx.2, Nat.floor_eq_zero.mpr hy.2]
    | succ n ih =>
      rw [floor_pow_succ hx.1, floor_pow_succ hy.1, ih, hbits n]
  have habs : ∀ n : ℕ, |x - y| ≤ (1 / 2 : ℝ) ^ n := by
    intro n
    have hx0 : 0 ≤ x := hx.1
    have hy0 : 0 ≤ y := hy.1
    set m := Nat.floor ((2 : ℝ) ^ n * x)
    have hm1 : (m : ℝ) ≤ (2 : ℝ) ^ n * x := Nat.floor_le (by positivity)
    have hm2 : (2 : ℝ) ^ n * x < (m : ℝ) + 1 := Nat.lt_floor_add_one _
    have hm3 : (m : ℝ) ≤ (2 : ℝ) ^ n * y := by
      change (Nat.floor ((2 : ℝ) ^ n * x) : ℝ) ≤ (2 : ℝ) ^ n * y
      rw [hfloor n]; exact Nat.floor_le (by positivity)
    have hm4 : (2 : ℝ) ^ n * y < (m : ℝ) + 1 := by
      change (2 : ℝ) ^ n * y < (Nat.floor ((2 : ℝ) ^ n * x) : ℝ) + 1
      rw [hfloor n]; exact Nat.lt_floor_add_one _
    have hpow : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have h1 : (2 : ℝ) ^ n * (x - y) ≤ 1 := by linarith
    have h2 : (2 : ℝ) ^ n * (y - x) ≤ 1 := by linarith
    have h3 : |x - y| * (2 : ℝ) ^ n ≤ 1 := by
      rw [← abs_of_pos hpow, ← abs_mul, sub_mul, abs_le]
      constructor <;> linarith
    calc |x - y| = |x - y| * (2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n := by
          have : (2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n = 1 := by
            rw [← mul_pow]; norm_num
          calc |x - y| = |x - y| * 1 := (mul_one _).symm
            _ = |x - y| * ((2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n) := by rw [this]
            _ = |x - y| * (2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n := by ring
      _ ≤ 1 * (1 / 2 : ℝ) ^ n := mul_le_mul_of_nonneg_right h3 (by positivity)
      _ = (1 / 2 : ℝ) ^ n := one_mul _
  have hle0 : |x - y| ≤ 0 :=
    ge_of_tendsto (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
      (Filter.Eventually.of_forall habs)
  have h0 : |x - y| = 0 := le_antisymm hle0 (abs_nonneg _)
  exact sub_eq_zero.mp (abs_eq_zero.mp h0)

private lemma dyadic_subset_Ico {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) (n : ℕ) :
    let m := Nat.floor ((2 : ℝ) ^ n * x)
    Set.Ico ((m : ℝ) / (2 : ℝ) ^ n) (((m : ℝ) + 1) / (2 : ℝ) ^ n) ⊆ Set.Ico (0 : ℝ) 1 := by
  intro m y hy
  have hx0 : 0 ≤ x := hx.1
  have hpow : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hm_lt : m < 2 ^ n := by
    rw [Nat.floor_lt (by positivity)]
    push_cast
    nlinarith [hx.2]
  have hm1_le : (m : ℝ) + 1 ≤ (2 : ℝ) ^ n := by exact_mod_cast hm_lt
  constructor
  · exact le_trans (div_nonneg (Nat.cast_nonneg m) (le_of_lt hpow)) hy.1
  · exact lt_of_lt_of_le hy.2 ((div_le_one hpow).mpr hm1_le)

private lemma dyadic_bits_eq {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) (n : ℕ) :
    let m := Nat.floor ((2 : ℝ) ^ n * x)
    ∀ y ∈ Set.Ico ((m : ℝ) / (2 : ℝ) ^ n) (((m : ℝ) + 1) / (2 : ℝ) ^ n),
      ∀ k < n, bit y k = bit x k := by
  intro m y hy k hk
  have hx0 : 0 ≤ x := hx.1
  have hx_mem : x ∈ Set.Ico ((m : ℝ) / (2 : ℝ) ^ n) (((m : ℝ) + 1) / (2 : ℝ) ^ n) := by
    have hpow : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    constructor
    · exact (div_le_iff₀ hpow).mpr (by rw [mul_comm]; exact Nat.floor_le (by positivity))
    · exact (lt_div_iff₀ hpow).mpr (by rw [mul_comm]; exact Nat.lt_floor_add_one _)
  have hfloor_eq : ∀ z ∈ Set.Ico ((m : ℝ) / (2 : ℝ) ^ n) (((m : ℝ) + 1) / (2 : ℝ) ^ n),
      Nat.floor ((2 : ℝ) ^ (k + 1) * z) = m / 2 ^ (n - (k + 1)) := by
    intro z hz
    have hz0 : 0 ≤ z := (dyadic_subset_Ico hx n hz).1
    set d := n - (k + 1)
    have hnd : k + 1 + d = n := by omega
    have h2d_pos : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
    have h2n : (2 : ℝ) ^ n = (2 : ℝ) ^ (k + 1) * (2 : ℝ) ^ d := by
      rw [← pow_add, hnd]
    set q := m / 2 ^ d
    have hq_lo : (q : ℝ) * (2 : ℝ) ^ d ≤ (m : ℝ) := by
      have : q * 2 ^ d ≤ m := Nat.div_mul_le_self m (2 ^ d)
      exact_mod_cast this
    have hq_hi : (m : ℝ) + 1 ≤ ((q : ℝ) + 1) * (2 : ℝ) ^ d := by
      have hdiv : m < (q + 1) * 2 ^ d := by
        have h1 : m = 2 ^ d * q + m % 2 ^ d := (Nat.div_add_mod m (2 ^ d)).symm
        have h2 : m % 2 ^ d < 2 ^ d := Nat.mod_lt m (by positivity)
        nlinarith
      have : m + 1 ≤ (q + 1) * 2 ^ d := hdiv
      exact_mod_cast this
    have hz1 : (q : ℝ) ≤ (2 : ℝ) ^ (k + 1) * z := by
      have hmul : (m : ℝ) ≤ (2 : ℝ) ^ n * z := by
        have hpow : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
        have := (div_le_iff₀ hpow).mp hz.1
        linarith
      rw [h2n] at hmul
      nlinarith
    have hz2 : (2 : ℝ) ^ (k + 1) * z < (q : ℝ) + 1 := by
      have hmul : (2 : ℝ) ^ n * z < (m : ℝ) + 1 := by
        have hpow : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
        have := (lt_div_iff₀ hpow).mp hz.2
        linarith
      rw [h2n] at hmul
      nlinarith
    exact (Nat.floor_eq_iff (by positivity)).mpr ⟨hz1, hz2⟩
  unfold bit
  rw [hfloor_eq y hy, hfloor_eq x hx_mem]

private lemma two_pow_le_four_pow_sub_one (n : ℕ) :
    (2 : ℝ) ^ n * (2 : ℝ) ^ n ≤ ((4 ^ (n + 1) - 1 : ℕ) : ℝ) := by
  have hnat : 2 ^ n * 2 ^ n ≤ 4 ^ (n + 1) - 1 := by
    have h1 : 2 ^ n * 2 ^ n = 4 ^ n := by
      rw [← mul_pow]; norm_num
    have h2 : 1 ≤ 4 ^ n := Nat.one_le_pow _ _ (by norm_num)
    have h3 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [pow_succ']
    omega
  exact_mod_cast hnat

private lemma lintegral_eq_top_of_mem_Ico {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    let ν : Measure ℝ := volume.restrict (Set.Ico (0 : ℝ) 1)
    let μ : Measure ℂ := Measure.map phi ν
    ∫⁻ w, ENNReal.ofReal (-Real.log ‖phi x - w‖) ∂μ = ⊤ := by
  intro ν μ
  have hmeas_g : Measurable (fun w : ℂ => ENNReal.ofReal (-Real.log ‖phi x - w‖)) := by
    have h1 : Continuous (fun w : ℂ => ‖phi x - w‖) :=
      continuous_norm.comp (continuous_const.sub continuous_id)
    exact ENNReal.measurable_ofReal.comp ((Real.measurable_log.comp h1.measurable).neg)
  have hmap : ∫⁻ w, ENNReal.ofReal (-Real.log ‖phi x - w‖) ∂μ =
      ∫⁻ y, ENNReal.ofReal (-Real.log ‖phi x - phi y‖) ∂ν :=
    lintegral_map hmeas_g measurable_phi
  rw [hmap]
  have hge : ∀ n : ℕ, ENNReal.ofReal ((2 : ℝ) ^ n * Real.log 2) ≤
      ∫⁻ y, ENNReal.ofReal (-Real.log ‖phi x - phi y‖) ∂ν := by
    intro n
    set m := Nat.floor ((2 : ℝ) ^ n * x)
    set I : Set ℝ := Set.Ico ((m : ℝ) / (2 : ℝ) ^ n) (((m : ℝ) + 1) / (2 : ℝ) ^ n)
    have hI_sub : I ⊆ Set.Ico (0 : ℝ) 1 := dyadic_subset_Ico hx n
    have hI_meas : MeasurableSet (I \ {x}) := measurableSet_Ico.diff (measurableSet_singleton x)
    have hbound : ∀ y ∈ I \ {x},
        ENNReal.ofReal (((4 ^ (n + 1) - 1 : ℕ) : ℝ) * Real.log 2) ≤
          ENNReal.ofReal (-Real.log ‖phi x - phi y‖) := by
      intro y hy
      refine ENNReal.ofReal_le_ofReal ?_
      have hy_Ico : y ∈ Set.Ico (0 : ℝ) 1 := hI_sub hy.1
      have hne : phi x ≠ phi y := fun h => hy.2 (phi_injOn_Ico hx hy_Ico h).symm
      have hnorm_pos : 0 < ‖phi x - phi y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
      have hnorm_eq : ‖phi x - phi y‖ = |phiRe x - phiRe y| := by
        unfold phi
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      have hnorm_le : ‖phi x - phi y‖ ≤ (1 / 2 : ℝ) ^ (4 ^ (n + 1) - 1) := by
        rw [hnorm_eq, abs_sub_comm]
        have h1 := phiRe_diff_le (dyadic_bits_eq hx n y hy.1)
        have h2 : 2 * r n = (1 / 2 : ℝ) ^ (4 ^ (n + 1) - 1) := by
          unfold r
          have hge1 : 1 ≤ 4 ^ (n + 1) := Nat.one_le_pow _ _ (by norm_num)
          have hsplit : 4 ^ (n + 1) = (4 ^ (n + 1) - 1) + 1 := by omega
          conv_lhs => rw [hsplit, pow_succ]
          ring
        linarith
      have hlog_le : Real.log ‖phi x - phi y‖ ≤ Real.log ((1 / 2 : ℝ) ^ (4 ^ (n + 1) - 1)) :=
        Real.log_le_log hnorm_pos hnorm_le
      have hlog_rhs : Real.log ((1 / 2 : ℝ) ^ (4 ^ (n + 1) - 1)) =
          -(((4 ^ (n + 1) - 1 : ℕ) : ℝ) * Real.log 2) := by
        rw [Real.log_pow, one_div, Real.log_inv]
        ring
      linarith
    have hstep1 :
        ENNReal.ofReal (((4 ^ (n + 1) - 1 : ℕ) : ℝ) * Real.log 2) * ν (I \ {x}) ≤
          ∫⁻ y, ENNReal.ofReal (-Real.log ‖phi x - phi y‖) ∂ν := by
      calc ENNReal.ofReal (((4 ^ (n + 1) - 1 : ℕ) : ℝ) * Real.log 2) * ν (I \ {x})
          = ∫⁻ _ in I \ {x}, ENNReal.ofReal (((4 ^ (n + 1) - 1 : ℕ) : ℝ) * Real.log 2) ∂ν := by
            rw [setLIntegral_const]
        _ ≤ ∫⁻ y in I \ {x}, ENNReal.ofReal (-Real.log ‖phi x - phi y‖) ∂ν :=
            setLIntegral_mono_ae' hI_meas (Filter.Eventually.of_forall hbound)
        _ ≤ ∫⁻ y, ENNReal.ofReal (-Real.log ‖phi x - phi y‖) ∂ν :=
            setLIntegral_le_lintegral _ _
    have hν_val : ν (I \ {x}) = ENNReal.ofReal (1 / (2 : ℝ) ^ n) := by
      have hsub : I \ {x} ⊆ Set.Ico (0 : ℝ) 1 := Set.Subset.trans Set.sdiff_subset hI_sub
      rw [Measure.restrict_apply' measurableSet_Ico, Set.inter_eq_left.mpr hsub]
      rw [measure_sdiff_null (measure_singleton x)]
      rw [Real.volume_Ico]
      congr 1
      have hpow : (2 : ℝ) ^ n ≠ 0 := by positivity
      field_simp
      ring
    rw [hν_val] at hstep1
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hprod :
        ENNReal.ofReal (((4 ^ (n + 1) - 1 : ℕ) : ℝ) * Real.log 2) *
          ENNReal.ofReal (1 / (2 : ℝ) ^ n) =
        ENNReal.ofReal ((((4 ^ (n + 1) - 1 : ℕ) : ℝ) * Real.log 2) * (1 / (2 : ℝ) ^ n)) := by
      rw [← ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg _) hlog2)]
    rw [hprod] at hstep1
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) hstep1
    have hpow : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hcmp := two_pow_le_four_pow_sub_one n
    have hmul : (2 : ℝ) ^ n * Real.log 2 * (2 : ℝ) ^ n ≤
        ((4 ^ (n + 1) - 1 : ℕ) : ℝ) * Real.log 2 := by
      have : (2 : ℝ) ^ n * Real.log 2 * (2 : ℝ) ^ n = ((2 : ℝ) ^ n * (2 : ℝ) ^ n) * Real.log 2 := by
        ring
      rw [this]
      exact mul_le_mul_of_nonneg_right hcmp hlog2
    calc (2 : ℝ) ^ n * Real.log 2
        = ((2 : ℝ) ^ n * Real.log 2 * (2 : ℝ) ^ n) * (1 / (2 : ℝ) ^ n) := by
          field_simp
      _ ≤ (((4 ^ (n + 1) - 1 : ℕ) : ℝ) * Real.log 2) * (1 / (2 : ℝ) ^ n) :=
          mul_le_mul_of_nonneg_right hmul (by positivity)
  by_contra hne
  set L := ∫⁻ y, ENNReal.ofReal (-Real.log ‖phi x - phi y‖) ∂ν
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨n, hn⟩ := exists_nat_gt (L.toReal / Real.log 2)
  have h2n : (n : ℝ) < (2 : ℝ) ^ n := by
    have : n < 2 ^ n := Nat.lt_two_pow_self
    exact_mod_cast this
  have hgt : L.toReal < (2 : ℝ) ^ n * Real.log 2 := by
    have h1 : L.toReal / Real.log 2 < (2 : ℝ) ^ n := lt_trans hn h2n
    exact (div_lt_iff₀ hlog2_pos).mp h1
  have hle : (2 : ℝ) ^ n * Real.log 2 ≤ L.toReal := by
    have h1 := hge n
    rw [← ENNReal.ofReal_toReal hne] at h1
    exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp h1
  linarith

end OMA.Mo363061Proof

theorem OMA.solution : type_of% @OMA.S_mo_363061.main := by
  open MeasureTheory OMA.Mo363061Proof in
  let ν : Measure ℝ := volume.restrict (Set.Ico (0 : ℝ) 1)
  let μ : Measure ℂ := Measure.map phi ν
  refine ⟨μ, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_⟩
    rw [Measure.map_apply measurable_phi MeasurableSet.univ]
    simp only [Set.preimage_univ, ν, Measure.restrict_apply_univ, Real.volume_Ico]
    norm_num
  · refine ⟨Complex.ofReal '' Set.Icc (0 : ℝ) 1,
      isCompact_Icc.image Complex.continuous_ofReal, ?_⟩
    have hmeasK : MeasurableSet (Complex.ofReal '' Set.Icc (0 : ℝ) 1) :=
      (isCompact_Icc.image Complex.continuous_ofReal).isClosed.measurableSet
    rw [Measure.map_apply measurable_phi hmeasK.compl]
    have hempty : phi ⁻¹' (Complex.ofReal '' Set.Icc (0 : ℝ) 1)ᶜ = ∅ := by
      ext x
      simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false, not_not]
      exact ⟨phiRe x, phiRe_mem_Icc x, rfl⟩
    rw [hempty, measure_empty]
  · intro z
    rw [Measure.map_apply measurable_phi (measurableSet_singleton z)]
    rw [Measure.restrict_apply' measurableSet_Ico]
    have hsub : ((phi ⁻¹' {z}) ∩ Set.Ico (0 : ℝ) 1).Subsingleton := by
      intro a ha b hb
      exact phi_injOn_Ico ha.2 hb.2 (ha.1.trans hb.1.symm)
    rcases hsub.eq_empty_or_singleton with hempty | ⟨a, ha⟩
    · rw [hempty, measure_empty]
    · rw [ha, measure_singleton]
  · set S : Set ℂ := {z : ℂ | ∫⁻ w, ENNReal.ofReal (-Real.log ‖z - w‖) ∂μ = ⊤}
    have hsub : Set.Ico (0 : ℝ) 1 ⊆ phi ⁻¹' S := fun x hx => lintegral_eq_top_of_mem_Ico hx
    have h1 : (1 : ENNReal) ≤ μ S := by
      calc (1 : ENNReal)
          = ν (Set.Ico (0 : ℝ) 1) := by
            simp only [ν, Measure.restrict_apply_self, Real.volume_Ico]
            norm_num
        _ ≤ ν (phi ⁻¹' S) := measure_mono hsub
        _ ≤ μ S := Measure.le_map_apply measurable_phi.aemeasurable S
    exact lt_of_lt_of_le zero_lt_one h1
