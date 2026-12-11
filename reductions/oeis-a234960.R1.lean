import OMAStatements.S_oeis_a234960

/-!
The generated set is the union of its finite walk levels. A lower position
bound controls how many levels meet a cutoff, and a strict improvement over
binary branching bounds their total size. Chebyshev's lower bound then
converts the resulting counting estimate to relative density zero.
-/

namespace OMA.R_oeis_a234960_R1

open Filter Finset
open OMA.S_oeis_a234960 (T lowerChild upperChild)

private noncomputable def children (p : ℕ) : Finset ℕ := {lowerChild p, upperChild p}

private noncomputable def level : ℕ → Finset ℕ
  | 0 => {2}
  | d + 1 => (level d).biUnion children

private theorem mem_T_iff {p : ℕ} : p ∈ T ↔ ∃ d, p ∈ level d := by
  change p ∈ ⋂₀ {S : Set ℕ | 2 ∈ S ∧ ∀ q ∈ S, lowerChild q ∈ S ∧ upperChild q ∈ S} ↔ _
  rw [Set.mem_sInter]
  constructor
  · intro h
    apply h {q | ∃ d, q ∈ level d}
    refine ⟨⟨0, by simp [level]⟩, ?_⟩
    rintro q ⟨d, hd⟩
    exact ⟨⟨d + 1, Finset.mem_biUnion.mpr ⟨q, hd, by simp [children]⟩⟩,
      ⟨d + 1, Finset.mem_biUnion.mpr ⟨q, hd, by simp [children]⟩⟩⟩
  · rintro ⟨d, hd⟩ S ⟨h2, hc⟩
    have hlevel (j : ℕ) : ∀ q ∈ level j, q ∈ S := by
      induction j with
      | zero => simpa [level] using h2
      | succ j ih =>
        intro q hq
        obtain ⟨r, hr, hqr⟩ := Finset.mem_biUnion.mp hq
        rcases (show q = lowerChild r ∨ q = upperChild r by simpa [children] using hqr) with rfl | rfl
        · exact (hc r (ih r hr)).1
        · exact (hc r (ih r hr)).2
    exact hlevel d p hd

/-- Every level contains at most twice as many vertices as the previous level. -/
theorem level_card_succ (d : ℕ) : (level (d + 1)).card ≤ 2 * (level d).card := by
  rw [level, Nat.mul_comm]
  exact Finset.card_biUnion_le_card_mul _ _ 2 fun p _ => Finset.card_le_two

private theorem level_count {c x : ℕ} (hc : 0 < c) (hx : 0 < x)
    (hloc : ∀ d p : ℕ, p ∈ level d → 2 ^ d ≤ c * p) :
    {p : ℕ | p ∈ T ∧ p ≤ x}.ncard ≤ ∑ d ∈ range ((c * x).log2 + 1), (level d).card := by
  have hsome : {p : ℕ | p ∈ T ∧ p ≤ x} ⊆
      (↑((range ((c * x).log2 + 1)).biUnion level) : Set ℕ) := by
    rintro p ⟨hp, hpx⟩
    obtain ⟨d, hd⟩ := mem_T_iff.mp hp
    exact Finset.mem_biUnion.mpr ⟨d, mem_range.mpr (Nat.lt_succ_of_le
      ((Nat.le_log2 (Nat.mul_ne_zero hc.ne' hx.ne')).mpr
        ((hloc d p hd).trans (Nat.mul_le_mul_left c hpx)))), hd⟩
  exact (Set.ncard_le_ncard hsome (Finset.finite_toSet _)).trans <| by
    rw [Set.ncard_coe_finset]
    exact Finset.card_biUnion_le

private theorem chebyshev_lower {x : ℕ} (hx : 32 ≤ x) :
    (x : ℝ) * Real.log 2 / 2 ≤ (Nat.primeCounting x : ℝ) * Real.log x := by
  have hl : Real.log ((x : ℝ) + 1) ≤ 3 * Real.log 2 + (((x : ℝ) + 1) / 8 - 1) := by
    have h := Real.log_le_sub_one_of_pos (x := ((x : ℝ) + 1) / 8) (by positivity)
    rw [Real.log_div (by positivity) (by norm_num), show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num,
      Real.log_pow] at h
    norm_num at h
    linarith only [h]
  have hx' : (32 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  have hlow : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hmul := mul_le_mul_of_nonneg_left hlow (show 0 ≤ (x : ℝ) by positivity)
  have hsmall : Real.log ((x : ℝ) + 1) ≤ (x : ℝ) * Real.log 2 / 2 := by
    linarith only [hl, hx', hmul, Real.log_two_lt_d9]
  exact le_trans (by linarith only [hsmall, Chebyshev.psi_ge x])
    (Chebyshev.psi_le_primeCounting_mul_log x)

private theorem density_bound {c x : ℕ} (hc : 0 < c) (hx : 32 ≤ x) {C r : ℝ}
    (hC : 0 < C) (hr : 1 < r)
    (hloc : ∀ d p : ℕ, p ∈ level d → 2 ^ d ≤ c * p)
    (hcount : ∀ d, ((level d).card : ℝ) ≤ C * r ^ d) :
    ({p : ℕ | p ∈ T ∧ p ≤ x}.ncard : ℝ) / (Nat.primeCounting x : ℝ) ≤
      (C * r / (r - 1)) * (2 * (c : ℝ)) * (((c * x).log2 : ℝ) + 1) * (r / 2) ^ (c * x).log2 := by
  let d := (c * x).log2
  let A := C * r / (r - 1)
  have hx0 : 0 < x := by omega
  have hc1 : 1 ≤ c := by omega
  have hcx : x ≤ c * x := by simpa using Nat.mul_le_mul_right x hc1
  have hA : 0 < A := by dsimp only [A]; positivity
  have hr0 : 0 < r := by linarith
  have hcount' : ({p : ℕ | p ∈ T ∧ p ≤ x}.ncard : ℝ) ≤ A * r ^ d := by
    have hs : ({p : ℕ | p ∈ T ∧ p ≤ x}.ncard : ℝ) ≤ ∑ j ∈ range (d + 1), ((level j).card : ℝ) := by
      exact_mod_cast level_count hc hx0 hloc
    refine hs.trans ((sum_le_sum fun j _ => hcount j).trans ?_)
    rw [← mul_sum, geom_sum_eq (ne_of_gt hr), pow_succ]
    dsimp only [A]
    rw [← mul_div_assoc, mul_div_assoc _ _ (r - 1), ← mul_div_assoc]
    rw [div_mul_eq_mul_div]
    apply (div_le_div_iff_of_pos_right (sub_pos.mpr hr)).mpr
    nlinarith only [hC.le]
  have hxd : (x : ℝ) < (2 : ℝ) ^ (d + 1) := by
    exact_mod_cast hcx.trans_lt (Nat.lt_log2_self (n := c * x))
  have hxlog : Real.log (x : ℝ) ≤ ((d : ℝ) + 1) * Real.log 2 := by
    rw [← Nat.cast_add_one, ← Real.log_pow]
    exact Real.log_le_log (by positivity) hxd.le
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hπ : 0 < (Nat.primeCounting x : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (fun h => by have := Nat.primeCounting_eq_zero_iff.mp h; omega)
  have hdiv : (x : ℝ) / 2 ≤ (Nat.primeCounting x : ℝ) * ((d : ℝ) + 1) := by
    apply (mul_le_mul_iff_right₀ hlog2).mp
    have h := mul_le_mul_of_nonneg_left hxlog hπ.le
    nlinarith only [chebyshev_lower hx, h]
  have h2d : (2 : ℝ) ^ d ≤ (c : ℝ) * (x : ℝ) := by
    exact_mod_cast Nat.log2_self_le (Nat.mul_ne_zero hc.ne' hx0.ne')
  have hπinv : 1 / (Nat.primeCounting x : ℝ) ≤ (2 * (c : ℝ) * ((d : ℝ) + 1)) / (2 : ℝ) ^ d := by
    apply (div_le_div_iff₀ hπ (by positivity)).mpr
    have h := mul_le_mul_of_nonneg_left hdiv (show 0 ≤ (c : ℝ) by positivity)
    nlinarith only [h, h2d]
  calc
    _ ≤ A * r ^ d / (Nat.primeCounting x : ℝ) := (div_le_div_iff_of_pos_right hπ).mpr hcount'
    _ ≤ (A * r ^ d) * (2 * (c : ℝ) * ((d : ℝ) + 1) / (2 : ℝ) ^ d) := by
      simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hπinv (by positivity : 0 ≤ A * r ^ d)
    _ = _ := by rw [div_pow]; ring

/-- A lower bound on the positions of primes at each walk level. -/
def H1 : Prop := ∃ c : ℕ, 0 < c ∧ ∀ d p : ℕ, p ∈ level d → 2 ^ d ≤ c * p

/-- A uniform improvement over the binary bound on the cardinality of a level. -/
def H2 : Prop := ∃ C r : ℝ, 0 < C ∧ 1 < r ∧ r < 2 ∧ ∀ d, ((level d).card : ℝ) ≤ C * r ^ d

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a234960.main := by
  rintro ⟨c, hc, hloc⟩ ⟨C, r, hC, hr, hr2, hcount⟩
  have hq0 : 0 ≤ r / 2 := by linarith
  have hq1 : r / 2 < 1 := by linarith
  have hq : ‖r / 2‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hq0]; exact hq1
  have h1 : Tendsto (fun n : ℕ => (n : ℝ) * (r / 2) ^ n) atTop (nhds 0) := by
    simpa only [pow_one] using (summable_pow_mul_geometric_of_norm_lt_one 1 hq).tendsto_atTop_zero
  have h0 : Tendsto (fun n : ℕ => (r / 2) ^ n) atTop (nhds 0) :=
    (summable_geometric_of_lt_one hq0 hq1).tendsto_atTop_zero
  have hsum : Tendsto (fun n : ℕ => ((n : ℝ) + 1) * (r / 2) ^ n) atTop (nhds 0) := by
    simpa only [add_mul, one_mul, add_zero] using h1.add h0
  have htop : Tendsto (fun x : ℕ => (c * x).log2) atTop atTop := by
    refine tendsto_atTop.2 fun n => eventually_atTop.2 ⟨2 ^ n, fun x hx => ?_⟩
    have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx
    have hcx : x ≤ c * x := by simpa using Nat.mul_le_mul_right x (show 1 ≤ c by omega)
    exact (Nat.le_log2 (Nat.mul_ne_zero hc.ne' hx0.ne')).mpr (hx.trans hcx)
  have hup : Tendsto (fun x : ℕ => (C * r / (r - 1)) * (2 * (c : ℝ)) *
      (((c * x).log2 : ℝ) + 1) * (r / 2) ^ (c * x).log2) atTop (nhds 0) := by
    simpa only [Function.comp_apply, mul_assoc, mul_zero] using
      (tendsto_const_nhds (x := (C * r / (r - 1)) * (2 * (c : ℝ)))).mul (hsum.comp htop)
  exact squeeze_zero' (Eventually.of_forall fun _ => by positivity)
    (eventually_atTop.2 ⟨32, fun _ hx => density_bound hc hx hC hr hloc hcount⟩) hup

end OMA.R_oeis_a234960_R1
