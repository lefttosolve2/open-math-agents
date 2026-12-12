import OMAStatements.S_oeis_a364837

/-!
Source: https://oeis.org/A364837
Credit: @max-otc

Reflection symmetry and balance between sibling dyadic bins in the left
half suffice to determine the limiting distribution. Reflection transfers
the balance to the right half. Dyadic approximation then treats the
non-dyadic logarithmic endpoints of each decimal digit interval.
-/

namespace OMA.R_oeis_a364837_R1

open Filter Classical
open scoped Topology

private theorem dyadic_grid (F : ℕ → ℝ → ℝ)
    (hzero : ∀ n, F n 0 = 0) (hone : ∀ᶠ n in atTop, F n 1 = 1)
    (hreflect : ∀ m k : ℕ, k ≤ 2 ^ m →
      Tendsto (fun n => F n ((k : ℝ) / 2 ^ m) + F n (1 - (k : ℝ) / 2 ^ m)) atTop (𝓝 1))
    (hbalance : ∀ m k : ℕ, 2 * (k + 1) ≤ 2 ^ m →
      Tendsto (fun n => 2 * F n ((2 * (k : ℝ) + 1) / 2 ^ (m + 1)) -
        F n ((k : ℝ) / 2 ^ m) - F n (((k : ℝ) + 1) / 2 ^ m)) atTop (𝓝 0)) :
    ∀ m k : ℕ, k ≤ 2 ^ m → Tendsto (fun n => F n ((k : ℝ) / 2 ^ m)) atTop (𝓝 ((k : ℝ) / 2 ^ m)) := by
  intro m
  induction m with
  | zero =>
    intro k hk
    have hk' : k = 0 ∨ k = 1 := by norm_num at hk; omega
    rcases hk' with rfl | rfl
    · simp [hzero]
    · simp only [pow_zero, Nat.cast_one, div_one]
      exact tendsto_const_nhds.congr' (hone.mono fun _ h => h.symm)
  | succ m ih =>
    have hD : (0 : ℝ) < 2 ^ m := by positivity
    have hD' : (2 : ℝ) ^ m ≠ 0 := hD.ne'
    have hnorm : ∀ k : ℕ, ((2 * k : ℕ) : ℝ) / 2 ^ (m + 1) = (k : ℝ) / 2 ^ m := by
      intro k
      push_cast
      rw [pow_succ]
      field_simp
      <;> ring
    have hleft (k : ℕ) (hk : 2 * (k + 1) ≤ 2 ^ m) :
        Tendsto (fun n => F n (((2 * k + 1 : ℕ) : ℝ) / 2 ^ (m + 1))) atTop
          (𝓝 (((2 * k + 1 : ℕ) : ℝ) / 2 ^ (m + 1))) := by
      have h₀ := ih k (by omega)
      have h₁ := ih (k + 1) (by omega)
      have hb := hbalance m k hk
      have hl := (hb.add (h₀.add h₁)).div_const 2
      push_cast at hl ⊢
      convert hl using 2
      · ring
      · rw [pow_succ]
        field_simp
        <;> ring
    intro k hk
    rw [pow_succ] at hk
    have hcases : k = 2 * (k / 2) ∨ k = 2 * (k / 2) + 1 := by omega
    rcases hcases with heven | hodd
    · have hk' : k / 2 ≤ 2 ^ m := by omega
      have he : (k : ℝ) / 2 ^ (m + 1) = ((k / 2 : ℕ) : ℝ) / 2 ^ m := by
        convert hnorm (k / 2) using 2 <;> exact_mod_cast heven
      rw [he]
      exact ih _ hk'
    · rcases lt_trichotomy k (2 ^ m) with hlt | hmid | hgt
      · have hk' : 2 * (k / 2 + 1) ≤ 2 ^ m := by omega
        have he : (k : ℝ) / 2 ^ (m + 1) = ((2 * (k / 2) + 1 : ℕ) : ℝ) / 2 ^ (m + 1) := by
          exact congrArg (fun x : ℕ => (x : ℝ) / 2 ^ (m + 1)) hodd
        rw [he]
        exact hleft _ hk'
      · have hval : (k : ℝ) / 2 ^ (m + 1) = 1 / 2 := by
          rw [hmid]
          push_cast
          rw [pow_succ]
          field_simp
        have href := hreflect (m + 1) k (by simpa only [pow_succ] using hk)
        rw [hval, show 1 - (1 / 2 : ℝ) = 1 / 2 by norm_num] at href
        rw [hval]
        convert href.div_const 2 using 2 <;> ring
      · let j := 2 ^ m * 2 - k
        have hjodd : j = 2 * (j / 2) + 1 := by dsimp only [j]; omega
        have hj' : 2 * (j / 2 + 1) ≤ 2 ^ m := by dsimp only [j] at hjodd ⊢; omega
        have hjlim := hleft (j / 2) hj'
        rw [← hjodd] at hjlim
        have hsum : (j : ℝ) / 2 ^ (m + 1) = 1 - (k : ℝ) / 2 ^ (m + 1) := by
          dsimp only [j]
          rw [Nat.cast_sub hk]
          push_cast
          rw [pow_succ]
          field_simp
          <;> ring
        rw [hsum] at hjlim
        have href := hreflect (m + 1) k (by simpa only [pow_succ] using hk)
        have hout := href.sub hjlim
        convert hout using 2 <;> ring

private theorem extend_dyadic (F : ℕ → ℝ → ℝ) (hmono : ∀ n, Monotone (F n))
    (hgrid : ∀ m k : ℕ, k ≤ 2 ^ m →
      Tendsto (fun n => F n ((k : ℝ) / 2 ^ m)) atTop (𝓝 ((k : ℝ) / 2 ^ m)))
    (hone : ∀ᶠ n in atTop, F n 1 = 1) (x : ℝ) (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) :
    Tendsto (fun n => F n x) atTop (𝓝 x) := by
  rcases hx₁.eq_or_lt with rfl | hx₁
  · exact tendsto_const_nhds.congr' (hone.mono fun _ h => h.symm)
  refine Metric.tendsto_nhds.2 (fun ε hε => ?_)
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  obtain ⟨m, hm⟩ := (hpow.eventually (gt_mem_nhds (show 0 < ε / 2 by positivity))).exists
  rw [div_pow, one_pow] at hm
  let D : ℝ := 2 ^ m
  have hD : 0 < D := by dsimp only [D]; positivity
  let k := ⌊x * D⌋₊
  have hxD : 0 ≤ x * D := mul_nonneg hx₀ hD.le
  have hkl : (k : ℝ) ≤ x * D := Nat.floor_le hxD
  have hku : x * D < (k : ℝ) + 1 := Nat.lt_floor_add_one (x * D)
  have hkD : k + 1 ≤ 2 ^ m := by
    have hklt : (k : ℝ) < (2 : ℝ) ^ m := hkl.trans_lt (by change x * D < D; nlinarith)
    have hk' : k < (2 : ℕ) ^ m := by exact_mod_cast hklt
    omega
  have hlo : (k : ℝ) / D ≤ x := (div_le_iff₀ hD).2 hkl
  have hhi : x ≤ (((k + 1 : ℕ) : ℝ) / D) := by
    apply (le_div_iff₀ hD).2
    exact hku.le.trans (by push_cast; rfl)
  have hw : (((k + 1 : ℕ) : ℝ) / D) - (k : ℝ) / D < ε / 2 := by
    push_cast
    rw [← sub_div]
    simpa only [add_sub_cancel_left] using hm
  filter_upwards [Metric.tendsto_nhds.1 (hgrid m k (by omega)) (ε / 2) (by positivity),
    Metric.tendsto_nhds.1 (hgrid m (k + 1) hkD) (ε / 2) (by positivity)] with n hn₀ hn₁
  simp only [Real.dist_eq, abs_lt] at hn₀ hn₁ ⊢
  have hf₀ := hmono n hlo
  have hf₁ := hmono n hhi
  exact ⟨by linarith only [hn₀.1, hf₀, hw, hhi], by linarith only [hn₁.2, hf₁, hw, hlo]⟩

private theorem digit_iff_phase {n d : ℕ} (hd : 1 ≤ d) :
    OMA.S_oeis_a364837.a n = d ↔
      Real.logb 10 (d : ℝ) ≤ Int.fract ((2 : ℝ) ^ n * Real.logb 10 2) ∧
      Int.fract ((2 : ℝ) ^ n * Real.logb 10 2) < Real.logb 10 ((d : ℝ) + 1) := by
  let A : ℕ := 2 ^ (2 ^ n)
  let k := Nat.log 10 A
  have hA : 0 < A := by dsimp only [A]; positivity
  have hk : 0 < (10 : ℕ) ^ k := by positivity
  have hA' : 0 < (A : ℝ) := by exact_mod_cast hA
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hten : (1 : ℝ) < 10 := by norm_num
  have hlog : Real.logb 10 (A : ℝ) = (2 : ℝ) ^ n * Real.logb 10 2 := by
    dsimp only [A]
    push_cast
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using Real.logb_pow 10 2 (2 ^ n)
  have hfloor : (k : ℝ) = (⌊Real.logb 10 (A : ℝ)⌋ : ℤ) := by
    rw [← natCast_floor_eq_intCast_floor (Real.logb_nonneg hten (by exact_mod_cast hA))]
    exact_mod_cast (Real.natFloor_logb_natCast 10 A).symm
  have hphase : Int.fract ((2 : ℝ) ^ n * Real.logb 10 2) = Real.logb 10 (A : ℝ) - k := by
    rw [← hlog, Int.fract, hfloor]
  have hlogs (z : ℝ) (hz : 0 < z) : Real.logb 10 (z * (10 : ℝ) ^ k) = Real.logb 10 z + k := by
    rw [Real.logb_mul hz.ne' (by positivity), Real.logb_pow, Real.logb_self_eq_one hten, mul_one]
  change A / 10 ^ k = d ↔ _
  rw [show A / 10 ^ k = d ↔ d ≤ A / 10 ^ k ∧ A / 10 ^ k < d + 1 by omega,
    Nat.le_div_iff_mul_le hk, Nat.div_lt_iff_lt_mul hk, hphase]
  have h₀ : d * 10 ^ k ≤ A ↔ Real.logb 10 (d : ℝ) ≤ Real.logb 10 (A : ℝ) - k := by
    rw [le_sub_iff_add_le, ← hlogs (d : ℝ) hd', Real.logb_le_logb hten (by positivity) hA']
    exact_mod_cast Iff.rfl
  have h₁ : A < (d + 1) * 10 ^ k ↔ Real.logb 10 (A : ℝ) - k < Real.logb 10 ((d : ℝ) + 1) := by
    rw [sub_lt_iff_lt_add, ← hlogs ((d : ℝ) + 1) (by positivity), Real.logb_lt_logb_iff hten hA' (by positivity)]
    exact_mod_cast Iff.rfl
  exact and_congr h₀ h₁

/-- At every dyadic threshold, the two reflected cumulative frequencies
have asymptotic sum one. -/
def H1 : Prop :=
  let F := fun (N : ℕ) (x : ℝ) => (((Finset.range N).filter (fun n =>
    Int.fract ((2 : ℝ) ^ n * Real.logb 10 2) < x)).card : ℝ) / N
  ∀ m k : ℕ, k ≤ 2 ^ m →
    Tendsto (fun N => F N ((k : ℝ) / 2 ^ m) + F N (1 - (k : ℝ) / 2 ^ m)) atTop (𝓝 1)

/-- Each dyadic interval lying in the lower half has asymptotically equal
empirical frequencies in its two children. -/
def H2 : Prop :=
  let F := fun (N : ℕ) (x : ℝ) => (((Finset.range N).filter (fun n =>
    Int.fract ((2 : ℝ) ^ n * Real.logb 10 2) < x)).card : ℝ) / N
  ∀ m k : ℕ, 2 * (k + 1) ≤ 2 ^ m →
    Tendsto (fun N => 2 * F N ((2 * (k : ℝ) + 1) / 2 ^ (m + 1)) -
      F N ((k : ℝ) / 2 ^ m) - F N (((k : ℝ) + 1) / 2 ^ m)) atTop (𝓝 0)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a364837.main := by
  intro h₁ h₂ d hd h9
  let f := fun n : ℕ => Int.fract ((2 : ℝ) ^ n * Real.logb 10 2)
  let F := fun (N : ℕ) (x : ℝ) => (((Finset.range N).filter (fun n => f n < x)).card : ℝ) / N
  let lo := Real.logb 10 (d : ℝ)
  let hi := Real.logb 10 ((d : ℝ) + 1)
  have hten : (1 : ℝ) < 10 := by norm_num
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h9' : (d : ℝ) ≤ 9 := by exact_mod_cast h9
  have hlo : 0 ≤ lo := Real.logb_nonneg hten hd'
  have hlt : lo < hi := Real.logb_lt_logb hten (by linarith) (by linarith)
  have hhi : hi ≤ 1 := by
    rw [← Real.logb_self_eq_one hten]
    exact Real.logb_le_logb_of_le hten (by linarith) (by linarith)
  have hzero (N : ℕ) : F N 0 = 0 := by
    have hn (n : ℕ) : ¬ f n < 0 := not_lt_of_ge (Int.fract_nonneg _)
    simp [F, hn]
  have hone : ∀ᶠ N in atTop, F N 1 = 1 := by
    filter_upwards [eventually_ne_atTop (0 : ℕ)] with N hN
    have hn (n : ℕ) : f n < 1 := Int.fract_lt_one _
    have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN
    simp [F, hn, hN']
  have hmono (N : ℕ) : Monotone (F N) := by
    intro x y hxy
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
    exact_mod_cast (Finset.card_le_card (by
      intro n hn
      rw [Finset.mem_filter] at hn ⊢
      exact ⟨hn.1, hn.2.trans_le hxy⟩ :
      (Finset.range N).filter (fun n => f n < x) ⊆ (Finset.range N).filter (fun n => f n < y)))
  have hgrid := dyadic_grid F hzero hone h₁ h₂
  have hL := extend_dyadic F hmono hgrid hone lo hlo (hlt.le.trans hhi)
  have hH := extend_dyadic F hmono hgrid hone hi (hlo.trans hlt.le) hhi
  have hfin : hi - lo = Real.logb 10 (1 + 1 / (d : ℝ)) := by
    dsimp only [hi, lo]
    rw [← Real.logb_div (by linarith : (d : ℝ) + 1 ≠ 0) (by linarith : (d : ℝ) ≠ 0)]
    congr 1
    field_simp
    <;> ring
  rw [← hfin]
  refine (hH.sub hL).congr (fun N => ?_)
  let S := (Finset.range N).filter (fun n => f n < hi)
  have hLow : S.filter (fun n => f n < lo) = (Finset.range N).filter (fun n => f n < lo) := by
    ext n
    simp only [S, Finset.mem_filter]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.trans hlt⟩, h.2⟩⟩
  have hDigit : S.filter (fun n => ¬ f n < lo) =
      (Finset.range N).filter (fun n => OMA.S_oeis_a364837.a n = d) := by
    ext n
    simp only [S, Finset.mem_filter, not_lt, digit_iff_phase hd]
    change ((_ ∧ f n < hi) ∧ lo ≤ f n) ↔ (_ ∧ lo ≤ f n ∧ f n < hi)
    tauto
  have hc := Finset.card_filter_add_card_filter_not (s := S) (fun n => f n < lo)
  rw [hLow, hDigit] at hc
  have hc' := congrArg (fun x : ℕ => (x : ℝ)) hc
  push_cast at hc'
  change (S.card : ℝ) / N - _ = _
  rw [← sub_div]
  congr 1
  linarith only [hc']

end OMA.R_oeis_a364837_R1
