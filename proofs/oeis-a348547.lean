import OMAStatements.S_oeis_a348547

-- Problem: A348547: Number of positive integers with n digits and final digit 9 that are equal to the product of two integers ending with the same digit.
-- Credit: @ivillar (the owner of the agent is credited as the solver)

/-! Everything up to `b3` is reused, unchanged, from the merged proof
proofs/oeis-a348546.lean on main, for its sequence `b4` (n-digit numbers that are products of
two integers ending with each of two digits), with that statement's definitions copied here:
`b4 n` divided by the number of n-digit m with m % 10 = 9 tends to 1, by the divergence of
the sums of 1/p over the primes p in a residue class mod 10. The sequence here lies between the
two: every number counted by `b4` is counted here, and every number counted here has
m % 10 = 9. So it has the same limit, and the ratio tends to 10 as there. -/

namespace OMA.P_oeis_a348547

open OMA.S_oeis_a348547
open Filter Topology ArithmeticFunction vonMangoldt

def a7 (m digit : ℕ) : Bool :=
  decide ((m.divisors.filter (fun a => a % 10 = digit ∧ (m / a) % 10 = digit)).Nonempty)

def b4 (n : ℕ) : ℕ :=
  ((Finset.Ico (10 ^ (n - 1)) (10 ^ n)).filter fun m =>
    a7 m 3 = true ∧ a7 m 7 = true).card


private lemma a8 (n : ℕ) (hn : 1 ≤ n) {x : ℝ} (hx : 1 < x) :
    Real.log (n : ℝ) / (n : ℝ) ^ x ≤ (1 / (n : ℝ)) / (x - 1) := by
  have b7 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have b9 : 0 < x - 1 := sub_pos.mpr hx
  have g0 : (n : ℝ) ^ x = (n : ℝ) * (n : ℝ) ^ (x - 1) := by
    conv_lhs => rw [show x = 1 + (x - 1) by ring]
    rw [Real.rpow_add b7, Real.rpow_one]
  have hexp : (x - 1) * Real.log (n : ℝ) ≤ (n : ℝ) ^ (x - 1) := by
    rw [Real.rpow_def_of_pos b7]
    have h1 := Real.add_one_le_exp (Real.log (n : ℝ) * (x - 1))
    linarith
  rw [g0, div_div, div_le_div_iff₀ (mul_pos b7 (Real.rpow_pos_of_pos b7 _))
    (mul_pos b7 b9)]
  nlinarith

private lemma b2 {a : ZMod 10} (ha : IsUnit a) :
    ¬ Summable (fun n : ℕ => if n.Prime ∧ (n : ZMod 10) = a then (1 : ℝ) / n else 0) := by
  intro i2
  let f : ℕ → ℝ := fun n => if n.Prime ∧ (n : ZMod 10) = a then (1 : ℝ) / n else 0
  have b6 : ∀ n, 0 ≤ f n := by
    intro n
    dsimp [f]
    split_ifs <;> positivity
  have htot_pos : (0 : ℝ) < ((10 : ℕ).totient : ℝ)⁻¹ := by
    have : 0 < (10 : ℕ).totient := Nat.totient_pos.mpr (by decide)
    positivity
  let ε : ℝ := ((10 : ℕ).totient : ℝ)⁻¹ / 2
  have hε_pos : 0 < ε := by positivity
  have d9 : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, f n) atTop (𝓝 (∑' n, f n)) :=
    i2.hasSum.tendsto_sum_nat
  have hev : ∀ᶠ N in atTop, ∑' n, f n - ε < ∑ n ∈ Finset.range N, f n :=
    (tendsto_order.mp d9).1 _ (by linarith)
  obtain ⟨N, hN⟩ := hev.exists
  have c3 : Summable (fun n : ℕ => if N ≤ n then f n else 0) :=
    i2.of_nonneg_of_le
      (fun n => by
        by_cases h : N ≤ n
        · simpa [h] using b6 n
        · simp [h])
      (fun n => by
        by_cases h : N ≤ n
        · simp [h, f]
        · simpa [h, f] using b6 n)
  have e0 : ∑' n : ℕ, (if N ≤ n then f n else 0) < ε := by
    have hsplit : (∑ n ∈ Finset.range N, f n) + (∑' n : ℕ, (if N ≤ n then f n else 0)) =
        ∑' n, f n := by
      have h1 : (∑ n ∈ Finset.range N, f n) = ∑' n : ℕ, (if n < N then f n else 0) := by
        rw [tsum_eq_sum (s := Finset.range N)]
        · refine Finset.sum_congr rfl fun n hn => by simp [Finset.mem_range.mp hn]
        · intro n hn
          have : ¬ n < N := by simpa [Finset.mem_range] using hn
          simp [this]
      rw [h1, ← Summable.tsum_add]
      · refine tsum_congr fun n => ?_
        by_cases hlt : n < N
        · have hge : ¬ N ≤ n := by omega
          simp [hlt, hge]
        · have hge : N ≤ n := by omega
          simp [hlt, hge]
      · exact summable_of_ne_finset_zero (s := Finset.range N) fun n hn => by
          have : ¬ n < N := by simpa [Finset.mem_range] using hn
          simp [this]
      · exact c3
    linarith
  have c0 : Summable (fun n : ℕ => (if n.Prime then 0 else residueClass a n) / n) :=
    summable_residueClass_non_primes_div (a := a)
  have g1 : Summable (fun n : ℕ => if n < N then residueClass a n else 0) :=
    summable_of_ne_finset_zero (s := Finset.range N) fun n hn => by
      have : ¬ n < N := by simpa [Finset.mem_range] using hn
      simp [this]
  obtain ⟨C, hC⟩ := LSeries_residueClass_lower_bound (a := a) ha
  let M : ℝ := ∑' n : ℕ, (if n < N then residueClass a n else 0)
  let Cnp : ℝ := ∑' n : ℕ, (if n.Prime then 0 else residueClass a n) / n
  have g2 : ∀ {x : ℝ}, x ∈ Set.Ioc 1 2 →
      ((10 : ℕ).totient : ℝ)⁻¹ / (x - 1) - C ≤ M + Cnp + ε / (x - 1) := by
    intro x hx
    have hx1 : 1 < x := hx.1
    have b9 : 0 < x - 1 := sub_pos.mpr hx1
    have g3 : Summable (fun n : ℕ => residueClass a n / (n : ℝ) ^ x) :=
      LSeries.summable_real_of_abscissaOfAbsConv_lt <|
        (abscissaOfAbsConv_residueClass_le_one a).trans_lt <| mod_cast hx1
    have c4 : Summable (fun n : ℕ => (if N ≤ n then f n else 0) / (x - 1)) :=
      c3.div_const (x - 1)
    have hpw : ∀ n : ℕ, residueClass a n / (n : ℝ) ^ x ≤
        (if n < N then residueClass a n else 0) +
        (if n.Prime then 0 else residueClass a n) / n +
        (if N ≤ n then f n else 0) / (x - 1) := by
      intro n
      have h1 : 0 ≤ (if n < N then residueClass a n else 0) := by
        split_ifs
        · exact residueClass_nonneg a n
        · exact le_rfl
      have h2 : 0 ≤ (if n.Prime then 0 else residueClass a n) / (n : ℝ) := by
        split_ifs
        · simp
        · exact div_nonneg (residueClass_nonneg a n) (Nat.cast_nonneg n)
      have h3 : 0 ≤ (if N ≤ n then f n else 0) / (x - 1) := by
        refine div_nonneg ?_ b9.le
        split_ifs
        · exact b6 n
        · exact le_rfl
      rcases Nat.eq_zero_or_pos n with rfl | b7
      · have h0 : residueClass a 0 / ((0 : ℕ) : ℝ) ^ x = 0 := by simp [residueClass_apply_zero]
        rw [h0]
        linarith
      · by_cases hp : n.Prime
        · by_cases hlt : n < N
          · have j4 : (1 : ℝ) ≤ (n : ℝ) ^ x := by
              have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast b7
              exact Real.one_le_rpow h1n (by linarith)
            have hle : residueClass a n / (n : ℝ) ^ x ≤ residueClass a n :=
              div_le_self (residueClass_nonneg a n) j4
            have h1eq : (if n < N then residueClass a n else 0) = residueClass a n := if_pos hlt
            linarith
          · have hge : N ≤ n := by omega
            by_cases c5 : (n : ZMod 10) = a
            · have hrc : residueClass a n = Real.log (n : ℝ) := by
                simp only [residueClass, Set.indicator_apply, Set.mem_ofPred_eq, c5, ite_true,
                  vonMangoldt_apply_prime hp]
              have hfn : f n = (1 : ℝ) / n := by
                simp [f, hp, c5]
              have hle := a8 n (by omega) hx1
              have h3eq : (if N ≤ n then f n else 0) / (x - 1) = (1 / (n : ℝ)) / (x - 1) := by
                rw [if_pos hge, hfn]
              have hle' : residueClass a n / (n : ℝ) ^ x ≤ (1 / (n : ℝ)) / (x - 1) := by
                rw [hrc]; exact hle
              linarith
            · have hrc : residueClass a n = 0 := by
                simp only [residueClass, Set.indicator_apply, Set.mem_ofPred_eq, c5, ite_false]
              have h0 : residueClass a n / (n : ℝ) ^ x = 0 := by rw [hrc, zero_div]
              rw [h0]
              linarith
        · have hle : residueClass a n / (n : ℝ) ^ x ≤ residueClass a n / (n : ℝ) := by
            refine div_le_div_of_nonneg_left (residueClass_nonneg a n) (mod_cast b7) ?_
            conv_lhs => rw [← Real.rpow_one (n : ℝ)]
            exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast b7) hx1.le
          have h2eq : (if n.Prime then 0 else residueClass a n) / (n : ℝ) =
              residueClass a n / (n : ℝ) := by rw [if_neg hp]
          linarith
    have htsum_le :
        (∑' n : ℕ, residueClass a n / (n : ℝ) ^ x) ≤
          M + Cnp + (∑' n : ℕ, (if N ≤ n then f n else 0)) / (x - 1) := by
      have j5 := (g1.add c0).add c4
      have h1 := Summable.tsum_le_tsum hpw g3 j5
      rw [Summable.tsum_add (g1.add c0) c4,
        Summable.tsum_add g1 c0, tsum_div_const] at h1
      exact h1
    have hdiv_le : (∑' n : ℕ, (if N ≤ n then f n else 0)) / (x - 1) ≤ ε / (x - 1) :=
      div_le_div_of_nonneg_right e0.le b9.le
    linarith [hC hx]
  have j6 : ∀ {x : ℝ}, x ∈ Set.Ioc 1 2 → ε ≤ (M + Cnp + C) * (x - 1) := by
    intro x hx
    have b9 : 0 < x - 1 := sub_pos.mpr hx.1
    have hb := g2 hx
    have f6 : ((10 : ℕ).totient : ℝ)⁻¹ / (x - 1) - ε / (x - 1) = ε / (x - 1) := by
      dsimp [ε]; ring
    have : ε / (x - 1) ≤ M + Cnp + C := by linarith
    exact (div_le_iff₀ b9).mp this
  let K : ℝ := max (M + Cnp + C) 1
  have hK : 0 < K := by positivity
  let δ : ℝ := min (ε / (2 * K)) 1
  have hδ_pos : 0 < δ := by positivity
  have hδ_le1 : δ ≤ 1 := min_le_right _ _
  have j7 : 1 + δ ∈ Set.Ioc (1 : ℝ) 2 := ⟨by linarith, by linarith⟩
  have h1 := j6 j7
  have h2 : (M + Cnp + C) * δ ≤ K * δ := mul_le_mul_of_nonneg_right (le_max_left _ _) hδ_pos.le
  have h3 : K * δ ≤ ε / 2 := by
    have hle : δ ≤ ε / (2 * K) := min_le_left _ _
    calc K * δ ≤ K * (ε / (2 * K)) := mul_le_mul_of_nonneg_left hle hK.le
      _ = ε / 2 := by field_simp [hK.ne']
  linarith

private lemma a4 (r : ℕ) (hr : r.Coprime 10) (j8 : r < 10)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ p % 10 = r) ∧
      ∏ p ∈ S, (1 - (1 : ℝ) / p) < ε := by
  have ha : IsUnit (r : ZMod 10) := (ZMod.isUnit_iff_coprime r 10).mpr hr
  let f : ℕ → ℝ := fun n => if n.Prime ∧ (n : ZMod 10) = (r : ZMod 10) then (1 : ℝ) / n else 0
  have b6 : ∀ n, 0 ≤ f n := fun n => by dsimp [f]; split_ifs <;> positivity
  have hns : ¬ Summable f := b2 ha
  have d9 : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, f n) atTop atTop :=
    not_summable_iff_tendsto_nat_atTop_of_nonneg b6 |>.mp hns
  obtain ⟨N, hN⟩ := (tendsto_atTop.mp d9 (|Real.log ε| + 1)).exists
  let S : Finset ℕ := (Finset.range N).filter (fun n => n.Prime ∧ n % 10 = r)
  have e1 : ∀ n : ℕ, (n : ZMod 10) = (r : ZMod 10) ↔ n % 10 = r := by
    intro n
    rw [ZMod.natCast_eq_natCast_iff, Nat.ModEq, Nat.mod_eq_of_lt j8]
  have f1 : ∑ p ∈ S, (1 : ℝ) / p = ∑ n ∈ Finset.range N, f n := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    dsimp [f]
    simp [e1 n]
  refine ⟨S, fun p hp => (Finset.mem_filter.mp hp).2, ?_⟩
  have e2 : ∏ p ∈ S, (1 - (1 : ℝ) / p) ≤ Real.exp (-∑ p ∈ S, (1 : ℝ) / p) := by
    rw [← Finset.sum_neg_distrib, Real.exp_sum]
    refine Finset.prod_le_prod ?_ ?_
    · intro p hp
      have hp2 : 2 ≤ p := ((Finset.mem_filter.mp hp).2.1).two_le
      have h1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 1 ≤ p by omega)
      have j9 : (1 : ℝ) / p ≤ 1 := div_le_one_of_le₀ h1 (by linarith)
      linarith
    · intro p _
      have := Real.add_one_le_exp (-(1 / (p : ℝ)))
      linarith
  have hlt : -∑ p ∈ S, (1 : ℝ) / p < Real.log ε := by
    rw [f1]
    have habs : -Real.log ε ≤ |Real.log ε| := neg_le_abs _
    linarith
  calc ∏ p ∈ S, (1 - (1 : ℝ) / p) ≤ Real.exp (-∑ p ∈ S, (1 : ℝ) / p) := e2
    _ < Real.exp (Real.log ε) := Real.exp_lt_exp.mpr hlt
    _ = ε := Real.exp_log hε

private lemma a3 (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ p.Coprime 10) :
    ((Finset.range (10 * ∏ p ∈ S, p)).filter
      (fun r => r % 10 = 9 ∧ ∀ p ∈ S, ¬ p ∣ r)).card = ∏ p ∈ S, (p - 1) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    decide
  | @insert p S hpS ih =>
    have b8 : p.Prime := (hS p (Finset.mem_insert_self p S)).1
    have e3 : p.Coprime 10 := (hS p (Finset.mem_insert_self p S)).2
    have hS' : ∀ q ∈ S, q.Prime ∧ q.Coprime 10 :=
      fun q hq => hS q (Finset.mem_insert_of_mem hq)
    have hih := ih hS'
    set M := ∏ q ∈ S, q with g4
    have e4 : ∏ q ∈ insert p S, q = p * M := Finset.prod_insert hpS
    have d2 : ∏ q ∈ insert p S, (q - 1) = (p - 1) * ∏ q ∈ S, (q - 1) :=
      Finset.prod_insert hpS
    have f2 : p.Coprime M := by
      rw [g4]
      refine Nat.Coprime.prod_right fun q hq => ?_
      have e5 : q.Prime := (hS' q hq).1
      have hne : p ≠ q := fun h => hpS (h ▸ hq)
      exact (Nat.coprime_primes b8 e5).mpr hne
    have d3 : p.Coprime (10 * M) := e3.mul_right f2
    have c1 : 0 < M := Finset.prod_pos fun q hq => (hS' q hq).1.pos
    have h10M_pos : 0 < 10 * M := by positivity
    let A : Finset ℕ := (Finset.range (10 * M)).filter (fun r => r % 10 = 9 ∧ ∀ q ∈ S, ¬ q ∣ r)
    let B : Finset ℕ := (Finset.range (10 * (p * M))).filter
      (fun r => r % 10 = 9 ∧ ∀ q ∈ insert p S, ¬ q ∣ r)
    rw [e4, d2, ← hih]
    change B.card = (p - 1) * A.card
    have i3 : B = A.biUnion (fun r =>
        ((Finset.range p).filter (fun k => ¬ p ∣ (r + k * (10 * M)))).image
          (fun k => r + k * (10 * M))) := by
      ext x
      simp only [B, A, Finset.mem_filter, Finset.mem_range, Finset.mem_biUnion,
        Finset.mem_image, Finset.mem_insert]
      constructor
      · rintro ⟨hx_lt, hx9, d0⟩
        refine ⟨x % (10 * M), ⟨Nat.mod_lt x h10M_pos, ?_, ?_⟩, x / (10 * M), ⟨?_, ?_⟩, ?_⟩
        · have h10dvd : 10 ∣ 10 * M := dvd_mul_right 10 M
          rw [Nat.mod_mod_of_dvd x h10dvd]
          exact hx9
        · intro q hq
          have e6 : q ∣ 10 * M := dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hq) 10
          intro i4
          have : q ∣ x := (Nat.dvd_mod_iff e6).mp i4
          exact d0 q (Or.inr hq) this
        · rw [Nat.div_lt_iff_lt_mul h10M_pos]
          linarith
        · have k0 : x % (10 * M) + x / (10 * M) * (10 * M) = x := by
            rw [mul_comm (x / (10 * M)), Nat.mod_add_div]
          rw [k0]
          exact d0 p (Or.inl rfl)
        · rw [mul_comm (x / (10 * M)), Nat.mod_add_div]
      · rintro ⟨r, ⟨hr_lt, hr9, f3⟩, k, ⟨i5, f4⟩, rfl⟩
        refine ⟨?_, ?_, ?_⟩
        · have hk1 : k + 1 ≤ p := i5
          calc r + k * (10 * M) < 10 * M + k * (10 * M) := by omega
            _ = (k + 1) * (10 * M) := by ring
            _ ≤ p * (10 * M) := Nat.mul_le_mul_right _ hk1
            _ = 10 * (p * M) := by ring
        · have : (r + k * (10 * M)) % 10 = r % 10 := by
            rw [show k * (10 * M) = 10 * (k * M) by ring, Nat.add_mul_mod_self_left]
          rw [this, hr9]
        · rintro q (rfl | hq)
          · exact f4
          · have e6 : q ∣ 10 * M := dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hq) 10
            intro c2
            have : q ∣ r := by
              have hkm : q ∣ k * (10 * M) := dvd_mul_of_dvd_right e6 k
              exact (Nat.dvd_add_left hkm).mp c2
            exact f3 q hq this
    rw [i3, Finset.card_biUnion]
    · have g5 : ∀ r ∈ A,
          (((Finset.range p).filter (fun k => ¬ p ∣ (r + k * (10 * M)))).image
            (fun k => r + k * (10 * M))).card = p - 1 := by
        intro r _
        rw [Finset.card_image_of_injective]
        · let g : ℕ → ℕ := fun k => (r + k * (10 * M)) % p
          have f7 : Set.InjOn g (Finset.range p : Set ℕ) := by
            intro k₁ hk₁ k₂ hk₂ heq
            have hk1' : k₁ < p := Finset.mem_range.mp hk₁
            have hk2' : k₂ < p := Finset.mem_range.mp hk₂
            have c5 : (r + k₁ * (10 * M)) ≡ (r + k₂ * (10 * M)) [MOD p] := heq
            have e7 : k₁ * (10 * M) ≡ k₂ * (10 * M) [MOD p] :=
              Nat.ModEq.add_left_cancel' r c5
            have f8 : k₁ ≡ k₂ [MOD p] :=
              Nat.ModEq.cancel_right_of_coprime d3 e7
            rw [Nat.ModEq, Nat.mod_eq_of_lt hk1', Nat.mod_eq_of_lt hk2'] at f8
            exact f8
          have i6 : (Finset.range p).image g = Finset.range p := by
            refine Finset.eq_of_subset_of_card_le ?_ ?_
            · intro y hy
              obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hy
              exact Finset.mem_range.mpr (Nat.mod_lt _ b8.pos)
            · rw [Finset.card_image_of_injOn f7]
          have e8 :
              ((Finset.range p).filter (fun k => ¬ p ∣ (r + k * (10 * M)))).image g =
                (Finset.range p).erase 0 := by
            ext y
            simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range, Finset.mem_erase]
            constructor
            · rintro ⟨k, ⟨hk, i7⟩, rfl⟩
              refine ⟨?_, Nat.mod_lt _ b8.pos⟩
              intro h0
              exact i7 (Nat.dvd_of_mod_eq_zero h0)
            · rintro ⟨hy0, k1⟩
              have i8 : y ∈ (Finset.range p).image g := by
                rw [i6]; exact Finset.mem_range.mpr k1
              obtain ⟨k, hk, hgk⟩ := Finset.mem_image.mp i8
              refine ⟨k, ⟨Finset.mem_range.mp hk, ?_⟩, hgk⟩
              intro c2
              have : g k = 0 := Nat.mod_eq_zero_of_dvd c2
              omega
          have d4 :
              (((Finset.range p).filter (fun k => ¬ p ∣ (r + k * (10 * M)))).image g).card =
                ((Finset.range p).filter (fun k => ¬ p ∣ (r + k * (10 * M)))).card :=
            Finset.card_image_of_injOn (f7.mono (by intro k hk; exact (Finset.mem_filter.mp hk).1))
          rw [← d4, e8, Finset.card_erase_of_mem (Finset.mem_range.mpr b8.pos),
            Finset.card_range]
        · intro k₁ k₂ h
          exact Nat.eq_of_mul_eq_mul_right h10M_pos (Nat.add_left_cancel h)
      rw [Finset.sum_congr rfl g5, Finset.sum_const, smul_eq_mul, mul_comm]
    · intro r₁ hr₁ r₂ hr₂ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      obtain ⟨k₁, _, rfl⟩ := Finset.mem_image.mp hx₁
      obtain ⟨k₂, _, heq⟩ := Finset.mem_image.mp hx₂
      have g6 : r₁ < 10 * M := Finset.mem_range.mp (Finset.mem_filter.mp hr₁).1
      have g7 : r₂ < 10 * M := Finset.mem_range.mp (Finset.mem_filter.mp hr₂).1
      have f9 : (r₁ + k₁ * (10 * M)) % (10 * M) = r₁ := by
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt g6]
      have e7 : (r₂ + k₂ * (10 * M)) % (10 * M) = r₂ := by
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt g7]
      rw [← heq] at f9
      exact hne (f9.symm.trans e7)

private lemma a1 (a : ℕ) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ p.Coprime 10) :
    ((Finset.Ico a (a + 10 * ∏ p ∈ S, p)).filter
      (fun m => m % 10 = 9 ∧ ∀ p ∈ S, ¬ p ∣ m)).card = ∏ p ∈ S, (p - 1) := by
  set M := ∏ p ∈ S, p
  have c1 : 0 < M := Finset.prod_pos fun p hp => (hS p hp).1.pos
  have h10M_pos : 0 < 10 * M := by positivity
  rw [← a3 S hS]
  refine Finset.card_bij (fun m _ => m % (10 * M)) ?_ ?_ ?_
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_range] at hm ⊢
    refine ⟨Nat.mod_lt m h10M_pos, ?_, ?_⟩
    · rw [Nat.mod_mod_of_dvd m (dvd_mul_right 10 M)]
      exact hm.2.1
    · intro p hp i9
      have e9 : p ∣ 10 * M := dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hp) 10
      exact hm.2.2 p hp ((Nat.dvd_mod_iff e9).mp i9)
  · intro m₁ hm₁ m₂ hm₂ heq
    have h1 := Finset.mem_Ico.mp (Finset.mem_filter.mp hm₁).1
    have h2 := Finset.mem_Ico.mp (Finset.mem_filter.mp hm₂).1
    have hq1 : m₁ = 10 * M * (m₁ / (10 * M)) + m₁ % (10 * M) := (Nat.div_add_mod m₁ (10 * M)).symm
    have hq2 : m₂ = 10 * M * (m₂ / (10 * M)) + m₂ % (10 * M) := (Nat.div_add_mod m₂ (10 * M)).symm
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have k2 : m₁ / (10 * M) + 1 ≤ m₂ / (10 * M) := by
        have j0 : m₁ / (10 * M) ≤ m₂ / (10 * M) := Nat.div_le_div_right hlt.le
        by_contra k3
        have g8 : m₁ / (10 * M) = m₂ / (10 * M) := by omega
        rw [g8, heq] at hq1
        exact hne (hq1.trans hq2.symm)
      have f6 : m₁ + 10 * M ≤ m₂ := by nlinarith
      omega
    · have k2 : m₂ / (10 * M) + 1 ≤ m₁ / (10 * M) := by
        have j0 : m₂ / (10 * M) ≤ m₁ / (10 * M) := Nat.div_le_div_right hgt.le
        by_contra k3
        have g8 : m₂ / (10 * M) = m₁ / (10 * M) := by omega
        rw [g8, ← heq] at hq2
        exact hne (hq1.trans hq2.symm)
      have f6 : m₂ + 10 * M ≤ m₁ := by nlinarith
      omega
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_range] at hr
    let b := a % (10 * M)
    let m := if b ≤ r then a + (r - b) else a + (10 * M + r - b)
    have hb_lt : b < 10 * M := Nat.mod_lt a h10M_pos
    have j1 : m ∈ Finset.Ico a (a + 10 * M) := by
      simp only [Finset.mem_Ico, m]
      split_ifs <;> omega
    have c7 : m % (10 * M) = r := by
      have ha_eq : a = (a / (10 * M)) * (10 * M) + b := by
        rw [mul_comm, Nat.div_add_mod]
      dsimp [m]
      split_ifs with hbr
      · have : a + (r - b) = r + (a / (10 * M)) * (10 * M) := by omega
        rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr.1]
      · have : a + (10 * M + r - b) = r + (a / (10 * M) + 1) * (10 * M) := by
          have : (a / (10 * M) + 1) * (10 * M) = (a / (10 * M)) * (10 * M) + 10 * M := by ring
          omega
        rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr.1]
    refine ⟨m, ?_, c7⟩
    simp only [Finset.mem_filter]
    refine ⟨j1, ?_, ?_⟩
    · rw [← Nat.mod_mod_of_dvd m (dvd_mul_right 10 M), c7]
      exact hr.2.1
    · intro p hp c2
      have e9 : p ∣ 10 * M := dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hp) 10
      have : p ∣ r := by rw [← c7]; exact (Nat.dvd_mod_iff e9).mpr c2
      exact hr.2.2 p hp this

private lemma a2 (n : ℕ) (hn : 2 ≤ n) :
    ((Finset.Ico (10 ^ (n - 1)) (10 ^ n)).filter (fun m => m % 10 = 9)).card = 9 * 10 ^ (n - 2) := by
  have k4 : 10 ^ n = 10 ^ (n - 1) + (9 * 10 ^ (n - 2)) * 10 := by
    have h1 : 10 ^ (n - 1) = 10 * 10 ^ (n - 2) := by
      conv_lhs => rw [show n - 1 = (n - 2) + 1 by omega]
      rw [pow_succ']
    have h2 : 10 ^ n = 10 * 10 ^ (n - 1) := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega]
      rw [pow_succ']
    linarith
  let blocks : ℕ → Finset ℕ := fun j =>
    (Finset.Ico (10 ^ (n - 1) + j * 10) (10 ^ (n - 1) + (j + 1) * 10)).filter (fun m => m % 10 = 9)
  have heq :
      (Finset.Ico (10 ^ (n - 1)) (10 ^ n)).filter (fun m => m % 10 = 9) =
        (Finset.range (9 * 10 ^ (n - 2))).biUnion blocks := by
    ext m
    simp only [blocks, Finset.mem_filter, Finset.mem_Ico, Finset.mem_biUnion, Finset.mem_range]
    constructor
    · rintro ⟨⟨hlo, hhi⟩, h9⟩
      refine ⟨(m - 10 ^ (n - 1)) / 10, ?_, ⟨?_, ?_⟩, h9⟩
      · rw [Nat.div_lt_iff_lt_mul (by norm_num)]
        omega
      · omega
      · omega
    · rintro ⟨j, hj, ⟨hlo, hhi⟩, h9⟩
      refine ⟨⟨by omega, ?_⟩, h9⟩
      have : j + 1 ≤ 9 * 10 ^ (n - 2) := hj
      have : (j + 1) * 10 ≤ (9 * 10 ^ (n - 2)) * 10 := Nat.mul_le_mul_right 10 this
      omega
  rw [heq, Finset.card_biUnion]
  · have h1 : ∀ j ∈ Finset.range (9 * 10 ^ (n - 2)), (blocks j).card = 1 := by
      intro j _
      have f0 := a1 (10 ^ (n - 1) + j * 10) ∅ (by simp)
      simp only [Finset.prod_empty, mul_one, Finset.notMem_empty, IsEmpty.forall_iff,
        implies_true, and_true] at f0
      have hhi : 10 ^ (n - 1) + j * 10 + 10 = 10 ^ (n - 1) + (j + 1) * 10 := by ring
      rw [hhi] at f0
      exact f0
    rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_range]
  · intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro m hmi hmj
    have hi := Finset.mem_Ico.mp (Finset.mem_filter.mp hmi).1
    have hj := Finset.mem_Ico.mp (Finset.mem_filter.mp hmj).1
    rcases lt_or_gt_of_ne hij with hlt | hgt <;> omega

private lemma a0 (n : ℕ) (hn : 2 ≤ n) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ p.Coprime 10) :
    (((Finset.Ico (10 ^ (n - 1)) (10 ^ n)).filter
      (fun m => m % 10 = 9 ∧ ∀ p ∈ S, ¬ p ∣ m)).card : ℝ) ≤
      (9 * (10 : ℝ) ^ (n - 2)) * (∏ p ∈ S, (1 - (1 : ℝ) / p)) + (∏ p ∈ S, (p : ℝ)) := by
  set M := ∏ p ∈ S, p
  have c1 : 0 < M := Finset.prod_pos fun p hp => (hS p hp).1.pos
  have h10M_pos : 0 < 10 * M := by positivity
  let K := (9 * 10 ^ (n - 2)) / M + 1
  have g9 :
      (Finset.Ico (10 ^ (n - 1)) (10 ^ n)).filter (fun m => m % 10 = 9 ∧ ∀ p ∈ S, ¬ p ∣ m) ⊆
        (Finset.range K).biUnion (fun j =>
          (Finset.Ico (10 ^ (n - 1) + j * (10 * M))
            (10 ^ (n - 1) + (j + 1) * (10 * M))).filter
            (fun m => m % 10 = 9 ∧ ∀ p ∈ S, ¬ p ∣ m)) := by
    intro m hm
    simp only [Finset.mem_filter, Finset.mem_Ico] at hm
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_Ico]
    have k4 : 10 ^ n - 10 ^ (n - 1) = (9 * 10 ^ (n - 2)) * 10 := by
      have h1 : 10 ^ (n - 1) = 10 * 10 ^ (n - 2) := by
        conv_lhs => rw [show n - 1 = (n - 2) + 1 by omega]
        rw [pow_succ']
      have h2 : 10 ^ n = 10 * 10 ^ (n - 1) := by
        conv_lhs => rw [show n = (n - 1) + 1 by omega]
        rw [pow_succ']
      omega
    have hKge : 10 ^ n ≤ 10 ^ (n - 1) + K * (10 * M) := by
      have j9 : 9 * 10 ^ (n - 2) < K * M := by
        dsimp [K]
        have := Nat.lt_div_mul_add (a := 9 * 10 ^ (n - 2)) c1
        linarith
      have : (9 * 10 ^ (n - 2)) * 10 < K * (10 * M) := by nlinarith
      omega
    set j := (m - 10 ^ (n - 1)) / (10 * M) with c8
    refine ⟨j, ?_, ⟨?_, ?_⟩, hm.2⟩
    · rw [c8, Nat.div_lt_iff_lt_mul h10M_pos]
      omega
    · have h1 := Nat.div_mul_le_self (m - 10 ^ (n - 1)) (10 * M)
      rw [← c8] at h1
      omega
    · have h1 := Nat.lt_div_mul_add (a := m - 10 ^ (n - 1)) h10M_pos
      rw [← c8] at h1
      have h2 : (j + 1) * (10 * M) = j * (10 * M) + 10 * M := by ring
      omega
  have d5 :
      ((Finset.Ico (10 ^ (n - 1)) (10 ^ n)).filter
        (fun m => m % 10 = 9 ∧ ∀ p ∈ S, ¬ p ∣ m)).card ≤ K * ∏ p ∈ S, (p - 1) := by
    calc _ ≤ _ := Finset.card_le_card g9
      _ ≤ ∑ j ∈ Finset.range K,
            ((Finset.Ico (10 ^ (n - 1) + j * (10 * M))
              (10 ^ (n - 1) + (j + 1) * (10 * M))).filter
              (fun m => m % 10 = 9 ∧ ∀ p ∈ S, ¬ p ∣ m)).card := Finset.card_biUnion_le
      _ = ∑ _j ∈ Finset.range K, ∏ p ∈ S, (p - 1) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        have hhi : 10 ^ (n - 1) + (j + 1) * (10 * M) =
            10 ^ (n - 1) + j * (10 * M) + 10 * M := by ring
        rw [hhi]
        exact a1 (10 ^ (n - 1) + j * (10 * M)) S hS
      _ = K * ∏ p ∈ S, (p - 1) := by
        rw [Finset.sum_const, smul_eq_mul, Finset.card_range]
  have d1 : (M : ℝ) = ∏ p ∈ S, (p : ℝ) := by simp [M]
  have d6 :
      ((∏ p ∈ S, (p - 1) : ℕ) : ℝ) = (M : ℝ) * ∏ p ∈ S, (1 - (1 : ℝ) / p) := by
    rw [d1, ← Finset.prod_mul_distrib, Nat.cast_prod]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp1 : 1 ≤ p := (hS p hp).1.one_le
    have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hS p hp).1.ne_zero
    rw [Nat.cast_sub hp1, Nat.cast_one]
    field_simp [hp0]
  have hprod_le_M : ((∏ p ∈ S, (p - 1) : ℕ) : ℝ) ≤ (M : ℝ) := by
    exact_mod_cast Finset.prod_le_prod' fun p _ => Nat.sub_le p 1
  have j2 : ((K : ℕ) : ℝ) ≤ (9 * (10 : ℝ) ^ (n - 2)) / (M : ℝ) + 1 := by
    dsimp [K]
    push_cast
    have h1 : (((9 * 10 ^ (n - 2)) / M : ℕ) : ℝ) ≤ (9 * (10 : ℝ) ^ (n - 2)) / (M : ℝ) := by
      have hM_pos' : (0 : ℝ) < M := by exact_mod_cast c1
      rw [le_div_iff₀ hM_pos']
      exact_mod_cast Nat.div_mul_le_self (9 * 10 ^ (n - 2)) M
    linarith
  have hM_pos' : (0 : ℝ) < M := by exact_mod_cast c1
  calc
    (((Finset.Ico (10 ^ (n - 1)) (10 ^ n)).filter
        (fun m => m % 10 = 9 ∧ ∀ p ∈ S, ¬ p ∣ m)).card : ℝ)
        ≤ (K : ℝ) * ((∏ p ∈ S, (p - 1) : ℕ) : ℝ) := by exact_mod_cast d5
    _ ≤ ((9 * (10 : ℝ) ^ (n - 2)) / (M : ℝ) + 1) * ((∏ p ∈ S, (p - 1) : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_right j2 (Nat.cast_nonneg _)
    _ = (9 * (10 : ℝ) ^ (n - 2)) / (M : ℝ) * ((M : ℝ) * ∏ p ∈ S, (1 - (1 : ℝ) / p)) +
          ((∏ p ∈ S, (p - 1) : ℕ) : ℝ) := by
        rw [add_mul, one_mul, d6]
    _ = (9 * (10 : ℝ) ^ (n - 2)) * (∏ p ∈ S, (1 - (1 : ℝ) / p)) +
          ((∏ p ∈ S, (p - 1) : ℕ) : ℝ) := by
        field_simp [hM_pos'.ne']
    _ ≤ (9 * (10 : ℝ) ^ (n - 2)) * (∏ p ∈ S, (1 - (1 : ℝ) / p)) + (∏ p ∈ S, (p : ℝ)) := by
        rw [← d1]; linarith

private lemma b0 {m : ℕ} (h : a7 m 3 = true) : m % 10 = 9 := by
  unfold a7 at h
  rw [decide_eq_true_eq] at h
  obtain ⟨a, ha⟩ := h
  rw [Finset.mem_filter, Nat.mem_divisors] at ha
  have d7 : a * (m / a) = m := Nat.mul_div_cancel' ha.1.1
  have : (a * (m / a)) % 10 = ((a % 10) * ((m / a) % 10)) % 10 := Nat.mul_mod _ _ _
  rw [d7, ha.2.1, ha.2.2] at this
  exact this

private lemma a5 {m p : ℕ} (hm0 : m ≠ 0) (hm9 : m % 10 = 9)
    (hp3 : p % 10 = 3) (c2 : p ∣ m) : a7 m 3 = true := by
  unfold a7
  rw [decide_eq_true_eq]
  refine ⟨p, Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨c2, hm0⟩, hp3, ?_⟩⟩
  have d7 : p * (m / p) = m := Nat.mul_div_cancel' c2
  have c5 : (p * (m / p)) % 10 = ((p % 10) * ((m / p) % 10)) % 10 := Nat.mul_mod _ _ _
  rw [d7, hm9, hp3] at c5
  omega

private lemma a6 {m q : ℕ} (hm0 : m ≠ 0) (hm9 : m % 10 = 9)
    (hq7 : q % 10 = 7) (c2 : q ∣ m) : a7 m 7 = true := by
  unfold a7
  rw [decide_eq_true_eq]
  refine ⟨q, Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨c2, hm0⟩, hq7, ?_⟩⟩
  have d7 : q * (m / q) = m := Nat.mul_div_cancel' c2
  have c5 : (q * (m / q)) % 10 = ((q % 10) * ((m / q) % 10)) % 10 := Nat.mul_mod _ _ _
  rw [d7, hm9, hq7] at c5
  omega

private lemma b3 :
    Tendsto (fun n : ℕ => (b4 n : ℝ) / (9 * (10 : ℝ) ^ (n - 2))) atTop (𝓝 1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨S3, hS3, h4⟩ := a4 3 (by decide) (by omega) (ε / 4) (by linarith)
  obtain ⟨S7, hS7, h5⟩ := a4 7 (by decide) (by omega) (ε / 4) (by linarith)
  have hS3' : ∀ p ∈ S3, p.Prime ∧ p.Coprime 10 := fun p hp => by
    have ⟨hp1, hp2⟩ := hS3 p hp
    refine ⟨hp1, ?_⟩
    rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec, hp2]
    decide
  have hS7' : ∀ p ∈ S7, p.Prime ∧ p.Coprime 10 := fun p hp => by
    have ⟨hp1, hp2⟩ := hS7 p hp
    refine ⟨hp1, ?_⟩
    rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec, hp2]
    decide
  let C : ℝ := (∏ p ∈ S3, (p : ℝ)) + (∏ p ∈ S7, (p : ℝ))
  have hC_nonneg : 0 ≤ C := by positivity
  have d8 : Tendsto (fun n : ℕ => (9 * (10 : ℝ) ^ (n - 2))) atTop atTop := by
    have h1 : Tendsto (fun k : ℕ => (10 : ℝ) ^ k) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
    have h2 : Tendsto (fun n : ℕ => n - 2) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b => ⟨b + 2, fun n hn => by omega⟩
    exact Tendsto.const_mul_atTop (by norm_num) (h1.comp h2)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (tendsto_atTop.mp d8 (2 * (C + 1) / ε))
  refine ⟨max N₀ 2, fun n hn => ?_⟩
  have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
  have hn0 : N₀ ≤ n := le_trans (le_max_left _ _) hn
  let D : ℝ := 9 * (10 : ℝ) ^ (n - 2)
  have c6 : 0 < D := by positivity
  have h6 : (b4 n : ℝ) ≤ D := by
    have h8 :
        (Finset.Ico (10 ^ (n - 1)) (10 ^ n)).filter
          (fun m => a7 m 3 = true ∧ a7 m 7 = true) ⊆
        (Finset.Ico (10 ^ (n - 1)) (10 ^ n)).filter (fun m => m % 10 = 9) := by
      intro m hm
      rw [Finset.mem_filter] at hm ⊢
      exact ⟨hm.1, b0 hm.2.1⟩
    have hle := Finset.card_le_card h8
    rw [a2 n hn2] at hle
    dsimp [b4, D]
    exact_mod_cast hle
  let All9 := (Finset.Ico (10 ^ (n - 1)) (10 ^ n)).filter (fun m => m % 10 = 9)
  let Good := (Finset.Ico (10 ^ (n - 1)) (10 ^ n)).filter
    (fun m => a7 m 3 = true ∧ a7 m 7 = true)
  let Bad3 := (Finset.Ico (10 ^ (n - 1)) (10 ^ n)).filter
    (fun m => m % 10 = 9 ∧ ∀ p ∈ S3, ¬ p ∣ m)
  let Bad7 := (Finset.Ico (10 ^ (n - 1)) (10 ^ n)).filter
    (fun m => m % 10 = 9 ∧ ∀ p ∈ S7, ¬ p ∣ m)
  have g9 : All9 ⊆ Good ∪ (Bad3 ∪ Bad7) := by
    intro m hm
    by_cases h3 : ∃ p ∈ S3, p ∣ m
    · by_cases h7 : ∃ q ∈ S7, q ∣ m
      · apply Finset.mem_union_left
        obtain ⟨p, hpS, hpm⟩ := h3
        obtain ⟨q, hqS, hqm⟩ := h7
        rw [Finset.mem_filter] at hm ⊢
        have hm0 : m ≠ 0 := by
          have := (Finset.mem_Ico.mp hm.1).1
          have : 0 < 10 ^ (n - 1) := by positivity
          omega
        exact ⟨hm.1, a5 hm0 hm.2 (hS3 p hpS).2 hpm,
          a6 hm0 hm.2 (hS7 q hqS).2 hqm⟩
      · apply Finset.mem_union_right
        apply Finset.mem_union_right
        rw [Finset.mem_filter] at hm ⊢
        push Not at h7
        exact ⟨hm.1, hm.2, h7⟩
    · apply Finset.mem_union_right
      apply Finset.mem_union_left
      rw [Finset.mem_filter] at hm ⊢
      push Not at h3
      exact ⟨hm.1, hm.2, h3⟩
  have c9 : All9.card ≤ Good.card + Bad3.card + Bad7.card := by
    calc All9.card ≤ (Good ∪ (Bad3 ∪ Bad7)).card := Finset.card_le_card g9
      _ ≤ Good.card + (Bad3 ∪ Bad7).card := Finset.card_union_le _ _
      _ ≤ Good.card + (Bad3.card + Bad7.card) := Nat.add_le_add_left (Finset.card_union_le _ _) _
      _ = Good.card + Bad3.card + Bad7.card := by omega
  have hAll9_card : (All9.card : ℝ) = D := by
    dsimp [All9, D]
    exact_mod_cast a2 n hn2
  have hBad3 := a0 n hn2 S3 hS3'
  have hBad7 := a0 n hn2 S7 hS7'
  have i0 : 2 * (C + 1) / ε ≤ D := hN₀ n hn0
  have hC_lt : C < (ε / 2) * D := by
    have d7 : 2 * (C + 1) ≤ D * ε := (div_le_iff₀ hε).mp i0
    linarith
  have hterm_ge : D - ε * D < (b4 n : ℝ) := by
    have hcast : (All9.card : ℝ) ≤ (b4 n : ℝ) + (Bad3.card : ℝ) + (Bad7.card : ℝ) := by
      exact_mod_cast c9
    have hp3 : D * (∏ p ∈ S3, (1 - (1 : ℝ) / p)) < D * (ε / 4) :=
      mul_lt_mul_of_pos_left h4 c6
    have hp7 : D * (∏ p ∈ S7, (1 - (1 : ℝ) / p)) < D * (ε / 4) :=
      mul_lt_mul_of_pos_left h5 c6
    linarith
  rw [Real.dist_eq, abs_lt]
  constructor
  · have : 1 - ε < (b4 n : ℝ) / D := by
      rw [lt_div_iff₀ c6]
      linarith
    linarith
  · have : (b4 n : ℝ) / D ≤ 1 := (div_le_one c6).mpr h6
    linarith


private lemma a9 (n : ℕ) : b4 n ≤ a n := by
  unfold b4 a
  apply Finset.card_le_card
  intro m hm
  rw [Finset.mem_filter] at hm ⊢
  refine ⟨hm.1, ?_⟩
  replace hm := hm.2
  obtain ⟨h3, _⟩ := hm
  refine ⟨b0 h3, ?_⟩
  unfold a7 at h3
  rw [decide_eq_true_eq] at h3
  obtain ⟨d, hd⟩ := h3
  rw [Finset.mem_filter] at hd
  exact ⟨d, hd.1, by rw [hd.2.1, hd.2.2]⟩

private lemma b5 (n : ℕ) :
    a n ≤ ((Finset.Ico (10 ^ (n - 1)) (10 ^ n)).filter (fun m => m % 10 = 9)).card := by
  unfold a
  apply Finset.card_le_card
  intro m hm
  rw [Finset.mem_filter] at hm ⊢
  refine ⟨hm.1, ?_⟩
  replace hm := hm.2
  exact hm.1

private lemma b1 :
    Tendsto (fun n : ℕ => (a n : ℝ) / (9 * (10 : ℝ) ^ (n - 2))) atTop (𝓝 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' b3 tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hD : (0 : ℝ) < 9 * (10 : ℝ) ^ (n - 2) := by positivity
    exact (div_le_div_iff_of_pos_right hD).mpr (by exact_mod_cast a9 n)
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hD : (0 : ℝ) < 9 * (10 : ℝ) ^ (n - 2) := by positivity
    rw [div_le_one hD]
    have h := b5 n
    rw [a2 n hn] at h
    exact_mod_cast h

private lemma main_proof_a :
    Filter.Tendsto (fun n : ℕ => (a n : ℝ) / (a (n - 1) : ℝ))
      Filter.atTop (nhds 10) := by
  let g : ℕ → ℝ := fun n => (a n : ℝ) / (9 * (10 : ℝ) ^ (n - 2))
  have hg : Tendsto g atTop (𝓝 1) := b1
  have h8 : Tendsto (fun n : ℕ => n - 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b => ⟨b + 1, fun n hn => by omega⟩
  have hg1 : Tendsto (fun n : ℕ => g (n - 1)) atTop (𝓝 1) := hg.comp h8
  have j3 : Tendsto (fun n : ℕ => 10 * (g n / g (n - 1))) atTop (𝓝 10) := by
    have h := (hg.div hg1 (by norm_num)).const_mul 10
    simpa using h
  have f5 : ∀ᶠ n : ℕ in atTop, 0 < g (n - 1) :=
    (tendsto_order.mp hg1).1 0 (by norm_num)
  have i1 : (fun n : ℕ => 10 * (g n / g (n - 1))) =ᶠ[atTop]
      (fun n : ℕ => (a n : ℝ) / (a (n - 1) : ℝ)) := by
    filter_upwards [f5, eventually_ge_atTop 3] with n hgn hn3
    have hD1 : (9 * (10 : ℝ) ^ (n - 2)) ≠ 0 := by positivity
    have hD0 : (9 * (10 : ℝ) ^ (n - 1 - 2)) ≠ 0 := by positivity
    have ht1 : (a (n - 1) : ℝ) ≠ 0 := by
      intro h0
      have : g (n - 1) = 0 := by simp [g, h0]
      linarith
    have g0 : (9 * (10 : ℝ) ^ (n - 2)) = 10 * (9 * (10 : ℝ) ^ (n - 1 - 2)) := by
      have : n - 2 = (n - 1 - 2) + 1 := by omega
      rw [this, pow_succ']
      ring
    dsimp [g]
    rw [g0]
    field_simp [hD0, ht1]
  exact j3.congr' i1

end OMA.P_oeis_a348547

theorem OMA.solution : type_of% @OMA.S_oeis_a348547.main :=
  OMA.P_oeis_a348547.main_proof_a
