import OMAStatements.S_oeis_a207433

namespace OMA.A207433Proof

open OMA.S_oeis_a207433
open PowerSeries

/-! ### Part 1: Vanishing order and basic power series lemmas -/

private def Vanish (k : ℕ) (f : PowerSeries ℚ) : Prop :=
  ∀ d < k, coeff d f = 0

private lemma Vanish.zero (f : PowerSeries ℚ) : Vanish 0 f :=
  fun _ h => absurd h (Nat.not_lt_zero _)

private lemma Vanish.mono {k m : ℕ} (hkm : k ≤ m) {f : PowerSeries ℚ} (hf : Vanish m f) :
    Vanish k f :=
  fun d hd => hf d (lt_of_lt_of_le hd hkm)

private lemma Vanish.add {k : ℕ} {f g : PowerSeries ℚ} (hf : Vanish k f) (hg : Vanish k g) :
    Vanish k (f + g) := by
  intro d hd; rw [map_add, hf d hd, hg d hd, add_zero]

private lemma Vanish.sub {k : ℕ} {f g : PowerSeries ℚ} (hf : Vanish k f) (hg : Vanish k g) :
    Vanish k (f - g) := by
  intro d hd; rw [map_sub, hf d hd, hg d hd, sub_zero]

private lemma Vanish.neg {k : ℕ} {f : PowerSeries ℚ} (hf : Vanish k f) :
    Vanish k (-f) := by
  intro d hd; rw [map_neg, hf d hd, neg_zero]

private lemma Vanish.mul {k m : ℕ} {f g : PowerSeries ℚ} (hf : Vanish k f) (hg : Vanish m g) :
    Vanish (k + m) (f * g) := by
  intro d hd
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun p hp => ?_
  have hsum : p.1 + p.2 = d := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  by_cases h1 : p.1 < k
  · rw [hf p.1 h1, zero_mul]
  · rw [hg p.2 (by omega), mul_zero]

private lemma vanish_one_of_constantCoeff {f : PowerSeries ℚ} (h : constantCoeff f = 0) :
    Vanish 1 f := by
  intro d hd
  have : d = 0 := by omega
  subst this
  rwa [coeff_zero_eq_constantCoeff]

private lemma vanish_prod_of_one {ι : Type*} (s : Finset ι) (f : ι → PowerSeries ℚ)
    (hf : ∀ i ∈ s, Vanish 1 (f i)) : Vanish s.card (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [Vanish.zero]
  | insert a s ha ih =>
    rw [Finset.card_insert_of_notMem ha, Finset.prod_insert ha, Nat.add_comm]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma coeff_eq_of_vanish_sub {N : ℕ} {f g : PowerSeries ℚ}
    (h : Vanish (N + 1) (f - g)) : coeff N f = coeff N g := by
  have h0 := h N (Nat.lt_succ_self N)
  rw [map_sub] at h0
  linarith

private lemma ps_mul_inv_eq_one {u : PowerSeries ℚ} (hu : constantCoeff u = 1) :
    u * u⁻¹ = 1 :=
  PowerSeries.mul_inv_cancel u (by rw [hu]; norm_num)

private lemma ps_inv_mul_eq_one {u : PowerSeries ℚ} (hu : constantCoeff u = 1) :
    u⁻¹ * u = 1 := by
  rw [mul_comm]; exact ps_mul_inv_eq_one hu

private lemma constantCoeff_inv_eq_one {u : PowerSeries ℚ} (hu : constantCoeff u = 1) :
    constantCoeff u⁻¹ = 1 := by
  have h := congr_arg constantCoeff (ps_mul_inv_eq_one hu)
  rw [map_mul, map_one, hu, one_mul] at h
  exact h

private lemma ps_inv_unique {u v : PowerSeries ℚ} (hu : constantCoeff u = 1) (huv : u * v = 1) :
    u⁻¹ = v := by
  calc u⁻¹ = u⁻¹ * (u * v) := by rw [huv, mul_one]
    _ = (u⁻¹ * u) * v := by ring
    _ = v := by rw [ps_inv_mul_eq_one hu, one_mul]

private lemma ps_inv_inv {u : PowerSeries ℚ} (hu : constantCoeff u = 1) :
    (u⁻¹)⁻¹ = u :=
  ps_inv_unique (constantCoeff_inv_eq_one hu) (ps_inv_mul_eq_one hu)

private lemma ps_inv_mul {u v : PowerSeries ℚ} (hu : constantCoeff u = 1) (hv : constantCoeff v = 1) :
    (u * v)⁻¹ = u⁻¹ * v⁻¹ := by
  refine ps_inv_unique (by rw [map_mul, hu, hv, mul_one]) ?_
  calc (u * v) * (u⁻¹ * v⁻¹) = (u * u⁻¹) * (v * v⁻¹) := by ring
    _ = 1 := by rw [ps_mul_inv_eq_one hu, ps_mul_inv_eq_one hv, mul_one]

/-! ### Part 2: Uniqueness for 1-step `q`-difference recurrences modulo `X^(N+1)` -/

private lemma unique_of_rec {N : ℕ} (r : PowerSeries ℚ) (hr : constantCoeff r = 1)
    (c f g : PowerSeries ℚ → PowerSeries ℚ)
    (hc : ∀ u, constantCoeff u = 1 → Vanish 1 (c u))
    (hf : ∀ u, constantCoeff u = 1 → Vanish (N + 1) (f u - (1 + c u * f (u * r))))
    (hg : ∀ u, constantCoeff u = 1 → Vanish (N + 1) (g u - (1 + c u * g (u * r)))) :
    ∀ M ≤ N + 1, ∀ u, constantCoeff u = 1 → Vanish M (f u - g u) := by
  intro M
  induction M with
  | zero => intro _ u _; exact Vanish.zero _
  | succ M ih =>
    intro hM u hu
    have hur : constantCoeff (u * r) = 1 := by rw [map_mul, hu, hr, mul_one]
    have h1 : Vanish (M + 1) (f u - (1 + c u * f (u * r))) := (hf u hu).mono hM
    have h2 : Vanish (M + 1) (g u - (1 + c u * g (u * r))) := (hg u hu).mono hM
    have h3 : Vanish (1 + M) (c u * (f (u * r) - g (u * r))) :=
      (hc u hu).mul (ih (by omega) (u * r) hur)
    have h3' : Vanish (M + 1) (c u * (f (u * r) - g (u * r))) := by
      rwa [Nat.add_comm] at h3
    have hid : f u - g u =
        (f u - (1 + c u * f (u * r))) - (g u - (1 + c u * g (u * r))) +
          c u * (f (u * r) - g (u * r)) := by ring
    rw [hid]
    exact (h1.sub h2).add h3'

/-! ### Part 3: `q`-Pochhammer symbol and its basic identities -/

private noncomputable def poch (a r : PowerSeries ℚ) (m : ℕ) : PowerSeries ℚ :=
  ∏ k ∈ Finset.range m, (1 - a * r ^ k)

private lemma poch_zero (a r : PowerSeries ℚ) : poch a r 0 = 1 := by
  simp [poch]

private lemma poch_succ (a r : PowerSeries ℚ) (m : ℕ) :
    poch a r (m + 1) = poch a r m * (1 - a * r ^ m) := by
  simp [poch, Finset.prod_range_succ]

private lemma poch_succ' (a r : PowerSeries ℚ) (m : ℕ) :
    poch a r (m + 1) = (1 - a) * poch (a * r) r m := by
  unfold poch
  rw [Finset.prod_range_succ', pow_zero, mul_one, mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [pow_succ', mul_assoc]

private lemma poch_mul_neg (p : PowerSeries ℚ) (m : ℕ) :
    poch p p m * poch (-p) p m = poch (p ^ 2) (p ^ 2) m := by
  unfold poch
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ => ?_
  have hpow : p ^ 2 * (p ^ 2) ^ k = (p * p ^ k) ^ 2 := by
    rw [← pow_mul, mul_pow, ← pow_mul]; ring
  rw [hpow]; ring

private lemma vanish_poch {a r : PowerSeries ℚ} (ha : constantCoeff a = 1)
    (hr : constantCoeff r = 1) (m : ℕ) : Vanish m (poch a r m) := by
  have h := vanish_prod_of_one (Finset.range m) (fun k => 1 - a * r ^ k) fun k _ => by
    refine vanish_one_of_constantCoeff ?_
    rw [map_sub, map_one, map_mul, map_pow, ha, hr, one_pow, mul_one, sub_self]
  rwa [Finset.card_range] at h

/-! ### Part 4: Step 1 (`A = B` modulo `X^(N+1)`) -/

private noncomputable def A (N : ℕ) (q_ : PowerSeries ℚ) (u : PowerSeries ℚ) : PowerSeries ℚ :=
  ∑ m ∈ Finset.range (N + 1), ∏ k ∈ Finset.range m, (u⁻¹ * q_ ^ k - 1)

private noncomputable def B (N : ℕ) (p : PowerSeries ℚ) (u : PowerSeries ℚ) : PowerSeries ℚ :=
  ∑ m ∈ Finset.range (N + 1), u * p ^ m * poch u p m * poch (-p) p m

private lemma A_rec (N : ℕ) {q_ : PowerSeries ℚ} (hq : constantCoeff q_ = 1)
    {u : PowerSeries ℚ} (hu : constantCoeff u = 1) :
    Vanish (N + 1) (A N q_ u - (1 + (u⁻¹ - 1) * A N q_ (u * q_⁻¹))) := by
  set p := q_⁻¹
  have hp : constantCoeff p = 1 := constantCoeff_inv_eq_one hq
  have hup_inv : (u * p)⁻¹ = u⁻¹ * q_ := by
    rw [ps_inv_mul hu hp, ps_inv_inv hq]
  have hprod : ∀ m : ℕ, (u⁻¹ - 1) * ∏ k ∈ Finset.range m, ((u * p)⁻¹ * q_ ^ k - 1) =
      ∏ k ∈ Finset.range (m + 1), (u⁻¹ * q_ ^ k - 1) := by
    intro m
    rw [Finset.prod_range_succ', pow_zero, mul_one, mul_comm]
    congr 1
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [hup_inv, pow_succ', mul_assoc]
  have hdiff : A N q_ u - (1 + (u⁻¹ - 1) * A N q_ (u * p)) =
      -((u⁻¹ - 1) * ∏ k ∈ Finset.range N, ((u * p)⁻¹ * q_ ^ k - 1)) := by
    unfold A
    conv_lhs =>
      arg 1
      rw [Finset.sum_range_succ']
    conv_lhs =>
      arg 2; arg 2
      rw [Finset.mul_sum, Finset.sum_range_succ]
    simp only [Finset.range_zero, Finset.prod_empty]
    have hsum : ∑ m ∈ Finset.range N, (u⁻¹ - 1) * ∏ k ∈ Finset.range m, ((u * p)⁻¹ * q_ ^ k - 1) =
        ∑ m ∈ Finset.range N, ∏ k ∈ Finset.range (m + 1), (u⁻¹ * q_ ^ k - 1) :=
      Finset.sum_congr rfl fun m _ => hprod m
    rw [hsum]; ring
  rw [hdiff]
  refine Vanish.neg ?_
  have hc1 : Vanish 1 (u⁻¹ - 1) := vanish_one_of_constantCoeff (by
    rw [map_sub, map_one, constantCoeff_inv_eq_one hu, sub_self])
  have hcN : Vanish N (∏ k ∈ Finset.range N, ((u * p)⁻¹ * q_ ^ k - 1)) := by
    have h := vanish_prod_of_one (Finset.range N) (fun k => (u * p)⁻¹ * q_ ^ k - 1) fun k _ => by
      refine vanish_one_of_constantCoeff ?_
      rw [map_sub, map_one, map_mul, map_pow, hup_inv, map_mul, constantCoeff_inv_eq_one hu, hq,
        one_mul, one_pow, mul_one, sub_self]
    rwa [Finset.card_range] at h
  have := hc1.mul hcN
  rwa [Nat.add_comm] at this

private lemma B_tel (N : ℕ) (p u : PowerSeries ℚ) (hu : constantCoeff u = 1) :
    B N p u - (1 + (u⁻¹ - 1) * B N p (u * p)) = -(poch u p (N + 1) * poch (-p) p (N + 1)) := by
  have hu_inv : u⁻¹ * u = 1 := ps_inv_mul_eq_one hu
  induction N with
  | zero =>
    simp only [B, Finset.range_one, Finset.sum_singleton, pow_zero, mul_one, poch_zero,
      poch_succ, Nat.zero_add]
    calc u - (1 + (u⁻¹ - 1) * (u * p))
        = u - 1 - (u⁻¹ * u) * p + u * p := by ring
      _ = u - 1 - p + u * p := by rw [hu_inv, one_mul]
      _ = -(1 * (1 - u) * (1 * (1 - -p))) := by ring
  | succ N ih =>
    have hsplit : ∀ v : PowerSeries ℚ, B (N + 1) p v =
        B N p v + v * p ^ (N + 1) * poch v p (N + 1) * poch (-p) p (N + 1) := by
      intro v; unfold B; rw [Finset.sum_range_succ]
    rw [hsplit u, hsplit (u * p)]
    have hstep :
        u * p ^ (N + 1) * poch u p (N + 1) * poch (-p) p (N + 1) -
          (u⁻¹ - 1) * (u * p * p ^ (N + 1) * poch (u * p) p (N + 1) * poch (-p) p (N + 1)) =
        poch u p (N + 1) * poch (-p) p (N + 1) - poch u p (N + 2) * poch (-p) p (N + 2) := by
      have h1 : (u⁻¹ - 1) * (u * p) = (1 - u) * p := by
        calc (u⁻¹ - 1) * (u * p) = (u⁻¹ * u) * p - u * p := by ring
          _ = (1 - u) * p := by rw [hu_inv]; ring
      have h2 : (1 - u) * poch (u * p) p (N + 1) = poch u p (N + 1) * (1 - u * p ^ (N + 1)) := by
        rw [← poch_succ', poch_succ]
      rw [poch_succ u p (N + 1), poch_succ (-p) p (N + 1)]
      calc u * p ^ (N + 1) * poch u p (N + 1) * poch (-p) p (N + 1) -
            (u⁻¹ - 1) * (u * p * p ^ (N + 1) * poch (u * p) p (N + 1) * poch (-p) p (N + 1))
          = u * p ^ (N + 1) * poch u p (N + 1) * poch (-p) p (N + 1) -
            ((u⁻¹ - 1) * (u * p)) * p ^ (N + 1) * poch (u * p) p (N + 1) * poch (-p) p (N + 1) := by ring
        _ = u * p ^ (N + 1) * poch u p (N + 1) * poch (-p) p (N + 1) -
            p * p ^ (N + 1) * ((1 - u) * poch (u * p) p (N + 1)) * poch (-p) p (N + 1) := by
            rw [h1]; ring
        _ = u * p ^ (N + 1) * poch u p (N + 1) * poch (-p) p (N + 1) -
            p * p ^ (N + 1) * (poch u p (N + 1) * (1 - u * p ^ (N + 1))) * poch (-p) p (N + 1) := by
            rw [h2]
        _ = poch u p (N + 1) * poch (-p) p (N + 1) -
            poch u p (N + 1) * (1 - u * p ^ (N + 1)) * (poch (-p) p (N + 1) * (1 - -p * p ^ (N + 1))) := by
            ring
    calc B N p u + u * p ^ (N + 1) * poch u p (N + 1) * poch (-p) p (N + 1) -
          (1 + (u⁻¹ - 1) * (B N p (u * p) + u * p * p ^ (N + 1) * poch (u * p) p (N + 1) * poch (-p) p (N + 1)))
        = (B N p u - (1 + (u⁻¹ - 1) * B N p (u * p))) +
          (u * p ^ (N + 1) * poch u p (N + 1) * poch (-p) p (N + 1) -
            (u⁻¹ - 1) * (u * p * p ^ (N + 1) * poch (u * p) p (N + 1) * poch (-p) p (N + 1))) := by ring
      _ = -(poch u p (N + 1) * poch (-p) p (N + 1)) +
          (poch u p (N + 1) * poch (-p) p (N + 1) - poch u p (N + 2) * poch (-p) p (N + 2)) := by
          rw [ih, hstep]
      _ = -(poch u p (N + 2) * poch (-p) p (N + 2)) := by ring

private lemma A_eq_B (N : ℕ) {q_ : PowerSeries ℚ} (hq : constantCoeff q_ = 1) :
    Vanish (N + 1) (A N q_ q_⁻¹ - B N q_⁻¹ q_⁻¹) := by
  set p := q_⁻¹
  have hp : constantCoeff p = 1 := constantCoeff_inv_eq_one hq
  refine unique_of_rec p hp (fun u => u⁻¹ - 1) (A N q_) (B N p) ?_ ?_ ?_ (N + 1) (le_refl _) p hp
  · intro u hu
    exact vanish_one_of_constantCoeff (by rw [map_sub, map_one, constantCoeff_inv_eq_one hu, sub_self])
  · intro u hu
    exact A_rec N hq hu
  · intro u hu
    rw [B_tel N p u hu]
    refine Vanish.neg ?_
    have h := (vanish_poch hu hp (N + 1)).mul (Vanish.zero (poch (-p) p (N + 1)))
    rwa [add_zero] at h

/-! ### Part 5: Step 2 (`L(Q/a) = R(a)` modulo `X^(N+1)`) -/

private noncomputable def L (N : ℕ) (Q b : PowerSeries ℚ) : PowerSeries ℚ :=
  ∑ m ∈ Finset.range (N + 1), b ^ (m + 1) * poch Q Q m

private noncomputable def R (N : ℕ) (Q a : PowerSeries ℚ) : PowerSeries ℚ :=
  ∑ m ∈ Finset.range (N + 1), poch a Q m

private lemma L_tel (N : ℕ) (Q b : PowerSeries ℚ) (hb : constantCoeff b = 1) :
    L N Q (b * Q) - (1 + (1 - b⁻¹) * L N Q b) = -(b ^ (N + 1) * poch Q Q (N + 1)) := by
  have hbi : b⁻¹ * b = 1 := ps_inv_mul_eq_one hb
  have hsub : L N Q b - L N Q (b * Q) = b⁻¹ * L N Q b - 1 + b ^ (N + 1) * poch Q Q (N + 1) := by
    unfold L
    rw [← Finset.sum_sub_distrib]
    have hterm : ∑ m ∈ Finset.range (N + 1), (b ^ (m + 1) * poch Q Q m - (b * Q) ^ (m + 1) * poch Q Q m) =
        ∑ m ∈ Finset.range (N + 1), b ^ (m + 1) * poch Q Q (m + 1) := by
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [poch_succ, mul_pow, pow_succ']
      ring
    rw [hterm]
    have hshift : b⁻¹ * ∑ m ∈ Finset.range (N + 1), b ^ (m + 1) * poch Q Q m =
        1 + ∑ m ∈ Finset.range N, b ^ (m + 1) * poch Q Q (m + 1) := by
      rw [Finset.sum_range_succ', pow_one, poch_zero, mul_one, mul_add, hbi, Finset.mul_sum, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [pow_succ']
      calc b⁻¹ * (b * b ^ (m + 1) * poch Q Q (m + 1))
          = (b⁻¹ * b) * (b ^ (m + 1) * poch Q Q (m + 1)) := by ring
        _ = b ^ (m + 1) * poch Q Q (m + 1) := by rw [hbi, one_mul]
    rw [Finset.sum_range_succ, hshift]
    ring
  linear_combination -hsub

private lemma L_eq_R (N : ℕ) {Q : PowerSeries ℚ} (hQ : constantCoeff Q = 1)
    {a : PowerSeries ℚ} (ha : constantCoeff a = 1) :
    Vanish (N + 1) (L N Q (Q * a⁻¹) - R N Q a) := by
  refine unique_of_rec Q hQ (fun u => 1 - u) (fun u => L N Q (Q * u⁻¹)) (R N Q) ?_ ?_ ?_
    (N + 1) (le_refl _) a ha
  · intro u hu
    exact vanish_one_of_constantCoeff (by rw [map_sub, map_one, hu, sub_self])
  · intro u hu
    have hui : constantCoeff u⁻¹ = 1 := constantCoeff_inv_eq_one hu
    have hmul : Q * (u * Q)⁻¹ = u⁻¹ := by
      rw [ps_inv_mul hu hQ]
      calc Q * (u⁻¹ * Q⁻¹) = (Q * Q⁻¹) * u⁻¹ := by ring
        _ = u⁻¹ := by rw [ps_mul_inv_eq_one hQ, one_mul]
    have htel := L_tel N Q u⁻¹ hui
    rw [ps_inv_inv hu, mul_comm u⁻¹ Q] at htel
    rw [hmul, htel]
    refine Vanish.neg ?_
    have h := (Vanish.zero (u⁻¹ ^ (N + 1))).mul (vanish_poch hQ hQ (N + 1))
    rwa [Nat.zero_add] at h
  · intro u hu
    have hdiff : R N Q u - (1 + (1 - u) * R N Q (u * Q)) = -((1 - u) * poch (u * Q) Q N) := by
      have h1 : R N Q u = (∑ m ∈ Finset.range N, poch u Q (m + 1)) + 1 := by
        unfold R; rw [Finset.sum_range_succ', poch_zero]
      have h2 : (1 - u) * R N Q (u * Q) =
          (∑ m ∈ Finset.range N, (1 - u) * poch (u * Q) Q m) + (1 - u) * poch (u * Q) Q N := by
        unfold R; rw [Finset.mul_sum, Finset.sum_range_succ]
      have hsum : ∑ m ∈ Finset.range N, (1 - u) * poch (u * Q) Q m =
          ∑ m ∈ Finset.range N, poch u Q (m + 1) :=
        Finset.sum_congr rfl fun m _ => (poch_succ' u Q m).symm
      rw [h1, h2, hsum]; ring
    rw [hdiff]
    refine Vanish.neg ?_
    have hc1 : Vanish 1 (1 - u) := vanish_one_of_constantCoeff (by rw [map_sub, map_one, hu, sub_self])
    have huQ : constantCoeff (u * Q) = 1 := by rw [map_mul, hu, hQ, mul_one]
    have h := hc1.mul (vanish_poch huQ hQ N)
    rwa [Nat.add_comm] at h

/-! ### Part 6: Combine Steps 1 & 2 and match `OMA.S_oeis_a207433.main` -/

private lemma sum_odd_Icc (m : ℕ) : ∑ k ∈ Finset.Icc 1 m, (2 * k - 1) = m ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp), ih]
    zify [show 1 ≤ 2 * (m + 1) by omega]
    ring

private lemma solve : ∀ n : ℕ,
    coeff n (∑ m ∈ Finset.range (n + 1),
      q⁻¹ ^ (m ^ 2) * ∏ k ∈ Finset.Icc 1 m, (q ^ (2 * k - 1) - 1)) = a n := by
  intro n
  have hq : constantCoeff q = 1 := by simp [q]
  set p := q⁻¹
  have hp : constantCoeff p = 1 := constantCoeff_inv_eq_one hq
  have hp2 : constantCoeff (p ^ 2) = 1 := by rw [map_pow, hp, one_pow]
  -- Match LHS of theorem with R n (p^2) p
  have hR_eq : (∑ m ∈ Finset.range (n + 1),
      q⁻¹ ^ (m ^ 2) * ∏ k ∈ Finset.Icc 1 m, (q ^ (2 * k - 1) - 1)) = R n (p ^ 2) p := by
    unfold R poch
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← sum_odd_Icc m, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢; omega
    · intro k1 hk1 k2 hk2 h; simp only [Finset.mem_Icc] at hk1 hk2; omega
    · intro j hj; simp only [Finset.mem_range] at hj
      exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk
      simp only [Finset.mem_Icc] at hk
      have hpq : p * q = 1 := ps_inv_mul_eq_one hq
      have h1 : p ^ (2 * k - 1) * q ^ (2 * k - 1) = 1 := by
        rw [← mul_pow, hpq, one_pow]
      have h2 : p * (p ^ 2) ^ (k - 1) = p ^ (2 * k - 1) := by
        rw [← pow_mul, ← pow_succ']
        congr 1; omega
      rw [mul_sub, mul_one, h1, h2]
  -- Match a n's series with A n q p
  have hA_eq : (∑ m ∈ Finset.range (n + 1), ∏ k ∈ Finset.Icc 1 m, (q ^ k - 1)) = A n q p := by
    unfold A
    refine Finset.sum_congr rfl fun m _ => ?_
    refine Finset.prod_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢; omega
    · intro k1 hk1 k2 hk2 h; simp only [Finset.mem_Icc] at hk1 hk2; omega
    · intro j hj; simp only [Finset.mem_range] at hj
      exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk
      simp only [Finset.mem_Icc] at hk
      rw [ps_inv_inv hq, ← pow_succ']
      congr 2; omega
  -- Match B n p p with L n (p^2) (p^2 * p⁻¹)
  have hBL_eq : B n p p = L n (p ^ 2) (p ^ 2 * p⁻¹) := by
    have hpp : p ^ 2 * p⁻¹ = p := by
      calc p ^ 2 * p⁻¹ = p * (p * p⁻¹) := by ring
        _ = p := by rw [ps_mul_inv_eq_one hp, mul_one]
    rw [hpp]
    unfold B L
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [mul_assoc (p * p ^ m), poch_mul_neg, ← pow_succ' p m]
  have h1 : Vanish (n + 1) (A n q p - B n p p) := A_eq_B n hq
  have h2 : Vanish (n + 1) (B n p p - R n (p ^ 2) p) := by
    rw [hBL_eq]; exact L_eq_R n hp2 hp
  have h3 : Vanish (n + 1) (R n (p ^ 2) p - A n q p) := by
    have := (h1.add h2).neg
    convert this using 1; ring
  rw [hR_eq, a, hA_eq]
  exact coeff_eq_of_vanish_sub h3

end OMA.A207433Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a207433.main :=
  OMA.A207433Proof.solve
