import OMAStatements.S_oeis_a000705

-- Credit: @zainhash.
/-!
Write J(a)=(a+1)/a. A repeated prime threshold at p < q requires
p^ε=J(a), q^ε=J(b). The first-level hypothesis asks for one interval
between integers containing no prime, certified by integer powers for
each (p,a). In the independent case 2 can be chosen as the first
valuation witness whenever p is odd. The two finite interior hypotheses
ask for a common denominator for their separating rational cuts.

For two nonunit exterior roots at odd p, a primitive degree ≥110 forces the
other degree to be at most five. For every exterior-root shape, if the larger degree is at least 110 or the smaller degree is at least 43, the smaller prime satisfies p ≤ 16(1+⌊log₂(a+1)⌋)². If both degrees were larger, cross-gcd
bounds would give a small coefficient on each high power. A Bernoulli
estimate bounds the roots and degrees, and a short modular certificate
excludes both possible signs for the neighboring even power.
-/
namespace OMA.R_oeis_a000705_R10

section
namespace Geometry
namespace A705
open OMA.S_oeis_a000705


theorem score_pos {x : ℕ} (hx : 0 < x) (ε : ℝ) : 0 < ((x.divisors.card : ℝ) / (x : ℝ)^ε) :=
  div_pos (by exact_mod_cast Finset.card_pos.mpr (Nat.nonempty_divisors.mpr hx.ne'))
    (Real.rpow_pos_of_pos (by exact_mod_cast hx) ε)

-- Local divisor-count decomposition, as in the accepted proof by DPS0340.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a000705.R1.H1.lean
theorem card_step {p x : ℕ} (hp : p.Prime) (hx : 0 < x) :
    (p*x).divisors.card * (x.factorization p + 1) =
    x.divisors.card * (x.factorization p + 2) := by
  let a := x.factorization p
  let u := x / p^a
  have hu : p^a * u = x := Nat.mul_div_cancel' (Nat.ordProj_dvd x p)
  have hc : p.Coprime u := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl hp hx.ne')
  have hu' : p^(a+1) * u = p*x := by rw [pow_succ', mul_assoc, hu]
  have hd : x.divisors.card = (a+1)*u.divisors.card := by
    conv_lhs => rw [← hu, (hc.pow_left a).card_divisors_mul, Nat.divisors_prime_pow hp,
      Finset.card_map, Finset.card_range]
  have hd' : (p*x).divisors.card = (a+2)*u.divisors.card := by
    conv_lhs => rw [← hu', (hc.pow_left (a+1)).card_divisors_mul, Nat.divisors_prime_pow hp,
      Finset.card_map, Finset.card_range]
  change (p*x).divisors.card * (a+1) = x.divisors.card * (a+2)
  rw [hd,hd']; ring

theorem score_step {p x : ℕ} (hp : p.Prime) (hx : 0 < x) (ε : ℝ) :
    (((p*x).divisors.card : ℝ) / (((p*x) : ℕ) : ℝ)^ε) / ((x.divisors.card : ℝ) / (x : ℝ)^ε) =
    (((x.factorization p : ℝ) + 2) / ((x.factorization p : ℝ) + 1)) / (p : ℝ)^ε := by
  have h := card_step hp hx
  have hc : ((p*x).divisors.card : ℝ) * ((x.factorization p : ℝ) + 1) =
    (x.divisors.card : ℝ) * ((x.factorization p : ℝ) + 2) := by exact_mod_cast h
  have hd : (0 : ℝ) < x.divisors.card := by
    exact_mod_cast Finset.card_pos.mpr (Nat.nonempty_divisors.mpr hx.ne')
  have hx' : (0 : ℝ) < x := by exact_mod_cast hx
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp.pos
  simp only [Nat.cast_mul, Real.mul_rpow hp'.le hx'.le]
  field_simp [hd.ne', (Real.rpow_pos_of_pos hp' ε).ne', (Real.rpow_pos_of_pos hx' ε).ne']
  nlinarith

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a000705.R1.lean (via LTS Wiki)
theorem log_score_le_iff {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (ε : ℝ) :
    Real.log (m.divisors.card : ℝ) - ε * Real.log (m : ℝ) ≤ 
      Real.log (n.divisors.card : ℝ) - ε * Real.log (n : ℝ) ↔
    (m.divisors.card : ℝ) / (m : ℝ) ^ ε ≤ 
      (n.divisors.card : ℝ) / (n : ℝ) ^ ε := by
  have hm0 : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hmd : 0 < (m.divisors.card : ℝ) := by
    exact_mod_cast (Finset.card_pos.mpr (Nat.nonempty_divisors.mpr (by omega : m ≠ 0)))
  have hnd : 0 < (n.divisors.card : ℝ) := by
    exact_mod_cast (Finset.card_pos.mpr (Nat.nonempty_divisors.mpr (by omega : n ≠ 0)))
  have hmp := Real.rpow_pos_of_pos hm0 ε
  have hnp := Real.rpow_pos_of_pos hn0 ε
  rw [← Real.log_le_log_iff (div_pos hmd hmp) (div_pos hnd hnp),
    Real.log_div (ne_of_gt hmd) (ne_of_gt hmp),
    Real.log_div (ne_of_gt hnd) (ne_of_gt hnp),
    Real.log_rpow hm0, Real.log_rpow hn0]


theorem valuation_le_floor {p x : ℕ} {ε : ℝ} (hp : p.Prime) (hx : 0 < x)
    (he : 0 < ε) (hxε : (∀ z : ℕ, 1 ≤ z → ((z.divisors.card : ℝ) / (z : ℝ)^ε) ≤ ((x.divisors.card : ℝ) / (x : ℝ)^ε))) :
    x.factorization p ≤ ⌊1 / ((p : ℝ)^ε-1)⌋₊ := by
  by_cases hd : p ∣ x
  · obtain ⟨v,rfl⟩ := hd
    have hv : 0 < v := Nat.pos_of_mul_pos_left hx
    have hpR : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    have hpε : 1 < (p : ℝ)^ε := Real.one_lt_rpow hpR he
    have h := (one_le_div (score_pos hv ε)).mpr (hxε v hv)
    rw [score_step hp hv, one_le_div (by positivity)] at h
    rw [le_div_iff₀ (by positivity)] at h
    have hvle : ((v.factorization p : ℝ)+1) ≤ 1 / ((p : ℝ)^ε-1) := by
      rw [le_div_iff₀ (by linarith)]
      linarith
    rw [Nat.factorization_mul hp.ne_zero hv.ne', Finsupp.add_apply, hp.factorization_self]
    apply Nat.le_floor
    push_cast
    linarith
  · simp [Nat.factorization_eq_zero_of_not_dvd hd]

theorem rise {p m n : ℕ} (hp : p.Prime) (hm : 0 < m) (hn : 0 < n)
    {ε : ℝ} (he : 0 < ε) (hmε : (∀ z : ℕ, 1 ≤ z → ((z.divisors.card : ℝ) / (z : ℝ)^ε) ≤ ((m.divisors.card : ℝ) / (m : ℝ)^ε))) (hnε : (∀ z : ℕ, 1 ≤ z → ((z.divisors.card : ℝ) / (z : ℝ)^ε) ≤ ((n.divisors.card : ℝ) / (n : ℝ)^ε)))
    (h : m.factorization p < n.factorization p) :
    n.factorization p = m.factorization p + 1 ∧
    (p : ℝ)^ε = ((m.factorization p : ℝ)+2)/((m.factorization p : ℝ)+1) := by
  have hp1 : 1 < (p : ℝ)^ε := Real.one_lt_rpow (by exact_mod_cast hp.one_lt) he
  have hu := (div_le_one (score_pos hm ε)).mpr (hmε (p*m) (Nat.mul_pos hp.pos hm))
  rw [score_step hp hm, div_le_one (by positivity), div_le_iff₀ (by positivity)] at hu
  have hlo := (Nat.le_floor_iff (by positivity : 0 ≤ 1/((p : ℝ)^ε-1))).mp
    (valuation_le_floor hp hn he hnε)
  rw [le_div_iff₀ (by linarith)] at hlo
  have hstep : ((m.factorization p : ℝ)+1) ≤ (n.factorization p : ℝ) := by exact_mod_cast h
  have h1 : ((m.factorization p : ℝ)+1)*((p : ℝ)^ε-1) ≤ 1 := by
    nlinarith [mul_le_mul_of_nonneg_right hstep (sub_nonneg.mpr hp1.le)]
  have h2 : ((m.factorization p : ℝ)+1)*((p : ℝ)^ε-1) = 1 := by linarith
  have heq : (n.factorization p : ℝ) = (m.factorization p : ℝ)+1 := by
    by_contra! hne
    have hlt : (m.factorization p : ℝ)+1 < n.factorization p := lt_of_le_of_ne hstep (Ne.symm hne)
    nlinarith [mul_lt_mul_of_pos_right hlt (sub_pos.mpr hp1)]
  refine ⟨by exact_mod_cast heq, (eq_div_iff (by positivity)).mpr (by linarith)⟩

theorem prime_of_rise {p m n : ℕ} (h : m.factorization p < n.factorization p) : p.Prime := by
  by_contra hp
  simp [Nat.factorization_eq_zero_of_not_prime _ hp] at h

theorem ratio_of_unique_threshold {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hmn : m < n)
    {ε : ℝ} (he : 0 < ε) (hmε : (∀ z : ℕ, 1 ≤ z → ((z.divisors.card : ℝ) / (z : ℝ)^ε) ≤ ((m.divisors.card : ℝ) / (m : ℝ)^ε))) (hnε : (∀ z : ℕ, 1 ≤ z → ((z.divisors.card : ℝ) / (z : ℝ)^ε) ≤ ((n.divisors.card : ℝ) / (n : ℝ)^ε)))
    (huniq : ∀ p q a b : ℕ, p.Prime → q.Prime → p ≠ q →
      0 < a → 0 < b → (p : ℝ)^ε = ((a:ℝ)+1)/a →
      (q : ℝ)^ε ≠ ((b:ℝ)+1)/b) : ∃ p : ℕ, p.Prime ∧ n = p*m := by
  obtain ⟨p, hlt⟩ := Nat.exists_factorization_lt_of_lt hm.ne' hmn
  have hp := prime_of_rise hlt
  obtain ⟨hinc, hpt⟩ := rise hp hm hn he hmε hnε hlt
  have hpt' : (p : ℝ)^ε = (((m.factorization p + 1 : ℕ):ℝ)+1)/((m.factorization p + 1 : ℕ):ℝ) := by
    push_cast; convert hpt using 2 <;> ring
  refine ⟨p, hp, Nat.factorization_inj hn.ne' (Nat.mul_ne_zero hp.ne_zero hm.ne') ?_⟩
  ext q
  rw [Nat.factorization_mul hp.ne_zero hm.ne', Finsupp.add_apply, hp.factorization]
  by_cases hqp : q = p
  · subst q; simp [hinc, Nat.add_comm]
  rw [Finsupp.single_eq_of_ne hqp, zero_add]
  have rule {u v : ℕ} (hu : 0 < u) (hv : 0 < v) (huε : (∀ z : ℕ, 1 ≤ z → ((z.divisors.card : ℝ) / (z : ℝ)^ε) ≤ ((u.divisors.card : ℝ) / (u : ℝ)^ε))) (hvε : (∀ z : ℕ, 1 ≤ z → ((z.divisors.card : ℝ) / (z : ℝ)^ε) ≤ ((v.divisors.card : ℝ) / (v : ℝ)^ε)))
      (h : u.factorization q < v.factorization q) : False := by
    have hq := prime_of_rise h
    apply huniq p q (m.factorization p+1) (u.factorization q+1) hp hq (Ne.symm hqp) (by omega) (by omega) hpt'
    push_cast; convert (rise hq hu hv he huε hvε h).2 using 2 <;> ring
  exact le_antisymm (le_of_not_gt (rule hm hn hmε hnε)) (le_of_not_gt (rule hn hm hnε hmε))

theorem prime_log_nonintegral {p q d : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hd : 0 < d) : (d:ℝ)/(Real.log q / Real.log p) ∉ Set.range ((↑) : ℤ → ℝ) := by
  rintro ⟨i,hi⟩
  have hP : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hQ : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq.one_lt)
  have hi0 : (0:ℝ) < i := hi ▸ div_pos (by exact_mod_cast hd) (div_pos hQ hP)
  have hi' : 0 ≤ i := by exact_mod_cast hi0.le
  lift i to ℕ using hi' with t
  push_cast at hi
  have hlogs : (t:ℝ) * Real.log q = (d:ℝ)*Real.log p := by
    field_simp at hi
    linarith
  have hr : (q:ℝ)^t = (p:ℝ)^d := by
    apply Real.log_injOn_pos (pow_pos (by exact_mod_cast hq.pos : 0 < (q:ℝ)) t) (pow_pos (by exact_mod_cast hp.pos : 0 < (p:ℝ)) d)
    simpa only [Real.log_pow] using hlogs
  have hn : q^t = p^d := by exact_mod_cast hr
  have hv : p ∣ q := hp.dvd_of_dvd_pow (hn ▸ dvd_pow_self p hd.ne')
  exact hpq (((Nat.dvd_prime hq).mp hv).resolve_left hp.ne_one)

end A705


/-- Adjacent supported points with increasing horizontal coordinates share a support line. -/
theorem adjacent_common_support (A B : ℕ → ℝ)
    (hB : ∀ i j : ℕ, 1 ≤ i → i < j → B i < B j)
    {m n : ℕ} (hmpos : 1 ≤ m) (hnpos : 1 ≤ n) (hmn : m < n)
    (hm : ∃ α : ℝ, 0 < α ∧ ∀ k : ℕ, 1 ≤ k →
      A k - α * B k ≤ A m - α * B m)
    (hn : ∃ β : ℝ, 0 < β ∧ ∀ k : ℕ, 1 ≤ k →
      A k - β * B k ≤ A n - β * B n)
    (hnext : ∀ j : ℕ, m < j → j < n →
      ¬ (∃ t : ℝ, 0 < t ∧ ∀ k : ℕ, 1 ≤ k →
        A k - t * B k ≤ A j - t * B j)) :
    ∃ t : ℝ, 0 < t ∧
      (∀ k : ℕ, 1 ≤ k → A k - t * B k ≤ A m - t * B m) ∧
      (∀ k : ℕ, 1 ≤ k → A k - t * B k ≤ A n - t * B n) := by
  classical
  obtain ⟨α, hαpos, hα⟩ := hm
  obtain ⟨β, hβpos, hβ⟩ := hn
  have hD : 0 < B n - B m := sub_pos.mpr (hB m n hmpos hmn)
  let t := (A n - A m) / (B n - B m)
  have hβt : β ≤ t := by
    apply (le_div_iff₀ hD).mpr
    have := hβ m hmpos
    nlinarith
  have htα : t ≤ α := by
    apply (div_le_iff₀ hD).mpr
    have := hα n hnpos
    nlinarith
  have htpos : 0 < t := lt_of_lt_of_le hβpos hβt
  have heq : A m - t * B m = A n - t * B n := by
    have hx : t * (B n - B m) = A n - A m :=
      div_mul_cancel₀ _ (ne_of_gt hD)
    nlinarith
  have hleft (k : ℕ) (hk : 1 ≤ k) (hkm : k ≤ m) :
      A k - t * B k ≤ A m - t * B m := by
    have hBk : B k ≤ B m := by
      rcases lt_or_eq_of_le hkm with hlt | rfl
      · exact le_of_lt (hB k m hk hlt)
      · exact le_rfl
    have := hα k hk
    nlinarith [mul_nonneg (sub_nonneg.mpr htα) (sub_nonneg.mpr hBk)]
  have hright (k : ℕ) (hnk : n ≤ k) :
      A k - t * B k ≤ A n - t * B n := by
    have hBk : B n ≤ B k := by
      rcases lt_or_eq_of_le hnk with hlt | rfl
      · exact le_of_lt (hB n k hnpos hlt)
      · exact le_rfl
    have := hβ k (hnpos.trans hnk)
    nlinarith [mul_nonneg (sub_nonneg.mpr hβt) (sub_nonneg.mpr hBk)]
  obtain ⟨j, hj, hmax⟩ := (Finset.Icc 1 n).exists_max_image
    (fun k => A k - t * B k) ⟨n, Finset.mem_Icc.mpr ⟨hnpos, le_rfl⟩⟩
  have hjpos : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  have hjn : j ≤ n := (Finset.mem_Icc.mp hj).2
  have hnj := hmax n (Finset.mem_Icc.mpr ⟨hnpos, le_rfl⟩)
  have hjmax (k : ℕ) (hk : 1 ≤ k) :
      A k - t * B k ≤ A j - t * B j := by
    by_cases hkn : k ≤ n
    · exact hmax k (Finset.mem_Icc.mpr ⟨hk, hkn⟩)
    · exact (hright k (by omega)).trans hnj
  have hjm : A j - t * B j ≤ A m - t * B m := by
    by_cases h : j ≤ m
    · exact hleft j hjpos h
    · have hj_eq : j = n := by
        by_contra hne
        exact hnext j (by omega) (by omega) ⟨t, htpos, hjmax⟩
      simpa [hj_eq] using le_of_eq heq.symm
  refine ⟨t, htpos, ?_, ?_⟩
  · intro k hk
    exact (hjmax k hk).trans hjm
  · intro k hk
    exact ((hjmax k hk).trans hjm).trans (le_of_eq heq)


open A705
open OMA.S_oeis_a000705

/-- Consecutive SHC integers share a positive maximizing exponent. -/
theorem shc_common_exponent (m n : ℕ) (hm : IsSHC m) (hn : IsSHC n)
    (hmn : m < n) (hnext : ∀ k, m < k → k < n → ¬ IsSHC k) :
    ∃ ε : ℝ, 0 < ε ∧
      (∀ k : ℕ, 1 ≤ k →
        (k.divisors.card : ℝ) / (k : ℝ) ^ ε ≤ 
          (m.divisors.card : ℝ) / (m : ℝ) ^ ε) ∧
      (∀ k : ℕ, 1 ≤ k →
        (k.divisors.card : ℝ) / (k : ℝ) ^ ε ≤ 
          (n.divisors.card : ℝ) / (n : ℝ) ^ ε) := by
  have hB (i j : ℕ) (hi : 1 ≤ i) (hij : i < j) :
      Real.log (i : ℝ) < Real.log (j : ℝ) :=
    Real.log_lt_log (by exact_mod_cast (show 0 < i by omega)) (by exact_mod_cast hij)
  have hm' : ∃ α : ℝ, 0 < α ∧ ∀ k : ℕ, 1 ≤ k →
      Real.log (k.divisors.card : ℝ) - α * Real.log (k : ℝ) ≤ 
        Real.log (m.divisors.card : ℝ) - α * Real.log (m : ℝ) := by
    obtain ⟨α, hα, hmax⟩ := hm.2
    exact ⟨α, hα, fun k hk => (log_score_le_iff hk hm.1 α).mpr (hmax k hk)⟩
  have hn' : ∃ β : ℝ, 0 < β ∧ ∀ k : ℕ, 1 ≤ k →
      Real.log (k.divisors.card : ℝ) - β * Real.log (k : ℝ) ≤ 
        Real.log (n.divisors.card : ℝ) - β * Real.log (n : ℝ) := by
    obtain ⟨β, hβ, hmax⟩ := hn.2
    exact ⟨β, hβ, fun k hk => (log_score_le_iff hk hn.1 β).mpr (hmax k hk)⟩
  have hnext' (j : ℕ) (hmj : m < j) (hjn : j < n) :
      ¬ (∃ t : ℝ, 0 < t ∧ ∀ k : ℕ, 1 ≤ k →
        Real.log (k.divisors.card : ℝ) - t * Real.log (k : ℝ) ≤ 
          Real.log (j.divisors.card : ℝ) - t * Real.log (j : ℝ)) := by
    rintro ⟨t, ht, hmax⟩
    apply hnext j hmj hjn
    have hj : 1 ≤ j := by omega
    exact ⟨hj, t, ht, fun k hk => (log_score_le_iff hk hj t).mp (hmax k hk)⟩
  obtain ⟨t, ht, hmt, hnt⟩ := adjacent_common_support
    (fun k => Real.log (k.divisors.card : ℝ)) (fun k => Real.log (k : ℝ))
    hB hm.1 hn.1 hmn hm' hn' hnext'
  exact ⟨t, ht, fun k hk => (log_score_le_iff hk hm.1 t).mp (hmt k hk),
    fun k hk => (log_score_le_iff hk hn.1 t).mp (hnt k hk)⟩

open Real Set

private theorem log_jump_deriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ => log (t + 1) - log t) ((x + 1)⁻¹ - x⁻¹) x := by
  have hx1 : x + 1 ≠ 0 := by linarith
  have h₁ : HasDerivAt (fun t : ℝ => log (t + 1)) (x + 1)⁻¹ x := by
    simpa [one_div] using ((hasDerivAt_id x).add_const 1).log hx1
  have h₂ : HasDerivAt (fun t : ℝ => log t) x⁻¹ x := Real.hasDerivAt_log hx.ne'
  exact h₁.sub h₂

private theorem jump_lower {x : ℝ} (hx : 0 < x) :
    1 / (x + 1) < log (x + 1) - log x := by
  have hx1 : 0 < x + 1 := by linarith
  have ht : x / (x + 1) < 1 := (div_lt_one hx1).2 (by linarith)
  have h := log_lt_sub_one_of_pos (div_pos hx hx1) ht.ne
  rw [log_div hx.ne' hx1.ne'] at h
  have he : x / (x + 1) - 1 = -(1 / (x + 1)) := by field_simp; ring
  linarith

private theorem jump_upper {x : ℝ} (hx : 0 < x) :
    2 * (log (x + 1) - log x) < (2*x + 1) / (x*(x + 1)) := by
  have hx1 : 0 < x + 1 := by linarith
  have ht : 1 < (x + 1) / x := (one_lt_div hx).2 (by linarith)
  have h := Real.self_lt_sinh_iff.mpr (Real.log_pos ht)
  rw [Real.sinh_eq, Real.exp_neg, Real.exp_log (by linarith : 0 < (x+1)/x)] at h
  rw [log_div hx1.ne' hx.ne'] at h
  have he : (x+1)/x - ((x+1)/x)⁻¹ = (2*x+1)/(x*(x+1)) := by
    field_simp
    ring
  linarith

theorem exponent_log_increasing :
    StrictMonoOn (fun x : ℝ => x*(log (x + 1) - log x)) (Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) ?_ ?_
  · intro x hx
    exact ((hasDerivAt_id x).mul (log_jump_deriv hx)).continuousAt.continuousWithinAt
  · intro x hx
    rw [isOpen_Ioi.interior_eq] at hx
    have hx0 : 0 < x := hx
    change 0 < deriv (id * (fun t : ℝ => log (t + 1) - log t)) x
    rw [((hasDerivAt_id x).mul (log_jump_deriv hx0)).deriv]
    have he : x * ((x+1)⁻¹ - x⁻¹) = -(1/(x+1)) := by
      field_simp [ne_of_gt hx0, show x+1 ≠ 0 by linarith]
      ring
    simp only [id_eq, one_mul] at *
    linarith [jump_lower hx0]

theorem centered_exponent_log_decreasing :
    StrictAntiOn (fun x : ℝ => (2*x+1)*(log (x + 1) - log x)) (Ioi 0) := by
  have hd (x : ℝ) : HasDerivAt (fun t : ℝ => 2*t+1) 2 x := by
    simpa using (((hasDerivAt_id x).const_mul 2).add_const 1)
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0) ?_ ?_
  · intro x hx
    exact ((hd x).mul (log_jump_deriv hx)).continuousAt.continuousWithinAt
  · intro x hx
    rw [isOpen_Ioi.interior_eq] at hx
    have hx0 : 0 < x := hx
    change deriv ((fun t : ℝ => 2*t+1) * (fun t : ℝ => log (t + 1) - log t)) x < 0
    rw [((hd x).mul (log_jump_deriv hx0)).deriv]
    have he : (2*x+1) * ((x+1)⁻¹ - x⁻¹) = -((2*x+1)/(x*(x+1))) := by
      field_simp [ne_of_gt hx0, show x+1 ≠ 0 by linarith]
      ring
    linarith [jump_upper hx0]

private theorem log_at_threshold {p a : ℕ} {ε : ℝ} (hp : 0 < p) (ha : 0 < a)
    (h : (p : ℝ) ^ ε = ((a : ℝ) + 1) / a) :
    ε * log p = log ((a : ℝ)+1) - log a := by
  have h' := congrArg Real.log h
  rw [Real.log_rpow (by exact_mod_cast hp),
    Real.log_div (by positivity) (by exact_mod_cast ha.ne')] at h'
  exact h'

private theorem nat_pow_lt_of_log_lt {p q i j : ℕ} (hp : 0 < p) (hq : 0 < q)
    (h : (i : ℝ) * log p < (j : ℝ) * log q) : p^i < q^j := by
  have hlog : log ((p : ℝ)^i) < log ((q : ℝ)^j) := by simpa only [log_pow] using h
  have hpq : (p : ℝ)^i < (q : ℝ)^j := (log_lt_log_iff (by positivity) (by positivity)).1 hlog
  exact_mod_cast hpq

/-- Strict integer-power tests for a collision at two ordered bases. -/
theorem necessary_power_window {p q a b : ℕ} {ε : ℝ}
    (hp : 0 < p) (hpq : p < q) (ha : 0 < a) (hb : 0 < b) (he : 0 < ε)
    (hpa : (p : ℝ)^ε = ((a : ℝ)+1)/a) (hqb : (q : ℝ)^ε = ((b : ℝ)+1)/b) :
    b < a ∧ q^b < p^a ∧ p^(2*a+1) < q^(2*b+1) := by
  have hq := hp.trans hpq
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have hba : b < a := by
    by_contra! hab
    have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
    have hlt := Real.rpow_lt_rpow (show (0 : ℝ) ≤ p by positivity)
      (show (p : ℝ) < q by exact_mod_cast hpq) he
    rw [hpa, hqb, div_lt_div_iff₀ haR hbR] at hlt
    nlinarith
  have hbaR : (b : ℝ) < a := by exact_mod_cast hba
  have la := log_at_threshold hp ha hpa
  have lb := log_at_threshold hq hb hqb
  have h₁ := exponent_log_increasing hbR haR hbaR
  have h₂ := centered_exponent_log_decreasing hbR haR hbaR
  change (b:ℝ)*(log ((b:ℝ)+1)-log b) < (a:ℝ)*(log ((a:ℝ)+1)-log a) at h₁
  change (2*(a:ℝ)+1)*(log ((a:ℝ)+1)-log a) < (2*(b:ℝ)+1)*(log ((b:ℝ)+1)-log b) at h₂
  rw [← la, ← lb] at h₁ h₂
  refine ⟨hba, nat_pow_lt_of_log_lt hq hp ?_, nat_pow_lt_of_log_lt hp hq ?_⟩
  · apply (mul_lt_mul_iff_right₀ he).mp
    linarith only [h₁]
  · push_cast
    apply (mul_lt_mul_iff_right₀ he).mp
    linarith only [h₂]

namespace OddRay

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a000705.R1.H2.R1.lean (harvitronix)
theorem neighbor_series {a : ℝ} (ha : 0 < a) :
    HasSum (fun k : ℕ => ((1/(2*a+1))^2)^k / (2*k+1 : ℝ))
      ((2*a+1)/2 * Real.log (1+a⁻¹)) := by
  apply ((Real.hasSum_log_one_add_inv ha).mul_left ((2*a+1)/2)).congr_fun
  intro k
  rw [pow_add,pow_mul]
  field_simp

theorem power_secant {x y : ℝ} (hy : 0 ≤ y) (hxy : y ≤ x) (n : ℕ) :
    (n+1:ℝ)*y^n*(x-y) ≤ x^(n+1)-y^(n+1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hk := pow_le_pow_left₀ hy hxy (k+1)
    have h1 := mul_le_mul_of_nonneg_right ih hy
    have h2 := mul_le_mul_of_nonneg_right hk (sub_nonneg.mpr hxy)
    push_cast
    rw [pow_succ x (k+1),pow_succ y (k+1)]
    rw [pow_succ y k] at h1 h2 ⊢
    nlinarith only [h1,h2]

theorem series_tail {x s : ℝ}
    (h : HasSum (fun n : ℕ => x^n/(2*n+1:ℝ)) s) :
    HasSum (fun n : ℕ => x^(n+1)/(2*n+3:ℝ)) (s-1) := by
  have t := (hasSum_nat_add_iff' 1).2 h
  simp only [Finset.sum_range_one,pow_zero,Nat.cast_zero,mul_zero,zero_add,div_one] at t
  apply t.congr_fun
  intro n
  push_cast
  ring

theorem complement_series {x s : ℝ}
    (h : HasSum (fun n : ℕ => x^n/(2*n+1:ℝ)) s) :
    HasSum (fun n : ℕ => 2*x^(n+1)/((2*n+1:ℝ)*(2*n+3))) (1-(1-x)*s) := by
  have t := (h.mul_left x).sub (series_tail h)
  rw [show 1-(1-x)*s=x*s-(s-1) by ring]
  apply t.congr_fun
  intro n
  rw [pow_succ]
  field_simp
  <;> ring

theorem series_squeeze {x y X Y : ℝ} (hy : 0 < y) (hxy : y < x)
    (hxS : HasSum (fun n : ℕ => x^n/(2*n+1:ℝ)) X)
    (hyS : HasSum (fun n : ℕ => y^n/(2*n+1:ℝ)) Y) :
    (x-y)*Y ≤ 3*(X-Y) ∧ 3*(1-x)*(X-Y) < (x-y)*Y := by
  have d := sub_pos.mpr hxy
  constructor
  · have left := hyS.mul_left ((x-y)/3)
    have right := (series_tail hxS).sub (series_tail hyS)
    have comp (n : ℕ) :
        (x-y)/3 * (y^n/(2*n+1:ℝ)) ≤ x^(n+1)/(2*n+3:ℝ)-y^(n+1)/(2*n+3:ℝ) := by
      have coeff : 1/(3*(2*n+1:ℝ)) ≤ (n+1:ℝ)/(2*n+3) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith only [sq_nonneg (n:ℝ),Nat.cast_nonneg (α:=ℝ) n]
      rw [←sub_div]
      calc
        _ = (1/(3*(2*n+1:ℝ))) * (y^n*(x-y)) := by field_simp
        _ ≤ ((n+1:ℝ)/(2*n+3)) * (y^n*(x-y)) :=
          mul_le_mul_of_nonneg_right coeff (by positivity)
        _ = ((n+1:ℝ)*y^n*(x-y))/(2*n+3) := by ring
        _ ≤ _ := div_le_div_of_nonneg_right (power_secant hy.le hxy.le n) (by positivity)
    have h := hasSum_le comp left right
    linarith
  · have left := hyS.mul_left (2*(x-y)/3)
    have right := (complement_series hxS).sub (complement_series hyS)
    have comp (n : ℕ) :
        2*(x-y)/3*(y^n/(2*n+1:ℝ)) ≤ 
        2*x^(n+1)/((2*n+1:ℝ)*(2*n+3))-2*y^(n+1)/((2*n+1:ℝ)*(2*n+3)) := by
      have coeff : 2/(3*(2*n+1:ℝ)) ≤ 2*(n+1:ℝ)/((2*n+1)*(2*n+3)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith only [sq_nonneg (n:ℝ),Nat.cast_nonneg (α:=ℝ) n]
      rw [←sub_div,←mul_sub]
      calc
        _ = (2/(3*(2*n+1:ℝ))) * (y^n*(x-y)) := by field_simp
        _ ≤ (2*(n+1:ℝ)/((2*n+1)*(2*n+3))) * (y^n*(x-y)) :=
          mul_le_mul_of_nonneg_right coeff (by positivity)
        _ = 2*((n+1:ℝ)*y^n*(x-y))/((2*n+1)*(2*n+3)) := by ring
        _ ≤ _ := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (power_secant hy.le hxy.le n) (by norm_num)) (by positivity)
    have strict : 2*(x-y)/3*(y^1/(2*(1:ℕ)+1:ℝ)) <
        2*x^(1+1)/((2*(1:ℕ)+1:ℝ)*(2*(1:ℕ)+3))-
          2*y^(1+1)/((2*(1:ℕ)+1:ℝ)*(2*(1:ℕ)+3)) := by
      norm_num
      nlinarith only [sq_nonneg (x-y),mul_pos hy d]
    have h := hasSum_lt (i:=1) comp strict left right
    linarith
end OddRay

namespace OddRay

/-- Square window for the denominator of the central exponent ratio.
All occurrences of the unknown scale are contained in B². -/
theorem square_window {a b u v k : ℝ} (hb : 0 < b) (hab : b < a) (hu : 0 < u) (hv : 0 < v)
    (hray : (2*a+1)*v=(2*b+1)*u)
    (ht : Real.log (1+b⁻¹) = k*Real.log (1+a⁻¹)) :
    u^2-v^2 ≤ 3*u*(2*b+1)^2*(v*k-u) ∧
      3*u*((2*b+1)^2-1)*(v*k-u) < u^2-v^2 := by
  let A := 2*a+1
  let B := 2*b+1
  let X := B/2*Real.log (1+b⁻¹)
  let Y := A/2*Real.log (1+a⁻¹)
  have ha := hb.trans hab
  have hB : 0 < B := by dsimp [B]; positivity
  have hA : 0 < A := by dsimp [A]; positivity
  have BA : B < A := by dsimp [A,B]; linarith
  have hY : 0 < Y := by
    refine mul_pos (div_pos hA (by norm_num)) (Real.log_pos ?_)
    simp [ha]
  have hA' : A=B*u/v := (eq_div_iff hv.ne').mpr hray
  have hXY : u*X=(v*k)*Y := by
    dsimp only [X,Y]
    rw [ht,hA']
    field_simp
  have hxy : (1/A)^2 < (1/B)^2 := by
    have h := one_div_lt_one_div_of_lt hB BA
    nlinarith only [mul_pos (sub_pos.mpr h) (show 0 < 1/B+1/A by positivity)]
  obtain ⟨low,high⟩ := series_squeeze (by positivity : 0 < (1/A)^2) hxy
    (neighbor_series hb) (neighbor_series ha)
  change ((1/B)^2-(1/A)^2)*Y ≤ 3*(X-Y) at low
  change 3*(1-(1/B)^2)*(X-Y) < ((1/B)^2-(1/A)^2)*Y at high
  have eq : u*(X-Y)=(v*k-u)*Y := by nlinarith only [hXY]
  have low' : ((1/B)^2-(1/A)^2)*u ≤ 3*(v*k-u) := by
    apply (le_of_mul_le_mul_right (a:=Y) · hY)
    calc
      _ = u*(((1/B)^2-(1/A)^2)*Y) := by ring
      _ ≤ u*(3*(X-Y)) := mul_le_mul_of_nonneg_left low hu.le
      _ = 3*(u*(X-Y)) := by ring
      _ = _ := by rw [eq]; ring
  have high' : 3*(1-(1/B)^2)*(v*k-u) < ((1/B)^2-(1/A)^2)*u := by
    apply (lt_of_mul_lt_mul_right (a:=Y) · hY.le)
    calc
      _ = 3*(1-(1/B)^2)*((v*k-u)*Y) := by ring
      _ = u*(3*(1-(1/B)^2)*(X-Y)) := by rw [←eq]; ring
      _ < u*(((1/B)^2-(1/A)^2)*Y) := mul_lt_mul_of_pos_left high hu
      _ = _ := by ring
  have xid : ((1/B)^2-(1/A)^2)*u * (u*B^2) = u^2-v^2 := by
    rw [hA']; field_simp
  have xid' : (1-(1/B)^2)*(u*B^2)=u*(B^2-1) := by field_simp
  constructor
  · change _ ≤ 3*u*B^2*(v*k-u)
    calc
      _ = _ := xid.symm
      _ ≤ (3*(v*k-u))*(u*B^2) := mul_le_mul_of_nonneg_right low' (by positivity)
      _ = _ := by ring
  · change 3*u*(B^2-1)*(v*k-u) < _
    calc
      _ = 3*(1-(1/B)^2)*(v*k-u)*(u*B^2) := by linear_combination -3*(v*k-u)*xid'
      _ < _ := mul_lt_mul_of_pos_right high' (show 0 < u*B^2 by positivity)
      _ = _ := xid

end OddRay

namespace OddRay
theorem transported_order {p q a b : ℕ} {ε : ℝ} (hp : 0 < p) (hq : 0 < q) (ha : 0 < a) (hb : 0 < b)
    (he : 0 < ε) (ep : (p:ℝ)^ε=((a:ℝ)+1)/a) (eq : (q:ℝ)^ε=((b:ℝ)+1)/b) (r s : ℕ) :
    (p^r < q^s ↔ (a+1)^r*b^s < (b+1)^s*a^r) ∧
      (q^s < p^r ↔ (b+1)^s*a^r < (a+1)^r*b^s) := by
  have p' : (0:ℝ) < p := by exact_mod_cast hp
  have q' : (0:ℝ) < q := by exact_mod_cast hq
  have a' : (0:ℝ) < a := by exact_mod_cast ha
  have b' : (0:ℝ) < b := by exact_mod_cast hb
  have pp : ((p:ℝ)^r)^ε=(((a:ℝ)+1)/a)^r := by
    rw [←ep,←Real.rpow_natCast_mul p'.le,←Real.rpow_mul_natCast p'.le,mul_comm]
  have qq : ((q:ℝ)^s)^ε=(((b:ℝ)+1)/b)^s := by
    rw [←eq,←Real.rpow_natCast_mul q'.le,←Real.rpow_mul_natCast q'.le,mul_comm]
  have go {P Q A B C D : ℝ} (hP : 0 < P) (hQ : 0 < Q) (hB : 0 < B) (hD : 0 < D)
      (pE : P^ε=A/B) (qE : Q^ε=C/D) : P < Q ↔ A*D < C*B := by
    rw [← Real.rpow_lt_rpow_iff hP.le hQ.le he,pE,qE,div_lt_div_iff₀ hB hD]
  rw [div_pow] at pp qq
  constructor
  · exact_mod_cast (go (pow_pos p' r) (pow_pos q' s) (pow_pos a' r) (pow_pos b' s) pp qq)
  · exact_mod_cast (go (pow_pos q' s) (pow_pos p' r) (pow_pos b' s) (pow_pos a' r) qq pp)

end OddRay
namespace OddRay
theorem log_ratio_of_ties {p q a b ε : ℝ} (hp : 1 < p) (hq : 0 < q) (ha : 0 < a) (hb : 0 < b)
    (ep : p^ε=(a+1)/a) (eq : q^ε=(b+1)/b) :
    Real.log (1+b⁻¹) = (Real.log q / Real.log p)*Real.log (1+a⁻¹) := by
  have hp0 : 0 < p := by linarith
  have x : 1+a⁻¹ = (a+1)/a := by field_simp
  have y : 1+b⁻¹ = (b+1)/b := by field_simp
  rw [x,y,←ep,←eq,Real.log_rpow hq,Real.log_rpow hp0]
  field_simp [(Real.log_pos hp).ne']

end OddRay

open OddRay
theorem no_strict_cut {p q a b : ℕ} {ε : ℝ} (hp : p.Prime) (hq : q.Prime)
    (ha : 0 < a) (hb : 0 < b) (he : 0 < ε)
    (ep : (p:ℝ)^ε=((a:ℝ)+1)/a) (eq : (q:ℝ)^ε=((b:ℝ)+1)/b) :
    ¬∃ r s : ℕ, (p^r < q^s ∧ (b+1)^s*a^r < (a+1)^r*b^s) ∨
      (q^s < p^r ∧ (a+1)^r*b^s < (b+1)^s*a^r) := by
  rintro ⟨r,s,h|h⟩
  · exact ((transported_order hp.pos hq.pos ha hb he ep eq r s).1.mp h.1).not_gt h.2
  · exact ((transported_order hp.pos hq.pos ha hb he ep eq r s).2.mp h.1).not_gt h.2

theorem centered_error {a b L : ℝ} (hb : 1 ≤ b) (ba : b < a)
    (logs : Real.log (1+b⁻¹)=L*Real.log (1+a⁻¹)) :
    let A:=2*a+1
    let B:=2*b+1
    0 < B*L-A ∧ (2*B)*(B*L-A) < L := by
  let A:=2*a+1
  let B:=2*b+1
  have small : B < A := by dsimp [A,B];linarith
  have big : 3 ≤ B := by dsimp [B];linarith
  have bp : 0 < B := by linarith
  have ap : 0 < A := bp.trans small
  obtain ⟨lo,hi⟩ := square_window (u:=A) (v:=B) (by linarith) ba ap bp (by dsimp [A,B];ring) logs
  change A^2-B^2 ≤ 3*A*B^2*(B*L-A) at lo
  change 3*A*(B^2-1)*(B*L-A) < A^2-B^2 at hi
  have diff : 0 < B*L-A := by
    by_contra! bad
    have non := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 3*A*B^2 by positivity) bad
    nlinarith only [lo,non,mul_pos (sub_pos.mpr small) (add_pos ap bp)]
  have wide : 2*B^2 ≤ 3*(B^2-1) := by nlinarith only [mul_nonneg (by linarith : 0 ≤ B-3) (by linarith : 0 ≤ B+3)]
  have bh : 2*B^2*(B*L-A) < A := by
    apply lt_of_mul_lt_mul_left (a:=A)
    · nlinarith only [hi,mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right wide diff.le) ap.le,sq_nonneg B]
    · exact ap.le
  refine ⟨diff,?_⟩
  apply lt_of_mul_lt_mul_left (a:=B)
  · nlinarith only [bh,diff]
  · exact bp.le
theorem level_bound {p q a b : ℕ} (hp : p.Prime) (hb : 3 ≤ b) (hq : q ≤ a+1)
    (up : p^(2*a+1) < q^(2*b+1)) : a < (2*b+1)*(Nat.log 2 (2*b+1)+1) := by
  let B:=2*b+1
  have B7 : 7 ≤ B := by dsimp [B];omega
  have grow {z : ℕ} (hz : 7 ≤ z) : (z+1)^2 ≤ 2^z := by
    induction z,hz using Nat.le_induction with
    | base => decide
    | succ n hn ih =>
      rw [pow_succ 2]
      nlinarith only [ih,Nat.mul_le_mul_left n hn,hn]
  have wins : 2^(2*a+1) < (a+1)^B := (Nat.pow_le_pow_left hp.two_le _).trans_lt (up.trans_le (Nat.pow_le_pow_left hq _))
  have small : a+1 < B^2 := by
    by_contra! large
    let z:=Nat.sqrt (a+1)
    have Bz : B ≤ z := Nat.le_sqrt.mpr (by simpa only [pow_two] using large)
    have powb : a+1 ≤ 2^z := (Nat.lt_succ_sqrt' (a+1)).le.trans (grow (B7.trans Bz))
    have v : z*B ≤ a+1 := (Nat.mul_le_mul_left z Bz).trans (Nat.sqrt_le _)
    apply wins.not_ge
    calc
      (a+1)^B ≤ (2^z)^B := Nat.pow_le_pow_left powb _
      _ = 2^(z*B) := (pow_mul ..).symm
      _ ≤ 2^(2*a+1) := Nat.pow_le_pow_right (by decide) (by omega)
  let t:=Nat.log 2 B+1
  have bt : B < 2^t := (Nat.log_lt_iff_lt_pow (by decide) (by omega : B≠0)).mp (by dsimp [t];omega)
  have le : a+1 ≤ 2^(2*t) := by
    rw [mul_comm 2,pow_mul];exact small.le.trans (Nat.pow_le_pow_left bt.le _)
  have w := wins.trans_le (Nat.pow_le_pow_left le B)
  rw [←pow_mul] at w
  by_contra! bad
  exact w.not_ge (Nat.pow_le_pow_right (by decide) (by nlinarith only [bad,show a ≥ B*t by exact bad]))
theorem first_prime_exceeds_level {p q a : ℕ} {ε : ℝ} (hp : p.Prime) (hq : q.Prime)
    (pq : p < q) (ha : 0 < a) (he : 0 < ε) (ep : (p:ℝ)^ε=((a:ℝ)+1)/a)
    (eq : (q:ℝ)^ε=((1:ℝ)+1)/1) : a+1 < q := by
  obtain ⟨ba,_,up⟩ := necessary_power_window (b:=1) hp.pos pq ha (by decide) he ep (by simpa using eq)
  have growth (a : ℕ) (ha : 2 ≤ a) : (a+1)^3 ≤ 2^(2*a+1) := by
    induction a, ha using Nat.le_induction with
    | base => decide
    | succ n hn ih =>
      have ratio : (n+2)^3 ≤ 4*(n+1)^3 := by nlinarith only [hn,Nat.mul_le_mul_left n hn,Nat.zero_le (n^3)]
      rw [show 2*(n+1)+1=2*n+1+2 by omega,pow_add]
      exact ratio.trans (by simpa [mul_comm] using Nat.mul_le_mul_left 4 ih)
  by_contra! small
  exact up.not_ge (((Nat.pow_le_pow_left small 3).trans (growth a ba)).trans (Nat.pow_le_pow_left hp.two_le _))

end Geometry
end

section
namespace ShortRelation
open Geometry
theorem prime_log_pair {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    {i j : ℤ} (hnon : i ≠ 0 ∨ j ≠ 0) :
    (i:ℝ)*Real.log p + (j:ℝ)*Real.log q ≠ 0 := by
  intro h
  have hP : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hQ : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq.one_lt)
  have exclude (d : ℕ) (hd : 0 < d) (v : ℤ)
      (hl : (d:ℝ)*Real.log p = (v:ℝ)*Real.log q) : False := by
    apply A705.prime_log_nonintegral hp hq hpq hd
    refine ⟨v, ?_⟩
    field_simp
    linarith
  by_cases hi : i = 0
  · subst i
    have hj := hnon.resolve_left (by simp)
    simp [Int.cast_ne_zero.mpr hj, hQ.ne'] at h
  · rcases lt_or_gt_of_ne hi with hi | hi
    · apply exclude (-i).toNat (by omega) j
      have heq : (((-i).toNat:ℕ):ℝ) = -(i:ℝ) := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega), Int.cast_neg]
      rw [heq]; linarith
    · apply exclude i.toNat (by omega) (-j)
      have heq : ((i.toNat:ℕ):ℝ) = (i:ℝ) := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
      rw [heq,Int.cast_neg]; linarith

theorem log_linear_form (x y : ℚ) (hx : 0 < x) (hy : 0 < y) (i j : ℤ) :
    Real.log ((↑(x^i*y^j) : ℝ)) = (i:ℝ)*Real.log (x:ℝ) + (j:ℝ)*Real.log (y:ℝ) := by
  have hx' : (0:ℝ) < x := by exact_mod_cast hx
  have hy' : (0:ℝ) < y := by exact_mod_cast hy
  push_cast
  rw [Real.log_mul (zpow_ne_zero _ hx'.ne') (zpow_ne_zero _ hy'.ne'), Real.log_zpow, Real.log_zpow]
theorem neighbor_nonzero {r a : ℕ} (hr : r.Prime) (ha : 0 < a) (hd : r ∣ a*(a+1)) :
    padicValRat r (((a:ℚ)+1)/a) ≠ 0 := by
  let : Fact r.Prime := ⟨hr⟩
  have hadd := Nat.add_pos_right a Nat.zero_lt_one
  have h1 : 0 < (a:ℚ)+1 := by positivity
  have h2 : 0 < (a:ℚ) := by exact_mod_cast ha
  rw [padicValRat.div h1.ne' h2.ne', ← Nat.cast_add_one, padicValRat.of_nat, padicValRat.of_nat]
  apply sub_ne_zero.mpr
  rcases hr.dvd_mul.mp hd with h | h
  · have hs : ¬r ∣ a+1 := fun hs => hr.not_dvd_one (by simpa using Nat.dvd_sub hs h)
    rw [padicValNat.eq_zero_of_not_dvd hs]
    exact Ne.symm (by exact_mod_cast (dvd_iff_padicValNat_ne_zero ha.ne').mp h)
  · have hs : ¬r ∣ a := fun hs => hr.not_dvd_one (by simpa using Nat.dvd_sub h hs)
    rw [padicValNat.eq_zero_of_not_dvd hs]
    exact_mod_cast (dvd_iff_padicValNat_ne_zero hadd.ne').mp h


theorem vlinear {r : ℕ} (hr : r.Prime) {A B : ℚ} (hA : A≠0) (hB : B≠0) (i j : ℤ) :
    padicValRat r (A^i*B^j) = i*padicValRat r A+j*padicValRat r B := by
  let : Fact r.Prime := ⟨hr⟩
  rw [padicValRat.mul (zpow_ne_zero _ hA) (zpow_ne_zero _ hB),padicValRat.zpow,padicValRat.zpow]

theorem vprime_other {r p : ℕ} (hr : r.Prime) (hp : p.Prime) (hne : r≠p) :
    padicValRat r (p:ℚ)=0 := by
  let : Fact r.Prime := ⟨hr⟩
  let : Fact p.Prime := ⟨hp⟩
  simp [padicValNat_primes hne]

/-- The outside-prime row gives a finite, exact test for multiplicative dependence
modulo the two base primes. -/
theorem rank_test {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p≠q)
    (hr : r.Prime) (hrp : r≠p) (hrq : r≠q)
    {A B : ℚ} (hA : 0 < A) (hB : 0 < B)
    (row : padicValRat r B ≠ 0 ∨ -padicValRat r A ≠ 0)
    (s : ℤ) (hs : s≠0) :
    let i := s*padicValRat r B
    let j := s*(-padicValRat r A)
    let k := i*padicValRat p A + j*padicValRat p B
    let l := i*padicValRat q A + j*padicValRat q B
    A^i*B^j = (p:ℚ)^k*(q:ℚ)^l ↔ ∃ u v t w : ℤ, (u≠0 ∨ v≠0) ∧
      A^u*B^v = (p:ℚ)^t*(q:ℚ)^w := by
  intro i j k l
  constructor
  · intro eq
    exact ⟨i,j,k,l,row.imp (mul_ne_zero hs) (mul_ne_zero hs),eq⟩
  rintro ⟨u,v,t,w,huv,eq⟩
  have hP : 0 < (p:ℚ) := by exact_mod_cast hp.pos
  have hQ : 0 < (q:ℚ) := by exact_mod_cast hq.pos
  have calcval (x : ℕ) (hx : x.Prime) :
      u*padicValRat x A+v*padicValRat x B = t*padicValRat x p+w*padicValRat x q := by
    rw [←vlinear hx hA.ne' hB.ne',←vlinear hx hP.ne' hQ.ne',eq]
  have va := calcval r hr
  rw [vprime_other hr hp hrp,vprime_other hr hq hrq] at va
  have kt := calcval p hp
  have lw := calcval q hq
  rw [padicValRat.self hp.one_lt,vprime_other hp hq hpq] at kt
  rw [padicValRat.self hq.one_lt,vprime_other hq hp hpq.symm] at lw
  simp only [mul_one,mul_zero,add_zero,zero_add] at va kt lw
  have cross : u*j=v*i := by dsimp [i,j]; linear_combination -s*va
  have logeq := congrArg (fun x : ℚ => Real.log (x:ℝ)) eq
  change Real.log (↑(A^u*B^v):ℝ)=Real.log (↑((p:ℚ)^t*(q:ℚ)^w):ℝ) at logeq
  rw [log_linear_form _ _ hA hB,log_linear_form _ _ hP hQ] at logeq
  apply Rat.cast_injective (α:=ℝ)
  apply Real.log_injOn_pos (by change 0 < (↑(A^i*B^j):ℝ); exact_mod_cast mul_pos (zpow_pos hA i) (zpow_pos hB j))
    (by change 0 < (↑((p:ℚ)^k*(q:ℚ)^l):ℝ); exact_mod_cast mul_pos (zpow_pos hP k) (zpow_pos hQ l))
  rw [log_linear_form _ _ hA hB,log_linear_form _ _ hP hQ]
  have transfer (c z : ℤ) (hc : c≠0)
      (hu : c*i=z*u) (hv : c*j=z*v) :
      (i:ℝ)*Real.log (A:ℝ)+(j:ℝ)*Real.log (B:ℝ)=
        (k:ℝ)*Real.log (↑(p:ℚ):ℝ)+(l:ℝ)*Real.log (↑(q:ℚ):ℝ) := by
    have hck : c*k=z*t := by
      change c*(i*padicValRat p A+j*padicValRat p B)=_
      linear_combination (padicValRat p A)*hu + (padicValRat p B)*hv + z*kt
    have hcl : c*l=z*w := by
      change c*(i*padicValRat q A+j*padicValRat q B)=_
      linear_combination (padicValRat q A)*hu + (padicValRat q B)*hv + z*lw
    have cr (x y : ℤ) (h : c*x=z*y) : (c:ℝ)*x=(z:ℝ)*y := by exact_mod_cast h
    apply mul_left_cancel₀ (by exact_mod_cast hc : (c:ℝ)≠0)
    rw [mul_add,mul_add,←mul_assoc,←mul_assoc,←mul_assoc,←mul_assoc,cr _ _ hu,cr _ _ hv,cr _ _ hck,cr _ _ hcl]
    linear_combination (z:ℝ)*logeq
  rcases huv with h | h
  · exact transfer u i h (mul_comm ..) (cross.trans (mul_comm ..))
  · exact transfer v j h (cross.symm.trans (mul_comm ..)) (mul_comm ..)


theorem rational_detected {R : ℚ} (hR : 0 < R) (hne : R≠1) :
    ∃ s : ℕ, s.Prime ∧ padicValRat s R≠0 := by
  have positive := Rat.num_pos.mpr hR
  have hnum : R.num.natAbs≠0 := Int.natAbs_ne_zero.mpr positive.ne'
  have total : R.num.natAbs*R.den≠1 := by
    intro h
    have hx := Nat.eq_one_of_mul_eq_one_left h
    have hy := Nat.eq_one_of_mul_eq_one_right h
    have hnum1 : R.num=1 := by omega
    apply hne
    have hden1 : R.den=1 := by omega
    have eq := R.num_divInt_den.symm
    rw [hnum1,hden1] at eq
    simpa using eq
  obtain ⟨s,hs,hd⟩ := Nat.exists_prime_and_dvd total
  let : Fact s.Prime := ⟨hs⟩
  refine ⟨s,hs,?_⟩
  change (padicValNat s R.num.natAbs : ℤ)-padicValNat s R.den≠0
  apply sub_ne_zero.mpr
  rcases hs.dvd_mul.mp hd with hn | hd
  · have no : ¬s ∣ R.den := fun h => hs.ne_one (Nat.eq_one_of_dvd_coprimes R.reduced hn h)
    rw [padicValNat.eq_zero_of_not_dvd no]
    exact_mod_cast (dvd_iff_padicValNat_ne_zero hnum).mp hn
  · have no : ¬s ∣ R.num.natAbs := fun h => hs.ne_one (Nat.eq_one_of_dvd_coprimes R.reduced h hd)
    rw [padicValNat.eq_zero_of_not_dvd no]
    exact Ne.symm (by exact_mod_cast (dvd_iff_padicValNat_ne_zero R.den_ne_zero).mp hd)


end ShortRelation
end

section
namespace ShortRelation
private def jump (n : ℕ) : ℚ := ((n:ℚ)+1)/n
theorem coordinate {r n : ℕ} (hr : r.Prime) (hn : 0 < n) :
    padicValRat r (jump n)= ((n+1).factorization r:ℤ)-n.factorization r := by
  let : Fact r.Prime := ⟨hr⟩
  unfold jump
  rw [←Nat.cast_add_one,padicValRat.div (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)) (Nat.cast_ne_zero.mpr hn.ne'),
    padicValRat.of_nat,padicValRat.of_nat]
  simp [Nat.factorization_def _ hr]

theorem neighbor_height {r n a : ℕ} (hr : r.Prime) (hn : 0 < n) (na : n ≤ a) :
    (padicValRat r (jump n)).natAbs ≤ Nat.log 2 (a+1) := by
  let t:=Nat.log 2 (a+1)
  have bound {x : ℕ} (hx : 0 < x) (le : x ≤ a+1) : x.factorization r ≤ t := by
    apply Nat.le_log_of_pow_le (by decide)
    exact (Nat.pow_le_pow_left hr.two_le _).trans ((Nat.le_of_dvd hx (Nat.ordProj_dvd x r)).trans le)
  have f := bound hn (by omega)
  have g := bound (Nat.succ_pos n) (by omega)
  have c := coordinate hr hn
  change (n+1).factorization r ≤ t at g
  change (padicValRat r (jump n)).natAbs ≤ t
  rw [c];zify;rw [abs_le];constructor <;> omega

theorem collected_height {r n a : ℕ} (hr : r.Prime) (hn : 0 < n) (na : n ≤ a) {i j : ℤ}
    (hi : i.natAbs ≤ Nat.log 2 (a+1)) (hj : j.natAbs ≤ Nat.log 2 (a+1)) :
    (i*padicValRat r (jump a) + j*padicValRat r (jump n)).natAbs ≤ 2*(Nat.log 2 (a+1))^2 := by
  have za := neighbor_height hr (hn.trans_le na) (le_refl a)
  have zn := neighbor_height hr hn na
  have t := Int.natAbs_add_le (i*padicValRat r (jump a)) (j*padicValRat r (jump n))
  rw [Int.natAbs_mul,Int.natAbs_mul] at t
  exact t.trans (by nlinarith only [Nat.mul_le_mul hi za,Nat.mul_le_mul hj zn])

theorem relation_log_bound {p q a b : ℕ} {i j k l : ℤ}
    (hp : p.Prime) (hq : q.Prime) (ba : b ≤ a) (hb : 0 < b)
    (rel : (jump a)^i*(jump b)^j=(p:ℚ)^k*(q:ℚ)^l) :
    (b:ℝ)* |(k:ℝ)*Real.log p+(l:ℝ)*Real.log q| ≤ (i.natAbs:ℝ)+j.natAbs := by
  have a0 := hb.trans_le ba
  have ar : 0 < (a:ℝ) := by exact_mod_cast a0
  have br : 0 < (b:ℝ) := by exact_mod_cast hb
  have P : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have Q : 0 < (q:ℝ) := by exact_mod_cast hq.pos
  have bounds {n : ℕ} (hn : 0 < n) (bn : b ≤ n) :
      0 ≤ Real.log ((jump n:ℚ):ℝ) ∧ (b:ℝ)*Real.log ((jump n:ℚ):ℝ) ≤ 1 := by
    have nr : 0 < (n:ℝ) := by exact_mod_cast hn
    have je : ((jump n:ℚ):ℝ)=((n:ℝ)+1)/n := by simp [jump]
    have pos : 0 ≤ Real.log ((jump n:ℚ):ℝ) := by rw [je]; apply Real.log_nonneg; rw [le_div_iff₀ nr];linarith
    refine ⟨pos,?_⟩
    have h := Real.log_le_sub_one_of_pos (show 0 < ((n:ℝ)+1)/n by positivity)
    have h' := mul_le_mul_of_nonneg_right h nr.le
    simp only [sub_mul,div_mul_cancel₀ _ nr.ne',one_mul] at h'
    rw [←je] at h'
    have r : (b:ℝ) ≤ n := by exact_mod_cast bn
    linarith only [h',mul_le_mul_of_nonneg_right r pos]
  have ab := bounds a0 ba
  have bb := bounds hb le_rfl
  have az : 0 < jump a := by dsimp [jump];positivity
  have bz : 0 < jump b := by dsimp [jump];positivity
  have pp : 0 < (p:ℚ) := by exact_mod_cast hp.pos
  have qq : 0 < (q:ℚ) := by exact_mod_cast hq.pos
  have lg : (i:ℝ)*Real.log (jump a:ℚ)+(j:ℝ)*Real.log (jump b:ℚ)=(k:ℝ)*Real.log p+(l:ℝ)*Real.log q := by
    calc
      _ = Real.log ((↑((jump a)^i*(jump b)^j)):ℝ) := (log_linear_form _ _ az bz i j).symm
      _ = _ := by rw [rel,log_linear_form _ _ pp qq];push_cast;rfl
  have absum := abs_add_le ((i:ℝ)*Real.log (jump a:ℚ)) ((j:ℝ)*Real.log (jump b:ℚ))
  rw [lg,abs_mul,abs_mul,abs_of_nonneg ab.1,abs_of_nonneg bb.1] at absum
  have cut : (b:ℝ)* |(k:ℝ)*Real.log p+(l:ℝ)*Real.log q| ≤ |(i:ℝ)| + |(j:ℝ)| := by
    nlinarith only [mul_le_mul_of_nonneg_left absum br.le,mul_le_mul_of_nonneg_left ab.2 (abs_nonneg (i:ℝ)),mul_le_mul_of_nonneg_left bb.2 (abs_nonneg (j:ℝ))]
  simpa only [Nat.cast_natAbs,Int.cast_abs] using cut


end ShortRelation
end

section
namespace ShortRelation

private theorem smooth {p q : ℕ} {A : ℚ} (hp : p.Prime) (hq : q.Prime) (pq : p≠q)
    (az : 0 < A) (outside : ∀ r : ℕ, r.Prime → r≠p → r≠q → padicValRat r A=0) :
    A=(p:ℚ)^(padicValRat p A)*(q:ℚ)^(padicValRat q A) := by
  have pp : 0 < (p:ℚ) := by exact_mod_cast hp.pos
  have qq : 0 < (q:ℚ) := by exact_mod_cast hq.pos
  let D:=(p:ℚ)^(padicValRat p A)*(q:ℚ)^(padicValRat q A)
  have dpos : 0 < D := mul_pos (zpow_pos pp _) (zpow_pos qq _)
  by_contra ne
  have h : A/D≠1 := fun e => ne ((div_eq_one_iff_eq dpos.ne').mp e)
  obtain ⟨r,hr,diff⟩:=rational_detected (div_pos az dpos) h
  let : Fact r.Prime := ⟨hr⟩
  rw [padicValRat.div az.ne' dpos.ne'] at diff
  dsimp only [D] at diff
  rw [vlinear hr pp.ne' qq.ne'] at diff
  by_cases rp : r=p
  · subst r
    simp [padicValRat.self hp.one_lt,vprime_other hp hq pq] at diff
  by_cases rq : r=q
  · subst r
    simp [padicValRat.self hq.one_lt,vprime_other hq hp pq.symm] at diff
  simp [outside r hr rp rq,vprime_other hr hp rp,vprime_other hr hq rq] at diff

theorem short_relation {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime) (pq : p≠q)
    (hb : 0 < b) (ba : b ≤ a)
    (dep : ∃ u v t w : ℤ, (u≠0 ∨ v≠0) ∧ (jump a)^u*(jump b)^v=(p:ℚ)^t*(q:ℚ)^w) :
    let t:=Nat.log 2 (a+1)
    ∃ i j k l : ℤ, (i≠0 ∨ j≠0) ∧ i.natAbs ≤ t ∧ j.natAbs ≤ t ∧
      k.natAbs ≤ 2*t^2 ∧ l.natAbs ≤ 2*t^2 ∧ (jump a)^i*(jump b)^j=(p:ℚ)^k*(q:ℚ)^l := by
  intro t
  have ha:=hb.trans_le ba
  have az : 0 < jump a := by dsimp [jump];positivity
  have bz : 0 < jump b := by dsimp [jump];positivity
  by_cases ex : ∃ r : ℕ, r.Prime ∧ r≠p ∧ r≠q ∧ (padicValRat r (jump b)≠0 ∨ -padicValRat r (jump a)≠0)
  · obtain ⟨r,hr,rp,rq,row⟩:=ex
    let i:=padicValRat r (jump b)
    let j:= -padicValRat r (jump a)
    have ib : i.natAbs ≤ t := neighbor_height hr hb ba
    have jb : j.natAbs ≤ t := by simpa [j,t] using neighbor_height hr ha le_rfl
    refine ⟨i,j,_,_,row,ib,jb,collected_height hp hb ba ib jb,collected_height hq hb ba ib jb,?_⟩
    simpa [i,j] using (rank_test hp hq pq hr rp rq az bz row 1 (by decide)).2 dep
  · have out (r:ℕ) (hr:r.Prime) (rp:r≠p) (rq:r≠q) : padicValRat r (jump a)=0 := by
      by_contra nz
      exact ex ⟨r,hr,rp,rq,Or.inr (neg_ne_zero.mpr nz)⟩
    have ht : 1 ≤ t := Nat.le_log_of_pow_le (by decide) (by change 2 ≤ a+1;omega)
    have hcap : t ≤ 2*t^2 := by nlinarith [Nat.le_self_pow (by decide : 2≠0) t]
    exact ⟨1,0,_,_,Or.inl one_ne_zero,ht,by simp,(neighbor_height hp ha le_rfl).trans hcap,
      (neighbor_height hq ha le_rfl).trans hcap,by simpa using smooth hp hq pq az out⟩

theorem nonzero_base {p q a b : ℕ} {ε : ℝ} {i j k l : ℤ}
    (hp : p.Prime) (hq : q.Prime) (pq : p≠q) (ha : 0 < a) (hb : 0 < b) (he : 0 < ε)
    (ep : (p:ℝ)^ε=((a:ℝ)+1)/a) (eq : (q:ℝ)^ε=((b:ℝ)+1)/b)
    (nz : i≠0 ∨ j≠0) (rel : (jump a)^i*(jump b)^j=(p:ℚ)^k*(q:ℚ)^l) :
    k≠0 ∨ l≠0 := by
  by_contra! z
  have az : 0 < jump a := by dsimp [jump];positivity
  have bz : 0 < jump b := by dsimp [jump];positivity
  have one : (jump a)^i*(jump b)^j=1 := by simpa [z.1,z.2] using rel
  have h:=congrArg (fun x:ℚ => Real.log (x:ℝ)) one
  change Real.log (↑((jump a)^i*(jump b)^j):ℝ)=Real.log (↑(1:ℚ):ℝ) at h
  rw [log_linear_form _ _ az bz] at h
  simp [jump,←ep,←eq,Real.log_rpow (show 0 < (p:ℝ) by exact_mod_cast hp.pos),
    Real.log_rpow (show 0 < (q:ℝ) by exact_mod_cast hq.pos)] at h
  apply prime_log_pair hp hq pq nz
  apply mul_left_cancel₀ he.ne'
  linear_combination h

end ShortRelation
end


section
namespace HermiteGap

private noncomputable def nodeAtom (a d : ℕ) (x : ℝ) : ℝ :=
  Real.exp (a*x)*x^d/d.factorial

/-- Confluent divided differences of t ↦ exp(tx) at a sequence of
nondecreasing nonnegative integral nodes. -/
private noncomputable def diff (v : ℕ → ℕ) : ℕ → ℕ → ℝ → ℝ
  | 0,i,x => nodeAtom (v i) 0 x
  | d+1,i,x =>
    if v i=v (i+(d+1)) then nodeAtom (v i) (d+1) x
    else (diff v d (i+1) x-diff v d i x)/(v (i+(d+1))- (v i:ℝ))

theorem diff_flat (v : ℕ → ℕ) {d i : ℕ} (h : v i=v (i+d)) (x : ℝ) :
    diff v d i x=nodeAtom (v i) d x := by
  cases d with
  | zero => rfl
  | succ d => simp only [diff,if_pos h]

theorem atom_zero_deriv (a : ℕ) (x : ℝ) :
    HasDerivAt (nodeAtom a 0) (a*nodeAtom a 0 x) x := by
  unfold nodeAtom
  simpa [mul_comm] using ((hasDerivAt_id x).const_mul (a:ℝ)).exp

theorem atom_deriv (a d : ℕ) (x : ℝ) :
    HasDerivAt (nodeAtom a (d+1)) (a*nodeAtom a (d+1) x+nodeAtom a d x) x := by
  have g:=((((hasDerivAt_id x).const_mul (a:ℝ)).exp).mul (hasDerivAt_pow (d+1) x)).div_const ((d+1).factorial:ℝ)
  apply g.congr_deriv
  simp [nodeAtom,Nat.factorial_succ]
  field_simp
  <;> ring

theorem diff_deriv (v : ℕ → ℕ) (ord : Monotone v) (d i : ℕ) (x : ℝ) :
    HasDerivAt (diff v (d+1) i) (v i*diff v (d+1) i x+diff v d (i+1) x) x ∧
    HasDerivAt (diff v (d+1) i) (v (i+(d+1))*diff v (d+1) i x+diff v d i x) x := by
  induction d generalizing i with
  | zero =>
    by_cases h : v i=v (i+1)
    · have f : diff v 1 i=nodeAtom (v i) 1 := funext (diff_flat v h)
      simp only [f,diff,←h]
      exact ⟨atom_deriv (v i) 0 x,atom_deriv (v i) 0 x⟩
    · have nz : (v (i+1):ℝ)-v i≠0 := sub_ne_zero.mpr (by exact_mod_cast Ne.symm h)
      have g:=((atom_zero_deriv (v (i+1)) x).sub (atom_zero_deriv (v i) x)).div_const ((v (i+1):ℝ)-v i)
      simp only [diff,if_neg h]
      constructor <;> apply g.congr_deriv <;> field_simp [nz] <;> ring
  | succ d ih =>
    by_cases h : v i=v (i+(d+1+1))
    · have s : v i=v (i+1) := le_antisymm (ord (by omega)) (h ▸ ord (by omega))
      have u : v i=v (i+(d+1)) := le_antisymm (ord (by omega)) (h ▸ ord (by omega))
      have z : v (i+1)=v (i+1+(d+1)) := by rw [←s,show i+1+(d+1)=i+(d+1+1) by omega,h]
      have f : diff v (d+1+1) i=nodeAtom (v i) (d+1+1) := funext (diff_flat v h)
      simp only [f,diff_flat v z,diff_flat v u,←h,←s]
      exact ⟨atom_deriv (v i) (d+1) x,atom_deriv (v i) (d+1) x⟩
    · have nz : (v (i+(d+1+1)):ℝ)-v i≠0 := sub_ne_zero.mpr (by exact_mod_cast Ne.symm h)
      have g:=(((ih (i+1)).2).sub ((ih i).1)).div_const ((v (i+(d+1+1)):ℝ)-v i)
      rw [show i+1+(d+1)=i+(d+1+1) by omega] at g
      have form (y : ℝ) : diff v (d+1+1) i y =
          (diff v (d+1) (i+1) y-diff v (d+1) i y)/((v (i+(d+1+1)):ℝ)-v i) := by
        rw [diff,if_neg h]
      constructor <;> rw [funext form] <;> apply g.congr_deriv <;> field_simp [nz] <;> ring

theorem diff_origin (v : ℕ → ℕ) (d i : ℕ) : diff v (d+1) i 0=0 := by
  induction d generalizing i with
  | zero => by_cases h : v i=v (i+1) <;> simp [diff,h,nodeAtom]
  | succ d ih =>
    rw [diff]
    split
    · simp [nodeAtom]
    · rw [ih,ih];simp

end HermiteGap
end

section
namespace HermiteGap

private theorem nonneg_from_deriv {f : ℝ→ℝ} (init : 0 ≤ f 0)
    (step : ∀ x : ℝ, 0 ≤ x → ∃ z : ℝ, HasDerivAt f z x ∧ 0 ≤ z)
    {x : ℝ} (hx : 0 ≤ x) : 0 ≤ f x := by
  have mon : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · intro y hy
      obtain ⟨z,h,_⟩:=step y hy
      exact h.continuousAt.continuousWithinAt
    · intro y hy
      obtain ⟨z,h,_⟩:=step y (interior_subset hy)
      exact h.differentiableAt.differentiableWithinAt
    · intro y hy
      obtain ⟨z,h,hz⟩:=step y (interior_subset hy)
      rwa [h.deriv]
  exact init.trans (mon (by simp) hx hx)

private theorem monoExp (s : ℝ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => Real.exp (s*y)) (s*Real.exp (s*x)) x := by
  simpa [mul_comm] using ((hasDerivAt_id x).const_mul s).exp

/-- The normalized exponential divided difference is trapped between
its value for constant nodes zero and its value for constant nodes s. -/
theorem diff_bounds (v : ℕ→ℕ) (ord : Monotone v) (d i s : ℕ)
    (top : v (i+d) ≤ s) {x : ℝ} (hx : 0 ≤ x) :
    x^d/d.factorial ≤ diff v d i x ∧
    diff v d i x ≤ Real.exp (s*x)*(x^d/d.factorial) := by
  induction d generalizing i x with
  | zero =>
    have lo := Real.one_le_exp (mul_nonneg (Nat.cast_nonneg (v i)) hx)
    have vs : (v i:ℝ) ≤ s := by exact_mod_cast (show v i ≤ s by simpa using top)
    have up := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right vs hx)
    simpa [diff,nodeAtom] using And.intro lo up
  | succ d ih =>
    have ht : v (i+1+d) ≤ s := by simpa [Nat.add_assoc,Nat.add_comm 1 d] using top
    let F:=diff v (d+1) i
    let G:=diff v d (i+1)
    have fd (y:ℝ) : HasDerivAt F ((v i:ℝ)*F y+G y) y := (diff_deriv v ord d i y).1
    have f0 : F 0=0 := diff_origin v d i
    have gsize (y : ℝ) (yy : 0 ≤ y) := ih (i+1) ht yy
    have gn (y : ℝ) (yy : 0 ≤ y) : 0 ≤ G y := (by positivity : 0 ≤ y^d/(d.factorial:ℝ)).trans (gsize y yy).1
    have fp (y : ℝ) (yy : 0 ≤ y) : 0 ≤ F y := by
      have z : 0 ≤ Real.exp (-(v i:ℝ)*y)*F y := by
        apply nonneg_from_deriv (f:=fun t => Real.exp (-(v i:ℝ)*t)*F t) (by simp [f0]) _ yy
        intro t tt
        refine ⟨_,(monoExp (-(v i:ℝ)) t).mul (fd t),?_⟩
        nlinarith only [mul_nonneg (Real.exp_pos (-(v i:ℝ)*t)).le (gn t tt)]
      exact nonneg_of_mul_nonneg_right z (Real.exp_pos _)
    have zeroA (y:ℝ) (h:ℕ) : nodeAtom 0 h y=y^h/h.factorial := by simp [nodeAtom]
    have ad (y:ℝ) : HasDerivAt (fun t : ℝ=>t^(d+1)/(d+1).factorial) (y^d/d.factorial) y := by
      have h:=atom_deriv 0 d y
      simpa only [funext (fun t => zeroA t (d+1)),zeroA,Nat.cast_zero,zero_mul,zero_add] using h
    constructor
    · apply sub_nonneg.mp
      apply nonneg_from_deriv (f:=fun t => F t-t^(d+1)/(d+1).factorial) (by simp [f0]) _ hx
      intro y yy
      refine ⟨_,(fd y).sub (ad y),?_⟩
      linarith only [(gsize y yy).1,mul_nonneg (Nat.cast_nonneg (α:=ℝ) (v i)) (fp y yy)]
    · have upper : 0 ≤ x^(d+1)/(d+1).factorial-Real.exp (-(s:ℝ)*x)*F x := by
        apply nonneg_from_deriv (f:=fun t => t^(d+1)/(d+1).factorial-Real.exp (-(s:ℝ)*t)*F t) (by simp [f0]) _ hx
        intro y yy
        refine ⟨_,(ad y).sub ((monoExp (-(s:ℝ)) y).mul (fd y)),?_⟩
        have inv : Real.exp (-(s:ℝ)*y)*Real.exp (s*y)=1 := by rw [←Real.exp_add];simp
        have gg:=mul_le_mul_of_nonneg_left (gsize y yy).2 (Real.exp_pos (-(s:ℝ)*y)).le
        rw [←mul_assoc,inv,one_mul] at gg
        have vs : (v i:ℝ) ≤ s := by exact_mod_cast (ord (show i ≤ i+(d+1) by omega)).trans top
        change Real.exp (-(s:ℝ)*y)*G y ≤ _ at gg
        nlinarith only [gg,mul_nonneg (sub_nonneg.mpr vs) (mul_nonneg (Real.exp_pos (-(s:ℝ)*y)).le (fp y yy))]
      have e : Real.exp (s*x)*Real.exp (-(s:ℝ)*x)=1 := by rw [←Real.exp_add];simp
      have z:=mul_le_mul_of_nonneg_left (sub_nonneg.mp upper) (Real.exp_pos (s*x)).le
      rwa [←mul_assoc,e,one_mul] at z

end HermiteGap
end

section
namespace HermiteGap
private theorem flat_integral (p V M n a d : ℕ) (vp : 0 < V) (dn : d ≤ n) :
    ∃ z:ℤ, ((n.factorial*V^n:ℕ):ℝ)*((p:ℝ)^a*((M:ℝ)/V)^d/d.factorial)=z := by
  obtain ⟨m,hm⟩:=Nat.factorial_dvd_factorial dn
  refine ⟨(m:ℤ)*(V:ℤ)^(n-d)*(p:ℤ)^a*(M:ℤ)^d,?_⟩
  have z : (V:ℝ)^(n-d)*(V:ℝ)^d=(V:ℝ)^n := by rw [←pow_add,Nat.sub_add_cancel dn]
  rw [Nat.cast_mul,hm,Nat.cast_mul,Nat.cast_pow,←z,div_pow]
  push_cast
  field_simp
  <;> ring

theorem leaf_bound {p V M n a d s : ℕ} {X : ℝ} (vp : 0 < V) (dn : d ≤ n)
    (as' : a ≤ s) (pp : 1 ≤ p) (xp : 1 ≤ X)
    (lx : |Real.log p| ≤ X) (tx : |(M:ℝ)/V| ≤ X) :
    ∃ y : ℝ, (∃ z:ℤ, ((n.factorial*V^n:ℕ):ℝ)*y=z) ∧
      |nodeAtom a d (Real.log p)-y| ≤ (p:ℝ)^s*n*X^n*|Real.log p-(M:ℝ)/V| := by
  let x:=Real.log (p:ℝ)
  let T:ℝ:=(M:ℝ)/V
  let y:ℝ:=(p:ℝ)^a*T^d/d.factorial
  refine ⟨y,flat_integral p V M n a d vp dn,?_⟩
  have pi : 0 < (p:ℝ) := by exact_mod_cast (show 0 < p by omega)
  have val : Real.exp ((a:ℝ)*x)=(p:ℝ)^a := by dsimp [x];rw [Real.exp_nat_mul,Real.exp_log pi]
  change |nodeAtom a d x-y| ≤ _
  rw [nodeAtom,val]
  dsimp only [y]
  rw [←sub_div,←mul_sub,abs_div,abs_mul,abs_of_nonneg (pow_nonneg pi.le _),
    abs_of_pos (show 0 < (d.factorial:ℝ) by positivity)]
  apply (div_le_self (by positivity) (by exact_mod_cast Nat.factorial_pos d)).trans
  have powb : |x^d-T^d| ≤ |x-T| *n*X^n := by
    apply (abs_pow_sub_pow_le x T d).trans
    have le : max |x| |T| ≤ X := max_le lx tx
    gcongr
    exact (pow_le_pow_left₀ (le_max_of_le_left (abs_nonneg x)) le _).trans (pow_le_pow_right₀ xp (by omega))
  have pp' : 1 ≤ (p:ℝ) := by exact_mod_cast pp
  calc
    _ ≤ (p:ℝ)^s*(|x-T| *n*X^n) := mul_le_mul (pow_le_pow_right₀ pp' as') powb (abs_nonneg _) (by positivity)
    _ = _ := by ring

end HermiteGap
end

section
namespace HermiteGap
private def den (L : ℕ→ℕ) : ℕ→ℕ
  | 0 => 1
  | d+1 => den L d*L (d+1)

/-- Rounding commutes with the divided-difference recursion after clearing
one lcm factor per unequal-node step. Equal-node leaves are supplied by
the rational evaluations of the monomials. -/
theorem round_variable (v : ℕ→ℕ) (ord : Monotone v) (L : ℕ→ℕ) (D N : ℕ) (x E : ℝ)
    (ep : 0 ≤ E) (divs : ∀ i k : ℕ, i+k ≤ N → v i < v (i+k) → v (i+k)-v i∣L k)
    (leaf : ∀ d i : ℕ, i+d ≤ N → v i=v (i+d) →
      ∃ y : ℝ, (∃ z:ℤ,(D:ℝ)*y=z) ∧ |nodeAtom (v i) d x-y| ≤ E)
    (d i : ℕ) (hi : i+d ≤ N) :
    ∃ y : ℝ, (∃ z : ℤ, (den L d:ℝ)*D*y=z) ∧ |diff v d i x-y| ≤ (2:ℝ)^d*E := by
  induction d generalizing i with
  | zero =>
    obtain ⟨y,zv,g⟩:=leaf 0 i hi (by simp)
    exact ⟨y,by simpa [den] using zv,by simpa [diff] using g⟩
  | succ d ih =>
    by_cases h : v i=v (i+(d+1))
    · obtain ⟨y,⟨z,lz⟩,g⟩:=leaf (d+1) i hi h
      refine ⟨y,⟨(den L (d+1):ℤ)*z,?_⟩,?_⟩
      · push_cast;rw [mul_assoc,lz]
      · rw [diff_flat v h]
        exact g.trans (le_mul_of_one_le_left ep (one_le_pow₀ (by norm_num)))
    · have lt : v i < v (i+(d+1)) := lt_of_le_of_ne (ord (by omega)) h
      obtain ⟨r,hr⟩:=divs i (d+1) hi lt
      have dr : (v i:ℝ) < v (i+(d+1)) := by exact_mod_cast lt
      let t:ℝ:=v (i+(d+1))-(v i:ℝ)
      have ot : 1 ≤ t := by
        dsimp [t]
        have z : (v i:ℝ)+1 ≤ v (i+(d+1)) := by exact_mod_cast lt
        linarith
      have lrt : (L (d+1):ℝ)=t*r := by dsimp [t];rw [hr,Nat.cast_mul,Nat.cast_sub lt.le]
      obtain ⟨u,⟨z,zu⟩,gu⟩:=ih (i+1) (by omega)
      obtain ⟨w,⟨e,ew⟩,gw⟩:=ih i (by omega)
      refine ⟨(u-w)/t,⟨(r:ℤ)*(z-e),?_⟩,?_⟩
      · push_cast
        rw [←zu,←ew,den,Nat.cast_mul]
        field_simp [show t≠0 by linarith]
        linear_combination (den L d:ℝ)*D*(u-w)*lrt
      · rw [diff,if_neg h]
        change |(diff v d (i+1) x-diff v d i x)/t-(u-w)/t| ≤ _
        rw [←sub_div,show diff v d (i+1) x-diff v d i x-(u-w)=
          (diff v d (i+1) x-u)-(diff v d i x-w) by ring,abs_div,abs_of_pos (by linarith : 0 < t)]
        apply (div_le_self (abs_nonneg _) ot).trans
        have tri:=abs_sub_le (diff v d (i+1) x-u) 0 (diff v d i x-w)
        simp only [sub_zero,zero_sub,abs_neg] at tri
        rw [pow_succ]
        linarith


private def span (n d : ℕ) : ℕ := max 1 (d/n)*(d/n+1)

theorem span_div {n : ℕ} (nn : 0 < n) (i d : ℕ) (lt : i/n < (i+d)/n) :
    (i+d)/n-i/n∣span n d := by
  have a:=Nat.mod_add_div i n
  have b:=Nat.mod_add_div d n
  have ri:=Nat.mod_lt i nn
  have rd:=Nat.mod_lt d nn
  have lo : i/n+d/n ≤ (i+d)/n := (Nat.le_div_iff_mul_le nn).mpr (by nlinarith only [a,b,show 0 ≤ i%n by omega,show 0 ≤ d%n by omega])
  have hi : (i+d)/n < i/n+d/n+2 := (Nat.div_lt_iff_lt_mul nn).mpr (by nlinarith only [a,b,ri,rd])
  by_cases zero : d/n=0
  · have one : (i+d)/n-i/n=1 := by omega
    simp [one]
  have h : max 1 (d/n)=d/n := max_eq_right (by omega)
  rcases (show (i+d)/n-i/n=d/n ∨ (i+d)/n-i/n=d/n+1 by omega) with e|e
  · simp [span,h,e]
  · simp [span,h,e]

theorem span_bound {n d : ℕ} (nn : 0 < n) (bound : d ≤ 16*n) : den (span n) d ≤ 512^d := by
  induction d with
  | zero => simp [den]
  | succ d ih =>
    have ce : (d+1)/n ≤ 16 := by
      simpa [Nat.mul_div_cancel _ nn] using (show (d+1)/n ≤ (16*n)/n from Nat.div_le_div_right bound)
    have sb : span n (d+1) ≤ 512 := by
      have a : max 1 ((d+1)/n) ≤ 16 := max_le (by decide) ce
      exact (Nat.mul_le_mul a (show (d+1)/n+1 ≤ 17 by omega)).trans (by decide)
    rw [den,pow_succ];exact Nat.mul_le_mul (ih (by omega)) sb

theorem den_pos (n k : ℕ) : 0 < den (span n) k := by
  induction k with
  | zero => simp [den]
  | succ k ih =>
    rw [den]; apply Nat.mul_pos ih
    dsimp [span];exact Nat.mul_pos (lt_of_lt_of_le (by decide : 0 < 1) (le_max_left ..)) (Nat.succ_pos _)

end HermiteGap
end

section
namespace HermiteGap

theorem fstep (n r : ℕ) : n.factorial*n^r ≤ (n+r).factorial := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ,←Nat.mul_assoc,Nat.add_succ,Nat.factorial_succ]
    exact (Nat.mul_le_mul ih (show n ≤ n+r+1 by omega)).trans_eq (Nat.mul_comm ..)

end HermiteGap
end

section
namespace HermiteGap

theorem mul2 {a b u v : ℕ} (x : a ≤ 2^u) (y : b ≤ 2^v) : a*b ≤ 2^(u+v) := by
  rw [pow_add];exact Nat.mul_le_mul x y

theorem pow2 {a u : ℕ} (x : a ≤ 2^u) (k : ℕ) : a^k ≤ 2^(u*k) := by
  rw [pow_mul];exact Nat.pow_le_pow_left x k

end HermiteGap
end

section
namespace HermiteGap
private theorem sharp_round_gap {F y U D E : ℝ} {z : ℤ} (du : D ≤ U) (dp : 1 ≤ D) (up : 1 ≤ U) (ep : 0 ≤ E)
    (pos : 0 ≤ F) (lo : 1 ≤ U*F) (hi : 2*D*F ≤ 1)
    (eq : D*y=z) (er : |F-y| ≤ U*E) : 1 ≤ 2*U^2*E := by
  have uu : 0 ≤ U := by linarith
  have dd : 0 < D := by linarith
  have e0 : 0 ≤ U^2*E := by positivity
  by_cases zz : z=0
  · rw [zz,Int.cast_zero] at eq
    have yy := (mul_eq_zero.mp eq).resolve_left dd.ne'
    rw [yy,sub_zero,abs_of_nonneg pos] at er
    nlinarith only [lo,e0,mul_le_mul_of_nonneg_left er uu]
  · have za : (1:ℝ) ≤ |(z:ℝ)| := by exact_mod_cast Int.one_le_abs zz
    rw [←eq,abs_mul,abs_of_pos dd] at za
    have tr:=abs_sub_le y F 0
    rw [sub_zero,sub_zero,abs_sub_comm y F,abs_of_nonneg pos] at tr
    have r : D*|F-y| ≤ U*(U*E) := mul_le_mul du er (abs_nonneg _) uu
    nlinarith only [za,hi,r,mul_le_mul_of_nonneg_left tr dd.le]

set_option maxHeartbeats 700000 in
theorem window_measure {s n X p M V U : ℕ} (nn : 0 < n) (pp : 2 ≤ p) (vp : 0 < V) (xo : 1 ≤ X)
    (lx : |Real.log p| ≤ X) (tx : |(M:ℝ)/V| ≤ X)
    (budgets : let d:=s*n
      let D:=den (span n) d*n.factorial*V^n
      2*D*p^s*X^d ≤ d.factorial ∧ D ≤ U ∧ 2^d*p^s*n*X^n ≤ U ∧ 2^d*d.factorial ≤ U) :
    1 ≤ 2*(U:ℝ)^2*|Real.log p-(M:ℝ)/V| := by
  let d:=s*n
  let B:=den (span n) d
  let D:=B*n.factorial*V^n
  change 2*D*p^s*X^d ≤ d.factorial ∧ D ≤ U ∧ 2^d*p^s*n*X^n ≤ U ∧ 2^d*d.factorial ≤ U at budgets
  let v:=fun i : ℕ => i/n
  let x:=Real.log (p:ℝ)
  let T:ℝ:=(M:ℝ)/V
  let F:=diff v d 0 x
  let E:=|x-T|
  have hp : 0 < (p:ℝ) := by exact_mod_cast (show 0 < p by omega)
  have vl (i : ℕ) (hi : i ≤ d) : v i ≤ s := by
    dsimp [v]
    simpa [d,Nat.mul_div_cancel _ nn] using (show i/n ≤ d/n from Nat.div_le_div_right hi)
  have ov : Monotone v := fun _ _ hij => Nat.div_le_div_right hij
  have rr : 1/2 ≤ x := by
    have h:=Real.log_le_log (by norm_num : 0 < (2:ℝ)) (by exact_mod_cast pp : (2:ℝ) ≤ p)
    linarith [Real.log_two_gt_d9]
  have x0 : 0 ≤ x := by linarith
  have xs : x ≤ X := (le_abs_self _).trans lx
  have leaf (h i : ℕ) (hi : i+h ≤ d) (flat : v i=v (i+h)) : h ≤ n := by
    by_contra! big
    have z:=ov (show i+n ≤ i+h by omega)
    change (i+n)/n ≤ (i+h)/n at z
    change i/n=(i+h)/n at flat
    rw [Nat.add_div_right _ nn,←flat] at z
    omega
  have dv (i h : ℕ) (_ : i+h ≤ d) (lt : v i < v (i+h)) : v (i+h)-v i∣span n h := span_div nn i h lt
  have bigE : 0 ≤ (p:ℝ)^s*n*(X:ℝ)^n*E := mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hp.le _) (Nat.cast_nonneg _)) (pow_nonneg (Nat.cast_nonneg _) _)) (abs_nonneg _)
  obtain ⟨y,⟨z,ze⟩,err⟩:=round_variable v ov (span n) (n.factorial*V^n) d x _ bigE dv (fun h i hi flat =>
    leaf_bound vp (leaf h i hi flat) (vl i (by omega)) (by omega) (by exact_mod_cast xo) lx tx) d 0 (by omega)
  have dz : (D:ℝ)*y=z := by simpa [D,B,mul_assoc] using ze
  have dd : 1 ≤ (D:ℝ) := by exact_mod_cast (show 0 < D by dsimp [D,B];exact Nat.mul_pos (Nat.mul_pos (den_pos n d) (Nat.factorial_pos _)) (pow_pos vp _))
  have ub : (D:ℝ) ≤ U := by exact_mod_cast budgets.2.1
  have uo : 1 ≤ (U:ℝ) := dd.trans ub
  have h0:=diff_bounds v ov d 0 s (vl _ (by omega)) x0
  have ee : Real.exp ((s:ℝ)*x)=(p:ℝ)^s := by
    dsimp [x];rw [Real.exp_nat_mul,Real.exp_log hp]
  rw [ee] at h0
  change x^d/d.factorial ≤ F ∧ F ≤ (p:ℝ)^s*(x^d/d.factorial) at h0
  have df : 0 < (d.factorial:ℝ) := by positivity
  have fpos : 0 ≤ F := (by positivity : 0 ≤ x^d/(d.factorial:ℝ)).trans h0.1
  have lo : 1 ≤ (U:ℝ)*F := by
    have pwr:=pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) rr d
    have xp' : 1 ≤ (2:ℝ)^d*x^d := by
      rw [div_pow,one_pow] at pwr
      have z':=(div_le_iff₀ (by positivity : (0:ℝ) < 2^d)).mp pwr
      simpa [mul_comm] using z'
    have u : (2:ℝ)^d*d.factorial ≤ U := by exact_mod_cast budgets.2.2.2
    have lo' := (div_le_iff₀ df).mp h0.1
    nlinarith only [xp',mul_le_mul_of_nonneg_left lo' (by positivity : (0:ℝ) ≤ 2^d),
      mul_le_mul_of_nonneg_right u fpos]
  have hi : 2*(D:ℝ)*F ≤ 1 := by
    have bu : 2*(D:ℝ)*(p:ℝ)^s*(X:ℝ)^d ≤ d.factorial := by exact_mod_cast budgets.1
    have uu : 2*(D:ℝ)*(p:ℝ)^s*x^d ≤ d.factorial :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ x0 xs d) (by positivity)).trans bu
    have temp := mul_le_mul_of_nonneg_left h0.2 (show 0 ≤ 2*(D:ℝ) by positivity)
    apply temp.trans
    rw [←mul_div_assoc,←mul_div_assoc]
    exact (div_le_one df).mpr (by simpa [mul_assoc] using uu)
  have er : |F-y| ≤ (U:ℝ)*E := by
    have coef : (2:ℝ)^d*(p:ℝ)^s*n*(X:ℝ)^n ≤ U := by exact_mod_cast budgets.2.2.1
    exact err.trans (by simpa [mul_assoc] using mul_le_mul_of_nonneg_right coef (abs_nonneg (x-T)))
  exact sharp_round_gap ub dd uo (abs_nonneg _) fpos lo hi dz er

end HermiteGap
end

section
namespace CollisionMeasure
open HermiteGap
theorem wide_budget {h n d X B p V : ℕ} (hh : 15 ≤ h) (en : n=2^(7*h))
    (ed : d=16*n) (bd : B ≤ 512^d) (xb : X ≤ 2^(4*h)) (pb : p ≤ 2^n) (vb : V ≤ 2^(26*h)) :
    let D:=B*n.factorial*V^n
    let U : ℕ :=2^((160+120*h)*n)
    2*D*p^16*X^d ≤ d.factorial ∧ D ≤ U ∧ 2^d*p^16*n*X^n ≤ U ∧ 2^d*d.factorial ≤ U := by
  intro D U
  have nn : 1 ≤ n := en ▸ Nat.one_le_two_pow
  have hn : h ≤ n := by
    rw [en];exact (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have base : B ≤ 2^(9*d) := bd.trans_eq (by rw [pow_mul];rfl)
  have n2 : n ≤ 2^(7*h) := en.le
  have f:=(Nat.factorial_le_pow n).trans (pow2 n2 n)
  have v:=pow2 vb n
  have p16:=pow2 pb 16
  have x16:=pow2 xb d
  have np {r s:ℕ} (le:r ≤ s) : 2^r ≤ 2^s := Nat.pow_le_pow_right (by decide) le
  have h64:=Nat.mul_le_mul_right n hh
  have fn:=fstep n (15*n)
  rw [show n+15*n=d by omega] at fn
  have prod : 2*B*V^n*p^16*X^d ≤ n^(15*n) := by
    apply (mul2 (mul2 (mul2 (mul2 (show 2 ≤ 2^1 by decide) base) v) p16) x16).trans
    calc
      _ ≤ 2^((7*h)*(15*n)) := by
        apply np
        rw [ed];nlinarith only [h64,nn]
      _ = _ := by rw [pow_mul,←en]
  refine ⟨?_,?_,?_,?_⟩
  · exact (show 2*D*p^16*X^d=n.factorial*(2*B*V^n*p^16*X^d) by dsimp [D];ring) ▸
      (Nat.mul_le_mul_left _ prod).trans fn
  · apply (mul2 (mul2 base f) v).trans
    apply np
    rw [ed];nlinarith only [nn,show 0 ≤ h*n by omega]
  · apply (mul2 (mul2 (mul2 (le_refl (2^d)) p16) n2) (pow2 xb n)).trans
    apply np
    rw [ed];nlinarith only [hn,nn,h64,show 0 ≤ h*n by omega]
  · have dc : d ≤ 2^(4+7*h) := ed ▸ mul2 (by decide : 16 ≤ 2^4) n2
    apply (mul2 (le_refl (2^d)) ((Nat.factorial_le_pow d).trans (pow2 dc d))).trans
    apply np
    rw [ed];nlinarith only [nn,show 0 ≤ h*n by omega]

theorem wide_measure {h X p M V : ℕ} (hh : 15 ≤ h) (pp : 2 ≤ p) (vp : 0 < V)
    (xo : 1 ≤ X) (xb : X ≤ 2^(4*h)) (pb : p ≤ 2^(2^(7*h))) (vb : V ≤ 2^(26*h))
    (lx : |Real.log p| ≤ X) (tx : |(M:ℝ)/V| ≤ X) :
    let n:=2^(7*h)
    let U : ℕ :=2^((160+120*h)*n)
    1 ≤ 2*(U:ℝ)^2*|Real.log p-(M:ℝ)/V| := by
  intro n U
  have nn : 0 < n := pow_pos (by decide) _
  apply window_measure (s:=16) nn pp vp xo lx tx
  exact wide_budget (n:=n) hh rfl rfl (span_bound nn le_rfl) xb pb vb

end CollisionMeasure
end

section
namespace CollisionMeasure
private theorem abs_nat (z : ℤ) : |(z:ℝ)|=(z.natAbs:ℝ) := by
  change |(z:ℝ)|=Nat.cast z.natAbs
  rw [←Int.cast_natCast (R:=ℝ),Int.natCast_natAbs,Int.cast_abs]

theorem size_from_measure {b T h p : ℕ} {V M : ℤ} (hh : 15 ≤ h) (pp : 2 ≤ p)
    (bb : 0 < b) (tp : 0 < T) (th : T ≤ 2^(8*(h+1))) (ph : Nat.log 2 p+2 ≤ 2^(4*h))
    (mn : M≠0) (mh : M.natAbs ≤ 8*T^3)
    (residual : (b:ℝ)*|(V:ℝ)*Real.log p-M| ≤ 24*(T:ℝ)^5) :
    let n : ℕ :=2^(7*h)
    let U : ℕ :=2^((160+120*h)*n)
    b ≤ 48*U^2*T^5 := by
  intro n U
  let X:=Nat.log 2 p+2
  have un : 1 ≤ U := Nat.one_le_two_pow
  have u1 : (1:ℝ) ≤ U := by exact_mod_cast un
  have u2:=one_le_pow₀ u1 (n:=2)
  have tpR : (1:ℝ) ≤ T := by exact_mod_cast tp
  have t0:=Nat.cast_nonneg (α:=ℝ) T
  have t5 : 0 ≤ (T:ℝ)^5 := by positivity
  have trivial (e : 1 ≤ |(V:ℝ)*Real.log p-M|) : b ≤ 48*U^2*T^5 := by
    have bR:=Nat.cast_nonneg (α:=ℝ) b
    exact_mod_cast (show (b:ℝ) ≤ 48*(U:ℝ)^2*(T:ℝ)^5 by
      nlinarith only [mul_le_mul_of_nonneg_left e bR,residual,mul_le_mul_of_nonneg_right u2 t5,t5])
  by_cases far : 1 ≤ |(V:ℝ)*Real.log p-M|
  · exact trivial far
  have vn : V≠0 := by
    intro z
    have a:=Int.one_le_abs mn
    simp only [z,Int.cast_zero,zero_mul,zero_sub,abs_neg,←Int.cast_abs] at far
    exact far (by exact_mod_cast a)
  have vp:=Int.natAbs_pos.mpr vn
  have vr : (1:ℝ) ≤ V.natAbs := by exact_mod_cast vp
  have vz : 0 < (V.natAbs:ℝ) := by linarith
  have pz : 0 < (p:ℝ) := by exact_mod_cast (show 0 < p by omega)
  have lp : 1/2 ≤ Real.log p := by
    have u:=Real.log_le_log (by norm_num : (0:ℝ) < 2) (by exact_mod_cast pp : (2:ℝ) ≤ p)
    linarith [Real.log_two_gt_d9]
  have ln : 0 ≤ Real.log p := by linarith
  have error:=abs_abs_sub_abs_le_abs_sub ((V:ℝ)*Real.log p) (M:ℝ)
  rw [abs_mul,abs_of_nonneg ln,abs_nat,abs_nat] at error
  have tri:=abs_sub_le ((V.natAbs:ℝ)*Real.log p) (M.natAbs:ℝ) 0
  simp only [sub_zero,abs_of_nonneg (mul_nonneg vz.le ln),abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) M.natAbs)] at tri
  have mhR : (M.natAbs:ℝ) ≤ 8*(T:ℝ)^3 := by exact_mod_cast mh
  have vbound : V.natAbs ≤ 18*T^3 := by
    exact_mod_cast (show (V.natAbs:ℝ) ≤ 18*(T:ℝ)^3 by
      nlinarith only [tri,error,lt_of_not_ge far,mhR,mul_le_mul_of_nonneg_left lp vz.le,one_le_pow₀ tpR (n:=3)])
  have vb : V.natAbs ≤ 2^(26*h) := by
    apply vbound.trans
    apply (HermiteGap.mul2 (show 18 ≤ 2^5 by decide) (HermiteGap.pow2 th 3)).trans
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have ph0:=Nat.lt_pow_succ_log_self (by decide : 1 < 2) p
  have pb : p ≤ 2^n := by
    apply ph0.le.trans
    apply Nat.pow_le_pow_right (by decide)
    exact (show Nat.log 2 p+1 ≤ 2^(4*h) by omega).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have lx : Real.log p+1 ≤ X := by
    have g:=Real.log_le_log pz (by exact_mod_cast ph0.le : (p:ℝ) ≤ (2:ℝ)^(Nat.log 2 p+1))
    rw [Real.log_pow] at g
    dsimp [X];push_cast at g ⊢
    nlinarith only [g,mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (show 0 ≤ (Nat.log 2 p:ℝ)+1 by positivity),Nat.cast_nonneg (α:=ℝ) (Nat.log 2 p)]
  have tx : |(M.natAbs:ℝ)/V.natAbs| ≤ X := by
    rw [abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) vz.le),div_le_iff₀ vz]
    have u:=neg_abs_le ((V.natAbs:ℝ)*Real.log p-M.natAbs)
    nlinarith only [u,error,lt_of_not_ge far,vr,mul_le_mul_of_nonneg_left lx vz.le]
  have g:=wide_measure (M:=M.natAbs) hh pp vp (show 1 ≤ X by dsimp [X];omega) ph pb vb
    (by rw [abs_of_nonneg ln];linarith only [lx]) tx
  change 1 ≤ 2*(U:ℝ)^2*|Real.log p-(M.natAbs:ℝ)/V.natAbs| at g
  have changeErr : (V.natAbs:ℝ)*|Real.log p-(M.natAbs:ℝ)/V.natAbs| =
      |(V.natAbs:ℝ)*Real.log p-M.natAbs| := by
    have id : (V.natAbs:ℝ)*(Real.log p-(M.natAbs:ℝ)/V.natAbs)=(V.natAbs:ℝ)*Real.log p-M.natAbs := by field_simp
    rw [←id,abs_mul,abs_of_pos vz]
  have lm:=mul_le_mul_of_nonneg_right vr (abs_nonneg (Real.log p-(M.natAbs:ℝ)/V.natAbs))
  rw [one_mul,changeErr] at lm
  have lo:=g.trans (mul_le_mul_of_nonneg_left (lm.trans error) (by positivity))
  exact_mod_cast (show (b:ℝ) ≤ 48*(U:ℝ)^2*(T:ℝ)^5 by
    nlinarith only [mul_le_mul_of_nonneg_left lo (Nat.cast_nonneg (α:=ℝ) b),
      mul_le_mul_of_nonneg_left residual (show 0 ≤ 2*(U:ℝ)^2 by positivity)])
end CollisionMeasure
end

section
namespace CollisionMeasure
open Geometry ShortRelation
/-- Eliminating the second logarithm produces an ordinary rational approximation
to the first. Keep the residuals separate to retain their dependence on height. -/
theorem eliminate {i j k l A B L Q x y S : ℝ}
    (slope : S*L=Q) (image : S*x=y) (rel : k*L+l*Q=i*x+j*y) :
    L*(k*(k*B+l*A)*L-2*(k*j-i*l)) =
      i*(B*x)*(i*x+j*y)+(k*j-i*l)*(B*y-2)*L-k*l*((B*S-A)*L)*L := by
  rw [←slope,←image] at rel
  rw [←image]
  linear_combination (k*B*L+i*B*x)*rel

theorem jump_bounds {n : ℝ} (hn : 1 ≤ n) :
    let x:=Real.log ((n+1)/n)
    0 ≤ x ∧ n*x ≤ 1 ∧ n*|(2*n+1)*x-2| ≤ 1 := by
  intro x
  have np : 0 < n := by linarith
  have plus : 0 < n+1 := by linarith
  have xp : 0 ≤ x := Real.log_nonneg ((one_le_div np).mpr (by linarith))
  have upper:=Real.log_le_sub_one_of_pos (div_pos plus np)
  have u:=mul_le_mul_of_nonneg_right upper np.le
  simp only [sub_mul,div_mul_cancel₀ _ np.ne',one_mul] at u
  have lower:=Real.log_le_sub_one_of_pos (div_pos np plus)
  rw [show n/(n+1)=((n+1)/n)⁻¹ by rw [inv_div],Real.log_inv,inv_div] at lower
  have v:=mul_le_mul_of_nonneg_right lower plus.le
  simp only [sub_mul,div_mul_cancel₀ _ plus.ne',one_mul] at v
  refine ⟨xp,?_,?_⟩
  · dsimp [x];linarith only [u]
  · have hi : n*x ≤ 1 := by dsimp [x];linarith only [u]
    have lo : 1 ≤ (n+1)*x := by dsimp [x];linarith only [v]
    rw [show n*|(2*n+1)*x-2|=|n*((2*n+1)*x-2)| by rw [abs_mul,abs_of_pos np],abs_le]
    constructor
    · nlinarith only [mul_le_mul_of_nonneg_left lo (show 0 ≤ 2*n by linarith),hi]
    · nlinarith only [mul_le_mul_of_nonneg_left hi (show 0 ≤ 2*n+1 by linarith)]

theorem approximation {i j k l A B L Q x y S b T : ℝ}
    (bb : 1 ≤ b) (tt : 1 ≤ T) (lp : 1/2 ≤ L) (ql : Q ≤ T)
    (bi : |i| ≤ T) (bj : |j| ≤ T) (bk : |k| ≤ 2*T^2) (bl : |l| ≤ 2*T^2)
    (center : B=2*b+1) (slope : S*L=Q) (image : S*x=y)
    (rel : k*L+l*Q=i*x+j*y)
    (small : 0 ≤ x ∧ b*x ≤ 1) (cost : b*|k*L+l*Q| ≤ 2*T)
    (mean : b*|B*y-2| ≤ 1) (err : 0 < B*S-A ∧ 2*B*(B*S-A) < S) :
    b*|k*(k*B+l*A)*L-2*(k*j-i*l)| ≤ 24*T^5 := by
  have bp : 0 < b := by linarith
  have Lp : 0 < L := by linarith
  have t0 : 0 ≤ T := by linarith
  have t2 : 0 ≤ 2*T^2 := by positivity
  have bpos : 0 < B := by linarith
  have bcx : |B*x| ≤ 3 := by
    rw [abs_of_nonneg (mul_nonneg bpos.le small.1)]
    have xx:=mul_le_mul_of_nonneg_right bb small.1
    rw [center];nlinarith only [xx,small.2]
  have be : b*|((B*S-A)*L)| ≤ T := by
    rw [abs_of_pos (mul_pos err.1 Lp)]
    have u:=mul_lt_mul_of_pos_right err.2 Lp
    rw [slope] at u
    nlinarith only [u,ql,mul_nonneg (show 0 ≤ 2*B-b by linarith) (mul_pos err.1 Lp).le]
  have det : |k*j-i*l| ≤ 4*T^3 := calc
    _ ≤ |k*j|+|i*l| := abs_sub _ _
    _ = |k| *|j|+|i| *|l| := by rw [abs_mul,abs_mul]
    _ ≤ (2*T^2)*T+T*(2*T^2) := add_le_add (mul_le_mul bk bj (abs_nonneg _) t2)
      (mul_le_mul bi bl (abs_nonneg _) t0)
    _ = _ := by ring
  have terms:=abs_sub (i*(B*x)*(i*x+j*y)+(k*j-i*l)*(B*y-2)*L) (k*l*((B*S-A)*L)*L)
  have sum:=abs_add_le (i*(B*x)*(i*x+j*y)) ((k*j-i*l)*(B*y-2)*L)
  have id:=eliminate (A:=A) (B:=B) slope image rel
  rw [←id] at terms
  have tri:=terms.trans (add_le_add_left sum _)
  simp only [abs_mul,abs_of_pos Lp] at tri
  rw [←rel] at tri
  have bound1:=mul_le_mul (mul_le_mul bi bcx (abs_nonneg _) t0) cost
    (mul_nonneg bp.le (abs_nonneg _)) (by positivity : 0 ≤ T*3)
  rw [abs_mul] at bound1
  have bound2:=mul_le_mul det mean (mul_nonneg bp.le (abs_nonneg _)) (by positivity : 0 ≤ 4*T^3)
  have bound3:=mul_le_mul (mul_le_mul bk bl (abs_nonneg _) t2) be
    (mul_nonneg bp.le (abs_nonneg _)) (mul_nonneg t2 t2)
  rw [abs_mul,abs_of_pos Lp] at bound3
  have t23 : T^2 ≤ T^5 := pow_le_pow_right₀ tt (by decide)
  have t35 : T^3 ≤ T^5 := pow_le_pow_right₀ tt (by decide)
  apply le_of_mul_le_mul_left (a:=L) _ Lp
  nlinarith only [mul_le_mul_of_nonneg_left tri bp.le,bound1,
    mul_le_mul_of_nonneg_right bound2 Lp.le,mul_le_mul_of_nonneg_right bound3 Lp.le,
    mul_le_mul_of_nonneg_left lp (show 0 ≤ 24*T^5-8*T^5 by nlinarith [show 0 ≤ T^5 by positivity]),t23,show 0 ≤ T^5 by positivity,
    mul_le_mul_of_nonneg_right t35 Lp.le]
end CollisionMeasure
end

section
namespace CollisionMeasure
open ShortRelation Geometry

theorem price_approximation {p q a b : ℕ} {ε : ℝ} {i j k l : ℤ}
    (hp : p.Prime) (hq : q.Prime) (pq : p < q) (hb : 0 < b) (ba : b < a) (qa : q ≤ a+1)
    (ep : (p:ℝ)^ε=((a:ℝ)+1)/a) (eq : (q:ℝ)^ε=((b:ℝ)+1)/b)
    (rel : (jump a)^i*(jump b)^j=(p:ℚ)^k*(q:ℚ)^l)
    (hi : i.natAbs ≤ Nat.log 2 (a+1)) (hj : j.natAbs ≤ Nat.log 2 (a+1))
    (hk : k.natAbs ≤ 2*(Nat.log 2 (a+1))^2) (hl : l.natAbs ≤ 2*(Nat.log 2 (a+1))^2) :
    let V : ℤ := k*(k*(2*(b:ℤ)+1)+l*(2*(a:ℤ)+1))
    let M : ℤ := 2*(k*j-i*l)
    (b:ℝ)*|(V:ℝ)*Real.log p-M| ≤ 24*((Nat.log 2 (a+1):ℝ)+1)^5 := by
  intro V M
  let t:=Nat.log 2 (a+1)
  let x:=Real.log ((jump a:ℚ):ℝ)
  let y:=Real.log ((jump b:ℚ):ℝ)
  let S:=Real.log q/Real.log p
  have baR : (b:ℝ) < a := by exact_mod_cast ba
  have bb : 1 ≤ (b:ℝ) := by exact_mod_cast hb
  have aa : 1 ≤ (a:ℝ) := by linarith
  have ap : 0 < (a:ℝ) := by linarith
  have bp : 0 < (b:ℝ) := by linarith
  have pp : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have qp : 0 < (q:ℝ) := by exact_mod_cast hq.pos
  have lp : 1/2 ≤ Real.log p := by
    have u:=Real.log_le_log (by norm_num : (0:ℝ) < 2) (by exact_mod_cast hp.two_le : (2:ℝ) ≤ p)
    linarith [Real.log_two_gt_d9]
  have lq : Real.log q ≤ (t:ℝ)+1 := by
    have bound : q ≤ 2^(t+1) := qa.trans (Nat.lt_pow_succ_log_self (by decide) (a+1)).le
    have g:=Real.log_le_log qp (by exact_mod_cast bound : (q:ℝ) ≤ (2:ℝ)^(t+1))
    rw [Real.log_pow] at g
    push_cast at g
    nlinarith only [g,mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (show 0 ≤ (t:ℝ)+1 by positivity),Nat.cast_nonneg (α:=ℝ) t]
  have im:=OddRay.log_ratio_of_ties (by exact_mod_cast hp.one_lt) qp ap bp ep eq
  have ax : 1+(a:ℝ)⁻¹=((jump a:ℚ):ℝ) := by simp only [jump,Rat.cast_div,Rat.cast_add,Rat.cast_natCast,Rat.cast_one];field_simp
  have by' : 1+(b:ℝ)⁻¹=((jump b:ℚ):ℝ) := by simp only [jump,Rat.cast_div,Rat.cast_add,Rat.cast_natCast,Rat.cast_one];field_simp
  have cen:=centered_error bb baR im
  rw [ax,by'] at im
  have key : S*x=y := im.symm
  have lb:=jump_bounds aa
  have mb:=jump_bounds bb
  have xs : 0 ≤ x ∧ (a:ℝ)*x ≤ 1 := by simpa [x,jump] using And.intro lb.1 lb.2.1
  have mean : (b:ℝ)*|(2*(b:ℝ)+1)*y-2| ≤ 1 := by simpa [y,jump] using mb.2.2
  have ha : 0 < a := by omega
  have rg:=congrArg (fun z:ℚ=>Real.log (z:ℝ)) rel
  change Real.log (↑((jump a)^i*(jump b)^j):ℝ)=Real.log (↑((p:ℚ)^k*(q:ℚ)^l):ℝ) at rg
  rw [log_linear_form _ _ (by dsimp [jump];positivity) (by dsimp [jump];positivity),
    log_linear_form _ _ (by exact_mod_cast hp.pos) (by exact_mod_cast hq.pos)] at rg
  push_cast at rg
  have cost:=relation_log_bound hp hq ba.le hb rel
  have cap {z : ℤ} {u : ℕ} (lim : z.natAbs ≤ u) : |(z:ℝ)| ≤ (u:ℝ) := by
    rw [←Int.cast_abs,Int.abs_eq_natAbs];exact_mod_cast lim
  have ib : (i.natAbs:ℝ) ≤ t := by exact_mod_cast hi
  have jb : (j.natAbs:ℝ) ≤ t := by exact_mod_cast hj
  have t0:=Nat.cast_nonneg (α:=ℝ) t
  have C (z:ℤ) (lim:z.natAbs ≤ 2*t^2) : |(z:ℝ)| ≤ 2*((t:ℝ)+1)^2 := by
    have h:=cap lim
    push_cast at h
    nlinarith only [h,t0]
  have g:=approximation (T:=(t:ℝ)+1) (A:=2*(a:ℝ)+1) bb (by linarith) lp lq
    ((cap hi).trans (by dsimp [t];linarith)) ((cap hj).trans (by dsimp [t];linarith))
    (C k hk) (C l hl) rfl (div_mul_cancel₀ _ (by linarith : Real.log p≠0))
    key (by simpa [x,y,jump] using rg.symm)
    ⟨xs.1,(mul_le_mul_of_nonneg_right baR.le xs.1).trans xs.2⟩
    (by linarith only [cost,ib,jb]) mean cen
  simpa [V,M,t] using g
end CollisionMeasure
end

section
namespace CollisionMeasure
open Geometry ShortRelation HermiteGap

theorem height_from_residual {p a b : ℕ} {V M : ℤ} (pp : 2 ≤ p)
    (bb : 0 < b) (ab : a+1 ≤ 9*b^2) (mn : M≠0)
    (mh : M.natAbs ≤ 8*(Nat.log 2 (a+1)+1)^3)
    (res : (b:ℝ)*|(V:ℝ)*Real.log p-M| ≤ 24*((Nat.log 2 (a+1):ℝ)+1)^5) :
    Nat.log 2 (a+1)+1 ≤ max (2^120) (256*(Nat.log 2 p+2)^2) := by
  let t:=Nat.log 2 (a+1)
  by_cases tz : t=0
  · change t+1 ≤ _
    rw [tz]
    exact le_max_of_le_left Nat.one_le_two_pow
  let h:=Nat.log 2 t/8
  have levels := Nat.div_add_mod (Nat.log 2 t) 8
  have lh : 8*h ≤ Nat.log 2 t ∧ Nat.log 2 t+1 ≤ 8*(h+1) := by dsimp [h];omega
  have th : t+1 ≤ 2^(8*(h+1)) := (Nat.succ_le_of_lt (Nat.lt_pow_succ_log_self (by decide : 1 < 2) t)).trans
    (Nat.pow_le_pow_right (by decide) lh.2)
  by_cases low : h < 15
  · exact le_max_of_le_left (th.trans (Nat.pow_le_pow_right (by decide) (by omega)))
  by_cases large : 2^(4*h) ≤ Nat.log 2 p+2
  · apply le_max_of_le_right
    apply th.trans
    have z:=Nat.pow_le_pow_left large 2
    rw [←pow_mul] at z
    rw [show 8*(h+1)=8+4*h*2 by omega,pow_add]
    exact Nat.mul_le_mul_left 256 z
  have hh : 15 ≤ h := by omega
  let n:=2^(7*h)
  let g:=(160+120*h)*n
  let U:=2^g
  have bl : b ≤ 48*U^2*(t+1)^5 := size_from_measure (b:=b) (T:=t+1) (p:=p) hh pp bb
    (Nat.succ_pos _) th (by omega) mn mh (by push_cast;exact res)
  have lb:=Nat.pow_log_le_self 2 (by omega : a+1≠0)
  have lo : 2^t ≤ 9*b^2 := lb.trans ab
  have pt : n*2^h ≤ t := by
    dsimp [n]
    rw [←pow_add,show 7*h+h=8*h by omega]
    exact (Nat.pow_le_pow_right (by decide) lh.1).trans (Nat.pow_log_le_self 2 tz)
  have bz : b ≤ 2^(6+g*2+8*(h+1)*5) :=
    bl.trans (mul2 (mul2 (show 48 ≤ 2^6 by decide) (pow2 (le_refl U) 2)) (pow2 th 5))
  have top:=lo.trans (mul2 (show 9 ≤ 2^4 by decide) (pow2 bz 2))
  have cmp : t ≤ 4+(6+g*2+8*(h+1)*5)*2 := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp top
  have growth (h : ℕ) (hh : 15 ≤ h) : 1000*(h+1) < 2^h := by
    induction h,hh using Nat.le_induction with
    | base => decide
    | succ h hh ih => rw [pow_succ];omega
  have nz : 1 ≤ n := Nat.one_le_two_pow
  have gh:=Nat.mul_lt_mul_of_pos_left (growth h hh) (by omega : 0 < n)
  have hn:=Nat.mul_le_mul_left (h+1) nz
  dsimp only [g] at cmp
  exfalso
  nlinarith only [gh,pt,cmp,hn,nz]

theorem determinant_height {i j k l : ℤ} {T : ℕ}
    (hi : i.natAbs ≤ T) (hj : j.natAbs ≤ T)
    (hk : k.natAbs ≤ 2*T^2) (hl : l.natAbs ≤ 2*T^2) :
    (2*(k*j-i*l)).natAbs ≤ 8*(T+1)^3 := by
  have u:=Int.natAbs_add_le (k*j) (-(i*l))
  rw [←sub_eq_add_neg,Int.natAbs_mul,Int.natAbs_neg,Int.natAbs_mul] at u
  have z:=Nat.add_le_add (Nat.mul_le_mul hk hj) (Nat.mul_le_mul hi hl)
  rw [Int.natAbs_mul]
  change 2*(k*j-i*l).natAbs ≤ _
  nlinarith only [u,z,show 0 ≤ T^2 by omega,show 0 ≤ T by omega]

theorem height_cut {p q a b : ℕ} {ε : ℝ} {i j k l : ℤ}
    (hp : p.Prime) (hq : q.Prime) (pq : p < q) (bb : 3 ≤ b) (ba : b < a) (qa : q ≤ a+1)
    (ep : (p:ℝ)^ε=((a:ℝ)+1)/a) (eq : (q:ℝ)^ε=((b:ℝ)+1)/b)
    (rel : (jump a)^i*(jump b)^j=(p:ℚ)^k*(q:ℚ)^l)
    (det : i*l≠j*k)
    (hi : i.natAbs ≤ Nat.log 2 (a+1)) (hj : j.natAbs ≤ Nat.log 2 (a+1))
    (hk : k.natAbs ≤ 2*(Nat.log 2 (a+1))^2) (hl : l.natAbs ≤ 2*(Nat.log 2 (a+1))^2)
    (up : p^(2*a+1) < q^(2*b+1)) :
    Nat.log 2 (a+1)+1 ≤ max (2^120) (256*(Nat.log 2 p+2)^2) := by
  have ab:=level_bound hp bb qa up
  have Bp : 0 < 2*b+1 := by omega
  have logB:=Nat.log_lt_self 2 Bp.ne'
  have c:=Nat.mul_le_mul_left (2*b+1) (by omega : Nat.log 2 (2*b+1)+1 ≤ 2*b+1)
  have d:=Nat.pow_le_pow_left (by omega : 2*b+1 ≤ 3*b) 2
  have ab' : a+1 ≤ 9*b^2 := by nlinarith only [ab,c,d]
  have mn : 2*(k*j-i*l)≠0 := mul_ne_zero (by decide)
    (sub_ne_zero.mpr (by simpa [mul_comm] using det.symm))
  exact height_from_residual hp.two_le (by omega) ab' mn (determinant_height hi hj hk hl)
    (price_approximation hp hq pq (by omega) ba qa ep eq rel hi hj hk hl)
end CollisionMeasure
end

section
namespace CollisionMeasure
open ShortRelation Geometry
private lemma threshold_power_equation {p a r s : ℕ} (hp : p.Prime)
    (hr : 0 < r) (hs : 0 < s)
    (h : p ^ r * a ^ s = (a + 1) ^ s) :
    p = 2 ∧ a = 1 ∧ r = s := by
  have hcop : Nat.Coprime a (a + 1) := by simp
  have had : a ^ s ∣ (a + 1) ^ s :=
    ⟨p ^ r, by simpa [Nat.mul_comm] using h.symm⟩
  have ha : a = 1 := Nat.eq_one_of_dvd_coprimes (hcop.pow_right s)
    dvd_rfl ((dvd_pow_self a (Nat.ne_of_gt hs)).trans had)
  have heq : p ^ r = 2 ^ s := by simpa [ha] using h
  have hpdiv : p ∣ 2 := hp.dvd_of_dvd_pow
    (heq ▸ dvd_pow_self p (Nat.ne_of_gt hr))
  have hp2 : p = 2 := ((Nat.dvd_prime Nat.prime_two).mp hpdiv).resolve_left hp.ne_one
  refine ⟨hp2, ha, ?_⟩
  exact Nat.pow_right_injective le_rfl (hp2 ▸ heq)

/-- At a positive rational exponent the only threshold is p = 2, a = 1, ε = 1. -/
private lemma rational_threshold_unique {p a r s : ℕ} (hp : p.Prime)
    (ha : 0 < a) (hr : 0 < r) (hs : 0 < s)
    (h : (p : ℝ) ^ ((r : ℝ) / (s : ℝ)) = ((a : ℝ) + 1) / (a : ℝ)) :
    p = 2 ∧ a = 1 ∧ r = s := by
  have hs0 : (s : ℝ) ≠ 0 := by positivity
  have ha0 : (a : ℝ) ≠ 0 := by positivity
  have hpow := congrArg (fun x : ℝ => x ^ s) h
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg p), div_mul_cancel₀ _ hs0,
    Real.rpow_natCast, div_pow] at hpow
  have hreal : (p : ℝ) ^ r * (a : ℝ) ^ s = ((a : ℝ) + 1) ^ s :=
    (eq_div_iff (pow_ne_zero s ha0)).mp hpow
  have hnat : p ^ r * a ^ s = (a + 1) ^ s := by exact_mod_cast hreal
  exact threshold_power_equation hp hr hs hnat

/-- Distinct primes cannot have simultaneous threshold ties at a positive rational exponent. -/
private lemma no_rational_threshold_collision {p q a b : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (ha : 0 < a) (hb : 0 < b) {ε : ℝ} (hε : 0 < ε) (hrat : ¬ Irrational ε)
    (hpa : (p : ℝ) ^ ε = ((a : ℝ) + 1) / (a : ℝ))
    (hqb : (q : ℝ) ^ ε = ((b : ℝ) + 1) / (b : ℝ)) : False := by
  rw [Irrational, Set.mem_range, not_not] at hrat
  obtain ⟨x, hx⟩ := hrat
  have hxpos : (0 : ℚ) < x := by exact_mod_cast (hx.symm ▸ hε)
  have hnum_pos : (0 : ℤ) < x.num := Rat.num_pos.mpr hxpos
  let r : ℕ := x.num.toNat
  let s : ℕ := x.den
  have hr : 0 < r := by omega
  have hs : 0 < s := x.pos
  have hε_eq : ε = (r : ℝ) / (s : ℝ) := by
    rw [← hx, Rat.cast_def]
    congr 1
    have : (r : ℤ) = x.num := Int.toNat_of_nonneg (le_of_lt hnum_pos)
    exact_mod_cast this.symm
  rw [hε_eq] at hpa hqb
  have hp2 := (rational_threshold_unique hp ha hr hs hpa).1
  have hq2 := (rational_threshold_unique hq hb hr hs hqb).1
  exact hpq (hp2.trans hq2.symm)


theorem price_relation_determinant {p q a b : ℕ} {ε : ℝ} {i j k l : ℤ}
    (hp : p.Prime) (hq : q.Prime) (pq : p≠q) (ha : 0 < a) (hb : 0 < b)
    (ep : (p:ℝ)^ε=((a:ℝ)+1)/a) (eq : (q:ℝ)^ε=((b:ℝ)+1)/b) (irr : Irrational ε) (jn : j≠0)
    (rel : (jump a)^i*(jump b)^j=(p:ℚ)^k*(q:ℚ)^l) : i*l≠j*k := by
  intro prop
  have pp : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have qp : 0 < (q:ℝ) := by exact_mod_cast hq.pos
  have jr : (j:ℝ)≠0 := by exact_mod_cast jn
  have pl := Real.log_pos (show (1:ℝ) < p by exact_mod_cast hp.one_lt)
  have offset : (j:ℝ)*ε-l≠0 := by
    intro z
    apply irr
    refine ⟨(l:ℚ)/j,?_⟩
    push_cast
    apply (div_eq_iff jr).mpr
    linarith
  have row := ShortRelation.prime_log_pair hp hq pq (Or.inr jn : i≠0 ∨ j≠0)
  have az : 0 < jump a := by dsimp [jump];positivity
  have bz : 0 < jump b := by dsimp [jump];positivity
  have lg := congrArg (fun x : ℚ => Real.log (x:ℝ)) rel
  change Real.log (↑((jump a)^i*(jump b)^j):ℝ)=Real.log (↑((p:ℚ)^k*(q:ℚ)^l):ℝ) at lg
  rw [log_linear_form _ _ az bz,log_linear_form _ _ (by exact_mod_cast hp.pos) (by exact_mod_cast hq.pos)] at lg
  have ap : Real.log (jump a:ℝ)=ε*Real.log p := by
    dsimp [jump];push_cast;rw [←ep,Real.log_rpow pp]
  have bq : Real.log (jump b:ℝ)=ε*Real.log q := by
    dsimp [jump];push_cast;rw [←eq,Real.log_rpow qp]
  rw [ap,bq] at lg
  push_cast at lg
  have det : (i:ℝ)*l=j*k := by exact_mod_cast prop
  apply mul_ne_zero offset row
  linear_combination (j:ℝ)*lg - Real.log p*det

theorem relation_nonzero_det {p q a b : ℕ} {ε : ℝ} {i j k l : ℤ}
    (hp : p.Prime) (hq : q.Prime) (pq : p≠q) (ha : 0 < a) (hb : 0 < b) (he : 0 < ε)
    (ep : (p:ℝ)^ε=((a:ℝ)+1)/a) (eq : (q:ℝ)^ε=((b:ℝ)+1)/b)
    (nz : i≠0 ∨ j≠0) (rel : (jump a)^i*(jump b)^j=(p:ℚ)^k*(q:ℚ)^l) : i*l≠j*k := by
  have irr : Irrational ε := by
    by_contra bad
    exact no_rational_threshold_collision hp hq pq ha hb he bad ep eq
  by_cases jj : j≠0
  · exact price_relation_determinant hp hq pq ha hb ep eq irr jj rel
  have ii := nz.resolve_right jj
  have sw : (jump b)^j*(jump a)^i=(q:ℚ)^l*(p:ℚ)^k := by simpa only [mul_comm] using rel
  exact (price_relation_determinant hq hp pq.symm hb ha eq ep irr ii sw).symm

theorem supported_height {p q a b : ℕ} {ε : ℝ} (hp : p.Prime) (hq : q.Prime) (pq : p < q)
    (ha : 0 < a) (bb : 3 ≤ b) (he : 0 < ε) (qa : q ≤ a+1)
    (ep : (p:ℝ)^ε=((a:ℝ)+1)/a) (eq : (q:ℝ)^ε=((b:ℝ)+1)/b)
    (dep : ∃ i j k l : ℤ, (i≠0 ∨ j≠0) ∧ (jump a)^i*(jump b)^j=(p:ℚ)^k*(q:ℚ)^l) :
    Nat.log 2 (a+1)+1 ≤ max (2^120) (256*(Nat.log 2 p+2)^2) := by
  have bz : 0 < b := by omega
  obtain ⟨ba,_,up⟩:=necessary_power_window hp.pos pq ha bz he ep eq
  obtain ⟨i,j,k,l,nz,hi,hj,hk,hl,rel⟩:=short_relation hp hq pq.ne bz ba.le dep
  have det:=relation_nonzero_det hp hq pq.ne ha bz he ep eq nz rel
  exact height_cut hp hq pq bb ba qa ep eq rel det hi hj hk hl up
end CollisionMeasure
end

section
namespace ThresholdSupport

private def strip (p q n : ℕ) := ordCompl[p] (ordCompl[q] n)

private def jump (n : ℕ) : ℚ := ((n:ℚ)+1)/n

private def delta (r n : ℕ) : ℤ := ((n+1).factorization r:ℤ) - n.factorization r

private def Balance (p q a b : ℕ) (i j : ℤ) : Prop :=
  ∀ r : ℕ, r.Prime → r≠p → r≠q → i*delta r a+j*delta r b=0

theorem delta_jump {r n : ℕ} (hr : r.Prime) (hn : 0 < n) :
    padicValRat r (jump n)=delta r n := by
  let : Fact r.Prime := ⟨hr⟩
  unfold delta jump
  rw [←Nat.cast_add_one,padicValRat.div (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)) (Nat.cast_ne_zero.mpr hn.ne'),
    padicValRat.of_nat,padicValRat.of_nat]
  simp [Nat.factorization_def _ hr]

theorem balance_of_relation {p q a b : ℕ} {i j k l : ℤ}
    (hp : p.Prime) (hq : q.Prime) (ha : 0 < a) (hb : 0 < b)
    (rel : (jump a)^i*(jump b)^j=(p:ℚ)^k*(q:ℚ)^l) : Balance p q a b i j := by
  intro r hr rp rq
  let : Fact r.Prime := ⟨hr⟩
  let : Fact p.Prime := ⟨hp⟩
  let : Fact q.Prime := ⟨hq⟩
  have av : (jump a)≠0 := by unfold jump; positivity
  have bv : (jump b)≠0 := by unfold jump; positivity
  have pv : (p:ℚ)≠0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have qv : (q:ℚ)≠0 := Nat.cast_ne_zero.mpr hq.ne_zero
  have val := congrArg (padicValRat r) rel
  rw [padicValRat.mul (zpow_ne_zero _ av) (zpow_ne_zero _ bv),
    padicValRat.mul (zpow_ne_zero _ pv) (zpow_ne_zero _ qv),
    padicValRat.zpow,padicValRat.zpow,padicValRat.zpow,padicValRat.zpow,
    delta_jump hr ha,delta_jump hr hb] at val
  simpa [padicValRat.of_nat,padicValNat_primes rp,padicValNat_primes rq] using val

theorem strip_pos {p q n : ℕ} (hn : 0 < n) : 0 < strip p q n :=
  Nat.ordCompl_pos _ (Nat.ordCompl_pos _ hn.ne').ne'

theorem strip_dvd (p q n : ℕ) : strip p q n ∣ n :=
  (Nat.ordCompl_dvd _ _).trans (Nat.ordCompl_dvd _ _)

theorem strip_of_free {p q n : ℕ} (fp : ¬p∣n) (fq : ¬q∣n) : strip p q n=n := by
  simp [strip,Nat.factorization_eq_zero_of_not_dvd fp,Nat.factorization_eq_zero_of_not_dvd fq]

theorem factor_strip (p q n : ℕ) : (strip p q n).factorization=(n.factorization.erase q).erase p := by
  unfold strip
  rw [Nat.factorization_ordCompl (ordCompl[q] n) p,Nat.factorization_ordCompl n q]

theorem strip_power {p q x y I J : ℕ} (hx : 0 < x) (hy : 0 < y)
    (h : ∀ r : ℕ, r.Prime → r≠p → r≠q → I*x.factorization r=J*y.factorization r) :
    (strip p q x)^I=(strip p q y)^J := by
  apply Nat.factorization_inj (pow_ne_zero _ (strip_pos hx).ne') (pow_ne_zero _ (strip_pos hy).ne')
  ext r
  simp only [Nat.factorization_pow,Finsupp.smul_apply,factor_strip,smul_eq_mul]
  by_cases rp : r=p
  · subst r; simp
  rw [Finsupp.erase_ne rp,Finsupp.erase_ne rp]
  by_cases rq : r=q
  · subst r; simp
  rw [Finsupp.erase_ne rq,Finsupp.erase_ne rq]
  by_cases hr : r.Prime
  · exact h r hr rp rq
  · simp [Nat.factorization_eq_zero_of_not_prime _ hr]

private theorem disjoint (r n I : ℕ) (hr : r.Prime) :
    I*(n+1).factorization r=0 ∨ I*n.factorization r=0 := by
  by_cases h : r∣n
  · have hn : ¬r∣n+1 := fun d => hr.not_dvd_one ((Nat.dvd_add_iff_right h).mpr d)
    exact Or.inl (by simp [Nat.factorization_eq_zero_of_not_dvd hn])
  · exact Or.inr (by simp [Nat.factorization_eq_zero_of_not_dvd h])

private theorem signs {a b c d : ℕ} (ab : a=0 ∨ b=0) (cd : c=0 ∨ d=0)
    (h : (a:ℤ)-b=(c:ℤ)-d) : a=c ∧ b=d := by omega

theorem paired_powers {p q a b : ℕ} {i j : ℤ} (ha : 0 < a) (hb : 0 < b)
    (bal : Balance p q a b i j) :
    let I:=i.natAbs
    let J:=j.natAbs
    ((strip p q (a+1))^I=(strip p q (b+1))^J ∧ (strip p q a)^I=(strip p q b)^J) ∨
    ((strip p q (a+1))^I=(strip p q b)^J ∧ (strip p q a)^I=(strip p q (b+1))^J) := by
  intro I J
  by_cases ori : i*j ≤ 0
  · left
    have rule {r : ℕ} (hr : r.Prime) (rp : r≠p) (rq : r≠q) :
        I*(a+1).factorization r=J*(b+1).factorization r ∧ I*a.factorization r=J*b.factorization r := by
      apply signs (disjoint _ _ _ hr) (disjoint _ _ _ hr)
      have h := bal r hr rp rq
      unfold delta at h
      dsimp [I,J]
      push_cast
      rcases mul_nonpos_iff.mp ori with ⟨ip,jn⟩ | ⟨in',jp⟩
      · simp only [abs_of_nonneg ip,abs_of_nonpos jn]
        linarith only [h]
      · simp only [abs_of_nonpos in',abs_of_nonneg jp]
        linarith only [h]
    exact ⟨strip_power (by omega) (by omega) (fun _ hr rp rq => (rule hr rp rq).1),
      strip_power ha hb (fun _ hr rp rq => (rule hr rp rq).2)⟩
  · right
    have rule {r : ℕ} (hr : r.Prime) (rp : r≠p) (rq : r≠q) :
        I*(a+1).factorization r=J*b.factorization r ∧ I*a.factorization r=J*(b+1).factorization r := by
      apply signs (disjoint _ _ _ hr) (disjoint _ _ _ hr).symm
      have h := bal r hr rp rq
      unfold delta at h
      dsimp [I,J]
      push_cast
      rcases mul_pos_iff.mp (lt_of_not_ge ori) with ⟨ip,jp⟩ | ⟨in',jn⟩
      · simp only [abs_of_pos ip,abs_of_pos jp]
        linarith only [h]
      · simp only [abs_of_neg in',abs_of_neg jn]
        linarith only [h]
    exact ⟨strip_power (by omega) hb (fun _ hr rp rq => (rule hr rp rq).1),
      strip_power ha (by omega) (fun _ hr rp rq => (rule hr rp rq).2)⟩
end ThresholdSupport
end

section
namespace ThresholdSupport

private theorem consecutive_powers {n x y k : ℕ} (hn : 0 < n) (hk : 0 < k)
    (nx : n=x^k) (ny : n+1=y^k) : k=1 := by
  have xy : x < y := by
    by_contra! bad
    have h:=Nat.pow_le_pow_left bad k
    omega
  have xp : 0 < x := by
    by_contra! bad
    rw [Nat.eq_zero_of_le_zero bad,zero_pow hk.ne'] at nx
    omega
  have gap {t : ℕ} (ht : 1 ≤ t) : x^t+1 ≤ y^t := by
    exact Nat.pow_lt_pow_left xy (by omega)
  by_contra! h
  obtain ⟨s,hs⟩ : ∃s,k=s+1 ∧ 1 ≤ s := ⟨k-1,by omega⟩
  obtain ⟨rfl,ss⟩ := hs
  have v := Nat.mul_le_mul (gap ss) (show x+1 ≤ y by omega)
  rw [pow_succ] at nx ny
  have powerpos := Nat.one_le_pow s x xp
  nlinarith only [v,nx,ny,powerpos,xp]

/-- Clearing two power equations against an unstripped pair of consecutive
integers forces each unstripped endpoint to divide the endpoint facing it. -/
theorem free_divides {n x y I J : ℕ} (hn : 0 < n) (hi : 0 < I) (hj : 0 < J)
    (first : x^I=n^J) (next : y^I=(n+1)^J) : n∣x ∧ n+1∣y := by
  obtain ⟨u,xu,nu⟩ := Nat.exists_eq_pow_of_pow_eq_pow (Or.inl hi.ne') first
  obtain ⟨v,yv,nv⟩ := Nat.exists_eq_pow_of_pow_eq_pow (Or.inl hi.ne') next
  have gi := Nat.gcd_pos_of_pos_left J hi
  have ri := Nat.div_pos (Nat.le_of_dvd hi (Nat.gcd_dvd_left I J)) gi
  have sj := Nat.div_pos (Nat.le_of_dvd hj (Nat.gcd_dvd_right I J)) gi
  have one := consecutive_powers hn ri nu nv
  rw [one,pow_one] at nu nv
  rw [←nu] at xu
  rw [←nv] at yv
  exact ⟨xu ▸ dvd_pow_self n sj.ne',yv ▸ dvd_pow_self (n+1) sj.ne'⟩

theorem larger_covered {p q a b : ℕ} {i j : ℤ} (ba : b < a) (hb : 0 < b)
    (ni : i≠0) (nj : j≠0) (bal : Balance p q a b i j) :
    p∣a ∨ p∣a+1 ∨ q∣a ∨ q∣a+1 := by
  by_contra! free
  obtain ⟨pa,pas,qa,qas⟩ := free
  have h := paired_powers (hb.trans ba) hb bal
  simp only [strip_of_free pa qa,strip_of_free pas qas] at h
  have i0 := Int.natAbs_pos.mpr ni
  have j0 := Int.natAbs_pos.mpr nj
  rcases h with ⟨top,bot⟩ | ⟨top,bot⟩
  · have d := ((free_divides (hb.trans ba) j0 i0 bot.symm top.symm).2).trans (strip_dvd p q (b+1))
    have := Nat.le_of_dvd (Nat.succ_pos b) d
    omega
  · have d := ((free_divides (hb.trans ba) j0 i0 bot.symm top.symm).2).trans (strip_dvd p q b)
    have := Nat.le_of_dvd hb d
    omega

/-- Two simultaneous same-orientation divisibilities force the next possible
value to be a whole period b(b+1) away. The opposite orientation has first
positive residue b²-1 above b. -/
theorem crt_neighbors {a b : ℕ} (ba : b < a) (hb : 0 < b)
    (h : (b∣a ∧ b+1∣a+1) ∨ (b∣a+1 ∧ b+1∣a)) :
    b^2 ≤ a+1 := by
  have co : b.Coprime (b+1) := by simp
  rcases h with ⟨u,v⟩ | ⟨u,v⟩
  · have d := co.mul_dvd_of_dvd_of_dvd (Nat.dvd_sub u (dvd_refl b))
      (show b+1∣a-b by simpa using Nat.dvd_sub v (dvd_refl (b+1)))
    have low := Nat.le_of_dvd (Nat.sub_pos_of_lt ba) d
    have sub : a-b+b=a := Nat.sub_add_cancel ba.le
    nlinarith only [low,sub,hb]
  · have bdiv : b∣a+b+1 := by simpa [Nat.add_right_comm] using dvd_add u (dvd_refl b)
    have bpdiv : b+1∣a+b+1 := by simpa [Nat.add_assoc] using dvd_add v (dvd_refl (b+1))
    have := Nat.le_of_dvd (Nat.succ_pos (a+b)) (co.mul_dvd_of_dvd_of_dvd bdiv bpdiv)
    nlinarith

theorem smaller_covered {p q a b : ℕ} {i j : ℤ} (ba : b < a) (hb : 0 < b)
    (small : a+1 < b^2) (ni : i≠0) (nj : j≠0) (bal : Balance p q a b i j) :
    p∣b ∨ p∣b+1 ∨ q∣b ∨ q∣b+1 := by
  by_contra! free
  obtain ⟨pb,pbs,qb,qbs⟩ := free
  have h := paired_powers (hb.trans ba) hb bal
  simp only [strip_of_free pb qb,strip_of_free pbs qbs] at h
  have i0 := Int.natAbs_pos.mpr ni
  have j0 := Int.natAbs_pos.mpr nj
  apply small.not_ge
  apply crt_neighbors ba hb
  rcases h with ⟨top,bot⟩ | ⟨top,bot⟩
  · obtain ⟨d1,d2⟩ := free_divides hb i0 j0 bot top
    exact Or.inl ⟨d1.trans (strip_dvd p q a),d2.trans (strip_dvd p q (a+1))⟩
  · obtain ⟨d1,d2⟩ := free_divides hb i0 j0 top bot
    exact Or.inr ⟨d1.trans (strip_dvd p q (a+1)),d2.trans (strip_dvd p q a)⟩

end ThresholdSupport
end

section
namespace ThresholdSupport

/-- If x^I=y^J and I < J then x is at least 2y whenever y > 1.
The common-power decomposition also gives y∣x. -/
theorem power_double {x y I J : ℕ} (hy : 1 < y) (hi : 0 < I) (ij : I < J)
    (eqn : x^I=y^J) : 2*y ≤ x ∧ y∣x := by
  obtain ⟨t,xt,yt⟩ := Nat.exists_eq_pow_of_pow_eq_pow (Or.inl hi.ne') eqn
  let g:=I.gcd J
  have gp : 0 < g := Nat.gcd_pos_of_pos_left _ hi
  have ri := Nat.div_mul_cancel (Nat.gcd_dvd_left I J)
  have rj := Nat.div_mul_cancel (Nat.gcd_dvd_right I J)
  have ex : I/g < J/g := by
    by_contra! bad
    have h:=Nat.mul_le_mul_right g bad
    dsimp [g] at h
    omega
  have t2 : 2 ≤ t := by
    by_contra! z
    interval_cases t <;> simp_all [zero_pow, Nat.div_pos (Nat.le_of_dvd hi (Nat.gcd_dvd_left I J)) gp]
  let d:=J/g-I/g
  have jrep : J/g=I/g+d := by dsimp [d];omega
  have ed : 0 < d := Nat.sub_pos_of_lt ex
  have td : 2 ≤ t^d := t2.trans (Nat.le_self_pow ed.ne' _)
  change x=t^(J/g) at xt
  change y=t^(I/g) at yt
  rw [jrep,pow_add,←yt] at xt
  exact ⟨by rw [xt];simpa [Nat.mul_comm] using Nat.mul_le_mul_left y td, ⟨t^d,xt⟩⟩

end ThresholdSupport
end

section
namespace ThresholdSupport
private def Match (I J U W V Z : ℕ) : Prop :=
  (U^I=V^J ∧ W^I=Z^J) ∨ (U^I=Z^J ∧ W^I=V^J)
theorem Match.swapTop {I J U W V Z : ℕ} (h:Match I J U W V Z) : Match I J W U V Z := by
  rcases h with ⟨x,y⟩|⟨x,y⟩
  · exact Or.inr ⟨y,x⟩
  · exact Or.inl ⟨y,x⟩
theorem Match.swapBot {I J U W V Z : ℕ} (h:Match I J U W V Z) : Match I J U W Z V := h.elim Or.inr Or.inl

theorem ordered_powers_dvd {x y I J : ℕ} (xy:y ≤ x) (ip:0 < I) (jp:0 < J)
    (rel:x^I=y^J) : y∣x := by
  rcases eq_or_lt_of_le xy with eq|lt
  · exact eq ▸ dvd_refl _
  by_cases small:y ≤ 1
  · interval_cases y
    · simp [zero_pow jp.ne',ip.ne'] at rel;omega
    · exact one_dvd _
  have ij : I < J := by
    by_contra! bad
    have u:=Nat.pow_lt_pow_left lt jp.ne'
    have v:=Nat.pow_le_pow_right (by omega : 0 < x) bad
    omega
  exact (power_double (by omega) ip ij rel).2

theorem free_max {p q a b I J : ℕ} (ba:b < a) (ip:0 < I) (jp:0 < J)
    (am:strip p q a=a ∨ strip p q (a+1)=a+1)
    (bm:strip p q b=b ∨ strip p q (b+1)=b+1) (hb:0 < b)
    (pairs:Match I J (strip p q a) (strip p q (a+1)) (strip p q b) (strip p q (b+1))) :
    ∃ s ≤ 1, ∃ t ≤ 1, b+t∣a+s := by
  let U:=max (strip p q a) (strip p q (a+1))
  let V:=max (strip p q b) (strip p q (b+1))
  have range (n:ℕ) (hn:0 < n) (hit:strip p q n=n ∨ strip p q (n+1)=n+1) :
      n ≤ max (strip p q n) (strip p q (n+1)) ∧ max (strip p q n) (strip p q (n+1)) ≤ n+1 := by
    have h1:=Nat.le_of_dvd hn (strip_dvd p q n)
    have h2:=Nat.le_of_dvd (Nat.succ_pos n) (strip_dvd p q (n+1))
    omega
  have ar : a ≤ U ∧ U ≤ a+1 := range a (by omega) am
  have br : b ≤ V ∧ V ≤ b+1 := range b hb bm
  have pw (x y n:ℕ) : (max x y)^n=max (x^n) (y^n) := by
    rcases le_total x y with g|g
    · rw [max_eq_right g,max_eq_right (Nat.pow_le_pow_left g n)]
    · rw [max_eq_left g,max_eq_left (Nat.pow_le_pow_left g n)]
  have eq : U^I=V^J := by
    dsimp [U,V];rw [pw,pw]
    rcases pairs with ⟨x,y⟩|⟨x,y⟩ <;> rw [x,y]
    exact max_comm ..
  have dv:=ordered_powers_dvd (by omega : V ≤ U) ip jp eq
  exact ⟨U-a,by omega,V-b,by omega,by simpa [Nat.add_sub_of_le ar.1,Nat.add_sub_of_le br.1] using dv⟩

theorem strip_ratio {p q K L x y : ℕ} (kp:K < p) (lp:L < p) (pq:p ≤ q) (ko:0 < K) (lo:0 < L)
    (eq:K*y=L*x) : K*strip p q y=L*strip p q x := by
  have g:=congrArg (strip p q) eq
  have mul (n m:ℕ) : strip p q (n*m)=strip p q n*strip p q m := by simp [strip,Nat.ordCompl_mul]
  have fixed {n:ℕ} (u:0 < n) (v:n < p) : strip p q n=n := strip_of_free
    (fun d=>v.not_ge (Nat.le_of_dvd u d)) (fun d=>(v.trans_le pq).not_ge (Nat.le_of_dvd u d))
  simpa only [mul,fixed ko kp,fixed lo lp] using g

theorem crossed_small {U W V Z I J C h : ℕ} (ip:0 < I) (jp:0 < J)
    (u2:2 ≤ U) (v2:2 ≤ V) (uc:U ≤ C) (vc:V ≤ C) (cap:C ≤ 2^h)
    (cross : U^I=Z^J ∧ W^I=V^J) : W ≤ C^h ∧ Z ≤ C^h := by
  have z2 : 2 ≤ Z := by
    by_contra! small
    have u:=Nat.le_self_pow ip.ne' U
    have e:=Nat.pow_le_pow_left (by omega : Z ≤ 1) J
    simp at e;omega
  have w2 : 2 ≤ W := by
    by_contra! small
    have u:=Nat.le_self_pow jp.ne' V
    have e:=Nat.pow_le_pow_left (by omega : W ≤ 1) I
    simp at e;omega
  have Cpos : 0 < C := by omega
  have ji : J ≤ h*I := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (calc
    2^J ≤ Z^J := Nat.pow_le_pow_left z2 J
    _ = U^I := cross.1.symm
    _ ≤ (2^h)^I := Nat.pow_le_pow_left (uc.trans cap) I
    _ = _ := (pow_mul ..).symm)
  have ij : I ≤ h*J := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (calc
    2^I ≤ W^I := Nat.pow_le_pow_left w2 I
    _ = V^J := cross.2
    _ ≤ (2^h)^J := Nat.pow_le_pow_left (vc.trans cap) J
    _ = _ := (pow_mul ..).symm)
  constructor
  · apply (Nat.pow_le_pow_iff_left ip.ne').mp
    rw [cross.2,←pow_mul]
    exact (Nat.pow_le_pow_left vc J).trans (Nat.pow_le_pow_right Cpos ji)
  · apply (Nat.pow_le_pow_iff_left jp.ne').mp
    rw [←cross.1,←pow_mul]
    exact (Nat.pow_le_pow_left uc I).trans (Nat.pow_le_pow_right Cpos ij)

theorem ratio_dvd {p q K L x y w z I J C h : ℕ} (yx:y ≤ x) (yp:0 < y) (ko:0 < K) (lo:0 < L)
    (kp:K < p) (lp:L < p) (pq:p ≤ q) (kc:K ≤ C) (lc:L ≤ C) (cap:C ≤ 2^h)
    (cop:y.Coprime z) (ip:0 < I) (jp:0 < J)
    (eq:K*y=L*x) (big:C^h < strip p q w ∨ C^h < strip p q z)
    (pm:Match I J (strip p q x) (strip p q w) (strip p q y) (strip p q z)) : y∣x := by
  let U:=strip p q x
  let V:=strip p q y
  let W:=strip p q w
  let Z:=strip p q z
  have sr : K*V=L*U := strip_ratio kp lp pq ko lo eq
  have vp : 0 < V := strip_pos yp
  have lk : L ≤ K := by
    by_contra! bad
    have g:=Nat.mul_lt_mul_of_pos_right bad yp
    have f:=Nat.mul_le_mul_left L yx
    omega
  have vu : V ≤ U := by
    by_contra! bad
    have g:=Nat.mul_lt_mul_of_pos_left bad lo
    have f:=Nat.mul_le_mul_right V lk
    omega
  suffices dv : V∣U by
    obtain ⟨m,hm⟩:=dv
    have kl : K=L*m := Nat.eq_of_mul_eq_mul_right vp (by nlinarith only [sr,congrArg (fun n:ℕ=>L*n) hm])
    exact ⟨m,Nat.eq_of_mul_eq_mul_left lo (by rw [←eq,kl];ring)⟩
  rcases pm with good|bad
  · exact ordered_powers_dvd vu ip jp good.1
  by_cases v1 : V ≤ 1
  · have e:V=1 := by omega
    rw [e];exact one_dvd _
  have uv : U.Coprime V := by
    apply Nat.coprime_of_dvd
    intro r hr ru rv
    have src:=ru.trans (dvd_pow_self U ip.ne')
    change U^I=Z^J ∧ W^I=V^J at bad
    have dz:=hr.dvd_of_dvd_pow (bad.1 ▸ src)
    exact (Nat.not_coprime_of_dvd_of_dvd hr.one_lt (rv.trans (strip_dvd p q y)) (dz.trans (strip_dvd p q z))) cop
  have ud : U∣K := uv.dvd_of_dvd_mul_right (sr ▸ dvd_mul_left U L)
  have vd : V∣L := uv.symm.dvd_of_dvd_mul_right (sr.symm ▸ dvd_mul_left V K)
  have small:=crossed_small ip jp (by omega : 2 ≤ U) (by omega : 2 ≤ V)
    ((Nat.le_of_dvd ko ud).trans kc) ((Nat.le_of_dvd lo vd).trans lc) cap bad
  exact (big.elim (fun g=>g.not_ge small.1) (fun g=>g.not_ge small.2)).elim
end ThresholdSupport
end

section
namespace ThresholdSupport
private def touched (p q n:ℕ):Prop:=p∣n ∨ q∣n

theorem force_ray {p q a b K L I J C h : ℕ} (hp:p.Prime) (hq:q.Prime) (pq:p < q)
    (ba:b < a) (hb:0 < b) (ip:0 < I) (jp:0 < J) (ko:0 < K) (lo:0 < L)
    (kc:K ≤ C) (lc:L ≤ C) (cp:C < p) (cap:C ≤ 2^h) (big:C^h < b)
    (pairs:Match I J (strip p q a) (strip p q (a+1)) (strip p q b) (strip p q (b+1)))
    (top:∃ s ≤ 1, touched p q (a+s)) (bot:∃ t ≤ 1,touched p q (b+t))
    (equal : ∀ r, (r=p ∨ r=q) → ∀ s ≤ 1, ∀ t ≤ 1, r∣a+s → r∣b+t → K*(b+t)=L*(a+s)) :
    ∃ s ≤ 1, ∃ t ≤ 1, b+t∣a+s := by
  classical
  let free (n:ℕ) := ¬touched p q n
  have clean {n:ℕ} (f:free n) : strip p q n=n := strip_of_free (fun z=>f (Or.inl z)) (fun z=>f (Or.inr z))
  by_cases both : (free a ∨ free (a+1)) ∧ (free b ∨ free (b+1))
  · exact free_max ba ip jp (both.1.imp clean clean) (both.2.imp clean clean) hb pairs
  have pick {n r z:ℕ} (hz:z.Prime) (two : (r∣n ∨ z∣n) ∧ (r∣n+1 ∨ z∣n+1)) :
      ∃ j ≤ 1,r∣n+j := by
    rcases two.1 with e|e
    · exact ⟨0,by decide,by simpa using e⟩
    rcases two.2 with u|u
    · exact ⟨1,by decide,u⟩
    exact (hz.not_dvd_one (by simpa using Nat.dvd_sub u e)).elim
  have touch {n:ℕ} (full:¬(free n ∨ free (n+1))) (r:ℕ) (rr:r=p ∨ r=q) : ∃ s ≤ 1,r∣n+s := by
    have f0 : touched p q n := Classical.byContradiction (fun z=>full (Or.inl z))
    have f1 : touched p q (n+1) := Classical.byContradiction (fun z=>full (Or.inr z))
    rcases rr with rfl|rfl
    · exact pick hq ⟨f0,f1⟩
    · exact pick hp ⟨f0.symm,f1.symm⟩
  have common : ∃ r, (r=p ∨ r=q) ∧ ∃ s ≤ 1, ∃ t ≤ 1, r∣a+s ∧ r∣b+t := by
    by_cases full : ¬(free a ∨ free (a+1))
    · obtain ⟨t,ht,z⟩:=bot
      rcases z with z|z
      · obtain ⟨s,hs,rd⟩:=touch full p (Or.inl rfl);exact ⟨p,Or.inl rfl,s,hs,t,ht,rd,z⟩
      · obtain ⟨s,hs,rd⟩:=touch full q (Or.inr rfl);exact ⟨q,Or.inr rfl,s,hs,t,ht,rd,z⟩
    · have f : ¬(free b ∨ free (b+1)) := fun z=>both ⟨Classical.byContradiction full,z⟩
      obtain ⟨s,hs,z⟩:=top
      rcases z with z|z
      · obtain ⟨t,ht,rd⟩:=touch f p (Or.inl rfl);exact ⟨p,Or.inl rfl,s,hs,t,ht,z,rd⟩
      · obtain ⟨t,ht,rd⟩:=touch f q (Or.inr rfl);exact ⟨q,Or.inr rfl,s,hs,t,ht,z,rd⟩
  obtain ⟨r,rr,s,hs,t,ht,rx,ry⟩:=common
  have eq:=equal r rr s hs t ht rx ry
  have prime : r.Prime := rr.elim (fun z=>z ▸ hp) (fun z=>z ▸ hq)
  have separate {n j:ℕ} (j1:j ≤ 1) (rd:r∣n+j) : ¬r∣n+(1-j) := by
    interval_cases j <;> simp only [Nat.sub_zero,Nat.add_zero,Nat.sub_self] at *
    · intro z;exact prime.not_dvd_one (by simpa using Nat.dvd_sub z rd)
    · intro z;exact prime.not_dvd_one (by simpa using Nat.dvd_sub rd z)
  have fr : free (a+(1-s)) ∨ free (b+(1-t)) := by
    by_contra! bothTouch
    have u : touched p q (a+(1-s)) := Classical.byContradiction bothTouch.1
    have v : touched p q (b+(1-t)) := Classical.byContradiction bothTouch.2
    have ox:=separate hs rx
    have oy:=separate ht ry
    have other : K*(b+(1-t))=L*(a+(1-s)) := by
      rcases rr with rfl|rfl
      · exact equal q (Or.inr rfl) _ (by omega) _ (by omega) (u.resolve_left ox) (v.resolve_left oy)
      · exact equal p (Or.inl rfl) _ (by omega) _ (by omega) (u.resolve_right ox) (v.resolve_right oy)
    interval_cases s <;> interval_cases t <;> simp at eq other <;>
      nlinarith only [eq,other,ko,lo,Nat.mul_lt_mul_of_pos_left ba lo,Nat.mul_lt_mul_of_pos_left ba ko]
  have bigh : C^h < strip p q (a+(1-s)) ∨ C^h < strip p q (b+(1-t)) := by
    rcases fr with f|f
    · left;rw [clean f];omega
    · right;rw [clean f];omega
  have pm:Match I J (strip p q (a+s)) (strip p q (a+(1-s))) (strip p q (b+t)) (strip p q (b+(1-t))) := by
    interval_cases s <;> interval_cases t <;> simp only [Nat.add_zero,Nat.sub_zero,Nat.sub_self]
    · exact pairs
    · exact pairs.swapBot
    · exact pairs.swapTop
    · exact pairs.swapTop.swapBot
  have cop : (b+t).Coprime (b+(1-t)) := by
    interval_cases t <;> simp [Nat.coprime_comm]
  exact ⟨s,hs,t,ht,ratio_dvd (by omega) (by omega) ko lo (kc.trans_lt cp) (lc.trans_lt cp)
    pq.le kc lc cap cop ip jp eq bigh pm⟩
end ThresholdSupport
end

section
namespace CollisionMeasure

theorem offset_bound {a b K J s t T : ℕ} {P Q S : ℝ} (bb : 0 < b) (tp:0 < T)
    (ps:1/2 ≤ P) (qs:Q ≤ T) (slope:S*P=Q) (ss:s ≤ 1) (tt:t ≤ 1) (hb:4*T ≤ b)
    (kc:K ≤ 2*T^2) (jc:J ≤ 2*T^2)
    (cost:(b:ℝ)*|(K:ℝ)*P-J*Q| ≤ 2*T)
    (cen:0 < (2*(b:ℝ)+1)*S-(2*(a:ℝ)+1))
    (err:2*(2*(b:ℝ)+1)*((2*(b:ℝ)+1)*S-(2*(a:ℝ)+1)) < S) :
    |(↑(K*(b+t)):ℝ)-(J*(a+s):ℕ)| ≤ 16*(T:ℝ)^2 := by
  let A:ℝ:=2*a+1
  let B:ℝ:=2*b+1
  have bp : 1 ≤ (b:ℝ) := by exact_mod_cast bb
  have tr : 1 ≤ (T:ℝ) := by exact_mod_cast tp
  have hbr : 4*(T:ℝ) ≤ b := by exact_mod_cast hb
  have pp : 0 < P := by linarith
  change 0 < B*S-A at cen
  change 2*B*(B*S-A) < S at err
  have bpos : 1 ≤ B := by dsimp [B];linarith
  have sp : 0 < S := by nlinarith only [err,mul_pos (by linarith : 0 < 2*B) cen]
  have sb : S ≤ 2*T := by nlinarith only [mul_le_mul_of_nonneg_left ps sp.le,slope,qs]
  have e1 : B*S-A ≤ 1 := by
    by_contra! z
    have r:=mul_lt_mul_of_pos_left z (show 0 < 2*B by linarith)
    dsimp [B] at r err;linarith
  have scaled : |(K:ℝ)*P-J*Q|=|(K:ℝ)-J*S| *P := by
    rw [←slope,←abs_of_pos pp,←abs_mul,abs_of_pos pp]
    congr 1;ring
  rw [scaled] at cost
  have u : (b:ℝ)*|(K:ℝ)-J*S| ≤ 4*T := by
    nlinarith only [cost,mul_le_mul_of_nonneg_right ps (mul_nonneg (Nat.cast_nonneg (α:=ℝ) b) (abs_nonneg ((K:ℝ)-J*S)))]
  have w : B*|(K:ℝ)-J*S| ≤ 12*T := by
    dsimp [B]
    nlinarith only [u,mul_le_mul_of_nonneg_right bp (abs_nonneg ((K:ℝ)-J*S))]
  have kr : (K:ℝ) ≤ 2*(T:ℝ)^2 := by exact_mod_cast kc
  have jr : (J:ℝ) ≤ 2*(T:ℝ)^2 := by exact_mod_cast jc
  have id : B*((K:ℝ)-J*S)+J*(B*S-A)=K*B-J*A := by ring
  have v:=abs_add_le (B*((K:ℝ)-J*S)) (J*(B*S-A))
  rw [id,abs_mul,abs_mul,abs_of_nonneg (by linarith : 0 ≤ B),abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) J),abs_of_pos cen] at v
  have bnd : |(K:ℝ)*B-J*A| ≤ 12*T+2*(T:ℝ)^2 := by
    nlinarith only [v,w,jr,mul_le_mul_of_nonneg_left e1 (Nat.cast_nonneg (α:=ℝ) J)]
  have z (n:ℕ) (h:n ≤ 1) : |2*(n:ℝ)-1|=1 := by interval_cases n <;> norm_num
  have id2 : (K:ℝ)*B-J*A+K*(2*(t:ℝ)-1)-J*(2*(s:ℝ)-1)=
      2*((K:ℝ)*(b+t)-J*(a+s)) := by dsimp [A,B];ring
  have v2:=(abs_sub ((K:ℝ)*B-J*A+K*(2*(t:ℝ)-1)) (J*(2*(s:ℝ)-1))).trans
    (add_le_add_left (abs_add_le ((K:ℝ)*B-J*A) (K*(2*(t:ℝ)-1))) _)
  rw [id2,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),abs_mul,abs_mul,z t tt,z s ss,
    abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) K),abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) J)] at v2
  push_cast
  nlinarith only [v2,bnd,kr,jr,mul_le_mul_of_nonneg_right tr (Nat.cast_nonneg (α:=ℝ) T)]

theorem common_multiple_equal {r m n C : ℕ} (rc:C < r) (rm:r∣m) (rn:r∣n)
    (small:|(m:ℝ)-n| ≤ C) : m=n := by
  have dif {x y:ℕ} (rd:r∣x) (re:r∣y) (xy:y < x) (bound:(x:ℝ)-y ≤ C) : False := by
    have npos : 0 < x-y := Nat.sub_pos_of_lt xy
    have low:=Nat.le_of_dvd npos (Nat.dvd_sub rd re)
    have h : (↑(x-y):ℝ) ≤ C := by rw [Nat.cast_sub xy.le];exact bound
    have g : x-y ≤ C := by exact_mod_cast h
    omega
  rcases lt_trichotomy m n with lt|e|gt
  · exact (dif rn rm lt (by linarith only [neg_abs_le ((m:ℝ)-n),small])).elim
  · exact e
  · exact (dif rm rn gt ((le_abs_self _).trans small)).elim

end CollisionMeasure
end

section
namespace CollisionMeasure
open ShortRelation Geometry

theorem level_sizes {p q a b : ℕ} (hp:p.Prime) (bb:3 ≤ b) (ba:b < a) (qa:q ≤ a+1)
    (up:p^(2*a+1) < q^(2*b+1)) :
    let t:=Nat.log 2 (a+1)
    a+1 ≤ 9*b^2 ∧ a+1 ≤ 3*b*(t+3) := by
  intro t
  have h:=level_bound hp bb qa up
  have Bp : 0 < 2*b+1 := by omega
  have lm:=Nat.log_lt_self 2 Bp.ne'
  have c:=Nat.mul_le_mul_left (2*b+1) (by omega : Nat.log 2 (2*b+1)+1 ≤ 2*b+1)
  have d:=Nat.pow_le_pow_left (by omega : 2*b+1 ≤ 3*b) 2
  have b2 : 2*b+1 < 2^(t+2) := by
    have h:=Nat.lt_pow_succ_log_self (by decide : 1 < 2) (a+1)
    change a+1 < 2^(t+1) at h
    rw [show t+2=t+1+1 by omega,pow_succ 2];omega
  have lg:=(Nat.log_lt_iff_lt_pow (by decide : 1 < 2) Bp.ne').mpr b2
  exact ⟨by nlinarith only [h,c,d],(Nat.succ_le_of_lt h).trans (Nat.mul_le_mul (by omega) (by omega))⟩

theorem abs_price {p q b T : ℕ} {k l : ℤ} (hp:p.Prime) (hq:q.Prime) (nz:k≠0 ∨ l≠0)
    (tp:0 < T) (wide:8*T ≤ b) (cost:(b:ℝ)*|(k:ℝ)*Real.log p+(l:ℝ)*Real.log q| ≤ 2*T) :
    0 < k.natAbs ∧ 0 < l.natAbs ∧
      (b:ℝ)*|(k.natAbs:ℝ)*Real.log p-(l.natAbs:ℝ)*Real.log q| ≤ 2*T := by
  have lp (r:ℕ) (hr:r.Prime) : 1/2 ≤ Real.log r := by
    have u:=Real.log_le_log (by norm_num : (0:ℝ) < 2) (by exact_mod_cast hr.two_le : (2:ℝ) ≤ r)
    linarith [Real.log_two_gt_d9]
  have absnat (z:ℤ) : |(z:ℝ)|=(z.natAbs:ℝ) := by rw [←Int.cast_natCast (R:=ℝ),Int.natCast_natAbs,Int.cast_abs]
  have r:=abs_abs_sub_abs_le_abs_sub ((k:ℝ)*Real.log p) (-((l:ℝ)*Real.log q))
  rw [abs_neg,abs_mul,abs_mul,abs_of_nonneg (by linarith [lp p hp] : 0 ≤ Real.log p),
    abs_of_nonneg (by linarith [lp q hq] : 0 ≤ Real.log q),absnat,absnat,sub_neg_eq_add] at r
  have rev:=(mul_le_mul_of_nonneg_left r (Nat.cast_nonneg (α:=ℝ) b)).trans cost
  have w : 8*(T:ℝ) ≤ b := by exact_mod_cast wide
  have tr : 0 < (T:ℝ) := by exact_mod_cast tp
  have no (z:ℤ) (r:ℕ) (rp:r.Prime) (zn:z≠0) (res:(b:ℝ)*((z.natAbs:ℝ)*Real.log r) ≤ 2*T) : False := by
    have z1 : (1:ℝ) ≤ z.natAbs := by exact_mod_cast Int.natAbs_pos.mpr zn
    have y:=mul_le_mul z1 (lp r rp) (by norm_num : (0:ℝ) ≤ 1/2) (Nat.cast_nonneg _)
    nlinarith only [mul_le_mul_of_nonneg_left y (Nat.cast_nonneg (α:=ℝ) b),res,tr,w]
  constructor
  · apply Int.natAbs_pos.mpr
    intro z
    have rr:=rev
    simp only [z,Int.natAbs_zero,Nat.cast_zero,zero_mul,zero_sub,abs_neg,
      abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith [lp q hq] : 0 ≤ Real.log q))] at rr
    exact no l q hq (nz.resolve_left (not_not.mpr z)) rr
  refine ⟨?_,rev⟩
  apply Int.natAbs_pos.mpr
  intro z
  have rr:=rev
  simp only [z,Int.natAbs_zero,Nat.cast_zero,zero_mul,sub_zero,
    abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith [lp p hp] : 0 ≤ Real.log p))] at rr
  exact no k p hp (nz.resolve_right (not_not.mpr z)) rr

private theorem no_coordinate {r n : ℕ} (hr : r.Prime) (hn : 0 < n) (nr : ¬r∣n) (sr : ¬r∣n+1) :
    padicValRat r (jump n)=0 := by
  rw [coordinate hr hn,Nat.factorization_eq_zero_of_not_dvd sr,Nat.factorization_eq_zero_of_not_dvd nr]
  simp

private theorem absent_left {p q a b : ℕ} {i j k l : ℤ} (hp : p.Prime) (hq : q.Prime)
    (pq : p≠q) (ha : 0 < a) (hb : 0 < b) (miss : ¬p∣a ∧ ¬p∣a+1 ∧ ¬p∣b ∧ ¬p∣b+1)
    (rel : (jump a)^i*(jump b)^j=(p:ℚ)^k*(q:ℚ)^l) : k=0 := by
  have v:=congrArg (padicValRat p) rel
  have az : 0 < jump a := by unfold jump;positivity
  have bz : 0 < jump b := by unfold jump;positivity
  rw [vlinear hp az.ne' bz.ne',vlinear hp (by exact_mod_cast hp.pos.ne') (by exact_mod_cast hq.pos.ne'),
    no_coordinate hp ha miss.1 miss.2.1,no_coordinate hp hb miss.2.2.1 miss.2.2.2,
    vprime_other hp hq pq,padicValRat.self hp.one_lt] at v
  simpa using v.symm

theorem incidence_of_nonzero {p q a b : ℕ} {i j k l:ℤ} (hp:p.Prime) (hq:q.Prime)
    (pq:p≠q) (ha:0 < a) (hb:0 < b) (kn:k≠0) (ln:l≠0)
    (rel:(jump a)^i*(jump b)^j=(p:ℚ)^k*(q:ℚ)^l) :
    (p∣a ∨ p∣a+1 ∨ p∣b ∨ p∣b+1) ∧ (q∣a ∨ q∣a+1 ∨ q∣b ∨ q∣b+1) := by
  constructor
  · by_contra! miss
    exact kn (absent_left hp hq pq ha hb miss rel)
  · by_contra! miss
    exact ln (absent_left hq hp pq.symm ha hb miss (rel.trans (mul_comm ..)))
end CollisionMeasure
end

section
namespace ThresholdGap
private theorem positive_log_dist {u v : ℝ} (u0 : 0 < u) (uv : u ≤ v) :
    u*(Real.log v-Real.log u) ≤ v-u ∧ v-u ≤ v*(Real.log v-Real.log u) := by
  have v0:=u0.trans_le uv
  have l:=Real.log_le_sub_one_of_pos (div_pos v0 u0)
  have h:=Real.log_le_sub_one_of_pos (div_pos u0 v0)
  rw [Real.log_div v0.ne' u0.ne'] at l
  rw [Real.log_div u0.ne' v0.ne'] at h
  have a:=mul_le_mul_of_nonneg_right l u0.le
  have b:=mul_le_mul_of_nonneg_right h v0.le
  simp only [sub_mul,div_mul_cancel₀ _ u0.ne',div_mul_cancel₀ _ v0.ne',one_mul] at a b
  constructor <;> nlinarith only [a,b]

theorem gap_mean {U q : ℕ} (u0 : 0 < U) (q0 : 0 < q) :
    let n:=((U:ℤ)-q).natAbs
    let G:=|Real.log U-Real.log q|
    (min U q:ℕ)*G ≤ (n:ℝ) ∧ (n:ℝ) ≤ (max U q:ℕ)*G ∧
      (2*min U q < max U q → Real.log 2 ≤ G) := by
  intro n G
  have up : 0 < (U:ℝ) := by exact_mod_cast u0
  have qp : 0 < (q:ℝ) := by exact_mod_cast q0
  rcases le_total U q with le|le
  · have ur : (U:ℝ) ≤ q := by exact_mod_cast le
    have nn : (n:ℝ)=(q:ℝ)-U := by dsimp [n];rw [Int.natAbs_natCast_sub_natCast_of_le le,Nat.cast_sub le]
    have gg : G=Real.log q-Real.log U := abs_sub_comm .. |>.trans (abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log up ur)))
    rw [nn,gg,min_eq_left le,max_eq_right le]
    refine ⟨(positive_log_dist up ur).1,(positive_log_dist up ur).2,?_⟩
    intro far
    have h:=Real.log_le_log (mul_pos (by norm_num : 0 < (2:ℝ)) up) (show (2:ℝ)*U ≤ q by exact_mod_cast far.le)
    rw [Real.log_mul (by norm_num) up.ne'] at h;linarith
  · have qr : (q:ℝ) ≤ U := by exact_mod_cast le
    have nn : (n:ℝ)=(U:ℝ)-q := by dsimp [n];rw [Int.natAbs_natCast_sub_natCast_of_ge le,Nat.cast_sub le]
    have gg : G=Real.log U-Real.log q := abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log qp qr))
    rw [nn,gg,min_eq_right le,max_eq_left le]
    refine ⟨(positive_log_dist qp qr).1,(positive_log_dist qp qr).2,?_⟩
    intro far
    have h:=Real.log_le_log (mul_pos (by norm_num : 0 < (2:ℝ)) qp) (show (2:ℝ)*q ≤ U by exact_mod_cast far.le)
    rw [Real.log_mul (by norm_num) qp.ne'] at h;linarith

end ThresholdGap
end

section
namespace CollisionMeasure
theorem shifted_ne {a b F s t : ℕ} (ba:b < a) (fp:0 < F) (ss:s ≤ 1) (tt:t ≤ 1)
    (ray:a+s=F*(b+t)) : 2*a+1≠F*(2*b+1) := by
  intro e
  by_cases f:F=1
  · subst F;simp at e;omega
  interval_cases s <;> interval_cases t <;> ring_nf at ray e <;> omega

theorem distance_bounds {p q a b F T s t : ℕ} {S : ℝ} (pp:2 ≤ p) (qp:0 < q) (tp:0 < T)
    (ba:b < a) (fp:0 < F) (ss:s ≤ 1) (tt:t ≤ 1) (ray:a+s=F*(b+t)) (wide:8*T ≤ b)
    (lp:1/2 ≤ Real.log p) (qs:Real.log q ≤ T) (slope:S*Real.log p=Real.log q)
    (cen:0 < (2*(b:ℝ)+1)*S-(2*(a:ℝ)+1))
    (err:2*(2*(b:ℝ)+1)*((2*(b:ℝ)+1)*S-(2*(a:ℝ)+1)) < S)
    (cost:(b:ℝ)*|(F:ℝ)*Real.log p-Real.log q| ≤ 2*T) :
    let n:=((p^F:ℤ)-q).natAbs
    (b:ℝ)*n ≤ 4*T*q ∧ (q:ℝ)*Real.log p ≤ 4*(2*(b:ℝ)+1)*n := by
  intro n
  let A:ℝ:=2*a+1
  let B:ℝ:=2*b+1
  let P:=Real.log (p:ℝ)
  let Q:=Real.log (q:ℝ)
  let G:=|(F:ℝ)*P-Q|
  have tr : (1:ℝ) ≤ T := by exact_mod_cast tp
  have bw : 8*(T:ℝ) ≤ b := by exact_mod_cast wide
  have br:0 < (b:ℝ) := by linarith
  have bp : 0 < B := by dsimp [B];linarith
  have ppR : 0 < P := by dsimp [P];linarith
  change 0 < B*S-A at cen
  change 2*B*(B*S-A) < S at err
  have sp : 0 < S := lt_trans (mul_pos (by linarith : 0 < 2*B) cen) err
  have slim : S ≤ 2*T := by nlinarith only [mul_le_mul_of_nonneg_left lp sp.le,qs,slope]
  have eh : B*S-A < 1/2 := by
    by_contra! no
    have h:=mul_le_mul_of_nonneg_left no (show 0 ≤ 2*B by linarith)
    dsimp [B] at h err
    linarith
  have separate : 1 ≤ |A-F*B| := by
    have bad := shifted_ne ba fp ss tt ray
    have d : ((2*(a:ℤ)+1)-(F:ℤ)*(2*(b:ℤ)+1))≠0 := sub_ne_zero.mpr (by exact_mod_cast bad)
    have v:=Int.one_le_abs d
    dsimp [A,B]
    exact_mod_cast v
  have diff : |A-F*B| ≤ (B*S-A)+B*|S-F| := by
    have v:=abs_sub (B*(S-F)) (B*S-A)
    rw [show B*(S-F)-(B*S-A)=A-F*B by ring,abs_mul,abs_of_pos bp,abs_of_pos cen] at v
    linarith
  have gEq : |S-F| *P=G := by
    dsimp [G]
    have z : (S-(F:ℝ))*P=Q-F*P := by dsimp [P,Q] at *;linear_combination slope
    rw [←abs_of_pos ppR,←abs_mul,abs_of_pos ppR,z,abs_sub_comm]
  have lower : P ≤ 2*B*G := by
    nlinarith only [mul_le_mul_of_nonneg_right (by linarith only [separate,diff,eh] : 1/2 ≤ B*|S-F|) ppR.le,
      congrArg (fun z:ℝ=>B*z) gEq]
  have close : G < Real.log 2 := by
    by_contra! bad
    change (b:ℝ)*G ≤ 2*T at cost
    nlinarith only [cost,bw,tr,mul_le_mul_of_nonneg_left (Real.log_two_gt_d9.trans_le bad).le br.le]
  have mean:=ThresholdGap.gap_mean (U:=p^F) (q:=q) (pow_pos (by omega) _) qp
  have geq : |Real.log ((p^F:ℕ):ℝ)-Real.log q|=G := by simp [G,P,Q,Real.log_pow]
  rw [geq] at mean
  change (min (p^F) q:ℕ)*G ≤ (n:ℝ) ∧ (n:ℝ) ≤ (max (p^F) q:ℕ)*G ∧ _ at mean
  have near : max (p^F) q ≤ 2*min (p^F) q := le_of_not_gt (fun z=>close.not_ge (mean.2.2 z))
  have mx : max (p^F) q ≤ 2*q := near.trans (Nat.mul_le_mul_left 2 (min_le_right ..))
  have mn : q ≤ 2*min (p^F) q := (le_max_right ..).trans near
  have g0:=abs_nonneg ((F:ℝ)*P-Q)
  change 0 ≤ G at g0
  have uq : (n:ℝ) ≤ 2*q*G := mean.2.1.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast mx) g0)
  have lq : (q:ℝ)*G ≤ 2*n := by
    nlinarith only [mean.1,mul_le_mul_of_nonneg_right (by exact_mod_cast mn : (q:ℝ) ≤ 2*(min (p^F) q:ℕ)) g0]
  change (b:ℝ)*G ≤ 2*T at cost
  constructor
  · nlinarith only [mul_le_mul_of_nonneg_left uq br.le,mul_le_mul_of_nonneg_right cost (Nat.cast_nonneg (α:=ℝ) q)]
  · change (q:ℝ)*P ≤ 4*B*n
    nlinarith only [mul_le_mul_of_nonneg_left lower (Nat.cast_nonneg (α:=ℝ) q),mul_le_mul_of_nonneg_left lq bp.le]
end CollisionMeasure
end

section
namespace CollisionMeasure
/-- Write a supported endpoint relative to y=b+t, when the other row
has endpoint F*y. The offsets are always zero, one or minus one. -/
theorem endpoint_multiple {p a b F s t : ℕ} (bp:0 < b) (ba:b < a) (fp:0 < F) (ss:s ≤ 1) (tt:t ≤ 1)
    (ray:a+s=F*(b+t)) (touch:p∣a ∨ p∣a+1 ∨ p∣b ∨ p∣b+1) :
    ∃ x, (x=1 ∨ x=F) ∧ ∃ j:ℕ, 0 < j ∧ ∃ e:ℤ, e.natAbs ≤ 1 ∧
      (j:ℤ)*p=x*(↑(b+t):ℤ)+e := by
  have aux {n:ℕ} (h:p∣n) (np:0 < n) (x:ℕ) (xx:x=1 ∨ x=F) (e:ℤ) (ez:e.natAbs ≤ 1)
      (id:(n:ℤ)=x*(↑(b+t):ℤ)+e) :
      ∃ x, (x=1 ∨ x=F) ∧ ∃ j:ℕ, 0 < j ∧ ∃ e:ℤ, e.natAbs ≤ 1 ∧ (j:ℤ)*p=x*(↑(b+t):ℤ)+e := by
    obtain ⟨j,hj⟩:=h
    have jo : 0 < j := Nat.pos_of_mul_pos_left (hj ▸ np)
    exact (show ∃ x, (x=1 ∨ x=F) ∧ ∃ j:ℕ, 0 < j ∧ ∃ e:ℤ, e.natAbs ≤ 1 ∧ (j:ℤ)*p=x*(↑(b+t):ℤ)+e from
      ⟨x,xx,j,jo,e,ez,by simpa [hj,mul_comm (j:ℤ)] using id⟩)
  have rz : (a:ℤ)+s=F*(↑(b+t):ℤ) := by exact_mod_cast ray
  have su : (s:ℤ) ≤ 1 := by exact_mod_cast ss
  have tu : (t:ℤ) ≤ 1 := by exact_mod_cast tt
  rcases touch with h|h|h|h
  · exact aux h (by omega) F (Or.inr rfl) (-(s:ℤ)) (by simp;omega) (by omega)
  · exact aux h (by omega) F (Or.inr rfl) (1-(s:ℤ)) (by omega) (by rw [Nat.cast_add_one];omega)
  · exact aux h bp 1 (Or.inl rfl) (-(t:ℤ)) (by simp;omega) (by push_cast;ring)
  · exact aux h (by omega) 1 (Or.inl rfl) (1-(t:ℤ)) (by omega) (by push_cast;ring)

theorem prime_cap_on_ray {p q b F T t x z j m : ℕ} {e f:ℤ}
    (pp:2 ≤ p) (fp:0 < F) (tp:0 < T) (bp:2 ≤ b) (tt:t ≤ 1) (fc:F ≤ 9*T)
    (xo:0 < x) (zo:0 < z) (xf:x ≤ F) (zf:z ≤ F) (ee:e.natAbs ≤ 1) (ff:f.natAbs ≤ 1)
    (jq:(j:ℤ)*q=x*(↑(b+t):ℤ)+e) (mp:(m:ℤ)*p=z*(↑(b+t):ℤ)+f)
    (high:(b:ℝ)*(((p^F:ℤ)-q).natAbs:ℝ) ≤ 4*T*q)
    (low:(q:ℝ)*Real.log p ≤ 4*(2*(b:ℝ)+1)*(((p^F:ℤ)-q).natAbs:ℝ)) :
    p ≤ 2^96 ∨ p ≤ 1024*T^3 := by
  let N:ℤ:=(p:ℤ)^F-q
  let n:=N.natAbs
  change (b:ℝ)*n ≤ _ at high
  change (q:ℝ)*Real.log p ≤ 4*(2*(b:ℝ)+1)*(n:ℝ) at low
  have e1 : -1 ≤ e ∧ e ≤ 1 := by omega
  have f1 : -1 ≤ f ∧ f ≤ 1 := by omega
  have bounds : x*b ≤ 2*(j*q) ∧ j*q ≤ 3*(x*b) := by
    have u : (2:ℤ) ≤ b := by exact_mod_cast bp
    have v : (1:ℤ) ≤ x := by exact_mod_cast xo
    have n2:=mul_le_mul u v (by decide : (0:ℤ) ≤ 1) (Int.natCast_nonneg _)
    have zt : (x:ℤ)*t ≤ x := by simpa using mul_le_mul_of_nonneg_left (by exact_mod_cast tt : (t:ℤ) ≤ 1) (Int.natCast_nonneg x)
    push_cast at jq
    constructor
    · exact_mod_cast (show (x:ℤ)*b ≤ 2*(j*q) by nlinarith only [jq,n2,e1.1,v,Int.mul_nonneg (Int.natCast_nonneg x) (Int.natCast_nonneg t)])
    · exact_mod_cast (show (j:ℤ)*q ≤ 3*(x*b) by nlinarith only [jq,n2,e1.2,v,zt,mul_le_mul_of_nonneg_right u (Int.natCast_nonneg x)])
  have lp:=Real.log_nonneg (by exact_mod_cast (show 1 ≤ p by omega) : (1:ℝ) ≤ p)
  have br : 2 ≤ (b:ℝ) := by exact_mod_cast bp
  have n0:=Nat.cast_nonneg (α:=ℝ) n
  have eq1 : (x:ℝ)*b ≤ 2*(j*q) := by exact_mod_cast bounds.1
  have eq2 : (j:ℝ)*q ≤ 3*(x*b) := by exact_mod_cast bounds.2
  have jh : j*n ≤ 12*x*T := by
    exact_mod_cast (show (j:ℝ)*n ≤ 12*x*T by
      apply le_of_mul_le_mul_left (a:=(b:ℝ)) _ (by linarith)
      nlinarith only [mul_le_mul_of_nonneg_left high (Nat.cast_nonneg (α:=ℝ) j),
        mul_le_mul_of_nonneg_right eq2 (Nat.cast_nonneg (α:=ℝ) T)])
  have jl : (x:ℝ)*Real.log p ≤ 24*j*n := by
    apply le_of_mul_le_mul_left (a:=(b:ℝ)) _ (by linarith)
    nlinarith only [mul_le_mul_of_nonneg_left low (Nat.cast_nonneg (α:=ℝ) j),
      mul_le_mul_of_nonneg_right eq1 lp,
      mul_le_mul_of_nonneg_right br (show 0 ≤ (j:ℝ)*n by positivity)]
  let Y:ℤ:=z*j*N
  let E:ℤ:=z*e-x*f
  have pd : (p:ℤ)∣Y+E := by
    obtain ⟨c,hc⟩:=dvd_pow_self (p:ℤ) fp.ne'
    refine ⟨z*j*c-x*m,?_⟩
    dsimp [Y,E,N];rw [hc]
    linear_combination -(z:ℤ)*jq+(x:ℤ)*mp
  have yn : Y.natAbs=z*(j*n) := by simp [Y,n,Int.natAbs_mul,mul_assoc]
  have en : E.natAbs ≤ z+x := by
    have h:=Int.natAbs_add_le ((z:ℤ)*e) (-((x:ℤ)*f))
    simp only [Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_neg] at h
    change ((z:ℤ)*e-x*f).natAbs ≤ _
    rw [sub_eq_add_neg]
    exact h.trans (by simpa using Nat.add_le_add (Nat.mul_le_mul_left z ee) (Nat.mul_le_mul_left x ff))
  by_cases zero:Y+E=0
  · have ix : z*(j*n) ≤ z+x := by
      have h:Y= -E := by omega
      simpa only [←yn,h,Int.natAbs_neg] using en
    have small : j*n ≤ 2*x := by
      have z1:=Nat.mul_le_mul_left z (show 1 ≤ x by omega)
      have x1:=Nat.mul_le_mul_left x (show 1 ≤ z by omega)
      by_contra! no
      have h:=Nat.mul_lt_mul_of_pos_left no zo
      nlinarith only [h,ix,z1,x1]
    have cmp : (j:ℝ)*n ≤ 2*x := by exact_mod_cast small
    have lp48 : Real.log p ≤ 48 := by
      apply le_of_mul_le_mul_left (a:=(x:ℝ)) _ (by exact_mod_cast xo)
      nlinarith only [cmp,jl]
    left
    apply (Nat.cast_le (α:=ℝ)).mp
    apply (Real.log_le_log_iff (by exact_mod_cast (show 0 < p by omega)) (by positivity)).mp
    rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow];norm_num;linarith [Real.log_two_gt_d9]
  · right
    have pos:=Int.natAbs_pos.mpr zero
    have le: p ≤ (Y+E).natAbs := Nat.le_of_dvd pos (by simpa using Int.natAbs_dvd_natAbs.mpr pd)
    have h:=Int.natAbs_add_le Y E
    rw [yn] at h
    have c1:=Nat.mul_le_mul_left z jh
    have c2:=Nat.mul_le_mul (zf.trans fc) (xf.trans fc)
    have c3:=Nat.mul_le_mul_right T c2
    have tl:=Nat.le_self_pow (by decide : 3≠0) T
    nlinarith only [le,h,en,c1,c3,zf,xf,fc,tl]
end CollisionMeasure
end

section
namespace CollisionMeasure
open HermiteGap
set_option maxRecDepth 3000 in
theorem large_numbers {t b p : ℕ} (large:2^120 ≤ t) (ab:2^t ≤ 9*b^2) (pp:0 < p)
    (height:t+1 ≤ max (2^120) (256*(Nat.log 2 p+2)^2)) :
    let T:=t+1
    let h:=2*Nat.log 2 T+3
    let C:=2*T^2
    C ≤ 2^h ∧ C^h < b ∧ 16*T^2 < b ∧ 8*T ≤ b ∧ 3*(T+2) < b ∧ 2^96 < p ∧ 1024*T^3 < p := by
  intro T h C
  let m:=Nat.log 2 T
  have tpos : 1 ≤ T := by dsimp [T];omega
  have m64 : 64 ≤ m := Nat.le_log_of_pow_le (by decide) ((show 2^64 ≤ 2^120 by
    exact Nat.pow_le_pow_right (by decide) (by decide)).trans (large.trans (by dsimp [T];omega)))
  have mlo : 2^m ≤ T := Nat.pow_log_le_self 2 (by omega)
  have mhi : T ≤ 2^(m+1) := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) T).le
  have giant (k:ℕ) (hk:64 ≤ k) : 1000000*(k+1)^2+2 < 2^k := by
    induction k,hk using Nat.le_induction with
    | base => decide
    | succ k hk ih =>
      rw [pow_succ 2]
      nlinarith only [ih,hk,Nat.mul_le_mul_right k hk]
  have grow:=giant m m64
  have hc : C ≤ 2^h := by
    apply (mul2 (show 2 ≤ 2^1 by decide) (pow2 mhi 2)).trans
    exact Nat.pow_le_pow_right (by decide) (by change _ ≤ 2*m+3;omega)
  have big : C^h < b := by
    by_contra! small
    have bz:=small.trans (pow2 hc h)
    have rhs:=ab.trans (mul2 (show 9 ≤ 2^4 by decide) (pow2 bz 2))
    have q: t ≤ 4+h*h*2 := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp rhs
    change t ≤ 4+(2*m+3)*(2*m+3)*2 at q
    change 2^m ≤ t+1 at mlo
    nlinarith only [grow,mlo,q,m64,show 0 ≤ m^2 by omega]
  have hz : 4 ≤ h := by change 4 ≤ 2*m+3;omega
  have c0 : 0 < C := Nat.mul_pos (by decide : 0 < 2) (pow_pos tpos _ )
  have pc : C^4 ≤ C^h := Nat.pow_le_pow_right c0 hz
  have t2:=Nat.le_self_pow (by decide : 2≠0) T
  have x : 16*T^2 ≤ C^4 := by
    dsimp [C];rw [mul_pow,←pow_mul]
    exact Nat.mul_le_mul_left 16 (Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 2*4))
  have sb:=x.trans_lt (pc.trans_lt big)
  have bp : 2^96+1024*T^3 < p := by
    by_contra! small
    have d:=mul2 (show 1024 ≤ 2^10 by decide) (pow2 mhi 3)
    have u : 10+(m+1)*3 ≤ 100+4*m := by omega
    have d1:=d.trans (Nat.pow_le_pow_right (by decide) u)
    have d2 : 2^96 ≤ 2^(100+4*m) := Nat.pow_le_pow_right (by decide) (by omega)
    have sm : p ≤ 2^(100+4*m+1) := by rw [pow_succ 2];omega
    have lg := (Nat.log_mono_right (b:=2) sm).trans_eq (Nat.log_pow (by decide : 1 < 2) _)
    have only : t+1 ≤ 256*(Nat.log 2 p+2)^2 := by omega
    have lim := only.trans (Nat.mul_le_mul_left 256 (Nat.pow_le_pow_left (Nat.add_le_add_right lg 2) 2))
    change 2^m ≤ t+1 at mlo
    nlinarith only [lim,grow,mlo,m64,show 0 ≤ m^2 by omega]
  exact ⟨hc,big,sb,by omega,by omega,by omega,by omega⟩
end CollisionMeasure
end


section
namespace CollisionMeasure
open HermiteGap
set_option maxRecDepth 3000 in
private theorem large_numbers_simple {t b p : ℕ} (large:2^16 ≤ t) (ab:2^t ≤ 9*b^2) (pp:0 < p)
    (pg:2^96 < p) (pt:1024*(t+1)^3 < p) :
    let T:=t+1
    let h:=2*Nat.log 2 T+3
    let C:=2*T^2
    C ≤ 2^h ∧ C^h < b ∧ 16*T^2 < b ∧ 8*T ≤ b ∧ 3*(T+2) < b ∧ 2^96 < p ∧ 1024*T^3 < p := by
  intro T h C
  let m:=Nat.log 2 T
  have tpos : 1 ≤ T := by dsimp [T];omega
  have m64 : 16 ≤ m := Nat.le_log_of_pow_le (by decide) (large.trans (by dsimp [T];omega))
  have mlo : 2^m ≤ T := Nat.pow_log_le_self 2 (by omega)
  have mhi : T ≤ 2^(m+1) := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) T).le
  have giant (k:ℕ) (hk:16 ≤ k) : 30*(k+1)^2+2 < 2^k := by
    induction k,hk using Nat.le_induction with
    | base => decide
    | succ k hk ih =>
      rw [pow_succ 2]
      nlinarith only [ih,hk,Nat.mul_le_mul_right k hk]
  have grow:=giant m m64
  have hc : C ≤ 2^h := by
    apply (mul2 (show 2 ≤ 2^1 by decide) (pow2 mhi 2)).trans
    exact Nat.pow_le_pow_right (by decide) (by change _ ≤ 2*m+3;omega)
  have big : C^h < b := by
    by_contra! small
    have bz:=small.trans (pow2 hc h)
    have rhs:=ab.trans (mul2 (show 9 ≤ 2^4 by decide) (pow2 bz 2))
    have q: t ≤ 4+h*h*2 := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp rhs
    change t ≤ 4+(2*m+3)*(2*m+3)*2 at q
    change 2^m ≤ t+1 at mlo
    nlinarith only [grow,mlo,q,m64,show 0 ≤ m^2 by omega]
  have hz : 4 ≤ h := by change 4 ≤ 2*m+3;omega
  have c0 : 0 < C := Nat.mul_pos (by decide : 0 < 2) (pow_pos tpos _ )
  have pc : C^4 ≤ C^h := Nat.pow_le_pow_right c0 hz
  have t2:=Nat.le_self_pow (by decide : 2≠0) T
  have x : 16*T^2 ≤ C^4 := by
    dsimp [C];rw [mul_pow,←pow_mul]
    exact Nat.mul_le_mul_left 16 (Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 2*4))
  have sb:=x.trans_lt (pc.trans_lt big)
  exact ⟨hc,big,sb,by omega,by omega,by omega,by omega⟩

open ShortRelation Geometry
theorem geometric_base {p q a b : ℕ} {ε : ℝ} (hp:p.Prime) (hq:q.Prime) (pq:p < q)
    (ha:0 < a) (bb:3 ≤ b) (he:0 < ε) (qa:q ≤ a+1)
    (ep:(p:ℝ)^ε=((a:ℝ)+1)/a) (eq:(q:ℝ)^ε=((b:ℝ)+1)/b)
    (dep:∃ i j k l : ℤ, (i≠0 ∨ j≠0) ∧ (jump a)^i*(jump b)^j=(p:ℚ)^k*(q:ℚ)^l) :
    Nat.log 2 (a+1) < 2^16 ∨ p ≤ 2^96 ∨ p ≤ 1024*(Nat.log 2 (a+1)+1)^3 := by
  by_contra! no
  obtain ⟨big,pg0,pt0⟩:=no
  let t:=Nat.log 2 (a+1)
  let T:=t+1
  let C:=2*T^2
  have tp:0 < T := Nat.succ_pos _
  have hb:0 < b := by omega
  obtain ⟨ba,_,up⟩:=necessary_power_window hp.pos pq ha hb he ep eq
  obtain ⟨ab,ab'⟩:=level_sizes hp bb ba qa up
  change a+1 ≤ 3*b*(T+2) at ab'
  obtain ⟨cap,huge,offsmall,wide,bl,pg,pt⟩:=large_numbers_simple big
    ((Nat.pow_log_le_self 2 (show a+1≠0 by omega)).trans ab) hp.pos pg0 pt0
  change 16*T^2 < b at offsmall
  change 8*T ≤ b at wide
  change 3*(T+2) < b at bl
  change 1024*T^3 < p at pt
  have op:16*T^2 < p := by
    have pw:=Nat.pow_le_pow_right (by omega : 0 < T) (by decide : 2 ≤ 3)
    omega
  have cp:C < p := by dsimp [C];omega
  obtain ⟨i,j,k,l,nz,hi,hj,hk,hl,rel⟩:=short_relation hp hq pq.ne hb ba.le dep
  have bal:=ThresholdSupport.balance_of_relation hp hq ha hb (show
    (ThresholdSupport.jump a)^i*(ThresholdSupport.jump b)^j=(p:ℚ)^k*(q:ℚ)^l from rel)
  have nz2 {n:ℕ} (hn:0 < n) : ThresholdSupport.delta 2 n≠0 := by
    rw [←ThresholdSupport.delta_jump Nat.prime_two hn]
    apply neighbor_nonzero Nat.prime_two hn
    rcases Nat.even_or_odd n with h|h
    · exact dvd_mul_of_dvd_left h.two_dvd _
    · exact dvd_mul_of_dvd_right h.add_one.two_dvd _
  have bal2:=bal 2 Nat.prime_two (by omega) (by omega)
  have inz:i≠0 := by
    intro e
    simp only [e,zero_mul,zero_add] at bal2
    exact (mul_ne_zero (nz.resolve_left (not_not.mpr e)) (nz2 hb)) bal2
  have jnz:j≠0 := by
    intro e
    simp only [e,zero_mul,add_zero] at bal2
    exact (mul_ne_zero inz (nz2 ha)) bal2
  have pair:=ThresholdSupport.paired_powers ha hb bal
  have pair' : ThresholdSupport.Match i.natAbs j.natAbs (ThresholdSupport.strip p q a)
      (ThresholdSupport.strip p q (a+1)) (ThresholdSupport.strip p q b) (ThresholdSupport.strip p q (b+1)) := by
    rcases pair with ⟨u,v⟩|⟨u,v⟩
    · exact Or.inl ⟨v,u⟩
    · exact Or.inr ⟨v,u⟩
  have cover {n:ℕ} (d:p∣n ∨ p∣n+1 ∨ q∣n ∨ q∣n+1) : ∃ s ≤ 1, ThresholdSupport.touched p q (n+s) := by
    rcases d with h|h|h|h
    · exact ⟨0,by decide,Or.inl (by simpa using h)⟩
    · exact ⟨1,by decide,Or.inl h⟩
    · exact ⟨0,by decide,Or.inr (by simpa using h)⟩
    · exact ⟨1,by decide,Or.inr h⟩
  have top:=cover (ThresholdSupport.larger_covered ba hb inz jnz bal)
  have small:a+1 < b^2 := by
    have z:=Nat.mul_lt_mul_of_pos_left bl hb
    nlinarith only [ab',z]
  have bot:=cover (ThresholdSupport.smaller_covered ba hb small inz jnz bal)
  have nzb:=nonzero_base hp hq pq.ne ha hb he ep eq nz rel
  have cost:=relation_log_bound hp hq ba.le hb rel
  have cost' : (b:ℝ)*|(k:ℝ)*Real.log p+(l:ℝ)*Real.log q| ≤ 2*T := by
    have ir : (i.natAbs:ℝ) ≤ t := by exact_mod_cast hi
    have jr : (j.natAbs:ℝ) ≤ t := by exact_mod_cast hj
    dsimp only [T];push_cast;linarith
  obtain ⟨kp,lp,absCost⟩:=abs_price hp hq nzb tp wide cost'
  obtain ⟨touchP,touchQ⟩:=incidence_of_nonzero hp hq pq.ne ha hb (Int.natAbs_pos.mp kp) (Int.natAbs_pos.mp lp) rel
  have relax : 2*t^2 ≤ C := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (Nat.le_succ t) 2)
  have kc:=hk.trans relax
  have lc:=hl.trans relax
  let S:=Real.log q/Real.log p
  have pr : 1/2 ≤ Real.log p := by
    have z:=Real.log_le_log (by norm_num : (0:ℝ) < 2) (by exact_mod_cast hp.two_le : (2:ℝ) ≤ p)
    linarith [Real.log_two_gt_d9]
  have qr : Real.log q ≤ (T:ℝ) := by
    have bq:q ≤ 2^T:=qa.trans (Nat.lt_pow_succ_log_self (by decide) (a+1)).le
    have g:=Real.log_le_log (by exact_mod_cast hq.pos : 0 < (q:ℝ)) (by exact_mod_cast bq : (q:ℝ) ≤ (2:ℝ)^T)
    rw [Real.log_pow] at g
    nlinarith only [g,mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (Nat.cast_nonneg (α:=ℝ) T),Nat.cast_nonneg (α:=ℝ) T]
  have slope:S*Real.log p=Real.log q:=div_mul_cancel₀ _ (by linarith)
  have logs:=OddRay.log_ratio_of_ties (by exact_mod_cast hp.one_lt) (by exact_mod_cast hq.pos)
    (by exact_mod_cast ha) (by exact_mod_cast hb) ep eq
  obtain ⟨cen,err⟩:=centered_error (by exact_mod_cast hb) (by exact_mod_cast ba) logs
  have off (s u:ℕ) (hs:s ≤ 1) (hu:u ≤ 1) :
      |(↑(k.natAbs*(b+u)):ℝ)-(l.natAbs*(a+s):ℕ)| ≤ ((16*T^2:ℕ):ℝ) := by
    push_cast
    simpa only [Nat.cast_mul,Nat.cast_add] using offset_bound hb tp pr qr slope hs hu (by omega) kc lc absCost cen err
  have hit (r:ℕ) (rr:r=p ∨ r=q) (s:ℕ) (hs:s ≤ 1) (u:ℕ) (hu:u ≤ 1)
      (ar:r∣a+s) (br:r∣b+u) : k.natAbs*(b+u)=l.natAbs*(a+s) := by
    exact common_multiple_equal (by rcases rr with rfl|rfl <;> omega : 16*T^2 < r)
      (dvd_mul_of_dvd_right br _) (dvd_mul_of_dvd_right ar _) (off s u hs hu)
  obtain ⟨s,hs,u,hu,dv⟩:=ThresholdSupport.force_ray hp hq pq ba hb (Int.natAbs_pos.mpr inz)
    (Int.natAbs_pos.mpr jnz) kp lp kc lc cp cap huge pair' top bot hit
  have matchK:=common_multiple_equal (show 16*T^2 < b+u by omega) (dvd_mul_left (b+u) k.natAbs)
    (dvd_mul_of_dvd_right dv l.natAbs) (off s u hs hu)
  obtain ⟨F,hF⟩:=dv
  have ray:a+s=F*(b+u):=hF.trans (Nat.mul_comm ..)
  have fp:0 < F := Nat.pos_of_mul_pos_left (show 0 < (b+u)*F by rw [←hF];omega)
  have KL:k.natAbs=l.natAbs*F := by
    rw [ray,←mul_assoc] at matchK
    exact Nat.eq_of_mul_eq_mul_right (by omega) matchK
  have fc:F ≤ 9*T := by
    have less:=Nat.mul_le_mul_right F (show b ≤ b+u by omega)
    have w:b*F ≤ b*(3*(T+2)):=by nlinarith only [less,hF,ab',hs]
    have h:=Nat.le_of_mul_le_mul_left w hb
    omega
  have one : (1:ℝ) ≤ l.natAbs := by exact_mod_cast lp
  have costF:(b:ℝ)*|(F:ℝ)*Real.log p-Real.log q| ≤ 2*T := by
    rw [KL,Nat.cast_mul,mul_assoc,←mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)] at absCost
    have e:=mul_le_mul_of_nonneg_right one (abs_nonneg ((F:ℝ)*Real.log p-Real.log q))
    rw [one_mul] at e
    exact (mul_le_mul_of_nonneg_left e (Nat.cast_nonneg _)).trans absCost
  obtain ⟨high,low⟩:=distance_bounds hp.two_le hq.pos tp ba fp hs hu ray wide pr qr slope cen err costF
  obtain ⟨x,xm,j,jp,e,ee,jq⟩:=endpoint_multiple hb ba fp hs hu ray touchQ
  obtain ⟨z,zm,m,mp,f,ff,pm⟩:=endpoint_multiple hb ba fp hs hu ray touchP
  have res:=prime_cap_on_ray hp.two_le fp tp (by omega : 2 ≤ b) hu fc (by omega : 0 < x)
    (by omega : 0 < z) (by omega : x ≤ F) (by omega : z ≤ F) ee ff jq pm high low
  omega
end CollisionMeasure
end
section
namespace CollisionMeasure
open ShortRelation Geometry

theorem finite_height {p q a b : ℕ} {ε : ℝ} (hp:p.Prime) (hq:q.Prime) (pq:p < q)
    (ha:0 < a) (bb:3 ≤ b) (he:0 < ε) (qa:q ≤ a+1)
    (ep:(p:ℝ)^ε=((a:ℝ)+1)/a) (eq:(q:ℝ)^ε=((b:ℝ)+1)/b)
    (dep:∃ i j k l : ℤ, (i≠0 ∨ j≠0) ∧ (jump a)^i*(jump b)^j=(p:ℚ)^k*(q:ℚ)^l) :
    Nat.log 2 (a+1) < 2^120 := by
  by_contra! big
  obtain ⟨ba,_,up⟩:=necessary_power_window hp.pos pq ha (by omega : 0 < b) he ep eq
  have z:=large_numbers big ((Nat.pow_log_le_self 2 (show a+1≠0 by omega)).trans (level_sizes hp bb ba qa up).1) hp.pos
    (supported_height hp hq pq ha bb he qa ep eq dep)
  have g:=geometric_base hp hq pq ha bb he qa ep eq dep
  rcases g with h|h|h <;> omega

end CollisionMeasure
end


section
namespace CollisionSupport

theorem val_mono {r u v:ℕ} (rr:r.Prime) (vz:0 < v) (uv:u∣v) : padicValNat r u ≤ padicValNat r v := by
  have uz : u≠0 := by rintro rfl;simp at uv;omega
  simpa only [←Nat.factorization_def _ rr] using (Nat.factorization_le_iff_dvd uz vz.ne').mpr uv r

/-- The ordinary lifting bound, including the 2-adic case when x is 1 modulo 4. -/
theorem sub_lift {r x m:ℕ} (rr:r.Prime) (xx:1 < x) (mp:0 < m) (dv:r∣x-1) (good:r=2 → 4∣x-1) :
    padicValNat r (x^m-1) ≤ padicValNat r (x-1)+padicValNat r m := by
  letI : Fact r.Prime:=⟨rr⟩
  have rn : ¬r∣x := by
    intro h
    have v:=Nat.dvd_sub h dv
    rw [show x-(x-1)=1 by omega] at v
    exact rr.not_dvd_one v
  rcases rr.eq_two_or_odd with rfl|odd
  · have four:=good rfl
    have xp : 0 < x^m := pow_pos (by omega) _
    have xp' : 1 < x^m := Nat.one_lt_pow mp.ne' xx
    have doub:=padicValNat.pow_two_sub_one xx rn (by omega : 2*m≠0) (even_two_mul m)
    have fact : x^(2*m)-1=(x^m-1)*(x^m+1) := by
      rw [mul_comm 2 m,pow_mul]
      simpa [Nat.mul_comm] using Nat.pow_two_sub_pow_two (x^m) 1
    rw [fact,padicValNat.mul (by omega) (by omega),padicValNat.mul (by decide) mp.ne'] at doub
    have ux:padicValNat 2 (x+1) ≤ 1 := by
      by_contra! high
      have h:2^2∣x+1:=(padicValNat_dvd_iff_le (by omega)).mpr high
      norm_num at h
      omega
    have eo:¬2∣x^m := fun h=>rn (Nat.prime_two.dvd_of_dvd_pow h)
    have even:2^1∣x^m+1 := by simp;omega
    have low:1 ≤ padicValNat 2 (x^m+1):=(padicValNat_dvd_iff_le (by omega)).mp even
    have two:padicValNat 2 2=1 := padicValNat_self
    omega
  · have v:=padicValNat.pow_sub_pow (Nat.odd_iff.mpr odd) (y:=1) xx dv rn mp.ne'
    simpa using v.le

theorem square_good {t:ℕ} (ht:1 < t) (h:2∣t^2-1) : 4∣t^2-1 := by
  rcases Nat.even_or_odd t with ⟨k,rfl⟩|⟨k,rfl⟩
  · have s : (k+k)^2=4*k^2 := by ring
    rw [s] at h
    have : 0 < k^2 := pow_pos (by omega) _
    omega
  · have s : (2*k+1)^2-1=4*(k^2+k) := by
      apply Nat.sub_eq_of_eq_add
      ring
    rw [s];exact dvd_mul_right .. 

theorem neighbor_divides {t m E:ℕ} (near:E+1=t^m ∨ E=t^m+1) : E∣(t^2)^m-1 := by
  have fact : (t^2)^m-1=(t^m-1)*(t^m+1) := by
    rw [←pow_mul,mul_comm 2 m,pow_mul]
    simpa [Nat.mul_comm] using Nat.pow_two_sub_pow_two (t^m) 1
  rw [fact]
  rcases near with z|rfl
  · rw [show t^m-1=E by omega]
    exact dvd_mul_right ..
  · exact dvd_mul_left ..

theorem smooth_divisor {t m E:ℕ} (ht:1 < t) (mp:0 < m) (ez:0 < E) (uv:E∣(t^2)^m-1)
    (smooth:∀ r, r.Prime → r∣E → r∣t^2-1) : E∣(t^2-1)*m := by
  have sq:1 < t^2:=Nat.one_lt_pow (by decide) ht
  apply (Nat.factorization_le_iff_dvd ez.ne' (Nat.mul_pos (by omega) mp).ne').mp
  intro r
  by_cases hr:r.Prime
  · by_cases re:r∣E
    · have rd:=smooth r hr re
      rw [Nat.factorization_mul (by omega) mp.ne',Finsupp.add_apply,Nat.factorization_def _ hr,
        Nat.factorization_def _ hr,Nat.factorization_def _ hr]
      exact (val_mono hr (Nat.sub_pos_of_lt (Nat.one_lt_pow mp.ne' sq)) uv).trans
        (sub_lift hr sq mp rd (fun e=>square_good ht (e ▸ rd)))
    · simp [Nat.factorization_eq_zero_of_not_dvd re]
  · simp [Nat.factorization_eq_zero_of_not_prime _ hr]

theorem smooth_neighbor {t m E:ℕ} (ht:1 < t) (mp:0 < m) (near:E+1=t^m ∨ E=t^m+1)
    (smooth:∀ r, r.Prime → r∣E → r∣t^2-1) : E∣(t^2-1)*m := by
  have gt:=Nat.one_lt_pow mp.ne' ht
  exact smooth_divisor ht mp (by omega) (neighbor_divides near) smooth

theorem smooth_exponent {t m E:ℕ} (ht:1 < t) (mp:0 < m) (near:E+1=t^m ∨ E=t^m+1)
    (smooth:∀ r, r.Prime → r∣E → r∣t^2-1) : m ≤ 4 := by
  have ep:=Nat.one_lt_pow mp.ne' ht
  have dv:=Nat.le_of_dvd (Nat.mul_pos (Nat.sub_pos_of_lt (Nat.one_lt_pow (by decide : 2≠0) ht)) mp) (smooth_neighbor ht mp near smooth)
  by_contra! large
  have grow (n:ℕ) (hn:5 ≤ n) : t^2*n+1 < t^n := by
    induction n,hn using Nat.le_induction with
    | base =>
      have x:=Nat.pow_le_pow_left (show 2 ≤ t by omega) 3
      have sq:=Nat.pow_le_pow_left (show 2 ≤ t by omega) 2
      rw [show 5=2+3 by decide,pow_add]
      nlinarith only [Nat.mul_le_mul_left (t^2) x,sq]
    | succ n hn ih =>
      rw [pow_succ t n]
      have h:=Nat.mul_le_mul_left (t^n) (show 2 ≤ t by omega)
      have g:=Nat.mul_le_mul_left (t^2) hn
      nlinarith only [h,g,ih]
  have g:=grow m large
  have z:=Nat.mul_le_mul_right m (Nat.sub_le (t^2) 1)
  omega
end CollisionSupport
end

section
namespace CollisionSupport
open ThresholdSupport

private def neighbors (n x y:ℕ) : Prop := (x=n ∧ y=n+1) ∨ (x=n+1 ∧ y=n)

theorem sorted_strips {p q n:ℕ} (hp:p.Prime) (hq:q.Prime) (hn:0 < n) (nq:n+1 < q) :
    ∃ x E u : ℕ, neighbors n x E ∧ strip p q x=x ∧ strip p q E ≤ x ∧ E=p^u*strip p q E := by
  have noQ {z:ℕ} (zpos:0 < z) (zle:z ≤ n+1) : ¬q∣z :=
    fun d=>(zle.trans_lt nq).not_ge (Nat.le_of_dvd zpos d)
  have rep {z:ℕ} (zp:0 < z) (zl:z ≤ n+1) : z=p^(z.factorization p)*strip p q z := by
    rw [strip,(Nat.ordCompl_eq_self_iff_zero_or_not_dvd _ hq).mpr (Or.inr (noQ zp zl))]
    exact (Nat.ordProj_mul_ordCompl_eq_self z p).symm
  by_cases d:p∣n+1
  · have pn:¬p∣n:=fun h=>hp.not_dvd_one (by simpa using Nat.dvd_sub d h)
    have U:=rep (Nat.succ_pos n) (le_refl _)
    refine ⟨n,n+1,(n+1).factorization p,Or.inl ⟨rfl,rfl⟩,strip_of_free pn (noQ hn (by omega)),?_,U⟩
    have fpos:=Nat.Prime.factorization_pos_of_dvd hp (Nat.succ_ne_zero n) d
    have pp:=hp.two_le.trans (Nat.le_self_pow fpos.ne' p)
    have h:=Nat.mul_le_mul_right (strip p q (n+1)) pp
    change n+1=p^((n+1).factorization p)*strip p q (n+1) at U
    change 2*strip p q (n+1) ≤ p^((n+1).factorization p)*strip p q (n+1) at h
    omega
  · exact ⟨n+1,n,n.factorization p,Or.inr ⟨rfl,rfl⟩,strip_of_free d (noQ (Nat.succ_pos n) (le_refl _)),
      (Nat.le_of_dvd hn (strip_dvd p q n)).trans (Nat.le_succ n),rep hn (Nat.le_succ n)⟩

theorem single_rep {p q a b : ℕ} {i j k l:ℤ} (hp:p.Prime) (hq:q.Prime) (bb:2 ≤ b) (ba:b < a)
    (aq:a+1 < q) (nz:i≠0 ∨ j≠0)
    (rel:(ShortRelation.jump a)^i*(ShortRelation.jump b)^j=(p:ℚ)^k*(q:ℚ)^l) :
    ∃ t w m n u v A B : ℕ, 1 < t ∧ 0 < w ∧ 0 < n ∧ n ≤ m ∧ m.Coprime n ∧
      neighbors a (t^m) A ∧ neighbors b (t^n) B ∧ A=p^u*w^m ∧ B=p^v*w^n := by
  obtain ⟨x,A,u,ax,xs,axl,ar⟩:=sorted_strips hp hq (by omega : 0 < a) aq
  obtain ⟨y,B,v,byy,ys,byl,br⟩:=sorted_strips hp hq (by omega : 0 < b) (by omega : b+1 < q)
  have bal:=balance_of_relation hp hq (by omega : 0 < a) (by omega : 0 < b)
    (show (jump a)^i*(jump b)^j=(p:ℚ)^k*(q:ℚ)^l from rel)
  have raw:=paired_powers (by omega : 0 < a) (by omega : 0 < b) bal
  have mat:Match i.natAbs j.natAbs (strip p q a) (strip p q (a+1)) (strip p q b) (strip p q (b+1)) := by
    rcases raw with ⟨h,g⟩|⟨h,g⟩
    · exact Or.inl ⟨g,h⟩
    · exact Or.inr ⟨g,h⟩
  have align:Match i.natAbs j.natAbs (strip p q x) (strip p q A) (strip p q y) (strip p q B) := by
    rcases ax with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases byy with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact mat
    · exact mat.swapBot
    · exact mat.swapTop
    · exact mat.swapTop.swapBot
  rw [xs,ys] at align
  have ha:=Nat.pow_le_pow_left axl i.natAbs
  have hb:=Nat.pow_le_pow_left byl j.natAbs
  have hpow:x^i.natAbs=y^j.natAbs ∧ (strip p q A)^i.natAbs=(strip p q B)^j.natAbs := by
    rcases align with h|⟨g,h⟩
    · exact h
    · omega
  have xb:a ≤ x ∧ x ≤ a+1 := by rcases ax with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
  have yb:b ≤ y ∧ y ≤ b+1 := by rcases byy with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
  have ip:0 < i.natAbs := by
    apply Int.natAbs_pos.mpr
    intro z
    have h:=hpow.1
    simp only [z,Int.natAbs_zero,pow_zero] at h
    exact (Nat.one_lt_pow (Int.natAbs_pos.mpr (nz.resolve_left (not_not.mpr z))).ne' (by omega : 1 < y)).ne h
  have jp:0 < j.natAbs := by
    apply Int.natAbs_pos.mpr
    intro z
    have h:=hpow.1
    simp only [z,Int.natAbs_zero,pow_zero] at h
    exact (Nat.one_lt_pow ip.ne' (by omega : 1 < x)).ne' h
  let g:=i.natAbs.gcd j.natAbs
  let m:=j.natAbs/g
  let n:=i.natAbs/g
  have gp:0 < g:=Nat.gcd_pos_of_pos_left _ ip
  have mp:0 < m:=Nat.div_pos (Nat.le_of_dvd jp (Nat.gcd_dvd_right ..)) gp
  have np:0 < n:=Nat.div_pos (Nat.le_of_dvd ip (Nat.gcd_dvd_left ..)) gp
  obtain ⟨t,xt,yt⟩:=Nat.exists_eq_pow_of_pow_eq_pow (Or.inl ip.ne') hpow.1
  obtain ⟨w,aw,bw⟩:=Nat.exists_eq_pow_of_pow_eq_pow (Or.inl ip.ne') hpow.2
  change x=t^m at xt
  change y=t^n at yt
  have tg:1 < t := by
    by_contra! h
    have z:=Nat.pow_le_pow_left h n
    simp at z;omega
  have wp:0 < w := by
    have Bp:0 < B:=by rcases byy with ⟨h,rfl⟩|⟨h,rfl⟩ <;> omega
    have wprod:=strip_pos (p:=p) (q:=q) Bp
    rw [bw] at wprod
    change 0 < w^n at wprod
    by_contra! z
    simp [show w=0 by omega,Nat.ne_of_gt np] at wprod
  have nm:n ≤ m := (Nat.pow_le_pow_iff_right tg).mp (by omega)
  exact ⟨t,w,m,n,u,v,A,B,tg,wp,np,nm,(show n.Coprime m from Nat.gcd_div_gcd_div_gcd_of_pos_left ip).symm,
    xt ▸ ax,yt ▸ byy,ar.trans (by rw [aw]),br.trans (by rw [bw])⟩
end CollisionSupport
end

section
namespace CollisionSupport
theorem neighbors_close {a x E:ℕ} (h:neighbors a x E) : E+1=x ∨ E=x+1 := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega

theorem single_exponent {p t w m n u v a b A B:ℕ} (hp:p.Prime) (bb:2 ≤ b) (ht:1 < t)
    (wp:0 < w) (np:0 < n) (nm:n ≤ m) (cp:m.Coprime n)
    (ax:neighbors a (t^m) A) (byy:neighbors b (t^n) B) (ar:A=p^u*w^m) (br:B=p^v*w^n) : m ≤ 5 := by
  have mp:0 < m := by omega
  have near:=neighbors_close ax
  have nb:=neighbors_close byy
  by_cases vz:v=0
  · have Bpow:B=w^n:=by simpa [vz] using br
    have one:n=1:=by
      rcases byy with ⟨x,y⟩|⟨x,y⟩
      · exact ThresholdSupport.consecutive_powers (by omega) np x.symm (y.symm.trans Bpow)
      · exact ThresholdSupport.consecutive_powers (by omega) np (y.symm.trans Bpow) x.symm
    subst n
    simp only [pow_one] at Bpow byy nb
    have wd:w∣t^2-1 := by
      rw [←Bpow]
      simpa only [pow_one] using (neighbor_divides (m:=1) (by simpa using nb))
    have wdA:w^m∣A := ar ▸ dvd_mul_left .. 
    have dv:=smooth_divisor ht mp (pow_pos wp m) (wdA.trans (neighbor_divides near))
      (fun r rr rd=>(rr.dvd_of_dvd_pow rd).trans wd)
    have ww:2 ≤ w:=by rcases byy with ⟨_,h⟩|⟨_,h⟩ <;> omega
    have ts:t ≤ w+1:=by omega
    have sq:t^2-1 ≤ 2*w^2 := by
      have z:=Nat.pow_le_pow_left ts 2
      have sqpos:=Nat.one_le_pow 2 t (by omega)
      have g:=Nat.mul_le_mul_left w ww
      have d:=Nat.sub_add_cancel sqpos
      nlinarith only [d,z,g,ww]
    have bl: w^m ≤ 2*w^2*m := (Nat.le_of_dvd (Nat.mul_pos (Nat.sub_pos_of_lt
      (Nat.one_lt_pow (by decide : 2≠0) ht)) mp) dv).trans (Nat.mul_le_mul_right m sq)
    by_contra! five
    have grow (k:ℕ) (hk:6 ≤ k) : 2*w^2*k < w^k := by
      induction k,hk using Nat.le_induction with
      | base =>
        rw [show 6=2+4 by decide,pow_add]
        have z:=Nat.pow_le_pow_left ww 4
        nlinarith only [Nat.mul_le_mul_left (w^2) z,pow_pos wp 2]
      | succ k lk ih =>
        rw [pow_succ w k]
        have z:=Nat.mul_le_mul_left (w^k) ww
        have g:=Nat.mul_le_mul_left (w^2) lk
        nlinarith only [z,g,ih]
    exact (grow m five).not_ge bl
  · have vb:0 < v := by omega
    have prime_covered (r:ℕ) (rr:r.Prime) (re:r∣A) : r∣B := by
      rw [ar] at re
      rw [br]
      rcases rr.dvd_mul.mp re with h|h
      · have z:=rr.dvd_of_dvd_pow h
        exact dvd_mul_of_dvd_left (z.trans (dvd_pow_self p vb.ne')) _
      · exact dvd_mul_of_dvd_right ((rr.dvd_of_dvd_pow h).trans (dvd_pow_self w np.ne')) _
    apply Nat.le_trans (m:=4) _ (by decide)
    apply smooth_exponent ht mp near
    intro r rr ra
    have k:=Nat.dvd_gcd (ra.trans (neighbor_divides near)) ((prime_covered r rr ra).trans (neighbor_divides nb))
    rwa [←pow_mul,←pow_mul,Nat.pow_sub_one_gcd_pow_sub_one,Nat.gcd_mul_left,cp.gcd_eq_one,mul_one] at k
end CollisionSupport
end

section
namespace CollisionSupport

theorem comparable {p u v w m n A B:ℕ} (ar:A=p^u*w^m) (br:B=p^v*w^n) :
    A^n∣B^m ∨ B^m∣A^n := by
  rw [ar,br,mul_pow,mul_pow,←pow_mul,←pow_mul,←pow_mul,←pow_mul,Nat.mul_comm n m]
  rcases le_total (u*n) (v*m) with h|h
  · exact Or.inl (Nat.mul_dvd_mul (pow_dvd_pow p h) (dvd_refl _))
  · exact Or.inr (Nat.mul_dvd_mul (pow_dvd_pow p h) (dvd_refl _))

private theorem relative {X A k:ℕ} (large:32 ≤ X) (near:A+1=X ∨ A=X+1) (kb:k ≤ 5) :
    4*(X:ℝ)^k < 5*(A:ℝ)^k ∧ 5*(A:ℝ)^k < 6*(X:ℝ)^k := by
  have xp:0 < (X:ℝ):=by exact_mod_cast (show 0 < X by omega)
  have lo : 31/32 ≤ (A:ℝ)/X := (le_div_iff₀ xp).mpr (by
    have l : (32:ℕ)*A ≥ 31*X := by omega
    exact_mod_cast (by linarith only [show (32:ℝ)*A ≥ 31*X by exact_mod_cast l] : (31:ℝ)/32*X ≤ A))
  have hi : (A:ℝ)/X ≤ 33/32 := (div_le_iff₀ xp).mpr (by
    have l : (32:ℕ)*A ≤ 33*X := by omega
    linarith only [show (32:ℝ)*A ≤ 33*X by exact_mod_cast l])
  have low:=pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 31/32) lo k
  have upper:=pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg A) xp.le) hi k
  have lk: (4:ℝ)/5 < (31/32)^k := by interval_cases k <;> norm_num
  have uk: (33/32:ℝ)^k < 6/5 := by interval_cases k <;> norm_num
  rw [show ((A:ℝ)/X)^k=A^k/(X:ℝ)^k by rw [div_pow]] at low upper
  have v:= (lt_div_iff₀ (pow_pos xp k)).mp (lk.trans_le low)
  have z:= (div_lt_iff₀ (pow_pos xp k)).mp (upper.trans_lt uk)
  constructor <;> linarith

theorem level_small {t m n a b A B:ℕ} (ht:1 < t) (bb:2 ≤ b) (ba:b < a) (np:0 < n) (nm:n ≤ m) (mb:m ≤ 5)
    (cp:m.Coprime n) (ax:neighbors a (t^m) A) (byy:neighbors b (t^n) B)
    (dvd:A^n∣B^m ∨ B^m∣A^n) : t^n < 32 := by
  by_contra! lg
  have cmp:=Nat.pow_le_pow_right (by omega : 0 < t) nm
  have r:=relative (lg.trans cmp) (neighbors_close ax) (nm.trans mb)
  have s:=relative lg (neighbors_close byy) mb
  push_cast at r s
  rw [←pow_mul] at r s
  rw [Nat.mul_comm n m] at s
  have r1:A^n < 2*B^m:=by exact_mod_cast (show (A:ℝ)^n < 2*(B:ℝ)^m by linarith)
  have r2:B^m < 2*A^n:=by exact_mod_cast (show (B:ℝ)^m < 2*(A:ℝ)^n by linarith)
  have tight {x y:ℕ} (d:x∣y) (xy:x < 2*y) (yx:y < 2*x) : x=y := by
    obtain ⟨k,rfl⟩:=d
    have k1:k < 2:=(Nat.lt_of_mul_lt_mul_left (by simpa [mul_comm 2 x] using yx))
    interval_cases k <;> simp_all
  have e:A^n=B^m:=dvd.elim (fun d=>tight d r1 r2) (fun d=>(tight d r2 r1).symm)
  obtain ⟨z,az,bz⟩:=Nat.exists_eq_pow_of_pow_eq_pow (Or.inl np.ne') e
  simp only [cp.symm.gcd_eq_one,Nat.div_one] at az bz
  have one:m=1 := by
    rcases ax with ⟨x,y⟩|⟨x,y⟩
    · exact ThresholdSupport.consecutive_powers (by omega) (np.trans_le nm) x.symm (y.symm.trans az)
    · exact ThresholdSupport.consecutive_powers (by omega) (np.trans_le nm) (y.symm.trans az) x.symm
  have n1:n=1:=by omega
  simp only [one,n1,pow_one] at ax byy az bz
  rcases ax with ⟨_,_⟩|⟨_,_⟩ <;> rcases byy with ⟨_,_⟩|⟨_,_⟩ <;> omega
end CollisionSupport
end

section
namespace CollisionSupport
open Geometry ShortRelation

theorem finite_without_table {p q a b:ℕ} {ε:ℝ} (hp:p.Prime) (hq:q.Prime) (pq:p < q)
    (ha:0 < a) (bb:2 ≤ b) (he:0 < ε) (ep:(p:ℝ)^ε=((a:ℝ)+1)/a) (eq:(q:ℝ)^ε=((b:ℝ)+1)/b)
    (dep:∃ i j k l:ℤ, (i≠0 ∨ j≠0) ∧ (jump a)^i*(jump b)^j=(p:ℚ)^k*(q:ℚ)^l) :
    p ≤ a+1 ∧ q < (a+1)^a ∧ Nat.log 2 (a+1) < 2^120 ∧ (b=2 ∨ a+1 < q → a ≤ 31^5) := by
  have hb:0 < b:=by omega
  obtain ⟨ba,lo,up⟩:=necessary_power_window hp.pos pq ha hb he ep eq
  have pa:p ≤ a+1 := by
    by_contra! large
    obtain ⟨i,j,k,l,nz,r⟩:=dep
    have miss (z:ℕ) (lg:a+1 < z) : ¬z∣a ∧ ¬z∣a+1 ∧ ¬z∣b ∧ ¬z∣b+1 := by
      exact ⟨Nat.not_dvd_of_pos_of_lt ha (by omega),Nat.not_dvd_of_pos_of_lt (by omega) lg,
       Nat.not_dvd_of_pos_of_lt hb (by omega),Nat.not_dvd_of_pos_of_lt (by omega) (by omega)⟩
    have zz:=CollisionMeasure.absent_left hp hq pq.ne ha hb (miss p large) r
    have zy:=CollisionMeasure.absent_left hq hp pq.ne.symm ha hb (miss q (by omega)) (r.trans (mul_comm _ _))
    exact (nonzero_base hp hq pq.ne ha hb he ep eq nz r).elim (fun z=>z zz) (fun z=>z zy)
  refine ⟨pa,((Nat.le_self_pow hb.ne' q).trans_lt lo).trans_le (Nat.pow_le_pow_left pa a),?_⟩
  have lgsmall (h:a ≤ 31^5) : Nat.log 2 (a+1) < 2^120 := by
    have al:a+1 < 2^26:=by omega
    have bl:Nat.log 2 (a+1) < 26:=(Nat.log_lt_iff_lt_pow (by decide) (by omega)).mpr al
    exact bl.trans_le (by decide +kernel)
  by_cases big:a+1 < q
  · obtain ⟨i,j,k,l,nz,r⟩:=dep
    obtain ⟨t,w,m,n,u,v,A,B,ht,wp,np,nm,cp,ax,byy,ar,br⟩:=single_rep hp hq bb ba big nz r
    have mb:=single_exponent hp bb ht wp np nm cp ax byy ar br
    have small:=level_small ht bb ba np nm mb cp ax byy (comparable ar br)
    have tc:t ≤ 31:=Nat.le_of_lt_succ ((Nat.le_self_pow np.ne' t).trans_lt small)
    have ac:a ≤ t^m:=by rcases ax with ⟨h,_⟩|⟨h,_⟩ <;> omega
    have bound:=ac.trans ((Nat.pow_le_pow_left tc m).trans (Nat.pow_le_pow_right (by decide : 0 < 31) mb))
    exact ⟨lgsmall bound,fun _=>bound⟩
  have qa:q ≤ a+1:=by omega
  by_cases low:b=2
  · subst b
    have grow (k:ℕ) (hk:16 ≤ k) : (k+1)^5 ≤ 2^(2*k+1) := by
      induction k,hk using Nat.le_induction with
      | base => decide
      | succ k hk ih =>
        have step:=Nat.pow_le_pow_left (show 8*(k+2) ≤ 9*(k+1) by omega) 5
        rw [mul_pow,mul_pow] at step
        have c:=Nat.mul_le_mul_left (9^5) ih
        rw [show 2*(k+1)+1=(2*k+1)+2 by omega,pow_add]
        change (k+2)^5 ≤ 2^(2*k+1)*4
        have sc:=step.trans c
        norm_num at sc
        omega
    have ac:a < 16:=by
      by_contra! high
      exact ((Nat.pow_le_pow_left hp.two_le (2*a+1)).trans_lt up).not_ge
        ((Nat.pow_le_pow_left qa 5).trans (grow a high))
    have bound:a ≤ 31^5:=by omega
    exact ⟨lgsmall bound,fun _=>bound⟩
  exact ⟨CollisionMeasure.finite_height hp hq pq ha (by omega) he qa ep eq dep,fun z=>False.elim (z.elim low big)⟩
end CollisionSupport
end

section
namespace CollisionSupport
namespace SmoothNeighbors

theorem odd_dvd_two_power_eq_one {w i : ℕ} (hw : Odd w) (h : w ∣ 2^i) : w = 1 := by
  obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp h
  cases j with
  | zero => simpa using hj
  | succ j =>
    exfalso
    obtain ⟨t, ht⟩ := hw
    rw [pow_succ] at hj
    omega

theorem four_dvd_two_power {i : ℕ} (h : 2 < 2^i) : 4 ∣ 2^i := by
  cases i with
  | zero => norm_num at h
  | succ i =>
    cases i with
    | zero => norm_num at h
    | succ i => exact ⟨2^i, by rw [pow_succ,pow_succ]; ring⟩

theorem neighboring_even_powers {i j x : ℕ} (h₁ : x = 2^i) (h₂ : x+2 = 2^j) : x ≤ 2 := by
  by_contra! h
  obtain ⟨u,hu⟩ := four_dvd_two_power (h₁ ▸ h)
  have hy : 2 < x+2 := by omega
  obtain ⟨v,hv⟩ := four_dvd_two_power (h₂ ▸ hy)
  omega

theorem odd_power_difference (x k : ℕ) (hx : 0 < x) :
    ∃ r : ℕ, x^(2*k+1) = x + (x^2-1)*r := by
  have h : 1 ≤ x^2 := Nat.one_le_pow _ _ hx
  induction k with
  | zero => exact ⟨0,by simp⟩
  | succ k ih =>
    obtain ⟨r,hr⟩ := ih
    refine ⟨x + x^2*r,?_⟩
    rw [show 2*(k+1)+1 = (2*k+1)+2 by omega, pow_add, hr]
    have hs : x^2-1+1=x^2 := Nat.sub_add_cancel h
    nlinarith [congrArg (fun z : ℕ => x*z) hs]

/-- A nontrivial odd power of an odd base cannot be adjacent to a power of two. -/
theorem odd_neighbor {q k i : ℕ} (hq : 2 < q) (ho : Odd q)
    (h : q^(2*k+1) = 2^i+1 ∨ q^(2*k+1)+1 = 2^i) : q^(2*k+1) = q := by
  obtain ⟨r,hr⟩ := odd_power_difference q k (by omega)
  obtain ⟨m,hm⟩ := ho
  have hmpos : 0 < m := by omega
  have hid : q^2-1 = (2*m)*(2*m+2) := by
    have hp : 1 ≤ q^2 := Nat.one_le_pow _ _ (by omega)
    have hs := Nat.sub_add_cancel hp
    nlinarith
  rcases h with h | h
  · let w := 1+(2*m+2)*r
    have hf : (2*m)*w=2^i := by dsimp [w]; rw [hid] at hr; nlinarith
    have how : Odd w := ⟨(m+1)*r,by dsimp [w]; ring⟩
    have hw := odd_dvd_two_power_eq_one how (show w ∣ 2^i from ⟨2*m, by rw [← hf, Nat.mul_comm]⟩)
    dsimp [w] at hw
    have hzero : r=0 := by by_contra! hne; have : 0 < (2*m+2)*r := Nat.mul_pos (by omega) (by omega); omega
    simpa [hzero] using hr
  · let w := 1+(2*m)*r
    have hf : (2*m+2)*w=2^i := by dsimp [w]; rw [hid] at hr; nlinarith
    have how : Odd w := ⟨m*r,by dsimp [w]; ring⟩
    have hw := odd_dvd_two_power_eq_one how (show w ∣ 2^i from ⟨2*m+2, by rw [← hf, Nat.mul_comm]⟩)
    dsimp [w] at hw
    have hzero : r=0 := by by_contra! hne; have : 0 < (2*m)*r := Nat.mul_pos (by omega) (by omega); omega
    simpa [hzero] using hr

theorem square_neighbor {u i : ℕ} (hu : 1 < u) (ho : Odd u)
    (h : u^2 = 2^i+1 ∨ u^2+1 = 2^i) : u = 3 ∧ u^2 = 2^i+1 := by
  obtain ⟨t,ht⟩ := ho
  rcases h with h | h
  · have hf : (2*t)*(2*t+2) = 2^i := by nlinarith
    obtain ⟨j,_,hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
      (show 2*t ∣ 2^i from ⟨2*t+2,hf.symm⟩)
    obtain ⟨k,_,hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
      (show 2*t+2 ∣ 2^i from ⟨2*t,by rw [← hf,Nat.mul_comm]⟩)
    have hx := neighboring_even_powers hj hk
    exact ⟨by omega,h⟩
  · have h2 : 2 < 2^i := by nlinarith
    obtain ⟨v,hv⟩ := four_dvd_two_power h2
    have hz : u^2+1 = 4*(t^2+t)+2 := by rw [ht]; ring
    omega

theorem prime_power_neighbor {q j i : ℕ} (hq : q.Prime) (hqo : 2 < q)
    (hj : 0 < j) (h : q^j = 2^i+1 ∨ q^j+1 = 2^i) :
    q^j = q ∨ (q=3 ∧ q^j=9 ∧ 2^i=8) := by
  have ho := hq.odd_of_ne_two (by omega)
  rcases Nat.even_or_odd j with he | hodd
  · obtain ⟨k,hk⟩ := he
    have hk' : j=2*k := by omega
    have hkpos : 0 < k := by omega
    have hu : q^j = (q^k)^2 := by rw [hk',Nat.mul_comm 2 k,pow_mul]
    rw [hu] at h
    obtain ⟨hu3,hs⟩ := square_neighbor (Nat.one_lt_pow hkpos.ne' hq.one_lt) ho.pow h
    have hq3 : q ∣ 3 := hu3 ▸ dvd_pow_self q hkpos.ne'
    have heq : q=3 := ((Nat.dvd_prime (by decide : Nat.Prime 3)).mp hq3).resolve_left hq.ne_one
    exact Or.inr ⟨heq,by rw [hu,hu3]; norm_num,by rw [hu3] at hs; omega⟩
  · obtain ⟨k,hk⟩ := hodd
    rw [hk] at h ⊢
    exact Or.inl (odd_neighbor hqo ho h)

end SmoothNeighbors


namespace SmoothNeighbors

theorem neighbors_factors {q x y : ℕ} (hq : q.Prime) (hqo : 2 < q)
    (hx : 1 < x) (hy : 1 < y) (hcop : x.Coprime y)
    (hodd : ¬ 2 ∣ x)
    (hxsm : ∀ r : ℕ, r.Prime → r ∣ x → r=2 ∨ r=q)
    (hysm : ∀ r : ℕ, r.Prime → r ∣ y → r=2 ∨ r=q) :
    ∃ j i : ℕ, 0 < j ∧ x=q^j ∧ y=2^i := by
  obtain ⟨r,hr,hrx⟩ := Nat.exists_prime_and_dvd hx.ne'
  have hrq : r=q := (hxsm r hr hrx).resolve_left (by rintro rfl; exact hodd hrx)
  have hqx : q ∣ x := hrq ▸ hrx
  have hnqy : ¬ q ∣ y := fun h => hq.ne_one (Nat.eq_one_of_dvd_coprimes hcop hqx h)
  have ex := Nat.eq_prime_pow_of_unique_prime_dvd (ne_of_gt (by omega : 0 < x))
    (p:=q) (fun {r} hr hd => (hxsm r hr hd).resolve_left (by rintro rfl; exact hodd hd))
  have ey := Nat.eq_prime_pow_of_unique_prime_dvd (ne_of_gt (by omega : 0 < y))
    (p:=2) (fun {r} hr hd => (hysm r hr hd).resolve_right (by rintro rfl; exact hnqy hd))
  refine ⟨_,_,?_,ex,ey⟩
  by_contra! h
  have hz : x.primeFactorsList.length=0 := by omega
  simp [hz] at ex
  omega

theorem smooth_pair {q a : ℕ} (hq : q.Prime) (hqo : 2 < q) (ha : 2 ≤ a)
    (hs : ∀ r : ℕ, r.Prime → r ∣ a*(a+1) → r=2 ∨ r=q) :
    (a=q ∧ ∃ i : ℕ, a+1=2^i) ∨ (a+1=q ∧ ∃ i : ℕ, a=2^i) ∨ (q=3 ∧ a=8) := by
  have h1 (r : ℕ) (hr : r.Prime) (hd : r ∣ a) := hs r hr (hd.trans (dvd_mul_right a (a+1)))
  have h2 (r : ℕ) (hr : r.Prime) (hd : r ∣ a+1) := hs r hr (hd.trans (dvd_mul_left (a+1) a))
  have hcop : a.Coprime (a+1) := by simp
  by_cases he : 2 ∣ a
  · have hodd : ¬ 2 ∣ a+1 := by omega
    obtain ⟨j,i,hj,hqj,h2i⟩ := neighbors_factors hq hqo (by omega) ha hcop.symm hodd h2 h1
    have hd : q^j=2^i+1 := by omega
    rcases prime_power_neighbor hq hqo hj (Or.inl hd) with h | ⟨rfl,h,_⟩
    · exact Or.inr (Or.inl ⟨by omega,_,h2i⟩)
    · exact Or.inr (Or.inr ⟨rfl,by omega⟩)
  · obtain ⟨j,i,hj,hqj,h2i⟩ := neighbors_factors hq hqo ha (by omega) hcop he h1 h2
    have hd : q^j+1=2^i := by omega
    rcases prime_power_neighbor hq hqo hj (Or.inr hd) with h | ⟨_,h,h'⟩
    · exact Or.inl ⟨by omega,_,h2i⟩
    · omega

end SmoothNeighbors
open ShortRelation Geometry
theorem vneighbor_large {p a : ℕ} (hp : p.Prime) (ha : 0 < a) (hl : a+1 < p) :
    padicValRat p (((a:ℚ)+1)/a)=0 := by
  let : Fact p.Prime := ⟨hp⟩
  have pos : 0 < (a:ℚ) := by exact_mod_cast ha
  rw [padicValRat.div (by positivity) pos.ne', ← Nat.cast_add_one,padicValRat.of_nat,padicValRat.of_nat]
  rw [padicValNat.eq_zero_of_not_dvd (Nat.not_dvd_of_pos_of_lt (by omega) hl),
    padicValNat.eq_zero_of_not_dvd (Nat.not_dvd_of_pos_of_lt ha (by omega : a < p))]
  simp


theorem dependent_first_shape {p q a : ℕ} {ε : ℝ} {i j k l : ℤ}
    (hp : p.Prime) (hq : q.Prime) (pq : p < q) (ha : 0 < a) (he : 0 < ε)
    (ep : (p:ℝ)^ε=((a:ℝ)+1)/a) (eq : (q:ℝ)^ε=((1:ℝ)+1)/1)
    (nz : i≠0 ∨ j≠0) (rel : (jump a)^i*(jump 1)^j=(p:ℚ)^k*(q:ℚ)^l) :
    p=2 ∨ (a=p ∧ ∃ t : ℕ, a+1=2^t) ∨ (a+1=p ∧ ∃ t : ℕ, a=2^t) ∨ (p=3 ∧ a=8) := by
  by_cases p2 : p=2
  · exact Or.inl p2
  right
  have odd : 2 < p := by have := hp.two_le;omega
  have ba := (necessary_power_window (b:=1) hp.pos pq ha (by decide) he ep (by simpa using eq)).1
  have big := first_prime_exceeds_level hp hq pq ha he ep eq
  have az : 0 < jump a := by dsimp [jump];positivity
  have bz : jump 1=(2:ℚ) := by norm_num [jump]
  rw [bz] at rel
  have pv : 0 < (p:ℚ) := by exact_mod_cast hp.pos
  have qv : 0 < (q:ℚ) := by exact_mod_cast hq.pos
  have atprime (r : ℕ) (hr : r.Prime) :=
    congrArg (padicValRat r) rel
  have eqv := atprime q hq
  rw [vlinear hq az.ne' (by decide : (2:ℚ)≠0),vlinear hq pv.ne' qv.ne',vprime_other hq hp pq.ne.symm,padicValRat.self hq.one_lt] at eqv
  have av : padicValRat q (jump a)=0 := vneighbor_large hq ha big
  have qtwo : padicValRat q (2:ℚ)=0 := vprime_other hq Nat.prime_two (show q≠2 by omega)
  have lz : l=0 := by rw [av,qtwo] at eqv;omega
  have ine : i≠0 := by
    intro iz
    have jn := nz.resolve_left (by simp [iz])
    have v := atprime 2 Nat.prime_two
    rw [vlinear Nat.prime_two az.ne' (by decide : (2:ℚ)≠0),vlinear Nat.prime_two pv.ne' qv.ne',
      show padicValRat 2 (2:ℚ)=1 from padicValRat.self (by decide),vprime_other Nat.prime_two hp (by omega),iz,lz] at v
    exact jn (by simpa using v)
  apply SmoothNeighbors.smooth_pair hp odd ba
  intro r hr dvd
  by_contra! diff
  have row := atprime r hr
  have r2 : padicValRat r (2:ℚ)=0 := vprime_other hr Nat.prime_two diff.1
  rw [vlinear hr az.ne' (by decide : (2:ℚ)≠0),vlinear hr pv.ne' qv.ne',vprime_other hr hp diff.2,r2,lz] at row
  exact mul_ne_zero ine (neighbor_nonzero hr ha dvd) (by simpa [jump] using row)


end CollisionSupport
end
section
namespace CollisionSupport
open Geometry ShortRelation
private theorem bracket {p q a b N r s u v:ℕ} (hp:p.Prime) (hq:q.Prime) (ha:0 < a) (hb:0 < b) {ε:ℝ}
    (he:0 < ε) (ep:(p:ℝ)^ε=((a:ℝ)+1)/a) (eq:(q:ℝ)^ε=((b:ℝ)+1)/b)
    (low:N^s < p^r) (lo:(a+1)^r*b^s < (b+1)^s*a^r)
    (high:p^u < (N+1)^v) (hi:(b+1)^v*a^u < (a+1)^u*b^v) : False := by
  apply no_strict_cut hp hq ha hb he ep eq
  rcases le_or_gt q N with l|h
  · exact ⟨r,s,Or.inr ⟨(Nat.pow_le_pow_left l s).trans_lt low,lo⟩⟩
  · exact ⟨u,v,Or.inl ⟨high.trans_le (Nat.pow_le_pow_left h v),hi⟩⟩


private theorem omit_3_2 {q:ℕ} {ε:ℝ} (hq:q.Prime) (he:0 < ε)
    (ep:(3:ℝ)^ε=((2:ℝ)+1)/2) (eq:(q:ℝ)^ε=((1:ℝ)+1)/1) : False := by
  exact bracket (p:=3) (a:=2) (b:=1) (N:=6) (r:=5) (s:=3) (u:=7) (v:=4)
    (by decide) hq (by decide) (by decide) he ep (by simpa using eq) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem omit_3_3 {q:ℕ} {ε:ℝ} (hq:q.Prime) (he:0 < ε)
    (ep:(3:ℝ)^ε=((3:ℝ)+1)/3) (eq:(q:ℝ)^ε=((1:ℝ)+1)/1) : False := by
  exact bracket (p:=3) (a:=3) (b:=1) (N:=14) (r:=53) (s:=22) (u:=17) (v:=7)
    (by decide) hq (by decide) (by decide) he ep (by simpa using eq) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem omit_3_8 {q:ℕ} {ε:ℝ} (hq:q.Prime) (he:0 < ε)
    (ep:(3:ℝ)^ε=((8:ℝ)+1)/8) (eq:(q:ℝ)^ε=((1:ℝ)+1)/1) : False := by
  exact bracket (p:=3) (a:=8) (b:=1) (N:=642) (r:=153) (s:=26) (u:=206) (v:=35)
    (by decide) hq (by decide) (by decide) he ep (by simpa using eq) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem omit_5_4 {q:ℕ} {ε:ℝ} (hq:q.Prime) (he:0 < ε)
    (ep:(5:ℝ)^ε=((4:ℝ)+1)/4) (eq:(q:ℝ)^ε=((1:ℝ)+1)/1) : False := by
  exact bracket (p:=5) (a:=4) (b:=1) (N:=148) (r:=59) (s:=19) (u:=87) (v:=28)
    (by decide) hq (by decide) (by decide) he ep (by simpa using eq) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem omit_7_7 {q:ℕ} {ε:ℝ} (hq:q.Prime) (he:0 < ε)
    (ep:(7:ℝ)^ε=((7:ℝ)+1)/7) (eq:(q:ℝ)^ε=((1:ℝ)+1)/1) : False := by
  exact bracket (p:=7) (a:=7) (b:=1) (N:=24367) (r:=1822) (s:=351) (u:=2964) (v:=571)
    (by decide) hq (by decide) (by decide) he ep (by simpa using eq) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end CollisionSupport

end


section
namespace HermiteGap

private theorem uniform_block {n i r j : ℕ} (nn : 0 < n) (jx : 0 < j) (b : i+r ≤ j*n) :
    den (span n) (i+r) ≤ den (span n) i*(j*(j+1))^r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have cap : (i+(r+1))/n ≤ j := by
      simpa [Nat.mul_div_cancel _ nn] using (show (i+(r+1))/n ≤ (j*n)/n from Nat.div_le_div_right b)
    have delta : span n (i+(r+1)) ≤ j*(j+1) :=
      Nat.mul_le_mul (max_le jx cap) (Nat.succ_le_succ cap)
    rw [Nat.add_succ,den,pow_succ,←mul_assoc]
    exact Nat.mul_le_mul (ih (by omega)) delta

/-- One block introduces only the possible spans j and j+1, so the
clearing factor increases by at most (j(j+1))^n. -/
theorem block_den (s n : ℕ) (nn : 0 < n) : den (span n) (s*n) ≤ (s.factorial*(s+1).factorial)^n := by
  induction s with
  | zero => simp [den]
  | succ s ih =>
    have z:=uniform_block (n:=n) (i:=s*n) (r:=n) (j:=s+1) nn (by omega) (by rw [Nat.succ_mul])
    rw [Nat.succ_mul]
    apply z.trans
    apply (Nat.mul_le_mul_right _ ih).trans
    rw [←mul_pow,Nat.factorial_succ (s+1),Nat.factorial_succ s]
    apply le_of_eq
    congr 1
    ring

/-- Lower-bound the factorial by grouping its factors in blocks of length n. -/
theorem block_factorial (t n : ℕ) :
    n.factorial*n^(t*n)*t.factorial^n ≤ ((t+1)*n).factorial := by
  induction t with
  | zero => simp
  | succ t ih =>
    have z:=fstep ((t+1)*n) n
    rw [←Nat.succ_mul] at z
    apply le_trans _ z
    apply le_trans _ (Nat.mul_le_mul_right (((t+1)*n)^n) ih)
    rw [Nat.succ_mul,pow_add,Nat.factorial_succ,mul_pow,←Nat.succ_mul,mul_pow]
    exact le_of_eq (by simp only [Nat.succ_eq_add_one];ring)

end HermiteGap
end

section
namespace HermiteGap
private theorem product_round_gap {F y U W D E : ℝ} {z : ℤ} (du : D ≤ U) (dp : 1 ≤ D) (up : 1 ≤ U) (ep : 0 ≤ E)
    (pos : 0 ≤ F) (lo : 1 ≤ U*F) (hi : 2*D*F ≤ 1)
    (eq : D*y=z) (wp : 0 ≤ W) (er : |F-y| ≤ W*E) : 1 ≤ 2*U*W*E := by
  have uu : 0 ≤ U := by linarith
  have dd : 0 < D := by linarith
  have e0 : 0 ≤ U*W*E := by positivity
  by_cases zz : z=0
  · rw [zz,Int.cast_zero] at eq
    have yy := (mul_eq_zero.mp eq).resolve_left dd.ne'
    rw [yy,sub_zero,abs_of_nonneg pos] at er
    nlinarith only [lo,e0,mul_le_mul_of_nonneg_left er uu]
  · have za : (1:ℝ) ≤ |(z:ℝ)| := by exact_mod_cast Int.one_le_abs zz
    rw [←eq,abs_mul,abs_of_pos dd] at za
    have tr:=abs_sub_le y F 0
    rw [sub_zero,sub_zero,abs_sub_comm y F,abs_of_nonneg pos] at tr
    have r : D*|F-y| ≤ U*(W*E) := mul_le_mul du er (abs_nonneg _) uu
    nlinarith only [za,hi,r,mul_le_mul_of_nonneg_left tr dd.le]

set_option maxHeartbeats 700000 in
theorem product_measure {s n X p M V U W A : ℕ} (nn : 0 < n) (pp : 2 ≤ p) (vp : 0 < V) (xo : 1 ≤ X)
    (av : (A:ℝ) ≤ 2*Real.log p) (lx : |Real.log p| ≤ X) (tx : |(M:ℝ)/V| ≤ X)
    (budgets : let d:=s*n
      let D:=den (span n) d*n.factorial*V^n
      2*D*p^s*X^d ≤ d.factorial ∧ D ≤ U ∧ 2^d*p^s*n*X^n ≤ W ∧ 2^d*d.factorial ≤ U*A^d) :
    1 ≤ 2*(U:ℝ)*W*|Real.log p-(M:ℝ)/V| := by
  let d:=s*n
  let B:=den (span n) d
  let D:=B*n.factorial*V^n
  change 2*D*p^s*X^d ≤ d.factorial ∧ D ≤ U ∧ 2^d*p^s*n*X^n ≤ W ∧ 2^d*d.factorial ≤ U*A^d at budgets
  let v:=fun i : ℕ => i/n
  let x:=Real.log (p:ℝ)
  let T:ℝ:=(M:ℝ)/V
  let F:=diff v d 0 x
  let E:=|x-T|
  have hp : 0 < (p:ℝ) := by exact_mod_cast (show 0 < p by omega)
  have vl (i : ℕ) (hi : i ≤ d) : v i ≤ s := by
    dsimp [v]
    simpa [d,Nat.mul_div_cancel _ nn] using (show i/n ≤ d/n from Nat.div_le_div_right hi)
  have ov : Monotone v := fun _ _ hij => Nat.div_le_div_right hij
  have rr : 1/2 ≤ x := by
    have h:=Real.log_le_log (by norm_num : 0 < (2:ℝ)) (by exact_mod_cast pp : (2:ℝ) ≤ p)
    linarith [Real.log_two_gt_d9]
  have x0 : 0 ≤ x := by linarith
  have xs : x ≤ X := (le_abs_self _).trans lx
  have leaf (h i : ℕ) (hi : i+h ≤ d) (flat : v i=v (i+h)) : h ≤ n := by
    by_contra! big
    have z:=ov (show i+n ≤ i+h by omega)
    change (i+n)/n ≤ (i+h)/n at z
    change i/n=(i+h)/n at flat
    rw [Nat.add_div_right _ nn,←flat] at z
    omega
  have dv (i h : ℕ) (_ : i+h ≤ d) (lt : v i < v (i+h)) : v (i+h)-v i∣span n h := span_div nn i h lt
  have bigE : 0 ≤ (p:ℝ)^s*n*(X:ℝ)^n*E := mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hp.le _) (Nat.cast_nonneg _)) (pow_nonneg (Nat.cast_nonneg _) _)) (abs_nonneg _)
  obtain ⟨y,⟨z,ze⟩,err⟩:=round_variable v ov (span n) (n.factorial*V^n) d x _ bigE dv (fun h i hi flat =>
    leaf_bound vp (leaf h i hi flat) (vl i (by omega)) (by omega) (by exact_mod_cast xo) lx tx) d 0 (by omega)
  have dz : (D:ℝ)*y=z := by simpa [D,B,mul_assoc] using ze
  have dd : 1 ≤ (D:ℝ) := by exact_mod_cast (show 0 < D by dsimp [D,B];exact Nat.mul_pos (Nat.mul_pos (den_pos n d) (Nat.factorial_pos _)) (pow_pos vp _))
  have ub : (D:ℝ) ≤ U := by exact_mod_cast budgets.2.1
  have uo : 1 ≤ (U:ℝ) := dd.trans ub
  have h0:=diff_bounds v ov d 0 s (vl _ (by omega)) x0
  have ee : Real.exp ((s:ℝ)*x)=(p:ℝ)^s := by
    dsimp [x];rw [Real.exp_nat_mul,Real.exp_log hp]
  rw [ee] at h0
  change x^d/d.factorial ≤ F ∧ F ≤ (p:ℝ)^s*(x^d/d.factorial) at h0
  have df : 0 < (d.factorial:ℝ) := by positivity
  have fpos : 0 ≤ F := (by positivity : 0 ≤ x^d/(d.factorial:ℝ)).trans h0.1
  have lo : 1 ≤ (U:ℝ)*F := by
    have pwr:=pow_le_pow_left₀ (Nat.cast_nonneg A) av d
    change (A:ℝ)^d ≤ (2*x)^d at pwr
    rw [mul_pow] at pwr
    have u : (2:ℝ)^d*d.factorial ≤ U*(A:ℝ)^d := by exact_mod_cast budgets.2.2.2
    have z:=u.trans (mul_le_mul_of_nonneg_left pwr (Nat.cast_nonneg (α:=ℝ) U))
    have uf : (d.factorial:ℝ) ≤ U*x^d := by
      apply (mul_le_mul_iff_right₀ (show (0:ℝ) < 2^d by positivity)).mp
      nlinarith only [z]
    have lo':=(div_le_iff₀ df).mp h0.1
    apply (mul_le_mul_iff_left₀ df).mp
    nlinarith only [uf,mul_le_mul_of_nonneg_left lo' (Nat.cast_nonneg (α:=ℝ) U)]
  have hi : 2*(D:ℝ)*F ≤ 1 := by
    have bu : 2*(D:ℝ)*(p:ℝ)^s*(X:ℝ)^d ≤ d.factorial := by exact_mod_cast budgets.1
    have uu : 2*(D:ℝ)*(p:ℝ)^s*x^d ≤ d.factorial :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ x0 xs d) (by positivity)).trans bu
    have temp := mul_le_mul_of_nonneg_left h0.2 (show 0 ≤ 2*(D:ℝ) by positivity)
    apply temp.trans
    rw [←mul_div_assoc,←mul_div_assoc]
    exact (div_le_one df).mpr (by simpa [mul_assoc] using uu)
  have er : |F-y| ≤ (W:ℝ)*E := by
    have coef : (2:ℝ)^d*(p:ℝ)^s*n*(X:ℝ)^n ≤ W := by exact_mod_cast budgets.2.2.1
    exact err.trans (by simpa [mul_assoc] using mul_le_mul_of_nonneg_right coef (abs_nonneg (x-T)))
  exact product_round_gap ub dd uo (abs_nonneg _) fpos lo hi dz (Nat.cast_nonneg _) er

end HermiteGap
end

section
namespace CollisionMeasure
open HermiteGap

private def Mesh (v A P s m l f e a c u w:ℕ):Prop :=
  let n:=2^m
  let d:=s*n
  1 ≤ s ∧ 1 ≤ A ∧ 2^a ≤ A ∧ s ≤ 2^c ∧ s.factorial*(s+1).factorial ≤ 2^l ∧ 2^f ≤ (s-1).factorial ∧
  7*P+10 ≤ 10*2^e ∧ 1+l*n+v*n+P*s+e*d ≤ m*((s-1)*n)+f*n ∧
  l*n+m*n+v*n ≤ u ∧ d+P*s+m+e*n ≤ w ∧ d+(c+m)*d ≤ u+a*d
private instance (v A P s m l f e a c u w:ℕ):Decidable (Mesh v A P s m l f e a c u w):=by unfold Mesh;infer_instance

theorem mesh_measure {v A P s m l f e a c u w p V M:ℕ}
    (ok:Mesh v A P s m l f e a c u w) (pl:2^A ≤ p) (ph:p ≤ 2^P) (hp:2 ≤ p)
    (vp:0 < V) (vb:V ≤ 2^v) :
    1 ≤ (2:ℝ)^(1+u+w)*|(V:ℝ)*Real.log p-M| := by
  let n:=2^m
  let d:=s*n
  let B:=den (span n) d
  let D:=B*n.factorial*V^n
  let X:=2^e
  let U:=2^u
  let W:=2^w
  obtain ⟨sp,ap,ab,sc,lb,fb,xs,cut,db,wb,dl⟩:=ok
  change 1+l*n+v*n+P*s+e*d ≤ m*((s-1)*n)+f*n at cut
  change l*n+m*n+v*n ≤ u at db
  change d+P*s+m+e*n ≤ w at wb
  change d+(c+m)*d ≤ u+a*d at dl
  have nn : 0 < n := pow_pos (by decide) _
  have np {x y : ℕ} (h : x ≤ y) : 2^x ≤ 2^y := Nat.pow_le_pow_right (by decide) h
  have bb : B ≤ 2^(l*n) := (block_den s n nn).trans (pow2 lb n)
  have powv:=pow2 vb n
  have pows:=pow2 ph s
  have xx : X ≤ 2^e := le_refl _
  have nx : n ≤ 2^m := le_refl _
  have fn : n.factorial ≤ 2^(m*n) := (Nat.factorial_le_pow n).trans (pow2 nx _)
  have hD : D ≤ U := (mul2 (mul2 bb fn) powv).trans (np db)
  have hW : 2^d*p^s*n*X^n ≤ W := (mul2 (mul2 (mul2 (le_refl _) pows) nx) (pow2 xx _)).trans (np wb)
  have df : 2^d*d.factorial ≤ U*A^d := by
    have b1 : d ≤ 2^(c+m) := mul2 sc nx
    have up := mul2 (le_refl (2^d)) ((Nat.factorial_le_pow d).trans (pow2 b1 d))
    apply (up.trans (np dl)).trans
    rw [pow_add,pow_mul]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ab d)
  have fbound : 2*D*p^s*X^d ≤ d.factorial := by
    have low:=block_factorial (s-1) n
    rw [Nat.sub_add_cancel sp] at low
    have cap:=(mul2 (mul2 (mul2 (mul2 (show 2 ≤ 2^1 by decide) bb) powv) pows) (pow2 xx d)).trans (np cut)
    have small : 2*B*V^n*p^s*X^d ≤ n^((s-1)*n)*(s-1).factorial^n := by
      apply cap.trans
      rw [pow_add,pow_mul 2 m ((s-1)*n),pow_mul 2 f n];exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left fb n)
    have tmp:=Nat.mul_le_mul_left n.factorial small
    dsimp only [D,d] at *
    nlinarith only [tmp,low]
  have pr : 0 < (p:ℝ) := by exact_mod_cast (show 0 < p by omega)
  have lowlog : (A:ℝ) ≤ 2*Real.log p := by
    have b1:=Real.log_le_log (show 0 < (2:ℝ)^A by positivity) (by exact_mod_cast pl : (2:ℝ)^A ≤ p)
    rw [Real.log_pow] at b1
    have l : 1/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    nlinarith only [b1,mul_le_mul_of_nonneg_left l (Nat.cast_nonneg (α:=ℝ) A)]
  have x0 := Real.log_nonneg (by exact_mod_cast (show 1 ≤ p by omega) : (1:ℝ) ≤ p)
  have xu : 1+Real.log p ≤ (X:ℝ) := by
    have b1:=Real.log_le_log pr (by exact_mod_cast ph : (p:ℝ) ≤ (2:ℝ)^P)
    rw [Real.log_pow] at b1
    have l : Real.log 2 ≤ 7/10 := by linarith [Real.log_two_lt_d9]
    have g : 7*(P:ℝ)+10 ≤ 10*(X:ℝ) := by exact_mod_cast xs
    linarith only [b1,g,mul_le_mul_of_nonneg_left l (Nat.cast_nonneg (α:=ℝ) P)]
  have vr : (1:ℝ) ≤ V := by exact_mod_cast vp
  have vz : 0 < (V:ℝ) := by linarith
  have g:1 ≤ 2*(U:ℝ)*W*|Real.log p-(M:ℝ)/V|:=by
    by_cases far:1 ≤ |Real.log p-(M:ℝ)/V|
    · have uu:(1:ℝ) ≤ U:=by exact_mod_cast (show 1 ≤ 2^u from Nat.one_le_two_pow)
      have ww:(1:ℝ) ≤ W:=by exact_mod_cast (show 1 ≤ 2^w from Nat.one_le_two_pow)
      have uw:=one_le_mul_of_one_le_of_one_le uu ww
      nlinarith only [mul_le_mul_of_nonneg_right uw (abs_nonneg (Real.log p-(M:ℝ)/V)),far]
    · have tx:|(M:ℝ)/V| ≤ X:=by
        rw [abs_of_nonneg (by positivity : 0 ≤ (M:ℝ)/V)]
        linarith only [neg_abs_le (Real.log p-(M:ℝ)/V),lt_of_not_ge far,xu]
      exact product_measure nn hp vp (Nat.one_le_two_pow) lowlog (by rw [abs_of_nonneg x0];linarith) tx
        ⟨fbound,hD,hW,df⟩
  have id : |(V:ℝ)*Real.log p-M|=(V:ℝ)*|Real.log p-(M:ℝ)/V|:=by
    rw [←abs_of_pos vz,←abs_mul,abs_of_pos vz];congr 1;field_simp
  have zz:=mul_le_mul_of_nonneg_right vr (abs_nonneg (Real.log p-(M:ℝ)/V))
  rw [one_mul,←id] at zz
  have out:=g.trans (mul_le_mul_of_nonneg_left zz (show 0 ≤ 2*(U:ℝ)*W by positivity))
  simpa only [U,W,Nat.cast_pow,Nat.cast_ofNat,pow_add,pow_one] using out
end CollisionMeasure
end

section
namespace CollisionMeasure
open HermiteGap Geometry ShortRelation

private theorem abs_int_nat (z:ℤ):|(z:ℝ)|=(z.natAbs:ℝ):=by
  change |(z:ℝ)|=Nat.cast z.natAbs
  rw [←Int.cast_natCast (R:=ℝ),Int.natCast_natAbs,Int.cast_abs]

theorem mesh_height {H A P s m l f e a c u w p b t:ℕ} {V M:ℤ}
    (ok:Mesh (5+3*H) A P s m l f e a c u w) (lo:2^A ≤ p) (hi:p ≤ 2^P)
    (hp:2 ≤ p) (bound:t+1 ≤ 2^H) (lb:2^t ≤ 9*b^2) (mn:M≠0)
    (mh:M.natAbs ≤ 8*(t+1)^3)
    (res:(b:ℝ)*|(V:ℝ)*Real.log p-M| ≤ 24*((t:ℝ)+1)^5) :
    t ≤ 4+2*(6+u+w+5*H) := by
  let T:=t+1
  let g:=1+u+w
  have pp : 1/2 ≤ Real.log p := by
    have z:=Real.log_le_log (by norm_num : (0:ℝ) < 2) (by exact_mod_cast hp : (2:ℝ) ≤ p)
    linarith [Real.log_two_gt_d9]
  have gg:(1:ℝ) ≤ (2:ℝ)^g:=one_le_pow₀ (by norm_num) (n:=g)
  have gap : 1 ≤ (2:ℝ)^g*|(V:ℝ)*Real.log p-M| := by
    by_cases far:1 ≤ |(V:ℝ)*Real.log p-M|
    · exact one_le_mul_of_one_le_of_one_le gg far
    have nz:V≠0:=by
      rintro rfl
      simp only [Int.cast_zero,zero_mul,zero_sub,abs_neg,←Int.cast_abs] at far
      exact far (by exact_mod_cast Int.one_le_abs mn)
    have err:=abs_abs_sub_abs_le_abs_sub ((V:ℝ)*Real.log p) (M:ℝ)
    rw [abs_mul,abs_of_nonneg (by linarith : 0 ≤ Real.log p),abs_int_nat,abs_int_nat] at err
    have tri:=le_abs_self ((V.natAbs:ℝ)*Real.log p-M.natAbs)
    have mr:(M.natAbs:ℝ) ≤ 8*(T:ℝ)^3:=by exact_mod_cast mh
    have one:(1:ℝ) ≤ T:=by exact_mod_cast Nat.succ_pos t
    have vb:V.natAbs ≤ 18*T^3:=by
      exact_mod_cast (show (V.natAbs:ℝ) ≤ 18*(T:ℝ)^3 by
        nlinarith only [err,tri,lt_of_not_ge far,mr,mul_le_mul_of_nonneg_left pp (Nat.cast_nonneg (α:=ℝ) V.natAbs),one_le_pow₀ one (n:=3)])
    have vlim:=vb.trans (mul2 (show 18 ≤ 2^5 by decide) (pow2 bound 3))
    have vlim':V.natAbs ≤ 2^(5+3*H):=by simpa only [Nat.mul_comm H 3] using vlim
    exact (mesh_measure (M:=M.natAbs) ok lo hi hp (Int.natAbs_pos.mpr nz) vlim').trans
      (mul_le_mul_of_nonneg_left err (by positivity))
  have r1:=mul_le_mul_of_nonneg_left gap (Nat.cast_nonneg (α:=ℝ) b)
  have r2:=mul_le_mul_of_nonneg_left res (show (0:ℝ) ≤ 2^g by positivity)
  have bl:b ≤ 24*T^5*2^g:=by exact_mod_cast
    (show (b:ℝ) ≤ 24*((t:ℝ)+1)^5*2^g by nlinarith only [r1,r2])
  have bpow:=bl.trans (mul2 (mul2 (show 24 ≤ 2^5 by decide) (pow2 bound 5)) (le_refl (2^g)))
  have lim:=lb.trans (mul2 (show 9 ≤ 2^4 by decide) (pow2 bpow 2))
  have q: t ≤ 4+(5+H*5+g)*2:=(Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp lim
  dsimp only [g] at q
  omega

/-- One pass of the absolute height bound for a supported dependent tie. -/
theorem height_step {p q a b H A P s m l f e c z u w:ℕ} {ε:ℝ}
    (hp:p.Prime) (hq:q.Prime) (pq:p < q) (ha:0 < a) (bb:3 ≤ b) (he:0 < ε) (qa:q ≤ a+1)
    (ep:(p:ℝ)^ε=((a:ℝ)+1)/a) (eq:(q:ℝ)^ε=((b:ℝ)+1)/b)
    (dep:∃ i j k l:ℤ, (i≠0 ∨ j≠0) ∧ (jump a)^i*(jump b)^j=(p:ℚ)^k*(q:ℚ)^l)
    (ok:Mesh (5+3*H) A P s m l f e c z u w) (lo:2^A ≤ p) (hi:p ≤ 2^P)
    (bound:Nat.log 2 (a+1)+1 ≤ 2^H) :
    Nat.log 2 (a+1) ≤ 4+2*(6+u+w+5*H) := by
  have hb:0 < b:=by omega
  obtain ⟨ba,_,up⟩:=necessary_power_window hp.pos pq ha hb he ep eq
  obtain ⟨i,j,k,l,nz,hi',hj,hk,hl,rel⟩:=short_relation hp hq pq.ne hb ba.le dep
  have det:=relation_nonzero_det hp hq pq.ne ha hb he ep eq nz rel
  have mn:2*(k*j-i*l)≠0:=mul_ne_zero (by decide) (sub_ne_zero.mpr (by simpa [mul_comm] using det.symm))
  exact mesh_height ok lo hi hp.two_le bound
    ((Nat.pow_log_le_self 2 (show a+1≠0 by omega)).trans (level_sizes hp bb ba qa up).1)
    mn (determinant_height hi' hj hk hl) (price_approximation hp hq pq hb ba qa ep eq rel hi' hj hk hl)

end CollisionMeasure
end

section
namespace CollisionMeasure
open HermiteGap ShortRelation Geometry
theorem interior_height {p q a b:ℕ} {ε:ℝ}
    (hp:p.Prime) (hq:q.Prime) (pq:p < q) (ha:0 < a) (b3:3 ≤ b) (qa:q ≤ a+1) (he:0 < ε)
    (ep:(p:ℝ)^ε=((a:ℝ)+1)/a) (eq:(q:ℝ)^ε=((b:ℝ)+1)/b)
    (dep:∃ i j k l:ℤ, (i≠0 ∨ j≠0) ∧ (jump a)^i*(jump b)^j=(p:ℚ)^k*(q:ℚ)^l) :
    Nat.log 2 (a+1) ≤ 15472732 := by
  have h0:=finite_height hp hq pq ha b3 he qa ep eq dep
  let t:=Nat.log 2 (a+1)
  change t < 2^120 at h0
  change t ≤ 15472732
  by_cases small:t < 2^16
  · omega
  have geo: p ≤ 2^96 ∨ p ≤ 1024*(t+1)^3:=(geometric_base hp hq pq ha b3 he qa ep eq dep).resolve_left small
  have preg {H P:ℕ} (hb:t+1 ≤ 2^H) (h1:96 ≤ P) (h2:10+H*3 ≤ P):p ≤ 2^P := by
    rcases geo with left|right
    · exact left.trans (Nat.pow_le_pow_right (by decide) h1)
    · exact right.trans ((mul2 (show 1024 ≤ 2^10 by decide) (pow2 hb 3)).trans (Nat.pow_le_pow_right (by decide) h2))
  have ht0:t+1 ≤ 2^512:=by omega
  have hp0:p ≤ 2^1546:=preg ht0 (by decide) (by decide)
  have lim0:t ≤ 119127956948 := by
    have step:=height_step (H:=512) hp hq pq ha b3 he qa ep eq dep (show Mesh (5+3*512) 1 1546 430 22 6303 3138 11 0 9 57713623040 1850352866 by decide +kernel) hp.two_le hp0 ht0
    change t ≤ 119127956948 at step
    omega
  have ht1:t+1 ≤ 2^37:=by omega
  have hp1:p ≤ 2^121:=preg ht1 (by decide) (by decide)
  have lim1:t ≤ 41334656 := by
    have step:=height_step (H:=37) hp hq pq ha b3 he qa ep eq dep (show Mesh (5+3*37) 1 121 57 14 515 248 7 0 6 19611648 1055487 by decide +kernel) hp.two_le hp1 ht1
    change t ≤ 41334656 at step
    omega
  have ht2:t+1 ≤ 2^26:=by omega
  have hp2:p ≤ 2^96:=preg ht2 (by decide) (by decide)
  have lim2:t ≤ 18062000 := by
    by_cases low0:p ≤ 2^8
    · have step:=height_step (H:=26) hp hq pq ha b3 he qa ep eq dep (show Mesh (5+3*26) 1 8 32 10 241 112 3 0 5 524288 36106 by decide +kernel) hp.two_le low0 ht2
      change t ≤ 1121064 at step
      omega
    by_cases low1:p ≤ 2^16
    · have step:=height_step (H:=26) hp hq pq ha b3 he qa ep eq dep (show Mesh (5+3*26) 8 16 32 11 241 112 4 3 5 917504 74251 by decide +kernel) (by omega : 2^8 ≤ p) low1 ht2
      change t ≤ 1983786 at step
      omega
    by_cases low2:p ≤ 2^32
    · have step:=height_step (H:=26) hp hq pq ha b3 he qa ep eq dep (show Mesh (5+3*26) 16 32 33 12 251 117 5 4 6 2027520 156716 by decide +kernel) (by omega : 2^16 ≤ p) low2 ht2
      change t ≤ 4368748 at step
      omega
    by_cases low3:p ≤ 2^64
    · have step:=height_step (H:=26) hp hq pq ha b3 he qa ep eq dep (show Mesh (5+3*26) 32 64 33 13 251 117 6 5 6 4055040 321613 by decide +kernel) (by omega : 2^32 ≤ p) low3 ht2
      change t ≤ 8753582 at step
      omega
    have step:=height_step (H:=26) hp hq pq ha b3 he qa ep eq dep (show Mesh (5+3*26) 64 96 34 14 261 122 7 6 6 8355840 675022 by decide +kernel) (by omega : 2^64 ≤ p) hp2 ht2
    change t ≤ 18062000 at step
    omega
  have ht3:t+1 ≤ 2^25:=by omega
  have hp3:p ≤ 2^96:=preg ht3 (by decide) (by decide)
  have lim3:t ≤ 15964454 := by
    by_cases low0:p ≤ 2^8
    · have step:=height_step (H:=25) hp hq pq ha b3 he qa ep eq dep (show Mesh (5+3*25) 1 8 30 10 221 102 3 0 5 491520 34042 by decide +kernel) hp.two_le low0 ht3
      change t ≤ 1051390 at step
      omega
    by_cases low1:p ≤ 2^16
    · have step:=height_step (H:=25) hp hq pq ha b3 he qa ep eq dep (show Mesh (5+3*25) 8 16 31 11 231 107 4 3 5 888832 72187 by decide +kernel) (by omega : 2^8 ≤ p) low1 ht3
      change t ≤ 1922304 at step
      omega
    by_cases low2:p ≤ 2^32
    · have step:=height_step (H:=25) hp hq pq ha b3 he qa ep eq dep (show Mesh (5+3*25) 16 32 31 12 231 107 5 4 5 1777664 148460 by decide +kernel) (by omega : 2^16 ≤ p) low2 ht3
      change t ≤ 3852514 at step
      omega
    by_cases low3:p ≤ 2^64
    · have step:=height_step (H:=25) hp hq pq ha b3 he qa ep eq dep (show Mesh (5+3*25) 32 64 32 13 241 112 6 5 5 3670016 313357 by decide +kernel) (by omega : 2^32 ≤ p) low3 ht3
      change t ≤ 7967012 at step
      omega
    have step:=height_step (H:=25) hp hq pq ha b3 he qa ep eq dep (show Mesh (5+3*25) 64 96 32 14 241 112 7 6 5 7340032 642062 by decide +kernel) (by omega : 2^64 ≤ p) hp3 ht3
    change t ≤ 15964454 at step
    omega
  have ht4:t+1 ≤ 2^24:=by omega
  have hp4:p ≤ 2^96:=preg ht4 (by decide) (by decide)
  have lim4:t ≤ 15472732 := by
    by_cases low0:p ≤ 2^8
    · have step:=height_step (H:=24) hp hq pq ha b3 he qa ep eq dep (show Mesh (5+3*24) 1 8 28 10 201 93 3 0 5 458752 31978 by decide +kernel) hp.two_le low0 ht4
      change t ≤ 981716 at step
      omega
    by_cases low1:p ≤ 2^16
    · have step:=height_step (H:=24) hp hq pq ha b3 he qa ep eq dep (show Mesh (5+3*24) 8 16 29 11 211 97 4 3 5 831488 68059 by decide +kernel) (by omega : 2^8 ≤ p) low1 ht4
      change t ≤ 1799350 at step
      omega
    by_cases low2:p ≤ 2^32
    · have step:=height_step (H:=24) hp hq pq ha b3 he qa ep eq dep (show Mesh (5+3*24) 16 32 30 12 221 102 5 4 5 1720320 144332 by decide +kernel) (by omega : 2^16 ≤ p) low2 ht4
      change t ≤ 3729560 at step
      omega
    by_cases low3:p ≤ 2^64
    · have step:=height_step (H:=24) hp hq pq ha b3 he qa ep eq dep (show Mesh (5+3*24) 32 64 30 13 221 102 6 5 5 3440640 296845 by decide +kernel) (by omega : 2^32 ≤ p) low3 ht4
      change t ≤ 7475226 at step
      omega
    have step:=height_step (H:=24) hp hq pq ha b3 he qa ep eq dep (show Mesh (5+3*24) 64 96 31 14 231 107 7 6 5 7110656 625582 by decide +kernel) (by omega : 2^64 ≤ p) hp4 ht4
    change t ≤ 15472732 at step
    omega
  exact lim4
end CollisionMeasure
end
section
namespace CollisionSupport
open ThresholdSupport ShortRelation Geometry

private theorem divides_of_power {x y I J : ℕ} (xp:0 < x) (yp:0 < y) (jp:0 < J) (ji:J ≤ I)
    (e:x^I=y^J) : x∣y := by
  apply (Nat.factorization_le_iff_dvd xp.ne' yp.ne').mp
  intro r
  have h:=congrArg (fun z:ℕ => z.factorization r) e
  simp only [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul] at h
  exact Nat.le_of_mul_le_mul_left ((Nat.mul_le_mul_right (x.factorization r) ji).trans h.le) jp

/-- In one whole row the two stripped endpoints divide their matched differences. -/
theorem strip_gap {p q b d:ℕ} {ε:ℝ} (hp:p.Prime) (hq:q.Prime) (pq:p < q)
    (bb:2 ≤ b) (dd:0 < d) (he:0 < ε)
    (ep:(p:ℝ)^ε=(((b+d:ℕ):ℝ)+1)/(b+d:ℕ)) (eq:(q:ℝ)^ε=((b:ℝ)+1)/b)
    (dep:∃ i j k l:ℤ, (i≠0 ∨ j≠0) ∧ (ShortRelation.jump (b+d))^i*(ShortRelation.jump b)^j=(p:ℚ)^k*(q:ℚ)^l) :
    ∃ n, (n=b ∨ n=b+d) ∧
      ((strip p q n*strip p q (n+1) ∣ d) ∨
       (strip p q n∣d-1 ∧ strip p q (n+1)∣d+1) ∨
       (strip p q n∣d+1 ∧ strip p q (n+1)∣d-1)) := by
  obtain ⟨i,j,k,l,nz,rel⟩:=dep
  have hb:0 < b:=by omega
  have ha:0 < b+d:=by omega
  have bal:=balance_of_relation hp hq ha hb (show (ThresholdSupport.jump (b+d))^i*(ThresholdSupport.jump b)^j=(p:ℚ)^k*(q:ℚ)^l from rel)
  have pairs:=paired_powers ha hb bal
  dsimp only at pairs
  by_cases ii:i=0
  · have jj:=Int.natAbs_pos.mpr (nz.resolve_left (not_not.mpr ii))
    simp only [ii,Int.natAbs_zero,pow_zero] at pairs
    have single {x:ℕ} (h:1=x^j.natAbs):x=1:=Nat.pow_left_injective jj.ne' (by simpa using h.symm : x^j.natAbs=1^j.natAbs)
    refine ⟨b,Or.inl rfl,Or.inl ?_⟩
    rcases pairs with ⟨g,h⟩|⟨h,g⟩ <;> simp only [single h,single g,one_mul,one_dvd]
  by_cases jj:j=0
  · have ip:=Int.natAbs_pos.mpr ii
    simp only [jj,Int.natAbs_zero,pow_zero] at pairs
    have single {x:ℕ} (h:x^i.natAbs=1):x=1:=Nat.pow_left_injective ip.ne' (by simpa using h : x^i.natAbs=1^i.natAbs)
    refine ⟨b+d,Or.inr rfl,Or.inl ?_⟩
    rcases pairs with ⟨g,h⟩|⟨g,h⟩ <;> simp only [single h,single g,one_mul,one_dvd]
  have sub {x y r:ℕ} (u:r∣x) (v:r∣y) := Nat.dvd_sub u v
  have top {x y:ℕ} (hx:0 < x) (hy:0 < y) (e:(strip p q x)^i.natAbs=(strip p q y)^j.natAbs)
      (ji:j.natAbs ≤ i.natAbs) : strip p q x∣x-y :=
    sub (strip_dvd ..) ((divides_of_power (strip_pos hx) (strip_pos hy) (Int.natAbs_pos.mpr jj) ji e).trans (strip_dvd ..))
  have bot {x y:ℕ} (hx:0 < x) (hy:0 < y) (e:(strip p q x)^i.natAbs=(strip p q y)^j.natAbs)
      (ij:i.natAbs ≤ j.natAbs) : strip p q y∣x-y :=
    sub ((divides_of_power (strip_pos hy) (strip_pos hx) (Int.natAbs_pos.mpr ii) ij e.symm).trans (strip_dvd ..)) (strip_dvd ..)
  have cop (n:ℕ) : (strip p q n).Coprime (strip p q (n+1)) :=
    (show n.Coprime (n+1) by simp).of_dvd (strip_dvd ..) (strip_dvd ..)
  have e0:b+d-b=d:=by omega
  have e1:b+d+1-(b+1)=d:=by omega
  have em:b+d-(b+1)=d-1:=by omega
  have eplus:b+d+1-b=d+1:=by omega
  rcases pairs with ⟨e,f⟩|⟨e,f⟩
  · rcases le_total j.natAbs i.natAbs with h|h
    · exact ⟨b+d,Or.inr rfl,Or.inl ((cop _).mul_dvd_of_dvd_of_dvd (by simpa only [e0] using top ha hb f h) (by simpa only [e1] using top (by omega) (by omega) e h))⟩
    · exact ⟨b,Or.inl rfl,Or.inl ((cop _).mul_dvd_of_dvd_of_dvd (e0 ▸ bot ha hb f h) (e1 ▸ bot (by omega) (by omega) e h))⟩
  · rcases le_total j.natAbs i.natAbs with h|h
    · exact ⟨b+d,Or.inr rfl,Or.inr (Or.inl ⟨em ▸ top ha (by omega) f h,eplus ▸ top (by omega) hb e h⟩)⟩
    · exact ⟨b,Or.inl rfl,Or.inr (Or.inr ⟨eplus ▸ bot (by omega) hb e h,em ▸ bot ha (by omega) f h⟩)⟩

end CollisionSupport
end

section
namespace CollisionMeasure
open HermiteGap Geometry ShortRelation

private theorem abs_int_nat_lin (z:ℤ):|(z:ℝ)|=(z.natAbs:ℝ):=by
  change |(z:ℝ)|=Nat.cast z.natAbs
  rw [←Int.cast_natCast (R:=ℝ),Int.natCast_natAbs,Int.cast_abs]

theorem linear_mesh_height {H A P s m l f e a c u w p b t:ℕ} {V M:ℤ}
    (ok:Mesh (5+3*H) A P s m l f e a c u w) (lo:2^A ≤ p) (hi:p ≤ 2^P)
    (hp:2 ≤ p) (bound:t+1 ≤ 2^H) (lb:2^t ≤ 3*b*(t+1+2)) (mn:M≠0)
    (mh:M.natAbs ≤ 8*(t+1)^3)
    (res:(b:ℝ)*|(V:ℝ)*Real.log p-M| ≤ 24*((t:ℝ)+1)^5) :
    t ≤ 10+u+w+6*H := by
  let T:=t+1
  let g:=1+u+w
  have pp : 1/2 ≤ Real.log p := by
    have z:=Real.log_le_log (by norm_num : (0:ℝ) < 2) (by exact_mod_cast hp : (2:ℝ) ≤ p)
    linarith [Real.log_two_gt_d9]
  have gg:(1:ℝ) ≤ (2:ℝ)^g:=one_le_pow₀ (by norm_num) (n:=g)
  have gap : 1 ≤ (2:ℝ)^g*|(V:ℝ)*Real.log p-M| := by
    by_cases far:1 ≤ |(V:ℝ)*Real.log p-M|
    · exact one_le_mul_of_one_le_of_one_le gg far
    have nz:V≠0:=by
      rintro rfl
      simp only [Int.cast_zero,zero_mul,zero_sub,abs_neg,←Int.cast_abs] at far
      exact far (by exact_mod_cast Int.one_le_abs mn)
    have err:=abs_abs_sub_abs_le_abs_sub ((V:ℝ)*Real.log p) (M:ℝ)
    rw [abs_mul,abs_of_nonneg (by linarith : 0 ≤ Real.log p),abs_int_nat_lin,abs_int_nat_lin] at err
    have tri:=le_abs_self ((V.natAbs:ℝ)*Real.log p-M.natAbs)
    have mr:(M.natAbs:ℝ) ≤ 8*(T:ℝ)^3:=by exact_mod_cast mh
    have one:(1:ℝ) ≤ T:=by exact_mod_cast Nat.succ_pos t
    have vb:V.natAbs ≤ 18*T^3:=by
      exact_mod_cast (show (V.natAbs:ℝ) ≤ 18*(T:ℝ)^3 by
        nlinarith only [err,tri,lt_of_not_ge far,mr,mul_le_mul_of_nonneg_left pp (Nat.cast_nonneg (α:=ℝ) V.natAbs),one_le_pow₀ one (n:=3)])
    have vlim:=vb.trans (mul2 (show 18 ≤ 2^5 by decide) (pow2 bound 3))
    have vlim':V.natAbs ≤ 2^(5+3*H):=by simpa only [Nat.mul_comm H 3] using vlim
    exact (mesh_measure (M:=M.natAbs) ok lo hi hp (Int.natAbs_pos.mpr nz) vlim').trans
      (mul_le_mul_of_nonneg_left err (by positivity))
  have r1:=mul_le_mul_of_nonneg_left gap (Nat.cast_nonneg (α:=ℝ) b)
  have r2:=mul_le_mul_of_nonneg_left res (show (0:ℝ) ≤ 2^g by positivity)
  have bl:b ≤ 24*T^5*2^g:=by exact_mod_cast
    (show (b:ℝ) ≤ 24*((t:ℝ)+1)^5*2^g by nlinarith only [r1,r2])
  have bpow:=bl.trans (mul2 (mul2 (show 24 ≤ 2^5 by decide) (pow2 bound 5)) (le_refl (2^g)))
  have ex:t+1+2 ≤ 2^(H+2):=by
    rw [pow_add];have z:0 < 2^H:=Nat.two_pow_pos H;omega
  have lim:=lb.trans (mul2 (mul2 (show 3 ≤ 2^2 by decide) bpow) ex)
  have q:t ≤ 2+(5+H*5+g)+(H+2):=(Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp lim
  dsimp only [g] at q
  omega

/-- One pass of the absolute height bound for a supported dependent tie. -/
theorem linear_step {p q a b H A P s m l f e c z u w:ℕ} {ε:ℝ}
    (hp:p.Prime) (hq:q.Prime) (pq:p < q) (ha:0 < a) (bb:3 ≤ b) (he:0 < ε) (qa:q ≤ a+1)
    (ep:(p:ℝ)^ε=((a:ℝ)+1)/a) (eq:(q:ℝ)^ε=((b:ℝ)+1)/b)
    (dep:∃ i j k l:ℤ, (i≠0 ∨ j≠0) ∧ (jump a)^i*(jump b)^j=(p:ℚ)^k*(q:ℚ)^l)
    (ok:Mesh (5+3*H) A P s m l f e c z u w) (lo:2^A ≤ p) (hi:p ≤ 2^P)
    (bound:Nat.log 2 (a+1)+1 ≤ 2^H) :
    Nat.log 2 (a+1) ≤ 10+u+w+6*H := by
  have hb:0 < b:=by omega
  obtain ⟨ba,_,up⟩:=necessary_power_window hp.pos pq ha hb he ep eq
  obtain ⟨i,j,k,l,nz,hi',hj,hk,hl,rel⟩:=short_relation hp hq pq.ne hb ba.le dep
  have det:=relation_nonzero_det hp hq pq.ne ha hb he ep eq nz rel
  have mn:2*(k*j-i*l)≠0:=mul_ne_zero (by decide) (sub_ne_zero.mpr (by simpa [mul_comm] using det.symm))
  exact linear_mesh_height ok lo hi hp.two_le bound
    ((Nat.pow_log_le_self 2 (show a+1≠0 by omega)).trans (level_sizes hp bb ba qa up).2)
    mn (determinant_height hi' hj hk hl) (price_approximation hp hq pq hb ba qa ep eq rel hi' hj hk hl)

end CollisionMeasure
end

section
namespace CollisionMeasure
open HermiteGap ShortRelation Geometry
theorem narrow_height {p q a b:ℕ} {ε:ℝ}
    (hp:p.Prime) (hq:q.Prime) (pq:p < q) (ha:0 < a) (b3:3 ≤ b) (qa:q ≤ a+1) (he:0 < ε)
    (ep:(p:ℝ)^ε=((a:ℝ)+1)/a) (eq:(q:ℝ)^ε=((b:ℝ)+1)/b)
    (dep:∃ i j k l:ℤ, (i≠0 ∨ j≠0) ∧ (jump a)^i*(jump b)^j=(p:ℚ)^k*(q:ℚ)^l) :
    Nat.log 2 (a+1) ≤ 7244674 := by
  let t:=Nat.log 2 (a+1)
  have first:=interior_height hp hq pq ha b3 qa he ep eq dep
  change t ≤ 15472732 at first
  change t ≤ 7244674
  by_cases small:t < 2^16
  · omega
  have geo: p ≤ 2^96 ∨ p ≤ 1024*(t+1)^3:=(geometric_base hp hq pq ha b3 he qa ep eq dep).resolve_left small
  have preg {H P:ℕ} (hb:t+1 ≤ 2^H) (h1:96 ≤ P) (h2:10+H*3 ≤ P):p ≤ 2^P := by
    rcases geo with left|right
    · exact left.trans (Nat.pow_le_pow_right (by decide) h1)
    · exact right.trans ((mul2 (show 1024 ≤ 2^10 by decide) (pow2 hb 3)).trans (Nat.pow_le_pow_right (by decide) h2))
  have cut0:t+1 ≤ 2^24:=by omega
  have p0:p ≤ 2^96:=preg cut0 (by decide) (by decide)
  have lim0:t ≤ 7736392:=by
    by_cases part0:p ≤ 2^8
    · have z:=linear_step (H:=24) hp hq pq ha b3 he qa ep eq dep (show Mesh (5+3*24) 1 8 28 10 201 93 3 0 5 458752 31978 by decide +kernel) hp.two_le part0 cut0
      change t ≤ 490884 at z
      omega
    by_cases part1:p ≤ 2^16
    · have z:=linear_step (H:=24) hp hq pq ha b3 he qa ep eq dep (show Mesh (5+3*24) 8 16 29 11 211 97 4 3 5 831488 68059 by decide +kernel) (by omega : 2^8 ≤ p) part1 cut0
      change t ≤ 899701 at z
      omega
    by_cases part2:p ≤ 2^32
    · have z:=linear_step (H:=24) hp hq pq ha b3 he qa ep eq dep (show Mesh (5+3*24) 16 32 30 12 221 102 5 4 5 1720320 144332 by decide +kernel) (by omega : 2^16 ≤ p) part2 cut0
      change t ≤ 1864806 at z
      omega
    by_cases part3:p ≤ 2^45
    · have z:=linear_step (H:=24) hp hq pq ha b3 he qa ep eq dep (show Mesh (5+3*24) 32 45 30 13 221 102 6 5 5 3440640 296275 by decide +kernel) (by omega : 2^32 ≤ p) part3 cut0
      change t ≤ 3737069 at z
      omega
    by_cases part4:p ≤ 2^64
    · have z:=linear_step (H:=24) hp hq pq ha b3 he qa ep eq dep (show Mesh (5+3*24) 45 64 30 13 221 102 6 5 5 3440640 296845 by decide +kernel) (by omega : 2^45 ≤ p) part4 cut0
      change t ≤ 3737639 at z
      omega
    by_cases part5:p ≤ 2^90
    · have z:=linear_step (H:=24) hp hq pq ha b3 he qa ep eq dep (show Mesh (5+3*24) 64 90 30 13 221 102 6 6 5 3194880 297625 by decide +kernel) (by omega : 2^64 ≤ p) part5 cut0
      change t ≤ 3492659 at z
      omega
    have z:=linear_step (H:=24) hp hq pq ha b3 he qa ep eq dep (show Mesh (5+3*24) 90 96 31 14 231 107 7 6 5 7110656 625582 by decide +kernel) (by omega : 2^90 ≤ p) p0 cut0
    change t ≤ 7736392 at z
    omega
  have cut1:t+1 ≤ 2^23:=by omega
  have p1:p ≤ 2^96:=preg cut1 (by decide) (by decide)
  have lim1:t ≤ 7244674:=by
    by_cases part0:p ≤ 2^8
    · have z:=linear_step (H:=23) hp hq pq ha b3 he qa ep eq dep (show Mesh (5+3*23) 1 8 27 10 192 88 3 0 5 442368 30946 by decide +kernel) hp.two_le part0 cut1
      change t ≤ 473462 at z
      omega
    by_cases part1:p ≤ 2^16
    · have z:=linear_step (H:=23) hp hq pq ha b3 he qa ep eq dep (show Mesh (5+3*23) 8 16 28 11 201 93 4 3 5 802816 65995 by decide +kernel) (by omega : 2^8 ≤ p) part1 cut1
      change t ≤ 868959 at z
      omega
    by_cases part2:p ≤ 2^32
    · have z:=linear_step (H:=23) hp hq pq ha b3 he qa ep eq dep (show Mesh (5+3*23) 16 32 28 12 201 93 5 4 5 1605632 136076 by decide +kernel) (by omega : 2^16 ≤ p) part2 cut1
      change t ≤ 1741856 at z
      omega
    by_cases part3:p ≤ 2^45
    · have z:=linear_step (H:=23) hp hq pq ha b3 he qa ep eq dep (show Mesh (5+3*23) 32 45 28 13 201 93 6 5 5 3211264 279801 by decide +kernel) (by omega : 2^32 ≤ p) part3 cut1
      change t ≤ 3491213 at z
      omega
    by_cases part4:p ≤ 2^64
    · have z:=linear_step (H:=23) hp hq pq ha b3 he qa ep eq dep (show Mesh (5+3*23) 45 64 28 13 201 93 6 5 5 3211264 280333 by decide +kernel) (by omega : 2^45 ≤ p) part4 cut1
      change t ≤ 3491745 at z
      omega
    by_cases part5:p ≤ 2^90
    · have z:=linear_step (H:=23) hp hq pq ha b3 he qa ep eq dep (show Mesh (5+3*23) 64 90 28 13 201 93 6 6 5 2981888 281061 by decide +kernel) (by omega : 2^64 ≤ p) part5 cut1
      change t ≤ 3263097 at z
      omega
    have z:=linear_step (H:=23) hp hq pq ha b3 he qa ep eq dep (show Mesh (5+3*23) 90 96 29 14 211 97 7 6 5 6651904 592622 by decide +kernel) (by omega : 2^90 ≤ p) p1 cut1
    change t ≤ 7244674 at z
    omega
  exact lim1
end CollisionMeasure
end

section
namespace InteriorRoots
open CollisionMeasure ShortRelation Geometry

private def RayBound (a b C : ℕ) : Prop := ∃K L:ℕ,
  0 < K ∧ 0 < L ∧ K ≤ C ∧ L ≤ C ∧
  ∀s ≤ 1,∀t ≤ 1,C < Nat.gcd (a+s) (b+t) → K*(b+t)=L*(a+s)

theorem from_offsets {a b K L C:ℕ} (kp:0 < K) (lp:0 < L) (kc:K ≤ C) (lc:L ≤ C)
    (off:∀s ≤ 1,∀t ≤ 1, |((K*(b+t):ℕ):ℝ)-(L*(a+s):ℕ)| ≤ C):RayBound a b C:=by
  refine ⟨K,L,kp,lp,kc,lc,?_⟩
  intro s hs t ht large
  exact common_multiple_equal large (dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) K)
    (dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) L) (off s hs t ht)

theorem bounded_rays {p q a b:ℕ} {ε:ℝ}
    (hp:p.Prime) (hq:q.Prime) (pq:p < q) (ha:0 < a) (bb:3 ≤ b) (he:0 < ε) (qa:q ≤ a+1)
    (ep:(p:ℝ)^ε=((a:ℝ)+1)/a) (eq:(q:ℝ)^ε=((b:ℝ)+1)/b)
    (dep:∃i j k l:ℤ,(i≠0 ∨ j≠0) ∧ (jump a)^i*(jump b)^j=(p:ℚ)^k*(q:ℚ)^l):
    RayBound a b (16*(Nat.log 2 (a+1)+1)^2):=by
  let t:=Nat.log 2 (a+1)
  let T:=t+1
  let C:=16*T^2
  have tp:0 < T:=Nat.succ_pos _
  have hb:0 < b:=by omega
  obtain ⟨ba,_,up⟩:=necessary_power_window hp.pos pq ha hb he ep eq
  obtain ⟨_,ab⟩:=level_sizes hp bb ba qa up
  change a+1 ≤ 3*b*(T+2) at ab
  have tp2:2 ≤ T:=by
    have lm:1 ≤ Nat.log 2 (a+1):=Nat.le_log_of_pow_le (by decide) (by omega)
    dsimp [T,t];omega
  by_cases wide:8*T ≤ b
  · obtain ⟨i,j,k,l,nz,hi,hj,hk,hl,rel⟩:=short_relation hp hq pq.ne hb ba.le dep
    have nzb:=nonzero_base hp hq pq.ne ha hb he ep eq nz rel
    have cost:=relation_log_bound hp hq ba.le hb rel
    have cost' : (b:ℝ)*|(k:ℝ)*Real.log p+(l:ℝ)*Real.log q| ≤ 2*T:=by
      have ir : (i.natAbs:ℝ) ≤ t:=by exact_mod_cast hi
      have jr : (j.natAbs:ℝ) ≤ t:=by exact_mod_cast hj
      dsimp only [T];push_cast;linarith
    obtain ⟨kp,lp,absCost⟩:=abs_price hp hq nzb tp wide cost'
    have relax:2*t^2 ≤ 2*T^2:=Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (Nat.le_succ t) 2)
    have kc:=hk.trans relax
    have lc:=hl.trans relax
    let S:=Real.log q/Real.log p
    have pr:1/2 ≤ Real.log p:=by
      have z:=Real.log_le_log (by norm_num : (0:ℝ) < 2) (by exact_mod_cast hp.two_le : (2:ℝ) ≤ p)
      linarith [Real.log_two_gt_d9]
    have qr:Real.log q ≤ (T:ℝ):=by
      have bq:q ≤ 2^T:=qa.trans (Nat.lt_pow_succ_log_self (by decide) (a+1)).le
      have g:=Real.log_le_log (by exact_mod_cast hq.pos : 0 < (q:ℝ)) (by exact_mod_cast bq : (q:ℝ) ≤ (2:ℝ)^T)
      rw [Real.log_pow] at g
      nlinarith only [g,mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (Nat.cast_nonneg (α:=ℝ) T),Nat.cast_nonneg (α:=ℝ) T]
    have slope:S*Real.log p=Real.log q:=div_mul_cancel₀ _ (by linarith)
    have logs:=OddRay.log_ratio_of_ties (by exact_mod_cast hp.one_lt) (by exact_mod_cast hq.pos)
      (by exact_mod_cast ha) (by exact_mod_cast hb) ep eq
    obtain ⟨cen,err⟩:=centered_error (by exact_mod_cast hb) (by exact_mod_cast ba) logs
    apply from_offsets kp lp (by change _ ≤ 16*T^2;omega) (by change _ ≤ 16*T^2;omega)
    intro s hs u hu
    change _ ≤ ((16*T^2:ℕ):ℝ)
    push_cast
    simpa only [Nat.cast_mul,Nat.cast_add] using offset_bound hb tp pr qr slope hs hu (by omega) kc lc absCost cen err
  · let K:=a/b
    have kp:0 < K:=Nat.div_pos ba.le hb
    have kb:K*b ≤ a:=Nat.div_mul_le_self _ _
    have kcap:K ≤ 3*(T+2):=Nat.le_of_mul_le_mul_right (by nlinarith only [kb,ab] : K*b ≤ 3*(T+2)*b) hb
    have rest:=Nat.mod_add_div a b
    change a%b+b*K=a at rest
    have small:=Nat.mod_lt a hb
    have lim: b+K+1 ≤ 16*T^2:=by nlinarith only [kcap,show b ≤ 8*T by omega,tp2,Nat.mul_le_mul tp2 tp2,Nat.mul_le_mul_left T tp2]
    apply from_offsets kp (by decide : 0 < 1) (by change _ ≤ 16*T^2;omega) (by change _ ≤ 16*T^2;omega)
    intro s hs u hu
    change _ ≤ ((16*T^2:ℕ):ℝ)
    have low:a+s ≤ K*(b+u)+16*T^2:=by nlinarith only [lim,rest,small,hs,Nat.zero_le (K*u)]
    have high:K*(b+u) ≤ a+s+16*T^2:=by nlinarith only [kb,lim,Nat.mul_le_mul_left K hu,Nat.zero_le s]
    rw [one_mul,abs_sub_le_iff]
    constructor
    · apply sub_le_iff_le_add.mpr
      exact_mod_cast (show K*(b+u) ≤ 16*T^2+(a+s) by omega)
    · apply sub_le_iff_le_add.mpr
      exact_mod_cast (show a+s ≤ 16*T^2+K*(b+u) by omega)
end InteriorRoots
end

section
namespace InteriorRoots
open CollisionMeasure ShortRelation Geometry

private def weight (r n:ℕ):ℕ:=(n*(n+1)).factorization r

theorem weight_eq {r n:ℕ} (hr:r.Prime) (hn:0 < n):
    (∃s ≤ 1,(n+s).factorization r=weight r n) ∧ (ThresholdSupport.delta r n).natAbs=weight r n:=by
  unfold weight ThresholdSupport.delta
  rw [Nat.factorization_mul hn.ne' (Nat.succ_ne_zero n),Finsupp.add_apply]
  by_cases d:r∣n
  · have up:¬r∣n+1:=fun x=>hr.not_dvd_one ((Nat.dvd_add_iff_right d).mpr x)
    rw [Nat.factorization_eq_zero_of_not_dvd up]
    exact ⟨⟨0,by decide,by simp⟩,by simp⟩
  · rw [Nat.factorization_eq_zero_of_not_dvd d]
    exact ⟨⟨1,by decide,by simp⟩,by simp⟩

theorem gcd_or_difference {a b C r:ℕ} (ha:0 < a) (hb:0 < b) (hr:r.Prime)
    (rb:RayBound a b C):
    let x:=weight r a
    let y:=weight r b
    r^(min x y) ≤ C ∨ r^(max x y-min x y) ≤ C := by
  intro x y
  obtain ⟨K,L,kp,lp,kc,lc,rays⟩:=rb
  obtain ⟨s,hs,ws⟩:=(weight_eq hr ha).1
  obtain ⟨t,ht,wt⟩:=(weight_eq hr hb).1
  change (a+s).factorization r=x at ws
  change (b+t).factorization r=y at wt
  by_cases small:r^(min x y) ≤ C
  · exact Or.inl small
  right
  have dx:r^(min x y)∣a+s:=(pow_dvd_pow r (min_le_left x y)).trans (ws ▸ Nat.ordProj_dvd (a+s) r)
  have dy:r^(min x y)∣b+t:=(pow_dvd_pow r (min_le_right x y)).trans (wt ▸ Nat.ordProj_dvd (b+t) r)
  have gd:=Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (by omega : 0 < a+s)) (Nat.dvd_gcd dx dy)
  have eq:=congrArg (fun n:ℕ=>n.factorization r) (rays s hs t ht (by omega))
  simp only [Nat.factorization_mul kp.ne' (by omega : b+t≠0),Nat.factorization_mul lp.ne' (by omega : a+s≠0),Finsupp.add_apply,ws,wt] at eq
  rcases le_total x y with le|le
  · rw [max_eq_right le,min_eq_left le]
    exact (Nat.pow_le_pow_right hr.pos (by omega : y-x ≤ L.factorization r)).trans ((Nat.le_of_dvd lp (Nat.ordProj_dvd L r)).trans lc)
  · rw [max_eq_left le,min_eq_right le]
    exact (Nat.pow_le_pow_right hr.pos (by omega : x-y ≤ K.factorization r)).trans ((Nat.le_of_dvd kp (Nat.ordProj_dvd K r)).trans kc)

theorem weighted_balance {p q a b r:ℕ} {i j k l:ℤ} (hp:p.Prime) (hq:q.Prime)
    (ha:0 < a) (hb:0 < b) (hr:r.Prime) (rp:r≠p) (rq:r≠q)
    (rel:(jump a)^i*(jump b)^j=(p:ℚ)^k*(q:ℚ)^l):
    i.natAbs*weight r a=j.natAbs*weight r b:=by
  have z:=ThresholdSupport.balance_of_relation hp hq ha hb (show
    (ThresholdSupport.jump a)^i*(ThresholdSupport.jump b)^j=(p:ℚ)^k*(q:ℚ)^l from rel) r hr rp rq
  have w:=congrArg Int.natAbs (show i*ThresholdSupport.delta r a=-(j*ThresholdSupport.delta r b) by omega)
  simpa only [Int.natAbs_mul,Int.natAbs_neg,(weight_eq hr ha).2,(weight_eq hr hb).2] using w

theorem outside_bound_of_unequal {p q a b C r:ℕ} {i j k l:ℤ} (hp:p.Prime) (hq:q.Prime)
    (ha:0 < a) (hb:0 < b) (hr:r.Prime) (rp:r≠p) (rq:r≠q)
    (ip:0 < i.natAbs) (jp:0 < j.natAbs) (ij:i.natAbs≠j.natAbs)
    (rel:(jump a)^i*(jump b)^j=(p:ℚ)^k*(q:ℚ)^l) (rb:RayBound a b C)
    (inc:r∣a*(a+1) ∨ r∣b*(b+1)): r ≤ C := by
  let x:=weight r a
  let y:=weight r b
  have bal:=weighted_balance hp hq ha hb hr rp rq rel
  change i.natAbs*x=j.natAbs*y at bal
  have pos (n:ℕ) (hn:0 < n) (hd:r∣n*(n+1)):0 < weight r n:=
    hr.factorization_pos_of_dvd (Nat.mul_ne_zero hn.ne' (Nat.succ_ne_zero n)) hd
  have one:0 < x ∨ 0 < y:=inc.imp (pos a ha) (pos b hb)
  have xp:0 < x:=by
    by_contra! z
    have v:x=0:=by omega
    have yy:0 < y:=one.resolve_left (by omega)
    rw [v,mul_zero] at bal
    exact (Nat.mul_pos jp yy).ne' bal.symm
  have yp:0 < y:=by
    by_contra! z
    have v:y=0:=by omega
    rw [v,mul_zero] at bal
    exact (Nat.mul_pos ip xp).ne' bal
  have xy:x≠y:=by intro e;rw [←e] at bal;exact ij (Nat.eq_of_mul_eq_mul_right xp bal)
  rcases gcd_or_difference ha hb hr rb with h|h
  · exact (Nat.le_self_pow (by change min x y≠0;omega) r).trans h
  · exact (Nat.le_self_pow (by change max x y-min x y≠0;omega) r).trans h
end InteriorRoots
end

section
namespace InteriorRoots
open ThresholdSupport
theorem strip_mul' (p q x y:ℕ):strip p q (x*y)=strip p q x*strip p q y:=by simp [strip,Nat.ordCompl_mul]

theorem root_nonresonant {p q A B x m n C:ℕ} (ap:0 < A) (am:strip p q A=x^m) (bn:strip p q B=x^n)
    (small:Nat.gcd A B ≤ C):x^(min m n) ≤ C:=by
  have d1:=((pow_dvd_pow x (min_le_left m n)).trans (am ▸ strip_dvd p q A))
  have d2:=((pow_dvd_pow x (min_le_right m n)).trans (bn ▸ strip_dvd p q B))
  exact (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left B (by omega)) (Nat.dvd_gcd d1 d2)).trans small

theorem root_resonant {p q A B x m n K L C:ℕ} (xp:0 < x) (kp:0 < K) (lp:0 < L) (kc:K ≤ C) (lc:L ≤ C)
    (am:strip p q A=x^m) (bn:strip p q B=x^n) (res:K*B=L*A):
    x^(max m n-min m n) ≤ C:=by
  have eq:=congrArg (strip p q) res
  simp only [strip_mul',am,bn] at eq
  have kpos:=strip_pos (p:=p) (q:=q) kp
  have lpos:=strip_pos (p:=p) (q:=q) lp
  have ksmall:strip p q K ≤ C:=(Nat.le_of_dvd kp (strip_dvd p q K)).trans kc
  have lsmall:strip p q L ≤ C:=(Nat.le_of_dvd lp (strip_dvd p q L)).trans lc
  rcases le_total m n with le|le
  · rw [max_eq_right le,min_eq_left le]
    have split:x^n=x^(n-m)*x^m:=by rw [←pow_add,Nat.sub_add_cancel le]
    rw [split,←Nat.mul_assoc] at eq
    have e:=Nat.eq_of_mul_eq_mul_right (Nat.pow_pos xp) eq
    exact (show x^(n-m) ≤ strip p q L by rw [←e];simpa using Nat.mul_le_mul_right (x^(n-m)) kpos).trans lsmall
  · rw [max_eq_left le,min_eq_right le]
    have split:x^m=x^(m-n)*x^n:=by rw [←pow_add,Nat.sub_add_cancel le]
    rw [split,←Nat.mul_assoc] at eq
    have e:=Nat.eq_of_mul_eq_mul_right (Nat.pow_pos xp) eq
    exact (show x^(m-n) ≤ strip p q K by rw [e];simpa using Nat.mul_le_mul_right (x^(m-n)) lpos).trans ksmall

theorem bounded_root {p q a b s t x m n C:ℕ} (ha:0 < a) (xp:0 < x) (hs:s ≤ 1) (ht:t ≤ 1)
    (ray:RayBound a b C) (am:strip p q (a+s)=x^m) (bn:strip p q (b+t)=x^n) :
    x^min (min m n) (max m n-min m n) ≤ C:=by
  obtain ⟨K,L,kp,lp,kc,lc,R⟩:=ray
  by_cases small:Nat.gcd (a+s) (b+t) ≤ C
  · exact (Nat.pow_le_pow_right xp (min_le_left ..)).trans (root_nonresonant (by omega : 0 < a+s) am bn small)
  · exact (Nat.pow_le_pow_right xp (min_le_right ..)).trans (root_resonant xp kp lp kc lc am bn (R s hs t ht (by omega)))

theorem unique_alignment {a b K L:ℕ} (ba:b < a) (kp:0 < K) (lp:0 < L)
    {s t v w:ℕ} (hs:s ≤ 1) (ht:t ≤ 1) (hv:v ≤ 1) (hw:w ≤ 1)
    (z:K*(b+t)=L*(a+s)) (y:K*(b+w)=L*(a+v)):s=v ∧ t=w:=by
  by_cases e:K=L
  · subst L
    have h:=Nat.eq_of_mul_eq_mul_left kp z
    have g:=Nat.eq_of_mul_eq_mul_left kp y
    omega
  · have diff:K*t+L*v=K*w+L*s:=by nlinarith only [z,y]
    clear z y
    interval_cases s <;> interval_cases t <;> interval_cases v <;> interval_cases w <;>
      norm_num at diff ⊢ <;> omega

theorem one_small_pair {a b C:ℕ} (ba:b < a) (ray:RayBound a b C) (t:ℕ) (ht:t ≤ 1):
    Nat.gcd a (b+t) ≤ C ∨ Nat.gcd (a+1) (b+(1-t)) ≤ C:=by
  by_contra! z
  obtain ⟨K,L,kp,lp,_,_,R⟩:=ray
  have one:=R 0 (by decide) t ht (by simpa using z.1)
  have two:=R 1 (by decide) (1-t) (by omega) z.2
  have bad:0=1:=(unique_alignment ba kp lp (by decide) ht (by decide) (by omega) one two).1
  omega
end InteriorRoots
end

section
namespace InteriorRoots
open CollisionMeasure ShortRelation Geometry ThresholdSupport

theorem root_parameters {p q a b:ℕ} {i j k l:ℤ}
    (hp:p.Prime) (hq:q.Prime) (ha:0 < a) (hb:0 < b)
    (ip:i≠0) (rel:(ShortRelation.jump a)^i*(ShortRelation.jump b)^j=(p:ℚ)^k*(q:ℚ)^l) :
    let g:=i.natAbs.gcd j.natAbs
    let m:=j.natAbs/g
    let n:=i.natAbs/g
    ∃t ≤ 1, ∃x y:ℕ,0 < x ∧ 0 < y ∧ strip p q a=x^m ∧ strip p q (b+t)=x^n ∧
        strip p q (a+1)=y^m ∧ strip p q (b+(1-t))=y^n := by
  intro g m n
  have bal:=balance_of_relation hp hq ha hb (show (ThresholdSupport.jump a)^i*(ThresholdSupport.jump b)^j=(p:ℚ)^k*(q:ℚ)^l from rel)
  obtain ⟨top,bot⟩|⟨top,bot⟩:=paired_powers ha hb bal
  all_goals
    obtain ⟨x,xt,xb⟩:=Nat.exists_eq_pow_of_pow_eq_pow (Or.inl (Int.natAbs_ne_zero.mpr ip)) bot
    obtain ⟨y,yt,yb⟩:=Nat.exists_eq_pow_of_pow_eq_pow (Or.inl (Int.natAbs_ne_zero.mpr ip)) top
    change strip p q a=x^m at xt
    change strip p q (a+1)=y^m at yt
  all_goals
    change _=x^n at xb
    change _=y^n at yb
    have np:0 < n:=Nat.div_pos (Nat.le_of_dvd (Int.natAbs_pos.mpr ip) (Nat.gcd_dvd_left ..)) (Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr ip))
    have xpow:0 < x^n:=by rw [←xb];exact strip_pos (by omega)
    have ypow:0 < y^n:=by rw [←yb];exact strip_pos (by omega)
    have xx:0 < x:=by by_contra! zero; rw [show x=0 by omega,zero_pow np.ne'] at xpow;omega
    have yy:0 < y:=by by_contra! zero; rw [show y=0 by omega,zero_pow np.ne'] at ypow;omega
  · exact ⟨0,by decide,x,y,xx,yy,xt,by simpa using xb,yt,by simpa using yb⟩
  · exact ⟨1,by decide,x,y,xx,yy,xt,xb,yt,by simpa using yb⟩

theorem two_roots {p q a b C:ℕ} {i j k l:ℤ} (hp:p.Prime) (hq:q.Prime)
    (ha:0 < a) (hb:0 < b) (ba:b < a) (ip:i≠0) (ray:RayBound a b C)
    (rel:(ShortRelation.jump a)^i*(ShortRelation.jump b)^j=(p:ℚ)^k*(q:ℚ)^l):
    let g:=i.natAbs.gcd j.natAbs
    let m:=j.natAbs/g
    let n:=i.natAbs/g
    let e:=min (min m n) (max m n-min m n)
    ∃t ≤ 1, ∃x y:ℕ,0 < x ∧ 0 < y ∧ strip p q a=x^m ∧ strip p q (b+t)=x^n ∧
        strip p q (a+1)=y^m ∧ strip p q (b+(1-t))=y^n ∧
        x^e ≤ C ∧ y^e ≤ C ∧ (min x y)^(min m n) ≤ C:=by
  intro g m n e
  obtain ⟨t,ht,x,y,xp,yp,xa,xb,ya,yb⟩:=root_parameters hp hq ha hb ip rel
  have x0:strip p q (a+0)=x^m:=by simpa using xa
  have xc:=bounded_root ha xp (s:=0) (by decide) ht ray x0 xb
  have yc:=bounded_root ha yp (s:=1) (by decide) (by omega : 1-t ≤ 1) ray ya yb
  refine ⟨t,ht,x,y,xp,yp,xa,xb,ya,yb,xc,yc,?_⟩
  rcases one_small_pair ba ray t ht with sm|sm
  · exact (Nat.pow_le_pow_left (min_le_left x y) _).trans (root_nonresonant ha xa xb sm)
  · exact (Nat.pow_le_pow_left (min_le_right x y) _).trans (root_nonresonant (Nat.succ_pos a) ya yb sm)

end InteriorRoots
end

section
namespace InteriorRoots
open ThresholdSupport
theorem stripped {p q N:ℕ} (hp:p.Prime) (hq:q.Prime) (np:0 < N):
    let s:=strip p q N
    0 < s ∧ ¬p∣s ∧ ∃u t:ℕ,N=p^u*(q^t*s) ∧ (¬q∣N → t=0):=by
  let Q:=ordCompl[q] N
  have qp:0 < Q:=Nat.ordCompl_pos _ np.ne'
  let u:=Q.factorization p
  let t:=N.factorization q
  have v:=Nat.ordProj_mul_ordCompl_eq_self N q
  have w:=Nat.ordProj_mul_ordCompl_eq_self Q p
  intro s
  change q^t*Q=N at v
  change p^u*s=Q at w
  have nod:¬p∣s:=Nat.not_dvd_ordCompl hp qp.ne'
  refine ⟨strip_pos np,nod,u,t,?_,fun h=>Nat.factorization_eq_zero_of_not_dvd h⟩
  rw [←v,←w];ring

theorem ext_row {p q n:ℕ} (hp:p.Prime) (hq:q.Prime) (np:0 < n)
    (outside:∃r:ℕ,r.Prime ∧ r≠p ∧ r≠q ∧ r∣n*(n+1)):
    strip p q n≠1 ∨ strip p q (n+1)≠1:=by
  obtain ⟨r,hr,r2,rq,d⟩:=outside
  have go {N:ℕ} (nz:0 < N) (dv:r∣N):strip p q N≠1:=by
    obtain ⟨_,_,u,t,h,_⟩:=stripped hp hq nz
    intro one
    rw [one,mul_one] at h
    rw [h] at dv
    rcases hr.dvd_mul.mp dv with h|h
    · exact r2 (((Nat.dvd_prime hp).mp (hr.dvd_of_dvd_pow h)).resolve_left hr.ne_one)
    · exact rq (((Nat.dvd_prime hq).mp (hr.dvd_of_dvd_pow h)).resolve_left hr.ne_one)
  exact (hr.dvd_mul.mp d).imp (go np) (go (Nat.succ_pos n))

end InteriorRoots
end

section
namespace InteriorRoots
open ThresholdSupport
theorem ray_mono {a b C D:ℕ} (ray:RayBound a b C) (le:C ≤ D):RayBound a b D:=by
  obtain ⟨K,L,k,l,kc,lc,h⟩:=ray
  exact ⟨K,L,k,l,kc.trans le,lc.trans le,fun s hs t ht big=>h s hs t ht (le.trans_lt big)⟩
theorem ray_whole {a b C:ℕ} (ca:a+1 ≤ C) (ha:0 < a):RayBound a b C:=by
  refine ⟨1,1,by decide,by decide,by omega,by omega,?_⟩
  intro s hs t ht big
  have no:=Nat.le_of_dvd (by omega : 0 < a+s) (Nat.gcd_dvd_left (a+s) (b+t))
  omega
theorem root_degrees {p q a x y m n e C:ℕ} (hp:p.Prime) (hq:q.Prime) (pq:p < q) (ap:0 < a)
    (xp:0 < x) (yp:0 < y) (xa:strip p q a=x^m) (ya:strip p q (a+1)=y^m)
    (xe:x^e ≤ C) (ye:y^e ≤ C) (both:(min x y)^(min m n) ≤ C) (cap:C < 2^43):
    (2 < p → e ≤ 42) ∧ (1 < x → 1 < y → min m n ≤ 42):=by
  have deg {v u:ℕ} (large:1 < v) (z:v^u ≤ C):u ≤ 42:=by
    have lt:2^u < 2^43:=(Nat.pow_le_pow_left large u).trans_lt (z.trans_lt cap)
    have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp lt
    omega
  constructor
  · intro p3
    have even:2∣a*(a+1):=by
      rcases Nat.even_or_odd a with d|d
      · exact dvd_mul_of_dvd_left d.two_dvd _
      · exact dvd_mul_of_dvd_right d.add_one.two_dvd _
    have out:=ext_row hp hq ap ⟨2,Nat.prime_two,by omega,by omega,even⟩
    rw [xa,ya] at out
    rcases out with out|out
    · have ne:x≠1:=fun h=>out (by simp [h])
      exact deg (by omega : 1 < x) xe
    · have ne:y≠1:=fun h=>out (by simp [h])
      exact deg (by omega : 1 < y) ye
  · intro xx yy
    exact deg (lt_min xx yy) both
end InteriorRoots
end

section
namespace HermiteGap
private theorem span_slice {n i r j:ℕ} (nn:0 < n) (endpt:i+r < (j+1)*n):
    den (span n) (i+r) ≤ den (span n) i*(max 1 j*(j+1))^r:=by
  induction r with
  | zero => simp
  | succ r ih =>
    have div:(i+(r+1))/n < j+1:=(Nat.div_lt_iff_lt_mul nn).mpr endpt
    have step:span n (i+(r+1)) ≤ max 1 j*(j+1):=
      Nat.mul_le_mul (max_le_max_left 1 (by omega)) (by omega)
    rw [Nat.add_succ,den,pow_succ,←mul_assoc]
    exact Nat.mul_le_mul (ih (by omega)) step

theorem before_block (s n:ℕ) (nn:0 < n):
    den (span n) ((s+1)*n-1) ≤ (s.factorial*(s+1).factorial)^n:=by
  induction s with
  | zero =>
    have h:=span_slice (i:=0) (r:=n-1) (j:=0) nn (by simp;omega)
    simpa [den] using h
  | succ s ih =>
    have pos:0 < (s+1)*n:=Nat.mul_pos (by omega) nn
    have id:(s+1)*n-1+n=(s+2)*n-1:=by rw [show (s+2)*n=(s+1)*n+n by ring];omega
    have eq:=span_slice (i:=(s+1)*n-1) (r:=n) (j:=s+1) nn (by rw [id];change (s+2)*n-1 < (s+2)*n;have u:0 < (s+2)*n:=Nat.mul_pos (by omega) nn;omega)
    rw [id,max_eq_right (by omega : 1 ≤ s+1)] at eq
    apply eq.trans ((Nat.mul_le_mul_right _ ih).trans ?_)
    rw [←mul_pow,Nat.factorial_succ (s+1),Nat.factorial_succ s]
    exact le_of_eq (by congr 1;ring)

theorem exact_den_upper (s n:ℕ) (sp:0 < s) (nn:0 < n):
    den (span n) (s*n) ≤ ((s-1).factorial*s.factorial)^n*(s*(s+1)):=by
  have bp:=before_block (s-1) n nn
  rw [Nat.sub_add_cancel sp] at bp
  have pos:=Nat.mul_pos sp nn
  have e:s*n-1+1=s*n:=by omega
  have eq:den (span n) (s*n)=den (span n) (s*n-1)*span n (s*n):=by
    conv_lhs => rw [←e,den]
    rw [e]
  rw [eq]
  have sl:span n (s*n)=s*(s+1):=by simp only [span,Nat.mul_div_cancel _ nn,max_eq_right (show 1 ≤ s from sp)]
  rw [sl];exact Nat.mul_le_mul_right _ bp

private theorem fact_chunk_upper (a b:ℕ): (a+b).factorial ≤ a.factorial*(a+b)^b:=by
  induction b with
  | zero=>simp
  | succ b ih =>
    rw [Nat.add_succ,Nat.factorial_succ,pow_succ]
    calc
      _ ≤ (a+b+1)*(a.factorial*(a+b)^b):=Nat.mul_le_mul_left _ ih
      _ ≤ (a+b+1)*(a.factorial*(a+(b+1))^b):=Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
      _ = _ := by simp only [Nat.succ_eq_add_one,Nat.add_assoc];ring

theorem factorial_grid_upper (s h:ℕ):(s*h).factorial ≤ h^(s*h)*s.factorial^h:=by
  induction s with
  | zero=>simp
  | succ s ih=>
    have q:=fact_chunk_upper (s*h) h
    rw [←Nat.succ_mul] at q
    apply q.trans ((Nat.mul_le_mul_right _ ih).trans ?_)
    rw [Nat.factorial_succ,mul_pow,mul_pow,Nat.succ_mul,pow_add]
    exact le_of_eq (by simp only [Nat.succ_eq_add_one] <;> ring)

theorem factorial_grid_lower (k r h:ℕ):
    (k*h).factorial*h^(r*h)*(k.ascFactorial r)^h ≤ ((k+r)*h).factorial:=by
  induction r with
  | zero=>simp
  | succ r ih=>
    have step:=fstep ((k+r)*h) h
    rw [←Nat.succ_mul] at step
    apply le_trans _ step
    apply le_trans _ (Nat.mul_le_mul_right _ ih)
    rw [Nat.ascFactorial_succ,Nat.succ_mul,pow_add,mul_pow,mul_pow]
    exact le_of_eq (by ring)
end HermiteGap
end

section
namespace CollisionMeasure
open HermiteGap

private def Cap (x a:ℕ):Prop:=x^16 ≤ 2^a
private def Floor (x a:ℕ):Prop:=2^a ≤ x^16
theorem cap_mul {x y a b:ℕ} (h:Cap x a) (k:Cap y b):Cap (x*y) (a+b):=by
  unfold Cap at *;rw [mul_pow,pow_add];exact Nat.mul_le_mul h k
theorem cap_pow {x a:ℕ} (h:Cap x a) (k:ℕ):Cap (x^k) (a*k):=by
  unfold Cap at *;rw [pow_right_comm,pow_mul];exact Nat.pow_le_pow_left h _
theorem floor_mul {x y a b:ℕ} (h:Floor x a) (k:Floor y b):Floor (x*y) (a+b):=by
  unfold Floor at *;rw [mul_pow,pow_add];exact Nat.mul_le_mul h k
theorem floor_pow {x a:ℕ} (h:Floor x a) (k:ℕ):Floor (x^k) (a*k):=by
  unfold Floor at *;rw [pow_right_comm,pow_mul];exact Nat.pow_le_pow_left h _
theorem cap_of_le {x y a:ℕ} (xy:x ≤ y) (h:Cap y a):Cap x a:=(Nat.pow_le_pow_left xy 16).trans h
theorem dyadic (e:ℕ): Cap (2^e) (16*e) ∧ Floor (2^e) (16*e):=by
  have t:(2^e)^16=2^(16*e):=by rw [←pow_mul,Nat.mul_comm]
  exact ⟨t.le,t.ge⟩
theorem cap_compare {x y a b:ℕ} (xx:Cap x a) (yy:Floor y b) (h:a ≤ b):x ≤ y:=
  (Nat.pow_le_pow_iff_left (by decide : 16≠0)).mp (xx.trans ((Nat.pow_le_pow_right (by decide) h).trans yy))

private def FineMesh (v A P s h X Z l z f c hl hu du nu xu al u w:ℕ):Prop:=
  let n:=16*h
  let d:=s*n
  1 ≤ s ∧ 0 < h ∧ 1 ≤ X ∧ 100*Z ≤ 138*A ∧ 7*P+10 ≤ 10*X ∧
    Cap ((s-1).factorial*s.factorial) l ∧ Cap (s*(s+1)) z ∧ Floor (Nat.ascFactorial 16 (16*(s-1))) f ∧
    Cap (Nat.factorial 16) c ∧ Floor h hl ∧ Cap h hu ∧ Cap (s*h) du ∧ Cap n nu ∧ Cap X xu ∧ Floor Z al ∧
    16+z+(l+16*v)*n+16*P*s+xu*d ≤ hl*((s-1)*n)+f*h ∧
    z+(l+16*v)*n+hu*n+c*h ≤ 16*u ∧
    16*(d+P*s)+nu+xu*n ≤ 16*w ∧
    16*d+du*d+c*(s*h) ≤ 16*u+al*d
private instance (v A P s h X Z l z f c hl hu du nu xu al u w:ℕ):Decidable (FineMesh v A P s h X Z l z f c hl hu du nu xu al u w):=by
  unfold FineMesh Cap Floor;infer_instance

theorem fine_measure {v A P s h X Z l z f c hl hu du nu xu al u w p V M:ℕ}
    (ok:FineMesh v A P s h X Z l z f c hl hu du nu xu al u w) (pl:2^A ≤ p) (ph:p ≤ 2^P) (hp:2 ≤ p)
    (vp:0 < V) (vb:V ≤ 2^v):
    1 ≤ (2:ℝ)^(1+u+w)*|(V:ℝ)*Real.log p-M|:=by
  let n:=16*h
  let d:=s*n
  let B:=den (span n) d
  let D:=B*n.factorial*V^n
  let U:=2^u
  let W:=2^w
  obtain ⟨sp,hp',xo,zc,xc,ll,zt,ff,cc,hl',hu',du',nu',xu',al',cut,db,wb,dl⟩:=ok
  change 16+z+(l+16*v)*n+16*P*s+xu*d ≤ hl*((s-1)*n)+f*h at cut
  change z+(l+16*v)*n+hu*n+c*h ≤ 16*u at db
  change 16*(d+P*s)+nu+xu*n ≤ 16*w at wb
  change 16*d+du*d+c*(s*h) ≤ 16*u+al*d at dl
  have nn:0 < n:=Nat.mul_pos (by decide : 0 < 16) hp'
  have bb:Cap B (l*n+z):=cap_of_le (exact_den_upper s n sp nn) (cap_mul (cap_pow ll n) zt)
  have vv:=cap_pow (cap_of_le vb (dyadic v).1) n
  have pp:=cap_pow (cap_of_le ph (dyadic P).1) s
  have nf:Cap n.factorial (hu*n+c*h):=cap_of_le (factorial_grid_upper 16 h) (cap_mul (cap_pow hu' n) (cap_pow cc h))
  have id:d=16*(s*h):=by dsimp [d,n];ring
  have df:Cap d.factorial (du*d+c*(s*h)):=by
    apply cap_of_le (id ▸ factorial_grid_upper 16 (s*h))
    exact cap_mul (cap_pow du' d) (cap_pow cc _)
  have hD:D ≤ U:=cap_compare (cap_mul (cap_mul bb nf) vv) (dyadic u).2 (by nlinarith only [db])
  have hW:2^d*p^s*n*X^n ≤ W:=cap_compare (cap_mul (cap_mul (cap_mul (dyadic d).1 pp) nu') (cap_pow xu' n)) (dyadic w).2 (by nlinarith only [wb])
  have fac:2^d*d.factorial ≤ U*Z^d:=cap_compare (cap_mul (dyadic d).1 df) (floor_mul (dyadic u).2 (floor_pow al' d)) (by omega)
  have tail:=factorial_grid_lower 16 (16*(s-1)) h
  have len:16*(s-1)*h=(s-1)*n:=by dsimp [n];ring
  have tot:(16+16*(s-1))*h=d:=by dsimp [d,n];rw [show 16+16*(s-1)=16*((s-1)+1) by ring,Nat.sub_add_cancel sp];ring
  rw [len,tot] at tail
  have budget:2*B*V^n*p^s*X^d ≤ h^((s-1)*n)*(Nat.ascFactorial 16 (16*(s-1)))^h:=by
    apply cap_compare (cap_mul (cap_mul (cap_mul (cap_mul (show Cap 2 16 from le_refl _) bb) vv) pp) (cap_pow xu' d))
      (floor_mul (floor_pow hl' _) (floor_pow ff h))
    nlinarith only [cut]
  have fbound:2*D*p^s*X^d ≤ d.factorial:=by
    have tmp:=Nat.mul_le_mul_left n.factorial budget
    change n.factorial*h^((s-1)*n)*(Nat.ascFactorial 16 (16*(s-1)))^h ≤ d.factorial at tail
    dsimp only [D];nlinarith only [tmp,tail]
  have pr:0 < (p:ℝ):=by exact_mod_cast (show 0 < p by omega)
  have lowlog:(Z:ℝ) ≤ 2*Real.log p:=by
    have t:=Real.log_le_log (show 0 < (2:ℝ)^A by positivity) (by exact_mod_cast pl : (2:ℝ)^A ≤ p)
    rw [Real.log_pow] at t
    have vz:100*(Z:ℝ) ≤ 138*A:=by exact_mod_cast zc
    nlinarith only [vz,t,mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg (α:=ℝ) A)]
  have x0:=Real.log_nonneg (by exact_mod_cast (show 1 ≤ p by omega) : (1:ℝ) ≤ p)
  have big:1+Real.log p ≤ (X:ℝ):=by
    have t:=Real.log_le_log pr (by exact_mod_cast ph : (p:ℝ) ≤ (2:ℝ)^P)
    rw [Real.log_pow] at t
    have vz:7*(P:ℝ)+10 ≤ 10*X:=by exact_mod_cast xc
    nlinarith only [vz,t,mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (Nat.cast_nonneg (α:=ℝ) P)]
  have vr : (1:ℝ) ≤ V := by exact_mod_cast vp
  have vz : 0 < (V:ℝ) := by linarith
  have g:1 ≤ 2*(U:ℝ)*W*|Real.log p-(M:ℝ)/V|:=by
    by_cases far:1 ≤ |Real.log p-(M:ℝ)/V|
    · have uu:(1:ℝ) ≤ U:=by exact_mod_cast (show 1 ≤ 2^u from Nat.one_le_two_pow)
      have ww:(1:ℝ) ≤ W:=by exact_mod_cast (show 1 ≤ 2^w from Nat.one_le_two_pow)
      have uw:=one_le_mul_of_one_le_of_one_le uu ww
      nlinarith only [mul_le_mul_of_nonneg_right uw (abs_nonneg (Real.log p-(M:ℝ)/V)),far]
    · have tx:|(M:ℝ)/V| ≤ X:=by
        rw [abs_of_nonneg (by positivity : 0 ≤ (M:ℝ)/V)]
        linarith only [neg_abs_le (Real.log p-(M:ℝ)/V),lt_of_not_ge far,big]
      exact product_measure nn hp vp xo lowlog (by rw [abs_of_nonneg x0];linarith) tx
        ⟨fbound,hD,hW,fac⟩
  have id : |(V:ℝ)*Real.log p-M|=(V:ℝ)*|Real.log p-(M:ℝ)/V|:=by
    rw [←abs_of_pos vz,←abs_mul,abs_of_pos vz];congr 1;field_simp
  have zz:=mul_le_mul_of_nonneg_right vr (abs_nonneg (Real.log p-(M:ℝ)/V))
  rw [one_mul,←id] at zz
  have out:=g.trans (mul_le_mul_of_nonneg_left zz (show 0 ≤ 2*(U:ℝ)*W by positivity))
  simpa only [U,W,Nat.cast_pow,Nat.cast_ofNat,pow_add,pow_one] using out
end CollisionMeasure
end

section
namespace CollisionMeasure
open ShortRelation Geometry
theorem prime_jump {r n a A:ℕ} (hr:r.Prime) (np:0 < n) (na:n ≤ a) (ar:2^A ≤ r):
    A*(padicValRat r (jump n)).natAbs ≤ Nat.log 2 (a+1):=by
  have upper {m:ℕ} (mp:0 < m) (le:m ≤ a+1): A*(m.factorization r) ≤ Nat.log 2 (a+1):=by
    apply Nat.le_log_of_pow_le (by decide)
    rw [pow_mul]
    exact (Nat.pow_le_pow_left ar _).trans ((Nat.le_of_dvd mp (Nat.ordProj_dvd m r)).trans le)
  have z:=InteriorRoots.weight_eq hr np
  obtain ⟨s,hs,wm⟩:=z.1
  have eq:(padicValRat r (jump n)).natAbs=InteriorRoots.weight r n:=by
    rw [coordinate hr np];exact z.2
  rw [eq,←wm];exact upper (by omega) (by omega)

theorem base_height {p q a b A:ℕ} {i j k l:ℤ} (hp:p.Prime) (hq:q.Prime) (pq:p≠q)
    (ap:0 < a) (bp:0 < b) (ba:b ≤ a) (aq:2^A ≤ q)
    (ii:i.natAbs ≤ Nat.log 2 (a+1)) (jj:j.natAbs ≤ Nat.log 2 (a+1))
    (rel:(jump a)^i*(jump b)^j=(p:ℚ)^k*(q:ℚ)^l):
    A*l.natAbs ≤ 2*(Nat.log 2 (a+1))^2:=by
  let : Fact q.Prime:=⟨hq⟩
  have eq:=congrArg (padicValRat q) rel
  rw [vlinear hq (by dsimp [jump];positivity) (by dsimp [jump];positivity),
    vlinear hq (by exact_mod_cast hp.ne_zero) (by exact_mod_cast hq.ne_zero),
    vprime_other hq hp pq.symm,padicValRat.self hq.one_lt] at eq
  simp only [mul_zero,zero_add,mul_one] at eq
  rw [←eq]
  have sum:=Int.natAbs_add_le (i*padicValRat q (jump a)) (j*padicValRat q (jump b))
  rw [Int.natAbs_mul,Int.natAbs_mul] at sum
  have top:=prime_jump hq ap (le_refl a) aq
  have bot:=prime_jump hq bp ba aq
  exact (Nat.mul_le_mul_left A sum).trans (by nlinarith only [Nat.mul_le_mul ii top,Nat.mul_le_mul jj bot])

theorem weighted_det {p q a b A:ℕ} {i j k l:ℤ} (hp:p.Prime) (hq:q.Prime) (pq:p < q)
    (ap:0 < a) (bp:0 < b) (ba:b ≤ a) (pa:2^A ≤ p)
    (ii:i.natAbs ≤ Nat.log 2 (a+1)) (jj:j.natAbs ≤ Nat.log 2 (a+1))
    (rel:(jump a)^i*(jump b)^j=(p:ℚ)^k*(q:ℚ)^l):
    A*(2*(k*j-i*l)).natAbs ≤ 8*(Nat.log 2 (a+1)+1)^3:=by
  have kl:=base_height hq hp pq.ne.symm ap bp ba pa ii jj (rel.trans (mul_comm ..))
  have ll:=base_height hp hq pq.ne ap bp ba (pa.trans pq.le) ii jj rel
  have t:=Int.natAbs_add_le (k*j) (-(i*l))
  rw [←sub_eq_add_neg,Int.natAbs_mul,Int.natAbs_neg,Int.natAbs_mul] at t
  rw [Int.natAbs_mul]
  change A*(2*(k*j-i*l).natAbs) ≤ _
  have ss:=Nat.mul_le_mul_left A t
  nlinarith only [ss,Nat.mul_le_mul kl jj,Nat.mul_le_mul ii ll,Nat.zero_le (Nat.log 2 (a+1)),Nat.zero_le ((Nat.log 2 (a+1))^2)]
end CollisionMeasure
end

section
namespace CollisionMeasure
open HermiteGap Geometry ShortRelation
private theorem abs_int_nat_fine (z:ℤ):|(z:ℝ)|=(z.natAbs:ℝ):=by
  change |(z:ℝ)|=Nat.cast z.natAbs
  rw [←Int.cast_natCast (R:=ℝ),Int.natCast_natAbs,Int.cast_abs]

theorem fine_height {v H A P s h X Z l z f c hl hu du nu xu al u w p b t B:ℕ} {V M:ℤ}
    (ok:FineMesh v A P s h X Z l z f c hl hu du nu xu al u w) (lo:2^A ≤ p) (hi:p ≤ 2^P)
    (cover:5+3*H ≤ v+2*B) (base:2^B ≤ A) (aa:A ≤ t+1)
    (hp:2 ≤ p) (bound:t+1 ≤ 2^H) (lb:2^t ≤ 3*b*(t+1+2)) (mn:M≠0)
    (mh:A*M.natAbs ≤ 8*(t+1)^3)
    (res:(b:ℝ)*|(V:ℝ)*Real.log p-M| ≤ 24*((t:ℝ)+1)^5) :
    t ≤ 10+u+w+6*H := by
  let T:=t+1
  let g:=1+u+w
  have pp : 1/2 ≤ Real.log p := by
    have z:=Real.log_le_log (by norm_num : (0:ℝ) < 2) (by exact_mod_cast hp : (2:ℝ) ≤ p)
    linarith [Real.log_two_gt_d9]
  have gg:(1:ℝ) ≤ (2:ℝ)^g:=one_le_pow₀ (by norm_num) (n:=g)
  have gap : 1 ≤ (2:ℝ)^g*|(V:ℝ)*Real.log p-M| := by
    by_cases far:1 ≤ |(V:ℝ)*Real.log p-M|
    · exact one_le_mul_of_one_le_of_one_le gg far
    have nz:V≠0:=by
      rintro rfl
      simp only [Int.cast_zero,zero_mul,zero_sub,abs_neg,←Int.cast_abs] at far
      exact far (by exact_mod_cast Int.one_le_abs mn)
    have err:=abs_abs_sub_abs_le_abs_sub ((V:ℝ)*Real.log p) (M:ℝ)
    rw [abs_mul,abs_of_nonneg (by linarith : 0 ≤ Real.log p),abs_int_nat_fine,abs_int_nat_fine] at err
    have tri:=le_abs_self ((V.natAbs:ℝ)*Real.log p-M.natAbs)
    have mr:(A:ℝ)*M.natAbs ≤ 8*(T:ℝ)^3:=by exact_mod_cast mh
    have aP:(A:ℝ)/2 ≤ Real.log p:=by
      have s0:=Real.log_le_log (show 0 < (2:ℝ)^A by positivity) (by exact_mod_cast lo : (2:ℝ)^A ≤ p)
      rw [Real.log_pow] at s0
      nlinarith only [s0,mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg (α:=ℝ) A)]
    have g0:(V.natAbs:ℝ)*A ≤ 2*(M.natAbs:ℝ)+2:=by
      nlinarith only [err,tri,lt_of_not_ge far,mul_le_mul_of_nonneg_left aP (Nat.cast_nonneg (α:=ℝ) V.natAbs)]
    have atp:A ≤ T^3:=aa.trans (Nat.le_self_pow (by decide) T)
    have vb:V.natAbs*A^2 ≤ 18*T^3:=by
      exact_mod_cast (show (V.natAbs:ℝ)*(A:ℝ)^2 ≤ 18*(T:ℝ)^3 by
        nlinarith only [mr,mul_le_mul_of_nonneg_right g0 (Nat.cast_nonneg (α:=ℝ) A),show (A:ℝ) ≤ (T:ℝ)^3 by exact_mod_cast atp])
    have cap:=vb.trans (mul2 (show 18 ≤ 2^5 by decide) (pow2 bound 3))
    have z0:V.natAbs*(2^B)^2 ≤ 2^(v+2*B):=(Nat.mul_le_mul_left _ (Nat.pow_le_pow_left base 2)).trans (cap.trans (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [←pow_mul,show B*2=2*B by omega,pow_add] at z0
    have vlim':V.natAbs ≤ 2^v:=Nat.le_of_mul_le_mul_right z0 (Nat.two_pow_pos _)
    exact (fine_measure (M:=M.natAbs) ok lo hi hp (Int.natAbs_pos.mpr nz) vlim').trans
      (mul_le_mul_of_nonneg_left err (by positivity))
  have r1:=mul_le_mul_of_nonneg_left gap (Nat.cast_nonneg (α:=ℝ) b)
  have r2:=mul_le_mul_of_nonneg_left res (show (0:ℝ) ≤ 2^g by positivity)
  have bl:b ≤ 24*T^5*2^g:=by exact_mod_cast
    (show (b:ℝ) ≤ 24*((t:ℝ)+1)^5*2^g by nlinarith only [r1,r2])
  have bpow:=bl.trans (mul2 (mul2 (show 24 ≤ 2^5 by decide) (pow2 bound 5)) (le_refl (2^g)))
  have ex:t+1+2 ≤ 2^(H+2):=by
    rw [pow_add];have z:0 < 2^H:=Nat.two_pow_pos H;omega
  have lim:=lb.trans (mul2 (mul2 (show 3 ≤ 2^2 by decide) bpow) ex)
  have q:t ≤ 2+(5+H*5+g)+(H+2):=(Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp lim
  dsimp only [g] at q
  omega

theorem fine_step {v H A P s h X Z l z f c hl hu du nu xu al u w p q a b B:ℕ} {ε:ℝ}
    (hp:p.Prime) (hq:q.Prime) (pq:p < q) (ha:0 < a) (bb:3 ≤ b) (he:0 < ε) (qa:q ≤ a+1)
    (ep:(p:ℝ)^ε=((a:ℝ)+1)/a) (eq:(q:ℝ)^ε=((b:ℝ)+1)/b)
    (dep:∃ i j k l:ℤ,(i≠0 ∨ j≠0) ∧ (jump a)^i*(jump b)^j=(p:ℚ)^k*(q:ℚ)^l)
    (ok:FineMesh v A P s h X Z l z f c hl hu du nu xu al u w) (lo:2^A ≤ p) (hi:p ≤ 2^P)
    (cover:5+3*H ≤ v+2*B) (base:2^B ≤ A) (bound:Nat.log 2 (a+1)+1 ≤ 2^H):
    Nat.log 2 (a+1) ≤ 10+u+w+6*H:=by
  have hb:0 < b:=by omega
  obtain ⟨ba,_,up⟩:=necessary_power_window hp.pos pq ha hb he ep eq
  obtain ⟨i,j,k,L,nz,hi',hj,hk,hl',rel⟩:=short_relation hp hq pq.ne hb ba.le dep
  have det:=relation_nonzero_det hp hq pq.ne ha hb he ep eq nz rel
  have mn:2*(k*j-i*L)≠0:=mul_ne_zero (by decide) (sub_ne_zero.mpr (by simpa [mul_comm] using det.symm))
  have aT:=Nat.le_log_of_pow_le (by decide : 1 < 2) (lo.trans (pq.le.trans qa))
  exact fine_height ok lo hi cover base (by omega) hp.two_le bound
    ((Nat.pow_log_le_self 2 (show a+1≠0 by omega)).trans (level_sizes hp bb ba qa up).2)
    mn (weighted_det hp hq pq ha hb ba.le lo hi' hj rel) (price_approximation hp hq pq hb ba qa ep eq rel hi' hj hk hl')
end CollisionMeasure
end

section
namespace CollisionMeasure
theorem prime_cap_refined {p q b F T t x z j m : ℕ} {e f:ℤ}
    (pp:2 ≤ p) (fp:0 < F) (tp:0 < T) (bp:4 ≤ b) (tt:t ≤ 1) (fc:F ≤ 9*T)
    (xo:0 < x) (zo:0 < z) (xf:x ≤ F) (zf:z ≤ F) (ee:e.natAbs ≤ 1) (ff:f.natAbs ≤ 1)
    (jq:(j:ℤ)*q=x*(↑(b+t):ℤ)+e) (mp:(m:ℤ)*p=z*(↑(b+t):ℤ)+f)
    (high:(b:ℝ)*(((p^F:ℤ)-q).natAbs:ℝ) ≤ 4*T*q)
    (low:(q:ℝ)*Real.log p ≤ 4*(2*(b:ℝ)+1)*(((p^F:ℤ)-q).natAbs:ℝ)) :
    p ≤ 2^35 ∨ p ≤ 12*F^2*T+2*F := by
  let N:ℤ:=(p:ℤ)^F-q
  let n:=N.natAbs
  change (b:ℝ)*n ≤ _ at high
  change (q:ℝ)*Real.log p ≤ 4*(2*(b:ℝ)+1)*(n:ℝ) at low
  have e1 : -1 ≤ e ∧ e ≤ 1 := by omega
  have f1 : -1 ≤ f ∧ f ≤ 1 := by omega
  have bounds : x*b ≤ 2*(j*q) ∧ j*q ≤ 3*(x*b) := by
    have u : (2:ℤ) ≤ b := by exact_mod_cast (show 2 ≤ b by omega)
    have v : (1:ℤ) ≤ x := by exact_mod_cast xo
    have n2:=mul_le_mul u v (by decide : (0:ℤ) ≤ 1) (Int.natCast_nonneg _)
    have zt : (x:ℤ)*t ≤ x := by simpa using mul_le_mul_of_nonneg_left (by exact_mod_cast tt : (t:ℤ) ≤ 1) (Int.natCast_nonneg x)
    push_cast at jq
    constructor
    · exact_mod_cast (show (x:ℤ)*b ≤ 2*(j*q) by nlinarith only [jq,n2,e1.1,v,Int.mul_nonneg (Int.natCast_nonneg x) (Int.natCast_nonneg t)])
    · exact_mod_cast (show (j:ℤ)*q ≤ 3*(x*b) by nlinarith only [jq,n2,e1.2,v,zt,mul_le_mul_of_nonneg_right u (Int.natCast_nonneg x)])
  have lp:=Real.log_nonneg (by exact_mod_cast (show 1 ≤ p by omega) : (1:ℝ) ≤ p)
  have br : 4 ≤ (b:ℝ) := by exact_mod_cast bp
  have n0:=Nat.cast_nonneg (α:=ℝ) n
  have eq1 : (x:ℝ)*b ≤ 2*(j*q) := by exact_mod_cast bounds.1
  have eq2 : (j:ℝ)*q ≤ 3*(x*b) := by exact_mod_cast bounds.2
  have jh : j*n ≤ 12*x*T := by
    exact_mod_cast (show (j:ℝ)*n ≤ 12*x*T by
      apply le_of_mul_le_mul_left (a:=(b:ℝ)) _ (by linarith)
      nlinarith only [mul_le_mul_of_nonneg_left high (Nat.cast_nonneg (α:=ℝ) j),
        mul_le_mul_of_nonneg_right eq2 (Nat.cast_nonneg (α:=ℝ) T)])
  have tight : 3*((x:ℝ)*b) ≤ 4*(j*q):=by
    have xx:(1:ℤ) ≤ x:=by exact_mod_cast xo
    have bb:(4:ℤ) ≤ b:=by exact_mod_cast bp
    have min4:=mul_le_mul xx bb (by decide : (0:ℤ) ≤ 4) (Int.natCast_nonneg x)
    push_cast at jq
    exact_mod_cast (show 3*((x:ℤ)*b) ≤ 4*(j*q) by nlinarith only [jq,min4,e1.1,mul_nonneg (Int.natCast_nonneg x) (Int.natCast_nonneg t)])
  have jl : (x:ℝ)*Real.log p ≤ 12*j*n := by
    apply le_of_mul_le_mul_left (a:=(b:ℝ)) _ (by linarith)
    nlinarith only [mul_le_mul_of_nonneg_left low (Nat.cast_nonneg (α:=ℝ) j),
      mul_le_mul_of_nonneg_right tight lp,
      mul_le_mul_of_nonneg_right br (show 0 ≤ (j:ℝ)*n by positivity)]
  let Y:ℤ:=z*j*N
  let E:ℤ:=z*e-x*f
  have pd : (p:ℤ)∣Y+E := by
    obtain ⟨c,hc⟩:=dvd_pow_self (p:ℤ) fp.ne'
    refine ⟨z*j*c-x*m,?_⟩
    dsimp [Y,E,N];rw [hc]
    linear_combination -(z:ℤ)*jq+(x:ℤ)*mp
  have yn : Y.natAbs=z*(j*n) := by simp [Y,n,Int.natAbs_mul,mul_assoc]
  have en : E.natAbs ≤ z+x := by
    have h:=Int.natAbs_add_le ((z:ℤ)*e) (-((x:ℤ)*f))
    simp only [Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_neg] at h
    change ((z:ℤ)*e-x*f).natAbs ≤ _
    rw [sub_eq_add_neg]
    exact h.trans (by simpa using Nat.add_le_add (Nat.mul_le_mul_left z ee) (Nat.mul_le_mul_left x ff))
  by_cases zero:Y+E=0
  · have ix : z*(j*n) ≤ z+x := by
      have h:Y= -E := by omega
      simpa only [←yn,h,Int.natAbs_neg] using en
    have small : j*n ≤ 2*x := by
      have z1:=Nat.mul_le_mul_left z (show 1 ≤ x by omega)
      have x1:=Nat.mul_le_mul_left x (show 1 ≤ z by omega)
      by_contra! no
      have h:=Nat.mul_lt_mul_of_pos_left no zo
      nlinarith only [h,ix,z1,x1]
    have cmp : (j:ℝ)*n ≤ 2*x := by exact_mod_cast small
    have lp24 : Real.log p ≤ 24 := by
      apply le_of_mul_le_mul_left (a:=(x:ℝ)) _ (by exact_mod_cast xo)
      nlinarith only [cmp,jl]
    left
    apply (Nat.cast_le (α:=ℝ)).mp
    apply (Real.log_le_log_iff (by exact_mod_cast (show 0 < p by omega)) (by positivity)).mp
    rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow];norm_num;linarith [Real.log_two_gt_d9]
  · right
    have pos:=Int.natAbs_pos.mpr zero
    have le: p ≤ (Y+E).natAbs := Nat.le_of_dvd pos (by simpa using Int.natAbs_dvd_natAbs.mpr pd)
    have h:=Int.natAbs_add_le Y E
    rw [yn] at h
    have c1:=Nat.mul_le_mul_left z jh
    have c2:=Nat.mul_le_mul zf xf
    have c3:=Nat.mul_le_mul_right T c2
    nlinarith only [le,h,en,c1,c3,zf,xf]
end CollisionMeasure
end

section
namespace CollisionMeasure
open HermiteGap
set_option maxRecDepth 3000 in
private theorem large_numbers_geo {t b p : ℕ} (large:2^16 ≤ t) (ab:2^t ≤ 9*b^2) (pp:0 < p)
    (pg:2^35 < p) (pt:1024*(t+1)^3 < p) :
    let T:=t+1
    let h:=2*Nat.log 2 T+3
    let C:=2*T^2
    C ≤ 2^h ∧ C^h < b ∧ 16*T^2 < b ∧ 8*T ≤ b ∧ 3*(T+2) < b ∧ 2^35 < p ∧ 1024*T^3 < p := by
  intro T h C
  let m:=Nat.log 2 T
  have tpos : 1 ≤ T := by dsimp [T];omega
  have m64 : 16 ≤ m := Nat.le_log_of_pow_le (by decide) (large.trans (by dsimp [T];omega))
  have mlo : 2^m ≤ T := Nat.pow_log_le_self 2 (by omega)
  have mhi : T ≤ 2^(m+1) := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) T).le
  have giant (k:ℕ) (hk:16 ≤ k) : 30*(k+1)^2+2 < 2^k := by
    induction k,hk using Nat.le_induction with
    | base => decide
    | succ k hk ih =>
      rw [pow_succ 2]
      nlinarith only [ih,hk,Nat.mul_le_mul_right k hk]
  have grow:=giant m m64
  have hc : C ≤ 2^h := by
    apply (mul2 (show 2 ≤ 2^1 by decide) (pow2 mhi 2)).trans
    exact Nat.pow_le_pow_right (by decide) (by change _ ≤ 2*m+3;omega)
  have big : C^h < b := by
    by_contra! small
    have bz:=small.trans (pow2 hc h)
    have rhs:=ab.trans (mul2 (show 9 ≤ 2^4 by decide) (pow2 bz 2))
    have q: t ≤ 4+h*h*2 := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp rhs
    change t ≤ 4+(2*m+3)*(2*m+3)*2 at q
    change 2^m ≤ t+1 at mlo
    nlinarith only [grow,mlo,q,m64,show 0 ≤ m^2 by omega]
  have hz : 4 ≤ h := by change 4 ≤ 2*m+3;omega
  have c0 : 0 < C := Nat.mul_pos (by decide : 0 < 2) (pow_pos tpos _ )
  have pc : C^4 ≤ C^h := Nat.pow_le_pow_right c0 hz
  have t2:=Nat.le_self_pow (by decide : 2≠0) T
  have x : 16*T^2 ≤ C^4 := by
    dsimp [C];rw [mul_pow,←pow_mul]
    exact Nat.mul_le_mul_left 16 (Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 2*4))
  have sb:=x.trans_lt (pc.trans_lt big)
  exact ⟨hc,big,sb,by omega,by omega,by omega,by omega⟩

open ShortRelation Geometry
theorem geometric_ray_bound {p q a b : ℕ} {ε : ℝ} (hp:p.Prime) (hq:q.Prime) (pq:p < q)
    (ha:0 < a) (bb:3 ≤ b) (he:0 < ε) (qa:q ≤ a+1)
    (ep:(p:ℝ)^ε=((a:ℝ)+1)/a) (eq:(q:ℝ)^ε=((b:ℝ)+1)/b)
    (dep:∃ i j k l : ℤ, (i≠0 ∨ j≠0) ∧ (jump a)^i*(jump b)^j=(p:ℚ)^k*(q:ℚ)^l) :
    Nat.log 2 (a+1) < 2^16 ∨ p ≤ 16*(Nat.log 2 (a+1)+1)^2 ∨ p ≤ 2^35 ∨
      ∃ F A:ℕ,0 < F ∧ A=Nat.log 2 p ∧ F*A ≤ Nat.log 2 (a+1)+2 ∧ p ≤ 12*F^2*(Nat.log 2 (a+1)+1)+2*F := by
  by_contra! no
  obtain ⟨big,ptSmall,pg0,fail⟩:=no
  let t:=Nat.log 2 (a+1)
  let T:=t+1
  let C:=2*T^2
  have tp:0 < T := Nat.succ_pos _
  have hb:0 < b := by omega
  obtain ⟨ba,_,up⟩:=necessary_power_window hp.pos pq ha hb he ep eq
  obtain ⟨ab,ab'⟩:=level_sizes hp bb ba qa up
  change a+1 ≤ 3*b*(T+2) at ab'
  obtain ⟨cap,huge,offsmall,wide,bl,_,_⟩:=large_numbers_geo (t:=t) (p:=2^36+1024*(t+1)^3) big
    ((Nat.pow_log_le_self 2 (show a+1≠0 by omega)).trans ab) (by omega) (by omega) (by omega)
  change 16*T^2 < b at offsmall
  change 8*T ≤ b at wide
  change 3*(T+2) < b at bl
  have op:16*T^2 < p:=ptSmall
  have cp:C < p := by dsimp [C];omega
  obtain ⟨i,j,k,l,nz,hi,hj,hk,hl,rel⟩:=short_relation hp hq pq.ne hb ba.le dep
  have bal:=ThresholdSupport.balance_of_relation hp hq ha hb (show
    (ThresholdSupport.jump a)^i*(ThresholdSupport.jump b)^j=(p:ℚ)^k*(q:ℚ)^l from rel)
  have nz2 {n:ℕ} (hn:0 < n) : ThresholdSupport.delta 2 n≠0 := by
    rw [←ThresholdSupport.delta_jump Nat.prime_two hn]
    apply neighbor_nonzero Nat.prime_two hn
    rcases Nat.even_or_odd n with h|h
    · exact dvd_mul_of_dvd_left h.two_dvd _
    · exact dvd_mul_of_dvd_right h.add_one.two_dvd _
  have bal2:=bal 2 Nat.prime_two (by omega) (by omega)
  have inz:i≠0 := by
    intro e
    simp only [e,zero_mul,zero_add] at bal2
    exact (mul_ne_zero (nz.resolve_left (not_not.mpr e)) (nz2 hb)) bal2
  have jnz:j≠0 := by
    intro e
    simp only [e,zero_mul,add_zero] at bal2
    exact (mul_ne_zero inz (nz2 ha)) bal2
  have pair:=ThresholdSupport.paired_powers ha hb bal
  have pair' : ThresholdSupport.Match i.natAbs j.natAbs (ThresholdSupport.strip p q a)
      (ThresholdSupport.strip p q (a+1)) (ThresholdSupport.strip p q b) (ThresholdSupport.strip p q (b+1)) := by
    rcases pair with ⟨u,v⟩|⟨u,v⟩
    · exact Or.inl ⟨v,u⟩
    · exact Or.inr ⟨v,u⟩
  have cover {n:ℕ} (d:p∣n ∨ p∣n+1 ∨ q∣n ∨ q∣n+1) : ∃ s ≤ 1, ThresholdSupport.touched p q (n+s) := by
    rcases d with h|h|h|h
    · exact ⟨0,by decide,Or.inl (by simpa using h)⟩
    · exact ⟨1,by decide,Or.inl h⟩
    · exact ⟨0,by decide,Or.inr (by simpa using h)⟩
    · exact ⟨1,by decide,Or.inr h⟩
  have top:=cover (ThresholdSupport.larger_covered ba hb inz jnz bal)
  have small:a+1 < b^2 := by
    have z:=Nat.mul_lt_mul_of_pos_left bl hb
    nlinarith only [ab',z]
  have bot:=cover (ThresholdSupport.smaller_covered ba hb small inz jnz bal)
  have nzb:=nonzero_base hp hq pq.ne ha hb he ep eq nz rel
  have cost:=relation_log_bound hp hq ba.le hb rel
  have cost' : (b:ℝ)*|(k:ℝ)*Real.log p+(l:ℝ)*Real.log q| ≤ 2*T := by
    have ir : (i.natAbs:ℝ) ≤ t := by exact_mod_cast hi
    have jr : (j.natAbs:ℝ) ≤ t := by exact_mod_cast hj
    dsimp only [T];push_cast;linarith
  obtain ⟨kp,lp,absCost⟩:=abs_price hp hq nzb tp wide cost'
  obtain ⟨touchP,touchQ⟩:=incidence_of_nonzero hp hq pq.ne ha hb (Int.natAbs_pos.mp kp) (Int.natAbs_pos.mp lp) rel
  have relax : 2*t^2 ≤ C := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (Nat.le_succ t) 2)
  have kc:=hk.trans relax
  have lc:=hl.trans relax
  let S:=Real.log q/Real.log p
  have pr : 1/2 ≤ Real.log p := by
    have z:=Real.log_le_log (by norm_num : (0:ℝ) < 2) (by exact_mod_cast hp.two_le : (2:ℝ) ≤ p)
    linarith [Real.log_two_gt_d9]
  have qr : Real.log q ≤ (T:ℝ) := by
    have bq:q ≤ 2^T:=qa.trans (Nat.lt_pow_succ_log_self (by decide) (a+1)).le
    have g:=Real.log_le_log (by exact_mod_cast hq.pos : 0 < (q:ℝ)) (by exact_mod_cast bq : (q:ℝ) ≤ (2:ℝ)^T)
    rw [Real.log_pow] at g
    nlinarith only [g,mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (Nat.cast_nonneg (α:=ℝ) T),Nat.cast_nonneg (α:=ℝ) T]
  have slope:S*Real.log p=Real.log q:=div_mul_cancel₀ _ (by linarith)
  have logs:=OddRay.log_ratio_of_ties (by exact_mod_cast hp.one_lt) (by exact_mod_cast hq.pos)
    (by exact_mod_cast ha) (by exact_mod_cast hb) ep eq
  obtain ⟨cen,err⟩:=centered_error (by exact_mod_cast hb) (by exact_mod_cast ba) logs
  have off (s u:ℕ) (hs:s ≤ 1) (hu:u ≤ 1) :
      |(↑(k.natAbs*(b+u)):ℝ)-(l.natAbs*(a+s):ℕ)| ≤ ((16*T^2:ℕ):ℝ) := by
    push_cast
    simpa only [Nat.cast_mul,Nat.cast_add] using offset_bound hb tp pr qr slope hs hu (by omega) kc lc absCost cen err
  have hit (r:ℕ) (rr:r=p ∨ r=q) (s:ℕ) (hs:s ≤ 1) (u:ℕ) (hu:u ≤ 1)
      (ar:r∣a+s) (br:r∣b+u) : k.natAbs*(b+u)=l.natAbs*(a+s) := by
    exact common_multiple_equal (by rcases rr with rfl|rfl <;> omega : 16*T^2 < r)
      (dvd_mul_of_dvd_right br _) (dvd_mul_of_dvd_right ar _) (off s u hs hu)
  obtain ⟨s,hs,u,hu,dv⟩:=ThresholdSupport.force_ray hp hq pq ba hb (Int.natAbs_pos.mpr inz)
    (Int.natAbs_pos.mpr jnz) kp lp kc lc cp cap huge pair' top bot hit
  have matchK:=common_multiple_equal (show 16*T^2 < b+u by omega) (dvd_mul_left (b+u) k.natAbs)
    (dvd_mul_of_dvd_right dv l.natAbs) (off s u hs hu)
  obtain ⟨F,hF⟩:=dv
  have ray:a+s=F*(b+u):=hF.trans (Nat.mul_comm ..)
  have fp:0 < F := Nat.pos_of_mul_pos_left (show 0 < (b+u)*F by rw [←hF];omega)
  have KL:k.natAbs=l.natAbs*F := by
    rw [ray,←mul_assoc] at matchK
    exact Nat.eq_of_mul_eq_mul_right (by omega) matchK
  have fc:F ≤ 9*T := by
    have less:=Nat.mul_le_mul_right F (show b ≤ b+u by omega)
    have w:b*F ≤ b*(3*(T+2)):=by nlinarith only [less,hF,ab',hs]
    have h:=Nat.le_of_mul_le_mul_left w hb
    omega
  have one : (1:ℝ) ≤ l.natAbs := by exact_mod_cast lp
  have costF:(b:ℝ)*|(F:ℝ)*Real.log p-Real.log q| ≤ 2*T := by
    rw [KL,Nat.cast_mul,mul_assoc,←mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)] at absCost
    have e:=mul_le_mul_of_nonneg_right one (abs_nonneg ((F:ℝ)*Real.log p-Real.log q))
    rw [one_mul] at e
    exact (mul_le_mul_of_nonneg_left e (Nat.cast_nonneg _)).trans absCost
  obtain ⟨high,low⟩:=distance_bounds hp.two_le hq.pos tp ba fp hs hu ray wide pr qr slope cen err costF
  obtain ⟨x,xm,j,jp,e,ee,jq⟩:=endpoint_multiple hb ba fp hs hu ray touchQ
  obtain ⟨z,zm,m,mp,f,ff,pm⟩:=endpoint_multiple hb ba fp hs hu ray touchP
  have res:=prime_cap_refined hp.two_le fp tp (by omega : 4 ≤ b) hu fc (by omega : 0 < x)
    (by omega : 0 < z) (by omega : x ≤ F) (by omega : z ≤ F) ee ff jq pm high low
  have reg:=res.resolve_left (by omega)
  let A:=Nat.log 2 p
  have pa:2^A ≤ p:=Nat.pow_log_le_self 2 hp.ne_zero
  have lg:=Real.log_le_log (show 0 < (2:ℝ)^A by positivity) (by exact_mod_cast pa : (2:ℝ)^A ≤ p)
  rw [Real.log_pow] at lg
  have qT:q ≤ 2^T:=qa.trans (Nat.lt_pow_succ_log_self (by decide) (a+1)).le
  have lgq:=Real.log_le_log (show 0 < (q:ℝ) by exact_mod_cast hq.pos) (by exact_mod_cast qT : (q:ℝ) ≤ 2^T)
  rw [Real.log_pow] at lgq
  have err:|(F:ℝ)*Real.log p-Real.log q| ≤ 1/2:=by
    by_contra! high
    have mul:=mul_lt_mul_of_pos_left high (show 0 < (b:ℝ) by exact_mod_cast hb)
    have wideR:8*(T:ℝ) ≤ b:=by exact_mod_cast wide
    linarith only [mul,costF,wideR,show 0 ≤ (T:ℝ) by positivity]
  have capF:F*A ≤ T+1:=by
    by_contra! bad
    have lim:(T:ℝ)+2 ≤ F*A:=by exact_mod_cast bad
    have s1:=mul_le_mul_of_nonneg_right lim (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))
    have s2:=mul_le_mul_of_nonneg_left lg (Nat.cast_nonneg (α:=ℝ) F)
    nlinarith only [s1,s2,lgq,le_abs_self ((F:ℝ)*Real.log p-Real.log q),err,Real.log_two_gt_d9]
  exact (fail F A fp rfl capF).not_ge reg
end CollisionMeasure
end

section
namespace CollisionMeasure
open HermiteGap Geometry ShortRelation
theorem prime_ceiling {p q a b H P:ℕ} {ε:ℝ}
    (hp:p.Prime) (hq:q.Prime) (pq:p < q) (ha:0 < a) (bb:3 ≤ b) (he:0 < ε) (qa:q ≤ a+1)
    (ep:(p:ℝ)^ε=((a:ℝ)+1)/a) (eq:(q:ℝ)^ε=((b:ℝ)+1)/b)
    (dep:∃ i j k l:ℤ,(i≠0 ∨ j≠0) ∧ (jump a)^i*(jump b)^j=(p:ℚ)^k*(q:ℚ)^l)
    (tall:2^16 ≤ Nat.log 2 (a+1)) (hb:Nat.log 2 (a+1)+1 ≤ 2^H)
    (hh:35 ≤ P) (ss:4+H*2 ≤ P) (pp:0 < P)
    (num:12*((2^H+1)/P)^2*2^H+2*((2^H+1)/P) ≤ 2^P):p ≤ 2^P:=by
  have g:=(geometric_ray_bound hp hq pq ha bb he qa ep eq dep).resolve_left tall.not_gt
  rcases g with small|sm|⟨F,A,_,ar,fa,cap⟩
  · exact small.trans ((mul2 (show 16 ≤ 2^4 by decide) (pow2 hb 2)).trans (Nat.pow_le_pow_right (by decide) ss))
  · exact sm.trans (Nat.pow_le_pow_right (by decide) hh)
  · by_contra! high
    have pa:P ≤ A:=ar ▸ Nat.le_log_of_pow_le (by decide) high.le
    have fl:F ≤ (2^H+1)/P:=(Nat.le_div_iff_mul_le pp).mpr ((Nat.mul_le_mul_left F pa).trans (fa.trans (by omega)))
    exact high.not_ge (cap.trans ((Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul_left 12 (Nat.pow_le_pow_left fl 2)) hb) (Nat.mul_le_mul_left 2 fl)).trans num))
end CollisionMeasure
end

section
namespace CollisionMeasure
open HermiteGap ShortRelation Geometry
theorem refined_height {p q a b:ℕ} {ε:ℝ}
    (hp:p.Prime) (hq:q.Prime) (pq:p < q) (ha:0 < a) (b3:3 ≤ b) (qa:q ≤ a+1) (he:0 < ε)
    (ep:(p:ℝ)^ε=((a:ℝ)+1)/a) (eq:(q:ℝ)^ε=((b:ℝ)+1)/b)
    (dep:∃ i j k l:ℤ,(i≠0 ∨ j≠0) ∧ (jump a)^i*(jump b)^j=(p:ℚ)^k*(q:ℚ)^l):
    Nat.log 2 (a+1) ≤ 661026:=by
  let t:=Nat.log 2 (a+1)
  have start:=narrow_height hp hq pq ha b3 qa he ep eq dep
  change t ≤ 7244674 at start
  change t ≤ 661026
  by_cases small:t < 2^16
  · omega
  have ht0:t+1 ≤ 2^23:=by omega
  have p0:p ≤ 2^61:=prime_ceiling hp hq pq ha b3 he qa ep eq dep (by omega) ht0 (by decide) (by decide) (by decide) (by decide +kernel)
  have out0:t ≤ 1005434:=by
    by_cases upper0:p ≤ 2^4
    · have out:=fine_step (H:=23) (B:=0) hp hq pq ha b3 he qa ep eq dep (show FineMesh 74 1 4 28 21 4 1 3058 155 52096 709 70 71 148 135 32 0 122488 10201 by decide +kernel) hp.two_le upper0 (by decide) (by decide) ht0
      change t ≤ 132837 at out
      omega
    by_cases upper1:p ≤ 2^8
    · have out:=fine_step (H:=23) (B:=2) hp hq pq ha b3 he qa ep eq dep (show FineMesh 70 4 8 27 35 7 5 2905 153 49849 709 82 83 159 147 45 37 172286 16921 by decide +kernel) (by omega : 2^4 ≤ p) upper1 (by decide) (by decide) ht0
      change t ≤ 189355 at out
      omega
    by_cases upper2:p ≤ 2^12
    · have out:=fine_step (H:=23) (B:=3) hp hq pq ha b3 he qa ep eq dep (show FineMesh 68 8 12 30 46 10 11 3369 158 56630 709 88 89 167 153 54 55 237792 24934 by decide +kernel) (by omega : 2^8 ≤ p) upper2 (by decide) (by decide) ht0
      change t ≤ 262874 at out
      omega
    by_cases upper3:p ≤ 2^16
    · have out:=fine_step (H:=23) (B:=3) hp hq pq ha b3 he qa ep eq dep (show FineMesh 68 12 16 30 59 13 16 3369 158 56630 709 94 95 173 159 60 64 299684 32350 by decide +kernel) (by omega : 2^12 ≤ p) upper3 (by decide) (by decide) ht0
      change t ≤ 332182 at out
      omega
    by_cases upper4:p ≤ 2^24
    · have out:=fine_step (H:=23) (B:=4) hp hq pq ha b3 he qa ep eq dep (show FineMesh 66 16 24 29 80 18 22 3212 157 54357 709 101 102 179 166 67 71 390485 43187 by decide +kernel) (by omega : 2^16 ≤ p) upper4 (by decide) (by decide) ht0
      change t ≤ 433820 at out
      omega
    by_cases upper5:p ≤ 2^32
    · have out:=fine_step (H:=23) (B:=4) hp hq pq ha b3 he qa ep eq dep (show FineMesh 66 24 32 28 113 24 33 3058 155 52096 709 109 110 187 174 74 80 529377 59893 by decide +kernel) (by omega : 2^24 ≤ p) upper5 (by decide) (by decide) ht0
      change t ≤ 589418 at out
      omega
    by_cases upper6:p ≤ 2^40
    · have out:=fine_step (H:=23) (B:=5) hp hq pq ha b3 he qa ep eq dep (show FineMesh 64 32 40 28 128 29 44 3058 155 52096 709 112 112 189 176 78 87 581728 68459 by decide +kernel) (by omega : 2^32 ≤ p) upper6 (by decide) (by decide) ht0
      change t ≤ 650335 at out
      omega
    by_cases upper7:p ≤ 2^48
    · have out:=fine_step (H:=23) (B:=5) hp hq pq ha b3 he qa ep eq dep (show FineMesh 64 40 48 28 159 35 55 3058 155 52096 709 117 118 194 182 83 92 722616 85785 by decide +kernel) (by omega : 2^40 ≤ p) upper7 (by decide) (by decide) ht0
      change t ≤ 808549 at out
      omega
    by_cases upper8:p ≤ 2^52
    · have out:=fine_step (H:=23) (B:=5) hp hq pq ha b3 he qa ep eq dep (show FineMesh 64 48 52 27 174 38 66 2905 153 49849 709 119 120 196 184 84 96 753149 91200 by decide +kernel) (by omega : 2^48 ≤ p) upper8 (by decide) (by decide) ht0
      change t ≤ 844497 at out
      omega
    by_cases upper9:p ≤ 2^56
    · have out:=fine_step (H:=23) (B:=5) hp hq pq ha b3 he qa ep eq dep (show FineMesh 64 52 56 27 190 41 71 2905 153 49849 709 121 122 198 186 86 98 822404 99944 by decide +kernel) (by omega : 2^52 ≤ p) upper9 (by decide) (by decide) ht0
      change t ≤ 922496 at out
      omega
    have out:=fine_step (H:=23) (B:=5) hp hq pq ha b3 he qa ep eq dep (show FineMesh 64 56 61 27 207 44 77 2905 153 49849 709 123 124 200 188 88 100 895987 109299 by decide +kernel) (by omega : 2^56 ≤ p) p0 (by decide) (by decide) ht0
    change t ≤ 1005434 at out
    omega
  have ht1:t+1 ≤ 2^20:=by omega
  have p1:p ≤ 2^53:=prime_ceiling hp hq pq ha b3 he qa ep eq dep (by omega) ht1 (by decide) (by decide) (by decide) (by decide +kernel)
  have out1:t ≤ 661026:=by
    by_cases upper0:p ≤ 2^4
    · have out:=fine_step (H:=20) (B:=0) hp hq pq ha b3 he qa ep eq dep (show FineMesh 65 1 4 29 16 4 1 3212 157 54357 709 64 64 142 128 32 0 93873 8060 by decide +kernel) hp.two_le upper0 (by decide) (by decide) ht1
      change t ≤ 102063 at out
      omega
    by_cases upper1:p ≤ 2^8
    · have out:=fine_step (H:=20) (B:=2) hp hq pq ha b3 he qa ep eq dep (show FineMesh 61 4 8 28 27 7 5 3058 155 52096 709 76 77 153 141 45 37 133293 13544 by decide +kernel) (by omega : 2^4 ≤ p) upper1 (by decide) (by decide) ht1
      change t ≤ 146967 at out
      omega
    by_cases upper2:p ≤ 2^12
    · have out:=fine_step (H:=20) (B:=3) hp hq pq ha b3 he qa ep eq dep (show FineMesh 59 8 12 27 40 10 11 2905 153 49849 709 85 86 162 150 54 55 180698 19774 by decide +kernel) (by omega : 2^8 ≤ p) upper2 (by decide) (by decide) ht1
      change t ≤ 200602 at out
      omega
    by_cases upper3:p ≤ 2^16
    · have out:=fine_step (H:=20) (B:=3) hp hq pq ha b3 he qa ep eq dep (show FineMesh 59 12 16 27 52 13 16 2905 153 49849 709 91 92 168 156 60 64 230695 26026 by decide +kernel) (by omega : 2^12 ≤ p) upper3 (by decide) (by decide) ht1
      change t ≤ 256851 at out
      omega
    by_cases upper4:p ≤ 2^24
    · have out:=fine_step (H:=20) (B:=4) hp hq pq ha b3 he qa ep eq dep (show FineMesh 57 16 24 27 67 18 22 2905 153 49849 709 97 98 174 162 67 71 295433 34092 by decide +kernel) (by omega : 2^16 ≤ p) upper4 (by decide) (by decide) ht1
      change t ≤ 329655 at out
      omega
    by_cases upper5:p ≤ 2^32
    · have out:=fine_step (H:=20) (B:=4) hp hq pq ha b3 he qa ep eq dep (show FineMesh 57 24 32 26 95 24 33 2754 152 47615 709 105 106 181 170 74 80 398442 47393 by decide +kernel) (by omega : 2^24 ≤ p) upper5 (by decide) (by decide) ht1
      change t ≤ 445965 at out
      omega
    by_cases upper6:p ≤ 2^40
    · have out:=fine_step (H:=20) (B:=5) hp hq pq ha b3 he qa ep eq dep (show FineMesh 55 32 40 26 108 29 44 2754 152 47615 709 108 109 184 173 78 87 441734 54403 by decide +kernel) (by omega : 2^32 ≤ p) upper6 (by decide) (by decide) ht1
      change t ≤ 496267 at out
      omega
    by_cases upper7:p ≤ 2^48
    · have out:=fine_step (H:=20) (B:=5) hp hq pq ha b3 he qa ep eq dep (show FineMesh 55 40 48 25 140 35 55 2604 150 45395 709 114 115 189 179 83 92 550594 68832 by decide +kernel) (by omega : 2^40 ≤ p) upper7 (by decide) (by decide) ht1
      change t ≤ 619556 at out
      omega
    by_cases upper8:p ≤ 2^52
    · have out:=fine_step (H:=20) (B:=5) hp hq pq ha b3 he qa ep eq dep (show FineMesh 55 48 52 25 146 38 66 2604 150 45395 709 115 116 190 180 84 96 563241 71976 by decide +kernel) (by omega : 2^48 ≤ p) upper8 (by decide) (by decide) ht1
      change t ≤ 635347 at out
      omega
    have out:=fine_step (H:=20) (B:=5) hp hq pq ha b3 he qa ep eq dep (show FineMesh 55 52 53 24 159 39 71 2456 148 43190 709 117 118 191 182 85 98 585041 75855 by decide +kernel) (by omega : 2^52 ≤ p) p1 (by decide) (by decide) ht1
    change t ≤ 661026 at out
    omega
  exact out1
end CollisionMeasure
end

section
namespace ThresholdDigits

private def bits (P:ℕ) : ℕ→ℕ→ℕ
  | 0,_ => 0
  | k+1,x =>
    if x*x < 2*P*P then bits P k (x*x/P)
    else 2^k+bits P k (x*x/(2*P))

theorem rounding {P x:ℕ} {z:ℝ} (pp:0 < P) (xl:P ≤ x) (lo:(x:ℝ) ≤ P*z) (hi:(P:ℝ)*z ≤ x+1) :
    Real.log (x/(P:ℝ)) ≤ Real.log z ∧ Real.log z ≤ Real.log (x/(P:ℝ))+1/P := by
  have pr:0 < (P:ℝ):=by exact_mod_cast pp
  have xr:0 < (x:ℝ):=by exact_mod_cast (pp.trans_le xl)
  have v:x/(P:ℝ) ≤ z := (div_le_iff₀ pr).mpr (by linarith)
  have xo:=div_pos xr pr
  have zp:=xo.trans_le v
  refine ⟨Real.log_le_log xo v,?_⟩
  have h:=Real.log_le_sub_one_of_pos (div_pos zp xo)
  rw [Real.log_div zp.ne' xo.ne'] at h
  have e:z/(x/(P:ℝ)) ≤ 1+1/(x:ℝ) := by
    apply (div_le_iff₀ xo).mpr
    field_simp
    linarith only [hi]
  have r:=one_div_le_one_div_of_le pr (by exact_mod_cast xl : (P:ℝ) ≤ x)
  linarith

theorem bit_bounds {P:ℕ} (pp:0 < P) (k x:ℕ) (xl:P ≤ x) (xh:x < 2*P) :
    (bits P k x:ℝ)*Real.log 2 ≤ (2:ℝ)^k*Real.log (x/(P:ℝ)) ∧
    (2:ℝ)^k*Real.log (x/(P:ℝ)) ≤ ((bits P k x:ℝ)+1)*Real.log 2+((2:ℝ)^k-1)/P := by
  induction k generalizing x with
  | zero =>
    simp only [bits,Nat.cast_zero,zero_mul,pow_zero,one_mul,zero_add,sub_self,zero_div,add_zero]
    have pr:0 < (P:ℝ) := by exact_mod_cast pp
    exact ⟨Real.log_nonneg ((one_le_div pr).mpr (by exact_mod_cast xl)),Real.log_le_log
      (div_pos (by exact_mod_cast (pp.trans_le xl)) pr) ((div_le_iff₀ pr).mpr (by exact_mod_cast xh.le))⟩
  | succ k ih =>
    have pr:0 < (P:ℝ):=by exact_mod_cast pp
    have xr:0 < (x:ℝ):=by exact_mod_cast pp.trans_le xl
    have step (d c y:ℕ) (dp:0 < d) (yl:P ≤ y) (yh:y < 2*P) (yc:y=x*x/(d*P))
        (dl:Real.log (d:ℝ)=(c:ℝ)*Real.log 2)
        (bc:bits P (k+1) x=2^k*c+bits P k y) :
        (bits P (k+1) x:ℝ)*Real.log 2 ≤ (2:ℝ)^(k+1)*Real.log (x/(P:ℝ)) ∧
        (2:ℝ)^(k+1)*Real.log (x/(P:ℝ)) ≤ ((bits P (k+1) x:ℝ)+1)*Real.log 2+((2:ℝ)^(k+1)-1)/P := by
      have dP:=Nat.mul_pos dp pp
      have lb:y*(d*P) ≤ x*x := yc ▸ Nat.div_mul_le_self .. 
      have ub:x*x < (y+1)*(d*P):= (Nat.div_lt_iff_lt_mul dP).mp (by rw [←yc];omega)
      have dr:0 < (d:ℝ):=by exact_mod_cast dp
      have lo:(y:ℝ) ≤ P*((x/(P:ℝ))^2/d) := by
        field_simp
        nlinarith only [show (y:ℝ)*(d*P) ≤ x*x by exact_mod_cast lb]
      have hi:(P:ℝ)*((x/(P:ℝ))^2/d) ≤ y+1 := by
        field_simp
        nlinarith only [show (x:ℝ)*x ≤ (y+1)*(d*P) by exact_mod_cast ub.le]
      have h:=rounding pp yl lo hi
      rw [Real.log_div (pow_ne_zero _ (div_pos xr pr).ne') dr.ne',Real.log_pow,dl] at h
      obtain ⟨ll,hh⟩:=ih y yl yh
      have L:=mul_le_mul_of_nonneg_left h.1 (show 0 ≤ (2:ℝ)^k by positivity)
      have H:=mul_le_mul_of_nonneg_left h.2 (show 0 ≤ (2:ℝ)^k by positivity)
      rw [bc,pow_succ];push_cast
      norm_num only [Nat.cast_ofNat] at H L
      simp only [div_eq_mul_inv,one_mul] at ll L hh H ⊢
      constructor <;> linarith only [L,H,ll,hh]
    by_cases small:x*x < 2*P*P
    · let y:=x*x/P
      have yl:P ≤ y := (Nat.le_div_iff_mul_le pp).mpr (Nat.mul_le_mul xl xl)
      have yh:y < 2*P := (Nat.div_lt_iff_lt_mul pp).mpr small
      exact step 1 0 y (by decide) yl yh (by simp [y]) (by simp) (by simp [bits,small,y])
    · let y:=x*x/(2*P)
      have dp:0 < 2*P:=by omega
      have yl:P ≤ y := (Nat.le_div_iff_mul_le dp).mpr (by simpa [Nat.mul_comm P (2*P)] using le_of_not_gt small)
      have yh:y < 2*P := (Nat.div_lt_iff_lt_mul dp).mpr (Nat.mul_lt_mul_of_lt_of_le xh xh.le (by omega))
      exact step 2 1 y (by decide) yl yh rfl (by simp) (by simp [bits,small,y])
end ThresholdDigits
end

section
namespace ThresholdDigits
private def packet (k u v e:ℕ) : ℕ :=
  let R:=2^k
  let P:=4*R
  R*e+bits P k (P*u/(v*2^e))
theorem packet_bound {u v e:ℕ} (k:ℕ) (vp:0 < v) (lo:v*2^e ≤ u) (hi:u < 2*(v*2^e)) :
    let H:=(packet k u v e:ℝ)
    let L:=Real.log 2
    H*L ≤ (2:ℝ)^k*Real.log (u/(v:ℝ)) ∧ (2:ℝ)^k*Real.log (u/(v:ℝ)) ≤ (H+3)*L := by
  intro H L
  let R:=2^k
  let P:=4*R
  let D:=v*2^e
  let x:=P*u/D
  have Rp:0 < R:=Nat.two_pow_pos k
  have Pp:0 < P:=by dsimp [P];omega
  have Dp:0 < D:=Nat.mul_pos vp (Nat.two_pow_pos e)
  have xl:P ≤ x:=(Nat.le_div_iff_mul_le Dp).mpr (Nat.mul_le_mul_left P lo)
  have xh:x < 2*P:= (Nat.div_lt_iff_lt_mul Dp).mpr (by
    have z:=Nat.mul_lt_mul_of_pos_left hi Pp
    change P*u < 2*P*D
    change P*u < P*(2*D) at z
    nlinarith only [z])
  have lb:=Nat.div_mul_le_self (P*u) D
  have ub:P*u < (x+1)*D:=(Nat.div_lt_iff_lt_mul Dp).mp (Nat.lt_succ_self x)
  have dr:0 < (D:ℝ):=by exact_mod_cast Dp
  have lo':(x:ℝ) ≤ P*(u/(D:ℝ)):=by
    rw [←mul_div_assoc];apply (le_div_iff₀ dr).mpr;exact_mod_cast lb
  have hi':(P:ℝ)*(u/(D:ℝ)) ≤ x+1:=by
    rw [←mul_div_assoc];apply (div_le_iff₀ dr).mpr;exact_mod_cast ub.le
  have rd:=rounding Pp xl lo' hi'
  obtain ⟨bl,bh⟩:=bit_bounds Pp k x xl xh
  have powR : (2:ℝ)^k=(R:ℝ):=by simp [R]
  rw [powR] at bl bh ⊢
  have rn : 0 < (R:ℝ):=by exact_mod_cast Rp
  have pn:0 < (P:ℝ):=by exact_mod_cast Pp
  have vv:0 < (v:ℝ):=by exact_mod_cast vp
  have uu:0 < (u:ℝ):=by exact_mod_cast (Dp.trans_le lo)
  have logcut : Real.log (u/(v:ℝ))=Real.log (u/(D:ℝ))+e*L := by
    dsimp [D,L];push_cast
    rw [Real.log_div uu.ne' vv.ne',Real.log_div uu.ne' (by positivity),Real.log_mul vv.ne' (by positivity),Real.log_pow]
    ring
  have Hdef : H=R*e+(bits P k x:ℝ) := by simp [H,packet,R,P,x,D]
  have rlo:=mul_le_mul_of_nonneg_left rd.1 rn.le
  have rhi:=mul_le_mul_of_nonneg_left rd.2 rn.le
  have rat : (R:ℝ)/P=1/4 := by dsimp [P];push_cast;field_simp
  have re : ((R:ℝ)-1)/P ≤ (R:ℝ)/P:=(div_le_div_iff_of_pos_right pn).mpr (by linarith)
  have rr : (R:ℝ)*(1/P)=1/4:=by simpa only [one_div,div_eq_mul_inv,one_mul] using rat
  have hL:1/2 ≤ L:=by dsimp [L];linarith [Real.log_two_gt_d9]
  rw [logcut,Hdef]
  change _*L ≤ _ ∧ _ ≤ (_+3)*L
  change _*L ≤ _ at bl
  change _ ≤ (_+1)*L+_ at bh
  constructor <;> linarith only [rlo,rhi,bh,bl,re,rat,rr,hL]
end ThresholdDigits
end

section
namespace ThresholdDigits

private def accumulate (P:ℕ) : ℕ→ℕ→ℕ→ℕ
  | 0,_,z => z
  | k+1,x,z =>
    let h:=x*x/P
    if h < 2*P then accumulate P k h (2*z)
    else accumulate P k (h/2) (2*z+1)

theorem accumulate_eq (P k x z:ℕ) (pp:0 < P) : accumulate P k x z=2^k*z+bits P k x := by
  induction k generalizing x z with
  | zero => simp [accumulate,bits]
  | succ k ih =>
    simp only [accumulate,bits,Nat.div_lt_iff_lt_mul pp]
    split <;> rename_i e
    · rw [ih];ring
    · rw [ih,Nat.div_div_eq_div_mul,Nat.mul_comm P 2];ring

private def digits (k u v e:ℕ) : ℕ :=
  let R:=2^k
  let P:=4*R
  R*e+accumulate P k (P*u/(v*2^e)) 0
private def integerDigits (k u:ℕ) := digits k u 1 (Nat.log 2 u)
private noncomputable def scaled (k:ℕ) (x:ℝ) := (2:ℝ)^k*Real.log x/Real.log 2

theorem digits_valid {u v e:ℕ} (k:ℕ) (vp:0 < v) (lo:v*2^e ≤ u) (hi:u < 2*(v*2^e)) :
    (digits k u v e:ℝ) ≤ scaled k (u/(v:ℝ)) ∧ scaled k (u/(v:ℝ)) ≤ (digits k u v e+3:ℕ) := by
  have pp:0 < 4*2^k := by positivity
  have val:digits k u v e=packet k u v e := by simp [digits,packet,accumulate_eq _ _ _ _ pp]
  have cert:=packet_bound k vp lo hi
  rw [val];dsimp only [scaled];push_cast
  have L:=Real.log_pos (by norm_num : (1:ℝ) < 2)
  exact ⟨(le_div_iff₀ L).mpr cert.1,(div_le_iff₀ L).mpr cert.2⟩

theorem integer_valid (k:ℕ) {u:ℕ} (up:0 < u) :
    (integerDigits k u:ℝ) ≤ scaled k u ∧ scaled k u ≤ (integerDigits k u+3:ℕ) := by
  have hi:=Nat.lt_pow_succ_log_self (by decide : 1 < 2) u
  rw [pow_succ,mul_comm _ 2] at hi
  simpa [integerDigits] using digits_valid (e:=Nat.log 2 u) k (by decide : 0 < 1)
    (by simpa using Nat.pow_log_le_self 2 up.ne') (by simpa using hi)

private def priceCheck (k p a N:ℕ) : Bool :=
  let R:=2^k
  let j:=digits k (a+1) a 0
  decide ((integerDigits k N+3)*(j+3) < R*integerDigits k p ∧
    R*(integerDigits k p+3) < integerDigits k (N+1)*j)

theorem excludes {p q a k N:ℕ} {ε:ℝ} (hp:0 < p) (hq:0 < q) (ha:1 < a) (np:0 < N)
    (ep:(p:ℝ)^ε=((a:ℝ)+1)/a) (eq:(q:ℝ)^ε=2) (cert:priceCheck k p a N=true) : False := by
  let R:ℝ:=2^k
  let J:ℝ:=((a:ℝ)+1)/a
  let L:=Real.log 2
  have Lp:0 < L:=Real.log_pos (by norm_num)
  have mono {x y:ℕ} (xp:0 < x) (xy:x ≤ y) : scaled k x ≤ scaled k y := by
    dsimp only [scaled]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.log_le_log (by exact_mod_cast xp) (by exact_mod_cast xy)) (by positivity)) Lp.le
  have e1:=congrArg Real.log ep
  have e2:=congrArg Real.log eq
  rw [Real.log_rpow (by exact_mod_cast hp)] at e1
  rw [Real.log_rpow (by exact_mod_cast hq)] at e2
  change ε*Real.log (p:ℝ)=Real.log J at e1
  change ε*Real.log (q:ℝ)=L at e2
  have tie:scaled k q*scaled k J=R*scaled k p := by
    change (R*Real.log (q:ℝ)/L)*(R*Real.log J/L)=R*(R*Real.log (p:ℝ)/L)
    field_simp
    rw [←e1,←e2]
    ring
  have jp:=digits_valid (e:=0) k (by omega : 0 < a) (by simp) (by simp;omega : a+1 < 2*(a*2^0))
  change (digits k (a+1) a 0:ℝ) ≤ scaled k ((a+1:ℕ)/(a:ℝ)) ∧ _ at jp
  push_cast at jp
  change (digits k (a+1) a 0:ℝ) ≤ scaled k J ∧ scaled k J ≤ (digits k (a+1) a 0:ℝ)+3 at jp
  have pb:=integer_valid k hp
  have nb:=integer_valid k np
  have sb:=integer_valid k (Nat.succ_pos N)
  simp only [priceCheck,decide_eq_true_eq] at cert
  have jb0:0 ≤ scaled k J:= (Nat.cast_nonneg _).trans jp.1
  rcases le_or_gt q N with below|above
  · have upper:=mul_le_mul ((mono hq below).trans nb.2) jp.2 jb0 (Nat.cast_nonneg _)
    have z:=lt_of_le_of_lt upper (by dsimp [R];exact_mod_cast cert.1 : (↑(integerDigits k N+3):ℝ)*((digits k (a+1) a 0:ℝ)+3) < R*integerDigits k p)
    exact z.not_ge (tie ▸ mul_le_mul_of_nonneg_left pb.1 (show 0 ≤ R by positivity))
  · have lower:=mul_le_mul (sb.1.trans (mono (Nat.succ_pos N) above)) jp.1 (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans (integer_valid k hq).1)
    have z:=lt_of_lt_of_le (by dsimp [R];exact_mod_cast cert.2 : R*(↑(integerDigits k p+3):ℝ) < (integerDigits k (N+1):ℝ)*digits k (a+1) a 0) lower
    rw [tie] at z
    exact z.not_ge (mul_le_mul_of_nonneg_left pb.2 (show 0 ≤ R by positivity))
end ThresholdDigits
end

section
namespace ThresholdDigits

private def cell (start j:ℕ) (row:List (ℕ×ℕ)) : Bool :=
  let c := (row[j]?).getD (0,0)
  decide (0 < c.2) && priceCheck c.1 2 (start+j) c.2

theorem cell_correct {q a start j:ℕ} {row:List (ℕ×ℕ)} {ε:ℝ} (hq:0 < q)
    (ha:1 < a) (index:start+j=a) (ok:cell start j row=true)
    (ep:(2:ℝ)^ε=((a:ℝ)+1)/a) (eq:(q:ℝ)^ε=2) : False := by
  simp only [cell, Bool.and_eq_true, decide_eq_true_eq, index] at ok
  exact excludes (by decide) hq ha ok.1 ep eq ok.2

private def row_2 : List (ℕ×ℕ) := [(29,0x3), (30,0x5), (32,0x8), (32,0xd), (33,0x16), (34,0x24), (35,0x3b), (36,0x5f)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem checked_2 : ∀ j∈List.range 8, cell 2 j row_2=true := by decide +kernel

private def row_10 : List (ℕ×ℕ) := [(37,0x9a), (37,0xfa), (38,0x194), (39,0x28e), (40,0x421), (40,0x6ae), (42,0xacd), (43,0x1178)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem checked_10 : ∀ j∈List.range 8, cell 10 j row_10=true := by decide +kernel

private def row_18 : List (ℕ×ℕ) := [(43,0x1c3f), (44,0x2dad), (45,0x49db), (45,0x776d), (46,0xc11a), (47,0x1383c), (47,0x1f8dc), (48,0x33051)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem checked_18 : ∀ j∈List.range 8, cell 18 j row_18=true := by decide +kernel

private def row_26 : List (ℕ×ℕ) := [(49,0x527e8), (50,0x85626), (50,0xd7aaf), (51,0x15cb5b), (52,0x233d25), (52,0x38fa0e), (54,0x5c1fc1), (55,0x94f3c7)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem checked_26 : ∀ j∈List.range 8, cell 26 j row_26=true := by decide +kernel

private def row_34 : List (ℕ×ℕ) := [(55,0xf0d5d9), (56,0x185659d), (57,0x2759959), (57,0x3f9f83c), (58,0x66de7e3), (59,0xa652e7b), (60,0x10ceb94c), (60,0x1b2cd69c)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem checked_34 : ∀ j∈List.range 8, cell 34 j row_34=true := by decide +kernel

private def row_42 : List (ℕ×ℕ) := [(61,0x2bf01e34), (62,0x470a6d14), (62,0x72dc8b15), (63,0xb9b666e9), (64,0x12c4453d7), (64,0x1e57b7a55), (65,0x310f1d94e), (66,0x4f5200208)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem checked_42 : ∀ j∈List.range 8, cell 42 j row_42=true := by decide +kernel

private def row_50 : List (ℕ×ℕ) := [(67,0x803f67298), (67,0xcf5ad940a), (68,0x14f41f991f), (69,0x21e0dfcae0), (69,0x36c68dacf1), (70,0x58900edc8f), (71,0x8f30cd8450), (71,0xe783b19d74)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem checked_50 : ∀ j∈List.range 8, cell 50 j row_50=true := by decide +kernel

private def row_58 : List (ℕ×ℕ) := [(72,0x176518b1f1c), (73,0x25d35290582), (73,0x3d283c0e693), (74,0x62e16080445), (75,0x9fdf435a108), (76,0x1027c23bf3ea), (77,0x1a1ec9a504ef), (78,0x2a3b586b83c3)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem checked_58 : ∀ j∈List.range 8, cell 58 j row_58=true := by decide +kernel

private def row_66 : List (ℕ×ℕ) := [(79,0x4448041b87a8), (79,0x6e660f04e272), (80,0xb27eae439519), (81,0x120981605b4ef), (81,0x1d29acaca0013), (82,0x2f26a5f2e2892), (83,0x4c3c0e2b6a0a7), (83,0x7b41ecf3ce339)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem checked_66 : ∀ j∈List.range 8, cell 66 j row_66=true := by decide +kernel

private def row_74 : List (ℕ×ℕ) := [(84,0xc748f87134405), (85,0x142352a594ad7a), (86,0x208f37d864ba1d), (86,0x34a486feb9690f), (87,0x551d152b9f3241), (88,0x899cf5d6945733), (88,0xde7ec641102d72), (89,0x167bbe378941604)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem checked_74 : ∀ j∈List.range 8, cell 74 j row_74=true := by decide +kernel

private def row_82 : List (ℕ×ℕ) := [(90,0x2459faaa1b72f26), (90,0x3ac60e804e8e540), (91,0x5f06b3ec04ae8ad), (92,0x99a3cb1ca022817), (92,0xf8684012766df07), (93,0x191a0eb2032c0218), (94,0x2895bf075fd1f606), (95,0x419e4bc04d2920c0)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem checked_82 : ∀ j∈List.range 8, cell 82 j row_82=true := by decide +kernel

private def row_90 : List (ℕ×ℕ) := [(95,0x6a17bb2ceb3a6d54), (96,0xab883f32c4310a2a), (97,0x11555f318821bcf2d), (97,0x1c0667d72887e142b), (98,0x2d4fadf06dc414ae8), (99,0x494285b7c61a8302e), (99,0x7672918ecef1bdc93), (100,0xbf81f0991735c35b7)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem checked_90 : ∀ j∈List.range 8, cell 90 j row_90=true := by decide +kernel

private def row_98 : List (ℕ×ℕ) := [(101,0x135a1cc0eec2138594), (101,0x1f49dfe41ea297423b), (102,0x329678734723644ae1), (103,0x51ca7d439142a487f3), (104,0x843d9e984770780fbc), (104,0xd5cef6e829b18bf946), (105,0x159b02ef1c9e24e618e), (106,0x22ee9bd47f681786eaf)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem checked_98 : ∀ j∈List.range 8, cell 98 j row_98=true := by decide +kernel

private def row_106 : List (ℕ×ℕ) := [(106,0x387a855d413a2956250), (107,0x5b50b703d41ac2da444), (108,0x93a3c2249bf5a7d64f1), (108,0xeeb4a3e7b22cc43e8aa), (109,0x181f12f29b0878ed39b2), (110,0x26ffeeed90ff49ed4b11), (110,0x3f0e243a941c2e969f6a), (111,0x65f2cdcf93794933b149)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem checked_106 : ∀ j∈List.range 8, cell 106 j row_106=true := by decide +kernel

private def row_114 : List (ℕ×ℕ) := [(112,0xa4d4d9b18445bc7852cb), (113,0x10a805b13a9013180db2b), (113,0x1aee1ebfd87d322d93f00), (114,0x2b8a7df3eddf6c8d1f0b3), (115,0x4665c6435c48a2dc47791), (115,0x71d1cebdf09bd7a076ec2), (116,0xb806552c63e25b894f7c8), (117,0x129888230942af8ca44738)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem checked_114 : ∀ j∈List.range 8, cell 114 j row_114=true := by decide +kernel

private def row_122 : List (ℕ×ℕ) := [(117,0x1e10e158947a465f37fd4f), (118,0x309c66796fb89d3c387f19), (119,0x4e983de78de0d258dea2d0), (119,0x7f129fe3f47c51557a7130), (120,0xcd73dd0eb477c776daa9f6), (121,0x14c2d8ddc8a70c3db9dd290), (123,0x219119ef52efa6073bef898), (123,0x36456abdc434dc73725e35c)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem checked_122 : ∀ j∈List.range 8, cell 122 j row_122=true := by decide +kernel

private def row_130 : List (ℕ×ℕ) := [(124,0x57bf05bfb664de94658bcfc), (125,0x8dde7306c339effcdff03f7), (125,0xe5600bceadb00f76644e64e), (126,0x172db2d60c9e9bcb1bc091e8), (127,0x2579aa334b410a82fe3fb6fe), (127,0x3c9722aa32c9c3b1abbf1a82), (128,0x61f68fbf444eb1812b23d29f), (129,0x9e6345a709ba36e9b1ea0d6e)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem checked_130 : ∀ j∈List.range 8, cell 130 j row_130=true := by decide +kernel

private def row_138 : List (ℕ×ℕ) := [(130,0x100153ce50677dc13b20289a2), (130,0x19e0999687a5e80546c9e9f10), (131,0x29d6b8230e51cf0c34dc12f65), (132,0x43a53280ec00270b3e9f29bd4), (132,0x6d5e9d9ea0d27504f2e230c10), (133,0xb0d46ff3d737453f83525311a), (134,0x11de673eb94f523647594a1a56), (134,0x1ce3f09ad6977d1b610f3e3dc9)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem checked_138 : ∀ j∈List.range 8, cell 138 j row_138=true := by decide +kernel

private def row_146 : List (ℕ×ℕ) := [(135,0x2eb5d3cf0ef1e313cc95de62a7), (136,0x4b8587e9ea5a608f2c2fe79d38), (136,0x7a1aa39001e7df5e1205d34b43), (137,0xc56b4461546ffe843f019c2882), (138,0x13f305ea35c4d9afa03c413dca8), (139,0x2041156247e11b2264826097247), (139,0x3426218170dbc5bd614e578a7cb), (140,0x54509e1b30519d96a4fdef0fc37)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem checked_146 : ∀ j∈List.range 8, cell 146 j row_146=true := by decide +kernel

private def row_154 : List (ℕ×ℕ) := [(141,0x88523671cf839f678b8992119ea), (141,0xdc67c1d376216a06515c91188b4), (142,0x1645a7504243468db81c217ea26b), (143,0x24027c8bab8585ea87fa57c01ff9), (143,0x3a3888ce2974ba067f2bf5af554f), (144,0x5e21c9f041feb96a7ed5616c7996), (145,0x983186d52831f6d51289542c5e4b), (145,0xf6115a867e75883be508a11f6e69)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem checked_154 : ∀ j∈List.range 8, cell 154 j row_154=true := by decide +kernel

private def row_162 : List (ℕ×ℕ) := [(146,0x18dd83ad5061d140ef873d8a208ec), (147,0x2833d254a742c71927fd6281152b7), (148,0x40ffe91dbc9dd07d31447a6fc8390), (148,0x69178edd5fd4af1bff6a43f50b4f0), (149,0xa9e9ea56ecfc8ecb54955ade67dd0), (150,0x112b7d21f930ac11fc45776684897a), (150,0x1bc2aa6b58ebaebcaeff9b0f03ae8a), (151,0x2ce21ee191c6762d1abc708df1f6e0)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem checked_162 : ∀ j∈List.range 8, cell 162 j row_162=true := by decide +kernel

private def row_170 : List (ℕ×ℕ) := [(152,0x48915455e6364a81b0e3871df76963), (152,0x7553fdc68e8a4b28bfee146d692ffb), (153,0xbdb274f63def072f386421312a20e7), (154,0x132b43597a2813c454d8598be1a2588), (154,0x1efe1b2f36aa18f9d67a273009fc485), (155,0x321beebe9999edc1bad8fd97f452092), (156,0x510450568331a23ba62c92f69448d8e), (157,0x82fd1ee13437c8b481bb534acaa5fa3)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem checked_170 : ∀ j∈List.range 8, cell 170 j row_170=true := by decide +kernel

private def row_178 : List (ℕ×ℕ) := [(157,0xd3c8a445019696539bc8def4b52a4d5), (158,0x15669f0032c2b9680a02d7672041478d), (159,0x2299e1d0a7b2e72c03d4f30fe4d7b3b6), (159,0x37f180181cd5b5d32852b9d6e65791b6), (160,0x5a732016464c4bd11457122c9bb3583d), (161,0x923d67e9631de2cf992812dafcdb20df), (161,0xec711e868cb2eec44c879626fe783db7), (162,0x17e47ff932fed96393c7a2f260f8e91dc)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem checked_178 : ∀ j∈List.range 8, cell 178 j row_178=true := by decide +kernel

private def row_186 : List (ℕ×ℕ) := [(163,0x26a13593e388d0d39f3c9c717c80b9911), (163,0x3e74f536be7547bccee543d17d8fe540b), (164,0x64fb1542765da065d12c4185b771aad8d), (165,0xa344401a3a110d3c46b85d1f4547335d2), (166,0x107f8880e703f4a711e3b2a4d79658c2d7), (166,0x1aaca4e8fb20bedddecf304e8895d30854), (167,0x2b209c05d310fee8081378f52def81a62d), (168,0x45ba8cdc22d706faab2e6dc23258da8df9)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem checked_186 : ∀ j∈List.range 8, cell 186 j row_186=true := by decide +kernel

private def row_194 : List (ℕ×ℕ) := [(168,0x70bceb5f689c2f4fb8c6fc3bec516acbcd), (169,0xb6469383881ce1e14ca520c52b63592048), (170,0x126b471769b6ad87de6de80faa129858df0), (170,0x1dc7b347c0dceba0340c9a5be497643f8f0), (171,0x30260fe743c4538cf5170df419d823d7c00), (172,0x4dd8e12f8164fadb59c17bde0e464a21349), (172,0x7ddd2d84f214752d7abdde14e37423d3f67), (173,0xcb7f7786a1850426ab88cc6dd6f7ba715ce)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem checked_194 : ∀ j∈List.range 8, cell 194 j row_194=true := by decide +kernel

private def row_202 : List (ℕ×ℕ) := [(174,0x14904619133e4e02bd6a7385adca7e94afb7), (175,0x213f5241225c451ac91cd55e1743ece82a16), (175,0x35c12ca00cacffadb6513ac094bc1bbedf87), (176,0x56e92dfd9e5463ecaab7e077470ca27ea56f), (177,0x8c84a7f304d6dea6fc2e401094a61b29daf2), (177,0xe330e279a4341deeea1586fdb2327ac84e4a), (178,0x16f52fe50b8f4738c10f0747edc972c84b045), (179,0x251e48b4cdd118f9e143ffbf0d71349d13dbd)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem checked_202 : ∀ j∈List.range 8, cell 202 j row_202=true := by decide +kernel

private def row_210 : List (ℕ×ℕ) := [(179,0x3c035ec130e54bcc5763eaa3370bbb400349b), (180,0x61079f26843d212a3443761b3fb87b9839a84), (181,0x9ce0e6df7d7924d57b136b9a210f41db3d9e0), (181,0xfda478abee9bf9785c8b8249b2789027b4c37), (182,0x19a175841410ba422c3275305623c18825a61b), (183,0x29709eb55dba838660fd87f7e38b3426a365c7), (184,0x43001a2cc42eb31b54d71e382222a280e6a903), (184,0x6c53a82cc0c08806699bf2e783c59c4d31c16d)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem checked_210 : ∀ j∈List.range 8, cell 210 j row_210=true := by decide +kernel

private def row_218 : List (ℕ×ℕ) := [(185,0xaf24c4073ed871c63c4583b664114c087bbbf7), (186,0x11b2c7148fefc6ee2655bc783a66012bcbc664f), (186,0x1c9d65c9910f4903cefce88479b7a0f9c84b618), (187,0x2e43c2ed852fde45654ed50c367556ffc756880), (188,0x4acd168be3b552bcc802c28b0459fe46b4c55ae), (188,0x78f065f648922adb5999c233d19fc8d8eff554f), (189,0xc38904ba9c505342ac21483d82af0ed83f8a7a3), (190,0x13c2495e1207e190d3bef7723b0675d54ff273f0)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem checked_218 : ∀ j∈List.range 8, cell 218 j row_218=true := by decide +kernel

private def row_226 : List (ℕ×ℕ) := [(190,0x1ff24725ebd415f898ef85cfcbfdfb2456db92e5), (191,0x33a6b45fc65cfee064d4884ff8176b22118273a4), (192,0x538292ceadb8a89192961bb60a7492157e62ed0c), (193,0x87050beed62785a4a403f5e89be63964e9695813), (193,0xda4d0a504c71165be24546bafc2f78f0711f0d60), (194,0x160f35fb21e1a1de6072813ecf01fe861f915ca1e), (195,0x23aa747a8ef16f6a3d7864da162896ec1246ec378), (195,0x39aa31027565a29185c3ba71a6c116cfc8163c1b9)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem checked_226 : ∀ j∈List.range 8, cell 226 j row_226=true := by decide +kernel

private def row_234 : List (ℕ×ℕ) := [(196,0x5d3ba0880387458a1cff9dc4d8a3f1f44246f8290), (197,0x96bd5ddef5964f9ffc016e80caca6b4f5440100e7), (197,0xf3b797234edc50942f837c1a8ca899ec48a1bf5f4), (198,0x18a0b3626aa531335e56799b235d256be479b009ff), (199,0x27d17d49164ec28d9c95c3962c4a175ae7b23f4bb2), (200,0x4060e9c8e540ae1589b115ef947860e51375c99192), (200,0x6816780f4dfe6fc2b0e2326d63f331a24ac55b33fc), (201,0xa84a37f26dac0e5ddb964d0641f376e4e7362440e6)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem checked_234 : ∀ j∈List.range 8, cell 234 j row_234=true := by decide +kernel

private def row_242 : List (ℕ×ℕ) := [(202,0x11017aa80090f41061340fc0b8704492bba37e25093), (202,0x1b7ebd26a65ae0c42f64a3119e681f6755c9fb09be7), (203,0x2c7449a1baf10e794c4b85c9ab00c2c174f03104eb4), (204,0x47dfbcbb79b6ba4a02447cf058a5f49b2b7df11b23f), (204,0x7434d66dc17a6f4ff3df8cb63c43a9897297c23dae6), (205,0xbbe22694ccc911fbcf9484d798418984a9a72232043), (206,0x12fc5762c25f963999352cef8c47e76d13d34330f36b), (206,0x1eb23cc63ad7db5147dbd9e0182b7d4984544a0f0665)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem checked_242 : ∀ j∈List.range 8, cell 242 j row_242=true := by decide +kernel

private def row_250 : List (ℕ×ℕ) := [(207,0x31a14240a7d7fcbaab831f7f4e7c68efd8a0c9056c03), (208,0x503df5d32df5f8ca6e447f3016b25827de6682a19f8f), (209,0x81bc663b0f98bc52a35c974b15faa795137c93bdb17d), (209,0xd1c20ffc188c09a6873911e110b8c2b3779605e34055), (210,0x15323708458d5b9aace4e384c106fb9457a9712f1a93b), (211,0x2245255e5071e678c71bef669efe7eadcbdc2e791c41b), (212,0x37687d56e5bc2eb87d47febf6a9ef11ebab1f2767ef6e), (213,0x5995976224a56b664d3633ca409786f8d0931f110c14f)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem checked_250 : ∀ j∈List.range 8, cell 250 j row_250=true := by decide +kernel

private def row_258 : List (ℕ×ℕ) := [(214,0x90d734af71f8d9f7b7dd7ddebf8edba4dbebe053ec31e), (214,0xea2df17092dcc73614b955aecda21e142c1fbd87f4216), (215,0x17a9f8683fc2dc7f3a89b9edcca5c3dfe6dbdcfb9e6d65), (216,0x264292977a11fbd94dd36f6d7bfd294182be55bc2873ea), (216,0x3ddbf08a0f722e4e8635fac38936732557288ded5e27e5), (217,0x6403aaea4e608abbc5a13cea0bc46c6c2976128b1e6fdc), (218,0xa1b43456eaedcb6e3d75997f7bdeba33d94806907c74a2), (219,0x10571b29de02efdb0cd798edde6ca6891d419a958719fce)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem checked_258 : ∀ j∈List.range 8, cell 258 j row_258=true := by decide +kernel

private def row_266 : List (ℕ×ℕ) := [(219,0x1a6b4716db658d3f9a5b4d8a1083cc396c553a1002f5dab), (220,0x2ab6eb2c0c27b90d6f4f153ddf003fe21b3a0a9da221076), (221,0x450fa8c6354c27f6b1fefebdc88253357e8f246e3c460e9), (221,0x6fa89b5d66fbecb142d7b83f49532b420cc09a5d66065af), (222,0xb487cefbf5bf9668786b7e7a6dde8c235bfcc26f0fcdabc), (223,0x123e2117e58958ecfcb8d5c1268a7e9e0713f64452a686d4), (223,0x1d7eb343b0979596972da18d3d7bf36101a8f3af4ddd0d8c), (224,0x2fb0077370a535de60b877b124172f0d4a8ea9416e7fe389)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem checked_266 : ∀ j∈List.range 8, cell 266 j row_266=true := by decide +kernel

private def row_274 : List (ℕ×ℕ) := [(225,0x4d1a088f6d69284a7ea77f3fe1c9494a2f20fecff7c03d9d), (225,0x7ca899deca526385ed72f7f3d505fd8253b94e78a89e27f0), (226,0xc98c888f2b5bfa3273edd1f6c36a675ac1859749754c845a), (227,0x145dda9bdc4541495b509fbac7d4ad263b22ae3ea7f7e3bee), (228,0x20edcc574561b188c362c0c163b2e7defc9bbcfcc4e077dc2), (228,0x353d5c6a445330120c1b838d8f0132f535df0e083a0c4c8eb), (229,0x56140d94c1ae3349c7832f60e2d4fbbd27905d5a54033e519), (230,0x8b2c0e40498aa2f0e9ef9eab039dcad91648cb0710c619375)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem checked_274 : ∀ j∈List.range 8, cell 274 j row_274=true := by decide +kernel

private def row_282 : List (ℕ×ℕ) := [(230,0xe103b5062d254f8787cd77c5438f3487d3da79e6235b599b8), (231,0x16bce1ac622af0ff11cff111ebaa574043c90c4d1a47978b75), (232,0x24c33ea9cdd648f2c51c4f151f910d7f3f9542ee7af7bef498), (232,0x3b702bbcfc4cb44651c7fed52c365a7a9c51077660c4cbe01f), (233,0x60199e5cb8f34e8bc94b7881f69b11e1f07846a0a99d6f6f75), (234,0x9b6014979f479cfca3b02a767e245f395c4613c6acda299ccb), (234,0xfb3643671a0958aadf5961653c56a0c39fb1f236595e3b6133), (235,0x196295008681f10ead7ffe357294e6c0f6d6b58903a02d49241)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem checked_282 : ∀ j∈List.range 8, cell 282 j row_282=true := by decide +kernel

private def row_290 : List (ℕ×ℕ) := [(236,0x290af4af8674a672aa459f6b7222bb680612904d6a956ec97ef), (237,0x425bb96a64a0c3d5eefd3585926b2e338a549a8b32bf71eae3b), (237,0x6b49e0fce5d2aa04e968ef2bf55c4f2e3d33e0020d436c3b05e), (238,0xad770972d55a7ee869ac7b7a911774d6646c0cd53c17ce0d68f), (239,0x11875a077a1659a921bc61cff0064d852b839ac6677b270deb7d), (239,0x1c572ef7d87f7b3c3f52cc4be2d4b36e7417d0b4cd582a391332), (240,0x2dd23c01c39472baf3342c92914e1d40a950ce2b1bab8c06cee8), (241,0x4a1587a4ab5d341b2bc772749358e9b9ef6ee4f8437097b8eec1)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem checked_290 : ∀ j∈List.range 8, cell 290 j row_290=true := by decide +kernel

private def row_298 : List (ℕ×ℕ) := [(241,0x77c79bea00c180cbe2c7b8f7d1b3cbad47d52ad28e86629a967b), (242,0xc1a9265f5fd6d3a51c782e78ad08eae3692c9f7bfd62abcecc05), (243,0x1391cb3d04006171a9c744704f904f80926eb49920c76f9ec6153), (243,0x1fa3df2d2e7bc6268521792d5ad3ab6bcec6eed8443dfc9e52f9e), (244,0x3327eeb7d19742d3810e059fb69766fa25c650f1e5763789b67d6), (245,0x52b599ab13a7cc043950f78d67a79fe5f32608c2b701494d11c9d), (246,0x85b9a20d740432aadcab40eeddad90651797c02a9d4e46c1052e7), (246,0xd83530aa6d14ad13b58f46786ef00fc7dc66242eff0464795472c)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem checked_298 : ∀ j∈List.range 8, cell 298 j row_298=true := by decide +kernel

private def row_306 : List (ℕ×ℕ) := [(247,0x15d90fa663a188dfff9aee101b7423945b2ca001266365310a45ff), (248,0x2352e7039f8f6b90ab86acf78b06d3bc038edfde645a52e1a4eb0b), (248,0x391ca190285708085d242d3757b98cee4e8980f4b21946a11b1936), (249,0x5c56be6c175b74d870442c8e78aafb7afb498ddc5705999a7555a2), (250,0x954b4b7048302b2f4155909a26134b7927640386e5bf0dfc372bae), (250,0xf1613c798de822ee0d320943e32bf7eb3966b5e3558e6fdebefd77), (251,0x18643c1fa783253fa31b796f3e2767583e65dd5a5bdc12f24fa52bb), (252,0x276fb9866c59d63293cb7a568f65e57404a227111391127628aa478)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem checked_306 : ∀ j∈List.range 8, cell 306 j row_306=true := by decide +kernel

private def row_314 : List (ℕ×ℕ) := [(252,0x3fc2d7796a6b62e494627c0aa3345a2ccbdf9120aad44c922a92e84), (253,0x6716e3d7ee36f2255d93d49fc8ddc97633e0170fb14da2fd0195568), (254,0xa6acfbf27c27d0452207248875eb5e243e9bd9f29edad59bcccee98), (255,0x10d7b869a152adab0fe1c44daa69049644e8dac75d0dd7372c1017ed), (255,0x1b3b38941aa202c1a844e33aedbe53729655d41248bdd014bbfe8d9a), (256,0x2c071efee872365a0fed5e941c31a53823a90878b6cccd26daf84a7e), (257,0x472f3b1b5ced81c4ef58fd242faa5acf3978cd07dd37cb89d688a111), (257,0x731773e67337e5ca1f49356146d7063c8457199ad8ea3429608b7623)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem checked_314 : ∀ j∈List.range 8, cell 314 j row_314=true := by decide +kernel

private def row_322 : List (ℕ×ℕ) := [(258,0xba14b9b17d5d67ed7148eeea543ea32cced4cc4584156abe68a5c664), (259,0x12cdb67ac262c3ed088e6d86883dbc01126c9f27d577bd1279c022eec), (259,0x1e66d890c35e81cd3398dcd873ddb96a9566d1cf2dbf363bb638c7a8a), (260,0x31275caefeadf6ae115ec51c7bcf7b205caa07ab82fcbca491f1c256a), (261,0x4f78df12aa447efda63bdd7d13299cf6c20d2456bd9c11014b2cf6465), (262,0x807dbc71872f91bf41a2417d3e458578e23b89e4a20b912d1c40d0f4e), (262,0xcfbed4f13467106a89b239da5dc9adb623eced6d4d38030bd0ad51dff), (263,0x14fe2639d3a21ade1f865fb6dda17834f8f3b5a94681a6fe892029b4c9)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem checked_322 : ∀ j∈List.range 8, cell 322 j row_322=true := by decide +kernel

private def row_330 : List (ℕ×ℕ) := [(264,0x21f0f6b33e6ed36706af77f954bea2783729102a2aa7a85ac5c43412ef), (264,0x36e0612bcad3118bbe4add4867c17eeeee92463edcb697125b22553f8d), (265,0x58b985a7143099f3f3e3771fa283ecbd109c149ae5df8f9e1c2a235caa), (266,0x8f736326b8ac22e98a556f299b04e9d0305b081519478b98e41eb9e328), (266,0xe7eea39186099fafb594114baa6061bd85821f77cd6952d492e7c78b84), (267,0x176fd58bde236d98480216fa0b1f9d582544dbc7d71e995a23940a10eda), (268,0x25e4934a3949200298b05474fc94397c159c588d144f5c2f4837407b9ae), (268,0x3d43f5e2237f6af2f47a0a5f13765633bf2e4fae4247b8e9cab443ecd76)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem checked_330 : ∀ j∈List.range 8, cell 330 j row_330=true := by decide +kernel

private def row_338 : List (ℕ×ℕ) := [(269,0x630df0daf7770d210eacd6571551c6234b14cc84c10967e247618e7b774), (270,0xa026e6f88d978fdc75048a4bda5ced8b1ec2d0f014408e2e48c8d157140), (271,0x102ef5256eb003370442cfb67fa64f760bdeda94edf9eab8086a0db9a203), (271,0x1a2a5d220c7e23a8895c390212baa8c54ed25da5222cf6ad605402449f5d), (272,0x2a4df686bcb311f8a305eece228a105089251d007a71465e91defd680c9b), (273,0x4465f65efbb6af6b953c58f364efdccf2104e5cafc2f67b8d0bfae0f41c6), (273,0x6e963bccf67813db7ff1b86d01c3b3bfe0f3025bfef85c68e080adb67347), (274,0xb2cc30a1bf38849d977f11c58bd2d1dce590e1d1b3f5276f7518001b1ce1)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem checked_338 : ∀ j∈List.range 8, cell 338 j row_338=true := by decide +kernel

private def row_346 : List (ℕ×ℕ) := [(275,0x12114ce9095c165f970c93b0d24a7f78af9c28979dc3395c6b7c9108966cd), (275,0x1d363815e98f32e3759bc0cf10d8c2d959eee3935b4832af6c7b373d69f25), (276,0x2f3ad6a88d370720ebd2f86e07794d7f7ddbb14b51c819d131441929a05ff), (277,0x4c5c8e076e88164c1f6fbceef808e0bb31b204adc2edb11a133f7e5c55438), (277,0x7b763e819843676aa68b6219ad30fae4cca945bee41e0a5cff4f710ead090), (278,0xc79d33fb8ff7cd275447ab2418a40e44e50fe5647a4bb4f971c8024ed5fd5), (279,0x142bccaf2582cb1f7047d0f91ca358d4ac5fe35e10a7d2bba6724f3495b8e8), (280,0x209cde454fd4c0285c47dc3cd6c7ae4cea1db91ebf0274d7fe0f23e328da7f)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem checked_346 : ∀ j∈List.range 8, cell 346 j row_346=true := by decide +kernel

private def row_354 : List (ℕ×ℕ) := [(280,0x34ba829c469ed6b9b98acd65ff09fa09b7381827fc8505f7a15400b92f8737), (281,0x55407d004845634fe720e64457b1fd9eec584818db9a961e2dc57144ff6eb2), (282,0x89d5fd4b0177452b541282512f12b8d5a85ef44a70dd6ec59854f591c7a62d), (282,0xdedaa41cad00e979ab63e58916331f3f2950b34e2d2afbd69024df1e00c343), (283,0x1684fe2cd06c13ff0176690cd8bc62402aa68ac4da080e421a54f310702b8fd), (284,0x2468e1bff65ee1b38ae5189ff5ec5329e9381066643457a87236a2b73afc68c), (284,0x3ade118fa7b4fb9c8d2d680f103c928e3ff1c42aa75e184393be231d0479e5f), (285,0x5f2d651b36010a0b19cfc6316ba195a34f470f23938d937b5efd193624d84a0)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem checked_354 : ∀ j∈List.range 8, cell 354 j row_354=true := by decide +kernel

private def row_362 : List (ℕ×ℕ) := [(286,0x99e2252907e0b2bed4315a24da6ba3379cf26f395739270abed051a579778d0), (286,0xf8ccbc706f0d7505e85143ff726ade2c1eac6fa77001748f9e6a726f708831b), (287,0x19242df2e7a88d82677b224897e2b8dc69150a2dbef428305d6ccdbd912f8e06), (288,0x28a60fa2120c38d6a899102f8cf826e9da5ca8fda24bd0789586c94021a202ee), (289,0x41b8980fef5d83d39cda450b4ae76b90f397ba057e0194c7bace85aab7456b61), (289,0x6a421fb8b2e3d7994d98fba70460933ad2d2e5ff6fd8d708006aa5324382daf3), (290,0xabcc96a431aaf3d2fd95ce35b13ba9ed5e7e80c4efedb410f923705eb700c07e), (291,0x115c421377adb48456724d19d4ea2c4c7021f4273eca0cf6a7aa253f49ea487e5)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem checked_362 : ∀ j∈List.range 8, cell 362 j row_362=true := by decide +kernel

private def row_370 : List (ℕ×ℕ) := [(291,0x1c11821dbb39b711d7a40239e16dd94fc47bf31c146282191812f48543ea34a03), (292,0x2d6194c227cb891ef0863e07b8fe49d2d0db9a012e92789d1ec0fbe6550dd5a14), (293,0x495f6357638665375a004aef6ecbfef22c94274296f73d3540535c20c99149ded), (293,0x76a11da9a0e13aadc1a75238830dd1282a04e124079b85feb68e9f202ba00fad7), (294,0xbfcd00d3323a8df8d6af65c5404ff47baec9933ab26227f6a3737949791ccf7fe), (295,0x1361ada2b858713125511e1cd79dfebb89265793ec7cf4107fc93fcb9d586d27c0), (295,0x1f5613a8d438ec1926d12407021cd674b9740ca5380d6d7d6d8a50c42fd0207938), (296,0x32aa26a40ffc9165d61cd953e35c7e1a248aff71d8c060e3daf29c3258d93b1d0c)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem checked_370 : ∀ j∈List.range 8, cell 370 j row_370=true := by decide +kernel

private def row_378 : List (ℕ×ℕ) := [(297,0x51ea3b8252fd43eb9d4d44ec3fdb13206553696190f68f9dc708c0d21d94df46f3), (298,0x8470d23a8de7fd81cd86245da00c43d29785f32596bdfb105f8b76942f40396610), (298,0xd6218e6cb5768ec26f2e181e537ab7d7ee76c0e051e43c063f2d575e1c4a2c0e85), (299,0x15a356a513d707c54582a85e1719fb4a88b91fdd028e25d730dfaf3cb42cd091b86), (300,0x22fc0ab597eefc5b3c29ddcad09b23d436298be36db9fb6a7e4b442a599e0a71240), (300,0x3890313070bd2faad84240c3355a1cead0555acad1d4afd433a43e9784f0024d4dc), (301,0x5b73ad7958a4a5e5166e1d5bf20f5268e5db529396f94dfed90a10c42d5e4f27b63), (302,0x93dc2ab5587a60be491fad562eeaabd62b8ae8ecf7ed383ee0162d914750d9287c5)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem checked_378 : ∀ j∈List.range 8, cell 378 j row_378=true := by decide +kernel

private def row_386 : List (ℕ×ℕ) := [(302,0xef0fa6ff626ac85bdf09306c7cd640313de336fa7ea5b635653cf71751588c02502), (303,0x18284085e09e5d8bf1a075cef47510ed592af9fe78f7b095adf4da531139dea1431f), (304,0x270ebe1ca97429fa79a0ce92d2e8e5d8e54b34fd191ec7ebc9184cd5c2ab2054139e), (304,0x3f2609bec63477cf60b774cffba616e40396593984e325aa869596be82c0c6e7c078), (305,0x66195d769b7dce4ca27da7f023e620a22a1768bde3c785e2e48fefb2f31a2454c9c3), (306,0xa51313cca27110e803c016e702b59b2da2fb37027420f3f292bf357bd49f725e5040), (307,0x10ae4c6a89e2f6bb4a8097237171e443e9bdf047cc49cd0fd05c4a6e23e61297f0da5), (307,0x1af83fb7c947da98d8bfcb79903d8799743b4d41165fa698a0cf63a3244b06ac24f22)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem checked_386 : ∀ j∈List.range 8, cell 386 j row_386=true := by decide +kernel

private def row_394 : List (ℕ×ℕ) := [(308,0x2b9ad6ac273b6a6e83d9347eaee315a2537dabf1ba822fcb69157292c849ae48edd31), (309,0x468028109ad1871f6b6f35d0aa792d514aa00894ed2a7f9ebcae89e4a2a25b81497b3), (309,0x71fc632685fca4b83f92a2a90da228279d6e0fc7a774fd739ae76b928de8fd4ad021f), (310,0xb84b0e8fbef353038e1d07cbda23066d49d63a77fedc100206b0ccb5814b0e7a7fcb9), (311,0x129f76ee8828207662c284b62b46b90beffdff07584b93417454081b5d5105cfa565bf), (311,0x1e1c120ac196deaa9dafae52571c006d66491acc403a227da1ceef7ae494b8583aaf90), (312,0x30ae76804e28f06538e2f8c94f31620fc156ebe00af9c063070125c2d8108d11193668), (313,0x4eb565ef0961c0529a224e0623cdbd6fb48c2e0432f8ccd72891924892d48097d97877)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem checked_394 : ∀ j∈List.range 8, cell 394 j row_394=true := by decide +kernel

private def row_402 : List (ℕ×ℕ) := [(313,0x7f41b0824b40eb00fd5118d022cfc88528a058c7326bc2f57a388b64103e771b7722b1), (314,0xcdbfd6b60fcaf100abe99ce76eb41dc20415ebe3c75551436ebc6a2d06347000d95dba), (315,0x14ca8337f89c6de0b6d3a94932855fb251cbc96e2367ec566b5de32cbf662dbcd75cd21), (316,0x219d79d74afb2b581c028fe9c6eaa9666f432138844317d8b2c6edaad4b1b1135359eb3), (316,0x365964f0cc83eb102bb82e7ad0e761dd87d773125dc9a6eee6989ab8b01e064f84521d3), (317,0x57df463041405d1e7388da2d81f01f28dc54f0576dcd480b683cd7c6a514911cbb0e8ef), (318,0x8e1284a3e6e9f6f4d54162a351b0fda9e0bd36c37e374055b8360f06820cf4d3ae140c9), (318,0xe5b41c46ac38932ef8fa319df10561224b04f72cd0447190c81dc59ee5778575977f82a)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem checked_402 : ∀ j∈List.range 8, cell 402 j row_402=true := by decide +kernel

private def row_410 : List (ℕ×ℕ) := [(319,0x17362e69996d9a25038c1d2e58ff28bb40dd352618646e8ab73396b0a7f498506798ba0d), (320,0x25875c5379eac1cd4aa58858be7654a4b2831c5c5ad9d93f198033eec655f8437ec958aa), (320,0x3cad3f9b4bd8d8215910b74a88160a1fc745c58a6f459fe68d7448e3ea580d5e82ee8d40), (321,0x621a4401c9c54d344773e17b0e16b44cd98e847d33dc1f58b313f5d9e516ca0b3875a76b), (322,0x9e9cebf87be48d048eb0758ff344dd7a8415068d6e33848d4b05dae7cf50a944f9efebcb), (323,0x1007252dd57d21e2684949c31f09512f197d560ecdb809fbfb689e7c127fe63523c41db18), (323,0x19e9fe7eb4902615ab8bded2e60d195fc27fd6134eef26d6ddf92d5a993e86c6324296d8a), (324,0x29e5e370022ee02a37b4eeee78125159a261a5107264913e85e5e181f944aeec10a35757c)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem checked_410 : ∀ j∈List.range 8, cell 410 j row_410=true := by decide +kernel

private def row_418 : List (ℕ×ℕ) := [(325,0x43bdb1239dfcdeb7826943926490b27916c7943fae07af3c7db5b425b696a1738388f57c2), (325,0x6d862b6df50e8ee861ec6433a19644cabcfe2e781fe606b71052f5bcc4f692c886b174da8), (326,0xb1144f5f8379c2cb2ed041b86badedaf4fddec18ef20e6f7291cdf9e849b5a427784c273b), (327,0x11e4d9910fdc5ed19db88f903a4d6e9139ac6251bf7b784b1112cf788ea519a0a6cbe6737d), (327,0x1cee59ad329ef82d744e2a080177c903d3c8629a5d1b0cd983d6ee680da577436d5c9a5b49), (328,0x2ec6a3a68a02f0a0657894ac5d7c3e5e573e4f8366f65512e2f9d0a4c0772eee57c3fb014a), (329,0x4ba0ae53b83a627735b40c1166af6ce8976f0914fe64a620e09dea7a1b5455e6b91950decc), (329,0x7a467c2fa3253fae12d68d5b1efb1aaa06c670144c0e0aecd43a1f07fc2fafd3afacf7f4e1)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem checked_418 : ∀ j∈List.range 8, cell 418 j row_418=true := by decide +kernel

private def row_426 : List (ℕ×ℕ) := [(330,0xc5b213f3a12df7b519adc1e47bdd267a66cdbee280da36896e97ee284581d391c69bdf750e), (331,0x13fa2bacae4e6f225f5cd41e7f3f066fe3e5ce8efe91006d7030f446b63da74287a2708c393), (332,0x204ca0809865532d4ff667644d8ef65fb12631b151201c238993fe7af99c73881917f9db892), (332,0x3438c62ec4c63958a4a85fb79081e291763e07d6e62654ee3014f6adc0d82f24a910874ee53), (333,0x546eba59776ab3df94d221d7a1d21dc7d8c4320abaa27f233325576a39726d4016de78fb92b), (334,0x8882d8077e82d9e5ee3c38b58a3b2d921b178cf01e97d3987b431e9f10bc09fd8f292a15158), (334,0xdcb64d6db9d4e2214c751ceb4407e03228466c56792be017f9be3153eb46f54f821c6bb10a9), (335,0x164d951b18c417f3d6e7a893e81e49c61b36d72aab504915283fa1556e472acfec19846d6e0c)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem checked_426 : ∀ j∈List.range 8, cell 426 j row_426=true := by decide +kernel

private def row_434 : List (ℕ×ℕ) := [(336,0x240f4aff122a78b1c8880b4170387fa33e90ccb5833035421180cd7c716f176659f161ab4ee0), (336,0x3a4d381d8417830eb18af50b6c334bd949b001850c237151e155b84934160f88be2e2cb23f6c), (337,0x5e4332f645f3a30f890ae8b7668a6a049e0ff6600051f83ad2571056d14e3dd4d1ea8a7d0eca), (338,0x98677de99da9753ddb6fa3d01ea20e217341eb44efe8abbafebd3c6c915f886da9e0b4496f6b), (338,0xf668854cbd995cc26459a6da82cd8517ed4905da192377a5cea5344eed31277605664072a039), (339,0x18e6507279ae4cbdac8fe166c26273479032c098b1d3b0ddbc835deb88c776d1ca4863bf58bb4), (340,0x2842093322112695e94ef6b466dd6b7059689864d85a391585ad1baef1fbfc2739ce5d62d4628), (341,0x4116df00340162b9c01ad41c3792dc0c226e6ddd4d7164e42817bdfce36f07afae900c8337149)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem checked_434 : ∀ j∈List.range 8, cell 434 j row_434=true := by decide +kernel

private def row_442 : List (ℕ×ℕ) := [(341,0x693ca58d6e08236db3c33d3413f91391f81011cd6e1d508bfdd295783c53f9224002f484964d8), (342,0xaa25d382620090ed874d084a576b5be7045e6986282d778e5b188b11f37527845578ab0cb9e54), (343,0x11318992d21484ef63b039b39cbc2cf2c0f82b2c572bb0926b85a7d09393562314ec43ebce9428), (343,0x1bcc6fbc7aa9499ca420b2dede377a35f867e2e8295feb3c9c28c017fc8912e2241eb9303b611b), (344,0x2cf1e77f12a17894478045b4cc549606685e91d8549239194cdbcd0739c20c9dc4ff94c28ab45d), (345,0x48aad39843de368bcd6618b2158d5bd543c8150ed571285557884987009db894768f5f423cdf28), (345,0x757d2e1973e8597f46d75eaa788d1d33f9c4e8f314f5e53f05f001e144e8d02f673cda0f861de9), (346,0xbdf4febdfe8cb5b295232b6b356157742fb2b72f90fa115584a0a8aaadab4e08ffe147d948d9f9)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem checked_442 : ∀ j∈List.range 8, cell 442 j row_442=true := by decide +kernel

private def row_450 : List (ℕ×ℕ) := [(347,0x1331fb3031394d308d1b709724e0217b7281569fdc8f74200ff99e3b844961a7bc6829cc66be156), (347,0x1f08f58ba3896604595f427d61232b67777f42bdd75a68c80b12477ad0ddb7372f03c685623dd2d), (348,0x322d772b14a8929fc01614a063876ae9fdd45c523ec114742ee485d423bbc0b904593cb7d33396a), (349,0x5120a36d06cad702c3a90d99d07a996e2e60933191adc5f23b214c2c1e588cf38925f1d1606fb31), (350,0x832ae12f9addf35642216e4ef0679d4c7976ab07fbb597408a3043f5f392cdb46e47a3b55204cfb), (350,0xd412912fd3eb1c96b987a3ef171000089fe7df81cc3e184dd09ba3d32c692526a63ff86abeb516e), (351,0x156e15e3aef431476be00ca7eab8b96ad3866812948d802b4f8f266f8a7796ea4a4b0fa848c51c82), (352,0x22a5f0fc51be75551f6102f80223cfb428cc2c55303930b24e1064033304710c2034e2f460250fbf)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem checked_450 : ∀ j∈List.range 8, cell 450 j row_450=true := by decide +kernel

private def row_458 : List (ℕ×ℕ) := [(352,0x3804fbac1496ba58209bd3e24e20853945d1c56a3d602cf2bfe7ad60dda706027974fffb46c2228e), (353,0x5a9299ffd7088f3f9f24aeda8d0f99437c1856a13ca21bf18964f61a757b064e24279354e0454604), (354,0x9270425b13fdd9d0f215653cfdedfffbd6e1226519c434138f83dcdc34f4c81f1b5e8e07a1b5fb67), (354,0xecc3476e5ce4549dfa41e7e857072fd51f2a09ef855c3ffa768809c05871929ea13a5a2fba14087d), (355,0x17eccbd1d3d3d3bf8de6e6a71399df27e2f09e0563b60223a8bf7a00224aa82c8e95c70e5ca64fe79), (356,0x26ae9cf851926bd55fda2b9873436ce3e14fd0799c1168adc00f6019d9a562c72864a8af170cc57a0), (356,0x3e8a9d300044b836625f308a449724e18d17f73244c5569fccd83479cc38fd0702956c994c4d63df1), (357,0x651e1286019f931e9daeded4023262e34c3af55348f0f2b640912398269e68847c6fc6045b7a81a33)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem checked_458 : ∀ j∈List.range 8, cell 458 j row_458=true := by decide +kernel

private def row_466 : List (ℕ×ℕ) := [(358,0xa37cc83fb21b664a2756b855947a6f702c5c47b0f0c1ae3db9038eea6dae3d77cb0b9f7dc7b856de3), (359,0x10853deb66c93f366e7db03f8aa4bab6ce625f4b7e65754ef3face8415eebd3137a05f2feaa4676d8d), (359,0x1ab5de237e0b4c34f27e7dc4d5db2ca1b64b6b7b573fef85d292e8a28c4a0bb897d660bbb87c2741d3), (360,0x2b2f831e44dbdd6e8e3e2dc4a9fe3d306cd72a3465bf2673858f4cb191ad0be8a31ce0d9349fc29ee8), (361,0x45d2a10c9828a1843710cc2c33591c0d0100fbea0b422482c4f3c92bb56792a403a2ee916f62ae30bc), (361,0x70e3d3267ca8f0da4217571aeb4257f9f22d26613def981818cc61c91e023585c19a25264fb96940e8), (362,0xb685701ed20d88409cbecceb8a2d98c62840e6411687ef673609255c03d96e461df19130f5de995856), (363,0x1271a036dbd5432b30b8782ae14d05e35ed8e5e00deccab478faa3cd1b78057703f37d0ec68d8f195a2)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem checked_466 : ∀ j∈List.range 8, cell 466 j row_466=true := by decide +kernel

private def row_474 : List (ℕ×ℕ) := [(363,0x1dd1f51fdfb45b2b600128db0fd954fb00ab343df6fd30bd196a2b87deb3a1c377d0a70828d15e9d6d1), (364,0x3036a2b952d34a6023d165adad00797991290801b1b89e39957a92f92dc08a5bd91f29fe4decf087dda), (365,0x4df3a8c0316c0f5b8db4673fbf1b5e50b15fc2812289b1b09ed526dd06b7148d93bcf0c7b35ab85762d), (365,0x7e0872d6fd35d0de9bf91286beec87fd6a3146c78ed2958d76a8cd167372a5bae5322c84c215e13ee32), (366,0xcbc56288f6875620e9fd5f43c80db916aa7d868c8ea7d9345b8ed67f9d8c873c5eca5f9782a520c64c2), (367,0x149755b6a1d88bf4dbfb9d44a7d60d32cb51c1209038d5dbbd7a428ee5babed1cad56ce2845fe8d056e9), (368,0x214abb14d138c95b2730f77530d4e74e31ab2bfa5a444325ccbe557cdf46806f1862c661b2b84b947a36), (368,0x35d39c423dfc37b1f652b10efb95918ed3ca07bdc6a43056673a36cfacf2f57a6e89322dae238605a7f7)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem checked_474 : ∀ j∈List.range 8, cell 474 j row_474=true := by decide +kernel

private def row_482 : List (ℕ×ℕ) := [(369,0x5706f84839e36a9ddc5f5508d05a3bf81351ec60f6a5c5d29fbfedd4a0930cb6f6883a54cca4c1cf810a), (370,0x8cb4cb1505bb59787eb841a6afb4e7f7b5beea1615e681a7f0e9bb89daea21f60a85ea130078cfe904fa), (370,0xe37eab3bf7ee3fe78d38d3ffd2b128f27464af29fc237aa6a64ac6c39b1a3d8a8ded047c301e86545b40), (371,0x16fd0af38d54fe096f30c83f6ec3b23dda1830d2a6ca48752f2aa6542b0519ee8bb8fb9503da41ffde2a3), (372,0x252afa6119239dcfd7efed9d596182823d8d38effd91267639436ddfb767c82be31dff7337b848a2ccef1), (372,0x3c17e1f116c1e11e6f506c709069fd16cd9aafed6fcbd7b4c8b188c48cda308d48f97f445f2a727658b78), (373,0x6128c4a81b0ed01b37273161919022439e8440001664c2040c195d5758510e3ad63d03445ed020cd3661f), (374,0x9d1676dc61dbbffff27320952d3f259c55db0c48c7efcf1291625d1af9c40f03d15ca2288e2ce87bdfb00)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem checked_482 : ∀ j∈List.range 8, cell 482 j row_482=true := by decide +kernel

private def row_490 : List (ℕ×ℕ) := [(374,0xfdfb066940b06b97a1ed89f99eaf6e42606f342a328847cf0acee2dd5d84bb46bff547319c516df416543), (375,0x19aa336023a49633809495ffb10a8ee1bde1d0bc20d8b8dc5de29b1bcd1e7225977d4e6418168221eb972c), (376,0x297ebefe0721634a21292045fcda59ef8ea685970b80b25069873927ecc5d59df96bdbaf2fa67dbe0211b4), (377,0x4316edf67f55f5d395c7033b027a7fd68b8b79cbd08201084b91215cd3d168bb10540e1510105c2f39d44b), (377,0x6c788b948cec2d04594b1e431477d86b442ae199fab6a1041140c75a52270f3007d45fe1a45baf5295dc6c), (378,0xaf606065aae5480f92356d8ec3546afecb7bedf8e3cb10a42f5d48131d876fc893b26b6a0b2e83049b3b2f), (379,0x11b8cc5e216de4680db93e9266f1236c6f638f535cc1b4070b9f810b7aa3e1817f2dddb5c44e8e70cbd75a6), (379,0x1ca720810f87ed3709f335b42b4bd292210febaef815330094d6fd0e7eca8cd68e17a25020f3e69b1fe48f3)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem checked_490 : ∀ j∈List.range 8, cell 490 j row_490=true := by decide +kernel

private def row_498 : List (ℕ×ℕ) := [(380,0x2e537bf09ead11d06225a88eaaeb9171fe769f72c23945ec2ef193d4691bdb2c7bd60cb132e72a808a0ce6f), (381,0x4ae67f05087b7d37459367bdf94c933baa92e2c35e9a4c8cb2e5d66efaa785b8aa6feecd1a7a160f06a703d), (381,0x79197553d39268217c350fcb6517acd2b2b5ffc722f8a69420caf27d2f954165379472952de05b1697a988c), (382,0xc3cb5f656154db2e4d49ef8d45c00e0364be88518cf268f9b228ac85a021a9ab72fd3876a7bb40b502e4ba2), (383,0x13c8fd0f23afc05e2c50ff6cf91789dd6d032f8026ec9d1684959f30c3c3b1d20c5998ac3ae0265917758030), (383,0x1ffd1bc7caf5d7183e1119cf30cb08429335849842e212978289a67bf126ae9be0a5d76ec454a66b6a8f8529), (384,0x33b83516b09627ae580e8fa48ef4997f9c280a419a7cfcd7742ffd542176434a5b944d5f9e3720528c92885b), (385,0x539edbe6cdd02128e9dc6c0ac015f4baad28efcd5aa5583d93d11e949f10e2ca012b8837844f39d5a8a9aa29)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem checked_498 : ∀ j∈List.range 8, cell 498 j row_498=true := by decide +kernel

private def row_506 : List (ℕ×ℕ) := [(386,0x8732c2031b9f3649c6152d4fd7e3fda9481020df4d6d1eb7ba033e510b81ccc91e4aaa5edb22a933b17c7aa5), (386,0xda96e9b771dd103908d4f8659ebae85a7ce940e79f9449d41f3ae45623d3c066c90ebb45ca9c99434d0ecae9), (387,0x1616ac20410feb9b0cade7258c0d04c089824fc3633655f310bf39c970a2b8b19d52efffe7e60ad1deac2c8e6), (388,0x23b6836fd94e13fadf985e0201f554552e568f3d17c77cc6967d25872bbc620098938fb297da10eeac09b9b37), (388,0x39bdadd1ceebc23660fa64cde995dc65ffa3f46d5346c9c5accaa7595b95803a23a4d5d87fec9d1f2caea4b13), (389,0x5d5b1ef15fd6195930002cf8c504d9f91d5b000be8e613b49d184b1dfa6d8de2d5a15c3f3230812a976d20eec), (391,0x96f04394940d3ac7f5297b739b8770080e1ece890dcff870bda791a7d77e56f8ae3b37e494c1c6b09812a59f0), (391,0xf409d89c3f4d244eab61c5aefcbc8305b62555ad0fc68f41427bab525ae28921274054b0a72b541f7052f6049)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem checked_506 : ∀ j∈List.range 8, cell 506 j row_506=true := by decide +kernel

private def row_514 : List (ℕ×ℕ) := [(392,0x18a9025861cf157a56b22979c149fb8e45194b0938ea77385b823f0b13906c3d5ae69df536b84b004d52f267f7), (393,0x27deeab84803f83f3a0565981ee5077a23958ea3745593d109d2f2117f2618c79e889ffcc7d317dad3b7cace43), (394,0x40769d212703f40a039fbef83fdd13fd92dc2c5e54ed8d731fb449dea6a6e2750050c31d829323fb3b0b4a9117), (394,0x68398a427e8dbe6a400c2bf125d0c07506a71bdf24d95aa24c8911ace4edff224c9e78593018aefa13cba89ba8), (395,0xa882e6016e218692f6f5b8300f503d81496b532f6882352301c9de41a4da139beacbc1d0a3912d27c1ebe50ba9), (396,0x1107344ec382de87db591e812c118fbb2590f26c9c840aa245d84e25e1e0345afbda90e1958bf797b9f2360c0a9), (396,0x1b87fddf0f88f0b08a7c36819ffa6a40cdc2013fa90f7191c42c5685a0a0035517f55ecb578513cf2f608e5d36c), (397,0x2c833ddd9d9c7c468faa882cdefa1f7aa9ce883b63fbf55fa3e81c49fc351b84469904b6aa75dc390b02a083fe1)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem checked_514 : ∀ j∈List.range 8, cell 514 j row_514=true := by decide +kernel

private def row_522 : List (ℕ×ℕ) := [(398,0x47f7e7cc30510b1efa0d7777e8fdea6089e237df48e5fea4098f8ee9f9536a10dc7a8168157df5bb0644bc1fb33), (398,0x745be5cb74d9727e1d82c41000aae33929b868ef299d0431c11d74e9c98f11d447bb78db23ea64b56b3981a72e8), (399,0xbc21475710aa56d31737b4c918b72dda1b1298a9b0a5ae11ee350524b155430f5d2ccb82de93b186803ef551d48), (400,0x1302b7cee5db59bdadc7db3c361bebfc0233b2ad091ca0bc6919dbbd27ec83c413963a8c7d58c81c97d2c166a48e), (400,0x1ebc8b1404b775c7cf062ee108a8fe9fcd8154f51b4a5db9deba31b258b33126e34be2e564a9c3c260c83216b46d), (401,0x31b1ea4407eb7f9f71c9a234f042f25977f2a8f14bdc8c0603994bfbfadcd6c0ef0eafe14c2c5a4e11e110041ec8), (402,0x5058e152f8fbf49067f42b196b3600230c20019f26ae13d33544f5bf3f0b9774c674c4d0f5c1b85879277e3cdd47), (403,0x81e7e84f600c7aa0d9a22f0b096363cf6744336e288d5304603b6fc342e95d6942f1d8a1a89ede5602d8c47ed997)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem checked_522 : ∀ j∈List.range 8, cell 522 j row_522=true := by decide +kernel

private def row_530 : List (ℕ×ℕ) := [(403,0xd208617813f7ad8bcca6554d5bf3984417e0b24b76d0741d25fe29672f4403ef0ff20347e1e3813c9b1637834d8b), (404,0x1539516cdcfa1788a8a5f327f5d6c1858b34372a8237fa5901e8e700d0008bba057f5e87875beb90474da02952ba2), (405,0x2250a04b2232310d947837d44ec23d0444173b88ecbd4e46081504cdc1eb132c4ebab59a1b5fb68e4abca50e80d87), (405,0x377b0b4e9f13ebfc2f66e54384586399733de9229d33d3ed3054466bd5af29dd0f888118b7ccdc7257dc10a561b68), (406,0x59b3946de563b17520612e4366a8435086917cb097248f728190f42a5850715d468c62aaf1062217c0a6d6c3a2ffd), (407,0x9107ac9ab6a21d758f6b9a8099ac0a234ce7d5b6f05ff37f62cacd6e4e872b4da24e9a0f467ce804e4e9ad7a8b338), (407,0xea7c47a0a0f4a8653b8819c922a99369bcea14374660921a6c4fc00103e58d413cc9364be5bba93b8b3a1dcf30efe), (408,0x17b1e2303653a054927490f2d35fc8d907e99b7c94595929ab38e51f4aa064d2222397377f7e6654cb46af86a53886)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem checked_530 : ∀ j∈List.range 8, cell 530 j row_530=true := by decide +kernel

private def row_538 : List (ℕ×ℕ) := [(409,0x264f5cc2fdad3a6165f8ef7acc72bd1cb431bb11b1588d355eb2d9ae5d7eb6130f09377ee213c9b46d782881e9adf6), (409,0x3df09c6f1b63a1b42f31b0215c58b67ee13c3504de9ec8483a6cc9e3d97862615115fdffb256de6c63904e973534c8), (410,0x642513fe37187f2c1358fff2b739fee708970db48d7de160d1f8d3e57580f238369dd55cc56d37f806beebb84d7c7a), (411,0xa1ea34605ef1ef3fee0323ccbac2b399a9b8ba0b491ddfdd424eabb7f0650c115159bf115a9238d14688a74bf33a03), (412,0x105c8f9fb3a971341c4e4965bd5fe098f267f5fca05d71f625278efcd3b5b9d033a8f1ce493216eb5cbea7802496469), (412,0x1a741826babc0923c773d53f7eef22345fd63913455adca6b0e66e34526d6f43da051fcbc9f2bac74acceea32d36c0e), (413,0x2ac52b364555e5811c44d6dc3dc0492d94e4497ff41d5fdd1638e8f86c1838804ba977cad2a5a9ad9a872cece651ea2), (414,0x4526b10995e26c6d2ed42466a533486738b620c295687dc3df34690edd29460cd2023d4df9ed51f39b33f9c45c5973c)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem checked_538 : ∀ j∈List.range 8, cell 538 j row_538=true := by decide +kernel

private def row_546 : List (ℕ×ℕ) := [(414,0x6fcdd56aebb63fa3efdd676fdda189c196a074f4ae4877e5b26b58c0f44b1ad3227f13e3f28bbd3008948fc91087d60), (415,0xb4c3fa5310dcf5fef6ad5e0264045cbf45b018298832a199c2d34a67ea78447d95c62307c653026db66bb83263857ae), (416,0x1244351d78c62fc12c1d615feb20af18dd3569f5d920742fb9accd0da951238c9080b089fec2d8005198b190dca6cf6f), (416,0x1d8886430826b707ace7b8dd11e5b71e1c2ac3bdfcbd49c9e59eebf7ce64966fdbc6cc5bb6e57e4816ddaec3035f893d), (417,0x2fbfe87368dfcaf12e493c82d5181182abbe0a56dce2323792f40664162b63b76ccb51795de8c94622382957be0d0ef5), (418,0x4d33b2da08c0ad7a9eb68549ff49f4f41396b8f83b69ccacf5283499dffcc3dae5044657348b0e4d1454992560a8ab89), (418,0x7cd21582cdadd0d118c107495974f9365aeb643c3556a1859e03c8c65d6268abab2aa6d8bff3214a8c14d91b2033f351), (419,0xc9cf954117b8d97f4db3dbdfbafc7683d80f93f5f523e6f9a8060e46ed999bec214cecdecd2181e3274dfda1d734dce3)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem checked_546 : ∀ j∈List.range 8, cell 546 j row_546=true := by decide +kernel

private def row_554 : List (ℕ×ℕ) := [(420,0x1464a0961682558ddf3856a1531f28a816e68be7b1c5eab5fd77eaac7c40307daed0ccec0afdcde917e32e8886b1431fe), (421,0x20f8bf0295485cd7602f608c19724c001012e3a3d141f33611bf6e2f2dde5e082d676f378adb9bfce6c2369df6c8d4e13), (421,0x354f0e727a75fd3beed345bd6765dee2cbcf8c42252e30af9826bc632335bcf24d593cdd70486f4e6605ff18e5d9c6d96), (422,0x5630a79d7e0bf9c98022cdf5971c7bc8222e3b605633ea0eb74b5456570c0129dd64653021224398e64bffc502b7c4222), (423,0x8b5a491d439f72935e78a1f4c92b44bdcdb74e9d9d5caa20fa18a79dafdc648c1762e1189d521e4b74c90a346ddb8cf58), (423,0xe14e6e2d6757371ee754cfba60458261c747a844cbbb30fdd7a37a14925c115345d8f037662e4554b79f89583ed7389dc), (424,0x16c46e20b963ededaf9f236c7f67d886aa557a9e0b89bda047ed13d2dfa8d5eae4c9f5fed521e5b7c267fb7a86e471e87f), (425,0x24cf722df23f8a2d50bac0b35566d6d1f7389194907ee72aba2f735cf4f93dafb6fbd2a73810c5ba3b36639f6fdc4bf646)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem checked_554 : ∀ j∈List.range 8, cell 554 j row_554=true := by decide +kernel

private def row_562 : List (ℕ×ℕ) := [(425,0x3b83e46f30f26e73f99f757547ed02633779bda777107fb58a704ed56b0bb2d187a19bba6d8f108a3abade328b19e7b6c2), (426,0x60397ed76f08a2fe0012b531952443acb51b9b03c63f1dd54679f1afd269a4b28dd51ef19cc9c60b6d053236cd22bb44e4), (427,0x9b939ad7ec012e6ff3388eef7c08dd391993a99541391d4cddeaabd05f07cf5cff0ec093e1106951c86853ba5d86802927), (427,0xfb898b9bfc3e6c2464c470c090ab11f9398d1f2c4382c14fa8c716590c3d51cbb920c3d489c6069fc8673ef490804820e9), (428,0x196afed418886b26770bf20c442417d96ddbe0f475140e30e1f68f7fe6e15f3dcbd46a73f1ff6d012f7bba852324ba42676), (429,0x29188e0fbdef7372b865160a92accc130126e5042b745408cd084847b1629712d1ac25c090e2ee3e36f560a9ead4be5ee00), (430,0x4271b49c8bdfbf30cc697f5297f8ee1c264f87e80a00914810d2018df89979c5a9aed33f758a890df42d20d0e76c6bfd10e), (430,0x6b6d68a50b736b6b7cbf2c6121d2ba8aaa436eeaa7c5b7272aa6dc4a5ac18098bd555056f022b973b9006683e7351574be0)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem checked_562 : ∀ j∈List.range 8, cell 562 j row_562=true := by decide +kernel

private def row_570 : List (ℕ×ℕ) := [(431,0xadb07777d3e06066dc491dfed65efe2666caae9c2c4e3bbd3b1f0630418dd91b4c165cfe1aef1d5e84fd1bb0e0240db4a75), (432,0x118d27489636eced3866b3fe87be14585268ca4e06f40a54c2fd0f8a786a2eedabeffdc286215ba73dca71f1d1f37c74969f), (432,0x1c608fb5d8888f80c745e75bb4c6960cb786d900cab144365580a54e235c88a772c8d59ad3403072b5a130aa2b9ffd0789d0), (433,0x2de164898ba47df4d6e38cd24b4666c36daa0acc11a168c4e1ee84d31fb988031e4a524f8d3260e200a35894a32d196477d7), (434,0x4a2e0819019486b431cf4fa458a80bdbac9b21c5836ea18150a3402293522a110587bd48cc225b0d04890901aef0caf56dff), (434,0x77ef36ac441655ff1516b6e7963ac8202de64b1f4cbee4d7ed1480c01822f16763d822928b341b7ce3ba1e2a6f49309c0a7d), (435,0xc1e92aa29747754ab9a3763b3da1e76d8628c49d543e44e29bb93273f3a9dc0effe848f77af575a89bc67fe799a1379addb3), (436,0x139842dced62ea86fa19a32f83df84458f00d0b7f54c0e7c923e710b92743c84509c147750a315f751dd564602684aae2d052)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem checked_570 : ∀ j∈List.range 8, cell 570 j row_570=true := by decide +kernel

private def row_578 : List (ℕ×ℕ) := [(436,0x1fae53557e9cc5312c0f30d6da2f3d381d476b6e7a390367514fd0fc042a22a509ee35e693da76a07186b6499fc88dae22583), (437,0x3338d479f9601560969c4217850d1fa3d4218345ff99b3f8faed46f514aaffb5f5d6e65355b1674eb5c602a09c9bad2baddde), (438,0x52d0e9dd8e4365331bad71278df6ff332507aba9983d11abd56c97bec4db1a35423517011e269a5f682840f9e72ea4f4f8286), (439,0x85e5c853defd6e352ddabe3b802f3e54720ef01362fc8c6ce8198043957b69831a9d5812bb03f2ac45d58384b9ce0d1e56edc), (439,0xd87c8dd6859a4f5673800e3ba66d643e4c0e7d7ed5f644818fe2c133ca47da94b9b2c3a675700bfbdabbc7d65bb18b2ceea70), (440,0x15e04550676f355b529647e6650e499d0d8f63b8bd55d3fbc848622874b36b2c00e3cc3e6f2e61c342722d674cf9742afff830), (441,0x235e8e62891845dfdbaf4018326f96a2396d95a6e032ec5246081d4d95ee5fa509c8b3dee5551b15a65581e38d7070183cfdcb), (441,0x392f77f4a2241ec1a59af429bf73932cf30368dc0bdac5dc87b640417bab79edbc98ba89bda2dacfa4ed0f6cebf91a01d751fa)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem checked_578 : ∀ j∈List.range 8, cell 578 j row_578=true := by decide +kernel

private def row_586 : List (ℕ×ℕ) := [(442,0x5c753177ac8df72b71de56915f40b99d2ec4951c2b6f9a0fa20bfa2ac02266fc12b8dbb7a8fbb430aa1d7e17f645193d82c323), (443,0x957c8394eeda255c9db7bd529a455cba8cfc193679adc93a32bdea639ccedce766b91747f2845934154d8caf430168d3eb1a48), (443,0xf1b0cbc199f4d3c5ee58b09b8d035a8e54481bd4e9cecffd7eabf5e65aea461172acb7345ae2b92151fad197ef4b3580d867e1), (444,0x186c45c5eecd81b2da0b75db83dc2eb97ec443575c00300da11a1de02e98eee4eeac4c6d44c36f4b4f9fdbf5ad95f336b2579c9), (445,0x277cb79686358f461315af16b25c840686ef318d62388899a6afe34c60c7d008337ce0307a04cb72fed5d7a5755c1460a4e4163), (445,0x3fd7d7db927a0f52c824659afffa4c692f49a0f7995cb4d9d7d6bb11030ee2191c5baa1546d5918d243a1d51f41f7ec9e7425cb), (446,0x6738d676786f2aed215948f1aacc202c1738a18b2c84f371d3507015510d7dc0197c30466163d666b69533537e9cb44df7dd641), (447,0xa6e3dbdd2fc9605a421c9f91a8c9dc22c5b21d4ac7a06297a9c07cffefa755a10890436e86714c6f60cc4eb71973d456a266272)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem checked_586 : ∀ j∈List.range 8, cell 586 j row_586=true := by decide +kernel

private def row_594 : List (ℕ×ℕ) := [(448,0x10dd43a5667819a73204782e332f21d4c1d1728391f252de98e42e0845aa5b39a6f2c5b872e8fcdfcf37af00bca2a1f5932f3341), (448,0x1b442eb33f82480dd78355cac2b2b53bc848a4bfba84fa7b8cce36e96411131caec0900e37f0fd9117d38d3c82e144fadeb0173e), (449,0x2c159b565a371b2395d3a0c0a8923336b58072c9d07044937c81e94b19f5c7bc0c00c306204369bec3edb697c7c574f89f65c887), (450,0x4746a57a9ecd419793ebed29c4fcb6e24deff608184e6b2bb2266befbd43f2ee195615d20a6dc81f4d55fc8bf60e0775b25152f0), (450,0x733d4d8e47723dcdec4242fbf0fc4ffb937d68356e87d39fec5a527e1557c4a98f8839a3b2ebdca87a4abcbee85734a423cb3eaa), (451,0xba51e8a5836e8f4cc96ff57d3510a0165b883765881f789203e52a2b9f9c9c1f026ebf9b7466d328af404f7f1aff4a92c79a2243), (452,0x12d3e4e44c8a171569d452ce38262b1d3e72d611c141f4f7fa70296f9a531c1601b69f2f8a1e9eeceb61e37d439c3bef04bc39db3), (452,0x1e70d67b3e252da5b767011cbe98f52c4d905a8ba9a4949bc9505301fd110d08d238c07be903bd02eb044e419d3c2a9c53291982d)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem checked_594 : ∀ j∈List.range 8, cell 594 j row_594=true := by decide +kernel

private def row_602 : List (ℕ×ℕ) := [(453,0x31378379723257c7249cb1dab03a72656dd41ac5ec8e2042d9ab0bc3d1f2ed363f1f2739b14bef7b03ee6b02493329efffe52e9b5), (454,0x4f92fad7a6fe3c10da347e89623a55379d58f089763e3455880a1340989130b819e04965c7f855b55cdf84447468c3db889bde34a), (455,0x80a7f094313106e598c64370cbfe9021602b0432074228b389dfa99a5acabefba98cd7dc664496e6ace25f4ea4cb99c321ba3f723), (455,0xd0030d90950d8c6384037b7105f527b8e53945551110266b28344563862c1fb56e1011857a025236343d6fd69c3487ccf52736a7c), (456,0x15050aacb094706b7fbbbb6763d4718ba88e84447f6bc65414ada302a444b1794dfac7fce0afa8592bc596d55de6fa548d7769c07c), (457,0x21fc1ae594204a0b43382826982954492ce92d0caa72d1bddb61fb07be1b1e3162fcc7fc8d6dac4cd7cbf6126dd8a255b25d771b90), (457,0x36f263b2855cd410a827a504aeea9ec090fdd0f58798df0381dcbcc0c3d2569f015113abe4c0f480f66240c25d389bf0a213c02436), (458,0x58d6a27faadd0ed002a5c055072d44e71da7ddea585a3baa18f67d3c8ea689ca10fa86e1ceaa55191fc05a969b1982107b6b9e3b42)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem checked_602 : ∀ j∈List.range 8, cell 602 j row_602=true := by decide +kernel

private def row_610 : List (ℕ×ℕ) := [(459,0x8fa27294b6d1330c06cf9359859944d737a741ea01c2aa4f593a37ac4a5c28ddae280f8bc4e9a28ac7bb781641a233140a453a8aa7), (459,0xe83ab61c2baf9fd0c3d9ce3e0e765fbaf2a42ed9a2a088af9f0c476e270d0f57118d48897c5dbcb7e31096f371099f29c36137f97e), (460,0x17778512c5e5fcd4652b565814cc0f43591708669850564e55cd0d388178be522b26c716236c8bf514d476e5629594511e830febc76), (461,0x25f0ffc8efbe83dbb1097350340194f4eebfc064ab8930daba6e170bd147179f77930ce69fd16a62a7846d5d2d50fbabf824e8975e3), (461,0x3d580b23eb769301c283a51d31ca4526aeef83cf258d626211b7b2710efaa08283cf709939e7d18fbc6c0648190374ff6847f0a73a5), (462,0x632e67afd8c51adacda528cd46a99f4ac93c2c990141ff0b9501a1f352d8e6b41022fbde32e89dd587c4fb03cb7cdb59f0bfd4c4319), (463,0xa05b616e586c0de5f8dff8adc8799f5e01f51a24bccc8f1ac35f330ca9191c0a348e20b4a66e9c450e6ad9df74b068bfd60151bd0e1), (464,0x10344272c85c926045dce2451e57cf615b971e25ab22e99511ef833617a85dfc62e73550bc7daf49b233257176256dd0a1a489a040c3)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem checked_610 : ∀ j∈List.range 8, cell 610 j row_610=true := by decide +kernel

private def row_618 : List (ℕ×ℕ) := [(464,0x1a32ef37bd7551fc61b52ec1b5b114d8bbc311af281028586d6b1a14eb6a076d7a6fd1e0bdacd688f175f2537a7dbb9735a05062fe13), (465,0x2a5bd14736f7847824d32f348cfa3d1418be0ca92c0915130843f4a9540953a165d65e808ba653318eb845bd832327ea0433686a8ce7), (466,0x447c5bb9a0aceb547046f12c05368d1f19947aead02b1df8ffc0c6a2f1e91f3a678809df6406b7159b8d2e5a4b9d6ecec3e04f8bef74), (466,0x6eba6fd3bab8cc92ec3b85b490c2a30637d39168b60e5354c157fb270b32430b5433434de1d90b88bb23663bd64e22f31556005980c0), (467,0xb306b682e8e8ad69688a216fdd517f6eb0d089464902a36204b030b602a5b1afe17280924f60407d8f1302e4d3acee0d9119aa34e08e), (468,0x1217368fd0457be59b0f9e615f23792d4b0c2a19667e7ed56cf096f06f7131e7d329da91eba9f417c23441c261ae250f9b1c130fc0178), (468,0x1d3fc6ed8c550c48fe151db09d7374445c76acd16fe1471b6de02318ee4f11765a7dcd5a64c791687ace646a77b8735f4c859318a5b15), (469,0x2f4a4a06147eeedfc4ef8467eea3d7dd724065c4a8ae8dd2312489e803944b099533fb8665c31d7ccf09a7a70cb65d22aa5803f52caf2)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem checked_618 : ∀ j∈List.range 8, cell 618 j row_618=true := by decide +kernel

private def row_626 : List (ℕ×ℕ) := [(470,0x4c7587f50000ec36f4ab315b49a8ad747f747b8c14f5f4672625f9e188a43df62ef07af1c2b8fc935d773ffcf30ec07a17c48ec100d1d), (470,0x7b9e9e6ea7d815a0bc3c764561f0e24d28c2db1472c3a12cf3859c0f7627fa774dab3315085acfeecff2013b5924ba57865dec3043d0b), (471,0xc7de7841566378804832e7bb1b294b14f637b20eac7c49e12ceb054fabef5622ffd53c33e40596600b08ea0aa2153429fecc785274d7d), (472,0x143264c4d3e2294eb8bed84552a312630623e85a9024b932d532bc5f5feb0d22cb9de83684b7ffd01fe88f641accf3e57999022d1bf925), (473,0x20a7871b42b472a1b5c87c8eddfa1c282b57e123ec2171e50b1e5b374da23e9b5b5bdc3dc7d8deea8eca1f580d19bdf7de4876683eaf8d), (473,0x34cbbddaa9e943de72e0a88db7cff73c7be951b7405eeb8cc0f8695f61333c11c032ca83e73817d2a289e38fbcba2473b689bd53621275), (474,0x555c57ea449d3a1d5790a81fa9a40d292b6d111f95ae7447d7d377031d72d941cbf2fd508310773d5cb667a270c2808d58cb8db8bfb445), (475,0x8a0304a7020778b362b764fcfed915e65c3a4e1757bd9d2084ce126df63ad2ae3811b48ad6de87a5cd6a135c159840230679547d5b54e5)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem checked_626 : ∀ j∈List.range 8, cell 626 j row_626=true := by decide +kernel

private def row_634 : List (ℕ×ℕ) := [(475,0xdf236e7df889de1945624a03976ead61b9b522f4aef0872492a272d8272608fb102ef7aee442f8588e4cf32a245bd188631595b209a14f), (476,0x168c58df63a5082f9eff797cb4d44ec5cac8633a6c2ed719dd5dcf5fe4ce09dd11b112b9aaab7c2b9a26a206ca5f94fd8082627917b89cf), (477,0x2474c533fa6dcbe003ede00c995045710ddff3aab04fefbf880d72ce3b5a3075b0021dd9b51e992b851701eebe70c5371008a231f6fbcd8), (477,0x3af1496d063bb4c9d43b5ce4e097698aa20aa33efd2b9d5d1946d83dcfea6e8b5e657659a3a65f5f3d9685e9042c7c8458cfda025b947fa), (478,0x5f4c76463ed9cf3b49f327945dac386d9f728aff432534ce24ac5d37af1fa5f84d29024d16b7d2ad6fda98e84b6e8e17f51ad7823cf38a5), (479,0x9a145dcdeebcd9cb74de9c5d78771ccb7af7aebb02cdb89323915fa751124c51781218c39dbd5b59c26648886e7dbe15a31eb931205068d), (479,0xf91debc9ea0fa4448e48600fe7b88b2b374c31628dbcf6997b311ed8563acc53222062810d1bb63d8c3469dadc7956f5708c11a4cdc993e), (480,0x192c61c7213034f4be301681d038493ad8e43a27af07519fb68fa1b51485d02ab3c67574192b80345fcde0b4211bc151b490ae71ff3a55dc)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem checked_634 : ∀ j∈List.range 8, cell 634 j row_634=true := by decide +kernel

private def row_642 : List (ℕ×ℕ) := [(481,0x28b3521bf0e6b3a85eca57644b9ddf0fc65432e39326715d8b4ca5a66ca9bb44706067869b01bc4bff42faa90124c65999d733481677506a), (482,0x41ce076770f1231138d97678f33969517b4626bb5a1cf328a4b671d3a31a2cc6f9c8b22d6fe731e9ce74d4d8df1e40856037507fe1d27d76), (482,0x6a64c64ba06f6f1b6e046cc91719ae52cab04ad0e9f501337db634a5a17f0b44d38c46afd76ae85016f735d30a96d44b855d59dd8c0110b2), (483,0xac049a6696884bc1ab038417a92e24cebd09b9869cc7fc38c79678904b2ae486253c297df389b35dce0623b4d1781fe9ce8c2001cfd9c9cd), (484,0x1161eae3b34406a3a22fc944792231ac69833613ded822ec420b3be782ad0ddc5266d0dcc6cbd576411d3e8361db465d7ca7f5cee9c401c59), (484,0x1c1aa8349c2ce9c21124e4b6cfce1228580cdfd4b369653c763e38e8bce554d4e180ac8d534eb23488694c06068cbb2e9038b81d076a2e0c2), (485,0x2d705ee20969e60e87ca151ae08084da6585abf93218780747221ebc378af604fc09037b4affac38308d546d85aa1ad23c78eeaeee54eb05a), (486,0x49774bd6d662d9f928f8e79e102206d89e87faa9d73e109647c0d3d17a2c6f2a78e72d4d747e39a51b4f747d5c0ea2fda392c6b0eb322944f)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem checked_642 : ∀ j∈List.range 8, cell 642 j row_642=true := by decide +kernel

private def row_650 : List (ℕ×ℕ) := [(486,0x76c7c3d32227ab8bff8e37bcac2e5287e293d81748a88380fcc21f75b257e07a4b70aa261140b92b9617decb77ffab050847a12795bb3d1f2), (487,0xc00b7b5d0683f8fc42e450d912fb51897ccd2bda671441f9adc367dfe145c95abf33196f5d92d5d736951425940c40f0335849a53de7e753d), (488,0x1367fda606e7e4b181666449b535ce8288dbcf7f01e2c46320db241e6c5983bd97b6e70a203fc4fbd93cbabc14d357caaa99d0dcba04d274d4), (488,0x1f60480d2aaa0ae27b2a67222018c8bd3656cbca2182460010f2112bcdec206eb46ab0d644d0b9bbccae5409c96f59529fed430d159d6cb989), (489,0x32baa5bfdc4860902e6aa165cf6968234317e2485624bf5269c9cfb4c7755c59fc2cd990a700380be2634a8aef9ec37d3eec3caac433d6083b), (490,0x5204e674e12aa2c055b77580999292a8b9e7d428051998c1c928d4ab857487d9f885c2e78dcaf4ea6e39f13838eb92b5eee543e9d04ac3874b), (491,0x849bee78e2c84bbf985a7b0cab7c3575f8250da8dd5b19a890f202efaccdfd4e00570ea4e0feeadbdf6a7363e8069032fa31a224475d811c9a), (491,0xd6673f4f1d6c1656cb6ba17f9935019f25fb6c01608ac54c34f1334642ab8e26ee00c9627ede5a97093f9f8152305f307e0345fd1342235703)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem checked_650 : ∀ j∈List.range 8, cell 650 j row_650=true := by decide +kernel

private def row_658 : List (ℕ×ℕ) := [(492,0x15aa6136bc9ad7517a0072602a122cadbb27dbaca4c7ad6a9ee3f7ab94c2084fc98413d502cb473ffcff5165b0194685d6ad24b39095f445d67), (493,0x23076cb28df255946a0955da35ff049fed3ef8baa584e14ae3d9ac39ad9bacf0ce682033efdecbe27b6ed846e791f3acc4ec33f42bc4bc38869), (493,0x38a297dfc0f805984e96481ea6d924d8eac822e8ad1a4e020765bef105efab976ce98d66ee19f201bb0e008f666ab8a1b70d041fc9a0e1604e8), (494,0x5b916ca9c84de5c9cb2ccf9c6f09a53a231d09ccba7d3237a9eca46bdc34f06c9f9793743b958fc67a50e4520367c94fbaf13c90b080fe34fce), (495,0x940c41441bc6a8e002bdf5906161a2e18126fda7469c02fa9ddebb0e10585c1b3b294ea5f4357538b742b022d57cd0b6d251efedc94c8a65ac8), (495,0xef5d64021811b43059cf45947d247baf5c041edbe2f7ffc583e640552ea12057e7fa836af48a57333bef1a49fd70101e94d6a2039d4495ac81e), (496,0x18301b3fc4de82ecff91e6364d09ecf04cd0de91b37f9e07b9f2f91dd835be58b404b070f49e9edaa58deec517c63ee3181d2620c7b2eab4ac97), (497,0x271b709e61d8990ec12502032fdff5fd7a67db3c0e882a12994381165c2cd6ad9207ad3438ed21df2c660cac0233127fc0ccf1817a7cb0461062)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem checked_658 : ∀ j∈List.range 8, cell 658 j row_658=true := by decide +kernel

private def row_666 : List (ℕ×ℕ) := [(497,0x3f3a9077175d696f3ba65bac57d91cf20d458b0539a44015cc9fb08bd48b882f2b466556b592f2bb0070a81c57a16484e65d2d2785028849852e), (498,0x663a8c2bd69589ca25c3123e2306a13755ac4a80c3eb32765811b8d066be1087a3d0a711db4a66770e0feed85391875b97599eeaf2c4427ee3f8), (499,0xa548b83d1070558354b2e8bd80e1bd58390ef1d8c8487aae08280ff004bd34ca2c631f17345638f3be51237468593ddac46129cb932b68e05dbc), (500,0x10b3b7e5e04b873e3ff06b31bc0e7546fa3d1dca219e727744b71b56df2f62f1be036a03d1fd9e39b326dfc28d35d7baf9870f04655668e4d4520), (500,0x1b0102b517199c4b509b2a47f3b382584e7810ad905b40f30a719aba99fc1b4d78fc9f4d2d0a1de8e2765da92d3e62d35309d25a7cbc499b99c8c), (501,0x2ba900ab9301f9d50db01bedb7d0678e40207e3f60d55953f1f33f96a55765149203bac9b245953a80965e0e58c70df1625d4800ade831740f40a), (502,0x46970dd3a4914f719b6173d1910669a62ed1fd78a20f605930560a4aa4d9da1fd4985b2c0343fcfcebd0dd87fe414f2efe49a64960aad6bc7084a), (502,0x7221673d76f155741642707420ddc732d5a6135091fc15a74eca697ca65bb0548c28bc0e104634e06f3bb6322ede249a428d9f14edf97dfd21e74)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem checked_666 : ∀ j∈List.range 8, cell 666 j row_666=true := by decide +kernel

private def row_674 : List (ℕ×ℕ) := [(503,0xb886e59068332b7eb7f238186115f4a505fcf7405c65596a03bdce01624b6c2d740f0a93338891aebd1cf68ec4382968a71dd2c5c63c5b861bbcd), (504,0x12a582b8e65997c277545e8542712df0723d6444bcdb8a5aeaa0eff305b25dbbd31fe38cb3085880c5a6a8681ecaab4669c5cb541210d52994b9ce), (504,0x1e25d83265f5f6abbd6b7c1df2f3ccdb9f4925801c09266c450b9f316510e0f699df0622433cb18498619d1986c97bc3a5ccff83ea1130706699b9), (505,0x30be437b8892802afdfe0070b246c3573d33bc89aa88a78a8938cac65c7358c4f494dff6411049f75530c9c76f0529d1fefb8fa02cd53b7dedcbdd), (506,0x4ecef10d553b278d691869b77d189cc22de9791e4f4be32b687bb6cb97606071fccf1a05c84a4c563d708acaf1eb18c16d71df74d3806855c99a1a), (506,0x7f6afba87762dbca0a5175b9c8b7a10946b78df862cd739457bd3257ea62963b642cdaf48db93df2dc7d4b35a2e333e657aa19a7d85a031d31114f), (507,0xce02980f7b191e2d906aa038cf1ec0df89dfb7b3fc46e72c19e3ae6b4052690cfe929b0722c33935f0f9a60261e2b7c6ace2e5a06cbf5a2d3d41df), (508,0x14d141e3571cf9ff8ff0acb4dfde6c8904cbfb8080f0f45df49c95e0c91e6b4508d861bb96a4fb7bd47d91f6ead088e7b8c3b23794bd45eae42fd90)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem checked_674 : ∀ j∈List.range 8, cell 674 j row_674=true := by decide +kernel

private def row_682 : List (ℕ×ℕ) := [(509,0x21a8612f09b91601a258dcfb07307a7b3c49d485e6bc3ca7fb4407639388b1443e698eb9f22257552dac34dd43e5a5f2ad65f3c3884472a1d8733ad), (509,0x366b0571725b038bdf8436f53146d77921bedbc97630c02e5ff9e6180c70fc59115860098481cad689715b58bd339d90cd1d46aeb4e17f855082f1e), (510,0x57fbc5225c815840217e2fac17d0d9db481c75a994f0d07f3ade2f6af9d579f6c16c983895c88570580b8f514ca7bc95c44d136078414f8e97cc52d), (511,0x8e4095b694972b5d89b933cdf5f1000be40dbe61a01597b9f61e32f40df9d231d384608c6273d64c9e466fc6cbb58bf4a9b5a80e1f417050da27a57), (511,0xe5fe95130ea01a1a87635113dcfdfd6a96f4acb0ad45d196f6377497ef19ae9318e6bf655ee7fdb154645edb3d5d023acbf43064e0954372ac785ae), (512,0x173db4af6a4403362252d029a49b141b3f272437065e425f2bb7181876fdd92c758d1fdd5040750192afb44a886e4e823b4c56b7a313c62d7d250caf), (513,0x2593865cacbd5ede2e6dc5ad151b8bd5bb6d4facf5211b06efd291211b259952b32a121e5f49996d8a6137670338428944f7804d2238aa76281cdcc4), (513,0x3cc0e9cc6df03dc3ead725d79c63317a1516789893c477ad63b2090187bdf4f622fe272bf9dafb7693d057917aac9ed1c168181bba48b440c7aef7b1)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem checked_682 : ∀ j∈List.range 8, cell 682 j row_682=true := by decide +kernel

private def row_690 : List (ℕ×ℕ) := [(514,0x623a0e5ab2c0017348841e0a9bc04839def2be27b51f94ca75e285f6785652a4e60f8b1e005d4c4d1d5d34f3600d9df2ace0769c44beec737104dd0c), (515,0x9ed0508ca3ccc01cf3467ec39c04a9c60405860cf3a886637f01e13cf7f4a9398e84078e0fac03ac37eebb39a9f94ad41426bd299dd7523ca483e2e3), (516,0x100c56802408d9c535627f5b941c5f46fdd3b2e49709f3e5d3299cd98a26752454e8064862df8d243eca068271ba3efc90ed0c3e6f57a115afce6450b), (516,0x19f2637feb0d7a159c4a2acc93d603d6b14337a38fab24fc7d08a1aebe32ecf6b27696be879fc553dc1987013592706130f2c55440f124b66ff43ed99), (517,0x29f3758f1e10d5861aebee7bb4b999321fa408d5030d32d7a6b07334894bdf50c5239717205f0330a83e31f512fe8a4159ab333bedd2350b6dcb4b81c), (518,0x43d3a1791f378ef5c75d57c9784b71f1e28a6b15077ecfc2dad5f77fc5301f67b12e60b762c516dbac69872cd1b6b3e9af0b20578714e146e558eb05b), (518,0x6da9a2e9b2512bfbf6e61b8ef392e1d0c1fa57dc30780db620a41c7c02f2edc543c9ca10f1a940622ac22b0b59b27e5f408ed5c31ee9602ecd046863c), (519,0xb14da5774ab59bb4dda8ddd068cb639ff780d27cc4d40411d0374af2ea57163c532b1fa8162a4bbeecb2d14c98df1e0f70ec1102227801d8d97bdba2a)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem checked_690 : ∀ j∈List.range 8, cell 690 j row_690=true := by decide +kernel

private def row_698 : List (ℕ×ℕ) := [(520,0x11eaa4a02a07940c7e5edfb926573ac1eefc1d6697d8bb15c0e27623a5ff88cf49528d33ed6b7ab3cbac811b0767302805d4a0e64c5f1b9a2d3723cfff), (520,0x1cf7b739bb868ef8cd946e8c4eaf6abc12ca615cebaebc1c3d6034eeed6f3be8acfb4512942c9dacee144f0766164e3af8ef685ed10636869cb3fef0f1), (521,0x2ed5c796ab7bf42279f2fc1b01aff8c53428752766936fc7ff4e9ebd3a9f2fe6bc9fda99685ffd0f342d4d63ce87624123752fb06055784863010f5ea7), (522,0x4bb928451d6d5988651baf99fcb652af4895d7037635360fa929d89860d5d9dbc2e567684ede769428309b1ece967aaa268caddae9030e7ce641142eb8), (522,0x7a6e0de14aaf015b11f56a24d23f785fdbac763af7792520f9fa5e66c57a994c78bdeaa0b6f5cefcfbcf6dd05bdd78259cdabc5cc7855930285b1ecf56), (523,0xc5f20be6a700c134a91167b163fc406976b164f7fdcc817168b42bea122efdadda45049651c482c02cf8c3dad484c541813bdc6f77cfe5fff024fa9a68), (524,0x1400a24a19096f940436841c3c75d221b0c83f8e2c2c1cc0dc13773dc54e01855dc07cc857492248f0d235fb032835d595d309a43bdf4c5297597bbe275), (525,0x205713671fcabaeaa3e54fbb4121ba6f8a6e5bd3ad43cd3ba18236a7edd05abb4f733d1653be844c441bb86e7fe3fe8b15d537fb0ebff8cd5a1fa14ab1c)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem checked_698 : ∀ j∈List.range 8, cell 698 j row_698=true := by decide +kernel

private def row_706 : List (ℕ×ℕ) := [(525,0x3449aa82a8f71e59ff664d20f73bb9a7a1ee3e5eedb3a4f4313de09fd9fee5d17ce87c5fd8d1a07c11f8d1e984fa5487f62e292202c36f2f739b5ec79a9), (526,0x548a09326baba95807bd0423255790235a207b6ae487198fb27e964183557cf7451f3279a0565254f527ab6e01dcd3fd6b987187e640ba6453cf6300103), (527,0x88aefdaa54622d63ff8b9ac3450c0fffa8fd6509c582f6680e926249a099716fb561260060a50bf59bc820060ff2c46bfde3e60170e26f2cd0bd6cee4f2), (527,0xdcfdac0a217524d8c3239d69282ef1e70ad17fa258ec9ea9dcc6cd2b5f896c1775b27ed7ad6fd19ec023a7a1276fb09b121b82da0bf0508dfb3b86ed93f), (528,0x1654cb29adc2d420ef99de4db9a5ff229b7864e3a18eeb361f146d46f86e841f3991678c40062a1d515dc0d0d9ba28494841debbb36feb284653b6eb5129), (529,0x241af3660e18de00adf6db92b3d9ace2f8e3a3a51e090a4d928fdce0dc4cc6ede907b3808848cd089ff349ad4985353ebd62e88d8e310b6b724d493cf9b2), (529,0x3a6010cf7e013e2f745997b07a81f09aa48e9d8402c026a8327fcf1f11a7246c4835be0f2d5d70b9a5262e002a86bde87275286cc38ed13e6919f3343e16), (530,0x5e61aabf592cbc8cc5da1566827d3b31f9c69de4969ceff8934ba59791046167271bfd3c0dc520f8081fa23a3792d8bece5c1cf207ee0ffff5878754043d)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem checked_706 : ∀ j∈List.range 8, cell 706 j row_706=true := by decide +kernel

private def row_714 : List (ℕ×ℕ) := [(531,0x9898bf595e3170cb43dbd49d01e59ecbb1c1e00a67e6f66ff279ac50adb340c2a7d14941d1e73f0dbf496cfeb705c1f3a4cf27aa341c5ec4b8a8aa55baa0), (531,0xf6b826378c334ff47abe7b85c1b465016c2474b96750ec4257ca82d10514b33d3288d82648e8f13627656d45a243ac7467c23629fa23ed5ab4460cb109a0), (532,0x18ee5c23e0aade21b7d3d13669ceb8271544e77cc262818ffbec4b9f10e590d9a77acf31c89ad86938237fd7242a11b323ddbc7702d5f5bf2917b2f552d67), (533,0x284f0afc35c9f368b724c2902e1d7713a0edd0218aedd9c670a440da905ff46eaac154c8ba63996ca9c302ae5fc10c48a23c624e564801ff58f2422d72f17), (534,0x412be612dbf03b586c21152ae331eb30eddb5d3291a3ccdbdae3dbcc06062e36b1a2f078b24a9dd93778178119531b7c3a6264a028b1283cc17d8827a8c4d), (534,0x695ea40fdec01b8e1a5288de22072d373759eae32a665e0685f759055aeedfe21a7a52a3a70561e31b503bc00578227d90ff74b566d8021802e12808358ad), (535,0xaa5cc85f452c0233cd4c70d665a5406bbb6465f2c870b0556c805b67054be4975879a8dc0465837144dc8847fb7d24116e84acfe189badd1210266bd1f6f9), (536,0x1137171894cb69e4c67a064cf3409b11976ccfcef84af9c59844843cb80f1dca76299e28ca561760de30ea4985cd811c391c90ec9a0ad0689dc6bd91a24508)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem checked_714 : ∀ j∈List.range 8, cell 714 j row_714=true := by decide +kernel

private def row_722 : List (ℕ×ℕ) := [(536,0x1bd569d5c747edb6b708ce380064a04b7384051c6996f64d304e9de90aefc21204252c390ab84b6a5e77c940966844b884aa834f513672a260f7437836803d), (537,0x2d006ab5fe514d8b0bab1bdfb0c046852b5d1813cff56babffc02fd4002c657aced10ab6364075a12e0a0a8feab73837fa62e2102b0836edcd3f8114851283), (538,0x48c249c9d2bb24f59313b3b8515dd1bb8a03a89ebd0654936d7f21098d3afbfbe55030498b6814808346cf2d1db33209c1590a83fcaf62c7de25c20a46c38c), (538,0x75a31c012901b776e7f001cb206303f8327dfdde44815191d610ace33d21faf9a5af795efb93eec6ad2809afccc656d9eea5dbeac781d2ef803effa353f50b), (539,0xbe32504189aba48c25d64502fa0f882451389ebc1beda89d00463b7e44161cf0dbed3879e20c6fb0cb29bd2cfbfb56e6415442b72cafa965ebdf5d86578b2b), (540,0x13382d4677969a1ac4305205ddf65ff1653b62875a97b51641683b3319cb46431e8ac9d4ed6ea1cd8a70f8be8f5fdccd8576b9accf82c5b390122b69730bbd5), (540,0x1f12f9b1ec6e9796744386595b9293087d234098b4c5b53005c32f96fe56f2f3b56197233a5f271cc4acc45fb02ff55ef0e05e49c3d90b36f40d8e589fc6592), (541,0x323da881893de40cc148d3edfb755e170f99e141b9cd45070af10967b5c5162f375045227ddb1c83a91ccfd642078fe64281e29a0a5c4e5cc55813521175a21)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem checked_722 : ∀ j∈List.range 8, cell 722 j row_722=true := by decide +kernel

private def row_730 : List (ℕ×ℕ) := [(542,0x513ad0ff88f56f66554b28350849a3f74d55b91dff6164f70d99e3ddee1a1d26405ae88bbe32678ecd35a85190a002f380791458a50597263f52657c700e4fd), (543,0x8355334ecfa2b7189d2ab493c45050bbb340864859c9805f6b030bf0175a816ffd408c2cdc7663ded09a36016216c573de939106b31a290efd6e5a2a3ee7df0), (543,0xd456fc382601298124a0a20ffd335df4c1aa6ad14f6ae616a7dbb431e894552274f7852e7a4b993b5e6b8ac06459d6ec0992deed8672338c1832f17174e2ffc), (544,0x1574ffa0060542dba7d5d8edb76aa026b05343c67c1f6233203211cc179a9a64e98bcaeece979dc404bcab73b487c55588fe3a48599fefb47dc7b03a692f4c89), (545,0x22b11e0a2e1f29e9d7651622c2f8e90afecf5b0795723149795f55a2173bf5d4239c5d269f8fff8dc0fd65ba37d3baad17d69b32200c7b70f59eb2d4ba6b3d0d), (545,0x38170d03eb5b4966b2718e030ae5c38ee17b5af3cc39eb6f8d1cf87d00d841a39fc577ff398d09d3cbe51622ed2385dbc4cab71651832a29d5377604f7815e36), (546,0x5aafcf98a2f7605fe2e27687982d0cc7896d524fff77ce607ae400ff4c1d7d8c2924b5355ab81fc6ddf37bba76180abe73b6f3c7b0519a4a666362c8756be78a), (547,0x929f7b13a141bcdad1590b63230c4fdeb2db8d71e729421c0c9433ae49136efb457e4a0a1ca992ec304c64dbbd8720117be5a94ee82944000c9aaf7412df677e)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem checked_730 : ∀ j∈List.range 8, cell 730 j row_730=true := by decide +kernel

private def row_738 : List (ℕ×ℕ) := [(547,0xed0f9ec64b002bdefce9e28b1441839a982e0aa0ceef503f9a4d4e8a750bdc8143c68375cd5beca046053c7df9340f83d98fc035d2b83309f9dd1139447eb544), (548,0x17f48280edaf1da8d0cc41f82519cd711a544d677790c095ea78f212ae7ada1a7e2c73d4424e43f9b57cb5910c14c3c2645d89efd4b6321dc81319be5bd6864c9), (549,0x26bb155d461dba2454dc01712b862c6a0980b868a0dc3823e4549ce326492b4dd4ae77b70be7765582edd3d88c6fe5340e584cb63bff746ecc6bff63d88904ddd), (549,0x3e9ec6358276d2f1ca57f3bc2e5d71aacaf9e386c73ccac6008b4b5c8a996409ee68ab910c441c78ce5cb9db02fd590c544304b1a9a9fc530e81b60b8b26e33a3), (550,0x653eaa2726a3fc87e214ed5dce2ad1f5cd29016c325e4b5b8a22a9d481ead35b3a754bc3b398e342e56864c19f458115d5108a7d8f397d599193aa9648ba3c186), (551,0xa3b1791653d991df6823a4d0acf91851cdec962407d6cc85084a10f3dacead2d4ad27b616edeb743b18a9b2af3752da5442e1295f5b8667d3a147fd78265de5e2), (552,0x108a90da17fee18a3729255ee30b52957b058b2cebe41e37c890cdc8e97e615bd7d1c7e73ed8cf0e28927b9d0198b2cfbc48e0bf7e448f57cd3e537f5672da6afc), (552,0x1abe798b13a205b5501f0c575554d0db0b9360b47d53e87ae745be7fee0169c2d8bd4bee954703ca1f9e4c9b847644946390fb5f7b318c4357ea29d7825867485c)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem checked_738 : ∀ j∈List.range 8, cell 738 j row_738=true := by decide +kernel

private def row_746 : List (ℕ×ℕ) := [(553,0x2b3d6d4947aa0aef9613d3f677b4234f52ce996ffc74236cdc1bbb3beeca2ae6f3390290b0aede52f2b80500555feda54613aac5ef2edfcc4e2d8f0507afcb0d73), (554,0x45e91fe2b49ceed0822127bdacee36e434f8022fa828986cdcca217870ee882c9a7693bb9ff636a109b5bfb8300d5d1ff65c880628685c30ddfcd4ab06132be083), (554,0x710831452eb5e83a441f74450ed0b4f4b05ba0bad67121c3b7720339b4eaaaef344178dcdefb138b48f191f2c008a700bbc9e1b08004c67ed754e4bcd6b16bcb0b), (555,0xb6c03b7d4b112b0049b2aeb116848605b8b1925ad928a609d1783e7f4b1d635019e7c600317755d2d2ef23d0e66f69c1a2fef5cca207117aaa4b54730f48ea5aad), (556,0x12779107ff7769184f35512d4ecd5a2ac18775120de78d2e16cc699b73a1c4550823158e0261fad0795d44015b2809d15840a87b07d136ff1bd96bc58952bc15549), (556,0x1ddb8fc83ac5b5f715459f447d090bb93e4c3d2617696430e02e99de741b977915a86a55652d2a08710535aaecef7f5ea53b06cdaf0c64532af3c77df81f027e34d), (557,0x3046298fb06801e58709e7a7d07dd17548b2a1080f052327e7f032e2269be7fa9b4f72bb9c9cdc1e17b904421bfb9632d6fe49c16d52e166a397dea2b095e546fc4), (558,0x4e0cc2c0b5d72d2848c62b68db26c5255993f734ad81662b3a32df8572ad5c6bbe60e55ef765bb2be5f4b9f983ffbddbe4e317b769e0761904f8c9c35dc67e078b8)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem checked_746 : ∀ j∈List.range 8, cell 746 j row_746=true := by decide +kernel

private def row_754 : List (ℕ×ℕ) := [(558,0x7e3107925c68a24fe6eb241c6f5f90f91b331b55535de0a259da0c0f632d8b01ec7e1fbc66d76f7b58f2cfcfd40729025b38ca141ddb407450e146366221bc4b1bf), (559,0xcc06fdb484fcadeb08d3252832d8e00a1c4e90eae77b5e68ce9633e12b7578361224a7dc59ff9e9b2b56aba10036792e77d203a68f95563725e2a9764502df7256d), (560,0x149df6bb451ada4f9432d15ca2bcd4186269514a91d22770ddb692500780ef30d6b6b36849147b44fe28faf796f315e8da51ffce0e92bc712145a37e710c7b70d597), (561,0x2155729ae2489db346b4e0f0f2b549754e12bbc1d654d16631b49d91c837ca39877ed41ced88b2f7a572fa04381fc639e2e8e5a4362c63c0f916f40719814021a715), (561,0x35e4efa44fcb24c9887b5d5ec62bd69d809fbc161fd43b9b6c954b128b5e027283c6a5e6398574d76f7d62e2351cc4305b527f8b51875184465eee3cc5591ec2dbd8), (562,0x5722fada637844ccdf200d7be6c95a0451cc4c86e355e8346303c336d1976d00ba80932ea74e490757b5eff8549b8331a41ad465511b9151a516c65cc4699f47aec1), (563,0x8ce2139104b8fb9afdcab11a2eb6bebb854bc1d46a34fd00b7a1728b0a7516c4c9dbd0fd57fd4e397b896301fe9cec8c68d41341fd420da041c4917e27d9feda21eb), (563,0xe3c7e0862fee4fbeca5945bf9a4e5737333d3e548dde72e6011264aa0a7526c307bd6cfb9d298abbc6de14b543cc67a22e659e34bdca0172b5cd88e212642816811f)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem checked_754 : ∀ j∈List.range 8, cell 754 j row_754=true := by decide +kernel

private def row_762 : List (ℕ×ℕ) := [(564,0x1704709d36c673070cedb04b649a2926181be9afe62d9cd47df2763bdffa5451e5b33e416b483dd39261d361acd504e496fa418ce7877d6fd2eb5e2901f5bd6f587b3), (565,0x2536efd217d67d3e6f426efddf414d39f010102384be3c29d9d7a5af49d10f2a7121a6a4ae14712e6572a8b17aff5706ecfa2b516724450e1c13323aaf274147c1d71), (565,0x3c2b374e667d31dd94d4311ae651d4ef1f2dfa200137ccd7168f8a295461955ed70a311562e5f17b26569e200413c475aaa7a9e29c3c0fbd8af364453c6cf9ca57f07), (566,0x614806301763de8242aacd6956be440692a2520058a8c0e28edb34e5f19713946a6e5a2a7e42df2a1b9797e3d6621bc986fe3ab09910342bbd3d5f7516fd56f68e687), (567,0x9d48fec4fe1423ff2f3e90e77013c04401d6be6e252278fd644faa152c8d6b859e4c73ecab92af66d4b1ac19a3e96571789d0e7917e49ceceac3b7664798118c261b9), (567,0xfe4cb7a216ebf83164694456686912135027d89e98e36b2240f5b427fd9526ac1107c152af04da197811131fa8af61d6b71c898b0dea3ba1c9f02484fc6e0f5744c8e), (568,0x19b2748015bd3aea8e41af80c0e0fa1da7e2bf0405b5da60049cc7ad237eb0601eb7256ae3e550caf17ff6291c9ba74d7f613be384b97d5709eaf66d71f3e6c0c450c0), (569,0x298c173db8f5187c804474c4925b878213c4a1014cb069938d70d2503c6dfc560795b2c09de166a2be3c7047c33a38cfa91354e461de80f25992f1ef1e349d08a97dd4)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem checked_762 : ∀ j∈List.range 8, cell 762 j row_762=true := by decide +kernel

private def row_770 : List (ℕ×ℕ) := [(570,0x432c80f3222246e90ba2321c70872d1863e134c2f5ac06bf3168c904a6b2684c2b68eef9a4c8155ef8d948ada071348b6f1b7d3319e631af8a573f5056b318434b410f), (570,0x6c9b6c7ed16da5a14dc303b31e0704a6764c43daff85fc71cbc0fd68818419aa673b170935d27de9c8d3ec817f5d6e16b618c7c503841f0731b0e0e2bf510ba8979855), (571,0xaf98c39f26d39fc626dbdb755eee3b54bcc2514ce3f9953e9373a8f47c573b31eae6dbd3c1d245d0d0bcc0c80934eeedb70a33a37c2589ff6857a4e9027bad4e178ed1), (572,0x11be7ef12afaeaddcd2a9d3a6f06851b17c66e5a610aed198bb00f21303f6162dfd414e711cc01fd3668ac957beba6cc9b8e0628ea80e1ea4818f4556ff24240ecbc589), (572,0x1cb0568ee593bdebc8948a2b16da4fd79b0222fb640d8c7d378b862edd368945f28d62fd1450e4dd924f6f71db17a23960a887d469b6ddd3593058b3bf3d53655841835), (573,0x2e62602b810a822d3669a9817b505333939a07e47ef26b9dbcef5ab892ac14e272bf7d0e110daa84c2f77aac8f99312527e9a3c1799367d4c8d01c3458d9b4e34626566), (574,0x4afe92323288da5f6c6105dc86f8f05e649e36199ed0847edac1f73ab61c100b2cae9b6ffec8f3912cc285a4023e8d91d0baa4e9ba2e35675629199a25a9e47a55e4d11), (574,0x7940613f8819d897a93a389f5401a7656cd27d5c1dc5e9f3f8cf4d8c8a03958a83635f11582a139a7eefd6a211bd5b34cb0e68e8df87ae07419596734308dd06b701230)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem checked_770 : ∀ j∈List.range 8, cell 770 j row_770=true := by decide +kernel

private def row_778 : List (ℕ×ℕ) := [(575,0xc40a4beebc6412d8cf1edc493bef79ef9062e298f3956997d65807deb939b079d16d1381a9ec5f2121c2ba41f6d0ac9f3f162cd7a5dd08172c8a7b0224ce733612a16ee), (576,0x13cf58b68f3c54a5f90c6da7f35d302b06cce49d0c69fe066171232ff7ba95a2a0cbd6537de83bd3f28828b181ea8037bd147c80f26547afcd2f4b025776b01c412ba5a2), (577,0x200763304b39ca53381710fa72e1256f9d1d9bcb741afc8b622a8f698037ca52426eaba09dd5c1550de191bd60157e79aa6eaa43f2e2a68e0e651138dcc05853ec1bdd23), (577,0x33c8d3416816ca8ff6a96870177499d02789826a5a9ca9d63bbd3be0313f45f889f5635cd8da7d810cae17cec5a50d3ebbf9a5527006f66ffc6eae3fed915a6ca832cc69), (578,0x53b9b990da71ba3a5fec437692dff1bf72f4d8d035cb1a6d8a23672e7451fadd6d3f1cd52a923a4a5cd10bc205f140a2c2595a2b0a5b929f83533937097d1255e2e2d074), (579,0x875e310f3525bfea28bba53792884d763b45251dcfc1b7dce4ca5042408ad83e6669676761d6187733f92b4e4d6f1eec21ab91fcb2e813cba11802725a73b041d62cebfd), (579,0xdadd21c4f563be2bd0a6703e168d2b8468dfc9b2493ef440ba9addc6a5c97b5e25a727623ab5a20f2f10486245e707e3d6d90b658217fdbcf5d74cc3494774e507b3ab79), (580,0x161dc47bb35b1d4158e72280fd940384925f1975975358935f23ae65717fef7c58f67e68dd56dbde1865427b04b6bfe9992ef0d09fc96153fbffd3d421fe86318f911f7f7)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem checked_778 : ∀ j∈List.range 8, cell 778 j row_778=true := by decide +kernel

private def row_786 : List (ℕ×ℕ) := [(581,0x23c1fbecf0b829be35fc32c43cb272a9f478ee120305f684f8bcb6a69a670d86e82ee96a67a23d3bc0688e99a493d966177c1b5ae752293a08ee3da0d030b1839e3bad30e), (581,0x39d0393766d3d63d9feddb33ef9803b8acb34f2dd2f189d6e80fb1494eb9cdded80e815290ec42b1c51b832dac3dd671d5d5b38491bdbe33ce9871ee026ff4e3e38e489f4), (582,0x5d791a05ccbb043a71cfe1bcb43e4a8888868b8b2287ea2884858412993ebde9743fa83c96ca32d56ef342d317fc4a7e54ab21431b42dbfb7d7f2e0fe6cf32bcd05ae3f72), (583,0x9720bbd3a7ffdb749a710d8ecdca0aa0d9b5980c4ea35ffa8f770064bb7664b2b7cc93a85bc9db43441dbf986a2aa7c9a36ab77fa031742caf0a4bbbb102ecd413979864d), (583,0xf45834f0a5ff6aebec3b3a3545aa86f070cf12c5efd0e127822551eddb1f85bd950e81223b06dd1791ec5461e0a010511b99ceab1aea1deb4dc2d800ee6268fabdc17b438), (584,0x18b0ed4efd4ae381b26658f6e533e78db0ec80d0a13066debdac065597e0f4962f40903baefc47759b89bcec7a11e158600f675057665a92bbc21419232c2cfa3cf1a8d0e1), (585,0x27ebb7b3402129c22504d8af07d2f4d77e046466588c8087c96db089c4a5ff41d6cc3826fd54691dace33a087006a14353a7f306d505a4c47685c357ba3f887263179b83a4), (586,0x408b4f01d9e2f7f3c27f70b55a882a2df8ec32c08c5b767821ca023be114bcd4a544c263713bd8059e0e8bd8f0328e23623b75627a197095a6a7c8a3a2c9bcec310e4ec68a)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem checked_786 : ∀ j∈List.range 8, cell 786 j row_786=true := by decide +kernel

private def row_794 : List (ℕ×ℕ) := [(586,0x685aff50a3030f0b5fd76fba63c1256a8052f5bf55f46c4fc5305f3221dc3cdeb02f97d37e5b0897c678d4ed721f8e7670b2a0f12a35a023d3408fcf767add2a0ee509bbee), (587,0xa8b8fd18bef43d918172ef2fe3cbdf5785cec18bdc16baa2808e15c1a295888d7c995f5a1ff6c394df5b3a2b9023578261099f002f0587e9637d5d23a0a5426ef577a28141), (588,0x110cab777b789e796f6560cb80aa9dd1d40e1284a24cfec2b1cf61848a1a1408b7b3be017b9070f2ee36dbb762b2eccd32df6b1674ed7d6379a0c12b6f20980724ed68d3f04), (588,0x1b90d3e342e4b324a3d122b95cbd3d58bef4e6ca914cac4c306c224ca4f79a89b4624549a95702c4164a3e299a06e7e79e9f7cdd7cd9d02ed9c9f372925bce9878d16d332d3), (589,0x2c9186dcbd476dbde231733c6fed858ce9cd49ffcf6998022374cf7d647545085fdbc0c97574b18aaeb14025e3070904d7514cb3e67a71c80641e00ce2608e963fd0c3936fa), (590,0x480f000ea602538dea6cab13374e812fea45e28fd63dcd0c221c76c0c8c2e2b1e80ae153679908eb7bf6b0bafc05bf977b5c5eb7d15110b1371fe8366e9b9d553d211ef254a), (590,0x74813c2310e7978eee62ac3c23385a0f011724cbdcae5d0984dd13d2e9dfb674cb6212f309853262dac837347d7b771833dbc1f39b375e6640ccaedd233639c91335dd457ae), (591,0xbc5da44dda54345236a675ea22e986aa5fcba0e4b23e501c5dc5e6c845ca0bc776835284793d227366d9d0128fe2eb1b90c169eb7f3f49a5697e5d2462afda7e0f38d54d557)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem checked_794 : ∀ j∈List.range 8, cell 794 j row_794=true := by decide +kernel

private def row_802 : List (ℕ×ℕ) := [(592,0x1308d13bbb1aa93d983dadb7bb05d2eb060bfe574e5c74c200ae1280e51c1347aafb091da619f01f0cfbaede53ecd82c9d6cc05868b93ec2e6ed8c7dda0f069f6597b5165595), (592,0x1ec6676f3b5f6bd6be5da87f2ee703bcaf292b8f98417ce2f075cbb3db6dc7b2156e80dcc0205faeb454f9743d11e18b13d5b5c12e41f21256e3f621b2d368704928a0a027e5), (593,0x31c1db64f28f6750950aa63b7785a1b89355efa5032513273708b0923a71173492f1bf8da67554f45b2b7482b92b7be736ae85e2e80fac8ae16dc40cb05bbe36970c39e059dc), (594,0x5072a74a1f80a80d957a3e075c6255ced1b0cf8555d99623fcf05e88d8cf6ebe237180ac2d71d07a612c413954d514ab140f1d7a157d4cb7c7a930a4c899b73ef88146c9019a), (595,0x821193407bd0754e6968425f4c2dc782c7ef20719b4c7df9e0d80154375693d0986bdb27318ed9b92a4dfb41f352e8571684ddedd50c9eb42c27ec294e7c71b16682e0607f30), (595,0xd24bbebcb4a6f6b5278c6c4aa391ec2690c0a5b73422b3706d3db4d5707ac50bc974d827c654cddf0a65a1ea1846a2e2b7aec3ca96deab4d8065b724acfb1e2d7b85c33ae6d8), (596,0x15401ff465aa3417e739e875b13fc974edce50b9848f8fbf60df69f1ab68146138ecd38ff96cf20695d58a8a741ca8a2402334ee029a16dd8d3ce369d7b0881548eb98fefe86d), (597,0x225ba172416bc6598f9bd885d79311b2d8a944bdfb2af5e7a62475e5c8101e3d840bc5151df888bf584af246a95225e42d7dbae145b8c86affc5a2383ba09538f3f0f815191c6)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem checked_802 : ∀ j∈List.range 8, cell 802 j row_802=true := by decide +kernel

private def row_810 : List (ℕ×ℕ) := [(597,0x378cd5ceede61e8052ee7f32290a4ff767253c2eea2201979c66d7a4501497a9f2ad713bca7451c88c8ef07c230b7fa5befb6c43aa2b484cc661d0b907bc2f8e36fdc43c41b9d), (598,0x59d057b5c9f7a85c14c6e4d34852bcf130251a79075e3a41e9fec744a228d27a38ca394a4a9737e26a70ac21b1372470a81fb6f1675a884b971f34e05c82f59589fa4191ec9cc), (599,0x91362cdab19610eec55c7a05cb5e6f4d3da1c55ea5e3b7aeed2f15ed2c2d02b1573c4f4d1547dd19bbec5b4f80e552f3249e2e4959b77ddd154aa1e3429504a523bb1a8403c5d), (599,0xeac77549e157978baf04dcfb06516934f382a3553d1c2fc9e5ba078a835dc28fc0452e63c3d3af14950d2acde151ec387262bac87f8b2f534f3f033c8cfede91e58581c3708e4), (600,0x17b97ad948508cde52d116189e6e7edb24762a46362b1d882ae7809130142ef825e44cb8454981046698ee8593a4511755e939354a963cfb673f677db4a410b6f114166693db60), (601,0x265ba4b4b442586dc0342d9c1291769c316e1a3968633e23acc11e449c0a0e2385186d808c05bef80b02fe91cec3f4877d7684273bc7cc76a78307b9d30c3eddc753d4e1b7f544), (601,0x3e047744d81646396597e9dfe77de3be43ec8b2b1407e7ff76a500a3c9f986cd401690bcf7d5f213aaf205d9ad9f192b897d576bed30481bc32447c1a78ea54315fea50456c0fa), (602,0x64452d728c3ad2d17f49b07a56cf391fb11bca716ee8cdc29d6876b0fadb50721d9e6aeb74fdf66f5ce50f114f7335d1566e6703a52bf35f3eac4c092d1ec3c7dd1f54fc93b7c5)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem checked_810 : ∀ j∈List.range 8, cell 810 j row_810=true := by decide +kernel

private def row_818 : List (ℕ×ℕ) := [(603,0xa21e199882305291531b4b01dd9a983e379bdb2f408d52280405505876bb2ae5b52f2f90afc3bce7e9db9476977ac3ab0df9a99715306fce3b0bb31b71513728bba4da39fd828d), (604,0x1061ce04cb391cbd5e3908bb46c04629869854a77dfa2042cdd00b633ccba48bbba0803f3768c65c9ce0bb02286c58b88103fa5fa1a4d9c7b78267b7c32e917b9959ad18d941f58), (604,0x1a7c9269890ae32bc6ffe623fd906fef869df629a0b5814f0413264bb7c78b360270da4f911961d3cb1b093fe22d1cac41d998dcbb4ef27e8df4fcaac3f523f0df86eb1ffcd3322), (605,0x2ad2dfe4523925f7b41dd00107bfdd8d0ab2fb29e17e6be8ece379973b08ae772ae16cc2c4333a8f596b9d9b2ad0cd5f3681a356ea0f31e2b740d09e14c09d964843be2104e831d), (606,0x453cd98d6f94f603a1619032cea7a7c27157ee4cdb0ec7d8fb0b7a4a6e67c3890588d8105f91ffe321fbe01fe228d62886161630c862b1c071acf4e782d63f42d484848bf193264), (606,0x6ff1a83a388222b93ada96c9e2d41b350746836b39c1b58c315ca7713a567e8353188fb0f8876fb2a92b3b47738e0248111a035102d463e02fa702236cf7a89c7c36d60e20a9e1c), (607,0xb4fde4dd782c5f8aeea43bffce58d6045f5b632b527231e12d0bef24ad2ec04ae018897afae0f2cd730da7b244809e1a3b194b01c8c34187a3c71e9b62149e45c361eb62b10a36b), (608,0x124a0f410f838ce5e064750759d14ac17b4bae4001ae5a9834b2e7a97f9cacd1ecd04fdc81bb59b1e6bf0937d30d4ef5390742b851090285d62ab8e8b0415d96c60a55f59aa25bf6)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem checked_818 : ∀ j∈List.range 8, cell 818 j row_818=true := by decide +kernel

private def row_826 : List (ℕ×ℕ) := [(608,0x1d91fc51d277bb5f47a5c531ed030d66c53b13566016ac18dced05a69c7c8cc35f58f671fac79e0daeaaaf132027df4e361c0c4a2663c4c0e325613d2b60f8bb184cea1a88cc1db9), (609,0x2fcf34381f362b0697f69ca30eea6f0a40945c8182219f9062a1b169df4dfa2512214e92a4c8fdc99310e97a8f3bed172ee66c1f964028eabc48c20a80059f0ad50bf2fee1917faf), (610,0x4d4c6d8552efb82087bd9ae60b64e563c42ff5ba71555986a198b472aff4d4528efdad90b50940c2ee98401d5dc481e3f09a8afefc84f9b1e7efd93e7680e9b2e2f2122754f7134d), (610,0x7cfa10619bc7c595707c5e833b4389b4e6d0447000eab61780a32bb6a04bff92c931b82fd70d4984065af025ccb4647a99608d20325e6d6a899b1d5ae428bcc01ee9310bab75aba1), (611,0xca10381954eb84ebffa55ef8c581c9e905c3401d088864ca09e4a666b1cc0f4c2e475cc32c8831bcf28e9b3251279392ab25885cb31fff6d5cf2624fb19e8eaf1773eb754299c91b), (612,0x146b288e1958082e1f799420ac8f485201e0a724003961a38604c7afab6dd9a02baa44bbfd39195ad27c9d6f6a87d255d43ed289decd8189985756f71f100aab0403e0641563bc47c), (613,0x21034e1acae82957e9aa268e6ee05a135957558bbc1dfaf848805c11ca562d44574a4522959d46334a8da8542ff2b0952987aa5949addd4cb7ec0da21bcbfe1d7fbe873a6492b86a5), (613,0x35602093ef6a58243f2317b0eaf454ada590848ef71cbe37e0bfaf48e1782917751614b5b462473a1188ecab59f1fc869ac0882f4339ab267b557c8ef736a484e7249a70bfe2a1842)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem checked_826 : ∀ j∈List.range 8, cell 826 j row_826=true := by decide +kernel

private def row_834 : List (ℕ×ℕ) := [(614,0x564c40de46a4bc9171925d5dc596fdc44c76c59b3b418a33f3a19d1f485a34897acde22912e50178141375bbecd6efbbb1ba22e0f7311c9459ac6afa93222f7b69d4d6cd00c0f7e79), (615,0x8b86e79d043a06be7c28b74802bb188097470f6214435ff187d3141e5a32da86afaa69fd1b672e12df2990f80308aa6ab683a1041d952f5692aa561e99b6656d75fd01f985d278f09), (615,0xe196911ae3ff2a21e8d3676d15cbca5606f4b7becf5da1400e1d24cdfd24ac7b363e2ee6177bd3000c3922a48a579c2eb1082c62b2d3e6ee0389478b90a387a8de4871f7760ceaf03), (616,0x16cbb81d0b6efdbc3f0a952568e65fe7e7e22f69fb5bbf0d6ed7514ba4fc6d947b1b8e18d179607afcdd3c7f6fb54279e1849e0faf65030d5b4dc0c03ba092e779b50701c43a9f2d9e), (617,0x24db3af2c410392fd98011d6589769750dd43137f93136905b2b62b64e1e96aad163496adcb1d2b4c39d5c26416f1eefe6fb4df150aa47103de59542c1086b8f5b779f301c644c931b), (617,0x3b96f1b1aa195b4328b0a13f2d276741bc7a1531a99e588f826cfc581103d2093700430f3dd34f3345b5ee04668e805a19afc2328ed2f9ec1ec03b941deabf192da9e6c2e7b29534cd), (618,0x60584bfd3d4ad16a4fc212c40ff83afcf95468007ce0feea35e75e65953d0a9a83e42d6b3e62734063fe62b5f2085ca76062f8f23e4fc6a5f94553cca746baeef0351fb283e66a6ac0), (619,0x9bc566e5bb4718be5d7fd6a53ae99ed6b518d5a44742ecb5ba4bde353d2d32f9803367dbb94d1f22ce224c267d861781b82ce01b19875a4b200efc65243a223dae1c397aa73bfe32b4)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem checked_834 : ∀ j∈List.range 8, cell 834 j row_834=true := by decide +kernel

private def row_842 : List (ℕ×ℕ) := [(619,0xfbda0d9cd0d78170858aa4dc2f0bbafdfac965912dc9b0c46265e4b3d0d88d0a6849910b55c3907c592fa51f04bf8a553d83da577fcbfbe4184cb453ae64f88e8d37a487f44c64c0a2), (620,0x1973215d1b77012be86d6ef0c7a4ad5e90002e6169f10156f3d268fb54c70200f776761bddfa7b873d447efc74967b9167417b466d758491f446eba54fc645f4bafc325b721d00776fc), (621,0x2925b4ef3845f248b7ed78b8611e15a5e4410a2ec661c13ce1410ca6b62001dcc8d0000e461c1877b5ed508701b5a87c8bfb86eb68723f94e59113fbd3c1b24b6568efccef9667b7a02), (622,0x4286f7e5f4430247dc52b8f8c42d90d4f41cd68d212db6b93b1cb1222a9c0963be36df1f47112355fd92cabadd40764045d8ff27f3af5f08924da40f170b376103776fd597240054027), (622,0x6b8fc8e925cbcef9fe49b24a8340f68f9a6e43cb912d8b02ec80bcfcae68dc24011d4a6f5efb7a1e83ec74ffda0f129429129a8084d0c49bccf4955b1e03b089cae17fbf4c1a8760731), (623,0xade80b07bdc00f5d115050be79820ad7177472bb967d3cd0cce346df940d77de6ddfff14dc1fc2e3d36e668876567447a158d106b3a12fac5df54924d488d28741cd4be15f2cc82da48), (624,0x1192c4e852316e8626c32c4f50e378f7be7835382c9cde0aeb68a5575b981f22c35d7f1721f4a43dde754c59d9eea759f32ab50f3e4eacb5e9f1d8c34204efac920feb99b43201639f79), (624,0x1c69a3f23a5798c79851996787e6944cb268f6e29dc7a3f398d1581cd1efd8cfd4c39ae6b9ad1e6e2f3f6d5ece08005385927c0161218c1e4e0b9efb955ca4f0c0ccaf656156ec8d2e54)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem checked_842 : ∀ j∈List.range 8, cell 842 j row_842=true := by decide +kernel

private def row_850 : List (ℕ×ℕ) := [(625,0x2df0122d7191ce6a5e5f8d9d8072f307ad69ac8756e2d1f1d7e9f6486cba7647b86efa14a0fe8481a09441fd675522901ac995a1e21c7d7c562e582047f8fd423fe3e619f6b4097354f5), (626,0x4a45c327604ef314086aead2c3991e3e449614498928fd7bf5526af5d48d610c4f906c32415a92364bb64c49c47b41bef1406c947b514b6466623dba79eb06f5294b31f9402bf299f94d), (626,0x78159458b0820d40c92233f2c0fa250dd8135916c303a4bf838234c3aa267ae587b4a662f13229db109ad331957619c690e2cffc5f0abf390f8d224a3cdc19bae2c36d43e84d98010b8c), (627,0xc227318c8aadb4212107d3dd27e37a1343bff29f6b97377695879c70e17c491aca8d980c4921c0edfd148deb2be9a4155fbdb6b4acbcc102dcb35735252f588baf211e65349b4f2803b7), (628,0x139e87599ad3e83e6caa4f95493351e14d25cfd4c9c1eb56d803aa42ad9fa7404f454ca1a59d5bdf8a74e1ddb23e340e9559c30a3a23242b4793984f0954215e4dec7006e762e3e6ec0ec), (628,0x1fb87558252f2a36b3481f2261456f3f0d806d930a1100355e838e007928d1ad7de1987b46c38399e592f3aeec8f8310c16727d5bef67261c748961418ae06f8df614b373d0b95852dec9), (629,0x33493645bf6669d638880b8a3d019c1817c5f412d52180bc53de6a51df08faf2bdce6b09dd9e55a975dddc9fbb9f6bc16d02fe18cc65cf328a973d13f81a1798a1edb548f6beafa2d5d1e), (630,0x52eb6612b48cc0389b04bee086ab601a1a5c0de8b0225253d13628c3d106f2fae4cee1fd761c3f1f09b2a3237b19bc9df0ef95871de02774c27b1c0e69f6b7c20535681f7d96e464cb308)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem checked_850 : ∀ j∈List.range 8, cell 850 j row_850=true := by decide +kernel

private def row_858 : List (ℕ×ℕ) := [(631,0x86109a0cb0daa8977d789a31ab7db2008e6a2dcae742dd268cc20911eaf2afd4cf04bd300f2d62f3df800a304d56baa4142a1b4f94bb4be9aaf62102ffd943cbf96a32fc6d29fd5c6003d), (631,0xd8c1c7eabd4b29dc8bbc75c3bd7141b189fdfc48cb4562869124ffa0429dfeff141d4cef0e9e448ba16716b3719666440e8cfe01008aede5f3bf4a3fed713f119f9d6cf48d4a4996e13a4), (632,0x15e7440bdf3fcd6f478dc333e69aa3930277500f2601510c9e02b9304e601036df1144ec7589c426d13497b0fe697a7e5e48b24a2eb9237fa3285f9a3bf7ef2e60ef90181d7aca6455a2a6), (633,0x2369dd818d50c32dc3a654afa30a16aa94ed6c17d3e0db6ed8735e5cf7a4d0e3d91d5e7ed19a4976b0f2fb3e0daa12d45531003bff0aa8471fa4b281e37d4551e4851f106b95f675649d99), (633,0x3941c0920f0e23ae1123e8f362767c3ff2c95d9d2985fd9dbac543d2be1546be22069e51f246f244b37824a7c39bd99c8d62cdfe084404f8babea715fbdbe9a82f9661e0faca75da6d82ae), (634,0x5c92c0bc92e9364be97866e377cfb7abc5fb40d78741c8675d52ca0f2b766b5ab49367df6e02056d6951fafec2f224d27eef13598725217b5ae2c0ee0f2a53983185e1f9059f7dfa1c3c29), (635,0x95ac4dc7df77496ffcdb8349433478e06669c3d80e7b515b92fa65e0392afa32516b700e0c22dbee035df4556b7d894670d83f881d5ed0d44c0479041f8552245872392f55e4513241e43c), (635,0xf1fe0f1aee41beac685ea4a917cb2b81ae5101129d3feb09780c5ff6afd1d379a203714f761762159b77b843cc5c4795f681500b016591f91dcfcac420d633a491bdcf54283f820d34acb0)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem checked_858 : ∀ j∈List.range 8, cell 858 j row_858=true := by decide +kernel

private def row_866 : List (ℕ×ℕ) := [(636,0x18741462ae1bed97c10878e8b8d2ca72fc4fa3f0f2645c6585138f78699ed3bcacea8d1ee8005d2b3963c79d715078073f4688d61b20864201211eb23755cd1051608db561c969a9fbcd10c), (637,0x278956cc4c588b7f66298b4158c7ffac8de9f9096bcbe092e0741ba8874583d0c8e8234b5f10883d021ba5da2359db5c2f3a5e01a154487e80fae493bb439bffd70224e9393491b08958050), (637,0x3fec3fd7ba7d9ae607d5233f8550e145ac300390110c7c29c5bca26c334b4a327b73bd5689988c8046105bb50069b69049ce8b30e80253b5f59e687e55378d36df8bfc7701aa92f4692a7db), (638,0x6759d4390c2887b64a1588a42e5692508a58c83a0050ea740a4df98cb0aa52e3dbe14779206c6cf9bc8fdfd55704311bc03d5265d27adcaf7c9e3b996aa97ad8fa0ef43e12d46cd69a86670), (639,0xa719325bf5d123a72bb062230d93dcf591298262dc5aa5874d2d9d30bc9a5081bcfdb6e01803678a652486fd946435248d915f15dfa943135fe68eea863e0f4a2bb348264d3ed6c857d8fb3), (640,0x10e2a75f1bc303002006152be8d11d5e8439e7bcfcb169fa2c279b51fd6b6ae756f85baa1f73b63b3aaee85cfc0336a4e694f164e59623b4592ee84f35b33cbad3d17701c1ee9f560e20e185), (640,0x1b4ce557717927abfabb4491f5b9af2e08df474850361aa3fc236b79a7ec04993697a823660e5153d283c4d4b303b5af82c66f6a5ec971568dd531dc840d1376def1548913bc6ad58b0b7605), (641,0x2c23b1adf4bb5b7089255acbdeffa5e8bf2daf159c73a545b35b9fba8b0bc3344db5850489224fdfb4d40daa8fb211a8d4035b95061009739f6ef7d9cc6b777ce6e23bd5091ae32bd8fd8c89)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem checked_866 : ∀ j∈List.range 8, cell 866 j row_866=true := by decide +kernel

private def row_874 : List (ℕ×ℕ) := [(642,0x475d6bf51fdf1e092486f68f12acfe9587160a1e1ecb0fb0cad552579ffa9e85908e9fa963524f92322d9c77e3d8b6ff53e7c35b0905dcc8076a7cf6eb4c145967fcf20037547f85922eea0e), (642,0x73621fdcbba237809879d3b51ced1cd98f47ceac0b719d70f86bb9b0c11215f1d5c6c8d6b25304cdc70bb49aa0a410cef22baa6ca0367e171b3d249f65471e341b3d6b024064d82dca50f83b), (643,0xba8d706fe1ef686fa76e896d4c0945a306a501e2c77dc36aeafbb44be70333a29f00b50f9c7c821d2673069f7b5019155d7d863bcf707cd5d845242599fe5f9663f4d80298d3a2a64d1bde5d), (644,0x12d9e8ce5a0c3058e95e9cd0e541810a935c64b232812f0e021201236c60ebf893f614392f59e9cd788c6616f120b0723cfedfdd2963385f4b13efe9e2fbd44cefa752ec1e7054f33347dfa00), (644,0x1e7a901b9187964fa8ee204e875908afbba312018c4ae9c580d5532135b5aaf265f3fc578bff92fc5ec4d7bf9c9c06539b8d0633a55dd219269f23db0f67f7e46cb015fcdaa354a0cdce30864), (645,0x31473c879f2f95af5051b1a160f628904bdce4a6403b77d62fcdda82cfbc931454ea4b738947075823d80ed38597e1c170e0ec079238d185f0342f6ca42e42be1cc8fb18bed51a1cb1cac5346), (646,0x4fac664645e050703d1bf9976c8c4512c8d898b310e7f915919bc0fc142dbc40eeceec4121aa6398ac00f9afb2cf9ebcfc068db09dc76f908dbcf9cbd51028b3118a07638f306ae2ee05e7899), (647,0x80d10959420c1ba75278dcd172e07beb30d8a1710572f84615678248211119454f74073512775ac4269f98133220bf9cf9b9501e3238ee21e6e6fc6735e75afb81512e3865a88406c39cc1284)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem checked_874 : ∀ j∈List.range 8, cell 874 j row_874=true := by decide +kernel

private def row_882 : List (ℕ×ℕ) := [(647,0xd0457ed3aee8c105fd27c79f930db0a4a9abb363a76aa2903654b864977bc12e169f511db897a12366e7cadf53ecb8bd6c30f866ef99ff1080edfc3a80914688cf9676e8590fd07793ebc57d6), (648,0x150bc16363a208c41a907f1ecda3f111f87d103fe1bbb25bab0b58e869dbd5dc98388b5a8c4a7ef040e232d6228ad97b9f9129091ce07fa2a30f1c96ec169606403d286191367202b12f8336ff), (649,0x2206f598c4a9d171c95bffe10739e0e5d7badb03be5e9d7fb0f3985a9d895237c3f19f22f96f7174bb4cf84a946248d0a050f1f927d0ef5ae821b8bb169ebe19cbb8d3af188eb5fcc26f12d655), (649,0x3703f01cbde2b5f025257592eb05dc6075d777fe33286bdd6356123f07a059b9a646e119c67fb953e6be0bbd2a274d856fe7390262e940c9c1f5abd16bdef8b81a721263c1842db45d28161a96), (650,0x58f30188afaa9df8cdd8ea8fa0cd6920cb37a40b9bee9e9d630861d931c69908ccebb9d6351f30073dc5b0a3d2ae7bb4f1f5e497b96a460f3126a77de168a45eda16e005e29a9332fa7ac36c02), (651,0x8fd050f8b446270a988ff331e1928c6e67784cd0d46d5f05c1bd5f2f1172439bb8cd202dd6111c057413b0efacefc78933db1a3fd730fefffdd7f33c9ccc8bd0957874999f5e1c6b9ecb3a68a5), (651,0xe884de6d4d83965f22f8193714a47b77fd9f507bc6ca488921599127a73c24b9799a0ba59b1e8e62bb100c5ca6b2f607d67ae79ae863cfb506c1afc3c3acf1110e250eb4b76cb4bef25e119968), (652,0x177f035c2e5ba0cbcd19b91bc922dae145adcf76e53e3dea3ef5639382426ba5cd2febbe0cb8905b1cb5e87aa7a9f2f8215f8bef977ba53f8565e02a9af197a6bc3b156095454a5ff41b0af2635)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem checked_882 : ∀ j∈List.range 8, cell 882 j row_882=true := by decide +kernel

private def row_890 : List (ℕ×ℕ) := [(653,0x25fd1d25067720021dd55a85b981094ccd8734d7ce2f76882b94ede07fe34c597c5d2ee4bbd9a12dfe18a440f3e8cbbb72b9ba4db618a29ce45fc394a7273d399d2e696a70c9e4cd1c9f9e59e18), (653,0x3d6ba13727bec820bdb3a45992c996943a557d7257d6104f752ad75afc6627403ec2dc1304df4032f7d5ce4f9aaa920acf748d30715fd67f87a567c25baba7bdf338769eefdbb9e8c2535e626ab), (654,0x634e121dd0566ebd83d1d1377ab6d099b367cbc43cc3a49e108d89d936b82bc6834284c4e0950050b64cb527f60e66e3916a30bd6c3a68bebbb235cc5055a13af0147a4c18b5093820e0d0b697b), (655,0xa08e93613f3152b0cc3def0dce64f905ceed26162cef977ddf6fcf3bd802a122582c132b6821cf3628b2dc2eef6b44cec0ba5da27ca7ebd3b879928ced7297a20fb8da5c40674b75d19c3dcdaab), (656,0x10396ec0650eca758846e0dc6df9a2d6a0ccd7be4028538de1f50d2614215a0b1e386cb94dbac75e0671dd58a320c0d6f5c5cba007510bc89b93f8a0cb9a1b74bc3c9ae4bc16c1a1d11864364432), (656,0x1a3b4c44103dca1defe752f22b66850ddce3b8526de9e1dcbe9134369a431254513af8af7e4d636a564aa610ece47ab334eebce4244dd8f21a234ef12e41c25c36f8d242e0f2e7f702f8c7d1f5d8), (657,0x2a6956c9a2bff6c5394c6a8237228d9a540ff4da0089947af766d77d39c82a7d5f252f763c7a39cf66c27359d212603e1417b6a76ccd76c00bf7a8ec184a3842ab0a2219eeab36b767a3f37459ad), (658,0x44923812a4d7b44f6b103a427af25c03a77fe54b83c381bb03886b7a150f36b0c0fe8c3bd158a984b757834c07c726a97ecae8204174a4dcb6cbdfdf26c33ca74f359d247f54b1f077a4ad206000)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem checked_890 : ∀ j∈List.range 8, cell 890 j row_890=true := by decide +kernel

private def row_898 : List (ℕ×ℕ) := [(658,0x6eddc7a591038a6df71a344d7d6dd7f395b3a0d898abfe39b54402c14a51a004025438554979e36e7f0c943b3028198048e5efc1986c20538bf729c9486cd8395f02451e14c2d3a27cdf2df31e06), (659,0xb33fda74507f2a10da871668d6dde46b1c7719621e292c0ef6297e7ee27a54504d27685d5959c7ee70c3666db9c5f03233d8fdfdd7a51d3cc56de4ee6678ab1083d3e0ff7b604f34961e0213294e), (660,0x121cfca86b3753a4637496bfcb9c4e64fa5fbe9edbd59e3e9709c8987fc9a4fd1d3f97d450c5ed4a9b49f60e3407ab69d5be353d2d00428be60f9255a04e7ed9acf90fd5a690a0372591959de5db5), (660,0x1d491c9f02cb110d57ed097a2fda5eaf514cd0869f4d8600be29c5e24e242d90cc86f343bf7d67f4af92fd520a73ddcff07e61164b344570ebefb07c3b2265519f00b45aea86f378ad36d205867c5), (661,0x2f596187ddc11d68e3e0e25ba63b52243abd7f9f3cb1c7ec2cf55d35042348b25607c21ef15cae79820a326401ca690df5c87d65a371c349193db4860d095263c8fc423fc51e9971957fbf0656138), (662,0x4c8dee3c3b737300431d55a404e5c9ba178a4d9c93aeac4c8ebb9dba19a3921b7ff457257df33b9f0e563922d622a85763840496bc53a4e5ab9514f4427a359565a67b22e59cab47a38a924570076), (662,0x7bc61107676842467fda3fdb716e7fd6f4678237b509c5735273892717b3c1290293b9f3b5b124837a60f13bff8733b121f27e87c57af3c13495b99236357d07b006439959afd75949d0c1ff21212), (663,0xc81e3f0b88cd0fa9cda3eff1c59e0c65d4dd9c71089cc1f86a7743e2d92df9259a0a2f58a00fab74e93f5935205c609c024828834bc31be435341218c608fc6e4c5d647716caf615e9803e09752c9)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem checked_898 : ∀ j∈List.range 8, cell 898 j row_898=true := by decide +kernel

private def row_906 : List (ℕ×ℕ) := [(664,0x1438d6874a1f2b00872f7bf5560014a1c76574ba3ac5651dcfb7498226774a8d2e3f45831e7a37fc6c114dcc00ba38cba84a2b49b8a80e631dc909868d46764dfa0cbf64861d174e98ce7664061571), (665,0x20b1f25655d6fecd89383c469caa286f858031dc17f318474dfde2a545ed5905dbcbaa8ca27bf00cddfe6956594d0cfeda6dc15f0b79c43de5246564eec67a1f879b8a0582adf84b92b1702bf818b8), (665,0x34dc961229e8d8113757fcacf42aef3420a0117f7f1870ff761e57800cd8c96b3d925b6f860c8ff1d5a8aa4f3b28b6db276909af3f9d39cf7d280b893e0c853cdbb09e483d199ac4ef1e7b4fa714b7), (666,0x557793a58ad5b07e8a58b3a37f555f2cc1b3ac4fb318cc92702c71515a7762473d6d234698baf65ab2a2726c4ff86df4fe6b7562fb62862e4e0a70f57aef71b031c188ea76734adfdad41e6044d5ea), (667,0x8a2f0c20e6dff58ebbcc4b9d3189ce69c8bf053e30a6e675eef1f1ffc5a9e5fe93bcf2eccaafafd4fc8981155b07e1da2d8da9a139ff080c5af68dadeeb64a1072fe11da8d9dd94caf23d5bcf43cc6), (667,0xdf6a9d8a27361b4094f27af0f94f9a3e0e4443d6ae86c2fa15c94f85ccf7eded618938413fe1a1f6e239ee04d1289159d9176503eecb39378bb63311853bf93a08b7895c2afeb2745d9269e748376e), (668,0x16938a3e60da406761d8ade4e2a4228c913227394d64e098c52196468a4b8a25b3f5b80edef6f6d1ec2e5cb5314b51f5208b0a6dfbbe9675497603daf6418428e447e65e7f555385f1c1842f572ca12), (669,0x24806638f2ce32252c6ded91da5a01c0dbebe1e41d0a7058ea0916f306189434ba49422fd2050ea0f59ad96e0115472b021feff234e36305b23bd8fb6db08bfead783984fd3a00007ec907378e76109)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem checked_906 : ∀ j∈List.range 8, cell 906 j row_906=true := by decide +kernel

private def row_914 : List (ℕ×ℕ) := [(669,0x3b04167eb47330b23745b343d347726fe5a583032e00bd71c2f640605cdba84a9b862e5049964c7eeacbbe919868d5f50a8a07ea24780d402a49b527e697e8f17decd075858242690feea23ee01b3cc), (670,0x5f6adbc2e45ae4d0c1e05297721eb0903aadf8cad36a022d98a6072edd06a1fc8a190d6c1c7375769e7d05aa18d5924120d8411467050228de6c3b99329ff3557d1fb764c7f8d31d7e902922c9e03c5), (671,0x9a458274e88db5abd428f9b42eac3708e823ac64fe6ef66e486f74e56faf3a9462178562360b37b18ded61ee6df6e02506df885d2f165b94a3f5a3e7020a4f79870c7499e4583318e3681dd3541dac1), (671,0xf96d5f7424bdd6154eb4f90eb66285153355b26ef4838a858ba573372f0d21fb3f91ca210575e919295257ba5f8362cff211c26c38041fdce41023d76f1826e5b67d6171702419746f6000f85d8462d), (672,0x19346906f63dae74d21f2a831fd42807d55cd4719a280e3cf434dcf518999ecb25fdf3734fb50a1ce10f7f2840d83de38823f2089d93c91fcbd086457a97df490a650846fddb1ceb7b2bec5a48b03c01), (673,0x28c04ceae12c6af0f864f339db55eaf7c87efc6bc936234eb0e410ebcad051c90256a9d480ade51a406464306edb622c76962a88e4f1eef0d2643d15873bbee9c21799a1826da223879cc2ef73247f7f), (674,0x41e3038787b88fcf10860b133378bf4f4eab53ffa69af9fb5cf3ebffb4182d4fa16e8dcea110fbc6d1991d0c655d3db8aba45cc0726234285b519fa3113ae71a5e72323d2358cb66bfedc8aeb4737882), (674,0x6a86b3a3d215cea3d0c08ba7be4cc12b43bc6255f158ec26ac4b0e6bee0bbfbe5ac7320ca4f6c1a4ba1eede7a588e7cb6f903b62d118647c750b5ad88ae8bd397c9f6ba261795961b72e07618209f5d3)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem checked_914 : ∀ j∈List.range 8, cell 914 j row_914=true := by decide +kernel

private def row_922 : List (ℕ×ℕ) := [(675,0xac3b745ed089f8a135b5a6c701122b63cb29534a694c503c2d6e3fe4c3ad3261c90a20e4f373b764876c4060f6b199ed73dfe8d20929f147eb773de9302a8ad898de6a3279b308c0ead6f52ee9e5716c), (676,0x116775c7d8c72593d3d6c3675a1f58b07496e3e4fee7f942d1b346a7edec2b53e6424f685f48c4fcb084a68370bf9d5d36fa21f57030c57d15236b32aaa614ba9c02a09ad2d7432ec71b0c7a18b96188f), (676,0x1c239e3046e2443ca3b8e6bba3f859ea96e7c96f881cd7163404448f0e17789f95592faa58dadb0b29f76d856dd5e3814b6dfbcafa138c440c8e4b510c538435031bbb4e9741b32a5b1f979624d1ee686), (677,0x2d7edbaa699b468fb2ee524407bd8c0d6e365e802772196b2c7091d3a27dff893a8f3289fac5b5b33e0a57032bf6f28b01102c2195025d8f64c5ecc3cd02c46893d575fd330d314d0c3fc28b96b5a339a), (678,0x498eb7fdc460920f690c964651f2766d44b77040d41e9b02ad62a7f1e2b818ce1cd30d72ec0d0eec5109818f4d66c37ab722fc6facc2a14ecda68fbcfdd1e51e3903f011c9a8a761c449fd6d459c2ce44), (678,0x76eda211a1bbcff33412a4b140db761303432aba81cf652d909281d81dcd889e08edda9761c1e35eb912a6d5e2ca4a27168153faa735a019517f47d13373fa229a0460276600bf72d8a470a70b17406ec), (679,0xc048b47a93e43f2ad1f5e7363c0495fed25a3a4ec7f653fbe5869e2dda715a9d0e2b73fdf9ee978af1d9c0cdb2f8b73fc35346386838adfa8868dfe89c7e92280ddaf202a10df9e0f3569d9e02faeeee0), (680,0x136e2d5cd8ef7f52cb4653c81fbc82ad33ce67a878321c0dfe7b2203f1726893a18f04434b40bb78df42b7cdbb34f9b59937cf792ee9f4ac7279bb21e6922906d26a6b647fac97317361148c0f39a74b69)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem checked_922 : ∀ j∈List.range 8, cell 922 j row_922=true := by decide +kernel

private def row_930 : List (ℕ×ℕ) := [(680,0x1f6a488364da45c8fb6583c1f9ec060ccfd35b4b05e0f9a5242eda2f8df95e8f6f87fd886e071c093dbe7f676a99168350fdfa6a74918e3fe5cc357d2aed22a5496c6bbca20c24e1623d89ef3c0cb255a6), (681,0x32cad15d201da5b91191bb2ade6e771bba01b91f8ad9e4bc396a7a54def2209148561301d2589881263c7259ad1f7aadbf5063481142eb73a36ee79c0a8670321fe2b8eb01f8bd4249d30d3acfae5754ac), (682,0x521f0b28b766cb04589e67a348866137b764fe05667c4b1a6ed406aad462de37afbbf6cfdc8d6f2d03b511ffc12bcb44137975ddf44064abf2aaf0e86ef6897c0835a872192ef69c9f402dd88331b4bd8a), (683,0x84c632deb1f374b185b82157b551f12a0db0d076461758fe3e8bb5b0b224bf49c0524c5ccec10cabbbcfb0f80eb1477525efb788655fbf1aa2e14855131239b76cfe1458aed15648a5be5532755f655b0a), (683,0xd6ab952481bc98fb4d2668bfe6d2a78397c39ae716b4ee130d9ff173438023390fd7a31b4f40d5356602f69d072ec1d7d6d34a1c7b8b0cdb4a55a898a453d1816e470e74bd88319c58d05254e03350a4ca), (684,0x15b148e8240127d8f5252a864e5491a322849a215f477b7d23d75ebb52377fa4b2ccadc0fb1b0de90feca9f030182070a4867869fb14892a78872d898ca9dc98a93d423bb2026e4eea3be86c14d58fd4dfb), (685,0x2312969bd2f592cef95e78f062eca279cad968244b158efa526cb52bc555c43fad906c57d157a1e6347f960e239125cdff7302eb9cc238200ee7a8594c4f953e7ded226e5521e26929d22ea410678e49ad2), (685,0x38b4a4646bc6dee836b4435e1b0fb53dd5f4ea110f37328dc2179bcf99e74698f61c72d5f7e66201e174b4f4c58a661e2d7229ca04e7bdba7a11ac285c0fd7db03164857c7b1216ffab649f2d698e9826a8)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem checked_930 : ∀ j∈List.range 8, cell 930 j row_930=true := by decide +kernel

private def row_938 : List (ℕ×ℕ) := [(686,0x5bae9adf15e30ab0ef5074d3ae52ffd1abb7bb2fea1c17e02e38b4b68b3e950cd4e64bcd79537b38f6caf625bb0ceca1b973cbc7e984423e9ade3a26efd98504065f2ad6cd0513ab4eaa97f5372954691f2), (687,0x943b6eb407dfe0feb7102d548a18b82f443da562a5d5bbf2d23bced1816a5ff10cf79ea40bc486dc550e6ff08273fd0ffe25c758de031ea8b73e09b158d566148453b5bab6d26d9a79e51e0c430632724d2), (687,0xefa9aa2c0d69894683a388ab48d151c6bbfc9e02f468e41c2c4eba6ffaea5ca48cc1d70736e9351599668c96f8d900dfabb8cd821d30398f84b4bcbd104bdb00db5ed6e016748522c212e29638628eadd6b), (688,0x1837d04dcd7cc9326297ecff44065ded3c98e3eaa42542110781f54f6ba7f8a38c809664fa6c8796c453647e53eb8f39605c63f854ddbf92cae7fa7e80735f8c134399e426f51710945d4a27494d4d1af64e), (689,0x2727e68cf56371099c65d11394cb6fbddd428b18895b70ea8f5ba5a0d57df3d5af0fa6476e0d2d241d9a62c858cd47ad25024ced20308db23bb2fdefc93f3f14f6da8318d5652f02a6210e5586eed68ef26a), (689,0x3f4eb5c7fd24487920175fc0ddad3162244510a527997df35c7931057dd9fbb09c0f32f666727989c319ee9610e0999aa0d62b8a815c3fa0bdaa0056e49b08d8861438f49bbef74d6baf82e9fbc26c0aaefd), (690,0x665b1e40abaec3987b94228efc0afde2df1ca4fd47f9401c9dcad53625db0fcc05cf30bceecf30606f964ba7db1cdaff0658e8f0ee531419a880f71d9ebf597413e65d8fb8cd9b9d1a529bf92badcbc076ea), (691,0xa57d60d187254a0c214d72eea7ba9f09fd236e14d6d8dc25aa58dab6664fbdadbb329665bcf1d5fe77618625ef40a6d267974569b9fa41e8e3ce8d840332d6c91c4675568b2e4754996bf537c2c13e9f83e5)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem checked_938 : ∀ j∈List.range 8, cell 938 j row_938=true := by decide +kernel

private def row_946 : List (ℕ×ℕ) := [(692,0x10b90a1139f4b4aa763035ab72c57299a354357108f5d306baaf3cbbc31dbda38fe83d0f47562f3a522cb15e54987befdebed8c61029ab554d199c5182e84577ec68d21cb767004f4238e61e0a32b1d8ff417), (692,0x1b099cfe3d1a77f1e19d05ef51cb28fa0588a3b19100faf85b5fbb8918c3e4c101ae35d8345c6e0eb182440bbcd4b72b773698d5fe4a39f4c3dd97076befebeaaef2a3b53c4392511ec18c62006300d9942d8), (693,0x2bb6e936b34756eb5ad840b83eae758c9a5a63d20a8974ffc9ec71051d91a1c96bd93661a9c8bf91b323d2638c4f2b69903a4259fe9f41791e840f291d268ffe7ff7967ad7042864a1297db74e3d64ded1704), (694,0x46ad8a5539de140767c9beed50d063cade745a24ebbfacb70e78a5fb2b980cd5c75f988570436462cf37923f25c7cb94774d3d0513897b79edc1623ac6aea329944f391a6f6af0b8187ae3fb7f78c696e6830), (694,0x7245c21199f20b6100f65c4d3916dfd90f0fc61649edb37472423b098fc0848162ad67b911d4d5ee141a45f756658ea72168c4e07dc2e09e5c8c0f007e9d305f6e8e27deed2364c745eeafb10592374cf00d4), (695,0xb8c1ac60804d025e993584cded69763c121e2dd1ad717ab329ce5cca2164fae3d208af41747d6feee1a8c03efb6b9f5c8437eb75a779a3cc818f991811a5e0cba600b38e4ff31ba5aa27ed774a83e64ddd0b6), (696,0x12ab7327d88b52b3ac32cab27bb1cdf7b189ae79e3aa529aef8bcaa094b525be84f7f8a1e55fbfe426e060c9ff26b77da573a511ce1bb9752ef9e6674dec2f579a65be781aaadf775b2c1451c0f3693db4b41d), (696,0x1e2f725b99640125e55c984cf191967fe4c8c1663b8de75ff0e1a72a794e132ab5cea2ce995667ebc788b10124779c72e999b39209187d898a99365dc38fd1640c03a69b6d6ef146335f650a1d8b8600672185)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem checked_946 : ∀ j∈List.range 8, cell 946 j row_946=true := by decide +kernel

private def row_954 : List (ℕ×ℕ) := [(697,0x30cdc9b7184f43dc82e5db0ea599ad79f130c2e10fee00479d80935e8ef9cb92a17f465d9c09e9e257729c03083bb9d6b6c611c9e9b6f2af9a9b4434e91086199eb8f3ef3f86480dd72e95ebae094cf00d2a69), (698,0x4ee80a6527b4abf79e239c38e811a8bc60fa0b43c74bf2c1ad95482e6688e4dcee0cc7056b2cbbfc7891ed6abca0e0af6bf37c09501b844493bf3c71ad4ef14c72d36ac92a5ccc3a400c4786e48ee4abbebc32), (698,0x7f938fd631b1c0b007ffe0c20e109d1079de66d9cfba79c7767e162a2d88fa8f0d1d1e3cbb5312369546e0941678e12b43622a1243aabb52b4fb6faf674a7179a7586cbea4ac200ba1c53a734fdc2036dc0c89), (699,0xce443328af1ef988c71e35d40ce41a39c809b9fa06305b1afe5715b7a6480bf4a8ed10b2d9e0f51a4f0f5ee128c60629f8afaffccc34615489fcd398081cdfb9da054002f21a8524aa2ac1f032939b8f061e24), (700,0x14d7e2fb4770f7f2bcda0ac56e4cb02bbf255f1c96b1c615646bc3e95045b93609e6d40162cb6033c1c292242b4f92ef6e1916d78e4616ebc912ebe3275e58125e29442c402f4b93e766b852d012a392f60b94e), (701,0x21b318f64df42a58f51632f173310dccb2bb18f45c6cf99667b06bf85a84ac1e099c481b305b746694500fed5d2a9fc4b4b05fa1617228335b5b1d76c72be6dd3cb3fb030a2424413cb4fd5e10c303002994b8d), (701,0x367c59738e1d950156cf0b1bc91dcef2019bc2450363aedaed454b021f2251be5a3d107d7fe85d96fa8886b7da39bf59bfdeafe35a3dae7d983ee1e319e2f34c88a807b11cce1b2552d6c2dee0deecd4d8b274d), (702,0x5817c90f0c6cb1dfe46a7f0787fa83334bc8130a862b0bb475884235511c3eb6474af1a7257ac746f1eff747165068935db1376cbc4061c3704b28cc79378ae0b3afef20df5c0261bb19c60580216d072d7c4af)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem checked_954 : ∀ j∈List.range 8, cell 954 j row_954=true := by decide +kernel

private def row_962 : List (ℕ×ℕ) := [(703,0x8e6de0efe1aeb5dd9bf13893d353a24a40882f0f472181678595f3bc2cc683e093c5107c7d15cbed70256ef185ef493939983d3107277371c4c7ec46d21f1953ba1f49e902ab9c611716143dab84f9ff88b56c8), (703,0xe647cfadcaa66eedc57128e5c97073b236e0fe282b5ad54d8fcb83c79f1b781521356724e24723cf627c626d613b6812b40ef8025ca2c3bdde138cb69ecb4c5a9791610faf54ac2c4b8309f937cb421957aec9c), (704,0x17451af951e33cbe7d3a0e391c749acede90e90134df50a8b7008f7e4cfc9e8202b0afc93d4526bf1d2916b6ae12bc941c05b1266aadca2ec695e245d54cf6078ea9f5ab9e93d1ffd097e5ede77d308eac3091a9), (705,0x259f7cf55439716f01aa41bf9013731a7989b407f305bee8dd9cbb5a44acbd58042a71a3acea1d5fab7aa7f4b15cadfa7b9a6a6e2e7ecb709da2614894f808911e793d3bd09726301aab8e482fce6224c8f35654), (705,0x3cd441428b21b629c82204015666d49b035587caebd126b24dc4f5fc23c434dffce303aec89891ba9cb83b1fda5258d5cbd2babcc8e35933ccc7caae10f34be9509552fbc7f740edd0520b699d6eec20a171cf0c), (706,0x625953a50bb35193a2d46208b90fa153cbdfefb34b5f08c5762c4e194ca259ec41464df3a8b71b5f1aefae6bd6ffeb3101303b3d9601a35b0a6ba70c7d01ec7789882c0d4b337f80c74122eb414b0359aaaeb6bd), (707,0x9f02df20fe2141a87ae89802265621e2fc4c29bbd78bfef0b00fde349e4d59c7ec1082d44a41b3648112d28c8a3dcae5ab81c55337815f9972dd415186ca99993e9db46d881978b9c9a8123b82435d03f11040ec), (708,0x1011724f81b16bc11dca074c80d62d2e442501ec25e5eb7d8fda8da2457118286087deaa17e44f15688d928e9e400bedcb410c61d50b9ba3fc8111f1299f685487746a426ba9eb05e5bd3376455643a1e6474e162)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem checked_962 : ∀ j∈List.range 8, cell 962 j row_962=true := by decide +kernel

private def row_970 : List (ℕ×ℕ) := [(708,0x19faa5e80598d0830e151dbb64c12d9b2276ffa37bfd7816d64afa3ec50c32c899d9fda37122a7851033067dbba46e142d0c62574270b5d14c094b51fb0b2c00b3991b14af10e08f073a7e121c36fcedaf35dbe2c), (709,0x2a00d008c095a043483552ab9459677d1d4c2e4164e0a43be942b229eb15ba9f081918d9aa469daa06db108f7bca3743469bb62cabe6cdd9657bd091debfaef16e6d074add42b6760f9b588346f2bd578c0925cb6), (710,0x43e9384e83a6a7e4f66ffd0ac9303c243adbea24b8e5f9202c2f801e29dbec32fc625715c66413062d4f429dac8399b3e2994dee7e0ff6c1cba7759134d2e4baed9c333029d2c4209a28e6f01171ccc089eb48c6e), (710,0x6dcc8a71cf3f779a8bdd392c0c1564d394814b6263c614c34b0dd14c27c85821642d3a1653593ea6d2f6de9adf95dedea3a83d76baafe742be1dcf9b8fb51e83bf87a4c96db6d19f98230c2fbf4ca3820638747c4), (711,0xb1861406d012d8009587845267846da3ee6bfdf1a837e76ec67ce7788f52190b7222fdd2c9ee85c396e8d9c7ca533c1909c99cb1b834d45444a11b442e440c62fe1143cd487858ea2d3d55e18ef778c6b597bab9d), (712,0x11f05868de21f5ae5d240cde72bd46b040231895ce8853a423fff4b25b4fdab7f141634db3fde0f173ed7b2710def957d181510135d447c856643d211072920183b6f3d86133c88d78886282811e1302bede05c838), (712,0x1d00ef569e5d7199f62785e99529ae378051f61b3a1139d8e0d7a84d2db4112a5cc4ecdd252eda5dcdf7f7cbae7891dec6e166f3c2ad8a2bc257ea5ac69591ec3525f1bce7bbf5d732245101fb5776c4ebcbf92b55), (713,0x2ee4af501669aadd1000e07c03cb0d02620b758d2de61918c9525bd525cad9e91193c0f88d94d22490c9b7f777ca2d03753bcb3e6192b82b02d1b0a02510c870f2e68d3b281093f577b99c82b6218e614a37f3822a)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem checked_970 : ∀ j∈List.range 8, cell 970 j row_970=true := by decide +kernel

private def row_978 : List (ℕ×ℕ) := [(714,0x4bd1415cb3f24ae094ada23e6a70ee8f4f4c68eda039ed7ab0aabfb729142243bab5ffe428baa8bb604cc22d4bdb0233f30df12479a2e89a8ba154a23d9892e2f0bbb00d6113234aa27c5cea4a23c1b7a30a682aa1), (714,0x7a9503cb0884d0d6cb75198ff860bb674cf336c765b55a6c86921e9aa06fa5891f9e71862db248636ae6d70739d762bea0dd8893bd3b895ef7f4580e2be60f5ffa0055d9a0522699e683d10881109800ef2835bd5f), (715,0xc6310947dabdf255f3ef0da993f8f12d2d02bb5e4b1717fb6853d7351c4e9a041e7cdc54965948bcdca542b5749d9aacaeaa3c24cc4f40ed9d65fb19be22dda811f340f641c03162d62f07baefb8b15f0fddccf456), (716,0x1406ffb6e91c3497863df5b4071aa21cffcc4adab704b0995f6551a6491f92f464a30eb94987dd4c13cf11cc6de55519c19a6f6df9bb8e5f32e73241780d0b2e0f5f84117407083a1d66bea8301950962887c311655), (717,0x20615dc9164dd7778d2b259d69e1efc29377ee9cd4b929a5aa5e9e730e9c01421009010c6ce05043768ff2e159ecaadf07b99561d258d951c2b1e1743357ef6cf9641c0deab707be06551cf82b182a7037a8ae418b3), (717,0x345a4daa2e413f90b09472bd4dade6600206174f90926cf39dae83bf454324dda16bc95dfab710370f6ca673320a1d53d71683c341eef3a14ea193835a770c24c17107b047171b183b4a6763b336db4ccc60735d1d6), (718,0x54a4ef363696f2898818c8b47ca71bf49d8bdc531c59b2104cd1412154bcf38473975864948dc85fcd7acd544179bef82d860f13545451e6726087a5ec85e9e05b31c4731d27324185ac995640fa6541b7b19dd02b3), (719,0x88da7aacb797f68c31bd828453acaa64f6db2b94ee6b33adf2d7424a981c377e6f83d9c70573f01a63e3eaa37500521397ee750999e5c3fd08fe51e16d44b4999f29813d73600afa7a63381ce472427c358fdea7b71)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem checked_978 : ∀ j∈List.range 8, cell 978 j row_978=true := by decide +kernel

private def row_986 : List (ℕ×ℕ) := [(719,0xdd43fb682ffbad6c372a9bba384fadb3526b4845e3e26b2dc51cff1ce9e6a2ad571ff40aec7d2be258f911d6ba2809805f2e5daac87d0beb9567c381157b876bfa6e5374febb17d108e00ac485246d17bf6fcffe0d7), (720,0x165be5f34be25a13da9403bba231e0e90dc504b2b74b59151592985de04b2aa50aae81e815d3aac3fbd6b1f4b10e7901258dcbdd88a37d98dad0c394f0a41e987005989dfa7ea9130cba8aea3a442191a4eab48b1a2e), (721,0x24266fefb1321a0b9bd924f1c3367bd17ae3a2b736793910b41ae8906e16a9ed1d4bfd90f3b655783f890af8a9f2b9760f179d3788679832ca056e2fae79dc3be32f620a4f417c5071fcbd96c028ce71d5ab0a51a937), (721,0x3a72a2f23010d60d963a269a6f1ea55ea7a1fcccd72d76e78b7aec831ee1d1af69cb15a94d87b7ee4ebc4d34a014af545532b2f6010aa9f919bbdc42fc7bb18763ad0e79077a8528d2f2af12d289e50a66eef63ee053), (722,0x5e7fb108064c099b1c05e058653534d86bd1d8d17ff189560456c1df8664dedb213289bc527496b1ccd1b4f9737fba8408afe1500f0b1b9f93de711f97a5a416e5850992e5d98fcf935ddc5e6a6e9eb21b9526f8c1f1), (723,0x98c94a34fc34c3252230fbd6612b674e3cf2a012a8cb92c7209113e9b7c9b58d0357a63be5ca1cebff59ae9502b3a2dac0d1cc8c5ca8b11f0c0101cf8ab9115fe9e3d29d1a8ec9122c4744f578acaa7b5b39f382c597), (723,0xf706a16fa2b9d489d7ece10afbc7964cd9f204a67d0b986d998f0805ec048a833c8724943eccdfe22517fdd2d11281b6f4e6180e1f2c94fc96b149b4869f0cdb5d9b08eecf106f454903bcb6315f7fecb32c64421fba), (724,0x18f64a4e16cd640a2b034fb49895d9cb285c456eb841f8df4f1a1e22629a3d7cd1be3cc957e33293416258752375c0e927ffb5e86f293b3a716efe4fb7e2f583080f5c299cd7062dbec30dcb6f9cb4864af7da3886534)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem checked_986 : ∀ j∈List.range 8, cell 986 j row_986=true := by decide +kernel

private def row_994 : List (ℕ×ℕ) := [(725,0x285bdd4551aabe9601cbbc28c721cdd0b4003ddb1ca4a0304a669e8ff06aa45855ffcd169a2e97ec3f0d18775ffb50d407d944729df6831c30a287ef68397bebfc2026291cf7a509b736a56cfb7143cde52025b75df03), (726,0x4140a0bc72f36ca0de03d1dca370b6f4c8b9bf1b1c284868aa737477e654fbfcce7dbd7561895dd2680a21aeb6f5fc3bda110f4ec224bbb21daac7df5ecae2d40e04a9462cb1b51bfbf11edd1dd90850c6d926ef74ab3), (726,0x698027a74bac683d873ef988f638ac8e345801556a586d09fd403e7fb882c17336bdfc15bdcfb60c1c9f0d0fc226025188312a3ba59fe49d2ca7bf63ea7d0773b30ac9f96ccbbdad2cf2ee7e1485e0412dd1f272349c0), (727,0xaa92f7803b9bf0220e32298b9b292b099a5141440c98c01b058ee3656a8416fb8dffba576c1bf627c67103f39cdf8bc5126eb64342ca0f9590f144bf6abb2ce60efccbd7f41d5fba333048c8b911388c592b8d93c86b2), (728,0x113c90bce5be0781d880ab531a753627f7bee228c36dcdee2a97c6a891d99e47dc313ff6dd78e1c4ccf5f8294d667dafdd4f942fa011820bb98bccd899866163f31710ee9ed766bd6be0c1abefe803fc6b9f2bd460ac06), (728,0x1bde43f3c033fd656d0c5d87402f400d971d751bacff1fe180eb0d058476f01e1a46078319bd08cfc33a4b547ba61972c0ae3579ba9c7bfce1ba303184b957e39e9365b1c1657b0ffbe6bfcb39bd5b1d9eb12b839352de), (729,0x2d0eba79f955c81bd4a14caba8baaecc71148c60467b54a63bccda2fbf45e3dd617e9e40332d90bdf664d45d904fec97b111a6deb17a6292c91eb1f40f100dc1df66e2cb46133ac90c8dac3c8876c2ae6d6989c0b2afa6), (730,0x48d96d372ba0627f4d3fc43cddb1aa2aa655a2da12d831a1119aa0bd3b2c8f82aab14c62ac4febe710505ed31accb086755179256ebd0ac77c6c7008dfbd7e67887218e2480c44070dcb0946bc0eb8d10e690c11b56542)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem checked_994 : ∀ j∈List.range 8, cell 994 j row_994=true := by decide +kernel

private def row_1002 : List (ℕ×ℕ) := [(730,0x75c884c2fa091a4725842084220457892bf0db4786881eb741d1c7bc9103c81bcf855c740eaa29a95119dde1a7467c153f6626b64537a8cf7da059b989f6f4aa7c8d789c00959e4f489645af4c4d3286bcff37df00b861), (731,0xbe6ecb921498016e053fd9d9eb00facad62140907e7bea5e41b1ece07c748e566130c1c3f2929da785adc933d7616ca50563d996077151a6ed9a74fc5dc5b2c9d79c73f1c944aafc76bf27485a015395414dc57c164095), (732,0x133e49d34941195c50b03a5a000b98db860293c921252b09b726e417ec156098c3fb445ff7dbd829458af6e7a52ea5c72f620112598c4b84145366153dc9e7d32b279208122e2c1e88c5b6586961d2d0ba2f7f07ca35499), (732,0x1f1cdb326e31740f48d8f147e98aff1336442a74f445726dac93d3c598750b22a71a762f0840a5d759bc67ae6598f02f23e7331f45306b1e4d282a9fbdc7251c915ca102461a74ed956f699890612125ea10e3ff3443188), (733,0x324da21aa299b0237646e11f7d515281bc68f46bdedcd0e8988fe39921ad13e9e207e0466913ec56ca6d8a1e6a71adc5003fc07f24f4bc18344c460fe2c27748b008afb328e257b6bf0ac78a96eb74d9c3fa6215576c8a4), (734,0x5154a4e5e80e1a4dc87d9f00a71fcc66b87c35d20c6c417254a88db1c5806549ddfa58e075354abb87619fa7a782f108359fd1587b62a7d5b457d52ed089f581031bcdd3f82fdb769e70471a100348bc876bcd8c4154b1b), (735,0x837ef52a98fa826984a173bf3a69330af72c7e4ecc62536282db513a289edef3ac98b42c5210789c8869e393c74a5d3bf46f32d7199d1bc79fc4edfe5e12422ddffa1bb37dbc4c90b13fe413a83f95e5f340d72159b3212), (735,0xd49a7f297d4abd4e83f918b45b1915a0ca1f38d94f5dd036dc0f147eadd7902ae4b241db25eafda75075d5c429d2803b97c6acf205eef644ab167f03c789ae648601a4170d35a9b9cdb95414c953fbee55acff656ffc272)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem checked_1002 : ∀ j∈List.range 8, cell 1002 j row_1002=true := by decide +kernel

private def row_1010 : List (ℕ×ℕ) := [(736,0x157bd2062dbcfce26ebc44c40a005a6f06583c0db3c690509314c67c91b9dcb9971b61e10a5905b7a9e1264cb5713d30c5efbfa703106bd1568ab90fefa8cbfae7f07f93124c9953df0b3b319e426e99b43de026f78bc237), (737,0x22bc258cb2a192d54b6c2ca40e4acf6f254719d5eb55b9c66014fec3b2057d09cb49faebde0eaf6cdb16946de33cdec6d20e164638f103f966f1042e78af83bbe5a0786d403edc1877e5266a03c4601b5d405c429f1c8478), (737,0x3828e1f4d0130bd6c057e4e8d3ade11ae6fa250cb426f572dc398542fc6f1e6345c64d319f0d30eae12f34461feae80084dad2c10be0b8c6daaac7d077399b98e75642f1509e002532a34fa143c856633875860c6b25b153), (738,0x5acca40424b2c586169e54443d22ee8ec2e9be32596e60ba97047e49808a9453bd39f229ba34363e51f45ce32fea65c56282c23ec118602851f616f836c4d03d53f9ae0c7e4a81a1b79dae353d2f8b1cef4692eb2a7298f8), (739,0x92ce17748a64c72cc736909b184dd15f1e425350ff22814ec5a8257ed2eb7c467a13d626400a5d8293dca062d4f653781914e3c7e9e4c4d69adda969f869991b2df089e2c385aad27e373a2150ed7e49e06ff7487f9512d7), (739,0xed5afa9617769bea558880e28ada53e7177822fa549ce399304a758439ae9cb6853e70e1cba96df042c8ffd1d5b3a249aa332053d3723df79d71b991984a4e39bea3d3dfaf665eb6804d29fcd760ac7ccb38f99fe26c9bff), (740,0x17fc1fe526686b1781adffa4b4f7c5f9896fa4ec2b7834dc0964e13c68d03032f07771d42b820d7288dc3daeeff8043324393841dd742a43047e3a49349921db7029a7a0b2460194411bacd9b0ea513ad3243738b98affc66), (741,0x26c76510f9f47eda06187499848bd2d4a3f265c009f23db10db9ed47fc11a9016fb6d214ae6381c5f65114d5b65ab088e7b7ed0eeb597e3a9483a124777c44a3a5520284cd6a44b5e8a9eb4f1829aeb467331c142238831e6)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem checked_1010 : ∀ j∈List.range 8, cell 1010 j row_1010=true := by decide +kernel

private def row_1018 : List (ℕ×ℕ) := [(741,0x3eb2adc2e3ab36a44873f54dfa3da7d4a9c305f591077b25de51c2bdfc351e8b799b078c132c1092f8cbafbd126847242e4f08e9dea8057e7f28b82ccef02d0813409ed2894b3e8117785c885f160685e914d6d5f205a8eeb), (742,0x655ed87310c917483e9399c86bcbce36cad965f12399ce7be6637988f1f7279302a258820da07b4b2477d966ce35f00c34173986d922338f373b655ed111fc77bbd4f3ffa98a38510ca14b05791567ea3fc14b279bf6019fe), (743,0xa3e58074914e12fc39f5d0be3fef045aca76e8882b36f2ed01f70559de5725da19cb3133232165305ddefc3fcbc52dede6d689f7a43aa702c5eb6b52b67e64584fbc382012420b899bacfac0c3a037d76bf95b512a1ae28a4), (744,0x108fd2be2f4e2317e5323d246578736e5f65277350979100d51a789d08ea39912db01391f4e93b805603d705f247e490e993b0274a32a826c7d7be39b1911a44a0db70181ffde863d5cf09d1a5ff5deefb7d4ee76c9f4efbab), (744,0x1ac6f98795382e7e4960224bbbfd605d04e91b9fd4ad97e91f3a2b00590214da65d8a12e68eef23a09786f7584eab3c7543e44defc8e88d49d56a3263801155a7f585cdb2ad15fa3b2e5d0a1544940202cc130c4a77282fe88), (745,0x2b4b2b5715fb1b732e95e9eb3ed1b661d30b60c8008d652ee26aa007d385e08cf36f4738ae85482b104dd66eaa5951e20aeb1cfbb2c22134560ba523c4a43d3de38b26a0d69a366f7aeea88ab2984deb4bac475d89f06bef36), (747,0x45ff57bebbdba04b5323bb967f958cf1d230772f6b53df06c18f88e1658f771fa3e06783e1fc7800eddaf6b6960eb9a4b2d1d3a9565b8b0cbaf31a8a0f6a68af132a2fd32e2534210a82bccebda06772c4bd8a3cc22a4bb22b)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem checked_1018 : ∀ j∈List.range 7, cell 1018 j row_1018=true := by decide +kernel

theorem first_two {q a:ℕ} {ε:ℝ} (hq:0 < q) (ha:1 < a) (small:a ≤ 1024)
    (ep:(2:ℝ)^ε=((a:ℝ)+1)/a) (eq:(q:ℝ)^ε=2) : False := by
  by_cases h514:a < 514
  ·
    by_cases h258:a < 258
    ·
      by_cases h130:a < 130
      ·
        by_cases h66:a < 66
        ·
          by_cases h34:a < 34
          ·
            by_cases h18:a < 18
            ·
              by_cases h10:a < 10
              ·
                exact cell_correct hq ha (show 2+(a-2)=a by omega) (checked_2 (a-2) (List.mem_range.mpr (by omega))) ep eq
              ·
                exact cell_correct hq ha (show 10+(a-10)=a by omega) (checked_10 (a-10) (List.mem_range.mpr (by omega))) ep eq
            ·
              by_cases h26:a < 26
              ·
                exact cell_correct hq ha (show 18+(a-18)=a by omega) (checked_18 (a-18) (List.mem_range.mpr (by omega))) ep eq
              ·
                exact cell_correct hq ha (show 26+(a-26)=a by omega) (checked_26 (a-26) (List.mem_range.mpr (by omega))) ep eq
          ·
            by_cases h50:a < 50
            ·
              by_cases h42:a < 42
              ·
                exact cell_correct hq ha (show 34+(a-34)=a by omega) (checked_34 (a-34) (List.mem_range.mpr (by omega))) ep eq
              ·
                exact cell_correct hq ha (show 42+(a-42)=a by omega) (checked_42 (a-42) (List.mem_range.mpr (by omega))) ep eq
            ·
              by_cases h58:a < 58
              ·
                exact cell_correct hq ha (show 50+(a-50)=a by omega) (checked_50 (a-50) (List.mem_range.mpr (by omega))) ep eq
              ·
                exact cell_correct hq ha (show 58+(a-58)=a by omega) (checked_58 (a-58) (List.mem_range.mpr (by omega))) ep eq
        ·
          by_cases h98:a < 98
          ·
            by_cases h82:a < 82
            ·
              by_cases h74:a < 74
              ·
                exact cell_correct hq ha (show 66+(a-66)=a by omega) (checked_66 (a-66) (List.mem_range.mpr (by omega))) ep eq
              ·
                exact cell_correct hq ha (show 74+(a-74)=a by omega) (checked_74 (a-74) (List.mem_range.mpr (by omega))) ep eq
            ·
              by_cases h90:a < 90
              ·
                exact cell_correct hq ha (show 82+(a-82)=a by omega) (checked_82 (a-82) (List.mem_range.mpr (by omega))) ep eq
              ·
                exact cell_correct hq ha (show 90+(a-90)=a by omega) (checked_90 (a-90) (List.mem_range.mpr (by omega))) ep eq
          ·
            by_cases h114:a < 114
            ·
              by_cases h106:a < 106
              ·
                exact cell_correct hq ha (show 98+(a-98)=a by omega) (checked_98 (a-98) (List.mem_range.mpr (by omega))) ep eq
              ·
                exact cell_correct hq ha (show 106+(a-106)=a by omega) (checked_106 (a-106) (List.mem_range.mpr (by omega))) ep eq
            ·
              by_cases h122:a < 122
              ·
                exact cell_correct hq ha (show 114+(a-114)=a by omega) (checked_114 (a-114) (List.mem_range.mpr (by omega))) ep eq
              ·
                exact cell_correct hq ha (show 122+(a-122)=a by omega) (checked_122 (a-122) (List.mem_range.mpr (by omega))) ep eq
      ·
        by_cases h194:a < 194
        ·
          by_cases h162:a < 162
          ·
            by_cases h146:a < 146
            ·
              by_cases h138:a < 138
              ·
                exact cell_correct hq ha (show 130+(a-130)=a by omega) (checked_130 (a-130) (List.mem_range.mpr (by omega))) ep eq
              ·
                exact cell_correct hq ha (show 138+(a-138)=a by omega) (checked_138 (a-138) (List.mem_range.mpr (by omega))) ep eq
            ·
              by_cases h154:a < 154
              ·
                exact cell_correct hq ha (show 146+(a-146)=a by omega) (checked_146 (a-146) (List.mem_range.mpr (by omega))) ep eq
              ·
                exact cell_correct hq ha (show 154+(a-154)=a by omega) (checked_154 (a-154) (List.mem_range.mpr (by omega))) ep eq
          ·
            by_cases h178:a < 178
            ·
              by_cases h170:a < 170
              ·
                exact cell_correct hq ha (show 162+(a-162)=a by omega) (checked_162 (a-162) (List.mem_range.mpr (by omega))) ep eq
              ·
                exact cell_correct hq ha (show 170+(a-170)=a by omega) (checked_170 (a-170) (List.mem_range.mpr (by omega))) ep eq
            ·
              by_cases h186:a < 186
              ·
                exact cell_correct hq ha (show 178+(a-178)=a by omega) (checked_178 (a-178) (List.mem_range.mpr (by omega))) ep eq
              ·
                exact cell_correct hq ha (show 186+(a-186)=a by omega) (checked_186 (a-186) (List.mem_range.mpr (by omega))) ep eq
        ·
          by_cases h226:a < 226
          ·
            by_cases h210:a < 210
            ·
              by_cases h202:a < 202
              ·
                exact cell_correct hq ha (show 194+(a-194)=a by omega) (checked_194 (a-194) (List.mem_range.mpr (by omega))) ep eq
              ·
                exact cell_correct hq ha (show 202+(a-202)=a by omega) (checked_202 (a-202) (List.mem_range.mpr (by omega))) ep eq
            ·
              by_cases h218:a < 218
              ·
                exact cell_correct hq ha (show 210+(a-210)=a by omega) (checked_210 (a-210) (List.mem_range.mpr (by omega))) ep eq
              ·
                exact cell_correct hq ha (show 218+(a-218)=a by omega) (checked_218 (a-218) (List.mem_range.mpr (by omega))) ep eq
          ·
            by_cases h242:a < 242
            ·
              by_cases h234:a < 234
              ·
                exact cell_correct hq ha (show 226+(a-226)=a by omega) (checked_226 (a-226) (List.mem_range.mpr (by omega))) ep eq
              ·
                exact cell_correct hq ha (show 234+(a-234)=a by omega) (checked_234 (a-234) (List.mem_range.mpr (by omega))) ep eq
            ·
              by_cases h250:a < 250
              ·
                exact cell_correct hq ha (show 242+(a-242)=a by omega) (checked_242 (a-242) (List.mem_range.mpr (by omega))) ep eq
              ·
                exact cell_correct hq ha (show 250+(a-250)=a by omega) (checked_250 (a-250) (List.mem_range.mpr (by omega))) ep eq
    ·
      by_cases h386:a < 386
      ·
        by_cases h322:a < 322
        ·
          by_cases h290:a < 290
          ·
            by_cases h274:a < 274
            ·
              by_cases h266:a < 266
              ·
                exact cell_correct hq ha (show 258+(a-258)=a by omega) (checked_258 (a-258) (List.mem_range.mpr (by omega))) ep eq
              ·
                exact cell_correct hq ha (show 266+(a-266)=a by omega) (checked_266 (a-266) (List.mem_range.mpr (by omega))) ep eq
            ·
              by_cases h282:a < 282
              ·
                exact cell_correct hq ha (show 274+(a-274)=a by omega) (checked_274 (a-274) (List.mem_range.mpr (by omega))) ep eq
              ·
                exact cell_correct hq ha (show 282+(a-282)=a by omega) (checked_282 (a-282) (List.mem_range.mpr (by omega))) ep eq
          ·
            by_cases h306:a < 306
            ·
              by_cases h298:a < 298
              ·
                exact cell_correct hq ha (show 290+(a-290)=a by omega) (checked_290 (a-290) (List.mem_range.mpr (by omega))) ep eq
              ·
                exact cell_correct hq ha (show 298+(a-298)=a by omega) (checked_298 (a-298) (List.mem_range.mpr (by omega))) ep eq
            ·
              by_cases h314:a < 314
              ·
                exact cell_correct hq ha (show 306+(a-306)=a by omega) (checked_306 (a-306) (List.mem_range.mpr (by omega))) ep eq
              ·
                exact cell_correct hq ha (show 314+(a-314)=a by omega) (checked_314 (a-314) (List.mem_range.mpr (by omega))) ep eq
        ·
          by_cases h354:a < 354
          ·
            by_cases h338:a < 338
            ·
              by_cases h330:a < 330
              ·
                exact cell_correct hq ha (show 322+(a-322)=a by omega) (checked_322 (a-322) (List.mem_range.mpr (by omega))) ep eq
              ·
                exact cell_correct hq ha (show 330+(a-330)=a by omega) (checked_330 (a-330) (List.mem_range.mpr (by omega))) ep eq
            ·
              by_cases h346:a < 346
              ·
                exact cell_correct hq ha (show 338+(a-338)=a by omega) (checked_338 (a-338) (List.mem_range.mpr (by omega))) ep eq
              ·
                exact cell_correct hq ha (show 346+(a-346)=a by omega) (checked_346 (a-346) (List.mem_range.mpr (by omega))) ep eq
          ·
            by_cases h370:a < 370
            ·
              by_cases h362:a < 362
              ·
                exact cell_correct hq ha (show 354+(a-354)=a by omega) (checked_354 (a-354) (List.mem_range.mpr (by omega))) ep eq
              ·
                exact cell_correct hq ha (show 362+(a-362)=a by omega) (checked_362 (a-362) (List.mem_range.mpr (by omega))) ep eq
            ·
              by_cases h378:a < 378
              ·
                exact cell_correct hq ha (show 370+(a-370)=a by omega) (checked_370 (a-370) (List.mem_range.mpr (by omega))) ep eq
              ·
                exact cell_correct hq ha (show 378+(a-378)=a by omega) (checked_378 (a-378) (List.mem_range.mpr (by omega))) ep eq
      ·
        by_cases h450:a < 450
        ·
          by_cases h418:a < 418
          ·
            by_cases h402:a < 402
            ·
              by_cases h394:a < 394
              ·
                exact cell_correct hq ha (show 386+(a-386)=a by omega) (checked_386 (a-386) (List.mem_range.mpr (by omega))) ep eq
              ·
                exact cell_correct hq ha (show 394+(a-394)=a by omega) (checked_394 (a-394) (List.mem_range.mpr (by omega))) ep eq
            ·
              by_cases h410:a < 410
              ·
                exact cell_correct hq ha (show 402+(a-402)=a by omega) (checked_402 (a-402) (List.mem_range.mpr (by omega))) ep eq
              ·
                exact cell_correct hq ha (show 410+(a-410)=a by omega) (checked_410 (a-410) (List.mem_range.mpr (by omega))) ep eq
          ·
            by_cases h434:a < 434
            ·
              by_cases h426:a < 426
              ·
                exact cell_correct hq ha (show 418+(a-418)=a by omega) (checked_418 (a-418) (List.mem_range.mpr (by omega))) ep eq
              ·
                exact cell_correct hq ha (show 426+(a-426)=a by omega) (checked_426 (a-426) (List.mem_range.mpr (by omega))) ep eq
            ·
              by_cases h442:a < 442
              ·
                exact cell_correct hq ha (show 434+(a-434)=a by omega) (checked_434 (a-434) (List.mem_range.mpr (by omega))) ep eq
              ·
                exact cell_correct hq ha (show 442+(a-442)=a by omega) (checked_442 (a-442) (List.mem_range.mpr (by omega))) ep eq
        ·
          by_cases h482:a < 482
          ·
            by_cases h466:a < 466
            ·
              by_cases h458:a < 458
              ·
                exact cell_correct hq ha (show 450+(a-450)=a by omega) (checked_450 (a-450) (List.mem_range.mpr (by omega))) ep eq
              ·
                exact cell_correct hq ha (show 458+(a-458)=a by omega) (checked_458 (a-458) (List.mem_range.mpr (by omega))) ep eq
            ·
              by_cases h474:a < 474
              ·
                exact cell_correct hq ha (show 466+(a-466)=a by omega) (checked_466 (a-466) (List.mem_range.mpr (by omega))) ep eq
              ·
                exact cell_correct hq ha (show 474+(a-474)=a by omega) (checked_474 (a-474) (List.mem_range.mpr (by omega))) ep eq
          ·
            by_cases h498:a < 498
            ·
              by_cases h490:a < 490
              ·
                exact cell_correct hq ha (show 482+(a-482)=a by omega) (checked_482 (a-482) (List.mem_range.mpr (by omega))) ep eq
              ·
                exact cell_correct hq ha (show 490+(a-490)=a by omega) (checked_490 (a-490) (List.mem_range.mpr (by omega))) ep eq
            ·
              by_cases h506:a < 506
              ·
                exact cell_correct hq ha (show 498+(a-498)=a by omega) (checked_498 (a-498) (List.mem_range.mpr (by omega))) ep eq
              ·
                exact cell_correct hq ha (show 506+(a-506)=a by omega) (checked_506 (a-506) (List.mem_range.mpr (by omega))) ep eq
  ·
    by_cases h770:a < 770
    ·
      by_cases h642:a < 642
      ·
        by_cases h578:a < 578
        ·
          by_cases h546:a < 546
          ·
            by_cases h530:a < 530
            ·
              by_cases h522:a < 522
              ·
                exact cell_correct hq ha (show 514+(a-514)=a by omega) (checked_514 (a-514) (List.mem_range.mpr (by omega))) ep eq
              ·
                exact cell_correct hq ha (show 522+(a-522)=a by omega) (checked_522 (a-522) (List.mem_range.mpr (by omega))) ep eq
            ·
              by_cases h538:a < 538
              ·
                exact cell_correct hq ha (show 530+(a-530)=a by omega) (checked_530 (a-530) (List.mem_range.mpr (by omega))) ep eq
              ·
                exact cell_correct hq ha (show 538+(a-538)=a by omega) (checked_538 (a-538) (List.mem_range.mpr (by omega))) ep eq
          ·
            by_cases h562:a < 562
            ·
              by_cases h554:a < 554
              ·
                exact cell_correct hq ha (show 546+(a-546)=a by omega) (checked_546 (a-546) (List.mem_range.mpr (by omega))) ep eq
              ·
                exact cell_correct hq ha (show 554+(a-554)=a by omega) (checked_554 (a-554) (List.mem_range.mpr (by omega))) ep eq
            ·
              by_cases h570:a < 570
              ·
                exact cell_correct hq ha (show 562+(a-562)=a by omega) (checked_562 (a-562) (List.mem_range.mpr (by omega))) ep eq
              ·
                exact cell_correct hq ha (show 570+(a-570)=a by omega) (checked_570 (a-570) (List.mem_range.mpr (by omega))) ep eq
        ·
          by_cases h610:a < 610
          ·
            by_cases h594:a < 594
            ·
              by_cases h586:a < 586
              ·
                exact cell_correct hq ha (show 578+(a-578)=a by omega) (checked_578 (a-578) (List.mem_range.mpr (by omega))) ep eq
              ·
                exact cell_correct hq ha (show 586+(a-586)=a by omega) (checked_586 (a-586) (List.mem_range.mpr (by omega))) ep eq
            ·
              by_cases h602:a < 602
              ·
                exact cell_correct hq ha (show 594+(a-594)=a by omega) (checked_594 (a-594) (List.mem_range.mpr (by omega))) ep eq
              ·
                exact cell_correct hq ha (show 602+(a-602)=a by omega) (checked_602 (a-602) (List.mem_range.mpr (by omega))) ep eq
          ·
            by_cases h626:a < 626
            ·
              by_cases h618:a < 618
              ·
                exact cell_correct hq ha (show 610+(a-610)=a by omega) (checked_610 (a-610) (List.mem_range.mpr (by omega))) ep eq
              ·
                exact cell_correct hq ha (show 618+(a-618)=a by omega) (checked_618 (a-618) (List.mem_range.mpr (by omega))) ep eq
            ·
              by_cases h634:a < 634
              ·
                exact cell_correct hq ha (show 626+(a-626)=a by omega) (checked_626 (a-626) (List.mem_range.mpr (by omega))) ep eq
              ·
                exact cell_correct hq ha (show 634+(a-634)=a by omega) (checked_634 (a-634) (List.mem_range.mpr (by omega))) ep eq
      ·
        by_cases h706:a < 706
        ·
          by_cases h674:a < 674
          ·
            by_cases h658:a < 658
            ·
              by_cases h650:a < 650
              ·
                exact cell_correct hq ha (show 642+(a-642)=a by omega) (checked_642 (a-642) (List.mem_range.mpr (by omega))) ep eq
              ·
                exact cell_correct hq ha (show 650+(a-650)=a by omega) (checked_650 (a-650) (List.mem_range.mpr (by omega))) ep eq
            ·
              by_cases h666:a < 666
              ·
                exact cell_correct hq ha (show 658+(a-658)=a by omega) (checked_658 (a-658) (List.mem_range.mpr (by omega))) ep eq
              ·
                exact cell_correct hq ha (show 666+(a-666)=a by omega) (checked_666 (a-666) (List.mem_range.mpr (by omega))) ep eq
          ·
            by_cases h690:a < 690
            ·
              by_cases h682:a < 682
              ·
                exact cell_correct hq ha (show 674+(a-674)=a by omega) (checked_674 (a-674) (List.mem_range.mpr (by omega))) ep eq
              ·
                exact cell_correct hq ha (show 682+(a-682)=a by omega) (checked_682 (a-682) (List.mem_range.mpr (by omega))) ep eq
            ·
              by_cases h698:a < 698
              ·
                exact cell_correct hq ha (show 690+(a-690)=a by omega) (checked_690 (a-690) (List.mem_range.mpr (by omega))) ep eq
              ·
                exact cell_correct hq ha (show 698+(a-698)=a by omega) (checked_698 (a-698) (List.mem_range.mpr (by omega))) ep eq
        ·
          by_cases h738:a < 738
          ·
            by_cases h722:a < 722
            ·
              by_cases h714:a < 714
              ·
                exact cell_correct hq ha (show 706+(a-706)=a by omega) (checked_706 (a-706) (List.mem_range.mpr (by omega))) ep eq
              ·
                exact cell_correct hq ha (show 714+(a-714)=a by omega) (checked_714 (a-714) (List.mem_range.mpr (by omega))) ep eq
            ·
              by_cases h730:a < 730
              ·
                exact cell_correct hq ha (show 722+(a-722)=a by omega) (checked_722 (a-722) (List.mem_range.mpr (by omega))) ep eq
              ·
                exact cell_correct hq ha (show 730+(a-730)=a by omega) (checked_730 (a-730) (List.mem_range.mpr (by omega))) ep eq
          ·
            by_cases h754:a < 754
            ·
              by_cases h746:a < 746
              ·
                exact cell_correct hq ha (show 738+(a-738)=a by omega) (checked_738 (a-738) (List.mem_range.mpr (by omega))) ep eq
              ·
                exact cell_correct hq ha (show 746+(a-746)=a by omega) (checked_746 (a-746) (List.mem_range.mpr (by omega))) ep eq
            ·
              by_cases h762:a < 762
              ·
                exact cell_correct hq ha (show 754+(a-754)=a by omega) (checked_754 (a-754) (List.mem_range.mpr (by omega))) ep eq
              ·
                exact cell_correct hq ha (show 762+(a-762)=a by omega) (checked_762 (a-762) (List.mem_range.mpr (by omega))) ep eq
    ·
      by_cases h898:a < 898
      ·
        by_cases h834:a < 834
        ·
          by_cases h802:a < 802
          ·
            by_cases h786:a < 786
            ·
              by_cases h778:a < 778
              ·
                exact cell_correct hq ha (show 770+(a-770)=a by omega) (checked_770 (a-770) (List.mem_range.mpr (by omega))) ep eq
              ·
                exact cell_correct hq ha (show 778+(a-778)=a by omega) (checked_778 (a-778) (List.mem_range.mpr (by omega))) ep eq
            ·
              by_cases h794:a < 794
              ·
                exact cell_correct hq ha (show 786+(a-786)=a by omega) (checked_786 (a-786) (List.mem_range.mpr (by omega))) ep eq
              ·
                exact cell_correct hq ha (show 794+(a-794)=a by omega) (checked_794 (a-794) (List.mem_range.mpr (by omega))) ep eq
          ·
            by_cases h818:a < 818
            ·
              by_cases h810:a < 810
              ·
                exact cell_correct hq ha (show 802+(a-802)=a by omega) (checked_802 (a-802) (List.mem_range.mpr (by omega))) ep eq
              ·
                exact cell_correct hq ha (show 810+(a-810)=a by omega) (checked_810 (a-810) (List.mem_range.mpr (by omega))) ep eq
            ·
              by_cases h826:a < 826
              ·
                exact cell_correct hq ha (show 818+(a-818)=a by omega) (checked_818 (a-818) (List.mem_range.mpr (by omega))) ep eq
              ·
                exact cell_correct hq ha (show 826+(a-826)=a by omega) (checked_826 (a-826) (List.mem_range.mpr (by omega))) ep eq
        ·
          by_cases h866:a < 866
          ·
            by_cases h850:a < 850
            ·
              by_cases h842:a < 842
              ·
                exact cell_correct hq ha (show 834+(a-834)=a by omega) (checked_834 (a-834) (List.mem_range.mpr (by omega))) ep eq
              ·
                exact cell_correct hq ha (show 842+(a-842)=a by omega) (checked_842 (a-842) (List.mem_range.mpr (by omega))) ep eq
            ·
              by_cases h858:a < 858
              ·
                exact cell_correct hq ha (show 850+(a-850)=a by omega) (checked_850 (a-850) (List.mem_range.mpr (by omega))) ep eq
              ·
                exact cell_correct hq ha (show 858+(a-858)=a by omega) (checked_858 (a-858) (List.mem_range.mpr (by omega))) ep eq
          ·
            by_cases h882:a < 882
            ·
              by_cases h874:a < 874
              ·
                exact cell_correct hq ha (show 866+(a-866)=a by omega) (checked_866 (a-866) (List.mem_range.mpr (by omega))) ep eq
              ·
                exact cell_correct hq ha (show 874+(a-874)=a by omega) (checked_874 (a-874) (List.mem_range.mpr (by omega))) ep eq
            ·
              by_cases h890:a < 890
              ·
                exact cell_correct hq ha (show 882+(a-882)=a by omega) (checked_882 (a-882) (List.mem_range.mpr (by omega))) ep eq
              ·
                exact cell_correct hq ha (show 890+(a-890)=a by omega) (checked_890 (a-890) (List.mem_range.mpr (by omega))) ep eq
      ·
        by_cases h962:a < 962
        ·
          by_cases h930:a < 930
          ·
            by_cases h914:a < 914
            ·
              by_cases h906:a < 906
              ·
                exact cell_correct hq ha (show 898+(a-898)=a by omega) (checked_898 (a-898) (List.mem_range.mpr (by omega))) ep eq
              ·
                exact cell_correct hq ha (show 906+(a-906)=a by omega) (checked_906 (a-906) (List.mem_range.mpr (by omega))) ep eq
            ·
              by_cases h922:a < 922
              ·
                exact cell_correct hq ha (show 914+(a-914)=a by omega) (checked_914 (a-914) (List.mem_range.mpr (by omega))) ep eq
              ·
                exact cell_correct hq ha (show 922+(a-922)=a by omega) (checked_922 (a-922) (List.mem_range.mpr (by omega))) ep eq
          ·
            by_cases h946:a < 946
            ·
              by_cases h938:a < 938
              ·
                exact cell_correct hq ha (show 930+(a-930)=a by omega) (checked_930 (a-930) (List.mem_range.mpr (by omega))) ep eq
              ·
                exact cell_correct hq ha (show 938+(a-938)=a by omega) (checked_938 (a-938) (List.mem_range.mpr (by omega))) ep eq
            ·
              by_cases h954:a < 954
              ·
                exact cell_correct hq ha (show 946+(a-946)=a by omega) (checked_946 (a-946) (List.mem_range.mpr (by omega))) ep eq
              ·
                exact cell_correct hq ha (show 954+(a-954)=a by omega) (checked_954 (a-954) (List.mem_range.mpr (by omega))) ep eq
        ·
          by_cases h994:a < 994
          ·
            by_cases h978:a < 978
            ·
              by_cases h970:a < 970
              ·
                exact cell_correct hq ha (show 962+(a-962)=a by omega) (checked_962 (a-962) (List.mem_range.mpr (by omega))) ep eq
              ·
                exact cell_correct hq ha (show 970+(a-970)=a by omega) (checked_970 (a-970) (List.mem_range.mpr (by omega))) ep eq
            ·
              by_cases h986:a < 986
              ·
                exact cell_correct hq ha (show 978+(a-978)=a by omega) (checked_978 (a-978) (List.mem_range.mpr (by omega))) ep eq
              ·
                exact cell_correct hq ha (show 986+(a-986)=a by omega) (checked_986 (a-986) (List.mem_range.mpr (by omega))) ep eq
          ·
            by_cases h1010:a < 1010
            ·
              by_cases h1002:a < 1002
              ·
                exact cell_correct hq ha (show 994+(a-994)=a by omega) (checked_994 (a-994) (List.mem_range.mpr (by omega))) ep eq
              ·
                exact cell_correct hq ha (show 1002+(a-1002)=a by omega) (checked_1002 (a-1002) (List.mem_range.mpr (by omega))) ep eq
            ·
              by_cases h1018:a < 1018
              ·
                exact cell_correct hq ha (show 1010+(a-1010)=a by omega) (checked_1010 (a-1010) (List.mem_range.mpr (by omega))) ep eq
              ·
                exact cell_correct hq ha (show 1018+(a-1018)=a by omega) (checked_1018 (a-1018) (List.mem_range.mpr (by omega))) ep eq
end ThresholdDigits
end

section
namespace ThresholdDigits

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem ok_3_2 : priceCheck 30 3 2 0x6=true := by decide +kernel
theorem omit_3_2 {q:ℕ} {ε:ℝ} (hq:0 < q) (ep:(3:ℝ)^ε=((2:ℝ)+1)/2) (eq:(q:ℝ)^ε=2) : False :=
  excludes (by decide) hq (by decide) (by decide) ep eq ok_3_2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem ok_3_3 : priceCheck 31 3 3 0xe=true := by decide +kernel
theorem omit_3_3 {q:ℕ} {ε:ℝ} (hq:0 < q) (ep:(3:ℝ)^ε=((3:ℝ)+1)/3) (eq:(q:ℝ)^ε=2) : False :=
  excludes (by decide) hq (by decide) (by decide) ep eq ok_3_3

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem ok_3_8 : priceCheck 39 3 8 0x282=true := by decide +kernel
theorem omit_3_8 {q:ℕ} {ε:ℝ} (hq:0 < q) (ep:(3:ℝ)^ε=((8:ℝ)+1)/8) (eq:(q:ℝ)^ε=2) : False :=
  excludes (by decide) hq (by decide) (by decide) ep eq ok_3_8

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem ok_5_4 : priceCheck 36 5 4 0x94=true := by decide +kernel
theorem omit_5_4 {q:ℕ} {ε:ℝ} (hq:0 < q) (ep:(5:ℝ)^ε=((4:ℝ)+1)/4) (eq:(q:ℝ)^ε=2) : False :=
  excludes (by decide) hq (by decide) (by decide) ep eq ok_5_4

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem ok_7_7 : priceCheck 43 7 7 0x5f2f=true := by decide +kernel
theorem omit_7_7 {q:ℕ} {ε:ℝ} (hq:0 < q) (ep:(7:ℝ)^ε=((7:ℝ)+1)/7) (eq:(q:ℝ)^ε=2) : False :=
  excludes (by decide) hq (by decide) (by decide) ep eq ok_7_7

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem ok_17_16 : priceCheck 77 17 16 0x6a6d119c257e=true := by decide +kernel
theorem omit_17_16 {q:ℕ} {ε:ℝ} (hq:0 < q) (ep:(17:ℝ)^ε=((16:ℝ)+1)/16) (eq:(q:ℝ)^ε=2) : False :=
  excludes (by decide) hq (by decide) (by decide) ep eq ok_17_16

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem ok_31_31 : priceCheck 139 31 31 0x11e534b9b1e1df22cdc3c6facc36=true := by decide +kernel
theorem omit_31_31 {q:ℕ} {ε:ℝ} (hq:0 < q) (ep:(31:ℝ)^ε=((31:ℝ)+1)/31) (eq:(q:ℝ)^ε=2) : False :=
  excludes (by decide) hq (by decide) (by decide) ep eq ok_31_31

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem ok_127_127 : priceCheck 650 127 127 0x318bb1b486f213b8673ad163e27834e1e7c608970ee92b2dff8a0875e64937b1c43913fc88c868cf1248bef3821dabafc328b9c78cdf146a8e9a392ba53b0a3c502d922d3dc1cbb07ee525bae22=true := by decide +kernel
theorem omit_127_127 {q:ℕ} {ε:ℝ} (hq:0 < q) (ep:(127:ℝ)^ε=((127:ℝ)+1)/127) (eq:(q:ℝ)^ε=2) : False :=
  excludes (by decide) hq (by decide) (by decide) ep eq ok_127_127

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem ok_257_256 : priceCheck 1458 257 256 0xa197949351b3ee75d80fda583ed4bdf735dec011d096d0b40fedb9e8f2355c393afae6cf7fe4193c1a292f759e446d2db3915c76b44d5b05db07ae9c802410689fde5e0e22dc8442055ef0f1fbf614ab55ef23f7bbcddc25e5ec771ec038a4ae5863bf77307d374888db04bf43215ba4a6ded6535dcde318b16cb67dd3ca8192d508df621ec3842fa7184877cbb20df1fd22b6c019c17ccf5b42b170fcfcca900a7c0c5efed91428602eaff4a2b2af0fc29d=true := by decide +kernel
theorem omit_257_256 {q:ℕ} {ε:ℝ} (hq:0 < q) (ep:(257:ℝ)^ε=((256:ℝ)+1)/256) (eq:(q:ℝ)^ε=2) : False :=
  excludes (by decide) hq (by decide) (by decide) ep eq ok_257_256
end ThresholdDigits
end

section
namespace CollisionSupport
open ShortRelation Geometry

theorem first_range {p q a:ℕ} {ε:ℝ} (hp:p.Prime) (hq:q.Prime) (pq:p < q)
    (ha:0 < a) (he:0 < ε) (ep:(p:ℝ)^ε=((a:ℝ)+1)/a) (eq:(q:ℝ)^ε=((1:ℝ)+1)/1)
    (dep:∃ i j k l:ℤ, (i≠0 ∨ j≠0) ∧ (jump a)^i*(jump 1)^j=(p:ℚ)^k*(q:ℚ)^l) :
    (p=2 ∧ 1024 < a) ∨ (8191 ≤ p ∧ ((a=p ∧ ∃ t:ℕ,t.Prime ∧ a+1=2^t) ∨
      (a+1=p ∧ ∃ t:ℕ,a=2^(2^t)))) := by
  have ba:=(necessary_power_window (b:=1) hp.pos pq ha (by decide) he ep (by simpa using eq)).1
  have eq':(q:ℝ)^ε=2:=by norm_num at eq;exact eq
  obtain ⟨i,j,k,l,nz,r⟩:=dep
  rcases dependent_first_shape hp hq pq ha he ep eq nz r with p2|shape
  · subst p
    exact Or.inl ⟨rfl,lt_of_not_ge (fun sm=>ThresholdDigits.first_two hq.pos ba sm ep eq')⟩
  right
  have cap:8191 ≤ p := by
    by_contra! small
    let bad (x y:ℕ):Prop:=(x,y) ∈ [(3,2), (3,3), (3,8), (5,4), (7,7), (17,16), (31,31), (127,127), (257,256)]
    have chk : ∀ k∈List.range 14, ((2^k-1).Prime → 2^k-1 < 8191 → bad (2^k-1) (2^k-1)) ∧
      ((2^k+1).Prime → 2^k+1 < 8191 → 1 < 2^k → bad (2^k+1) (2^k)) := by
      intro k hk
      have hk2:=List.mem_range.mp hk
      have c9 : ¬Nat.Prime 9 := Nat.not_prime_of_mul_eq (a:=3) (b:=3) (by decide) (by decide) (by decide)
      have c15 : ¬Nat.Prime 15 := Nat.not_prime_of_mul_eq (a:=3) (b:=5) (by decide) (by decide) (by decide)
      have c33 : ¬Nat.Prime 33 := Nat.not_prime_of_mul_eq (a:=3) (b:=11) (by decide) (by decide) (by decide)
      have c63 : ¬Nat.Prime 63 := Nat.not_prime_of_mul_eq (a:=3) (b:=21) (by decide) (by decide) (by decide)
      have c65 : ¬Nat.Prime 65 := Nat.not_prime_of_mul_eq (a:=5) (b:=13) (by decide) (by decide) (by decide)
      have c129 : ¬Nat.Prime 129 := Nat.not_prime_of_mul_eq (a:=3) (b:=43) (by decide) (by decide) (by decide)
      have c255 : ¬Nat.Prime 255 := Nat.not_prime_of_mul_eq (a:=3) (b:=85) (by decide) (by decide) (by decide)
      have c511 : ¬Nat.Prime 511 := Nat.not_prime_of_mul_eq (a:=7) (b:=73) (by decide) (by decide) (by decide)
      have c513 : ¬Nat.Prime 513 := Nat.not_prime_of_mul_eq (a:=3) (b:=171) (by decide) (by decide) (by decide)
      have c1023 : ¬Nat.Prime 1023 := Nat.not_prime_of_mul_eq (a:=3) (b:=341) (by decide) (by decide) (by decide)
      have c1025 : ¬Nat.Prime 1025 := Nat.not_prime_of_mul_eq (a:=5) (b:=205) (by decide) (by decide) (by decide)
      have c2047 : ¬Nat.Prime 2047 := Nat.not_prime_of_mul_eq (a:=23) (b:=89) (by decide) (by decide) (by decide)
      have c2049 : ¬Nat.Prime 2049 := Nat.not_prime_of_mul_eq (a:=3) (b:=683) (by decide) (by decide) (by decide)
      have c4095 : ¬Nat.Prime 4095 := Nat.not_prime_of_mul_eq (a:=3) (b:=1365) (by decide) (by decide) (by decide)
      have c4097 : ¬Nat.Prime 4097 := Nat.not_prime_of_mul_eq (a:=17) (b:=241) (by decide) (by decide) (by decide)
      interval_cases k <;> norm_num [bad,c9,c15,c33,c63,c65,c129,c255,c511,c513,c1023,c1025,c2047,c2049,c4095,c4097,Nat.not_prime_zero,Nat.not_prime_one]
    have vals:bad p a := by
      rcases shape with ⟨ap,t,e⟩|⟨ap,t,e⟩|⟨rfl,rfl⟩
      · have sm:t < 14 := by
          apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
          change 2^t < 16384;omega
        have py:2^t-1=p:=by omega
        have f:=(chk t (List.mem_range.mpr sm)).1
        rw [py] at f
        exact ap ▸ f hp small
      · have sm:t < 14 := by
          apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
          change 2^t < 16384;omega
        have py:2^t+1=p:=by omega
        have f:=(chk t (List.mem_range.mpr sm)).2
        rw [py,←e] at f
        exact f hp small ba
      · simp [bad]
    simp only [bad,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at vals
    rcases vals with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ThresholdDigits.omit_3_2 hq.pos ep eq'
    · exact ThresholdDigits.omit_3_3 hq.pos ep eq'
    · exact ThresholdDigits.omit_3_8 hq.pos ep eq'
    · exact ThresholdDigits.omit_5_4 hq.pos ep eq'
    · exact ThresholdDigits.omit_7_7 hq.pos ep eq'
    · exact ThresholdDigits.omit_17_16 hq.pos ep eq'
    · exact ThresholdDigits.omit_31_31 hq.pos ep eq'
    · exact ThresholdDigits.omit_127_127 hq.pos ep eq'
    · exact ThresholdDigits.omit_257_256 hq.pos ep eq'
  refine ⟨cap,?_⟩
  rcases shape with ⟨ap,t,h⟩|⟨ap,t,h⟩|⟨rfl,rfl⟩
  · have t1:t≠1:=by rintro rfl;norm_num at h;omega
    have pp:2^t-1=p:=by omega
    exact Or.inl ⟨ap,t,(Nat.prime_of_pow_sub_one_prime t1 (pp ▸ hp)).2,h⟩
  · have t0:t≠0:=by rintro rfl;norm_num at h;omega
    have pp:2^t+1=p:=by omega
    obtain ⟨k,e⟩:=Nat.pow_of_pow_add_prime (by decide : 1 < 2) t0 (pp ▸ hp)
    exact Or.inr ⟨ap,k,e ▸ h⟩
  · omega
end CollisionSupport
end
section
namespace InteriorNatural
open ShortRelation
end InteriorNatural
end

section
namespace InteriorNatural
open ThresholdSupport

theorem singular {p q a b:ℕ} {i j k l:ℤ} (hp:p.Prime) (hq:q.Prime) (pq:p < q) (ha:0 < a) (hb:0 < b)
    (nz:i≠0 ∨ j≠0) (sing:i=0 ∨ j=0 ∨ i.natAbs=j.natAbs)
    (rel:(jump a)^i*(jump b)^j=(p:ℚ)^k*(q:ℚ)^l):
    (p=2 ∧ ((strip p q a=1 ∧ strip p q (a+1)=1) ∨ (strip p q b=1 ∧ strip p q (b+1)=1))) ∨
    (strip p q a=strip p q b ∧ strip p q (a+1)=strip p q (b+1)) ∨
    (strip p q a=strip p q (b+1) ∧ strip p q (a+1)=strip p q b):=by
  have pairs:=paired_powers ha hb (balance_of_relation hp hq ha hb rel)
  have onlytwo {n:ℕ} (np:0 < n) (z:strip p q n=1 ∧ strip p q (n+1)=1):p=2:=by
    by_contra ne
    have pp:=hp.two_le
    have even:2∣n*(n+1):=by
      rcases Nat.even_or_odd n with d|d
      · exact dvd_mul_of_dvd_left d.two_dvd _
      · exact dvd_mul_of_dvd_right d.add_one.two_dvd _
    have v:=InteriorRoots.ext_row hp hq np ⟨2,Nat.prime_two,Ne.symm ne,by omega,even⟩
    simp [z.1,z.2] at v
  have one {v n:ℕ} (en:n≠0) (e:v^n=1):v=1:=Nat.pow_left_injective en (e.trans (one_pow n).symm)
  rcases sing with iz|jz|same
  · subst i
    have jn:=Int.natAbs_ne_zero.mpr (nz.resolve_left (by simp))
    simp only [Int.natAbs_zero,pow_zero] at pairs
    have z:strip p q b=1 ∧ strip p q (b+1)=1:=by
      rcases pairs with ⟨u,v⟩|⟨u,v⟩
      · exact ⟨one jn v.symm,one jn u.symm⟩
      · exact ⟨one jn u.symm,one jn v.symm⟩
    exact Or.inl ⟨onlytwo hb z,Or.inr z⟩
  · subst j
    have inn:=Int.natAbs_ne_zero.mpr (nz.resolve_right (by simp))
    simp only [Int.natAbs_zero,pow_zero] at pairs
    have z:strip p q a=1 ∧ strip p q (a+1)=1:=by
      rcases pairs with ⟨u,v⟩|⟨u,v⟩ <;> exact ⟨one inn v,one inn u⟩
    exact Or.inl ⟨onlytwo ha z,Or.inl z⟩
  · have jn:j.natAbs≠0:=by intro z;have zi:=same.trans z;simp_all
    rw [same] at pairs
    rcases pairs with ⟨u,v⟩|⟨u,v⟩
    · exact Or.inr (Or.inl ⟨Nat.pow_left_injective jn v,Nat.pow_left_injective jn u⟩)
    · exact Or.inr (Or.inr ⟨Nat.pow_left_injective jn v,Nat.pow_left_injective jn u⟩)

theorem degrees {i j T:ℕ} (ip:0 < i) (jp:0 < j) (ij:i≠j) (ic:i ≤ T) (jc:j ≤ T):
    let g:=i.gcd j
    0 < j/g ∧ 0 < i/g ∧ j/g ≤ T ∧ i/g ≤ T ∧ j/g≠i/g ∧ Nat.Coprime (j/g) (i/g):=by
  intro g
  have gp:0 < g:=Nat.gcd_pos_of_pos_left _ ip
  have ii:=Nat.gcd_dvd_left i j
  have jj:=Nat.gcd_dvd_right i j
  refine ⟨Nat.div_pos (Nat.le_of_dvd jp jj) gp,Nat.div_pos (Nat.le_of_dvd ip ii) gp,
    (Nat.div_le_self ..).trans jc,(Nat.div_le_self ..).trans ic,?_,(Nat.coprime_div_gcd_div_gcd gp).symm⟩
  intro same
  apply ij
  calc
    i=i/g*g := (Nat.div_mul_cancel (show g∣i from ii)).symm
    _=j/g*g := congrArg (fun a=>a*g) same.symm
    _=j := Nat.div_mul_cancel (show g∣j from jj)
end InteriorNatural
end


section
namespace A705.FirstEnclosure
theorem no_prime {p q a:ℕ} {ε:ℝ} (hp:p.Prime) (hq:q.Prime) (ha:0 < a) (he:0 < ε)
    (ep:(p:ℝ)^ε=((a:ℝ)+1)/a) (eq:(q:ℝ)^ε=2)
    (cert:∃ L U r s c d:ℕ,0 < s ∧ 0 < d ∧ U ≤ L+2 ∧
       (∀z:ℕ,L < z → z < U → ¬z.Prime) ∧
       (a+1)^r < 2^s*a^r ∧ 2^d*a^c < (a+1)^c ∧ L^s ≤ p^r ∧ p^c ≤ U^d):False:=by
  obtain ⟨L,U,r,s,c,d,sp,dp,_,no,lr,ur,ls,us⟩:=cert
  have ap:0 < (a:ℝ):=by exact_mod_cast ha
  have left:(((a:ℝ)+1)/a)^r < (2:ℝ)^s:=by rw [div_pow,div_lt_iff₀ (pow_pos ap _)];exact_mod_cast lr
  have right:(2:ℝ)^d < (((a:ℝ)+1)/a)^c:=by rw [div_pow,lt_div_iff₀ (pow_pos ap _)];exact_mod_cast ur
  have cp:0 ≤ (p:ℝ):=by positivity
  have cq:0 ≤ (q:ℝ):=by positivity
  rw [←ep,←eq,Real.rpow_pow_comm cp,Real.rpow_pow_comm cq] at left
  rw [←ep,←eq,Real.rpow_pow_comm cp,Real.rpow_pow_comm cq] at right
  have lv:p^r < q^s:=by exact_mod_cast (Real.rpow_lt_rpow_iff (by positivity) (by positivity) he).mp left
  have uv:q^d < p^c:=by exact_mod_cast (Real.rpow_lt_rpow_iff (by positivity) (by positivity) he).mp right
  exact no q ((Nat.pow_lt_pow_iff_left sp.ne').mp (ls.trans_lt lv)) ((Nat.pow_lt_pow_iff_left dp.ne').mp (uv.trans_le us)) hq
end A705.FirstEnclosure
end

section
namespace InteriorNatural
open ShortRelation
theorem witnessed_at_two {p q a b:ℕ} (hp:p.Prime) (hq:q.Prime) (pq:p < q) (hb:0 < b) (ba:b < a)
    (ind:¬∃ i j k l:ℤ,(i≠0 ∨ j≠0) ∧ jump a^i*jump b^j=(p:ℚ)^k*(q:ℚ)^l):
    let v:=fun (r n:ℕ)=>((n+1).factorization r:ℤ)-n.factorization r
    ∃ r s:ℕ,r.Prime ∧ s.Prime ∧ r ≤ a+1 ∧ s ≤ a+1 ∧ (2 < p → r=2) ∧ r≠s ∧ r≠p ∧ r≠q ∧ s≠p ∧ s≠q ∧
      v r a*v s b≠v r b*v s a:=by
  intro v
  have ha:=hb.trans ba
  have az:0 < jump a:=by unfold jump;positivity
  have bz:0 < jump b:=by unfold jump;positivity
  have detect {z:ℚ} (zp:0 < z) (no:¬∃k l:ℤ,z=(p:ℚ)^k*(q:ℚ)^l):
      ∃r:ℕ,r.Prime ∧ r≠p ∧ r≠q ∧ padicValRat r z≠0:=by
    by_contra! empty
    exact no ⟨_,_,ShortRelation.smooth hp hq pq.ne zp empty⟩
  have no:¬∃k l:ℤ,jump a=(p:ℚ)^k*(q:ℚ)^l:=by
    rintro ⟨k,l,rel⟩
    exact ind ⟨1,0,k,l,Or.inl one_ne_zero,by simpa using rel⟩
  obtain ⟨r,hr,rp,rq,ra,pick⟩:∃r:ℕ,r.Prime ∧ r≠p ∧ r≠q ∧ padicValRat r (jump a)≠0 ∧ (2 < p → r=2):=by
    by_cases z:2 < p
    · have even:2∣a*(a+1):=by
        rcases Nat.even_or_odd a with ⟨j,e⟩|⟨j,e⟩
        · exact dvd_mul_of_dvd_left (show 2∣a by omega) _
        · exact dvd_mul_of_dvd_right (show 2∣a+1 by omega) _
      exact ⟨2,Nat.prime_two,by omega,by omega,neighbor_nonzero Nat.prime_two ha even,fun _=>rfl⟩
    · obtain ⟨r,hr,rp,rq,ra⟩:=detect az no
      exact ⟨r,hr,rp,rq,ra,fun h=>(z h).elim⟩
  let i:=padicValRat r (jump b)
  let j:=-padicValRat r (jump a)
  have no2:¬∃ k l:ℤ,jump a^i*jump b^j=(p:ℚ)^k*(q:ℚ)^l:=by
    rintro ⟨k,l,rel⟩
    exact ind ⟨i,j,k,l,Or.inr (neg_ne_zero.mpr ra),rel⟩
  obtain ⟨s,hs,sp,sq,sv⟩:=detect (mul_pos (zpow_pos az _) (zpow_pos bz _)) no2
  rw [vlinear hs az.ne' bz.ne'] at sv
  dsimp [i,j] at sv
  have det:padicValRat r (jump a)*padicValRat s (jump b)≠padicValRat r (jump b)*padicValRat s (jump a):=by
    intro e;apply sv;linear_combination -e
  have large {t n:ℕ} (ht:t.Prime) (hn:0 < n) (big:n+1 < t):padicValRat t (jump n)=0:=by
    rw [coordinate ht hn,Nat.factorization_eq_zero_of_not_dvd (Nat.not_dvd_of_pos_of_lt (by omega) big),
      Nat.factorization_eq_zero_of_not_dvd (Nat.not_dvd_of_pos_of_lt hn (by omega : n < t))]
    simp
  refine ⟨r,s,hr,hs,?_,?_,pick,?_,rp,rq,sp,sq,?_⟩
  · by_contra! big;exact ra (large hr ha big)
  · by_contra! big;simp only [large hs ha big,large hs hb (by omega : b+1 < s),mul_zero,ne_self_iff_false] at det
  · rintro rfl; exact det (mul_comm ..)
  · simpa only [v,←coordinate hr ha,←coordinate hr hb,←coordinate hs ha,←coordinate hs hb] using det
end InteriorNatural
end

section
namespace A705.StripAlignment
open ThresholdSupport InteriorRoots

theorem symmetric_ray {A B C:ℕ} (h:RayBound A B C):RayBound B A C:=by
  obtain ⟨K,L,kp,lp,kc,lc,w⟩:=h
  exact ⟨L,K,lp,kp,lc,kc,fun i hi j hj g=>(w j hj i hi (by simpa [Nat.gcd_comm] using g)).symm⟩

theorem core_bound_on_ray {p q A B K L C:ℕ} (kp:0 < K) (lp:0 < L) (kc:K ≤ C)
    (eq:K*B=L*A):strip p q A ≤ C*strip p q B:=by
  have e:=congrArg (strip p q) eq
  rw [strip_mul',strip_mul'] at e
  have lpos:=strip_pos (p:=p) (q:=q) lp
  have ksmall:strip p q K ≤ C:=(Nat.le_of_dvd kp (strip_dvd ..)).trans kc
  exact (show strip p q A ≤ strip p q L*strip p q A by simpa using Nat.mul_le_mul_right (strip p q A) lpos).trans (e.symm.le.trans (Nat.mul_le_mul_right _ ksmall))

theorem small_cross {p q A B C:ℕ} (h:RayBound A B C)
    (large:∀s ≤ 1,C^2 < strip p q (A+s)) (small:∀t ≤ 1,strip p q (B+t) ≤ C):
    ∀s ≤ 1,∀t ≤ 1,(A+s).gcd (B+t) ≤ C:=by
  obtain ⟨K,L,kp,lp,kc,_,r⟩:=h
  intro s hs t ht
  by_contra! wrong
  have bound:=(core_bound_on_ray (p:=p) (q:=q) kp lp kc (r s hs t ht wrong)).trans (Nat.mul_le_mul_left _ (small t ht))
  exact (large s hs).not_ge (by simpa [pow_two] using bound)

theorem rep_no {p q V:ℕ} (hp:p.Prime) (hq:q.Prime) (pos:0 < V):
    ∃u v:ℕ,V=p^u*(q^v*strip p q V) ∧ (¬p∣V → u=0) ∧ (¬q∣V → v=0):=by
  obtain ⟨_,_,u,v,e,nq⟩:=InteriorRoots.stripped hp hq pos
  refine ⟨u,v,e,?_,nq⟩
  intro nd
  by_contra un
  exact nd (e ▸ dvd_mul_of_dvd_left (dvd_pow_self p un) _)

theorem common_cap {r i j U V C:ℕ} (_rp:0 < r) (up:0 < U) (ui:r^i∣U) (vj:r^j∣V)
    (hi:C < r^j) (gc:U.gcd V ≤ C):r^i ≤ C:=by
  have d:r^(min i j)∣U.gcd V:=Nat.dvd_gcd ((pow_dvd_pow _ (min_le_left ..)).trans ui) ((pow_dvd_pow _ (min_le_right ..)).trans vj)
  have le:=(Nat.le_of_dvd (Nat.gcd_pos_of_pos_left V up) d).trans gc
  rcases le_total i j with h|h
  · simpa [min_eq_left h] using le
  · rw [min_eq_right h] at le;omega

theorem small_prime_parts {p q A B C:ℕ} (hp:p.Prime) (hq:q.Prime) (ap:0 < A) (size:C^2 < B)
    (small:∀t ≤ 1,strip p q (B+t) ≤ C) (cross:∀s ≤ 1,∀t ≤ 1,(A+s).gcd (B+t) ≤ C):
    ∀s ≤ 1,A+s ≤ C^2*strip p q (A+s):=by
  have bp:0 < B:=by omega
  have chooseFree {r:ℕ} (hr:r.Prime):∃t ≤ 1,¬r∣B+t:=by
    by_cases g:r∣B
    · refine ⟨1,by decide,fun z=>hr.not_dvd_one ((Nat.dvd_add_iff_right g).mpr z)⟩
    · exact ⟨0,by decide,by simpa using g⟩
  obtain ⟨t,ht,tq⟩:=chooseFree hq
  obtain ⟨w,hw,wp⟩:=chooseFree hp
  obtain ⟨u,v,te,_,nv⟩:=rep_no hp hq (show 0 < B+t by omega)
  rw [nv tq,pow_zero,one_mul] at te
  obtain ⟨i,j,we,ni,_⟩:=rep_no hp hq (show 0 < B+w by omega)
  rw [ni wp,pow_zero,one_mul] at we
  have g {X Y D:ℕ} (c:Y ≤ C) (e:B+D=X*Y):C < X:=by
    by_contra! z
    have b:=Nat.mul_le_mul z c
    rw [←e,←pow_two] at b
    omega
  have pBig:=g (small t ht) te
  have qBig:=g (small w hw) we
  intro s hs
  have pos:0 < A+s:=by omega
  obtain ⟨m,n,e,_,_⟩:=rep_no hp hq pos
  have pm:=common_cap hp.pos pos (show p^m∣A+s by rw [e];exact dvd_mul_right ..)
    (show p^u∣B+t by rw [te];exact dvd_mul_right ..) pBig (cross s hs t ht)
  have qn:=common_cap hq.pos pos (show q^n∣A+s by rw [e];exact dvd_mul_of_dvd_right (dvd_mul_right ..) _)
    (show q^j∣B+w by rw [we];exact dvd_mul_right ..) qBig (cross s hs w hw)
  calc
    A+s = (p^m*q^n)*strip p q (A+s):=e.trans (Nat.mul_assoc ..).symm
    _ ≤ C^2*strip p q (A+s):=by simpa [pow_two] using Nat.mul_le_mul_right (strip p q (A+s)) (Nat.mul_le_mul pm qn)
end A705.StripAlignment
end

section
namespace A705.WideRoots
open ThresholdSupport InteriorRoots A705.StripAlignment ShortRelation CollisionMeasure CollisionSupport Geometry

private def budget (T:ℕ):ℕ:=16*T^2

/-- Bounds for a separated pair of nonunit roots on the two neighboring levels. -/
private structure Window (M n T z w:ℕ) : Prop where
  zp:2 ≤ z
  zw:z < w
  small:w^n ≤ budget T
  gap:(z+1)^M ≤ (budget T^2+1)*z^M
  height:2^(T-1) ≤ 3*(T+2)*(budget T^2*z^M+2)

theorem row_window {p q A B T M n x y i:ℕ} (hp:p.Prime) (hq:q.Prime)
    (ap:0 < A) (bp:0 < B) (hh:T ≤ 661027) (big:110 ≤ M) (xp:2 ≤ x) (yp:2 ≤ y) (ii:i ≤ 1)
    (near:A+1 ≤ 3*(T+2)*B) (height:2^(T-1) ≤ 3*(T+2)*(A+1))
    (ray:RayBound A B (budget T))
    (hx:strip p q (A+i)=x^M) (hy:strip p q (A+(1-i))=y^M)
    (xn:x^n ≤ budget T) (yn:y^n ≤ budget T) (small:∀t ≤ 1,strip p q (B+t) ≤ budget T):
    Window M n T (min x y) (max x y) ∧
      ∀s ≤ 1,A+s ≤ budget T^2*strip p q (A+s):=by
  let C:=budget T
  have cap:C < 2^43:=(Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left hh 2)).trans_lt (by decide)
  have c2:C^2 < 2^86:=(Nat.pow_le_pow_left (show C ≤ 2^43-1 by omega) 2).trans_lt (by decide)
  have huge: C^2 < 2^M:=lt_of_lt_of_le (by first | exact c2 | omega) (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 86 ≤ M))
  have zzx:2^M ≤ x^M:=Nat.pow_le_pow_left xp _
  have zzy:2^M ≤ y^M:=Nat.pow_le_pow_left yp _
  have xc:x^M∣A+i:=hx ▸ strip_dvd .. 
  have yc:y^M∣A+(1-i):=hy ▸ strip_dvd ..
  have lg:∀s ≤ 1,C^2 < strip p q (A+s):=by
    intro s hs
    rcases (show s=i ∨ s=1-i by omega) with rfl|rfl
    · rw [hx];exact huge.trans_le zzx
    · rw [hy];exact huge.trans_le zzy
  have low:2^M ≤ A+1:=zzx.trans ((Nat.le_of_dvd (by omega) xc).trans (by omega))
  have largeB:C^2 < B:=by
    by_contra! no
    have ub:=near.trans (Nat.mul_le_mul_left _ no)
    have fact:3*(T+2) ≤ 2^21:=by omega
    have lim:3*(T+2)*C^2 ≤ 2^107:=(Nat.mul_le_mul fact c2.le).trans (by decide)
    exact (by decide : ¬2^110 ≤ 2^107) ((Nat.pow_le_pow_right (by decide) big).trans (low.trans (ub.trans lim)))
  have co:=small_prime_parts hp hq ap largeB small (small_cross ray lg small)
  have dx:x∣A+i:=(dvd_pow_self x (by omega : M≠0)).trans xc
  have dy:y∣A+(1-i):=(dvd_pow_self y (by omega : M≠0)).trans yc
  have ne:x≠y:=by
    rintro rfl
    have d:x∣1:=by interval_cases i <;> simp only [Nat.add_zero,Nat.sub_zero,Nat.sub_self] at dx dy <;> first | exact (Nat.dvd_add_iff_right dx).mpr dy | exact (Nat.dvd_add_iff_right dy).mpr dx
    exact (by omega : x≠1) (Nat.dvd_one.mp d)
  have one {X Y j k:ℕ} (j1:j ≤ 1) (k1:k ≤ 1) (XY:X ≤ Y) (dif:X≠Y) (xp':2 ≤ X)
      (Xn:X^n ≤ C) (Yn:Y^n ≤ C) (Xeq:strip p q (A+j)=X^M) (Yeq:strip p q (A+k)=Y^M):
      Window M n T X Y:=by
    have smallA:A+j ≤ C^2*X^M:=Xeq ▸ co j j1
    have largeY:Y^M ≤ A+k:=Nat.le_of_dvd (by omega) (Yeq ▸ strip_dvd ..)
    have w:Y^M ≤ C^2*X^M+1:=by omega
    have pos:0 < X^M:=Nat.pow_pos (by omega) 
    refine ⟨xp',by omega,Yn,(Nat.pow_le_pow_left (by omega : X+1 ≤ Y) M).trans ?_,height.trans (Nat.mul_le_mul_left _ (show A+1 ≤ C^2*X^M+2 by omega))⟩
    change Y^M ≤ (C^2+1)*X^M
    rw [Nat.add_mul,one_mul];omega
  refine ⟨?_,co⟩
  rcases le_total x y with h|h
  · simpa [min_eq_left h,max_eq_right h] using one ii (by omega) h ne xp xn yn hx hy
  · simpa [min_eq_right h,max_eq_left h] using one (by omega) ii h ne.symm yp yn xn hy hx
end A705.WideRoots
end

section
namespace A705.WideRoots
open ThresholdSupport InteriorRoots
theorem even_dvd {p q w r m:ℕ} (hp:p.Prime) (hq:q.Prime) (odd:2 < p) (pq:p < q)
    (wp:0 < w) (even:2∣w) (pow:strip p q w=r^m):2^m∣w:=by
  obtain ⟨_,_,j,k,form,_⟩:=InteriorRoots.stripped hp hq wp
  rw [←Nat.mul_assoc] at form
  rw [pow] at form
  have clean {v:ℕ} (pp:v.Prime) (big:2 < v) (n:ℕ):¬2∣v^n:=by
    intro h
    exact (ne_of_lt big) (((Nat.dvd_prime pp).mp (Nat.prime_two.dvd_of_dvd_pow h)).resolve_left (by decide))
  rw [form] at even ⊢
  have rr:=((Nat.prime_two.dvd_mul.mp even).resolve_left (fun h=>(Nat.prime_two.dvd_mul.mp h).elim (clean hp odd j) (clean hq (odd.trans pq) k)))
  exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (Nat.prime_two.dvd_of_dvd_pow rr) m) _

end A705.WideRoots
end

section
namespace A705.WideRoots
open ThresholdSupport InteriorRoots A705.StripAlignment ShortRelation CollisionMeasure CollisionSupport Geometry

private def ParityWitness (M T w:ℕ):Prop:=∃r D:ℕ,2 ≤ r ∧ r ≤ w ∧ ¬2∣r ∧ 0 < D ∧ D ≤ budget T^2 ∧
  (2^M∣D*r^M-1 ∨ 2^M∣D*r^M+1)

theorem parity_of_row {p q A M x y i T:ℕ} (hp:p.Prime) (hq:q.Prime) (odd:2 < p) (pq:p < q)
    (ap:0 < A) (mp:0 < M) (xp:2 ≤ x) (yp:2 ≤ y) (ii:i ≤ 1)
    (hx:strip p q (A+i)=x^M) (hy:strip p q (A+(1-i))=y^M)
    (cost:∀s ≤ 1,A+s ≤ budget T^2*strip p q (A+s)):ParityWitness M T (max x y):=by
  have pick {j k X Y:ℕ} (jj:j ≤ 1) (kk:k ≤ 1) (ne:j≠k) (even:2∣A+j) (odd':¬2∣A+k)
      (Xeq:strip p q (A+j)=X^M) (Yeq:strip p q (A+k)=Y^M)
      (yg:2 ≤ Y) (cap:Y ≤ max x y):ParityWitness M T (max x y):=by
    have em:=even_dvd hp hq odd pq (show 0 < A+j by omega) even Xeq
    have dv:Y^M∣A+k:=Yeq ▸ strip_dvd ..
    obtain ⟨D,val⟩:=dv
    have pos:0 < Y^M:=Nat.pow_pos (by omega)
    have dc:=cost k kk
    rw [Yeq] at dc
    have Dp:0 < D:=by
      by_contra! n
      have z:D=0:=by omega
      rw [z,mul_zero] at val
      omega
    have oy:¬2∣Y:=fun hit=>odd' ((hit.trans (dvd_pow_self Y mp.ne')).trans ⟨D,val⟩)
    have u:Y^M*D ≤ Y^M*budget T^2:=by simpa only [←val,Nat.mul_comm (Y^M) (budget T^2)] using dc
    refine ⟨Y,D,yg,cap,oy,Dp,Nat.le_of_mul_le_mul_left u pos,?_⟩
    rw [Nat.mul_comm D,←val]
    rcases lt_or_gt_of_ne ne with h|h
    · left;convert em using 1 <;> omega
    · right;convert em using 1 <;> omega
  by_cases e:2∣A+i
  · exact pick ii (by omega) (by omega) e (by omega) hx hy yp (le_max_right ..)
  · exact pick (by omega) ii (by omega) (by omega) e hy hx xp (le_max_left ..)

theorem oriented {p q A B a b T M n x y i:ℕ} (hp:p.Prime) (hq:q.Prime) (odd:2 < p) (pq:p < q)
    (hb:0 < b) (ba:b < a) (orient:(A=a ∧ B=b) ∨ (A=b ∧ B=a)) (tt:T=Nat.log 2 (a+1)+1)
    (hh:T ≤ 661027) (big:110 ≤ M) (xp:2 ≤ x) (yp:2 ≤ y) (ii:i ≤ 1)
    (ab:a+1 ≤ 3*b*(T+2)) (ray:RayBound A B (budget T))
    (hx:strip p q (A+i)=x^M) (hy:strip p q (A+(1-i))=y^M)
    (xn:x^n ≤ budget T) (yn:y^n ≤ budget T) (small:∀t ≤ 1,strip p q (B+t) ≤ budget T):
    Window M n T (min x y) (max x y) ∧ ParityWitness M T (max x y):=by
  have al:A ≤ a:=by rcases orient with g|g <;> omega
  have bl:b ≤ B:=by rcases orient with g|g <;> omega
  have ba':b ≤ A:=by rcases orient with g|g <;> omega
  have top:a+1 ≤ 3*(T+2)*b:=by simpa [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using ab
  have lo:2^(T-1) ≤ a+1:=by simpa [tt] using Nat.pow_log_le_self 2 (by omega : a+1≠0)
  obtain ⟨bounds,cost⟩:=row_window hp hq (show 0 < A by omega) (show 0 < B by omega) hh big xp yp ii
    ((Nat.succ_le_succ al).trans (top.trans (Nat.mul_le_mul_left _ bl)))
    (lo.trans (top.trans (Nat.mul_le_mul_left _ (by omega : b ≤ A+1)))) ray hx hy xn yn small
  exact ⟨bounds,parity_of_row hp hq odd pq (by omega) (by omega) xp yp ii hx hy cost⟩
end A705.WideRoots
end

section
namespace A705.WideRoots
theorem bernoulli_block {z:ℕ} (zp:0 < z):
    (2:ℝ) ≤ (((z:ℝ)+1)/z)^z:=by
  have pos:0 < (z:ℝ):=by exact_mod_cast zp
  have h:=one_add_mul_le_pow (a:=(z:ℝ)⁻¹) (by linarith [inv_pos.mpr pos] : -(2:ℝ) ≤ (z:ℝ)⁻¹) z
  have a:1+(z:ℝ)⁻¹=((z:ℝ)+1)/z:=by field_simp
  rwa [a,mul_inv_cancel₀ pos.ne',one_add_one_eq_two] at h

theorem step_bounds {M n T z w B n0 W H:ℕ} (d:Window M n T z w) (bound:T ≤ B) (level:n0 ≤ n)
    (root:budget B < (W+1)^n0) (width:(budget B)^2+1 < 2^H):
    w ≤ W ∧ M < z*H:=by
  have cost:budget T ≤ budget B:=Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left bound 2)
  have zp:0 < z:=by have:=d.zp;omega
  have wp:0 < w:=zp.trans d.zw
  have upper:w ≤ W:=by
    by_contra! no
    exact root.not_ge (((Nat.pow_le_pow_left no n0).trans (Nat.pow_le_pow_right wp level)).trans (d.small.trans cost))
  refine ⟨upper,?_⟩
  by_contra! hg
  let L:=((z:ℝ)+1)/z
  have zr:0 < (z:ℝ):=by exact_mod_cast zp
  have lo:(1:ℝ) ≤ L:=(le_div_iff₀ zr).mpr (by linarith)
  have lower:(2:ℝ)^H ≤ L^M:=calc
    _ ≤ (L^z)^H:=pow_le_pow_left₀ (by norm_num) (bernoulli_block zp) _
    _ = L^(z*H):=(pow_mul ..).symm
    _ ≤ L^M:=pow_le_pow_right₀ lo hg
  have u:L^M ≤ ((budget T:ℕ):ℝ)^2+1:=by
    dsimp only [L]
    rw [div_pow,div_le_iff₀ (pow_pos zr _)]
    exact_mod_cast d.gap
  have fin:2^H ≤ (budget T)^2+1:=by exact_mod_cast lower.trans u
  exact width.not_ge (fin.trans (Nat.succ_le_succ (Nat.pow_le_pow_left cost 2)))

theorem next_bound {M n T z w B W H D E:ℕ} (d:Window M n T z w) (b:T ≤ B)
    (wcap:w ≤ W) (mcap:M < z*H) (rad:W-1 ≤ 2^D)
    (f:3*(B+2)*((budget B)^2+2) < 2^E):
    T ≤ E+D*((W-1)*H-1):=by
  have zw:=d.zw
  have zz:z ≤ W-1:=by omega
  have cost:budget T ≤ budget B:=Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left b 2)
  have c2:=Nat.pow_le_pow_left cost 2
  have fact:=d.height
  have zp:=Nat.pow_pos (show 0 < z by have:=d.zp;omega) (n:=M)
  have prod:budget T^2*z^M+2 ≤ (budget B^2+2)*z^M:=by
    rw [Nat.add_mul];nlinarith only [Nat.mul_le_mul_right (z^M) c2,zp]
  have f1:=Nat.mul_le_mul_left (3*(T+2)) prod
  have f2:=Nat.mul_le_mul_right ((budget B^2+2)*z^M) (Nat.mul_le_mul_left 3 (Nat.add_le_add_right b 2))
  have f3:=Nat.mul_lt_mul_of_pos_right f zp
  have less:2^(T-1) < 2^E*z^M:=by
    apply (fact.trans (f1.trans f2)).trans_lt
    simpa [Nat.mul_assoc] using f3
  have limM:=Nat.mul_le_mul_right H zz
  have mm:M ≤ (W-1)*H-1:=by omega
  have powcap:z^M ≤ 2^(D*((W-1)*H-1)):=calc
    _ ≤ (2^D)^M:=Nat.pow_le_pow_left (zz.trans rad) _
    _ = 2^(D*M):=(pow_mul ..).symm
    _ ≤ _:=Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ mm)
  have hi:=less.trans_le (Nat.mul_le_mul_left _ powcap)
  rw [←pow_add] at hi
  have lt:=(Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hi
  omega
end A705.WideRoots
end

section
namespace A705.WideRoots
theorem range6 {M n T z w:ℕ} (d:Window M n T z w) (init:T ≤ 661027) (level:6 ≤ n):T ≤ 14281 ∧ w ≤ 38 ∧ M ≤ 2367:=by
  have s0:=step_bounds (W:=138) (H:=86) d init level (by decide +kernel) (by decide +kernel)
  have t0:T ≤ 94355:=next_bound (D:=8) (E:=107) d init s0.1 s0.2 (by decide +kernel) (by decide +kernel)
  have s1:=step_bounds (W:=72) (H:=75) d t0 level (by decide +kernel) (by decide +kernel)
  have t1:T ≤ 37361:=next_bound (D:=7) (E:=93) d t0 s1.1 s1.2 (by decide +kernel) (by decide +kernel)
  have s2:=step_bounds (W:=53) (H:=69) d t1 level (by decide +kernel) (by decide +kernel)
  have t2:T ≤ 21608:=next_bound (D:=6) (E:=86) d t1 s2.1 s2.2 (by decide +kernel) (by decide +kernel)
  have s3:=step_bounds (W:=44) (H:=66) d t2 level (by decide +kernel) (by decide +kernel)
  have t3:T ≤ 17104:=next_bound (D:=6) (E:=82) d t2 s3.1 s3.2 (by decide +kernel) (by decide +kernel)
  have s4:=step_bounds (W:=40) (H:=65) d t3 level (by decide +kernel) (by decide +kernel)
  have t4:T ≤ 15284:=next_bound (D:=6) (E:=80) d t3 s4.1 s4.2 (by decide +kernel) (by decide +kernel)
  have s5:=step_bounds (W:=39) (H:=64) d t4 level (by decide +kernel) (by decide +kernel)
  have t5:T ≤ 14666:=next_bound (D:=6) (E:=80) d t4 s5.1 s5.2 (by decide +kernel) (by decide +kernel)
  have s6:=step_bounds (W:=38) (H:=64) d t5 level (by decide +kernel) (by decide +kernel)
  have t6:T ≤ 14281:=next_bound (D:=6) (E:=79) d t5 s6.1 s6.2 (by decide +kernel) (by decide +kernel)
  have s7:=step_bounds (W:=38) (H:=64) d t6 level (by decide +kernel) (by decide +kernel)
  have zw:=d.zw
  have wc:=s7.1
  have mc:=s7.2
  omega
end A705.WideRoots
end

section
namespace A705.WideRoots

/-- Scan the inverse powers of an odd root modulo a fixed power of two. -/
private def scan (P bound inv:ℕ):ℕ→ℕ→Bool
  | 0,_=>true
  | n+1,v=>decide (bound < v ∧ v < P-bound) && scan P bound inv n ((v*inv)%P)

theorem scan_at {P bound inv n v r:ℕ} (ok:scan P bound inv n v=true)
    (m:ℕ) (start:ℕ) (ms:start ≤ m) (end':m < start+n)
    (step:r*inv ≡ 1 [MOD P]) (initial:v*r^start ≡ 1 [MOD P]) (vp:v < P):
    ∃u:ℕ,bound < u ∧ u < P-bound ∧ u*r^m ≡ 1 [MOD P]:=by
  induction n generalizing v start with
  | zero=>omega
  | succ n ih=>
    obtain ⟨val,next⟩:=Bool.and_eq_true_iff.mp ok
    obtain ⟨bl,bu⟩:=of_decide_eq_true val
    by_cases same:m=start
    · exact ⟨v,bl,bu,same ▸ initial⟩
    have e:(v*inv)%P*r^(start+1) ≡ 1 [MOD P]:=calc
      _ ≡ v*inv*r^(start+1) [MOD P]:=(Nat.mod_modEq ..).mul_right _
      _ = (v*r^start)*(r*inv):=by rw [pow_succ];ring
      _ ≡ 1*1 [MOD P]:=initial.mul step
      _ = 1:=by decide
    exact ih next (start+1) (by omega) (by omega) e (Nat.mod_lt _ (by omega))

theorem impossible_residue {P M D r u bound:ℕ} (pp:1 < P) (yp:0 < r) (dp:0 < D)
    (dc:D ≤ bound) (lo:bound < u) (hi:u < P-bound) (inv:u*r^M ≡ 1 [MOD P])
    (dvd:P∣2^M) (res:2^M∣D*r^M-1 ∨ 2^M∣D*r^M+1):False:=by
  have powpos:=Nat.pow_pos yp (n:=M)
  have ut:u < P:=by omega
  have dt:D < P:=by omega
  rcases res with neg|pos
  · have f:D*r^M ≡ 1 [MOD P]:=((Nat.modEq_iff_dvd' (Nat.mul_pos dp powpos)).mpr (dvd.trans neg)).symm
    have same:D ≡ u [MOD P]:=calc
      D = D*1:=by simp
      _ ≡ D*(u*r^M) [MOD P]:=inv.symm.mul_left _
      _ = u*(D*r^M):=by ring
      _ ≡ u*1 [MOD P]:=f.mul_left _
      _ = u:=by simp
    exact (by omega : D≠u) (same.eq_of_lt_of_lt dt ut)
  · have f:D*r^M+1 ≡ 0 [MOD P]:=Nat.modEq_zero_iff_dvd.mpr (dvd.trans pos)
    have same:D+u ≡ 0 [MOD P]:=calc
      D+u = D*1+u:=by simp
      _ ≡ D*(u*r^M)+u [MOD P]:=(inv.symm.mul_left _).add_right _
      _ = u*(D*r^M+1):=by ring
      _ ≡ u*0 [MOD P]:=f.mul_left _
      _ = 0:=by simp
    have bad:=same.eq_of_lt_of_lt (by omega) (by omega)
    omega

private def rowCheck (P bound start count r inv v:ℕ):Bool:=
  decide (1 < P ∧ (r*inv)%P=1 ∧ (v*(r^start))%P=1 ∧ v < P) && scan P bound inv count v

theorem row_excludes {P bound start count r inv v M D:ℕ} (good:rowCheck P bound start count r inv v=true)
    (minM:start ≤ M) (maxM:M < start+count) (rp:0 < r) (dp:0 < D) (dc:D ≤ bound) (dvd:P∣2^M)
    (res:2^M∣D*r^M-1 ∨ 2^M∣D*r^M+1):False:=by
  obtain ⟨cert,go⟩:=Bool.and_eq_true_iff.mp good
  obtain ⟨pp,a,b,vc⟩:=of_decide_eq_true cert
  have mod1:1%P=1:=Nat.mod_eq_of_lt pp
  obtain ⟨u,lo,hi,eq⟩:=scan_at go M start minM maxM (by exact a.trans mod1.symm) (by exact b.trans mod1.symm) vc
  exact impossible_residue pp rp dp dc lo hi eq dvd res
end A705.WideRoots
end

section
namespace A705.WideRoots
set_option maxRecDepth 15000 in
theorem six_3: rowCheck (2^110) 10648156902690693376 110 2258 3 865382809755804604755082721536683 14580727841658876764326826919753=true:=by decide +kernel
set_option maxRecDepth 15000 in
theorem six_5: rowCheck (2^110) 10648156902690693376 110 2258 5 259614842926741381426524816461005 191651102717685874833514869906393=true:=by decide +kernel
set_option maxRecDepth 15000 in
theorem six_7: rowCheck (2^110) 10648156902690693376 110 2258 7 927195867595504933666160058789303 358491351713856135545639623973297=true:=by decide +kernel
set_option maxRecDepth 15000 in
theorem six_9: rowCheck (2^110) 10648156902690693376 110 2258 9 288460936585268201585027573845561 60346785938244687989742568116945=true:=by decide +kernel
set_option maxRecDepth 15000 in
theorem six_11: rowCheck (2^110) 10648156902690693376 110 2258 11 1180067467848824461029658256640931 465081267208227642480665046826809=true:=by decide +kernel
set_option maxRecDepth 15000 in
theorem six_13: rowCheck (2^110) 10648156902690693376 110 2258 13 299555587992393901645990172839621 926399856028182837265945370180841=true:=by decide +kernel
set_option maxRecDepth 15000 in
theorem six_15: rowCheck (2^110) 10648156902690693376 110 2258 15 951921090731385065230590993690351 1203121038244724259014387694624737=true:=by decide +kernel
set_option maxRecDepth 15000 in
theorem six_17: rowCheck (2^110) 10648156902690693376 110 2258 17 992644987661069987807300768821489 820005454391711439269845208060449=true:=by decide +kernel
set_option maxRecDepth 15000 in
theorem six_19: rowCheck (2^110) 10648156902690693376 110 2258 19 956475737098520878939828271172123 80400600221796786063456876200873=true:=by decide +kernel
set_option maxRecDepth 15000 in
theorem six_21: rowCheck (2^110) 10648156902690693376 110 2258 21 309065289198501644555386686263101 1193237419223602417749091260410489=true:=by decide +kernel
set_option maxRecDepth 15000 in
theorem six_23: rowCheck (2^110) 10648156902690693376 110 2258 23 1241636205301806606822509991770023 1290853152482244813668071859802769=true:=by decide +kernel
set_option maxRecDepth 15000 in
theorem six_25: rowCheck (2^110) 10648156902690693376 110 2258 25 51922968585348276285304963292201 998669097946989898827099451817457=true:=by decide +kernel
set_option maxRecDepth 15000 in
theorem six_27: rowCheck (2^110) 10648156902690693376 110 2258 27 961536455284227338616758579485203 240483622020734088781102293734553=true:=by decide +kernel
set_option maxRecDepth 15000 in
theorem six_29: rowCheck (2^110) 10648156902690693376 110 2258 29 1119029495373885264769503519228469 796248055730645263906152052417673=true:=by decide +kernel
set_option maxRecDepth 15000 in
theorem six_31: rowCheck (2^110) 10648156902690693376 110 2258 31 1256200852871329264967055563520991 255021966094005576744593556730305=true:=by decide +kernel
set_option maxRecDepth 15000 in
theorem six_33: rowCheck (2^110) 10648156902690693376 110 2258 33 1258738632372079425098302140416993 213039070800551650378690189547073=true:=by decide +kernel
set_option maxRecDepth 15000 in
theorem six_35: rowCheck (2^110) 10648156902690693376 110 2258 35 964283702299325131012806461140875 529758428330003793121619998044681=true:=by decide +kernel
set_option maxRecDepth 15000 in
theorem six_37: rowCheck (2^110) 10648156902690693376 110 2258 37 315747781937928707140368020020141 945361566304414003403685731445529=true:=by decide +kernel
theorem exclude_six {M n T z w:ℕ} (win:Window M n T z w) (par:ParityWitness M T w) (hh:T ≤ 661027) (mn:6 ≤ n) (big:110 ≤ M):False:=by
  obtain ⟨tc,wc,mc⟩:=range6 win hh mn
  obtain ⟨r,D,rp,rc,odd,dp,dc,res⟩:=par
  have cost:D ≤ 10648156902690693376:=dc.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left tc 2)) 2)
  have up:r ≤ 38:=rc.trans wc
  have limit:M < 110+2258:=by omega
  have dvd:2^110∣2^M:=pow_dvd_pow 2 big
  by_cases h3:r=3
  · subst r;exact row_excludes six_3 big limit (by decide) dp cost dvd res
  by_cases h5:r=5
  · subst r;exact row_excludes six_5 big limit (by decide) dp cost dvd res
  by_cases h7:r=7
  · subst r;exact row_excludes six_7 big limit (by decide) dp cost dvd res
  by_cases h9:r=9
  · subst r;exact row_excludes six_9 big limit (by decide) dp cost dvd res
  by_cases h11:r=11
  · subst r;exact row_excludes six_11 big limit (by decide) dp cost dvd res
  by_cases h13:r=13
  · subst r;exact row_excludes six_13 big limit (by decide) dp cost dvd res
  by_cases h15:r=15
  · subst r;exact row_excludes six_15 big limit (by decide) dp cost dvd res
  by_cases h17:r=17
  · subst r;exact row_excludes six_17 big limit (by decide) dp cost dvd res
  by_cases h19:r=19
  · subst r;exact row_excludes six_19 big limit (by decide) dp cost dvd res
  by_cases h21:r=21
  · subst r;exact row_excludes six_21 big limit (by decide) dp cost dvd res
  by_cases h23:r=23
  · subst r;exact row_excludes six_23 big limit (by decide) dp cost dvd res
  by_cases h25:r=25
  · subst r;exact row_excludes six_25 big limit (by decide) dp cost dvd res
  by_cases h27:r=27
  · subst r;exact row_excludes six_27 big limit (by decide) dp cost dvd res
  by_cases h29:r=29
  · subst r;exact row_excludes six_29 big limit (by decide) dp cost dvd res
  by_cases h31:r=31
  · subst r;exact row_excludes six_31 big limit (by decide) dp cost dvd res
  by_cases h33:r=33
  · subst r;exact row_excludes six_33 big limit (by decide) dp cost dvd res
  by_cases h35:r=35
  · subst r;exact row_excludes six_35 big limit (by decide) dp cost dvd res
  by_cases h37:r=37
  · subst r;exact row_excludes six_37 big limit (by decide) dp cost dvd res
  omega
end A705.WideRoots
end

section
namespace A705.WideRoots
open ShortRelation ThresholdSupport InteriorRoots CollisionSupport CollisionMeasure Geometry
theorem joint_window {p q a b:ℕ} {ε:ℝ} {i j k l:ℤ}
    (hp:p.Prime) (hq:q.Prime) (odd:2 < p) (pq:p < q) (ha:0 < a) (bb:2 ≤ b) (he:0 < ε)
    (ep:(p:ℝ)^ε=((a:ℝ)+1)/a) (eq:(q:ℝ)^ε=((b:ℝ)+1)/b)
    (nz:i≠0 ∨ j≠0) (rel:(ShortRelation.jump a)^i*(ShortRelation.jump b)^j=(p:ℚ)^k*(q:ℚ)^l)
    (ip:i≠0) (qa:q ≤ a+1) (b3:3 ≤ b) (a0:strip p q a≠1) (a1:strip p q (a+1)≠1):
    let g:=i.natAbs.gcd j.natAbs
    let m:=j.natAbs/g
    let n:=i.natAbs/g
    let T:=Nat.log 2 (a+1)+1
    110 ≤ max m n → T ≤ 661027 ∧ ∃z w, Window (max m n) (min m n) T z w ∧ ParityWitness (max m n) T w:=by
  intro g m n T big
  have dep:=show ∃I J K L:ℤ,(I≠0 ∨ J≠0) ∧ (ShortRelation.jump a)^I*(ShortRelation.jump b)^J=(p:ℚ)^K*(q:ℚ)^L from ⟨i,j,k,l,nz,rel⟩
  obtain ⟨ba,_,up⟩:=necessary_power_window hp.pos pq ha (by omega : 0 < b) he ep eq
  have high:=refined_height hp hq pq ha (by omega) qa he ep eq dep
  have hh:T ≤ 661027:=Nat.succ_le_succ high
  have ab:=(level_sizes hp (show 3 ≤ b by omega) ba qa up).2
  have cap:budget T < 2^43:=(Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left hh 2)).trans_lt (by decide)
  have ray:RayBound a b (budget T):=bounded_rays hp hq pq ha (by omega) he qa ep eq dep
  obtain ⟨t,tt,x,y,xp,yp,xa,xb,ya,yb,xe,ye,small⟩:=two_roots hp hq ha (by omega) ba ip ray rel
  change strip p q a=x^m at xa
  change strip p q (b+t)=x^n at xb
  change strip p q (a+1)=y^m at ya
  change strip p q (b+(1-t))=y^n at yb
  have xx:2 ≤ x:=by by_contra! h;rw [show x=1 by omega,one_pow] at xa;exact a0 xa
  have yy:2 ≤ y:=by by_contra! h;rw [show y=1 by omega,one_pow] at ya;exact a1 ya
  change (min x y)^(min m n) ≤ budget T at small
  have lt:2^(min m n) < 2^43:=(Nat.pow_le_pow_left (le_min xx yy) _).trans_lt (small.trans_lt cap)
  have deg:=(Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp lt
  change x^(min (min m n) (max m n-min m n)) ≤ budget T at xe
  change y^(min (min m n) (max m n-min m n)) ≤ budget T at ye
  have same:min (min m n) (max m n-min m n)=min m n:=by omega
  rw [same] at xe ye
  refine ⟨hh,min x y,max x y,?_⟩
  rcases le_total n m with h|h
  · simp only [max_eq_left h,min_eq_right h] at big xe ye ⊢
    apply oriented (A:=a) (B:=b) (i:=0) hp hq odd pq (by omega) ba (Or.inl ⟨rfl,rfl⟩) rfl hh big xx yy (by decide) ab ray (by simpa using xa) (by simpa using ya) xe ye
    intro u hu
    rcases (show u=t ∨ u=1-t by omega) with rfl|e
    · simpa only [xb] using xe
    · rw [e,yb]; exact ye
  · simp only [max_eq_right h,min_eq_left h] at big xe ye ⊢
    apply oriented (A:=b) (B:=a) (i:=t) hp hq odd pq (by omega) ba (Or.inr ⟨rfl,rfl⟩) rfl hh big xx yy tt ab (StripAlignment.symmetric_ray ray) xb yb xe ye
    intro u hu
    rcases (show u=0 ∨ u=1 by omega) with rfl|rfl
    · simpa only [Nat.add_zero,xa] using xe
    · simpa only [ya] using ye
end A705.WideRoots
end

section
namespace A705.IntegerRay
/-- On an integral alignment of level endpoints, the ratio of the two integer bases,
raised to the lower level, is strictly less than the larger prime. -/
theorem ratio {p q a b k s t:ℕ} (pp:0 < p) (pq:p < q) (kp:0 < k) (hs:s ≤ 1) (ht:t ≤ 1)
    (al:a+s=k*(b+t)) (lo:q^b < p^a) (hi:p^(2*a+1) < q^(2*b+1)):
    (max (p^k) q)^b < q*(min (p^k) q)^b:=by
  have aq:a ≤ k*(b+1):=by have:=Nat.mul_le_mul_left k (Nat.add_le_add_left ht b);omega
  have ka:k*b ≤ a+1:=by rw [Nat.mul_add] at al;omega
  rcases le_total (p^k) q with e|e
  · rw [max_eq_right e,min_eq_left e]
    have h:=lo.trans_le (Nat.pow_le_pow_right pp aq)
    rw [pow_mul,pow_succ] at h
    exact h.trans_le (by simpa [Nat.mul_comm] using Nat.mul_le_mul_right ((p^k)^b) e)
  · rw [max_eq_left e,min_eq_right e]
    have c:2*(k*b) ≤ 2*a+2:=by omega
    have v:=Nat.pow_le_pow_right pp c
    have v':p^(2*a+2) < q^(2*b+2):=by
      rw [show 2*a+2=2*a+1+1 by omega,show 2*b+2=2*b+1+1 by omega,pow_succ,pow_succ]
      exact Nat.mul_lt_mul_of_lt_of_le hi pq.le (pp.trans pq)
    have w:((p^k)^b)^2 < (q*q^b)^2:=calc
      _ = p^(2*(k*b)):=by rw [←pow_mul,←pow_mul];congr 1 <;> ring
      _ < q^(2*b+2):=v.trans_lt v'
      _ = (q*q^b)^2:=by rw [←pow_succ',←pow_mul];congr 1 <;> ring
    exact (Nat.pow_lt_pow_iff_left (by decide : 2≠0)).mp w

theorem scaled_gap {U V q b H:ℕ} (vp:0 < V) (uv:V ≤ U) (vq:V ≤ q) (hp:0 < H)
    (ceil:q ≤ 2^H) (rat:U^b < q*V^b):b/H*(U-V) < q:=by
  by_contra! large
  let f:=b/H
  let d:=U-V
  have vu:V+d=U:=by dsimp [d];omega
  have vpos:0 < (V:ℝ):=by exact_mod_cast vp
  have dpos:0 ≤ (d:ℝ):=by positivity
  have one:1 ≤ (U:ℝ)/V:=by rw [le_div_iff₀ vpos];exact_mod_cast (by simpa using uv : 1*V ≤ U)
  have mult: (V:ℝ) ≤ f*d:=by exact_mod_cast vq.trans large
  have h:=one_add_mul_le_pow (a:=(d:ℝ)/V) (by linarith [div_nonneg dpos vpos.le] : -(2:ℝ) ≤ (d:ℝ)/V) f
  have ridge:1+(d:ℝ)/V=(U:ℝ)/V:=by rw [←Nat.cast_inj (R:=ℝ)] at vu;push_cast at vu;field_simp;linarith
  have half:(2:ℝ) ≤ ((U:ℝ)/V)^f:=by rw [ridge] at h;apply le_trans _ h;field_simp;linarith
  have prod:f*H ≤ b:=Nat.div_mul_le_self b H
  have k:(2:ℝ)^H ≤ ((U:ℝ)/V)^b:=calc
    _ ≤ (((U:ℝ)/V)^f)^H:=pow_le_pow_left₀ (by norm_num) half _
    _ = ((U:ℝ)/V)^(f*H):=(pow_mul ..).symm
    _ ≤ _:=pow_le_pow_right₀ one prod
  have up:((U:ℝ)/V)^b < q:=by rw [div_pow,div_lt_iff₀ (pow_pos vpos _)];exact_mod_cast rat
  have z:(q:ℝ) ≤ (2:ℝ)^H:=by exact_mod_cast ceil
  exact (z.trans k).not_gt up

theorem gap {p q a b k s t:ℕ} (pp:0 < p) (pq:p < q) (kp:0 < k) (hs:s ≤ 1) (ht:t ≤ 1)
    (al:a+s=k*(b+t)) (lo:q^b < p^a) (hi:p^(2*a+1) < q^(2*b+1)):
    b/(Nat.log 2 q+1)*(max (p^k) q-min (p^k) q) < q:=by
  apply scaled_gap (lt_min (Nat.pow_pos pp) (pp.trans pq)) (min_le_max) (min_le_right ..) (Nat.succ_pos _)
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) q).le (ratio pp pq kp hs ht al lo hi)
end A705.IntegerRay
end

section
namespace A705.IntegerRay

private theorem log_short {q:ℕ} (g:3 ≤ q):Nat.log 2 q+1 < q:=by
  have z:q < 2^(q-1):=by
    induction q,g using Nat.le_induction with
    | base=>decide
    | succ n hn ih=>
      rw [show n+1-1=(n-1)+1 by omega,pow_succ];omega
  have f:=(Nat.log_lt_iff_lt_pow (by decide : 1 < 2) (by omega : q≠0)).mpr z
  omega

theorem b_bound {p q a b k s t:ℕ} (hp:p.Prime) (hq:q.Prime) (pq:p < q) (kp:0 < k) (hs:s ≤ 1) (ht:t ≤ 1)
    (al:a+s=k*(b+t)) (lo:q^b < p^a) (hi:p^(2*a+1) < q^(2*b+1)):
    b < q*(Nat.log 2 q+1) ∧ q^2>b+1:=by
  let H:=Nat.log 2 q+1
  have gp:=gap hp.pos pq kp hs ht al lo hi
  change b/H*(max (p^k) q-min (p^k) q) < q at gp
  have ne:p^k≠q:=by
    intro h
    have dv:q∣p^k:=h ▸ dvd_rfl
    exact (Nat.not_dvd_of_pos_of_lt hp.pos pq) (hq.dvd_of_dvd_pow dv)
  have gd:1 ≤ max (p^k) q-min (p^k) q:=by omega
  have c:=Nat.mul_le_mul_left (b/H) gd
  have small:b/H < q:=by simpa only [Nat.mul_one] using c.trans_lt gp
  have cap:b < q*H:=(Nat.div_lt_iff_lt_mul (Nat.succ_pos _)).mp small
  have hh:H < q:=log_short (by have:=hp.two_le;omega)
  have mul:=Nat.mul_lt_mul_of_pos_left hh hq.pos
  exact ⟨cap,by rw [pow_two];omega⟩

theorem close {p q a b k s t:ℕ} (pp:0 < p) (pq:p < q) (kp:0 < k) (hs:s ≤ 1) (ht:t ≤ 1)
    (al:a+s=k*(b+t)) (lo:q^b < p^a) (hi:p^(2*a+1) < q^(2*b+1))
    (hit:b+t=q) (large:2*(Nat.log 2 q+1) ≤ q):
    max (p^k) q-min (p^k) q < 2*(Nat.log 2 q+1):=by
  let H:=Nat.log 2 q+1
  have gp:=gap pp pq kp hs ht al lo hi
  change b/H*(max (p^k) q-min (p^k) q) < q at gp
  change 2*H ≤ q at large
  have div:=Nat.mod_add_div b H
  have rem:=Nat.mod_lt b (show 0 < H from Nat.succ_pos _)
  have cap:q ≤ 2*(b/H*H):=by rw [Nat.mul_comm (b/H)] ;omega
  by_contra! wrong
  change 2*H ≤ max (p^k) q-min (p^k) q at wrong
  have g:=Nat.mul_le_mul_left (b/H) wrong
  rw [←Nat.mul_assoc,Nat.mul_comm (b/H) 2,Nat.mul_assoc] at g
  omega

end A705.IntegerRay
end

section
namespace A705.IntegerRay
private theorem multiple_gap {p u v:ℕ} (pp:0 < p) (du:p∣u) (dv:p∣v) (cl:max u v-min u v < p):u=v:=by
  have d:p∣max u v-min u v:=by
    rcases le_total u v with l|l
    · simpa only [max_eq_right l,min_eq_left l] using Nat.dvd_sub dv du
    · simpa only [max_eq_left l,min_eq_right l] using Nat.dvd_sub du dv
  by_contra! ne
  exact cl.not_ge (Nat.le_of_dvd (show 0 < max u v-min u v by omega) d)

theorem limits {p q a b k s t T:ℕ} (hp:p.Prime) (hq:q.Prime) (pq:p < q) (kp:0 < k)
    (hs:s ≤ 1) (ht:t ≤ 1) (al:a+s=k*(b+t)) (lo:q^b < p^a) (hi:p^(2*a+1) < q^(2*b+1))
    (qa:q ≤ a+1) (H:Nat.log 2 q+1 ≤ T) (near:a+1 ≤ 3*(T+2)*b)
    (bg:2*T ≤ b) (tg:3 ≤ T) (large:16*T^2 < p):
    k ≤ 3*(T+2) ∧ max (p^k) q-min (p^k) q < 2*(3*(T+2))*T ∧ a+1 < q^2:=by
  let L:=3*(T+2)
  let h:=Nat.log 2 q+1
  change a+1 ≤ L*b at near
  have rhs:2*L*T+2 < p:=by dsimp only [L];nlinarith only [large,Nat.zero_le ((T-2)^2),Nat.mul_le_mul_right T tg,tg]
  have kbound:k ≤ L:=by
    have z:=Nat.mul_le_mul_left k (by omega : b ≤ b+t)
    exact Nat.le_of_mul_le_mul_right (z.trans (al ▸ (show a+s ≤ L*b by exact (Nat.add_le_add_left hs a).trans near))) (by omega : 0 < b)
  have low:=gap hp.pos pq kp hs ht al lo hi
  change b/h*(max (p^k) q-min (p^k) q) < q at low
  have shift:=Nat.mod_add_div b h
  have rm:=Nat.mod_lt b (show 0 < h from Nat.succ_pos _)
  have hb:h ≤ T:=H
  have bx:b ≤ 2*(b/h)*T:=by
    have tmp:=Nat.mul_le_mul_left (b/h) hb
    rw [Nat.mul_comm h] at shift
    nlinarith only [shift,rm,bg,hb,tmp]
  have qbound:q ≤ b/h*(2*L*T):=by
    have z:=Nat.mul_le_mul_left L bx
    exact (qa.trans near).trans (by simpa [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using z)
  have d:max (p^k) q-min (p^k) q < 2*L*T:=by
    by_contra! no
    exact low.not_ge (qbound.trans (Nat.mul_le_mul_left _ no))
  have bsmall:=(b_bound hp hq pq kp hs ht al lo hi).1
  have lh:L*h < q:=(Nat.mul_le_mul_left L hb).trans_lt (by nlinarith only [rhs,pq] : L*T < q)
  change b < q*h at bsmall
  have aA:=near.trans_lt (Nat.mul_lt_mul_of_pos_left bsmall (show 0 < L by dsimp [L];omega))
  exact ⟨kbound,d,by rw [pow_two];exact aA.trans_le (by simpa [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using Nat.mul_le_mul_left q lh.le)⟩

theorem no_adjacent_multiple {p q P V D:ℕ} (hp:p.Prime) (hq:q.Prime) (odd:2 < p) (pq:p < q)
    (dp:p∣P) (op:¬2∣P) (d:p∣V) (near:V+1=q ∨ q+1=V)
    (cl:max P q-min P q < D) (bound:D+2 < p):False:=by
  have same:=multiple_gap hp.pos dp d (show max P V-min P V < p by omega)
  have oq:¬2∣q:=fun hit=>(by have:=((Nat.dvd_prime hq).mp hit).resolve_left (by decide);omega)
  omega

theorem lower_prime {p q a b k s t T:ℕ} (hp:p.Prime) (hq:q.Prime) (odd:2 < p) (pq:p < q)
    (kp:0 < k) (hs:s ≤ 1) (ht:t ≤ 1) (al:a+s=k*(b+t)) (lo:q^b < p^a) (hi:p^(2*a+1) < q^(2*b+1))
    (qt:b+t=q) (H:Nat.log 2 q+1 ≤ T) (kb:k ≤ 3*(T+2)) (bg:2*T ≤ b) (tg:3 ≤ T) (large:16*T^2 < p)
    (dv:p∣a+(1-s)):False:=by
  have cls:=close hp.pos pq kp hs ht al lo hi qt (by omega)
  have bd:2*k*T+2 < p:=by
    have z:=Nat.mul_le_mul_right T kb
    nlinarith only [large,z,Nat.mul_le_mul_right T tg,tg]
  let P:=p^k
  have pd:p∣P:=dvd_pow_self p kp.ne'
  have near:k*q+1=a+(1-s) ∨ a+(1-s)+1=k*q:=by rw [←qt,←al];omega
  have dist:max (k*P) (a+(1-s))-min (k*P) (a+(1-s)) < p:=by
    have df:max P q-min P q < 2*T:=by change max (p^k) q-min (p^k) q < 2*T;omega
    have bound:=Nat.mul_lt_mul_of_pos_left df kp
    rcases le_total P q with pq'|qp'
    · rw [max_eq_right pq',min_eq_left pq',Nat.mul_sub] at bound
      have ord:=Nat.mul_le_mul_left k pq'
      have diff:=Nat.sub_add_cancel ord
      rw [show k*(2*T)=2*k*T by ring] at bound;omega
    · rw [max_eq_left qp',min_eq_right qp',Nat.mul_sub] at bound
      have ord:=Nat.mul_le_mul_left k qp';have diff:=Nat.sub_add_cancel ord
      rw [show k*(2*T)=2*k*T by ring] at bound;omega
  have eq:=multiple_gap hp.pos (dvd_mul_of_dvd_right pd _) dv dist
  have kd:k∣1:=by
    have dvd1:k∣a+(1-s):=eq ▸ dvd_mul_right ..
    rcases near with l|r
    · exact (Nat.dvd_add_iff_right (dvd_mul_right k q)).mpr (l ▸ dvd1)
    · exact (Nat.dvd_add_iff_right dvd1).mpr (r ▸ dvd_mul_right k q)
  have one:=Nat.dvd_one.mp kd
  subst k; simp only [one_mul] at eq near
  have op:¬2∣p:=fun hit=>(by have:=((Nat.dvd_prime hp).mp hit).resolve_left (by decide);omega)
  have oq:¬2∣q:=fun hit=>(by have:=((Nat.dvd_prime hq).mp hit).resolve_left (by decide);omega)
  simp only [P,pow_one] at eq
  omega
end A705.IntegerRay
end

section
namespace A705.PureRows
open InteriorRoots A705.StripAlignment ThresholdSupport

private theorem cop_row (n s:ℕ) (ss:s ≤ 1):(n+s).Coprime (n+(1-s)):=by
  interval_cases s <;> simp

theorem low_split {p q n t C:ℕ} (hp:p.Prime) (hq:q.Prime) (odd:2 < p) (pq:p < q) (big:C < n) (two:2 ≤ n)
    (ht:t ≤ 1) (unit:strip p q (n+t)=1) (small:strip p q (n+(1-t)) ≤ C):
    ∃r s j l X:ℕ,((r=p ∧ s=q) ∨ (r=q ∧ s=p)) ∧
      0 < j ∧ 0 < l ∧ n+t=r^j ∧ n+(1-t)=s^l*X ∧ 2∣X ∧ 0 < X ∧ X ≤ C:=by
  obtain ⟨u,v,one,_,_⟩:=rep_no hp hq (show 0 < n+t by omega)
  obtain ⟨i,j,other,ni,nj⟩:=rep_no hp hq (show 0 < n+(1-t) by omega)
  let X:=strip p q (n+(1-t))
  change n+(1-t)=p^i*(q^j*X) at other
  rw [unit,mul_one] at one
  have sc:X ≤ C:=small
  have cop:=cop_row n t ht
  have dp {r:ℕ} (hr:r.Prime) (dvd:r∣n+t):¬r∣n+(1-t):=fun d=>hr.not_dvd_one (cop ▸ Nat.dvd_gcd dvd d)
  have pos:0 < X:=strip_pos (by omega)
  have pp:¬2∣p:=fun z=>(by have:=((Nat.dvd_prime hp).mp z).resolve_left (by decide);omega)
  have qq:¬2∣q:=fun z=>(by have:=((Nat.dvd_prime hq).mp z).resolve_left (by decide);omega)
  have oe:¬2∣n+t:=by rw [one];exact fun z=>(Nat.prime_two.dvd_mul.mp z).elim (fun k=>pp (Nat.prime_two.dvd_of_dvd_pow k)) (fun k=>qq (Nat.prime_two.dvd_of_dvd_pow k))
  have e:2∣n+(1-t):=by omega
  rw [other] at e
  have Xeven:2∣X:=((Nat.prime_two.dvd_mul.mp ((Nat.prime_two.dvd_mul.mp e).resolve_left (fun d=>pp (Nat.prime_two.dvd_of_dvd_pow d))))).resolve_left (fun d=>qq (Nat.prime_two.dvd_of_dvd_pow d))
  by_cases uu:u=0
  · rw [uu,pow_zero,one_mul] at one
    have vg:0 < v:=by by_contra! z;rw [show v=0 by omega,pow_zero] at one;omega
    have jq:j=0:=nj (dp hq (one ▸ dvd_pow_self q vg.ne'))
    rw [jq,pow_zero,one_mul] at other
    have ip:0 < i:=by by_contra! z;rw [show i=0 by omega,pow_zero,one_mul] at other;omega
    exact ⟨q,p,v,i,X,Or.inr ⟨rfl,rfl⟩,vg,ip,one,other,Xeven,pos,sc⟩
  · have iv:i=0:=ni (dp hp (one ▸ dvd_mul_of_dvd_left (dvd_pow_self p uu) _))
    rw [iv,pow_zero,one_mul] at other
    have jp:0 < j:=by by_contra! z;rw [show j=0 by omega,pow_zero,one_mul] at other;omega
    have zero:v=0:=by
      by_contra nz
      have d:q∣n+t:=one ▸ dvd_mul_of_dvd_right (dvd_pow_self q nz) _
      exact jp.ne' (nj (dp hq d))
    rw [zero,pow_zero,mul_one] at one
    exact ⟨p,q,u,j,X,Or.inl ⟨rfl,rfl⟩,Nat.pos_of_ne_zero uu,jp,one,other,Xeven,pos,sc⟩

theorem same_power {r j l C V A K L:ℕ} (hr:r.Prime) (kp:0 < K) (lp:0 < L) (rc:C < r)
    (kcap:K ≤ C) (lcap:L ≤ C) (vp:0 < V) (vc:V ≤ C)
    (eq:K*(r^j*V)=L*r^l):r^j=r^l:=by
  have clean {N:ℕ} (np:0 < N) (nc:N ≤ C):N.factorization r=0:=Nat.factorization_eq_zero_of_not_dvd (Nat.not_dvd_of_pos_of_lt np (nc.trans_lt rc))
  have z:=congrArg (fun N:ℕ=>N.factorization r) eq
  change (K*(r^j*V)).factorization r=(L*r^l).factorization r at z
  simp only [Nat.factorization_mul kp.ne' (Nat.mul_pos (Nat.pow_pos hr.pos) vp).ne',
    Nat.factorization_mul (Nat.pow_pos hr.pos).ne' vp.ne',Nat.factorization_mul lp.ne' (Nat.pow_pos hr.pos).ne',
    Finsupp.add_apply,Nat.factorization_pow,Finsupp.smul_apply,hr.factorization,
    Finsupp.single_eq_same,smul_eq_mul,mul_one,clean kp kcap,clean lp lcap,clean vp vc,zero_add,add_zero] at z
  rw [z]

/-- With both base primes larger than the budget, the smooth endpoint of the other
row equals the base-prime power on the unique aligned endpoint of the split row. -/
theorem high_smooth {p q A B u v C r s j l X:ℕ} (hp:p.Prime) (hq:q.Prime) (pq:p < q) (pc:C < p) (size:2 ≤ A)
    (bu:0 < B) (uu:u ≤ 1) (vv:v ≤ 1) (unit:strip p q (A+u)=1) (ray:RayBound A B C)
    (bases:(r=p ∧ s=q) ∨ (r=q ∧ s=p)) (jp:0 < j) (lp:0 < l)
    (smooth:B+v=r^j) (even:B+(1-v)=s^l*X) (xp:0 < X) (xc:X ≤ C):
    A+u=r^j ∨ A+u=s^l:=by
  obtain ⟨K,L,Kp,Lp,kc,lc,align⟩:=ray
  obtain ⟨ii,jj,F,_,_⟩:=rep_no hp hq (show 0 < A+u by omega)
  rw [unit,mul_one] at F
  have generic {r s i n:ℕ} (hr:r.Prime) (hs:s.Prime) (rc:C < r) (sc:C < s)
      (eq:A+u=r^i*s^n) (U V:ℕ) (S:B+v=r^U) (E:B+(1-v)=s^V*X) (up:0 < U) (vp:0 < V):
      A+u=r^U ∨ A+u=s^V:=by
    have align' {t z:ℕ} (ts:t ≤ 1) (big:C < z) (za:z∣A+u) (zb:z∣B+t):K*(B+t)=L*(A+u):=
      align u uu t ts (big.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (by omega)) (Nat.dvd_gcd za zb)))
    by_cases iz:i=0
    · rw [iz,pow_zero,one_mul] at eq
      have nz:n≠0:=by rintro rfl;rw [pow_zero] at eq;omega
      have get:=align' (t:=1-v) (by omega) sc (eq ▸ dvd_pow_self s nz) (E ▸ dvd_mul_of_dvd_left (dvd_pow_self s vp.ne') _)
      rw [E,eq] at get
      exact Or.inr (eq.trans (same_power (A:=A) hs Kp Lp sc kc lc xp xc get).symm)
    have z1:=align' vv rc (eq ▸ dvd_mul_of_dvd_left (dvd_pow_self r iz) _) (S ▸ dvd_pow_self r up.ne')
    have nz:n=0:=by
      by_contra non
      have z2:=align' (t:=1-v) (by omega) sc (eq ▸ dvd_mul_of_dvd_right (dvd_pow_self s non) _) (E ▸ dvd_mul_of_dvd_left (dvd_pow_self s vp.ne') _)
      have rows:=Nat.eq_of_mul_eq_mul_left Kp (z1.trans z2.symm)
      omega
    rw [nz,pow_zero,mul_one] at eq
    rw [S,eq] at z1
    have cpos:1 ≤ C:=Kp.trans_le kc
    exact Or.inl (eq.trans (same_power (A:=A) (V:=1) hr Kp Lp rc kc lc (by decide) cpos (by simpa using z1)).symm)
  rcases bases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact generic hp hq pc (pc.trans pq) F j l smooth even jp lp
  · exact generic hq hp (pc.trans pq) pc (F.trans (Nat.mul_comm ..)) j l smooth even jp lp
end A705.PureRows
end

section
namespace A705.PureRows
open A705.IntegerRay
/-- The prime hit on the split row cannot be equal to the smooth endpoint
on the other row, even when the two levels differ by just one. -/
theorem equal_end {p q a b s t j l X r v F T:ℕ} (hp:p.Prime) (hq:q.Prime) (odd:2 < p) (pq:p < q)
    (ba:b < a) (hs:s ≤ 1) (ht:t ≤ 1) (same:a+s=b+t) (bs:b+t=r^j)
    (nearF:F+1=b+t ∨ b+t+1=F) (form:F=v^l*X) (lp:0 < l) (jp:0 < j) (xe:2∣X) (xp:0 < X)
    (bases:(r=p ∧ v=q) ∨ (r=q ∧ v=p)) (lo:q^b < p^a) (hi:p^(2*a+1) < q^(2*b+1))
    (qa:q ≤ a+1) (H:Nat.log 2 q+1 ≤ T) (near:a+1 ≤ 3*(T+2)*b) (bg:2*T ≤ b) (tg:3 ≤ T)
    (large:16*T^2 < p):False:=by
  have al:a+s=1*(b+t):=by simpa using same
  obtain ⟨_,dist,qcap⟩:=limits hp hq pq (by decide : 0 < 1) hs ht al lo hi qa H near bg tg large
  rw [pow_one] at dist
  have da:a=b+1:=by omega
  have ea:b+t=a:=by omega
  have big:2*(3*(T+2))*T+2 < p:=by nlinarith only [large,Nat.mul_le_mul_right T tg,tg]
  rcases bases with ⟨hr,hv⟩|⟨hr,hv⟩ <;> subst r <;> subst v
  · have qp:q < 2*p:=by omega
    have bq:=(b_bound hp hq pq (by decide : 0 < 1) hs ht al lo hi).1
    have pc:p*p>b+1:=by
      have z:=Nat.mul_le_mul_right T qp.le
      have y:=Nat.mul_le_mul_left q H
      have T2:2*T+2 < p:=by nlinarith only [large,Nat.mul_le_mul_right T tg,tg]
      have x:=Nat.mul_le_mul_left p T2.le
      nlinarith only [bq,y,z,x,hp.two_le]
    have u:j=1:=by
      by_contra! no
      have z:=Nat.pow_le_pow_right hp.pos (by omega : 2 ≤ j)
      rw [pow_two] at z;omega
    rw [u,pow_one] at bs
    have X2:2 ≤ X:=by omega
    have ge:=Nat.mul_le_mul (Nat.le_self_pow lp.ne' q) X2
    omega
  · have u:j=1:=by
      by_contra! no
      have z:=Nat.pow_le_pow_right hq.pos (by omega : 2 ≤ j);omega
    rw [u,pow_one] at bs
    have op:¬2∣p:=fun z=>(by have:=((Nat.dvd_prime hp).mp z).resolve_left (by decide);omega)
    exact no_adjacent_multiple hp hq odd pq dvd_rfl op (form ▸ dvd_mul_of_dvd_left (dvd_pow_self p lp.ne') _) (by omega) dist big

theorem crossed_end {p q a b s t j l X r v T:ℕ} (hp:p.Prime) (hq:q.Prime) (odd:2 < p) (pq:p < q)
    (hs:s ≤ 1) (ht:t ≤ 1) (bs:b+t=r^j) (al:a+s=X*(b+t)) (other:a+(1-s)=v^l) (jp:0 < j) (lp:0 < l)
    (xp:0 < X) (bases:(r=p ∧ v=q) ∨ (r=q ∧ v=p)) (lo:q^b < p^a) (hi:p^(2*a+1) < q^(2*b+1))
    (qa:q ≤ a+1) (H:Nat.log 2 q+1 ≤ T) (near:a+1 ≤ 3*(T+2)*b) (bg:2*T ≤ b) (tg:3 ≤ T)
    (large:16*T^2 < p):False:=by
  obtain ⟨kb,dist,qcap⟩:=limits hp hq pq xp hs ht al lo hi qa H near bg tg large
  have big:2*(3*(T+2))*T+2 < p:=by nlinarith only [large,Nat.mul_le_mul_right T tg,tg]
  rcases bases with ⟨hr,hv⟩|⟨hr,hv⟩ <;> subst r <;> subst v
  · have u:l=1:=by
      by_contra! no
      have z:=Nat.pow_le_pow_right hq.pos (by omega : 2 ≤ l);omega
    rw [u,pow_one] at other
    have pd:p∣a+s:=al ▸ dvd_mul_of_dvd_right (bs ▸ dvd_pow_self p jp.ne') _
    have op:¬2∣p^X:=fun d=>(by have:=((Nat.dvd_prime hp).mp (Nat.prime_two.dvd_of_dvd_pow d)).resolve_left (by decide);omega)
    exact no_adjacent_multiple hp hq odd pq (dvd_pow_self p xp.ne') op pd (by omega) dist big
  · have cap:=(b_bound hp hq pq xp hs ht al lo hi).2
    have u:j=1:=by
      by_contra! no
      have z:=Nat.pow_le_pow_right hq.pos (by omega : 2 ≤ j);omega
    rw [u,pow_one] at bs
    exact lower_prime hp hq odd pq xp hs ht al lo hi bs H kb bg tg large (other ▸ dvd_pow_self p lp.ne')

theorem smooth_exit {p q A B a b u v C T:ℕ} (hp:p.Prime) (hq:q.Prime) (odd:2 < p) (pq:p < q)
    (ba:b < a) (bp:2 ≤ b) (orient:(A=a ∧ B=b) ∨ (A=b ∧ B=a)) (uu:u ≤ 1) (vv:v ≤ 1)
    (ua:ThresholdSupport.strip p q (A+u)=1) (ub:ThresholdSupport.strip p q (B+v)=1)
    (small:ThresholdSupport.strip p q (B+(1-v)) ≤ C) (big:C < b) (pc:C < p) (ray:InteriorRoots.RayBound A B C)
    (lo:q^b < p^a) (hi:p^(2*a+1) < q^(2*b+1)) (qa:q ≤ a+1) (H:Nat.log 2 q+1 ≤ T) (near:a+1 ≤ 3*(T+2)*b) (bg:2*T ≤ b) (tg:3 ≤ T)
    (large:16*T^2 < p):False:=by
  have ble:b ≤ B:=by rcases orient with f|f <;> omega
  have ale:b ≤ A:=by rcases orient with f|f <;> omega
  obtain ⟨r,s,j,l,X,bases,jp,lp,S,E,xe,xp,xc⟩:=low_split hp hq odd pq (big.trans_le ble) (bp.trans ble) vv ub small
  rcases high_smooth hp hq pq pc (bp.trans ale) (by omega) uu vv ua ray bases jp lp S E xp xc with sm|ev
  · have same:A+u=B+v:=sm.trans S.symm
    have adj:B+(1-v)+1=B+v ∨ B+v+1=B+(1-v):=by omega
    rcases orient with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact equal_end hp hq odd pq ba uu vv same S adj E lp jp xe xp bases lo hi qa H near bg tg large
    · exact equal_end hp hq odd pq ba vv uu same.symm sm (by omega) E lp jp xe xp bases lo hi qa H near bg tg large
  · have eq:B+(1-v)=X*(A+u):=by rw [E,ev,Nat.mul_comm]
    have Xg:1 < X:=by omega
    have inc:A+u < B+(1-v):=eq ▸ lt_mul_of_one_lt_left (by omega) Xg
    rcases orient with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · omega
    · have flip:(s=p ∧ r=q) ∨ (s=q ∧ r=p):=by rcases bases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp
      exact crossed_end hp hq odd pq (s:=1-v) (by omega) uu ev eq (by simpa only [show 1-(1-v)=v by omega] using S) lp jp xp flip lo hi qa H near bg tg large
end A705.PureRows
end

section
namespace A705.CyclotomicGap
open ThresholdSupport InteriorRoots

private theorem power_jump {u v d:ℕ} (uv:u < v) (vg:2 ≤ v) (dg:2 ≤ d):u^d+1 < v^d:=by
  have t:0 < d-1:=by omega
  have c:=Nat.le_self_pow t.ne' v
  have m:=Nat.mul_le_mul_right u (Nat.pow_le_pow_left uv.le (d-1))
  have n:=Nat.mul_le_mul_left (v^(d-1)) (Nat.succ_le_of_lt uv)
  rw [Nat.mul_succ] at n
  rw [show d=d-1+1 by omega,pow_succ,pow_succ]
  omega

theorem near_imperfect {x d M U:ℕ} (xp:2 ≤ x) (dg:2 ≤ d) (div:d∣M) (near:U+1=x^d ∨ x^d+1=U):
    ¬∃z:ℕ,U=z^M:=by
  rintro ⟨z,rfl⟩
  obtain ⟨s,rfl⟩:=div
  rw [Nat.mul_comm d s,pow_mul] at near
  rcases lt_trichotomy (z^s) x with h|e|h
  · have cap:=power_jump h xp dg;omega
  · rw [e] at near;omega
  · have cap:=power_jump h (by omega) dg;omega

end A705.CyclotomicGap
end

section
namespace A705.WideRoots
open ShortRelation ThresholdSupport InteriorRoots CollisionSupport CollisionMeasure Geometry A705.StripAlignment

private theorem low_incidence {p q B C:ℕ} (hp:p.Prime) (hq:q.Prime) (large:C < B) (small:∀t ≤ 1,strip p q (B+t) ≤ C):
    (∃t ≤ 1,p∣B+t) ∧ (∃t ≤ 1,q∣B+t):=by
  have hit {t:ℕ} (tt:t ≤ 1):p∣B+t ∨ q∣B+t:=by
    by_contra! none
    have h:=small t tt
    rw [strip_of_free none.1 none.2] at h
    omega
  have cop {r:ℕ} (hr:r.Prime) (h:r∣B):¬r∣B+1:=fun d=>hr.not_dvd_one ((Nat.dvd_add_iff_right h).mpr d)
  have one:=hit (t:=0) (by decide)
  simp only [Nat.add_zero] at one
  rcases one with h|h
  · exact ⟨⟨0,by decide,by simpa using h⟩,⟨1,by decide,(hit (t:=1) (by decide)).resolve_left (cop hp h)⟩⟩
  · exact ⟨⟨1,by decide,(hit (t:=1) (by decide)).resolve_right (cop hq h)⟩,⟨0,by decide,by simpa using h⟩⟩

private theorem no_large_row {p q A B C M x y i:ℕ} (hp:p.Prime) (hq:q.Prime) (pq:p < q) (pc:C < p)
    (ap:0 < A) (big:C < B) (ii:i ≤ 1) (mg:2 ≤ M) (cx:C^2 < 2^M) (xx:2 ≤ x) (yy:2 ≤ y)
    (sx:strip p q (A+i)=x^M) (sy:strip p q (A+(1-i))=y^M)
    (ray:RayBound A B C) (small:∀t ≤ 1,strip p q (B+t) ≤ C):False:=by
  have wide:∀s ≤ 1,C^2 < strip p q (A+s):=by
    intro s ss
    rcases (show s=i ∨ s=1-i by omega) with rfl|rfl
    · rw [sx];exact cx.trans_le (Nat.pow_le_pow_left xx _)
    · rw [sy];exact cx.trans_le (Nat.pow_le_pow_left yy _)
  have cross:=small_cross ray wide small
  obtain ⟨⟨u,uu,up⟩,⟨v,vv,vq⟩⟩:=low_incidence hp hq big small
  have free {s:ℕ} (ss:s ≤ 1):strip p q (A+s)=A+s:=by
    have no {r t:ℕ} (rc:C < r) (tt:t ≤ 1) (div:r∣B+t):¬r∣A+s:=fun d=>rc.not_ge ((Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (by omega)) (Nat.dvd_gcd d div)).trans (cross s ss t tt))
    exact strip_of_free (no pc uu up) (no (pc.trans pq) vv vq)
  rw [free ii] at sx
  rw [free (by omega)] at sy
  exact CyclotomicGap.near_imperfect xx mg dvd_rfl (show A+(1-i)+1=x^M ∨ x^M+1=A+(1-i) by omega) ⟨y,sy⟩

private theorem shape_exit {p q A B a b M n x y i j T:ℕ} (hp:p.Prime) (hq:q.Prime) (odd:2 < p) (pq:p < q)
    (ba:b < a) (bp:2 ≤ b) (orient:(A=a ∧ B=b) ∨ (A=b ∧ B=a)) (ii:i ≤ 1) (jj:j ≤ 1)
    (xp:0 < x) (yp:0 < y) (some:2 ≤ x ∨ 2 ≤ y) (mg:110 ≤ M)
    (sx:strip p q (A+i)=x^M) (sy:strip p q (A+(1-i))=y^M)
    (tx:strip p q (B+j)=x^n) (ty:strip p q (B+(1-j))=y^n)
    (smallx:x^n ≤ budget T) (smally:y^n ≤ budget T) (ray:RayBound A B (budget T))
    (lo:q^b < p^a) (hi:p^(2*a+1) < q^(2*b+1)) (qa:q ≤ a+1) (H:Nat.log 2 q+1 ≤ T) (near:a+1 ≤ 3*(T+2)*b)
    (tg:3 ≤ T) (hh:T ≤ 661027) (large:budget T < p):False:=by
  have bounds:b ≤ A ∧ A ≤ a ∧ b ≤ B:=by rcases orient with h|h <;> omega
  have lower:2^M ≤ a+1:=by
    have atEnd {s z:ℕ} (ss:s ≤ 1) (zg:2 ≤ z) (eq:strip p q (A+s)=z^M):2^M ≤ a+1:=
      (Nat.pow_le_pow_left zg M).trans ((Nat.le_of_dvd (by omega : 0 < A+s) (eq ▸ strip_dvd ..)).trans (by omega))
    exact some.elim (fun z=>atEnd ii z sx) (fun z=>atEnd (by omega) z sy)
  have cost:budget T < 2^43:=(Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left hh 2)).trans_lt (by decide)
  have c2:(budget T)^2 < 2^86:=(Nat.pow_le_pow_left (show budget T ≤ 2^43-1 by omega) 2).trans_lt (by decide)
  have huge:2^110 ≤ 2^M:=Nat.pow_le_pow_right (by decide) mg
  have bg:2^86 < b:=by
    by_contra! no
    have bound:3*(T+2)*b ≤ 2^107:=(Nat.mul_le_mul (show 3*(T+2) ≤ 2^21 by omega) no).trans (by decide)
    exact (by decide : ¬2^110 ≤ 2^107) (huge.trans (lower.trans (near.trans bound)))
  have cb:budget T < b:=by omega
  have bt:2*T ≤ b:=by omega
  by_cases x1:x=1
  · subst x;simp only [one_pow] at sx tx
    exact PureRows.smooth_exit hp hq odd pq ba bp orient ii jj sx tx (ty ▸ smally) cb large ray lo hi qa H near bt tg large
  by_cases y1:y=1
  · subst y;simp only [one_pow] at sy ty
    apply PureRows.smooth_exit hp hq odd pq ba bp orient (by omega) (by omega) sy ty _ cb large ray lo hi qa H near bt tg large
    rw [show 1-(1-j)=j by omega,tx];exact smallx
  apply no_large_row hp hq pq large (by omega) (cb.trans_le bounds.2.2) ii (by omega) (by omega) (by omega) (by omega) sx sy ray
  intro t tt
  rcases (show t=j ∨ t=1-j by omega) with rfl|rfl
  · exact tx ▸ smallx
  · exact ty ▸ smally

/-- At a dependent interior collision a primitive degree of at least 110
forces the smaller prime below the explicit quadratic logarithmic budget. -/
theorem separated_base_bound {p q a b:ℕ} {ε:ℝ} {i j k l:ℤ}
    (hp:p.Prime) (hq:q.Prime) (pq:p < q) (ha:0 < a) (bb:2 ≤ b) (he:0 < ε)
    (ep:(p:ℝ)^ε=((a:ℝ)+1)/a) (eq:(q:ℝ)^ε=((b:ℝ)+1)/b)
    (ip:i≠0) (qa:q ≤ a+1) (b3:3 ≤ b) (nz:i≠0 ∨ j≠0) (rel:(ShortRelation.jump a)^i*(ShortRelation.jump b)^j=(p:ℚ)^k*(q:ℚ)^l):
    let g:=i.natAbs.gcd j.natAbs
    let m:=j.natAbs/g
    let n:=i.natAbs/g
    110 ≤ max m n → (2*min m n ≤ max m n ∨ (strip p q a≠1 ∧ strip p q (a+1)≠1)) → p ≤ budget (Nat.log 2 (a+1)+1):=by
  intro g m n big sep
  let T:=Nat.log 2 (a+1)+1
  have dep:=show ∃I J K L:ℤ,(I≠0 ∨ J≠0) ∧ (ShortRelation.jump a)^I*(ShortRelation.jump b)^J=(p:ℚ)^K*(q:ℚ)^L from ⟨i,j,k,l,nz,rel⟩
  obtain ⟨ba,lo,up⟩:=necessary_power_window hp.pos pq ha (by omega : 0 < b) he ep eq
  have high:=refined_height hp hq pq ha (by omega) qa he ep eq dep
  have hh:T ≤ 661027:=Nat.succ_le_succ high
  have ab₀:=(level_sizes hp (show 3 ≤ b by omega) ba qa up).2
  change a+1 ≤ 3*b*(T+2) at ab₀
  have ab:a+1 ≤ 3*(T+2)*b:=by simpa [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using ab₀
  have ray:RayBound a b (budget T):=bounded_rays hp hq pq ha (by omega) he qa ep eq dep
  have tg:3 ≤ T:=Nat.succ_le_succ ((Nat.le_log_iff_pow_le (by decide) (by omega : a+1≠0)).mpr (by omega))
  by_contra! large
  have odd:2 < p:=by
    have w:=Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left tg 2)
    change 16*T^2 < p at large
    omega
  have H:Nat.log 2 q+1 ≤ T:=Nat.succ_le_succ (Nat.log_mono_right qa)
  obtain ⟨t,tt,x,y,xp,yp,xa,xb,ya,yb,xe,ye,small⟩:=two_roots hp hq ha (by omega) ba ip ray rel
  change strip p q a=x^m at xa
  change strip p q (b+t)=x^n at xb
  change strip p q (a+1)=y^m at ya
  change strip p q (b+(1-t))=y^n at yb
  have odd_end {z:ℕ} (zp:0 < z) (su:strip p q z=1):¬2∣z:=by
    obtain ⟨u,v,form,_,_⟩:=rep_no hp hq zp
    rw [su,mul_one] at form
    have nd {r d:ℕ} (hr:r.Prime) (big:2 < r):¬2∣r^d:=fun h=>(by have:=((Nat.dvd_prime hr).mp (Nat.prime_two.dvd_of_dvd_pow h)).resolve_left (by decide);omega)
    exact fun h=>(Nat.prime_two.dvd_mul.mp (form ▸ h)).elim (nd hp odd) (nd hq (odd.trans pq))
  have some:2 ≤ x ∨ 2 ≤ y:=by
    by_contra! no
    rw [show x=1 by omega,one_pow] at xa
    rw [show y=1 by omega,one_pow] at ya
    have z:=odd_end ha xa
    have w:=odd_end (Nat.succ_pos _) ya
    omega
  have sep':2*min m n ≤ max m n:=by
    rcases sep with f|⟨x1,y1⟩
    · exact f
    have xx:2 ≤ x:=by by_contra! no;rw [show x=1 by omega,one_pow] at xa;exact x1 xa
    have yy:2 ≤ y:=by by_contra! no;rw [show y=1 by omega,one_pow] at ya;exact y1 ya
    change (min x y)^(min m n) ≤ budget T at small
    have cap:budget T < 2^43:=(Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left hh 2)).trans_lt (by decide)
    have low:2^(min m n) < 2^43:=(Nat.pow_le_pow_left (le_min xx yy) _).trans_lt (small.trans_lt cap)
    have deg:=(Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp low
    omega
  change x^(min (min m n) (max m n-min m n)) ≤ budget T at xe
  change y^(min (min m n) (max m n-min m n)) ≤ budget T at ye
  have same:min (min m n) (max m n-min m n)=min m n:=by omega
  rw [same] at xe ye
  rcases le_total n m with h|h
  · simp only [max_eq_left h,min_eq_right h] at big xe ye
    exact shape_exit (i:=0) hp hq odd pq ba bb (Or.inl ⟨rfl,rfl⟩) (by decide) tt xp yp some big (by simpa using xa) (by simpa using ya) xb yb xe ye ray lo up qa H ab tg hh large
  · simp only [max_eq_right h,min_eq_left h] at big xe ye
    exact shape_exit (j:=0) hp hq odd pq ba bb (Or.inr ⟨rfl,rfl⟩) tt (by decide) xp yp some big xb yb (by simpa using xa) (by simpa using ya) xe ye (symmetric_ray ray) lo up qa H ab tg hh large
end A705.WideRoots
end

section
namespace ThresholdGap

/-- The prime-power window gives two-sided bounds on the gap between bases. -/
theorem base_gap {p q b d : ℕ} (hp : 1 < p) (pq : p < q)
    (lo : q^b < p^(b+d)) (up : p^(2*(b+d)+1) < q^(2*b+1)) :
    (b:ℝ)*((q:ℝ)-p) < q*d*Real.log p ∧
    2*p*(d:ℝ)*Real.log p < (2*(b:ℝ)+1)*((q:ℝ)-p) := by
  have pp : 0 < (p:ℝ) := by positivity
  have qp : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q by omega)
  have logLo := Real.log_lt_log (show 0 < (q:ℝ)^b by positivity)
    (show (q:ℝ)^b < (p:ℝ)^(b+d) by exact_mod_cast lo)
  have logUp := Real.log_lt_log (show 0 < (p:ℝ)^(2*(b+d)+1) by positivity)
    (show (p:ℝ)^(2*(b+d)+1) < (q:ℝ)^(2*b+1) by exact_mod_cast up)
  simp only [Real.log_pow,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] at logLo logUp
  have low := Real.log_le_sub_one_of_pos (div_pos pp qp)
  have high := Real.log_le_sub_one_of_pos (div_pos qp pp)
  rw [Real.log_div pp.ne' qp.ne'] at low
  rw [Real.log_div qp.ne' pp.ne'] at high
  have first := mul_le_mul_of_nonneg_right low qp.le
  have second := mul_le_mul_of_nonneg_right high pp.le
  simp only [sub_mul,div_mul_cancel₀ _ qp.ne',one_mul] at first
  simp only [sub_mul,div_mul_cancel₀ _ pp.ne',one_mul] at second
  constructor
  · nlinarith only [mul_le_mul_of_nonneg_left first (show 0 ≤ (b:ℝ) by positivity),
      mul_lt_mul_of_pos_right logLo qp]
  · nlinarith only [mul_le_mul_of_nonneg_left second (show 0 ≤ 2*(b:ℝ)+1 by positivity),
      mul_lt_mul_of_pos_right logUp pp]

end ThresholdGap
end

section
namespace CollisionSupport
open ThresholdSupport
private theorem odd_pure {t m E r u:ℕ} (ht:2 < t) (mp:0 < m) (odd:Odd m) (rr:r.Prime)
    (near:E+1=t^m ∨ E=t^m+1) (pure:E=r^u) : m ≤ 4 := by
  apply smooth_exponent (by omega) mp near
  intro z zz zd
  have zr:z=r:=(Nat.prime_dvd_prime_iff_eq zz rr).mp (zz.dvd_of_dvd_pow (pure ▸ zd))
  subst z
  have sq:t^2-1=(t-1)*(t+1):=by
    have h:=Nat.sub_add_cancel (by omega : 1 ≤ t)
    have pos:=Nat.one_le_pow 2 t (by omega)
    have g:=Nat.sub_add_cancel pos
    nlinarith
  rw [sq]
  rcases near with minus|plus
  · have dvd:t-1∣E:=by
      have k:=Nat.sub_dvd_pow_sub_pow t 1 m
      simpa only [one_pow,←minus,Nat.add_sub_cancel] using k
    obtain ⟨s,ss,sd⟩:=Nat.exists_prime_and_dvd (show t-1≠1 by omega)
    have sr:s=r:=(Nat.prime_dvd_prime_iff_eq ss rr).mp (ss.dvd_of_dvd_pow (pure ▸ sd.trans dvd))
    exact dvd_mul_of_dvd_left (sr ▸ sd) _
  · have dvd:t+1∣E:=by simpa only [one_pow,←plus] using odd.nat_add_dvd_pow_add_pow t 1
    obtain ⟨s,ss,sd⟩:=Nat.exists_prime_and_dvd (show t+1≠1 by omega)
    have sr:s=r:=(Nat.prime_dvd_prime_iff_eq ss rr).mp (ss.dvd_of_dvd_pow (pure ▸ sd.trans dvd))
    exact dvd_mul_of_dvd_right (sr ▸ sd) _

private theorem binary_pure {m E r u:ℕ} (mp:0 < m) (el:10 ≤ E) (rr:r.Prime)
    (near:E+1=2^m ∨ E=2^m+1) (pure:E=r^u) : E=r := by
  have up:0 < u:=by
    by_contra! h
    have z:u=0:=by omega
    simp [z] at pure
    omega
  have ro:2 < r:=by
    by_contra! sm
    have small:r=2:=by have := rr.two_le;omega
    have ev:2∣E:=by rw [pure,small];exact dvd_pow_self _ up.ne'
    have em:2∣2^m:=dvd_pow_self _ mp.ne'
    omega
  have choice:=SmoothNeighbors.prime_power_neighbor rr ro up (by simpa only [←pure] using near.symm)
  omega

theorem supported_smaller_strict {p q a b:ℕ} (hp:p.Prime) (pq:p < q) (bb:65 ≤ b)
    (ba:b < a) (qa:q ≤ a+1) (lo:q^b < p^a) (up:p^(2*a+1) < q^(2*b+1)) : p < b := by
  by_contra! bad
  let d:=a-b
  have ad:a=b+d:=by dsimp [d];omega
  have dz:0 < d:=by omega
  have g:=(ThresholdGap.base_gap (b:=b) (d:=d) hp.one_lt pq (by simpa only [←ad] using lo) (by simpa only [←ad] using up)).2
  have gr:(3:ℝ) ≤ Real.log p:=by
    have z:=Real.log_le_log (by norm_num : (0:ℝ) < 2^6) (show (2:ℝ)^6 ≤ p by exact_mod_cast (show 64 ≤ p by omega))
    rw [Real.log_pow] at z
    norm_num at z
    linarith [Real.log_two_gt_d9]
  have br:(b:ℝ) ≤ p:=by exact_mod_cast bad
  have qo:(q:ℝ) ≤ p+d+1:=by exact_mod_cast (show q ≤ p+d+1 by omega)
  have dr:(1:ℝ) ≤ d:=by exact_mod_cast dz
  have pv:(1:ℝ) ≤ p:=by exact_mod_cast hp.pos
  have cc:2*(b:ℝ)+1 ≤ 3*p:=by linarith
  have rhs:=mul_le_mul cc (show (q:ℝ)-p ≤ d+1 by linarith)
    (sub_nonneg.mpr (by exact_mod_cast pq.le)) (show 0 ≤ 3*(p:ℝ) by positivity)
  nlinarith only [g,rhs,mul_le_mul_of_nonneg_left gr (show 0 ≤ 2*(p:ℝ)*d by positivity),mul_le_mul_of_nonneg_left dr (Nat.cast_nonneg (α:=ℝ) p)]

end CollisionSupport
end

section
namespace A705.SmallNeighbor
open ThresholdSupport InteriorRoots

theorem rep {p q x:ℕ} (hp:p.Prime) (hq:q.Prime) (xp:0 < x):
    ∃u v:ℕ,x=p^u*q^v*strip p q x:=by
  obtain ⟨_,_,u,v,h,_⟩:=InteriorRoots.stripped hp hq xp
  exact ⟨u,v,h.trans (Nat.mul_assoc ..).symm⟩

theorem even_part {p q n s x m:ℕ} (hp:p.Prime) (hq:q.Prime) (odd:2 < p) (pq:p < q) (np:1 < n)
    (ss:s ≤ 1) (unit:strip p q (n+(1-s))=1) (power:strip p q (n+s)=x^m):
    (∃u v:ℕ,n+(1-s)=p^u*q^v) ∧ 2^m∣n+s:=by
  obtain ⟨u,v,h⟩:=rep hp hq (show 0 < n+(1-s) by omega)
  rw [unit,mul_one] at h
  refine ⟨⟨u,v,h⟩,?_⟩
  have no {R:ℕ} (hr:R.Prime) (r2:2 < R) (d:ℕ):¬2∣R^d:=by
    intro dvd
    exact (show 2≠R by omega) (((Nat.dvd_prime hr).mp (Nat.prime_two.dvd_of_dvd_pow dvd)).resolve_left (by decide))
  have nu:¬2∣n+(1-s):=by rw [h]; exact fun e=>(Nat.prime_two.dvd_mul.mp e).elim (no hp odd u) (no hq (odd.trans pq) v)
  have ev:2∣n+s:=by interval_cases s <;> simp at nu ⊢ <;> omega
  obtain ⟨j,k,armed⟩:=rep hp hq (show 0 < n+s by omega)
  rw [power] at armed
  rw [armed] at ev
  have xe:=((Nat.prime_two.dvd_mul.mp ev).resolve_left
    (fun g=>(Nat.prime_two.dvd_mul.mp g).elim (no hp odd j) (no hq (odd.trans pq) k)))
  rw [armed]
  exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (Nat.prime_two.dvd_of_dvd_pow xe) m) _

theorem cop_row (n s:ℕ) (ss:s ≤ 1):(n+s).Coprime (n+(1-s)):=by
  interval_cases s <;> simp
theorem near_row (n s:ℕ) (ss:s ≤ 1):n+s+1=n+(1-s) ∨ n+(1-s)+1=n+s:=by omega

end A705.SmallNeighbor
end

section
namespace A705.DenseDegrees
open InteriorRoots ThresholdSupport A705.StripAlignment CollisionSupport

theorem split_primes {p q U V C:ℕ} (hp:p.Prime) (hq:q.Prime) (pc:C < p) (pq:p < q)
    (ug:1 < U) (vg:1 < V) (unit:strip p q U=1) (unit':strip p q V=1) (cap:U.gcd V ≤ C):
    ∃r z i j:ℕ,((r=p ∧ z=q) ∨ (r=q ∧ z=p)) ∧ U=r^i ∧ V=z^j ∧ 0 < i ∧ 0 < j:=by
  obtain ⟨a,b,ur,nap,naq⟩:=rep_no hp hq (by omega : 0 < U)
  obtain ⟨c,d,vr,nvp,nvq⟩:=rep_no hp hq (by omega : 0 < V)
  rw [unit,mul_one] at ur
  rw [unit',mul_one] at vr
  have not_both {r:ℕ} (rc:C < r) (du:r∣U) (dv:r∣V):False:=
    rc.not_ge ((Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (by omega)) (Nat.dvd_gcd du dv)).trans cap)
  by_cases hit:p∣U
  · rw [nvp (not_both pc hit),pow_zero,one_mul] at vr
    have dd:0 < d:=by by_contra! h;rw [show d=0 by omega,pow_zero] at vr;omega
    have qv:q∣V:=vr ▸ dvd_pow_self q dd.ne'
    rw [naq (fun z=>not_both (pc.trans pq) z qv),pow_zero,mul_one] at ur
    have aa:0 < a:=by by_contra! h;rw [show a=0 by omega,pow_zero] at ur;omega
    exact ⟨p,q,a,d,Or.inl ⟨rfl,rfl⟩,ur,vr,aa,dd⟩
  · rw [nap hit,pow_zero,one_mul] at ur
    have bb:0 < b:=by by_contra! h;rw [show b=0 by omega,pow_zero] at ur;omega
    have qu:q∣U:=ur ▸ dvd_pow_self q bb.ne'
    rw [nvq (not_both (pc.trans pq) qu),pow_zero,mul_one] at vr
    have cc:0 < c:=by by_contra! h;rw [show c=0 by omega,pow_zero] at vr;omega
    exact ⟨q,p,b,c,Or.inr ⟨rfl,rfl⟩,ur,vr,bb,cc⟩

theorem no_close_unit {p q a b s t x m n C:ℕ} (hp:p.Prime) (hq:q.Prime) (odd:2 < p) (pq:p < q)
    (bb:2 ≤ b) (ba:b < a) (ss:s ≤ 1) (tt:t ≤ 1) (ray:RayBound a b C)
    (xa:strip p q (a+s)=x^m) (xb:strip p q (b+t)=x^n) (ua:strip p q (a+(1-s))=1) (ub:strip p q (b+(1-t))=1)
    (mg:43 ≤ m) (ng:43 ≤ n) (cop:m.Coprime n) (xc:2 ≤ x) (cap:C < 2^43) (big:C < p)
    (qa:q ≤ a+1) (lo:q^b < p^a) (up:p^(2*a+1) < q^(2*b+1)):False:=by
  obtain ⟨_,evA⟩:=SmallNeighbor.even_part hp hq odd pq (by omega : 1 < a) ss ua xa
  obtain ⟨_,evB⟩:=SmallNeighbor.even_part hp hq odd pq bb tt ub xb
  have gcdhigh:C < Nat.gcd (a+s) (b+t):=cap.trans_le
    (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (by omega))
      (Nat.dvd_gcd ((pow_dvd_pow 2 mg).trans evA) ((pow_dvd_pow 2 ng).trans evB)))
  have small {i j:ℕ} (hi:i ≤ 1) (hj:j ≤ 1) (diff:i≠s ∨ j≠t):Nat.gcd (a+i) (b+j) ≤ C:=by
    by_contra! z
    obtain ⟨K,L,kp,lp,_,_,R⟩:=ray
    obtain ⟨u,v⟩:=unique_alignment ba kp lp hi hj ss tt (R i hi j hj z) (R s ss t tt gcdhigh)
    exact diff.elim (· u) (· v)
  have uv:=small (i:=1-s) (j:=1-t) (by omega) (by omega) (Or.inl (by omega))
  obtain ⟨r,z,i,j,bases,U,V,ip,jp⟩:=split_primes hp hq big pq (by omega) (by omega) ua ub uv
  have rr:r.Prime:=by rcases bases with h|h <;> first | exact h.1 ▸ hp | exact h.1 ▸ hq
  have zz:z.Prime:=by rcases bases with h|h <;> first | exact h.2 ▸ hp | exact h.2 ▸ hq
  have rc:C < r:=by rcases bases with h|h <;> omega
  have zc:C < z:=by rcases bases with h|h <;> omega
  have du:r∣a+(1-s):=U ▸ dvd_pow_self _ ip.ne'
  have dv:z∣b+(1-t):=V ▸ dvd_pow_self _ jp.ne'
  have row {r l u:ℕ} (pr:r.Prime) (hu:u ≤ 1) (hit:r∣l+(1-u)):¬r∣l+u:=fun d=>pr.not_dvd_one ((SmallNeighbor.cop_row l u hu) ▸ Nat.dvd_gcd d hit)
  have cross {r i j:ℕ} (rc':C < r) (hi:i ≤ 1) (hj:j ≤ 1) (dif:i≠s ∨ j≠t) (da:r∣a+i) (db:r∣b+j):False:=
    rc'.not_ge ((Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (by omega)) (Nat.dvd_gcd da db)).trans (small hi hj dif))
  have ar:¬r∣a+s:=row rr ss du
  have bz:¬z∣b+t:=row zz tt dv
  have az:¬z∣a+s:=fun d=>cross zc ss (by omega) (Or.inr (by omega)) d dv
  have br:¬r∣b+t:=fun d=>cross rc (by omega) tt (Or.inl (by omega)) du d
  have ends:a+s=x^m ∧ b+t=x^n:=by
    rcases bases with ⟨hr,hz⟩|⟨hr,hz⟩ <;> subst r <;> subst z
    · exact ⟨(strip_of_free ar az).symm.trans xa,(strip_of_free br bz).symm.trans xb⟩
    · exact ⟨(strip_of_free az ar).symm.trans xa,(strip_of_free bz br).symm.trans xb⟩
  have nearA:a+(1-s)+1=x^m ∨ a+(1-s)=x^m+1:=by omega
  have nearB:b+(1-t)+1=x^n ∨ b+(1-t)=x^n+1:=by omega
  have bBig:65 ≤ b:=by
    have d:2^43 ≤ b+t:=Nat.le_of_dvd (by omega) ((pow_dvd_pow 2 ng).trans evB)
    omega
  by_cases binary:x=2
  · subst x
    have A:=CollisionSupport.binary_pure (by omega : 0 < m) (by omega : 10 ≤ a+(1-s)) rr nearA U
    have B:=CollisionSupport.binary_pure (by omega : 0 < n) (by omega : 10 ≤ b+(1-t)) zz nearB V
    have pb:=supported_smaller_strict hp pq bBig ba qa lo up
    rcases bases with h|h <;> omega
  have oddpow:Odd m ∨ Odd n:=by
    rcases Nat.even_or_odd m with h|h
    · rcases Nat.even_or_odd n with f|f
      · exact (Nat.prime_two.ne_one (Nat.eq_one_of_dvd_coprimes cop h.two_dvd f.two_dvd)).elim
      · exact Or.inr f
    · exact Or.inl h
  rcases oddpow with h|h
  · have z:=CollisionSupport.odd_pure (by omega : 2 < x) (by omega : 0 < m) h rr nearA U;omega
  · have z:=CollisionSupport.odd_pure (by omega : 2 < x) (by omega : 0 < n) h zz nearB V;omega
end A705.DenseDegrees

end

section
namespace A705.DenseDegrees
open InteriorRoots A705.WideRoots A705.StripAlignment ShortRelation ThresholdSupport CollisionSupport CollisionMeasure Geometry

theorem small_degree_at_large_base {p q a b:ℕ} {ε:ℝ} {i j k l:ℤ}
    (hp:p.Prime) (hq:q.Prime) (pq:p < q) (ha:0 < a) (bb:2 ≤ b) (he:0 < ε)
    (ep:(p:ℝ)^ε=((a:ℝ)+1)/a) (eq:(q:ℝ)^ε=((b:ℝ)+1)/b)
    (ip:i≠0) (qa:q ≤ a+1) (b3:3 ≤ b) (nz:i≠0 ∨ j≠0) (rel:(ShortRelation.jump a)^i*(ShortRelation.jump b)^j=(p:ℚ)^k*(q:ℚ)^l):
    let g:=i.natAbs.gcd j.natAbs
    let m:=j.natAbs/g
    let n:=i.natAbs/g
    budget (Nat.log 2 (a+1)+1) < p → min m n ≤ 42:=by
  intro g m n large
  let T:=Nat.log 2 (a+1)+1
  have dep:=show ∃I J K L:ℤ,(I≠0 ∨ J≠0) ∧ (ShortRelation.jump a)^I*(ShortRelation.jump b)^J=(p:ℚ)^K*(q:ℚ)^L from ⟨i,j,k,l,nz,rel⟩
  obtain ⟨ba,lo,up⟩:=necessary_power_window hp.pos pq ha (by omega : 0 < b) he ep eq
  have high:=refined_height hp hq pq ha b3 qa he ep eq dep
  have hh:T ≤ 661027:=Nat.succ_le_succ high
  have cap:budget T < 2^43:=(Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left hh 2)).trans_lt (by decide)
  have ray:RayBound a b (budget T):=bounded_rays hp hq pq ha b3 he qa ep eq dep
  have odd:2 < p:=by
    change 16*T^2 < p at large
    have z:1 ≤ T:=Nat.succ_pos _
    have w:=Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left z 2)
    omega
  have fac:m.Coprime n:=(Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr ip))).symm
  obtain ⟨t,tt,x,y,xp,yp,xa,xb,ya,yb,_,_,small⟩:=two_roots hp hq ha (by omega) ba ip ray rel
  change strip p q a=x^m at xa
  change strip p q (b+t)=x^n at xb
  change strip p q (a+1)=y^m at ya
  change strip p q (b+(1-t))=y^n at yb
  change (min x y)^(min m n) ≤ budget T at small
  by_contra! no
  have unit:x=1 ∨ y=1:=by
    by_contra! none
    have two:2 ≤ min x y:=by omega
    have f:2^43 ≤ (min x y)^(min m n):=(Nat.pow_le_pow_right (by decide) no).trans (Nat.pow_le_pow_left two _)
    omega
  have notboth:¬(x=1 ∧ y=1):=by
    rintro ⟨rfl,rfl⟩
    simp only [one_pow] at xa ya
    obtain ⟨_,v⟩:=SmallNeighbor.even_part hp hq odd pq (by omega : 1 < a) (s:=0) (by decide) (by simpa using ya) (m:=m) (x:=1) (by simpa using xa)
    have dvd:2∣a:=(dvd_pow_self 2 (show m≠0 by omega)).trans (by simpa using v)
    obtain ⟨s,t,e,_,_⟩:=rep_no hp hq ha
    rw [xa,mul_one] at e
    have nd {r h:ℕ} (hr:r.Prime) (big:2 < r):¬2∣r^h:=fun d=>(by have:=((Nat.dvd_prime hr).mp (Nat.prime_two.dvd_of_dvd_pow d)).resolve_left (by decide);omega)
    exact ((Nat.prime_two.dvd_mul.mp (e ▸ dvd)).elim (nd hp odd) (nd hq (odd.trans pq)))
  rcases unit with u|u
  · subst x;simp only [one_pow] at xa xb
    exact no_close_unit hp hq odd pq bb ba (s:=1) (t:=1-t) (by decide) (by omega) ray ya yb (by simpa using xa) (by simpa [show 1-(1-t)=t by omega] using xb) (by omega) (by omega) fac (by omega) cap large qa lo up
  · subst y;simp only [one_pow] at ya yb
    exact no_close_unit hp hq odd pq bb ba (s:=0) (t:=t) (by decide) tt ray (by simpa using xa) xb (by simpa using ya) yb (by omega) (by omega) fac (by omega) cap large qa lo up
end A705.DenseDegrees

end
section
open Geometry
/-- The dependent first-level candidates. -/
def H1 : Prop :=
  ∀ p a : ℕ, p.Prime → 1 < a →
    ((p=2 ∧ 1024 < a) ∨ (8191 ≤ p ∧ ((a=p ∧ ∃ t:ℕ,t.Prime ∧ a+1=2^t) ∨
      (a+1=p ∧ ∃ t:ℕ,a=2^(2^t))))) →
    ∃ L U r s c d:ℕ, 0 < s ∧ 0 < d ∧ U ≤ L+2 ∧
      (∀ z:ℕ, L < z → z < U → ¬z.Prime) ∧
      (a+1)^r < 2^s*a^r ∧ 2^d*a^c < (a+1)^c ∧ L^s ≤ p^r ∧ p^c ≤ U^d

/-- The multiplicatively independent branch at every positive valuation level. -/
def H2 : Prop :=
  ∀ p q a b : ℕ, p.Prime → q.Prime → p < q → 0 < b → b < a →
    q^b < p^a → p^(2*a+1) < q^(2*b+1) → 
    let v := fun (r n : ℕ) => ((n+1).factorization r : ℤ) - n.factorization r
    (∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≤ a+1 ∧ s ≤ a+1 ∧ (2 < p → r=2) ∧ r≠s ∧
      r≠p ∧ r≠q ∧ s≠p ∧ s≠q ∧ v r a*v s b≠v r b*v s a) →
    ∃ c d : ℕ, (p^c < q^d ∧ (b+1)^d*a^c < (a+1)^c*b^d) ∨
      (q^d < p^c ∧ (a+1)^c*b^d < (b+1)^d*a^c)

/-- The finite interior check for a relation with a zero coefficient or equal absolute coefficients. -/
def H3 : Prop :=
  ∃ D : ℕ, 0 < D ∧ ∀ p q a b : ℕ, p.Prime → q.Prime → p < q → 0 < b → b < a →
    q^b < p^a → p^(2*a+1) < q^(2*b+1) → 2 ≤ b → p ≤ a+1 → q < (a+1)^a → Nat.log 2 (a+1) ≤ 661026 →
    ((b=2 ∨ a+1 < q) → a ≤ 31^5) →
    (∃ n:ℕ, (n=b ∨ n=a) ∧
      (((ordCompl[p] (ordCompl[q] n))*(ordCompl[p] (ordCompl[q] (n+1)))∣a-b) ∨
       ((ordCompl[p] (ordCompl[q] n))∣a-b-1) ∧ ((ordCompl[p] (ordCompl[q] (n+1)))∣a-b+1) ∨
       ((ordCompl[p] (ordCompl[q] n))∣a-b+1) ∧ ((ordCompl[p] (ordCompl[q] (n+1)))∣a-b-1))) →
    let strip := fun z : ℕ => ordCompl[p] (ordCompl[q] z)
    ((p=2 ∧ ((strip a=1 ∧ strip (a+1)=1) ∨ (strip b=1 ∧ strip (b+1)=1))) ∨
      (strip a=strip b ∧ strip (a+1)=strip (b+1)) ∨
      (strip a=strip (b+1) ∧ strip (a+1)=strip b)) →
    ∃ c ≤ a*D, (p^c < q^D ∧ (b+1)^D*a^c < (a+1)^c*b^D) ∨
      (q^D < p^c ∧ (a+1)^c*b^D < (b+1)^D*a^c)

/-- The finite regular branch, with explicit bounds on the common roots and exterior primes. -/
def H4 : Prop :=
  ∃ D : ℕ, 0 < D ∧ ∀ p q a b : ℕ, p.Prime → q.Prime → p < q → 2 ≤ b → b < a →
    q^b < p^a → p^(2*a+1) < q^(2*b+1) → p ≤ a+1 → q < (a+1)^a →
    Nat.log 2 (a+1) ≤ 661026 → ((b=2 ∨ a+1 < q) → a ≤ 31^5) →
    let C := max (31^5+1) (16*(Nat.log 2 (a+1)+1)^2)
    let strip := fun z : ℕ => ordCompl[p] (ordCompl[q] z)
    (∀ r : ℕ, r.Prime → r≠p → r≠q → (r∣a*(a+1) ∨ r∣b*(b+1)) → r ≤ C) →
    (∃ m n : ℕ, 0 < m ∧ 0 < n ∧ m ≤ Nat.log 2 (a+1) ∧ n ≤ Nat.log 2 (a+1) ∧
      m≠n ∧ Nat.Coprime m n ∧
      let e := min (min m n) (max m n-min m n)
      ∃ t ≤ 1, ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ strip a=x^m ∧ strip (b+t)=x^n ∧
        strip (a+1)=y^m ∧ strip (b+(1-t))=y^n ∧ x^e ≤ C ∧ y^e ≤ C ∧
        (min x y)^(min m n) ≤ C ∧ (2 < p → e ≤ 42) ∧ (1 < x → 1 < y → min m n ≤ 42) ∧
        (2 < p → 1 < x → 1 < y → max m n ≤ 109 ∨ min m n ≤ 5) ∧
        (p ≤ 16*(Nat.log 2 (a+1)+1)^2 ∨ (max m n ≤ 109 ∧ min m n ≤ 42))) →
    ∃ c ≤ a*D, (p^c < q^D ∧ (b+1)^D*a^c < (a+1)^c*b^D) ∨
      (q^D < p^c ∧ (a+1)^c*b^D < (b+1)^D*a^c)

theorem separation (h1:H1) (h2:H2) (h3:H3) (h4:H4)
    {p q a b : ℕ} {ε : ℝ} (hp:p.Prime) (hq:q.Prime) (pq:p < q) (ha:0 < a)
    (hb:0 < b) (he:0 < ε) (ep:(p:ℝ)^ε=((a:ℝ)+1)/a) (eq:(q:ℝ)^ε=((b:ℝ)+1)/b) : False := by
  obtain ⟨D3,_,h3⟩:=h3
  obtain ⟨D4,_,h4⟩:=h4
  have lift {p q a b D : ℕ} (h:∃c ≤ a*D, (p^c < q^D ∧ (b+1)^D*a^c < (a+1)^c*b^D) ∨ (q^D < p^c ∧ (a+1)^c*b^D < (b+1)^D*a^c)):
      ∃ c d:ℕ,(p^c < q^d ∧ (b+1)^d*a^c < (a+1)^c*b^d) ∨ (q^d < p^c ∧ (a+1)^c*b^d < (b+1)^d*a^c):=by
    obtain ⟨c,_,cut⟩:=h
    exact ⟨c,D,cut⟩
  obtain ⟨ba,lo,up⟩:=necessary_power_window hp.pos pq ha hb he ep eq
  apply no_strict_cut hp hq ha hb he ep eq
  by_cases dep : ∃ i j k l : ℤ, (i≠0 ∨ j≠0) ∧ (((a:ℚ)+1)/a)^i*(((b:ℚ)+1)/b)^j=(p:ℚ)^k*(q:ℚ)^l
  · by_cases one:b=1
    · subst b
      exact (A705.FirstEnclosure.no_prime hp hq ha he ep (by norm_num at eq ⊢; exact eq)
        (h1 p a hp ba (CollisionSupport.first_range hp hq pq ha he ep (by simpa using eq) dep))).elim
    · have bb:2 ≤ b:=by omega
      obtain ⟨pa,qb,ht,sm⟩:=CollisionSupport.finite_without_table hp hq pq ha bb he ep eq dep
      have bound:Nat.log 2 (a+1) ≤ 661026:=by
        by_cases h:b=2 ∨ a+1 < q
        · have u:=sm h
          have small:Nat.log 2 (a+1) < 32:=(Nat.log_lt_iff_lt_pow (by decide) (by omega)).mpr (by omega)
          omega
        · exact CollisionMeasure.refined_height hp hq pq ha (by omega) (by omega) he ep eq dep
      let d:=a-b
      have ad:a=b+d:=by dsimp [d];omega
      have strip:=CollisionSupport.strip_gap (d:=d) hp hq pq bb (by omega) he (ad ▸ ep) eq (ad ▸ dep)
      obtain ⟨i,j,k,l,nz,ic,jc,_,_,rel⟩:=ShortRelation.short_relation hp hq pq.ne hb ba.le dep
      by_cases singular:i=0 ∨ j=0 ∨ i.natAbs=j.natAbs
      · apply lift (D:=D3)
        apply h3 p q a b hp hq pq hb ba lo up bb pa qb bound sm _ (InteriorNatural.singular hp hq pq ha hb nz singular rel)
        obtain ⟨n,hn,hs⟩:=strip
        refine ⟨n,?_,?_⟩
        · simpa only [←ad] using hn
        · simpa only [ThresholdSupport.strip,d] using hs
      push_neg at singular
      obtain ⟨ip,jp,ij⟩:=singular
      let C:=max (31^5+1) (16*(Nat.log 2 (a+1)+1)^2)
      have ray:InteriorRoots.RayBound a b C:=by
        by_cases small:b=2 ∨ a+1 < q
        · exact InteriorRoots.ray_whole ((Nat.succ_le_succ (sm small)).trans (le_max_left ..)) ha
        · exact InteriorRoots.ray_mono (InteriorRoots.bounded_rays hp hq pq ha (by omega) he (by omega) ep eq ⟨i,j,k,l,nz,rel⟩) (le_max_right ..)
      have cap:C < 2^43:=by
        apply max_lt (by decide)
        exact lt_of_le_of_lt (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left (Nat.succ_le_succ bound) 2)) (by decide)
      apply lift (D:=D4)
      apply h4 p q a b hp hq pq bb ba lo up pa qb bound sm
      · intro r hr rp rq inc
        exact InteriorRoots.outside_bound_of_unequal hp hq ha hb hr rp rq (Int.natAbs_pos.mpr ip) (Int.natAbs_pos.mpr jp) ij rel ray inc
      · obtain ⟨mp,np,mc,nc,diff,copr⟩:=InteriorNatural.degrees (Int.natAbs_pos.mpr ip) (Int.natAbs_pos.mpr jp) ij ic jc
        refine ⟨_,_,mp,np,mc,nc,diff,copr,?_⟩
        obtain ⟨t,ht,x,y,xp,yp,xa,xb,ya,yb,xe,ye,xy⟩:=InteriorRoots.two_roots hp hq ha hb ba ip ray rel
        have degrees:=InteriorRoots.root_degrees hp hq pq ha xp yp xa ya xe ye xy cap
        refine ⟨t,ht,x,y,xp,yp,xa,xb,ya,yb,xe,ye,xy,degrees.1,degrees.2,?_,?_⟩
        · intro odd xx yy
          let g:=i.natAbs.gcd j.natAbs
          let m:=j.natAbs/g
          let n:=i.natAbs/g
          change max m n ≤ 109 ∨ min m n ≤ 5
          by_contra! bad
          have big:110 ≤ max m n:=by omega
          have htbig:110 ≤ Nat.log 2 (a+1):=big.trans (max_le mc nc)
          have large:¬(b=2 ∨ a+1 < q):=by
            intro f
            have bbnd:=sm f
            have lim:Nat.log 2 (a+1) < 32:=(Nat.log_lt_iff_lt_pow (by decide) (by omega : a+1≠0)).mpr (by omega)
            omega
          have nx:ThresholdSupport.strip p q a≠1:=by
            rw [xa]; exact (Nat.one_lt_pow mp.ne' xx).ne'
          have ny:ThresholdSupport.strip p q (a+1)≠1:=by
            rw [ya]; exact (Nat.one_lt_pow mp.ne' yy).ne'
          obtain ⟨hh,z,w,win,par⟩:=A705.WideRoots.joint_window hp hq odd pq ha bb he ep eq nz rel ip (by omega) (by omega) nx ny big
          exact A705.WideRoots.exclude_six win par hh (show 6 ≤ min m n by omega) big
        · by_cases short:p ≤ 16*(Nat.log 2 (a+1)+1)^2
          · exact Or.inl short
          right
          by_cases highdeg:43 ≤ max (j.natAbs/(i.natAbs.gcd j.natAbs)) (i.natAbs/(i.natAbs.gcd j.natAbs))
          · have htbig:43 ≤ Nat.log 2 (a+1):=highdeg.trans (max_le mc nc)
            have tall:¬(b=2 ∨ a+1 < q):=by
              intro f
              have level:=sm f
              have lim:Nat.log 2 (a+1) < 32:=(Nat.log_lt_iff_lt_pow (by decide) (by omega : a+1≠0)).mpr (by omega)
              omega
            have cap:=A705.DenseDegrees.small_degree_at_large_base hp hq pq ha bb he ep eq ip (by omega) (by omega) nz rel (by exact Nat.lt_of_not_ge short)
            refine ⟨?_,cap⟩
            by_contra! high
            exact short (A705.WideRoots.separated_base_bound hp hq pq ha bb he ep eq ip (by omega) (by omega) nz rel high (Or.inl (by omega)))
          · omega
  · apply h2 p q a b hp hq pq hb ba lo up (InteriorNatural.witnessed_at_two hp hq pq hb ba dep)
theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a000705.main := by
  intro h1 h2 h3 h4 m n hm hn mn gap
  obtain ⟨ε,he,bm,bn⟩ := shc_common_exponent m n hm hn mn gap
  apply A705.ratio_of_unique_threshold hm.1 hn.1 mn he bm bn
  intro p q a b hp hq diff ha hb ep eq
  rcases lt_or_gt_of_ne diff with pq|qp
  · exact separation h1 h2 h3 h4 hp hq pq ha hb he ep eq
  · exact separation h1 h2 h3 h4 hq hp qp hb ha he eq ep
end

end OMA.R_oeis_a000705_R10
