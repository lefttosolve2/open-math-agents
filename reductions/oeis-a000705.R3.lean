import OMAStatements.S_oeis_a000705

namespace OMA.R_oeis_a000705_R3
-- Reduction oeis-a000705.R3. Credit: @zainhash.
/-!
A collision is equality of divisor-score jumps at distinct primes. H1 is a
valuation-minor consequence of the six exponentials theorem. At any prescribed
prime p it bounds the number of missing positive valuation levels by twice
the number of smaller primes. A fixed ordered pair of primes can collide at
most twice. Among collision levels b above one, at most one is a multiple of q
and at most one is coprime to q. Fixed ordered multiplicities can admit at most one ordered
prime pair. H2 is a bounded Farey-certificate problem for the primes 2 and 3.

A collision must obey a width-one square window for its reduced odd direction.
H3 asks for a separating pair of integer powers when a single level remains.
H4 asks for a separator at one of two candidate levels, using the divisibility
and smoothness restrictions forced by this case.
-/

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
/-- A power-gap estimate with integer data. -/
theorem linear_growth {x y : ℕ} (hxy : x < y) (g : ℕ) :
    x^g + g * (y-x) * x^(g-1) ≤ y^g := by
  induction g with
  | zero => simp
  | succ g ih =>
    cases g with
    | zero => simp; omega
    | succ k =>
      have hd : x+(y-x)=y := by omega
      have h1 := Nat.mul_le_mul_right y ih
      simp only [Nat.succ_sub_one] at *
      conv_rhs at h1 => rw [←pow_succ]
      calc
        x^(k+1+1)+(k+1+1)*(y-x)*x^(k+1) ≤
            (x^(k+1)+(k+1)*(y-x)*x^k)*y := by
          rw [←hd]
          simp only [Nat.add_sub_cancel_left]
          rw [pow_succ x (k+1),pow_succ x k]
          ring_nf
          omega
        _ ≤ _ := h1

/-- With the odd central directions held fixed, any common scale is bounded by
the gap between two distinct integer powers. -/
theorem bounded_scale {p q a b u v g : ℕ} (hp : 0<p) (hq : 0<q)
    (hg : 0<g) (hA : 2*a+1 = g*u) (hB : 2*b+1 = g*v)
    (hlo : p^(2*a+1) < q^(2*b+1)) (hhi : q^b < p^a) :
    p^u < q^v ∧ p * g * (q^v-p^u) < q*p^u := by
  have hL : (p^u)^g < (q^v)^g := by
    rw [←pow_mul,←pow_mul,Nat.mul_comm u g, Nat.mul_comm v g,←hA,←hB];exact hlo
  have hxy : p^u < q^v := by
    by_contra! h
    exact (not_lt_of_ge (Nat.pow_le_pow_left h g)) hL
  have hH : p*(q^v)^g < q*(p^u)^g := by
    rw [←pow_mul,←pow_mul,Nat.mul_comm u g,Nat.mul_comm v g,←hA,←hB,
      pow_succ,pow_succ,Nat.mul_comm 2 a,Nat.mul_comm 2 b,pow_mul,pow_mul]
    nlinarith only [Nat.mul_lt_mul_of_pos_left
      (Nat.pow_lt_pow_left hhi (by decide : (2:ℕ)≠0)) (Nat.mul_pos hp hq)]
  have hG := linear_growth hxy g
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hg.ne'
  simp only [Nat.succ_sub_one] at hG
  have hP : 0<(p^u)^k := by positivity
  have trans : (p*(k+1)*(q^v-p^u))*(p^u)^k < (q*p^u)*(p^u)^k := by
    have lb := Nat.mul_le_mul_left p hG
    rw [pow_succ (p^u) k] at hH
    calc
      _ = p*((k+1)*(q^v-p^u)*(p^u)^k) := by ring
      _ ≤ p*((p^u)^(k+1)+(k+1)*(q^v-p^u)*(p^u)^k) :=
        Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
      _ ≤ _ := lb
      _ < (q*p^u)*(p^u)^k := hH.trans_eq (by ring)
  exact ⟨hxy,Nat.lt_of_mul_lt_mul_right trans⟩

theorem finite_ray {p q a b u v g : ℕ} (hp : 0<p) (hq : 0<q) (hb : 0<b)
    (hg : 0<g) (hv : 0<v) (hA : 2*a+1=g*u) (hB : 2*b+1=g*v)
    (hlo : p^(2*a+1) < q^(2*b+1)) (hhi : q^b < p^a) :
    q < p^(2*u) ∧ g < p^(3*u) := by
  have dir : (2*a+1)*v=(2*b+1)*u := by rw [hA,hB]; ring
  have H : 2*a+1 ≤ (2*b+1)*u :=
    (Nat.le_mul_of_pos_right _ hv).trans_eq dir
  have H' : (2*b+1)*u ≤ (3*b)*u := Nat.mul_le_mul_right _ (by omega)
  have ha : a ≤ (2*u)*b := by nlinarith only [H,H',Nat.zero_le (u*b)]
  have hpow := hhi.trans_le (Nat.pow_le_pow_right hp ha)
  rw [pow_mul] at hpow
  have hq' : q<p^(2*u) := by
    by_contra! h
    exact (not_lt_of_ge (Nat.pow_le_pow_left h b)) hpow
  obtain ⟨hlt,hscale⟩ := bounded_scale hp hq hg hA hB hlo hhi
  have hgap : 0<q^v-p^u := Nat.sub_pos_of_lt hlt
  have ha' : g ≤ p*g*(q^v-p^u) :=
    (Nat.le_mul_of_pos_left _ hp).trans (Nat.le_mul_of_pos_right _ hgap)
  refine ⟨hq',ha'.trans_lt (hscale.trans_le ?_)⟩
  calc
    q*p^u ≤ p^(2*u)*p^u := Nat.mul_le_mul_right _ hq'.le
    _ = p^(3*u) := by rw [←pow_add]; congr 1; omega

end OddRay

namespace OddRay

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a000705.R1.H2.R1.lean (harvitronix)
theorem neighbor_series {a : ℝ} (ha : 0 < a) :
    HasSum (fun k : ℕ => ((1/(2*a+1))^2)^k / (2*k+1 : ℝ))
      ((2*a+1)/2 * Real.log (1+a⁻¹)) := by
  apply ((Real.hasSum_log_one_add_inv ha).mul_left ((2*a+1)/2)).congr_fun
  intro k
  rw [pow_add,pow_mul]
  field_simp

theorem power_secant {x y : ℝ} (hy : 0≤y) (hxy : y≤x) (n : ℕ) :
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

theorem series_squeeze {x y X Y : ℝ} (hy : 0<y) (hxy : y<x)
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
theorem square_window {a b u v k : ℝ} (hb : 0<b) (hab : b<a) (hu : 0<u) (hv : 0<v)
    (hray : (2*a+1)*v=(2*b+1)*u)
    (ht : Real.log (1+b⁻¹) = k*Real.log (1+a⁻¹)) :
    u^2-v^2 ≤ 3*u*(2*b+1)^2*(v*k-u) ∧
      3*u*((2*b+1)^2-1)*(v*k-u) < u^2-v^2 := by
  let A := 2*a+1
  let B := 2*b+1
  let X := B/2*Real.log (1+b⁻¹)
  let Y := A/2*Real.log (1+a⁻¹)
  have ha := hb.trans hab
  have hB : 0<B := by dsimp [B]; positivity
  have hA : 0<A := by dsimp [A]; positivity
  have BA : B<A := by dsimp [A,B]; linarith
  have hY : 0<Y := by
    refine mul_pos (div_pos hA (by norm_num)) (Real.log_pos ?_)
    simp [ha]
  have hA' : A=B*u/v := (eq_div_iff hv.ne').mpr hray
  have hXY : u*X=(v*k)*Y := by
    dsimp only [X,Y]
    rw [ht,hA']
    field_simp
  have hxy : (1/A)^2 < (1/B)^2 := by
    have h := one_div_lt_one_div_of_lt hB BA
    nlinarith only [mul_pos (sub_pos.mpr h) (show 0<1/B+1/A by positivity)]
  obtain ⟨low,high⟩ := series_squeeze (by positivity : 0<(1/A)^2) hxy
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
      _ < _ := mul_lt_mul_of_pos_right high' (show 0<u*B^2 by positivity)
      _ = _ := xid

end OddRay

namespace OddRay

theorem log_nat_pow {p : ℕ} (hp : 0<p) (i : ℕ) :
    Real.log ((p^i:ℕ):ℝ) = i*Real.log p := by
  rw [Nat.cast_pow,Real.log_pow]

theorem integer_window {p q a b u v : ℕ} (hp : 1<p) (hq : 0<q) (hb : 0<b) (hab : b<a)
    (hu : 0<u) (hv : 0<v) (hvu : v≤u)
    (ray : (2*a+1)*v=(2*b+1)*u)
    (ht : Real.log (1+(b:ℝ)⁻¹) = (Real.log q/Real.log p)*Real.log (1+(a:ℝ)⁻¹)) :
    let B := 2*b+1
    let H := u^2-v^2
    let L := 3*u*B^2
    let T := 3*u*(B^2-1)
    p^(u*L+H) ≤ q^(v*L) ∧ q^(v*T)<p^(u*T+H) := by
  dsimp only
  let B := 2*b+1
  let H := u^2-v^2
  let L := 3*u*B^2
  let T := 3*u*(B^2-1)
  have hpa : (0:ℝ)<p := by exact_mod_cast (Nat.zero_lt_of_lt hp)
  have hqa : (0:ℝ)<q := by exact_mod_cast hq
  have hP := Real.log_pos (show (1:ℝ)<p by exact_mod_cast hp)
  have hHL : (H:ℝ)=(u:ℝ)^2-(v:ℝ)^2 := by simp [H,Nat.cast_sub (Nat.pow_le_pow_left hvu 2)]
  have hc : 1 ≤ B^2 := Nat.one_le_pow _ _ (by dsimp [B]; omega)
  have hLL : (L:ℝ)=3*(u:ℝ)*(2*b+1)^2 := by simp [L,B]
  have hTT : (T:ℝ)=3*(u:ℝ)*((2*b+1)^2-1) := by simp [T,B,Nat.cast_sub hc]
  obtain ⟨lower,upper⟩ := square_window (u:=(u:ℝ)) (v:=(v:ℝ)) (by exact_mod_cast hb)
    (by exact_mod_cast hab) (by exact_mod_cast hu) (by exact_mod_cast hv) (by exact_mod_cast ray) ht
  rw [←hHL,←hLL] at lower
  rw [←hHL,←hTT] at upper
  have h₁ := mul_le_mul_of_nonneg_right lower hP.le
  have h₂ := mul_lt_mul_of_pos_right upper hP
  field_simp [hP.ne'] at h₁ h₂
  change p^(u*L+H) ≤ q^(v*L) ∧ q^(v*T)<p^(u*T+H)
  constructor
  · have hr : ((p^(u*L+H):ℕ):ℝ)≤((q^(v*L):ℕ):ℝ) := by
      apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
      rw [log_nat_pow (by omega),log_nat_pow hq]
      push_cast
      nlinarith only [h₁]
    exact_mod_cast hr
  · have hr : ((q^(v*T):ℕ):ℝ)<((p^(u*T+H):ℕ):ℝ) := by
      apply (Real.log_lt_log_iff (by positivity) (by positivity)).mp
      rw [log_nat_pow hq,log_nat_pow (by omega)]
      push_cast
      nlinarith only [h₂]
    exact_mod_cast hr

/-- A collision preserves the strict order of all powers of the two
bases after applying the same power map to their neighboring fractions. -/
theorem transported_order {p q a b : ℕ} {ε : ℝ} (hp : 0<p) (hq : 0<q) (ha : 0<a) (hb : 0<b)
    (he : 0<ε) (ep : (p:ℝ)^ε=((a:ℝ)+1)/a) (eq : (q:ℝ)^ε=((b:ℝ)+1)/b) (r s : ℕ) :
    (p^r < q^s ↔ (a+1)^r*b^s < (b+1)^s*a^r) ∧
      (q^s < p^r ↔ (b+1)^s*a^r < (a+1)^r*b^s) := by
  have p' : (0:ℝ)<p := by exact_mod_cast hp
  have q' : (0:ℝ)<q := by exact_mod_cast hq
  have a' : (0:ℝ)<a := by exact_mod_cast ha
  have b' : (0:ℝ)<b := by exact_mod_cast hb
  have pp : ((p:ℝ)^r)^ε=(((a:ℝ)+1)/a)^r := by
    rw [←ep,←Real.rpow_natCast_mul p'.le,←Real.rpow_mul_natCast p'.le,mul_comm]
  have qq : ((q:ℝ)^s)^ε=(((b:ℝ)+1)/b)^s := by
    rw [←eq,←Real.rpow_natCast_mul q'.le,←Real.rpow_mul_natCast q'.le,mul_comm]
  have go {P Q A B C D : ℝ} (hP : 0<P) (hQ : 0<Q) (hB : 0<B) (hD : 0<D)
      (pE : P^ε=A/B) (qE : Q^ε=C/D) : P<Q ↔ A*D<C*B := by
    rw [← Real.rpow_lt_rpow_iff hP.le hQ.le he,pE,qE,div_lt_div_iff₀ hB hD]
  rw [div_pow] at pp qq
  constructor
  · exact_mod_cast (go (pow_pos p' r) (pow_pos q' s) (pow_pos a' r) (pow_pos b' s) pp qq)
  · exact_mod_cast (go (pow_pos q' s) (pow_pos p' r) (pow_pos b' s) (pow_pos a' r) qq pp)

end OddRay
namespace OddRay

/-- Positive rational cuts can be chosen with natural numerator and denominator. -/
theorem nat_cut {x y : ℝ} (hx : 0≤x) (hxy : x<y) :
    ∃ r s : ℕ, 0<s ∧ x*(s:ℝ)<r ∧ (r:ℝ)<y*s := by
  obtain ⟨c,lc,uc⟩ := exists_rat_btwn hxy
  have hc : 0<c := by exact_mod_cast (hx.trans_lt lc)
  have hnum : 0≤c.num := (Rat.num_nonneg.mpr hc.le)
  have hden : (0:ℝ)<c.den := by exact_mod_cast c.den_pos
  have cast : (c.num.toNat:ℝ) = (c.num:ℝ) := by
    calc
      _ = ((c.num.toNat:ℤ):ℝ) := by norm_cast
      _ = _ := by rw [Int.toNat_of_nonneg hnum]
  refine ⟨c.num.toNat,c.den,c.den_pos,?_,?_⟩ <;> rw [cast]
  · rw [Rat.cast_def,lt_div_iff₀ hden] at lc
    exact lc
  · rw [Rat.cast_def,div_lt_iff₀ hden] at uc
    exact uc

theorem power_cut {P Q : ℝ} (hP : 1<P) (hQ : 1<Q) (r s : ℕ) :
    (P^r<Q^s ↔ (r:ℝ)<(Real.log Q/Real.log P)*s) ∧
    (Q^s<P^r ↔ (Real.log Q/Real.log P)*s<(r:ℝ)) := by
  have hp := Real.log_pos hP
  have q := Real.log_pos hQ
  have pp := pow_pos (zero_lt_one.trans hP) r
  have qp := pow_pos (zero_lt_one.trans hQ) s
  rw [←Real.log_lt_log_iff pp qp,←Real.log_lt_log_iff qp pp,Real.log_pow,Real.log_pow]
  have eq : Real.log Q/Real.log P*(s:ℝ)=(s*Real.log Q)/Real.log P := by ring
  rw [eq,lt_div_iff₀ hp,div_lt_iff₀ hp]
  exact ⟨Iff.rfl,Iff.rfl⟩

/-- A single rational slope separating the two ratios gives a certificate
using only powers of natural numbers. Conversely unequal real slopes always
have such a strict separating certificate. -/
theorem cut_of_unequal {p q a b : ℕ} (hp : 1<p) (hq : 1<q) (ha : 0<a) (hb : 0<b)
    (hne : Real.log q/Real.log p ≠
      Real.log (((b:ℝ)+1)/b)/Real.log (((a:ℝ)+1)/a)) :
    ∃ r s : ℕ, (p^r<q^s ∧ (b+1)^s*a^r < (a+1)^r*b^s) ∨
      (q^s<p^r ∧ (a+1)^r*b^s < (b+1)^s*a^r) := by
  have ha' : (0:ℝ)<a := by exact_mod_cast ha
  have hb' : (0:ℝ)<b := by exact_mod_cast hb
  have p' : (1:ℝ)<p := by exact_mod_cast hp
  have q' : (1:ℝ)<q := by exact_mod_cast hq
  let A := ((a:ℝ)+1)/a
  let B := ((b:ℝ)+1)/b
  have hA : 1<A := (one_lt_div ha').mpr (by linarith)
  have hB : 1<B := (one_lt_div hb').mpr (by linarith)
  let k := Real.log q/Real.log p
  let h := Real.log B/Real.log A
  have hn : k≠h := hne
  have hk : 0<k := div_pos (Real.log_pos q') (Real.log_pos p')
  have hh : 0<h := div_pos (Real.log_pos hB) (Real.log_pos hA)
  have cross (r s : ℕ) :
      (A^r < B^s ↔ (a+1)^r*b^s < (b+1)^s*a^r) ∧
      (B^s < A^r ↔ (b+1)^s*a^r < (a+1)^r*b^s) := by
    dsimp [A,B]
    rw [div_pow,div_pow,div_lt_div_iff₀ (pow_pos ha' r) (pow_pos hb' s),
      div_lt_div_iff₀ (pow_pos hb' s) (pow_pos ha' r)]
    exact_mod_cast (And.intro Iff.rfl Iff.rfl)
  rcases lt_or_gt_of_ne hn with lt | gt
  · obtain ⟨r,s,-,kl,lh⟩ := nat_cut hk.le lt
    refine ⟨r,s,Or.inr ⟨?_,(cross r s).1.mp ((power_cut hA hB r s).1.mpr lh)⟩⟩
    exact_mod_cast (power_cut p' q' r s).2.mpr kl
  · obtain ⟨r,s,-,hl,lk⟩ := nat_cut hh.le gt
    refine ⟨r,s,Or.inl ⟨?_,(cross r s).2.mp ((power_cut hA hB r s).2.mpr hl)⟩⟩
    exact_mod_cast (power_cut p' q' r s).1.mpr lk

theorem ties_of_equal_slopes {p q a b : ℕ} (hp : 1<p) (hq : 1<q) (ha : 0<a) (hb : 0<b)
    (eq : Real.log q/Real.log p = Real.log (((b:ℝ)+1)/b)/Real.log (((a:ℝ)+1)/a)) :
    ∃ ε : ℝ, 0<ε ∧ (p:ℝ)^ε=((a:ℝ)+1)/a ∧ (q:ℝ)^ε=((b:ℝ)+1)/b := by
  have hp' := Real.log_pos (show (1:ℝ)<p by exact_mod_cast hp)
  have hq' := Real.log_pos (show (1:ℝ)<q by exact_mod_cast hq)
  have A : 1<((a:ℝ)+1)/a := (one_lt_div (by exact_mod_cast ha)).mpr (by linarith)
  have B : 1<((b:ℝ)+1)/b := (one_lt_div (by exact_mod_cast hb)).mpr (by linarith)
  have pp : (0:ℝ)<p := by exact_mod_cast (show 0<p by omega)
  have qp : (0:ℝ)<q := by exact_mod_cast (show 0<q by omega)
  refine ⟨Real.log (((a:ℝ)+1)/a)/Real.log p,div_pos (Real.log_pos A) hp',?_,?_⟩
  · apply Real.log_injOn_pos (Real.rpow_pos_of_pos pp _) (zero_lt_one.trans A)
    rw [Real.log_rpow pp]; field_simp [hp'.ne']
  · apply Real.log_injOn_pos (Real.rpow_pos_of_pos qp _) (zero_lt_one.trans B)
    rw [Real.log_rpow qp]
    rw [div_eq_div_iff hp'.ne' (Real.log_pos A).ne'] at eq
    field_simp [hp'.ne']
    linarith
end OddRay
namespace OddRay
theorem log_ratio_of_ties {p q a b ε : ℝ} (hp : 1<p) (hq : 0<q) (ha : 0<a) (hb : 0<b)
    (ep : p^ε=(a+1)/a) (eq : q^ε=(b+1)/b) :
    Real.log (1+b⁻¹) = (Real.log q / Real.log p)*Real.log (1+a⁻¹) := by
  have hp0 : 0<p := by linarith
  have x : 1+a⁻¹ = (a+1)/a := by field_simp
  have y : 1+b⁻¹ = (b+1)/b := by field_simp
  rw [x,y,←ep,←eq,Real.log_rpow hq,Real.log_rpow hp0]
  field_simp [(Real.log_pos hp).ne']

end OddRay
namespace OddRay
open A705 OMA.S_oeis_a000705

theorem irrational_prime_slope {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p≠q) :
    Irrational (Real.log p / Real.log q) := by
  rintro ⟨c,hc⟩
  have hP := Real.log_pos (show (1:ℝ) < p by exact_mod_cast hp.one_lt)
  have hQ := Real.log_pos (show (1:ℝ) < q by exact_mod_cast hq.one_lt)
  rw [Rat.cast_def,div_eq_div_iff (by exact_mod_cast c.den_nz) hQ.ne'] at hc
  apply prime_log_nonintegral hp hq hne c.den_pos
  refine ⟨c.num,?_⟩
  field_simp [hP.ne',hQ.ne']
  linarith only [hc]

end OddRay

/-- The valuation-minor consequence of the six exponentials theorem.
The odd prime q supplies one independent coordinate. On removing it,
the valuation vectors of two other rational inputs have rank at most one. -/
def H1 : Prop :=
  ∀ (α : ℝ) (q r s : ℕ) (x y : ℚ), Irrational α → q.Prime → r.Prime → s.Prime →
    r ≠ q → s ≠ q → 0 < x → 0 < y → (∃ z : ℚ, (q:ℝ)^α = (z:ℝ)) →
    (∃ z : ℚ, (x:ℝ)^α = (z:ℝ)) → (∃ z : ℚ, (y:ℝ)^α = (z:ℝ)) →
    padicValRat r x * padicValRat s y = padicValRat r y * padicValRat s x

/-- A finite range of reduced directions for the two least primes.
The odd multiples of the given direction can be arbitrarily large. -/
def H2 : Prop :=
  ∀ a b u v : ℕ, 0 < b → b < a → 0 < u → 0 < v → v ≤ 2*b+1 →
    v ≤ 10^100 → (2*a+1)*v = (2*b+1)*u → ∀ ε : ℝ,
    (2:ℝ)^ε = ((a:ℝ)+1)/a → (3:ℝ)^ε ≠ ((b:ℝ)+1)/b

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-383878.lean by @JamesSlash, adapting proofs/Erdos977.erdos_977.variants.schinzel.lean by @sebastianbachmaier.
open Polynomial

namespace OMAmo383878




lemma maxPF_mem {n : ℕ} (h : 1 < n) : (n.primeFactors.sup id) ∈ n.primeFactors := by
  have hne : n.primeFactors.Nonempty := Nat.nonempty_primeFactors.2 h
  obtain ⟨x, hx, hx'⟩ := Finset.exists_mem_eq_sup n.primeFactors hne id
  rw [hx']
  exact hx

lemma prime_maxPF (n : ℕ) (h : 1 < n) : ((n.primeFactors.sup id)).Prime :=
  (Nat.mem_primeFactors.1 (maxPF_mem h)).1

lemma maxPF_dvd {n : ℕ} (h : 1 < n) : (n.primeFactors.sup id) ∣ n :=
  (Nat.mem_primeFactors.1 (maxPF_mem h)).2.1

lemma le_maxPF {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) (hpn : p ∣ n) : p ≤ (n.primeFactors.sup id) :=
  Finset.le_sup (f := id) (Nat.mem_primeFactors.2 ⟨hp, hpn, hn⟩)

lemma P_lemma (a : ℤ) (ha : 2 ≤ |a|) (m q : ℕ) (hm : 0 < m) (hq : q.Prime) (hq2 : q ≠ 2)
    (hqm : q ∣ m) (hqd : (q : ℤ) ∣ eval a (cyclotomic m ℤ)) :
    (∀ t, t.Prime → t ∣ m → t ≤ q) ∧ ¬ ((q : ℤ) ^ 2 ∣ eval a (cyclotomic m ℤ)) := by
  haveI := Fact.mk hq
  obtain ⟨s, m', hm'q, hmeq⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm.ne' q hq.one_lt.ne'
  have hm'0 : m' ≠ 0 := by rintro rfl; simp at hmeq; omega
  haveI : NeZero (m' : ZMod q) := ⟨by rw [Ne, ZMod.natCast_eq_zero_iff]; exact hm'q⟩
  have hroot : IsRoot (cyclotomic (q ^ s * m') (ZMod q)) (a : ZMod q) := by
    rw [IsRoot.def, ← hmeq]
    have := cyclotomic.eval_apply a m (Int.castRingHom (ZMod q))
    simp only [eq_intCast] at this
    rw [this, ZMod.intCast_zmod_eq_zero_iff_dvd]; exact hqd
  have hprim : IsPrimitiveRoot (a : ZMod q) m' :=
    (isRoot_cyclotomic_prime_pow_mul_iff_of_charP).1 hroot
  have ha0 : (a : ZMod q) ≠ 0 := hprim.ne_zero hm'0
  have hdvd : m' ∣ q - 1 := by
    rw [hprim.eq_orderOf]; exact ZMod.orderOf_dvd_card_sub_one ha0
  have hm'le : m' ≤ q - 1 := Nat.le_of_dvd (by have := hq.two_le; omega) hdvd
  refine ⟨fun t ht htm => ?_, ?_⟩
  · rw [hmeq] at htm
    rcases (Nat.Prime.dvd_mul ht).1 htm with h | h
    · exact le_of_eq ((Nat.prime_dvd_prime_iff_eq ht hq).1 (ht.dvd_of_dvd_pow h))
    · have := Nat.le_of_dvd (Nat.pos_of_ne_zero hm'0) h; omega
  · have hs : s ≠ 0 := by
      rintro rfl; simp at hmeq; exact hm'q (hmeq ▸ hqm)
    have hmd : m = (q ^ (s - 1) * m') * q := by
      rw [hmeq]
      obtain ⟨s', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs
      simp [pow_succ]; ring
    have hdpos : 0 < q ^ (s - 1) * m' := by
      have := hq.pos; positivity
    have hb1 : (q : ℤ) ∣ a ^ (q ^ (s - 1) * m') - 1 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [mul_comm, pow_mul, hprim.pow_eq_one, one_pow, sub_self]
    obtain ⟨c, hc⟩ := hb1
    have hbne : a ^ (q ^ (s - 1) * m') - 1 ≠ 0 := by
      intro h0
      have h2 : |a ^ (q ^ (s - 1) * m')| = |a| ^ (q ^ (s - 1) * m') := abs_pow _ _
      have h3 : (2:ℤ) ≤ |a| ^ (q ^ (s - 1) * m') :=
        le_trans ha (le_self_pow₀ (by linarith) hdpos.ne')
      rw [show a ^ (q ^ (s - 1) * m') = 1 by linarith] at h2
      simp at h2; linarith
    have hdiv : (a ^ (q ^ (s - 1) * m') - 1) * eval a (cyclotomic m ℤ) ∣
        (a ^ (q ^ (s - 1) * m')) ^ q - 1 := by
      have hmem : q ^ (s - 1) * m' ∈ m.properDivisors := by
        rw [Nat.mem_properDivisors]; refine ⟨⟨q, hmd⟩, ?_⟩
        rw [hmd]; have := hq.two_le
        nlinarith
      have := eval_dvd (x := a) (X_pow_sub_one_mul_cyclotomic_dvd_X_pow_sub_one_of_dvd ℤ hmem)
      rw [← pow_mul, ← hmd]
      simpa [eval_mul, eval_sub, eval_pow, eval_X, eval_one] using this
    have hS : eval a (cyclotomic m ℤ) ∣ ∑ i ∈ Finset.range q, (a ^ (q ^ (s - 1) * m')) ^ i := by
      have hgeom : (a ^ (q ^ (s - 1) * m')) ^ q - 1 = (a ^ (q ^ (s - 1) * m') - 1) *
          ∑ i ∈ Finset.range q, (a ^ (q ^ (s - 1) * m')) ^ i := by
        rw [← geom_sum_mul]; ring
      rw [hgeom] at hdiv
      exact (mul_dvd_mul_iff_left hbne).1 hdiv
    have key := odd_sq_dvd_geom_sum₂_sub (R := ℤ) 1 c (hq.odd_of_ne_two hq2)
    simp only [one_pow, mul_one] at key
    rw [show (1:ℤ) + q * c = a ^ (q ^ (s - 1) * m') by linarith] at key
    intro hsq
    have h3 : (q:ℤ) ^ 2 ∣ (q : ℤ) := by
      have := (dvd_sub (hsq.trans hS) key)
      simpa using this
    have h4 : q ^ 2 ∣ q := by exact_mod_cast h3
    have := Nat.le_of_dvd hq.pos h4
    have := hq.two_le
    nlinarith

lemma le_of_prime_factors (N n e : ℕ) (hN : 1 < N) (hn : 0 < n)
    (h : ∀ q, q.Prime → q ∣ N → q ∣ n ∧ (∀ t, t.Prime → t ∣ n → t ≤ q) ∧ N.factorization q ≤ e) :
    N ≤ ((n.primeFactors.sup id)) ^ e := by
  obtain ⟨q, hq, hqN⟩ := Nat.exists_prime_and_dvd hN.ne'
  obtain ⟨hqn, hqmax, hqe⟩ := h q hq hqN
  have huniq : ∀ {d : ℕ}, d.Prime → d ∣ N → d = q := by
    intro d hd hdN
    obtain ⟨hdn, hdmax, _⟩ := h d hd hdN
    exact le_antisymm (hqmax _ hd hdn) (hdmax _ hq hqn)
  have hNe := Nat.eq_prime_pow_of_unique_prime_dvd (by omega) huniq
  have hf : N.factorization q = N.primeFactorsList.length := by
    conv_lhs => rw [hNe]
    simp [hq.factorization_pow]
  rw [hNe, ← hf]
  calc q ^ N.factorization q ≤ q ^ e := Nat.pow_le_pow_right hq.pos hqe
    _ ≤ _ := Nat.pow_le_pow_left (le_maxPF hn.ne' hq hqn) e

lemma norm_cyclotomic_le (m : ℕ) (hm : 0 < m) (Y : ℂ) :
    ‖eval Y (cyclotomic m ℂ)‖ ≤ (‖Y‖ + 1) ^ Nat.totient m := by
  have hζ := Complex.isPrimitiveRoot_exp m hm.ne'
  rw [cyclotomic_eq_prod_X_sub_primitiveRoots hζ, eval_prod, norm_prod,
    ← Complex.card_primitiveRoots m, ← Finset.prod_const]
  apply Finset.prod_le_prod (fun _ _ => norm_nonneg _)
  intro μ hμ
  rw [mem_primitiveRoots hm] at hμ
  simp only [eval_sub, eval_X, eval_C]
  calc ‖Y - μ‖ ≤ ‖Y‖ + ‖μ‖ := norm_sub_le _ _
    _ = ‖Y‖ + 1 := by rw [hμ.norm'_eq_one hm.ne']

lemma norm_cyclotomic_ge (m : ℕ) (hm : 0 < m) (Y : ℂ) (hY : 1 ≤ ‖Y‖) :
    (‖Y‖ - 1) ^ Nat.totient m ≤ ‖eval Y (cyclotomic m ℂ)‖ := by
  have hζ := Complex.isPrimitiveRoot_exp m hm.ne'
  rw [cyclotomic_eq_prod_X_sub_primitiveRoots hζ, eval_prod, norm_prod,
    ← Complex.card_primitiveRoots m, ← Finset.prod_const]
  apply Finset.prod_le_prod (fun _ _ => sub_nonneg.2 hY)
  intro μ hμ
  rw [mem_primitiveRoots hm] at hμ
  simp only [eval_sub, eval_X, eval_C]
  calc ‖Y‖ - 1 = ‖Y‖ - ‖μ‖ := by rw [hμ.norm'_eq_one hm.ne']
    _ ≤ ‖Y - μ‖ := norm_sub_norm_le _ _

lemma eval_cyclotomic_mul_pow (R : Type*) [CommRing R] (r : ℕ) (hr : r.Prime) (a : ℕ)
    (har : r ∣ a) : ∀ (t : ℕ) (z : R),
    eval z (cyclotomic (a * r ^ t) R) = eval (z ^ (r ^ t)) (cyclotomic a R)
  | 0, z => by simp
  | t + 1, z => by
    rw [pow_succ, ← mul_assoc, ← cyclotomic_expand_eq_cyclotomic hr (dvd_mul_of_dvd_left har _),
      expand_eval, eval_cyclotomic_mul_pow R r hr a har t, ← pow_mul]
    congr 2; ring

lemma lower_bound (r s m : ℕ) (hr : r.Prime) (hs : 1 ≤ s) (hm : 0 < m) (hrm : ¬ r ∣ m)
    (z : ℂ) (hz : 1 ≤ ‖z‖) :
    ((‖z‖ ^ (r ^ (s - 1))) ^ r - 1) ^ Nat.totient m ≤
      ‖eval z (cyclotomic (r ^ s * m) ℂ)‖ * (‖z‖ ^ (r ^ (s - 1)) + 1) ^ Nat.totient m := by
  have hk : r ^ s * m = (m * r) * r ^ (s - 1) := by
    obtain ⟨s', rfl⟩ := Nat.exists_eq_add_of_le' hs
    simp [pow_succ]; ring
  have h1 : eval z (cyclotomic (r ^ s * m) ℂ) =
      eval (z ^ (r ^ (s - 1))) (cyclotomic (m * r) ℂ) := by
    rw [hk, eval_cyclotomic_mul_pow ℂ r hr (m * r) (dvd_mul_left r m)]
  have h2 : eval (z ^ (r ^ (s - 1))) (cyclotomic (m * r) ℂ) *
      eval (z ^ (r ^ (s - 1))) (cyclotomic m ℂ) =
      eval ((z ^ (r ^ (s - 1))) ^ r) (cyclotomic m ℂ) := by
    rw [← eval_mul, ← cyclotomic_expand_eq_cyclotomic_mul hr hrm, expand_eval]
  have hy : ‖z ^ (r ^ (s - 1))‖ = ‖z‖ ^ (r ^ (s - 1)) := norm_pow _ _
  have hy1 : 1 ≤ ‖z ^ (r ^ (s - 1))‖ := hy ▸ one_le_pow₀ hz
  have h3 := norm_cyclotomic_ge m hm ((z ^ (r ^ (s - 1))) ^ r)
    (by rw [norm_pow]; exact one_le_pow₀ hy1)
  have h4 := norm_cyclotomic_le m hm (z ^ (r ^ (s - 1)))
  rw [norm_pow, hy] at h3
  rw [hy] at h4
  rw [h1]
  calc _ ≤ ‖eval ((z ^ (r ^ (s - 1))) ^ r) (cyclotomic m ℂ)‖ := h3
    _ = ‖eval (z ^ (r ^ (s - 1))) (cyclotomic (m * r) ℂ)‖ *
        ‖eval (z ^ (r ^ (s - 1))) (cyclotomic m ℂ)‖ := by rw [← h2, norm_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left h4 (norm_nonneg _)

lemma pow_ineq (u A c r : ℝ) (φ : ℕ) (hφ : φ ≠ 0) (hu : 0 < u + 1) (hc : 0 ≤ c)
    (hA : c * (u + 1) < A) (hr : r ≤ c ^ φ) : r * (u + 1) ^ φ < A ^ φ := by
  calc r * (u + 1) ^ φ ≤ c ^ φ * (u + 1) ^ φ := mul_le_mul_of_nonneg_right hr (pow_pos hu _).le
    _ = (c * (u + 1)) ^ φ := (mul_pow _ _ _).symm
    _ < A ^ φ := pow_lt_pow_left₀ hA (by positivity) hφ

lemma grow (u : ℝ) (hu : 14 / 5 ≤ u) : ∀ r : ℕ, 3 ≤ r → (r : ℝ) * (u + 1) < u ^ r - 1 := by
  intro r hr
  induction r, hr using Nat.le_induction with
  | base =>
    have h2 : 14 / 5 * u ≤ u * u := mul_le_mul_of_nonneg_right hu (by linarith)
    have h3 : 14 / 5 * (u * u) ≤ u * (u * u) := mul_le_mul_of_nonneg_right hu (by positivity)
    push_cast
    nlinarith
  | succ r hr ih =>
    have hu0 : 0 < u := by linarith
    have h1 := mul_lt_mul_of_pos_left ih hu0
    push_cast
    rw [pow_succ]
    have : (3:ℝ) ≤ r := by exact_mod_cast hr
    have h2 : (0:ℝ) ≤ (u + 1) * (u * r - r - 1) := mul_nonneg (by linarith) (by nlinarith)
    nlinarith

lemma grow3 : ∀ r : ℕ, 4 ≤ r → 3 * r + 1 < 2 ^ r := by
  intro r hr
  induction r, hr using Nat.le_induction with
  | base => norm_num
  | succ r hr ih => rw [pow_succ]; omega

lemma totient_ge_two (m : ℕ) (hm : 3 ≤ m) : 2 ≤ Nat.totient m := by
  have h1 := Nat.totient_even (by omega : 2 < m)
  have h2 : 0 < Nat.totient m := Nat.totient_pos.2 (by omega)
  obtain ⟨t, ht⟩ := h1
  omega

lemma conclude (X u A r : ℝ) (φ : ℕ) (hu : 0 < u + 1) (LB : A ^ φ ≤ X * (u + 1) ^ φ)
    (key : r * (u + 1) ^ φ < A ^ φ) : r < X :=
  lt_of_mul_lt_mul_right (lt_of_lt_of_le key LB) (pow_pos hu _).le

lemma cyc_two_complex (n : ℕ) :
    ‖eval (2:ℂ) (cyclotomic n ℂ)‖ = ((eval (2:ℤ) (cyclotomic n ℤ)).natAbs : ℝ) := by
  have := cyclotomic.eval_apply (2:ℤ) n (Int.castRingHom ℂ)
  simp only [eq_intCast, Int.cast_ofNat] at this
  rw [this, Complex.norm_intCast, Nat.cast_natAbs, Int.cast_abs]

lemma zsigmondy (n : ℕ) (hn : 7 ≤ n) : ∃ q, q.Prime ∧ orderOf (2 : ZMod q) = n := by
  have hN1 : 1 < (eval (2:ℤ) (cyclotomic n ℤ)).natAbs := by
    have := sub_one_lt_natAbs_cyclotomic_eval (n := n) (q := 2) (by omega) (by norm_num)
    simpa using this
  have hodd : ¬ (2:ℤ) ∣ eval (2:ℤ) (cyclotomic n ℤ) := by
    have h := sub_dvd_eval_sub (2:ℤ) 0 (cyclotomic n ℤ)
    rw [← coeff_zero_eq_eval_zero, cyclotomic_coeff_zero ℤ (by omega)] at h
    intro h2
    have := dvd_sub h2 h
    norm_num at this
  by_contra hcon
  push Not at hcon
  have hall : ∀ q, q.Prime → q ∣ (eval (2:ℤ) (cyclotomic n ℤ)).natAbs → q ∣ n := by
    intro q hq hqN
    by_contra hqn
    apply hcon q hq
    haveI := Fact.mk hq
    haveI : NeZero (n : ZMod q) := ⟨by rw [Ne, ZMod.natCast_eq_zero_iff]; exact hqn⟩
    have hroot : IsRoot (cyclotomic n (ZMod q)) (2 : ZMod q) := by
      rw [IsRoot.def]
      have := cyclotomic.eval_apply (2:ℤ) n (Int.castRingHom (ZMod q))
      simp only [eq_intCast, Int.cast_ofNat] at this
      rw [this, ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact Int.natCast_dvd.2 hqN
    exact ((isRoot_cyclotomic_iff).1 hroot).eq_orderOf.symm
  have hP : ∀ q, q.Prime → q ∣ (eval (2:ℤ) (cyclotomic n ℤ)).natAbs →
      q ∣ n ∧ (∀ t, t.Prime → t ∣ n → t ≤ q) ∧
        (eval (2:ℤ) (cyclotomic n ℤ)).natAbs.factorization q ≤ 1 := by
    intro q hq hqN
    have hqn := hall q hq hqN
    have hqΦ : (q:ℤ) ∣ eval (2:ℤ) (cyclotomic n ℤ) := Int.natCast_dvd.2 hqN
    have hq2 : q ≠ 2 := by rintro rfl; exact hodd (by exact_mod_cast hqΦ)
    obtain ⟨h1, h2⟩ := P_lemma 2 (by norm_num) n q (by omega) hq hq2 hqn hqΦ
    refine ⟨hqn, h1, ?_⟩
    by_contra hf
    push Not at hf
    apply h2
    have : q ^ 2 ∣ (eval (2:ℤ) (cyclotomic n ℤ)).natAbs :=
      (hq.pow_dvd_iff_le_factorization (by omega)).2 hf
    exact Int.natCast_dvd.2 (by exact_mod_cast this)
  have hle := le_of_prime_factors _ n 1 hN1 (by omega) hP
  rw [pow_one] at hle
  obtain ⟨q0, hq0, hq0N⟩ := Nat.exists_prime_and_dvd hN1.ne'
  obtain ⟨hq0n, -, -⟩ := hP q0 hq0 hq0N
  have hq02 : q0 ≠ 2 := by
    rintro rfl; exact hodd (by exact_mod_cast (Int.natCast_dvd.2 hq0N))
  have hrp : ((n.primeFactors.sup id)).Prime := prime_maxPF n (by omega)
  have hr3 : 3 ≤ (n.primeFactors.sup id) := by
    have := le_maxPF (by omega) hq0 hq0n
    have := hq0.two_le
    omega
  set r := (n.primeFactors.sup id) with hr
  obtain ⟨s, m, hrm, hnm⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : n ≠ 0) r (by omega)
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · rw [h] at hnm; omega
    · exact h
  have hs : 1 ≤ s := by
    rcases Nat.eq_zero_or_pos s with h | h
    · exfalso
      have hrn : r ∣ n := hr ▸ maxPF_dvd (show 1 < n by omega)
      rw [h, pow_zero, one_mul] at hnm; rw [hnm] at hrn; exact hrm hrn
    · exact h
  have LB := lower_bound r s m hrp hs hm hrm (2:ℂ) (by norm_num)
  rw [← hnm, cyc_two_complex] at LB
  have h2n : ‖(2:ℂ)‖ = 2 := by norm_num
  rw [h2n] at LB
  have hφ : Nat.totient m ≠ 0 := (Nat.totient_pos.2 hm).ne'
  have hrR : (3:ℝ) ≤ r := by exact_mod_cast hr3
  have key : (r:ℝ) < ((eval (2:ℤ) (cyclotomic n ℤ)).natAbs : ℝ) := by
    apply conclude _ _ _ _ _ (by positivity) LB
    rcases (by omega : s = 1 ∨ 2 ≤ s) with hs1 | hs2
    · subst hs1
      simp only [Nat.sub_self, pow_zero, pow_one]
      rcases (by omega : r = 3 ∨ 4 ≤ r) with hr3' | hr4
      · have hm3 : 3 ≤ m := by rw [hr3', pow_one] at hnm; omega
        have hφ2 := totient_ge_two m hm3
        apply pow_ineq _ _ (23 / 10) _ _ hφ (by norm_num) (by norm_num)
        · rw [hr3']; norm_num
        · rw [hr3']
          calc ((3:ℕ):ℝ) ≤ (23/10) ^ 2 := by norm_num
            _ ≤ _ := pow_le_pow_right₀ (by norm_num) hφ2
      · apply pow_ineq _ _ r _ _ hφ (by norm_num) (by positivity)
        · have := grow3 r hr4
          have : ((3 * r + 1 : ℕ) : ℝ) < ((2 ^ r : ℕ) : ℝ) := by exact_mod_cast this
          push_cast at this
          linarith
        · exact le_self_pow₀ (by linarith) hφ
    · have hu : (14 / 5 : ℝ) ≤ 2 ^ (r ^ (s - 1)) := by
        have h1 : 3 ≤ r ^ (s - 1) :=
          le_trans hr3 (Nat.le_self_pow (by omega) r)
        calc (14 / 5 : ℝ) ≤ 2 ^ 3 := by norm_num
          _ ≤ _ := pow_le_pow_right₀ (by norm_num) h1
      apply pow_ineq _ _ r _ _ hφ (by positivity) (by positivity)
      · exact grow _ hu r hr3
      · exact le_self_pow₀ (by linarith) hφ
  have : ((eval (2:ℤ) (cyclotomic n ℤ)).natAbs : ℝ) ≤ r := by exact_mod_cast hle
  linarith


end OMAmo383878

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos889.erdos_889.variants.v1_eq_1_finite.R2.H2.lean Extended here to cover even bases as well.
namespace FreshPrimes
open Polynomial
private theorem power_cyclotomic_order {p n q : ℕ} (hn : 0 < n) (pq : q.Prime)
    (hd : q ∣ ((cyclotomic n ℤ).eval (p : ℤ)).natAbs) :
    orderOf (p : ZMod q) = n / q ^ n.factorization q ∧
      n / q ^ n.factorization q ∣ q - 1 := by
  let : Fact q.Prime := ⟨pq⟩
  have hr : IsRoot (cyclotomic n (ZMod q)) (Nat.castRingHom (ZMod q) p) := by
    have c : ((p : ℤ) : ZMod q) = ↑(Int.castRingHom (ZMod q) p) := by simp
    rw [IsRoot.def, ← map_cyclotomic_int n (ZMod q), eval_map, Nat.coe_castRingHom,
      ← Int.cast_natCast, c, eval₂_hom, Int.coe_castRingHom, ZMod.intCast_zmod_eq_zero_iff_dvd]
    apply Int.dvd_natAbs.1
    exact_mod_cast hd
  have hc : ¬q ∣ p := pq.coprime_iff_not_dvd.mp (coprime_of_root_cyclotomic hn hr).symm
  let m := n / q ^ n.factorization q
  let : NeZero (m : ZMod q) := NeZero.of_not_dvd _ (Nat.not_dvd_ordCompl pq hn.ne')
  have form : q ^ n.factorization q * m = n := Nat.ordProj_mul_ordCompl_eq_self n q
  have hr' : (cyclotomic (q ^ n.factorization q * m) (ZMod q)).IsRoot (p : ZMod q) := by
    rw [form]
    exact hr
  have eqn := (isRoot_cyclotomic_prime_pow_mul_iff_of_charP.mp hr').eq_orderOf
  refine ⟨eqn.symm, ?_⟩
  rw [show n / q ^ n.factorization q = orderOf (p : ZMod q) from eqn]
  exact ZMod.orderOf_dvd_card_sub_one (mt (CharP.cast_eq_zero_iff _ _ _).1 hc)

private theorem power_cyclotomic_div {p n d : ℕ} (hp : 1 ≤ p) (hd : d ∈ n.properDivisors) :
    (p ^ d - 1) * ((cyclotomic n ℤ).eval (p : ℤ)).natAbs ∣ p ^ n - 1 := by
  have h := eval_dvd (x := (p : ℤ))
    (X_pow_sub_one_mul_cyclotomic_dvd_X_pow_sub_one_of_dvd ℤ hd)
  simp only [eval_mul, eval_sub, eval_X_pow, eval_one] at h
  have castpow (k : ℕ) : (p : ℤ)^k - 1 = ((p^k-1 : ℕ) : ℤ) := by
    rw [Nat.cast_sub (Nat.one_le_pow _ _ hp), Nat.cast_pow, Nat.cast_one]
  have h' := Int.natAbs_dvd_natAbs.mpr h
  simpa only [castpow, Int.natAbs_mul, Int.natAbs_natCast] using h'

private theorem power_cyclotomic_no_square {p n q : ℕ} (hp : 3 ≤ p)
    (hn : 2 < n) (pq : q.Prime) (dn : q ∣ n)
    (hF : q ∣ ((cyclotomic n ℤ).eval (p : ℤ)).natAbs) :
    ¬ q^2 ∣ ((cyclotomic n ℤ).eval (p : ℤ)).natAbs := by
  let : Fact q.Prime := ⟨pq⟩
  let d := n / q
  let a := p^d
  have form : d*q=n := Nat.div_mul_cancel dn
  have dpos : 0 < d := Nat.div_pos (Nat.le_of_dvd (by omega) dn) pq.pos
  have apos : 1 < a := Nat.one_lt_pow dpos.ne' (by omega : 1 < p)
  have dmem : d ∈ n.properDivisors := Nat.mem_properDivisors.mpr
    ⟨⟨q,form.symm⟩, Nat.div_lt_self (by omega) pq.one_lt⟩
  have divF := power_cyclotomic_div (p := p) (by omega) dmem
  have power : a^q=p^n := by rw [show a = p ^ d by rfl, ← pow_mul, form]
  rw [← power] at divF
  change (a-1) * _ ∣ a^q-1 at divF
  obtain ⟨ordp,orddiv⟩ := power_cyclotomic_order (by omega) pq hF
  have total : q ^ n.factorization q * (n / q ^ n.factorization q) = n :=
    Nat.ordProj_mul_ordCompl_eq_self n q
  intro hs
  have div2 : (a-1)*q^2 ∣ a^q-1 := (Nat.mul_dvd_mul_left _ hs).trans divF
  by_cases qt : q=2
  · subst q
    have m1 : n / 2 ^ n.factorization 2 = 1 := Nat.dvd_one.mp orddiv
    rw [m1, mul_one] at total
    have ee : 2 ≤ n.factorization 2 := by
      by_contra! h
      interval_cases h' : n.factorization 2 <;> simp at total <;> omega
    obtain ⟨k,hk⟩ : ∃ k, n.factorization 2 = k+2 := ⟨_, (Nat.sub_add_cancel ee).symm⟩
    have dk : d = 2^k*2 := by rw [hk, pow_succ, pow_succ] at total; omega
    have ak : a = (p^(2^k))^2 := by change p^d = _; rw [dk,pow_mul]
    have neq : a^2-1=(a-1)*(a+1) := by
      have hh : a-1+1=a := by omega
      rw [← hh]
      simp only [Nat.add_sub_cancel]
      have e : (a-1+1)^2=(a-1)*(a-1+1+1)+1 := by ring
      omega
    rw [neq] at div2
    have ff := Nat.dvd_of_mul_dvd_mul_left (by omega : 0 < a-1) div2
    have oddp : Odd p := by
      by_contra hpEven
      have d2 : 2 ∣ p := (even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hpEven))
      have habs : ((cyclotomic n ℤ).eval (p:ℤ)).natAbs ∣ p^n-1 := by
        have dm : 1 ∈ n.properDivisors := Nat.mem_properDivisors.mpr ⟨one_dvd _,by omega⟩
        exact (dvd_mul_left _ _).trans (power_cyclotomic_div (p:=p) (by omega) dm)
      have e := hF.trans habs
      have f : 2 ∣ p^n := d2.trans (dvd_pow_self p (by omega))
      have pos : 0 < p^n := pow_pos (by omega) _
      omega
    obtain ⟨j,hj⟩ := oddp.pow (n:=2^k)
    rw [ak,hj] at ff
    obtain ⟨z,hz⟩ := ff
    have eh : (2*j+1)^2+1 = 4*(j*j+j)+2 := by ring
    omega

  · have md : orderOf (p : ZMod q) ∣ n := ⟨q^n.factorization q, by
      rw [ordp,mul_comm,total]⟩
    have ax : (a : ZMod q)^q = 1 := by
      rw [show a = p^d from rfl, Nat.cast_pow, ← pow_mul, form]
      exact orderOf_dvd_iff_pow_eq_one.mp md
    rw [ZMod.pow_card] at ax
    have hdiv : q ∣ a-1 := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      rw [Nat.cast_sub (by omega : 1 ≤ a), Nat.cast_one, ax, sub_self]
    have na : ¬ q ∣ a := by
      intro h
      have := (ZMod.natCast_eq_zero_iff _ _).mpr h
      rw [ax] at this
      exact one_ne_zero this
    have vv := padicValNat.pow_sub_pow (p:=q) (x:=a) (y:=1)
      (pq.odd_of_ne_two qt) apos hdiv na pq.ne_zero
    simp only [one_pow,padicValNat_self] at vv
    obtain ⟨u,hu⟩ := div2
    have hpos := Nat.one_lt_pow pq.ne_zero apos
    have u0 : u ≠ 0 := by intro e; rw [e,mul_zero] at hu; omega
    rw [hu, padicValNat.mul (Nat.mul_ne_zero (by omega) (pow_ne_zero _ pq.ne_zero)) u0,
      padicValNat.mul (by omega) (pow_ne_zero _ pq.ne_zero), padicValNat.pow,
      padicValNat_self] at vv
    omega

theorem power_primitive_prime {p n : ℕ} (hp : 3 ≤ p) (hn : 2 < n) :
    ∃ q : ℕ, q.Prime ∧ orderOf (p : ZMod q) = n := by
  let F := ((cyclotomic n ℤ).eval (p : ℤ)).natAbs
  have hF : 1 < F := lt_of_le_of_lt (by omega : 1 ≤ p-1)
    (sub_one_lt_natAbs_cyclotomic_eval (n:=n) (by omega) (by omega))
  by_contra miss
  have dividing {q : ℕ} (pq : q.Prime) (dv : q ∣ F) : q ∣ n := by
    by_contra nd
    have o := (power_cyclotomic_order (p:=p) (n:=n) (by omega) pq dv).1
    simp [Nat.factorization_eq_zero_of_not_dvd nd] at o
    exact miss ⟨q,pq,o⟩
  have lesser {q s : ℕ} (pq : q.Prime) (ps : s.Prime) (hq : q ∣ F)
      (hs : s ∣ F) (ne : s ≠ q) : s < q := by
    have hd := dividing ps hs
    have form := Nat.ordProj_mul_ordCompl_eq_self n q
    change q^n.factorization q * (n/q^n.factorization q)=n at form
    rw [← form] at hd
    rcases ps.dvd_mul.mp hd with h | h
    · exact (ne ((Nat.prime_dvd_prime_iff_eq ps pq).mp (ps.dvd_of_dvd_pow h))).elim
    · have hlt := Nat.le_of_dvd (by have := pq.one_lt; omega : 0 < q-1)
        (h.trans (power_cyclotomic_order (p:=p) (n:=n) (by omega) pq hq).2)
      omega
  obtain ⟨q,pq,hq⟩ := Nat.exists_prime_and_dvd (n:=F) (by omega)
  have fpow := Nat.eq_prime_pow_of_unique_prime_dvd (by omega : F ≠ 0) (p:=q) (by
    intro s ps hs
    by_contra ne
    have h := lesser pq ps hq hs ne
    have h' := lesser ps pq hs hq (Ne.symm ne)
    omega)
  have dn := dividing pq hq
  have tdiv := Nat.totient_dvd_of_dvd dn
  rw [Nat.totient_prime pq] at tdiv
  have tle := Nat.le_of_dvd (Nat.totient_pos.mpr (by omega : 0 < n)) tdiv
  have qF : q < F := calc
    q ≤ 2^(q-1) := by have h : q-1 < 2^(q-1) := Nat.lt_two_pow_self; omega
    _ ≤ (p-1)^n.totient := by gcongr <;> omega
    _ < F := sub_one_pow_totient_lt_natAbs_cyclotomic_eval (by omega) (by omega)
  have len : 2 ≤ F.primeFactorsList.length := by
    by_contra! h
    interval_cases he : F.primeFactorsList.length <;> simp at fpow <;> omega
  apply power_cyclotomic_no_square hp hn pq dn hq
  change q^2 ∣ F
  conv_rhs => rw [fpow]
  exact pow_dvd_pow q len

theorem power_primitive_plus {p k : ℕ} (hp : 3 ≤ p) (hk : 1 < k) :
    ∃ q : ℕ, q.Prime ∧ orderOf (p : ZMod q) = 2*k ∧ 2*k < q ∧ q ∣ p^k+1 := by
  obtain ⟨q,pq,eqo⟩ := power_primitive_prime hp (n:=2*k) (by omega)
  let : Fact q.Prime := ⟨pq⟩
  have eq1 := pow_orderOf_eq_one (p : ZMod q)
  rw [eqo] at eq1
  have p0 : (p : ZMod q) ≠ 0 := by
    intro h
    rw [h, zero_pow (by omega : 2*k ≠ 0)] at eq1
    exact zero_ne_one eq1
  have dl := ZMod.orderOf_dvd_card_sub_one p0
  rw [eqo] at dl
  have small := Nat.le_of_dvd (by have := pq.one_lt; omega : 0 < q-1) dl
  refine ⟨q,pq,eqo,by omega,?_⟩
  have sq1 : ((p : ZMod q)^k)^2 = 1 := by rw [← pow_mul,Nat.mul_comm k 2]; exact eq1
  rcases sq_eq_one_iff.mp sq1 with bad | good
  · have dk := orderOf_dvd_of_pow_eq_one bad
    rw [eqo] at dk
    have := Nat.le_of_dvd (by omega : 0 < k) dk
    omega
  · apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [Nat.cast_add,Nat.cast_one,Nat.cast_pow,good,neg_add_cancel]


end FreshPrimes

namespace FreshPrimes

theorem large_order {x k : ℕ} (hx : 1 < x) (hk : 7≤k) :
    ∃ q : ℕ, q.Prime ∧ orderOf (x : ZMod q) = k := by
  by_cases h : x=2
  · subst x; exact OMAmo383878.zsigmondy k hk
  · exact power_primitive_prime (by omega) (by omega)

/-- A primitive prime at exponent k prevents every prime in x^k-1
from already dividing x^h-1 for a smaller positive exponent. -/
theorem minus_order {x k h : ℕ} (hx : 1 < x) (hh : 0 < h) (hk : h < k)
    (ord : ∃ q : ℕ, q.Prime ∧ orderOf (x : ZMod q) = k)
    (inc : ∀ r : ℕ, r.Prime → r ∣ x^k-1 → r ∣ x^h-1) : False := by
  obtain ⟨q,hq,o⟩ := ord
  let : Fact q.Prime := ⟨hq⟩
  have eq1 := pow_orderOf_eq_one (x:ZMod q)
  rw [o] at eq1
  have dv (t : ℕ) : q ∣ x^t-1 ↔ (x:ZMod q)^t=1 := by
    rw [←ZMod.natCast_eq_zero_iff, Nat.cast_sub (Nat.one_le_pow _ _ (by omega)),Nat.cast_one,Nat.cast_pow,sub_eq_zero]
  have small := orderOf_dvd_of_pow_eq_one ((dv h).mp (inc q hq ((dv k).mpr eq1)))
  rw [o] at small
  exact hk.not_ge (Nat.le_of_dvd hh small)

/-- The corresponding argument uses order 2k for x^k+1. -/
theorem plus_order {x k h : ℕ} (hh : 0 < h) (hk : h < k)
    (ord : ∃ q : ℕ, q.Prime ∧ orderOf (x : ZMod q) = 2*k)
    (inc : ∀ r : ℕ, r.Prime → r ∣ x^k+1 → r ∣ x^h+1) : False := by
  obtain ⟨q,hq,o⟩ := ord
  let : Fact q.Prime := ⟨hq⟩
  have eq1 := pow_orderOf_eq_one (x:ZMod q)
  rw [o] at eq1
  have sq : ((x:ZMod q)^k)^2=1 := by rw [←pow_mul,mul_comm k];exact eq1
  have neg : (x:ZMod q)^k = -1 := (sq_eq_one_iff.mp sq).resolve_left (by
    intro e
    have d := orderOf_dvd_of_pow_eq_one e
    rw [o] at d
    have := Nat.le_of_dvd (hh.trans hk) d
    omega)
  have dv (t : ℕ) : q ∣ x^t+1 ↔ (x:ZMod q)^t = -1 := by
    rw [←ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_pow,Nat.cast_one,eq_neg_iff_add_eq_zero]
  have e := (dv h).mp (inc q hq ((dv k).mpr neg))
  have eh : (x:ZMod q)^(2*h)=1 := by rw [mul_comm,pow_mul,e];ring
  have d := orderOf_dvd_of_pow_eq_one eh
  rw [o] at d
  have := Nat.le_of_dvd (by omega : 0 < 2*h) d
  omega

theorem shared_minus {x k h : ℕ} (hx : 1 < x) (hh : 0 < h) (hk : h < k)
    (inc : ∀ r : ℕ, r.Prime → r ∣ x^k-1 → r ∣ x^h-1) : k=2 ∧ h=1 := by
  by_contra! bad
  have hk3 : 3≤k := by omega
  by_cases x3 : 3≤x
  · exact minus_order hx hh hk (power_primitive_prime x3 hk3) inc
  have x2 : x=2 := by omega
  subst x
  by_cases big : 7≤k
  · exact minus_order (by decide) hh hk (OMAmo383878.zsigmondy k big) inc
  have check : ∀ k ∈ Finset.Icc 3 6, ∀ h ∈ Finset.Icc 1 (k-1),
      ∃ r ∈ Finset.range 32, Nat.Prime r ∧ r ∣ 2^k-1 ∧ ¬ r ∣ 2^h-1 := by decide
  obtain ⟨r,-,hr,hd,hn⟩ := check k (Finset.mem_Icc.mpr ⟨hk3,by omega⟩) h
    (Finset.mem_Icc.mpr ⟨hh,by omega⟩)
  exact hn (inc r hr hd)

theorem shared_plus {x k h : ℕ} (hx : 1 < x) (hh : 0 < h) (hk : h < k)
    (inc : ∀ r : ℕ, r.Prime → r ∣ x^k+1 → r ∣ x^h+1) : x=2 ∧ k=3 ∧ h=1 := by
  by_contra! bad
  by_cases x3 : 3≤x
  · exact plus_order hh hk (power_primitive_prime x3 (by omega)) inc
  have x2 : x=2 := by omega
  subst x
  by_cases big : 7≤2*k
  · exact plus_order hh hk (OMAmo383878.zsigmondy _ big) inc
  have check : ∀ k ∈ Finset.Icc 2 3, ∀ h ∈ Finset.Icc 1 (k-1),
      (k=3 ∧ h=1) ∨ ∃ r ∈ Finset.range 8, Nat.Prime r ∧ r ∣ 2^k+1 ∧ ¬ r ∣ 2^h+1 := by decide
  rcases check k (Finset.mem_Icc.mpr ⟨by omega,by omega⟩) h (Finset.mem_Icc.mpr ⟨hh,by omega⟩)
    with good | ⟨r,-,hr,hd,hn⟩
  · exact (bad rfl good.1) good.2
  · exact hn (inc r hr hd)
end FreshPrimes

namespace UnitNeighbors

theorem coordinate (r : ℕ) (hr : r.Prime) {n : ℕ} (hn : 0 < n) :
    (padicValRat r (((n:ℚ)+1)/n):ℚ) =
      ((n+1).factorization r:ℚ) - (n.factorization r:ℚ) := by
  let : Fact r.Prime := ⟨hr⟩
  rw [←Nat.cast_add_one]
  simp only [padicValRat.div (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)) (Nat.cast_ne_zero.mpr hn.ne'),
    padicValRat.of_nat,Int.cast_sub,Int.cast_natCast,Nat.factorization_def _ hr]

theorem two_weight {n : ℕ} (hn : 0 < n) :
    0 < (n.factorization 2+(n+1).factorization 2) ∧
    (padicValRat 2 (((n:ℚ)+1)/n):ℚ) =
      if 2 ∣ n then -((n.factorization 2+(n+1).factorization 2):ℚ) else ((n.factorization 2+(n+1).factorization 2):ℚ) := by
  rw [coordinate 2 Nat.prime_two hn]
  by_cases h : 2 ∣ n
  · have nh : ¬2 ∣ n+1 := by omega
    have pos := Nat.prime_two.factorization_pos_of_dvd hn.ne' h
    simp [h,Nat.factorization_eq_zero_of_not_dvd nh,pos]
  · have h' : 2 ∣ n+1 := by omega
    have pos := Nat.prime_two.factorization_pos_of_dvd (Nat.succ_ne_zero n) h'
    simp [h,Nat.factorization_eq_zero_of_not_dvd h,pos]

theorem separate_signs {a b c d : ℕ} (left : a=0 ∨ b=0) (right : c=0 ∨ d=0)
    (e : (a:ℚ)-b=c-d) : a=c ∧ b=d := by
  have e' : a+d=c+b := by exact_mod_cast (show (a:ℚ)+d=c+b by linarith)
  omega

theorem exponents_outside (rank : H1) {α : ℝ} (irr : Irrational α) {q : ℕ} (hq : q.Prime) (qt : 2 < q)
    (qrat : ∃ z : ℚ, (q:ℝ)^α=(z:ℝ)) {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (rn : ∃ z : ℚ, (((n:ℝ)+1)/n)^α=(z:ℝ)) (rm : ∃ z : ℚ, (((m:ℝ)+1)/m)^α=(z:ℝ))
    (par : (2 ∣ n) ↔ (2 ∣ m)) {r : ℕ} (hr : r.Prime) (rq : r≠q) :
    (n.factorization 2+(n+1).factorization 2) * (m+1).factorization r = (m.factorization 2+(m+1).factorization 2) * (n+1).factorization r ∧
    (n.factorization 2+(n+1).factorization 2) * m.factorization r = (m.factorization 2+(m+1).factorization 2) * n.factorization r := by
  have ratcast (t : ℕ) (hrat : ∃ z : ℚ, (((t:ℝ)+1)/t)^α=(z:ℝ)) :
      ∃ z : ℚ, ((((t:ℚ)+1)/t:ℚ):ℝ)^α=(z:ℝ) := by push_cast; exact hrat
  have h := rank α q 2 r _ _ irr hq Nat.prime_two hr qt.ne rq
    (div_pos (show (0:ℚ) < n+1 by positivity) (by exact_mod_cast hn))
    (div_pos (show (0:ℚ) < m+1 by positivity) (by exact_mod_cast hm)) qrat (ratcast n rn) (ratcast m rm)
  have det := congrArg (fun z : ℤ => (z:ℚ)) h
  push_cast at det
  rw [(two_weight hn).2,(two_weight hm).2,coordinate _ hr hn,coordinate _ hr hm] at det
  have eq : (((n.factorization 2+(n+1).factorization 2) * (m+1).factorization r:ℕ):ℚ) - ((n.factorization 2+(n+1).factorization 2) * m.factorization r:ℕ) =
      ((m.factorization 2+(m+1).factorization 2) * (n+1).factorization r:ℕ) - ((m.factorization 2+(m+1).factorization 2) * n.factorization r:ℕ) := by
    push_cast
    by_cases h : 2 ∣ n
    · rw [if_pos h,if_pos (par.mp h)] at det
      linarith only [det]
    · rw [if_neg h,if_neg (fun e => h (par.mpr e))] at det
      linarith only [det]
  have dis (k w : ℕ) : w*(k+1).factorization r=0 ∨ w*k.factorization r=0 := by
    by_cases h : r ∣ k
    · have no : ¬r ∣ k+1 := fun e => hr.not_dvd_one ((Nat.dvd_add_iff_right h).mpr e)
      simp [Nat.factorization_eq_zero_of_not_dvd no]
    · simp [Nat.factorization_eq_zero_of_not_dvd h]
  exact separate_signs (dis m _) (dis n _) eq
end UnitNeighbors

namespace UnitNeighbors
open FreshPrimes

theorem common_powers {x y s t : ℕ} (hx : 0 < x) (hxy : x < y) (hs : 0 < s) (ht : 0 < t)
    (e : y^s = x^t) : ∃ z h k : ℕ, 1 < z ∧ 0 < h ∧ h < k ∧ x=z^h ∧ y=z^k := by
  obtain ⟨z,ez,ey⟩ := Nat.exists_eq_pow_of_pow_eq_pow (Or.inl ht.ne') e.symm
  let g := t.gcd s
  let h := s/g
  let k := t/g
  have hm : 0 < h := Nat.div_pos (Nat.le_of_dvd hs (Nat.gcd_dvd_right t s))
    (Nat.gcd_pos_of_pos_left s ht)
  have xz : x=z^h := ez
  have yz : y=z^k := ey
  have zpos : 0 < z := by
    by_contra! bad
    rw [Nat.eq_zero_of_le_zero bad,zero_pow hm.ne'] at xz
    omega
  have zgt : 1 < z := by
    by_contra! bad
    have eq : z=1 := by omega
    rw [eq,one_pow] at xz yz
    omega
  refine ⟨z,h,k,zgt,hm,?_,xz,yz⟩
  by_contra! bad
  have le := Nat.pow_le_pow_right zpos bad
  omega

theorem flags_pair (rank : H1) {α : ℝ} (irr : Irrational α) {q : ℕ} (hq : q.Prime) (qt : 2 < q)
    (qr : ∃ z : ℚ, (q:ℝ)^α=(z:ℝ)) {n m : ℕ} (hn : 0 < n) (nm : n < m)
    (rn : ∃ z : ℚ, (((n:ℝ)+1)/n)^α=(z:ℝ)) (rm : ∃ z : ℚ, (((m:ℝ)+1)/m)^α=(z:ℝ))
    (par : (2 ∣ n) ↔ (2 ∣ m)) (qd : (q ∣ n) ↔ (q ∣ m))
    (qn : ¬q ∣ n → (q ∣ n+1 ↔ q ∣ m+1)) : n=2 ∧ m=8 := by
  have hm := hn.trans nm
  have rule := fun {r} (hr : Nat.Prime r) (rq : r ≠ q) =>
    exponents_outside rank irr hq qt qr hn hm rn rm par hr rq
  have wn := (two_weight hn).1
  have wm := (two_weight hm).1
  have eqpow {x y : ℕ} (hx : 0 < x) (hy : 0 < y) (qx : ¬q ∣ x) (qy : ¬q ∣ y)
      (hh : ∀ r : ℕ, r.Prime → r≠q → (n.factorization 2+(n+1).factorization 2) * y.factorization r = (m.factorization 2+(m+1).factorization 2) * x.factorization r) :
      y^((n.factorization 2+(n+1).factorization 2)) = x^((m.factorization 2+(m+1).factorization 2)) := by
    apply Nat.factorization_inj (pow_ne_zero _ hy.ne') (pow_ne_zero _ hx.ne')
    ext r
    rw [Nat.factorization_pow,Nat.factorization_pow,Finsupp.smul_apply,Finsupp.smul_apply]
    change (n.factorization 2+(n+1).factorization 2) * y.factorization r = (m.factorization 2+(m+1).factorization 2) * x.factorization r
    by_cases rp : r.Prime
    · by_cases e : r=q
      · subst r; simp [Nat.factorization_eq_zero_of_not_dvd qx,Nat.factorization_eq_zero_of_not_dvd qy]
      · exact hh r rp e
    · simp [Nat.factorization_eq_zero_of_not_prime _ rp]
  have support {x y : ℕ} (hy : 0 < y) (hx : 0 < x) (qdiv : q ∣ y → q ∣ x)
      (hh : ∀ r : ℕ, r.Prime → r≠q → (n.factorization 2+(n+1).factorization 2) * y.factorization r = (m.factorization 2+(m+1).factorization 2) * x.factorization r)
      (r : ℕ) (hr : r.Prime) (hyD : r ∣ y) : r ∣ x := by
    by_cases e : r=q
    · subst r;exact qdiv hyD
    by_contra hxD
    have h := hh r hr e
    rw [Nat.factorization_eq_zero_of_not_dvd hxD,mul_zero] at h
    exact (Nat.mul_pos wn (hr.factorization_pos_of_dvd hy.ne' hyD)).ne' h
  by_cases d : q ∣ n
  · have dm := qd.mp d
    have nc (j : ℕ) (h : q ∣ j) : ¬q ∣ j+1 :=
      fun e => hq.not_dvd_one ((Nat.dvd_add_iff_right h).mpr e)
    have ep := eqpow (Nat.succ_pos n) (Nat.succ_pos m) (nc n d) (nc m dm) (fun _ hr h => (rule hr h).1)
    obtain ⟨z,h,k,hz,hh,hk,ex,ey⟩ := common_powers (Nat.succ_pos n) (by omega : n+1 < m+1) wn wm ep
    have sub := support hm hn (fun _ => d) (fun _ hr h => (rule hr h).2)
    have inc (r : ℕ) (hr : r.Prime) (dv : r ∣ z^k-1) : r ∣ z^h-1 := by
      simpa only [←ex,←ey,Nat.add_sub_cancel,Nat.succ_sub_one] using sub r hr (by simpa only [←ey,Nat.add_sub_cancel] using dv)
    obtain ⟨rfl,rfl⟩ := shared_minus hz hh hk inc
    simp only [pow_one] at ex
    subst z
    have sq : m=n*(n+2) := by nlinarith only [ey]
    have w : (m.factorization 2+(m+1).factorization 2)=2*(n.factorization 2+(n+1).factorization 2) := by
      apply Nat.pow_right_injective (a:=n+1) (by omega)
      have congr := congrArg (fun x : ℕ => x^(n.factorization 2+(n+1).factorization 2)) ey
      exact ep.symm.trans (congr.trans (pow_mul (n+1) 2 _).symm)
    have nnq : ¬q ∣ n+2 := by
      intro e
      have div2 := (Nat.dvd_add_iff_right d).mpr e
      exact (Nat.le_of_dvd (by decide : 0 < 2) div2).not_gt qt
    have divides : n+2 ∣ n := by
      apply (Nat.factorization_le_iff_dvd (by omega) hn.ne').mp
      intro r
      by_cases rp : r.Prime
      · by_cases e : r=q
        · subst r; simp [Nat.factorization_eq_zero_of_not_dvd nnq]
        · have rel := (rule rp e).2
          have fac : m.factorization r = n.factorization r+(n+2).factorization r := by
            rw [sq,Nat.factorization_mul hn.ne' (by omega),Finsupp.add_apply]
          rw [fac] at rel
          have rel' : (n.factorization 2+(n+1).factorization 2) * (n.factorization r+(n+2).factorization r) =
              (n.factorization 2+(n+1).factorization 2) * (n.factorization r+n.factorization r) := by
            calc
              _ = (m.factorization 2+(m+1).factorization 2) * n.factorization r := rel
              _ = _ := by rw [w]; ring
          have eq := Nat.eq_of_mul_eq_mul_left wn rel'
          omega
      · simp [Nat.factorization_eq_zero_of_not_prime _ rp]
    have := Nat.le_of_dvd hn divides
    omega
  · have dm : ¬q ∣ m := fun e => d (qd.mpr e)
    have ep := eqpow hn hm d dm (fun _ hr h => (rule hr h).2)
    obtain ⟨z,h,k,hz,hh,hk,ex,ey⟩ := common_powers hn nm wn wm ep
    have inc (r : ℕ) (hr : r.Prime) (dv : r ∣ z^k+1) : r ∣ z^h+1 := by
      rw [←ex];rw [←ey] at dv
      exact support (Nat.succ_pos m) (Nat.succ_pos n) (qn d).mpr (fun _ hp ne => (rule hp ne).1) r hr dv
    obtain ⟨rfl,rfl,rfl⟩ := shared_plus hz hh hk inc
    exact ⟨by simpa using ex,by simpa using ey⟩
end UnitNeighbors

-- Earlier fixed-level uniqueness argument: Left to Solve desk note 1236065.
namespace UnitNeighbors
theorem prime_power_of_slope {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    (q:ℝ)^(Real.log p/Real.log q) = p := by
  have hp' : (0:ℝ)<p := by exact_mod_cast hp.pos
  have hq' : (0:ℝ)<q := by exact_mod_cast hq.pos
  have lq := Real.log_pos (show (1:ℝ)<q by exact_mod_cast hq.one_lt)
  apply Real.log_injOn_pos (Real.rpow_pos_of_pos hq' _) hp'
  rw [Real.log_rpow hq'];field_simp

theorem level_image {p q a b : ℕ} {ε : ℝ} (hp : p.Prime) (hq : q.Prime)
    (ep : (p:ℝ)^ε=((a:ℝ)+1)/a) (eq : (q:ℝ)^ε=((b:ℝ)+1)/b) :
    (((b:ℝ)+1)/b)^(Real.log p/Real.log q)=((a:ℝ)+1)/a := by
  have hq' : (0:ℝ)<q := by exact_mod_cast hq.pos
  rw [←eq,←ep,←Real.rpow_mul hq'.le,mul_comm ε,Real.rpow_mul hq'.le,prime_power_of_slope hp hq]

/-- Fixed positive multiplicities cannot participate in two different
ordered prime pairs. At an actual collision q, a second larger prime s
and (b+1)/b would supply three independent valuations: q, s and 2. -/
theorem unique_larger_prime (rank : H1) {p q r s a b : ℕ} {ε δ : ℝ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (hpq : p < q) (hrs : r < s)
    (ha : 0 < a) (hb : 0 < b) (ep : (p:ℝ)^ε=((a:ℝ)+1)/a) (eq : (q:ℝ)^ε=((b:ℝ)+1)/b)
    (er : (r:ℝ)^δ=((a:ℝ)+1)/a) (es : (s:ℝ)^δ=((b:ℝ)+1)/b) : q=s := by
  by_contra ne
  let α := Real.log p / Real.log q
  have irr : Irrational α := OddRay.irrational_prime_slope hp hq hpq.ne
  have pos : (1:ℝ)<((b:ℝ)+1)/b := (one_lt_div (by exact_mod_cast hb)).mpr (by linarith)
  have equal : α=Real.log r/Real.log s := by
    apply (Real.rpow_right_inj (zero_lt_one.trans pos) pos.ne').mp
    exact (level_image hp hq ep eq).trans (level_image hr hs er es).symm
  have sp : (s:ℝ)^α = r := by rw [equal,prime_power_of_slope hr hs]
  have qr : ∃ z : ℚ, (q:ℝ)^α=(z:ℝ) := ⟨p,by simpa [α] using prime_power_of_slope hp hq⟩
  have xr : ∃ z : ℚ, ((((b:ℚ)+1)/b:ℚ):ℝ)^α=(z:ℝ) := ⟨((a:ℚ)+1)/a,by push_cast;exact level_image hp hq ep eq⟩
  have sr : ∃ z : ℚ, ((s:ℚ):ℝ)^α=(z:ℝ) := ⟨r,by simpa using sp⟩
  have ot : 2 < q := hp.two_le.trans_lt hpq
  have st : 2 < s := hr.two_le.trans_lt hrs
  have det := rank α q 2 s (((b:ℚ)+1)/b) (s:ℚ) irr hq Nat.prime_two hs ot.ne (Ne.symm ne)
    (div_pos (by positivity) (by exact_mod_cast hb)) (by exact_mod_cast hs.pos) qr xr sr
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact s.Prime := ⟨hs⟩
  have z : padicValRat 2 (s:ℚ)=0 := by simp [padicValNat_primes st.ne]
  rw [padicValRat.self hs.one_lt,z,mul_one,zero_mul] at det
  have cast := congrArg (fun i : ℤ => (i:ℚ)) det
  rw [(two_weight hb).2] at cast
  have hpos := (two_weight hb).1
  have nz : (((b.factorization 2+(b+1).factorization 2:ℕ):ℚ))≠0 := by exact_mod_cast hpos.ne'
  split at cast
  · exact (neg_ne_zero.mpr nz) (by simpa only [Nat.cast_add,Int.cast_zero] using cast)
  · exact nz (by simpa only [Nat.cast_add,Int.cast_zero] using cast)
end UnitNeighbors

namespace UnitNeighbors
/-- Six choices of parity and divisibility by q, plus the single exceptional
level 8. This bounds the number of rational neighboring powers independently
of both the irrational exponent and the odd prime in its domain. -/
theorem seven_levels (rank : H1) {α : ℝ} (irr : Irrational α) {q : ℕ} (hq : q.Prime)
    (qt : 2 < q) (qr : ∃ z : ℚ, (q:ℝ)^α=(z:ℝ)) :
    ∃ S : Finset ℕ, S.card ≤ 7 ∧ ∀ n : ℕ, 0 < n →
      (∃ z : ℚ, (((n:ℝ)+1)/n)^α=(z:ℝ)) → n ∈ S := by
  classical
  let label (n : ℕ) : Fin 7 := ⟨if n=8 then 6 else
    (if 2 ∣ n then 3 else 0)+(if q ∣ n then 0 else if q ∣ n+1 then 1 else 2),by
      split <;> (try split) <;> (try split) <;> (try split) <;> decide⟩
  let P (n : ℕ) := 0 < n ∧ ∃ z : ℚ, (((n:ℝ)+1)/n)^α=(z:ℝ)
  have distinct {n m : ℕ} (hn : P n) (hm : P m) (nm : n < m) (eq : label n = label m) : False := by
    have d := congrArg Fin.val eq
    simp only [label] at d
    have flags : m ≠ 8 ∧ (2 ∣ n ↔ 2 ∣ m) ∧ (q ∣ n ↔ q ∣ m) ∧
        (¬q ∣ n → (q ∣ n+1 ↔ q ∣ m+1)) := by
      repeat' split at d
      all_goals omega
    obtain ⟨_,bad⟩ := flags_pair rank irr hq qt qr hn.1 nm hn.2 hm.2 flags.2.1 flags.2.2.1 flags.2.2.2
    exact flags.1 bad
  let pick (c : Fin 7) := if h : ∃ n : ℕ, P n ∧ label n=c then h.choose else 0
  refine ⟨Finset.univ.image pick,(Finset.card_image_le.trans (by simp)),?_⟩
  intro n hn hrat
  have existsN : ∃ i : ℕ, P i ∧ label i=label n := ⟨n,⟨hn,hrat⟩,rfl⟩
  have prop : P (pick (label n)) ∧ label (pick (label n))=label n := by
    simp only [pick,dif_pos existsN]
    exact existsN.choose_spec
  apply Finset.mem_image.mpr
  refine ⟨label n,Finset.mem_univ _,?_⟩
  rcases lt_trichotomy (pick (label n)) n with lt | eq | gt
  · exact (distinct prop.1 ⟨hn,hrat⟩ lt prop.2).elim
  · exact eq
  · exact (distinct ⟨hn,hrat⟩ prop.1 gt prop.2.symm).elim
end UnitNeighbors

namespace UnitNeighbors
open OddRay

/-- Every other larger prime admits a separating integer-power witness at
these multiplicities. The two witnesses may depend on the prime pair. -/
theorem other_prime_cut (rank : H1) {p q a b : ℕ} {ε : ℝ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (ha : 0 < a) (hb : 0 < b) (he : 0 < ε)
    (ep : (p:ℝ)^ε=((a:ℝ)+1)/a) (eq : (q:ℝ)^ε=((b:ℝ)+1)/b)
    (r s : ℕ) (hr : r.Prime) (hs : s.Prime) (hrs : r < s) (hne : r≠p ∨ s≠q) :
    ∃ i j : ℕ, (r^i < s^j ∧ (b+1)^j*a^i < (a+1)^i*b^j) ∨
      (s^j < r^i ∧ (a+1)^i*b^j < (b+1)^j*a^i) := by
  apply cut_of_unequal hr.one_lt hs.one_lt ha hb
  intro e
  obtain ⟨δ,-,er,es⟩ := ties_of_equal_slopes hr.one_lt hs.one_lt ha hb e
  have primes := unique_larger_prime rank hp hq hr hs hpq hrs ha hb ep eq er es
  subst s
  have eδ := (Real.rpow_right_inj (by exact_mod_cast hq.pos) (by exact_mod_cast hq.ne_one)).mp (eq.trans es.symm)
  subst δ
  have pr : p=r := by exact_mod_cast (Real.rpow_left_inj (Nat.cast_nonneg _) (Nat.cast_nonneg _) he.ne').mp (ep.trans er.symm)
  exact (hne.resolve_right (by simp)) pr.symm
end UnitNeighbors

namespace UnitNeighbors
open OddRay

theorem first_pair_level_two {p q a : ℕ} {ε : ℝ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (ha : 0 < a) (he : 0 < ε) (ep : (p:ℝ)^ε=((a:ℝ)+1)/a)
    (eq : (q:ℝ)^ε=((2:ℝ)+1)/2) (three : q=3) : False := by
  subst q
  have p2 : p=2 := by have := hp.two_le;omega
  subst p
  obtain ⟨_,l,u⟩ := necessary_power_window (p:=2) (q:=3) (b:=2) (by decide)
    (by decide) ha (by decide) he ep eq
  have a4 : 4 ≤ a := by
    by_contra! tiny
    have le := Nat.pow_le_pow_right (by decide : 0 < 2) (show a≤3 by omega)
    norm_num at l le
    omega
  have le := Nat.pow_le_pow_right (by decide : 0 < 2) (show 9≤2*a+1 by omega)
  norm_num at le u
  omega

theorem same_flags_impossible (rank : H1) {p q a b i j : ℕ} {ε δ : ℝ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (ha : 0 < a) (hb : 0 < b) (hi : 0 < i) (hj : 0 < j) (he : 0 < ε) (hd : 0 < δ)
    (ep : (p:ℝ)^ε=((a:ℝ)+1)/a) (eq : (q:ℝ)^ε=((b:ℝ)+1)/b)
    (er : (p:ℝ)^δ=((i:ℝ)+1)/i) (es : (q:ℝ)^δ=((j:ℝ)+1)/j)
    (lt : b < j) (par : 2 ∣ b ↔ 2 ∣ j) (qn : q ∣ b ↔ q ∣ j)
    (qn' : ¬q ∣ b → (q ∣ b+1 ↔ q ∣ j+1)) : False := by
  let α := Real.log p/Real.log q
  have irr : Irrational α := irrational_prime_slope hp hq hpq.ne
  have qr : ∃ z : ℚ, (q:ℝ)^α=(z:ℝ) := ⟨p,by simpa [α] using prime_power_of_slope hp hq⟩
  have rn : ∃ z : ℚ, (((b:ℝ)+1)/b)^α=(z:ℝ) := ⟨((a:ℚ)+1)/a,by push_cast;exact level_image hp hq ep eq⟩
  have rm : ∃ z : ℚ, (((j:ℝ)+1)/j)^α=(z:ℝ) := ⟨((i:ℚ)+1)/i,by push_cast;exact level_image hp hq er es⟩
  have qt := hp.two_le.trans_lt hpq
  obtain ⟨rfl,rfl⟩ := flags_pair rank irr hq qt qr hb lt rn rm par qn qn'
  by_cases q3 : q=3
  · exact first_pair_level_two hp hq hpq ha he ep eq q3
  · have imp := (exponents_outside rank irr hq qt qr hb hj rn rm par Nat.prime_three (Ne.symm q3)).1
    norm_num [Nat.factorization_def] at imp
    have v9 : padicValNat 3 9=2 := by
      let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      rw [show 9=3^2 by decide,padicValNat.pow,padicValNat_self] <;> decide
    have v8 : padicValNat 2 8=3 := by
      let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      rw [show 8=2^3 by decide,padicValNat.pow,padicValNat_self] <;> decide
    rw [v9,v8,padicValNat.eq_zero_of_not_dvd (by decide : ¬2 ∣ 9)] at imp
    omega

theorem six_collision_levels (rank : H1) {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q) :
    ∃ S : Finset ℕ, S.card ≤ 6 ∧ ∀ a b : ℕ, 0 < a → 0 < b → ∀ ε : ℝ, 0 < ε →
        (p:ℝ)^ε=((a:ℝ)+1)/a → (q:ℝ)^ε=((b:ℝ)+1)/b → b ∈ S := by
  classical
  let α := Real.log p/Real.log q
  have irr : Irrational α := irrational_prime_slope hp hq hpq.ne
  have qr : ∃ z : ℚ, (q:ℝ)^α=(z:ℝ) := ⟨p,by simpa [α] using prime_power_of_slope hp hq⟩
  obtain ⟨U,-,hU⟩ := seven_levels rank irr hq (hp.two_le.trans_lt hpq) qr
  let P (b : ℕ) := ∃ a : ℕ, 0 < a ∧ 0 < b ∧ ∃ ε : ℝ, 0 < ε ∧
    (p:ℝ)^ε=((a:ℝ)+1)/a ∧ (q:ℝ)^ε=((b:ℝ)+1)/b
  let S := U.filter P
  let c (b : ℕ) : Fin 6 := ⟨(if 2 ∣ b then 3 else 0)+(if q ∣ b then 0 else if q ∣ b+1 then 1 else 2),by
    split <;> split <;> (try split) <;> decide⟩
  have diff {b j : ℕ} (hbS : b ∈ S) (hjS : j ∈ S) (lt : b < j) (e : c b = c j) : False := by
    obtain ⟨a,ha,hb,ε,he,ep,eq⟩ := (Finset.mem_filter.mp hbS).2
    obtain ⟨i,hi,hj,δ,hd,er,es⟩ := (Finset.mem_filter.mp hjS).2
    have same := congrArg Fin.val e
    simp only [c] at same
    apply same_flags_impossible rank hp hq hpq ha hb hi hj he hd ep eq er es lt
    all_goals repeat' split at same
    all_goals omega
  refine ⟨S,?_,?_⟩
  · have h := Finset.card_le_card_of_injOn (s:=S) (t:=Finset.univ) c (by simp [Set.MapsTo])
      (by intro b hb j hj e;rcases lt_trichotomy b j with lt | eq | gt
          · exact (diff hb hj lt e).elim
          · exact eq
          · exact (diff hj hb gt e.symm).elim)
    simpa using h
  · intro a b ha hb ε he ep eq
    apply Finset.mem_filter.mpr
    exact ⟨hU b hb ⟨((a:ℚ)+1)/a,by push_cast;exact level_image hp hq ep eq⟩,a,ha,hb,ε,he,ep,eq⟩
end UnitNeighbors

namespace UnitNeighbors
/-- The parity of an admissible level is already fixed once one knows
whether q divides its numerator. Opposite parities would cancel all
valuations outside q in a product of two positive powers of jumps. -/
theorem parity_of_numerators (rank : H1) {α : ℝ} (irr : Irrational α) {q : ℕ} (hq : q.Prime)
    (qt : 2 < q) (qr : ∃ z : ℚ, (q:ℝ)^α=(z:ℝ)) {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (rn : ∃ z : ℚ, (((n:ℝ)+1)/n)^α=(z:ℝ)) (rm : ∃ z : ℚ, (((m:ℝ)+1)/m)^α=(z:ℝ))
    (same : q ∣ n+1 ↔ q ∣ m+1) : (2 ∣ n) ↔ (2 ∣ m) := by
  classical
  by_contra parity
  let u := n.factorization 2+(n+1).factorization 2
  let v := m.factorization 2+(m+1).factorization 2
  have hu : 0 < u := (two_weight hn).1
  have hv : 0 < v := (two_weight hm).1
  let topProduct := (n+1)^v*(m+1)^u
  let botProduct := n^v*m^u
  have hX : 0 < topProduct := by dsimp [topProduct]; positivity
  have hY : 0 < botProduct := by dsimp [botProduct]; positivity
  have calcX (r : ℕ) : topProduct.factorization r=v*(n+1).factorization r+u*(m+1).factorization r := by
    simp [topProduct,Nat.factorization_mul,Nat.factorization_pow]
  have calcY (r : ℕ) : botProduct.factorization r=v*n.factorization r+u*m.factorization r := by
    simp [botProduct,Nat.factorization_mul (pow_ne_zero _ hn.ne') (pow_ne_zero _ hm.ne'),Nat.factorization_pow]
  have outside (r : ℕ) (hr : r.Prime) (rq : r≠q) : topProduct.factorization r=botProduct.factorization r := by
    have ratcast (t : ℕ) (hrat : ∃ z : ℚ, (((t:ℝ)+1)/t)^α=(z:ℝ)) :
        ∃ z : ℚ, ((((t:ℚ)+1)/t:ℚ):ℝ)^α=(z:ℝ) := by push_cast; exact hrat
    have d := rank α q 2 r _ _ irr hq Nat.prime_two hr qt.ne rq
      (div_pos (show (0:ℚ) < n+1 by positivity) (by exact_mod_cast hn))
      (div_pos (show (0:ℚ) < m+1 by positivity) (by exact_mod_cast hm)) qr (ratcast n rn) (ratcast m rm)
    have d' := congrArg (fun z : ℤ => (z:ℚ)) d
    push_cast at d'
    rw [(two_weight hn).2,(two_weight hm).2,coordinate _ hr hn,coordinate _ hr hm] at d'
    rw [calcX,calcY]
    dsimp [v,u]
    apply Nat.cast_injective (R:=ℚ)
    push_cast
    by_cases a : 2 ∣ n <;> by_cases b : 2 ∣ m
    · exact (parity ⟨fun _ => b,fun _ => a⟩).elim
    · rw [if_pos a,if_neg b] at d'
      linarith only [d']
    · rw [if_neg a,if_pos b] at d'
      linarith only [d']
    · exact (parity ⟨fun e => (a e).elim,fun e => (b e).elim⟩).elim
  by_cases d : q ∣ n+1
  · let midProduct := q^(u+v)*botProduct
    have hZ : 0 < midProduct := Nat.mul_pos (pow_pos hq.pos _) hY
    have div : midProduct ∣ topProduct := by
      apply (Nat.factorization_le_iff_dvd hZ.ne' hX.ne').mp
      intro r
      by_cases rp : r.Prime
      · rw [show midProduct=q^(u+v)*botProduct from rfl,Nat.factorization_mul (pow_ne_zero _ hq.ne_zero) hY.ne',
          Finsupp.add_apply,Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,hq.factorization]
        by_cases e : r=q
        · subst r
          have nd {k : ℕ} (hd : q ∣ k+1) : ¬q ∣ k := fun h => hq.not_dvd_one ((Nat.dvd_add_iff_right h).mpr hd)
          rw [Finsupp.single_eq_same,calcX,calcY,Nat.factorization_eq_zero_of_not_dvd (nd d),
            Nat.factorization_eq_zero_of_not_dvd (nd (same.mp d))]
          simp only [mul_one,mul_zero,zero_add,add_zero]
          have l := hq.factorization_pos_of_dvd (Nat.succ_ne_zero n) d
          have h := hq.factorization_pos_of_dvd (Nat.succ_ne_zero m) (same.mp d)
          nlinarith only [Nat.mul_le_mul_left v l,Nat.mul_le_mul_left u h]
        · simp [Finsupp.single_eq_of_ne e,outside r rp e]
      · simp [Nat.factorization_eq_zero_of_not_prime _ rp]
    have lower := Nat.le_of_dvd hX div
    have i := Nat.pow_le_pow_left (show n+1≤2*n by omega) v
    have j := Nat.pow_le_pow_left (show m+1≤2*m by omega) u
    have top : topProduct ≤ 2^(u+v)*botProduct := by
      calc
        _ ≤ (2*n)^v*(2*m)^u := Nat.mul_le_mul i j
        _ = _ := by dsimp [botProduct]; rw [mul_pow,mul_pow,pow_add]; ring
    have strict := Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left qt (by omega : u+v≠0)) hY
    exact (lt_of_le_of_lt top strict).not_ge lower
  · have dm : ¬q ∣ m+1 := fun e => d (same.mpr e)
    have div : topProduct ∣ botProduct := by
      apply (Nat.factorization_le_iff_dvd hX.ne' hY.ne').mp
      intro r
      by_cases rp : r.Prime
      · by_cases e : r=q
        · subst r; simp [calcX,Nat.factorization_eq_zero_of_not_dvd d,Nat.factorization_eq_zero_of_not_dvd dm]
        · exact (outside r rp e).le
      · simp [Nat.factorization_eq_zero_of_not_prime _ rp]
    have small := Nat.le_of_dvd hY div
    have large : botProduct < topProduct := Nat.mul_lt_mul_of_lt_of_le (Nat.pow_lt_pow_left (Nat.lt_succ_self n) hv.ne')
      (Nat.pow_le_pow_left (Nat.le_succ m) u) (pow_pos (Nat.succ_pos m) u)
    exact large.not_ge small
end UnitNeighbors

namespace UnitNeighbors
theorem opposite_exponents (rank : H1) {α : ℝ} (irr : Irrational α) {q : ℕ} (hq : q.Prime) (qt : 2 < q)
    (qrat : ∃ z : ℚ, (q:ℝ)^α=(z:ℝ)) {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (rn : ∃ z : ℚ, (((n:ℝ)+1)/n)^α=(z:ℝ)) (rm : ∃ z : ℚ, (((m:ℝ)+1)/m)^α=(z:ℝ))
    (par : ¬((2 ∣ n) ↔ (2 ∣ m))) {r : ℕ} (hr : r.Prime) (rq : r≠q) :
    (n.factorization 2+(n+1).factorization 2) * (m+1).factorization r = (m.factorization 2+(m+1).factorization 2) * n.factorization r ∧
    (n.factorization 2+(n+1).factorization 2) * m.factorization r = (m.factorization 2+(m+1).factorization 2) * (n+1).factorization r := by
  have ratcast (t : ℕ) (hrat : ∃ z : ℚ, (((t:ℝ)+1)/t)^α=(z:ℝ)) :
      ∃ z : ℚ, ((((t:ℚ)+1)/t:ℚ):ℝ)^α=(z:ℝ) := by push_cast; exact hrat
  have h := rank α q 2 r _ _ irr hq Nat.prime_two hr qt.ne rq
    (div_pos (show (0:ℚ) < n+1 by positivity) (by exact_mod_cast hn))
    (div_pos (show (0:ℚ) < m+1 by positivity) (by exact_mod_cast hm)) qrat (ratcast n rn) (ratcast m rm)
  have det := congrArg (fun z : ℤ => (z:ℚ)) h
  push_cast at det
  rw [(two_weight hn).2,(two_weight hm).2,coordinate _ hr hn,coordinate _ hr hm] at det
  have eq : (((n.factorization 2+(n+1).factorization 2) * (m+1).factorization r:ℕ):ℚ) - ((n.factorization 2+(n+1).factorization 2) * m.factorization r:ℕ) =
      ((m.factorization 2+(m+1).factorization 2) * n.factorization r:ℕ) - ((m.factorization 2+(m+1).factorization 2) * (n+1).factorization r:ℕ) := by
    push_cast
    by_cases h : 2 ∣ n
    · rw [if_pos h,if_neg (fun b => par ⟨fun _ => b,fun _ => h⟩)] at det
      linarith only [det]
    · rw [if_neg h,if_pos (by by_contra b;exact par ⟨fun e => (h e).elim,fun e => (b e).elim⟩)] at det
      linarith only [det]
  have dis (k w : ℕ) : w*(k+1).factorization r=0 ∨ w*k.factorization r=0 := by
    by_cases h : r ∣ k
    · have no : ¬r ∣ k+1 := fun e => hr.not_dvd_one ((Nat.dvd_add_iff_right h).mpr e)
      simp [Nat.factorization_eq_zero_of_not_dvd no]
    · simp [Nat.factorization_eq_zero_of_not_dvd h]
  exact separate_signs (dis m _) (dis n _).symm eq

theorem stripped_power {q x y u v : ℕ} (hx : 0 < x) (hy : 0 < y)
    (h : ∀ r : ℕ, r.Prime → r ≠ q → u*y.factorization r=v*x.factorization r) :
    (ordCompl[q] y)^u=(ordCompl[q] x)^v := by
  apply Nat.factorization_inj (pow_ne_zero _ (Nat.ordCompl_pos _ hy.ne').ne') (pow_ne_zero _ (Nat.ordCompl_pos _ hx.ne').ne')
  ext r
  rw [Nat.factorization_pow,Nat.factorization_pow,Finsupp.smul_apply,Finsupp.smul_apply,
    Nat.factorization_ordCompl,Nat.factorization_ordCompl]
  by_cases e : r=q
  · subst r;simp
  · rw [Finsupp.erase_ne e,Finsupp.erase_ne e]
    by_cases hr : r.Prime
    · exact h r hr e
    · simp [Nat.factorization_eq_zero_of_not_prime _ hr]

theorem consecutive_powers {n u v h : ℕ} (hn : 0 < n) (hh : 0 < h)
    (eu : n=u^h) (ev : n+1=v^h) : h=1 := by
  have uv : u < v := by
    by_contra! bad
    have := Nat.pow_le_pow_left bad h
    omega
  have hu : 0 < u := by by_contra! bad;rw [Nat.eq_zero_of_le_zero bad,zero_pow hh.ne'] at eu;omega
  have lower := OddRay.linear_growth uv h
  have dv : 1≤v-u := by omega
  have du := Nat.one_le_pow (h-1) u hu
  have h1 := Nat.mul_le_mul_left h dv
  have h2 := Nat.mul_le_mul_left (h*(v-u)) du
  simp only [mul_one] at h1 h2
  omega

theorem no_free_and_numerator (rank : H1) {α : ℝ} (irr : Irrational α) {q : ℕ} (hq : q.Prime)
    (qt : 2 < q) (qr : ∃ z : ℚ, (q:ℝ)^α=(z:ℝ)) {n m : ℕ} (hn : 2 ≤ n) (hm : 0 < m)
    (rn : ∃ z : ℚ, (((n:ℝ)+1)/n)^α=(z:ℝ)) (rm : ∃ z : ℚ, (((m:ℝ)+1)/m)^α=(z:ℝ))
    (nd : ¬q ∣ n) (nn : ¬q ∣ n+1) (md : q ∣ m+1) : False := by
  have nq : ¬q ∣ m := fun e => hq.not_dvd_one ((Nat.dvd_add_iff_right e).mpr md)
  let u := n.factorization 2+(n+1).factorization 2
  let v := m.factorization 2+(m+1).factorization 2
  have hn0 : 0 < n := by omega
  have hu : 0 < u := (two_weight hn0).1
  have hv : 0 < v := (two_weight hm).1
  have unstrip {k : ℕ} (nk : ¬q ∣ k) : ordCompl[q] k = k := by
    simp [Nat.factorization_eq_zero_of_not_dvd nk]
  let M := ordCompl[q] (m+1)
  have bound : q*M ≤ m+1 := by
    have pos := hq.factorization_pos_of_dvd (Nat.succ_ne_zero m) md
    have p : q ≤ q^(m+1).factorization q := Nat.le_self_pow pos.ne' _
    exact (Nat.mul_le_mul_right M p).trans_eq (Nat.ordProj_mul_ordCompl_eq_self (m+1) q)
  have small : M < m := by
    have hM : 0 < M := Nat.ordCompl_pos _ (Nat.succ_ne_zero _)
    by_contra! bad
    nlinarith only [bound,Nat.mul_le_mul (show 3≤q by omega) bad,hm]
  by_cases par : (2 ∣ n) ↔ (2 ∣ m)
  · have h := fun {r} (hr : r.Prime) (ne : r ≠ q) => exponents_outside rank irr hq qt qr hn0 hm rn rm par hr ne
    have e1 : M^u=(n+1)^v := by
      simpa only [unstrip nn] using stripped_power (Nat.succ_pos n) (Nat.succ_pos m) (fun _ hr ne => (h hr ne).1)
    have e2 : m^u=n^v := by
      simpa only [unstrip nd,unstrip nq] using stripped_power hn0 hm (fun _ hr ne => (h hr ne).2)
    have l := Nat.pow_lt_pow_left small hu.ne'
    have g := Nat.pow_lt_pow_left (Nat.lt_succ_self n) hv.ne'
    rw [e1,e2] at l
    exact g.not_gt l
  · have h := fun {r} (hr : r.Prime) (ne : r ≠ q) => opposite_exponents rank irr hq qt qr hn0 hm rn rm par hr ne
    have e1 : M^u=n^v := by
      simpa only [unstrip nd] using stripped_power hn0 (Nat.succ_pos m) (fun _ hr ne => (h hr ne).1)
    have e2 : m^u=(n+1)^v := by
      simpa only [unstrip nn,unstrip nq] using stripped_power (Nat.succ_pos n) hm (fun _ hr ne => (h hr ne).2)
    obtain ⟨x,mx,nx⟩ := Nat.exists_eq_pow_of_pow_eq_pow (Or.inl hu.ne') e1
    obtain ⟨y,my,ny⟩ := Nat.exists_eq_pow_of_pow_eq_pow (Or.inl hu.ne') e2
    have pos : 0 < u/(u.gcd v) := Nat.div_pos (Nat.le_of_dvd hu (Nat.gcd_dvd_left _ _)) (Nat.gcd_pos_of_pos_left _ hu)
    have one := consecutive_powers hn0 pos nx ny
    rw [one,pow_one] at nx ny
    let k := v/u.gcd v
    have hk : 0 < k := Nat.div_pos (Nat.le_of_dvd hv (Nat.gcd_dvd_right _ _)) (Nat.gcd_pos_of_pos_left _ hu)
    have em : m=(n+1)^k := by simpa only [←ny] using my
    have div : n^k ∣ m+1 := by
      have hM : M ∣ m+1 := Nat.ordCompl_dvd _ _
      simpa only [mx,←nx] using hM
    have n2 : n=2 := by
      have dv := (dvd_pow_self n hk.ne').trans div
      have eq := (ZMod.natCast_eq_zero_iff (m+1) n).mpr dv
      rw [em] at eq
      push_cast at eq
      simp only [ZMod.natCast_self,zero_add,one_pow] at eq
      have d2 : n ∣ 2 := (ZMod.natCast_eq_zero_iff 2 n).mp (by norm_num at eq ⊢;exact eq)
      have := Nat.le_of_dvd (by decide : 0 < 2) d2
      omega
    rw [n2] at em div
    change m=3^k at em
    rw [em] at md div
    have res (j : ℕ) : 3^j%8=1 ∨ 3^j%8=3 := by
      induction j with
      | zero => decide
      | succ j ih => rw [pow_succ,Nat.mul_mod];rcases ih with h|h <;> rw [h] <;> decide
    have ksmall : k≤2 := by
      by_contra! big
      have dx : 8 ∣ 3^k+1 := (pow_dvd_pow 2 (show 3≤k by omega)).trans div
      have z := Nat.mod_eq_zero_of_dvd dx
      have := res k
      omega
    interval_cases k
    · norm_num at md
      exact (hq.dvd_of_dvd_pow (show q ∣ 2^2 from md) |> Nat.le_of_dvd (by decide : 0 < 2)).not_gt qt
    · norm_num at div
end UnitNeighbors

namespace UnitGap

theorem exponential_gap {k : ℕ} (hk : 2≤k) : k < 3^(k-1) := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ j hj ih =>
    rw [show j+1-1=(j-1)+1 by omega,pow_succ]
    omega

/-- No power n^k with n at least three and k at least two divides
the preceding integer to (n+1)^k. -/
theorem no_power_divisor {n k : ℕ} (hn : 3≤n) (hk : 2≤k) :
    ¬n^k ∣ (n+1)^k-1 := by
  intro bad
  have nk : k≠0 := by omega
  have nn : n≠0 := by omega
  let N := (n+1)^k-1
  have lpow := Nat.one_lt_pow nk (show 1<n+1 by omega)
  have hN : N≠0 := by dsimp [N];omega
  have vbound (r : ℕ) (hr : r.Prime) : k*padicValNat r n ≤ padicValNat r N := by
    let : Fact r.Prime := ⟨hr⟩
    apply (padicValNat_dvd_iff_le hN).mp
    have div : r^(padicValNat r n) ∣ n := (padicValNat_dvd_iff_le nn).mpr le_rfl
    rw [Nat.mul_comm k,pow_mul]
    exact (pow_dvd_pow_of_dvd div k).trans bad
  by_cases odd : ∃ r : ℕ, r.Prime ∧ r≠2 ∧ r ∣ n
  · obtain ⟨r,hr,rt,rn⟩ := odd
    let : Fact r.Prime := ⟨hr⟩
    have nr : ¬r ∣ n+1 := fun d => hr.not_dvd_one ((Nat.dvd_add_iff_right rn).mpr d)
    have lte := padicValNat.pow_sub_pow (p:=r) (x:=n+1) (y:=1) (hr.odd_of_ne_two rt)
      (by omega) (by simpa using rn) nr nk
    simp only [one_pow,Nat.add_sub_cancel] at lte
    have v := vbound r hr
    change _ ≤ padicValNat r ((n+1)^k-1) at v
    rw [lte] at v
    have t := one_le_padicValNat_of_dvd nn rn
    have large : k-1 ≤ padicValNat r k := by
      have hs := Nat.mul_le_mul_left (k-1) t
      have eq : (k-1)*padicValNat r n+padicValNat r n=k*padicValNat r n := by
        rw [←Nat.succ_mul,show (k-1).succ=k by omega]
      omega
    have dv := (padicValNat_dvd_iff_le nk).mpr large
    have le := Nat.le_of_dvd (by omega : 0<k) dv
    have r3 : 3≤r := by have := hr.two_le;omega
    exact (lt_of_lt_of_le (exponential_gap hk) (Nat.pow_le_pow_left r3 _)).not_ge le
  · have eqpow := Nat.eq_prime_pow_of_unique_prime_dvd nn (p:=2) (by
      intro r hr rn
      by_contra ne
      exact odd ⟨r,hr,ne,rn⟩)
    have length : 2≤n.primeFactorsList.length := by
      by_contra! h
      interval_cases e : n.primeFactorsList.length <;> simp [e] at eqpow <;> omega
    have four : 4 ∣ n := by rw [eqpow];exact pow_dvd_pow 2 length
    let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have n2 : 2 ∣ n := (by decide : 2 ∣ 4).trans four
    have no : ¬2 ∣ n+1 := by omega
    have t : 2 ≤ padicValNat 2 n := (padicValNat_dvd_iff_le nn).mp four
    have z1 : padicValNat 2 (n+2)=1 := by
      apply le_antisymm
      · by_contra! high
        have ff : 4 ∣ n+2 := (padicValNat_dvd_iff_le (by omega : n+2≠0)).mpr high
        omega
      · exact one_le_padicValNat_of_dvd (by omega) (by omega)
    have twice : 2*k≠0 := by omega
    have ltE := padicValNat.pow_two_sub_one (x:=n+1) (by omega) no twice (even_two_mul k)
    have decomp : (n+1)^(2*k)-1 = N*((n+1)^k+1) := by
      rw [Nat.mul_comm 2 k,pow_mul]
      have e : N+1=(n+1)^k := Nat.sub_add_cancel (by omega)
      rw [←e]; ring_nf; omega
    have fac := padicValNat.mul (p:=2) hN (Nat.succ_ne_zero ((n+1)^k))
    have even : 2 ∣ (n+1)^k+1 := by
      have hj : Odd (n+1) := by exact Nat.not_even_iff_odd.mp (by simpa [even_iff_two_dvd] using no)
      obtain ⟨t,ht⟩ := hj.pow (n:=k)
      omega
    have one := one_le_padicValNat_of_dvd (Nat.succ_ne_zero _) even
    rw [decomp,fac,Nat.add_sub_cancel,padicValNat.mul (by decide : (2:ℕ)≠0) nk,padicValNat_self] at ltE
    change _ = padicValNat 2 (n+2) + _ + _ at ltE
    rw [z1] at ltE
    have v := vbound 2 Nat.prime_two
    have large : 2*(k-1) ≤ padicValNat 2 k := by
      have hs := Nat.mul_le_mul_left (k-1) t
      have eq : (k-1)*padicValNat 2 n+padicValNat 2 n=k*padicValNat 2 n := by
        rw [←Nat.succ_mul,show (k-1).succ=k by omega]
      omega
    have dvd := (padicValNat_dvd_iff_le nk).mpr large
    have le := Nat.le_of_dvd (by omega : 0<k) dvd
    rw [pow_mul] at le
    exact (lt_of_lt_of_le (exponential_gap hk) (Nat.pow_le_pow_left (by decide : 3≤2^2) _)).not_ge le
end UnitGap

namespace UnitNeighbors
/-- A level n at least three which is coprime to q on both sides is
the sole rational neighboring power for this irrational exponent. -/
theorem free_is_unique (rank : H1) {α : ℝ} (irr : Irrational α) {q : ℕ} (hq : q.Prime) (qt : 2 < q)
    (qr : ∃ z : ℚ, (q:ℝ)^α=(z:ℝ)) {n m : ℕ} (hn : 3 ≤ n) (hm : 0 < m)
    (rn : ∃ z : ℚ, (((n:ℝ)+1)/n)^α=(z:ℝ)) (rm : ∃ z : ℚ, (((m:ℝ)+1)/m)^α=(z:ℝ))
    (nd : ¬q ∣ n) (nn : ¬q ∣ n+1) : m=n := by
  by_cases md : q ∣ m+1
  · exact (no_free_and_numerator rank irr hq qt qr (by omega) hm rn rm nd nn md).elim
  have par := parity_of_numerators rank irr hq qt qr (by omega) hm rn rm ⟨fun e => (nn e).elim,fun e => (md e).elim⟩
  have h := fun {r} (hr : r.Prime) (ne : r ≠ q) => exponents_outside rank irr hq qt qr (by omega) hm rn rm par hr ne
  let u := n.factorization 2+(n+1).factorization 2
  let v := m.factorization 2+(m+1).factorization 2
  have hn0 : 0 < n := by omega
  have hu : 0 < u := (two_weight hn0).1
  have hv : 0 < v := (two_weight hm).1
  have unstrip {k : ℕ} (nk : ¬q ∣ k) : ordCompl[q] k = k := by
    simp [Nat.factorization_eq_zero_of_not_dvd nk]
  have e1 : (ordCompl[q] m)^u = n^v := by
    simpa only [unstrip nd] using stripped_power hn0 hm (fun _ hr ne => (h hr ne).2)
  have e2 : (m+1)^u=(n+1)^v := by
    simpa only [unstrip nn,unstrip md] using stripped_power (Nat.succ_pos n) (Nat.succ_pos m) (fun _ hr ne => (h hr ne).1)
  obtain ⟨x,mx,nx⟩ := Nat.exists_eq_pow_of_pow_eq_pow (Or.inl hu.ne') e1
  obtain ⟨y,my,ny⟩ := Nat.exists_eq_pow_of_pow_eq_pow (Or.inl hu.ne') e2
  have pos : 0 < u/(u.gcd v) := Nat.div_pos (Nat.le_of_dvd hu (Nat.gcd_dvd_left _ _)) (Nat.gcd_pos_of_pos_left _ hu)
  have one := consecutive_powers hn0 pos nx ny
  rw [one,pow_one] at nx ny
  let k := v/u.gcd v
  have hk : 0 < k := Nat.div_pos (Nat.le_of_dvd hv (Nat.gcd_dvd_right _ _)) (Nat.gcd_pos_of_pos_left _ hu)
  have em : m+1=(n+1)^k := by simpa only [←ny] using my
  have div : n^k ∣ (n+1)^k-1 := by
    rw [←em,Nat.add_sub_cancel]
    have d := Nat.ordCompl_dvd m q
    simpa only [mx,←nx] using d
  have k1 : k=1 := by by_contra! bad; exact UnitGap.no_power_divisor hn (by omega) div
  rw [k1,pow_one] at em
  omega
end UnitNeighbors

namespace UnitNeighbors
open OddRay

/-- In a double collision, either prime base must divide the product of
the two neighbors at each of its levels n at least three. -/
theorem divides_at_repeated_level (rank : H1) {p q a b i j : ℕ} {ε δ : ℝ}
    (hp : p.Prime) (hq : q.Prime) (ne : p≠q) (hb : 3 ≤ b) (hj : 0 < j) (diff : j ≠ b)
    (ep : (p:ℝ)^ε=((a:ℝ)+1)/a) (eq : (q:ℝ)^ε=((b:ℝ)+1)/b)
    (er : (p:ℝ)^δ=((i:ℝ)+1)/i) (es : (q:ℝ)^δ=((j:ℝ)+1)/j) : q ∣ b*(b+1) := by
  by_cases qt : q=2
  · subst q
    by_cases d : 2 ∣ b
    · exact d.trans (dvd_mul_right _ _)
    · exact (show 2 ∣ b+1 by omega).trans (dvd_mul_left _ _)
  have odd : 2 < q := by have := hq.two_le;omega
  let α := Real.log p/Real.log q
  have irr : Irrational α := irrational_prime_slope hp hq ne
  have qr : ∃ z : ℚ, (q:ℝ)^α=(z:ℝ) := ⟨p,by simpa [α] using prime_power_of_slope hp hq⟩
  have rn : ∃ z : ℚ, (((b:ℝ)+1)/b)^α=(z:ℝ) := ⟨((a:ℚ)+1)/a,by push_cast;exact level_image hp hq ep eq⟩
  have rm : ∃ z : ℚ, (((j:ℝ)+1)/j)^α=(z:ℝ) := ⟨((i:ℚ)+1)/i,by push_cast;exact level_image hp hq er es⟩
  by_contra miss
  exact diff (free_is_unique rank irr hq odd qr hb hj rn rm
    (fun d => miss (d.trans (dvd_mul_right _ _))) (fun d => miss (d.trans (dvd_mul_left _ _))))
end UnitNeighbors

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
  have ex := Nat.eq_prime_pow_of_unique_prime_dvd (ne_of_gt (by omega : 0<x))
    (p:=q) (fun {r} hr hd => (hxsm r hr hd).resolve_left (by rintro rfl; exact hodd hd))
  have ey := Nat.eq_prime_pow_of_unique_prime_dvd (ne_of_gt (by omega : 0<y))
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

theorem two_smooth_pairs {q a b : ℕ} (hq : q.Prime) (hqo : 2 < q)
    (hb : 2 ≤ b) (hba : b < a)
    (haS : ∀ r : ℕ, r.Prime → r ∣ a*(a+1) → r=2 ∨ r=q)
    (hbS : ∀ r : ℕ, r.Prime → r ∣ b*(b+1) → r=2 ∨ r=q) : q=3 ∧ a≤8 := by
  rcases smooth_pair hq hqo (by omega : 2≤a) haS with ⟨ha,i,hi⟩ | ⟨ha,i,hi⟩ | h
  · rcases smooth_pair hq hqo hb hbS with ⟨hb',j,hj⟩ | ⟨hb',j,hj⟩ | h
    · omega
    · have hgap : b+2=2^i := by omega
      have hble := neighboring_even_powers hj hgap
      omega
    · omega
  · rcases smooth_pair hq hqo hb hbS with ⟨hb',j,hj⟩ | ⟨hb',j,hj⟩ | h <;> omega
  · omega

end SmoothNeighbors



namespace UnitNeighbors
open OddRay

theorem other_flag (rank : H1) {p q a b i j : ℕ} {ε δ : ℝ}
    (hp : p.Prime) (hq : q.Prime) (pq : p < q) (ha : 0 < a) (hb : 2 ≤ b) (hi : 0 < i) (hj : 2 ≤ j)
    (he : 0 < ε) (hd : 0 < δ) (ep : (p:ℝ)^ε=((a:ℝ)+1)/a) (eq : (q:ℝ)^ε=((b:ℝ)+1)/b)
    (er : (p:ℝ)^δ=((i:ℝ)+1)/i) (es : (q:ℝ)^δ=((j:ℝ)+1)/j)
    (lt : b < j) (den : q ∣ b ↔ q ∣ j) : False := by
  let α := Real.log p/Real.log q
  have irr : Irrational α := irrational_prime_slope hp hq pq.ne
  have qr : ∃ z : ℚ, (q:ℝ)^α=(z:ℝ) := ⟨p,by simpa [α] using prime_power_of_slope hp hq⟩
  have rn : ∃ z : ℚ, (((b:ℝ)+1)/b)^α=(z:ℝ) := ⟨((a:ℚ)+1)/a,by push_cast;exact level_image hp hq ep eq⟩
  have rm : ∃ z : ℚ, (((j:ℝ)+1)/j)^α=(z:ℝ) := ⟨((i:ℚ)+1)/i,by push_cast;exact level_image hp hq er es⟩
  have qt := hp.two_le.trans_lt pq
  have cop {n : ℕ} (d : q ∣ n+1) : ¬q ∣ n := fun e => hq.not_dvd_one ((Nat.dvd_add_iff_right e).mpr d)
  have num : q ∣ b+1 ↔ q ∣ j+1 := by
    constructor
    · intro d
      by_contra nd
      exact no_free_and_numerator rank irr hq qt qr hj (by omega) rm rn (fun e => cop d (den.mpr e)) nd d
    · intro d
      by_contra nd
      exact no_free_and_numerator rank irr hq qt qr hb (by omega) rn rm (fun e => cop d (den.mp e)) nd d
  exact same_flags_impossible rank hp hq pq ha (by omega) hi (by omega) he hd ep eq er es lt
    (parity_of_numerators rank irr hq qt qr (by omega) (by omega) rn rm num) den (fun _ => num)

theorem supports_at_one (rank : H1) {q : ℕ} (hq : q.Prime) (qt : 2 < q) {α : ℝ} (irr : Irrational α)
    (qr : ∃ z : ℚ, (q:ℝ)^α=(z:ℝ)) (two : ∃ z : ℚ, (2:ℝ)^α=(z:ℝ)) {n : ℕ} (hn : 0 < n)
    (rn : ∃ z : ℚ, (((n:ℝ)+1)/n)^α=(z:ℝ)) (r : ℕ) (hr : r.Prime) (div : r ∣ n*(n+1)) :
    r=2 ∨ r=q := by
  by_contra! ne
  have d := rank α q 2 r 2 (((n:ℚ)+1)/n) irr hq Nat.prime_two hr qt.ne ne.2
    (by norm_num) (div_pos (by positivity) (by exact_mod_cast hn)) qr (by simpa using two) (by push_cast; exact rn)
  let : Fact r.Prime := ⟨hr⟩
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have v2 : padicValRat r (2:ℚ)=0 := by
    change padicValRat r ((2:ℕ):ℚ)=0
    rw [padicValRat.of_nat, padicValNat_primes ne.1]; rfl
  rw [show (2:ℚ)=((2:ℕ):ℚ) from rfl,padicValRat.self Nat.prime_two.one_lt,one_mul] at d
  simp only [Nat.cast_ofNat,v2,mul_zero] at d
  have h := coordinate r hr hn
  rw [d,Int.cast_zero] at h
  have same : (n+1).factorization r=n.factorization r := by exact_mod_cast (sub_eq_zero.mp h.symm)
  rcases hr.dvd_mul.mp div with a|b
  · have no : ¬r ∣ n+1 := fun h => hr.not_dvd_one ((Nat.dvd_add_iff_right a).mpr h)
    rw [Nat.factorization_eq_zero_of_not_dvd no] at same
    have := hr.factorization_pos_of_dvd hn.ne' a
    omega
  · have no : ¬r ∣ n := fun h => hr.not_dvd_one ((Nat.dvd_add_iff_right h).mpr b)
    rw [Nat.factorization_eq_zero_of_not_dvd no] at same
    exact (hr.factorization_pos_of_dvd (Nat.succ_ne_zero n) b).ne' same

theorem two_collision_levels (rank : H1) {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (pq : p < q) :
    ∃ S : Finset ℕ, S.card ≤ 2 ∧ ∀ a b : ℕ, 0 < a → 0 < b → ∀ ε : ℝ, 0 < ε →
        (p:ℝ)^ε=((a:ℝ)+1)/a → (q:ℝ)^ε=((b:ℝ)+1)/b → b ∈ S := by
  classical
  let P (b : ℕ) := ∃ a : ℕ, 0 < a ∧ 0 < b ∧ ∃ ε : ℝ, 0 < ε ∧ (p:ℝ)^ε=((a:ℝ)+1)/a ∧ (q:ℝ)^ε=((b:ℝ)+1)/b
  obtain ⟨U,-,all⟩ := six_collision_levels rank hp hq pq
  let S := U.filter P
  have good {b : ℕ} (h : b ∈ S) : P b := (Finset.mem_filter.mp h).2
  refine ⟨S,?_,?_⟩
  · by_cases one : 1 ∈ S
    · obtain ⟨a,ha,_,ε,he,ep,eq⟩ := good one
      have not3 : q≠3 := by
        rintro rfl
        have p2 : p=2 := by have := hp.two_le;omega
        subst p
        obtain ⟨ba,-,up⟩ := necessary_power_window (p:=2) (q:=3) (b:=1) (by decide) (by decide) ha (by decide) he ep eq
        have bad := Nat.pow_le_pow_right (by decide : 0<2) (show 5≤2*a+1 by omega)
        norm_num at bad up;omega
      let α := Real.log p/Real.log q
      have irr : Irrational α := irrational_prime_slope hp hq pq.ne
      have qr : ∃ z : ℚ, (q:ℝ)^α=(z:ℝ) := ⟨p,by simpa [α] using prime_power_of_slope hp hq⟩
      have two : ∃ z : ℚ, (2:ℝ)^α=(z:ℝ) := ⟨((a:ℚ)+1)/a,by
        push_cast;convert level_image hp hq ep eq using 2 <;> norm_num [α]⟩
      have smooth {n : ℕ} (mem : n ∈ S) : ∀ r : ℕ, r.Prime → r ∣ n*(n+1) → r=2 ∨ r=q := by
        obtain ⟨i,hi,hn,δ,hd,er,es⟩ := good mem
        exact supports_at_one rank hq (hp.two_le.trans_lt pq) irr qr two hn
          ⟨((i:ℚ)+1)/i,by push_cast;exact level_image hp hq er es⟩
      have unique {b j : ℕ} (mb : b ∈ S) (mj : j ∈ S) (b2 : 2≤b) (lt : b < j) : False :=
        not3 (SmoothNeighbors.two_smooth_pairs hq (hp.two_le.trans_lt pq) b2 lt (smooth mj) (smooth mb)).1
      have count := Finset.card_le_card_of_injOn (s:=S) (t:=Finset.univ) (fun n : ℕ => decide (n=1))
        (fun _ _ => Finset.mem_univ _) (by
          intro b mb j mj e
          by_contra ne
          have bpos := (good mb).choose_spec.2.1
          have jpos := (good mj).choose_spec.2.1
          have eb : (b=1) ↔ (j=1) := by simpa using e
          rcases lt_or_gt_of_ne ne with lt | gt
          · exact unique mb mj (by omega) lt
          · exact unique mj mb (by omega) gt)
      simpa using count
    · have diff {b j : ℕ} (mb : b ∈ S) (mj : j ∈ S) (lt : b < j) (den : q ∣ b ↔ q ∣ j) : False := by
        obtain ⟨a,ha,hb,ε,he,ep,eq⟩ := good mb
        obtain ⟨i,hi,hj,δ,hd,er,es⟩ := good mj
        have bn : b≠1 := fun h => one (h ▸ mb)
        have jn : j≠1 := fun h => one (h ▸ mj)
        exact other_flag rank hp hq pq ha (by omega) hi (by omega) he hd ep eq er es lt den
      have count := Finset.card_le_card_of_injOn (s:=S) (t:=Finset.univ) (fun n : ℕ => decide (q ∣ n))
        (fun _ _ => Finset.mem_univ _) (by
          intro b mb j mj e
          have f : (q ∣ b) ↔ (q ∣ j) := by simpa using e
          rcases lt_trichotomy b j with lt | eq | gt
          · exact (diff mb mj lt f).elim
          · exact eq
          · exact (diff mj mb gt f.symm).elim)
      simpa using count
  · intro a b ha hb ε he ep eq
    exact Finset.mem_filter.mpr ⟨all a b ha hb ε he ep eq,a,ha,hb,ε,he,ep,eq⟩
end UnitNeighbors

namespace A705
open OMA.S_oeis_a000705
theorem chain_of_adjacent {P : ℕ → Prop}
    (h : ∀ m n : ℕ, P m → P n → m < n → (∀ k, m < k → k < n → ¬ P k) → m ∣ n)
    {m n : ℕ} (hm : P m) (hn : P n) (hmn : m ≤ n) : m ∣ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases heq : m = n
    · simpa [heq]
    have hlt : m < n := by omega
    classical
    let s := (Finset.Ico m n).filter P
    have hm' : m ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl,hlt⟩,hm⟩
    let t := s.max' ⟨m,hm'⟩
    have ht : t ∈ s := s.max'_mem _
    obtain ⟨hti, htP⟩ := Finset.mem_filter.mp ht
    obtain ⟨hmt, htn⟩ := Finset.mem_Ico.mp hti
    apply (ih t htn htP hmt).trans
    apply h t n htP hn htn
    intro k htk hkn hk
    have hk' : k ∈ s := Finset.mem_filter.mpr
      ⟨Finset.mem_Ico.mpr ⟨hmt.trans htk.le,hkn⟩,hk⟩
    exact htk.not_ge (s.le_max' k hk')

theorem divisibility_of_solution (h : type_of% @OMA.S_oeis_a000705.main)
    {m n : ℕ} (hm : IsSHC m) (hn : IsSHC n) (hmn : m ≤ n) : m ∣ n := by
  apply chain_of_adjacent (P := IsSHC) _ hm hn hmn
  intro x y hx hy hxy hgap
  obtain ⟨p, _, h⟩ := h x y hx hy hxy hgap
  exact ⟨p, by rw [h, Nat.mul_comm]⟩


open Finset
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-281938.R1.H1.lean (Julian Ibarz; via LTS Wiki)
/-- Local prime factor score f_p(j) = (j + 1) / p^(j * ε) is maximized at e = ⌊1/(p^ε - 1)⌋,
    and strictly smaller for all j > e. -/
lemma local_score_max {p : ℕ} (hp : p.Prime) {ε : ℝ} (hε : 0 < ε) :
    let e := Nat.floor (1 / ((p : ℝ) ^ ε - 1))
    (∀ j : ℕ, ((j : ℝ) + 1) / (p : ℝ) ^ ((j : ℝ) * ε) ≤
      ((e : ℝ) + 1) / (p : ℝ) ^ ((e : ℝ) * ε)) ∧
    (∀ j : ℕ, e < j → ((j : ℝ) + 1) / (p : ℝ) ^ ((j : ℝ) * ε) <
      ((e : ℝ) + 1) / (p : ℝ) ^ ((e : ℝ) * ε)) := by
  intro e
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hpε_gt1 : (1 : ℝ) < (p : ℝ) ^ ε := Real.one_lt_rpow hp1 hε
  have hpε_pos : (0 : ℝ) < (p : ℝ) ^ ε := by linarith
  have hpε_sub : 0 < (p : ℝ) ^ ε - 1 := sub_pos.mpr hpε_gt1
  have hstep_le : ∀ j : ℕ, j < e →
      ((j : ℝ) + 1) / (p : ℝ) ^ ((j : ℝ) * ε) ≤
        (((j + 1 : ℕ) : ℝ) + 1) / (p : ℝ) ^ (((j + 1 : ℕ) : ℝ) * ε) := by
    intro j hj
    have hpow_pos : (0 : ℝ) < (p : ℝ) ^ ((j : ℝ) * ε) := Real.rpow_pos_of_pos hp_pos _
    have hpow_succ : (p : ℝ) ^ (((j + 1 : ℕ) : ℝ) * ε) = (p : ℝ) ^ ((j : ℝ) * ε) * (p : ℝ) ^ ε := by
      push_cast
      rw [add_mul, one_mul, Real.rpow_add hp_pos]
    rw [hpow_succ, div_le_div_iff₀ hpow_pos (mul_pos hpow_pos hpε_pos)]
    have hje : ((j + 1 : ℕ) : ℝ) ≤ 1 / ((p : ℝ) ^ ε - 1) := by
      have h1 : (j + 1 : ℕ) ≤ e := hj
      have h2 : (e : ℝ) ≤ 1 / ((p : ℝ) ^ ε - 1) := Nat.floor_le (by positivity)
      exact le_trans (by exact_mod_cast h1) h2
    rw [le_div_iff₀ hpε_sub] at hje
    push_cast at hje ⊢
    nlinarith
  have hstep_gt : ∀ j : ℕ, e ≤ j →
      (((j + 1 : ℕ) : ℝ) + 1) / (p : ℝ) ^ (((j + 1 : ℕ) : ℝ) * ε) <
        ((j : ℝ) + 1) / (p : ℝ) ^ ((j : ℝ) * ε) := by
    intro j hj
    have hpow_pos : (0 : ℝ) < (p : ℝ) ^ ((j : ℝ) * ε) := Real.rpow_pos_of_pos hp_pos _
    have hpow_succ : (p : ℝ) ^ (((j + 1 : ℕ) : ℝ) * ε) = (p : ℝ) ^ ((j : ℝ) * ε) * (p : ℝ) ^ ε := by
      push_cast
      rw [add_mul, one_mul, Real.rpow_add hp_pos]
    rw [hpow_succ, div_lt_div_iff₀ (mul_pos hpow_pos hpε_pos) hpow_pos]
    have hje : 1 / ((p : ℝ) ^ ε - 1) < ((j + 1 : ℕ) : ℝ) := by
      have h1 : 1 / ((p : ℝ) ^ ε - 1) < (e : ℝ) + 1 := Nat.lt_floor_add_one _
      have h2 : (e : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
      push_cast
      linarith
    rw [div_lt_iff₀ hpε_sub] at hje
    push_cast at hje ⊢
    nlinarith
  have hgt_all : ∀ j : ℕ, e < j →
      ((j : ℝ) + 1) / (p : ℝ) ^ ((j : ℝ) * ε) <
        ((e : ℝ) + 1) / (p : ℝ) ^ ((e : ℝ) * ε) := by
    intro j hj
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hj
    induction d with
    | zero => exact hstep_gt e le_rfl
    | succ d ih =>
      have h1 := hstep_gt (e + d + 1) (by omega)
      have h2 := ih (by omega)
      have heq : e + (d + 1) + 1 = (e + d + 1) + 1 := by omega
      rw [heq]
      exact lt_trans h1 h2
  have hle_all : ∀ j : ℕ, j ≤ e →
      ((j : ℝ) + 1) / (p : ℝ) ^ ((j : ℝ) * ε) ≤
        ((e : ℝ) + 1) / (p : ℝ) ^ ((e : ℝ) * ε) := by
    intro j hj
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hj
    induction d generalizing j with
    | zero => simp at hd; rw [hd]
    | succ d ih =>
      have hjlt : j < e := by omega
      exact le_trans (hstep_le j hjlt) (ih (j + 1) (by omega) (by omega))
  refine ⟨fun j => ?_, hgt_all⟩
  by_cases h : j ≤ e
  · exact hle_all j h
  · exact le_of_lt (hgt_all j (by omega))

/-- Multiplicative expansion of d(k) / k^ε over any finite set of primes containing k.primeFactors. -/
lemma div_rpow_eq_prod {k : ℕ} (hk : k ≠ 0) {S : Finset ℕ}
    (hS : k.primeFactors ⊆ S) (ε : ℝ) :
    (k.divisors.card : ℝ) / (k : ℝ) ^ ε =
      ∏ p ∈ S, ((k.factorization p : ℝ) + 1) / (p : ℝ) ^ ((k.factorization p : ℝ) * ε) := by
  have hk_prod : k = ∏ p ∈ S, p ^ k.factorization p := by
    have h1 : ∏ p ∈ k.primeFactors, p ^ k.factorization p = k := by
      have h := Nat.prod_factorization_pow_eq_self hk
      rwa [Finsupp.prod, Nat.support_factorization] at h
    conv_lhs => rw [← h1]
    exact Finset.prod_subset hS (fun p _ hp => by
      have : k.factorization p = 0 := by
        by_contra hne
        exact hp (Nat.support_factorization k ▸ Finsupp.mem_support_iff.mpr hne)
      simp [this])
  have hd_prod : k.divisors.card = ∏ p ∈ S, (k.factorization p + 1) := by
    rw [Nat.card_divisors hk]
    exact Finset.prod_subset hS (fun p _ hp => by
      have : k.factorization p = 0 := by
        by_contra hne
        exact hp (Nat.support_factorization k ▸ Finsupp.mem_support_iff.mpr hne)
      simp [this])
  have hnum : (k.divisors.card : ℝ) = ∏ p ∈ S, ((k.factorization p : ℝ) + 1) := by
    rw [hd_prod, Nat.cast_prod]
    congr 1; ext p; push_cast; rfl
  have hden : (k : ℝ) ^ ε = ∏ p ∈ S, (p : ℝ) ^ ((k.factorization p : ℝ) * ε) := by
    conv_lhs => rw [hk_prod]
    rw [Nat.cast_prod, ← Real.finsetProd_rpow S (fun i => ((i ^ k.factorization i : ℕ) : ℝ))
      (fun p _ => Nat.cast_nonneg _)]
    apply Finset.prod_congr rfl
    intro p _
    rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
  rw [hnum, hden, Finset.prod_div_distrib]


theorem canonical_maximizer (ε : ℝ) (hε : 0 < ε) :
    ∃ n : ℕ, 0 < n ∧ (∀ z : ℕ, 1 ≤ z → ((z.divisors.card : ℝ) / (z : ℝ)^ε) ≤ ((n.divisors.card : ℝ) / (n : ℝ)^ε)) ∧ ∀ p : ℕ, p.Prime →
      n.factorization p = ⌊1 / ((p : ℝ)^ε - 1)⌋₊ := by
  let B : ℕ := Nat.floor ((2 : ℝ) ^ (1 / ε)) + 1
  let P : Finset ℕ := (Finset.range (B + 1)).filter Nat.Prime
  let e : ℕ → ℕ := fun p => Nat.floor (1 / ((p : ℝ) ^ ε - 1))
  let n : ℕ := ∏ p ∈ P, p ^ e p
  have hn_pos : 0 < n := by
    apply Finset.prod_pos
    intro p hp
    exact Nat.pow_pos (Finset.mem_filter.mp hp).2.pos
  have hn0 : n ≠ 0 := Nat.ne_of_gt hn_pos
  have he_zero_outside : ∀ p : ℕ, p.Prime → p ∉ P → e p = 0 := by
    intro p hp hpP
    have hge : B + 1 ≤ p := by
      by_contra hlt
      push Not at hlt
      exact hpP (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hp⟩)
    have hp_gt : (2 : ℝ) ^ (1 / ε) < (p : ℝ) := by
      have h1 : (2 : ℝ) ^ (1 / ε) < (B : ℝ) := by
        dsimp [B]; push_cast; exact Nat.lt_floor_add_one _
      have h2 : (B : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show B ≤ p by omega)
      linarith
    have hpε_gt2 : (2 : ℝ) < (p : ℝ) ^ ε := by
      have h1 : ((2 : ℝ) ^ (1 / ε)) ^ ε < (p : ℝ) ^ ε :=
        Real.rpow_lt_rpow (by positivity) hp_gt hε
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), one_div_mul_cancel hε.ne',
        Real.rpow_one] at h1
      exact h1
    dsimp [e]
    rw [Nat.floor_eq_zero]
    rw [div_lt_one (by linarith)]
    linarith
  have hnfac : ∀ p : ℕ, p.Prime → n.factorization p = e p := by
    intro p hp
    have hfac_prod : n.factorization = ∑ q ∈ P, (q ^ e q).factorization := by
      apply Nat.factorization_prod
      intro q hq
      exact Nat.ne_of_gt (Nat.pow_pos (Finset.mem_filter.mp hq).2.pos)
    rw [hfac_prod, Finsupp.finsetSum_apply]
    have hterm : ∀ q ∈ P, (q ^ e q).factorization p = if q = p then e p else 0 := by
      intro q hq
      have hqP : q.Prime := (Finset.mem_filter.mp hq).2
      rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, hqP.factorization]
      by_cases hqp : q = p
      · subst hqp; simp
      · simp [hqp, Finsupp.single_eq_of_ne (Ne.symm hqp)]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    by_cases hpP : p ∈ P
    · simp [hpP]
    · simp [hpP, he_zero_outside p hp hpP]
  refine ⟨n, hn_pos, (fun k hk1 => ?_), hnfac⟩
  have hk0 : k ≠ 0 := by omega
  let S : Finset ℕ := k.primeFactors ∪ n.primeFactors
  have hS_prime : ∀ p ∈ S, p.Prime := by
    intro p hp
    rcases Finset.mem_union.mp hp with h | h
    · exact (Nat.mem_primeFactors.mp h).1
    · exact (Nat.mem_primeFactors.mp h).1
  have hk_eq := div_rpow_eq_prod hk0 (S := S) Finset.subset_union_left ε
  have hn_eq := div_rpow_eq_prod hn0 (S := S) Finset.subset_union_right ε
  have hterm_pos : ∀ p ∈ S, ∀ j : ℕ, 0 < ((j : ℝ) + 1) / (p : ℝ) ^ ((j : ℝ) * ε) := by
    intro p hp j
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (hS_prime p hp).pos
    exact div_pos (by positivity) (Real.rpow_pos_of_pos hp_pos _)
  have hterm_le : ∀ p ∈ S,
      ((k.factorization p : ℝ) + 1) / (p : ℝ) ^ ((k.factorization p : ℝ) * ε) ≤
        ((n.factorization p : ℝ) + 1) / (p : ℝ) ^ ((n.factorization p : ℝ) * ε) := by
    intro p hp
    have hp' := hS_prime p hp
    rw [hnfac p hp']
    exact (local_score_max hp' hε).1 (k.factorization p)
  change (k.divisors.card : ℝ) / (k : ℝ)^ε ≤ (n.divisors.card : ℝ) / (n : ℝ)^ε
  rw [hk_eq, hn_eq]
  exact Finset.prod_le_prod (fun p hp => le_of_lt (hterm_pos p hp _)) hterm_le

theorem lower_at_tie {n p a : ℕ} {ε : ℝ} (hn : 0 < n) (hp : p.Prime)
    (ha : 0 < a) (hnε : (∀ z : ℕ, 1 ≤ z → ((z.divisors.card : ℝ) / (z : ℝ)^ε) ≤ ((n.divisors.card : ℝ) / (n : ℝ)^ε))) (hval : n.factorization p = a)
    (htie : (p : ℝ)^ε = ((a : ℝ)+1)/(a : ℝ)) :
    ∃ u : ℕ, 0 < u ∧ n = p*u ∧ (∀ z : ℕ, 1 ≤ z → ((z.divisors.card : ℝ) / (z : ℝ)^ε) ≤ ((u.divisors.card : ℝ) / (u : ℝ)^ε)) := by
  have hd : p ∣ n := (hp.dvd_iff_one_le_factorization hn.ne').mpr (by omega)
  obtain ⟨u, rfl⟩ := hd
  have hu : 0 < u := Nat.pos_of_mul_pos_left hn
  have hv := hval
  rw [Nat.factorization_mul hp.ne_zero hu.ne', Finsupp.add_apply, hp.factorization_self] at hv
  have hv' : (a : ℝ) = (u.factorization p : ℝ) + 1 := by exact_mod_cast (by omega : a = u.factorization p + 1)
  have ht : ((u.factorization p : ℝ)+2)/((u.factorization p : ℝ)+1) = (p : ℝ)^ε := by
    rw [htie, hv']; ring
  have hs := score_step hp hu ε
  rw [ht, div_self (Real.rpow_pos_of_pos (by exact_mod_cast hp.pos) ε).ne'] at hs
  have heq := (div_eq_one_iff_eq (score_pos hu ε).ne').mp hs
  exact ⟨u, hu, rfl, fun k hk => (hnε k hk).trans heq.le⟩

theorem factors_incomparable {p q u v : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hu : 0 < u) (heq : p*u = q*v) : ¬ u ∣ v := by
  rintro ⟨k, rfl⟩
  have hf : p = q*k := Nat.eq_of_mul_eq_mul_right hu (by rw [heq]; ring)
  exact hpq ((Nat.dvd_prime hp).mp (show q ∣ p from ⟨k,hf⟩) |>.resolve_left hq.ne_one).symm

theorem floor_at_tie {p a : ℕ} {ε : ℝ} (ha : 0 < a)
    (ht : (p : ℝ)^ε = ((a : ℝ)+1)/(a : ℝ)) :
    ⌊1 / ((p : ℝ)^ε - 1)⌋₊ = a := by
  have ha' : (a : ℝ) ≠ 0 := by positivity
  rw [ht, show (1 : ℝ) / (((a : ℝ)+1)/a - 1) = a by field_simp; ring, Nat.floor_natCast]

/-- Two simultaneous ties give incomparable maximizers, contradicting divisibility. -/
theorem no_collision_of_solution (hroot : type_of% @OMA.S_oeis_a000705.main)
    {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (ha : 0 < a) (hb : 0 < b) {ε : ℝ} (he : 0 < ε)
    (hpa : (p : ℝ)^ε = ((a : ℝ)+1)/(a : ℝ))
    (hqb : (q : ℝ)^ε = ((b : ℝ)+1)/(b : ℝ)) : False := by
  obtain ⟨n, hn, hnε, hv⟩ := canonical_maximizer ε he
  obtain ⟨u, hu, hnu, huε⟩ := lower_at_tie hn hp ha hnε ((hv p hp).trans (floor_at_tie ha hpa)) hpa
  obtain ⟨v, hv', hnv, hvε⟩ := lower_at_tie hn hq hb hnε ((hv q hq).trans (floor_at_tie hb hqb)) hqb
  have hus : IsSHC u := ⟨hu, ε, he, huε⟩
  have hvs : IsSHC v := ⟨hv', ε, he, hvε⟩
  rcases le_total u v with huv | hvu
  · exact factors_incomparable hp hq hpq hu (hnu.symm.trans hnv)
      (divisibility_of_solution hroot hus hvs huv)
  · exact factors_incomparable hq hp hpq.symm hv' (hnv.symm.trans hnu)
      (divisibility_of_solution hroot hvs hus hvu)


theorem best_dvd_canonical {n k : ℕ} {ε : ℝ} (hn : 0 < n) (hk : 0 < k)
    (he : 0 < ε) (hkε : (∀ z : ℕ, 1 ≤ z → ((z.divisors.card : ℝ) / (z : ℝ)^ε) ≤ ((k.divisors.card : ℝ) / (k : ℝ)^ε)))
    (hfac : ∀ p : ℕ, p.Prime → n.factorization p = ⌊1/((p : ℝ)^ε-1)⌋₊) :
    k ∣ n := by
  apply (Nat.factorization_le_iff_dvd hk.ne' hn.ne').mp
  intro p
  by_cases hp : p.Prime
  · rw [hfac p hp]
    exact valuation_le_floor hp hk he hkε
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

theorem between_best {m k n : ℕ} {ε : ℝ} (hm : 0 < m) (hmk : m < k) (hkn : k < n)
    (hmε : (∀ z : ℕ, 1 ≤ z → ((z.divisors.card : ℝ) / (z : ℝ)^ε) ≤ ((m.divisors.card : ℝ) / (m : ℝ)^ε))) (hnε : (∀ z : ℕ, 1 ≤ z → ((z.divisors.card : ℝ) / (z : ℝ)^ε) ≤ ((n.divisors.card : ℝ) / (n : ℝ)^ε))) (hk : IsSHC k) : (∀ z : ℕ, 1 ≤ z → ((z.divisors.card : ℝ) / (z : ℝ)^ε) ≤ ((k.divisors.card : ℝ) / (k : ℝ)^ε)) := by
  obtain ⟨hkpos, δ, _, hkδ⟩ := hk
  have hnk : 0 < n := by omega
  have hx := (log_score_le_iff hkpos hm ε).mpr (hmε k hkpos)
  have hy := (log_score_le_iff hkpos hnk ε).mpr (hnε k hkpos)
  have hu := (log_score_le_iff hm hkpos δ).mpr (hkδ m hm)
  have hv := (log_score_le_iff hnk hkpos δ).mpr (hkδ n hnk)
  have hkm : Real.log (m : ℝ) < Real.log (k : ℝ) :=
    Real.log_lt_log (by exact_mod_cast hm) (by exact_mod_cast hmk)
  have hnk' : Real.log (k : ℝ) < Real.log (n : ℝ) :=
    Real.log_lt_log (by exact_mod_cast hkpos) (by exact_mod_cast hkn)
  have hεδ : ε = δ := by
    rcases lt_trichotomy ε δ with h | h | h
    · nlinarith [mul_pos (sub_pos.mpr h) (sub_pos.mpr hkm)]
    · exact h
    · nlinarith [mul_pos (sub_pos.mpr h) (sub_pos.mpr hnk')]
  exact hεδ ▸ hkδ

theorem predecessor_of_least_tie {n p a : ℕ} {ε : ℝ} (hn : 0 < n)
    (hp : p.Prime) (ha : 0 < a) (he : 0 < ε) (hnε : (∀ z : ℕ, 1 ≤ z → ((z.divisors.card : ℝ) / (z : ℝ)^ε) ≤ ((n.divisors.card : ℝ) / (n : ℝ)^ε)))
    (hfac : ∀ r : ℕ, r.Prime → n.factorization r = ⌊1/((r:ℝ)^ε-1)⌋₊)
    (hpt : (p:ℝ)^ε = ((a:ℝ)+1)/a)
    (hsmall : ∀ q : ℕ, q.Prime → q < p → ∀ b : ℕ, 0 < b → (q:ℝ)^ε ≠ ((b:ℝ)+1)/b) :
    ∃ m : ℕ, n = p*m ∧ IsSHC m ∧ IsSHC n ∧
      ∀ k, m < k → k < n → ¬ IsSHC k := by
  have hval := (hfac p hp).trans (floor_at_tie ha hpt)
  obtain ⟨m, hm, hnm, hmε⟩ := lower_at_tie hn hp ha hnε hval hpt
  refine ⟨m,hnm,⟨hm,ε,he,hmε⟩,⟨hn,ε,he,hnε⟩,?_⟩
  intro k hmk hkn hks
  have hb := between_best hm hmk hkn hmε hnε hks
  obtain ⟨d, hkd⟩ := best_dvd_canonical hn hks.1 he hb hfac
  have hd1 : d ≠ 1 := by rintro rfl; simp_all
  have hd0 : 0 < d := Nat.pos_of_mul_pos_left (hkd ▸ hn)
  obtain ⟨q,hq,hqd⟩ := Nat.exists_prime_and_dvd hd1
  have hdp : d < p := by
    by_contra! hpd
    have h1 := Nat.mul_le_mul_left k hpd
    have h2 := Nat.mul_lt_mul_of_pos_right hmk hp.pos
    nlinarith
  have hqf := hq.factorization_pos_of_dvd hd0.ne' hqd
  have hrise : k.factorization q < n.factorization q := by
    rw [hkd, Nat.factorization_mul (by omega : k ≠ 0) hd0.ne', Finsupp.add_apply]; omega
  apply hsmall q hq ((Nat.le_of_dvd hd0 hqd).trans_lt hdp) (k.factorization q+1) (by omega)
  push_cast; convert (rise hq hks.1 hn he hb hnε hrise).2 using 2 <;> ring


end A705
open A705 OMA.S_oeis_a000705
theorem critical_exponent {p a : ℕ} (hp : 1 < p) (ha : 0 < a) :
    ∃ ε : ℝ, 0 < ε ∧ (p:ℝ)^ε=((a:ℝ)+1)/a := by
  let A := ((a:ℝ)+1)/a
  have ha' : (0:ℝ)<a := by exact_mod_cast ha
  have hA : 1<A := (lt_div_iff₀ ha').mpr (by linarith)
  have hP : 0<Real.log p := Real.log_pos (by exact_mod_cast hp)
  refine ⟨Real.log A/Real.log p, div_pos (Real.log_pos hA) hP, ?_⟩
  rw [Real.rpow_def_of_pos (by exact_mod_cast (show 0<p by omega))]
  have hcancel : Real.log p*(Real.log A/Real.log p)=Real.log A := by field_simp
  rw [hcancel,Real.exp_log (by linarith : 0<A)]

theorem ratio_from_smallest {p a : ℕ} {ε : ℝ} (hp : p.Prime) (ha : 0 < a) (he : 0 < ε)
    (hpt : (p:ℝ)^ε=((a:ℝ)+1)/a)
    (hsmall : ∀ q : ℕ, q.Prime → q < p → ∀ b : ℕ, 0 < b → (q:ℝ)^ε≠((b:ℝ)+1)/b) :
    ∃ m : ℕ, IsSHC m ∧ IsSHC (p*m) ∧ (p*m).factorization p=a ∧
      ∀ k, m < k → k < p*m → ¬IsSHC k := by
  obtain ⟨N,hN,hNε,hfac⟩ := canonical_maximizer ε he
  obtain ⟨m,hm,hms,hNs,hgap⟩ := predecessor_of_least_tie hN hp ha he hNε hfac hpt hsmall
  have hval := (hfac p hp).trans (floor_at_tie ha hpt)
  exact ⟨m,hms,hm ▸ hNs,hm ▸ hval,hm ▸ hgap⟩

open OMA.S_oeis_a000705

/-- At prime p, at most twice the number of smaller primes many
positive valuations can fail to occur in a consecutive ratio p. -/
theorem at_most_two_per_smaller_prime (rank : H1) (p : ℕ) (hp : p.Prime) :
    ∃ E : Finset ℕ, E.card ≤ 2*((Finset.range p).filter Nat.Prime).card ∧
    ∀ a : ℕ, 0 < a → a ∉ E → ∃ m : ℕ, IsSHC m ∧ IsSHC (p*m) ∧
      (p*m).factorization p = a ∧ ∀ k, m < k → k < p*m → ¬ IsSHC k := by
  classical
  let Q := (Finset.range p).filter Nat.Prime
  have cover (q : ℕ) : ∃ S : Finset ℕ, S.card ≤ 2 ∧ ∀ (hq : q.Prime) (_ : q < p) (i a : ℕ),
      0 < i → 0 < a → ∀ ε : ℝ, 0 < ε → (q:ℝ)^ε=((i:ℝ)+1)/i → (p:ℝ)^ε=((a:ℝ)+1)/a → a ∈ S := by
    by_cases good : q.Prime ∧ q < p
    · obtain ⟨S,size,hS⟩ := OMA.R_oeis_a000705_R3.UnitNeighbors.two_collision_levels
          rank good.1 hp good.2
      exact ⟨S,size,fun _ _ => hS⟩
    · exact ⟨∅,by simp,fun hq hqp => (good ⟨hq,hqp⟩).elim⟩
  choose S size hS using cover
  refine ⟨Q.biUnion S,?_,?_⟩
  · calc
      _ ≤ ∑ q ∈ Q, (S q).card := Finset.card_biUnion_le
      _ ≤ ∑ _q ∈ Q, 2 := Finset.sum_le_sum (fun q _ => size q)
      _ = _ := by simp [Q,Nat.mul_comm]
  · intro a ha outside
    obtain ⟨ε,he,ep⟩ := critical_exponent hp.one_lt ha
    apply ratio_from_smallest hp ha he ep
    intro q hq hqp i hi eq
    exact outside (Finset.mem_biUnion.mpr ⟨q,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hqp,hq⟩,
      hS q hq hqp i a hi ha ε he eq ep⟩)

open OddRay

/-- A lone candidate for a fixed prime pair. Every other level of this
pair, and every other prime pair at these multiplicities, has a strict
integer witness. Find one at the remaining point. -/
def H3 : Prop :=
  ∀ p q a b : ℕ, p.Prime → q.Prime → p < q → 0 < b → b < a →
    let separated (x y i j : ℕ) : Prop := ∃ r s : ℕ,
      (x^r < y^s ∧ (j+1)^s*i^r < (i+1)^r*j^s) ∨
      (y^s < x^r ∧ (i+1)^r*j^s < (j+1)^s*i^r)
    let admissible (i j : ℕ) : Prop :=
      let A := 2*i+1
      let B := 2*j+1
      let g := A.gcd B
      let u := A/g
      let v := B/g
      let h := u^2-v^2
      let L := 3*u*B^2
      let T := 3*u*(B^2-1)
      (p = 2 → q = 3 → 10^100 < v) ∧ q < p^(2*u) ∧ g < p^(3*u) ∧
        p^(u*L+h) ≤ q^(v*L) ∧ q^(v*T) < p^(u*T+h)
    admissible a b →
    (∀ r s : ℕ, r.Prime → s.Prime → r < s → (r ≠ p ∨ s ≠ q) → separated r s a b) →
    (∀ i j : ℕ, 0 < i → 0 < j → j ≠ b → separated p q i j) →
    separated p q a b

/-- Two candidate levels for one prime pair. The first-level jump has
a two-prime smoothness restriction. At higher levels exactly one of the
two denominators is a multiple of q. Separate at least one candidate. -/
def H4 : Prop :=
  ∀ p q a b i j : ℕ, p.Prime → q.Prime → p < q → 0 < b → b < j → b < a → j < i → a < i →
    let separated (x y i j : ℕ) : Prop := ∃ r s : ℕ,
      (x^r < y^s ∧ (j+1)^s*i^r < (i+1)^r*j^s) ∨
      (y^s < x^r ∧ (i+1)^r*j^s < (j+1)^s*i^r)
    let admissible (i j : ℕ) : Prop :=
      let A := 2*i+1
      let B := 2*j+1
      let g := A.gcd B
      let u := A/g
      let v := B/g
      let h := u^2-v^2
      let L := 3*u*B^2
      let T := 3*u*(B^2-1)
      (p = 2 → q = 3 → 10^100 < v) ∧ q < p^(2*u) ∧ g < p^(3*u) ∧
        p^(u*L+h) ≤ q^(v*L) ∧ q^(v*T) < p^(u*T+h)
    admissible a b → admissible i j →
    (b = 1 → (j=q ∧ ∃ k : ℕ, j+1=2^k) ∨ (j+1=q ∧ ∃ k : ℕ, j=2^k) ∨ (q=3 ∧ j=8)) →
    (2 ≤ b → (q ∣ b ↔ ¬q ∣ j)) →
    ((3 ≤ b → q ∣ b*(b+1)) ∧ (3 ≤ j → q ∣ j*(j+1)) ∧
      (3 ≤ a → p ∣ a*(a+1)) ∧ (3 ≤ i → p ∣ i*(i+1))) →
    (∀ u v : ℕ, 0 < u → 0 < v → v ≠ b → v ≠ j → separated p q u v) →
    separated p q a b ∨ separated p q i j

/-- Necessary arithmetic tests on each candidate. -/
theorem candidate_tests (small : H2) {p q a b : ℕ} {ε : ℝ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (ha : 0 < a) (hb : 0 < b) (he : 0 < ε)
    (ep : (p:ℝ)^ε=((a:ℝ)+1)/a) (eq : (q:ℝ)^ε=((b:ℝ)+1)/b) :
    let A := 2*a+1
    let B := 2*b+1
    let g := A.gcd B
    let u := A/g
    let v := B/g
    let h := u^2-v^2
    let L := 3*u*B^2
    let T := 3*u*(B^2-1)
    (p = 2 → q = 3 → 10^100 < v) ∧ q < p^(2*u) ∧ g < p^(3*u) ∧
      p^(u*L+h) ≤ q^(v*L) ∧ q^(v*T) < p^(u*T+h) := by
  obtain ⟨hab,hpow,hodd⟩ := necessary_power_window hp.pos hpq ha hb he ep eq
  let A := 2*a+1
  let B := 2*b+1
  let g := A.gcd B
  let u := A/g
  let v := B/g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (by dsimp [A]; omega)
  have ea : A = g*u := (Nat.mul_div_cancel' (Nat.gcd_dvd_left A B)).symm
  have eb : B = g*v := (Nat.mul_div_cancel' (Nat.gcd_dvd_right A B)).symm
  have hv : 0 < v := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,mul_zero] at eb
    dsimp [B] at eb; omega
  have vu : v < u := by
    apply Nat.lt_of_mul_lt_mul_left (a := g)
    rw [←ea,←eb]; dsimp [A,B]; omega
  have ray : (2*a+1)*v = (2*b+1)*u := by
    change A*v=B*u
    rw [ea,eb]; ring
  have vd : v ≤ B := Nat.div_le_self _ _
  have large : p=2 → q=3 → 10^100 < v := by
    rintro rfl rfl
    by_contra! lim
    exact small a b u v hb hab (hv.trans vu) hv vd lim ray ε ep eq
  obtain ⟨qp,gs⟩ := finite_ray hp.pos hq.pos hb hg hv ea eb hodd hpow
  have logs := log_ratio_of_ties (show (1:ℝ) < p by exact_mod_cast hp.one_lt)
    (by exact_mod_cast hq.pos) (by exact_mod_cast ha) (by exact_mod_cast hb) ep eq
  obtain ⟨window₁,window₂⟩ := integer_window hp.one_lt hq.pos hb hab
    (hv.trans vu) hv vu.le ray logs
  exact ⟨large,qp,gs,window₁,window₂⟩

theorem no_strict_cut {p q a b : ℕ} {ε : ℝ} (hp : p.Prime) (hq : q.Prime)
    (ha : 0 < a) (hb : 0 < b) (he : 0 < ε)
    (ep : (p:ℝ)^ε=((a:ℝ)+1)/a) (eq : (q:ℝ)^ε=((b:ℝ)+1)/b) :
    ¬∃ r s : ℕ, (p^r < q^s ∧ (b+1)^s*a^r < (a+1)^r*b^s) ∨
      (q^s < p^r ∧ (a+1)^r*b^s < (b+1)^s*a^r) := by
  rintro ⟨r,s,h|h⟩
  · exact ((transported_order hp.pos hq.pos ha hb he ep eq r s).1.mp h.1).not_gt h.2
  · exact ((transported_order hp.pos hq.pos ha hb he ep eq r s).2.mp h.1).not_gt h.2

theorem two_impossible (rank : H1) (small : H2) (pair : H4)
    {p q a b i j : ℕ} {ε δ : ℝ} (hp : p.Prime) (hq : q.Prime) (pq : p < q)
    (ha : 0 < a) (hb : 0 < b) (hi : 0 < i) (hj : 0 < j) (he : 0 < ε) (hd : 0 < δ)
    (ep : (p:ℝ)^ε=((a:ℝ)+1)/a) (eq : (q:ℝ)^ε=((b:ℝ)+1)/b)
    (er : (p:ℝ)^δ=((i:ℝ)+1)/i) (es : (q:ℝ)^δ=((j:ℝ)+1)/j) (lt : b < j) : False := by
  obtain ⟨S,card,all⟩ := UnitNeighbors.two_collision_levels rank hp hq pq
  have bmem := all a b ha hb ε he ep eq
  have jmem := all i j hi hj δ hd er es
  let α := Real.log p/Real.log q
  have irr : Irrational α := irrational_prime_slope hp hq pq.ne
  have pos : 0 < α := div_pos (Real.log_pos (by exact_mod_cast hp.one_lt)) (Real.log_pos (by exact_mod_cast hq.one_lt))
  have qr : ∃ z : ℚ, (q:ℝ)^α=(z:ℝ) := ⟨p,by simpa [α] using UnitNeighbors.prime_power_of_slope hp hq⟩
  have ai : a < i := by
    have br : (0:ℝ)<b := by exact_mod_cast hb
    have jr : (0:ℝ)<j := by exact_mod_cast hj
    have ar : (0:ℝ)<a := by exact_mod_cast ha
    have ir : (0:ℝ) < i := by exact_mod_cast hi
    have l : ((j:ℝ)+1)/j < ((b:ℝ)+1)/b := (div_lt_div_iff₀ jr br).mpr (by nlinarith [show (b:ℝ)<j by exact_mod_cast lt])
    have h := Real.rpow_lt_rpow (show 0≤((j:ℝ)+1)/j by positivity) l pos
    rw [show (((j:ℝ)+1)/j)^α=((i:ℝ)+1)/i from UnitNeighbors.level_image hp hq er es,
      show (((b:ℝ)+1)/b)^α=((a:ℝ)+1)/a from UnitNeighbors.level_image hp hq ep eq,div_lt_div_iff₀ ir ar] at h
    exact_mod_cast (show (a:ℝ) < i by nlinarith)
  have base := (necessary_power_window hp.pos pq ha hb he ep eq).1
  have later := (necessary_power_window hp.pos pq hi hj hd er es).1
  have outcome := pair p q a b i j hp hq pq hb lt base later ai
    (candidate_tests small hp hq pq ha hb he ep eq) (candidate_tests small hp hq pq hi hj hd er es)
  apply (outcome ?_ ?_ ?_ ?_).elim (no_strict_cut hp hq ha hb he ep eq) (no_strict_cut hp hq hi hj hd er es)
  · rintro rfl
    have two : ∃ z : ℚ, (2:ℝ)^α=(z:ℝ) := ⟨((a:ℚ)+1)/a,by
      push_cast;convert UnitNeighbors.level_image hp hq ep eq using 2 <;> norm_num [α]⟩
    have rat : ∃ z : ℚ, (((j:ℝ)+1)/j)^α=(z:ℝ) := ⟨((i:ℚ)+1)/i,by push_cast;exact UnitNeighbors.level_image hp hq er es⟩
    exact SmoothNeighbors.smooth_pair hq (hp.two_le.trans_lt pq) (by omega)
      (UnitNeighbors.supports_at_one rank hq (hp.two_le.trans_lt pq) irr qr two hj rat)
  · intro b2
    have diff := UnitNeighbors.other_flag rank hp hq pq ha b2 hi (by omega) he hd ep eq er es lt
    tauto
  · exact ⟨fun b3 => UnitNeighbors.divides_at_repeated_level rank hp hq pq.ne b3 hj lt.ne.symm ep eq er es,
      fun j3 => UnitNeighbors.divides_at_repeated_level rank hp hq pq.ne j3 hb lt.ne er es ep eq,
      fun a3 => UnitNeighbors.divides_at_repeated_level rank hq hp pq.ne.symm a3 hi ai.ne.symm eq ep es er,
      fun i3 => UnitNeighbors.divides_at_repeated_level rank hq hp pq.ne.symm i3 ha ai.ne es er eq ep⟩
  · intro u v hu hv nb nj
    apply cut_of_unequal hp.one_lt hq.one_lt hu hv
    intro h
    obtain ⟨t,ht,pt,qt⟩ := ties_of_equal_slopes hp.one_lt hq.one_lt hu hv h
    have vm := all u v hu hv t ht pt qt
    have subset : ({v,b,j} : Finset ℕ) ⊆ S := by simp [Finset.insert_subset_iff,vm,bmem,jmem]
    have lower := Finset.card_le_card subset
    simp [nb,nj,lt.ne] at lower
    omega

theorem exclude_ordered (rank : H1) (small : H2) (single : H3) (pair : H4)
    {p q a b : ℕ} {ε : ℝ} (hp : p.Prime) (hq : q.Prime) (pq : p < q)
    (ha : 0 < a) (hb : 0 < b) (he : 0 < ε)
    (ep : (p:ℝ)^ε=((a:ℝ)+1)/a) (eq : (q:ℝ)^ε=((b:ℝ)+1)/b) : False := by
  apply no_strict_cut hp hq ha hb he ep eq
  apply single p q a b hp hq pq hb (necessary_power_window hp.pos pq ha hb he ep eq).1
    (candidate_tests small hp hq pq ha hb he ep eq)
    (UnitNeighbors.other_prime_cut rank hp hq pq ha hb he ep eq)
  intro i j hi hj diff
  apply cut_of_unequal hp.one_lt hq.one_lt hi hj
  intro h
  obtain ⟨δ,hd,er,es⟩ := ties_of_equal_slopes hp.one_lt hq.one_lt hi hj h
  rcases lt_or_gt_of_ne diff with lt | gt
  · exact two_impossible rank small pair hp hq pq hi hj ha hb hd he er es ep eq lt
  · exact two_impossible rank small pair hp hq pq ha hb hi hj he hd ep eq er es gt

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a000705.main := by
  intro h1 h2 h3 h4 m n hm hn hmn hgap
  obtain ⟨ε,he,hmε,hnε⟩ := shc_common_exponent m n hm hn hmn hgap
  apply A705.ratio_of_unique_threshold hm.1 hn.1 hmn he hmε hnε
  intro p q a b hp hq hpq ha hb ep eq
  rcases lt_or_gt_of_ne hpq with lt | gt
  · exact exclude_ordered h1 h2 h3 h4 hp hq lt ha hb he ep eq
  · exact exclude_ordered h1 h2 h3 h4 hq hp gt hb ha he eq ep


/-- The two residual integer hypotheses are also necessary. -/
theorem residual_iff (rank : H1) (small : H2) :
    (type_of% @OMA.S_oeis_a000705.main) ↔ H3 ∧ H4 := by
  constructor
  · intro root
    have all {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime) (pq : p < q)
        (ha : 0 < a) (hb : 0 < b) :
        ∃ r s : ℕ, (p^r < q^s ∧ (b+1)^s*a^r < (a+1)^r*b^s) ∨
          (q^s < p^r ∧ (a+1)^r*b^s < (b+1)^s*a^r) := by
      apply cut_of_unequal hp.one_lt hq.one_lt ha hb
      intro eq
      obtain ⟨ε,he,ep,eq'⟩ := ties_of_equal_slopes hp.one_lt hq.one_lt ha hb eq
      exact A705.no_collision_of_solution root hp hq pq.ne ha hb he ep eq'
    constructor
    · intro p q a b hp hq hpq hb ha
      dsimp only; intro _ _ _
      exact all hp hq hpq (by omega) hb
    · intro p q a b i j hp hq hpq hb _ ha _ _
      dsimp only; intro _ _ _ _ _ _
      exact Or.inl (all hp hq hpq (by omega) hb)
  · rintro ⟨h3,h4⟩
    exact main rank small h3 h4

end OMA.R_oeis_a000705_R3
