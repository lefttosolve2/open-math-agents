import OMAStatements.S_oeis_a000705

-- Credit: @zainhash.
/-!
If the two threshold equations hold at levels a > b ≥ 2 for primes p < q, a prime
outside {p,q} divides b(b+1). Indeed, otherwise b and b+1 are powers of p
and q in some order. The centered slope inequality then puts an integer
multiple of log p within 1/25 of 2 at b ≥ 65, which no prime permits. Seven
small pairs remain and exact integer inequalities exclude all seven.

For the dependent branch an outside valuation fixes the coefficients of a
short relation between the jumps (a+1)/a and (b+1)/b. At large upper
levels the smaller base must occur among the four endpoints. In the
independent branch every fixed centered ratio and smaller prime gives an
explicit finite range for the lower level and larger prime. The three
remaining hypotheses ask for strict separating powers.
-/
namespace OMA.R_oeis_a000705_R6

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
    (he : 0<ε) (ep : (p:ℝ)^ε=((a:ℝ)+1)/a) (eq : (q:ℝ)^ε=((b:ℝ)+1)/b) (r s : ℕ) :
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
    (pq : p < q) (ha : 0 < a) (he : 0<ε) (ep : (p:ℝ)^ε=((a:ℝ)+1)/a)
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
    (i*padicValRat r (jump a) + j*padicValRat r (jump n)).natAbs  ≤ 2*(Nat.log 2 (a+1))^2 := by
  have za := neighbor_height hr (hn.trans_le na) (le_refl a)
  have zn := neighbor_height hr hn na
  have t := Int.natAbs_add_le (i*padicValRat r (jump a)) (j*padicValRat r (jump n))
  rw [Int.natAbs_mul,Int.natAbs_mul] at t
  exact t.trans (by nlinarith only [Nat.mul_le_mul hi za,Nat.mul_le_mul hj zn])

theorem relation_log_bound {p q a b : ℕ} {i j k l : ℤ}
    (hp : p.Prime) (hq : q.Prime) (ba : b ≤ a) (hb : 0 < b)
    (rel : (jump a)^i*(jump b)^j=(p:ℚ)^k*(q:ℚ)^l) :
    (b:ℝ)* |(k:ℝ)*Real.log p+(l:ℝ)*Real.log q|  ≤ (i.natAbs:ℝ)+j.natAbs := by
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
    (hp : p.Prime) (hq : q.Prime) (pq : p≠q) (ha : 0 < a) (hb : 0 < b) (he : 0<ε)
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
namespace ThresholdBox

/-- An exact centered level ratio u/v gives an explicit finite search at
fixed p and u, even when both primes miss all four valuation endpoints. -/
theorem centered_box {p q a b u v : ℕ} {S : ℝ}
    (hp : 1 < p) (hq : 0 < q) (hb : 0 < b) (hu : 0 < u) (hv : 0 < v)
    (ratio : (2*a+1)*v=(2*b+1)*u)
    (slope : S*Real.log p=Real.log q)
    (lower : 0 < (2*(b:ℝ)+1)*S-(2*(a:ℝ)+1))
    (upper : 2*(2*(b:ℝ)+1)*((2*(b:ℝ)+1)*S-(2*(a:ℝ)+1)) < S) :
    p^u < q^v ∧ q^v < p^(2*u) ∧ (2*b+1)^2 < u*p^(2*u+1) := by
  let B:ℝ:=2*b+1
  let A:ℝ:=2*a+1
  have br : 1 ≤ B := by dsimp [B]; linarith [Nat.cast_nonneg (α:=ℝ) b]
  have bp : 0 < B := by linarith
  have vr : 0 < (v:ℝ) := by exact_mod_cast hv
  have ur : 0 < (u:ℝ) := by exact_mod_cast hu
  have pr : 0 < (p:ℝ) := by exact_mod_cast (show 0 < p by omega)
  have qr : 0 < (q:ℝ) := by exact_mod_cast hq
  have lp := Real.log_pos (by exact_mod_cast hp : (1:ℝ) < p)
  have ar : A*v=B*u := by dsimp [A,B];exact_mod_cast ratio
  change 0 < B*S-A at lower
  change 2*B*(B*S-A) < S at upper
  let d:ℝ:=v*S-u
  have rel : B*d=v*(B*S-A) := by dsimp [d];linear_combination ar
  have dp : 0 < d := pos_of_mul_pos_right (rel.symm ▸ mul_pos vr lower) bp.le
  have err : 2*B^2*d < v*S := by
    nlinarith only [mul_lt_mul_of_pos_left upper vr,congrArg (fun t:ℝ => 2*B*t) rel]
  have B2 : 1 ≤ B^2 := one_le_pow₀ br
  have sup : (v:ℝ)*S < 2*u := by
    have := mul_le_mul_of_nonneg_right B2 dp.le
    dsimp [d] at err this
    nlinarith only [err,this]
  let X:ℝ:=(p:ℝ)^u
  let Y:ℝ:=(q:ℝ)^v
  have xp : 0 < X := pow_pos pr _
  have yp : 0 < Y := pow_pos qr _
  have lx : Real.log X=u*Real.log p := Real.log_pow ..
  have ly : Real.log Y=v*S*Real.log p := by dsimp [Y];rw [Real.log_pow,←slope];ring
  have ld : Real.log Y-Real.log X=d*Real.log p := by rw [lx,ly];dsimp [d];ring
  have xy : X < Y := (Real.log_lt_log_iff xp yp).mp (by linarith only [ld,mul_pos dp lp])
  have lnat : p^u < q^v := by dsimp [X,Y] at xy;exact_mod_cast xy
  have yun : Y < (p:ℝ)^(2*u) := by
    apply (Real.log_lt_log_iff yp (by positivity)).mp
    rw [ly,Real.log_pow];push_cast
    exact mul_lt_mul_of_pos_right sup lp
  have ynat : q^v < p^(2*u) := by dsimp [Y] at yun;exact_mod_cast yun
  have step : X+1 ≤ Y := by dsimp [X,Y];exact_mod_cast (show p^u+1 ≤ q^v by omega)
  have l:=Real.log_le_sub_one_of_pos (div_pos xp yp)
  rw [Real.log_div xp.ne' yp.ne'] at l
  have l':=mul_le_mul_of_nonneg_right l yp.le
  simp only [sub_mul,div_mul_cancel₀ _ yp.ne',one_mul] at l'
  have one : 1 ≤ d*(Y*Real.log p) := by
    nlinarith only [step,l',congrArg (fun w:ℝ=>w*Y) ld]
  have bnd : 2*B^2 < Y*(v*S)*Real.log p := by
    nlinarith only [mul_le_mul_of_nonneg_left one (show 0 ≤ 2*B^2 by positivity),
      mul_lt_mul_of_pos_right err (mul_pos yp lp)]
  have lp' : Real.log p ≤ p := by linarith [Real.log_le_sub_one_of_pos pr]
  have bounds := mul_lt_mul_of_pos_right sup (mul_pos yp lp)
  have bounds' := mul_le_mul yun.le lp' lp.le (by positivity : 0 ≤ (p:ℝ)^(2*u))
  have fin : B^2 < (u:ℝ)*(p:ℝ)^(2*u+1) := by
    rw [pow_succ (p:ℝ) (2*u)]
    nlinarith only [bnd,bounds,mul_le_mul_of_nonneg_left bounds' ur.le]
  exact ⟨lnat,ynat,by dsimp [B] at fin;exact_mod_cast fin⟩

end ThresholdBox
end

section
namespace FinitePrices
open Geometry

theorem lower_base_level {p q a b : ℕ} (hp : p.Prime) (pq : p < q) (hb : 2 ≤ b) (qa : q ≤ a+1)
    (high : p^(2*a+1) < q^(2*b+1)) : p ≤ b := by
  by_contra! bp
  have pr : (3:ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p by omega)
  have qr : (p:ℝ) < q := by exact_mod_cast pq
  have pp : 0 < (p:ℝ) := by linarith
  have qq : 0 < (q:ℝ) := pp.trans qr
  have pl : 1 ≤ Real.log p := (Real.le_log_iff_exp_le pp).mpr (Real.exp_one_lt_three.le.trans pr)
  have dl : Real.log p ≤ Real.log q := Real.log_le_log pp qr.le
  have co:=Real.log_le_sub_one_of_pos (div_pos qq pp)
  rw [Real.log_div qq.ne' pp.ne'] at co
  have rc:=mul_le_mul_of_nonneg_right co pp.le
  simp only [sub_mul,div_mul_cancel₀ _ pp.ne',one_mul] at rc
  have wx:=Real.log_lt_log (pow_pos pp (2*a+1)) (by exact_mod_cast high : (p:ℝ)^(2*a+1) < (q:ℝ)^(2*b+1))
  rw [Real.log_pow,Real.log_pow] at wx
  push_cast at wx
  have aa : (q:ℝ) ≤ a+1 := by exact_mod_cast qa
  have bb : (b:ℝ)+1 ≤ p := by exact_mod_cast bp
  nlinarith only [wx,rc,dl,mul_le_mul_of_nonneg_right aa (show 0 ≤ Real.log p by linarith),
    mul_le_mul_of_nonneg_right bb (show 0 ≤ Real.log q by linarith),
    mul_le_mul_of_nonneg_left pl (sub_nonneg.mpr qr.le)]

theorem support_order {p q a b : ℕ} {ε : ℝ} (hp : p.Prime) (hq : q.Prime) (pq : p < q)
    (ha : 0 < a) (hb : 0 < b) (he : 0<ε) (ep : (p:ℝ)^ε=((a:ℝ)+1)/a) (eq : (q:ℝ)^ε=((b:ℝ)+1)/b)
    (qa : q ≤ a+1) : p ≤ b := by
  by_cases one : b=1
  · subst b
    exact ((first_prime_exceeds_level hp hq pq ha he ep (by simpa using eq)).not_ge qa).elim
  exact lower_base_level hp pq (by omega) qa (necessary_power_window hp.pos pq ha hb he ep eq).2.2
end FinitePrices
end

section
namespace FinitePrices
open Geometry

theorem prime_log_gap {p : ℕ} (hp : p.Prime) (m : ℕ) :
    (m:ℝ)*Real.log p ≤ 49/25 ∨ 51/25 ≤ (m:ℝ)*Real.log p := by
  by_cases mz : m=0
  · subst m;norm_num
  have m1 : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have pp:=Real.log_pos (by exact_mod_cast hp.one_lt : (1:ℝ) < p)
  by_cases two : p=2
  · subst p
    norm_num at pp ⊢
    by_cases sm : m ≤ 2
    · left
      have h:=mul_le_mul_of_nonneg_right (show (m:ℝ) ≤ 2 by exact_mod_cast sm) pp.le
      norm_num at h
      linarith [Real.log_two_lt_d9]
    · right
      have h:=mul_le_mul_of_nonneg_right (show (3:ℝ) ≤ m by exact_mod_cast (show 3 ≤ m by omega)) pp.le
      norm_num at h
      linarith [Real.log_two_gt_d9]
  by_cases high : 8 ≤ p
  · right
    have u:=Real.log_le_log (by norm_num : (0:ℝ) < 2^3) (show (2:ℝ)^3 ≤ p by exact_mod_cast high)
    rw [Real.log_pow] at u
    norm_num at u
    linarith [mul_le_mul_of_nonneg_right m1 pp.le,Real.log_two_gt_d9]
  have lo:=Real.log_le_log (by norm_num : (0:ℝ) < 3) (show (3:ℝ) ≤ p by exact_mod_cast (show 3 ≤ p by have := hp.two_le;omega))
  have hi:=Real.log_le_log (by exact_mod_cast hp.pos : (0:ℝ) < p) (show (p:ℝ) ≤ 7 by exact_mod_cast (show p ≤ 7 by omega))
  have c:=Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2/3)
  rw [Real.log_div (by norm_num) (by norm_num)] at c
  have d:=Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 7/2^3)
  rw [Real.log_div (by norm_num) (by norm_num),Real.log_pow] at d
  norm_num at c d
  by_cases one : m=1
  · left;subst m;push_cast;linarith [Real.log_two_lt_d9]
  · right
    have h:=mul_le_mul_of_nonneg_right (show (2:ℝ) ≤ m by exact_mod_cast (show 2 ≤ m by omega)) pp.le
    linarith [Real.log_two_gt_d9]

private theorem edge_bounds {b : ℝ} (bb : 65 ≤ b) :
    let J:=Real.log ((b+1)/b)
    0 < J ∧ |(2*b+1)*J-2| ≤ 1/64 ∧ Real.log (b+1) ≤ b/12 := by
  let J:=Real.log ((b+1)/b)
  intro J'
  change 0 < J ∧ _ ∧ _
  have bp : 0 < b := by linarith
  have bp1 : 0 < b+1 := by linarith
  have jp : 0 < J := Real.log_pos ((lt_div_iff₀ bp).mpr (by linarith))
  have h:=Real.log_le_sub_one_of_pos (div_pos bp1 bp)
  have g:=Real.log_le_sub_one_of_pos (div_pos bp bp1)
  have v:=mul_le_mul_of_nonneg_right h bp.le
  have w:=mul_le_mul_of_nonneg_right g bp1.le
  simp only [sub_mul,div_mul_cancel₀ _ bp.ne',one_mul] at v
  simp only [sub_mul,div_mul_cancel₀ _ bp1.ne',one_mul] at w
  have inv : Real.log (b/(b+1))= -J := by dsimp [J];rw [Real.log_div bp.ne' bp1.ne',Real.log_div bp1.ne' bp.ne'];ring
  rw [inv] at w
  change J*b≤_ at v
  have sm : J ≤ 1/64 := by nlinarith only [v,mul_le_mul_of_nonneg_right bb jp.le,jp]
  have e:=Real.log_le_sub_one_of_pos (show 0 < (b+1)/2^6 by positivity)
  rw [Real.log_div bp1.ne' (by norm_num),Real.log_pow] at e
  norm_num at e
  refine ⟨jp,abs_le.mpr ⟨?_,?_⟩,?_⟩
  · change _ ≤ (2*b+1)*J-2;nlinarith only [w,sm]
  · change (2*b+1)*J-2≤_;nlinarith only [v,sm]
  · linarith [Real.log_two_lt_d9]

theorem incompatible_edge {p q a b s t : ℕ} {S : ℝ} (hp : p.Prime) (hq : q.Prime)
    (bb : 65 ≤ b) (tp : 0 < t) (slope : S*Real.log p=Real.log q)
    (cen : 0 < (2*(b:ℝ)+1)*S-(2*(a:ℝ)+1))
    (err : 2*(2*(b:ℝ)+1)*((2*(b:ℝ)+1)*S-(2*(a:ℝ)+1)) < S)
    (pair : (b=p^s ∧ b+1=q^t) ∨ (b=q^t ∧ b+1=p^s)) : False := by
  let B:ℝ:=2*b+1
  let A:ℝ:=2*a+1
  let E:=B*S-A
  let J:=Real.log (((b:ℝ)+1)/b)
  let n:ℤ:=(t:ℤ)*(2*a+1)-s*(2*b+1)
  have pp:=Real.log_pos (by exact_mod_cast hp.one_lt : (1:ℝ) < p)
  have br : (65:ℝ) ≤ b := by exact_mod_cast bb
  have tr : (0:ℝ) < t := by exact_mod_cast tp
  have bp : (0:ℝ) < b := by linarith
  have bc : 0 < B := by dsimp [B];positivity
  have ⟨jp,ed,lg⟩:=edge_bounds br
  change 0 < J at jp
  change |B*J-2| ≤ 1/64 at ed
  have lelog (z : ℕ) (e : z=q^t) : Real.log z=(t:ℝ)*Real.log q := by rw [e,Nat.cast_pow,Real.log_pow]
  have lelog' (z : ℕ) (e : z=p^s) : Real.log z=(s:ℝ)*Real.log p := by rw [e,Nat.cast_pow,Real.log_pow]
  have ja : J=Real.log ((b:ℝ)+1)-Real.log b := Real.log_div (show (b:ℝ)+1≠0 by positivity) bp.ne'
  have val : (t:ℝ)*Real.log q ≤ Real.log ((b:ℝ)+1) := by
    rcases pair with h|h
    · simpa using (lelog _ h.2).symm.le
    · rw [←lelog _ h.1];exact Real.log_le_log bp (by linarith)
  change 0 < E at cen
  change 2*B*E < S at err
  have pm := mul_lt_mul_of_pos_right err (mul_pos tr pp)
  have sp := congrArg (fun w:ℝ => (t:ℝ)*w) slope
  have ecut : (t:ℝ)*E*Real.log p < 1/48 := by
    by_contra! bad
    have m:=mul_le_mul_of_nonneg_left bad (show 0 ≤ 2*B by positivity)
    dsimp only [B] at m pm
    nlinarith only [pm,sp,val,lg,m]
  have ep : 0 < (t:ℝ)*E*Real.log p := mul_pos (mul_pos tr cen) pp
  have ni : (n:ℝ)=(t:ℝ)*A-s*B := by dsimp [n,A,B];push_cast;rfl
  have window : 49/25 < |(n:ℝ)*Real.log p| ∧ |(n:ℝ)*Real.log p| < 51/25 := by
    have zz:=abs_le.mp ed
    have ident : (n:ℝ)*Real.log p=B*((t:ℝ)*Real.log q-s*Real.log p)-t*E*Real.log p := by
      rw [ni,←slope];dsimp [E];ring
    rw [ident]
    rcases pair with h|h
    · have u:=lelog _ h.2;have v:=lelog' _ h.1;push_cast at u
      rw [show (t:ℝ)*Real.log q-s*Real.log p=J by linarith] 
      rw [abs_of_pos (by linarith : 0 < B*J-t*E*Real.log p)]
      constructor <;> linarith
    · have u:=lelog _ h.1;have v:=lelog' _ h.2;push_cast at v
      rw [show (t:ℝ)*Real.log q-s*Real.log p= -J by linarith]
      rw [abs_of_neg (by nlinarith only [mul_pos bc jp,ep] : B*(-J)-t*E*Real.log p < 0)]
      constructor <;> nlinarith only [zz.1,zz.2,ep,ecut]
  have h:=prime_log_gap hp n.natAbs
  simp only [Nat.cast_natAbs,Int.cast_abs,abs_mul,abs_of_pos pp] at h window
  rcases h with h|h <;> linarith only [h,window.1,window.2]

end FinitePrices
end

section
namespace FinitePrices
open Geometry
private theorem numeric_pair {p q a b top : ℕ} {ε : ℝ} (hp:p.Prime) (hq:q.Prime) (pq:p < q) (ha:0 < a) (hb:0 < b) (he:0<ε)
    (ep : (p:ℝ)^ε=((a:ℝ)+1)/a) (eq : (q:ℝ)^ε=((b:ℝ)+1)/b)
    (bound : q^(2*b+1) ≤ p^(2*top+1)) (C : List (ℕ×ℕ))
    (done : ∀ a∈List.range top, q^b < p^a → p^(2*a+1) < q^(2*b+1) →
      ∃ v∈C, (p^v.1 < q^v.2 ∧ (b+1)^v.2*a^v.1 < (a+1)^v.1*b^v.2) ∨
             (q^v.2 < p^v.1 ∧ (a+1)^v.1*b^v.2 < (b+1)^v.2*a^v.1)) : False := by
  have ⟨_,lo,hi⟩:=necessary_power_window hp.pos pq ha hb he ep eq
  have atp : a < top := by
    by_contra! bad
    exact (hi.trans_le bound).not_ge (Nat.pow_le_pow_right hp.pos (by omega))
  obtain ⟨v,_,e⟩:=done a (List.mem_range.mpr atp) lo hi
  exact no_strict_cut hp hq ha hb he ep eq ⟨v.1,v.2,e⟩

theorem base_pair_small {a b p q : ℕ} {ε : ℝ} (hp:p.Prime) (hq:q.Prime) (pq:p < q) (ha:0 < a) (hb:2 ≤ b) (sm:b ≤ 64)
    (he:0<ε) (ep : (p:ℝ)^ε=((a:ℝ)+1)/a) (eq : (q:ℝ)^ε=((b:ℝ)+1)/b)
    (u : IsPrimePow b) (v : IsPrimePow (b+1))
    (pair : (p=b.minFac ∧ q=(b+1).minFac) ∨ (q=b.minFac ∧ p=(b+1).minFac)) : False := by
  have ranges : b∈([2,3,4,7,8,16,31]:List ℕ) := by
    have cert : ∀ j∈List.range 65, 2 ≤ j → j.minFac^(j.factorization j.minFac)=j →
        (j+1).minFac^((j+1).factorization (j+1).minFac)=j+1 → j∈([2,3,4,7,8,16,31]:List ℕ) := by decide +kernel
    exact cert b (List.mem_range.mpr (by omega)) hb u.minFac_pow_factorization_eq v.minFac_pow_factorization_eq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ranges
  rcases ranges with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have bases : p=2 ∧ q=3 := by
      rw [show Nat.minFac 2=2 by decide +kernel,show Nat.minFac (2+1)=3 by decide +kernel] at pair;omega
    obtain ⟨rfl,rfl⟩:=bases
    exact numeric_pair (top:=4) hp hq pq ha (by decide) he ep eq (by decide +kernel) [] (by decide +kernel)
  · have bases : p=2 ∧ q=3 := by
      rw [show Nat.minFac 3=3 by decide +kernel,show Nat.minFac (3+1)=2 by decide +kernel] at pair;omega
    obtain ⟨rfl,rfl⟩:=bases
    exact numeric_pair (top:=6) hp hq pq ha (by decide) he ep eq (by decide +kernel) [(19,12)] (by decide +kernel)
  · have bases : p=2 ∧ q=5 := by
      rw [show Nat.minFac 4=2 by decide +kernel,show Nat.minFac (4+1)=5 by decide +kernel] at pair;omega
    obtain ⟨rfl,rfl⟩:=bases
    exact numeric_pair (top:=10) hp hq pq ha (by decide) he ep eq (by decide +kernel) [] (by decide +kernel)
  · have bases : p=2 ∧ q=7 := by
      rw [show Nat.minFac 7=7 by decide +kernel,show Nat.minFac (7+1)=2 by decide +kernel] at pair;omega
    obtain ⟨rfl,rfl⟩:=bases
    exact numeric_pair (top:=21) hp hq pq ha (by decide) he ep eq (by decide +kernel) [(11,4)] (by decide +kernel)
  · have bases : p=2 ∧ q=3 := by
      rw [show Nat.minFac 8=2 by decide +kernel,show Nat.minFac (8+1)=3 by decide +kernel] at pair;omega
    obtain ⟨rfl,rfl⟩:=bases
    exact numeric_pair (top:=13) hp hq pq ha (by decide) he ep eq (by decide +kernel) [] (by decide +kernel)
  · have bases : p=2 ∧ q=17 := by
      rw [show Nat.minFac 16=2 by decide +kernel,show Nat.minFac (16+1)=17 by decide +kernel] at pair;omega
    obtain ⟨rfl,rfl⟩:=bases
    exact numeric_pair (top:=67) hp hq pq ha (by decide) he ep eq (by decide +kernel) [(49,12)] (by decide +kernel)
  · have bases : p=2 ∧ q=31 := by
      rw [show Nat.minFac 31=31 by decide +kernel,show Nat.minFac (31+1)=2 by decide +kernel] at pair;omega
    obtain ⟨rfl,rfl⟩:=bases
    exact numeric_pair (top:=156) hp hq pq ha (by decide) he ep eq (by decide +kernel) [(54,11),(79,16)] (by decide +kernel)
end FinitePrices
end

section
namespace FinitePrices
open Geometry

theorem lower_pair_impossible {p q a b s t : ℕ} {ε : ℝ}
    (hp : p.Prime) (hq : q.Prime) (pq : p < q) (ha : 0 < a) (bb : 2 ≤ b) (he : 0<ε)
    (ep : (p:ℝ)^ε=((a:ℝ)+1)/a) (eq : (q:ℝ)^ε=((b:ℝ)+1)/b)
    (pair : (b=p^s ∧ b+1=q^t) ∨ (b=q^t ∧ b+1=p^s)) : False := by
  have hb : 0 < b := by omega
  have sp : 0 < s := by
    by_contra! bad
    have z : s=0 := by omega
    rcases pair with h|h <;> simp [z] at h <;> omega
  have tp : 0 < t := by
    by_contra! bad
    have z : t=0 := by omega
    rcases pair with h|h <;> simp [z] at h <;> omega
  have c : 65 ≤ b := by
    by_contra! sm
    have pPow : IsPrimePow (p^s) := ⟨p,s,hp.prime,sp,rfl⟩
    have qPow : IsPrimePow (q^t) := ⟨q,t,hq.prime,tp,rfl⟩
    have pm : (p^s).minFac=p := hp.pow_minFac sp.ne'
    have qm : (q^t).minFac=q := hq.pow_minFac tp.ne'
    rcases pair with h|h
    · apply base_pair_small hp hq pq ha bb (by omega) he ep eq (h.1 ▸ pPow) (h.2 ▸ qPow)
      exact Or.inl ⟨h.1 ▸ pm.symm,h.2 ▸ qm.symm⟩
    · apply base_pair_small hp hq pq ha bb (by omega) he ep eq (h.1 ▸ qPow) (h.2 ▸ pPow)
      exact Or.inr ⟨h.1 ▸ qm.symm,h.2 ▸ pm.symm⟩
  have ba:=(necessary_power_window hp.pos pq ha hb he ep eq).1
  have logs:=OddRay.log_ratio_of_ties (by exact_mod_cast hp.one_lt) (by exact_mod_cast hq.pos)
    (by exact_mod_cast ha) (by exact_mod_cast hb) ep eq
  have ⟨cen,err⟩:=centered_error (by exact_mod_cast hb) (by exact_mod_cast ba) logs
  exact incompatible_edge hp hq c tp (div_mul_cancel₀ _ (Real.log_pos (by exact_mod_cast hp.one_lt : (1:ℝ) < p)).ne') cen err pair

theorem outside_lower {p q a b : ℕ} {ε : ℝ}
    (hp : p.Prime) (hq : q.Prime) (pq : p < q) (ha : 0 < a) (bb : 2 ≤ b) (he : 0<ε)
    (ep : (p:ℝ)^ε=((a:ℝ)+1)/a) (eq : (q:ℝ)^ε=((b:ℝ)+1)/b) :
    ∃ r : ℕ, r.Prime ∧ r≠p ∧ r≠q ∧ r∣b*(b+1) := by
  by_contra! no
  let r:=b.minFac
  let u:=(b+1).minFac
  have rp : r.Prime := Nat.minFac_prime (by omega)
  have up : u.Prime := Nat.minFac_prime (by omega)
  have rd : r∣b := Nat.minFac_dvd _
  have ud : u∣b+1 := Nat.minFac_dvd _
  have distinct {x:ℕ} (xp:x.Prime) (d:x∣b) (e:x∣b+1) : False :=
    xp.not_dvd_one (by simpa using Nat.dvd_sub e d)
  have ru : r≠u := fun h=>distinct rp rd (h ▸ ud)
  have divs {x : ℕ} (xp : x.Prime) (d : x∣b*(b+1)) : x=p ∨ x=q := by
    by_contra! z;exact no x xp z.1 z.2 d
  have rr:=divs rp (dvd_mul_of_dvd_left rd _)
  have uu:=divs up (dvd_mul_of_dvd_right ud _)
  have rt : IsPrimePow b := isPrimePow_iff_unique_prime_dvd.mpr ⟨r,⟨rp,rd⟩,by
    intro y hy
    have t:=divs hy.1 (dvd_mul_of_dvd_left hy.2 _)
    have yu : y≠u := fun h=>distinct hy.1 hy.2 (h ▸ ud)
    omega⟩
  have ut : IsPrimePow (b+1) := isPrimePow_iff_unique_prime_dvd.mpr ⟨u,⟨up,ud⟩,by
    intro y hy
    have t:=divs hy.1 (dvd_mul_of_dvd_right hy.2 _)
    have yr : y≠r := fun h=>distinct hy.1 (h ▸ rd) hy.2
    omega⟩
  have e1 : b=r^(b.factorization r) := rt.minFac_pow_factorization_eq.symm
  have e2 : b+1=u^((b+1).factorization u) := ut.minFac_pow_factorization_eq.symm
  rcases rr with rp'|rq'
  · have uq : u=q := by omega
    rw [rp'] at e1;rw [uq] at e2
    exact lower_pair_impossible hp hq pq ha bb he ep eq (Or.inl ⟨e1,e2⟩)
  · have ur : u=p := by omega
    rw [rq'] at e1;rw [ur] at e2
    exact lower_pair_impossible hp hq pq ha bb he ep eq (Or.inr ⟨e1,e2⟩)
end FinitePrices
end

section
namespace ShortRelation
open Geometry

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

private theorem log_height {a : ℕ} (ab : 64 ≤ a) : 6*Nat.log 2 (a+1) ≤ a := by
  let t:=Nat.log 2 (a+1)
  have tm : 6 ≤ t := Nat.le_log_of_pow_le (by decide) (by omega)
  have grow (v:ℕ) (hv:6 ≤ v) : 6*v+1 ≤ 2^v := by
    induction v,hv using Nat.le_induction with
    | base => decide
    | succ v h ih => rw [pow_succ];omega
  have h:=Nat.pow_log_le_self 2 (show a+1≠0 by omega)
  change 2^t ≤ a+1 at h
  have f:=grow t tm
  change 6*t ≤ a
  omega

theorem large_missing_lower_independent {p q a b : ℕ} {ε : ℝ}
    (hp : p.Prime) (hq : q.Prime) (pq : p < q) (ha : 0 < a) (hb : 0 < b) (he : 0<ε)
    (ep : (p:ℝ)^ε=((a:ℝ)+1)/a) (eq : (q:ℝ)^ε=((b:ℝ)+1)/b)
    (large : 64 ≤ a) (miss : ¬p∣a ∧ ¬p∣a+1 ∧ ¬p∣b ∧ ¬p∣b+1) :
    ¬∃ u v f g : ℤ, (u≠0 ∨ v≠0) ∧ (jump a)^u*(jump b)^v=(p:ℚ)^f*(q:ℚ)^g := by
  intro dep
  have ⟨ba,_,upper⟩:=necessary_power_window hp.pos pq ha hb he ep eq
  obtain ⟨i,j,k,l,nz,ib,jb,_,_,rel⟩:=short_relation hp hq pq.ne hb ba.le dep
  have kz:=absent_left hp hq pq.ne ha hb miss rel
  have ln:=(nonzero_base hp hq pq.ne ha hb he ep eq nz rel).resolve_left (not_not.mpr kz)
  have au:=log_height (by omega : 64 ≤ a)
  let t:=Nat.log 2 (a+1)
  have ht : 6*(t:ℝ) ≤ a := by exact_mod_cast au
  have lp:=Real.log_le_log (by norm_num : (0:ℝ) < 2) (by exact_mod_cast hp.two_le : (2:ℝ) ≤ p)
  have pl : 1/2 ≤ Real.log p := by linarith [Real.log_two_gt_d9]
  have ql:=Real.log_pos (by exact_mod_cast hq.one_lt : (1:ℝ) < q)
  have l1 : 1≤|(l:ℝ)| := by
    rw [←Int.cast_abs]
    exact_mod_cast (show 1≤|l| by have h:=abs_pos.mpr ln;omega)
  have cut:=relation_log_bound hp hq ba.le hb rel
  rw [kz] at cut
  simp only [Int.cast_zero,zero_mul,zero_add,abs_mul,abs_of_pos ql] at cut
  have il : (i.natAbs:ℝ) ≤ t := by exact_mod_cast ib
  have jl : (j.natAbs:ℝ) ≤ t := by exact_mod_cast jb
  have br : 1 ≤ (b:ℝ) := by exact_mod_cast hb
  have bq : (b:ℝ)*Real.log q ≤ 2*t := by
    nlinarith only [cut,il,jl,mul_le_mul_of_nonneg_left l1 (show 0 ≤ (b:ℝ)*Real.log q by positivity)]
  have lim := Real.log_lt_log (pow_pos (show 0 < (p:ℝ) by exact_mod_cast hp.pos) (2*a+1))
    (by exact_mod_cast upper : (p:ℝ)^(2*a+1) < (q:ℝ)^(2*b+1))
  rw [Real.log_pow,Real.log_pow] at lim
  push_cast at lim
  nlinarith only [lim,bq,ht,mul_le_mul_of_nonneg_right br ql.le,
    mul_le_mul_of_nonneg_left pl (show 0 ≤ 2*(a:ℝ)+1 by positivity)]
end ShortRelation
end

section
open Geometry

/-- First valuation level. The larger prime exceeds both upper endpoints. -/
def H1 : Prop :=
  ∀ p q a : ℕ, p.Prime → q.Prime → p < q → 1 < a → a+1 < q →
    q < p^a → p^(2*a+1) < q^3 →
    ∃ r s : ℕ, (p^r < q^s ∧ 2^s*a^r < (a+1)^r) ∨
      (q^s < p^r ∧ (a+1)^r < 2^s*a^r)

/-- Independent threshold rationals. At least one prime outside the two
bases divides the lower numerator or denominator. Each fixed centered
ratio and smaller prime gives an explicit finite range. -/
def H2 : Prop :=
  ∀ p q a b r : ℕ, p.Prime → q.Prime → p < q → 2 ≤ b → b < a →
    r.Prime → r≠p → r≠q → r∣b*(b+1) → (q ≤ a+1 → p ≤ b) →
    (∀ u v : ℕ, 0 < u → 0 < v → (2*a+1)*v=(2*b+1)*u →
      p^u < q^v ∧ q^v < p^(2*u) ∧ (2*b+1)^2 < u*p^(2*u+1)) →
    (¬∃ i j k l : ℤ, (i≠0 ∨ j≠0) ∧
      (((a:ℚ)+1)/a)^i*(((b:ℚ)+1)/b)^j=(p:ℚ)^k*(q:ℚ)^l) →
    ∃ c d : ℕ, (p^c < q^d ∧ (b+1)^d*a^c < (a+1)^c*b^d) ∨
      (q^d < p^c ∧ (a+1)^c*b^d < (b+1)^d*a^c)

/-- Dependent threshold rationals. One outside valuation fixes the jump
coefficients, with the coefficient of the upper jump nonzero. -/
def H3 : Prop :=
  ∀ p q a b r : ℕ, p.Prime → q.Prime → p < q → 2 ≤ b → b < a →
    r.Prime → r≠p → r≠q → r∣b*(b+1) → (q ≤ a+1 → p ≤ b) →
    (64 ≤ a → p∣a ∨ p∣a+1 ∨ p∣b ∨ p∣b+1) →
    let A:ℚ:=((a:ℚ)+1)/a
    let B:ℚ:=((b:ℚ)+1)/b
    let i:=padicValRat r B
    let j:= -padicValRat r A
    let k:=i*padicValRat p A+j*padicValRat p B
    let l:=i*padicValRat q A+j*padicValRat q B
    i≠0 → i.natAbs ≤ Nat.log 2 (b+1) → j.natAbs ≤ Nat.log 2 (a+1) →
    (k≠0 ∨ l≠0) → A^i*B^j=(p:ℚ)^k*(q:ℚ)^l →
    (b:ℝ)*|(k:ℝ)*Real.log p+(l:ℝ)*Real.log q| ≤ (i.natAbs:ℝ)+j.natAbs →
    ∃ c d : ℕ, (p^c < q^d ∧ (b+1)^d*a^c < (a+1)^c*b^d) ∨
      (q^d < p^c ∧ (a+1)^c*b^d < (b+1)^d*a^c)

theorem separation (first : H1) (independent : H2) (dependent : H3)
    {p q a b : ℕ} {ε : ℝ} (hp : p.Prime) (hq : q.Prime) (pq : p < q)
    (ha : 0 < a) (hb : 0 < b) (he : 0<ε)
    (ep : (p:ℝ)^ε=((a:ℝ)+1)/a) (eq : (q:ℝ)^ε=((b:ℝ)+1)/b) : False := by
  have ⟨ba,lo,hi⟩:=necessary_power_window hp.pos pq ha hb he ep eq
  have reject:=no_strict_cut hp hq ha hb he ep eq
  by_cases one : b=1
  · subst b
    have qa:=first_prime_exceeds_level hp hq pq ha he ep (by simpa using eq)
    apply reject
    simpa using first p q a hp hq pq ba qa (by simpa using lo) (by simpa using hi)
  have bb : 2 ≤ b := by omega
  obtain ⟨r,hr,rp,rq,rd⟩:=FinitePrices.outside_lower hp hq pq ha bb he ep eq
  have order:=FinitePrices.support_order hp hq pq ha hb he ep eq
  let A:=ShortRelation.jump a
  let B:=ShortRelation.jump b
  by_cases rel : ∃ i j k l : ℤ, (i≠0 ∨ j≠0) ∧ A^i*B^j=(p:ℚ)^k*(q:ℚ)^l
  · have supp (large : 64 ≤ a) : p∣a ∨ p∣a+1 ∨ p∣b ∨ p∣b+1 := by
      by_contra! miss
      exact ShortRelation.large_missing_lower_independent hp hq pq ha hb he ep eq large miss rel
    have ib := ShortRelation.neighbor_height hr hb (le_refl b)
    have jb := ShortRelation.neighbor_height hr ha (le_refl a)
    have nz : padicValRat r B≠0 := ShortRelation.neighbor_nonzero hr hb rd
    have az : 0 < A := by dsimp [A,ShortRelation.jump];positivity
    have bz : 0 < B := by dsimp [B,ShortRelation.jump];positivity
    let i:=padicValRat r B
    let j:= -padicValRat r A
    let k:=i*padicValRat p A+j*padicValRat p B
    let l:=i*padicValRat q A+j*padicValRat q B
    have e : A^i*B^j=(p:ℚ)^k*(q:ℚ)^l := by
      simpa only [i,j,k,l,one_mul] using
        (ShortRelation.rank_test hp hq pq.ne hr rp rq az bz (Or.inl nz) 1 (by decide)).2 rel
    have nzb := ShortRelation.nonzero_base hp hq pq.ne ha hb he ep eq (Or.inl nz) e
    have bd := ShortRelation.relation_log_bound hp hq ba.le hb e
    apply reject (dependent p q a b r hp hq pq bb ba hr rp rq rd order supp nz ib ?_ nzb e bd)
    simpa [ShortRelation.jump] using jb
  · have logs:=OddRay.log_ratio_of_ties (by exact_mod_cast hp.one_lt) (by exact_mod_cast hq.pos)
      (by exact_mod_cast ha) (by exact_mod_cast hb) ep eq
    obtain ⟨cen,err⟩:=centered_error (by exact_mod_cast hb) (by exact_mod_cast ba) logs
    have slope:=div_mul_cancel₀ (Real.log q) (Real.log_pos (by exact_mod_cast hp.one_lt : (1:ℝ) < p)).ne'
    apply reject (independent p q a b r hp hq pq bb ba hr rp rq rd order ?_ rel)
    intro u v hu hv ray
    exact ThresholdBox.centered_box hp.one_lt hq.pos hb hu hv ray slope cen err

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a000705.main := by
  intro h1 h2 h3 m n hm hn mn gap
  obtain ⟨ε,he,bm,bn⟩ := shc_common_exponent m n hm hn mn gap
  apply A705.ratio_of_unique_threshold hm.1 hn.1 mn he bm bn
  intro p q a b hp hq diff ha hb ep eq
  rcases lt_or_gt_of_ne diff with pq|qp
  · exact separation h1 h2 h3 hp hq pq ha hb he ep eq
  · exact separation h1 h2 h3 hq hp qp hb ha he eq ep
end

end OMA.R_oeis_a000705_R6
