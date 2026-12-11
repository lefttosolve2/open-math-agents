import OMAStatements.S_oeis_a000705

-- Credit: @zainhash.
/-!
At a simultaneous tie let p < q be the primes and a > b their levels.
The dependent branch with b at least two has bit-height at most 15,472,732.
In one of the two rows, the p,q-free parts of the consecutive endpoints
either have product dividing the level gap or separately divide its two
neighbors. This follows by comparing the paired powers at the other primes.
Hermite divided differences and grouped factorial bounds control the height.
-/
namespace OMA.R_oeis_a000705_R8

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
        change Real.exp (-(s:ℝ)*y)*G y≤_ at gg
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
  change |nodeAtom a d x-y|≤_
  rw [nodeAtom,val]
  dsimp only [y]
  rw [←sub_div,←mul_sub,abs_div,abs_mul,abs_of_nonneg (pow_nonneg pi.le _),
    abs_of_pos (show 0 < (d.factorial:ℝ) by positivity)]
  apply (div_le_self (by positivity) (by exact_mod_cast Nat.factorial_pos d)).trans
  have powb : |x^d-T^d|≤|x-T| *n*X^n := by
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

theorem side_budget (b : ℕ) : 384*(b+13)+2*(b+12)+1 ≤ 2^(2*(b+12)) := by
  induction b with
  | zero => decide
  | succ b ih =>
    rw [show 2*(b+1+12)=2*(b+12)+2 by omega,pow_add]
    omega

theorem outer_budget (b : ℕ) : 1+3*(464+32*b) < 2^(b+12) := by
  induction b with
  | zero => decide
  | succ b ih => rw [show b+1+12=b+12+1 by omega,pow_succ];omega

theorem sharp_budget (b : ℕ) {B X V p : ℕ} (n : ℕ) (en : n=2^(2*(b+12)))
    (d : ℕ) (ed : d=16*n) (lb : B ≤ 512^d) (xb : X ≤ 2^(b+8))
    (vb : V ≤ 2^(6*(b+13))) (pb : p ≤ 2^(24*(b+13))) :
    let D:=B*n.factorial*V^n
    let U:=2^((464+32*b)*n)
    2*D*p^16*X^d ≤ d.factorial ∧ D ≤ U ∧ 2^d*p^16*n*X^n ≤ U ∧ 2^d*d.factorial ≤ U := by
  intro D U
  have n2 : n ≤ 2^(2*(b+12)) := en.le
  have lb' : B ≤ 2^(9*d) := lb.trans_eq (by rw [pow_mul];rfl)
  have f := (Nat.factorial_le_pow n).trans (pow2 n2 n)
  have v := pow2 vb n
  have p16 := pow2 pb 16
  have x16 := pow2 xb d
  have nt := side_budget b
  rw [←en] at nt
  have np {r s : ℕ} (rs : r ≤ s) : 2^r ≤ 2^s := Nat.pow_le_pow_right (by decide) rs
  have fn:=fstep n (15*n)
  rw [show n+15*n=d by omega] at fn
  have prod : 2*B*V^n*p^16*X^d ≤ n^(15*n) := by
    have le:=mul2 (mul2 (mul2 (mul2 (show 2 ≤ 2^1 by decide) lb') v) p16) x16
    apply le.trans
    calc
      _ ≤ 2^((2*(b+12))*(15*n)) := by
        apply np
        rw [ed]
        nlinarith only [nt,show 0 ≤ b*n by omega,show 0 ≤ n by omega]
      _ = n^(15*n) := by rw [pow_mul,←en]
  refine ⟨?_,?_,?_,?_⟩
  · exact (show 2*D*p^16*X^d=n.factorial*(2*B*V^n*p^16*X^d) by dsimp [D];ring) ▸
      (Nat.mul_le_mul_left _ prod).trans fn
  · apply (mul2 (mul2 lb' f) v).trans
    apply np
    rw [ed]
    nlinarith only [show 0 ≤ b*n by omega,show 0 ≤ n by omega]
  · apply (mul2 (mul2 (mul2 (le_refl (2^d)) p16) n2) (pow2 xb n)).trans
    apply np
    rw [ed]
    nlinarith only [nt,show 0 ≤ b*n by omega,show 0 ≤ n by omega]
  · have dc : d ≤ 2^(4+2*(b+12)) := ed ▸ mul2 (by decide : 16 ≤ 2^4) n2
    apply (mul2 (le_refl (2^d)) ((Nat.factorial_le_pow d).trans (pow2 dc d))).trans
    apply np
    rw [ed];ring_nf;omega

theorem X_window (b : ℕ) : 18*(b+13)+1 ≤ 2^(b+8) := by
  induction b with
  | zero => decide
  | succ b ih => rw [show b+1+8=b+8+1 by omega,pow_succ];omega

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
  · have za : (1:ℝ)≤|(z:ℝ)| := by exact_mod_cast Int.one_le_abs zz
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
  have trivial (e : 1≤|(V:ℝ)*Real.log p-M|) : b ≤ 48*U^2*T^5 := by
    have bR:=Nat.cast_nonneg (α:=ℝ) b
    exact_mod_cast (show (b:ℝ) ≤ 48*(U:ℝ)^2*(T:ℝ)^5 by
      nlinarith only [mul_le_mul_of_nonneg_left e bR,residual,mul_le_mul_of_nonneg_right u2 t5,t5])
  by_cases far : 1≤|(V:ℝ)*Real.log p-M|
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
  · change t+1≤_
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
  change 2*(k*j-i*l).natAbs≤_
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
    (hp : p.Prime) (hq : q.Prime) (pq : p≠q) (ha : 0 < a) (hb : 0 < b) (he : 0<ε)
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
    (ha : 0 < a) (bb : 3 ≤ b) (he : 0<ε) (qa : q ≤ a+1)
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
  have separate : 1≤|A-F*B| := by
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
  change (b:ℝ)*n≤_ at high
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
    change ((z:ℤ)*e-x*f).natAbs≤_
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
    (ha:0 < a) (bb:3 ≤ b) (he:0<ε) (qa:q ≤ a+1)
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
    (ha:0 < a) (bb:3 ≤ b) (he:0<ε) (qa:q ≤ a+1)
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
    padicValNat r (x^m-1)≤ padicValNat r (x-1)+padicValNat r m := by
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
    (ha:0 < a) (bb:2 ≤ b) (he:0<ε) (ep:(p:ℝ)^ε=((a:ℝ)+1)/a) (eq:(q:ℝ)^ε=((b:ℝ)+1)/b)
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
    (hp : p.Prime) (hq : q.Prime) (pq : p < q) (ha : 0 < a) (he : 0<ε)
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
    (he:0<ε) (ep:(p:ℝ)^ε=((a:ℝ)+1)/a) (eq:(q:ℝ)^ε=((b:ℝ)+1)/b)
    (low:N^s < p^r) (lo:(a+1)^r*b^s < (b+1)^s*a^r)
    (high:p^u < (N+1)^v) (hi:(b+1)^v*a^u < (a+1)^u*b^v) : False := by
  apply no_strict_cut hp hq ha hb he ep eq
  rcases le_or_gt q N with l|h
  · exact ⟨r,s,Or.inr ⟨(Nat.pow_le_pow_left l s).trans_lt low,lo⟩⟩
  · exact ⟨u,v,Or.inl ⟨high.trans_le (Nat.pow_le_pow_left h v),hi⟩⟩


private theorem omit_2_2 {q:ℕ} {ε:ℝ} (hq:q.Prime) (he:0<ε)
    (ep:(2:ℝ)^ε=((2:ℝ)+1)/2) (eq:(q:ℝ)^ε=((1:ℝ)+1)/1) : False := by
  exact bracket (p:=2) (a:=2) (b:=1) (N:=3) (r:=5) (s:=3) (u:=7) (v:=4)
    (by decide) hq (by decide) (by decide) he ep (by simpa using eq) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem omit_2_3 {q:ℕ} {ε:ℝ} (hq:q.Prime) (he:0<ε)
    (ep:(2:ℝ)^ε=((3:ℝ)+1)/3) (eq:(q:ℝ)^ε=((1:ℝ)+1)/1) : False := by
  exact bracket (p:=2) (a:=3) (b:=1) (N:=5) (r:=7) (s:=3) (u:=5) (v:=2)
    (by decide) hq (by decide) (by decide) he ep (by simpa using eq) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem omit_2_4 {q:ℕ} {ε:ℝ} (hq:q.Prime) (he:0<ε)
    (ep:(2:ℝ)^ε=((4:ℝ)+1)/4) (eq:(q:ℝ)^ε=((1:ℝ)+1)/1) : False := by
  exact bracket (p:=2) (a:=4) (b:=1) (N:=8) (r:=31) (s:=10) (u:=19) (v:=6)
    (by decide) hq (by decide) (by decide) he ep (by simpa using eq) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem omit_2_5 {q:ℕ} {ε:ℝ} (hq:q.Prime) (he:0<ε)
    (ep:(2:ℝ)^ε=((5:ℝ)+1)/5) (eq:(q:ℝ)^ε=((1:ℝ)+1)/1) : False := by
  exact bracket (p:=2) (a:=5) (b:=1) (N:=13) (r:=15) (s:=4) (u:=118) (v:=31)
    (by decide) hq (by decide) (by decide) he ep (by simpa using eq) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem omit_2_6 {q:ℕ} {ε:ℝ} (hq:q.Prime) (he:0<ε)
    (ep:(2:ℝ)^ε=((6:ℝ)+1)/6) (eq:(q:ℝ)^ε=((1:ℝ)+1)/1) : False := by
  exact bracket (p:=2) (a:=6) (b:=1) (N:=22) (r:=58) (s:=13) (u:=9) (v:=2)
    (by decide) hq (by decide) (by decide) he ep (by simpa using eq) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem omit_2_7 {q:ℕ} {ε:ℝ} (hq:q.Prime) (he:0<ε)
    (ep:(2:ℝ)^ε=((7:ℝ)+1)/7) (eq:(q:ℝ)^ε=((1:ℝ)+1)/1) : False := by
  exact bracket (p:=2) (a:=7) (b:=1) (N:=36) (r:=57) (s:=11) (u:=26) (v:=5)
    (by decide) hq (by decide) (by decide) he ep (by simpa using eq) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem omit_2_8 {q:ℕ} {ε:ℝ} (hq:q.Prime) (he:0<ε)
    (ep:(2:ℝ)^ε=((8:ℝ)+1)/8) (eq:(q:ℝ)^ε=((1:ℝ)+1)/1) : False := by
  exact bracket (p:=2) (a:=8) (b:=1) (N:=59) (r:=153) (s:=26) (u:=53) (v:=9)
    (by decide) hq (by decide) (by decide) he ep (by simpa using eq) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem omit_2_9 {q:ℕ} {ε:ℝ} (hq:q.Prime) (he:0<ε)
    (ep:(2:ℝ)^ε=((9:ℝ)+1)/9) (eq:(q:ℝ)^ε=((1:ℝ)+1)/1) : False := by
  exact bracket (p:=2) (a:=9) (b:=1) (N:=95) (r:=46) (s:=7) (u:=79) (v:=12)
    (by decide) hq (by decide) (by decide) he ep (by simpa using eq) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem omit_2_10 {q:ℕ} {ε:ℝ} (hq:q.Prime) (he:0<ε)
    (ep:(2:ℝ)^ε=((10:ℝ)+1)/10) (eq:(q:ℝ)^ε=((1:ℝ)+1)/1) : False := by
  exact bracket (p:=2) (a:=10) (b:=1) (N:=154) (r:=189) (s:=26) (u:=80) (v:=11)
    (by decide) hq (by decide) (by decide) he ep (by simpa using eq) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem omit_2_11 {q:ℕ} {ε:ℝ} (hq:q.Prime) (he:0<ε)
    (ep:(2:ℝ)^ε=((11:ℝ)+1)/11) (eq:(q:ℝ)^ε=((1:ℝ)+1)/1) : False := by
  exact bracket (p:=2) (a:=11) (b:=1) (N:=250) (r:=470) (s:=59) (u:=239) (v:=30)
    (by decide) hq (by decide) (by decide) he ep (by simpa using eq) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem omit_2_12 {q:ℕ} {ε:ℝ} (hq:q.Prime) (he:0<ε)
    (ep:(2:ℝ)^ε=((12:ℝ)+1)/12) (eq:(q:ℝ)^ε=((1:ℝ)+1)/1) : False := by
  exact bracket (p:=2) (a:=12) (b:=1) (N:=404) (r:=355) (s:=41) (u:=433) (v:=50)
    (by decide) hq (by decide) (by decide) he ep (by simpa using eq) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem omit_2_13 {q:ℕ} {ε:ℝ} (hq:q.Prime) (he:0<ε)
    (ep:(2:ℝ)^ε=((13:ℝ)+1)/13) (eq:(q:ℝ)^ε=((1:ℝ)+1)/1) : False := by
  exact bracket (p:=2) (a:=13) (b:=1) (N:=654) (r:=2198) (s:=235) (u:=290) (v:=31)
    (by decide) hq (by decide) (by decide) he ep (by simpa using eq) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem omit_2_14 {q:ℕ} {ε:ℝ} (hq:q.Prime) (he:0<ε)
    (ep:(2:ℝ)^ε=((14:ℝ)+1)/14) (eq:(q:ℝ)^ε=((1:ℝ)+1)/1) : False := by
  exact bracket (p:=2) (a:=14) (b:=1) (N:=1057) (r:=432) (s:=43) (u:=643) (v:=64)
    (by decide) hq (by decide) (by decide) he ep (by simpa using eq) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem omit_2_15 {q:ℕ} {ε:ℝ} (hq:q.Prime) (he:0<ε)
    (ep:(2:ℝ)^ε=((15:ℝ)+1)/15) (eq:(q:ℝ)^ε=((1:ℝ)+1)/1) : False := by
  exact bracket (p:=2) (a:=15) (b:=1) (N:=1710) (r:=537) (s:=50) (u:=827) (v:=77)
    (by decide) hq (by decide) (by decide) he ep (by simpa using eq) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem omit_2_16 {q:ℕ} {ε:ℝ} (hq:q.Prime) (he:0<ε)
    (ep:(2:ℝ)^ε=((16:ℝ)+1)/16) (eq:(q:ℝ)^ε=((1:ℝ)+1)/1) : False := by
  exact bracket (p:=2) (a:=16) (b:=1) (N:=2765) (r:=343) (s:=30) (u:=1635) (v:=143)
    (by decide) hq (by decide) (by decide) he ep (by simpa using eq) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem omit_3_2 {q:ℕ} {ε:ℝ} (hq:q.Prime) (he:0<ε)
    (ep:(3:ℝ)^ε=((2:ℝ)+1)/2) (eq:(q:ℝ)^ε=((1:ℝ)+1)/1) : False := by
  exact bracket (p:=3) (a:=2) (b:=1) (N:=6) (r:=5) (s:=3) (u:=7) (v:=4)
    (by decide) hq (by decide) (by decide) he ep (by simpa using eq) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem omit_3_3 {q:ℕ} {ε:ℝ} (hq:q.Prime) (he:0<ε)
    (ep:(3:ℝ)^ε=((3:ℝ)+1)/3) (eq:(q:ℝ)^ε=((1:ℝ)+1)/1) : False := by
  exact bracket (p:=3) (a:=3) (b:=1) (N:=14) (r:=53) (s:=22) (u:=17) (v:=7)
    (by decide) hq (by decide) (by decide) he ep (by simpa using eq) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem omit_3_8 {q:ℕ} {ε:ℝ} (hq:q.Prime) (he:0<ε)
    (ep:(3:ℝ)^ε=((8:ℝ)+1)/8) (eq:(q:ℝ)^ε=((1:ℝ)+1)/1) : False := by
  exact bracket (p:=3) (a:=8) (b:=1) (N:=642) (r:=153) (s:=26) (u:=206) (v:=35)
    (by decide) hq (by decide) (by decide) he ep (by simpa using eq) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem omit_5_4 {q:ℕ} {ε:ℝ} (hq:q.Prime) (he:0<ε)
    (ep:(5:ℝ)^ε=((4:ℝ)+1)/4) (eq:(q:ℝ)^ε=((1:ℝ)+1)/1) : False := by
  exact bracket (p:=5) (a:=4) (b:=1) (N:=148) (r:=59) (s:=19) (u:=87) (v:=28)
    (by decide) hq (by decide) (by decide) he ep (by simpa using eq) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem omit_7_7 {q:ℕ} {ε:ℝ} (hq:q.Prime) (he:0<ε)
    (ep:(7:ℝ)^ε=((7:ℝ)+1)/7) (eq:(q:ℝ)^ε=((1:ℝ)+1)/1) : False := by
  exact bracket (p:=7) (a:=7) (b:=1) (N:=24367) (r:=1822) (s:=351) (u:=2964) (v:=571)
    (by decide) hq (by decide) (by decide) he ep (by simpa using eq) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem first_small {p q a:ℕ} {ε:ℝ} (hp:p.Prime) (hq:q.Prime) (pq:p < q) (ha:0 < a) (he:0<ε)
    (ep:(p:ℝ)^ε=((a:ℝ)+1)/a) (eq:(q:ℝ)^ε=((1:ℝ)+1)/1)
    (dep:∃ i j k l:ℤ, (i≠0 ∨ j≠0) ∧ (jump a)^i*(jump 1)^j=(p:ℚ)^k*(q:ℚ)^l) :
    (p=2 ∧ 16 < a) ∨ (17 ≤ p ∧ ((a=p ∧ ∃ t:ℕ,t.Prime ∧ a+1=2^t) ∨
      (a+1=p ∧ ∃ t:ℕ,a=2^(2^t)))) := by
  have ba:=(necessary_power_window (b:=1) hp.pos pq ha (by decide) he ep (by simpa using eq)).1
  obtain ⟨i,j,k,l,nz,r⟩:=dep
  rcases dependent_first_shape hp hq pq ha he ep eq nz r with p2|shape
  · subst p
    refine Or.inl ⟨rfl,?_⟩
    by_contra! sm
    interval_cases a
    · exact omit_2_2 hq he ep eq
    · exact omit_2_3 hq he ep eq
    · exact omit_2_4 hq he ep eq
    · exact omit_2_5 hq he ep eq
    · exact omit_2_6 hq he ep eq
    · exact omit_2_7 hq he ep eq
    · exact omit_2_8 hq he ep eq
    · exact omit_2_9 hq he ep eq
    · exact omit_2_10 hq he ep eq
    · exact omit_2_11 hq he ep eq
    · exact omit_2_12 hq he ep eq
    · exact omit_2_13 hq he ep eq
    · exact omit_2_14 hq he ep eq
    · exact omit_2_15 hq he ep eq
    · exact omit_2_16 hq he ep eq

  right
  have cap:17 ≤ p := by
    by_contra! sm
    have p15:p≠15:=fun v=> (by decide : ¬Nat.Prime 15) (v ▸ hp)
    have p9:p≠9:=fun v=> (by decide : ¬Nat.Prime 9) (v ▸ hp)
    have p2:=hp.two_le
    have vals:(p=3 ∧ a=3) ∨ (p=7 ∧ a=7) ∨ (p=3 ∧ a=2) ∨ (p=5 ∧ a=4) ∨ (p=3 ∧ a=8) := by
      rcases shape with ⟨ap,t,v⟩|⟨ap,t,v⟩|h
      · have t4:t ≤ 4:=by
          by_contra! high
          have z:=Nat.pow_le_pow_right (by decide : 0 < 2) (show 5 ≤ t by omega)
          omega
        interval_cases t <;> norm_num at v <;> omega
      · have t4:t < 4:=by
          by_contra! high
          have z:=Nat.pow_le_pow_right (by decide : 0 < 2) high
          omega
        interval_cases t <;> norm_num at v <;> omega
      · omega
    rcases vals with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact omit_3_3 hq he ep eq
    · exact omit_7_7 hq he ep eq
    · exact omit_3_2 hq he ep eq
    · exact omit_5_4 hq he ep eq
    · exact omit_3_8 hq he ep eq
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
  · have za : (1:ℝ)≤|(z:ℝ)| := by exact_mod_cast Int.one_le_abs zz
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
    by_cases far:1≤|Real.log p-(M:ℝ)/V|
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
    by_cases far:1≤|(V:ℝ)*Real.log p-M|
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
    (hp:p.Prime) (hq:q.Prime) (pq:p < q) (ha:0 < a) (bb:3 ≤ b) (he:0<ε) (qa:q ≤ a+1)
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
    (hp:p.Prime) (hq:q.Prime) (pq:p < q) (ha:0 < a) (b3:3 ≤ b) (qa:q ≤ a+1) (he:0<ε)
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
    (bb:2 ≤ b) (dd:0 < d) (he:0<ε)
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
open Geometry
/-- The dependent first-level candidates. -/
def H1 : Prop :=
  ∀ p q a : ℕ, p.Prime → q.Prime → p < q → 1 < a → a+1 < q →
    q < p^a → p^(2*a+1) < q^3 →
    ((p=2 ∧ 16 < a) ∨ (17 ≤ p ∧ ((a=p ∧ ∃ t:ℕ,t.Prime ∧ a+1=2^t) ∨
      (a+1=p ∧ ∃ t:ℕ,a=2^(2^t))))) →
    ∃ c d : ℕ, (p^c < q^d ∧ 2^d*a^c < (a+1)^c) ∨
      (q^d < p^c ∧ (a+1)^c < 2^d*a^c)

/-- The multiplicatively independent branch at every positive valuation level. -/
def H2 : Prop :=
  ∀ p q a b : ℕ, p.Prime → q.Prime → p < q → 0 < b → b < a →
    q^b < p^a → p^(2*a+1) < q^(2*b+1) → 
    (¬∃ i j k l : ℤ, (i≠0 ∨ j≠0) ∧
      (((a:ℚ)+1)/a)^i*(((b:ℚ)+1)/b)^j=(p:ℚ)^k*(q:ℚ)^l) →
    ∃ c d : ℕ, (p^c < q^d ∧ (b+1)^d*a^c < (a+1)^c*b^d) ∨
      (q^d < p^c ∧ (a+1)^c*b^d < (b+1)^d*a^c)

/-- An explicitly finite verification in integer arithmetic for the dependent branch. -/
def H3 : Prop :=
  ∀ p q a b : ℕ, p.Prime → q.Prime → p < q → 0 < b → b < a →
    q^b < p^a → p^(2*a+1) < q^(2*b+1) → 2 ≤ b → p ≤ a+1 → q < (a+1)^a → Nat.log 2 (a+1) ≤ 15472732 →
    ((b=2 ∨ a+1 < q) → a ≤ 31^5) →
    (∃ n:ℕ, (n=b ∨ n=a) ∧
      (((ordCompl[p] (ordCompl[q] n))*(ordCompl[p] (ordCompl[q] (n+1)))∣a-b) ∨
       ((ordCompl[p] (ordCompl[q] n))∣a-b-1) ∧ ((ordCompl[p] (ordCompl[q] (n+1)))∣a-b+1) ∨
       ((ordCompl[p] (ordCompl[q] n))∣a-b+1) ∧ ((ordCompl[p] (ordCompl[q] (n+1)))∣a-b-1))) →
    (∃ i j k l : ℤ, (i≠0 ∨ j≠0) ∧
      (((a:ℚ)+1)/a)^i*(((b:ℚ)+1)/b)^j=(p:ℚ)^k*(q:ℚ)^l) →
    ∃ c d : ℕ, (p^c < q^d ∧ (b+1)^d*a^c < (a+1)^c*b^d) ∨
      (q^d < p^c ∧ (a+1)^c*b^d < (b+1)^d*a^c)

theorem separation (h1:H1) (h2:H2) (h3:H3)
    {p q a b : ℕ} {ε : ℝ} (hp:p.Prime) (hq:q.Prime) (pq:p < q) (ha:0 < a)
    (hb:0 < b) (he:0<ε) (ep:(p:ℝ)^ε=((a:ℝ)+1)/a) (eq:(q:ℝ)^ε=((b:ℝ)+1)/b) : False := by
  obtain ⟨ba,lo,up⟩:=necessary_power_window hp.pos pq ha hb he ep eq
  apply no_strict_cut hp hq ha hb he ep eq
  by_cases dep : ∃ i j k l : ℤ, (i≠0 ∨ j≠0) ∧ (((a:ℚ)+1)/a)^i*(((b:ℚ)+1)/b)^j=(p:ℚ)^k*(q:ℚ)^l
  · by_cases one:b=1
    · subst b
      have qa:=first_prime_exceeds_level hp hq pq ha he ep (by simpa using eq)
      simpa using h1 p q a hp hq pq ba qa (by simpa using lo) (by simpa using up) (CollisionSupport.first_small hp hq pq ha he ep (by simpa using eq) dep)
    · have bb:2 ≤ b:=by omega
      obtain ⟨pa,qb,ht,sm⟩:=CollisionSupport.finite_without_table hp hq pq ha bb he ep eq dep
      have bound:Nat.log 2 (a+1) ≤ 15472732:=by
        by_cases h:b=2 ∨ a+1 < q
        · have u:=sm h
          have small:Nat.log 2 (a+1) < 32:=(Nat.log_lt_iff_lt_pow (by decide) (by omega)).mpr (by omega)
          omega
        · exact CollisionMeasure.interior_height hp hq pq ha (by omega) (by omega) he ep eq dep
      let d:=a-b
      have ad:a=b+d:=by dsimp [d];omega
      have strip:=CollisionSupport.strip_gap (d:=d) hp hq pq bb (by omega) he (ad ▸ ep) eq (ad ▸ dep)
      apply h3 p q a b hp hq pq hb ba lo up bb pa qb bound sm _ dep
      obtain ⟨n,hn,hs⟩:=strip
      refine ⟨n,?_,?_⟩
      · simpa only [←ad] using hn
      · simpa only [ThresholdSupport.strip,d] using hs
  · apply h2 p q a b hp hq pq hb ba lo up  dep
theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a000705.main := by
  intro h1 h2 h3 m n hm hn mn gap
  obtain ⟨ε,he,bm,bn⟩ := shc_common_exponent m n hm hn mn gap
  apply A705.ratio_of_unique_threshold hm.1 hn.1 mn he bm bn
  intro p q a b hp hq diff ha hb ep eq
  rcases lt_or_gt_of_ne diff with pq|qp
  · exact separation h1 h2 h3 hp hq pq ha hb he ep eq
  · exact separation h1 h2 h3 hq hp qp hb ha he eq ep
end

end OMA.R_oeis_a000705_R8
