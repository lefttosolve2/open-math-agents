import OMAStatements.S_oeis_a000705

-- Credit: @zainhash
/-!
# Integer certificates for the ranks of weak superior highly composite numbers

Each open question asks for one positive integer and tests it using finite
integer arithmetic. For successive primes P,W, the rank R(s,t,W) sums the
largest exponent a up to 2(1+floor(log₂ W)) with p^s a^t < (a+1)^t over
primes p below W. This is the prime-factor rank of the strict maximizer
at price s/t when P^s < 2^t < W^s.

H1 asks for a finer grid on any closed rational subinterval of a prime
block, on which successive ranks increase by at most one. H2 asks for a
grid whose two samples adjacent to the boundary W differ in rank by one.
All intermediate ranks are then attained by the finite discrete
intermediate value argument below.

The common-support argument and local divisor-score calculation are from
earlier reductions of this problem. The two rank hypotheses remain open.
-/
namespace OMA.R_oeis_a000705_R11
open OMA.S_oeis_a000705 ArithmeticFunction
open scoped ArithmeticFunction.Omega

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

theorem prime_of_rise {p m n : ℕ} (h : m.factorization p < n.factorization p) : p.Prime := by
  by_contra hp
  simp [Nat.factorization_eq_zero_of_not_prime _ hp] at h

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

private noncomputable abbrev score (ε:ℝ) (n:ℕ):ℝ:=(n.divisors.card:ℝ)/(n:ℝ)^ε
private abbrev best (ε:ℝ) (n:ℕ):Prop:=∀ k:ℕ,1 ≤ k → score ε k ≤ score ε n
theorem exchange {m u p : ℕ} (hm : 0 < m) (hu : 0 < u) (hp : p.Prime)
    (hv : m.factorization p ≤ u.factorization p) {ε : ℝ}
    (hmε : best ε m) (hnε : best ε (p*u)) :
    best ε (p*m) ∧ best ε u := by
  have hrat : ((u.factorization p : ℝ)+2)/((u.factorization p : ℝ)+1) ≤ 
      ((m.factorization p : ℝ)+2)/((m.factorization p : ℝ)+1) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hv' : (m.factorization p : ℝ) ≤ (u.factorization p : ℝ) := by exact_mod_cast hv
    linarith
  have hc : score ε (p*u) / score ε u ≤ score ε (p*m) / score ε m := by
    rw [score_step hp hu, score_step hp hm]
    exact div_le_div_of_nonneg_right hrat (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hlo : 1 ≤ score ε (p*u) / score ε u := (one_le_div (score_pos hu ε)).mpr (hnε _ hu)
  have hhi : score ε (p*m) / score ε m ≤ 1 :=
    (div_le_one (score_pos hm ε)).mpr (hmε _ (Nat.mul_pos hp.pos hm))
  exact ⟨fun k hk => (hmε k hk).trans ((one_le_div (score_pos hm ε)).mp (hlo.trans hc)),
    fun k hk => (hnε k hk).trans ((div_le_one (score_pos hu ε)).mp (hc.trans hhi))⟩

theorem adjacent_of_dvd {m n : ℕ} (hm : 0 < m) (hmn : m < n) (hdvd : m ∣ n)
    {ε : ℝ} (he : 0 < ε) (hmε : best ε m) (hnε : best ε n)
    (hgap : ∀ k, m < k → k < n → ¬ IsSHC k) : ∃ p : ℕ, p.Prime ∧ n = p*m := by
  obtain ⟨d, hd⟩ := hdvd
  have hd1 : d ≠ 1 := by rintro rfl; simp_all
  obtain ⟨p, hp, c, hc⟩ := Nat.exists_prime_and_dvd hd1
  have hn : n = p*(m*c) := by rw [hd,hc]; ring
  have hmc : 0 < m*c := by
    by_contra h
    have hz : m*c = 0 := Nat.eq_zero_of_not_pos h
    simp [hz] at hn
    omega
  have hv : m.factorization p ≤ (m*c).factorization p :=
    (Nat.factorization_le_iff_dvd hm.ne' hmc.ne').mpr (dvd_mul_right m c) p
  have hbest := (exchange hm hmc hp hv hmε (hn ▸ hnε)).1
  have hpm : m < p*m := lt_mul_of_one_lt_left hm hp.one_lt
  have hle : p*m ≤ n := Nat.le_of_dvd (by omega) ⟨c, by rw [hn]; ring⟩
  refine ⟨p, hp, le_antisymm ?_ hle⟩
  by_contra! h
  exact hgap _ hpm h ⟨by omega, ε, he, hbest⟩

theorem strict_dvd {m n:ℕ} (mp:0 < m) (mn:m < n) (d:m∣n):Ω m < Ω n:=by
  obtain ⟨t,rfl⟩:=d
  have tp:1 < t:=by by_contra! z;have h:=Nat.mul_le_mul_left m z;simp at h;omega
  rw [cardFactors_mul mp.ne' (by omega)]
  have h:=cardFactors_pos_iff_one_lt.mpr tp
  omega

private def Local (n s t p:ℕ):Prop:=
  let v:=n.factorization p
  (v+2)^t < p^s*(v+1)^t ∧ (0 < v → p^s*v^t < (v+1)^t)
private instance decLocal (n s t p:ℕ):Decidable (Local n s t p):=by unfold Local;infer_instance

private def Cert (n s t W:ℕ):Prop:=0 < n ∧ 0 < s ∧ 0 < t ∧ 2^t < W^s ∧
    (∀p∈n.primeFactors,p < W) ∧ ∀p∈Nat.primesBelow W,Local n s t p
private instance decCert (n s t W:ℕ):Decidable (Cert n s t W):=by unfold Cert;infer_instance

theorem all_local {n s t W p:ℕ} (c:Cert n s t W) (hp:p.Prime):Local n s t p:=by
  by_cases low:p < W
  · exact c.2.2.2.2.2 p (Nat.mem_primesBelow.mpr ⟨low,hp⟩)
  have no:p∉n.primeFactors:=fun h=>low (c.2.2.2.2.1 p h)
  have v:n.factorization p=0:=by
    by_contra z
    exact no (Nat.support_factorization n ▸ Finsupp.mem_support_iff.mpr z)
  simpa [Local,v] using c.2.2.2.1.trans_le (Nat.pow_le_pow_left (by omega : W ≤ p) s)

theorem price_inequalities {n s t W p:ℕ} (c:Cert n s t W) (hp:p.Prime):
    let v:ℝ:=n.factorization p
    v+2 < (p:ℝ)^((s:ℝ)/t)*(v+1) ∧ (0 < v → (p:ℝ)^((s:ℝ)/t)*v < v+1):=by
  intro v
  have tp:(t:ℝ)≠0:=by exact_mod_cast c.2.2.1.ne'
  have poweq:((p:ℝ)^((s:ℝ)/t))^t=(p:ℝ)^s:=by
    rw [←Real.rpow_natCast,←Real.rpow_mul (by positivity : 0 ≤ (p:ℝ)),div_mul_cancel₀ _ tp,Real.rpow_natCast]
  obtain ⟨up,dn⟩:=all_local c hp
  have pr:0 ≤ (p:ℝ)^((s:ℝ)/t):=Real.rpow_nonneg (by positivity) _
  have vv:0 ≤ v:=Nat.cast_nonneg _
  constructor
  · by_contra! bad
    have z:=pow_le_pow_left₀ (mul_nonneg pr (by linarith : 0 ≤ v+1)) bad t
    rw [mul_pow,poweq] at z
    dsimp only [v] at z
    exact up.not_ge (by exact_mod_cast z)
  · intro pos
    have df:=dn (by dsimp only [v] at pos;exact_mod_cast pos : 0 < n.factorization p)
    by_contra! bad
    have z:=pow_le_pow_left₀ (by linarith : 0 ≤ v+1) bad t
    rw [mul_pow,poweq] at z
    dsimp only [v] at z
    exact df.not_ge (by exact_mod_cast z)

theorem ordered {m n s t W:ℕ} {ε:ℝ} (mp:0 < m) (he:0 < ε) (bm:best ε m) (c:Cert n s t W):
    ((s:ℝ)/t ≤ ε → m∣n) ∧ (ε ≤ (s:ℝ)/t → n∣m):=by
  let δ:ℝ:=(s:ℝ)/t
  constructor
  · intro lt;apply (Nat.factorization_le_iff_dvd (by omega : m≠0) c.1.ne').mp
    intro p
    by_contra! rise
    have hp:=prime_of_rise rise
    have pe:1 < (p:ℝ)^ε:=Real.one_lt_rpow (by exact_mod_cast hp.one_lt) he
    have f:=(Nat.le_floor_iff (by positivity : 0 ≤ 1/((p:ℝ)^ε-1))).mp (valuation_le_floor hp mp he bm)
    rw [le_div_iff₀ (by linarith)] at f
    have h:=(price_inequalities c hp).1
    have le:((n.factorization p:ℝ)+1) ≤ m.factorization p:=by exact_mod_cast rise
    have pw: (p:ℝ)^δ ≤ (p:ℝ)^ε:=Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp.one_le) lt
    have b:=mul_le_mul_of_nonneg_right pw (show 0 ≤ (n.factorization p:ℝ)+1 by positivity)
    change (n.factorization p:ℝ)+2 < (p:ℝ)^δ*((n.factorization p:ℝ)+1) at h
    nlinarith only [h,b,f,mul_le_mul_of_nonneg_right le (sub_nonneg.mpr pe.le)]
  · intro lt;apply (Nat.factorization_le_iff_dvd c.1.ne' (by omega : m≠0)).mp
    intro p
    by_contra! rise
    have hp:=prime_of_rise rise
    have pr:(0:ℝ) < (p:ℝ)^ε:=Real.rpow_pos_of_pos (by exact_mod_cast hp.pos) ε
    have hi:score ε (p*m)/score ε m ≤ 1:=(div_le_one (score_pos mp ε)).mpr (bm _ (Nat.mul_pos hp.pos mp))
    rw [score_step hp mp,div_le_one pr,div_le_iff₀ (by positivity)] at hi
    have pos:(0:ℝ) < n.factorization p:=by exact_mod_cast (show 0 < n.factorization p by omega)
    have h:=(price_inequalities c hp).2 pos
    have le:((m.factorization p:ℝ)+1) ≤ n.factorization p:=by exact_mod_cast rise
    have pw:(p:ℝ)^ε ≤ (p:ℝ)^δ:=Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp.one_le) lt
    have pe:1 < (p:ℝ)^ε:=Real.one_lt_rpow (by exact_mod_cast hp.one_lt) he
    change (p:ℝ)^δ*(n.factorization p:ℝ) < (n.factorization p:ℝ)+1 at h
    nlinarith only [hi,h,mul_le_mul_of_nonneg_right pw pos.le,mul_le_mul_of_nonneg_right le (sub_nonneg.mpr pe.le)]

theorem comparable {m n s t W:ℕ} (hm:IsSHC m) (c:Cert n s t W):m∣n ∨ n∣m:=by
  obtain ⟨mp,ε,he,bm⟩:=hm
  exact (le_total ((s:ℝ)/t) ε).imp (ordered mp he bm c).1 (ordered mp he bm c).2

theorem equal_rank {m n s t W:ℕ} (hm:IsSHC m) (c:Cert n s t W) (rk:Ω m=Ω n):m=n:=by
  rcases comparable hm c with a|b
  · by_contra ne
    exact (strict_dvd hm.1 (lt_of_le_of_ne (Nat.le_of_dvd c.1 a) ne) a).ne rk
  · by_contra ne
    exact (strict_dvd c.1 (lt_of_le_of_ne (Nat.le_of_dvd hm.1 b) (Ne.symm ne)) b).ne rk.symm

private def Covered (r:ℕ):Prop:=∃n s t W:ℕ,Ω n=r ∧ Cert n s t W

/-- A rank certified between the introductions of the jth and (j+1)st primes. -/
private def Block (j r:ℕ):Prop:=j < r ∧ ∃ n s t:ℕ, Ω n=r ∧ (Nat.nth Nat.Prime j)^s < 2^t ∧
    Cert n s t (Nat.nth Nat.Prime (j+1))

theorem block_covered {j r:ℕ} (h:Block j r):Covered r:=by
  obtain ⟨_,n,s,t,rank,_,c⟩:=h
  exact ⟨n,s,t,_,rank,c⟩

theorem covered_zero:Covered 0:=⟨1,2,1,2,cardFactors_one,by decide +kernel⟩


private def layers (p s t W:ℕ):ℕ:=Nat.findGreatest (fun a=>p^s*a^t < (a+1)^t) (2*(Nat.log 2 W+1))
private def count (s t W:ℕ):ℕ:=∑p∈Nat.primesBelow W,layers p s t W

theorem no_equal_power {p s t k:ℕ} (hp:p.Prime) (sp:0 < s) (tp:0 < t) (st:s≠t):
    p^s*k^t≠(k+1)^t:=by
  intro eqn
  have dv:k∣(k+1)^t:=eqn ▸ dvd_mul_of_dvd_right (dvd_pow_self k tp.ne') _
  have one:k=1:=Nat.eq_one_of_dvd_coprimes ((show k.Coprime (k+1) by simp).pow_right t) dvd_rfl dv
  subst k
  simp only [one_pow,mul_one] at eqn
  have pd:p∣2^t:=eqn ▸ dvd_pow_self p sp.ne'
  have pt:p=2:=((Nat.dvd_prime Nat.prime_two).mp (hp.dvd_of_dvd_pow pd)).resolve_left hp.ne_one
  subst p
  exact st ((Nat.pow_right_injective (by decide : 2 ≤ 2)) eqn)

theorem layers_bound {p s t a W:ℕ} (hp:p.Prime) (sp:0 < s) (hi:2^t < W^s) (buy:p^s*a^t < (a+1)^t):
    a < 2*(Nat.log 2 W+1):=by
  let L:=Nat.log 2 W+1
  have lp:0 < L:=Nat.succ_pos _
  by_cases az:a=0
  · omega
  have ar:0 < (a:ℝ):=by exact_mod_cast Nat.pos_of_ne_zero az
  have left:0 < (p:ℝ):=by exact_mod_cast hp.pos
  have cost:(p:ℝ)^s < (((a:ℝ)+1)/a)^t:=by
    rw [div_pow,lt_div_iff₀ (pow_pos ar t)]
    exact_mod_cast buy
  have logs:=Real.log_lt_log (pow_pos left s) cost
  rw [Real.log_pow,Real.log_pow] at logs
  have gap:=Real.log_le_sub_one_of_pos (show 0 < ((a:ℝ)+1)/a by positivity)
  have diff:((a:ℝ)+1)/a-1=1/a:=by field_simp;ring
  rw [diff] at gap
  have logp:1/2 < Real.log p:=by
    have z:=Real.log_le_log (show (0:ℝ) < 2 by norm_num) (show (2:ℝ) ≤ p by exact_mod_cast hp.two_le)
    linarith [Real.log_two_gt_d9]
  have small:(s:ℝ)/2 < (t:ℝ)/a:=by
    have z:=mul_lt_mul_of_pos_left logp (show 0 < (s:ℝ) by exact_mod_cast sp)
    have w:=mul_le_mul_of_nonneg_left gap (Nat.cast_nonneg (α:=ℝ) t)
    linarith [show (t:ℝ)/a=t*(1/a) by ring]
  have Wt:W < 2^L:=Nat.lt_pow_succ_log_self (by decide) W
  have powcap:2^t < 2^(L*s):=by
    rw [pow_mul]
    exact hi.trans_le (Nat.pow_le_pow_left Wt.le s)
  have tlt:t < L*s:=(Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp powcap
  have z:=(lt_div_iff₀ ar).mp small
  have tR:(t:ℝ) < (L:ℝ)*s:=by exact_mod_cast tlt
  change a < 2*L
  by_contra! bad
  have G:=mul_le_mul_of_nonneg_right (show (2:ℝ)*L ≤ a by exact_mod_cast bad) (Nat.cast_nonneg (α:=ℝ) s)
  linarith

theorem layer_window {p s t W:ℕ} (hp:p.Prime) (sp:0 < s) (tp:0 < t) (st:s≠t) (hi:2^t < W^s):
    let v:=layers p s t W
    (v+2)^t < p^s*(v+1)^t ∧ p^s*v^t < (v+1)^t:=by
  intro v
  have bought:p^s*v^t < (v+1)^t:=by
    apply Nat.findGreatest_spec (P:=fun z=>p^s*z^t < (z+1)^t) (n:=2*(Nat.log 2 W+1)) (m:=0) (Nat.zero_le _)
    change p^s*0^t < (0+1)^t
    simp [zero_pow tp.ne']
  have ub:v < 2*(Nat.log 2 W+1):=layers_bound hp sp hi bought
  have lost:¬p^s*(v+1)^t < (v+1+1)^t:=Nat.findGreatest_is_greatest (P:=fun z=>p^s*z^t < (z+1)^t) (n:=2*(Nat.log 2 W+1)) (k:=v+1) (Nat.lt_succ_self v) ub
  exact ⟨lt_of_le_of_ne (le_of_not_gt lost) (Ne.symm (no_equal_power hp sp tp st)),bought⟩

theorem realize {s t W:ℕ} (sp:0 < s) (tp:0 < t) (st:s≠t) (hi:2^t < W^s):
    ∃n:ℕ,Ω n=count s t W ∧ Cert n s t W:=by
  let S:=Nat.primesBelow W
  let v:=fun p=>layers p s t W
  let n:=∏p∈S,p^(v p)
  have pos:∀p∈S,0 < p^(v p):=fun p h=>Nat.pow_pos (Nat.prime_of_mem_primesBelow h).pos
  have np:0 < n:=Finset.prod_pos pos
  have fn (p:ℕ):n.factorization p=if p∈S then v p else 0:=by
    have eq:n.factorization=∑q∈S,(q^v q).factorization:=Nat.factorization_prod (fun q h=>(pos q h).ne')
    rw [eq,Finsupp.finsetSum_apply]
    have hterm:∀q∈S,(q^v q).factorization p=if q=p then v p else 0:=by
      intro q hq
      rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,(Nat.prime_of_mem_primesBelow hq).factorization]
      by_cases same:q=p
      · subst q;simp
      · simp [same,Finsupp.single_eq_of_ne (Ne.symm same)]
    rw [Finset.sum_congr rfl hterm,Finset.sum_ite_eq']
  have sub:n.primeFactors⊆S:=by
    intro p mem
    by_contra no
    have h:=fn p
    rw [if_neg no] at h
    exact (Finsupp.mem_support_iff.mp (Nat.support_factorization n ▸ mem)) h
  refine ⟨n,?_,np,sp,tp,hi,fun p h=>Nat.lt_of_mem_primesBelow (sub h),?_⟩
  · rw [cardFactors_eq_sum_factorization,Finsupp.sum,Nat.support_factorization]
    change ∑p∈n.primeFactors,n.factorization p=∑p∈S,v p
    calc
      _ = ∑p∈S,n.factorization p:=Finset.sum_subset sub (fun p _ hn=>by simpa only [←Nat.support_factorization,Finsupp.notMem_support_iff] using hn)
      _ = _:=Finset.sum_congr rfl (fun p h=>by simpa only [if_pos h] using fn p)
  · intro p h
    have e:=fn p
    rw [if_pos h] at e
    obtain ⟨u,d⟩:=layer_window (Nat.prime_of_mem_primesBelow h) sp tp st hi
    exact ⟨by simpa only [e] using u,fun _=>by simpa only [e] using d⟩

/-- Everything in this predicate is checked by integer arithmetic once s and t are specified. -/
private def Numeric (j r:ℕ):Prop:=∃s t:ℕ,0 < s ∧ 0 < t ∧ (Nat.nth Nat.Prime j)^s < 2^t ∧
    2^t < (Nat.nth Nat.Prime (j+1))^s ∧ count s t (Nat.nth Nat.Prime (j+1))=r

theorem numeric_block {j r:ℕ} (h:Numeric j r):Block j r:=by
  obtain ⟨s,t,sp,tp,left,right,rank⟩:=h
  let P:=Nat.nth Nat.Prime j
  let W:=Nat.nth Nat.Prime (j+1)
  have pp:P.Prime:=Nat.prime_nth_prime _
  have st:s < t:=(Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp ((Nat.pow_le_pow_left pp.two_le s).trans_lt left)
  obtain ⟨n,rk,c⟩:=realize sp tp st.ne right
  refine ⟨?_,n,s,t,rk.trans rank,left,c⟩
  have l (p:ℕ) (hp:p∈W.primesBelow):1 ≤ layers p s t W:=by
    have bot:p ≤ P:=Nat.le_nth_of_lt_nth_succ (Nat.lt_of_mem_primesBelow hp) (Nat.prime_of_mem_primesBelow hp)
    have hbuy:= (Nat.pow_le_pow_left bot s).trans_lt left
    exact Nat.le_findGreatest (P:=fun a=>p^s*a^t < (a+1)^t) (by omega : 1 ≤ 2*(Nat.log 2 W+1)) (by simpa only [one_pow,mul_one] using hbuy)
  have card:W.primesBelow.card=j+1:=(Nat.primesBelow_card_eq_primeCounting' _).trans (Nat.primeCounting'_nth_eq _)
  have agg:=Finset.sum_le_sum l
  change count s t W=r at rank
  have size:W.primesBelow.card ≤ count s t W:=by simpa [count] using agg
  omega

private def Inside : Prop := ∀j l h r:ℕ, Numeric j l → Numeric j h → l < r → r < h → Numeric j r
private def Boundary : Prop := ∀j:ℕ,∃r,Numeric j r ∧ Numeric (j+1) (r+1)

theorem numeric_start:Numeric 0 1:=by
  refine ⟨3,4,by decide,by decide,?_,?_,?_⟩
  · rw [Nat.nth_prime_zero_eq_two];decide
  · change 2^4 < (Nat.nth Nat.Prime 1)^3;rw [Nat.nth_prime_one_eq_three];decide
  · change count 3 4 (Nat.nth Nat.Prime 1)=1;rw [Nat.nth_prime_one_eq_three];decide +kernel

theorem numeric_cover (I:Inside) (B:Boundary):∀r,Covered r:=by
  have below (j:ℕ):∀h,Numeric j h → ∀r ≤ h,Covered r:=by
    induction j with
    | zero=>
      intro h bh r le
      rcases Nat.eq_zero_or_pos r with rfl|pos
      · exact covered_zero
      by_cases one:r=1
      · subst r;exact block_covered (numeric_block numeric_start)
      rcases lt_or_eq_of_le le with less|rfl
      · exact block_covered (numeric_block (I _ _ _ _ numeric_start bh (by omega) less))
      · exact block_covered (numeric_block bh)
    | succ j ih=>
      intro h bh r le
      obtain ⟨l,old,new⟩:=B j
      by_cases low:r ≤ l
      · exact ih _ old _ low
      by_cases first:r=l+1
      · subst r;exact block_covered (numeric_block new)
      rcases lt_or_eq_of_le le with strict|rfl
      · exact block_covered (numeric_block (I _ _ _ _ new bh (by omega) strict))
      · exact block_covered (numeric_block bh)
  intro r
  obtain ⟨h,yes,_⟩:=B r
  exact below _ _ yes _ (numeric_block yes).1.le


theorem rescale (a b s t d:ℕ) (dp:0 < d):a^(d*s) < b^(d*t) ↔ a^s < b^t:=by
  rw [mul_comm d s,mul_comm d t,pow_mul,pow_mul,Nat.pow_lt_pow_iff_left dp.ne']

theorem count_scale (s t W d:ℕ) (dp:0 < d):count (d*s) (d*t) W=count s t W:=by
  apply Finset.sum_congr rfl
  intro p _
  change Nat.findGreatest _ _=Nat.findGreatest _ _
  apply le_antisymm <;> apply Nat.findGreatest_mono_left <;> intro a h
  · change p^(d*s)*a^(d*t) < (a+1)^(d*t) at h
    simpa only [mul_comm d s,mul_comm d t,pow_mul,←mul_pow,Nat.pow_lt_pow_iff_left dp.ne'] using h
  · change p^(d*s)*a^(d*t) < (a+1)^(d*t)
    simpa only [mul_comm d s,mul_comm d t,pow_mul,←mul_pow,Nat.pow_lt_pow_iff_left dp.ne'] using h

theorem count_mono (s W:ℕ):Monotone (fun t=>count s t W):=by
  apply monotone_nat_of_le_succ
  intro t
  apply Finset.sum_le_sum
  intro p _
  apply Nat.findGreatest_mono_left
  intro a h
  change p^s*a^t < (a+1)^t at h
  change p^s*a^(t+1) < (a+1)^(t+1)
  rw [pow_succ,pow_succ,←Nat.mul_assoc]
  exact (Nat.mul_le_mul_left _ (Nat.le_succ a)).trans_lt (Nat.mul_lt_mul_of_pos_right h (Nat.succ_pos a))

theorem walk {f:ℕ→ℕ} {u v r:ℕ} (uv:u ≤ v) (lo:f u ≤ r) (hi:r ≤ f v)
    (step:∀k∈Finset.Ico u v,f (k+1) ≤ f k+1):∃k∈Finset.Icc u v,f k=r:=by
  let k:=Nat.findGreatest (fun z=>f z ≤ r) v
  have low:u ≤ k:=Nat.le_findGreatest uv lo
  have up:k ≤ v:=Nat.findGreatest_le _
  have l:f k ≤ r:=Nat.findGreatest_spec (P:=fun z=>f z ≤ r) uv lo
  refine ⟨k,Finset.mem_Icc.mpr ⟨low,up⟩,?_⟩
  rcases lt_or_eq_of_le up with small|eq
  · have h:=step k (Finset.mem_Ico.mpr ⟨low,small⟩)
    have next:¬f (k+1) ≤ r:=Nat.findGreatest_is_greatest (P:=fun z=>f z ≤ r) (Nat.lt_succ_self k) small
    omega
  · exact le_antisymm l (eq.symm ▸ hi)

def H1 : Prop :=
  let R := fun (s t W:ℕ) => ∑p∈Nat.primesBelow W, Nat.findGreatest (fun a:ℕ => p^s*a^t < (a+1)^t) (2*(Nat.log 2 W+1))
  ∀j s u v:ℕ,0 < s → 0 < u → u < v →
    let P:=Nat.nth Nat.Prime j
    let W:=Nat.nth Nat.Prime (j+1)
    P^s < 2^u → 2^v < W^s → ∃d:ℕ,0 < d ∧
      ∀k∈Finset.Ico (d*u) (d*v), R (d*s) (k+1) W ≤ R (d*s) k W+1

def H2 : Prop :=
  let R := fun (s t W:ℕ) => ∑p∈Nat.primesBelow W, Nat.findGreatest (fun a:ℕ => p^s*a^t < (a+1)^t) (2*(Nat.log 2 W+1))
  ∀j:ℕ,∃s:ℕ,0 < s ∧
    let P:=Nat.nth Nat.Prime j
    let W:=Nat.nth Nat.Prime (j+1)
    let V:=Nat.nth Nat.Prime (j+2)
    let t:=Nat.log 2 (W^s)
    P^s < 2^t ∧ 2^t < W^s ∧ W^s < 2^(t+1) ∧ 2^(t+1) < V^s ∧
      R s (t+1) V=R s t W+1

theorem mesh_inside (mesh:H1):Inside:=by
  intro j l h r low high lr rh
  obtain ⟨s,t,sp,tp,lb,ub,lcount⟩:=low
  obtain ⟨v,w,vp,wp,lb',ub',hcount⟩:=high
  let P:=Nat.nth Nat.Prime j
  let W:=Nat.nth Nat.Prime (j+1)
  let S:=v*s
  let a:=v*t
  let b:=s*w
  have sp':0 < S:=Nat.mul_pos vp sp
  have ap:0 < a:=Nat.mul_pos vp tp
  have f:count S a W=l:=(count_scale _ _ _ _ vp).trans lcount
  have g:count S b W=h:=by simpa only [S,b,Nat.mul_comm v s,count_scale _ _ _ s sp] using (show count (s*v) (s*w) W=h from (count_scale _ _ _ _ sp).trans hcount)
  have ab:a < b:=by by_contra! no;have z:=count_mono S W no;change count S b W ≤ count S a W at z;omega
  have la:P^S < 2^a:=(rescale P 2 s t v vp).mpr lb
  have bw:2^b < W^S:=by change 2^(s*w) < W^(v*s);rw [Nat.mul_comm v s];exact (rescale 2 W w v s sp).mpr ub'
  obtain ⟨d,dp,all⟩:=mesh j S a b sp' ap ab la bw
  have start:count (d*S) (d*a) W ≤ r:=((count_scale _ _ _ _ dp).trans f).le.trans lr.le
  have stop:r ≤ count (d*S) (d*b) W:=rh.le.trans (((count_scale _ _ _ _ dp).trans g).symm.le)
  obtain ⟨k,mem,eq⟩:=walk (f:=fun k=>count (d*S) k W) (Nat.mul_le_mul_left d ab.le) start stop all
  obtain ⟨ak,kb⟩:=Finset.mem_Icc.mp mem
  exact ⟨_,_,Nat.mul_pos dp sp', (Nat.mul_pos dp ap).trans_le ak,
    ((rescale P 2 S a d dp).mpr la).trans_le (Nat.pow_le_pow_right (by decide) ak),
    (Nat.pow_le_pow_right (by decide) kb).trans_lt ((rescale 2 W b S d dp).mpr bw),eq⟩

theorem cross_boundary (cross:H2):Boundary:=by
  intro j
  obtain ⟨s,sp,lo,ub,bv,hi,eq⟩:=cross j
  let t:=Nat.log 2 ((Nat.nth Nat.Prime (j+1))^s)
  have tp:0 < t:=by
    by_contra! zero
    change (Nat.nth Nat.Prime j)^s < 2^t at lo
    rw [show t=0 by omega,pow_zero] at lo
    have z:=Nat.pow_pos (Nat.prime_nth_prime j).pos (n:=s);omega
  exact ⟨_,⟨s,t,sp,tp,lo,ub,rfl⟩,s,t+1,sp,by omega,bv,hi,eq⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a000705.main:=by
  intro inside boundary m n hm hn mn gap
  obtain ⟨k,s,t,W,rk,w⟩:=numeric_cover (mesh_inside inside) (cross_boundary boundary) (Ω m)
  have same:=equal_rank hm w rk.symm
  subst k
  have dv:m∣n:=(comparable hn w).resolve_left (fun z=>mn.not_ge (Nat.le_of_dvd hm.1 z))
  obtain ⟨ε,he,bm,bn⟩:=shc_common_exponent m n hm hn mn gap
  exact adjacent_of_dvd hm.1 mn dv he bm bn gap
end OMA.R_oeis_a000705_R11
