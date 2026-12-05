import OMAReductions.R_Green43_green_43_R2
import Mathlib.NumberTheory.Bertrand

/-! Quantitative Bertrand via the central binomial coefficient, followed by
counting complete residue blocks and summing incidences. -/

-- Credit: @zxcipo753
open Filter Finset Real

private def upperPrimes (m : ℕ) : Finset ℕ :=
  ((Finset.range (2*m+1)).filter Nat.Prime).filter (fun p => m < p)

private lemma central_upper (m : ℕ) (hm : 2 < m) : m.centralBinom ≤
    (2*m) ^ (2*m).sqrt * 4^(2*m/3) * (2*m)^(upperPrimes m).card := by
  let P := (Finset.range (2*m+1)).filter Nat.Prime
  let S := (Finset.range (2*m/3+1)).filter Nat.Prime
  let f := fun p => p ^ m.centralBinom.factorization p
  have hp : ∏ p ∈ P, f p = m.centralBinom := by
    rw [Finset.prod_filter_of_ne, Nat.prod_pow_factorization_centralBinom]
    intro p _ hp
    by_contra! hn
    exact hp (by simp [f, Nat.factorization_eq_zero_of_not_prime _ hn])
  have hsmall : ∏ p ∈ P.filter (fun p => ¬ m < p), f p = ∏ p ∈ S, f p := by
    symm
    apply Finset.prod_subset
    · intro p h
      simp only [P,S,Finset.mem_filter,Finset.mem_range] at h ⊢
      exact ⟨⟨by omega,h.2⟩,by omega⟩
    · intro p hp hs
      simp only [P,S,Finset.mem_filter,Finset.mem_range] at hp hs
      have hp₀ : p ≤ m := by omega
      have hs' : ¬ p < 2*m/3+1 := fun h => hs ⟨h,hp.1.2⟩
      have hp₁ : 2*m < 3*p := by omega
      simp [f,Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul hm hp₀ hp₁]
  have hboundS : (∏ p ∈ S, f p) ≤ (2*m) ^ (2*m).sqrt * 4^(2*m/3) := by
    rw [← Finset.prod_filter_mul_prod_filter_not S (· ≤ (2*m).sqrt)]
    apply Nat.mul_le_mul
    · refine (Finset.prod_le_prod' fun p _ => (Nat.pow_factorization_choose_le (by omega : 0 < 2*m) : f p ≤ 2*m)).trans ?_
      rw [Finset.prod_const]
      apply Nat.pow_le_pow_right (by omega)
      have hc := Finset.card_le_card (s := S.filter (· ≤ (2*m).sqrt))
        (t := Finset.Icc 1 (2*m).sqrt) (by
          intro p hp
          simp only [S,Finset.mem_filter,Finset.mem_range] at hp
          exact Finset.mem_Icc.mpr ⟨hp.1.2.one_le,hp.2⟩)
      simpa using hc
    · refine (Finset.prod_le_prod' fun p hp => (?_ : f p ≤ p)).trans ?_
      · have hpr : Nat.Prime p := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
        exact (Nat.pow_le_pow_right hpr.pos (Nat.factorization_choose_le_one
          (Nat.sqrt_lt'.mp (not_le.mp (Finset.mem_filter.mp hp).2)))).trans_eq (pow_one p)
      · have eq : (∏ p ∈ S, p) = primorial (2*m/3) := by
          simp [S,primorial]
        rw [← Finset.prod_filter_mul_prod_filter_not S (· ≤ (2*m).sqrt)] at eq
        have hpos : 1 ≤ ∏ p ∈ S.filter (· ≤ (2*m).sqrt), p := by
          exact Finset.one_le_prod' fun p hp =>
            (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.one_le
        exact (by nlinarith : (∏ p ∈ S.filter (fun p => ¬ p ≤ (2*m).sqrt), p) ≤ primorial (2*m/3)).trans
          (primorial_le_four_pow _)
  rw [←hp, ← Finset.prod_filter_mul_prod_filter_not P (fun p => m < p), hsmall, mul_comm]
  refine Nat.mul_le_mul hboundS ?_
  calc
    _ ≤ ∏ _p ∈ upperPrimes m, 2*m :=
      Finset.prod_le_prod' fun p _ => (Nat.pow_factorization_choose_le (by omega : 0 < 2*m) : f p ≤ 2*m)
    _ = _ := by rw [Finset.prod_const]

private lemma many_upper_primes : ∀ᶠ m : ℕ in atTop,
    (m : ℝ) * log 4 / 4 ≤ ((upperPrimes m).card : ℝ) * log (2*m) := by
  have hlog4 : 0 < log 4 := log_pos (by norm_num)
  have hlog := (isLittleO_log_rpow_atTop (r := (1/2 : ℝ)) (by norm_num)).bound
    (show 0 < log 4 / 48 by positivity)
  have ht : Tendsto (fun m : ℕ => 2*(m : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)
  filter_upwards [ht.eventually hlog, eventually_ge_atTop (4 : ℕ)] with m hlogm hm
  have hre : 4 ≤ (m : ℝ) := by exact_mod_cast hm
  have hb : 1 ≤ (2 : ℝ)*m := by linarith
  have hsqrt : sqrt (2*(m : ℝ)) ≤ 2*m := by
    rw [sqrt_eq_rpow]
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hb (show (1/2 : ℝ) ≤ 1 by norm_num)
  have hlogm' : log (2*(m : ℝ)) ≤ (log 4 / 48)*sqrt (2*m) := by
    rw [sqrt_eq_rpow]
    have hnon : 0 ≤ (2*(m : ℝ))^(1/2 : ℝ) := rpow_nonneg (by positivity) _
    exact (le_abs_self _).trans (by simpa only [Function.comp_apply,Real.norm_eq_abs,
      (abs_of_nonneg hnon)] using hlogm)
  have herror : log (m : ℝ) + sqrt (2*m) * log (2*m) ≤ (m : ℝ)*log 4/12 := by
    have hmLog := log_le_log (show 0 < (m : ℝ) by linarith) (show (m : ℝ) ≤ 2*m by linarith)
    have hsqu : sqrt (2*(m : ℝ)) ^ 2 = 2*m := sq_sqrt (by positivity)
    have hu : sqrt (2*m) * log (2*m) ≤ (2*(m : ℝ))*(log 4/48) := calc
      _ ≤ sqrt (2*m) * ((log 4/48) * sqrt (2*m)) :=
        mul_le_mul_of_nonneg_left hlogm' (sqrt_nonneg _)
      _ = (sqrt (2*(m : ℝ))) ^ 2 * (log 4/48) := by ring
      _ = _ := by rw [hsqu]
    have hl := mul_le_mul_of_nonneg_left hsqrt (show 0 ≤ log 4 / 48 by positivity)
    linarith only [hu,hl,hmLog,hlogm']
  let c := m.centralBinom
  have hc : 0 < (c : ℝ) := by exact_mod_cast (Nat.centralBinom_pos m)
  have hlow : (m : ℝ)*log 4 ≤ log (m : ℝ) + log (c : ℝ) := by
    have h : (4 : ℝ)^m ≤ (m : ℝ)*(c : ℝ) := by
      exact_mod_cast (Nat.four_pow_lt_mul_centralBinom m hm).le
    have hh := log_le_log (show (0:ℝ) < 4^m by positivity) h
    rwa [log_pow, log_mul (by linarith : (m : ℝ) ≠ 0) hc.ne'] at hh
  have hup : (c : ℝ) ≤ ((2 : ℝ)*m) ^ (2*m : ℕ).sqrt * (4:ℝ)^(2*m/3 : ℕ) *
      (2*m)^((upperPrimes m).card) := by exact_mod_cast central_upper m (by omega)
  have hu := log_le_log hc hup
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_pow, log_pow, log_pow] at hu
  have hdiv : ((2*m/3 : ℕ) : ℝ) ≤ 2*(m:ℝ)/3 := by exact_mod_cast Nat.cast_div_le (m := 2*m) (n:=3)
  have hsm : (((2*m : ℕ).sqrt : ℕ) : ℝ) ≤ sqrt (2*m) := by
    simpa using (Real.nat_sqrt_le_real_sqrt (a := 2*m))
  have hm1 := mul_le_mul_of_nonneg_right hsm (log_nonneg hb)
  have hm2 := mul_le_mul_of_nonneg_right hdiv hlog4.le
  linarith

private lemma count_residue (N p : ℕ) (hp : 0 < p) (a : ℤ) :
    N / p ≤ ((Finset.Icc (1 : ℤ) N).filter (fun i => (p : ℤ) ∣ i - a)).card := by
  let r : ℤ := 1 + (a-1) % (p : ℤ)
  have hP : (0 : ℤ) < p := by exact_mod_cast hp
  have hr₁ : 1 ≤ r := by dsimp [r]; have := Int.emod_nonneg (a-1) hP.ne'; omega
  have hr₂ : r ≤ p := by dsimp [r]; have := Int.emod_lt_of_pos (a-1) hP; omega
  have hrd : (p : ℤ) ∣ r-a := by
    have ha := Int.emod_add_mul_ediv (a-1) (p : ℤ)
    refine ⟨-((a-1)/(p : ℤ)), ?_⟩
    dsimp [r]
    linarith
  have hmem (j : ℕ) (hj : j < N/p) : r + (p : ℤ)*j ∈
      (Finset.Icc (1 : ℤ) N).filter (fun i => (p : ℤ) ∣ i - a) := by
    have hN : p*(j+1) ≤ N :=
      (Nat.mul_le_mul_left p (by omega : j+1 ≤ N/p)).trans (Nat.mul_div_le _ _)
    have hN' : (p : ℤ)*(j+1 : ℕ) ≤ N := by exact_mod_cast hN
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_,?_⟩,?_⟩
    · have hz : 0 ≤ (p : ℤ)*j := by positivity
      linarith
    · push_cast at hN'
      nlinarith only [hN',hr₂]
    · have he : r + (p : ℤ)*j - a = (r-a) + (p : ℤ)*j := by ring
      rw [he]
      exact dvd_add hrd (dvd_mul_right (p : ℤ) (j : ℤ))
  have hinj : Function.Injective (fun j : ℕ => r + (p : ℤ)*j) := by
    intro i j h
    exact_mod_cast mul_left_cancel₀ hP.ne' (add_left_cancel h)
  have hcard := Finset.card_le_card (s := (Finset.range (N/p)).image (fun j : ℕ => r+(p : ℤ)*j))
    (t := (Finset.Icc (1 : ℤ) N).filter (fun i => (p : ℤ) ∣ i-a)) (by
      intro v hv
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hv
      exact hmem j (Finset.mem_range.mp hj))
  simpa [Finset.card_image_of_injective _ hinj] using hcard

private lemma counts_as_sum {α : Type*} (s : Finset α) (P : α → Prop) [DecidablePred P] :
    ((s.filter P).card : ℝ) = ∑ i ∈ s, if P i then 1 else 0 := by
  rw [← Finset.sum_filter]
  simp

theorem OMA.solution : OMA.R_Green43_green_43_R2.H1 := by
  classical
  intro δ hδ
  have hcast : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have ht (u : ℝ) (hu : 0 < u) : Tendsto (fun N : ℕ => (N : ℝ)^u) atTop atTop :=
    (tendsto_rpow_atTop hu).comp hcast
  have hfloor : Tendsto (fun N : ℕ => ⌊(N : ℝ)^(0.51 : ℝ)⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (ht _ (by norm_num))
  have hlog4 : 0 < log 4 := log_pos (by norm_num)
  have hlog := (isLittleO_log_rpow_atTop hδ).bound (show 0 < log 4/32 by positivity)
  filter_upwards [hfloor.eventually many_upper_primes, (ht _ (by norm_num : 0 < (0.49 : ℝ))).eventually_ge_atTop 2,
    (ht _ (by norm_num : 0 < (0.51 : ℝ))).eventually_ge_atTop 4,
    hcast.eventually hlog, eventually_ge_atTop (2 : ℕ)] with N hcount h49 hx₄ hlogN hn
  intro a
  let x := (N : ℝ)^(0.51 : ℝ)
  let m := ⌊x⌋₊
  have hN : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
  have hNp : (0 : ℝ) < N := by linarith
  have hx : 0 < x := by positivity
  have hmle : (m : ℝ) ≤ x := Nat.floor_le hx.le
  have hxm : x < (m : ℝ)+1 := Nat.lt_floor_add_one x
  have hx4 : (4 : ℝ) ≤ x := hx₄
  have hm₂ : 2 ≤ m := Nat.le_floor (by change (2 : ℝ) ≤ x; linarith)
  have hmrel : x ≤ 2*(m : ℝ) := by
    have hm₂' : (2 : ℝ) ≤ m := by exact_mod_cast hm₂
    linarith
  have h2x : 2*x ≤ N := by
    have he : x * (N : ℝ)^(0.49 : ℝ) = N := by
      rw [show x = (N : ℝ)^(0.51 : ℝ) from rfl,← rpow_add hNp]
      norm_num
    nlinarith only [he, mul_le_mul_of_nonneg_left h49 hx.le]
  let P := (Finset.range (N+1)).filter (fun p => Nat.Prime p ∧ x ≤ (p : ℝ) ∧ (p : ℝ) < 2*x)
  let J := Finset.Icc (1 : ℤ) N
  let R := fun (p : ℕ) (n : ℤ) => (p : ℤ) ∣ (n-a p)
  let T := fun p => J.filter (R p)
  let S := ∑ p ∈ P, ((T p).card : ℝ)
  have hsub : upperPrimes m ⊆ P := by
    intro p hp
    simp only [upperPrimes,Finset.mem_filter,Finset.mem_range] at hp
    have hpm : m+1 ≤ p := hp.2
    have hu : p ≤ 2*m := by omega
    have huneq : p ≠ 2*m := by
      rintro rfl
      exact (Nat.not_prime_mul (by decide : (2:ℕ) ≠ 1) (by omega : m ≠ 1)) hp.1.2
    have hp' : (p : ℝ) < 2*x := by
      have : (p : ℝ) < 2*(m : ℝ) := by exact_mod_cast (lt_of_le_of_ne hu huneq)
      linarith
    have hle : (p : ℝ) ≤ N := hp'.le.trans h2x
    have hl' : (m : ℝ)+1 ≤ p := by exact_mod_cast hpm
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (by exact_mod_cast hle)),
      hp.1.2,hxm.le.trans hl',hp'⟩
  have hcount' : x * log 4 / 8 ≤ (P.card : ℝ)*log N := by
    have hcount' : (m : ℝ) * log 4 / 4 ≤ (↑(upperPrimes m).card : ℝ) * log (2*m) := hcount
    have hpcount : (↑(upperPrimes m).card : ℝ) ≤ P.card := by exact_mod_cast Finset.card_le_card hsub
    have hmpos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    have htlog := log_le_log (show 0 < (2 : ℝ)*m by positivity)
      (show 2*(m : ℝ) ≤ N by linarith)
    have h1 := mul_le_mul_of_nonneg_left htlog (show 0 ≤ (↑(upperPrimes m).card : ℝ) by positivity)
    have h2 := mul_le_mul_of_nonneg_right hpcount (log_nonneg hN.le)
    nlinarith only [hcount', h1, h2, mul_le_mul_of_nonneg_right hmrel hlog4.le]
  have hmass : (P.card : ℝ) * ((N : ℝ)/(4*x)) ≤ S := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro p hp
    have hpw := (Finset.mem_filter.mp hp).2
    have hp0 : 0 < p := hpw.1.pos
    have hpN : p ≤ N := by exact_mod_cast hpw.2.2.le.trans h2x
    have hq : 1 ≤ N/p := Nat.div_pos hpN hp0
    have hl : N ≤ 2*p*(N/p) := by
      have hmod := Nat.mod_lt N hp0
      have he := Nat.mod_add_div N p
      have hk := Nat.mul_le_mul_left p hq
      nlinarith
    have hl' : (N : ℝ) ≤ (2 : ℝ)*p*(↑(N/p) : ℝ) := by exact_mod_cast hl
    have hdiv : (N : ℝ)/(4*x) ≤ (↑(N/p) : ℝ) := by
      apply (div_le_iff₀ (by positivity : 0 < 4*x)).mpr
      have hh := mul_le_mul_of_nonneg_right hpw.2.2.le (show 0 ≤ (↑(N/p) : ℝ) by positivity)
      nlinarith only [hl', hh]
    exact hdiv.trans (by exact_mod_cast count_residue N p hp0 (a p))
  have hmass' : (N : ℝ)*log 4/32 ≤ S*log N := by
    have k := mul_le_mul_of_nonneg_right hmass (log_nonneg hN.le)
    have k' := mul_le_mul_of_nonneg_left hcount' (show 0 ≤ (N : ℝ)/(4*x) by positivity)
    have eq : ((N : ℝ)/(4*x)) * (x * log 4 / 8) = (N : ℝ)*log 4/32 := by field_simp; ring
    rw [eq] at k'
    calc
      _ ≤ (N : ℝ) / (4*x) * (P.card * log N) := k'
      _ ≤ S*log N := by simpa only [mul_assoc,mul_left_comm,mul_comm] using k
  have hlog' : log N ≤ (log 4/32)*(N : ℝ)^δ := by
    have hnon : 0 ≤ (N : ℝ)^δ := rpow_nonneg hNp.le _
    exact (le_abs_self _).trans (by simpa only [Function.comp_apply,Real.norm_eq_abs,
      (abs_of_nonneg hnon)] using hlogN)
  have hfinal : (N : ℝ)^(1-δ) ≤ S := by
    apply le_of_mul_le_mul_right _ (log_pos hN)
    have he : (N : ℝ)^(1-δ)*(N : ℝ)^δ = N := by
      rw [← rpow_add hNp,show 1-δ+δ=1 by ring,rpow_one]
    calc
      _ ≤ (N : ℝ)^(1-δ)*((log 4/32)*(N : ℝ)^δ) :=
        mul_le_mul_of_nonneg_left hlog' (rpow_nonneg hNp.le _)
      _ = (N : ℝ)*log 4/32 := by linear_combination (log 4/32)*he
      _ ≤ S*log N := hmass'
  have hs : S = ∑ n ∈ J, ((P.filter (fun p => R p n)).card : ℝ) := by
    dsimp only [S,T]
    simp_rw [counts_as_sum]
    exact Finset.sum_comm
  rw [hs] at hfinal
  simpa only [P,R,J,Finset.filter_filter,and_assoc] using hfinal
