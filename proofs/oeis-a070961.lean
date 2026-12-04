import OMAStatements.S_oeis_a070961

open Filter Finset ArithmeticFunction
open scoped BigOperators Topology

namespace OMA.S_oeis_a070961
abbrev I (N : ℕ) := Finset.Icc 1 N
abbrev layer (N k : ℕ) := (I N).filter (fun n => cardFactors n = k)
noncomputable def H (N : ℕ) : ℝ := ∑ n ∈ I N, (n : ℝ)⁻¹
noncomputable def S (N k : ℕ) : ℝ := ∑ n ∈ layer N k, (n : ℝ)⁻¹

lemma mem_I {n N : ℕ} : n ∈ I N ↔ 0 < n ∧ n ≤ N := by
  simp [I, Nat.one_le_iff_ne_zero, Nat.pos_iff_ne_zero]

lemma sum_mult {N d : ℕ} (hd : 0 < d) (f : ℕ → ℝ) :
    ∑ n ∈ (I N).filter (fun n => d ∣ n), f n = ∑ m ∈ I (N / d), f (d * m) := by
  apply Finset.sum_bij' (fun n _ => n / d) (fun m _ => d * m)
  · intro n hn
    obtain ⟨hn, hdn⟩ := Finset.mem_filter.mp hn
    obtain ⟨m, rfl⟩ := hdn
    have he : d * m / d = m := by simp [hd]
    rw [he, mem_I]
    have hh := mem_I.mp hn
    exact ⟨by by_contra! hm; simp [show m = 0 by omega] at hh, (Nat.le_div_iff_mul_le hd).2 (by simpa [mul_comm] using hh.2)⟩
  · intro m hm
    obtain ⟨hm, hN⟩ := mem_I.mp hm
    exact Finset.mem_filter.mpr ⟨mem_I.mpr ⟨Nat.mul_pos hd hm, by simpa [mul_comm] using (Nat.le_div_iff_mul_le hd).1 hN⟩, dvd_mul_right _ _⟩
  · intro n hn
    exact Nat.mul_div_cancel' (Finset.mem_filter.mp hn).2
  · intro m hm
    simp [hd]
  · intro n hn
    rw [Nat.mul_div_cancel' (Finset.mem_filter.mp hn).2]

lemma harmonic_id (N : ℕ) : H N = (harmonic N : ℝ) := by
  rw [harmonic_eq_sum_Icc, Rat.cast_sum]
  simp [H]

lemma Hmono : Monotone H := by
  intro N M h
  exact sum_le_sum_of_subset_of_nonneg (fun n hn => mem_I.mpr ⟨(mem_I.mp hn).1, (mem_I.mp hn).2.trans h⟩) (fun n _ _ => by positivity)

lemma Hnonneg (N : ℕ) : 0 ≤ H N := Finset.sum_nonneg (fun _ _ => by positivity)

lemma hdiff (N d : ℕ) (hd : 0 < d) : H N - H (N / d) ≤ 1 + Real.log d := by
  by_cases hn : N = 0
  · subst N
    have := Real.log_nonneg (show (1 : ℝ) ≤ d by exact_mod_cast hd)
    simp [H, I]
    linarith
  have hf : ⌊(N : ℝ) / d⌋₊ = N / d := Nat.floor_div_eq_div (K := ℝ) N d
  have hh := log_le_harmonic_floor ((N : ℝ) / d) (by positivity)
  rw [hf, ← harmonic_id] at hh
  have hu := harmonic_le_one_add_log N
  rw [← harmonic_id] at hu
  rw [Real.log_div (by exact_mod_cast hn) (by positivity)] at hh
  linarith

lemma sdiff (N M k : ℕ) (h : M ≤ N) : S N k - S M k ≤ H N - H M := by
  have hI : I M ⊆ I N := fun n hn => mem_I.mpr ⟨(mem_I.mp hn).1, (mem_I.mp hn).2.trans h⟩
  have hL : layer M k ⊆ layer N k := Finset.filter_subset_filter _ hI
  have hsub : layer N k \ layer M k ⊆ I N \ I M := by
    intro n hn
    obtain ⟨h1,h2⟩ := Finset.mem_sdiff.mp hn
    obtain ⟨h3,h4⟩ := Finset.mem_filter.mp h1
    exact Finset.mem_sdiff.mpr ⟨h3, fun hm => h2 (Finset.mem_filter.mpr ⟨hm,h4⟩)⟩
  have hh := sum_le_sum_of_subset_of_nonneg hsub (f := fun n : ℕ => (n : ℝ)⁻¹) (fun _ _ _ => by positivity)
  have hl := Finset.sum_sdiff hL (f := fun n : ℕ => (n : ℝ)⁻¹)
  have hi := Finset.sum_sdiff hI (f := fun n : ℕ => (n : ℝ)⁻¹)
  unfold S H
  linarith

noncomputable def J (d n : ℕ) : ℝ := if d ∣ n then 1 else 0
noncomputable def A (P : Finset ℕ) : ℝ := ∑ p ∈ P, (p : ℝ)⁻¹
noncomputable def C (P : Finset ℕ) : ℝ := ∑ p ∈ P, (p : ℝ)⁻¹ * (1 + Real.log p)
noncomputable def B (P : Finset ℕ) (n : ℕ) : ℝ := ∑ p ∈ P, J p n
noncomputable def W (s : Finset ℕ) (f : ℕ → ℝ) : ℝ := ∑ n ∈ s, (n : ℝ)⁻¹ * f n

lemma w_const (s : Finset ℕ) (a : ℝ) : W s (fun _ => a) = (∑ n ∈ s, (n : ℝ)⁻¹) * a := by
  simp [W, Finset.sum_mul]
lemma w_add (s : Finset ℕ) (f g : ℕ → ℝ) : W s (fun n => f n + g n) = W s f + W s g := by
  simp only [W, mul_add, Finset.sum_add_distrib]
lemma w_sub (s : Finset ℕ) (f g : ℕ → ℝ) : W s (fun n => f n - g n) = W s f - W s g := by
  simp only [W, mul_sub, Finset.sum_sub_distrib]
lemma w_mul (s : Finset ℕ) (a : ℝ) (f : ℕ → ℝ) : W s (fun n => a * f n) = a * W s f := by
  simp only [W, Finset.mul_sum]; congr 1; funext n; ring
lemma w_sum (s t : Finset ℕ) (f : ℕ → ℕ → ℝ) :
    W s (fun n => ∑ p ∈ t, f p n) = ∑ p ∈ t, W s (f p) := by
  simp only [W, Finset.mul_sum]; exact Finset.sum_comm
lemma w_mono (s : Finset ℕ) {f g : ℕ → ℝ} (h : ∀ n ∈ s, f n ≤ g n) : W s f ≤ W s g := by
  exact sum_le_sum (fun n hn => mul_le_mul_of_nonneg_left (h n hn) (by positivity))
lemma w_J {N d : ℕ} (hd : 0 < d) : W (I N) (J d) = (d : ℝ)⁻¹ * H (N / d) := by
  simp only [W, J, mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
  rw [sum_mult hd]
  simp [H, Nat.cast_mul, Finset.mul_sum, mul_comm]

lemma w_J_layer {N p k : ℕ} (hp : p.Prime) :
    W (layer N (k+1)) (J p) = (p : ℝ)⁻¹ * S (N / p) k := by
  calc
    _ = ∑ n ∈ (I N).filter (fun n => p ∣ n), if cardFactors n = k+1 then (n : ℝ)⁻¹ else 0 := by
      simp only [W, J, mul_ite, mul_one, mul_zero, ← Finset.sum_filter, Finset.filter_filter, and_comm]
    _ = _ := by
      rw [sum_mult hp.pos]
      unfold S
      rw [Finset.mul_sum, Finset.sum_filter]
      apply sum_congr rfl
      intro m hm
      rw [cardFactors_mul hp.ne_zero (mem_I.mp hm).1.ne', cardFactors_apply_prime hp]
      simp [add_comm 1, Nat.cast_mul, mul_comm]

lemma bigA : ∃ P : Finset ℕ, (∀ p ∈ P, p.Prime) ∧ (200000000000000 : ℝ) ≤ A P := by
  by_contra! h
  apply Nat.Primes.not_summable_one_div
  refine summable_of_sum_le (fun _ => by positivity) (c := 200000000000000) (fun s => ?_)
  let e : Nat.Primes ↪ ℕ := ⟨Subtype.val, Subtype.val_injective⟩
  have hp : ∀ p ∈ s.map e, Nat.Prime p := by
    intro p hp
    obtain ⟨q, _, rfl⟩ := Finset.mem_map.mp hp
    exact q.property
  have hs := (h (s.map e) hp).le
  unfold A at hs
  rw [Finset.sum_map] at hs
  simp only [one_div]
  exact hs

lemma w_JJ {N p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) :
    W (I N) (fun n => J p n * J q n) ≤ ((p : ℝ)⁻¹ * (q : ℝ)⁻¹ + if p = q then (p : ℝ)⁻¹ else 0) * H N := by
  by_cases he : p = q
  · subst q
    have hfun : (fun n => J p n * J p n) = J p := by
      funext n
      by_cases h : p ∣ n <;> simp [J, h]
    rw [hfun, w_J hp.pos, if_pos rfl]
    have hb := mul_le_mul_of_nonneg_left (Hmono (Nat.div_le_self N p)) (show 0 ≤ (p : ℝ)⁻¹ by positivity)
    exact hb.trans (mul_le_mul_of_nonneg_right (by nlinarith) (Hnonneg N))
  · have hc : Nat.Coprime p q := (Nat.coprime_primes hp hq).2 he
    have hf : (fun n => J p n * J q n) = J (p*q) := by
      funext n
      by_cases h₁ : p ∣ n <;> by_cases h₂ : q ∣ n
      · simp [J, h₁, h₂, hc.mul_dvd_of_dvd_of_dvd h₁ h₂]
      · simp [J, h₁, h₂, show ¬ p*q ∣ n from fun h => h₂ ((dvd_mul_left q p).trans h)]
      · simp [J, h₁, h₂, show ¬ p*q ∣ n from fun h => h₁ ((dvd_mul_right p q).trans h)]
      · simp [J, h₁, h₂, show ¬ p*q ∣ n from fun h => h₁ ((dvd_mul_right p q).trans h)]
    rw [hf, w_J (Nat.mul_pos hp.pos hq.pos), if_neg he, add_zero, Nat.cast_mul]
    simpa [mul_comm] using mul_le_mul_of_nonneg_left (Hmono (Nat.div_le_self N (p * q))) (show 0 ≤ ((p : ℝ)*q)⁻¹ by positivity)

lemma variance (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (N : ℕ) (hN : 2 * C P ≤ H N) :
    W (I N) (fun n => (B P n - A P)^2) ≤ 2 * A P * H N := by
  have ha : 0 ≤ A P := Finset.sum_nonneg (fun _ _ => by positivity)
  have hfirst : A P * H N - C P ≤ W (I N) (B P) := by
    unfold A C B
    rw [w_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    apply sum_le_sum
    intro p hp
    rw [w_J (hP p hp).pos, ← mul_sub]
    exact mul_le_mul_of_nonneg_left (by linarith [hdiff N p (hP p hp).pos]) (by positivity)
  have hsecond : W (I N) (fun n => B P n ^ 2) ≤ (A P ^ 2 + A P) * H N := by
    simp only [B, pow_two, Finset.sum_mul, Finset.mul_sum, w_sum]
    calc
      _ ≤ ∑ p ∈ P, ∑ q ∈ P, ((p : ℝ)⁻¹ * (q : ℝ)⁻¹ + if p = q then (p : ℝ)⁻¹ else 0) * H N := by
        apply sum_le_sum
        intro p hp
        apply sum_le_sum
        intro q hq
        simpa only [mul_comm (J q _)] using (w_JJ (N := N) (hP p hp) (hP q hq))
      _ = _ := by
        simp only [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_ite_eq]
        have hu : (∑ p ∈ P, if p ∈ P then (p : ℝ)⁻¹ else 0) = A P := by
          exact sum_congr rfl (fun p hp => if_pos hp)
        have hb : (∑ p ∈ P, ∑ q ∈ P, (p : ℝ)⁻¹ * (q : ℝ)⁻¹) = A P * A P := by
          unfold A
          rw [Finset.sum_mul]
          simp only [Finset.mul_sum]
        rw [hu, hb]
  have he : (fun n => (B P n - A P)^2) = (fun n => (B P n ^ 2 - (2*A P)*B P n) + A P ^ 2) := by
    funext n; ring
  rw [he, w_add, w_sub, w_mul, w_const]
  change W (I N) (fun n => B P n ^ 2) - (2 * A P) * W (I N) (B P) + H N * A P ^ 2 ≤ _
  nlinarith [mul_le_mul_of_nonneg_left hfirst (show 0 ≤ 2*A P by positivity), mul_le_mul_of_nonneg_left hN ha]

lemma shift (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (hA : (200000000000000 : ℝ) ≤ A P)
    (N k : ℕ) (hN : 20000000 * C P ≤ A P * H N) (hC : 2 * C P ≤ H N) :
    S N k ≤ S N (k+1) + H N / 5000000 := by
  let L := layer N (k+1)
  have hs : S N (k+1) ≤ H N := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
  have ha : 0 < A P := by linarith
  have hl : A P * S N k - C P ≤ W L (B P) := by
    unfold A C B
    rw [w_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    apply sum_le_sum
    intro p hp
    change _ ≤ W (layer N (k+1)) (J p)
    rw [w_J_layer (hP p hp), ← mul_sub]
    exact mul_le_mul_of_nonneg_left (by linarith [sdiff N (N / p) k (Nat.div_le_self N p), hdiff N p (hP p hp).pos]) (by positivity)
  have hv : W L (fun n => (B P n - A P)^2) ≤ 2 * A P * H N :=
    (sum_le_sum_of_subset_of_nonneg (show L ⊆ I N from filter_subset _ _) (fun _ _ _ => by positivity)).trans (variance P hP N hC)
  have hu : W L (fun n => B P n - A P) ≤ W L (fun n => 10000000 + (B P n - A P)^2 / 40000000) := by
    apply w_mono
    intro n _
    nlinarith [sq_nonneg (B P n - A P - 20000000)]
  have he : (fun n => 10000000 + (B P n - A P)^2 / 40000000) =
      (fun n => (10000000 : ℝ) + (40000000 : ℝ)⁻¹ * (B P n - A P)^2) := by
    funext n; ring
  rw [w_sub, he, w_add, w_mul, w_const, w_const] at hu
  change W L (B P) - S N (k+1) * A P ≤ S N (k+1) * 10000000 + (40000000 : ℝ)⁻¹ * W L (fun n => (B P n - A P)^2) at hu
  apply le_of_mul_le_mul_left _ ha
  nlinarith [Hnonneg N, mul_le_mul_of_nonneg_right hA (Hnonneg N), hv, hs]

lemma sumS (N k m : ℕ) : ∑ j ∈ range m, S N (k+j) ≤ H N := by
  unfold S H
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply sum_le_sum
  intro n hn
  simp only [← Finset.sum_filter]
  by_cases he : ∃ j ∈ range m, cardFactors n = k+j
  · obtain ⟨j, hj, he⟩ := he
    have hf : (range m).filter (fun j => cardFactors n = k+j) = {j} := by
      ext i
      simp only [mem_filter, mem_singleton]
      constructor
      · intro h; omega
      · rintro rfl; exact ⟨hj, he⟩
    simp [hf]
  · have hf : (range m).filter (fun j => cardFactors n = k+j) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro j hj
      exact he ⟨j, (mem_filter.mp hj).1, (mem_filter.mp hj).2⟩
    rw [hf, Finset.sum_empty]
    positivity

lemma smallS : ∀ᶠ N : ℕ in atTop, ∀ k, S N k ≤ H N / 1000 := by
  obtain ⟨P, hP, hA⟩ := bigA
  have ha : (1 : ℝ) ≤ A P := by linarith
  have hh : Tendsto H atTop atTop := by
    apply tendsto_atTop_mono (g := H) (f := fun N : ℕ => Real.log N)
    · intro N
      rw [harmonic_id]
      simpa using log_le_harmonic_floor (N : ℝ) (by positivity)
    · exact Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [(tendsto_atTop.1 hh) (max (2 * C P) (20000000 * C P))] with N hN
  have hC := (le_max_left _ _).trans hN
  have hV : 20000000 * C P ≤ A P * H N := (le_max_right _ _).trans (hN.trans (by nlinarith [mul_le_mul_of_nonneg_right ha (Hnonneg N)]))
  intro k
  have hs := shift P hP hA N
  have hstep : ∀ j : ℕ, S N k ≤ S N (k+j) + (j : ℝ) * (H N / 5000000) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      push_cast
      rw [← Nat.add_assoc]
      linarith [hs (k+j) hV hC]
  have hsum : (∑ _ ∈ range 2000, (S N k - H N / 2500)) ≤ ∑ j ∈ range 2000, S N (k+j) := by
    apply sum_le_sum
    intro j hj
    have hj' : (j : ℝ) ≤ 2000 := by exact_mod_cast (mem_range.mp hj).le
    nlinarith [hstep j, mul_le_mul_of_nonneg_right hj' (show 0 ≤ H N / 5000000 from div_nonneg (Hnonneg N) (by norm_num))]
  have hc := hsum.trans (sumS N k 2000)
  simp at hc
  linarith [Hnonneg N]

noncomputable def R (n : ℕ) : ℝ := ∑ p ∈ n.primeFactors, Real.log p

lemma rad_nonneg (n : ℕ) : 0 ≤ R n := by
  apply sum_nonneg
  intro p hp
  exact Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le)

lemma rad_log {n : ℕ} (hn : n ≠ 0) (h : ∀ p ∈ n.primeFactors, ¬ p^8 ∣ n) : Real.log n ≤ 8 * R n := by
  have he : (∏ p ∈ n.primeFactors, ((p : ℝ) ^ n.factorization p)) = (n : ℝ) := by
    exact_mod_cast (Nat.prod_primeFactors_pow_factorization hn).symm
  rw [← he, Real.log_prod (fun p hp => pow_ne_zero _ (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero))]
  unfold R
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro p hp
  have hpr := Nat.prime_of_mem_primeFactors hp
  have hlt : n.factorization p < 8 := lt_of_not_ge (fun hle => h p hp ((hpr.pow_dvd_iff_le_factorization hn).2 hle))
  rw [Real.log_pow]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hlt.le) (Real.log_nonneg (by exact_mod_cast hpr.one_lt.le))

lemma rad_sum (N k : ℕ) : ∑ n ∈ layer N (k+1), R n = ∑ m ∈ layer N k, Chebyshev.theta ((N / m : ℕ) : ℝ) := by
  classical
  unfold R
  simp only [Chebyshev.theta_eq_sum_primesLE_log, Finset.sum_sigma']
  refine Finset.sum_bij' (fun x _ => ⟨x.1 / x.2, x.2⟩) (fun y _ => ⟨y.2 * y.1, y.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨n,p⟩ hx
    have hnl : n ∈ layer N (k+1) := (Finset.mem_sigma.mp hx).1
    have hp : p ∈ n.primeFactors := (Finset.mem_sigma.mp hx).2
    obtain ⟨hn,hk⟩ := Finset.mem_filter.mp hnl
    obtain ⟨hn0, hnN⟩ := mem_I.mp hn
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hd := Nat.dvd_of_mem_primeFactors hp
    obtain ⟨m,rfl⟩ := hd
    have hm0 : 0 < m := by by_contra! hh; simp [show m = 0 by omega] at hn0
    have hmN := (Nat.le_div_iff_mul_le hpr.pos).2 (by simpa [mul_comm] using hnN)
    rw [cardFactors_mul hpr.ne_zero hm0.ne', cardFactors_apply_prime hpr] at hk
    apply Finset.mem_sigma.mpr
    change p * m / p ∈ layer N k ∧ p ∈ (N / (p * m / p)).primesLE
    rw [Nat.mul_div_cancel_left _ hpr.pos]
    exact ⟨mem_filter.mpr ⟨mem_I.mpr ⟨hm0, hmN.trans (Nat.div_le_self _ _)⟩, by omega⟩,
      Nat.mem_primesLE.mpr ⟨(Nat.le_div_iff_mul_le hm0).2 hnN, hpr⟩⟩
  · rintro ⟨m,p⟩ hy
    have hml : m ∈ layer N k := (Finset.mem_sigma.mp hy).1
    have hp : p ∈ (N/m).primesLE := (Finset.mem_sigma.mp hy).2
    obtain ⟨hm,hk⟩ := Finset.mem_filter.mp hml
    obtain ⟨hm0, _⟩ := mem_I.mp hm
    obtain ⟨hpN,hpr⟩ := Nat.mem_primesLE.mp hp
    have hp0 := Nat.mul_pos hpr.pos hm0
    apply Finset.mem_sigma.mpr
    change p*m ∈ layer N (k+1) ∧ p ∈ (p*m).primeFactors
    refine ⟨mem_filter.mpr ⟨mem_I.mpr ⟨hp0, (Nat.le_div_iff_mul_le hm0).1 hpN⟩, ?_⟩, ?_⟩
    · rw [cardFactors_mul hpr.ne_zero hm0.ne', cardFactors_apply_prime hpr, hk, add_comm]
    · exact Nat.mem_primeFactors.mpr ⟨hpr, dvd_mul_right p m, hp0.ne'⟩
  · rintro ⟨n,p⟩ hx
    have hp : p ∈ n.primeFactors := (Finset.mem_sigma.mp hx).2
    have hd := Nat.dvd_of_mem_primeFactors hp
    change (⟨p * (n / p), p⟩ : Sigma (fun _ : ℕ => ℕ)) = ⟨n,p⟩
    rw [Nat.mul_div_cancel' hd]
  · rintro ⟨m,p⟩ hy
    have hp : p ∈ (N/m).primesLE := (Finset.mem_sigma.mp hy).2
    have hd := (Nat.mem_primesLE.mp hp).2.pos
    change (⟨p * m / p, p⟩ : Sigma (fun _ : ℕ => ℕ)) = ⟨m,p⟩
    rw [Nat.mul_div_cancel_left _ hd]
  · intros; rfl

lemma rad_bound (N k : ℕ) : ∑ n ∈ layer N (k+1), R n ≤ 4 * N * S N k := by
  rw [rad_sum, S, Finset.mul_sum]
  apply sum_le_sum
  intro m hm
  have hlog : Real.log 4 ≤ 4 := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)]
  have hm0 : 0 < m := (mem_I.mp (mem_filter.mp hm).1).1
  calc
    _ ≤ Real.log 4 * (↑(N / m : ℕ) : ℝ) := Chebyshev.theta_le_log4_mul_x (by positivity)
    _ ≤ 4 * (↑(N / m : ℕ) : ℝ) := mul_le_mul_of_nonneg_right hlog (by positivity)
    _ ≤ _ := by
      rw [mul_assoc 4, ← div_eq_mul_inv]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      rw [le_div_iff₀ (by positivity)]
      exact_mod_cast Nat.div_mul_le_self N m

noncomputable def bad (N : ℕ) : Finset ℕ := by
  classical exact (Ioc 1 N).biUnion (fun d => (I N).filter (fun n => d^8 ∣ n))

lemma bad_bound (N : ℕ) (hN : 1 ≤ N) : ((bad N).card : ℝ) ≤ (N : ℝ) / 64 := by
  classical
  have he (d : ℕ) : ((I N).filter (fun n => d^8 ∣ n)).card = N / d^8 := by
    rw [show I N = Ioc 0 N by ext n; exact mem_I.trans Finset.mem_Ioc.symm]
    exact Nat.Ioc_filter_dvd_card_eq_div _ _
  have hcard := Finset.card_biUnion_le (s := Ioc 1 N) (t := fun d => (I N).filter (fun n => d^8 ∣ n))
  have hc : ((bad N).card : ℝ) ≤ ∑ d ∈ Ioc 1 N, ((N / d^8 : ℕ) : ℝ) := by
    simp only [he] at hcard
    exact_mod_cast hcard
  refine hc.trans ?_
  calc
    _ ≤ ∑ d ∈ Ioc 1 N, ((N : ℝ) / 64) * (((d : ℝ)^2)⁻¹) := by
      apply sum_le_sum
      intro d hd
      have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast (show 2 ≤ d from (mem_Ioc.mp hd).1)
      have hpow : (64 : ℝ) ≤ (d : ℝ)^6 := by
        convert (show (2 : ℝ)^6 ≤ (d : ℝ)^6 by gcongr) using 1
        norm_num
      have hp : (0 : ℝ) < d := by linarith
      have hh : ((N / d^8 : ℕ) : ℝ) ≤ (N : ℝ) / (d : ℝ)^8 := by
        rw [le_div_iff₀ (by positivity)]
        exact_mod_cast Nat.div_mul_le_self N (d^8)
      refine hh.trans ?_
      rw [show ((N : ℝ) / 64) * ((d : ℝ)^2)⁻¹ = (N : ℝ) / (64 * (d : ℝ)^2) by field_simp]
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      calc
        _ ≤ (d : ℝ)^6 * (d : ℝ)^2 := mul_le_mul_of_nonneg_right hpow (by positivity)
        _ = _ := by ring
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      have hh := sum_Ioc_inv_sq_le_sub (α := ℝ) (show (1 : ℕ) ≠ 0 by decide) hN
      simp only [Nat.cast_one, inv_one] at hh
      exact mul_le_of_le_one_right (by positivity) (hh.trans (sub_le_self _ (by positivity)))

lemma level_count (N k : ℕ) (hn : 1 ≤ N) (hlog : 1 ≤ Real.log N) (hlog' : 2 * Real.log 100 ≤ Real.log N)
    (hs : ∀ i, S N i ≤ H N / 1000) (hH : H N ≤ 1 + Real.log N) :
    ((layer N k).card : ℝ) ≤ (N : ℝ) / 5 := by
  classical
  cases k with
  | zero =>
    have hsub : layer N 0 ⊆ {1} := by
      intro n hn
      obtain ⟨hn,hk⟩ := mem_filter.mp hn
      have h0 := (mem_I.mp hn).1.ne'
      simp only [cardFactors_eq_zero_iff_eq_zero_or_one] at hk
      simpa using hk.resolve_left h0
    have hc := Finset.card_le_card hsub
    have hN : (5 : ℝ) ≤ N := by
      by_contra! h
      have hN' : (0 : ℝ) < N := by exact_mod_cast hn
      have hl := Real.log_le_log hN' (show (N : ℝ) ≤ 100 by linarith)
      linarith [Real.log_pos (show (1 : ℝ) < 100 by norm_num)]
    simp only [card_singleton] at hc
    have hh : ((layer N 0).card : ℝ) ≤ 1 := by exact_mod_cast hc
    linarith
  | succ k =>
    let L := layer N (k+1)
    let E := I (N / 100) ∪ bad N
    let G := L \ E
    have hE : (E.card : ℝ) ≤ (N : ℝ) / 100 + (N : ℝ) / 64 := by
      have hc : (E.card : ℝ) ≤ ((I (N / 100)).card : ℝ) + ((bad N).card : ℝ) := by exact_mod_cast Finset.card_union_le _ _
      have hcut : (((I (N / 100)).card : ℕ) : ℝ) ≤ (N : ℝ) / 100 := by
        simp only [I, Nat.card_Icc]; simp only [Nat.add_sub_cancel]
        rw [le_div_iff₀ (by norm_num)]
        exact_mod_cast Nat.div_mul_le_self N 100
      linarith [bad_bound N hn]
    have hGsum : (G.card : ℝ) * (Real.log N / 2) ≤ 8 * ∑ n ∈ L, R n := by
      have hl (n : ℕ) (hnG : n ∈ G) : Real.log N / 2 ≤ 8 * R n := by
        obtain ⟨hnL,hnE⟩ := Finset.mem_sdiff.mp hnG
        obtain ⟨hn0,hnN⟩ := mem_I.mp (mem_filter.mp hnL).1
        have hcut : N / 100 < n := by
          by_contra! h
          exact hnE (Finset.mem_union_left _ (mem_I.mpr ⟨hn0,h⟩))
        have hlogn : Real.log N / 2 ≤ Real.log n := by
          have hh : (N : ℝ) ≤ 100 * n := by
            rw [mul_comm]
            exact_mod_cast ((Nat.div_lt_iff_lt_mul (by decide : 0 < 100)).1 hcut).le
          have hi := Real.log_le_log (show 0 < (N : ℝ) by exact_mod_cast hn) hh
          rw [Real.log_mul (by norm_num) (by positivity)] at hi
          linarith
        refine hlogn.trans (rad_log hn0.ne' ?_)
        intro p hp hd
        apply hnE
        apply Finset.mem_union_right
        unfold bad
        apply Finset.mem_biUnion.mpr
        exact ⟨p, mem_Ioc.mpr ⟨(Nat.prime_of_mem_primeFactors hp).one_lt, (Nat.le_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hp)).trans hnN⟩,
          mem_filter.mpr ⟨(mem_filter.mp hnL).1,hd⟩⟩
      rw [Finset.mul_sum]
      have hh := sum_le_sum hl
      rw [Finset.sum_const, nsmul_eq_mul] at hh
      exact hh.trans (sum_le_sum_of_subset_of_nonneg (show G ⊆ L from sdiff_subset) (fun n _ _ => mul_nonneg (by norm_num) (rad_nonneg n)))
    have hG : (G.card : ℝ) ≤ 16 * 4 * 2 * (N : ℝ) / 1000 := by
      have h1 := (rad_bound N k).trans (mul_le_mul_of_nonneg_left (hs k) (show 0 ≤ (4 : ℝ) * N by positivity))
      have h2 := mul_le_mul_of_nonneg_left (show H N ≤ 2 * Real.log N by linarith) (show 0 ≤ (4 : ℝ) * N / 1000 by positivity)
      apply le_of_mul_le_mul_right _ (show 0 < Real.log N by linarith)
      linarith only [hGsum, h1, h2]
    have hsub : L ⊆ G ∪ E := by
      intro n hm
      by_cases h : n ∈ E
      · exact mem_union_right _ h
      · exact mem_union_left _ (Finset.mem_sdiff.mpr ⟨hm,h⟩)
    have hc : (L.card : ℝ) ≤ (G.card : ℝ) + (E.card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    change (L.card : ℝ) ≤ _
    linarith [show (N : ℝ) ≥ 0 by positivity]

lemma final_bound : (8 / 10 : ℝ) ≤ Filter.liminf ratio Filter.atTop := by
  have hlog : Tendsto (fun N : ℕ => Real.log N) atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have he : ∀ᶠ N : ℕ in atTop, (8 / 10 : ℝ) ≤ ratio N := by
    filter_upwards [smallS, (tendsto_atTop.1 hlog) 1, (tendsto_atTop.1 hlog) (2 * Real.log 100), eventually_ge_atTop (1 : ℕ)] with N hs h1 h2 hn
    have hc := level_count N (cardFactors N) hn h1 h2 hs (by rw [harmonic_id]; exact harmonic_le_one_add_log N)
    have hsum : a N + (layer N (cardFactors N)).card = N := by
      unfold a
      rw [add_comm, Finset.card_filter_add_card_filter_not]
      simp [I, Nat.card_Icc]
    have hreal : (a N : ℝ) + ((layer N (cardFactors N)).card : ℝ) = N := by exact_mod_cast hsum
    rw [ratio, le_div_iff₀ (show (0 : ℝ) < N by exact_mod_cast hn)]
    linarith
  refine Filter.le_liminf_of_le (u := ratio) ?_ he
  apply Filter.IsBoundedUnder.isCoboundedUnder_ge
  refine ⟨1, ?_⟩
  change ∀ᶠ N : ℕ in atTop, ratio N ≤ 1
  apply Filter.Eventually.of_forall
  intro N
  have ha : a N ≤ N := by
    unfold a
    exact (Finset.card_filter_le _ _).trans (by simp [Nat.card_Icc])
  exact div_le_one_of_le₀ (by exact_mod_cast ha) (by positivity)

end OMA.S_oeis_a070961

open OMA.S_oeis_a070961

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a070961.main) := by
  intro h
  exact (not_lt_of_ge final_bound) h.2.2
