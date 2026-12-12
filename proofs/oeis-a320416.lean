import OMAStatements.S_oeis_a320416

namespace OMA.S_oeis_a320416

open PowerSeries Finset BigOperators ArithmeticFunction

private lemma sig_pp (k p r : ℕ) (hp : p.Prime) :
    (sigmaK k (p ^ r) : ℤ) = ∑ i ∈ range (r + 1), ((p : ℤ) ^ k) ^ i := by
  simp [sigmaK, Nat.divisors_prime_pow hp, ← pow_mul, mul_comm]

private lemma sig_rel (p r : ℕ) (hp : p.Prime) :
    ((p : ℤ) + 1) * sigmaK 2 (p ^ r) = ((p : ℤ) ^ (r + 1) + 1) * sigmaK 1 (p ^ r) := by
  have h1 := geom_sum_mul (p : ℤ) (r + 1)
  have h2 := geom_sum_mul ((p : ℤ) ^ 2) (r + 1)
  have s1 := sig_pp 1 p r hp
  simp only [pow_one] at s1
  rw [← s1] at h1; rw [← sig_pp 2 p r hp, ← pow_mul, mul_comm 2, pow_mul] at h2
  apply mul_left_cancel₀ (by have := hp.two_le; omega : (p : ℤ) - 1 ≠ 0)
  linear_combination h2 - ((p : ℤ) ^ (r + 1) + 1) * h1

private def fpp (p r : ℕ) : ℤ :=
  (((p : ℤ) ^ (r + 1) + 1) * sigmaK 3 (p ^ r)) / (p + 1)

private lemma fpp_mul (p r : ℕ) (hp : p.Prime) :
    ((p : ℤ) + 1) * fpp p r = ((p : ℤ) ^ (r + 1) + 1) * sigmaK 3 (p ^ r) := by
  apply Int.mul_ediv_cancel'
  rw [sig_pp 3 p r hp, show (p : ℤ) + 1 = ((p + 1 : ℕ) : ℤ) by push_cast; rfl,
    ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have h0 : ((-1 : ℤ) ^ (r + 1) + 1) * ∑ i ∈ range (r + 1), ((-1 : ℤ) ^ 3) ^ i = 0 := by
    have hsq : ((-1 : ℤ) ^ (r + 1)) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have h2 : (((-1 : ℤ) ^ (r + 1) + 1) * ∑ i ∈ range (r + 1), (-1 : ℤ) ^ i) * (-2) = 0 := by
      linear_combination ((-1 : ℤ) ^ (r + 1) + 1) * geom_sum_mul (-1 : ℤ) (r + 1) + hsq
    simpa [show (-1 : ℤ) ^ 3 = -1 by norm_num] using (mul_eq_zero.mp h2).resolve_right (by norm_num)
  have hp1 : (p : ZMod (p + 1)) = -1 :=
    eq_neg_iff_add_eq_zero.mpr (by exact_mod_cast ZMod.natCast_self (p + 1))
  have hcast := congr_arg (Int.cast : ℤ → ZMod (p + 1)) h0
  push_cast at hcast ⊢
  rw [hp1, show (-1 : ZMod (p + 1)) ^ 3 = -1 by ring]
  exact hcast

private lemma fpp_eq_L (p r : ℕ) (hp : p.Prime) : (fpp p r : ℚ) = L320416 (p ^ r) := by
  have hne : p ^ r ≠ 0 := pow_ne_zero r hp.ne_zero
  have hs1 : (sigmaK 1 (p ^ r) : ℚ) ≠ 0 := by
    have : 1 ≤ sigmaK 1 (p ^ r) := by
      simpa [sigmaK] using single_le_sum (f := fun d => d) (fun _ _ => Nat.zero_le _)
        (Nat.mem_divisors.mpr ⟨one_dvd _, hne⟩)
    positivity
  simp only [L320416, hne, ↓reduceIte]
  rw [eq_div_iff hs1]
  apply mul_left_cancel₀ (by positivity : ((p : ℚ) + 1) ≠ 0)
  have h1 : ((p : ℚ) + 1) * fpp p r = ((p : ℚ) ^ (r + 1) + 1) * sigmaK 3 (p ^ r) := by
    exact_mod_cast fpp_mul p r hp
  have h2 : ((p : ℚ) + 1) * sigmaK 2 (p ^ r) = ((p : ℚ) ^ (r + 1) + 1) * sigmaK 1 (p ^ r) := by
    exact_mod_cast sig_rel p r hp
  push_cast
  linear_combination (sigmaK 1 (p ^ r) : ℚ) * h1 - (sigmaK 3 (p ^ r) : ℚ) * h2

private def mpp (p r : ℕ) : ℤ :=
  (fpp p r - fpp p (r - 1)) / (p : ℤ) ^ r

private lemma mpp_mul {p r : ℕ} (hp : p.Prime) (hr : 1 ≤ r) :
    (p : ℤ) ^ r * mpp p r = fpp p r - fpp p (r - 1) := by
  apply Int.mul_ediv_cancel'
  have hcop : IsCoprime ((p : ℤ) ^ r) ((p : ℤ) + 1) := by
    exact_mod_cast ((Nat.coprime_self_add_right.mpr (Nat.coprime_one_right p)).pow_left r).isCoprime
  set s := (sigmaK 3 (p ^ (r - 1)) : ℤ)
  set q : ℤ := (p : ℤ) ^ (r + 1) + 1
  refine hcop.dvd_of_dvd_mul_left ⟨((p : ℤ) - 1) * s + q * (p : ℤ) ^ (2 * r), ?_⟩
  have h1 := fpp_mul p r hp
  have h2 := fpp_mul p (r - 1) hp
  rw [show r - 1 + 1 = r by omega] at h2
  have h3 : (sigmaK 3 (p ^ r) : ℤ) = s + (p : ℤ) ^ (3 * r) := by
    rw [sig_pp 3 p r hp, show s = ∑ i ∈ range r, ((p : ℤ) ^ 3) ^ i by
      simpa [show r - 1 + 1 = r by omega] using sig_pp 3 p (r - 1) hp, sum_range_succ, ← pow_mul]
  have hp3 : (p : ℤ) ^ (3 * r) = (p : ℤ) ^ r * (p : ℤ) ^ (2 * r) := by
    rw [← pow_add]; congr 1; omega
  linear_combination h1 - h2 + q * h3 + s * pow_succ (p : ℤ) r + q * hp3

private def M (n : ℕ) : ℤ :=
  if n = 0 then 0 else ∏ p ∈ n.primeFactors, mpp p (n.factorization p)

private lemma M_mul_coprime {a b : ℕ} (h : Nat.Coprime a b) : M (a * b) = M a * M b := by
  by_cases ha : a = 0
  · subst ha; simp [M]
  by_cases hb : b = 0
  · subst hb; simp [M]
  have hdisj := h.disjoint_primeFactors
  simp only [M, Nat.mul_ne_zero ha hb, ha, hb, ↓reduceIte, Nat.primeFactors_mul ha hb,
    prod_union hdisj]
  congr 1 <;> refine prod_congr rfl fun p hp => ?_
  · have hb0 : b.factorization p = 0 :=
      Finsupp.notMem_support_iff.mp (by simpa [Nat.support_factorization] using disjoint_left.mp hdisj hp)
    rw [Nat.factorization_mul ha hb, Finsupp.add_apply, hb0, add_zero]
  · have ha0 : a.factorization p = 0 :=
      Finsupp.notMem_support_iff.mp (by simpa [Nat.support_factorization] using disjoint_right.mp hdisj hp)
    rw [Nat.factorization_mul ha hb, Finsupp.add_apply, ha0, zero_add]

private lemma L_eq_sum_M (n : ℕ) (hn : 1 ≤ n) :
    L320416 n = ∑ d ∈ n.divisors, (d : ℚ) * M d := by
  let G : ArithmeticFunction ℚ := ⟨fun k => (k : ℚ) * M k, by simp⟩
  let Z : ArithmeticFunction ℚ := (zeta : ArithmeticFunction ℕ)
  have hGZ : (G * Z).IsMultiplicative :=
    IsMultiplicative.mul ⟨by simp [G, M], fun {a b} h => by
      change ((a * b : ℕ) : ℚ) * M (a * b) = ((a : ℚ) * M a) * ((b : ℚ) * M b)
      rw [M_mul_coprime h]; push_cast; ring⟩ isMultiplicative_zeta.natCast
  have hsum : ∀ k, (G * Z) k = ∑ d ∈ k.divisors, (d : ℚ) * M d := by
    intro k
    rw [mul_apply, Nat.sum_divisorsAntidiagonal (fun x y => G x * Z y)]
    refine sum_congr rfl fun d hd => ?_
    have ⟨hdk, hk0⟩ := Nat.mem_divisors.mp hd
    have hq : k / d ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) hdk)
      (Nat.pos_of_dvd_of_pos hdk (Nat.pos_of_ne_zero hk0))).ne'
    simp [G, Z, natCoe_apply, zeta_apply, hq]
  have hL : ∀ {a b}, Nat.Coprime a b → L320416 (a * b) = L320416 a * L320416 b := by
    intro a b h
    by_cases ha : a = 0
    · subst ha; simp [L320416]
    by_cases hb : b = 0
    · subst hb; simp [L320416]
    have hsig : ∀ k, sigmaK k (a * b) = sigmaK k a * sigmaK k b := fun k => by
      simpa [sigmaK, sigma_apply] using (isMultiplicative_sigma (k := k)).map_mul_of_coprime h
    simp only [L320416, Nat.mul_ne_zero ha hb, ha, hb, ↓reduceIte, hsig 1, hsig 2, hsig 3]
    push_cast; ring
  rw [← hsum n]
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => simp [L320416, sigmaK, hsum, M]
  | coprime a b ha hb hcop iha ihb =>
      rw [hL hcop, hGZ.map_mul_of_coprime hcop, iha (by omega), ihb (by omega)]
  | prime_pow p r hp hr =>
      rw [hsum, Nat.divisors_prime_pow hp, sum_map, ← fpp_eq_L p r hp, sum_range_succ']
      simp only [Function.Embedding.coeFn_mk, pow_zero, Nat.cast_one, one_mul]
      have hterm : ∀ i ∈ range r, ((p ^ (i + 1) : ℕ) : ℚ) * M (p ^ (i + 1)) =
          fpp p (i + 1) - fpp p i := by
        intro i _
        rw [show M (p ^ (i + 1)) = mpp p (i + 1) by
          simp [M, hp.ne_zero, Nat.primeFactors_pow p (Nat.succ_ne_zero i), hp.primeFactors,
            hp.factorization_pow]]
        exact_mod_cast mpp_mul hp (Nat.succ_pos i)
      rw [show M 1 = 1 by simp [M], Int.cast_one, sum_congr rfl hterm,
        sum_range_sub (fun i => (fpp p i : ℚ)) r,
        show fpp p 0 = 1 by simp [fpp, sigmaK, Int.ediv_self (by positivity : (p : ℤ) + 1 ≠ 0)]]
      push_cast; ring

private noncomputable def G (d : ℕ) : ℤ⟦X⟧ :=
  PowerSeries.mk fun n => if d ∣ n then 1 else 0

private lemma coeff_X_pow_mul_G {d m : ℕ} (hd : 1 ≤ d) :
    coeff m (X ^ d * G d) = if m ≠ 0 ∧ d ∣ m then 1 else 0 := by
  rw [coeff_X_pow_mul']
  by_cases hle : d ≤ m
  · have hm0 : m ≠ 0 := by omega
    have hiff : d ∣ m - d ↔ d ∣ m := by
      conv_rhs => rw [← Nat.sub_add_cancel hle]
      exact (Nat.dvd_add_left (dvd_refl d)).symm
    simp [hle, hm0, G, hiff]
  · by_cases hm0 : m = 0
    · subst hm0; simp [hle]
    · simp [hle, hm0]; exact fun hdvd => hle (Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hdvd)

private lemma one_sub_mul_G {d : ℕ} (hd : 1 ≤ d) : (1 - X ^ d) * G d = 1 := by
  ext n
  rw [sub_mul, one_mul, map_sub, coeff_X_pow_mul_G hd, coeff_one, G, coeff_mk]
  by_cases hn : n = 0 <;> simp [hn]

private noncomputable def u (d : ℕ) : ℤ⟦X⟧ˣ :=
  if h : 1 ≤ d then Units.mkOfMulEqOne (1 - X ^ d) (G d) (one_sub_mul_G h) else 1

private lemma unit_zpow_deriv (v : ℤ⟦X⟧ˣ) (k : ℤ) :
    (v : ℤ⟦X⟧) * derivative ℤ (↑(v ^ k) : ℤ⟦X⟧) = (k : ℤ⟦X⟧) * ↑(v ^ k) * derivative ℤ v := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
      rw [zpow_add_one, Units.val_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      push_cast at ih ⊢; linear_combination (v : ℤ⟦X⟧) * ih
  | pred k ih =>
      have h : (↑(v ^ (-(k : ℤ))) : ℤ⟦X⟧) = ↑(v ^ (-(k : ℤ) - 1)) * v := by
        rw [← Units.val_mul, ← zpow_add_one, sub_add_cancel]
      have hd := congr_arg (fun f => (v : ℤ⟦X⟧) * derivative ℤ f) h
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, ih, h] at hd
      apply v.isUnit.mul_left_cancel
      push_cast at hd ⊢; linear_combination -hd

private lemma factor_ode {d : ℕ} (hd : 1 ≤ d) (m : ℤ) :
    X * derivative ℤ (↑(u d ^ (-m)) : ℤ⟦X⟧) =
      (↑(u d ^ (-m)) : ℤ⟦X⟧) * (C ((d : ℤ) * m) * (X ^ d * G d)) := by
  set F : ℤ⟦X⟧ := ↑(u d ^ (-m))
  have hu : (u d : ℤ⟦X⟧) = 1 - X ^ d := by simp [u, hd]
  have h1 := congr_arg (X * ·) (unit_zpow_deriv (u d) (-m))
  have hdx : X * derivative ℤ (1 - X ^ d : ℤ⟦X⟧) = -C (d : ℤ) * X ^ d := by
    rw [map_sub, Derivation.map_one_eq_zero, zero_sub, mul_neg, Derivation.leibniz_pow,
      derivative_X, smul_eq_mul, mul_one, nsmul_eq_mul, ← map_natCast C d]
    have hpow : (X : ℤ⟦X⟧) * X ^ (d - 1) = X ^ d := by rw [← pow_succ']; congr 1; omega
    linear_combination -C (d : ℤ) * hpow
  rw [hu, show ((-m : ℤ) : ℤ⟦X⟧) = -C m by simp] at h1
  have h2 : (1 - X ^ d) * (X * derivative ℤ F) = F * (C ((d : ℤ) * m) * X ^ d) := by
    rw [map_mul]; linear_combination h1 + (-C m) * F * hdx
  linear_combination G d * h2 + (X * derivative ℤ F) * (one_sub_mul_G hd).symm

private lemma prod_ode (s : Finset ℕ) (f g : ℕ → ℤ⟦X⟧)
    (h : ∀ i ∈ s, X * derivative ℤ (f i) = f i * g i) :
    X * derivative ℤ (∏ i ∈ s, f i) = (∏ i ∈ s, f i) * ∑ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
      rw [prod_insert has, sum_insert has, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      linear_combination (∏ i ∈ s, f i) * h a (mem_insert_self a s) +
        f a * ih fun i hi => h i (mem_insert_of_mem hi)

theorem main_proof : ∀ N : ℕ, ∃ z : ℤ, a320416 N = (z : ℚ) := by
  intro N
  set P : ℤ⟦X⟧ := ∏ d ∈ Icc 1 N, (↑(u d ^ (-M d)) : ℤ⟦X⟧)
  set Q : ℤ⟦X⟧ := ∑ d ∈ Icc 1 N, C ((d : ℤ) * M d) * (X ^ d * G d)
  have hode : X * derivative ℤ P = P * Q :=
    prod_ode _ _ _ fun d hd => factor_ode (mem_Icc.mp hd).1 (M d)
  have hP0 : coeff 0 P = 1 := by
    rw [coeff_zero_eq_constantCoeff, map_prod]
    let φ := (constantCoeff (R := ℤ)).toMonoidHom
    refine prod_eq_one fun d hd => ?_
    have hd1 := (mem_Icc.mp hd).1
    have h1 : Units.map φ (u d) = 1 := Units.ext (by simp [φ, u, hd1, zero_pow (by omega : d ≠ 0)])
    change ↑(Units.map φ (u d ^ (-M d))) = (1 : ℤ)
    rw [map_zpow, h1, one_zpow, Units.val_one]
  have hQ0 : coeff 0 Q = 0 := by
    rw [map_sum]
    exact sum_eq_zero fun d hd => by rw [coeff_C_mul, coeff_X_pow_mul_G (mem_Icc.mp hd).1]; simp
  have hQm : ∀ m, 1 ≤ m → m ≤ N → ((coeff m Q : ℤ) : ℚ) = L320416 m := by
    intro m hm1 hmN
    rw [L_eq_sum_M m hm1, map_sum,
      sum_congr rfl (g := fun d => if d ∣ m then (d : ℤ) * M d else 0) fun d hd => by
        rw [coeff_C_mul, coeff_X_pow_mul_G (mem_Icc.mp hd).1]; simp [show m ≠ 0 by omega],
      ← sum_filter, show (Icc 1 N).filter (· ∣ m) = m.divisors by
        ext d; simp only [mem_filter, mem_Icc, Nat.mem_divisors]
        exact ⟨fun ⟨_, hd⟩ => ⟨hd, by omega⟩, fun ⟨hd, _⟩ =>
          ⟨⟨Nat.pos_of_dvd_of_pos hd (by omega), le_trans (Nat.le_of_dvd (by omega) hd) hmN⟩, hd⟩⟩,
      Int.cast_sum]
    push_cast; rfl
  have hagree : ∀ n ≤ N, a320416 n = ((coeff n P : ℤ) : ℚ) := by
    intro n hn
    induction n using Nat.strong_induction_on with
    | h n ih =>
      cases n with
      | zero => rw [a320416, hP0]; rfl
      | succ n =>
          have hc := congr_arg (fun f : ℤ⟦X⟧ => ((coeff (n + 1) f : ℤ) : ℚ)) hode
          rw [mul_comm P Q, coeff_succ_X_mul, coeff_derivative, coeff_mul,
            Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hc
          simp only [Int.cast_mul, Int.cast_sum] at hc
          rw [sum_range_succ', hQ0, Int.cast_zero, zero_mul, add_zero] at hc
          rw [a320416, Fin.sum_univ_eq_sum_range (fun j => L320416 (j + 1) * a320416 (n - j)) (n + 1),
            div_eq_iff (by positivity : ((n + 1 : ℕ) : ℚ) ≠ 0)]
          push_cast at hc ⊢
          rw [hc]
          refine sum_congr rfl fun j hj => ?_
          have hlt := mem_range.mp hj
          rw [hQm (j + 1) (by omega) (by omega), ih (n - j) (by omega) (by omega)]
  exact ⟨coeff N P, hagree N le_rfl⟩

end OMA.S_oeis_a320416

theorem OMA.solution : type_of% @OMA.S_oeis_a320416.main :=
  OMA.S_oeis_a320416.main_proof
