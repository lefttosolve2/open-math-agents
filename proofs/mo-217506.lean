import OMAStatements.S_mo_217506


namespace OMA_Lambert217506

open OMA.S_mo_217506

private abbrev root := sqrtLargestSquare

private lemma root_sq_dvd {n : ℕ} (hn : 0 < n) : root n ^ 2 ∣ n := by
  unfold root sqrtLargestSquare
  exact Nat.findGreatest_spec (P := fun d : ℕ => d^2 ∣ n) (m := 1) hn (by simp)

private lemma le_root_of_sq_dvd {n k : ℕ} (hn : 0 < n) (hk : k^2 ∣ n) : k ≤ root n := by
  unfold root sqrtLargestSquare
  apply Nat.le_findGreatest (P := fun d : ℕ => d^2 ∣ n) _ hk
  exact Nat.le_of_dvd hn ((dvd_pow_self k (by decide : 2 ≠ 0)).trans hk)

private lemma root_square (k : ℕ) (hk : 0 < k) : root (k^2) = k := by
  have hp : 0 < k^2 := pow_pos hk _
  apply le_antisymm _ (le_root_of_sq_dvd hp (dvd_refl _))
  have h := Nat.le_of_dvd hp (root_sq_dvd hp)
  exact (pow_le_pow_iff_left₀ (Nat.zero_le _) (Nat.zero_le _) (by decide : 2 ≠ 0)).mp h

private lemma sq_dvd_split {m n k : ℕ} (hmn : m.Coprime n) (hk : k^2 ∣ m*n) :
    ∃ a b : ℕ, k = a*b ∧ a^2 ∣ m ∧ b^2 ∣ n := by
  obtain ⟨a, b, ha, hb, hab⟩ := Nat.dvd_mul.mp
    ((dvd_pow_self k (by decide : 2 ≠ 0)).trans hk)
  have hkap : a^2 ∣ m*n := by
    rw [← hab, mul_pow] at hk
    exact (dvd_mul_right _ _).trans hk
  have hkbp : b^2 ∣ m*n := by
    rw [← hab, mul_pow] at hk
    exact (dvd_mul_left _ _).trans hk
  have han : a.Coprime n := hmn.coprime_dvd_left ha
  have hbm : b.Coprime m := hmn.symm.coprime_dvd_left hb
  exact ⟨a, b, hab.symm, (han.pow_left 2).dvd_of_dvd_mul_right hkap,
    (hbm.pow_left 2).dvd_of_dvd_mul_left hkbp⟩

private lemma root_mul {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hc : m.Coprime n) :
    root (m*n) = root m * root n := by
  have hmn := Nat.mul_pos hm hn
  apply le_antisymm
  · obtain ⟨a,b,hab,ha,hb⟩ := sq_dvd_split hc (root_sq_dvd hmn)
    rw [hab]
    exact Nat.mul_le_mul (le_root_of_sq_dvd hm ha) (le_root_of_sq_dvd hn hb)
  · apply le_root_of_sq_dvd hmn
    rw [mul_pow]
    exact Nat.mul_dvd_mul (root_sq_dvd hm) (root_sq_dvd hn)

private lemma sq_coprime {m n : ℕ} (hc : m.Coprime n) :
    IsSquare (m*n) ↔ IsSquare m ∧ IsSquare n := by
  constructor
  · rintro ⟨k, hk⟩
    have hsq : k^2 = m*n := by simpa [pow_two] using hk.symm
    have hkd : k^2 ∣ m*n := by rw [hsq]
    obtain ⟨a, b, hab, ha, hb⟩ := sq_dvd_split hc hkd
    have he : a^2*b^2 = m*n := by simpa [hab, mul_pow] using hsq
    have h₁ : m ∣ a^2 := ((hc.coprime_dvd_right hb)).dvd_of_dvd_mul_right
      (by rw [he]; exact dvd_mul_right _ _)
    have h₂ : n ∣ b^2 := ((hc.symm.coprime_dvd_right ha)).dvd_of_dvd_mul_left
      (by rw [he]; exact dvd_mul_left _ _)
    exact ⟨⟨a, by simpa [pow_two] using Nat.dvd_antisymm h₁ ha⟩,
      ⟨b, by simpa [pow_two] using Nat.dvd_antisymm h₂ hb⟩⟩
  · rintro ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩
    exact ⟨a*b, by ring⟩

private lemma root_prime_pow {p : ℕ} (hp : p.Prime) (j : ℕ) : root (p^j) = p^(j/2) := by
  have hn := pow_pos hp.pos j
  apply le_antisymm
  · have h := root_sq_dvd hn
    obtain ⟨k, hk, hpow⟩ :=
      (Nat.dvd_prime_pow hp).mp ((dvd_pow_self (root (p^j)) (by decide : 2 ≠ 0)).trans h)
    rw [hpow, ← pow_mul] at h
    have hexp : k*2 ≤ j := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp h
    rw [hpow]
    exact Nat.pow_le_pow_right hp.pos (by omega)
  · apply le_root_of_sq_dvd hn
    rw [← pow_mul]
    exact pow_dvd_pow _ (by omega)

private lemma prime_pow_square {p : ℕ} (hp : p.Prime) (j : ℕ) :
    IsSquare (p^j) ↔ Even j := by
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨k, _, rfl⟩ := (Nat.dvd_prime_pow hp).mp (ha ▸ dvd_mul_right _ _)
    have h : p^j = p^(k+k) := by simpa [pow_add] using ha
    exact ⟨k, (Nat.pow_right_injective hp.one_lt) h⟩
  · rintro ⟨k, rfl⟩
    exact ⟨p^k, pow_add _ _ _⟩

open ArithmeticFunction
open scoped ArithmeticFunction.zeta

private abbrev AF := ArithmeticFunction ℤ

private def asAF (f : ℕ → ℤ) : AF := ⟨fun n => if n=0 then 0 else f n, by simp⟩

private lemma asAF_apply (f : ℕ → ℤ) {n : ℕ} (hn : n ≠ 0) :
    asAF f n = f n := by simp [asAF, hn]

private def weight (j : ℕ) : AF :=
  ⟨fun n => liouville n * (root n : ℤ)^j, by simp⟩

private def onlySquare (j : ℕ) : AF :=
  asAF fun n => if IsSquare n then (root n : ℤ)^j else 0

private lemma weight_apply (j n : ℕ) : weight j n = liouville n * (root n : ℤ)^j := rfl

private lemma onlySquare_apply (j : ℕ) {n : ℕ} (hn : n ≠ 0) :
    onlySquare j n = if IsSquare n then (root n : ℤ)^j else 0 :=
  asAF_apply _ hn

private lemma weight_multiplicative (j : ℕ) : (weight j).IsMultiplicative := by
  apply IsMultiplicative.iff_ne_zero.mpr
  refine ⟨?_, ?_⟩
  · simp [weight_apply, liouville_apply_one, show root 1 = 1 by decide]
  · intro m n hm hn hc
    simp only [weight_apply, liouville_apply_mul, root_mul (Nat.pos_of_ne_zero hm)
      (Nat.pos_of_ne_zero hn) hc, Nat.cast_mul, mul_pow]
    ring

private lemma onlySquare_multiplicative (j : ℕ) : (onlySquare j).IsMultiplicative := by
  apply IsMultiplicative.iff_ne_zero.mpr
  refine ⟨?_, ?_⟩
  · simp [onlySquare_apply, show root 1 = 1 by decide]
  · intro m n hm hn hc
    rw [onlySquare_apply j (mul_ne_zero hm hn), onlySquare_apply j hm, onlySquare_apply j hn]
    simp only [sq_coprime hc, root_mul (Nat.pos_of_ne_zero hm) (Nat.pos_of_ne_zero hn) hc]
    push_cast
    by_cases hm' : IsSquare m <;> by_cases hn' : IsSquare n <;> simp [hm', hn', mul_pow]

private lemma alternating_pair_sum (p : ℤ) (j m : ℕ) :
    (∑ k ∈ Finset.range (m+1), (-1 : ℤ)^k * (p^(k/2))^j) =
      if Even m then (p^(m/2))^j else 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    by_cases h : Even m
    · have h' : ¬ Even (m+1) := by simpa [Nat.even_add_one] using h
      have hd : (m+1)/2 = m/2 := by
        rw [Nat.even_iff] at h
        omega
      rw [if_pos h, if_neg h', hd, neg_one_pow_eq_ite, if_neg h']
      ring
    · have h' : Even (m+1) := by simpa [Nat.even_add_one] using h
      simp [h, h', h'.neg_one_pow]

private lemma weight_convolution (j : ℕ) : weight j * (ζ : AF) = onlySquare j := by
  apply (IsMultiplicative.eq_iff_eq_on_prime_powers _ ((weight_multiplicative j).mul
    isMultiplicative_zeta.natCast) _ (onlySquare_multiplicative j)).mpr
  intro p m hp
  rw [coe_mul_zeta_apply, Nat.sum_divisors_prime_pow hp, onlySquare_apply j (pow_ne_zero _ hp.ne_zero)]
  simp only [prime_pow_square hp, root_prime_pow hp, Nat.cast_pow]
  rw [← alternating_pair_sum (p : ℤ) j m]
  apply Finset.sum_congr rfl
  intro k _
  rw [weight_apply, liouville_apply (pow_ne_zero _ hp.ne_zero), root_prime_pow hp,
    cardFactors_apply_prime_pow hp, Nat.cast_pow]

open Polynomial

private lemma root_eq_sqrt {n : ℕ} (hn : 0 < n) (hs : IsSquare n) : root n = n.sqrt := by
  obtain ⟨k, rfl⟩ := hs
  have hk : 0 < k := Nat.pos_of_ne_zero (fun h => by simp [h] at hn)
  simpa [pow_two] using (root_square k hk).trans (Nat.sqrt_eq' k).symm

private def idA : AF := ⟨fun n => n, by simp⟩

private def phiA : AF := ⟨fun n => n.totient, by simp⟩

private lemma phi_zeta : phiA * (ζ : AF) = idA := by
  ext n
  rw [coe_mul_zeta_apply]
  change ∑ d ∈ n.divisors, (d.totient : ℤ) = (n : ℤ)
  exact_mod_cast Nat.sum_totient n

private def kernel : AF := idA - (ζ : AF)

private lemma kernel_apply {n : ℕ} (hn : n ≠ 0) : kernel n = (n : ℤ)-1 := by
  change (n : ℤ) - (ζ : AF) n = (n : ℤ) - 1
  rw [natCoe_apply, zeta_apply_ne hn, Nat.cast_one]

private lemma conv_divisor (f g : AF) (n : ℕ) :
    (f*g) n = ∑ d ∈ n.divisors, f d * g (n/d) := by
  rw [mul_apply, Nat.sum_divisorsAntidiagonal (fun x y => f x * g y)]

private lemma conv_divisor_right (f g : AF) (n : ℕ) :
    (f*g) n = ∑ d ∈ n.divisors, f (n/d) * g d := by
  rw [mul_apply, Nat.sum_divisorsAntidiagonal' (fun x y => f x * g y)]

private lemma eval_identity (P : ℕ → ℤ[X])
    (hP : ∀ n, 0 < n →
      ∑ d ∈ n.divisors, X^(n/d-1)*P d = if IsSquare n then X^n.sqrt else 0) :
    asAF (fun n => (P n).eval 1) = liouville := by
  have h : asAF (fun n => (P n).eval 1) * (ζ : AF) = onlySquare 0 := by
    ext n
    by_cases hn : n = 0
    · simp [hn]
    rw [coe_mul_zeta_apply, onlySquare_apply 0 hn]
    have he := congrArg (eval (1 : ℤ)) (hP n (Nat.pos_of_ne_zero hn))
    calc
      _ = ∑ d ∈ n.divisors, (P d).eval 1 := by
        apply Finset.sum_congr rfl
        intro d hd
        exact asAF_apply _ (Nat.pos_of_mem_divisors hd).ne'
      _ = _ := by
        split_ifs at he ⊢ <;> simpa [eval_finsetSum] using he
  have hzero : weight 0 = liouville := by
    ext n
    simp [weight_apply]
  rw [← weight_convolution 0, hzero] at h
  have hs := congrArg (fun f : AF => f * moebius) h
  simpa only [mul_assoc, coe_zeta_mul_moebius, mul_one] using hs

private lemma derivative_identity (P : ℕ → ℤ[X])
    (hP : ∀ n, 0 < n →
      ∑ d ∈ n.divisors, X^(n/d-1)*P d = if IsSquare n then X^n.sqrt else 0) :
    asAF (fun n => (P n).derivative.eval 1) * (ζ : AF) + kernel * liouville = onlySquare 1 := by
  have hv := eval_identity P hP
  ext n
  by_cases hn : n = 0
  · simp [hn]
  have hpos : 0 < n := Nat.pos_of_ne_zero hn
  rw [ArithmeticFunction.add_apply, coe_mul_zeta_apply, conv_divisor_right, onlySquare_apply 1 hn]
  have he := congrArg (fun p : ℤ[X] => p.derivative.eval 1) (hP n hpos)
  have hsum :
      (∑ d ∈ n.divisors, ((↑(n/d-1 : ℕ) : ℤ) * (P d).eval 1 + (P d).derivative.eval 1)) =
        if IsSquare n then (n.sqrt : ℤ) else 0 := by
    simp only [derivative_sum, eval_finsetSum, derivative_mul, derivative_X_pow,
      eval_add, eval_mul, eval_pow, eval_X, eval_C, one_pow, mul_one, one_mul] at he
    split_ifs at he ⊢ <;> simpa [derivative_X_pow] using he
  have hsum2 :
      (∑ d ∈ n.divisors, (asAF (fun n => (P n).derivative.eval 1) d +
        kernel (n/d) * liouville d)) =
      (∑ d ∈ n.divisors, ((↑(n/d-1 : ℕ) : ℤ) * (P d).eval 1 + (P d).derivative.eval 1)) := by
    apply Finset.sum_congr rfl
    intro d hd
    have hd0 := Nat.pos_of_mem_divisors hd
    have hnd : 0 < n/d := Nat.div_pos (Nat.le_of_dvd hpos (Nat.dvd_of_mem_divisors hd)) hd0
    have hP0 : (P d).eval 1 = liouville d := by
      rw [← asAF_apply (fun n => (P n).eval 1) hd0.ne', hv]
    rw [asAF_apply _ hd0.ne', kernel_apply hnd.ne', Nat.cast_sub hnd, Nat.cast_one, hP0]
    exact add_comm _ _
  rw [← Finset.sum_add_distrib, hsum2, hsum]
  split_ifs with hs
  · simp [root_eq_sqrt hpos hs]
  · rfl

private lemma phi_tail (n : ℕ) (hn : 0 < n) :
    ((phiA - 1) * liouville) n =
      ∑ d ∈ n.divisors with 1<d, liouville (n/d) * (d.totient : ℤ) := by
  rw [sub_mul, one_mul]
  change (phiA * liouville) n - liouville n = _
  rw [conv_divisor phiA liouville]
  have hfilter : n.divisors.erase 1 = n.divisors.filter (fun d => 1<d) := by
    ext d
    simp only [Finset.mem_erase, Finset.mem_filter]
    by_cases hd : d ∈ n.divisors
    · simp [hd, show 1 < d ↔ d ≠ 1 by have := Nat.pos_of_mem_divisors hd; omega]
    · simp [hd]
  have hsplit := Finset.sum_erase_add n.divisors
    (fun d => phiA d * liouville (n/d)) (Nat.one_mem_divisors.mpr hn.ne')
  rw [hfilter] at hsplit
  simp [phiA] at hsplit
  change (∑ d ∈ n.divisors, (d.totient : ℤ) * liouville (n/d)) - liouville n = _
  rw [← hsplit]
  simp [mul_comm]

private lemma formula (P : ℕ → ℤ[X])
    (hP : ∀ n, 0 < n →
      ∑ d ∈ n.divisors, X^(n/d-1)*P d = if IsSquare n then X^n.sqrt else 0) :
    ∀ n, 0 < n →
      (P n).derivative.eval 1 = liouville n * (root n : ℤ) -
        ∑ d ∈ n.divisors with 1<d, liouville (n/d) * (d.totient : ℤ) := by
  have h := derivative_identity P hP
  rw [← weight_convolution 1] at h
  have hk : kernel * liouville = ((phiA - 1)*liouville) * (ζ : AF) := by
    unfold kernel
    rw [← phi_zeta]
    ring
  rw [hk, ← add_mul] at h
  have hh := congrArg (fun f : AF => f*moebius) h
  simp only [mul_assoc, coe_zeta_mul_moebius, mul_one] at hh
  have he : asAF (fun n => (P n).derivative.eval 1) =
      weight 1 - (phiA - 1)*liouville := eq_sub_of_add_eq hh
  intro n hn
  have h' := congrArg (fun f : AF => f n) he
  change asAF (fun n => (P n).derivative.eval 1) n =
    weight 1 n - ((phiA - 1)*liouville) n at h'
  simpa only [asAF_apply _ hn.ne', weight_apply, pow_one, phi_tail n hn] using h'

end OMA_Lambert217506

theorem OMA.solution : type_of% @OMA.S_mo_217506.main :=
  OMA_Lambert217506.formula
