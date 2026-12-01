import OMAReductions.R_oeis_a120121_R1

namespace A120121Bound

private theorem digit_limits (xs : List ℕ) (hs : ∀ x ∈ xs, x ≤ 9) :
    xs.prod ≤ 9 ^ xs.length ∧ xs.sum ≤ 9 * xs.length := by
  induction xs with
  | nil => simp
  | cons a as ih =>
      obtain ⟨hp, hsum⟩ := ih (fun x hx => hs x (List.mem_cons_of_mem _ hx))
      have ha := hs a List.mem_cons_self
      simp only [List.prod_cons, List.length_cons, List.sum_cons, pow_succ]
      exact ⟨(Nat.mul_le_mul ha hp).trans_eq (Nat.mul_comm _ _), by omega⟩

private theorem growth (k : ℕ) (hk : 85 ≤ k) : 10 * (9 ^ k * (9 * k)) < 10 ^ k := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction t with
  | zero => norm_num
  | succ t ih =>
    simp only [Nat.add_succ, pow_succ]
    simp only [Nat.succ_eq_add_one]
    have hs : 9 * (85 + t + 1) * 9 ≤ 9 * (85 + t) * 10 := by omega
    calc
      _ = (10 * 9 ^ (85 + t)) * (9 * (85 + t + 1) * 9) := by ring
      _ ≤ (10 * 9 ^ (85 + t)) * (9 * (85 + t) * 10) := Nat.mul_le_mul_left _ hs
      _ = (10 * (9 ^ (85 + t) * (9 * (85 + t)))) * 10 := by ring
      _ < _ := Nat.mul_lt_mul_of_pos_right ih (by decide)

theorem length_le_84 {m : ℕ} (hm : 0 < m)
    (hf : OMA.S_oeis_a120121.IsDigitTotientFixedPoint m) :
    (Nat.digits 10 m).length ≤ 84 := by
  let d := Nat.digits 10 m
  have h1 : 10 ^ d.length ≤ 10 * m :=
    Nat.base_pow_length_digits_le _ _ (by decide) hm.ne'
  obtain ⟨hp, hs⟩ := digit_limits d
    (fun x hx => Nat.le_of_lt_succ (Nat.digits_lt_base (by decide) hx))
  have h2 : m ≤ d.prod * d.sum := by
    calc
      m = Nat.totient (d.prod * d.sum) := hf
      _ ≤ _ := Nat.totient_le _
  have h3 : m ≤ 9 ^ d.length * (9 * d.length) := h2.trans (Nat.mul_le_mul hp hs)
  by_contra! h
  have hb := growth d.length (by change 85 ≤ (Nat.digits 10 m).length; omega)
  exact (not_lt_of_ge (h1.trans (Nat.mul_le_mul_left 10 h3))) hb

end A120121Bound


namespace A120121Bound

private theorem ofDigits_reverse_cons (a : ℕ) (xs : List ℕ) :
    Nat.ofDigits 10 (a :: xs).reverse = Nat.ofDigits 10 xs.reverse + 10 ^ xs.length * a := by
  rw [List.reverse_cons, Nat.ofDigits_append, Nat.ofDigits_singleton, List.length_reverse]

theorem ascending_is_minimal {xs ys : List ℕ}
    (hs : xs.Pairwise (· ≤ ·)) (hp : xs.Perm ys)
    (hd : ∀ d ∈ xs, d < 10) :
    Nat.ofDigits 10 xs.reverse ≤ Nat.ofDigits 10 ys.reverse := by
  induction xs generalizing ys with
  | nil => simp at hp; simp [hp]
  | cons x xs ih =>
    cases ys with
    | nil => simpa using hp.length_eq
    | cons y ys =>
      have hxy : x ≤ y := by
        have hy : y ∈ x :: xs := hp.mem_iff.mpr List.mem_cons_self
        rcases List.mem_cons.mp hy with rfl | hy
        · exact le_refl _
        · exact (List.pairwise_cons.mp hs).1 _ hy
      by_cases he : x = y
      · subst y
        have ht := hp.cons_inv
        rw [ofDigits_reverse_cons, ofDigits_reverse_cons, ht.length_eq]
        exact Nat.add_le_add_right
          (ih (List.pairwise_cons.mp hs).2 ht (fun d h => hd d (List.mem_cons_of_mem _ h))) _
      · have hx := Nat.ofDigits_lt_base_pow_length (b := 10) (by decide)
          (l := xs.reverse) (by
            intro d hm
            exact hd d (List.mem_cons_of_mem _ (List.mem_reverse.mp hm)))
        rw [List.length_reverse] at hx
        have hlen : xs.length = ys.length := by simpa using hp.length_eq
        have hmul := Nat.mul_le_mul_left (10 ^ xs.length) (show x + 1 ≤ y by omega)
        rw [Nat.mul_add, mul_one] at hmul
        rw [ofDigits_reverse_cons, ofDigits_reverse_cons, ← hlen]
        omega

end A120121Bound


namespace A120121Bound

private def digitPrimes : Finset ℕ := {2, 3, 5, 7}

private def factors (product total : ℕ) : Finset ℕ :=
  (digitPrimes.filter fun p => product % p = 0) ∪ total.primeFactors

private def totientFast (product total : ℕ) : ℕ :=
  (product * total / ∏ p ∈ factors product total, p) *
    ∏ p ∈ factors product total, (p - 1)

private theorem totientFast_spec (product total : ℕ)
    (hf : product.primeFactors ⊆ digitPrimes) : totientFast product total = (product * total).totient := by
  by_cases hp : product = 0
  · simp [hp, totientFast]
  by_cases ht : total = 0
  · simp [ht, totientFast]
  have eq : digitPrimes.filter (fun p => product % p = 0) = product.primeFactors := by
    ext p
    rw [Finset.mem_filter, Nat.mem_primeFactors_of_ne_zero hp, Nat.dvd_iff_mod_eq_zero]
    refine ⟨fun ⟨h, hmod⟩ => ⟨?_, hmod⟩, fun ⟨hprime, hmod⟩ => ⟨hf ?_, hmod⟩⟩
    · have known : ∀ q ∈ digitPrimes, Nat.Prime q := by decide
      exact known p h
    · exact Nat.mem_primeFactors.mpr ⟨hprime, Nat.dvd_of_mod_eq_zero hmod, hp⟩
  rw [totientFast, factors, eq, ← Nat.primeFactors_mul hp ht]
  exact (Nat.totient_eq_div_primeFactors_mul _).symm

private theorem totient_mul_le_left (a b : ℕ) : (a * b).totient ≤ a.totient * b := by
  induction b using induction_on_primes with
  | zero => simp
  | one => simp
  | prime_mul p b hp ih =>
    rw [show a * (p * b) = p * (a * b) by ring]
    by_cases h : p ∣ a * b
    · rw [Nat.totient_mul_of_prime_of_dvd hp h]
      calc
        _ ≤ p * (a.totient * b) := Nat.mul_le_mul_left _ ih
        _ = _ := by ring
    · rw [Nat.totient_mul_of_prime_of_not_dvd hp h]
      calc
        _ ≤ p * (a.totient * b) := Nat.mul_le_mul (Nat.sub_le ..) ih
        _ = _ := by ring

private def ones (n : ℕ) : ℕ := (10^n - 1) / 9

private theorem ones_succ (n : ℕ) : ones (n + 1) = ones n + 10^n := by
  unfold ones
  have hp : 0 < (10 : ℕ)^n := by positivity
  rw [pow_succ]
  rw [show (10 : ℕ)^n * 10 - 1 = (10^n - 1) + 10^n * 9 by omega,
    Nat.add_mul_div_right _ _ (by decide : 0 < 9)]

private theorem suffix_lower (first : ℕ) (xs : List ℕ)
    (h : ∀ d ∈ xs, first ≤ d) : first * ones xs.length ≤ Nat.ofDigits 10 xs.reverse := by
  induction xs with
  | nil => simp [ones]
  | cons d xs ih =>
    rw [List.length_cons, ones_succ, Nat.mul_add, ofDigits_reverse_cons]
    exact Nat.add_le_add (ih (fun e he => h e (List.mem_cons_of_mem _ he)))
      (by simpa only [Nat.mul_comm first] using Nat.mul_le_mul_left (10^xs.length) (h d List.mem_cons_self))

private def phiPrime (p product phi : ℕ) : ℕ :=
  (if product % p = 0 then p else p - 1) * phi

private theorem phiPrime_spec (p product : ℕ) (hp : p.Prime) :
    phiPrime p product product.totient = (p * product).totient := by
  unfold phiPrime
  split
  next h => rw [Nat.totient_mul_of_prime_of_dvd hp (Nat.dvd_of_mod_eq_zero h)]
  next h => rw [Nat.totient_mul_of_prime_of_not_dvd hp (mt Nat.mod_eq_zero_of_dvd h)]

private theorem phiPrimePow_spec (p product k : ℕ) (hp : p.Prime) :
    (p ^ (k + 1) * product).totient = p ^ k * phiPrime p product product.totient := by
  induction k with
  | zero => simpa using (phiPrime_spec p product hp).symm
  | succ k ih =>
    rw [pow_succ', mul_assoc, Nat.totient_mul_of_prime_of_dvd hp
      (dvd_mul_of_dvd_left (dvd_pow_self _ (by omega : k + 1 ≠ 0)) _), ih]
    ring

private def phiDigit (d product phi : ℕ) : ℕ :=
  match d with
  | 1 => phi
  | 2 => phiPrime 2 product phi
  | 3 => phiPrime 3 product phi
  | 4 => 2 * phiPrime 2 product phi
  | 5 => phiPrime 5 product phi
  | 6 => phiPrime 3 (2 * product) (phiPrime 2 product phi)
  | 7 => phiPrime 7 product phi
  | 8 => 4 * phiPrime 2 product phi
  | 9 => 3 * phiPrime 3 product phi
  | _ => 0

private theorem phiDigit_spec (d product : ℕ) (h1 : 1 ≤ d) (h9 : d ≤ 9) :
    phiDigit d product product.totient = (product * d).totient := by
  interval_cases d
  · simp [phiDigit]
  · rw [mul_comm]; exact phiPrime_spec 2 product (by decide)
  · rw [mul_comm]; exact phiPrime_spec 3 product (by decide)
  · rw [mul_comm]; exact (phiPrimePow_spec 2 product 1 (by decide)).symm
  · rw [mul_comm]; exact phiPrime_spec 5 product (by decide)
  · change phiPrime 3 (2 * product) (phiPrime 2 product product.totient) = _
    rw [phiPrime_spec 2 _ (by decide), phiPrime_spec 3 _ (by decide)]
    congr 1
    ring
  · rw [mul_comm]; exact phiPrime_spec 7 product (by decide)
  · rw [mul_comm]; exact (phiPrimePow_spec 2 product 2 (by decide)).symm
  · rw [mul_comm]; exact (phiPrimePow_spec 3 product 1 (by decide)).symm

private def upper (remaining phi total : ℕ) : ℕ :=
  (phi * 9^remaining) * (total + 9 * remaining)

private def check : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, product, _, total =>
    let m := totientFast product total
    let ds := Nat.digits 10 m
    decide (m ≤ 139968 ∨ m % 9 ≠ total % 9 ∨ ds.prod ≠ product ∨ ds.sum ≠ total)
  | r + 1, first, leading, product, phi, total =>
    if upper (r + 1) phi total < leading * 10^(r + 1) + first * ones (r + 1) then true
    else (List.range' first (10 - first)).all fun d =>
      check r d (10 * leading + d) (product * d) (phiDigit d product phi) (total + d)

end A120121Bound

namespace A120121Bound

private theorem check_sound (xs : List ℕ) (first leading product phi total m : ℕ)
    (hd : ∀ d ∈ xs, first ≤ d ∧ d ≤ 9)
    (hs : xs.Pairwise (· ≤ ·))
    (hknown : product.primeFactors ⊆ digitPrimes)
    (hphi : phi = product.totient)
    (hfirst : 1 ≤ first)
    (hmin : leading * 10^xs.length + Nat.ofDigits 10 xs.reverse ≤ m)
    (hm : m = Nat.totient ((product * xs.prod) * (total + xs.sum)))
    (hprod : (Nat.digits 10 m).prod = product * xs.prod)
    (hsum : (Nat.digits 10 m).sum = total + xs.sum)
    (hc : check xs.length first leading product phi total = true) :
    m ≤ 139968 := by
  induction xs generalizing first leading product phi total with
  | nil =>
    simp only [List.prod_nil, List.sum_nil, List.length_nil, mul_one, add_zero] at hm hprod hsum hc
    simp only [check, totientFast_spec product total hknown, ← hm, decide_eq_true_eq] at hc
    exact hc.resolve_right (by
      have hmod := Nat.modEq_nine_digits_sum m
      rw [Nat.ModEq, hsum] at hmod
      simp [hprod, hsum, hmod])
  | cons d xs ih =>
    rw [List.length_cons, check] at hc
    split at hc
    next hcut =>
      obtain ⟨hp, ha⟩ := digit_limits (d :: xs) (fun e he => (hd e he).2)
      have hu : m ≤ upper (d :: xs).length phi total := by
        rw [upper, hphi]
        calc
          m = (product * ((d :: xs).prod * (total + (d :: xs).sum))).totient := by
            simpa only [Nat.mul_assoc] using hm
          _ ≤ _ := (totient_mul_le_left _ _).trans
            (by simpa only [Nat.mul_assoc] using
              Nat.mul_le_mul_left product.totient (Nat.mul_le_mul hp (Nat.add_le_add_left ha total)))
      have hl : leading * 10 ^ (xs.length + 1) + first * ones (xs.length + 1) ≤ m :=
        (Nat.add_le_add_left (suffix_lower first (d :: xs) (fun e he => (hd e he).1)) _).trans hmin
      exact False.elim ((not_lt_of_ge (hl.trans hu)) hcut)
    next =>
      have hdm := hd d List.mem_cons_self
      have hmem : d ∈ List.range' first (10 - first) := by
        rw [List.mem_range'_1]
        omega
      have hc' := List.all_eq_true.mp hc d hmem
      have htail := List.pairwise_cons.mp hs
      apply ih d (10 * leading + d) (product * d) (phiDigit d product phi) (total + d)
        (fun e he => ⟨htail.1 e he, (hd e (List.mem_cons_of_mem _ he)).2⟩) htail.2
      · by_cases hh : product = 0
        · simp [hh]
        by_cases hz : d = 0
        · simp [hz]
        rw [Nat.primeFactors_mul hh hz, Finset.union_subset_iff]
        refine ⟨hknown, ?_⟩
        have hs : ∀ i : Fin 10, (i.val : ℕ).primeFactors ⊆ digitPrimes := by decide +kernel
        exact hs ⟨d, by omega⟩
      · rw [hphi]; exact phiDigit_spec d product (hfirst.trans hdm.1) hdm.2
      · exact hfirst.trans hdm.1
      · convert hmin using 1
        rw [List.length_cons, ofDigits_reverse_cons, pow_succ]
        ring
      · simpa only [List.prod_cons, List.sum_cons, Nat.mul_assoc, Nat.add_assoc] using hm
      · simpa only [List.prod_cons, Nat.mul_assoc] using hprod
      · simpa only [List.sum_cons, Nat.add_assoc] using hsum
      · exact hc'

end A120121Bound


namespace A120121Bound
open OMA.S_oeis_a120121 (IsDigitTotientFixedPoint)

private theorem search_complete (checked : ∀ l ≤ 84, check l 1 0 1 1 0 = true)
    (m : ℕ) (hm : 0 < m) (hf : IsDigitTotientFixedPoint m) : m ≤ 139968 := by
  let digits := Nat.digits 10 m
  let sorted := digits.mergeSort (fun a b => decide (a ≤ b))
  have hp : sorted.Perm digits := List.mergeSort_perm _ _
  have hs : sorted.Pairwise (· ≤ ·) := List.pairwise_mergeSort' _ _
  have hd0 : 0 ∉ digits := by
    intro hz
    have hprod := List.prod_eq_zero hz
    change m = Nat.totient (digits.prod * digits.sum) at hf
    simp [hprod, hm.ne'] at hf
  have hd : ∀ d ∈ sorted, 1 ≤ d ∧ d ≤ 9 := by
    intro d h
    have he := hp.mem_iff.mp h
    have h0 : d ≠ 0 := fun hz => hd0 (hz ▸ he)
    exact ⟨Nat.one_le_iff_ne_zero.mpr h0,
      Nat.le_of_lt_succ (Nat.digits_lt_base (by decide) he)⟩
  have hperm : sorted.Perm digits.reverse := hp.trans (List.reverse_perm _).symm
  have hlo : Nat.ofDigits 10 sorted.reverse ≤ m := by
    have h := ascending_is_minimal hs hperm (fun d hd' => Nat.lt_succ_of_le (hd d hd').2)
    simpa only [List.reverse_reverse, digits, Nat.ofDigits_digits] using h
  have hlen : sorted.length ≤ 84 := hp.length_eq ▸ length_le_84 hm hf
  apply check_sound sorted 1 0 1 1 0 m hd hs (by simp) (by simp) (by decide)
  · simpa using hlo
  · simpa [IsDigitTotientFixedPoint, hp.prod_eq, hp.sum_eq, digits] using hf
  · simp [hp.prod_eq, digits]
  · simp [hp.sum_eq, digits]
  · exact checked _ hlen

end A120121Bound

namespace A120121Bound

/- Independent kernel checks keep each closed search confined to one digit length. -/
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checked_0 : check 0 1 0 1 1 0 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checked_1 : check 1 1 0 1 1 0 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checked_2 : check 2 1 0 1 1 0 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checked_3 : check 3 1 0 1 1 0 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checked_4 : check 4 1 0 1 1 0 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checked_5 : check 5 1 0 1 1 0 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checked_6 : check 6 1 0 1 1 0 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checked_7 : check 7 1 0 1 1 0 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checked_8 : check 8 1 0 1 1 0 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checked_9 : check 9 1 0 1 1 0 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checked_10 : check 10 1 0 1 1 0 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checked_11 : check 11 1 0 1 1 0 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checked_12 : check 12 1 0 1 1 0 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checked_13 : check 13 1 0 1 1 0 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checked_14 : check 14 1 0 1 1 0 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checked_15 : check 15 1 0 1 1 0 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checked_16 : check 16 1 0 1 1 0 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checked_17 : check 17 1 0 1 1 0 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checked_18 : check 18 1 0 1 1 0 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checked_19 : check 19 1 0 1 1 0 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checked_20 : check 20 1 0 1 1 0 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checked_21 : check 21 1 0 1 1 0 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checked_22 : check 22 1 0 1 1 0 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checked_23 : check 23 1 0 1 1 0 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checked_24 : check 24 1 0 1 1 0 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checked_25 : check 25 1 0 1 1 0 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checked_26 : check 26 1 0 1 1 0 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checked_27 : check 27 1 0 1 1 0 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checked_28 : check 28 1 0 1 1 0 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checked_29 : check 29 1 0 1 1 0 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checked_30 : check 30 1 0 1 1 0 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checked_31 : check 31 1 0 1 1 0 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checked_32 : check 32 1 0 1 1 0 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checked_33 : check 33 1 0 1 1 0 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checked_34 : check 34 1 0 1 1 0 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checked_35 : check 35 1 0 1 1 0 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checked_36 : check 36 1 0 1 1 0 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checked_37 : check 37 1 0 1 1 0 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checked_38 : check 38 1 0 1 1 0 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checked_39 : check 39 1 0 1 1 0 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checked_40 : check 40 1 0 1 1 0 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checked_41 : check 41 1 0 1 1 0 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checked_42 : check 42 1 0 1 1 0 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checked_43 : check 43 1 0 1 1 0 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checked_44 : check 44 1 0 1 1 0 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checked_45 : check 45 1 0 1 1 0 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checked_46 : check 46 1 0 1 1 0 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checked_47 : check 47 1 0 1 1 0 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checked_48 : check 48 1 0 1 1 0 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checked_49 : check 49 1 0 1 1 0 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checked_50 : check 50 1 0 1 1 0 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checked_51 : check 51 1 0 1 1 0 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checked_52 : check 52 1 0 1 1 0 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checked_53 : check 53 1 0 1 1 0 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checked_54 : check 54 1 0 1 1 0 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checked_55 : check 55 1 0 1 1 0 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checked_56 : check 56 1 0 1 1 0 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checked_57 : check 57 1 0 1 1 0 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checked_58 : check 58 1 0 1 1 0 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checked_59 : check 59 1 0 1 1 0 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checked_60 : check 60 1 0 1 1 0 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checked_61 : check 61 1 0 1 1 0 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checked_62 : check 62 1 0 1 1 0 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checked_63 : check 63 1 0 1 1 0 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checked_64 : check 64 1 0 1 1 0 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checked_65 : check 65 1 0 1 1 0 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checked_66 : check 66 1 0 1 1 0 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checked_67 : check 67 1 0 1 1 0 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checked_68 : check 68 1 0 1 1 0 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checked_69 : check 69 1 0 1 1 0 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checked_70 : check 70 1 0 1 1 0 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checked_71 : check 71 1 0 1 1 0 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checked_72 : check 72 1 0 1 1 0 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checked_73 : check 73 1 0 1 1 0 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checked_74 : check 74 1 0 1 1 0 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checked_75 : check 75 1 0 1 1 0 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checked_76 : check 76 1 0 1 1 0 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checked_77 : check 77 1 0 1 1 0 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checked_78 : check 78 1 0 1 1 0 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checked_79 : check 79 1 0 1 1 0 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checked_80 : check 80 1 0 1 1 0 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checked_81 : check 81 1 0 1 1 0 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checked_82 : check 82 1 0 1 1 0 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checked_83 : check 83 1 0 1 1 0 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checked_84 : check 84 1 0 1 1 0 = true := by
  decide +kernel

private theorem checked_all (length : ℕ) (h : length ≤ 84) :
    check length 1 0 1 1 0 = true := by
  interval_cases length
  · exact checked_0
  · exact checked_1
  · exact checked_2
  · exact checked_3
  · exact checked_4
  · exact checked_5
  · exact checked_6
  · exact checked_7
  · exact checked_8
  · exact checked_9
  · exact checked_10
  · exact checked_11
  · exact checked_12
  · exact checked_13
  · exact checked_14
  · exact checked_15
  · exact checked_16
  · exact checked_17
  · exact checked_18
  · exact checked_19
  · exact checked_20
  · exact checked_21
  · exact checked_22
  · exact checked_23
  · exact checked_24
  · exact checked_25
  · exact checked_26
  · exact checked_27
  · exact checked_28
  · exact checked_29
  · exact checked_30
  · exact checked_31
  · exact checked_32
  · exact checked_33
  · exact checked_34
  · exact checked_35
  · exact checked_36
  · exact checked_37
  · exact checked_38
  · exact checked_39
  · exact checked_40
  · exact checked_41
  · exact checked_42
  · exact checked_43
  · exact checked_44
  · exact checked_45
  · exact checked_46
  · exact checked_47
  · exact checked_48
  · exact checked_49
  · exact checked_50
  · exact checked_51
  · exact checked_52
  · exact checked_53
  · exact checked_54
  · exact checked_55
  · exact checked_56
  · exact checked_57
  · exact checked_58
  · exact checked_59
  · exact checked_60
  · exact checked_61
  · exact checked_62
  · exact checked_63
  · exact checked_64
  · exact checked_65
  · exact checked_66
  · exact checked_67
  · exact checked_68
  · exact checked_69
  · exact checked_70
  · exact checked_71
  · exact checked_72
  · exact checked_73
  · exact checked_74
  · exact checked_75
  · exact checked_76
  · exact checked_77
  · exact checked_78
  · exact checked_79
  · exact checked_80
  · exact checked_81
  · exact checked_82
  · exact checked_83
  · exact checked_84

end A120121Bound

theorem OMA.solution : OMA.R_oeis_a120121_R1.H2 := by
  intro m hm
  exact A120121Bound.search_complete A120121Bound.checked_all m hm.1 hm.2
