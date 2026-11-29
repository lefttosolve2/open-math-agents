import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H3_R1

/-! # Case split on 126943 and 131071 for the 16381 branch (v₂(a) = 7)

Extracting the factor `16382 / 16381` from the ordinary-prime product `W` tightens the
remaining ordinary-prime product `W1` to `[1638223955027/1638200000000, 8796221662147/8796093022208]`,
which immediately boosts the simple-prime gap from `50000` to `68378` and proves that `126943` and
`131071` cannot both be simple prime divisors of `n`.

Using the unitary divisor identity `∏ (1 + p ^ e(p)) = 2 * n`, the six primes
`3, 5, 7, 19, 31, 8191` are saturated by `5, 19, 223, 607, 3967, 16381`, so none of them can divide
`r + 1` for any remaining simple odd prime `r ∣ n`.

The reduction splits into three mutually exclusive subcases:
* `H1`: `126943` is simple and `131071` is not simple, boosting the simple-prime gap to `148213`,
  tightening the remaining product `W2`, and additionally saturating `3967`.
* `H2`: `131071` is simple and `126943` is not simple, boosting the simple-prime gap to `142956`
  and tightening the remaining product `W2`.
* `H3`: neither `126943` nor `131071` is simple, with simple-prime gap `68378` and tightened `W1`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H3_R1_H3_R1

namespace H3Split

private lemma factor_ge_one {p : ℕ} (hp : 0 < p) : (1 : ℚ) ≤ (1 + (p : ℚ)) / (p : ℚ) := by
  have hpq : (0 : ℚ) < (p : ℚ) := Nat.cast_pos.mpr hp
  rw [one_le_div hpq]
  linarith

private lemma single_le_prod {U : Finset ℕ} (hpos : ∀ p ∈ U, 0 < p) {r : ℕ} (hr : r ∈ U) :
    (1 + (r : ℚ)) / (r : ℚ) ≤ ∏ p ∈ U, (1 + (p : ℚ)) / (p : ℚ) := by
  rw [← Finset.mul_prod_erase U _ hr]
  have h1 : (1 : ℚ) ≤ ∏ p ∈ U.erase r, (1 + (p : ℚ)) / (p : ℚ) := by
    suffices ∀ T : Finset ℕ, (∀ p ∈ T, (1 : ℚ) ≤ (1 + (p : ℚ)) / (p : ℚ)) →
        (1 : ℚ) ≤ ∏ p ∈ T, (1 + (p : ℚ)) / (p : ℚ) from
      this _ fun p hp => factor_ge_one (hpos p (Finset.mem_of_mem_erase hp))
    intro T
    induction T using Finset.induction_on with
    | empty => intro _; simp
    | @insert a s ha ih =>
      intro hge
      rw [Finset.prod_insert ha]
      have ha1 := hge a (Finset.mem_insert_self a s)
      have hs1 := ih (fun p hp => hge p (Finset.mem_insert_of_mem hp))
      nlinarith
  have hrpos : (0 : ℚ) ≤ (1 + (r : ℚ)) / (r : ℚ) :=
    le_trans zero_le_one (factor_ge_one (hpos r hr))
  nlinarith

private lemma pair_le_prod {U : Finset ℕ} (hpos : ∀ p ∈ U, 0 < p)
    {r₁ r₂ : ℕ} (h1 : r₁ ∈ U) (h2 : r₂ ∈ U) (hne : r₁ ≠ r₂) :
    ((1 + (r₁ : ℚ)) / (r₁ : ℚ)) * ((1 + (r₂ : ℚ)) / (r₂ : ℚ)) ≤
      ∏ p ∈ U, (1 + (p : ℚ)) / (p : ℚ) := by
  rw [← Finset.mul_prod_erase U _ h1]
  have h2' : r₂ ∈ U.erase r₁ := Finset.mem_erase.mpr ⟨hne.symm, h2⟩
  have hle : (1 + (r₂ : ℚ)) / (r₂ : ℚ) ≤ ∏ p ∈ U.erase r₁, (1 + (p : ℚ)) / (p : ℚ) :=
    single_le_prod (fun p hp => hpos p (Finset.mem_of_mem_erase hp)) h2'
  have hr1 : (0 : ℚ) ≤ (1 + (r₁ : ℚ)) / (r₁ : ℚ) :=
    le_trans zero_le_one (factor_ge_one (hpos r₁ h1))
  exact mul_le_mul_of_nonneg_left hle hr1

private lemma gap_of_bound {r B : ℕ} (hr : 0 < r) (hB : 2 ≤ B)
    (h : (1 + (r : ℚ)) / (r : ℚ) < (1 + ((B - 1 : ℕ) : ℚ)) / ((B - 1 : ℕ) : ℚ)) :
    B ≤ r := by
  by_contra hlt
  push_neg at hlt
  have hrle : r ≤ B - 1 := by omega
  have hrq : (0 : ℚ) < (r : ℚ) := Nat.cast_pos.mpr hr
  have hBq : (0 : ℚ) < ((B - 1 : ℕ) : ℚ) := Nat.cast_pos.mpr (by omega)
  have hle : (r : ℚ) ≤ ((B - 1 : ℕ) : ℚ) := Nat.cast_le.mpr hrle
  have hmul : (1 + (r : ℚ)) * ((B - 1 : ℕ) : ℚ) < (1 + ((B - 1 : ℕ) : ℚ)) * (r : ℚ) :=
    (div_lt_div_iff₀ hrq hBq).mp h
  ring_nf at hmul
  linarith

private lemma simple_of_not_mem_S {n : ℕ} {S : Finset ℕ} (hn0 : n ≠ 0)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hpn : p ∣ n) (hnot : p ∉ S) :
    n.factorization p = 1 := by
  have hpos : 0 < n.factorization p := hp.factorization_pos_of_dvd hn0 hpn
  have hlt : ¬ 2 ≤ n.factorization p := fun h2 =>
    hnot ((hS p).mpr ⟨hp, hp2, (hp.pow_dvd_iff_le_factorization hn0).mpr h2⟩)
  omega

private lemma saturated_not_dvd {n q p r : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hq : q.Prime) (hq2 : q ≠ 2) (heq : n.factorization q = 1)
    (hp : p ∈ n.primeFactors) (hr : r ∈ n.primeFactors) (hne : p ≠ r)
    (hqp : q ∣ 1 + p ^ n.factorization p) :
    ¬ q ∣ 1 + r ^ n.factorization r := by
  intro hqr
  have hn0 : n ≠ 0 := hn.2.ne'
  let f : ℕ → ℕ := fun x => 1 + x ^ n.factorization x
  have hbal : ∏ x ∈ n.primeFactors, f x = 2 * n :=
    OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have hsub : ({p, r} : Finset ℕ) ⊆ n.primeFactors := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hp
    · rw [Finset.mem_singleton.mp hx]; exact hr
  have hprod_dvd : f p * f r ∣ 2 * n := by
    rw [← hbal]
    have h1 := Finset.prod_dvd_prod_of_subset ({p, r} : Finset ℕ) n.primeFactors f hsub
    rwa [Finset.prod_pair hne] at h1
  have hq2_dvd : q ^ 2 ∣ 2 * n := by
    rw [sq]
    exact (mul_dvd_mul hqp hqr).trans hprod_dvd
  have hcop : Nat.Coprime (q ^ 2) 2 :=
    (hq.coprime_iff_not_dvd.mpr fun h => hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h)).pow_left 2
  have hq2n : q ^ 2 ∣ n := hcop.dvd_of_dvd_mul_left hq2_dvd
  have hle : 2 ≤ n.factorization q := (hq.pow_dvd_iff_le_factorization hn0).mp hq2n
  omega

end H3Split

/-- Case 1: `126943` is a simple prime divisor of `n` and `131071` is not simple. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ (n : ℕ) (S : Finset ℕ),
    let F : Finset ℕ := {3,5,7,19,31,223,607,3967,8191}
    let I : Finset ℕ := [7,9,15,19,561,1173,1479,1633,3009,3621,4539,5151,6319,7171,7599,8989,10579,120773,292721,305003,332189,346127,1507627,1896323,1958979,8606389,11923959,52115349,68068713,126968413,187224609,849711687,2515483113].toFinset
    let a := padicValNat 2 n
    let P := 59649589127497217
    let Q := 5704689200685129054721
    let e := n.factorization
    let s := padicValNat 2 (e Q)
    let T2 := (((n.primeFactors.erase 2 \ S) \ F).erase 16381).erase 126943
    let W2 : ℚ := ∏ p ∈ T2, (1 + (p : ℚ)) / p
    Erdos1052.IsUnitaryPerfect n → (∀p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) →
    (∀z∈S, 25000≤z ∧ S.card+3≤z) → (∀p∈F, p∣n) → a%256=128 →
    (∏z∈S, ((z:ℚ)+1)/((z:ℚ)-2-S.card)) ≤ 2101/2097 →
    (∀N : Finset ℕ, S⊆N → (∀z∈N, z.Prime ∧ 128≤z ∧ N.card+3≤z) →
      (∏z∈N, ((z:ℚ)+1)/((z:ℚ)-2-N.card)) ≤ 2101/2097 →
      (∃z∈N, z∣2^a+1 ∧ z%3=2) ∧ ∀z∈N, z%3=2 → Even (e z)) →
    (∏z∈S, (1+5/(z:ℚ))) ≤ 5001/5000 →
    P∈S → 16∣e P → e P%128≠64 → e P%256≠128 →
    Q∈S → 8∣e Q → (s = 3 ∨ s = 4 ∨ s = 8 ∨ 10 ≤ s) → (∀k∈I, ¬k∣a/128) →
    16381∣n → ¬19423∣n → 126943∣n → e 126943 = 1 → (131071∣n → 2 ≤ e 131071) →
    207961063522992461/207959660800000000 ≤ W2 → W2 ≤ 281476875840163/281474976710656 →
    (∀r : ℕ, r.Prime → r≠2 → r∣n → e r=1 → r<148213 → r∈insert 126943 (insert 16381 F)) →
    (∀r ∈ T2, ¬3∣r+1 ∧ ¬5∣r+1 ∧ ¬7∣r+1 ∧ ¬19∣r+1 ∧ ¬31∣r+1 ∧ ¬3967∣r+1 ∧ ¬8191∣r+1) → a≤A

/-- Case 2: `131071` is a simple prime divisor of `n` and `126943` is not simple. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ (n : ℕ) (S : Finset ℕ),
    let F : Finset ℕ := {3,5,7,19,31,223,607,3967,8191}
    let I : Finset ℕ := [7,9,15,19,561,1173,1479,1633,3009,3621,4539,5151,6319,7171,7599,8989,10579,120773,292721,305003,332189,346127,1507627,1896323,1958979,8606389,11923959,52115349,68068713,126968413,187224609,849711687,2515483113].toFinset
    let a := padicValNat 2 n
    let P := 59649589127497217
    let Q := 5704689200685129054721
    let e := n.factorization
    let s := padicValNat 2 (e Q)
    let T2 := (((n.primeFactors.erase 2 \ S) \ F).erase 16381).erase 131071
    let W2 : ℚ := ∏ p ∈ T2, (1 + (p : ℚ)) / p
    Erdos1052.IsUnitaryPerfect n → (∀p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) →
    (∀z∈S, 25000≤z ∧ S.card+3≤z) → (∀p∈F, p∣n) → a%256=128 →
    (∏z∈S, ((z:ℚ)+1)/((z:ℚ)-2-S.card)) ≤ 2101/2097 →
    (∀N : Finset ℕ, S⊆N → (∀z∈N, z.Prime ∧ 128≤z ∧ N.card+3≤z) →
      (∏z∈N, ((z:ℚ)+1)/((z:ℚ)-2-N.card)) ≤ 2101/2097 →
      (∃z∈N, z∣2^a+1 ∧ z%3=2) ∧ ∀z∈N, z%3=2 → Even (e z)) →
    (∏z∈S, (1+5/(z:ℚ))) ≤ 5001/5000 →
    P∈S → 16∣e P → e P%128≠64 → e P%256≠128 →
    Q∈S → 8∣e Q → (s = 3 ∨ s = 4 ∨ s = 8 ∨ 10 ≤ s) → (∀k∈I, ¬k∣a/128) →
    16381∣n → ¬19423∣n → 131071∣n → e 131071 = 1 → (126943∣n → 2 ≤ e 126943) →
    214723652009343917/214722150400000000 ≤ W2 → W2 ≤ 1152929569479269437/1152921504606846976 →
    (∀r : ℕ, r.Prime → r≠2 → r∣n → e r=1 → r<142956 → r∈insert 131071 (insert 16381 F)) →
    (∀r ∈ T2, ¬3∣r+1 ∧ ¬5∣r+1 ∧ ¬7∣r+1 ∧ ¬19∣r+1 ∧ ¬31∣r+1 ∧ ¬8191∣r+1) → a≤A

/-- Case 3: neither `126943` nor `131071` is a simple prime divisor of `n`. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ (n : ℕ) (S : Finset ℕ),
    let F : Finset ℕ := {3,5,7,19,31,223,607,3967,8191}
    let I : Finset ℕ := [7,9,15,19,561,1173,1479,1633,3009,3621,4539,5151,6319,7171,7599,8989,10579,120773,292721,305003,332189,346127,1507627,1896323,1958979,8606389,11923959,52115349,68068713,126968413,187224609,849711687,2515483113].toFinset
    let a := padicValNat 2 n
    let P := 59649589127497217
    let Q := 5704689200685129054721
    let e := n.factorization
    let s := padicValNat 2 (e Q)
    let T1 := ((n.primeFactors.erase 2 \ S) \ F).erase 16381
    let W1 : ℚ := ∏ p ∈ T1, (1 + (p : ℚ)) / p
    Erdos1052.IsUnitaryPerfect n → (∀p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) →
    (∀z∈S, 25000≤z ∧ S.card+3≤z) → (∀p∈F, p∣n) → a%256=128 →
    (∏z∈S, ((z:ℚ)+1)/((z:ℚ)-2-S.card)) ≤ 2101/2097 →
    (∀N : Finset ℕ, S⊆N → (∀z∈N, z.Prime ∧ 128≤z ∧ N.card+3≤z) →
      (∏z∈N, ((z:ℚ)+1)/((z:ℚ)-2-N.card)) ≤ 2101/2097 →
      (∃z∈N, z∣2^a+1 ∧ z%3=2) ∧ ∀z∈N, z%3=2 → Even (e z)) →
    (∏z∈S, (1+5/(z:ℚ))) ≤ 5001/5000 →
    P∈S → 16∣e P → e P%128≠64 → e P%256≠128 →
    Q∈S → 8∣e Q → (s = 3 ∨ s = 4 ∨ s = 8 ∨ 10 ≤ s) → (∀k∈I, ¬k∣a/128) →
    16381∣n → ¬19423∣n → (126943∣n → 2 ≤ e 126943) → (131071∣n → 2 ≤ e 131071) →
    1638223955027/1638200000000 ≤ W1 → W1 ≤ 8796221662147/8796093022208 →
    (∀r : ℕ, r.Prime → r≠2 → r∣n → e r=1 → r<68378 → r∈insert 16381 F) →
    (∀r ∈ T1, ¬3∣r+1 ∧ ¬5∣r+1 ∧ ¬7∣r+1 ∧ ¬19∣r+1 ∧ ¬31∣r+1 ∧ ¬8191∣r+1) → a≤A

private lemma prime_126943 : Nat.Prime 126943 := by norm_num
private lemma prime_131071 : Nat.Prime 131071 := by norm_num

set_option maxHeartbeats 800000 in
set_option maxRecDepth 8192 in
theorem main : H1 → H2 → H3 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H3_R1.H3 := by
  rintro ⟨A1, hA1⟩ ⟨A2, hA2⟩ ⟨A3, hA3⟩
  refine ⟨max A1 (max A2 A3), ?_⟩
  intro n S
  dsimp only
  intro hn hS hbound hF ha hcap hadm hthin hPS hP16 hP64 hP128 hQS hQ8 hscases hI hWlo hWhi
    hlow h16381 h19423
  have hn0 : n ≠ 0 := hn.2.ne'
  let F : Finset ℕ := {3,5,7,19,31,223,607,3967,8191}
  let U : Finset ℕ := (n.primeFactors.erase 2 \ S) \ F
  let T1 : Finset ℕ := U.erase 16381
  have h16381_prime : Nat.Prime 16381 := by norm_num
  have h16381_notS : 16381 ∉ S := fun h => by have := (hbound 16381 h).1; omega
  have h16381_notF : 16381 ∉ F := by decide
  have h16381_memU : 16381 ∈ U := by
    simp only [U, Finset.mem_sdiff, Finset.mem_erase, Nat.mem_primeFactors]
    exact ⟨⟨⟨by norm_num, h16381_prime, h16381, hn0⟩, h16381_notS⟩, h16381_notF⟩
  have hU_pos : ∀ p ∈ U, 0 < p := fun p hp => by
    have hpf : p ∈ n.primeFactors :=
      Finset.mem_of_mem_erase (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hp).1).1
    exact (Nat.prime_of_mem_primeFactors hpf).pos
  have hT1_pos : ∀ p ∈ T1, 0 < p := fun p hp => hU_pos p (Finset.mem_of_mem_erase hp)
  have hW_eq : (∏ p ∈ U, (1 + (p : ℚ)) / p) =
      ((1 + (16381 : ℚ)) / 16381) * (∏ p ∈ T1, (1 + (p : ℚ)) / p) := by
    simpa [T1] using (Finset.mul_prod_erase U (fun p : ℕ => (1 + (p : ℚ)) / p) h16381_memU).symm
  have hW1_lo : (1638223955027 : ℚ) / 1638200000000 ≤ ∏ p ∈ T1, (1 + (p : ℚ)) / p := by
    have hlo : (1000075670 : ℚ) / 1000000000 ≤
        ((1 + (16381 : ℚ)) / 16381) * (∏ p ∈ T1, (1 + (p : ℚ)) / p) := by
      simpa [U, F, hW_eq] using hWlo
    linarith
  have hW1_hi : (∏ p ∈ T1, (1 + (p : ℚ)) / p) ≤ (8796221662147 : ℚ) / 8796093022208 := by
    have hhi : ((1 + (16381 : ℚ)) / 16381) * (∏ p ∈ T1, (1 + (p : ℚ)) / p) ≤
        (4398379319617 : ℚ) / 4398046511104 := by
      simpa [U, F, hW_eq] using hWhi
    linarith
  -- Helper: membership in T1 for simple odd primes outside insert 16381 F
  have hmemT1 : ∀ {r : ℕ}, r.Prime → r ≠ 2 → r ∣ n → n.factorization r = 1 →
      r ∉ insert 16381 F → r ∈ T1 := by
    intro r hr hr2 hrn her hnot
    have hr16 : r ≠ 16381 := fun h => hnot (Finset.mem_insert.mpr (Or.inl h))
    have hrF : r ∉ F := fun h => hnot (Finset.mem_insert.mpr (Or.inr h))
    have hrS : r ∉ S := fun h => by
      have h2 := (hr.pow_dvd_iff_le_factorization hn0).mp ((hS r).mp h).2.2
      omega
    simp only [T1, U, Finset.mem_erase, Finset.mem_sdiff, Nat.mem_primeFactors]
    exact ⟨hr16, ⟨⟨⟨hr2, hr, hrn, hn0⟩, hrS⟩, hrF⟩⟩
  have hT1_info : ∀ {r : ℕ}, r ∈ T1 →
      r.Prime ∧ r ≠ 2 ∧ r ∣ n ∧ n.factorization r = 1 ∧ r ∈ n.primeFactors ∧ r ∉ insert 16381 F := by
    intro r hr
    simp only [T1, U, Finset.mem_erase, Finset.mem_sdiff, Nat.mem_primeFactors] at hr
    obtain ⟨hr16, ⟨⟨⟨hr2, hrp, hrn, _⟩, hrS⟩, hrF⟩⟩ := hr
    have her : n.factorization r = 1 := H3Split.simple_of_not_mem_S hn0 hS hrp hr2 hrn hrS
    refine ⟨hrp, hr2, hrn, her, Nat.mem_primeFactors.mpr ⟨hrp, hrn, hn0⟩, ?_⟩
    simp [Finset.mem_insert, hr16, hrF]
  -- Saturated-prime exclusions for every r ∈ T1
  have hF_dvd : ∀ p ∈ F, p ∣ n := hF
  have hF_pf : ∀ p ∈ F, p ∈ n.primeFactors ∧ n.factorization p = 1 := by
    intro p hp
    have hpn := hF_dvd p hp
    have hinfo : p.Prime ∧ p ≠ 2 ∧ p < 25000 := by
      simp only [F, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    have hpnotS : p ∉ S := fun h => by have := (hbound p h).1; omega
    exact ⟨Nat.mem_primeFactors.mpr ⟨hinfo.1, hpn, hn0⟩,
      H3Split.simple_of_not_mem_S hn0 hS hinfo.1 hinfo.2.1 hpn hpnotS⟩
  have h16381_pf : 16381 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨h16381_prime, h16381, hn0⟩
  have h16381_e : n.factorization 16381 = 1 :=
    H3Split.simple_of_not_mem_S hn0 hS h16381_prime (by norm_num) h16381 h16381_notS
  have hsat : ∀ r ∈ T1, ¬3∣r+1 ∧ ¬5∣r+1 ∧ ¬7∣r+1 ∧ ¬19∣r+1 ∧ ¬31∣r+1 ∧ ¬8191∣r+1 := by
    intro r hr
    obtain ⟨_, _, _, her, hrpf, hrnot⟩ := hT1_info hr
    have hne : ∀ p ∈ insert 16381 F, p ≠ r := fun p hp h => hrnot (h ▸ hp)
    have h3e := (hF_pf 3 (by decide)).2
    have h5 := hF_pf 5 (by decide)
    have h7 := hF_pf 7 (by decide)
    have h19 := hF_pf 19 (by decide)
    have h31 := hF_pf 31 (by decide)
    have h223 := hF_pf 223 (by decide)
    have h607 := hF_pf 607 (by decide)
    have h3967 := hF_pf 3967 (by decide)
    have h8191 := hF_pf 8191 (by decide)
    have hrf : 1 + r ^ n.factorization r = r + 1 := by rw [her, pow_one, add_comm]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← hrf]
      exact H3Split.saturated_not_dvd hn (by norm_num) (by norm_num) h3e h5.1 hrpf
        (hne 5 (by decide)) (by rw [h5.2]; norm_num)
    · rw [← hrf]
      exact H3Split.saturated_not_dvd hn (by norm_num) (by norm_num) h5.2 h19.1 hrpf
        (hne 19 (by decide)) (by rw [h19.2]; norm_num)
    · rw [← hrf]
      exact H3Split.saturated_not_dvd hn (by norm_num) (by norm_num) h7.2 h223.1 hrpf
        (hne 223 (by decide)) (by rw [h223.2]; norm_num)
    · rw [← hrf]
      exact H3Split.saturated_not_dvd hn (by norm_num) (by norm_num) h19.2 h607.1 hrpf
        (hne 607 (by decide)) (by rw [h607.2]; norm_num)
    · rw [← hrf]
      exact H3Split.saturated_not_dvd hn (by norm_num) (by norm_num) h31.2 h3967.1 hrpf
        (hne 3967 (by decide)) (by rw [h3967.2]; norm_num)
    · rw [← hrf]
      exact H3Split.saturated_not_dvd hn (by norm_num) (by norm_num) h8191.2 h16381_pf hrpf
        (hne 16381 (by decide)) (by rw [h16381_e]; norm_num)
  -- Mutual exclusion of 126943 and 131071 in T1
  have hexcl : ¬ (126943 ∈ T1 ∧ 131071 ∈ T1) := by
    rintro ⟨h126, h131⟩
    have hpair := H3Split.pair_le_prod hT1_pos h126 h131 (by norm_num)
    have hle := hpair.trans hW1_hi
    norm_num at hle
  -- Case split on 126943 ∈ T1 and 131071 ∈ T1
  by_cases h126 : 126943 ∈ T1
  · have h131not : 131071 ∉ T1 := fun h => hexcl ⟨h126, h⟩
    obtain ⟨_, _, h126d, h126e, h126pf, _⟩ := hT1_info h126
    have h131sq : 131071 ∣ n → 2 ≤ n.factorization 131071 := by
      intro hd
      have hpos := prime_131071.factorization_pos_of_dvd hn0 hd
      by_contra hlt
      have he1 : n.factorization 131071 = 1 := by omega
      exact h131not (hmemT1 prime_131071 (by norm_num) hd he1 (by decide))
    let T2 : Finset ℕ := T1.erase 126943
    have hT2_pos : ∀ p ∈ T2, 0 < p := fun p hp => hT1_pos p (Finset.mem_of_mem_erase hp)
    have hW1_eq : (∏ p ∈ T1, (1 + (p : ℚ)) / p) =
        ((1 + (126943 : ℚ)) / 126943) * (∏ p ∈ T2, (1 + (p : ℚ)) / p) := by
      simpa [T2] using (Finset.mul_prod_erase T1 (fun p : ℕ => (1 + (p : ℚ)) / p) h126).symm
    have hW2_lo : (207961063522992461 : ℚ) / 207959660800000000 ≤
        ∏ p ∈ T2, (1 + (p : ℚ)) / p := by
      rw [hW1_eq] at hW1_lo; linarith
    have hW2_hi : (∏ p ∈ T2, (1 + (p : ℚ)) / p) ≤
        (281476875840163 : ℚ) / 281474976710656 := by
      rw [hW1_eq] at hW1_hi; linarith
    have hgap1 : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ n → n.factorization r = 1 → r < 148213 →
        r ∈ insert 126943 (insert 16381 F) := by
      intro r hr hr2 hrn her hlt
      by_contra hnot
      have hr126 : r ≠ 126943 := fun h => hnot (Finset.mem_insert.mpr (Or.inl h))
      have hrnot1 : r ∉ insert 16381 F := fun h => hnot (Finset.mem_insert.mpr (Or.inr h))
      have hrT2 : r ∈ T2 := Finset.mem_erase.mpr ⟨hr126, hmemT1 hr hr2 hrn her hrnot1⟩
      have hsingle := (H3Split.single_le_prod hT2_pos hrT2).trans hW2_hi
      have hlt_q : (1 + (r : ℚ)) / (r : ℚ) < (1 + ((148213 - 1 : ℕ) : ℚ)) / ((148213 - 1 : ℕ) : ℚ) :=
        lt_of_le_of_lt hsingle (by norm_num)
      have hge := H3Split.gap_of_bound hr.pos (by norm_num) hlt_q
      omega
    have hsat1 : ∀ r ∈ T2, ¬3∣r+1 ∧ ¬5∣r+1 ∧ ¬7∣r+1 ∧ ¬19∣r+1 ∧ ¬31∣r+1 ∧ ¬3967∣r+1 ∧ ¬8191∣r+1 := by
      intro r hr
      have hrT1 := Finset.mem_of_mem_erase hr
      obtain ⟨h3, h5, h7, h19, h31, h8191⟩ := hsat r hrT1
      obtain ⟨_, _, _, her, hrpf, _⟩ := hT1_info hrT1
      have h3967e := (hF_pf 3967 (by decide)).2
      have hrf : 1 + r ^ n.factorization r = r + 1 := by rw [her, pow_one, add_comm]
      have h3967 : ¬ 3967 ∣ r + 1 := by
        rw [← hrf]
        exact H3Split.saturated_not_dvd hn (by norm_num) (by norm_num) h3967e h126pf hrpf
          (Finset.ne_of_mem_erase hr).symm (by rw [h126e]; norm_num)
      exact ⟨h3, h5, h7, h19, h31, h3967, h8191⟩
    exact le_trans
      (hA1 n S hn hS hbound hF ha hcap hadm hthin hPS hP16 hP64 hP128 hQS hQ8 hscases hI
        h16381 h19423 h126d h126e h131sq hW2_lo hW2_hi hgap1 hsat1)
      (le_max_left _ _)
  · by_cases h131 : 131071 ∈ T1
    · obtain ⟨_, _, h131d, h131e, _, _⟩ := hT1_info h131
      have h126sq : 126943 ∣ n → 2 ≤ n.factorization 126943 := by
        intro hd
        have hpos := prime_126943.factorization_pos_of_dvd hn0 hd
        by_contra hlt
        have he1 : n.factorization 126943 = 1 := by omega
        exact h126 (hmemT1 prime_126943 (by norm_num) hd he1 (by decide))
      let T2 : Finset ℕ := T1.erase 131071
      have hT2_pos : ∀ p ∈ T2, 0 < p := fun p hp => hT1_pos p (Finset.mem_of_mem_erase hp)
      have hW1_eq : (∏ p ∈ T1, (1 + (p : ℚ)) / p) =
          ((1 + (131071 : ℚ)) / 131071) * (∏ p ∈ T2, (1 + (p : ℚ)) / p) := by
        simpa [T2] using (Finset.mul_prod_erase T1 (fun p : ℕ => (1 + (p : ℚ)) / p) h131).symm
      have hW2_lo : (214723652009343917 : ℚ) / 214722150400000000 ≤
          ∏ p ∈ T2, (1 + (p : ℚ)) / p := by
        rw [hW1_eq] at hW1_lo; linarith
      have hW2_hi : (∏ p ∈ T2, (1 + (p : ℚ)) / p) ≤
          (1152929569479269437 : ℚ) / 1152921504606846976 := by
        rw [hW1_eq] at hW1_hi; linarith
      have hgap2 : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ n → n.factorization r = 1 → r < 142956 →
          r ∈ insert 131071 (insert 16381 F) := by
        intro r hr hr2 hrn her hlt
        by_contra hnot
        have hr131 : r ≠ 131071 := fun h => hnot (Finset.mem_insert.mpr (Or.inl h))
        have hrnot1 : r ∉ insert 16381 F := fun h => hnot (Finset.mem_insert.mpr (Or.inr h))
        have hrT2 : r ∈ T2 := Finset.mem_erase.mpr ⟨hr131, hmemT1 hr hr2 hrn her hrnot1⟩
        have hsingle := (H3Split.single_le_prod hT2_pos hrT2).trans hW2_hi
        have hlt_q : (1 + (r : ℚ)) / (r : ℚ) < (1 + ((142956 - 1 : ℕ) : ℚ)) / ((142956 - 1 : ℕ) : ℚ) :=
          lt_of_le_of_lt hsingle (by norm_num)
        have hge := H3Split.gap_of_bound hr.pos (by norm_num) hlt_q
        omega
      have hsat2 : ∀ r ∈ T2, ¬3∣r+1 ∧ ¬5∣r+1 ∧ ¬7∣r+1 ∧ ¬19∣r+1 ∧ ¬31∣r+1 ∧ ¬8191∣r+1 :=
        fun r hr => hsat r (Finset.mem_of_mem_erase hr)
      exact le_trans
        (hA2 n S hn hS hbound hF ha hcap hadm hthin hPS hP16 hP64 hP128 hQS hQ8 hscases hI
          h16381 h19423 h131d h131e h126sq hW2_lo hW2_hi hgap2 hsat2)
        (le_trans (le_max_left _ _) (le_max_right _ _))
    · have h126sq : 126943 ∣ n → 2 ≤ n.factorization 126943 := by
        intro hd
        have hpos := prime_126943.factorization_pos_of_dvd hn0 hd
        by_contra hlt
        have he1 : n.factorization 126943 = 1 := by omega
        exact h126 (hmemT1 prime_126943 (by norm_num) hd he1 (by decide))
      have h131sq : 131071 ∣ n → 2 ≤ n.factorization 131071 := by
        intro hd
        have hpos := prime_131071.factorization_pos_of_dvd hn0 hd
        by_contra hlt
        have he1 : n.factorization 131071 = 1 := by omega
        exact h131 (hmemT1 prime_131071 (by norm_num) hd he1 (by decide))
      have hgap3 : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ n → n.factorization r = 1 → r < 68378 →
          r ∈ insert 16381 F := by
        intro r hr hr2 hrn her hlt
        by_contra hnot
        have hrT1 : r ∈ T1 := hmemT1 hr hr2 hrn her hnot
        have hsingle := (H3Split.single_le_prod hT1_pos hrT1).trans hW1_hi
        have hlt_q : (1 + (r : ℚ)) / (r : ℚ) < (1 + ((68378 - 1 : ℕ) : ℚ)) / ((68378 - 1 : ℕ) : ℚ) :=
          lt_of_le_of_lt hsingle (by norm_num)
        have hge := H3Split.gap_of_bound hr.pos (by norm_num) hlt_q
        omega
      exact le_trans
        (hA3 n S hn hS hbound hF ha hcap hadm hthin hPS hP16 hP64 hP128 hQS hQ8 hscases hI
          h16381 h19423 h126sq h131sq hW1_lo hW1_hi hgap3 hsat)
        (le_trans (le_max_right _ _) (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H3_R1_H3_R1
