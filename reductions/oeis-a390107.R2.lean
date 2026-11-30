import OMAStatements.S_oeis_a390107
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Choose.Factorization

/-!
For a prime power modulus, the original coprimality test reduces to a single small
binomial coefficient. Whether that coefficient vanishes modulo the prime depends
only on the multiplier and the prime base. The two remaining cases ask for witnesses
using finite comparisons of residues.
-/

-- uses note #512071
namespace OMA.R_oeis_a390107_R2

/-- Lucas’s theorem splits the upper and lower blocks at any power of the prime. -/
lemma lucasBlocks (p e A B r s : ℕ) (hp : p.Prime) (hr : r < p ^ e)
    (hs : s < p ^ e) :
    (r + p ^ e * A).choose (s + p ^ e * B) ≡ r.choose s * A.choose B [MOD p] := by
  let _ : Fact p.Prime := ⟨hp⟩
  induction e generalizing r s with
  | zero =>
    have hr0 : r = 0 := by simpa using hr
    have hs0 : s = 0 := by simpa using hs
    simp [hr0, hs0, Nat.ModEq]
  | succ e ih =>
    have hrd : r / p < p ^ e := (Nat.div_lt_iff_lt_mul hp.pos).mpr (by simpa [pow_succ] using hr)
    have hsd : s / p < p ^ e := (Nat.div_lt_iff_lt_mul hp.pos).mpr (by simpa [pow_succ] using hs)
    have digit := Choose.choose_modEq_choose_mod_mul_choose_div_nat
      (p := p) (n := r + p ^ (e + 1) * A) (k := s + p ^ (e + 1) * B)
    simp only [pow_succ', Nat.mul_assoc, Nat.add_mul_mod_self_left,
      Nat.add_mul_div_left _ _ hp.pos] at digit ⊢
    apply digit.trans
    apply ((ih _ _ hrd hsd).mul_left _).trans
    rw [← Nat.mul_assoc]
    exact (Choose.choose_modEq_choose_mod_mul_choose_div_nat
      (p := p) (n := r) (k := s)).symm.mul_right _

/-- The high block of the lower argument is one, so it contributes exactly the factor n. -/
lemma primePowerBlocks (n m p e : ℕ) (hm : 2 ≤ m) (hmn : m ≤ n)
    (hp : p.Prime) (he : 0 < e) (h : m * (n - 1) + 1 = p ^ e) :
    (p ^ e).Coprime ((m * n ^ 2).choose (m * n)) ↔
      ¬ p ∣ ((m - 1) * n).choose (m - 1) * n := by
  obtain ⟨a, rfl⟩ : ∃ a, m = a + 2 := ⟨m - 2, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, n = b + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at h
  change _ ↔ ¬p ∣ ((a + 1) * (b + 1)).choose (a + 1) * (b + 1)
  have lo : (a + 1) * (b + 1) < p ^ e := by nlinarith
  have lc : a + 1 < p ^ e := by nlinarith
  have top : (a + 2) * (b + 1) ^ 2 = (a + 1) * (b + 1) + p ^ e * (b + 1) := by
    rw [← h]
    ring
  have bot : (a + 2) * (b + 1) = a + 1 + p ^ e * 1 := by
    rw [← h]
    ring
  have congr := lucasBlocks p e (b + 1) 1 ((a + 1) * (b + 1)) (a + 1) hp lo lc
  rw [← top, ← bot, Nat.choose_one_right] at congr
  rw [Nat.coprime_pow_left_iff (by omega), hp.coprime_iff_not_dvd]
  exact not_congr (congr.dvd_iff (dvd_refl p))

/-- No entry in the row immediately before a prime power is divisible by its prime base. -/
lemma primePowerLastRow (p e k : ℕ) (hp : p.Prime) (hk : k < p ^ e) :
    ¬p ∣ (p ^ e - 1).choose k := by
  induction k with
  | zero => simpa using hp.not_dvd_one
  | succ k ih =>
    have row : p ^ e - 1 + 1 = p ^ e := by
      have := pow_pos hp.pos e
      omega
    have next := hp.dvd_choose_pow (n := e) (k := k + 1) (by omega) hk.ne
    rw [← row, Nat.choose_succ_succ] at next
    intro bad
    exact ih (by omega) ((Nat.dvd_add_left bad).mp next)

/-- Counting the same multinomial coefficient in two orders transfers divisibility. -/
lemma complementaryChoices (p e k a b : ℕ) (hp : p.Prime)
    (h : a + b + k + 1 = p ^ e) :
    p ∣ (a + k).choose k ↔ p ∣ (b + k).choose k := by
  let N := p ^ e - 1
  have nsum : N = a + b + k := by dsimp [N]; omega
  have left := Nat.choose_mul (n := N) (k := a + k) (s := k) (by omega)
  have right := Nat.choose_mul (n := N) (k := b + k) (s := k) (by omega)
  have symmetry : (N - k).choose a = (N - k).choose b :=
    Nat.choose_symm_of_eq_add (by omega)
  simp only [Nat.add_sub_cancel] at left right
  rw [symmetry, ← right] at left
  have dl := primePowerLastRow p e (a + k) hp (by omega)
  have dr := primePowerLastRow p e (b + k) hp (by omega)
  change ¬p ∣ N.choose (a + k) at dl
  change ¬p ∣ N.choose (b + k) at dr
  simpa only [hp.dvd_mul, dl, dr, false_or] using (congrArg (p ∣ ·) left).to_iff

/-- For a prime power modulus, testing the original coefficient is equivalent to testing n choose m. -/
lemma primePowerChoose (n m p e : ℕ) (hm : 2 ≤ m) (hmn : m ≤ n)
    (hp : p.Prime) (he : 0 < e) (h : m * (n - 1) + 1 = p ^ e) :
    (p ^ e).Coprime ((m * n ^ 2).choose (m * n)) ↔ ¬p ∣ n.choose m := by
  rw [primePowerBlocks n m p e hm hmn hp he h]
  apply not_congr
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  obtain ⟨a, rfl⟩ : ∃ a, n = a + k + 1 := ⟨n - (k + 1), by omega⟩
  simp only [Nat.add_sub_cancel] at h ⊢
  let b := k * (a + k)
  have sum : a + b + k + 1 = p ^ e := by dsimp [b]; rw [← h]; ring
  have row := complementaryChoices p e k a b hp sum
  have expand : k * (a + k + 1) = b + k := by dsimp [b]; ring
  have nodiv : ¬p ∣ k + 1 := by
    intro hd
    have hdq := dvd_pow_self p he.ne'
    rw [← h] at hdq
    exact hp.not_dvd_one ((Nat.dvd_add_right (dvd_mul_of_dvd_left hd _)).mp hdq)
  rw [expand, hp.dvd_mul, ← row, ← hp.dvd_mul, Nat.mul_comm,
    Nat.add_one_mul_choose_eq, hp.dvd_mul, or_iff_left nodiv]

/-- A prime divides a binomial coefficient precisely when subtraction borrows across some digit. -/
lemma chooseHasBorrow (p n m : ℕ) (hp : p.Prime) (hmn : m ≤ n) :
    p ∣ n.choose m ↔ ∃ j ∈ Finset.Icc 1 (Nat.log p n), n % p ^ j < m % p ^ j := by
  have positive := Nat.choose_pos hmn
  have fact : (n.choose m).factorization p ≠ 0 ↔ p ∣ n.choose m := by
    simp [Nat.factorization_eq_zero_iff, hp, positive.ne']
  rw [← fact, Nat.factorization_choose hp hmn (Nat.lt_succ_self _),
    Finset.card_ne_zero, Finset.Nonempty]
  simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Icc, Nat.lt_succ_iff]
  apply exists_congr
  intro j
  apply and_congr_right
  intro _
  let Q := p ^ j
  have hm := Nat.mod_lt m (pow_pos hp.pos j)
  have hd := Nat.mod_lt (n - m) (pow_pos hp.pos j)
  change m % Q < Q at hm
  change (n - m) % Q < Q at hd
  change Q ≤ m % Q + (n - m) % Q ↔ n % Q < m % Q
  have total := Nat.add_mod m (n - m) Q
  rw [Nat.add_sub_of_le hmn] at total
  by_cases h : m % Q + (n - m) % Q < Q
  · rw [Nat.mod_eq_of_lt h] at total
    omega
  · have reduced : m % Q + (n - m) % Q - Q < Q := by omega
    rw [Nat.mod_eq_sub_mod (by omega : Q ≤ m % Q + (n - m) % Q),
      Nat.mod_eq_of_lt reduced] at total
    omega

/-- The exceptional pairs of multiplier and prime base have a finite test independent of the exponent. -/
lemma fixedTest (n m p e : ℕ) (hm : 2 ≤ m) (hmn : m ≤ n) (hp : p.Prime)
    (h : m * (n - 1) + 1 = p ^ e) :
    p ∣ n.choose m ↔ ∃ j r : ℕ, 0 < j ∧ p ^ j ≤ (m - 1) ^ 2 ∧
      r < m % (p ^ j) ∧ m * r ≡ m - 1 [MOD p ^ j] := by
  let k := m - 1
  have hm' : k + 1 = m := by dsimp [k]; omega
  have hn' : n - 1 + 1 = n := by omega
  have total : m * n = p ^ e + k := by
    rw [← h]
    nlinarith [congrArg (m * ·) hn']
  have hbig : k ^ 2 < p ^ e := by
    rw [← h]
    have hkn : k ≤ n - 1 := by omega
    nlinarith [Nat.mul_le_mul_left m hkn, congrArg (fun a : ℕ => a * k) hm']
  have hnle : n ≤ p ^ e := by
    rw [← h]
    nlinarith [Nat.mul_le_mul_right (n - 1) (by omega : 1 ≤ m)]
  have base (j : ℕ) (hQ : p ^ j ≤ p ^ e) : m * n ≡ k [MOD p ^ j] := by
    have dv := pow_dvd_pow p ((Nat.pow_le_pow_iff_right hp.one_lt).mp hQ)
    rw [total]
    simpa using (Nat.modEq_zero_iff_dvd.mpr dv).add_right k
  rw [chooseHasBorrow p n m hp hmn]
  constructor
  · rintro ⟨j, hj, low⟩
    obtain ⟨hj0, hjn⟩ := Finset.mem_Icc.mp hj
    let Q := p ^ j
    let r := n % Q
    have powle : Q ≤ n := Nat.pow_le_of_le_log (by omega) hjn
    have c : m * r ≡ k [MOD Q] := ((Nat.mod_modEq n Q).mul_left m).trans
      (base j (powle.trans hnle))
    refine ⟨j, r, hj0, ?_, low, c⟩
    change Q ≤ k ^ 2
    have rlt : r < m := low.trans_le (Nat.mod_le _ _)
    by_cases hr : r = 0
    · rw [hr, Nat.mul_zero] at c
      have dv := Nat.modEq_zero_iff_dvd.mp c.symm
      exact (Nat.le_of_dvd (by omega) dv).trans (by nlinarith)
    · have lower : k < m * r := by
        have := Nat.mul_le_mul_left m (by omega : 1 ≤ r)
        omega
      have dv := (Nat.modEq_iff_dvd' lower.le).mp c.symm
      have upper : m * r ≤ m * k := Nat.mul_le_mul_left m (by omega)
      have sub : m * r - k + k = m * r := Nat.sub_add_cancel lower.le
      exact (Nat.le_of_dvd (by omega) dv).trans (by nlinarith [congrArg (fun a : ℕ => a*k) hm'])
  · rintro ⟨j, r, hj, small, low, congr⟩
    have le := small.trans hbig.le
    have dv := pow_dvd_pow p ((Nat.pow_le_pow_iff_right hp.one_lt).mp le)
    have cop : m.Coprime (p ^ e) := by rw [← h]; simp
    have eqmod : n ≡ r [MOD p ^ j] :=
      Nat.ModEq.cancel_left_of_coprime (cop.coprime_dvd_right dv).symm ((base j le).trans congr.symm)
    have eq : n % (p ^ j) = r := Eq.trans eqmod
      (Nat.mod_eq_of_lt (low.trans (Nat.mod_lt _ (pow_pos hp.pos _))))
    rw [← eq] at low
    refine ⟨j, Finset.mem_Icc.mpr ⟨hj, ?_⟩, low⟩
    by_contra! tooLarge
    have hn := Nat.lt_pow_of_log_lt hp.one_lt tooLarge
    rw [Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (hmn.trans_lt hn)] at low
    omega

lemma coprimeDigitTest (d N K : ℕ) (hd : d ≠ 0) (hKN : K ≤ N) :
    d.Coprime (N.choose K) ↔
      ∀ q ∈ d.primeFactors, ∀ j ∈ Finset.Icc 1 (Nat.log q N), K % q ^ j ≤ N % q ^ j := by
  constructor
  · intro hc q hq j hj
    obtain ⟨prime, dv, _⟩ := Nat.mem_primeFactors.mp hq
    by_contra! smaller
    have divides := (chooseHasBorrow q N K prime hKN).mpr ⟨j, hj, smaller⟩
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨q, prime, dv, divides⟩) hc
  · intro digits
    by_contra h
    obtain ⟨q, prime, dv, hb⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    obtain ⟨j, hj, smaller⟩ := (chooseHasBorrow q N K prime hKN).mp hb
    exact smaller.not_ge (digits q (prime.mem_primeFactors dv hd) j hj)

/-- Find a witness when the short progression contains no prime power.
The index 20 has an explicit witness with modulus 39. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → n ≠ 20 →
    (∀ m : ℕ, 2 ≤ m → m ≤ n → m ^ 2 ≤ 3 * n + 4 → ¬IsPrimePow (m * (n - 1) + 1)) →
    ∃ w : ℕ, 0 < w ∧ w ^ 2 ≤ 3 * n + 4 ∧
      ∀ q ∈ (w * (n - 1) + 1).primeFactors, ∀ j ∈ Finset.Icc 1 (Nat.log q (w * n ^ 2)),
        (w * n) % q ^ j ≤ (w * n ^ 2) % q ^ j

/-- An exceptional prime power determines the index from its multiplier and exponent.
Only prime bases passing the finite obstruction test require a replacement witness. -/
def H2 : Prop :=
  ∀ m p e : ℕ, 2 ≤ m → p.Prime → 2 ≤ e →
    (∃ j r : ℕ, 0 < j ∧ p ^ j ≤ (m - 1) ^ 2 ∧ r < m % (p ^ j) ∧ m * r ≡ m - 1 [MOD p ^ j]) →
    m ∣ p ^ e - 1 →
    let n := (p ^ e - 1) / m + 1
    m ≤ n → m ^ 2 ≤ 3 * n + 4 →
    ∃ w : ℕ, 0 < w ∧ w ^ 2 ≤ 3 * n + 4 ∧
      ∀ q ∈ (w * (n - 1) + 1).primeFactors, ∀ j ∈ Finset.Icc 1 (Nat.log q (w * n ^ 2)),
        (w * n) % q ^ j ≤ (w * n ^ 2) % q ^ j

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a390107.main := by
  intro noPower smallPower n hn
  obtain rfl | hn2 := (Nat.succ_le_of_lt hn).eq_or_lt
  · exact ⟨1, by decide, by decide, by decide⟩
  have certify (w : ℕ) (hw : 0 < w) (hb : w ^ 2 ≤ 3 * n + 4)
      (digits : ∀ q ∈ (w * (n - 1) + 1).primeFactors, ∀ j ∈ Finset.Icc 1 (Nat.log q (w * n ^ 2)),
        (w * n) % q ^ j ≤ (w * n ^ 2) % q ^ j) :
      ∃ m : ℕ, 0 < m ∧ m ^ 2 ≤ 3 * n + 4 ∧
        (m * (n - 1) + 1).Coprime ((m * n ^ 2).choose (m * n)) := by
    have hKN : w * n ≤ w * n ^ 2 := Nat.mul_le_mul_left w (by nlinarith)
    exact ⟨w, hw, hb, (coprimeDigitTest _ _ _ (by omega) hKN).mpr digits⟩
  by_cases h20 : n = 20
  · subst n
    apply certify 2 (by decide) (by decide)
    intro q hq
    have dvd39 : q ∣ 3 * 13 := (Nat.mem_primeFactors.mp hq).2.1
    have prime := Nat.prime_of_mem_primeFactors hq
    rcases prime.dvd_mul.mp dvd39 with h3 | h13
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq prime (by decide)).mp h3
      intro j hj
      have ⟨lo, hi⟩ := Finset.mem_Icc.mp hj
      change j ≤ 6 at hi
      interval_cases j <;> decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq prime (by decide)).mp h13
      intro j hj
      have ⟨lo, hi⟩ := Finset.mem_Icc.mp hj
      change j ≤ 2 at hi
      interval_cases j <;> decide
  by_cases existsPower : ∃ m : ℕ, 2 ≤ m ∧ m ≤ n ∧ m ^ 2 ≤ 3 * n + 4 ∧
      IsPrimePow (m * (n - 1) + 1)
  · obtain ⟨m, hm, hmn, hb, hpower⟩ := existsPower
    obtain ⟨p, e, hp, he, h⟩ := (isPrimePow_nat_iff _).mp hpower
    have test := primePowerChoose n m p e hm hmn hp he h.symm
    by_cases fail : p ∣ n.choose m
    · have obstruction := (fixedTest n m p e hm hmn hp h.symm).mp fail
      have small : p ≤ (m - 1) ^ 2 := by
        obtain ⟨j, _, hj, powerBound, _, _⟩ := obstruction
        exact (Nat.le_pow hj).trans powerBound
      have hexp : 2 ≤ e := by
        by_contra! he2
        have one : e = 1 := by omega
        rw [one, pow_one] at h
        have hpos : m - 1 + 1 = m := by omega
        have hmn' : m - 1 ≤ n - 1 := by omega
        nlinarith [Nat.mul_le_mul_left m hmn', congrArg (fun x : ℕ => x * (m - 1)) hpos]
      have hdiv : p ^ e - 1 = m * (n - 1) := by omega
      have index : (p ^ e - 1) / m + 1 = n := by
        rw [hdiv, Nat.mul_div_cancel_left _ (by omega)]
        omega
      have fallback := smallPower m p e hm hp hexp obstruction (hdiv ▸ dvd_mul_right _ _)
      dsimp only at fallback
      rw [index] at fallback
      obtain ⟨w, hw, hwb, digits⟩ := fallback hmn hb
      exact certify w hw hwb digits
    · exact ⟨m, by omega, hb, h ▸ test.mpr fail⟩
  · obtain ⟨w, hw, hb, digits⟩ := noPower n (by omega) h20
      (fun m hm hmn hb hpower => existsPower ⟨m, hm, hmn, hb, hpower⟩)
    exact certify w hw hb digits

end OMA.R_oeis_a390107_R2

