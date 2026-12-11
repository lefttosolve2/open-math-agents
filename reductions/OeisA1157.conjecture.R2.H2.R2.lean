import OMAReductions.R_OeisA1157_conjecture_R2

/-! Compare normalized divisor sums using the first asymmetric divisor. -/

namespace OMA.R_OeisA1157_conjecture_R2_H2_R2

open scoped symmDiff

private theorem first_divisor_eq_prime_power {a b d : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hd : 0 < d) (hda : d ∣ a) (hdb : ¬ d ∣ b)
    (hbelow : ∀ e < d, e ∣ a ↔ e ∣ b) :
    ∃ p : ℕ, p.Prime ∧ d = p ^ (min (a.factorization p) (b.factorization p) + 1) := by
  obtain ⟨p, k, hp, hpd, hpb⟩ : ∃ p k : ℕ, p.Prime ∧ p ^ k ∣ d ∧ ¬ p ^ k ∣ b := by
    by_contra! h
    exact hdb ((Nat.dvd_iff_prime_pow_dvd_dvd b d).2 h)
  have hka : k ≤ a.factorization p :=
    (hp.pow_dvd_iff_le_factorization ha.ne').1 (hpd.trans hda)
  have hkb : b.factorization p < k :=
    lt_of_not_ge (fun h => hpb ((hp.pow_dvd_iff_le_factorization hb.ne').2 h))
  let e := p ^ (b.factorization p + 1)
  have hea : e ∣ a :=
    (hp.pow_dvd_iff_le_factorization ha.ne').2 (hkb.trans_le hka)
  have heb : ¬ e ∣ b := fun h =>
    (Nat.not_succ_le_self _) ((hp.pow_dvd_iff_le_factorization hb.ne').1 h)
  have hed : e ≤ d :=
    Nat.le_of_dvd hd ((Nat.pow_dvd_pow p hkb).trans hpd)
  have hde : d ≤ e := le_of_not_gt fun hlt => heb ((hbelow e hlt).1 hea)
  exact ⟨p, hp, by simpa only [min_eq_right (hkb.le.trans hka)] using le_antisymm hde hed⟩

/-- The smallest divisor on which two positive naturals differ is the first differing
power of some prime, and is bounded by every prime belonging to exactly one support. -/
theorem exists_first_divisor_difference {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hne : n ≠ m) :
    ∃ d : ℕ, 2 ≤ d ∧
      ((d ∣ n ∧ ¬ d ∣ m) ∨ (d ∣ m ∧ ¬ d ∣ n)) ∧
      (∀ e < d, e ∣ n ↔ e ∣ m) ∧
      (∃ p : ℕ, p.Prime ∧ d = p ^ (min (n.factorization p) (m.factorization p) + 1)) ∧
      (∀ q ∈ n.primeFactors ∆ m.primeFactors, d ≤ q) := by
  let differs (e : ℕ) := (e ∣ n ∧ ¬ e ∣ m) ∨ (e ∣ m ∧ ¬ e ∣ n)
  have hex : ∃ e, differs e := by
    by_cases hnm : n ∣ m
    · exact ⟨m, Or.inr ⟨dvd_refl m, fun hmn => hne (Nat.dvd_antisymm hnm hmn)⟩⟩
    · exact ⟨n, Or.inl ⟨dvd_refl n, hnm⟩⟩
  let d := Nat.find hex
  have hd : differs d := Nat.find_spec hex
  have hd₂ : 2 ≤ d := by
    by_contra! h
    interval_cases d <;> simp [differs, hn.ne', hm.ne'] at hd
  have hbelow (e : ℕ) (he : e < d) : e ∣ n ↔ e ∣ m := by
    have h := Nat.find_min hex he
    change ¬ ((e ∣ n ∧ ¬ e ∣ m) ∨ (e ∣ m ∧ ¬ e ∣ n)) at h
    tauto
  refine ⟨d, hd₂, hd, hbelow, ?_, ?_⟩
  · have hd₀ : 0 < d := by omega
    rcases hd with ⟨hdn, hdm⟩ | ⟨hdm, hdn⟩
    · exact first_divisor_eq_prime_power hn hm hd₀ hdn hdm hbelow
    · simpa only [min_comm] using
        first_divisor_eq_prime_power hm hn hd₀ hdm hdn (fun e he => (hbelow e he).symm)
  · intro q hq
    apply Nat.find_min' hex
    rcases Finset.mem_symmDiff.1 hq with ⟨hqn, hqm⟩ | ⟨hqm, hqn⟩
    · exact Or.inl ⟨Nat.dvd_of_mem_primeFactors hqn,
        fun h => hqm ((Nat.prime_of_mem_primeFactors hqn).mem_primeFactors h hm.ne')⟩
    · exact Or.inr ⟨Nat.dvd_of_mem_primeFactors hqm,
        fun h => hqn ((Nat.prime_of_mem_primeFactors hqm).mem_primeFactors h hn.ne')⟩

open Finset ArithmeticFunction OMA.R_OeisA1157_conjecture_R2

theorem compare_sums {s t : Finset ℕ} (w : ℕ → ℚ) (hw : ∀ i, 0 ≤ w i)
    {d : ℕ} (hd : d ∈ s \ t) (ht : ∑ i ∈ t \ s, w i < w d) :
    ∑ i ∈ t, w i < ∑ i ∈ s, w i := by
  have hs := sum_sdiff (inter_subset_left (s₂ := t) : s ∩ t ⊆ s) (f := w)
  have ht' := sum_sdiff (inter_subset_right (s₁ := s) : s ∩ t ⊆ t) (f := w)
  have h1 : s \ (s ∩ t) = s \ t := by ext; simp
  have h2 : t \ (s ∩ t) = t \ s := by ext; simp
  have hle := single_le_sum (f := w) (fun i _ => hw i) hd
  rw [h1] at hs
  rw [h2] at ht'
  linarith

theorem compare_normalized {n m k d : ℕ} (hn : 0 < n) (hm : 0 < m) (hk : 2 ≤ k)
    (hd : d ∣ n) (hdm : ¬d ∣ m)
    (ht : ∑ i ∈ m.divisors \ n.divisors, 1 / (i : ℚ)^k < 1/(d : ℚ)^k) :
    Int.fract ((sigma k m : ℚ) / (m : ℚ)^k) < Int.fract ((sigma k n : ℚ) / (n : ℚ)^k) := by
  have h := compare_sums (fun i => 1 / (i : ℚ)^k) (fun _ => by positivity)
    (mem_sdiff.mpr ⟨Nat.mem_divisors.mpr ⟨hd,hn.ne'⟩,fun h => hdm (Nat.dvd_of_mem_divisors h)⟩) ht
  rw [← ratio_eq_sum k m hm, ← ratio_eq_sum k n hn] at h
  have hf (a : ℕ) (ha : 0 < a) : ⌊(sigma k a : ℚ)/(a : ℚ)^k⌋ = 1 := by
    apply Int.floor_eq_iff.mpr
    norm_num
    exact ratio_bounds k a hk ha
  simpa [Int.fract, hf n hn, hf m hm] using h

/-- A separate cutoff using the number and the smallest size of opposing divisors. -/
theorem sparse_tail {T : Finset ℕ} {d e k : ℕ} (hd : 0 < d) (he : 0 < e)
    (hT : ∀ t∈T, e ≤ t) (hc : T.card * d^k < e^k) :
    ∑ t ∈ T, 1/(t : ℚ)^k < 1/(d : ℚ)^k := by
  calc
    _ ≤ ∑ _t ∈ T, 1/(e : ℚ)^k := by
      apply sum_le_sum
      intro t ht
      apply one_div_le_one_div_of_le (pow_pos (by exact_mod_cast he) _)
      exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hT t ht) _
    _ = (T.card : ℚ)/(e : ℚ)^k := by simp [div_eq_mul_inv]
    _ < _ := by
      rw [div_lt_div_iff₀ (pow_pos (by exact_mod_cast he) _) (pow_pos (by exact_mod_cast hd) _)]
      simpa only [one_mul] using (show (T.card : ℚ) * (d : ℚ)^k < (e : ℚ)^k by exact_mod_cast hc)

open ArithmeticFunction Finset
open scoped symmDiff

/-- A finite reciprocal-power tail over integers excluding multiples of its leading index. -/
def H1 : Prop := ∀ (d k : ℕ) (T : Finset ℕ), 2 ≤ d → d ≤ k →
  (∀ t ∈ T, d < t ∧ ¬d ∣ t) → (∑ t ∈ T, 1 / (t : ℚ)^k) < 1/(d : ℚ)^k

/-- The remaining pairs agree on all divisors up to the prime exponent. The first
asymmetric prime power belongs to `n`, and the opposing divisors are numerous
enough to offset its contribution. -/
def H2 : Prop := ∀ (r n m d : ℕ), r.Prime → 0 < n → 0 < m → n.primeFactors ≠ m.primeFactors →
  r < d → d ∣ n → ¬d ∣ m → (∀ e < d, e ∣ n ↔ e ∣ m) →
  (∃ p : ℕ, p.Prime ∧ d = p^(min (n.factorization p) (m.factorization p)+1)) →
  (∀ q ∈ n.primeFactors ∆ m.primeFactors, d ≤ q) →
  (∀ e : ℕ, 0 < e → (∀ t ∈ m.divisors \ n.divisors, e ≤ t) →
    e^r ≤ (m.divisors \ n.divisors).card * d^r) →
  Int.fract ((sigma r n : ℚ)/(n : ℚ)^r) ≠ Int.fract ((sigma r m : ℚ)/(m : ℚ)^r)

theorem main : H1 → H2 → OMA.R_OeisA1157_conjecture_R2.H2 := by
  intro ht residual r hr n m hn hm hsupport
  have oriented (a b d : ℕ) (ha : 0 < a) (hb : 0 < b) (hs : a.primeFactors ≠ b.primeFactors)
      (hd : 2 ≤ d) (hda : d ∣ a) (hdb : ¬d ∣ b) (hsmall : ∀ e < d, e ∣ a ↔ e ∣ b)
      (hp : ∃ p : ℕ, p.Prime ∧ d = p^(min (a.factorization p) (b.factorization p)+1))
      (hq : ∀ q ∈ a.primeFactors ∆ b.primeFactors, d ≤ q) :
      Int.fract ((sigma r a : ℚ)/(a : ℚ)^r) ≠ Int.fract ((sigma r b : ℚ)/(b : ℚ)^r) := by
    intro heq
    have hexclude : ∀ t ∈ b.divisors \ a.divisors, d < t ∧ ¬ d ∣ t := by
      intro t h
      obtain ⟨hb',ha'⟩ := mem_sdiff.mp h
      have htb := Nat.dvd_of_mem_divisors hb'
      have hta : ¬t ∣ a := fun h => ha' (Nat.mem_divisors.mpr ⟨h,ha.ne'⟩)
      refine ⟨?_, fun h => hdb (h.trans htb)⟩
      rcases lt_trichotomy t d with hlt | he | hgt
      · exact (hta ((hsmall t hlt).2 htb)).elim
      · exact (hdb (he ▸ htb)).elim
      · exact hgt
    have hrd : r < d := by
      by_contra! h
      exact (compare_normalized ha hb hr.two_le hda hdb (ht d r _ hd h hexclude)).ne heq.symm
    apply residual r a b d hr ha hb hs hrd hda hdb hsmall hp hq _ heq
    intro e he hl
    by_contra! hc
    exact (compare_normalized ha hb hr.two_le hda hdb (sparse_tail (by omega) he hl hc)).ne heq.symm
  have hne : n ≠ m := fun he => hsupport (he ▸ rfl)
  obtain ⟨d,hd,hdir,hs,hp,hq⟩ := exists_first_divisor_difference hn hm hne
  rcases hdir with ⟨hl,hr'⟩ | ⟨hl,hr'⟩
  · exact oriented n m d hn hm hsupport hd hl hr' hs hp hq
  · exact Ne.symm (oriented m n d hm hn (Ne.symm hsupport) hd hl hr' (fun e he => (hs e he).symm)
      (by simpa only [min_comm] using hp) (by simpa only [symmDiff_comm m.primeFactors] using hq))

end OMA.R_OeisA1157_conjecture_R2_H2_R2
