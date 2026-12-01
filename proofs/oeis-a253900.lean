-- Adapted from lefttosolve2/open-math-agents#131435 (Apache-2.0); modified.
import OMAStatements.S_oeis_a253900

namespace OMA.R253900

open Finset OMA.S_oeis_a253900

lemma fwd (n m x y : ℕ) (hn : 1 ≤ n) (hm : m + 1 = 4 * n ^ 2) (hy : x ^ 2 + x + n ^ 2 = y * y) :
    ∃ d, 2 * y = 2 * x + 1 + d ∧ m = d * (2 * y + 2 * x + 1) ∧ d < 2 * n ∧ 0 < d := by
  have hn2 : 1 ≤ n ^ 2 := Nat.one_le_pow _ _ hn
  have hxy : x < y := by nlinarith
  obtain ⟨d, hd⟩ : ∃ d, 2 * y = 2 * x + 1 + d := ⟨2 * y - (2 * x + 1), by omega⟩
  have key : m = d * (2 * y + 2 * x + 1) := by
    have hz : (m : ℤ) = d * (2 * y + 2 * x + 1) := by
      have hy' : ((x : ℤ) ^ 2 + x + n ^ 2 = y * y) := by exact_mod_cast hy
      have hd' : (2 * (y : ℤ) = 2 * x + 1 + d) := by exact_mod_cast hd
      have hm' : ((m : ℤ) + 1 = 4 * n ^ 2) := by exact_mod_cast hm
      linear_combination (2 * (y : ℤ) + 2 * x + 1) * hd' + 4 * hy' + hm'
    exact_mod_cast hz
  refine ⟨d, hd, key, ?_, ?_⟩
  · by_contra h
    push_neg at h
    have h2 : 2 * n + 1 ≤ 2 * y + 2 * x + 1 := by omega
    have : 2 * n * (2 * n + 1) ≤ d * (2 * y + 2 * x + 1) := Nat.mul_le_mul h h2
    nlinarith
  · rcases Nat.eq_zero_or_pos d with h | h
    · subst h; simp at key; omega
    · exact h

lemma bwd (n m d e : ℕ) (hn : 1 ≤ n) (hm : m + 1 = 4 * n ^ 2) (he : m = d * e) (hd : d < 2 * n) :
    4 * ((e - d - 2) / 4) + d + 2 = e ∧ 4 * ((e + d) / 4) = e + d ∧
      ((e - d - 2) / 4) ^ 2 + (e - d - 2) / 4 + n ^ 2 = (e + d) / 4 * ((e + d) / 4) ∧
      (e - d - 2) / 4 < n ^ 2 := by
  have hn2 : 1 ≤ n ^ 2 := Nat.one_le_pow _ _ hn
  have hm2 : m % 2 = 1 := by omega
  have hm4 : m % 4 = 3 := by omega
  have hodd : Odd (d * e) := by rw [← he]; exact Nat.odd_iff.mpr hm2
  obtain ⟨hdo, heo⟩ := Nat.odd_mul.mp hodd
  have hd2 : d % 2 = 1 := Nat.odd_iff.mp hdo
  have he2 : e % 2 = 1 := Nat.odd_iff.mp heo
  have hmod : (d % 4) * (e % 4) % 4 = 3 := by rw [← Nat.mul_mod, ← he, hm4]
  have hcase : (d % 4 = 1 ∧ e % 4 = 3) ∨ (d % 4 = 3 ∧ e % 4 = 1) := by
    have h1 : d % 4 = 1 ∨ d % 4 = 3 := by omega
    have h2 : e % 4 = 1 ∨ e % 4 = 3 := by omega
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp [h1, h2] at hmod ⊢
  have hde : d < e := by
    by_contra h
    push_neg at h
    have : d * e ≤ d * d := Nat.mul_le_mul_left _ h
    have h3 : d + 1 ≤ 2 * n := hd
    have : (d + 1) * (d + 1) ≤ 2 * n * (2 * n) := Nat.mul_le_mul h3 h3
    nlinarith
  have hx : 4 * ((e - d - 2) / 4) + d + 2 = e := by omega
  have hy : 4 * ((e + d) / 4) = e + d := by omega
  refine ⟨hx, hy, ?_, ?_⟩
  · set X := (e - d - 2) / 4
    set Y := (e + d) / 4
    have h16 : 16 * (X ^ 2 + X + n ^ 2) = 16 * (Y * Y) := by
      have hx' : (4 * (X : ℤ) + d + 2 = e) := by exact_mod_cast hx
      have hy' : (4 * (Y : ℤ) = e + d) := by exact_mod_cast hy
      have he' : ((m : ℤ) = d * e) := by exact_mod_cast he
      have hm' : ((m : ℤ) + 1 = 4 * n ^ 2) := by exact_mod_cast hm
      have : (16 * ((X : ℤ) ^ 2 + X + n ^ 2) = 16 * (Y * Y)) := by
        linear_combination (4 * (X : ℤ) + 2 + e - d) * hx' - (4 * (Y : ℤ) + e + d) * hy' + 4 * he' - 4 * hm'
      exact_mod_cast this
    omega
  · have hem : e ≤ m := by
      rw [he]
      have : 1 ≤ d := by omega
      nlinarith
    omega

lemma a_eq (n m : ℕ) (hn : 1 ≤ n) (hm : m + 1 = 4 * n ^ 2) :
    a n = (m.divisors.filter (· < 2 * n)).card := by
  unfold a
  apply Finset.card_nbij' (fun x => 2 * Nat.sqrt (x ^ 2 + x + n ^ 2) - 2 * x - 1)
    (fun d => (m / d - d - 2) / 4)
  · intro x hx
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq, Finset.mem_coe,
      Finset.mem_filter, Nat.mem_divisors] at hx ⊢
    obtain ⟨_, y, hy⟩ := hx
    rw [hy, Nat.sqrt_eq]
    obtain ⟨d, hd, key, hlt, hpos⟩ := fwd n m x y hn hm hy
    have : 2 * y - 2 * x - 1 = d := by omega
    rw [this]
    exact ⟨⟨Dvd.intro _ key.symm, by omega⟩, hlt⟩
  · intro d hd
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq, Finset.mem_coe,
      Finset.mem_filter, Nat.mem_divisors] at hd ⊢
    obtain ⟨⟨⟨e, he⟩, hm0⟩, hlt⟩ := hd
    have hdpos : 0 < d := by
      rcases Nat.eq_zero_or_pos d with h | h
      · subst h; simp at he; omega
      · exact h
    rw [he, Nat.mul_div_cancel_left _ hdpos]
    obtain ⟨_, _, hsq, hlt2⟩ := bwd n m d e hn hm he hlt
    exact ⟨by omega, ⟨_, hsq⟩⟩
  · intro x hx
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq, Finset.mem_coe,
      Finset.mem_filter] at hx
    obtain ⟨_, y, hy⟩ := hx
    simp only
    rw [hy, Nat.sqrt_eq]
    obtain ⟨d, hd, key, hlt, hpos⟩ := fwd n m x y hn hm hy
    have : 2 * y - 2 * x - 1 = d := by omega
    rw [this, key, Nat.mul_div_cancel_left _ hpos]
    omega
  · intro d hd
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq, Finset.mem_coe,
      Finset.mem_filter, Nat.mem_divisors] at hd
    obtain ⟨⟨⟨e, he⟩, hm0⟩, hlt⟩ := hd
    have hdpos : 0 < d := by
      rcases Nat.eq_zero_or_pos d with h | h
      · subst h; simp at he; omega
      · exact h
    simp only
    rw [he, Nat.mul_div_cancel_left _ hdpos]
    obtain ⟨hx, hy, hsq, _⟩ := bwd n m d e hn hm he hlt
    rw [hsq, Nat.sqrt_eq]
    omega

lemma card_div (n m : ℕ) (hn : 1 ≤ n) (hm : m + 1 = 4 * n ^ 2) :
    m.divisors.card = 2 * (m.divisors.filter (· < 2 * n)).card := by
  have hn2 : 1 ≤ n ^ 2 := Nat.one_le_pow _ _ hn
  have hm0 : m ≠ 0 := by omega
  rw [← Finset.card_filter_add_card_filter_not (s := m.divisors) (fun d => d < 2 * n)]
  have : (m.divisors.filter (fun d => ¬ d < 2 * n)).card = (m.divisors.filter (· < 2 * n)).card := by
    apply Finset.card_nbij' (fun d => m / d) (fun d => m / d)
    · intro d hd
      simp only [Finset.coe_filter, Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors,
        Set.mem_setOf_eq] at hd ⊢
      obtain ⟨⟨⟨e, he⟩, _⟩, hge⟩ := hd
      have hdpos : 0 < d := by
        rcases Nat.eq_zero_or_pos d with h | h
        · subst h; simp at he; omega
        · exact h
      rw [he, Nat.mul_div_cancel_left _ hdpos]
      refine ⟨⟨Dvd.intro_left _ rfl, by rw [← he]; exact hm0⟩, ?_⟩
      by_contra h
      push_neg at h
      have hne : d ≠ 2 * n := by
        intro h'
        have : m % 2 = 0 := by rw [he, h']; simp [Nat.mul_mod_right, Nat.mul_assoc]
        omega
      have h1 : 2 * n + 1 ≤ d := by omega
      have : (2 * n + 1) * (2 * n) ≤ d * e := Nat.mul_le_mul h1 h
      nlinarith
    · intro d hd
      simp only [Finset.coe_filter, Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors,
        Set.mem_setOf_eq] at hd ⊢
      obtain ⟨⟨⟨e, he⟩, _⟩, hlt⟩ := hd
      have hdpos : 0 < d := by
        rcases Nat.eq_zero_or_pos d with h | h
        · subst h; simp at he; omega
        · exact h
      rw [he, Nat.mul_div_cancel_left _ hdpos]
      refine ⟨⟨Dvd.intro_left _ rfl, by rw [← he]; exact hm0⟩, ?_⟩
      intro h
      have h1 : d + 1 ≤ 2 * n := hlt
      have h2 : e + 1 ≤ 2 * n := h
      have : (d + 1) * (e + 1) ≤ 2 * n * (2 * n) := Nat.mul_le_mul h1 h2
      nlinarith
    · intro d hd
      simp only [Finset.coe_filter, Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors,
        Set.mem_setOf_eq] at hd
      exact Nat.div_div_self hd.1.1 hm0
    · intro d hd
      simp only [Finset.coe_filter, Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors,
        Set.mem_setOf_eq] at hd
      exact Nat.div_div_self hd.1.1 hm0
  omega

lemma fac_dvd (m p : ℕ) (hm0 : m ≠ 0) : (m.factorization p + 1) ∣ m.divisors.card := by
  rw [Nat.card_divisors hm0]
  by_cases hp : p ∈ m.primeFactors
  · exact Finset.dvd_prod_of_mem (fun q => m.factorization q + 1) hp
  · have : m.factorization p = 0 := by
      rw [← Finsupp.notMem_support_iff, Nat.support_factorization]
      exact hp
    rw [this]
    exact one_dvd _

lemma pow2_fac (n m p j : ℕ) (hn : 1 ≤ n) (hm : m + 1 = 4 * n ^ 2) (ha : a n = 2 ^ j) :
    ∃ i, m.factorization p + 1 = 2 ^ i := by
  have hn2 : 1 ≤ n ^ 2 := Nat.one_le_pow _ _ hn
  have hm0 : m ≠ 0 := by omega
  have h1 := fac_dvd m p hm0
  rw [card_div n m hn hm, ← a_eq n m hn hm, ha, ← pow_succ'] at h1
  obtain ⟨i, _, hi⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 h1
  exact ⟨i, hi⟩




def Bad (p e n : ℕ) : Prop :=
  ((p : ℤ) ^ e ∣ 4 * (n : ℤ) ^ 2 - 1) ∧ ¬ ((p : ℤ) ^ (e + 1) ∣ 4 * (n : ℤ) ^ 2 - 1)

def Ex (p e : ℕ) (t : ℤ) : Prop := ((p : ℤ) ^ e ∣ t) ∧ ¬ ((p : ℤ) ^ (e + 1) ∣ t)

def Es (K : ℕ) : Finset ℕ := (range K).filter (fun e => 1 ≤ e ∧ ∀ i ≤ e + 1, 2 ^ i ≠ e + 1)

def LG (p K n : ℕ) : Prop := ∀ e ∈ Es K, ¬ Bad p e n

def modu (L : List (ℕ × ℕ)) : ℕ := (L.map (fun x => x.1 ^ x.2)).prod

def Good (L : List (ℕ × ℕ)) (n : ℕ) : Prop := ∀ x ∈ L, LG x.1 x.2 n

def gl (x : ℕ × ℕ) : ℕ := x.1 ^ x.2 - ∑ e ∈ Es x.2, 2 * (x.1 ^ (x.2 - e) - x.1 ^ (x.2 - e - 1))

def okL : List (ℕ × ℕ) → Prop
  | [] => True
  | x :: L => x.1.Prime ∧ x.1 ≠ 2 ∧ Nat.Coprime (x.1 ^ x.2) (modu L) ∧ okL L

open Classical in
noncomputable instance (p e : ℕ) : DecidablePred (Bad p e) := fun _ => Classical.propDecidable _

open Classical in
noncomputable instance (p e : ℕ) (t : ℤ) : Decidable (Ex p e t) := Classical.propDecidable _

open Classical in
noncomputable instance (p K : ℕ) : DecidablePred (LG p K) := fun _ => Classical.propDecidable _

open Classical in
noncomputable instance (L : List (ℕ × ℕ)) : DecidablePred (Good L) := fun _ => Classical.propDecidable _

lemma mem_Es {K e : ℕ} (h : e ∈ Es K) : 1 ≤ e ∧ e + 1 ≤ K ∧ ∀ i ≤ e + 1, 2 ^ i ≠ e + 1 := by
  simp only [Es, mem_filter, mem_range] at h
  exact ⟨h.2.1, h.1, h.2.2⟩

lemma dvd_plus (q n : ℕ) (hq : q % 2 = 1) : ((q : ℤ) ∣ 2 * n + 1) ↔ n ≡ q / 2 [MOD q] := by
  rw [Nat.modEq_iff_dvd]
  have hq' : (q : ℤ) = 2 * ((q / 2 : ℕ) : ℤ) + 1 := by
    have : q = 2 * (q / 2) + 1 := by omega
    exact_mod_cast this
  set v : ℕ := q / 2
  have hcop : IsCoprime (q : ℤ) 2 := by rw [hq']; exact ⟨1, -(v : ℤ), by ring⟩
  constructor
  · intro h
    have h2 : (q : ℤ) ∣ 2 * ((v : ℤ) - n) := by
      have : 2 * ((v : ℤ) - n) = q - (2 * n + 1) := by rw [hq']; ring
      rw [this]; exact dvd_sub (dvd_refl _) h
    first
      | exact hcop.dvd_of_dvd_mul_left h2
      | exact hcop.dvd_of_dvd_mul_right h2
      | exact hcop.dvd_of_dvd_mul_left (by rw [mul_comm]; exact h2)
      | exact hcop.dvd_of_dvd_mul_right (by rw [mul_comm]; exact h2)
  · intro h
    have : (2 * (n : ℤ) + 1) = q - 2 * ((v : ℤ) - n) := by rw [hq']; ring
    rw [this]; exact dvd_sub (dvd_refl _) (dvd_mul_of_dvd_right h 2)

lemma dvd_minus (q n : ℕ) (hq : q % 2 = 1) : ((q : ℤ) ∣ 2 * n - 1) ↔ n ≡ q / 2 + 1 [MOD q] := by
  rw [Nat.modEq_iff_dvd]
  have hq' : (q : ℤ) = 2 * ((q / 2 : ℕ) : ℤ) + 1 := by
    have : q = 2 * (q / 2) + 1 := by omega
    exact_mod_cast this
  set v : ℕ := q / 2
  have hcop : IsCoprime (q : ℤ) 2 := by rw [hq']; exact ⟨1, -(v : ℤ), by ring⟩
  push_cast
  constructor
  · intro h
    have h2 : (q : ℤ) ∣ 2 * ((v : ℤ) + 1 - n) := by
      have : 2 * ((v : ℤ) + 1 - n) = q - (2 * n - 1) := by rw [hq']; ring
      rw [this]; exact dvd_sub (dvd_refl _) h
    first
      | exact hcop.dvd_of_dvd_mul_left h2
      | exact hcop.dvd_of_dvd_mul_right h2
      | exact hcop.dvd_of_dvd_mul_left (by rw [mul_comm]; exact h2)
      | exact hcop.dvd_of_dvd_mul_right (by rw [mul_comm]; exact h2)
  · intro h
    have : (2 * (n : ℤ) - 1) = q - 2 * ((v : ℤ) + 1 - n) := by rw [hq']; ring
    rw [this]; exact dvd_sub (dvd_refl _) (dvd_mul_of_dvd_right h 2)

lemma count_mod (p K j v : ℕ) (hp : 0 < p) (hj : j ≤ K) :
    ((range (p ^ K)).filter (fun n => n ≡ v [MOD p ^ j])).card = p ^ (K - j) := by
  have hpos : 0 < p ^ j := by positivity
  rw [← Nat.count_eq_card_filter_range, Nat.count_modEq_card _ hpos]
  have : p ^ K % p ^ j = 0 := Nat.mod_eq_zero_of_dvd (pow_dvd_pow p hj)
  rw [this]
  simp only [Nat.not_lt_zero, if_false, add_zero]
  exact Nat.pow_div hj hp

lemma count_dvd_plus (p K j : ℕ) (hp : p % 2 = 1) (hj : j ≤ K) :
    ((range (p ^ K)).filter (fun n : ℕ => ((p : ℤ) ^ j ∣ 2 * n + 1))).card = p ^ (K - j) := by
  have hq : (p ^ j) % 2 = 1 := Nat.odd_iff.mp (Odd.pow (Nat.odd_iff.mpr hp))
  rw [filter_congr (q := fun n => n ≡ p ^ j / 2 [MOD p ^ j])]
  · exact count_mod p K j _ (by omega) hj
  · intro n _
    have := dvd_plus (p ^ j) n hq
    push_cast at this
    exact this

lemma count_dvd_minus (p K j : ℕ) (hp : p % 2 = 1) (hj : j ≤ K) :
    ((range (p ^ K)).filter (fun n : ℕ => ((p : ℤ) ^ j ∣ 2 * n - 1))).card = p ^ (K - j) := by
  have hq : (p ^ j) % 2 = 1 := Nat.odd_iff.mp (Odd.pow (Nat.odd_iff.mpr hp))
  rw [filter_congr (q := fun n => n ≡ p ^ j / 2 + 1 [MOD p ^ j])]
  · exact count_mod p K j _ (by omega) hj
  · intro n _
    have := dvd_minus (p ^ j) n hq
    push_cast at this
    exact this

lemma count_ex_gen (p K e : ℕ) (f : ℕ → ℤ) (he : e + 1 ≤ K)
    (hc : ∀ j ≤ K, ((range (p ^ K)).filter (fun n : ℕ => ((p : ℤ) ^ j ∣ f n))).card = p ^ (K - j)) :
    ((range (p ^ K)).filter (fun n : ℕ => Ex p e (f n))).card = p ^ (K - e) - p ^ (K - e - 1) := by
  classical
  have h1 := hc e (by omega)
  have h2 := hc (e + 1) he
  have h3 := card_filter_add_card_filter_not (s := (range (p ^ K)).filter (fun n : ℕ => ((p : ℤ) ^ e ∣ f n)))
    (fun n : ℕ => ((p : ℤ) ^ (e + 1) ∣ f n))
  rw [filter_filter, filter_filter] at h3
  have e1 : (range (p ^ K)).filter (fun n : ℕ => ((p : ℤ) ^ e ∣ f n) ∧ ((p : ℤ) ^ (e + 1) ∣ f n)) =
      (range (p ^ K)).filter (fun n : ℕ => ((p : ℤ) ^ (e + 1) ∣ f n)) := by
    apply filter_congr
    intro n _
    constructor
    · exact fun h => h.2
    · intro h
      exact ⟨dvd_trans (pow_dvd_pow _ (Nat.le_succ e)) h, h⟩
  rw [e1, h1, h2] at h3
  have e2 : (range (p ^ K)).filter (fun n : ℕ => Ex p e (f n)) =
      (range (p ^ K)).filter (fun n : ℕ => ((p : ℤ) ^ e ∣ f n) ∧ ¬ ((p : ℤ) ^ (e + 1) ∣ f n)) := by
    apply filter_congr
    intro n _
    rfl
  rw [e2]
  have : K - (e + 1) = K - e - 1 := by omega
  rw [this] at h3
  omega

lemma bad_iff (p e n : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (he : 1 ≤ e) :
    Bad p e n ↔ (Ex p e (2 * n - 1) ∨ Ex p e (2 * n + 1)) := by
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hprod : 4 * (n : ℤ) ^ 2 - 1 = (2 * n - 1) * (2 * n + 1) := by ring
  have hnot : ¬ ((p : ℤ) ∣ 2 * n - 1 ∧ (p : ℤ) ∣ 2 * n + 1) := by
    rintro ⟨h1, h2⟩
    have h3 : (p : ℤ) ∣ 2 := by
      have := dvd_sub h2 h1
      have e : (2 * (n : ℤ) + 1) - (2 * n - 1) = 2 := by ring
      rw [e] at this
      exact this
    have h4 : p ∣ 2 := by exact_mod_cast h3
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h4)
  have hpe : ∀ t : ℤ, (p : ℤ) ^ e ∣ t → (p : ℤ) ∣ t := fun t h =>
    dvd_trans (dvd_pow_self _ (by omega)) h
  unfold Bad Ex
  rw [hprod]
  by_cases hA : (p : ℤ) ∣ 2 * n - 1
  · have hB : ¬ (p : ℤ) ∣ 2 * n + 1 := fun h => hnot ⟨hA, h⟩
    have hcop : ∀ k, IsCoprime ((p : ℤ) ^ k) (2 * n + 1) := fun k =>
      ((hpz.coprime_iff_not_dvd).2 hB).pow_left
    have key : ∀ k, (p : ℤ) ^ k ∣ (2 * n - 1) * (2 * n + 1) ↔ (p : ℤ) ^ k ∣ 2 * n - 1 := by
      intro k
      constructor
      · intro h
        first
          | exact (hcop k).dvd_of_dvd_mul_right h
          | exact (hcop k).dvd_of_dvd_mul_left h
      · intro h
        exact dvd_mul_of_dvd_left h _
    rw [key, key]
    constructor
    · intro h; exact Or.inl h
    · rintro (h | h)
      · exact h
      · exact absurd (hpe _ h.1) hB
  · have hcop : ∀ k, IsCoprime ((p : ℤ) ^ k) (2 * n - 1) := fun k =>
      ((hpz.coprime_iff_not_dvd).2 hA).pow_left
    have key : ∀ k, (p : ℤ) ^ k ∣ (2 * n - 1) * (2 * n + 1) ↔ (p : ℤ) ^ k ∣ 2 * n + 1 := by
      intro k
      constructor
      · intro h
        first
          | exact (hcop k).dvd_of_dvd_mul_left h
          | exact (hcop k).dvd_of_dvd_mul_right h
      · intro h
        exact dvd_mul_of_dvd_right h _
    rw [key, key]
    constructor
    · intro h; exact Or.inr h
    · rintro (h | h)
      · exact absurd (hpe _ h.1) hA
      · exact h

lemma count_bad (p K e : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (he1 : 1 ≤ e) (he : e + 1 ≤ K) :
    ((range (p ^ K)).filter (Bad p e)).card = 2 * (p ^ (K - e) - p ^ (K - e - 1)) := by
  classical
  have hodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · exact h
  have hA := count_ex_gen p K e (fun n => 2 * (n : ℤ) - 1) he (fun j hj => count_dvd_minus p K j hodd hj)
  have hB := count_ex_gen p K e (fun n => 2 * (n : ℤ) + 1) he (fun j hj => count_dvd_plus p K j hodd hj)
  have e1 : (range (p ^ K)).filter (Bad p e) =
      (range (p ^ K)).filter (fun n : ℕ => Ex p e (2 * (n : ℤ) - 1)) ∪
        (range (p ^ K)).filter (fun n : ℕ => Ex p e (2 * (n : ℤ) + 1)) := by
    rw [← filter_or]
    apply filter_congr
    intro n _
    exact bad_iff p e n hp hp2 he1
  have hdis : (range (p ^ K)).filter (fun n : ℕ => Ex p e (2 * (n : ℤ) - 1)) ∩
      (range (p ^ K)).filter (fun n : ℕ => Ex p e (2 * (n : ℤ) + 1)) = ∅ := by
    rw [← filter_and]
    apply filter_false_of_mem
    intro n _ h
    have hpz : (p : ℤ) ∣ 2 * n - 1 := dvd_trans (dvd_pow_self _ (by omega)) h.1.1
    have hpz2 : (p : ℤ) ∣ 2 * n + 1 := dvd_trans (dvd_pow_self _ (by omega)) h.2.1
    have h3 : (p : ℤ) ∣ 2 := by
      have := dvd_sub hpz2 hpz
      have e : (2 * (n : ℤ) + 1) - (2 * n - 1) = 2 := by ring
      rw [e] at this
      exact this
    have h4 : p ∣ 2 := by exact_mod_cast h3
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h4)
  have hu := card_union_add_card_inter ((range (p ^ K)).filter (fun n : ℕ => Ex p e (2 * (n : ℤ) - 1)))
    ((range (p ^ K)).filter (fun n : ℕ => Ex p e (2 * (n : ℤ) + 1)))
  rw [hdis, card_empty, add_zero, hA, hB] at hu
  rw [e1, hu]
  ring

lemma count_LG (p K : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
    ((range (p ^ K)).filter (LG p K)).card =
      p ^ K - ∑ e ∈ Es K, 2 * (p ^ (K - e) - p ^ (K - e - 1)) := by
  classical
  have h3 := card_filter_add_card_filter_not (s := range (p ^ K)) (fun n => ∃ e ∈ Es K, Bad p e n)
  have e1 : (range (p ^ K)).filter (fun n => ¬ ∃ e ∈ Es K, Bad p e n) = (range (p ^ K)).filter (LG p K) := by
    apply filter_congr
    intro n _
    unfold LG
    push_neg
    rfl
  have e2 : (range (p ^ K)).filter (fun n => ∃ e ∈ Es K, Bad p e n) =
      (Es K).biUnion (fun e => (range (p ^ K)).filter (Bad p e)) := by
    ext n
    simp only [mem_filter, mem_biUnion]
    constructor
    · rintro ⟨hn, e, he, hb⟩; exact ⟨e, he, hn, hb⟩
    · rintro ⟨e, he, hn, hb⟩; exact ⟨hn, e, he, hb⟩
  have hdisj : ((Es K : Set ℕ)).PairwiseDisjoint (fun e => (range (p ^ K)).filter (Bad p e)) := by
    intro e he e' he' hne
    simp only [Function.onFun]
    rw [disjoint_filter]
    intro n _ hb hb'
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact hb.2 (dvd_trans (pow_dvd_pow _ h) hb'.1)
    · exact hb'.2 (dvd_trans (pow_dvd_pow _ h) hb.1)
  rw [e1, e2, card_biUnion hdisj, card_range] at h3
  have hs : ∑ e ∈ Es K, ((range (p ^ K)).filter (Bad p e)).card =
      ∑ e ∈ Es K, 2 * (p ^ (K - e) - p ^ (K - e - 1)) := by
    apply sum_congr rfl
    intro e he
    obtain ⟨h1, h2, _⟩ := mem_Es he
    exact count_bad p K e hp hp2 h1 h2
  rw [hs] at h3
  omega

lemma bad_mod (p e n M : ℕ) (h : p ^ (e + 1) ∣ M) : Bad p e n ↔ Bad p e (n % M) := by
  have hM : (4 * (n : ℤ) ^ 2 - 1) ≡ 4 * ((n % M : ℕ) : ℤ) ^ 2 - 1 [ZMOD M] := by
    have : (n : ℤ) ≡ ((n % M : ℕ) : ℤ) [ZMOD M] := by
      rw [Int.natCast_mod]; exact (Int.mod_modEq _ _).symm
    exact ((this.pow 2).mul_left 4).sub_right 1
  have h1 : ∀ k, k ≤ e + 1 → (((p : ℤ) ^ k ∣ 4 * (n : ℤ) ^ 2 - 1) ↔ ((p : ℤ) ^ k ∣ 4 * ((n % M : ℕ) : ℤ) ^ 2 - 1)) := by
    intro k hk
    have hd : ((p : ℤ) ^ k) ∣ (M : ℤ) := by
      have : p ^ k ∣ M := dvd_trans (pow_dvd_pow p hk) h
      exact_mod_cast this
    have := hM.of_dvd hd
    unfold Int.ModEq at this
    rw [Int.dvd_iff_emod_eq_zero, Int.dvd_iff_emod_eq_zero, this]
  unfold Bad
  rw [h1 e (by omega), h1 (e + 1) le_rfl]

lemma LG_mod (p K n M : ℕ) (h : p ^ K ∣ M) : LG p K n ↔ LG p K (n % M) := by
  unfold LG
  constructor
  · intro H e he
    obtain ⟨_, h2, _⟩ := mem_Es he
    rw [← bad_mod p e n M (dvd_trans (pow_dvd_pow p h2) h)]
    exact H e he
  · intro H e he
    obtain ⟨_, h2, _⟩ := mem_Es he
    rw [bad_mod p e n M (dvd_trans (pow_dvd_pow p h2) h)]
    exact H e he

lemma good_mod (L : List (ℕ × ℕ)) (n : ℕ) : Good L n ↔ Good L (n % modu L) := by
  unfold Good
  constructor
  · intro H x hx
    have hd : x.1 ^ x.2 ∣ modu L := List.dvd_prod (List.mem_map_of_mem hx)
    rw [← LG_mod x.1 x.2 n (modu L) hd]
    exact H x hx
  · intro H x hx
    have hd : x.1 ^ x.2 ∣ modu L := List.dvd_prod (List.mem_map_of_mem hx)
    rw [LG_mod x.1 x.2 n (modu L) hd]
    exact H x hx

lemma crt2 (A B : ℕ) (hA : 0 < A) (hB : 0 < B) (co : A.Coprime B) (P Q : ℕ → Prop)
    [DecidablePred P] [DecidablePred Q]
    (hP : ∀ n, P n ↔ P (n % A)) (hQ : ∀ n, Q n ↔ Q (n % B)) :
    ((range (A * B)).filter (fun n => P n ∧ Q n)).card =
      ((range A).filter P).card * ((range B).filter Q).card := by
  rw [← card_product]
  apply card_nbij' (fun n => (n % A, n % B)) (fun x => (Nat.chineseRemainder co x.1 x.2 : ℕ))
  · intro n hn
    simp only [coe_filter, mem_range, Set.mem_setOf_eq, coe_product, Set.mem_prod] at hn ⊢
    exact ⟨⟨Nat.mod_lt _ hA, (hP n).1 hn.2.1⟩, ⟨Nat.mod_lt _ hB, (hQ n).1 hn.2.2⟩⟩
  · intro x hx
    simp only [coe_filter, mem_range, Set.mem_setOf_eq, coe_product, Set.mem_prod] at hx ⊢
    obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := hx
    have hc := (Nat.chineseRemainder co x.1 x.2).prop
    refine ⟨Nat.chineseRemainder_lt_mul co _ _ (by omega) (by omega), ?_, ?_⟩
    · rw [hP, hc.1, Nat.mod_eq_of_lt h1]; exact h2
    · rw [hQ, hc.2, Nat.mod_eq_of_lt h3]; exact h4
  · intro n hn
    simp only [coe_filter, mem_range, Set.mem_setOf_eq] at hn
    have hu := Nat.chineseRemainder_modEq_unique co (Nat.mod_modEq n A).symm (Nat.mod_modEq n B).symm
    have hlt := Nat.chineseRemainder_lt_mul co (n % A) (n % B) (by omega) (by omega)
    simp only
    unfold Nat.ModEq at hu
    rw [Nat.mod_eq_of_lt hn.1, Nat.mod_eq_of_lt hlt] at hu
    exact hu.symm
  · intro x hx
    simp only [coe_product, Set.mem_prod, coe_filter, mem_range, Set.mem_setOf_eq] at hx
    have hc := (Nat.chineseRemainder co x.1 x.2).prop
    simp only
    unfold Nat.ModEq at hc
    rw [hc.1, hc.2, Nat.mod_eq_of_lt hx.1.1, Nat.mod_eq_of_lt hx.2.1]

lemma modu_pos : ∀ L : List (ℕ × ℕ), okL L → 0 < modu L
  | [] => fun _ => by simp [modu]
  | x :: L => fun h => by
    obtain ⟨hp, _, _, hL⟩ := h
    have : modu (x :: L) = x.1 ^ x.2 * modu L := by simp [modu]
    rw [this]
    exact Nat.mul_pos (pow_pos hp.pos _) (modu_pos L hL)

theorem count_good : ∀ L : List (ℕ × ℕ), okL L →
    ((range (modu L)).filter (Good L)).card = (L.map gl).prod
  | [] => fun _ => by
    simp only [modu, List.map_nil, List.prod_nil]
    rw [range_one, filter_singleton]
    simp [Good]
  | x :: L => fun h => by
    obtain ⟨hp, hp2, hco, hL⟩ := h
    have hm : modu (x :: L) = x.1 ^ x.2 * modu L := by simp [modu]
    rw [hm]
    have hfg : (range (x.1 ^ x.2 * modu L)).filter (Good (x :: L)) =
        (range (x.1 ^ x.2 * modu L)).filter (fun n => LG x.1 x.2 n ∧ Good L n) := by
      apply filter_congr
      intro n _
      simp [Good]
    rw [hfg, crt2 _ _ (pow_pos hp.pos _) (modu_pos L hL) hco (LG x.1 x.2) (Good L)
      (fun n => LG_mod x.1 x.2 n _ dvd_rfl) (fun n => good_mod L n),
      count_LG x.1 x.2 hp hp2, count_good L hL]
    simp [gl]

lemma per_count (M t : ℕ) (G : ℕ → Prop) [DecidablePred G] (hG : ∀ n, G n ↔ G (n % M)) :
    ((range (M * t)).filter G).card = t * ((range M).filter G).card := by
  induction t with
  | zero => simp
  | succ t ih =>
    have e1 : M * (t + 1) = M * t + M := by ring
    rw [e1, range_add, filter_union]
    have hdis : (range (M * t)).filter G ∩ ((range M).map (addLeftEmbedding (M * t))).filter G = ∅ := by
      rw [← filter_inter_distrib]
      apply filter_false_of_mem
      intro n hn _
      simp only [mem_inter, mem_range, mem_map, addLeftEmbedding_apply] at hn
      obtain ⟨h1, r, _, hr⟩ := hn
      omega
    have hu := card_union_add_card_inter ((range (M * t)).filter G)
      (((range M).map (addLeftEmbedding (M * t))).filter G)
    rw [hdis, card_empty, add_zero] at hu
    rw [hu, ih, filter_map, card_map]
    have e2 : (range M).filter (G ∘ (addLeftEmbedding (M * t))) = (range M).filter G := by
      apply filter_congr
      intro r _
      simp only [Function.comp, addLeftEmbedding_apply]
      rw [hG (M * t + r), hG r, Nat.mul_add_mod]
    rw [e2]
    ring


def L0 : List (ℕ × ℕ) := [(3, 15), (5, 7), (7, 7), (11, 7), (13, 7), (17, 3), (19, 3), (23, 3), (29, 3), (31, 3), (37, 3), (41, 3), (43, 3), (47, 3), (53, 3), (59, 3), (61, 3), (67, 3), (71, 3), (73, 3), (79, 3), (83, 3), (89, 3), (97, 3), (101, 3), (103, 3), (107, 3), (109, 3), (113, 3), (127, 3), (131, 3), (137, 3), (139, 3), (149, 3), (151, 3), (157, 3), (163, 3), (167, 3), (173, 3), (179, 3), (181, 3), (191, 3), (193, 3), (197, 3), (199, 3), (211, 3), (223, 3), (227, 3), (229, 3), (233, 3), (239, 3), (241, 3), (251, 3), (257, 3), (263, 3), (269, 3), (271, 3), (277, 3), (281, 3), (283, 3), (293, 3), (307, 3), (311, 3), (313, 3), (317, 3)]

lemma okL_prime : ∀ L : List (ℕ × ℕ), okL L → ∀ x ∈ L, x.1.Prime
  | [] => fun _ x hx => by simp at hx
  | y :: L => fun h x hx => by
    obtain ⟨hp, _, _, hL⟩ := h
    rcases List.mem_cons.mp hx with h' | h'
    · rw [h']; exact hp
    · exact okL_prime L hL x h'

lemma good_of_pow2 (L : List (ℕ × ℕ)) (hL : okL L) (n : ℕ) (hn : 1 ≤ n) (j : ℕ) (ha : a n = 2 ^ j) :
    Good L n := by
  intro x hx e he hb
  have hp := okL_prime L hL x hx
  have hn2 : 1 ≤ n ^ 2 := Nat.one_le_pow _ _ hn
  obtain ⟨m, hm⟩ : ∃ m, m + 1 = 4 * n ^ 2 := ⟨4 * n ^ 2 - 1, by omega⟩
  have hm0 : m ≠ 0 := by omega
  obtain ⟨i, hi⟩ := pow2_fac n m x.1 j hn hm ha
  have hmz : (m : ℤ) = 4 * (n : ℤ) ^ 2 - 1 := by
    have : ((m : ℤ) + 1 = 4 * (n : ℤ) ^ 2) := by exact_mod_cast hm
    linarith
  have h1 : x.1 ^ e ∣ m := by
    have : ((x.1 ^ e : ℕ) : ℤ) ∣ (m : ℤ) := by rw [hmz]; push_cast; exact hb.1
    exact_mod_cast this
  have h2 : ¬ x.1 ^ (e + 1) ∣ m := by
    intro h
    apply hb.2
    have : ((x.1 ^ (e + 1) : ℕ) : ℤ) ∣ (m : ℤ) := by exact_mod_cast h
    rw [hmz] at this; push_cast at this; exact this
  have hf1 := (hp.pow_dvd_iff_le_factorization hm0).mp h1
  have hf2 : ¬ e + 1 ≤ m.factorization x.1 := fun h => h2 ((hp.pow_dvd_iff_le_factorization hm0).mpr h)
  have hfe : m.factorization x.1 = e := by omega
  rw [hfe] at hi
  obtain ⟨_, _, hE⟩ := mem_Es he
  have hile : i ≤ e + 1 := by
    have := Nat.lt_two_pow_self (n := i)
    omega
  exact hE i hile hi.symm

lemma powCount_le (L : List (ℕ × ℕ)) (hL : okL L) (N : ℕ) :
    powCount N ≤ ((range (N + 1)).filter (Good L)).card := by
  unfold powCount
  apply card_le_card
  intro n hn
  simp only [mem_filter, mem_Icc, mem_range] at hn ⊢
  obtain ⟨⟨h1, h2⟩, j, _, hj⟩ := hn
  exact ⟨by omega, good_of_pow2 L hL n h1 j hj⟩

lemma count_Mt (L : List (ℕ × ℕ)) (hL : okL L) (t : ℕ) :
    ((range (modu L * t + 1)).filter (Good L)).card ≤ t * (L.map gl).prod + 1 := by
  rw [range_add_one, filter_insert]
  have hper := per_count (modu L) t (Good L) (fun n => good_mod L n)
  rw [count_good L hL] at hper
  split_ifs
  · calc _ ≤ ((range (modu L * t)).filter (Good L)).card + 1 := card_insert_le _ _
      _ = _ := by rw [hper]
  · rw [hper]; omega

theorem okL0 : okL L0 := by
  simp only [L0, okL, modu, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
  norm_num

theorem num0 : 1000 * (L0.map gl).prod < 703 * modu L0 := by
  decide

theorem disproof0 : ¬ (∃ p : ℝ, Filter.Tendsto (fun N : ℕ => (powCount N : ℝ) / (N : ℝ)) Filter.atTop (nhds p) ∧
      (703 / 1000 : ℝ) < p ∧ p < 705 / 1000) := by
  rintro ⟨p, hlim, hp1, -⟩
  have hL := okL0
  have hnum := num0
  have hM : 0 < modu L0 := modu_pos L0 hL
  have hev := hlim.eventually (lt_mem_nhds hp1)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N0, hN0⟩ := hev
  have hNt : N0 ≤ modu L0 * (N0 + 1000) := by nlinarith
  have h1 := hN0 (modu L0 * (N0 + 1000)) hNt
  have h2 : powCount (modu L0 * (N0 + 1000)) ≤ (N0 + 1000) * (L0.map gl).prod + 1 :=
    le_trans (powCount_le L0 hL _) (count_Mt L0 hL _)
  have hpos : (0 : ℝ) < ((modu L0 * (N0 + 1000) : ℕ) : ℝ) := by
    have : 0 < modu L0 * (N0 + 1000) := Nat.mul_pos hM (by omega)
    exact_mod_cast this
  rw [lt_div_iff₀ hpos] at h1
  have h3 : (703 : ℝ) * ((modu L0 * (N0 + 1000) : ℕ) : ℝ) <
      1000 * ((powCount (modu L0 * (N0 + 1000)) : ℕ) : ℝ) := by linarith
  have h4 : 703 * (modu L0 * (N0 + 1000)) < 1000 * powCount (modu L0 * (N0 + 1000)) := by
    exact_mod_cast h3
  have h5 : (1000 * (L0.map gl).prod + 1) * (N0 + 1000) ≤ 703 * modu L0 * (N0 + 1000) :=
    Nat.mul_le_mul_right _ hnum
  generalize powCount (modu L0 * (N0 + 1000)) = P at h2 h4
  generalize modu L0 = M at h2 h4 h5
  generalize (L0.map gl).prod = c at h2 h4 h5
  nlinarith

end OMA.R253900

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a253900.main) := by
  exact OMA.R253900.disproof0
