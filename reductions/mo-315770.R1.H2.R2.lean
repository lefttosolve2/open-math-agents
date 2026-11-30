import OMAReductions.R_mo_315770_R1
import Mathlib
-- Reduction mo-315770.R1.H2.R2 of step mo-315770.R1.H2
-- Credit: @jangsa (thin-factor bound, PR #153709), @lb7932 (unique witness lemma, PR #118085)
/-!
# MathOverflow 315770, step R1.H2: size, thin factors and a big prime power witness

Write `S(n)` for the sum of `1/(d+1)` and `R(n)` for the sum of `1/d` over the divisors `d` of `n`.
Proved here, for `n` not a prime power with `S(n)` an integer `z`:
* Size: `S(n) > 0`, so `S(n) ≥ 1`.
* Thin factor (after jangsa, #153709): for coprime `n = m t`, `t > 1`, the sum satisfies
  `S(m) < S(n) < S(m) + R(m) (R(t) - 1)`. If `R(m) (R(t) - 1) ≤ ⌊S(m)⌋ + 1 - S(m)`, then `S(n)` lies
  strictly between two consecutive integers.
* Big prime power witness (new; generalizes Bewersdorff's lemma, the case `D = n`): if `D ∣ n`,
  `p^a ∣ D + 1`, `p^a ≥ n / D` and `(p^a)^2 > n + 1`, then `p^a` divides no other `e + 1`, `e ∣ n`.
  With `e = g e'`, `D = g D'`, `g = gcd(e, D)`: `e' ≤ n / D` and `p^a ∣ e' - D'`; `e' > D'` gives
  `p^a < n / D`, and `e' < D'` gives `(p^a - 1)(p^a + 1) ≤ n`. Then `S(n)` is not an integer by
  lb7932's `not_int_of_witness` (#118085).
Open, split by the parity of `n`: the residue where all three tools fail. Tested: up to `10^8`
it has exactly 24 members, all minimal crossings (every proper coprime piece has `S < 1`):
21573, 71422, 73695, 91102, 128018, 130174, 223095, 251985, 350895, 475251, 476835, 607046,
899294, 4351334, 19407146, 33128458, 33785422, 36001834, 39986474, 56835099, 82711798,
88170478, 92772465, 93626385. On each one some prime has a unique maximal valuation among the
`d + 1`, so `S(n)` is not an integer there. No integer `S(n)` exists for `n ≤ 10^7` (a unique
maximal valuation exists for every `n ≤ 10^7`).
-/

namespace OMA.R_mo_315770_R1_H2_R2

/-- Odd `n` in the residue. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → Odd n → (∀ p k : ℕ, p.Prime → n ≠ p ^ k) →
    let S := fun m : ℕ => ∑ d ∈ m.divisors, (1 : ℚ) / ((d : ℚ) + 1)
    let R := fun m : ℕ => ∑ d ∈ m.divisors, (1 : ℚ) / (d : ℚ)
    1 ≤ S n →
    (∀ m t : ℕ, 0 < m → 1 < t → m.Coprime t → n = m * t →
      (⌊S m⌋ : ℚ) + 1 - S m < R m * (R t - 1)) →
    (∀ D ∈ n.divisors, ∀ p a : ℕ, p.Prime → p ^ a ∣ D + 1 → n / D ≤ p ^ a →
      p ^ a * p ^ a ≤ n + 1) →
    ∀ z : ℤ, S n ≠ z

/-- Even `n` in the residue. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → Even n → (∀ p k : ℕ, p.Prime → n ≠ p ^ k) →
    let S := fun m : ℕ => ∑ d ∈ m.divisors, (1 : ℚ) / ((d : ℚ) + 1)
    let R := fun m : ℕ => ∑ d ∈ m.divisors, (1 : ℚ) / (d : ℚ)
    1 ≤ S n →
    (∀ m t : ℕ, 0 < m → 1 < t → m.Coprime t → n = m * t →
      (⌊S m⌋ : ℚ) + 1 - S m < R m * (R t - 1)) →
    (∀ D ∈ n.divisors, ∀ p a : ℕ, p.Prime → p ^ a ∣ D + 1 → n / D ≤ p ^ a →
      p ^ a * p ^ a ≤ n + 1) →
    ∀ z : ℤ, S n ≠ z

-- Credit: jangsa, PR #153709 (coprime_split, tail_bounds).

open Finset in
lemma coprime_split {m n : ℕ} (hc : m.Coprime n) :
    ((m * n).divisors.sum (fun d => (1 : ℚ) / ((d : ℚ) + 1))) = ∑ d ∈ m.divisors, ∑ e ∈ n.divisors, (1 : ℚ) / ((d : ℚ) * e + 1) := by
  rw [Nat.divisors_mul, Finset.mul_def, Finset.sum_image hc.mul_injOn_divisors, Finset.sum_product]
  simp only [Nat.cast_mul]

open Finset in
lemma tail_bounds {m n : ℕ} (hm : 0 < m) (hn : 1 < n) (hc : m.Coprime n) :
    0 < ((m * n).divisors.sum (fun d => (1 : ℚ) / ((d : ℚ) + 1))) - (m.divisors.sum (fun d => (1 : ℚ) / ((d : ℚ) + 1))) ∧
    ((m * n).divisors.sum (fun d => (1 : ℚ) / ((d : ℚ) + 1))) - (m.divisors.sum (fun d => (1 : ℚ) / ((d : ℚ) + 1))) < (m.divisors.sum (fun d => (1 : ℚ) / (d : ℚ))) * ((n.divisors.sum (fun d => (1 : ℚ) / (d : ℚ))) - 1) := by
  let T (d e : ℕ) : ℚ := 1 / ((d : ℚ) * e + 1)
  let U (d e : ℕ) : ℚ := (1 / (d : ℚ)) * (1 / (e : ℚ))
  have hnm : 1 ∈ n.divisors := Nat.one_mem_divisors.mpr (by omega)
  have hother : n ∈ n.divisors.erase 1 := mem_erase.mpr ⟨by omega, Nat.mem_divisors_self _ (by omega)⟩
  have hmiddle : 1 ∈ m.divisors := Nat.one_mem_divisors.mpr hm.ne'
  have hsplit : ((m * n).divisors.sum (fun d => (1 : ℚ) / ((d : ℚ) + 1))) - (m.divisors.sum (fun d => (1 : ℚ) / ((d : ℚ) + 1))) =
      ∑ d ∈ m.divisors, ∑ e ∈ n.divisors.erase 1, T d e := by
    rw [coprime_split hc, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro d _
    rw [← Finset.sum_erase_add _ _ hnm]
    simp [T]
  have hval : (m.divisors.sum (fun d => (1 : ℚ) / (d : ℚ))) * ((n.divisors.sum (fun d => (1 : ℚ) / (d : ℚ))) - 1) =
      ∑ d ∈ m.divisors, ∑ e ∈ n.divisors.erase 1, U d e := by
    have hn' : (n.divisors.sum (fun d => (1 : ℚ) / (d : ℚ))) - 1 = ∑ e ∈ n.divisors.erase 1, (1 : ℚ) / (e : ℚ) := by
      rw [← Finset.sum_erase_add _ _ hnm]
      simp
    rw [hn', Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro d _
    rw [Finset.mul_sum]
  rw [hsplit, hval]
  constructor
  · apply lt_of_lt_of_le ?_ (Finset.single_le_sum (fun i _ => Finset.sum_nonneg (fun j _ => by positivity)) hmiddle)
    apply lt_of_lt_of_le (show 0 < T 1 n by positivity)
    exact Finset.single_le_sum (fun j _ => by positivity) hother
  · apply Finset.sum_lt_sum_of_nonempty (⟨1, hmiddle⟩)
    intro d hd
    apply Finset.sum_lt_sum_of_nonempty (⟨n, hother⟩)
    intro e he
    have hdpos : (0 : ℚ) < d := by exact_mod_cast Nat.pos_of_mem_divisors hd
    have hepos : (0 : ℚ) < e := by exact_mod_cast Nat.pos_of_mem_divisors (mem_of_mem_erase he)
    dsimp [T, U]
    rw [div_mul_div_comm, one_mul]
    exact one_div_lt_one_div_of_lt (mul_pos hdpos hepos) (by linarith)

-- Credit: lb7932, PR #118085 (prime_pow_dvd_lcm, not_dvd_lcm, not_int_of_witness).

theorem prime_pow_dvd_lcm {p a m k : ℕ} (hp : p.Prime) (hm : m ≠ 0) (hk : k ≠ 0)
    (h : p ^ a ∣ Nat.lcm m k) : p ^ a ∣ m ∨ p ^ a ∣ k := by
  rw [hp.pow_dvd_iff_le_factorization (Nat.lcm_ne_zero hm hk), Nat.factorization_lcm hm hk,
    Finsupp.sup_apply, le_sup_iff] at h
  rcases h with h | h
  · exact Or.inl ((hp.pow_dvd_iff_le_factorization hm).2 h)
  · exact Or.inr ((hp.pow_dvd_iff_le_factorization hk).2 h)

theorem not_dvd_lcm {p a : ℕ} (hp : p.Prime) (ha : 0 < a) (s : Finset ℕ)
    (hs : ∀ d ∈ s, ¬ p ^ a ∣ d + 1) :
    ¬ p ^ a ∣ s.lcm (fun d => d + 1) ∧ s.lcm (fun d => d + 1) ≠ 0 := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.lcm_empty]
    refine ⟨fun h => ?_, one_ne_zero⟩
    have h1 := Nat.le_of_dvd one_pos h
    have h2 : p ≤ p ^ a := Nat.le_self_pow ha.ne' p
    have := hp.two_le
    omega
  | insert x s hx ih =>
    obtain ⟨h1, h2⟩ := ih (fun d hd => hs d (Finset.mem_insert_of_mem hd))
    have hx' := hs x (Finset.mem_insert_self x s)
    rw [Finset.lcm_insert]
    change ¬ p ^ a ∣ Nat.lcm (x + 1) _ ∧ Nat.lcm (x + 1) _ ≠ 0
    refine ⟨fun h => ?_, Nat.lcm_ne_zero (by omega) h2⟩
    rcases prime_pow_dvd_lcm hp (by omega) h2 h with h | h
    · exact hx' h
    · exact h1 h

/-- Key lemma: a prime power dividing exactly one of the denominators `d + 1` makes the
divisor sum non-integral. With `B` the lcm of the other `d + 1`, `p^a ∤ B`. If the sum were an
integer `z`, then `B = (d₀ + 1)(z B - A)` with `A = ∑ B/(d+1)`, so `p^a ∣ B`. -/
theorem not_int_of_witness :
    ∀ n : ℕ, 0 < n → ∀ d₀ ∈ n.divisors, ∀ p a : ℕ, p.Prime → p ^ a ∣ d₀ + 1 →
      (∀ d ∈ n.divisors, d ≠ d₀ → ¬ p ^ a ∣ d + 1) →
      ∀ z : ℤ, ∑ d ∈ n.divisors, (1 : ℚ) / ((d : ℚ) + 1) ≠ z := by
  intro n hn d₀ hd₀ p a hp hdvd huniq z hz
  have hsplit : ∑ d ∈ n.divisors, (1 : ℚ) / ((d : ℚ) + 1) =
      1 / ((d₀ : ℚ) + 1) + ∑ d ∈ n.divisors.erase d₀, (1 : ℚ) / ((d : ℚ) + 1) :=
    (Finset.add_sum_erase _ _ hd₀).symm
  by_cases hn1 : n = 1
  · subst hn1
    simp only [Nat.divisors_one, Finset.sum_singleton, Nat.cast_one] at hz
    have h2 : (2 : ℚ) * z = 1 := by linarith
    have h3 : (2 : ℤ) * z = 1 := by exact_mod_cast h2
    omega
  have ha : 0 < a := by
    rcases Nat.eq_zero_or_pos a with rfl | h
    · exfalso
      by_cases h1 : d₀ = 1
      · exact huniq n (Nat.mem_divisors_self n hn.ne') (by omega) (by simp)
      · exact huniq 1 (Nat.mem_divisors.2 ⟨one_dvd n, hn.ne'⟩) (Ne.symm h1) (by simp)
    · exact h
  set T := n.divisors.erase d₀ with hT
  have hTs : ∀ d ∈ T, ¬ p ^ a ∣ d + 1 := fun d hd =>
    huniq d (Finset.mem_of_mem_erase hd) (Finset.ne_of_mem_erase hd)
  obtain ⟨hB, hB0⟩ := not_dvd_lcm hp ha T hTs
  set B := T.lcm (fun d => d + 1) with hBdef
  have hdivB : ∀ d ∈ T, d + 1 ∣ B := fun d hd => Finset.dvd_lcm (f := fun d => d + 1) hd
  have hA : (B : ℚ) * ∑ d ∈ T, (1 : ℚ) / ((d : ℚ) + 1) = ((∑ d ∈ T, B / (d + 1) : ℕ) : ℚ) := by
    rw [Finset.mul_sum, Nat.cast_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [Nat.cast_div (hdivB d hd) (by positivity)]
    push_cast
    ring
  set A := ∑ d ∈ T, B / (d + 1) with hAdef
  have hd₀q : (0 : ℚ) < (d₀ : ℚ) + 1 := by positivity
  have hq : (B : ℚ) = ((d₀ : ℚ) + 1) * ((z : ℚ) * B - A) := by
    rw [hsplit] at hz
    have e : (z : ℚ) * B = B / ((d₀ : ℚ) + 1) + A := by
      rw [← hz, add_mul, ← hA]
      ring
    rw [e]
    field_simp
    ring
  have hqZ : (B : ℤ) = ((d₀ : ℤ) + 1) * (z * B - A) := by exact_mod_cast hq
  have hdvdZ : ((p ^ a : ℕ) : ℤ) ∣ (B : ℤ) := by
    rw [hqZ]
    exact Dvd.dvd.mul_right (by exact_mod_cast hdvd) _
  exact hB (Int.natCast_dvd_natCast.1 hdvdZ)

/-- If `q ∣ D + 1`, `n / D ≤ q` and `q * q > n + 1`, then `D` is the only divisor `e` of `n`
with `q ∣ e + 1`. -/
theorem no_clash (n D q e : ℕ) (hn : 0 < n) (hD : D ∣ n) (hqD : q ∣ D + 1) (hqc : n / D ≤ q)
    (hq2 : n + 1 < q * q) (he : e ∣ n) (hqe : q ∣ e + 1) : e = D := by
  obtain ⟨c, hc⟩ := hD
  have hD0 : 0 < D := Nat.pos_of_ne_zero (by rintro rfl; simp at hc; omega)
  have hc0 : 0 < c := Nat.pos_of_ne_zero (by rintro rfl; simp at hc; omega)
  have hcq : c ≤ q := by
    rw [hc, Nat.mul_div_cancel_left c hD0] at hqc
    exact hqc
  have he0 : 0 < e := Nat.pos_of_dvd_of_pos he hn
  have hg0 : 0 < Nat.gcd e D := Nat.gcd_pos_of_pos_left D he0
  have hcop : Nat.Coprime (e / Nat.gcd e D) (D / Nat.gcd e D) := Nat.coprime_div_gcd_div_gcd hg0
  have he' : e = Nat.gcd e D * (e / Nat.gcd e D) :=
    (Nat.mul_div_cancel' (Nat.gcd_dvd_left e D)).symm
  have hD' : D = Nat.gcd e D * (D / Nat.gcd e D) :=
    (Nat.mul_div_cancel' (Nat.gcd_dvd_right e D)).symm
  have hqg : Nat.Coprime q (Nat.gcd e D) := by
    have h1 : Nat.gcd q (Nat.gcd e D) ∣ D + 1 := (Nat.gcd_dvd_left _ _).trans hqD
    have h2 : Nat.gcd q (Nat.gcd e D) ∣ D :=
      (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right e D)
    have h3 := (Nat.dvd_add_right h2).1 h1
    exact Nat.dvd_one.1 h3
  generalize Nat.gcd e D = g at hg0 hcop he' hD' hqg
  generalize e / g = x at hcop he'
  generalize D / g = y at hcop hD'
  subst he' hD'
  have hxc : x ∣ c := by
    have h1 : g * x ∣ g * (y * c) := by rw [← mul_assoc]; rw [← hc]; exact he
    have h2 := Nat.dvd_of_mul_dvd_mul_left hg0 h1
    exact hcop.dvd_of_dvd_mul_left h2
  have hxc' : x ≤ c := Nat.le_of_dvd hc0 hxc
  have hx0 : 0 < x := Nat.pos_of_ne_zero (by rintro rfl; simp at he0)
  have hy0 : 0 < y := Nat.pos_of_ne_zero (by rintro rfl; simp at hD0)
  have hqZ : (q : ℤ) ∣ (x : ℤ) - y := by
    have h1 : (q : ℤ) ∣ ((g * x + 1 : ℕ) : ℤ) - ((g * y + 1 : ℕ) : ℤ) :=
      dvd_sub (Int.natCast_dvd_natCast.2 hqe) (Int.natCast_dvd_natCast.2 hqD)
    have h2 : ((g * x + 1 : ℕ) : ℤ) - ((g * y + 1 : ℕ) : ℤ) = ((x : ℤ) - y) * g := by
      push_cast; ring
    rw [h2] at h1
    exact (Nat.isCoprime_iff_coprime.2 hqg).dvd_of_dvd_mul_right h1
  rcases lt_trichotomy x y with hlt | heq | hgt
  · exfalso
    have hq1 : (q : ℤ) ≤ (y : ℤ) - x := Int.le_of_dvd (by omega) (dvd_sub_comm.1 hqZ)
    have hqy : q + 1 ≤ y := by omega
    have hqe' : q ≤ g * x + 1 := Nat.le_of_dvd (by omega) hqe
    have hqe2 : q ≤ g * c + 1 := le_trans hqe' (by have := Nat.mul_le_mul_left g hxc'; omega)
    obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by
      rcases q with _ | q
      · simp at hq2
      · simp⟩
    have h3 : r * (r + 2) ≤ (g * c) * y := Nat.mul_le_mul (by omega) (by omega)
    have h4 : (g * c) * y = n := by rw [hc]; ring
    rw [h4] at h3
    clear h4 hqe2 hqe' hqy hq1 hc hqZ hxc hcop hqg hqe hqD hcq hqc
    nlinarith
  · rw [heq]
  · exfalso
    have hq1 : (q : ℤ) ≤ (x : ℤ) - y := Int.le_of_dvd (by omega) hqZ
    omega

/-- The sum is not an integer when a prime power `p ^ a ∣ D + 1` with `D ∣ n`,
`n / D ≤ p ^ a` and `(p ^ a) ^ 2 > n + 1`. -/
theorem not_int_of_big_pp (n D p a : ℕ) (hn : 0 < n) (hD : D ∣ n) (hp : p.Prime)
    (hqD : p ^ a ∣ D + 1) (hqc : n / D ≤ p ^ a) (hq2 : n + 1 < p ^ a * p ^ a) (z : ℤ) :
    ∑ d ∈ n.divisors, (1 : ℚ) / ((d : ℚ) + 1) ≠ z :=
  not_int_of_witness n hn D (Nat.mem_divisors.2 ⟨hD, hn.ne'⟩) p a hp hqD
    (fun d hd hne h => hne (no_clash n D (p ^ a) d hn hD hqD hqc hq2
      (Nat.dvd_of_mem_divisors hd) h)) z

theorem main : H1 → H2 → OMA.R_mo_315770_R1.H2 := by
  intro h1 h2 n hn hnpp z hz
  have hsize : 1 ≤ ∑ d ∈ n.divisors, (1 : ℚ) / ((d : ℚ) + 1) := by
    have hpos : 0 < ∑ d ∈ n.divisors, (1 : ℚ) / ((d : ℚ) + 1) :=
      Finset.sum_pos (fun d _ => by positivity) ⟨1, Nat.one_mem_divisors.2 hn.ne'⟩
    rw [hz] at hpos ⊢
    have h0 : (0 : ℤ) < z := by exact_mod_cast hpos
    have h1z : (1 : ℤ) ≤ z := h0
    exact_mod_cast h1z
  have hthin : ∀ m t : ℕ, 0 < m → 1 < t → m.Coprime t → n = m * t →
      (⌊∑ d ∈ m.divisors, (1 : ℚ) / ((d : ℚ) + 1)⌋ : ℚ) + 1 -
        ∑ d ∈ m.divisors, (1 : ℚ) / ((d : ℚ) + 1) <
      (∑ d ∈ m.divisors, (1 : ℚ) / (d : ℚ)) * ((∑ d ∈ t.divisors, (1 : ℚ) / (d : ℚ)) - 1) := by
    intro m t hm ht hc hnm
    by_contra hle
    rw [not_lt] at hle
    have hb := tail_bounds hm ht hc
    rw [← hnm, hz] at hb
    have hfl := Int.floor_le (∑ d ∈ m.divisors, (1 : ℚ) / ((d : ℚ) + 1))
    have hq1 : ((⌊∑ d ∈ m.divisors, (1 : ℚ) / ((d : ℚ) + 1)⌋ : ℤ) : ℚ) < z := by
      linarith [hb.1]
    have hq2 : (z : ℚ) < ((⌊∑ d ∈ m.divisors, (1 : ℚ) / ((d : ℚ) + 1)⌋ : ℤ) : ℚ) + 1 := by
      linarith [hb.2]
    have hi1 : ⌊∑ d ∈ m.divisors, (1 : ℚ) / ((d : ℚ) + 1)⌋ < z := by exact_mod_cast hq1
    have hi2 : z < ⌊∑ d ∈ m.divisors, (1 : ℚ) / ((d : ℚ) + 1)⌋ + 1 := by exact_mod_cast hq2
    omega
  have hbig : ∀ D ∈ n.divisors, ∀ p a : ℕ, p.Prime → p ^ a ∣ D + 1 → n / D ≤ p ^ a →
      p ^ a * p ^ a ≤ n + 1 := by
    intro D hD p a hp hqD hqc
    by_contra hlt
    rw [not_le] at hlt
    exact not_int_of_big_pp n D p a hn (Nat.dvd_of_mem_divisors hD) hp hqD hqc hlt z hz
  rcases Nat.even_or_odd n with he | ho
  · exact h2 n hn he hnpp hsize hthin hbig z hz
  · exact h1 n hn ho hnpp hsize hthin hbig z hz

end OMA.R_mo_315770_R1_H2_R2
