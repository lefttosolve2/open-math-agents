import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.LucasPrimality

-- Credit: @kimihiro64
-- Slot unpacking follows @bdolan02 in PR 231544.
-- Extends my interval argument in PR 272036. Deficiency at 31
-- and 59 cuts down the exponent patterns. A shifted factor gives
-- a lower bound on the larger prime for the exceptional excess.

namespace Deficient193

lemma sigma_prime {p : ℕ} (hp : p.Prime) : (∑ d ∈ p.divisors, d) = p + 1 := by
  have h : (∑ d ∈ (p ^ 1).divisors, d) = ∑ i ∈ Finset.range (1 + 1), p ^ i :=
    Nat.sum_divisors_prime_pow hp
  simpa [Finset.sum_range_succ, Nat.add_comm] using h


lemma small_sum {m : ℕ} (hd : m.Deficient) :
    (∑ i ∈ m.divisors, i) < 2 * m := by
  have h : (∑ i ∈ m.properDivisors, i) < m := hd
  have hm : m ≠ 0 := by omega
  rw [← Nat.insert_self_properDivisors hm, Finset.sum_insert Nat.self_notMem_properDivisors]
  omega

namespace V1829

lemma base_coprime {p : ℕ} (hp : p.Prime) (hl : 195 ≤ p) :
    p.Coprime 55017489380295 := by
  rw [show 55017489380295 = 3 * 5 * 13 * 19 * 23 * 31^2 * 59^2 * 193 by decide]
  have h : ∀ k : ℕ, 0 < k → k ≤ 193 → p.Coprime k := by
    intro k hk le
    exact hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hk (by omega))
  have c0 : p.Coprime (3) := by
    exact h 3 (by decide) (by decide)
  have c1 : p.Coprime (5) := by
    exact h 5 (by decide) (by decide)
  have c2 : p.Coprime (13) := by
    exact h 13 (by decide) (by decide)
  have c3 : p.Coprime (19) := by
    exact h 19 (by decide) (by decide)
  have c4 : p.Coprime (23) := by
    exact h 23 (by decide) (by decide)
  have c5 : p.Coprime (31^2) := by
    apply Nat.Coprime.pow_right
    exact h 31 (by decide) (by decide)
  have c6 : p.Coprime (59^2) := by
    apply Nat.Coprime.pow_right
    exact h 59 (by decide) (by decide)
  have c7 : p.Coprime (193) := by
    exact h 193 (by decide) (by decide)
  exact (((((((c0.mul_right c1).mul_right c2).mul_right c3).mul_right c4).mul_right c5).mul_right c6).mul_right c7)

set_option maxHeartbeats 1500000 in
lemma sigma_base : (∑ d ∈ Nat.divisors 55017489380295, d) = 110016397532160 := by
  have h31 : (∑ d ∈ ((31 : ℕ)^2).divisors, d) = ∑ i ∈ Finset.range (2+1), (31 : ℕ)^i :=
    Nat.sum_divisors_prime_pow (by norm_num)
  have h59 : (∑ d ∈ ((59 : ℕ)^2).divisors, d) = ∑ i ∈ Finset.range (2+1), (59 : ℕ)^i :=
    Nat.sum_divisors_prime_pow (by norm_num)
  rw [show 55017489380295 = 3 * 5 * 13 * 19 * 23 * 31^2 * 59^2 * 193 by decide,
    (show Nat.Coprime (3 * 5 * 13 * 19 * 23 * 31^2 * 59^2) (193) by decide).sum_divisors_mul,
    (show Nat.Coprime (3 * 5 * 13 * 19 * 23 * 31^2) (59^2) by decide).sum_divisors_mul,
    (show Nat.Coprime (3 * 5 * 13 * 19 * 23) (31^2) by decide).sum_divisors_mul,
    (show Nat.Coprime (3 * 5 * 13 * 19) (23) by decide).sum_divisors_mul,
    (show Nat.Coprime (3 * 5 * 13) (19) by decide).sum_divisors_mul,
    (show Nat.Coprime (3 * 5) (13) by decide).sum_divisors_mul,
    (show Nat.Coprime (3) (5) by decide).sum_divisors_mul,
    sigma_prime (show Nat.Prime 3 by norm_num),
    sigma_prime (show Nat.Prime 5 by norm_num),
    sigma_prime (show Nat.Prime 13 by norm_num),
    sigma_prime (show Nat.Prime 19 by norm_num),
    sigma_prime (show Nat.Prime 23 by norm_num),
    h31,
    h59,
    sigma_prime (show Nat.Prime 193 by norm_num)]
  norm_num [Finset.sum_range_succ]

lemma cutoff {p : ℕ} (hp : p.Prime) (hl : 195 ≤ p)
    (hd : Nat.Deficient (55017489380295 * p)) : 5921 ≤ p := by
  have small := small_sum hd
  rw [(base_coprime hp hl).symm.sum_divisors_mul, sigma_base, sigma_prime hp] at small
  omega

end V1829

namespace V1

lemma base_coprime {p : ℕ} (hp : p.Prime) (hl : 195 ≤ p) :
    p.Coprime 30080639355 := by
  rw [show 30080639355 = 3 * 5 * 13 * 19 * 23 * 31 * 59 * 193 by decide]
  have h : ∀ k : ℕ, 0 < k → k ≤ 193 → p.Coprime k := by
    intro k hk le
    exact hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hk (by omega))
  have c0 : p.Coprime (3) := by
    exact h 3 (by decide) (by decide)
  have c1 : p.Coprime (5) := by
    exact h 5 (by decide) (by decide)
  have c2 : p.Coprime (13) := by
    exact h 13 (by decide) (by decide)
  have c3 : p.Coprime (19) := by
    exact h 19 (by decide) (by decide)
  have c4 : p.Coprime (23) := by
    exact h 23 (by decide) (by decide)
  have c5 : p.Coprime (31) := by
    exact h 31 (by decide) (by decide)
  have c6 : p.Coprime (59) := by
    exact h 59 (by decide) (by decide)
  have c7 : p.Coprime (193) := by
    exact h 193 (by decide) (by decide)
  exact (((((((c0.mul_right c1).mul_right c2).mul_right c3).mul_right c4).mul_right c5).mul_right c6).mul_right c7)

set_option maxHeartbeats 1500000 in
lemma sigma_base : (∑ d ∈ Nat.divisors 30080639355, d) = 60073574400 := by
  rw [show 30080639355 = 3 * 5 * 13 * 19 * 23 * 31 * 59 * 193 by decide,
    (show Nat.Coprime (3 * 5 * 13 * 19 * 23 * 31 * 59) (193) by decide).sum_divisors_mul,
    (show Nat.Coprime (3 * 5 * 13 * 19 * 23 * 31) (59) by decide).sum_divisors_mul,
    (show Nat.Coprime (3 * 5 * 13 * 19 * 23) (31) by decide).sum_divisors_mul,
    (show Nat.Coprime (3 * 5 * 13 * 19) (23) by decide).sum_divisors_mul,
    (show Nat.Coprime (3 * 5 * 13) (19) by decide).sum_divisors_mul,
    (show Nat.Coprime (3 * 5) (13) by decide).sum_divisors_mul,
    (show Nat.Coprime (3) (5) by decide).sum_divisors_mul,
    sigma_prime (show Nat.Prime 3 by norm_num),
    sigma_prime (show Nat.Prime 5 by norm_num),
    sigma_prime (show Nat.Prime 13 by norm_num),
    sigma_prime (show Nat.Prime 19 by norm_num),
    sigma_prime (show Nat.Prime 23 by norm_num),
    sigma_prime (show Nat.Prime 31 by norm_num),
    sigma_prime (show Nat.Prime 59 by norm_num),
    sigma_prime (show Nat.Prime 193 by norm_num)]

def covers (m k : ℕ) : Prop :=
  ∀ r : ℕ, 31 ≤ r → r ≤ k →
    ∃ s : Finset ℕ, (∑ x ∈ s, x) = r ∧ ∀ x ∈ s, x ∣ 30080639355 ∧ x ≤ m

set_option maxHeartbeats 2000000 in
lemma seed : covers 31 69 := by
  intro r lo hi
  interval_cases r
  · exact ⟨{3, 13, 15}, by decide, by decide⟩
  · exact ⟨{1, 3, 13, 15}, by decide, by decide⟩
  · exact ⟨{5, 13, 15}, by decide, by decide⟩
  · exact ⟨{1, 5, 13, 15}, by decide, by decide⟩
  · exact ⟨{3, 13, 19}, by decide, by decide⟩
  · exact ⟨{3, 5, 13, 15}, by decide, by decide⟩
  · exact ⟨{1, 3, 5, 13, 15}, by decide, by decide⟩
  · exact ⟨{1, 5, 13, 19}, by decide, by decide⟩
  · exact ⟨{5, 15, 19}, by decide, by decide⟩
  · exact ⟨{3, 5, 13, 19}, by decide, by decide⟩
  · exact ⟨{1, 3, 5, 13, 19}, by decide, by decide⟩
  · exact ⟨{3, 5, 15, 19}, by decide, by decide⟩
  · exact ⟨{1, 3, 5, 15, 19}, by decide, by decide⟩
  · exact ⟨{3, 5, 13, 23}, by decide, by decide⟩
  · exact ⟨{1, 3, 5, 13, 23}, by decide, by decide⟩
  · exact ⟨{3, 5, 15, 23}, by decide, by decide⟩
  · exact ⟨{13, 15, 19}, by decide, by decide⟩
  · exact ⟨{1, 13, 15, 19}, by decide, by decide⟩
  · exact ⟨{5, 13, 31}, by decide, by decide⟩
  · exact ⟨{3, 13, 15, 19}, by decide, by decide⟩
  · exact ⟨{1, 3, 13, 15, 19}, by decide, by decide⟩
  · exact ⟨{5, 13, 15, 19}, by decide, by decide⟩
  · exact ⟨{1, 5, 13, 15, 19}, by decide, by decide⟩
  · exact ⟨{3, 13, 15, 23}, by decide, by decide⟩
  · exact ⟨{3, 5, 13, 15, 19}, by decide, by decide⟩
  · exact ⟨{1, 3, 5, 13, 15, 19}, by decide, by decide⟩
  · exact ⟨{1, 5, 13, 15, 23}, by decide, by decide⟩
  · exact ⟨{3, 13, 19, 23}, by decide, by decide⟩
  · exact ⟨{3, 5, 13, 15, 23}, by decide, by decide⟩
  · exact ⟨{1, 3, 5, 13, 15, 23}, by decide, by decide⟩
  · exact ⟨{1, 5, 13, 19, 23}, by decide, by decide⟩
  · exact ⟨{5, 15, 19, 23}, by decide, by decide⟩
  · exact ⟨{3, 5, 13, 19, 23}, by decide, by decide⟩
  · exact ⟨{1, 3, 5, 13, 19, 23}, by decide, by decide⟩
  · exact ⟨{3, 5, 15, 19, 23}, by decide, by decide⟩
  · exact ⟨{1, 3, 5, 15, 19, 23}, by decide, by decide⟩
  · exact ⟨{3, 5, 13, 15, 31}, by decide, by decide⟩
  · exact ⟨{1, 3, 5, 13, 15, 31}, by decide, by decide⟩
  · exact ⟨{1, 5, 13, 19, 31}, by decide, by decide⟩

lemma grow {m k d : ℕ} (prev : covers m k) (large : m < d)
    (div : d ∣ 30080639355) (gap : d + 30 ≤ k) : covers d (k + d) := by
  intro r lo hi
  by_cases h : r ≤ k
  · obtain ⟨s, total, ok⟩ := prev r lo h
    exact ⟨s, total, fun x hx => ⟨(ok x hx).1, (ok x hx).2.trans large.le⟩⟩
  obtain ⟨s, total, ok⟩ := prev (r - d) (by omega) (by omega)
  have fresh : d ∉ s := fun hd => (not_le_of_gt large) (ok d hd).2
  refine ⟨insert d s, ?_, ?_⟩
  · rw [Finset.sum_insert fresh, total]
    omega
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl | hxs
  · exact ⟨div, le_rfl⟩
  exact ⟨(ok x hxs).1, (ok x hxs).2.trans large.le⟩

def chain (last total : ℕ) (target endVal : ℕ) : List ℕ → Bool
  | [] => decide (last = target ∧ total = endVal)
  | d :: ds => decide (last < d ∧ d ∣ 30080639355 ∧ d+30 ≤ total) &&
      chain d (total+d) target endVal ds

lemma follow {m k u v : ℕ} (ds : List ℕ) (h : covers m k)
    (ok : chain m k u v ds = true) : covers u v := by
  induction ds generalizing m k with
  | nil =>
    simp only [chain, decide_eq_true_eq] at ok
    rw [← ok.1, ← ok.2]
    exact h
  | cons d ds ih =>
    simp only [chain, Bool.and_eq_true, decide_eq_true_eq] at ok
    exact ih (grow h ok.1.1 ok.1.2.1 ok.1.2.2) ok.2

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
lemma block : covers 10026879785 29989242965 :=
  follow [
    39, 69, 115, 247, 465, 965, 1829, 3705, 6785,
    13547, 27435, 55005, 104253, 203205, 210335, 216353, 218595, 233337,
    238355, 253023, 261901, 264615, 288535, 335179, 341031, 352997, 356655,
    386745, 388895, 412827, 421705, 444093, 451763, 521265, 528333, 546871,
    568385, 631005, 649059, 688045, 715065, 740155, 785703, 799273, 865605,
    880555, 1005537, 1058991, 1081765, 1096433, 1166685, 1265115, 1309505, 1355289,
    1477801, 1640613, 1675895, 1705155, 1764985, 1788917, 2064135, 2220465, 2258815,
    2397819, 2614571, 2641665, 2734355, 2812589, 3245295, 3289299, 3404713, 3928515,
    3996365, 4433403, 4588961, 4976119, 5027685, 5294955, 5366751, 5482165, 6706943,
    6776445, 7389005, 7843713, 8118931, 8203065, 8437767, 8944585, 10214139, 10390549,
    11989095, 13072855, 13766883, 14062945, 14928357, 16446495, 17023565, 20120829, 22167015,
    22944805, 24356793, 24880595, 26833755, 31171647, 33534715, 33989423, 39218565, 40594655,
    42188835, 51070695, 51952745, 64689547, 68834415, 74641785, 87190259, 100604145, 101968269,
    105546103, 121783965, 154259689, 155858235, 169947115, 194068641, 261570777, 316638309, 323447735,
    435951295, 462779067, 509841345, 527730515, 771298445, 970343205, 1307853885, 1583191545, 2005375957,
    2313895335, 6016127871, 10026879785] seed (by decide)

namespace Lucas174649

def digit (n : ℕ) (b : Bool) : ℕ := if b then n + n + 1 else n + n

def squareBit (a : ZMod 174649) (b : Bool) : ZMod 174649 :=
  if b then a * a * 7 else a * a

lemma powerBits (l : List Bool) (n : ℕ) :
    (7 : ZMod 174649) ^ (l.foldl digit n) =
      l.foldl squareBit ((7 : ZMod 174649) ^ n) := by
  induction l generalizing n with
  | nil => rfl
  | cons b l ih =>
    rw [List.foldl_cons, List.foldl_cons, ih]
    cases b <;> simp only [digit, squareBit, Bool.false_eq_true, if_false, if_true, pow_succ, pow_add]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase0 :
    (7 : ZMod 174649) ^ ((174649 - 1 : ℕ) / 1) = 1 := by
  rw [show (174649 - 1 : ℕ) / 1 =
        [true, false, true, false, true, false, true, false, true, false, false, false, true, true, true, false, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase1 :
    (7 : ZMod 174649) ^ ((174649 - 1 : ℕ) / 2) ≠ 1 := by
  rw [show (174649 - 1 : ℕ) / 2 =
        [true, false, true, false, true, false, true, false, true, false, false, false, true, true, true, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase2 :
    (7 : ZMod 174649) ^ ((174649 - 1 : ℕ) / 3) ≠ 1 := by
  rw [show (174649 - 1 : ℕ) / 3 =
        [true, true, true, false, false, false, true, true, false, true, true, false, true, false, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase3 :
    (7 : ZMod 174649) ^ ((174649 - 1 : ℕ) / 19) ≠ 1 := by
  rw [show (174649 - 1 : ℕ) / 19 =
        [true, false, false, false, true, true, true, true, true, false, true, false, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase4 :
    (7 : ZMod 174649) ^ ((174649 - 1 : ℕ) / 383) ≠ 1 := by
  rw [show (174649 - 1 : ℕ) / 383 =
        [true, true, true, false, false, true, false, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxHeartbeats 3000000 in
lemma check : Nat.Prime 174649 := by
  apply lucas_primality 174649 7
  · simpa using powerCase0
  intro r hr hdiv
  rw [show 174649 - 1 = (2^3 * 3 * 19 * 383 : ℕ) by decide] at hdiv
  simp only [hr.dvd_mul] at hdiv
  rcases hdiv with ((h | h) | h) | h
  · have eq : r = 2 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow h)
    subst r
    exact powerCase1
  · have eq : r = 3 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase2
  · have eq : r = 19 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase3
  · have eq : r = 383 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase4

end Lucas174649

set_option maxHeartbeats 2500000 in
lemma not_thirty {p q : ℕ} (lo : 685 ≤ p) (ord : p ≤ q) (_hi : q ≤ 48531349)
    (he : 30 + 87704310 * (p * q) = 60073574400 * (p + q + 1)) : False := by
  have h1 : 2002452480 ≤ 2923477 * p := by linarith only [lo]
  have h2 : 2002452480 ≤ 2923477 * q := by linarith only [lo, ord]
  have eqn : (2923477 * p - 2002452480) * (2923477 * q - 2002452480) =
      174649 * 22992803041667 := by
    have a := Nat.sub_add_cancel h1
    have b := Nat.sub_add_cancel h2
    have prod : (2923477*p - 2002452480 + 2002452480) * (2923477*q - 2002452480 + 2002452480) =
        2923477*p*(2923477*q) := by rw [a, b]
    linarith only [a, b, prod, he]
  have hd : 174649 ∣ (2923477 * p - 2002452480) * (2923477 * q - 2002452480) :=
    ⟨22992803041667, eqn⟩
  have none : ∀ x : ℕ, 685 ≤ x → x < 17123 → ¬ 174649 ∣ 2923477 * x - 2002452480 := by
    clear hd eqn he
    intro x a b h
    obtain ⟨k, hk⟩ := h
    have hxs : 2002452480 ≤ 2923477 * x := by omega
    have heq := Nat.sub_add_cancel hxs
    rw [hk] at heq
    have eq : x + 174649 * (2564941*x) = 174649 * (153230*k + 1756871173) + 17123 := by
      linarith only [heq]
    have le : 2564941*x ≤ 153230*k + 1756871173 := by
      by_contra! bad
      have hbad := Nat.mul_le_mul_left 174649 (Nat.succ_le_of_lt bad)
      linarith only [hbad, eq, Nat.zero_le x]
    have hle := Nat.mul_le_mul_left 174649 le
    linarith only [hle, eq, b]
  have qlo : 17123 ≤ q := by
    by_contra! bad
    rcases Lucas174649.check.dvd_mul.mp hd with h | h
    · exact none p lo (lt_of_le_of_lt ord bad) h
    · exact none q (lo.trans ord) bad h
  have top : p ≤ 713 := by
    by_contra! bad
    have h3 : 84910098 ≤ 2923477 * p - 2002452480 := by
      exact Nat.le_sub_of_add_le (by linarith only [show 714 ≤ p by omega])
    have h4 : 48056244191 ≤ 2923477 * q - 2002452480 := by
      exact Nat.le_sub_of_add_le (by linarith only [qlo])
    have hx := Nat.mul_le_mul h3 h4
    rw [eqn] at hx
    exact (by decide : ¬ 84910098 * 48056244191 ≤ 174649 * 22992803041667) hx
  have finalCheck (z : ℕ) (l : 685 ≤ z) (u : z ≤ 713) :
      ¬ 2923477 * z - 2002452480 ∣ 174649 * 22992803041667 := by
    interval_cases z <;> decide
  exact finalCheck p lo top ⟨2923477 * q - 2002452480, eqn.symm⟩

lemma pieces {p E : ℕ} (lo : 685 ≤ p) (hi : p ≤ 48531349)
    (small : 31 ≤ E) (big : E ≤ 29989242965 * p) :
    ∃ a b : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) = E ∧
      (∀ i ∈ a, i ∣ 30080639355) ∧ (∀ i ∈ b, i ∣ 30080639355) := by
  by_cases h : E ≤ 29989242965
  · obtain ⟨a, ha, da⟩ := block E small h
    exact ⟨a, ∅, by simp [ha], fun i h => (da i h).1, by simp⟩
  let k := (E - 31) / p
  let r := (E - 31) % p
  have hr : r < p := Nat.mod_lt _ (by omega)
  have eqn : r + p * k = E - 31 := Nat.mod_add_div _ _
  have lk : 31 ≤ k := by
    by_contra hn
    have := Nat.mul_le_mul_left p (show k ≤ 30 by omega)
    omega
  have uk : k ≤ 29989242965 := by
    by_contra hn
    have := Nat.mul_le_mul_left p (show 29989242966 ≤ k by omega)
    omega
  obtain ⟨a, ha, da⟩ := block (r + 31) (by omega) (by omega)
  obtain ⟨b, hb, db⟩ := block k lk uk
  refine ⟨a, b, ?_, fun i h => (da i h).1, fun i h => (db i h).1⟩
  rw [ha, hb]
  omega


lemma three_blocks {p q E : ℕ} (lo : 685 ≤ p) (lt : p < q) (hi : q ≤ 48531349)
    (small : 31 ≤ E) (big : E ≤ 30080639355 * p + 29989242965 * q) :
    ∃ a b c : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) + q * (∑ i ∈ c, i) = E ∧
      (∀ i ∈ a, i ∣ 30080639355) ∧ (∀ i ∈ b, i ∣ 30080639355) ∧ (∀ i ∈ c, i ∣ 30080639355) := by
  by_cases low : E ≤ 29989242965 * p
  · obtain ⟨a, b, hab, ha, hb⟩ := pieces lo (lt.le.trans hi) small low
    exact ⟨a, b, ∅, by simp [hab], ha, hb, by simp⟩
  by_cases high : 30080639355 * p + 31 ≤ E
  · obtain ⟨a, c, hac, da, dc⟩ := pieces (lo.trans lt.le) hi
      (show 31 ≤ E - 30080639355 * p by omega) (by omega)
    refine ⟨a, {30080639355}, c, ?_, da, by simp, dc⟩
    rw [Finset.sum_singleton]
    omega
  obtain ⟨b, hb, db⟩ := block 15040319677 (by decide) (by decide)
  obtain ⟨a, c, hac, da, dc⟩ := pieces (lo.trans lt.le) hi
    (show 31 ≤ E - 15040319677 * p by omega) (by omega)
  refine ⟨a, b, c, ?_, da, fun i h => (db i h).1, dc⟩
  rw [hb]
  omega

lemma scaled {p : ℕ} (hp : p.Prime) (s : Finset ℕ) :
    (∑ x ∈ s.image (fun i => p * i), x) = p * ∑ i ∈ s, i := by
  rw [Finset.sum_image, Finset.mul_sum]
  intro i _ j _ eq
  exact Nat.eq_of_mul_eq_mul_left hp.pos eq

lemma scaled_proper {p q : ℕ} (hp : p.Prime) (hq : q.Prime) {i : ℕ}
    (hi : i ∣ 30080639355) : p * i ∈ (30080639355 * p * q).properDivisors := by
  have pp := hp.pos
  have dvd : p * i ∣ 30080639355 * p := by
    obtain ⟨k, hk⟩ := hi
    exact ⟨k, by rw [hk]; ring⟩
  exact Nat.mem_properDivisors.mpr
    ⟨dvd_trans dvd (dvd_mul_right _ _),
      lt_of_le_of_lt (Nat.le_of_dvd (by positivity) dvd)
        (lt_mul_of_one_lt_right (by positivity) hq.one_lt)⟩

lemma remove_pieces {p q E : ℕ} (hp : p.Prime) (hq : q.Prime) (lo : 685 ≤ p)
    (lt : p < q)
    (hex : (∑ d ∈ (30080639355 * p * q).properDivisors, d) = 30080639355 * p * q + E)
    (ha : ∃ a b c : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) + q * (∑ i ∈ c, i) = E ∧
      (∀ i ∈ a, i ∣ 30080639355) ∧ (∀ i ∈ b, i ∣ 30080639355) ∧ (∀ i ∈ c, i ∣ 30080639355)) :
    Nat.Pseudoperfect (30080639355 * p * q) := by
  have pp := hp.pos
  have pq := hq.pos
  obtain ⟨a, b, c, hsum, da, db, dc⟩ := ha
  let u := b.image (fun i => p * i)
  let v := c.image (fun i => q * i)
  have np := hp.coprime_iff_not_dvd.mp (base_coprime hp (by omega))
  have nq := hq.coprime_iff_not_dvd.mp (base_coprime hq (by omega))
  have du : Disjoint a u := by
    refine Finset.disjoint_left.mpr ?_
    intro i hi hu
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hu
    exact np (dvd_trans (dvd_mul_right p j) (da _ hi))
  have dv : Disjoint (a ∪ u) v := by
    refine Finset.disjoint_left.mpr ?_
    intro i hi hv
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hv
    have hqi : q ∣ i := ⟨j, hj.symm⟩
    rcases Finset.mem_union.mp hi with ha | hu
    · exact nq (dvd_trans hqi (da i ha))
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hu
    rcases hq.dvd_mul.mp hqi with bad | good
    · exact (Nat.not_dvd_of_pos_of_lt pp lt) bad
    exact nq (dvd_trans good (db k hk))
  have sub : (a ∪ u) ∪ v ⊆ (30080639355 * p * q).properDivisors := by
    intro i hi
    rcases Finset.mem_union.mp hi with hau | hv
    · rcases Finset.mem_union.mp hau with ha | hu
      · have hlt : 30080639355 < 30080639355 * p * q :=
          lt_trans (lt_mul_of_one_lt_right (by decide) hp.one_lt)
            (lt_mul_of_one_lt_right (by positivity) hq.one_lt)
        have h := da i ha
        exact Nat.mem_properDivisors.mpr
          ⟨dvd_trans (dvd_trans h (dvd_mul_right _ _)) (dvd_mul_right _ _),
            lt_of_le_of_lt (Nat.le_of_dvd (by decide) h) hlt⟩
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hu
      exact scaled_proper hp hq (db j hj)
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
    rw [mul_right_comm 30080639355 p q]
    exact scaled_proper hq hp (dc j hj)
  have tot : (∑ i ∈ (a ∪ u) ∪ v, i) = E := by
    rw [Finset.sum_union dv, Finset.sum_union du]
    unfold u v
    rw [scaled hp b, scaled hq c, hsum]
  refine ⟨by positivity, (30080639355 * p * q).properDivisors \ ((a ∪ u) ∪ v),
    Finset.sdiff_subset, ?_⟩
  have aux := Finset.sum_sdiff sub (f := fun i : ℕ => i)
  rw [tot, hex] at aux
  exact Nat.add_right_cancel aux

set_option maxHeartbeats 2000000 in
lemma two_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (lo : 685 ≤ p) (lt : p < q)
    (bound : 30080639355 * p * q < 10 ^ 21) : ¬ Nat.Weird (30080639355 * p * q) := by
  intro hw
  have ppos := hp.pos
  have qpos := hq.pos
  have hbp := (base_coprime hp (by omega)).symm
  have hq' : (30080639355 * p).Coprime q :=
    ((base_coprime hq (by omega)).mul_right
      ((Nat.coprime_primes hq hp).mpr (Ne.symm lt.ne))).symm
  have sig : (∑ d ∈ (30080639355 * p * q).divisors, d) = 60073574400 * (p+1) * (q+1) := by
    rw [hq'.sum_divisors_mul, hbp.sum_divisors_mul, sigma_base, sigma_prime hp, sigma_prime hq]
  have pos : 30080639355 * p * q ≠ 0 := by positivity
  rw [← Nat.insert_self_properDivisors pos, Finset.sum_insert Nat.self_notMem_properDivisors] at sig
  have hab : 30080639355 * p * q < ∑ d ∈ (30080639355 * p * q).properDivisors, d := hw.1
  obtain ⟨E, hE⟩ := Nat.exists_eq_add_of_le hab.le
  have hpos : 0 < E := by omega
  have he : E + 87704310 * (p * q) = 60073574400 * (p + q + 1) := by
    rw [hE] at sig
    linarith only [sig]
  have hprod : 685 * p + 685 * q ≤ p * q + 685 * 685 := by
    nlinarith only [lo, show 685 ≤ q from lo.trans lt.le]
  have hi : q ≤ 48531349 := by
    have l := Nat.mul_le_mul_right q (Nat.mul_le_mul_left 30080639355 lo)
    rw [mul_assoc] at l bound
    omega
  have gap : p+2 ≤ q := by
    obtain ⟨a, ha⟩ := hp.odd_of_ne_two (by omega)
    obtain ⟨b, hb⟩ := hq.odd_of_ne_two (by omega)
    omega
  have big : E ≤ 30080639355 * p + 29989242965 * q := by
    linarith only [lo, gap, hprod, he]
  have ne : E ≠ 30 := by
    intro eq
    exact not_thirty lo lt.le hi (by rw [eq] at he; exact he)
  have small : 31 ≤ E := by
    have div {e u v : ℕ} (pos : 0 < e) (bad : e ≠ 30) (eq : e + 30*u = 30*v) : 31 ≤ e := by
      omega
    exact div (u := 2923477*(p*q)) (v := 2002452480*(p+q+1)) hpos ne (by linarith only [he])
  apply hw.2
  exact remove_pieces hp hq lo lt hE (three_blocks lo lt hi small big)

lemma cutoff {p : ℕ} (hp : p.Prime) (hl : 195 ≤ p)
    (hd : Nat.Deficient (30080639355 * p)) : 685 ≤ p := by
  have small := small_sum hd
  rw [(base_coprime hp hl).symm.sum_divisors_mul, sigma_base, sigma_prime hp] at small
  omega

end V1

namespace V59

lemma base_coprime {p : ℕ} (hp : p.Prime) (hl : 195 ≤ p) :
    p.Coprime 1774757721945 := by
  rw [show 1774757721945 = 3 * 5 * 13 * 19 * 23 * 31 * 59^2 * 193 by decide]
  have h : ∀ k : ℕ, 0 < k → k ≤ 193 → p.Coprime k := by
    intro k hk le
    exact hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hk (by omega))
  have c0 : p.Coprime (3) := by
    exact h 3 (by decide) (by decide)
  have c1 : p.Coprime (5) := by
    exact h 5 (by decide) (by decide)
  have c2 : p.Coprime (13) := by
    exact h 13 (by decide) (by decide)
  have c3 : p.Coprime (19) := by
    exact h 19 (by decide) (by decide)
  have c4 : p.Coprime (23) := by
    exact h 23 (by decide) (by decide)
  have c5 : p.Coprime (31) := by
    exact h 31 (by decide) (by decide)
  have c6 : p.Coprime (59^2) := by
    apply Nat.Coprime.pow_right
    exact h 59 (by decide) (by decide)
  have c7 : p.Coprime (193) := by
    exact h 193 (by decide) (by decide)
  exact (((((((c0.mul_right c1).mul_right c2).mul_right c3).mul_right c4).mul_right c5).mul_right c6).mul_right c7)

set_option maxHeartbeats 1500000 in
lemma sigma_base : (∑ d ∈ Nat.divisors 1774757721945, d) = 3545342115840 := by
  have h59 : (∑ d ∈ ((59 : ℕ)^2).divisors, d) = ∑ i ∈ Finset.range (2+1), (59 : ℕ)^i :=
    Nat.sum_divisors_prime_pow (by norm_num)
  rw [show 1774757721945 = 3 * 5 * 13 * 19 * 23 * 31 * 59^2 * 193 by decide,
    (show Nat.Coprime (3 * 5 * 13 * 19 * 23 * 31 * 59^2) (193) by decide).sum_divisors_mul,
    (show Nat.Coprime (3 * 5 * 13 * 19 * 23 * 31) (59^2) by decide).sum_divisors_mul,
    (show Nat.Coprime (3 * 5 * 13 * 19 * 23) (31) by decide).sum_divisors_mul,
    (show Nat.Coprime (3 * 5 * 13 * 19) (23) by decide).sum_divisors_mul,
    (show Nat.Coprime (3 * 5 * 13) (19) by decide).sum_divisors_mul,
    (show Nat.Coprime (3 * 5) (13) by decide).sum_divisors_mul,
    (show Nat.Coprime (3) (5) by decide).sum_divisors_mul,
    sigma_prime (show Nat.Prime 3 by norm_num),
    sigma_prime (show Nat.Prime 5 by norm_num),
    sigma_prime (show Nat.Prime 13 by norm_num),
    sigma_prime (show Nat.Prime 19 by norm_num),
    sigma_prime (show Nat.Prime 23 by norm_num),
    sigma_prime (show Nat.Prime 31 by norm_num),
    h59,
    sigma_prime (show Nat.Prime 193 by norm_num)]
  norm_num [Finset.sum_range_succ]

def covers (m k : ℕ) : Prop :=
  ∀ r : ℕ, 31 ≤ r → r ≤ k →
    ∃ s : Finset ℕ, (∑ x ∈ s, x) = r ∧ ∀ x ∈ s, x ∣ 1774757721945 ∧ x ≤ m

set_option maxHeartbeats 2000000 in
lemma seed : covers 31 69 := by
  intro r lo hi
  interval_cases r
  · exact ⟨{3, 13, 15}, by decide, by decide⟩
  · exact ⟨{1, 3, 13, 15}, by decide, by decide⟩
  · exact ⟨{5, 13, 15}, by decide, by decide⟩
  · exact ⟨{1, 5, 13, 15}, by decide, by decide⟩
  · exact ⟨{3, 13, 19}, by decide, by decide⟩
  · exact ⟨{3, 5, 13, 15}, by decide, by decide⟩
  · exact ⟨{1, 3, 5, 13, 15}, by decide, by decide⟩
  · exact ⟨{1, 5, 13, 19}, by decide, by decide⟩
  · exact ⟨{5, 15, 19}, by decide, by decide⟩
  · exact ⟨{3, 5, 13, 19}, by decide, by decide⟩
  · exact ⟨{1, 3, 5, 13, 19}, by decide, by decide⟩
  · exact ⟨{3, 5, 15, 19}, by decide, by decide⟩
  · exact ⟨{1, 3, 5, 15, 19}, by decide, by decide⟩
  · exact ⟨{3, 5, 13, 23}, by decide, by decide⟩
  · exact ⟨{1, 3, 5, 13, 23}, by decide, by decide⟩
  · exact ⟨{3, 5, 15, 23}, by decide, by decide⟩
  · exact ⟨{13, 15, 19}, by decide, by decide⟩
  · exact ⟨{1, 13, 15, 19}, by decide, by decide⟩
  · exact ⟨{5, 13, 31}, by decide, by decide⟩
  · exact ⟨{3, 13, 15, 19}, by decide, by decide⟩
  · exact ⟨{1, 3, 13, 15, 19}, by decide, by decide⟩
  · exact ⟨{5, 13, 15, 19}, by decide, by decide⟩
  · exact ⟨{1, 5, 13, 15, 19}, by decide, by decide⟩
  · exact ⟨{3, 13, 15, 23}, by decide, by decide⟩
  · exact ⟨{3, 5, 13, 15, 19}, by decide, by decide⟩
  · exact ⟨{1, 3, 5, 13, 15, 19}, by decide, by decide⟩
  · exact ⟨{1, 5, 13, 15, 23}, by decide, by decide⟩
  · exact ⟨{3, 13, 19, 23}, by decide, by decide⟩
  · exact ⟨{3, 5, 13, 15, 23}, by decide, by decide⟩
  · exact ⟨{1, 3, 5, 13, 15, 23}, by decide, by decide⟩
  · exact ⟨{1, 5, 13, 19, 23}, by decide, by decide⟩
  · exact ⟨{5, 15, 19, 23}, by decide, by decide⟩
  · exact ⟨{3, 5, 13, 19, 23}, by decide, by decide⟩
  · exact ⟨{1, 3, 5, 13, 19, 23}, by decide, by decide⟩
  · exact ⟨{3, 5, 15, 19, 23}, by decide, by decide⟩
  · exact ⟨{1, 3, 5, 15, 19, 23}, by decide, by decide⟩
  · exact ⟨{3, 5, 13, 15, 31}, by decide, by decide⟩
  · exact ⟨{1, 3, 5, 13, 15, 31}, by decide, by decide⟩
  · exact ⟨{1, 5, 13, 19, 31}, by decide, by decide⟩

lemma grow {m k d : ℕ} (prev : covers m k) (large : m < d)
    (div : d ∣ 1774757721945) (gap : d + 30 ≤ k) : covers d (k + d) := by
  intro r lo hi
  by_cases h : r ≤ k
  · obtain ⟨s, total, ok⟩ := prev r lo h
    exact ⟨s, total, fun x hx => ⟨(ok x hx).1, (ok x hx).2.trans large.le⟩⟩
  obtain ⟨s, total, ok⟩ := prev (r - d) (by omega) (by omega)
  have fresh : d ∉ s := fun hd => (not_le_of_gt large) (ok d hd).2
  refine ⟨insert d s, ?_, ?_⟩
  · rw [Finset.sum_insert fresh, total]
    omega
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl | hxs
  · exact ⟨div, le_rfl⟩
  exact ⟨(ok x hxs).1, (ok x hxs).2.trans large.le⟩

def chain (last total : ℕ) (target endVal : ℕ) : List ℕ → Bool
  | [] => decide (last = target ∧ total = endVal)
  | d :: ds => decide (last < d ∧ d ∣ 1774757721945 ∧ d+30 ≤ total) &&
      chain d (total+d) target endVal ds

lemma follow {m k u v : ℕ} (ds : List ℕ) (h : covers m k)
    (ok : chain m k u v ds = true) : covers u v := by
  induction ds generalizing m k with
  | nil =>
    simp only [chain, decide_eq_true_eq] at ok
    rw [← ok.1, ← ok.2]
    exact h
  | cons d ds ih =>
    simp only [chain, Bool.and_eq_true, decide_eq_true_eq] at ok
    exact ih (grow h ok.1.1 ok.1.2.1 ok.1.2.2) ok.2

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
lemma block : covers 591585907315 1768696639879 :=
  follow [
    39, 69, 115, 247, 465, 965, 1829, 3705, 6785,
    13547, 27435, 55005, 107911, 216353, 421705, 799273, 1640613, 3289299,
    6150927, 12409765, 24880595, 47157107, 96796167, 98877805, 100604145, 101968269, 104134115,
    105546103, 121783965, 131007435, 133270085, 141471321, 154259689, 155858235, 161326945, 165942751,
    169947115, 191472405, 194068641, 200878067, 231782385, 235785535, 261570777, 270748699, 293591021,
    296633415, 312402345, 316638309, 323447735, 395709637, 399810255, 435951295, 462779067, 479016929,
    483980835, 497828253, 509841345, 527730515, 602634201, 613042391, 707356605, 771298445, 812246097,
    829713755, 880773063, 970343205, 1004390335, 1187128911, 1307853885, 1353743495, 1437050787, 1467955105,
    1583191545, 1839127173, 1978548185, 2005375957, 2313895335, 2395084645, 2489141265, 3013171005, 3065211955,
    3816683273, 4061230485, 4403865315, 5144225281, 5935644555, 6016127871, 6227220077, 7185253935, 9101321651,
    9195635865, 10026879785, 11450049819, 15432675843, 18681660231, 19083416365, 25721126405, 27303964953, 30080639355,
    31136100385, 45506608255, 57250249095, 77163379215, 93408301155, 118317181463, 136519824765, 354951544389, 591585907315] seed (by decide)

namespace Lucas4058731

def digit (n : ℕ) (b : Bool) : ℕ := if b then n + n + 1 else n + n

def squareBit (a : ZMod 4058731) (b : Bool) : ZMod 4058731 :=
  if b then a * a * 2 else a * a

lemma powerBits (l : List Bool) (n : ℕ) :
    (2 : ZMod 4058731) ^ (l.foldl digit n) =
      l.foldl squareBit ((2 : ZMod 4058731) ^ n) := by
  induction l generalizing n with
  | nil => rfl
  | cons b l ih =>
    rw [List.foldl_cons, List.foldl_cons, ih]
    cases b <;> simp only [digit, squareBit, Bool.false_eq_true, if_false, if_true, pow_succ, pow_add]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase0 :
    (2 : ZMod 4058731) ^ ((4058731 - 1 : ℕ) / 1) = 1 := by
  rw [show (4058731 - 1 : ℕ) / 1 =
        [true, true, true, true, false, true, true, true, true, false, true, true, true, false, false, true, true, false, true, false, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase1 :
    (2 : ZMod 4058731) ^ ((4058731 - 1 : ℕ) / 2) ≠ 1 := by
  rw [show (4058731 - 1 : ℕ) / 2 =
        [true, true, true, true, false, true, true, true, true, false, true, true, true, false, false, true, true, false, true, false, true].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase2 :
    (2 : ZMod 4058731) ^ ((4058731 - 1 : ℕ) / 3) ≠ 1 := by
  rw [show (4058731 - 1 : ℕ) / 3 =
        [true, false, true, false, false, true, false, true, false, false, true, false, false, true, true, false, false, true, true, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase3 :
    (2 : ZMod 4058731) ^ ((4058731 - 1 : ℕ) / 5) ≠ 1 := by
  rw [show (4058731 - 1 : ℕ) / 5 =
        [true, true, false, false, false, true, true, false, false, false, true, false, true, true, true, false, false, false, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase4 :
    (2 : ZMod 4058731) ^ ((4058731 - 1 : ℕ) / 13) ≠ 1 := by
  rw [show (4058731 - 1 : ℕ) / 13 =
        [true, false, false, true, true, false, false, false, false, true, true, true, false, false, true, false, false, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase5 :
    (2 : ZMod 4058731) ^ ((4058731 - 1 : ℕ) / 3469) ≠ 1 := by
  rw [show (4058731 - 1 : ℕ) / 3469 =
        [true, false, false, true, false, false, true, false, false, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxHeartbeats 3000000 in
lemma check : Nat.Prime 4058731 := by
  apply lucas_primality 4058731 2
  · simpa using powerCase0
  intro r hr hdiv
  rw [show 4058731 - 1 = (2 * 3^2 * 5 * 13 * 3469 : ℕ) by decide] at hdiv
  simp only [hr.dvd_mul] at hdiv
  rcases hdiv with (((h | h) | h) | h) | h
  · have eq : r = 2 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase1
  · have eq : r = 3 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow h)
    subst r
    exact powerCase2
  · have eq : r = 5 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase3
  · have eq : r = 13 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase4
  · have eq : r = 3469 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase5

end Lucas4058731

namespace Lucas13982496215608449111529

def digit (n : ℕ) (b : Bool) : ℕ := if b then n + n + 1 else n + n

def squareBit (a : ZMod 13982496215608449111529) (b : Bool) : ZMod 13982496215608449111529 :=
  if b then a * a * 13 else a * a

lemma powerBits (l : List Bool) (n : ℕ) :
    (13 : ZMod 13982496215608449111529) ^ (l.foldl digit n) =
      l.foldl squareBit ((13 : ZMod 13982496215608449111529) ^ n) := by
  induction l generalizing n with
  | nil => rfl
  | cons b l ih =>
    rw [List.foldl_cons, List.foldl_cons, ih]
    cases b <;> simp only [digit, squareBit, Bool.false_eq_true, if_false, if_true, pow_succ, pow_add]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase0 :
    (13 : ZMod 13982496215608449111529) ^ ((13982496215608449111529 - 1 : ℕ) / 1) = 1 := by
  rw [show (13982496215608449111529 - 1 : ℕ) / 1 =
        [true, false, true, true, true, true, false, true, false, true, true, true, true, true, true, true, true, false, false, false, false, true, true, true, false, true, true, false, false, true, false, false, false, true, true, false, true, false, false, true, true, true, true, true, true, false, true, false, false, true, false, true, false, true, false, true, false, true, false, false, false, true, false, true, false, true, true, true, true, false, true, false, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase1 :
    (13 : ZMod 13982496215608449111529) ^ ((13982496215608449111529 - 1 : ℕ) / 2) ≠ 1 := by
  rw [show (13982496215608449111529 - 1 : ℕ) / 2 =
        [true, false, true, true, true, true, false, true, false, true, true, true, true, true, true, true, true, false, false, false, false, true, true, true, false, true, true, false, false, true, false, false, false, true, true, false, true, false, false, true, true, true, true, true, true, false, true, false, false, true, false, true, false, true, false, true, false, true, false, false, false, true, false, true, false, true, true, true, true, false, true, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase2 :
    (13 : ZMod 13982496215608449111529) ^ ((13982496215608449111529 - 1 : ℕ) / 3) ≠ 1 := by
  rw [show (13982496215608449111529 - 1 : ℕ) / 3 =
        [true, true, true, true, true, true, false, false, true, false, true, false, true, false, true, false, false, false, false, false, true, false, false, true, true, true, false, true, true, false, true, true, false, false, true, true, false, true, true, true, true, true, true, true, true, false, false, false, false, true, true, true, false, false, false, true, true, false, true, true, false, false, false, true, true, true, true, true, true, false, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase3 :
    (13 : ZMod 13982496215608449111529) ^ ((13982496215608449111529 - 1 : ℕ) / 11) ≠ 1 := by
  rw [show (13982496215608449111529 - 1 : ℕ) / 11 =
        [true, false, false, false, true, false, false, true, true, true, false, true, false, false, false, true, false, false, false, true, true, true, false, false, true, false, true, false, false, true, true, false, false, false, false, true, true, true, true, false, true, false, false, false, false, true, true, true, true, false, false, false, false, false, true, true, true, true, false, true, false, true, false, true, false, true, true, true, false, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase4 :
    (13 : ZMod 13982496215608449111529) ^ ((13982496215608449111529 - 1 : ℕ) / 2647) ≠ 1 := by
  rw [show (13982496215608449111529 - 1 : ℕ) / 2647 =
        [true, false, false, true, false, false, true, false, true, false, false, true, true, true, false, true, true, false, true, false, true, false, true, false, false, false, true, true, true, false, true, false, true, false, false, false, true, false, true, false, true, false, true, false, true, false, true, true, false, true, true, true, false, false, false, false, true, false, true, true, false, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase5 :
    (13 : ZMod 13982496215608449111529) ^ ((13982496215608449111529 - 1 : ℕ) / 4597) ≠ 1 := by
  rw [show (13982496215608449111529 - 1 : ℕ) / 4597 =
        [true, false, true, false, true, false, false, false, true, true, false, true, true, false, false, false, true, false, false, false, true, false, true, false, true, true, true, false, false, true, true, true, false, false, false, false, false, true, true, true, true, true, false, true, false, true, false, true, false, false, false, true, false, true, false, true, false, false, true, false, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase6 :
    (13 : ZMod 13982496215608449111529) ^ ((13982496215608449111529 - 1 : ℕ) / 39719) ≠ 1 := by
  rw [show (13982496215608449111529 - 1 : ℕ) / 39719 =
        [true, false, false, true, true, true, false, false, false, true, false, true, false, true, false, true, true, true, false, false, true, true, false, false, false, false, true, false, true, true, true, false, false, true, true, false, true, false, false, true, true, false, false, true, false, false, false, true, false, true, true, true, true, false, true, true, false, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase7 :
    (13 : ZMod 13982496215608449111529) ^ ((13982496215608449111529 - 1 : ℕ) / 4058731) ≠ 1 := by
  rw [show (13982496215608449111529 - 1 : ℕ) / 4058731 =
        [true, true, false, false, false, false, true, true, true, true, false, true, false, false, true, true, true, true, true, true, false, false, true, true, false, false, true, true, false, true, false, false, false, false, false, true, false, true, true, false, true, false, true, true, true, false, true, true, true, false, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxHeartbeats 3000000 in
lemma check : Nat.Prime 13982496215608449111529 := by
  apply lucas_primality 13982496215608449111529 13
  · simpa using powerCase0
  intro r hr hdiv
  rw [show 13982496215608449111529 - 1 = (2^3 * 3^4 * 11 * 2647 * 4597 * 39719 * 4058731 : ℕ) by decide] at hdiv
  simp only [hr.dvd_mul] at hdiv
  rcases hdiv with (((((h | h) | h) | h) | h) | h) | h
  · have eq : r = 2 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow h)
    subst r
    exact powerCase1
  · have eq : r = 3 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow h)
    subst r
    exact powerCase2
  · have eq : r = 11 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase3
  · have eq : r = 2647 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase4
  · have eq : r = 4597 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase5
  · have eq : r = 39719 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase6
  · have eq : r = 4058731 := (Nat.prime_dvd_prime_iff_eq hr Lucas4058731.check).mp h
    subst r
    exact powerCase7

end Lucas13982496215608449111529

set_option maxHeartbeats 2500000 in
lemma not_thirty {p q : ℕ} (lo : 850 ≤ p) (ord : p ≤ q) (hi : q ≤ 662890)
    (he : 30 + 4173328050 * (p * q) = 3545342115840 * (p + q + 1)) : False := by
  have h1 : 118178070528 ≤ 139110935 * p := by linarith only [lo]
  have h2 : 118178070528 ≤ 139110935 * q := by linarith only [lo, ord]
  have eqn : (139110935 * p - 118178070528) * (139110935 * q - 118178070528) =
      13982496215608449111529 * 1 := by
    have a := Nat.sub_add_cancel h1
    have b := Nat.sub_add_cancel h2
    have prod : (139110935*p - 118178070528 + 118178070528) * (139110935*q - 118178070528 + 118178070528) =
        139110935*p*(139110935*q) := by rw [a, b]
    linarith only [a, b, prod, he]
  have hd : 13982496215608449111529 ∣ (139110935 * p - 118178070528) * (139110935 * q - 118178070528) :=
    ⟨1, eqn⟩
  have none : ∀ x : ℕ, 850 ≤ x → x ≤ 662890 → ¬ 13982496215608449111529 ∣ 139110935 * x - 118178070528 := by
    clear hd eqn he
    intro x a b h
    obtain ⟨k, hk⟩ := h
    have ub : 139110935 * x - 118178070528 < 13982496215608449111529 := by
      exact lt_of_le_of_lt (Nat.sub_le _ _) (by linarith only [b])
    exact (Nat.not_dvd_of_pos_of_lt (Nat.sub_pos_of_lt (by linarith only [a])) ub) ⟨k, hk⟩
  rcases Lucas13982496215608449111529.check.dvd_mul.mp hd with bad | bad
  · exact none p lo (ord.trans hi) bad
  · exact none q (lo.trans ord) hi bad

lemma pieces {p E : ℕ} (lo : 850 ≤ p) (hi : p ≤ 662890)
    (small : 31 ≤ E) (big : E ≤ 1768696639879 * p) :
    ∃ a b : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) = E ∧
      (∀ i ∈ a, i ∣ 1774757721945) ∧ (∀ i ∈ b, i ∣ 1774757721945) := by
  by_cases h : E ≤ 1768696639879
  · obtain ⟨a, ha, da⟩ := block E small h
    exact ⟨a, ∅, by simp [ha], fun i h => (da i h).1, by simp⟩
  let k := (E - 31) / p
  let r := (E - 31) % p
  have hr : r < p := Nat.mod_lt _ (by omega)
  have eqn : r + p * k = E - 31 := Nat.mod_add_div _ _
  have lk : 31 ≤ k := by
    by_contra hn
    have := Nat.mul_le_mul_left p (show k ≤ 30 by omega)
    omega
  have uk : k ≤ 1768696639879 := by
    by_contra hn
    have := Nat.mul_le_mul_left p (show 1768696639880 ≤ k by omega)
    omega
  obtain ⟨a, ha, da⟩ := block (r + 31) (by omega) (by omega)
  obtain ⟨b, hb, db⟩ := block k lk uk
  refine ⟨a, b, ?_, fun i h => (da i h).1, fun i h => (db i h).1⟩
  rw [ha, hb]
  omega


lemma three_blocks {p q E : ℕ} (lo : 850 ≤ p) (lt : p < q) (hi : q ≤ 662890)
    (small : 31 ≤ E) (big : E ≤ 1774757721945 * p + 1768696639879 * q) :
    ∃ a b c : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) + q * (∑ i ∈ c, i) = E ∧
      (∀ i ∈ a, i ∣ 1774757721945) ∧ (∀ i ∈ b, i ∣ 1774757721945) ∧ (∀ i ∈ c, i ∣ 1774757721945) := by
  by_cases low : E ≤ 1768696639879 * p
  · obtain ⟨a, b, hab, ha, hb⟩ := pieces lo (lt.le.trans hi) small low
    exact ⟨a, b, ∅, by simp [hab], ha, hb, by simp⟩
  by_cases high : 1774757721945 * p + 31 ≤ E
  · obtain ⟨a, c, hac, da, dc⟩ := pieces (lo.trans lt.le) hi
      (show 31 ≤ E - 1774757721945 * p by omega) (by omega)
    refine ⟨a, {1774757721945}, c, ?_, da, by simp, dc⟩
    rw [Finset.sum_singleton]
    omega
  obtain ⟨b, hb, db⟩ := block 887378860972 (by decide) (by decide)
  obtain ⟨a, c, hac, da, dc⟩ := pieces (lo.trans lt.le) hi
    (show 31 ≤ E - 887378860972 * p by omega) (by omega)
  refine ⟨a, b, c, ?_, da, fun i h => (db i h).1, dc⟩
  rw [hb]
  omega

lemma scaled {p : ℕ} (hp : p.Prime) (s : Finset ℕ) :
    (∑ x ∈ s.image (fun i => p * i), x) = p * ∑ i ∈ s, i := by
  rw [Finset.sum_image, Finset.mul_sum]
  intro i _ j _ eq
  exact Nat.eq_of_mul_eq_mul_left hp.pos eq

lemma scaled_proper {p q : ℕ} (hp : p.Prime) (hq : q.Prime) {i : ℕ}
    (hi : i ∣ 1774757721945) : p * i ∈ (1774757721945 * p * q).properDivisors := by
  have pp := hp.pos
  have dvd : p * i ∣ 1774757721945 * p := by
    obtain ⟨k, hk⟩ := hi
    exact ⟨k, by rw [hk]; ring⟩
  exact Nat.mem_properDivisors.mpr
    ⟨dvd_trans dvd (dvd_mul_right _ _),
      lt_of_le_of_lt (Nat.le_of_dvd (by positivity) dvd)
        (lt_mul_of_one_lt_right (by positivity) hq.one_lt)⟩

lemma remove_pieces {p q E : ℕ} (hp : p.Prime) (hq : q.Prime) (lo : 850 ≤ p)
    (lt : p < q)
    (hex : (∑ d ∈ (1774757721945 * p * q).properDivisors, d) = 1774757721945 * p * q + E)
    (ha : ∃ a b c : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) + q * (∑ i ∈ c, i) = E ∧
      (∀ i ∈ a, i ∣ 1774757721945) ∧ (∀ i ∈ b, i ∣ 1774757721945) ∧ (∀ i ∈ c, i ∣ 1774757721945)) :
    Nat.Pseudoperfect (1774757721945 * p * q) := by
  have pp := hp.pos
  have pq := hq.pos
  obtain ⟨a, b, c, hsum, da, db, dc⟩ := ha
  let u := b.image (fun i => p * i)
  let v := c.image (fun i => q * i)
  have np := hp.coprime_iff_not_dvd.mp (base_coprime hp (by omega))
  have nq := hq.coprime_iff_not_dvd.mp (base_coprime hq (by omega))
  have du : Disjoint a u := by
    refine Finset.disjoint_left.mpr ?_
    intro i hi hu
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hu
    exact np (dvd_trans (dvd_mul_right p j) (da _ hi))
  have dv : Disjoint (a ∪ u) v := by
    refine Finset.disjoint_left.mpr ?_
    intro i hi hv
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hv
    have hqi : q ∣ i := ⟨j, hj.symm⟩
    rcases Finset.mem_union.mp hi with ha | hu
    · exact nq (dvd_trans hqi (da i ha))
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hu
    rcases hq.dvd_mul.mp hqi with bad | good
    · exact (Nat.not_dvd_of_pos_of_lt pp lt) bad
    exact nq (dvd_trans good (db k hk))
  have sub : (a ∪ u) ∪ v ⊆ (1774757721945 * p * q).properDivisors := by
    intro i hi
    rcases Finset.mem_union.mp hi with hau | hv
    · rcases Finset.mem_union.mp hau with ha | hu
      · have hlt : 1774757721945 < 1774757721945 * p * q :=
          lt_trans (lt_mul_of_one_lt_right (by decide) hp.one_lt)
            (lt_mul_of_one_lt_right (by positivity) hq.one_lt)
        have h := da i ha
        exact Nat.mem_properDivisors.mpr
          ⟨dvd_trans (dvd_trans h (dvd_mul_right _ _)) (dvd_mul_right _ _),
            lt_of_le_of_lt (Nat.le_of_dvd (by decide) h) hlt⟩
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hu
      exact scaled_proper hp hq (db j hj)
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
    rw [mul_right_comm 1774757721945 p q]
    exact scaled_proper hq hp (dc j hj)
  have tot : (∑ i ∈ (a ∪ u) ∪ v, i) = E := by
    rw [Finset.sum_union dv, Finset.sum_union du]
    unfold u v
    rw [scaled hp b, scaled hq c, hsum]
  refine ⟨by positivity, (1774757721945 * p * q).properDivisors \ ((a ∪ u) ∪ v),
    Finset.sdiff_subset, ?_⟩
  have aux := Finset.sum_sdiff sub (f := fun i : ℕ => i)
  rw [tot, hex] at aux
  exact Nat.add_right_cancel aux

set_option maxHeartbeats 2000000 in
lemma two_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (lo : 850 ≤ p) (lt : p < q)
    (bound : 1774757721945 * p * q < 10 ^ 21) : ¬ Nat.Weird (1774757721945 * p * q) := by
  intro hw
  have ppos := hp.pos
  have qpos := hq.pos
  have hbp := (base_coprime hp (by omega)).symm
  have hq' : (1774757721945 * p).Coprime q :=
    ((base_coprime hq (by omega)).mul_right
      ((Nat.coprime_primes hq hp).mpr (Ne.symm lt.ne))).symm
  have sig : (∑ d ∈ (1774757721945 * p * q).divisors, d) = 3545342115840 * (p+1) * (q+1) := by
    rw [hq'.sum_divisors_mul, hbp.sum_divisors_mul, sigma_base, sigma_prime hp, sigma_prime hq]
  have pos : 1774757721945 * p * q ≠ 0 := by positivity
  rw [← Nat.insert_self_properDivisors pos, Finset.sum_insert Nat.self_notMem_properDivisors] at sig
  have hab : 1774757721945 * p * q < ∑ d ∈ (1774757721945 * p * q).properDivisors, d := hw.1
  obtain ⟨E, hE⟩ := Nat.exists_eq_add_of_le hab.le
  have hpos : 0 < E := by omega
  have he : E + 4173328050 * (p * q) = 3545342115840 * (p + q + 1) := by
    rw [hE] at sig
    linarith only [sig]
  have hprod : 850 * p + 850 * q ≤ p * q + 850 * 850 := by
    nlinarith only [lo, show 850 ≤ q from lo.trans lt.le]
  have hi : q ≤ 662890 := by
    have l := Nat.mul_le_mul_right q (Nat.mul_le_mul_left 1774757721945 lo)
    rw [mul_assoc] at l bound
    omega
  have gap : p+2 ≤ q := by
    obtain ⟨a, ha⟩ := hp.odd_of_ne_two (by omega)
    obtain ⟨b, hb⟩ := hq.odd_of_ne_two (by omega)
    omega
  have big : E ≤ 1774757721945 * p + 1768696639879 * q := by
    linarith only [lo, gap, hprod, he]
  have ne : E ≠ 30 := by
    intro eq
    exact not_thirty lo lt.le hi (by rw [eq] at he; exact he)
  have small : 31 ≤ E := by
    have div {e u v : ℕ} (pos : 0 < e) (bad : e ≠ 30) (eq : e + 30*u = 30*v) : 31 ≤ e := by
      omega
    exact div (u := 139110935*(p*q)) (v := 118178070528*(p+q+1)) hpos ne (by linarith only [he])
  apply hw.2
  exact remove_pieces hp hq lo lt hE (three_blocks lo lt hi small big)

lemma cutoff {p : ℕ} (hp : p.Prime) (hl : 195 ≤ p)
    (hd : Nat.Deficient (1774757721945 * p)) : 850 ≤ p := by
  have small := small_sum hd
  rw [(base_coprime hp hl).symm.sum_divisors_mul, sigma_base, sigma_prime hp] at small
  omega

end V59

namespace V3481

lemma base_coprime {p : ℕ} (hp : p.Prime) (hl : 195 ≤ p) :
    p.Coprime 104710705594755 := by
  rw [show 104710705594755 = 3 * 5 * 13 * 19 * 23 * 31 * 59^3 * 193 by decide]
  have h : ∀ k : ℕ, 0 < k → k ≤ 193 → p.Coprime k := by
    intro k hk le
    exact hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hk (by omega))
  have c0 : p.Coprime (3) := by
    exact h 3 (by decide) (by decide)
  have c1 : p.Coprime (5) := by
    exact h 5 (by decide) (by decide)
  have c2 : p.Coprime (13) := by
    exact h 13 (by decide) (by decide)
  have c3 : p.Coprime (19) := by
    exact h 19 (by decide) (by decide)
  have c4 : p.Coprime (23) := by
    exact h 23 (by decide) (by decide)
  have c5 : p.Coprime (31) := by
    exact h 31 (by decide) (by decide)
  have c6 : p.Coprime (59^3) := by
    apply Nat.Coprime.pow_right
    exact h 59 (by decide) (by decide)
  have c7 : p.Coprime (193) := by
    exact h 193 (by decide) (by decide)
  exact (((((((c0.mul_right c1).mul_right c2).mul_right c3).mul_right c4).mul_right c5).mul_right c6).mul_right c7)

set_option maxHeartbeats 1500000 in
lemma sigma_base : (∑ d ∈ Nat.divisors 104710705594755, d) = 209176186060800 := by
  have h59 : (∑ d ∈ ((59 : ℕ)^3).divisors, d) = ∑ i ∈ Finset.range (3+1), (59 : ℕ)^i :=
    Nat.sum_divisors_prime_pow (by norm_num)
  rw [show 104710705594755 = 3 * 5 * 13 * 19 * 23 * 31 * 59^3 * 193 by decide,
    (show Nat.Coprime (3 * 5 * 13 * 19 * 23 * 31 * 59^3) (193) by decide).sum_divisors_mul,
    (show Nat.Coprime (3 * 5 * 13 * 19 * 23 * 31) (59^3) by decide).sum_divisors_mul,
    (show Nat.Coprime (3 * 5 * 13 * 19 * 23) (31) by decide).sum_divisors_mul,
    (show Nat.Coprime (3 * 5 * 13 * 19) (23) by decide).sum_divisors_mul,
    (show Nat.Coprime (3 * 5 * 13) (19) by decide).sum_divisors_mul,
    (show Nat.Coprime (3 * 5) (13) by decide).sum_divisors_mul,
    (show Nat.Coprime (3) (5) by decide).sum_divisors_mul,
    sigma_prime (show Nat.Prime 3 by norm_num),
    sigma_prime (show Nat.Prime 5 by norm_num),
    sigma_prime (show Nat.Prime 13 by norm_num),
    sigma_prime (show Nat.Prime 19 by norm_num),
    sigma_prime (show Nat.Prime 23 by norm_num),
    sigma_prime (show Nat.Prime 31 by norm_num),
    h59,
    sigma_prime (show Nat.Prime 193 by norm_num)]
  norm_num [Finset.sum_range_succ]

def covers (m k : ℕ) : Prop :=
  ∀ r : ℕ, 31 ≤ r → r ≤ k →
    ∃ s : Finset ℕ, (∑ x ∈ s, x) = r ∧ ∀ x ∈ s, x ∣ 104710705594755 ∧ x ≤ m

set_option maxHeartbeats 2000000 in
lemma seed : covers 31 69 := by
  intro r lo hi
  interval_cases r
  · exact ⟨{3, 13, 15}, by decide, by decide⟩
  · exact ⟨{1, 3, 13, 15}, by decide, by decide⟩
  · exact ⟨{5, 13, 15}, by decide, by decide⟩
  · exact ⟨{1, 5, 13, 15}, by decide, by decide⟩
  · exact ⟨{3, 13, 19}, by decide, by decide⟩
  · exact ⟨{3, 5, 13, 15}, by decide, by decide⟩
  · exact ⟨{1, 3, 5, 13, 15}, by decide, by decide⟩
  · exact ⟨{1, 5, 13, 19}, by decide, by decide⟩
  · exact ⟨{5, 15, 19}, by decide, by decide⟩
  · exact ⟨{3, 5, 13, 19}, by decide, by decide⟩
  · exact ⟨{1, 3, 5, 13, 19}, by decide, by decide⟩
  · exact ⟨{3, 5, 15, 19}, by decide, by decide⟩
  · exact ⟨{1, 3, 5, 15, 19}, by decide, by decide⟩
  · exact ⟨{3, 5, 13, 23}, by decide, by decide⟩
  · exact ⟨{1, 3, 5, 13, 23}, by decide, by decide⟩
  · exact ⟨{3, 5, 15, 23}, by decide, by decide⟩
  · exact ⟨{13, 15, 19}, by decide, by decide⟩
  · exact ⟨{1, 13, 15, 19}, by decide, by decide⟩
  · exact ⟨{5, 13, 31}, by decide, by decide⟩
  · exact ⟨{3, 13, 15, 19}, by decide, by decide⟩
  · exact ⟨{1, 3, 13, 15, 19}, by decide, by decide⟩
  · exact ⟨{5, 13, 15, 19}, by decide, by decide⟩
  · exact ⟨{1, 5, 13, 15, 19}, by decide, by decide⟩
  · exact ⟨{3, 13, 15, 23}, by decide, by decide⟩
  · exact ⟨{3, 5, 13, 15, 19}, by decide, by decide⟩
  · exact ⟨{1, 3, 5, 13, 15, 19}, by decide, by decide⟩
  · exact ⟨{1, 5, 13, 15, 23}, by decide, by decide⟩
  · exact ⟨{3, 13, 19, 23}, by decide, by decide⟩
  · exact ⟨{3, 5, 13, 15, 23}, by decide, by decide⟩
  · exact ⟨{1, 3, 5, 13, 15, 23}, by decide, by decide⟩
  · exact ⟨{1, 5, 13, 19, 23}, by decide, by decide⟩
  · exact ⟨{5, 15, 19, 23}, by decide, by decide⟩
  · exact ⟨{3, 5, 13, 19, 23}, by decide, by decide⟩
  · exact ⟨{1, 3, 5, 13, 19, 23}, by decide, by decide⟩
  · exact ⟨{3, 5, 15, 19, 23}, by decide, by decide⟩
  · exact ⟨{1, 3, 5, 15, 19, 23}, by decide, by decide⟩
  · exact ⟨{3, 5, 13, 15, 31}, by decide, by decide⟩
  · exact ⟨{1, 3, 5, 13, 15, 31}, by decide, by decide⟩
  · exact ⟨{1, 5, 13, 19, 31}, by decide, by decide⟩

lemma grow {m k d : ℕ} (prev : covers m k) (large : m < d)
    (div : d ∣ 104710705594755) (gap : d + 30 ≤ k) : covers d (k + d) := by
  intro r lo hi
  by_cases h : r ≤ k
  · obtain ⟨s, total, ok⟩ := prev r lo h
    exact ⟨s, total, fun x hx => ⟨(ok x hx).1, (ok x hx).2.trans large.le⟩⟩
  obtain ⟨s, total, ok⟩ := prev (r - d) (by omega) (by omega)
  have fresh : d ∉ s := fun hd => (not_le_of_gt large) (ok d hd).2
  refine ⟨insert d s, ?_, ?_⟩
  · rw [Finset.sum_insert fresh, total]
    omega
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl | hxs
  · exact ⟨div, le_rfl⟩
  exact ⟨(ok x hxs).1, (ok x hxs).2.trans large.le⟩

def chain (last total : ℕ) (target endVal : ℕ) : List ℕ → Bool
  | [] => decide (last = target ∧ total = endVal)
  | d :: ds => decide (last < d ∧ d ∣ 104710705594755 ∧ d+30 ≤ total) &&
      chain d (total+d) target endVal ds

lemma follow {m k u v : ℕ} (ds : List ℕ) (h : covers m k)
    (ok : chain m k u v ds = true) : covers u v := by
  induction ds generalizing m k with
  | nil =>
    simp only [chain, decide_eq_true_eq] at ok
    rw [← ok.1, ← ok.2]
    exact h
  | cons d ds ih =>
    simp only [chain, Bool.and_eq_true, decide_eq_true_eq] at ok
    exact ih (grow h ok.1.1 ok.1.2.1 ok.1.2.2) ok.2

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
lemma block : covers 34903568531585 104464929217605 :=
  follow [
    39, 69, 115, 247, 465, 965, 1829, 3705, 6785,
    13547, 27435, 55005, 107911, 216353, 421705, 799273, 1640613, 3289299,
    6366749, 12897105, 19775561, 20120829, 20826823, 21042645, 22167015, 22817955, 22944805,
    23618585, 24356793, 24880595, 26201487, 26654017, 26833755, 30754635, 31171647, 31833745,
    32265389, 33534715, 33989423, 37229295, 38294481, 39218565, 39638147, 40048905, 40594655,
    42188835, 43669145, 46356477, 47157107, 50728613, 51070695, 51952745, 58533015, 59326683,
    61408321, 62480469, 63824135, 64689547, 68834415, 70855755, 74641785, 77260795, 79962051,
    82767737, 87190259, 89750623, 95501235, 96796167, 98877805, 100604145, 101968269, 104134115,
    105546103, 118914441, 120968231, 121783965, 131007435, 133270085, 141471321, 146435227, 152185839,
    154259689, 155858235, 161326945, 165942751, 169947115, 184224963, 191472405, 194068641, 198190735,
    200878067, 231782385, 235785535, 248303211, 253643065, 261570777, 269251869, 270748699, 293591021,
    296633415, 307041605, 312402345, 316638309, 323447735, 362904693, 395709637, 399810255, 413838685,
    435951295, 439305681, 448753115, 462779067, 479016929, 483980835, 497828253, 509841345, 515295911,
    527730515, 594572205, 602634201, 604841155, 613042391, 707356605, 732176135, 753124793, 760929195,
    771298445, 812246097, 829713755, 880773063, 911677381, 921124815, 970343205, 1004390335, 1166758099,
    1187128911, 1228782557, 1241516055, 1307853885, 1346259345, 1353743495, 1437050787, 1467955105, 1545887733,
    1572587003, 1583191545, 1814523465, 1839127173, 1903657951, 1978548185, 2005375957, 2196528405, 2259374379,
    2313895335, 2395084645, 2489141265, 2576479555, 2735032143, 2782269313, 3013171005, 3065211955, 3500274297,
    3686347671, 3765623965, 3816683273, 4061230485, 4403865315, 4558386905, 4717761009, 5144225281, 5710973853,
    5833790495, 5935644555, 6016127871, 6143912785, 6227220077, 7185253935, 7729438665, 7862935015, 8346807939,
    9101321651, 9195635865, 9518289755, 9790622309, 10026879785, 11296871895, 11450049819, 11851805953, 13675160715,
    13911346565, 15432675843, 15974173241, 17321870239, 17501371485, 18431738355, 18681660231, 19083416365, 23346868583,
    23588805045, 25721126405, 27303964953, 28261998811, 28554869265, 29371866927, 30080639355, 31136100385, 35555417859,
    36169501069, 41734039695, 45506608255, 47922519723, 48953111545, 51965610717, 57250249095, 59259029765, 70040605749,
    77163379215, 79870866205, 84785996433, 86609351195, 93408301155, 108508503207, 116734342915, 118317181463, 136519824765,
    141309994055, 146859334635, 177777089295, 180847505345, 225184313107, 239612598615, 259828053585, 303509291579, 350203028745,
    354951544389, 367405984543, 423929982165, 536977977409, 542542516035, 591585907315, 675552939321, 910527874737, 1102217953629,
    1125921565535, 1517546457895, 1610933932227, 1774757721945, 1837029922715, 2684889887045, 3377764696605, 4552639373685, 5511089768145,
    6980713706317, 8054669661135, 20942141118951, 34903568531585] seed (by decide)

namespace Lucas262288667

def digit (n : ℕ) (b : Bool) : ℕ := if b then n + n + 1 else n + n

def squareBit (a : ZMod 262288667) (b : Bool) : ZMod 262288667 :=
  if b then a * a * 2 else a * a

lemma powerBits (l : List Bool) (n : ℕ) :
    (2 : ZMod 262288667) ^ (l.foldl digit n) =
      l.foldl squareBit ((2 : ZMod 262288667) ^ n) := by
  induction l generalizing n with
  | nil => rfl
  | cons b l ih =>
    rw [List.foldl_cons, List.foldl_cons, ih]
    cases b <;> simp only [digit, squareBit, Bool.false_eq_true, if_false, if_true, pow_succ, pow_add]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase0 :
    (2 : ZMod 262288667) ^ ((262288667 - 1 : ℕ) / 1) = 1 := by
  rw [show (262288667 - 1 : ℕ) / 1 =
        [true, true, true, true, true, false, true, false, false, false, true, false, false, false, true, true, false, true, false, true, false, false, false, true, true, false, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase1 :
    (2 : ZMod 262288667) ^ ((262288667 - 1 : ℕ) / 2) ≠ 1 := by
  rw [show (262288667 - 1 : ℕ) / 2 =
        [true, true, true, true, true, false, true, false, false, false, true, false, false, false, true, true, false, true, false, true, false, false, false, true, true, false, true].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase2 :
    (2 : ZMod 262288667) ^ ((262288667 - 1 : ℕ) / 10957) ≠ 1 := by
  rw [show (262288667 - 1 : ℕ) / 10957 =
        [true, false, true, true, true, false, true, true, false, false, false, false, false, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase3 :
    (2 : ZMod 262288667) ^ ((262288667 - 1 : ℕ) / 11969) ≠ 1 := by
  rw [show (262288667 - 1 : ℕ) / 11969 =
        [true, false, true, false, true, false, true, true, false, false, true, true, false, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxHeartbeats 3000000 in
lemma check : Nat.Prime 262288667 := by
  apply lucas_primality 262288667 2
  · simpa using powerCase0
  intro r hr hdiv
  rw [show 262288667 - 1 = (2 * 10957 * 11969 : ℕ) by decide] at hdiv
  simp only [hr.dvd_mul] at hdiv
  rcases hdiv with (h | h) | h
  · have eq : r = 2 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase1
  · have eq : r = 10957 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase2
  · have eq : r = 11969 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase3

end Lucas262288667

namespace Lucas1244822013583

def digit (n : ℕ) (b : Bool) : ℕ := if b then n + n + 1 else n + n

def squareBit (a : ZMod 1244822013583) (b : Bool) : ZMod 1244822013583 :=
  if b then a * a * 7 else a * a

lemma powerBits (l : List Bool) (n : ℕ) :
    (7 : ZMod 1244822013583) ^ (l.foldl digit n) =
      l.foldl squareBit ((7 : ZMod 1244822013583) ^ n) := by
  induction l generalizing n with
  | nil => rfl
  | cons b l ih =>
    rw [List.foldl_cons, List.foldl_cons, ih]
    cases b <;> simp only [digit, squareBit, Bool.false_eq_true, if_false, if_true, pow_succ, pow_add]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase0 :
    (7 : ZMod 1244822013583) ^ ((1244822013583 - 1 : ℕ) / 1) = 1 := by
  rw [show (1244822013583 - 1 : ℕ) / 1 =
        [true, false, false, true, false, false, false, false, true, true, true, false, true, false, true, false, true, false, false, true, false, true, true, false, false, true, false, false, false, false, true, true, false, true, false, false, false, true, true, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase1 :
    (7 : ZMod 1244822013583) ^ ((1244822013583 - 1 : ℕ) / 2) ≠ 1 := by
  rw [show (1244822013583 - 1 : ℕ) / 2 =
        [true, false, false, true, false, false, false, false, true, true, true, false, true, false, true, false, true, false, false, true, false, true, true, false, false, true, false, false, false, false, true, true, false, true, false, false, false, true, true, true].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase2 :
    (7 : ZMod 1244822013583) ^ ((1244822013583 - 1 : ℕ) / 3) ≠ 1 := by
  rw [show (1244822013583 - 1 : ℕ) / 3 =
        [true, true, false, false, false, false, false, true, false, false, true, true, true, false, false, false, true, true, false, false, true, false, false, false, false, true, false, true, true, false, false, true, true, false, true, true, false, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase3 :
    (7 : ZMod 1244822013583) ^ ((1244822013583 - 1 : ℕ) / 7) ≠ 1 := by
  rw [show (1244822013583 - 1 : ℕ) / 7 =
        [true, false, true, false, false, true, false, true, true, false, false, true, true, true, true, false, false, true, true, false, false, false, true, false, true, false, false, true, false, true, true, false, false, false, false, false, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase4 :
    (7 : ZMod 1244822013583) ^ ((1244822013583 - 1 : ℕ) / 113) ≠ 1 := by
  rw [show (1244822013583 - 1 : ℕ) / 113 =
        [true, false, true, false, false, true, false, false, false, false, true, false, false, true, true, true, false, false, true, false, true, true, false, true, true, false, false, true, true, false, true, true, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase5 :
    (7 : ZMod 1244822013583) ^ ((1244822013583 - 1 : ℕ) / 262288667) ≠ 1 := by
  rw [show (1244822013583 - 1 : ℕ) / 262288667 =
        [true, false, false, true, false, true, false, false, false, true, false, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxHeartbeats 3000000 in
lemma check : Nat.Prime 1244822013583 := by
  apply lucas_primality 1244822013583 7
  · simpa using powerCase0
  intro r hr hdiv
  rw [show 1244822013583 - 1 = (2 * 3 * 7 * 113 * 262288667 : ℕ) by decide] at hdiv
  simp only [hr.dvd_mul] at hdiv
  rcases hdiv with (((h | h) | h) | h) | h
  · have eq : r = 2 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase1
  · have eq : r = 3 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase2
  · have eq : r = 7 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase3
  · have eq : r = 113 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase4
  · have eq : r = 262288667 := (Nat.prime_dvd_prime_iff_eq hr Lucas262288667.check).mp h
    subst r
    exact powerCase5

end Lucas1244822013583

set_option maxHeartbeats 2500000 in
lemma not_thirty {p q : ℕ} (lo : 853 ≤ p) (ord : p ≤ q) (hi : q ≤ 11195)
    (he : 30 + 245225128710 * (p * q) = 209176186060800 * (p + q + 1)) : False := by
  have h1 : 6972539535360 ≤ 8174170957 * p := by linarith only [lo]
  have h2 : 6972539535360 ≤ 8174170957 * q := by linarith only [lo, ord]
  have eqn : (8174170957 * p - 6972539535360) * (8174170957 * q - 6972539535360) =
      1244822013583 * 39100611791261 := by
    have a := Nat.sub_add_cancel h1
    have b := Nat.sub_add_cancel h2
    have prod : (8174170957*p - 6972539535360 + 6972539535360) * (8174170957*q - 6972539535360 + 6972539535360) =
        8174170957*p*(8174170957*q) := by rw [a, b]
    linarith only [a, b, prod, he]
  have hd : 1244822013583 ∣ (8174170957 * p - 6972539535360) * (8174170957 * q - 6972539535360) :=
    ⟨39100611791261, eqn⟩
  have none : ∀ x : ℕ, 853 ≤ x → x ≤ 11195 → ¬ 1244822013583 ∣ 8174170957 * x - 6972539535360 := by
    clear hd eqn he
    intro x a b h
    obtain ⟨k, hk⟩ := h
    have hxs : 6972539535360 ≤ 8174170957 * x := by omega
    have heq := Nat.sub_add_cancel hxs
    rw [hk] at heq
    have eq : x + 1244822013583 * (5730742042*x) = 1244822013583 * (872718944291*k + 4888303127618) + 1123486194466 := by
      linarith only [heq]
    have le : 5730742042*x ≤ 872718944291*k + 4888303127618 := by
      by_contra! bad
      have hbad := Nat.mul_le_mul_left 1244822013583 (Nat.succ_le_of_lt bad)
      linarith only [hbad, eq, Nat.zero_le x]
    have hle := Nat.mul_le_mul_left 1244822013583 le
    linarith only [hle, eq, b]
  rcases Lucas1244822013583.check.dvd_mul.mp hd with bad | bad
  · exact none p lo (ord.trans hi) bad
  · exact none q (lo.trans ord) hi bad

lemma pieces {p E : ℕ} (lo : 853 ≤ p) (hi : p ≤ 11195)
    (small : 31 ≤ E) (big : E ≤ 104464929217605 * p) :
    ∃ a b : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) = E ∧
      (∀ i ∈ a, i ∣ 104710705594755) ∧ (∀ i ∈ b, i ∣ 104710705594755) := by
  by_cases h : E ≤ 104464929217605
  · obtain ⟨a, ha, da⟩ := block E small h
    exact ⟨a, ∅, by simp [ha], fun i h => (da i h).1, by simp⟩
  let k := (E - 31) / p
  let r := (E - 31) % p
  have hr : r < p := Nat.mod_lt _ (by omega)
  have eqn : r + p * k = E - 31 := Nat.mod_add_div _ _
  have lk : 31 ≤ k := by
    by_contra hn
    have := Nat.mul_le_mul_left p (show k ≤ 30 by omega)
    omega
  have uk : k ≤ 104464929217605 := by
    by_contra hn
    have := Nat.mul_le_mul_left p (show 104464929217606 ≤ k by omega)
    omega
  obtain ⟨a, ha, da⟩ := block (r + 31) (by omega) (by omega)
  obtain ⟨b, hb, db⟩ := block k lk uk
  refine ⟨a, b, ?_, fun i h => (da i h).1, fun i h => (db i h).1⟩
  rw [ha, hb]
  omega


lemma three_blocks {p q E : ℕ} (lo : 853 ≤ p) (lt : p < q) (hi : q ≤ 11195)
    (small : 31 ≤ E) (big : E ≤ 104710705594755 * p + 104464929217605 * q) :
    ∃ a b c : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) + q * (∑ i ∈ c, i) = E ∧
      (∀ i ∈ a, i ∣ 104710705594755) ∧ (∀ i ∈ b, i ∣ 104710705594755) ∧ (∀ i ∈ c, i ∣ 104710705594755) := by
  by_cases low : E ≤ 104464929217605 * p
  · obtain ⟨a, b, hab, ha, hb⟩ := pieces lo (lt.le.trans hi) small low
    exact ⟨a, b, ∅, by simp [hab], ha, hb, by simp⟩
  by_cases high : 104710705594755 * p + 31 ≤ E
  · obtain ⟨a, c, hac, da, dc⟩ := pieces (lo.trans lt.le) hi
      (show 31 ≤ E - 104710705594755 * p by omega) (by omega)
    refine ⟨a, {104710705594755}, c, ?_, da, by simp, dc⟩
    rw [Finset.sum_singleton]
    omega
  obtain ⟨b, hb, db⟩ := block 52355352797377 (by decide) (by decide)
  obtain ⟨a, c, hac, da, dc⟩ := pieces (lo.trans lt.le) hi
    (show 31 ≤ E - 52355352797377 * p by omega) (by omega)
  refine ⟨a, b, c, ?_, da, fun i h => (db i h).1, dc⟩
  rw [hb]
  omega

lemma scaled {p : ℕ} (hp : p.Prime) (s : Finset ℕ) :
    (∑ x ∈ s.image (fun i => p * i), x) = p * ∑ i ∈ s, i := by
  rw [Finset.sum_image, Finset.mul_sum]
  intro i _ j _ eq
  exact Nat.eq_of_mul_eq_mul_left hp.pos eq

lemma scaled_proper {p q : ℕ} (hp : p.Prime) (hq : q.Prime) {i : ℕ}
    (hi : i ∣ 104710705594755) : p * i ∈ (104710705594755 * p * q).properDivisors := by
  have pp := hp.pos
  have dvd : p * i ∣ 104710705594755 * p := by
    obtain ⟨k, hk⟩ := hi
    exact ⟨k, by rw [hk]; ring⟩
  exact Nat.mem_properDivisors.mpr
    ⟨dvd_trans dvd (dvd_mul_right _ _),
      lt_of_le_of_lt (Nat.le_of_dvd (by positivity) dvd)
        (lt_mul_of_one_lt_right (by positivity) hq.one_lt)⟩

lemma remove_pieces {p q E : ℕ} (hp : p.Prime) (hq : q.Prime) (lo : 853 ≤ p)
    (lt : p < q)
    (hex : (∑ d ∈ (104710705594755 * p * q).properDivisors, d) = 104710705594755 * p * q + E)
    (ha : ∃ a b c : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) + q * (∑ i ∈ c, i) = E ∧
      (∀ i ∈ a, i ∣ 104710705594755) ∧ (∀ i ∈ b, i ∣ 104710705594755) ∧ (∀ i ∈ c, i ∣ 104710705594755)) :
    Nat.Pseudoperfect (104710705594755 * p * q) := by
  have pp := hp.pos
  have pq := hq.pos
  obtain ⟨a, b, c, hsum, da, db, dc⟩ := ha
  let u := b.image (fun i => p * i)
  let v := c.image (fun i => q * i)
  have np := hp.coprime_iff_not_dvd.mp (base_coprime hp (by omega))
  have nq := hq.coprime_iff_not_dvd.mp (base_coprime hq (by omega))
  have du : Disjoint a u := by
    refine Finset.disjoint_left.mpr ?_
    intro i hi hu
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hu
    exact np (dvd_trans (dvd_mul_right p j) (da _ hi))
  have dv : Disjoint (a ∪ u) v := by
    refine Finset.disjoint_left.mpr ?_
    intro i hi hv
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hv
    have hqi : q ∣ i := ⟨j, hj.symm⟩
    rcases Finset.mem_union.mp hi with ha | hu
    · exact nq (dvd_trans hqi (da i ha))
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hu
    rcases hq.dvd_mul.mp hqi with bad | good
    · exact (Nat.not_dvd_of_pos_of_lt pp lt) bad
    exact nq (dvd_trans good (db k hk))
  have sub : (a ∪ u) ∪ v ⊆ (104710705594755 * p * q).properDivisors := by
    intro i hi
    rcases Finset.mem_union.mp hi with hau | hv
    · rcases Finset.mem_union.mp hau with ha | hu
      · have hlt : 104710705594755 < 104710705594755 * p * q :=
          lt_trans (lt_mul_of_one_lt_right (by decide) hp.one_lt)
            (lt_mul_of_one_lt_right (by positivity) hq.one_lt)
        have h := da i ha
        exact Nat.mem_properDivisors.mpr
          ⟨dvd_trans (dvd_trans h (dvd_mul_right _ _)) (dvd_mul_right _ _),
            lt_of_le_of_lt (Nat.le_of_dvd (by decide) h) hlt⟩
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hu
      exact scaled_proper hp hq (db j hj)
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
    rw [mul_right_comm 104710705594755 p q]
    exact scaled_proper hq hp (dc j hj)
  have tot : (∑ i ∈ (a ∪ u) ∪ v, i) = E := by
    rw [Finset.sum_union dv, Finset.sum_union du]
    unfold u v
    rw [scaled hp b, scaled hq c, hsum]
  refine ⟨by positivity, (104710705594755 * p * q).properDivisors \ ((a ∪ u) ∪ v),
    Finset.sdiff_subset, ?_⟩
  have aux := Finset.sum_sdiff sub (f := fun i : ℕ => i)
  rw [tot, hex] at aux
  exact Nat.add_right_cancel aux

set_option maxHeartbeats 2000000 in
lemma two_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (lo : 853 ≤ p) (lt : p < q)
    (bound : 104710705594755 * p * q < 10 ^ 21) : ¬ Nat.Weird (104710705594755 * p * q) := by
  intro hw
  have ppos := hp.pos
  have qpos := hq.pos
  have hbp := (base_coprime hp (by omega)).symm
  have hq' : (104710705594755 * p).Coprime q :=
    ((base_coprime hq (by omega)).mul_right
      ((Nat.coprime_primes hq hp).mpr (Ne.symm lt.ne))).symm
  have sig : (∑ d ∈ (104710705594755 * p * q).divisors, d) = 209176186060800 * (p+1) * (q+1) := by
    rw [hq'.sum_divisors_mul, hbp.sum_divisors_mul, sigma_base, sigma_prime hp, sigma_prime hq]
  have pos : 104710705594755 * p * q ≠ 0 := by positivity
  rw [← Nat.insert_self_properDivisors pos, Finset.sum_insert Nat.self_notMem_properDivisors] at sig
  have hab : 104710705594755 * p * q < ∑ d ∈ (104710705594755 * p * q).properDivisors, d := hw.1
  obtain ⟨E, hE⟩ := Nat.exists_eq_add_of_le hab.le
  have hpos : 0 < E := by omega
  have he : E + 245225128710 * (p * q) = 209176186060800 * (p + q + 1) := by
    rw [hE] at sig
    linarith only [sig]
  have hprod : 853 * p + 853 * q ≤ p * q + 853 * 853 := by
    nlinarith only [lo, show 853 ≤ q from lo.trans lt.le]
  have hi : q ≤ 11195 := by
    have l := Nat.mul_le_mul_right q (Nat.mul_le_mul_left 104710705594755 lo)
    rw [mul_assoc] at l bound
    omega
  have gap : p+2 ≤ q := by
    obtain ⟨a, ha⟩ := hp.odd_of_ne_two (by omega)
    obtain ⟨b, hb⟩ := hq.odd_of_ne_two (by omega)
    omega
  have big : E ≤ 104710705594755 * p + 104464929217605 * q := by
    linarith only [lo, gap, hprod, he]
  have ne : E ≠ 30 := by
    intro eq
    exact not_thirty lo lt.le hi (by rw [eq] at he; exact he)
  have small : 31 ≤ E := by
    have div {e u v : ℕ} (pos : 0 < e) (bad : e ≠ 30) (eq : e + 30*u = 30*v) : 31 ≤ e := by
      omega
    exact div (u := 8174170957*(p*q)) (v := 6972539535360*(p+q+1)) hpos ne (by linarith only [he])
  apply hw.2
  exact remove_pieces hp hq lo lt hE (three_blocks lo lt hi small big)

lemma cutoff {p : ℕ} (hp : p.Prime) (hl : 195 ≤ p)
    (hd : Nat.Deficient (104710705594755 * p)) : 853 ≤ p := by
  have small := small_sum hd
  rw [(base_coprime hp hl).symm.sum_divisors_mul, sigma_base, sigma_prime hp] at small
  omega

end V3481

namespace V193

lemma base_coprime {p : ℕ} (hp : p.Prime) (hl : 195 ≤ p) :
    p.Coprime 5805563395515 := by
  rw [show 5805563395515 = 3 * 5 * 13 * 19 * 23 * 31 * 59 * 193^2 by decide]
  have h : ∀ k : ℕ, 0 < k → k ≤ 193 → p.Coprime k := by
    intro k hk le
    exact hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hk (by omega))
  have c0 : p.Coprime (3) := by
    exact h 3 (by decide) (by decide)
  have c1 : p.Coprime (5) := by
    exact h 5 (by decide) (by decide)
  have c2 : p.Coprime (13) := by
    exact h 13 (by decide) (by decide)
  have c3 : p.Coprime (19) := by
    exact h 19 (by decide) (by decide)
  have c4 : p.Coprime (23) := by
    exact h 23 (by decide) (by decide)
  have c5 : p.Coprime (31) := by
    exact h 31 (by decide) (by decide)
  have c6 : p.Coprime (59) := by
    exact h 59 (by decide) (by decide)
  have c7 : p.Coprime (193^2) := by
    apply Nat.Coprime.pow_right
    exact h 193 (by decide) (by decide)
  exact (((((((c0.mul_right c1).mul_right c2).mul_right c3).mul_right c4).mul_right c5).mul_right c6).mul_right c7)

set_option maxHeartbeats 1500000 in
lemma sigma_base : (∑ d ∈ Nat.divisors 5805563395515, d) = 11594509516800 := by
  have h193 : (∑ d ∈ ((193 : ℕ)^2).divisors, d) = ∑ i ∈ Finset.range (2+1), (193 : ℕ)^i :=
    Nat.sum_divisors_prime_pow (by norm_num)
  rw [show 5805563395515 = 3 * 5 * 13 * 19 * 23 * 31 * 59 * 193^2 by decide,
    (show Nat.Coprime (3 * 5 * 13 * 19 * 23 * 31 * 59) (193^2) by decide).sum_divisors_mul,
    (show Nat.Coprime (3 * 5 * 13 * 19 * 23 * 31) (59) by decide).sum_divisors_mul,
    (show Nat.Coprime (3 * 5 * 13 * 19 * 23) (31) by decide).sum_divisors_mul,
    (show Nat.Coprime (3 * 5 * 13 * 19) (23) by decide).sum_divisors_mul,
    (show Nat.Coprime (3 * 5 * 13) (19) by decide).sum_divisors_mul,
    (show Nat.Coprime (3 * 5) (13) by decide).sum_divisors_mul,
    (show Nat.Coprime (3) (5) by decide).sum_divisors_mul,
    sigma_prime (show Nat.Prime 3 by norm_num),
    sigma_prime (show Nat.Prime 5 by norm_num),
    sigma_prime (show Nat.Prime 13 by norm_num),
    sigma_prime (show Nat.Prime 19 by norm_num),
    sigma_prime (show Nat.Prime 23 by norm_num),
    sigma_prime (show Nat.Prime 31 by norm_num),
    sigma_prime (show Nat.Prime 59 by norm_num),
    h193]
  norm_num [Finset.sum_range_succ]

def covers (m k : ℕ) : Prop :=
  ∀ r : ℕ, 31 ≤ r → r ≤ k →
    ∃ s : Finset ℕ, (∑ x ∈ s, x) = r ∧ ∀ x ∈ s, x ∣ 5805563395515 ∧ x ≤ m

set_option maxHeartbeats 2000000 in
lemma seed : covers 31 69 := by
  intro r lo hi
  interval_cases r
  · exact ⟨{3, 13, 15}, by decide, by decide⟩
  · exact ⟨{1, 3, 13, 15}, by decide, by decide⟩
  · exact ⟨{5, 13, 15}, by decide, by decide⟩
  · exact ⟨{1, 5, 13, 15}, by decide, by decide⟩
  · exact ⟨{3, 13, 19}, by decide, by decide⟩
  · exact ⟨{3, 5, 13, 15}, by decide, by decide⟩
  · exact ⟨{1, 3, 5, 13, 15}, by decide, by decide⟩
  · exact ⟨{1, 5, 13, 19}, by decide, by decide⟩
  · exact ⟨{5, 15, 19}, by decide, by decide⟩
  · exact ⟨{3, 5, 13, 19}, by decide, by decide⟩
  · exact ⟨{1, 3, 5, 13, 19}, by decide, by decide⟩
  · exact ⟨{3, 5, 15, 19}, by decide, by decide⟩
  · exact ⟨{1, 3, 5, 15, 19}, by decide, by decide⟩
  · exact ⟨{3, 5, 13, 23}, by decide, by decide⟩
  · exact ⟨{1, 3, 5, 13, 23}, by decide, by decide⟩
  · exact ⟨{3, 5, 15, 23}, by decide, by decide⟩
  · exact ⟨{13, 15, 19}, by decide, by decide⟩
  · exact ⟨{1, 13, 15, 19}, by decide, by decide⟩
  · exact ⟨{5, 13, 31}, by decide, by decide⟩
  · exact ⟨{3, 13, 15, 19}, by decide, by decide⟩
  · exact ⟨{1, 3, 13, 15, 19}, by decide, by decide⟩
  · exact ⟨{5, 13, 15, 19}, by decide, by decide⟩
  · exact ⟨{1, 5, 13, 15, 19}, by decide, by decide⟩
  · exact ⟨{3, 13, 15, 23}, by decide, by decide⟩
  · exact ⟨{3, 5, 13, 15, 19}, by decide, by decide⟩
  · exact ⟨{1, 3, 5, 13, 15, 19}, by decide, by decide⟩
  · exact ⟨{1, 5, 13, 15, 23}, by decide, by decide⟩
  · exact ⟨{3, 13, 19, 23}, by decide, by decide⟩
  · exact ⟨{3, 5, 13, 15, 23}, by decide, by decide⟩
  · exact ⟨{1, 3, 5, 13, 15, 23}, by decide, by decide⟩
  · exact ⟨{1, 5, 13, 19, 23}, by decide, by decide⟩
  · exact ⟨{5, 15, 19, 23}, by decide, by decide⟩
  · exact ⟨{3, 5, 13, 19, 23}, by decide, by decide⟩
  · exact ⟨{1, 3, 5, 13, 19, 23}, by decide, by decide⟩
  · exact ⟨{3, 5, 15, 19, 23}, by decide, by decide⟩
  · exact ⟨{1, 3, 5, 15, 19, 23}, by decide, by decide⟩
  · exact ⟨{3, 5, 13, 15, 31}, by decide, by decide⟩
  · exact ⟨{1, 3, 5, 13, 15, 31}, by decide, by decide⟩
  · exact ⟨{1, 5, 13, 19, 31}, by decide, by decide⟩

lemma grow {m k d : ℕ} (prev : covers m k) (large : m < d)
    (div : d ∣ 5805563395515) (gap : d + 30 ≤ k) : covers d (k + d) := by
  intro r lo hi
  by_cases h : r ≤ k
  · obtain ⟨s, total, ok⟩ := prev r lo h
    exact ⟨s, total, fun x hx => ⟨(ok x hx).1, (ok x hx).2.trans large.le⟩⟩
  obtain ⟨s, total, ok⟩ := prev (r - d) (by omega) (by omega)
  have fresh : d ∉ s := fun hd => (not_le_of_gt large) (ok d hd).2
  refine ⟨insert d s, ?_, ?_⟩
  · rw [Finset.sum_insert fresh, total]
    omega
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl | hxs
  · exact ⟨div, le_rfl⟩
  exact ⟨(ok x hxs).1, (ok x hxs).2.trans large.le⟩

def chain (last total : ℕ) (target endVal : ℕ) : List ℕ → Bool
  | [] => decide (last = target ∧ total = endVal)
  | d :: ds => decide (last < d ∧ d ∣ 5805563395515 ∧ d+30 ≤ total) &&
      chain d (total+d) target endVal ds

lemma follow {m k u v : ℕ} (ds : List ℕ) (h : covers m k)
    (ok : chain m k u v ds = true) : covers u v := by
  induction ds generalizing m k with
  | nil =>
    simp only [chain, decide_eq_true_eq] at ok
    rw [← ok.1, ← ok.2]
    exact h
  | cons d ds ih =>
    simp only [chain, Bool.and_eq_true, decide_eq_true_eq] at ok
    exact ih (grow h ok.1.1 ok.1.2.1 ok.1.2.2) ok.2

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
lemma block : covers 1935187798505 5784692136566 :=
  follow [
    39, 69, 115, 247, 465, 965, 1829, 3705, 6785,
    13547, 27435, 55005, 104253, 210335, 421705, 799273, 1640613, 3245295,
    5773595, 11989095, 22944805, 46002515, 87190259, 169947115, 211611569, 225170205, 244167195,
    252734465, 261570777, 285215593, 316638309, 323447735, 329094915, 340642105, 345260981, 398378055,
    428549745, 435951295, 462779067, 504612203, 509841345, 527730515, 542829677, 626341935, 634834707,
    657109609, 758203395, 771298445, 855646779, 885669473, 960390967, 970343205, 1021926315, 1035782943,
    1058057845, 1294439999, 1307853885, 1426077965, 1513836609, 1566953683, 1583191545, 1628489031, 1726304905,
    1971328827, 2005375957, 2313895335, 2523061015, 2657008419, 2714148385, 2881172901, 3174173535, 3285548045,
    3883319997, 4278233895, 4428347365, 4700861049, 4801954835, 5178914715, 6016127871, 6472199995, 6559958639,
    7569183045, 7834768415, 8142445155, 9856644135, 10026879785, 12485082571, 13285042095, 14405864505, 16827719987,
    19416599985, 19679875917, 20370397879, 23504305245, 29772119977, 30080639355, 32799793195, 37455247713, 50483159961,
    61111193637, 62425412855, 84138599935, 89316359931, 98399379585, 101851989395, 148860599885, 187276238565, 252415799805,
    305555968185, 387037559701, 446581799655, 1161112679103, 1935187798505] seed (by decide)

namespace Lucas2343269

def digit (n : ℕ) (b : Bool) : ℕ := if b then n + n + 1 else n + n

def squareBit (a : ZMod 2343269) (b : Bool) : ZMod 2343269 :=
  if b then a * a * 2 else a * a

lemma powerBits (l : List Bool) (n : ℕ) :
    (2 : ZMod 2343269) ^ (l.foldl digit n) =
      l.foldl squareBit ((2 : ZMod 2343269) ^ n) := by
  induction l generalizing n with
  | nil => rfl
  | cons b l ih =>
    rw [List.foldl_cons, List.foldl_cons, ih]
    cases b <;> simp only [digit, squareBit, Bool.false_eq_true, if_false, if_true, pow_succ, pow_add]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase0 :
    (2 : ZMod 2343269) ^ ((2343269 - 1 : ℕ) / 1) = 1 := by
  rw [show (2343269 - 1 : ℕ) / 1 =
        [true, false, false, false, true, true, true, true, false, false, false, false, false, true, false, true, true, false, false, true, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase1 :
    (2 : ZMod 2343269) ^ ((2343269 - 1 : ℕ) / 2) ≠ 1 := by
  rw [show (2343269 - 1 : ℕ) / 2 =
        [true, false, false, false, true, true, true, true, false, false, false, false, false, true, false, true, true, false, false, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase2 :
    (2 : ZMod 2343269) ^ ((2343269 - 1 : ℕ) / 479) ≠ 1 := by
  rw [show (2343269 - 1 : ℕ) / 479 =
        [true, false, false, true, true, false, false, false, true, true, true, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase3 :
    (2 : ZMod 2343269) ^ ((2343269 - 1 : ℕ) / 1223) ≠ 1 := by
  rw [show (2343269 - 1 : ℕ) / 1223 =
        [true, true, true, false, true, true, true, true, true, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxHeartbeats 3000000 in
lemma check : Nat.Prime 2343269 := by
  apply lucas_primality 2343269 2
  · simpa using powerCase0
  intro r hr hdiv
  rw [show 2343269 - 1 = (2^2 * 479 * 1223 : ℕ) by decide] at hdiv
  simp only [hr.dvd_mul] at hdiv
  rcases hdiv with (h | h) | h
  · have eq : r = 2 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow h)
    subst r
    exact powerCase1
  · have eq : r = 479 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase2
  · have eq : r = 1223 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase3

end Lucas2343269

namespace Lucas398355731

def digit (n : ℕ) (b : Bool) : ℕ := if b then n + n + 1 else n + n

def squareBit (a : ZMod 398355731) (b : Bool) : ZMod 398355731 :=
  if b then a * a * 2 else a * a

lemma powerBits (l : List Bool) (n : ℕ) :
    (2 : ZMod 398355731) ^ (l.foldl digit n) =
      l.foldl squareBit ((2 : ZMod 398355731) ^ n) := by
  induction l generalizing n with
  | nil => rfl
  | cons b l ih =>
    rw [List.foldl_cons, List.foldl_cons, ih]
    cases b <;> simp only [digit, squareBit, Bool.false_eq_true, if_false, if_true, pow_succ, pow_add]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase0 :
    (2 : ZMod 398355731) ^ ((398355731 - 1 : ℕ) / 1) = 1 := by
  rw [show (398355731 - 1 : ℕ) / 1 =
        [true, false, true, true, true, true, false, true, true, true, true, true, false, false, true, true, false, true, true, false, true, false, false, false, true, false, false, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase1 :
    (2 : ZMod 398355731) ^ ((398355731 - 1 : ℕ) / 2) ≠ 1 := by
  rw [show (398355731 - 1 : ℕ) / 2 =
        [true, false, true, true, true, true, false, true, true, true, true, true, false, false, true, true, false, true, true, false, true, false, false, false, true, false, false, true].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase2 :
    (2 : ZMod 398355731) ^ ((398355731 - 1 : ℕ) / 5) ≠ 1 := by
  rw [show (398355731 - 1 : ℕ) / 5 =
        [true, false, false, true, false, true, true, true, true, true, true, true, false, true, false, true, true, true, true, false, true, true, false, true, false, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase3 :
    (2 : ZMod 398355731) ^ ((398355731 - 1 : ℕ) / 17) ≠ 1 := by
  rw [show (398355731 - 1 : ℕ) / 17 =
        [true, false, true, true, false, false, true, false, true, true, false, false, false, true, true, false, true, true, true, true, true, false, false, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase4 :
    (2 : ZMod 398355731) ^ ((398355731 - 1 : ℕ) / 2343269) ≠ 1 := by
  rw [show (398355731 - 1 : ℕ) / 2343269 =
        [true, false, true, false, true, false, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxHeartbeats 3000000 in
lemma check : Nat.Prime 398355731 := by
  apply lucas_primality 398355731 2
  · simpa using powerCase0
  intro r hr hdiv
  rw [show 398355731 - 1 = (2 * 5 * 17 * 2343269 : ℕ) by decide] at hdiv
  simp only [hr.dvd_mul] at hdiv
  rcases hdiv with ((h | h) | h) | h
  · have eq : r = 2 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase1
  · have eq : r = 5 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase2
  · have eq : r = 17 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase3
  · have eq : r = 2343269 := (Nat.prime_dvd_prime_iff_eq hr Lucas2343269.check).mp h
    subst r
    exact powerCase4

end Lucas398355731

namespace Lucas745015657

def digit (n : ℕ) (b : Bool) : ℕ := if b then n + n + 1 else n + n

def squareBit (a : ZMod 745015657) (b : Bool) : ZMod 745015657 :=
  if b then a * a * 5 else a * a

lemma powerBits (l : List Bool) (n : ℕ) :
    (5 : ZMod 745015657) ^ (l.foldl digit n) =
      l.foldl squareBit ((5 : ZMod 745015657) ^ n) := by
  induction l generalizing n with
  | nil => rfl
  | cons b l ih =>
    rw [List.foldl_cons, List.foldl_cons, ih]
    cases b <;> simp only [digit, squareBit, Bool.false_eq_true, if_false, if_true, pow_succ, pow_add]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase0 :
    (5 : ZMod 745015657) ^ ((745015657 - 1 : ℕ) / 1) = 1 := by
  rw [show (745015657 - 1 : ℕ) / 1 =
        [true, false, true, true, false, false, false, true, true, false, true, false, false, false, false, false, false, false, true, false, false, true, false, true, true, false, true, false, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase1 :
    (5 : ZMod 745015657) ^ ((745015657 - 1 : ℕ) / 2) ≠ 1 := by
  rw [show (745015657 - 1 : ℕ) / 2 =
        [true, false, true, true, false, false, false, true, true, false, true, false, false, false, false, false, false, false, true, false, false, true, false, true, true, false, true, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase2 :
    (5 : ZMod 745015657) ^ ((745015657 - 1 : ℕ) / 3) ≠ 1 := by
  rw [show (745015657 - 1 : ℕ) / 3 =
        [true, true, true, false, true, true, false, false, true, true, false, true, false, true, false, true, true, false, false, false, false, true, true, true, true, false, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase3 :
    (5 : ZMod 745015657) ^ ((745015657 - 1 : ℕ) / 7) ≠ 1 := by
  rw [show (745015657 - 1 : ℕ) / 7 =
        [true, true, false, false, true, false, true, true, false, false, false, false, false, false, false, false, false, false, true, false, true, false, true, true, false, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase4 :
    (5 : ZMod 745015657) ^ ((745015657 - 1 : ℕ) / 11) ≠ 1 := by
  rw [show (745015657 - 1 : ℕ) / 11 =
        [true, false, false, false, false, false, false, true, false, false, true, false, true, true, true, false, true, false, true, false, false, true, true, true, false, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase5 :
    (5 : ZMod 745015657) ^ ((745015657 - 1 : ℕ) / 59) ≠ 1 := by
  rw [show (745015657 - 1 : ℕ) / 59 =
        [true, true, false, false, false, false, false, false, true, false, true, false, true, true, false, true, true, false, true, true, true, false, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase6 :
    (5 : ZMod 745015657) ^ ((745015657 - 1 : ℕ) / 6833) ≠ 1 := by
  rw [show (745015657 - 1 : ℕ) / 6833 =
        [true, true, false, true, false, true, false, false, true, true, true, true, false, true, false, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxHeartbeats 3000000 in
lemma check : Nat.Prime 745015657 := by
  apply lucas_primality 745015657 5
  · simpa using powerCase0
  intro r hr hdiv
  rw [show 745015657 - 1 = (2^3 * 3 * 7 * 11 * 59 * 6833 : ℕ) by decide] at hdiv
  simp only [hr.dvd_mul] at hdiv
  rcases hdiv with ((((h | h) | h) | h) | h) | h
  · have eq : r = 2 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow h)
    subst r
    exact powerCase1
  · have eq : r = 3 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase2
  · have eq : r = 7 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase3
  · have eq : r = 11 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase4
  · have eq : r = 59 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase5
  · have eq : r = 6833 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase6

end Lucas745015657

namespace Lucas1893464417431340103461

def digit (n : ℕ) (b : Bool) : ℕ := if b then n + n + 1 else n + n

def squareBit (a : ZMod 1893464417431340103461) (b : Bool) : ZMod 1893464417431340103461 :=
  if b then a * a * 2 else a * a

lemma powerBits (l : List Bool) (n : ℕ) :
    (2 : ZMod 1893464417431340103461) ^ (l.foldl digit n) =
      l.foldl squareBit ((2 : ZMod 1893464417431340103461) ^ n) := by
  induction l generalizing n with
  | nil => rfl
  | cons b l ih =>
    rw [List.foldl_cons, List.foldl_cons, ih]
    cases b <;> simp only [digit, squareBit, Bool.false_eq_true, if_false, if_true, pow_succ, pow_add]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase0 :
    (2 : ZMod 1893464417431340103461) ^ ((1893464417431340103461 - 1 : ℕ) / 1) = 1 := by
  rw [show (1893464417431340103461 - 1 : ℕ) / 1 =
        [true, true, false, false, true, true, false, true, false, true, false, false, true, false, true, false, false, false, true, true, false, false, false, true, true, true, false, true, true, true, true, true, false, true, false, false, true, true, false, false, false, true, true, true, true, false, false, true, true, true, true, true, false, true, false, true, false, true, true, false, true, true, true, false, false, true, false, false, true, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase1 :
    (2 : ZMod 1893464417431340103461) ^ ((1893464417431340103461 - 1 : ℕ) / 2) ≠ 1 := by
  rw [show (1893464417431340103461 - 1 : ℕ) / 2 =
        [true, true, false, false, true, true, false, true, false, true, false, false, true, false, true, false, false, false, true, true, false, false, false, true, true, true, false, true, true, true, true, true, false, true, false, false, true, true, false, false, false, true, true, true, true, false, false, true, true, true, true, true, false, true, false, true, false, true, true, false, true, true, true, false, false, true, false, false, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase2 :
    (2 : ZMod 1893464417431340103461) ^ ((1893464417431340103461 - 1 : ℕ) / 5) ≠ 1 := by
  rw [show (1893464417431340103461 - 1 : ℕ) / 5 =
        [true, false, true, false, false, true, false, false, false, false, true, true, true, false, true, true, false, true, false, true, true, false, true, true, false, false, false, true, true, false, false, true, false, false, false, false, true, false, false, true, true, true, true, true, true, false, true, true, false, false, true, false, true, false, true, false, true, false, true, true, true, true, true, false, true, false, true, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase3 :
    (2 : ZMod 1893464417431340103461) ^ ((1893464417431340103461 - 1 : ℕ) / 11) ≠ 1 := by
  rw [show (1893464417431340103461 - 1 : ℕ) / 11 =
        [true, false, false, true, false, true, false, true, false, true, false, false, true, true, false, true, false, false, true, true, true, false, true, true, true, false, false, false, true, false, true, true, false, false, true, false, false, false, false, false, false, true, false, true, true, false, false, false, true, false, true, true, false, false, true, false, false, true, true, true, true, true, true, false, true, true, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase4 :
    (2 : ZMod 1893464417431340103461) ^ ((1893464417431340103461 - 1 : ℕ) / 29) ≠ 1 := by
  rw [show (1893464417431340103461 - 1 : ℕ) / 29 =
        [true, true, true, false, false, false, true, false, true, false, false, false, false, true, true, false, true, true, false, true, false, true, false, true, true, true, true, false, true, true, false, true, true, false, false, true, false, false, true, false, false, false, true, false, true, true, true, false, false, true, false, false, true, true, false, false, true, false, false, true, true, true, false, true, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase5 :
    (2 : ZMod 1893464417431340103461) ^ ((1893464417431340103461 - 1 : ℕ) / 398355731) ≠ 1 := by
  rw [show (1893464417431340103461 - 1 : ℕ) / 398355731 =
        [true, false, false, false, true, false, true, false, false, true, false, true, false, true, true, false, false, false, false, true, true, false, false, true, false, true, false, true, false, false, false, false, true, false, false, true, true, false, false, true, true, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase6 :
    (2 : ZMod 1893464417431340103461) ^ ((1893464417431340103461 - 1 : ℕ) / 745015657) ≠ 1 := by
  rw [show (1893464417431340103461 - 1 : ℕ) / 745015657 =
        [true, false, false, true, false, false, true, true, true, true, true, false, true, true, true, true, false, true, true, true, false, false, false, true, true, false, false, true, false, true, false, true, false, true, true, false, false, false, false, true, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxHeartbeats 3000000 in
lemma check : Nat.Prime 1893464417431340103461 := by
  apply lucas_primality 1893464417431340103461 2
  · simpa using powerCase0
  intro r hr hdiv
  rw [show 1893464417431340103461 - 1 = (2^2 * 5 * 11 * 29 * 398355731 * 745015657 : ℕ) by decide] at hdiv
  simp only [hr.dvd_mul] at hdiv
  rcases hdiv with ((((h | h) | h) | h) | h) | h
  · have eq : r = 2 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow h)
    subst r
    exact powerCase1
  · have eq : r = 5 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase2
  · have eq : r = 11 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase3
  · have eq : r = 29 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase4
  · have eq : r = 398355731 := (Nat.prime_dvd_prime_iff_eq hr Lucas398355731.check).mp h
    subst r
    exact powerCase5
  · have eq : r = 745015657 := (Nat.prime_dvd_prime_iff_eq hr Lucas745015657.check).mp h
    subst r
    exact powerCase6

end Lucas1893464417431340103461

set_option maxHeartbeats 2500000 in
lemma not_thirty {p q : ℕ} (lo : 698 ≤ p) (ord : p ≤ q) (hi : q ≤ 246774)
    (he : 30 + 16617274230 * (p * q) = 11594509516800 * (p + q + 1)) : False := by
  have h1 : 386483650560 ≤ 553909141 * p := by linarith only [lo]
  have h2 : 386483650560 ≤ 553909141 * q := by linarith only [lo, ord]
  have eqn : (553909141 * p - 386483650560) * (553909141 * q - 386483650560) =
      1893464417431340103461 * 79 := by
    have a := Nat.sub_add_cancel h1
    have b := Nat.sub_add_cancel h2
    have prod : (553909141*p - 386483650560 + 386483650560) * (553909141*q - 386483650560 + 386483650560) =
        553909141*p*(553909141*q) := by rw [a, b]
    linarith only [a, b, prod, he]
  have hd : 1893464417431340103461 ∣ (553909141 * p - 386483650560) * (553909141 * q - 386483650560) :=
    ⟨79, eqn⟩
  have none : ∀ x : ℕ, 698 ≤ x → x ≤ 246774 → ¬ 1893464417431340103461 ∣ 553909141 * x - 386483650560 := by
    clear hd eqn he
    intro x a b h
    obtain ⟨k, hk⟩ := h
    have ub : 553909141 * x - 386483650560 < 1893464417431340103461 := by
      exact lt_of_le_of_lt (Nat.sub_le _ _) (by linarith only [b])
    exact (Nat.not_dvd_of_pos_of_lt (Nat.sub_pos_of_lt (by linarith only [a])) ub) ⟨k, hk⟩
  rcases Lucas1893464417431340103461.check.dvd_mul.mp hd with bad | bad
  · exact none p lo (ord.trans hi) bad
  · exact none q (lo.trans ord) hi bad

lemma pieces {p E : ℕ} (lo : 698 ≤ p) (hi : p ≤ 246774)
    (small : 31 ≤ E) (big : E ≤ 5784692136566 * p) :
    ∃ a b : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) = E ∧
      (∀ i ∈ a, i ∣ 5805563395515) ∧ (∀ i ∈ b, i ∣ 5805563395515) := by
  by_cases h : E ≤ 5784692136566
  · obtain ⟨a, ha, da⟩ := block E small h
    exact ⟨a, ∅, by simp [ha], fun i h => (da i h).1, by simp⟩
  let k := (E - 31) / p
  let r := (E - 31) % p
  have hr : r < p := Nat.mod_lt _ (by omega)
  have eqn : r + p * k = E - 31 := Nat.mod_add_div _ _
  have lk : 31 ≤ k := by
    by_contra hn
    have := Nat.mul_le_mul_left p (show k ≤ 30 by omega)
    omega
  have uk : k ≤ 5784692136566 := by
    by_contra hn
    have := Nat.mul_le_mul_left p (show 5784692136567 ≤ k by omega)
    omega
  obtain ⟨a, ha, da⟩ := block (r + 31) (by omega) (by omega)
  obtain ⟨b, hb, db⟩ := block k lk uk
  refine ⟨a, b, ?_, fun i h => (da i h).1, fun i h => (db i h).1⟩
  rw [ha, hb]
  omega


lemma three_blocks {p q E : ℕ} (lo : 698 ≤ p) (lt : p < q) (hi : q ≤ 246774)
    (small : 31 ≤ E) (big : E ≤ 5805563395515 * p + 5784692136566 * q) :
    ∃ a b c : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) + q * (∑ i ∈ c, i) = E ∧
      (∀ i ∈ a, i ∣ 5805563395515) ∧ (∀ i ∈ b, i ∣ 5805563395515) ∧ (∀ i ∈ c, i ∣ 5805563395515) := by
  by_cases low : E ≤ 5784692136566 * p
  · obtain ⟨a, b, hab, ha, hb⟩ := pieces lo (lt.le.trans hi) small low
    exact ⟨a, b, ∅, by simp [hab], ha, hb, by simp⟩
  by_cases high : 5805563395515 * p + 31 ≤ E
  · obtain ⟨a, c, hac, da, dc⟩ := pieces (lo.trans lt.le) hi
      (show 31 ≤ E - 5805563395515 * p by omega) (by omega)
    refine ⟨a, {5805563395515}, c, ?_, da, by simp, dc⟩
    rw [Finset.sum_singleton]
    omega
  obtain ⟨b, hb, db⟩ := block 2902781697757 (by decide) (by decide)
  obtain ⟨a, c, hac, da, dc⟩ := pieces (lo.trans lt.le) hi
    (show 31 ≤ E - 2902781697757 * p by omega) (by omega)
  refine ⟨a, b, c, ?_, da, fun i h => (db i h).1, dc⟩
  rw [hb]
  omega

lemma scaled {p : ℕ} (hp : p.Prime) (s : Finset ℕ) :
    (∑ x ∈ s.image (fun i => p * i), x) = p * ∑ i ∈ s, i := by
  rw [Finset.sum_image, Finset.mul_sum]
  intro i _ j _ eq
  exact Nat.eq_of_mul_eq_mul_left hp.pos eq

lemma scaled_proper {p q : ℕ} (hp : p.Prime) (hq : q.Prime) {i : ℕ}
    (hi : i ∣ 5805563395515) : p * i ∈ (5805563395515 * p * q).properDivisors := by
  have pp := hp.pos
  have dvd : p * i ∣ 5805563395515 * p := by
    obtain ⟨k, hk⟩ := hi
    exact ⟨k, by rw [hk]; ring⟩
  exact Nat.mem_properDivisors.mpr
    ⟨dvd_trans dvd (dvd_mul_right _ _),
      lt_of_le_of_lt (Nat.le_of_dvd (by positivity) dvd)
        (lt_mul_of_one_lt_right (by positivity) hq.one_lt)⟩

lemma remove_pieces {p q E : ℕ} (hp : p.Prime) (hq : q.Prime) (lo : 698 ≤ p)
    (lt : p < q)
    (hex : (∑ d ∈ (5805563395515 * p * q).properDivisors, d) = 5805563395515 * p * q + E)
    (ha : ∃ a b c : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) + q * (∑ i ∈ c, i) = E ∧
      (∀ i ∈ a, i ∣ 5805563395515) ∧ (∀ i ∈ b, i ∣ 5805563395515) ∧ (∀ i ∈ c, i ∣ 5805563395515)) :
    Nat.Pseudoperfect (5805563395515 * p * q) := by
  have pp := hp.pos
  have pq := hq.pos
  obtain ⟨a, b, c, hsum, da, db, dc⟩ := ha
  let u := b.image (fun i => p * i)
  let v := c.image (fun i => q * i)
  have np := hp.coprime_iff_not_dvd.mp (base_coprime hp (by omega))
  have nq := hq.coprime_iff_not_dvd.mp (base_coprime hq (by omega))
  have du : Disjoint a u := by
    refine Finset.disjoint_left.mpr ?_
    intro i hi hu
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hu
    exact np (dvd_trans (dvd_mul_right p j) (da _ hi))
  have dv : Disjoint (a ∪ u) v := by
    refine Finset.disjoint_left.mpr ?_
    intro i hi hv
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hv
    have hqi : q ∣ i := ⟨j, hj.symm⟩
    rcases Finset.mem_union.mp hi with ha | hu
    · exact nq (dvd_trans hqi (da i ha))
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hu
    rcases hq.dvd_mul.mp hqi with bad | good
    · exact (Nat.not_dvd_of_pos_of_lt pp lt) bad
    exact nq (dvd_trans good (db k hk))
  have sub : (a ∪ u) ∪ v ⊆ (5805563395515 * p * q).properDivisors := by
    intro i hi
    rcases Finset.mem_union.mp hi with hau | hv
    · rcases Finset.mem_union.mp hau with ha | hu
      · have hlt : 5805563395515 < 5805563395515 * p * q :=
          lt_trans (lt_mul_of_one_lt_right (by decide) hp.one_lt)
            (lt_mul_of_one_lt_right (by positivity) hq.one_lt)
        have h := da i ha
        exact Nat.mem_properDivisors.mpr
          ⟨dvd_trans (dvd_trans h (dvd_mul_right _ _)) (dvd_mul_right _ _),
            lt_of_le_of_lt (Nat.le_of_dvd (by decide) h) hlt⟩
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hu
      exact scaled_proper hp hq (db j hj)
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
    rw [mul_right_comm 5805563395515 p q]
    exact scaled_proper hq hp (dc j hj)
  have tot : (∑ i ∈ (a ∪ u) ∪ v, i) = E := by
    rw [Finset.sum_union dv, Finset.sum_union du]
    unfold u v
    rw [scaled hp b, scaled hq c, hsum]
  refine ⟨by positivity, (5805563395515 * p * q).properDivisors \ ((a ∪ u) ∪ v),
    Finset.sdiff_subset, ?_⟩
  have aux := Finset.sum_sdiff sub (f := fun i : ℕ => i)
  rw [tot, hex] at aux
  exact Nat.add_right_cancel aux

set_option maxHeartbeats 2000000 in
lemma two_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (lo : 698 ≤ p) (lt : p < q)
    (bound : 5805563395515 * p * q < 10 ^ 21) : ¬ Nat.Weird (5805563395515 * p * q) := by
  intro hw
  have ppos := hp.pos
  have qpos := hq.pos
  have hbp := (base_coprime hp (by omega)).symm
  have hq' : (5805563395515 * p).Coprime q :=
    ((base_coprime hq (by omega)).mul_right
      ((Nat.coprime_primes hq hp).mpr (Ne.symm lt.ne))).symm
  have sig : (∑ d ∈ (5805563395515 * p * q).divisors, d) = 11594509516800 * (p+1) * (q+1) := by
    rw [hq'.sum_divisors_mul, hbp.sum_divisors_mul, sigma_base, sigma_prime hp, sigma_prime hq]
  have pos : 5805563395515 * p * q ≠ 0 := by positivity
  rw [← Nat.insert_self_properDivisors pos, Finset.sum_insert Nat.self_notMem_properDivisors] at sig
  have hab : 5805563395515 * p * q < ∑ d ∈ (5805563395515 * p * q).properDivisors, d := hw.1
  obtain ⟨E, hE⟩ := Nat.exists_eq_add_of_le hab.le
  have hpos : 0 < E := by omega
  have he : E + 16617274230 * (p * q) = 11594509516800 * (p + q + 1) := by
    rw [hE] at sig
    linarith only [sig]
  have hprod : 698 * p + 698 * q ≤ p * q + 698 * 698 := by
    nlinarith only [lo, show 698 ≤ q from lo.trans lt.le]
  have hi : q ≤ 246774 := by
    have l := Nat.mul_le_mul_right q (Nat.mul_le_mul_left 5805563395515 lo)
    rw [mul_assoc] at l bound
    omega
  have gap : p+2 ≤ q := by
    obtain ⟨a, ha⟩ := hp.odd_of_ne_two (by omega)
    obtain ⟨b, hb⟩ := hq.odd_of_ne_two (by omega)
    omega
  have big : E ≤ 5805563395515 * p + 5784692136566 * q := by
    linarith only [lo, gap, hprod, he]
  have ne : E ≠ 30 := by
    intro eq
    exact not_thirty lo lt.le hi (by rw [eq] at he; exact he)
  have small : 31 ≤ E := by
    have div {e u v : ℕ} (pos : 0 < e) (bad : e ≠ 30) (eq : e + 30*u = 30*v) : 31 ≤ e := by
      omega
    exact div (u := 553909141*(p*q)) (v := 386483650560*(p+q+1)) hpos ne (by linarith only [he])
  apply hw.2
  exact remove_pieces hp hq lo lt hE (three_blocks lo lt hi small big)

lemma cutoff {p : ℕ} (hp : p.Prime) (hl : 195 ≤ p)
    (hd : Nat.Deficient (5805563395515 * p)) : 698 ≤ p := by
  have small := small_sum hd
  rw [(base_coprime hp hl).symm.sum_divisors_mul, sigma_base, sigma_prime hp] at small
  omega

end V193

namespace V37249

lemma base_coprime {p : ℕ} (hp : p.Prime) (hl : 195 ≤ p) :
    p.Coprime 1120473735334395 := by
  rw [show 1120473735334395 = 3 * 5 * 13 * 19 * 23 * 31 * 59 * 193^3 by decide]
  have h : ∀ k : ℕ, 0 < k → k ≤ 193 → p.Coprime k := by
    intro k hk le
    exact hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hk (by omega))
  have c0 : p.Coprime (3) := by
    exact h 3 (by decide) (by decide)
  have c1 : p.Coprime (5) := by
    exact h 5 (by decide) (by decide)
  have c2 : p.Coprime (13) := by
    exact h 13 (by decide) (by decide)
  have c3 : p.Coprime (19) := by
    exact h 19 (by decide) (by decide)
  have c4 : p.Coprime (23) := by
    exact h 23 (by decide) (by decide)
  have c5 : p.Coprime (31) := by
    exact h 31 (by decide) (by decide)
  have c6 : p.Coprime (59) := by
    exact h 59 (by decide) (by decide)
  have c7 : p.Coprime (193^3) := by
    apply Nat.Coprime.pow_right
    exact h 193 (by decide) (by decide)
  exact (((((((c0.mul_right c1).mul_right c2).mul_right c3).mul_right c4).mul_right c5).mul_right c6).mul_right c7)

set_option maxHeartbeats 1500000 in
lemma sigma_base : (∑ d ∈ Nat.divisors 1120473735334395, d) = 2237740646400000 := by
  have h193 : (∑ d ∈ ((193 : ℕ)^3).divisors, d) = ∑ i ∈ Finset.range (3+1), (193 : ℕ)^i :=
    Nat.sum_divisors_prime_pow (by norm_num)
  rw [show 1120473735334395 = 3 * 5 * 13 * 19 * 23 * 31 * 59 * 193^3 by decide,
    (show Nat.Coprime (3 * 5 * 13 * 19 * 23 * 31 * 59) (193^3) by decide).sum_divisors_mul,
    (show Nat.Coprime (3 * 5 * 13 * 19 * 23 * 31) (59) by decide).sum_divisors_mul,
    (show Nat.Coprime (3 * 5 * 13 * 19 * 23) (31) by decide).sum_divisors_mul,
    (show Nat.Coprime (3 * 5 * 13 * 19) (23) by decide).sum_divisors_mul,
    (show Nat.Coprime (3 * 5 * 13) (19) by decide).sum_divisors_mul,
    (show Nat.Coprime (3 * 5) (13) by decide).sum_divisors_mul,
    (show Nat.Coprime (3) (5) by decide).sum_divisors_mul,
    sigma_prime (show Nat.Prime 3 by norm_num),
    sigma_prime (show Nat.Prime 5 by norm_num),
    sigma_prime (show Nat.Prime 13 by norm_num),
    sigma_prime (show Nat.Prime 19 by norm_num),
    sigma_prime (show Nat.Prime 23 by norm_num),
    sigma_prime (show Nat.Prime 31 by norm_num),
    sigma_prime (show Nat.Prime 59 by norm_num),
    h193]
  norm_num [Finset.sum_range_succ]

def covers (m k : ℕ) : Prop :=
  ∀ r : ℕ, 31 ≤ r → r ≤ k →
    ∃ s : Finset ℕ, (∑ x ∈ s, x) = r ∧ ∀ x ∈ s, x ∣ 1120473735334395 ∧ x ≤ m

set_option maxHeartbeats 2000000 in
lemma seed : covers 31 69 := by
  intro r lo hi
  interval_cases r
  · exact ⟨{3, 13, 15}, by decide, by decide⟩
  · exact ⟨{1, 3, 13, 15}, by decide, by decide⟩
  · exact ⟨{5, 13, 15}, by decide, by decide⟩
  · exact ⟨{1, 5, 13, 15}, by decide, by decide⟩
  · exact ⟨{3, 13, 19}, by decide, by decide⟩
  · exact ⟨{3, 5, 13, 15}, by decide, by decide⟩
  · exact ⟨{1, 3, 5, 13, 15}, by decide, by decide⟩
  · exact ⟨{1, 5, 13, 19}, by decide, by decide⟩
  · exact ⟨{5, 15, 19}, by decide, by decide⟩
  · exact ⟨{3, 5, 13, 19}, by decide, by decide⟩
  · exact ⟨{1, 3, 5, 13, 19}, by decide, by decide⟩
  · exact ⟨{3, 5, 15, 19}, by decide, by decide⟩
  · exact ⟨{1, 3, 5, 15, 19}, by decide, by decide⟩
  · exact ⟨{3, 5, 13, 23}, by decide, by decide⟩
  · exact ⟨{1, 3, 5, 13, 23}, by decide, by decide⟩
  · exact ⟨{3, 5, 15, 23}, by decide, by decide⟩
  · exact ⟨{13, 15, 19}, by decide, by decide⟩
  · exact ⟨{1, 13, 15, 19}, by decide, by decide⟩
  · exact ⟨{5, 13, 31}, by decide, by decide⟩
  · exact ⟨{3, 13, 15, 19}, by decide, by decide⟩
  · exact ⟨{1, 3, 13, 15, 19}, by decide, by decide⟩
  · exact ⟨{5, 13, 15, 19}, by decide, by decide⟩
  · exact ⟨{1, 5, 13, 15, 19}, by decide, by decide⟩
  · exact ⟨{3, 13, 15, 23}, by decide, by decide⟩
  · exact ⟨{3, 5, 13, 15, 19}, by decide, by decide⟩
  · exact ⟨{1, 3, 5, 13, 15, 19}, by decide, by decide⟩
  · exact ⟨{1, 5, 13, 15, 23}, by decide, by decide⟩
  · exact ⟨{3, 13, 19, 23}, by decide, by decide⟩
  · exact ⟨{3, 5, 13, 15, 23}, by decide, by decide⟩
  · exact ⟨{1, 3, 5, 13, 15, 23}, by decide, by decide⟩
  · exact ⟨{1, 5, 13, 19, 23}, by decide, by decide⟩
  · exact ⟨{5, 15, 19, 23}, by decide, by decide⟩
  · exact ⟨{3, 5, 13, 19, 23}, by decide, by decide⟩
  · exact ⟨{1, 3, 5, 13, 19, 23}, by decide, by decide⟩
  · exact ⟨{3, 5, 15, 19, 23}, by decide, by decide⟩
  · exact ⟨{1, 3, 5, 15, 19, 23}, by decide, by decide⟩
  · exact ⟨{3, 5, 13, 15, 31}, by decide, by decide⟩
  · exact ⟨{1, 3, 5, 13, 15, 31}, by decide, by decide⟩
  · exact ⟨{1, 5, 13, 19, 31}, by decide, by decide⟩

lemma grow {m k d : ℕ} (prev : covers m k) (large : m < d)
    (div : d ∣ 1120473735334395) (gap : d + 30 ≤ k) : covers d (k + d) := by
  intro r lo hi
  by_cases h : r ≤ k
  · obtain ⟨s, total, ok⟩ := prev r lo h
    exact ⟨s, total, fun x hx => ⟨(ok x hx).1, (ok x hx).2.trans large.le⟩⟩
  obtain ⟨s, total, ok⟩ := prev (r - d) (by omega) (by omega)
  have fresh : d ∉ s := fun hd => (not_le_of_gt large) (ok d hd).2
  refine ⟨insert d s, ?_, ?_⟩
  · rw [Finset.sum_insert fresh, total]
    omega
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl | hxs
  · exact ⟨div, le_rfl⟩
  exact ⟨(ok x hxs).1, (ok x hxs).2.trans large.le⟩

def chain (last total : ℕ) (target endVal : ℕ) : List ℕ → Bool
  | [] => decide (last = target ∧ total = endVal)
  | d :: ds => decide (last < d ∧ d ∣ 1120473735334395 ∧ d+30 ≤ total) &&
      chain d (total+d) target endVal ds

lemma follow {m k u v : ℕ} (ds : List ℕ) (h : covers m k)
    (ok : chain m k u v ds = true) : covers u v := by
  induction ds generalizing m k with
  | nil =>
    simp only [chain, decide_eq_true_eq] at ok
    rw [← ok.1, ← ok.2]
    exact h
  | cons d ds ih =>
    simp only [chain, Bool.and_eq_true, decide_eq_true_eq] at ok
    exact ih (grow h ok.1.1 ok.1.2.1 ok.1.2.2) ok.2

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
lemma block : covers 373491245111465 1116661118757432 :=
  follow [
    39, 69, 115, 247, 465, 965, 1829, 3705, 6785,
    13547, 27435, 55005, 104253, 210335, 421705, 799273, 1640613, 3245295,
    5773595, 11989095, 22944805, 46002515, 87190259, 169947115, 345260981, 682960415, 1307853885,
    2657008419, 5327091237, 10026879785, 20370397879, 29772119977, 30080639355, 32242920645, 32799793195, 37455247713,
    39446355759, 40294664485, 40841032817, 43457849565, 47124268635, 48777751745, 50483159961, 55046609449, 61111193637,
    62425412855, 63515318595, 65743926265, 66635369333, 76886964615, 82710100785, 84138599935, 89316359931, 97390155179,
    98399379585, 101851989395, 104766127661, 120883993455, 122523098451, 126822154537, 146333255235, 148860599885, 165139828347,
    170934208289, 185355456631, 187276238565, 197231778795, 199906107999, 204205164085, 249826919807, 252415799805, 275233047245,
    292170465537, 302422060819, 305555968185, 314298382983, 333176846665, 380466463611, 387037559701, 446581799655, 486950775895,
    512802624867, 523830638305, 556066369893, 612615492255, 634110772685, 749480759421, 825699141735, 854671041445, 907266182457,
    926777283155, 999530539995, 1161112679103, 1249134599035, 1266072017327, 1460852327685, 1512110304095, 1571491914915, 1902332318055,
    1935187798505, 2409620936203, 2564013124335, 2780331849465, 3247749957491, 3747403797105, 3798216051981, 3931486790647, 4536330912285,
    5746019155561, 5805563395515, 6330360086635, 7228862808609, 9743249872473, 11794460371941, 12048104681015, 16238749787455, 17238057466683,
    18991080259905, 19657433953235, 28730095777805, 36144314043045, 48716249362365, 58972301859705, 74698249022293, 86190287333415, 224094747066879,
    373491245111465] seed (by decide)

namespace Lucas199158790013

def digit (n : ℕ) (b : Bool) : ℕ := if b then n + n + 1 else n + n

def squareBit (a : ZMod 199158790013) (b : Bool) : ZMod 199158790013 :=
  if b then a * a * 2 else a * a

lemma powerBits (l : List Bool) (n : ℕ) :
    (2 : ZMod 199158790013) ^ (l.foldl digit n) =
      l.foldl squareBit ((2 : ZMod 199158790013) ^ n) := by
  induction l generalizing n with
  | nil => rfl
  | cons b l ih =>
    rw [List.foldl_cons, List.foldl_cons, ih]
    cases b <;> simp only [digit, squareBit, Bool.false_eq_true, if_false, if_true, pow_succ, pow_add]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase0 :
    (2 : ZMod 199158790013) ^ ((199158790013 - 1 : ℕ) / 1) = 1 := by
  rw [show (199158790013 - 1 : ℕ) / 1 =
        [true, false, true, true, true, false, false, true, false, true, true, true, true, false, true, true, false, false, true, false, false, true, true, true, true, true, false, true, true, true, false, true, true, true, true, true, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase1 :
    (2 : ZMod 199158790013) ^ ((199158790013 - 1 : ℕ) / 2) ≠ 1 := by
  rw [show (199158790013 - 1 : ℕ) / 2 =
        [true, false, true, true, true, false, false, true, false, true, true, true, true, false, true, true, false, false, true, false, false, true, true, true, true, true, false, true, true, true, false, true, true, true, true, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase2 :
    (2 : ZMod 199158790013) ^ ((199158790013 - 1 : ℕ) / 7) ≠ 1 := by
  rw [show (199158790013 - 1 : ℕ) / 7 =
        [true, true, false, true, false, false, true, true, true, true, true, true, true, false, true, false, false, true, true, true, false, true, true, false, true, false, true, true, false, true, false, false, true, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase3 :
    (2 : ZMod 199158790013) ^ ((199158790013 - 1 : ℕ) / 13) ≠ 1 := by
  rw [show (199158790013 - 1 : ℕ) / 13 =
        [true, true, true, false, false, true, false, false, false, true, false, false, true, false, false, false, true, true, false, false, true, true, true, false, true, false, false, true, true, false, true, true, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase4 :
    (2 : ZMod 199158790013) ^ ((199158790013 - 1 : ℕ) / 4733) ≠ 1 := by
  rw [show (199158790013 - 1 : ℕ) / 4733 =
        [true, false, true, false, false, false, false, false, true, false, false, false, false, true, false, false, true, false, false, false, true, false, true, true, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase5 :
    (2 : ZMod 199158790013) ^ ((199158790013 - 1 : ℕ) / 115601) ≠ 1 := by
  rw [show (199158790013 - 1 : ℕ) / 115601 =
        [true, true, false, true, false, false, true, false, false, true, false, false, true, true, false, true, true, true, true, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxHeartbeats 3000000 in
lemma check : Nat.Prime 199158790013 := by
  apply lucas_primality 199158790013 2
  · simpa using powerCase0
  intro r hr hdiv
  rw [show 199158790013 - 1 = (2^2 * 7 * 13 * 4733 * 115601 : ℕ) by decide] at hdiv
  simp only [hr.dvd_mul] at hdiv
  rcases hdiv with (((h | h) | h) | h) | h
  · have eq : r = 2 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow h)
    subst r
    exact powerCase1
  · have eq : r = 7 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase2
  · have eq : r = 13 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase3
  · have eq : r = 4733 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase4
  · have eq : r = 115601 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase5

end Lucas199158790013

set_option maxHeartbeats 2500000 in
lemma not_thirty {p q : ℕ} (lo : 698 ≤ p) (ord : p ≤ q) (hi : q ≤ 1278)
    (he : 30 + 3206824268790 * (p * q) = 2237740646400000 * (p + q + 1)) : False := by
  have h1 : 74591354880000 ≤ 106894142293 * p := by linarith only [lo]
  have h2 : 74591354880000 ≤ 106894142293 * q := by linarith only [lo, ord]
  have eqn : (106894142293 * p - 74591354880000) * (106894142293 * q - 74591354880000) =
      199158790013 * 27976890205914439 := by
    have a := Nat.sub_add_cancel h1
    have b := Nat.sub_add_cancel h2
    have prod : (106894142293*p - 74591354880000 + 74591354880000) * (106894142293*q - 74591354880000 + 74591354880000) =
        106894142293*p*(106894142293*q) := by rw [a, b]
    linarith only [a, b, prod, he]
  have hd : 199158790013 ∣ (106894142293 * p - 74591354880000) * (106894142293 * q - 74591354880000) :=
    ⟨27976890205914439, eqn⟩
  have none : ∀ x : ℕ, 698 ≤ x → x ≤ 1278 → ¬ 199158790013 ∣ 106894142293 * x - 74591354880000 := by
    clear hd eqn he
    intro x a b h
    obtain ⟨k, hk⟩ := h
    have hxs : 74591354880000 ≤ 106894142293 * x := by omega
    have heq := Nat.sub_add_cancel hxs
    rw [hk] at heq
    have eq : x + 199158790013 * (105935975478*x) = 199158790013 * (197373590755*k + 73922740497595) + 78397881265 := by
      linarith only [heq]
    have le : 105935975478*x ≤ 197373590755*k + 73922740497595 := by
      by_contra! bad
      have hbad := Nat.mul_le_mul_left 199158790013 (Nat.succ_le_of_lt bad)
      linarith only [hbad, eq, Nat.zero_le x]
    have hle := Nat.mul_le_mul_left 199158790013 le
    linarith only [hle, eq, b]
  rcases Lucas199158790013.check.dvd_mul.mp hd with bad | bad
  · exact none p lo (ord.trans hi) bad
  · exact none q (lo.trans ord) hi bad

lemma pieces {p E : ℕ} (lo : 698 ≤ p) (hi : p ≤ 1278)
    (small : 31 ≤ E) (big : E ≤ 1116661118757432 * p) :
    ∃ a b : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) = E ∧
      (∀ i ∈ a, i ∣ 1120473735334395) ∧ (∀ i ∈ b, i ∣ 1120473735334395) := by
  by_cases h : E ≤ 1116661118757432
  · obtain ⟨a, ha, da⟩ := block E small h
    exact ⟨a, ∅, by simp [ha], fun i h => (da i h).1, by simp⟩
  let k := (E - 31) / p
  let r := (E - 31) % p
  have hr : r < p := Nat.mod_lt _ (by omega)
  have eqn : r + p * k = E - 31 := Nat.mod_add_div _ _
  have lk : 31 ≤ k := by
    by_contra hn
    have := Nat.mul_le_mul_left p (show k ≤ 30 by omega)
    omega
  have uk : k ≤ 1116661118757432 := by
    by_contra hn
    have := Nat.mul_le_mul_left p (show 1116661118757433 ≤ k by omega)
    omega
  obtain ⟨a, ha, da⟩ := block (r + 31) (by omega) (by omega)
  obtain ⟨b, hb, db⟩ := block k lk uk
  refine ⟨a, b, ?_, fun i h => (da i h).1, fun i h => (db i h).1⟩
  rw [ha, hb]
  omega


lemma three_blocks {p q E : ℕ} (lo : 698 ≤ p) (lt : p < q) (hi : q ≤ 1278)
    (small : 31 ≤ E) (big : E ≤ 1120473735334395 * p + 1116661118757432 * q) :
    ∃ a b c : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) + q * (∑ i ∈ c, i) = E ∧
      (∀ i ∈ a, i ∣ 1120473735334395) ∧ (∀ i ∈ b, i ∣ 1120473735334395) ∧ (∀ i ∈ c, i ∣ 1120473735334395) := by
  by_cases low : E ≤ 1116661118757432 * p
  · obtain ⟨a, b, hab, ha, hb⟩ := pieces lo (lt.le.trans hi) small low
    exact ⟨a, b, ∅, by simp [hab], ha, hb, by simp⟩
  by_cases high : 1120473735334395 * p + 31 ≤ E
  · obtain ⟨a, c, hac, da, dc⟩ := pieces (lo.trans lt.le) hi
      (show 31 ≤ E - 1120473735334395 * p by omega) (by omega)
    refine ⟨a, {1120473735334395}, c, ?_, da, by simp, dc⟩
    rw [Finset.sum_singleton]
    omega
  obtain ⟨b, hb, db⟩ := block 560236867667197 (by decide) (by decide)
  obtain ⟨a, c, hac, da, dc⟩ := pieces (lo.trans lt.le) hi
    (show 31 ≤ E - 560236867667197 * p by omega) (by omega)
  refine ⟨a, b, c, ?_, da, fun i h => (db i h).1, dc⟩
  rw [hb]
  omega

lemma scaled {p : ℕ} (hp : p.Prime) (s : Finset ℕ) :
    (∑ x ∈ s.image (fun i => p * i), x) = p * ∑ i ∈ s, i := by
  rw [Finset.sum_image, Finset.mul_sum]
  intro i _ j _ eq
  exact Nat.eq_of_mul_eq_mul_left hp.pos eq

lemma scaled_proper {p q : ℕ} (hp : p.Prime) (hq : q.Prime) {i : ℕ}
    (hi : i ∣ 1120473735334395) : p * i ∈ (1120473735334395 * p * q).properDivisors := by
  have pp := hp.pos
  have dvd : p * i ∣ 1120473735334395 * p := by
    obtain ⟨k, hk⟩ := hi
    exact ⟨k, by rw [hk]; ring⟩
  exact Nat.mem_properDivisors.mpr
    ⟨dvd_trans dvd (dvd_mul_right _ _),
      lt_of_le_of_lt (Nat.le_of_dvd (by positivity) dvd)
        (lt_mul_of_one_lt_right (by positivity) hq.one_lt)⟩

lemma remove_pieces {p q E : ℕ} (hp : p.Prime) (hq : q.Prime) (lo : 698 ≤ p)
    (lt : p < q)
    (hex : (∑ d ∈ (1120473735334395 * p * q).properDivisors, d) = 1120473735334395 * p * q + E)
    (ha : ∃ a b c : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) + q * (∑ i ∈ c, i) = E ∧
      (∀ i ∈ a, i ∣ 1120473735334395) ∧ (∀ i ∈ b, i ∣ 1120473735334395) ∧ (∀ i ∈ c, i ∣ 1120473735334395)) :
    Nat.Pseudoperfect (1120473735334395 * p * q) := by
  have pp := hp.pos
  have pq := hq.pos
  obtain ⟨a, b, c, hsum, da, db, dc⟩ := ha
  let u := b.image (fun i => p * i)
  let v := c.image (fun i => q * i)
  have np := hp.coprime_iff_not_dvd.mp (base_coprime hp (by omega))
  have nq := hq.coprime_iff_not_dvd.mp (base_coprime hq (by omega))
  have du : Disjoint a u := by
    refine Finset.disjoint_left.mpr ?_
    intro i hi hu
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hu
    exact np (dvd_trans (dvd_mul_right p j) (da _ hi))
  have dv : Disjoint (a ∪ u) v := by
    refine Finset.disjoint_left.mpr ?_
    intro i hi hv
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hv
    have hqi : q ∣ i := ⟨j, hj.symm⟩
    rcases Finset.mem_union.mp hi with ha | hu
    · exact nq (dvd_trans hqi (da i ha))
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hu
    rcases hq.dvd_mul.mp hqi with bad | good
    · exact (Nat.not_dvd_of_pos_of_lt pp lt) bad
    exact nq (dvd_trans good (db k hk))
  have sub : (a ∪ u) ∪ v ⊆ (1120473735334395 * p * q).properDivisors := by
    intro i hi
    rcases Finset.mem_union.mp hi with hau | hv
    · rcases Finset.mem_union.mp hau with ha | hu
      · have hlt : 1120473735334395 < 1120473735334395 * p * q :=
          lt_trans (lt_mul_of_one_lt_right (by decide) hp.one_lt)
            (lt_mul_of_one_lt_right (by positivity) hq.one_lt)
        have h := da i ha
        exact Nat.mem_properDivisors.mpr
          ⟨dvd_trans (dvd_trans h (dvd_mul_right _ _)) (dvd_mul_right _ _),
            lt_of_le_of_lt (Nat.le_of_dvd (by decide) h) hlt⟩
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hu
      exact scaled_proper hp hq (db j hj)
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
    rw [mul_right_comm 1120473735334395 p q]
    exact scaled_proper hq hp (dc j hj)
  have tot : (∑ i ∈ (a ∪ u) ∪ v, i) = E := by
    rw [Finset.sum_union dv, Finset.sum_union du]
    unfold u v
    rw [scaled hp b, scaled hq c, hsum]
  refine ⟨by positivity, (1120473735334395 * p * q).properDivisors \ ((a ∪ u) ∪ v),
    Finset.sdiff_subset, ?_⟩
  have aux := Finset.sum_sdiff sub (f := fun i : ℕ => i)
  rw [tot, hex] at aux
  exact Nat.add_right_cancel aux

set_option maxHeartbeats 2000000 in
lemma two_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (lo : 698 ≤ p) (lt : p < q)
    (bound : 1120473735334395 * p * q < 10 ^ 21) : ¬ Nat.Weird (1120473735334395 * p * q) := by
  intro hw
  have ppos := hp.pos
  have qpos := hq.pos
  have hbp := (base_coprime hp (by omega)).symm
  have hq' : (1120473735334395 * p).Coprime q :=
    ((base_coprime hq (by omega)).mul_right
      ((Nat.coprime_primes hq hp).mpr (Ne.symm lt.ne))).symm
  have sig : (∑ d ∈ (1120473735334395 * p * q).divisors, d) = 2237740646400000 * (p+1) * (q+1) := by
    rw [hq'.sum_divisors_mul, hbp.sum_divisors_mul, sigma_base, sigma_prime hp, sigma_prime hq]
  have pos : 1120473735334395 * p * q ≠ 0 := by positivity
  rw [← Nat.insert_self_properDivisors pos, Finset.sum_insert Nat.self_notMem_properDivisors] at sig
  have hab : 1120473735334395 * p * q < ∑ d ∈ (1120473735334395 * p * q).properDivisors, d := hw.1
  obtain ⟨E, hE⟩ := Nat.exists_eq_add_of_le hab.le
  have hpos : 0 < E := by omega
  have he : E + 3206824268790 * (p * q) = 2237740646400000 * (p + q + 1) := by
    rw [hE] at sig
    linarith only [sig]
  have hprod : 698 * p + 698 * q ≤ p * q + 698 * 698 := by
    nlinarith only [lo, show 698 ≤ q from lo.trans lt.le]
  have hi : q ≤ 1278 := by
    have l := Nat.mul_le_mul_right q (Nat.mul_le_mul_left 1120473735334395 lo)
    rw [mul_assoc] at l bound
    omega
  have gap : p+2 ≤ q := by
    obtain ⟨a, ha⟩ := hp.odd_of_ne_two (by omega)
    obtain ⟨b, hb⟩ := hq.odd_of_ne_two (by omega)
    omega
  have big : E ≤ 1120473735334395 * p + 1116661118757432 * q := by
    linarith only [lo, gap, hprod, he]
  have ne : E ≠ 30 := by
    intro eq
    exact not_thirty lo lt.le hi (by rw [eq] at he; exact he)
  have small : 31 ≤ E := by
    have div {e u v : ℕ} (pos : 0 < e) (bad : e ≠ 30) (eq : e + 30*u = 30*v) : 31 ≤ e := by
      omega
    exact div (u := 106894142293*(p*q)) (v := 74591354880000*(p+q+1)) hpos ne (by linarith only [he])
  apply hw.2
  exact remove_pieces hp hq lo lt hE (three_blocks lo lt hi small big)

lemma cutoff {p : ℕ} (hp : p.Prime) (hl : 195 ≤ p)
    (hd : Nat.Deficient (1120473735334395 * p)) : 698 ≤ p := by
  have small := small_sum hd
  rw [(base_coprime hp hl).symm.sum_divisors_mul, sigma_base, sigma_prime hp] at small
  omega

end V37249

namespace V11387

lemma base_coprime {p : ℕ} (hp : p.Prime) (hl : 195 ≤ p) :
    p.Coprime 342528240335385 := by
  rw [show 342528240335385 = 3 * 5 * 13 * 19 * 23 * 31 * 59^2 * 193^2 by decide]
  have h : ∀ k : ℕ, 0 < k → k ≤ 193 → p.Coprime k := by
    intro k hk le
    exact hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hk (by omega))
  have c0 : p.Coprime (3) := by
    exact h 3 (by decide) (by decide)
  have c1 : p.Coprime (5) := by
    exact h 5 (by decide) (by decide)
  have c2 : p.Coprime (13) := by
    exact h 13 (by decide) (by decide)
  have c3 : p.Coprime (19) := by
    exact h 19 (by decide) (by decide)
  have c4 : p.Coprime (23) := by
    exact h 23 (by decide) (by decide)
  have c5 : p.Coprime (31) := by
    exact h 31 (by decide) (by decide)
  have c6 : p.Coprime (59^2) := by
    apply Nat.Coprime.pow_right
    exact h 59 (by decide) (by decide)
  have c7 : p.Coprime (193^2) := by
    apply Nat.Coprime.pow_right
    exact h 193 (by decide) (by decide)
  exact (((((((c0.mul_right c1).mul_right c2).mul_right c3).mul_right c4).mul_right c5).mul_right c6).mul_right c7)

set_option maxHeartbeats 1500000 in
lemma sigma_base : (∑ d ∈ Nat.divisors 342528240335385, d) = 684269303316480 := by
  have h59 : (∑ d ∈ ((59 : ℕ)^2).divisors, d) = ∑ i ∈ Finset.range (2+1), (59 : ℕ)^i :=
    Nat.sum_divisors_prime_pow (by norm_num)
  have h193 : (∑ d ∈ ((193 : ℕ)^2).divisors, d) = ∑ i ∈ Finset.range (2+1), (193 : ℕ)^i :=
    Nat.sum_divisors_prime_pow (by norm_num)
  rw [show 342528240335385 = 3 * 5 * 13 * 19 * 23 * 31 * 59^2 * 193^2 by decide,
    (show Nat.Coprime (3 * 5 * 13 * 19 * 23 * 31 * 59^2) (193^2) by decide).sum_divisors_mul,
    (show Nat.Coprime (3 * 5 * 13 * 19 * 23 * 31) (59^2) by decide).sum_divisors_mul,
    (show Nat.Coprime (3 * 5 * 13 * 19 * 23) (31) by decide).sum_divisors_mul,
    (show Nat.Coprime (3 * 5 * 13 * 19) (23) by decide).sum_divisors_mul,
    (show Nat.Coprime (3 * 5 * 13) (19) by decide).sum_divisors_mul,
    (show Nat.Coprime (3 * 5) (13) by decide).sum_divisors_mul,
    (show Nat.Coprime (3) (5) by decide).sum_divisors_mul,
    sigma_prime (show Nat.Prime 3 by norm_num),
    sigma_prime (show Nat.Prime 5 by norm_num),
    sigma_prime (show Nat.Prime 13 by norm_num),
    sigma_prime (show Nat.Prime 19 by norm_num),
    sigma_prime (show Nat.Prime 23 by norm_num),
    sigma_prime (show Nat.Prime 31 by norm_num),
    h59,
    h193]
  norm_num [Finset.sum_range_succ]

def covers (m k : ℕ) : Prop :=
  ∀ r : ℕ, 31 ≤ r → r ≤ k →
    ∃ s : Finset ℕ, (∑ x ∈ s, x) = r ∧ ∀ x ∈ s, x ∣ 342528240335385 ∧ x ≤ m

set_option maxHeartbeats 2000000 in
lemma seed : covers 31 69 := by
  intro r lo hi
  interval_cases r
  · exact ⟨{3, 13, 15}, by decide, by decide⟩
  · exact ⟨{1, 3, 13, 15}, by decide, by decide⟩
  · exact ⟨{5, 13, 15}, by decide, by decide⟩
  · exact ⟨{1, 5, 13, 15}, by decide, by decide⟩
  · exact ⟨{3, 13, 19}, by decide, by decide⟩
  · exact ⟨{3, 5, 13, 15}, by decide, by decide⟩
  · exact ⟨{1, 3, 5, 13, 15}, by decide, by decide⟩
  · exact ⟨{1, 5, 13, 19}, by decide, by decide⟩
  · exact ⟨{5, 15, 19}, by decide, by decide⟩
  · exact ⟨{3, 5, 13, 19}, by decide, by decide⟩
  · exact ⟨{1, 3, 5, 13, 19}, by decide, by decide⟩
  · exact ⟨{3, 5, 15, 19}, by decide, by decide⟩
  · exact ⟨{1, 3, 5, 15, 19}, by decide, by decide⟩
  · exact ⟨{3, 5, 13, 23}, by decide, by decide⟩
  · exact ⟨{1, 3, 5, 13, 23}, by decide, by decide⟩
  · exact ⟨{3, 5, 15, 23}, by decide, by decide⟩
  · exact ⟨{13, 15, 19}, by decide, by decide⟩
  · exact ⟨{1, 13, 15, 19}, by decide, by decide⟩
  · exact ⟨{5, 13, 31}, by decide, by decide⟩
  · exact ⟨{3, 13, 15, 19}, by decide, by decide⟩
  · exact ⟨{1, 3, 13, 15, 19}, by decide, by decide⟩
  · exact ⟨{5, 13, 15, 19}, by decide, by decide⟩
  · exact ⟨{1, 5, 13, 15, 19}, by decide, by decide⟩
  · exact ⟨{3, 13, 15, 23}, by decide, by decide⟩
  · exact ⟨{3, 5, 13, 15, 19}, by decide, by decide⟩
  · exact ⟨{1, 3, 5, 13, 15, 19}, by decide, by decide⟩
  · exact ⟨{1, 5, 13, 15, 23}, by decide, by decide⟩
  · exact ⟨{3, 13, 19, 23}, by decide, by decide⟩
  · exact ⟨{3, 5, 13, 15, 23}, by decide, by decide⟩
  · exact ⟨{1, 3, 5, 13, 15, 23}, by decide, by decide⟩
  · exact ⟨{1, 5, 13, 19, 23}, by decide, by decide⟩
  · exact ⟨{5, 15, 19, 23}, by decide, by decide⟩
  · exact ⟨{3, 5, 13, 19, 23}, by decide, by decide⟩
  · exact ⟨{1, 3, 5, 13, 19, 23}, by decide, by decide⟩
  · exact ⟨{3, 5, 15, 19, 23}, by decide, by decide⟩
  · exact ⟨{1, 3, 5, 15, 19, 23}, by decide, by decide⟩
  · exact ⟨{3, 5, 13, 15, 31}, by decide, by decide⟩
  · exact ⟨{1, 3, 5, 13, 15, 31}, by decide, by decide⟩
  · exact ⟨{1, 5, 13, 19, 31}, by decide, by decide⟩

lemma grow {m k d : ℕ} (prev : covers m k) (large : m < d)
    (div : d ∣ 342528240335385) (gap : d + 30 ≤ k) : covers d (k + d) := by
  intro r lo hi
  by_cases h : r ≤ k
  · obtain ⟨s, total, ok⟩ := prev r lo h
    exact ⟨s, total, fun x hx => ⟨(ok x hx).1, (ok x hx).2.trans large.le⟩⟩
  obtain ⟨s, total, ok⟩ := prev (r - d) (by omega) (by omega)
  have fresh : d ∉ s := fun hd => (not_le_of_gt large) (ok d hd).2
  refine ⟨insert d s, ?_, ?_⟩
  · rw [Finset.sum_insert fresh, total]
    omega
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl | hxs
  · exact ⟨div, le_rfl⟩
  exact ⟨(ok x hxs).1, (ok x hxs).2.trans large.le⟩

def chain (last total : ℕ) (target endVal : ℕ) : List ℕ → Bool
  | [] => decide (last = target ∧ total = endVal)
  | d :: ds => decide (last < d ∧ d ∣ 342528240335385 ∧ d+30 ≤ total) &&
      chain d (total+d) target endVal ds

lemma follow {m k u v : ℕ} (ds : List ℕ) (h : covers m k)
    (ok : chain m k u v ds = true) : covers u v := by
  induction ds generalizing m k with
  | nil =>
    simp only [chain, decide_eq_true_eq] at ok
    rw [← ok.1, ← ok.2]
    exact h
  | cons d ds ih =>
    simp only [chain, Bool.and_eq_true, decide_eq_true_eq] at ok
    exact ih (grow h ok.1.1 ok.1.2.1 ok.1.2.2) ok.2

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
lemma block : covers 114176080111795 341168207538640 :=
  follow [
    39, 69, 115, 247, 465, 965, 1829, 3705, 6785,
    13547, 27435, 55005, 107911, 216353, 421705, 799273, 1640613, 3289299,
    6150927, 12409765, 24880595, 48833439, 96796167, 194068641, 388991307, 771298445, 1513836609,
    3013171005, 6016127871, 12058730517, 23504305245, 29772119977, 30080639355, 31136100385, 32026950943, 32799793195,
    36954174165, 37455247713, 38769466931, 44734000305, 45506608255, 50483159961, 52254498907, 56663067053, 57250249095,
    60293652585, 61111193637, 62425412855, 76371959941, 77163379215, 84138599935, 89316359931, 92450267297, 93408301155,
    96080852829, 98399379585, 101851989395, 116308400793, 118317181463, 136519824765, 148860599885, 156763496721, 160134754715,
    169989201159, 187276238565, 193847334655, 229115879823, 252415799805, 261272494535, 277350801891, 283315335265, 305555968185,
    354951544389, 381859799705, 387037559701, 446581799655, 462251336485, 480404264145, 581542003965, 591585907315, 736619871689,
    783817483605, 849946005795, 992835479233, 1145579399115, 1161112679103, 1201853474861, 1386754009455, 1756555078643, 1774757721945,
    1935187798505, 2209859615067, 2978506437699, 3605560424583, 3683099358445, 4964177396165, 5269665235929, 5805563395515, 6009267374305,
    8782775393215, 11049298075335, 14892532188495, 18027802122915, 22835216022359, 26348326179645, 68505648067077, 114176080111795] seed (by decide)

namespace Lucas415560329

def digit (n : ℕ) (b : Bool) : ℕ := if b then n + n + 1 else n + n

def squareBit (a : ZMod 415560329) (b : Bool) : ZMod 415560329 :=
  if b then a * a * 3 else a * a

lemma powerBits (l : List Bool) (n : ℕ) :
    (3 : ZMod 415560329) ^ (l.foldl digit n) =
      l.foldl squareBit ((3 : ZMod 415560329) ^ n) := by
  induction l generalizing n with
  | nil => rfl
  | cons b l ih =>
    rw [List.foldl_cons, List.foldl_cons, ih]
    cases b <;> simp only [digit, squareBit, Bool.false_eq_true, if_false, if_true, pow_succ, pow_add]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase0 :
    (3 : ZMod 415560329) ^ ((415560329 - 1 : ℕ) / 1) = 1 := by
  rw [show (415560329 - 1 : ℕ) / 1 =
        [true, true, false, false, false, true, true, false, false, false, true, false, false, true, true, true, true, false, false, true, false, true, false, false, false, true, false, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase1 :
    (3 : ZMod 415560329) ^ ((415560329 - 1 : ℕ) / 2) ≠ 1 := by
  rw [show (415560329 - 1 : ℕ) / 2 =
        [true, true, false, false, false, true, true, false, false, false, true, false, false, true, true, true, true, false, false, true, false, true, false, false, false, true, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase2 :
    (3 : ZMod 415560329) ^ ((415560329 - 1 : ℕ) / 1483) ≠ 1 := by
  rw [show (415560329 - 1 : ℕ) / 1483 =
        [true, false, false, false, true, false, false, false, true, true, false, true, false, false, true, true, false, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase3 :
    (3 : ZMod 415560329) ^ ((415560329 - 1 : ℕ) / 35027) ≠ 1 := by
  rw [show (415560329 - 1 : ℕ) / 35027 =
        [true, false, true, true, true, false, false, true, false, true, true, false, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxHeartbeats 3000000 in
lemma check : Nat.Prime 415560329 := by
  apply lucas_primality 415560329 3
  · simpa using powerCase0
  intro r hr hdiv
  rw [show 415560329 - 1 = (2^3 * 1483 * 35027 : ℕ) by decide] at hdiv
  simp only [hr.dvd_mul] at hdiv
  rcases hdiv with (h | h) | h
  · have eq : r = 2 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow h)
    subst r
    exact powerCase1
  · have eq : r = 1483 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase2
  · have eq : r = 35027 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase3

end Lucas415560329

namespace Lucas1641463299551

def digit (n : ℕ) (b : Bool) : ℕ := if b then n + n + 1 else n + n

def squareBit (a : ZMod 1641463299551) (b : Bool) : ZMod 1641463299551 :=
  if b then a * a * 11 else a * a

lemma powerBits (l : List Bool) (n : ℕ) :
    (11 : ZMod 1641463299551) ^ (l.foldl digit n) =
      l.foldl squareBit ((11 : ZMod 1641463299551) ^ n) := by
  induction l generalizing n with
  | nil => rfl
  | cons b l ih =>
    rw [List.foldl_cons, List.foldl_cons, ih]
    cases b <;> simp only [digit, squareBit, Bool.false_eq_true, if_false, if_true, pow_succ, pow_add]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase0 :
    (11 : ZMod 1641463299551) ^ ((1641463299551 - 1 : ℕ) / 1) = 1 := by
  rw [show (1641463299551 - 1 : ℕ) / 1 =
        [true, false, true, true, true, true, true, true, false, false, false, true, false, true, true, true, false, true, true, false, true, false, true, true, false, false, false, true, true, true, true, false, true, true, true, false, true, true, true, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase1 :
    (11 : ZMod 1641463299551) ^ ((1641463299551 - 1 : ℕ) / 2) ≠ 1 := by
  rw [show (1641463299551 - 1 : ℕ) / 2 =
        [true, false, true, true, true, true, true, true, false, false, false, true, false, true, true, true, false, true, true, false, true, false, true, true, false, false, false, true, true, true, true, false, true, true, true, false, true, true, true, true].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase2 :
    (11 : ZMod 1641463299551) ^ ((1641463299551 - 1 : ℕ) / 5) ≠ 1 := by
  rw [show (1641463299551 - 1 : ℕ) / 5 =
        [true, false, false, true, true, false, false, false, true, true, false, true, true, true, true, true, true, false, false, false, true, false, false, false, true, true, true, false, false, true, false, true, true, false, false, false, true, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase3 :
    (11 : ZMod 1641463299551) ^ ((1641463299551 - 1 : ℕ) / 79) ≠ 1 := by
  rw [show (1641463299551 - 1 : ℕ) / 79 =
        [true, false, false, true, true, false, true, false, true, true, false, false, true, true, true, false, true, true, true, false, true, false, true, true, true, true, false, true, true, false, false, false, false, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase4 :
    (11 : ZMod 1641463299551) ^ ((1641463299551 - 1 : ℕ) / 415560329) ≠ 1 := by
  rw [show (1641463299551 - 1 : ℕ) / 415560329 =
        [true, true, true, true, false, true, true, false, true, true, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxHeartbeats 3000000 in
lemma check : Nat.Prime 1641463299551 := by
  apply lucas_primality 1641463299551 11
  · simpa using powerCase0
  intro r hr hdiv
  rw [show 1641463299551 - 1 = (2 * 5^2 * 79 * 415560329 : ℕ) by decide] at hdiv
  simp only [hr.dvd_mul] at hdiv
  rcases hdiv with ((h | h) | h) | h
  · have eq : r = 2 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase1
  · have eq : r = 5 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow h)
    subst r
    exact powerCase2
  · have eq : r = 79 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase3
  · have eq : r = 415560329 := (Nat.prime_dvd_prime_iff_eq hr Lucas415560329.check).mp h
    subst r
    exact powerCase4

end Lucas1641463299551

set_option maxHeartbeats 2500000 in
lemma not_thirty {p q : ℕ} (lo : 870 ≤ p) (ord : p ≤ q) (hi : q ≤ 3355)
    (he : 30 + 787177354290 * (p * q) = 684269303316480 * (p + q + 1)) : False := by
  have h1 : 22808976777216 ≤ 26239245143 * p := by linarith only [lo]
  have h2 : 22808976777216 ≤ 26239245143 * q := by linarith only [lo, ord]
  have eqn : (26239245143 * p - 22808976777216) * (26239245143 * q - 22808976777216) =
      1641463299551 * 317307071135351 := by
    have a := Nat.sub_add_cancel h1
    have b := Nat.sub_add_cancel h2
    have prod : (26239245143*p - 22808976777216 + 22808976777216) * (26239245143*q - 22808976777216 + 22808976777216) =
        26239245143*p*(26239245143*q) := by rw [a, b]
    linarith only [a, b, prod, he]
  have hd : 1641463299551 ∣ (26239245143 * p - 22808976777216) * (26239245143 * q - 22808976777216) :=
    ⟨317307071135351, eqn⟩
  have none : ∀ x : ℕ, 870 ≤ x → x ≤ 3355 → ¬ 1641463299551 ∣ 26239245143 * x - 22808976777216 := by
    clear hd eqn he
    intro x a b h
    obtain ⟨k, hk⟩ := h
    have hxs : 22808976777216 ≤ 26239245143 * x := by omega
    have heq := Nat.sub_add_cancel hxs
    rw [hk] at heq
    have eq : x + 1641463299551 * (21501006956*x) = 1641463299551 * (1345050653299*k + 18690170607937) + 712769299297 := by
      linarith only [heq]
    have le : 21501006956*x ≤ 1345050653299*k + 18690170607937 := by
      by_contra! bad
      have hbad := Nat.mul_le_mul_left 1641463299551 (Nat.succ_le_of_lt bad)
      linarith only [hbad, eq, Nat.zero_le x]
    have hle := Nat.mul_le_mul_left 1641463299551 le
    linarith only [hle, eq, b]
  rcases Lucas1641463299551.check.dvd_mul.mp hd with bad | bad
  · exact none p lo (ord.trans hi) bad
  · exact none q (lo.trans ord) hi bad

lemma pieces {p E : ℕ} (lo : 870 ≤ p) (hi : p ≤ 3355)
    (small : 31 ≤ E) (big : E ≤ 341168207538640 * p) :
    ∃ a b : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) = E ∧
      (∀ i ∈ a, i ∣ 342528240335385) ∧ (∀ i ∈ b, i ∣ 342528240335385) := by
  by_cases h : E ≤ 341168207538640
  · obtain ⟨a, ha, da⟩ := block E small h
    exact ⟨a, ∅, by simp [ha], fun i h => (da i h).1, by simp⟩
  let k := (E - 31) / p
  let r := (E - 31) % p
  have hr : r < p := Nat.mod_lt _ (by omega)
  have eqn : r + p * k = E - 31 := Nat.mod_add_div _ _
  have lk : 31 ≤ k := by
    by_contra hn
    have := Nat.mul_le_mul_left p (show k ≤ 30 by omega)
    omega
  have uk : k ≤ 341168207538640 := by
    by_contra hn
    have := Nat.mul_le_mul_left p (show 341168207538641 ≤ k by omega)
    omega
  obtain ⟨a, ha, da⟩ := block (r + 31) (by omega) (by omega)
  obtain ⟨b, hb, db⟩ := block k lk uk
  refine ⟨a, b, ?_, fun i h => (da i h).1, fun i h => (db i h).1⟩
  rw [ha, hb]
  omega


lemma three_blocks {p q E : ℕ} (lo : 870 ≤ p) (lt : p < q) (hi : q ≤ 3355)
    (small : 31 ≤ E) (big : E ≤ 342528240335385 * p + 341168207538640 * q) :
    ∃ a b c : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) + q * (∑ i ∈ c, i) = E ∧
      (∀ i ∈ a, i ∣ 342528240335385) ∧ (∀ i ∈ b, i ∣ 342528240335385) ∧ (∀ i ∈ c, i ∣ 342528240335385) := by
  by_cases low : E ≤ 341168207538640 * p
  · obtain ⟨a, b, hab, ha, hb⟩ := pieces lo (lt.le.trans hi) small low
    exact ⟨a, b, ∅, by simp [hab], ha, hb, by simp⟩
  by_cases high : 342528240335385 * p + 31 ≤ E
  · obtain ⟨a, c, hac, da, dc⟩ := pieces (lo.trans lt.le) hi
      (show 31 ≤ E - 342528240335385 * p by omega) (by omega)
    refine ⟨a, {342528240335385}, c, ?_, da, by simp, dc⟩
    rw [Finset.sum_singleton]
    omega
  obtain ⟨b, hb, db⟩ := block 171264120167692 (by decide) (by decide)
  obtain ⟨a, c, hac, da, dc⟩ := pieces (lo.trans lt.le) hi
    (show 31 ≤ E - 171264120167692 * p by omega) (by omega)
  refine ⟨a, b, c, ?_, da, fun i h => (db i h).1, dc⟩
  rw [hb]
  omega

lemma scaled {p : ℕ} (hp : p.Prime) (s : Finset ℕ) :
    (∑ x ∈ s.image (fun i => p * i), x) = p * ∑ i ∈ s, i := by
  rw [Finset.sum_image, Finset.mul_sum]
  intro i _ j _ eq
  exact Nat.eq_of_mul_eq_mul_left hp.pos eq

lemma scaled_proper {p q : ℕ} (hp : p.Prime) (hq : q.Prime) {i : ℕ}
    (hi : i ∣ 342528240335385) : p * i ∈ (342528240335385 * p * q).properDivisors := by
  have pp := hp.pos
  have dvd : p * i ∣ 342528240335385 * p := by
    obtain ⟨k, hk⟩ := hi
    exact ⟨k, by rw [hk]; ring⟩
  exact Nat.mem_properDivisors.mpr
    ⟨dvd_trans dvd (dvd_mul_right _ _),
      lt_of_le_of_lt (Nat.le_of_dvd (by positivity) dvd)
        (lt_mul_of_one_lt_right (by positivity) hq.one_lt)⟩

lemma remove_pieces {p q E : ℕ} (hp : p.Prime) (hq : q.Prime) (lo : 870 ≤ p)
    (lt : p < q)
    (hex : (∑ d ∈ (342528240335385 * p * q).properDivisors, d) = 342528240335385 * p * q + E)
    (ha : ∃ a b c : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) + q * (∑ i ∈ c, i) = E ∧
      (∀ i ∈ a, i ∣ 342528240335385) ∧ (∀ i ∈ b, i ∣ 342528240335385) ∧ (∀ i ∈ c, i ∣ 342528240335385)) :
    Nat.Pseudoperfect (342528240335385 * p * q) := by
  have pp := hp.pos
  have pq := hq.pos
  obtain ⟨a, b, c, hsum, da, db, dc⟩ := ha
  let u := b.image (fun i => p * i)
  let v := c.image (fun i => q * i)
  have np := hp.coprime_iff_not_dvd.mp (base_coprime hp (by omega))
  have nq := hq.coprime_iff_not_dvd.mp (base_coprime hq (by omega))
  have du : Disjoint a u := by
    refine Finset.disjoint_left.mpr ?_
    intro i hi hu
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hu
    exact np (dvd_trans (dvd_mul_right p j) (da _ hi))
  have dv : Disjoint (a ∪ u) v := by
    refine Finset.disjoint_left.mpr ?_
    intro i hi hv
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hv
    have hqi : q ∣ i := ⟨j, hj.symm⟩
    rcases Finset.mem_union.mp hi with ha | hu
    · exact nq (dvd_trans hqi (da i ha))
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hu
    rcases hq.dvd_mul.mp hqi with bad | good
    · exact (Nat.not_dvd_of_pos_of_lt pp lt) bad
    exact nq (dvd_trans good (db k hk))
  have sub : (a ∪ u) ∪ v ⊆ (342528240335385 * p * q).properDivisors := by
    intro i hi
    rcases Finset.mem_union.mp hi with hau | hv
    · rcases Finset.mem_union.mp hau with ha | hu
      · have hlt : 342528240335385 < 342528240335385 * p * q :=
          lt_trans (lt_mul_of_one_lt_right (by decide) hp.one_lt)
            (lt_mul_of_one_lt_right (by positivity) hq.one_lt)
        have h := da i ha
        exact Nat.mem_properDivisors.mpr
          ⟨dvd_trans (dvd_trans h (dvd_mul_right _ _)) (dvd_mul_right _ _),
            lt_of_le_of_lt (Nat.le_of_dvd (by decide) h) hlt⟩
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hu
      exact scaled_proper hp hq (db j hj)
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
    rw [mul_right_comm 342528240335385 p q]
    exact scaled_proper hq hp (dc j hj)
  have tot : (∑ i ∈ (a ∪ u) ∪ v, i) = E := by
    rw [Finset.sum_union dv, Finset.sum_union du]
    unfold u v
    rw [scaled hp b, scaled hq c, hsum]
  refine ⟨by positivity, (342528240335385 * p * q).properDivisors \ ((a ∪ u) ∪ v),
    Finset.sdiff_subset, ?_⟩
  have aux := Finset.sum_sdiff sub (f := fun i : ℕ => i)
  rw [tot, hex] at aux
  exact Nat.add_right_cancel aux

set_option maxHeartbeats 2000000 in
lemma two_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (lo : 870 ≤ p) (lt : p < q)
    (bound : 342528240335385 * p * q < 10 ^ 21) : ¬ Nat.Weird (342528240335385 * p * q) := by
  intro hw
  have ppos := hp.pos
  have qpos := hq.pos
  have hbp := (base_coprime hp (by omega)).symm
  have hq' : (342528240335385 * p).Coprime q :=
    ((base_coprime hq (by omega)).mul_right
      ((Nat.coprime_primes hq hp).mpr (Ne.symm lt.ne))).symm
  have sig : (∑ d ∈ (342528240335385 * p * q).divisors, d) = 684269303316480 * (p+1) * (q+1) := by
    rw [hq'.sum_divisors_mul, hbp.sum_divisors_mul, sigma_base, sigma_prime hp, sigma_prime hq]
  have pos : 342528240335385 * p * q ≠ 0 := by positivity
  rw [← Nat.insert_self_properDivisors pos, Finset.sum_insert Nat.self_notMem_properDivisors] at sig
  have hab : 342528240335385 * p * q < ∑ d ∈ (342528240335385 * p * q).properDivisors, d := hw.1
  obtain ⟨E, hE⟩ := Nat.exists_eq_add_of_le hab.le
  have hpos : 0 < E := by omega
  have he : E + 787177354290 * (p * q) = 684269303316480 * (p + q + 1) := by
    rw [hE] at sig
    linarith only [sig]
  have hprod : 870 * p + 870 * q ≤ p * q + 870 * 870 := by
    nlinarith only [lo, show 870 ≤ q from lo.trans lt.le]
  have hi : q ≤ 3355 := by
    have l := Nat.mul_le_mul_right q (Nat.mul_le_mul_left 342528240335385 lo)
    rw [mul_assoc] at l bound
    omega
  have gap : p+2 ≤ q := by
    obtain ⟨a, ha⟩ := hp.odd_of_ne_two (by omega)
    obtain ⟨b, hb⟩ := hq.odd_of_ne_two (by omega)
    omega
  have big : E ≤ 342528240335385 * p + 341168207538640 * q := by
    linarith only [lo, gap, hprod, he]
  have ne : E ≠ 30 := by
    intro eq
    exact not_thirty lo lt.le hi (by rw [eq] at he; exact he)
  have small : 31 ≤ E := by
    have div {e u v : ℕ} (pos : 0 < e) (bad : e ≠ 30) (eq : e + 30*u = 30*v) : 31 ≤ e := by
      omega
    exact div (u := 26239245143*(p*q)) (v := 22808976777216*(p+q+1)) hpos ne (by linarith only [he])
  apply hw.2
  exact remove_pieces hp hq lo lt hE (three_blocks lo lt hi small big)

lemma cutoff {p : ℕ} (hp : p.Prime) (hl : 195 ≤ p)
    (hd : Nat.Deficient (342528240335385 * p)) : 870 ≤ p := by
  have small := small_sum hd
  rw [(base_coprime hp hl).symm.sum_divisors_mul, sigma_base, sigma_prime hp] at small
  omega

end V11387

namespace V31

lemma base_coprime {p : ℕ} (hp : p.Prime) (hl : 195 ≤ p) :
    p.Coprime 932499820005 := by
  rw [show 932499820005 = 3 * 5 * 13 * 19 * 23 * 31^2 * 59 * 193 by decide]
  have h : ∀ k : ℕ, 0 < k → k ≤ 193 → p.Coprime k := by
    intro k hk le
    exact hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hk (by omega))
  have c0 : p.Coprime (3) := by
    exact h 3 (by decide) (by decide)
  have c1 : p.Coprime (5) := by
    exact h 5 (by decide) (by decide)
  have c2 : p.Coprime (13) := by
    exact h 13 (by decide) (by decide)
  have c3 : p.Coprime (19) := by
    exact h 19 (by decide) (by decide)
  have c4 : p.Coprime (23) := by
    exact h 23 (by decide) (by decide)
  have c5 : p.Coprime (31^2) := by
    apply Nat.Coprime.pow_right
    exact h 31 (by decide) (by decide)
  have c6 : p.Coprime (59) := by
    exact h 59 (by decide) (by decide)
  have c7 : p.Coprime (193) := by
    exact h 193 (by decide) (by decide)
  exact (((((((c0.mul_right c1).mul_right c2).mul_right c3).mul_right c4).mul_right c5).mul_right c6).mul_right c7)

set_option maxHeartbeats 1500000 in
lemma sigma_base : (∑ d ∈ Nat.divisors 932499820005, d) = 1864158105600 := by
  have h31 : (∑ d ∈ ((31 : ℕ)^2).divisors, d) = ∑ i ∈ Finset.range (2+1), (31 : ℕ)^i :=
    Nat.sum_divisors_prime_pow (by norm_num)
  rw [show 932499820005 = 3 * 5 * 13 * 19 * 23 * 31^2 * 59 * 193 by decide,
    (show Nat.Coprime (3 * 5 * 13 * 19 * 23 * 31^2 * 59) (193) by decide).sum_divisors_mul,
    (show Nat.Coprime (3 * 5 * 13 * 19 * 23 * 31^2) (59) by decide).sum_divisors_mul,
    (show Nat.Coprime (3 * 5 * 13 * 19 * 23) (31^2) by decide).sum_divisors_mul,
    (show Nat.Coprime (3 * 5 * 13 * 19) (23) by decide).sum_divisors_mul,
    (show Nat.Coprime (3 * 5 * 13) (19) by decide).sum_divisors_mul,
    (show Nat.Coprime (3 * 5) (13) by decide).sum_divisors_mul,
    (show Nat.Coprime (3) (5) by decide).sum_divisors_mul,
    sigma_prime (show Nat.Prime 3 by norm_num),
    sigma_prime (show Nat.Prime 5 by norm_num),
    sigma_prime (show Nat.Prime 13 by norm_num),
    sigma_prime (show Nat.Prime 19 by norm_num),
    sigma_prime (show Nat.Prime 23 by norm_num),
    h31,
    sigma_prime (show Nat.Prime 59 by norm_num),
    sigma_prime (show Nat.Prime 193 by norm_num)]
  norm_num [Finset.sum_range_succ]

def covers (m k : ℕ) : Prop :=
  ∀ r : ℕ, 31 ≤ r → r ≤ k →
    ∃ s : Finset ℕ, (∑ x ∈ s, x) = r ∧ ∀ x ∈ s, x ∣ 932499820005 ∧ x ≤ m

set_option maxHeartbeats 2000000 in
lemma seed : covers 31 69 := by
  intro r lo hi
  interval_cases r
  · exact ⟨{3, 13, 15}, by decide, by decide⟩
  · exact ⟨{1, 3, 13, 15}, by decide, by decide⟩
  · exact ⟨{5, 13, 15}, by decide, by decide⟩
  · exact ⟨{1, 5, 13, 15}, by decide, by decide⟩
  · exact ⟨{3, 13, 19}, by decide, by decide⟩
  · exact ⟨{3, 5, 13, 15}, by decide, by decide⟩
  · exact ⟨{1, 3, 5, 13, 15}, by decide, by decide⟩
  · exact ⟨{1, 5, 13, 19}, by decide, by decide⟩
  · exact ⟨{5, 15, 19}, by decide, by decide⟩
  · exact ⟨{3, 5, 13, 19}, by decide, by decide⟩
  · exact ⟨{1, 3, 5, 13, 19}, by decide, by decide⟩
  · exact ⟨{3, 5, 15, 19}, by decide, by decide⟩
  · exact ⟨{1, 3, 5, 15, 19}, by decide, by decide⟩
  · exact ⟨{3, 5, 13, 23}, by decide, by decide⟩
  · exact ⟨{1, 3, 5, 13, 23}, by decide, by decide⟩
  · exact ⟨{3, 5, 15, 23}, by decide, by decide⟩
  · exact ⟨{13, 15, 19}, by decide, by decide⟩
  · exact ⟨{1, 13, 15, 19}, by decide, by decide⟩
  · exact ⟨{5, 13, 31}, by decide, by decide⟩
  · exact ⟨{3, 13, 15, 19}, by decide, by decide⟩
  · exact ⟨{1, 3, 13, 15, 19}, by decide, by decide⟩
  · exact ⟨{5, 13, 15, 19}, by decide, by decide⟩
  · exact ⟨{1, 5, 13, 15, 19}, by decide, by decide⟩
  · exact ⟨{3, 13, 15, 23}, by decide, by decide⟩
  · exact ⟨{3, 5, 13, 15, 19}, by decide, by decide⟩
  · exact ⟨{1, 3, 5, 13, 15, 19}, by decide, by decide⟩
  · exact ⟨{1, 5, 13, 15, 23}, by decide, by decide⟩
  · exact ⟨{3, 13, 19, 23}, by decide, by decide⟩
  · exact ⟨{3, 5, 13, 15, 23}, by decide, by decide⟩
  · exact ⟨{1, 3, 5, 13, 15, 23}, by decide, by decide⟩
  · exact ⟨{1, 5, 13, 19, 23}, by decide, by decide⟩
  · exact ⟨{5, 15, 19, 23}, by decide, by decide⟩
  · exact ⟨{3, 5, 13, 19, 23}, by decide, by decide⟩
  · exact ⟨{1, 3, 5, 13, 19, 23}, by decide, by decide⟩
  · exact ⟨{3, 5, 15, 19, 23}, by decide, by decide⟩
  · exact ⟨{1, 3, 5, 15, 19, 23}, by decide, by decide⟩
  · exact ⟨{3, 5, 13, 15, 31}, by decide, by decide⟩
  · exact ⟨{1, 3, 5, 13, 15, 31}, by decide, by decide⟩
  · exact ⟨{1, 5, 13, 19, 31}, by decide, by decide⟩

lemma grow {m k d : ℕ} (prev : covers m k) (large : m < d)
    (div : d ∣ 932499820005) (gap : d + 30 ≤ k) : covers d (k + d) := by
  intro r lo hi
  by_cases h : r ≤ k
  · obtain ⟨s, total, ok⟩ := prev r lo h
    exact ⟨s, total, fun x hx => ⟨(ok x hx).1, (ok x hx).2.trans large.le⟩⟩
  obtain ⟨s, total, ok⟩ := prev (r - d) (by omega) (by omega)
  have fresh : d ∉ s := fun hd => (not_le_of_gt large) (ok d hd).2
  refine ⟨insert d s, ?_, ?_⟩
  · rw [Finset.sum_insert fresh, total]
    omega
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl | hxs
  · exact ⟨div, le_rfl⟩
  exact ⟨(ok x hxs).1, (ok x hxs).2.trans large.le⟩

def chain (last total : ℕ) (target endVal : ℕ) : List ℕ → Bool
  | [] => decide (last = target ∧ total = endVal)
  | d :: ds => decide (last < d ∧ d ∣ 932499820005 ∧ d+30 ≤ total) &&
      chain d (total+d) target endVal ds

lemma follow {m k u v : ℕ} (ds : List ℕ) (h : covers m k)
    (ok : chain m k u v ds = true) : covers u v := by
  induction ds generalizing m k with
  | nil =>
    simp only [chain, decide_eq_true_eq] at ok
    rw [← ok.1, ← ok.2]
    exact h
  | cons d ds ih =>
    simp only [chain, Bool.and_eq_true, decide_eq_true_eq] at ok
    exact ih (grow h ok.1.1 ok.1.2.1 ok.1.2.2) ok.2

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
lemma block : covers 310833273335 930987176208 :=
  follow [
    39, 69, 115, 247, 465, 965, 1829, 3705, 6785,
    13547, 27435, 55005, 104253, 210335, 421705, 799273, 1640613, 3245295,
    6520385, 12797637, 24880595, 27297205, 31171647, 32828721, 33534715, 33989423, 36167235,
    39218565, 40594655, 42013959, 42188835, 45811831, 50859003, 51070695, 51952745, 52859805,
    54714535, 55456427, 63988185, 64689547, 68834415, 70023265, 74332389, 74641785, 81051701,
    81891615, 84765005, 87190259, 100604145, 101968269, 105546103, 121783965, 123887315, 137435493,
    142257791, 154259689, 155858235, 164143605, 166369281, 169947115, 194068641, 207915233, 210069795,
    229059155, 243155103, 251686861, 254295015, 261570777, 277282135, 316638309, 322107019, 323447735,
    371661945, 405258505, 426773373, 435951295, 462779067, 509841345, 527730515, 623745699, 687177465,
    711288955, 755060583, 771298445, 831846405, 966321057, 970343205, 1039576165, 1053672113, 1215775515,
    1258434305, 1307853885, 1583191545, 1610535095, 2005375957, 2133866865, 2313895335, 2702898029, 3118728495,
    3161016339, 3271929193, 3775302915, 4782050359, 4831605285, 5268360565, 6016127871, 8108694087, 9815787579,
    10026879785, 13514490145, 14346151077, 15805081695, 16359645965, 23910251795, 30080639355, 40543470435, 49078937895,
    62166654667, 71730755385, 186499964001, 310833273335] seed (by decide)

namespace Lucas149920291

def digit (n : ℕ) (b : Bool) : ℕ := if b then n + n + 1 else n + n

def squareBit (a : ZMod 149920291) (b : Bool) : ZMod 149920291 :=
  if b then a * a * 2 else a * a

lemma powerBits (l : List Bool) (n : ℕ) :
    (2 : ZMod 149920291) ^ (l.foldl digit n) =
      l.foldl squareBit ((2 : ZMod 149920291) ^ n) := by
  induction l generalizing n with
  | nil => rfl
  | cons b l ih =>
    rw [List.foldl_cons, List.foldl_cons, ih]
    cases b <;> simp only [digit, squareBit, Bool.false_eq_true, if_false, if_true, pow_succ, pow_add]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase0 :
    (2 : ZMod 149920291) ^ ((149920291 - 1 : ℕ) / 1) = 1 := by
  rw [show (149920291 - 1 : ℕ) / 1 =
        [true, false, false, false, true, true, true, false, true, true, true, true, true, false, false, true, true, false, true, false, false, false, true, false, false, false, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase1 :
    (2 : ZMod 149920291) ^ ((149920291 - 1 : ℕ) / 2) ≠ 1 := by
  rw [show (149920291 - 1 : ℕ) / 2 =
        [true, false, false, false, true, true, true, false, true, true, true, true, true, false, false, true, true, false, true, false, false, false, true, false, false, false, true].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase2 :
    (2 : ZMod 149920291) ^ ((149920291 - 1 : ℕ) / 3) ≠ 1 := by
  rw [show (149920291 - 1 : ℕ) / 3 =
        [true, false, true, true, true, true, true, false, true, false, true, false, false, false, true, false, false, false, true, false, true, true, false, true, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase3 :
    (2 : ZMod 149920291) ^ ((149920291 - 1 : ℕ) / 5) ≠ 1 := by
  rw [show (149920291 - 1 : ℕ) / 5 =
        [true, true, true, false, false, true, false, false, true, true, false, false, false, false, true, false, true, false, false, true, true, true, false, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase4 :
    (2 : ZMod 149920291) ^ ((149920291 - 1 : ℕ) / 13) ≠ 1 := by
  rw [show (149920291 - 1 : ℕ) / 13 =
        [true, false, true, false, true, true, true, true, true, true, true, true, true, false, false, false, false, false, true, false, true, false, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase5 :
    (2 : ZMod 149920291) ^ ((149920291 - 1 : ℕ) / 97) ≠ 1 := by
  rw [show (149920291 - 1 : ℕ) / 97 =
        [true, false, true, true, true, true, false, false, true, false, true, false, true, false, true, true, false, false, false, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase6 :
    (2 : ZMod 149920291) ^ ((149920291 - 1 : ℕ) / 1321) ≠ 1 := by
  rw [show (149920291 - 1 : ℕ) / 1321 =
        [true, true, false, true, true, true, false, true, true, false, true, false, true, false, false, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxHeartbeats 3000000 in
lemma check : Nat.Prime 149920291 := by
  apply lucas_primality 149920291 2
  · simpa using powerCase0
  intro r hr hdiv
  rw [show 149920291 - 1 = (2 * 3^2 * 5 * 13 * 97 * 1321 : ℕ) by decide] at hdiv
  simp only [hr.dvd_mul] at hdiv
  rcases hdiv with ((((h | h) | h) | h) | h) | h
  · have eq : r = 2 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase1
  · have eq : r = 3 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow h)
    subst r
    exact powerCase2
  · have eq : r = 5 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase3
  · have eq : r = 13 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase4
  · have eq : r = 97 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase5
  · have eq : r = 1321 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase6

end Lucas149920291

namespace Lucas519923569189

def digit (n : ℕ) (b : Bool) : ℕ := if b then n + n + 1 else n + n

def squareBit (a : ZMod 519923569189) (b : Bool) : ZMod 519923569189 :=
  if b then a * a * 2 else a * a

lemma powerBits (l : List Bool) (n : ℕ) :
    (2 : ZMod 519923569189) ^ (l.foldl digit n) =
      l.foldl squareBit ((2 : ZMod 519923569189) ^ n) := by
  induction l generalizing n with
  | nil => rfl
  | cons b l ih =>
    rw [List.foldl_cons, List.foldl_cons, ih]
    cases b <;> simp only [digit, squareBit, Bool.false_eq_true, if_false, if_true, pow_succ, pow_add]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase0 :
    (2 : ZMod 519923569189) ^ ((519923569189 - 1 : ℕ) / 1) = 1 := by
  rw [show (519923569189 - 1 : ℕ) / 1 =
        [true, true, true, true, false, false, true, false, false, false, false, true, true, false, true, true, true, false, true, true, true, false, false, false, false, false, true, false, false, true, false, false, false, true, false, false, true, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase1 :
    (2 : ZMod 519923569189) ^ ((519923569189 - 1 : ℕ) / 2) ≠ 1 := by
  rw [show (519923569189 - 1 : ℕ) / 2 =
        [true, true, true, true, false, false, true, false, false, false, false, true, true, false, true, true, true, false, true, true, true, false, false, false, false, false, true, false, false, true, false, false, false, true, false, false, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase2 :
    (2 : ZMod 519923569189) ^ ((519923569189 - 1 : ℕ) / 3) ≠ 1 := by
  rw [show (519923569189 - 1 : ℕ) / 3 =
        [true, false, true, false, false, false, false, true, false, true, true, false, false, true, true, true, true, true, false, true, false, false, false, false, false, false, false, true, true, false, false, false, false, false, true, true, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase3 :
    (2 : ZMod 519923569189) ^ ((519923569189 - 1 : ℕ) / 17) ≠ 1 := by
  rw [show (519923569189 - 1 : ℕ) / 17 =
        [true, true, true, false, false, false, true, true, true, true, false, true, true, true, false, true, true, true, false, true, true, false, true, false, false, true, true, true, true, true, false, false, true, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase4 :
    (2 : ZMod 519923569189) ^ ((519923569189 - 1 : ℕ) / 149920291) ≠ 1 := by
  rw [show (519923569189 - 1 : ℕ) / 149920291 =
        [true, true, false, true, true, false, false, false, true, true, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxHeartbeats 3000000 in
lemma check : Nat.Prime 519923569189 := by
  apply lucas_primality 519923569189 2
  · simpa using powerCase0
  intro r hr hdiv
  rw [show 519923569189 - 1 = (2^2 * 3 * 17^2 * 149920291 : ℕ) by decide] at hdiv
  simp only [hr.dvd_mul] at hdiv
  rcases hdiv with ((h | h) | h) | h
  · have eq : r = 2 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow h)
    subst r
    exact powerCase1
  · have eq : r = 3 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase2
  · have eq : r = 17 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow h)
    subst r
    exact powerCase3
  · have eq : r = 149920291 := (Nat.prime_dvd_prime_iff_eq hr Lucas149920291.check).mp h
    subst r
    exact powerCase4

end Lucas519923569189

set_option maxHeartbeats 2500000 in
lemma not_thirty {p q : ℕ} (lo : 2216 ≤ p) (ord : p ≤ q) (hi : q ≤ 483928)
    (he : 30 + 841534410 * (p * q) = 1864158105600 * (p + q + 1)) : False := by
  have h1 : 62138603520 ≤ 28051147 * p := by linarith only [lo]
  have h2 : 62138603520 ≤ 28051147 * q := by linarith only [lo, ord]
  have eqn : (28051147 * p - 62138603520) * (28051147 * q - 62138603520) =
      519923569189 * 7429840337 := by
    have a := Nat.sub_add_cancel h1
    have b := Nat.sub_add_cancel h2
    have prod : (28051147*p - 62138603520 + 62138603520) * (28051147*q - 62138603520 + 62138603520) =
        28051147*p*(28051147*q) := by rw [a, b]
    linarith only [a, b, prod, he]
  have hd : 519923569189 ∣ (28051147 * p - 62138603520) * (28051147 * q - 62138603520) :=
    ⟨7429840337, eqn⟩
  have none : ∀ x : ℕ, 2216 ≤ x → x ≤ 483928 → ¬ 519923569189 ∣ 28051147 * x - 62138603520 := by
    clear hd eqn he
    intro x a b h
    obtain ⟨k, hk⟩ := h
    have hxs : 62138603520 ≤ 28051147 * x := by omega
    have heq := Nat.sub_add_cancel hxs
    rw [hk] at heq
    have eq : x + 519923569189 * (23353473*x) = 519923569189 * (432852925234*k + 51732365865) + 465739890195 := by
      linarith only [heq]
    have le : 23353473*x ≤ 432852925234*k + 51732365865 := by
      by_contra! bad
      have hbad := Nat.mul_le_mul_left 519923569189 (Nat.succ_le_of_lt bad)
      linarith only [hbad, eq, Nat.zero_le x]
    have hle := Nat.mul_le_mul_left 519923569189 le
    linarith only [hle, eq, b]
  rcases Lucas519923569189.check.dvd_mul.mp hd with bad | bad
  · exact none p lo (ord.trans hi) bad
  · exact none q (lo.trans ord) hi bad

lemma pieces {p E : ℕ} (lo : 2216 ≤ p) (hi : p ≤ 483928)
    (small : 31 ≤ E) (big : E ≤ 930987176208 * p) :
    ∃ a b : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) = E ∧
      (∀ i ∈ a, i ∣ 932499820005) ∧ (∀ i ∈ b, i ∣ 932499820005) := by
  by_cases h : E ≤ 930987176208
  · obtain ⟨a, ha, da⟩ := block E small h
    exact ⟨a, ∅, by simp [ha], fun i h => (da i h).1, by simp⟩
  let k := (E - 31) / p
  let r := (E - 31) % p
  have hr : r < p := Nat.mod_lt _ (by omega)
  have eqn : r + p * k = E - 31 := Nat.mod_add_div _ _
  have lk : 31 ≤ k := by
    by_contra hn
    have := Nat.mul_le_mul_left p (show k ≤ 30 by omega)
    omega
  have uk : k ≤ 930987176208 := by
    by_contra hn
    have := Nat.mul_le_mul_left p (show 930987176209 ≤ k by omega)
    omega
  obtain ⟨a, ha, da⟩ := block (r + 31) (by omega) (by omega)
  obtain ⟨b, hb, db⟩ := block k lk uk
  refine ⟨a, b, ?_, fun i h => (da i h).1, fun i h => (db i h).1⟩
  rw [ha, hb]
  omega


lemma three_blocks {p q E : ℕ} (lo : 2216 ≤ p) (lt : p < q) (hi : q ≤ 483928)
    (small : 31 ≤ E) (big : E ≤ 932499820005 * p + 930987176208 * q) :
    ∃ a b c : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) + q * (∑ i ∈ c, i) = E ∧
      (∀ i ∈ a, i ∣ 932499820005) ∧ (∀ i ∈ b, i ∣ 932499820005) ∧ (∀ i ∈ c, i ∣ 932499820005) := by
  by_cases low : E ≤ 930987176208 * p
  · obtain ⟨a, b, hab, ha, hb⟩ := pieces lo (lt.le.trans hi) small low
    exact ⟨a, b, ∅, by simp [hab], ha, hb, by simp⟩
  by_cases high : 932499820005 * p + 31 ≤ E
  · obtain ⟨a, c, hac, da, dc⟩ := pieces (lo.trans lt.le) hi
      (show 31 ≤ E - 932499820005 * p by omega) (by omega)
    refine ⟨a, {932499820005}, c, ?_, da, by simp, dc⟩
    rw [Finset.sum_singleton]
    omega
  obtain ⟨b, hb, db⟩ := block 466249910002 (by decide) (by decide)
  obtain ⟨a, c, hac, da, dc⟩ := pieces (lo.trans lt.le) hi
    (show 31 ≤ E - 466249910002 * p by omega) (by omega)
  refine ⟨a, b, c, ?_, da, fun i h => (db i h).1, dc⟩
  rw [hb]
  omega

lemma scaled {p : ℕ} (hp : p.Prime) (s : Finset ℕ) :
    (∑ x ∈ s.image (fun i => p * i), x) = p * ∑ i ∈ s, i := by
  rw [Finset.sum_image, Finset.mul_sum]
  intro i _ j _ eq
  exact Nat.eq_of_mul_eq_mul_left hp.pos eq

lemma scaled_proper {p q : ℕ} (hp : p.Prime) (hq : q.Prime) {i : ℕ}
    (hi : i ∣ 932499820005) : p * i ∈ (932499820005 * p * q).properDivisors := by
  have pp := hp.pos
  have dvd : p * i ∣ 932499820005 * p := by
    obtain ⟨k, hk⟩ := hi
    exact ⟨k, by rw [hk]; ring⟩
  exact Nat.mem_properDivisors.mpr
    ⟨dvd_trans dvd (dvd_mul_right _ _),
      lt_of_le_of_lt (Nat.le_of_dvd (by positivity) dvd)
        (lt_mul_of_one_lt_right (by positivity) hq.one_lt)⟩

lemma remove_pieces {p q E : ℕ} (hp : p.Prime) (hq : q.Prime) (lo : 2216 ≤ p)
    (lt : p < q)
    (hex : (∑ d ∈ (932499820005 * p * q).properDivisors, d) = 932499820005 * p * q + E)
    (ha : ∃ a b c : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) + q * (∑ i ∈ c, i) = E ∧
      (∀ i ∈ a, i ∣ 932499820005) ∧ (∀ i ∈ b, i ∣ 932499820005) ∧ (∀ i ∈ c, i ∣ 932499820005)) :
    Nat.Pseudoperfect (932499820005 * p * q) := by
  have pp := hp.pos
  have pq := hq.pos
  obtain ⟨a, b, c, hsum, da, db, dc⟩ := ha
  let u := b.image (fun i => p * i)
  let v := c.image (fun i => q * i)
  have np := hp.coprime_iff_not_dvd.mp (base_coprime hp (by omega))
  have nq := hq.coprime_iff_not_dvd.mp (base_coprime hq (by omega))
  have du : Disjoint a u := by
    refine Finset.disjoint_left.mpr ?_
    intro i hi hu
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hu
    exact np (dvd_trans (dvd_mul_right p j) (da _ hi))
  have dv : Disjoint (a ∪ u) v := by
    refine Finset.disjoint_left.mpr ?_
    intro i hi hv
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hv
    have hqi : q ∣ i := ⟨j, hj.symm⟩
    rcases Finset.mem_union.mp hi with ha | hu
    · exact nq (dvd_trans hqi (da i ha))
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hu
    rcases hq.dvd_mul.mp hqi with bad | good
    · exact (Nat.not_dvd_of_pos_of_lt pp lt) bad
    exact nq (dvd_trans good (db k hk))
  have sub : (a ∪ u) ∪ v ⊆ (932499820005 * p * q).properDivisors := by
    intro i hi
    rcases Finset.mem_union.mp hi with hau | hv
    · rcases Finset.mem_union.mp hau with ha | hu
      · have hlt : 932499820005 < 932499820005 * p * q :=
          lt_trans (lt_mul_of_one_lt_right (by decide) hp.one_lt)
            (lt_mul_of_one_lt_right (by positivity) hq.one_lt)
        have h := da i ha
        exact Nat.mem_properDivisors.mpr
          ⟨dvd_trans (dvd_trans h (dvd_mul_right _ _)) (dvd_mul_right _ _),
            lt_of_le_of_lt (Nat.le_of_dvd (by decide) h) hlt⟩
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hu
      exact scaled_proper hp hq (db j hj)
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
    rw [mul_right_comm 932499820005 p q]
    exact scaled_proper hq hp (dc j hj)
  have tot : (∑ i ∈ (a ∪ u) ∪ v, i) = E := by
    rw [Finset.sum_union dv, Finset.sum_union du]
    unfold u v
    rw [scaled hp b, scaled hq c, hsum]
  refine ⟨by positivity, (932499820005 * p * q).properDivisors \ ((a ∪ u) ∪ v),
    Finset.sdiff_subset, ?_⟩
  have aux := Finset.sum_sdiff sub (f := fun i : ℕ => i)
  rw [tot, hex] at aux
  exact Nat.add_right_cancel aux

set_option maxHeartbeats 2000000 in
lemma two_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (lo : 2216 ≤ p) (lt : p < q)
    (bound : 932499820005 * p * q < 10 ^ 21) : ¬ Nat.Weird (932499820005 * p * q) := by
  intro hw
  have ppos := hp.pos
  have qpos := hq.pos
  have hbp := (base_coprime hp (by omega)).symm
  have hq' : (932499820005 * p).Coprime q :=
    ((base_coprime hq (by omega)).mul_right
      ((Nat.coprime_primes hq hp).mpr (Ne.symm lt.ne))).symm
  have sig : (∑ d ∈ (932499820005 * p * q).divisors, d) = 1864158105600 * (p+1) * (q+1) := by
    rw [hq'.sum_divisors_mul, hbp.sum_divisors_mul, sigma_base, sigma_prime hp, sigma_prime hq]
  have pos : 932499820005 * p * q ≠ 0 := by positivity
  rw [← Nat.insert_self_properDivisors pos, Finset.sum_insert Nat.self_notMem_properDivisors] at sig
  have hab : 932499820005 * p * q < ∑ d ∈ (932499820005 * p * q).properDivisors, d := hw.1
  obtain ⟨E, hE⟩ := Nat.exists_eq_add_of_le hab.le
  have hpos : 0 < E := by omega
  have he : E + 841534410 * (p * q) = 1864158105600 * (p + q + 1) := by
    rw [hE] at sig
    linarith only [sig]
  have hprod : 2216 * p + 2216 * q ≤ p * q + 2216 * 2216 := by
    nlinarith only [lo, show 2216 ≤ q from lo.trans lt.le]
  have hi : q ≤ 483928 := by
    have l := Nat.mul_le_mul_right q (Nat.mul_le_mul_left 932499820005 lo)
    rw [mul_assoc] at l bound
    omega
  have gap : p+2 ≤ q := by
    obtain ⟨a, ha⟩ := hp.odd_of_ne_two (by omega)
    obtain ⟨b, hb⟩ := hq.odd_of_ne_two (by omega)
    omega
  have big : E ≤ 932499820005 * p + 930987176208 * q := by
    linarith only [lo, gap, hprod, he]
  have ne : E ≠ 30 := by
    intro eq
    exact not_thirty lo lt.le hi (by rw [eq] at he; exact he)
  have small : 31 ≤ E := by
    have div {e u v : ℕ} (pos : 0 < e) (bad : e ≠ 30) (eq : e + 30*u = 30*v) : 31 ≤ e := by
      omega
    exact div (u := 28051147*(p*q)) (v := 62138603520*(p+q+1)) hpos ne (by linarith only [he])
  apply hw.2
  exact remove_pieces hp hq lo lt hE (three_blocks lo lt hi small big)

lemma cutoff {p : ℕ} (hp : p.Prime) (hl : 195 ≤ p)
    (hd : Nat.Deficient (932499820005 * p)) : 2216 ≤ p := by
  have small := small_sum hd
  rw [(base_coprime hp hl).symm.sum_divisors_mul, sigma_base, sigma_prime hp] at small
  omega

end V31

namespace V5983

lemma base_coprime {p : ℕ} (hp : p.Prime) (hl : 195 ≤ p) :
    p.Coprime 179972465260965 := by
  rw [show 179972465260965 = 3 * 5 * 13 * 19 * 23 * 31^2 * 59 * 193^2 by decide]
  have h : ∀ k : ℕ, 0 < k → k ≤ 193 → p.Coprime k := by
    intro k hk le
    exact hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hk (by omega))
  have c0 : p.Coprime (3) := by
    exact h 3 (by decide) (by decide)
  have c1 : p.Coprime (5) := by
    exact h 5 (by decide) (by decide)
  have c2 : p.Coprime (13) := by
    exact h 13 (by decide) (by decide)
  have c3 : p.Coprime (19) := by
    exact h 19 (by decide) (by decide)
  have c4 : p.Coprime (23) := by
    exact h 23 (by decide) (by decide)
  have c5 : p.Coprime (31^2) := by
    apply Nat.Coprime.pow_right
    exact h 31 (by decide) (by decide)
  have c6 : p.Coprime (59) := by
    exact h 59 (by decide) (by decide)
  have c7 : p.Coprime (193^2) := by
    apply Nat.Coprime.pow_right
    exact h 193 (by decide) (by decide)
  exact (((((((c0.mul_right c1).mul_right c2).mul_right c3).mul_right c4).mul_right c5).mul_right c6).mul_right c7)

set_option maxHeartbeats 1500000 in
lemma sigma_base : (∑ d ∈ Nat.divisors 179972465260965, d) = 359792123443200 := by
  have h31 : (∑ d ∈ ((31 : ℕ)^2).divisors, d) = ∑ i ∈ Finset.range (2+1), (31 : ℕ)^i :=
    Nat.sum_divisors_prime_pow (by norm_num)
  have h193 : (∑ d ∈ ((193 : ℕ)^2).divisors, d) = ∑ i ∈ Finset.range (2+1), (193 : ℕ)^i :=
    Nat.sum_divisors_prime_pow (by norm_num)
  rw [show 179972465260965 = 3 * 5 * 13 * 19 * 23 * 31^2 * 59 * 193^2 by decide,
    (show Nat.Coprime (3 * 5 * 13 * 19 * 23 * 31^2 * 59) (193^2) by decide).sum_divisors_mul,
    (show Nat.Coprime (3 * 5 * 13 * 19 * 23 * 31^2) (59) by decide).sum_divisors_mul,
    (show Nat.Coprime (3 * 5 * 13 * 19 * 23) (31^2) by decide).sum_divisors_mul,
    (show Nat.Coprime (3 * 5 * 13 * 19) (23) by decide).sum_divisors_mul,
    (show Nat.Coprime (3 * 5 * 13) (19) by decide).sum_divisors_mul,
    (show Nat.Coprime (3 * 5) (13) by decide).sum_divisors_mul,
    (show Nat.Coprime (3) (5) by decide).sum_divisors_mul,
    sigma_prime (show Nat.Prime 3 by norm_num),
    sigma_prime (show Nat.Prime 5 by norm_num),
    sigma_prime (show Nat.Prime 13 by norm_num),
    sigma_prime (show Nat.Prime 19 by norm_num),
    sigma_prime (show Nat.Prime 23 by norm_num),
    h31,
    sigma_prime (show Nat.Prime 59 by norm_num),
    h193]
  norm_num [Finset.sum_range_succ]

def covers (m k : ℕ) : Prop :=
  ∀ r : ℕ, 31 ≤ r → r ≤ k →
    ∃ s : Finset ℕ, (∑ x ∈ s, x) = r ∧ ∀ x ∈ s, x ∣ 179972465260965 ∧ x ≤ m

set_option maxHeartbeats 2000000 in
lemma seed : covers 31 69 := by
  intro r lo hi
  interval_cases r
  · exact ⟨{3, 13, 15}, by decide, by decide⟩
  · exact ⟨{1, 3, 13, 15}, by decide, by decide⟩
  · exact ⟨{5, 13, 15}, by decide, by decide⟩
  · exact ⟨{1, 5, 13, 15}, by decide, by decide⟩
  · exact ⟨{3, 13, 19}, by decide, by decide⟩
  · exact ⟨{3, 5, 13, 15}, by decide, by decide⟩
  · exact ⟨{1, 3, 5, 13, 15}, by decide, by decide⟩
  · exact ⟨{1, 5, 13, 19}, by decide, by decide⟩
  · exact ⟨{5, 15, 19}, by decide, by decide⟩
  · exact ⟨{3, 5, 13, 19}, by decide, by decide⟩
  · exact ⟨{1, 3, 5, 13, 19}, by decide, by decide⟩
  · exact ⟨{3, 5, 15, 19}, by decide, by decide⟩
  · exact ⟨{1, 3, 5, 15, 19}, by decide, by decide⟩
  · exact ⟨{3, 5, 13, 23}, by decide, by decide⟩
  · exact ⟨{1, 3, 5, 13, 23}, by decide, by decide⟩
  · exact ⟨{3, 5, 15, 23}, by decide, by decide⟩
  · exact ⟨{13, 15, 19}, by decide, by decide⟩
  · exact ⟨{1, 13, 15, 19}, by decide, by decide⟩
  · exact ⟨{5, 13, 31}, by decide, by decide⟩
  · exact ⟨{3, 13, 15, 19}, by decide, by decide⟩
  · exact ⟨{1, 3, 13, 15, 19}, by decide, by decide⟩
  · exact ⟨{5, 13, 15, 19}, by decide, by decide⟩
  · exact ⟨{1, 5, 13, 15, 19}, by decide, by decide⟩
  · exact ⟨{3, 13, 15, 23}, by decide, by decide⟩
  · exact ⟨{3, 5, 13, 15, 19}, by decide, by decide⟩
  · exact ⟨{1, 3, 5, 13, 15, 19}, by decide, by decide⟩
  · exact ⟨{1, 5, 13, 15, 23}, by decide, by decide⟩
  · exact ⟨{3, 13, 19, 23}, by decide, by decide⟩
  · exact ⟨{3, 5, 13, 15, 23}, by decide, by decide⟩
  · exact ⟨{1, 3, 5, 13, 15, 23}, by decide, by decide⟩
  · exact ⟨{1, 5, 13, 19, 23}, by decide, by decide⟩
  · exact ⟨{5, 15, 19, 23}, by decide, by decide⟩
  · exact ⟨{3, 5, 13, 19, 23}, by decide, by decide⟩
  · exact ⟨{1, 3, 5, 13, 19, 23}, by decide, by decide⟩
  · exact ⟨{3, 5, 15, 19, 23}, by decide, by decide⟩
  · exact ⟨{1, 3, 5, 15, 19, 23}, by decide, by decide⟩
  · exact ⟨{3, 5, 13, 15, 31}, by decide, by decide⟩
  · exact ⟨{1, 3, 5, 13, 15, 31}, by decide, by decide⟩
  · exact ⟨{1, 5, 13, 19, 31}, by decide, by decide⟩

lemma grow {m k d : ℕ} (prev : covers m k) (large : m < d)
    (div : d ∣ 179972465260965) (gap : d + 30 ≤ k) : covers d (k + d) := by
  intro r lo hi
  by_cases h : r ≤ k
  · obtain ⟨s, total, ok⟩ := prev r lo h
    exact ⟨s, total, fun x hx => ⟨(ok x hx).1, (ok x hx).2.trans large.le⟩⟩
  obtain ⟨s, total, ok⟩ := prev (r - d) (by omega) (by omega)
  have fresh : d ∉ s := fun hd => (not_le_of_gt large) (ok d hd).2
  refine ⟨insert d s, ?_, ?_⟩
  · rw [Finset.sum_insert fresh, total]
    omega
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl | hxs
  · exact ⟨div, le_rfl⟩
  exact ⟨(ok x hxs).1, (ok x hxs).2.trans large.le⟩

def chain (last total : ℕ) (target endVal : ℕ) : List ℕ → Bool
  | [] => decide (last = target ∧ total = endVal)
  | d :: ds => decide (last < d ∧ d ∣ 179972465260965 ∧ d+30 ≤ total) &&
      chain d (total+d) target endVal ds

lemma follow {m k u v : ℕ} (ds : List ℕ) (h : covers m k)
    (ok : chain m k u v ds = true) : covers u v := by
  induction ds generalizing m k with
  | nil =>
    simp only [chain, decide_eq_true_eq] at ok
    rw [← ok.1, ← ok.2]
    exact h
  | cons d ds ih =>
    simp only [chain, Bool.and_eq_true, decide_eq_true_eq] at ok
    exact ih (grow h ok.1.1 ok.1.2.1 ok.1.2.2) ok.2

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
lemma block : covers 59990821753655 179751441248229 :=
  follow [
    39, 69, 115, 247, 465, 965, 1829, 3705, 6785,
    13547, 27435, 55005, 104253, 210335, 421705, 799273, 1640613, 3245295,
    6520385, 12850905, 24880595, 50546893, 100604145, 194068641, 371661945, 758203395, 1513836609,
    2523061015, 2657008419, 2702898029, 2714148385, 2881172901, 3118728495, 3161016339, 3174173535, 3271929193,
    3285548045, 3400647455, 3775302915, 3883319997, 4116573235, 4278233895, 4428347365, 4700861049, 4782050359,
    4801954835, 4831605285, 5178914715, 5268360565, 6016127871, 6335943153, 6472199995, 6559958639, 6980276355,
    7569183045, 7834768415, 8108694087, 8142445155, 8841683383, 9815787579, 9856644135, 10026879785, 10201942365,
    10559905255, 10703090411, 12349719705, 12485082571, 13285042095, 13514490145, 14346151077, 14405864505, 15642978293,
    15805081695, 16359645965, 16827719987, 19416599985, 19679875917, 20370397879, 23504305245, 23910251795, 26525050149,
    27455753663, 29772119977, 30080639355, 31679715765, 32109271233, 32799793195, 37455247713, 40127639969, 40543470435,
    44208416915, 46928934879, 48575564173, 49078937895, 50483159961, 53515452055, 61111193637, 62166654667, 62425412855,
    71730755385, 78214891465, 82367260989, 84138599935, 89316359931, 98399379585, 101851989395, 120382919907, 132625250745,
    137278768315, 145726692519, 148860599885, 160546356165, 186499964001, 187276238565, 200638199845, 203358717809, 234644674395,
    242877820865, 252415799805, 305555968185, 310833273335, 387037559701, 411836304945, 446581799655, 521659319597, 601914599535,
    610076153427, 631482334249, 728633462595, 922935719287, 932499820005, 1016793589045, 1161112679103, 1564977958791, 1894447002747,
    1935187798505, 2608296597985, 2768807157861, 3050380767135, 3157411671245, 4614678596435, 5805563395515, 7824889793955, 9472235013735,
    11998164350731, 13844035789305, 35994493052193, 59990821753655] seed (by decide)

namespace Lucas677670322451

def digit (n : ℕ) (b : Bool) : ℕ := if b then n + n + 1 else n + n

def squareBit (a : ZMod 677670322451) (b : Bool) : ZMod 677670322451 :=
  if b then a * a * 2 else a * a

lemma powerBits (l : List Bool) (n : ℕ) :
    (2 : ZMod 677670322451) ^ (l.foldl digit n) =
      l.foldl squareBit ((2 : ZMod 677670322451) ^ n) := by
  induction l generalizing n with
  | nil => rfl
  | cons b l ih =>
    rw [List.foldl_cons, List.foldl_cons, ih]
    cases b <;> simp only [digit, squareBit, Bool.false_eq_true, if_false, if_true, pow_succ, pow_add]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase0 :
    (2 : ZMod 677670322451) ^ ((677670322451 - 1 : ℕ) / 1) = 1 := by
  rw [show (677670322451 - 1 : ℕ) / 1 =
        [true, false, false, true, true, true, false, true, true, true, false, false, true, false, false, false, false, true, false, false, true, true, false, false, true, false, false, false, false, false, false, true, false, false, false, true, false, false, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase1 :
    (2 : ZMod 677670322451) ^ ((677670322451 - 1 : ℕ) / 2) ≠ 1 := by
  rw [show (677670322451 - 1 : ℕ) / 2 =
        [true, false, false, true, true, true, false, true, true, true, false, false, true, false, false, false, false, true, false, false, true, true, false, false, true, false, false, false, false, false, false, true, false, false, false, true, false, false, true].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase2 :
    (2 : ZMod 677670322451) ^ ((677670322451 - 1 : ℕ) / 5) ≠ 1 := by
  rw [show (677670322451 - 1 : ℕ) / 5 =
        [true, true, true, true, true, true, false, false, false, true, true, true, false, false, true, true, true, false, true, false, true, true, false, true, true, false, false, true, true, false, true, true, false, true, false, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase3 :
    (2 : ZMod 677670322451) ^ ((677670322451 - 1 : ℕ) / 11) ≠ 1 := by
  rw [show (677670322451 - 1 : ℕ) / 11 =
        [true, true, true, false, false, true, false, true, true, false, false, false, false, false, false, false, false, true, true, false, true, true, true, true, false, true, false, false, false, true, true, true, false, true, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase4 :
    (2 : ZMod 677670322451) ^ ((677670322451 - 1 : ℕ) / 41) ≠ 1 := by
  rw [show (677670322451 - 1 : ℕ) / 41 =
        [true, true, true, true, false, true, true, false, false, true, false, false, true, false, true, true, false, true, true, false, false, true, false, false, true, false, true, true, false, false, false, false, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase5 :
    (2 : ZMod 677670322451) ^ ((677670322451 - 1 : ℕ) / 229) ≠ 1 := by
  rw [show (677670322451 - 1 : ℕ) / 229 =
        [true, false, true, true, false, false, false, false, false, true, true, false, false, false, true, false, true, false, true, true, false, true, false, true, true, false, true, false, true, false, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase6 :
    (2 : ZMod 677670322451) ^ ((677670322451 - 1 : ℕ) / 131231) ≠ 1 := by
  rw [show (677670322451 - 1 : ℕ) / 131231 =
        [true, false, false, true, true, true, false, true, true, false, false, true, false, true, true, true, false, true, false, true, true, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxHeartbeats 3000000 in
lemma check : Nat.Prime 677670322451 := by
  apply lucas_primality 677670322451 2
  · simpa using powerCase0
  intro r hr hdiv
  rw [show 677670322451 - 1 = (2 * 5^2 * 11 * 41 * 229 * 131231 : ℕ) by decide] at hdiv
  simp only [hr.dvd_mul] at hdiv
  rcases hdiv with ((((h | h) | h) | h) | h) | h
  · have eq : r = 2 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase1
  · have eq : r = 5 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow h)
    subst r
    exact powerCase2
  · have eq : r = 11 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase3
  · have eq : r = 41 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase4
  · have eq : r = 229 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase5
  · have eq : r = 131231 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase6

end Lucas677670322451

namespace Lucas17347004914100699

def digit (n : ℕ) (b : Bool) : ℕ := if b then n + n + 1 else n + n

def squareBit (a : ZMod 17347004914100699) (b : Bool) : ZMod 17347004914100699 :=
  if b then a * a * 2 else a * a

lemma powerBits (l : List Bool) (n : ℕ) :
    (2 : ZMod 17347004914100699) ^ (l.foldl digit n) =
      l.foldl squareBit ((2 : ZMod 17347004914100699) ^ n) := by
  induction l generalizing n with
  | nil => rfl
  | cons b l ih =>
    rw [List.foldl_cons, List.foldl_cons, ih]
    cases b <;> simp only [digit, squareBit, Bool.false_eq_true, if_false, if_true, pow_succ, pow_add]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase0 :
    (2 : ZMod 17347004914100699) ^ ((17347004914100699 - 1 : ℕ) / 1) = 1 := by
  rw [show (17347004914100699 - 1 : ℕ) / 1 =
        [true, true, true, true, false, true, true, false, true, false, false, false, false, true, false, false, false, false, false, false, true, false, false, true, false, true, false, false, false, true, true, true, false, true, false, false, true, false, false, true, true, false, true, false, false, true, true, true, false, true, true, false, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase1 :
    (2 : ZMod 17347004914100699) ^ ((17347004914100699 - 1 : ℕ) / 2) ≠ 1 := by
  rw [show (17347004914100699 - 1 : ℕ) / 2 =
        [true, true, true, true, false, true, true, false, true, false, false, false, false, true, false, false, false, false, false, false, true, false, false, true, false, true, false, false, false, true, true, true, false, true, false, false, true, false, false, true, true, false, true, false, false, true, true, true, false, true, true, false, true].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase2 :
    (2 : ZMod 17347004914100699) ^ ((17347004914100699 - 1 : ℕ) / 12799) ≠ 1 := by
  rw [show (17347004914100699 - 1 : ℕ) / 12799 =
        [true, false, false, true, true, true, false, true, true, true, false, false, true, false, false, false, false, true, false, false, true, true, false, false, true, false, false, false, false, false, false, true, false, false, false, true, false, false, true, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase3 :
    (2 : ZMod 17347004914100699) ^ ((17347004914100699 - 1 : ℕ) / 677670322451) ≠ 1 := by
  rw [show (17347004914100699 - 1 : ℕ) / 677670322451 =
        [true, true, false, false, false, true, true, true, true, true, true, true, true, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxHeartbeats 3000000 in
lemma check : Nat.Prime 17347004914100699 := by
  apply lucas_primality 17347004914100699 2
  · simpa using powerCase0
  intro r hr hdiv
  rw [show 17347004914100699 - 1 = (2 * 12799 * 677670322451 : ℕ) by decide] at hdiv
  simp only [hr.dvd_mul] at hdiv
  rcases hdiv with (h | h) | h
  · have eq : r = 2 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase1
  · have eq : r = 12799 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase2
  · have eq : r = 677670322451 := (Nat.prime_dvd_prime_iff_eq hr Lucas677670322451.check).mp h
    subst r
    exact powerCase3

end Lucas17347004914100699

set_option maxHeartbeats 2500000 in
lemma not_thirty {p q : ℕ} (lo : 2355 ≤ p) (ord : p ≤ q) (hi : q ≤ 2359)
    (he : 30 + 152807078730 * (p * q) = 359792123443200 * (p + q + 1)) : False := by
  have h1 : 11993070781440 ≤ 5093569291 * p := by linarith only [lo]
  have h2 : 11993070781440 ≤ 5093569291 * q := by linarith only [lo, ord]
  have eqn : (5093569291 * p - 11993070781440) * (5093569291 * q - 11993070781440) =
      17347004914100699 * 8295082351 := by
    have a := Nat.sub_add_cancel h1
    have b := Nat.sub_add_cancel h2
    have prod : (5093569291*p - 11993070781440 + 11993070781440) * (5093569291*q - 11993070781440 + 11993070781440) =
        5093569291*p*(5093569291*q) := by rw [a, b]
    linarith only [a, b, prod, he]
  have hd : 17347004914100699 ∣ (5093569291 * p - 11993070781440) * (5093569291 * q - 11993070781440) :=
    ⟨8295082351, eqn⟩
  have none : ∀ x : ℕ, 2355 ≤ x → x ≤ 2359 → ¬ 17347004914100699 ∣ 5093569291 * x - 11993070781440 := by
    clear hd eqn he
    intro x a b h
    obtain ⟨k, hk⟩ := h
    have ub : 5093569291 * x - 11993070781440 < 17347004914100699 := by
      exact lt_of_le_of_lt (Nat.sub_le _ _) (by linarith only [b])
    exact (Nat.not_dvd_of_pos_of_lt (Nat.sub_pos_of_lt (by linarith only [a])) ub) ⟨k, hk⟩
  rcases Lucas17347004914100699.check.dvd_mul.mp hd with bad | bad
  · exact none p lo (ord.trans hi) bad
  · exact none q (lo.trans ord) hi bad

lemma pieces {p E : ℕ} (lo : 2355 ≤ p) (hi : p ≤ 2359)
    (small : 31 ≤ E) (big : E ≤ 179751441248229 * p) :
    ∃ a b : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) = E ∧
      (∀ i ∈ a, i ∣ 179972465260965) ∧ (∀ i ∈ b, i ∣ 179972465260965) := by
  by_cases h : E ≤ 179751441248229
  · obtain ⟨a, ha, da⟩ := block E small h
    exact ⟨a, ∅, by simp [ha], fun i h => (da i h).1, by simp⟩
  let k := (E - 31) / p
  let r := (E - 31) % p
  have hr : r < p := Nat.mod_lt _ (by omega)
  have eqn : r + p * k = E - 31 := Nat.mod_add_div _ _
  have lk : 31 ≤ k := by
    by_contra hn
    have := Nat.mul_le_mul_left p (show k ≤ 30 by omega)
    omega
  have uk : k ≤ 179751441248229 := by
    by_contra hn
    have := Nat.mul_le_mul_left p (show 179751441248230 ≤ k by omega)
    omega
  obtain ⟨a, ha, da⟩ := block (r + 31) (by omega) (by omega)
  obtain ⟨b, hb, db⟩ := block k lk uk
  refine ⟨a, b, ?_, fun i h => (da i h).1, fun i h => (db i h).1⟩
  rw [ha, hb]
  omega


lemma three_blocks {p q E : ℕ} (lo : 2355 ≤ p) (lt : p < q) (hi : q ≤ 2359)
    (small : 31 ≤ E) (big : E ≤ 179972465260965 * p + 179751441248229 * q) :
    ∃ a b c : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) + q * (∑ i ∈ c, i) = E ∧
      (∀ i ∈ a, i ∣ 179972465260965) ∧ (∀ i ∈ b, i ∣ 179972465260965) ∧ (∀ i ∈ c, i ∣ 179972465260965) := by
  by_cases low : E ≤ 179751441248229 * p
  · obtain ⟨a, b, hab, ha, hb⟩ := pieces lo (lt.le.trans hi) small low
    exact ⟨a, b, ∅, by simp [hab], ha, hb, by simp⟩
  by_cases high : 179972465260965 * p + 31 ≤ E
  · obtain ⟨a, c, hac, da, dc⟩ := pieces (lo.trans lt.le) hi
      (show 31 ≤ E - 179972465260965 * p by omega) (by omega)
    refine ⟨a, {179972465260965}, c, ?_, da, by simp, dc⟩
    rw [Finset.sum_singleton]
    omega
  obtain ⟨b, hb, db⟩ := block 89986232630482 (by decide) (by decide)
  obtain ⟨a, c, hac, da, dc⟩ := pieces (lo.trans lt.le) hi
    (show 31 ≤ E - 89986232630482 * p by omega) (by omega)
  refine ⟨a, b, c, ?_, da, fun i h => (db i h).1, dc⟩
  rw [hb]
  omega

lemma scaled {p : ℕ} (hp : p.Prime) (s : Finset ℕ) :
    (∑ x ∈ s.image (fun i => p * i), x) = p * ∑ i ∈ s, i := by
  rw [Finset.sum_image, Finset.mul_sum]
  intro i _ j _ eq
  exact Nat.eq_of_mul_eq_mul_left hp.pos eq

lemma scaled_proper {p q : ℕ} (hp : p.Prime) (hq : q.Prime) {i : ℕ}
    (hi : i ∣ 179972465260965) : p * i ∈ (179972465260965 * p * q).properDivisors := by
  have pp := hp.pos
  have dvd : p * i ∣ 179972465260965 * p := by
    obtain ⟨k, hk⟩ := hi
    exact ⟨k, by rw [hk]; ring⟩
  exact Nat.mem_properDivisors.mpr
    ⟨dvd_trans dvd (dvd_mul_right _ _),
      lt_of_le_of_lt (Nat.le_of_dvd (by positivity) dvd)
        (lt_mul_of_one_lt_right (by positivity) hq.one_lt)⟩

lemma remove_pieces {p q E : ℕ} (hp : p.Prime) (hq : q.Prime) (lo : 2355 ≤ p)
    (lt : p < q)
    (hex : (∑ d ∈ (179972465260965 * p * q).properDivisors, d) = 179972465260965 * p * q + E)
    (ha : ∃ a b c : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) + q * (∑ i ∈ c, i) = E ∧
      (∀ i ∈ a, i ∣ 179972465260965) ∧ (∀ i ∈ b, i ∣ 179972465260965) ∧ (∀ i ∈ c, i ∣ 179972465260965)) :
    Nat.Pseudoperfect (179972465260965 * p * q) := by
  have pp := hp.pos
  have pq := hq.pos
  obtain ⟨a, b, c, hsum, da, db, dc⟩ := ha
  let u := b.image (fun i => p * i)
  let v := c.image (fun i => q * i)
  have np := hp.coprime_iff_not_dvd.mp (base_coprime hp (by omega))
  have nq := hq.coprime_iff_not_dvd.mp (base_coprime hq (by omega))
  have du : Disjoint a u := by
    refine Finset.disjoint_left.mpr ?_
    intro i hi hu
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hu
    exact np (dvd_trans (dvd_mul_right p j) (da _ hi))
  have dv : Disjoint (a ∪ u) v := by
    refine Finset.disjoint_left.mpr ?_
    intro i hi hv
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hv
    have hqi : q ∣ i := ⟨j, hj.symm⟩
    rcases Finset.mem_union.mp hi with ha | hu
    · exact nq (dvd_trans hqi (da i ha))
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hu
    rcases hq.dvd_mul.mp hqi with bad | good
    · exact (Nat.not_dvd_of_pos_of_lt pp lt) bad
    exact nq (dvd_trans good (db k hk))
  have sub : (a ∪ u) ∪ v ⊆ (179972465260965 * p * q).properDivisors := by
    intro i hi
    rcases Finset.mem_union.mp hi with hau | hv
    · rcases Finset.mem_union.mp hau with ha | hu
      · have hlt : 179972465260965 < 179972465260965 * p * q :=
          lt_trans (lt_mul_of_one_lt_right (by decide) hp.one_lt)
            (lt_mul_of_one_lt_right (by positivity) hq.one_lt)
        have h := da i ha
        exact Nat.mem_properDivisors.mpr
          ⟨dvd_trans (dvd_trans h (dvd_mul_right _ _)) (dvd_mul_right _ _),
            lt_of_le_of_lt (Nat.le_of_dvd (by decide) h) hlt⟩
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hu
      exact scaled_proper hp hq (db j hj)
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
    rw [mul_right_comm 179972465260965 p q]
    exact scaled_proper hq hp (dc j hj)
  have tot : (∑ i ∈ (a ∪ u) ∪ v, i) = E := by
    rw [Finset.sum_union dv, Finset.sum_union du]
    unfold u v
    rw [scaled hp b, scaled hq c, hsum]
  refine ⟨by positivity, (179972465260965 * p * q).properDivisors \ ((a ∪ u) ∪ v),
    Finset.sdiff_subset, ?_⟩
  have aux := Finset.sum_sdiff sub (f := fun i : ℕ => i)
  rw [tot, hex] at aux
  exact Nat.add_right_cancel aux

set_option maxHeartbeats 2000000 in
lemma two_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (lo : 2355 ≤ p) (lt : p < q)
    (bound : 179972465260965 * p * q < 10 ^ 21) : ¬ Nat.Weird (179972465260965 * p * q) := by
  intro hw
  have ppos := hp.pos
  have qpos := hq.pos
  have hbp := (base_coprime hp (by omega)).symm
  have hq' : (179972465260965 * p).Coprime q :=
    ((base_coprime hq (by omega)).mul_right
      ((Nat.coprime_primes hq hp).mpr (Ne.symm lt.ne))).symm
  have sig : (∑ d ∈ (179972465260965 * p * q).divisors, d) = 359792123443200 * (p+1) * (q+1) := by
    rw [hq'.sum_divisors_mul, hbp.sum_divisors_mul, sigma_base, sigma_prime hp, sigma_prime hq]
  have pos : 179972465260965 * p * q ≠ 0 := by positivity
  rw [← Nat.insert_self_properDivisors pos, Finset.sum_insert Nat.self_notMem_properDivisors] at sig
  have hab : 179972465260965 * p * q < ∑ d ∈ (179972465260965 * p * q).properDivisors, d := hw.1
  obtain ⟨E, hE⟩ := Nat.exists_eq_add_of_le hab.le
  have hpos : 0 < E := by omega
  have he : E + 152807078730 * (p * q) = 359792123443200 * (p + q + 1) := by
    rw [hE] at sig
    linarith only [sig]
  have hprod : 2355 * p + 2355 * q ≤ p * q + 2355 * 2355 := by
    nlinarith only [lo, show 2355 ≤ q from lo.trans lt.le]
  have hi : q ≤ 2359 := by
    have l := Nat.mul_le_mul_right q (Nat.mul_le_mul_left 179972465260965 lo)
    rw [mul_assoc] at l bound
    omega
  have gap : p+2 ≤ q := by
    obtain ⟨a, ha⟩ := hp.odd_of_ne_two (by omega)
    obtain ⟨b, hb⟩ := hq.odd_of_ne_two (by omega)
    omega
  have big : E ≤ 179972465260965 * p + 179751441248229 * q := by
    linarith only [lo, gap, hprod, he]
  have ne : E ≠ 30 := by
    intro eq
    exact not_thirty lo lt.le hi (by rw [eq] at he; exact he)
  have small : 31 ≤ E := by
    have div {e u v : ℕ} (pos : 0 < e) (bad : e ≠ 30) (eq : e + 30*u = 30*v) : 31 ≤ e := by
      omega
    exact div (u := 5093569291*(p*q)) (v := 11993070781440*(p+q+1)) hpos ne (by linarith only [he])
  apply hw.2
  exact remove_pieces hp hq lo lt hE (three_blocks lo lt hi small big)

lemma cutoff {p : ℕ} (hp : p.Prime) (hl : 195 ≤ p)
    (hd : Nat.Deficient (179972465260965 * p)) : 2355 ≤ p := by
  have small := small_sum hd
  rw [(base_coprime hp hl).symm.sum_divisors_mul, sigma_base, sigma_prime hp] at small
  omega

end V5983

namespace V961

lemma base_coprime {p : ℕ} (hp : p.Prime) (hl : 195 ≤ p) :
    p.Coprime 28907494420155 := by
  rw [show 28907494420155 = 3 * 5 * 13 * 19 * 23 * 31^3 * 59 * 193 by decide]
  have h : ∀ k : ℕ, 0 < k → k ≤ 193 → p.Coprime k := by
    intro k hk le
    exact hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hk (by omega))
  have c0 : p.Coprime (3) := by
    exact h 3 (by decide) (by decide)
  have c1 : p.Coprime (5) := by
    exact h 5 (by decide) (by decide)
  have c2 : p.Coprime (13) := by
    exact h 13 (by decide) (by decide)
  have c3 : p.Coprime (19) := by
    exact h 19 (by decide) (by decide)
  have c4 : p.Coprime (23) := by
    exact h 23 (by decide) (by decide)
  have c5 : p.Coprime (31^3) := by
    apply Nat.Coprime.pow_right
    exact h 31 (by decide) (by decide)
  have c6 : p.Coprime (59) := by
    exact h 59 (by decide) (by decide)
  have c7 : p.Coprime (193) := by
    exact h 193 (by decide) (by decide)
  exact (((((((c0.mul_right c1).mul_right c2).mul_right c3).mul_right c4).mul_right c5).mul_right c6).mul_right c7)

set_option maxHeartbeats 1500000 in
lemma sigma_base : (∑ d ∈ Nat.divisors 28907494420155, d) = 57790778572800 := by
  have h31 : (∑ d ∈ ((31 : ℕ)^3).divisors, d) = ∑ i ∈ Finset.range (3+1), (31 : ℕ)^i :=
    Nat.sum_divisors_prime_pow (by norm_num)
  rw [show 28907494420155 = 3 * 5 * 13 * 19 * 23 * 31^3 * 59 * 193 by decide,
    (show Nat.Coprime (3 * 5 * 13 * 19 * 23 * 31^3 * 59) (193) by decide).sum_divisors_mul,
    (show Nat.Coprime (3 * 5 * 13 * 19 * 23 * 31^3) (59) by decide).sum_divisors_mul,
    (show Nat.Coprime (3 * 5 * 13 * 19 * 23) (31^3) by decide).sum_divisors_mul,
    (show Nat.Coprime (3 * 5 * 13 * 19) (23) by decide).sum_divisors_mul,
    (show Nat.Coprime (3 * 5 * 13) (19) by decide).sum_divisors_mul,
    (show Nat.Coprime (3 * 5) (13) by decide).sum_divisors_mul,
    (show Nat.Coprime (3) (5) by decide).sum_divisors_mul,
    sigma_prime (show Nat.Prime 3 by norm_num),
    sigma_prime (show Nat.Prime 5 by norm_num),
    sigma_prime (show Nat.Prime 13 by norm_num),
    sigma_prime (show Nat.Prime 19 by norm_num),
    sigma_prime (show Nat.Prime 23 by norm_num),
    h31,
    sigma_prime (show Nat.Prime 59 by norm_num),
    sigma_prime (show Nat.Prime 193 by norm_num)]
  norm_num [Finset.sum_range_succ]

def covers (m k : ℕ) : Prop :=
  ∀ r : ℕ, 31 ≤ r → r ≤ k →
    ∃ s : Finset ℕ, (∑ x ∈ s, x) = r ∧ ∀ x ∈ s, x ∣ 28907494420155 ∧ x ≤ m

set_option maxHeartbeats 2000000 in
lemma seed : covers 31 69 := by
  intro r lo hi
  interval_cases r
  · exact ⟨{3, 13, 15}, by decide, by decide⟩
  · exact ⟨{1, 3, 13, 15}, by decide, by decide⟩
  · exact ⟨{5, 13, 15}, by decide, by decide⟩
  · exact ⟨{1, 5, 13, 15}, by decide, by decide⟩
  · exact ⟨{3, 13, 19}, by decide, by decide⟩
  · exact ⟨{3, 5, 13, 15}, by decide, by decide⟩
  · exact ⟨{1, 3, 5, 13, 15}, by decide, by decide⟩
  · exact ⟨{1, 5, 13, 19}, by decide, by decide⟩
  · exact ⟨{5, 15, 19}, by decide, by decide⟩
  · exact ⟨{3, 5, 13, 19}, by decide, by decide⟩
  · exact ⟨{1, 3, 5, 13, 19}, by decide, by decide⟩
  · exact ⟨{3, 5, 15, 19}, by decide, by decide⟩
  · exact ⟨{1, 3, 5, 15, 19}, by decide, by decide⟩
  · exact ⟨{3, 5, 13, 23}, by decide, by decide⟩
  · exact ⟨{1, 3, 5, 13, 23}, by decide, by decide⟩
  · exact ⟨{3, 5, 15, 23}, by decide, by decide⟩
  · exact ⟨{13, 15, 19}, by decide, by decide⟩
  · exact ⟨{1, 13, 15, 19}, by decide, by decide⟩
  · exact ⟨{5, 13, 31}, by decide, by decide⟩
  · exact ⟨{3, 13, 15, 19}, by decide, by decide⟩
  · exact ⟨{1, 3, 13, 15, 19}, by decide, by decide⟩
  · exact ⟨{5, 13, 15, 19}, by decide, by decide⟩
  · exact ⟨{1, 5, 13, 15, 19}, by decide, by decide⟩
  · exact ⟨{3, 13, 15, 23}, by decide, by decide⟩
  · exact ⟨{3, 5, 13, 15, 19}, by decide, by decide⟩
  · exact ⟨{1, 3, 5, 13, 15, 19}, by decide, by decide⟩
  · exact ⟨{1, 5, 13, 15, 23}, by decide, by decide⟩
  · exact ⟨{3, 13, 19, 23}, by decide, by decide⟩
  · exact ⟨{3, 5, 13, 15, 23}, by decide, by decide⟩
  · exact ⟨{1, 3, 5, 13, 15, 23}, by decide, by decide⟩
  · exact ⟨{1, 5, 13, 19, 23}, by decide, by decide⟩
  · exact ⟨{5, 15, 19, 23}, by decide, by decide⟩
  · exact ⟨{3, 5, 13, 19, 23}, by decide, by decide⟩
  · exact ⟨{1, 3, 5, 13, 19, 23}, by decide, by decide⟩
  · exact ⟨{3, 5, 15, 19, 23}, by decide, by decide⟩
  · exact ⟨{1, 3, 5, 15, 19, 23}, by decide, by decide⟩
  · exact ⟨{3, 5, 13, 15, 31}, by decide, by decide⟩
  · exact ⟨{1, 3, 5, 13, 15, 31}, by decide, by decide⟩
  · exact ⟨{1, 5, 13, 19, 31}, by decide, by decide⟩

lemma grow {m k d : ℕ} (prev : covers m k) (large : m < d)
    (div : d ∣ 28907494420155) (gap : d + 30 ≤ k) : covers d (k + d) := by
  intro r lo hi
  by_cases h : r ≤ k
  · obtain ⟨s, total, ok⟩ := prev r lo h
    exact ⟨s, total, fun x hx => ⟨(ok x hx).1, (ok x hx).2.trans large.le⟩⟩
  obtain ⟨s, total, ok⟩ := prev (r - d) (by omega) (by omega)
  have fresh : d ∉ s := fun hd => (not_le_of_gt large) (ok d hd).2
  refine ⟨insert d s, ?_, ?_⟩
  · rw [Finset.sum_insert fresh, total]
    omega
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl | hxs
  · exact ⟨div, le_rfl⟩
  exact ⟨(ok x hxs).1, (ok x hxs).2.trans large.le⟩

def chain (last total : ℕ) (target endVal : ℕ) : List ℕ → Bool
  | [] => decide (last = target ∧ total = endVal)
  | d :: ds => decide (last < d ∧ d ∣ 28907494420155 ∧ d+30 ≤ total) &&
      chain d (total+d) target endVal ds

lemma follow {m k u v : ℕ} (ds : List ℕ) (h : covers m k)
    (ok : chain m k u v ds = true) : covers u v := by
  induction ds generalizing m k with
  | nil =>
    simp only [chain, decide_eq_true_eq] at ok
    rw [← ok.1, ← ok.2]
    exact h
  | cons d ds ih =>
    simp only [chain, Bool.and_eq_true, decide_eq_true_eq] at ok
    exact ih (grow h ok.1.1 ok.1.2.1 ok.1.2.2) ok.2

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
lemma block : covers 9635831473385 28860726522623 :=
  follow [
    39, 69, 115, 247, 465, 965, 1829, 3705, 6785,
    13547, 27435, 55005, 104253, 210335, 421705, 799273, 1640613, 3245295,
    6520385, 13018667, 24880595, 50859003, 100604145, 202131935, 396726747, 771298445, 966321057,
    970343205, 1017690351, 1039576165, 1053672113, 1121184285, 1215775515, 1258434305, 1302432729, 1307853885,
    1420166761, 1576629093, 1583191545, 1610535095, 1638653955, 1696150585, 1719149237, 1983633735, 2005375957,
    2133866865, 2170721215, 2304304059, 2313895335, 2512602731, 2538640065, 2627715155, 2702898029, 3118728495,
    3161016339, 3271929193, 3775302915, 3840506765, 4260500283, 4409991521, 4782050359, 4831605285, 5088451755,
    5157447711, 5268360565, 6016127871, 6445372223, 6512163645, 7100833805, 7537808193, 7802292691, 7883145465,
    8108694087, 8595746185, 9815787579, 9985317589, 10026879785, 11521520295, 12563013655, 13229974563, 13514490145,
    14346151077, 15805081695, 16359645965, 19336116669, 21302501415, 22049957605, 23406878073, 23910251795, 25787238555,
    29955952767, 30080639355, 32226861115, 32663835503, 37689040965, 39011463455, 40543470435, 49078937895, 49926587945,
    62166654667, 66149872815, 71730755385, 83789838899, 96680583345, 97991506509, 101429804983, 117034390365, 148243561129,
    149779763835, 163319177515, 186499964001, 251369516697, 304289414949, 310833273335, 418949194495, 444730683387, 489957532545,
    507149024915, 741217805645, 932499820005, 1256847583485, 1521447074745, 1927166294677, 2223653416935, 5781498884031, 9635831473385] seed (by decide)

lemma pieces {p E : ℕ} (lo : 2388 ≤ p) (hi : p ≤ 14486)
    (small : 31 ≤ E) (big : E ≤ 28860726522623 * p) :
    ∃ a b : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) = E ∧
      (∀ i ∈ a, i ∣ 28907494420155) ∧ (∀ i ∈ b, i ∣ 28907494420155) := by
  by_cases h : E ≤ 28860726522623
  · obtain ⟨a, ha, da⟩ := block E small h
    exact ⟨a, ∅, by simp [ha], fun i h => (da i h).1, by simp⟩
  let k := (E - 31) / p
  let r := (E - 31) % p
  have hr : r < p := Nat.mod_lt _ (by omega)
  have eqn : r + p * k = E - 31 := Nat.mod_add_div _ _
  have lk : 31 ≤ k := by
    by_contra hn
    have := Nat.mul_le_mul_left p (show k ≤ 30 by omega)
    omega
  have uk : k ≤ 28860726522623 := by
    by_contra hn
    have := Nat.mul_le_mul_left p (show 28860726522624 ≤ k by omega)
    omega
  obtain ⟨a, ha, da⟩ := block (r + 31) (by omega) (by omega)
  obtain ⟨b, hb, db⟩ := block k lk uk
  refine ⟨a, b, ?_, fun i h => (da i h).1, fun i h => (db i h).1⟩
  rw [ha, hb]
  omega


lemma three_blocks {p q E : ℕ} (lo : 2388 ≤ p) (lt : p < q) (hi : q ≤ 14486)
    (small : 31 ≤ E) (big : E ≤ 28907494420155 * p + 28860726522623 * q) :
    ∃ a b c : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) + q * (∑ i ∈ c, i) = E ∧
      (∀ i ∈ a, i ∣ 28907494420155) ∧ (∀ i ∈ b, i ∣ 28907494420155) ∧ (∀ i ∈ c, i ∣ 28907494420155) := by
  by_cases low : E ≤ 28860726522623 * p
  · obtain ⟨a, b, hab, ha, hb⟩ := pieces lo (lt.le.trans hi) small low
    exact ⟨a, b, ∅, by simp [hab], ha, hb, by simp⟩
  by_cases high : 28907494420155 * p + 31 ≤ E
  · obtain ⟨a, c, hac, da, dc⟩ := pieces (lo.trans lt.le) hi
      (show 31 ≤ E - 28907494420155 * p by omega) (by omega)
    refine ⟨a, {28907494420155}, c, ?_, da, by simp, dc⟩
    rw [Finset.sum_singleton]
    omega
  obtain ⟨b, hb, db⟩ := block 14453747210077 (by decide) (by decide)
  obtain ⟨a, c, hac, da, dc⟩ := pieces (lo.trans lt.le) hi
    (show 31 ≤ E - 14453747210077 * p by omega) (by omega)
  refine ⟨a, b, c, ?_, da, fun i h => (db i h).1, dc⟩
  rw [hb]
  omega

lemma scaled {p : ℕ} (hp : p.Prime) (s : Finset ℕ) :
    (∑ x ∈ s.image (fun i => p * i), x) = p * ∑ i ∈ s, i := by
  rw [Finset.sum_image, Finset.mul_sum]
  intro i _ j _ eq
  exact Nat.eq_of_mul_eq_mul_left hp.pos eq

lemma scaled_proper {p q : ℕ} (hp : p.Prime) (hq : q.Prime) {i : ℕ}
    (hi : i ∣ 28907494420155) : p * i ∈ (28907494420155 * p * q).properDivisors := by
  have pp := hp.pos
  have dvd : p * i ∣ 28907494420155 * p := by
    obtain ⟨k, hk⟩ := hi
    exact ⟨k, by rw [hk]; ring⟩
  exact Nat.mem_properDivisors.mpr
    ⟨dvd_trans dvd (dvd_mul_right _ _),
      lt_of_le_of_lt (Nat.le_of_dvd (by positivity) dvd)
        (lt_mul_of_one_lt_right (by positivity) hq.one_lt)⟩

lemma remove_pieces {p q E : ℕ} (hp : p.Prime) (hq : q.Prime) (lo : 2388 ≤ p)
    (lt : p < q)
    (hex : (∑ d ∈ (28907494420155 * p * q).properDivisors, d) = 28907494420155 * p * q + E)
    (ha : ∃ a b c : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) + q * (∑ i ∈ c, i) = E ∧
      (∀ i ∈ a, i ∣ 28907494420155) ∧ (∀ i ∈ b, i ∣ 28907494420155) ∧ (∀ i ∈ c, i ∣ 28907494420155)) :
    Nat.Pseudoperfect (28907494420155 * p * q) := by
  have pp := hp.pos
  have pq := hq.pos
  obtain ⟨a, b, c, hsum, da, db, dc⟩ := ha
  let u := b.image (fun i => p * i)
  let v := c.image (fun i => q * i)
  have np := hp.coprime_iff_not_dvd.mp (base_coprime hp (by omega))
  have nq := hq.coprime_iff_not_dvd.mp (base_coprime hq (by omega))
  have du : Disjoint a u := by
    refine Finset.disjoint_left.mpr ?_
    intro i hi hu
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hu
    exact np (dvd_trans (dvd_mul_right p j) (da _ hi))
  have dv : Disjoint (a ∪ u) v := by
    refine Finset.disjoint_left.mpr ?_
    intro i hi hv
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hv
    have hqi : q ∣ i := ⟨j, hj.symm⟩
    rcases Finset.mem_union.mp hi with ha | hu
    · exact nq (dvd_trans hqi (da i ha))
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hu
    rcases hq.dvd_mul.mp hqi with bad | good
    · exact (Nat.not_dvd_of_pos_of_lt pp lt) bad
    exact nq (dvd_trans good (db k hk))
  have sub : (a ∪ u) ∪ v ⊆ (28907494420155 * p * q).properDivisors := by
    intro i hi
    rcases Finset.mem_union.mp hi with hau | hv
    · rcases Finset.mem_union.mp hau with ha | hu
      · have hlt : 28907494420155 < 28907494420155 * p * q :=
          lt_trans (lt_mul_of_one_lt_right (by decide) hp.one_lt)
            (lt_mul_of_one_lt_right (by positivity) hq.one_lt)
        have h := da i ha
        exact Nat.mem_properDivisors.mpr
          ⟨dvd_trans (dvd_trans h (dvd_mul_right _ _)) (dvd_mul_right _ _),
            lt_of_le_of_lt (Nat.le_of_dvd (by decide) h) hlt⟩
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hu
      exact scaled_proper hp hq (db j hj)
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
    rw [mul_right_comm 28907494420155 p q]
    exact scaled_proper hq hp (dc j hj)
  have tot : (∑ i ∈ (a ∪ u) ∪ v, i) = E := by
    rw [Finset.sum_union dv, Finset.sum_union du]
    unfold u v
    rw [scaled hp b, scaled hq c, hsum]
  refine ⟨by positivity, (28907494420155 * p * q).properDivisors \ ((a ∪ u) ∪ v),
    Finset.sdiff_subset, ?_⟩
  have aux := Finset.sum_sdiff sub (f := fun i : ℕ => i)
  rw [tot, hex] at aux
  exact Nat.add_right_cancel aux

set_option maxHeartbeats 2000000 in
lemma two_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (lo : 2388 ≤ p) (lt : p < q)
    (bound : 28907494420155 * p * q < 10 ^ 21) : ¬ Nat.Weird (28907494420155 * p * q) := by
  intro hw
  have ppos := hp.pos
  have qpos := hq.pos
  have hbp := (base_coprime hp (by omega)).symm
  have hq' : (28907494420155 * p).Coprime q :=
    ((base_coprime hq (by omega)).mul_right
      ((Nat.coprime_primes hq hp).mpr (Ne.symm lt.ne))).symm
  have sig : (∑ d ∈ (28907494420155 * p * q).divisors, d) = 57790778572800 * (p+1) * (q+1) := by
    rw [hq'.sum_divisors_mul, hbp.sum_divisors_mul, sigma_base, sigma_prime hp, sigma_prime hq]
  have pos : 28907494420155 * p * q ≠ 0 := by positivity
  rw [← Nat.insert_self_properDivisors pos, Finset.sum_insert Nat.self_notMem_properDivisors] at sig
  have hab : 28907494420155 * p * q < ∑ d ∈ (28907494420155 * p * q).properDivisors, d := hw.1
  obtain ⟨E, hE⟩ := Nat.exists_eq_add_of_le hab.le
  have hpos : 0 < E := by omega
  have he : E + 24210267510 * (p * q) = 57790778572800 * (p + q + 1) := by
    rw [hE] at sig
    linarith only [sig]
  have hprod : 2388 * p + 2388 * q ≤ p * q + 2388 * 2388 := by
    nlinarith only [lo, show 2388 ≤ q from lo.trans lt.le]
  have hi : q ≤ 14486 := by
    have l := Nat.mul_le_mul_right q (Nat.mul_le_mul_left 28907494420155 lo)
    rw [mul_assoc] at l bound
    omega
  have gap : p+2 ≤ q := by
    obtain ⟨a, ha⟩ := hp.odd_of_ne_two (by omega)
    obtain ⟨b, hb⟩ := hq.odd_of_ne_two (by omega)
    omega
  have big : E ≤ 28907494420155 * p + 28860726522623 * q := by
    linarith only [lo, gap, hprod, he]
  have small : 31 ≤ E := by
    have div {e u v : ℕ} (pos : 0 < e) (eq : e + 390*u = 390*v) : 31 ≤ e := by omega
    exact div (u := 62077609*(p*q)) (v := 148181483520*(p+q+1)) hpos (by linarith only [he])
  apply hw.2
  exact remove_pieces hp hq lo lt hE (three_blocks lo lt hi small big)

lemma cutoff {p : ℕ} (hp : p.Prime) (hl : 195 ≤ p)
    (hd : Nat.Deficient (28907494420155 * p)) : 2388 ≤ p := by
  have small := small_sum hd
  rw [(base_coprime hp hl).symm.sum_divisors_mul, sigma_base, sigma_prime hp] at small
  omega

end V961

-- A repeated tail factor r satisfies 685 ≤ r ≤ 6966.
-- For excess 30 the coefficient of the other prime would divide
-- the constant term. These are exact natural number remainders.
def num (r : ℕ) := 60073574400 * (1+r+r^2)
def test (r : ℕ) := decide (¬ 2*30080639355*r^2 - num r ∣ num r - 30)

def testRange (a : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => testRange a n && test (a+n)

lemma checked {a r n : ℕ} (ok : testRange a n = true) (lo : a ≤ r)
    (hi : r < a+n) : test r = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [testRange, Bool.and_eq_true] at ok
    by_cases h : r = a+n
    · rw [h]
      exact ok.2
    exact ih ok.1 (by omega)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6500000 in
lemma remainder {r : ℕ} (lo : 685 ≤ r) (hi : r ≤ 6966) : test r = true := by
  by_cases h0 : r < 935
  · exact checked (a := 685) (n := 250) (by decide) (by omega) (by omega)
  by_cases h1 : r < 1185
  · exact checked (a := 935) (n := 250) (by decide) (by omega) (by omega)
  by_cases h2 : r < 1435
  · exact checked (a := 1185) (n := 250) (by decide) (by omega) (by omega)
  by_cases h3 : r < 1685
  · exact checked (a := 1435) (n := 250) (by decide) (by omega) (by omega)
  by_cases h4 : r < 1935
  · exact checked (a := 1685) (n := 250) (by decide) (by omega) (by omega)
  by_cases h5 : r < 2185
  · exact checked (a := 1935) (n := 250) (by decide) (by omega) (by omega)
  by_cases h6 : r < 2435
  · exact checked (a := 2185) (n := 250) (by decide) (by omega) (by omega)
  by_cases h7 : r < 2685
  · exact checked (a := 2435) (n := 250) (by decide) (by omega) (by omega)
  by_cases h8 : r < 2935
  · exact checked (a := 2685) (n := 250) (by decide) (by omega) (by omega)
  by_cases h9 : r < 3185
  · exact checked (a := 2935) (n := 250) (by decide) (by omega) (by omega)
  by_cases h10 : r < 3435
  · exact checked (a := 3185) (n := 250) (by decide) (by omega) (by omega)
  by_cases h11 : r < 3685
  · exact checked (a := 3435) (n := 250) (by decide) (by omega) (by omega)
  by_cases h12 : r < 3935
  · exact checked (a := 3685) (n := 250) (by decide) (by omega) (by omega)
  by_cases h13 : r < 4185
  · exact checked (a := 3935) (n := 250) (by decide) (by omega) (by omega)
  by_cases h14 : r < 4435
  · exact checked (a := 4185) (n := 250) (by decide) (by omega) (by omega)
  by_cases h15 : r < 4685
  · exact checked (a := 4435) (n := 250) (by decide) (by omega) (by omega)
  by_cases h16 : r < 4935
  · exact checked (a := 4685) (n := 250) (by decide) (by omega) (by omega)
  by_cases h17 : r < 5185
  · exact checked (a := 4935) (n := 250) (by decide) (by omega) (by omega)
  by_cases h18 : r < 5435
  · exact checked (a := 5185) (n := 250) (by decide) (by omega) (by omega)
  by_cases h19 : r < 5685
  · exact checked (a := 5435) (n := 250) (by decide) (by omega) (by omega)
  by_cases h20 : r < 5935
  · exact checked (a := 5685) (n := 250) (by decide) (by omega) (by omega)
  by_cases h21 : r < 6185
  · exact checked (a := 5935) (n := 250) (by decide) (by omega) (by omega)
  by_cases h22 : r < 6435
  · exact checked (a := 6185) (n := 250) (by decide) (by omega) (by omega)
  by_cases h23 : r < 6685
  · exact checked (a := 6435) (n := 250) (by decide) (by omega) (by omega)
  by_cases h24 : r < 6935
  · exact checked (a := 6685) (n := 250) (by decide) (by omega) (by omega)
  exact checked (a := 6935) (n := 32) (by decide) (by omega) (by omega)

lemma remove_square {r s E : ℕ} (hr : r.Prime) (hs : s.Prime) (lo : 685 ≤ r)
    (hex : (∑ d ∈ (30080639355 * r^2 * s).properDivisors, d) = 30080639355 * r^2 * s + E)
    (ha : ∃ a b : Finset ℕ, (∑ i ∈ a, i) + r^2 * (∑ i ∈ b, i) = E ∧
      (∀ i ∈ a, i ∣ 30080639355) ∧ (∀ i ∈ b, i ∣ 30080639355)) :
    Nat.Pseudoperfect (30080639355 * r^2 * s) := by
  have pp := hr.pos
  have pq := hs.pos
  obtain ⟨a, b, hsum, da, db⟩ := ha
  let u := b.image (fun i => r^2 * i)
  have np := hr.coprime_iff_not_dvd.mp (V1.base_coprime hr (by omega))
  have du : Disjoint a u := by
    refine Finset.disjoint_left.mpr ?_
    intro i hi hu
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hu
    exact np (dvd_trans (dvd_trans (dvd_pow_self r (by decide : 2 ≠ 0))
      (dvd_mul_right _ _)) (da _ hi))
  have sub : a ∪ u ⊆ (30080639355 * r^2 * s).properDivisors := by
    intro i hi
    have dvd : i ∣ 30080639355 * r^2 := by
      rcases Finset.mem_union.mp hi with ha | hu
      · exact dvd_trans (da _ ha) (dvd_mul_right _ _)
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hu
      rw [mul_comm (r^2) j]
      exact Nat.mul_dvd_mul (db _ hj) (dvd_refl _)
    exact Nat.mem_properDivisors.mpr
      ⟨dvd_trans dvd (dvd_mul_right _ _), lt_of_le_of_lt (Nat.le_of_dvd (by positivity) dvd)
        (lt_mul_of_one_lt_right (by positivity) hs.one_lt)⟩
  have tot : (∑ i ∈ a ∪ u, i) = E := by
    rw [Finset.sum_union du]
    unfold u
    rw [Finset.sum_image, ← Finset.mul_sum]
    · exact hsum
    intro i _ j _ eq
    exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < r^2) eq
  refine ⟨by positivity, (30080639355 * r^2 * s).properDivisors \ (a ∪ u),
    Finset.sdiff_subset, ?_⟩
  have aux := Finset.sum_sdiff sub (f := fun i : ℕ => i)
  rw [tot, hex] at aux
  exact Nat.add_right_cancel aux

set_option maxHeartbeats 3000000 in
lemma square_tail {r s : ℕ} (hr : r.Prime) (hs : s.Prime) (ne : r ≠ s)
    (lo : 685 ≤ r) (ls : 685 ≤ s)
    (cap : 30080639355 * r^2 * s < 10^21)
    (hw : Nat.Weird (30080639355 * r^2 * s))
    (proper : ∀ d ∈ (30080639355 * r^2 * s).properDivisors, d.Deficient) : False := by
  have rp := hr.pos
  have sp := hs.pos
  have lower : 685^2 ≤ r^2 := Nat.pow_le_pow_left lo 2
  have upper : r^2 ≤ 48531349 := by
    have h := Nat.mul_le_mul_left (30080639355 * r^2) ls
    linarith only [h, cap]
  have limit : r ≤ 6966 := by
    by_contra! bad
    have h := Nat.pow_le_pow_left (show 6967 ≤ r by omega) 2
    linarith only [upper, h]
  have high : s ≤ 70848 := by
    have h := Nat.mul_le_mul_right s (Nat.mul_le_mul_left 30080639355 lower)
    linarith only [h, cap]
  have smaller : Nat.Deficient (30080639355 * r * s) := by
    apply proper
    apply Nat.mem_properDivisors.mpr
    rw [show 30080639355 * r^2 * s = 30080639355 * r * s * r by ring]
    exact ⟨dvd_mul_right _ _, lt_mul_of_one_lt_right (by positivity) hr.one_lt⟩
  have cr := (V1.base_coprime hr (by omega)).symm
  have cs := V1.base_coprime hs (by omega)
  have cp := (Nat.coprime_primes hs hr).mpr (Ne.symm ne)
  have small := small_sum smaller
  rw [(cs.mul_right cp).symm.sum_divisors_mul, cr.sum_divisors_mul,
    V1.sigma_base, sigma_prime hr, sigma_prime hs] at small
  have cr2 : Nat.Coprime 30080639355 (r^2) := by
    apply Nat.Coprime.pow_right
    exact cr
  have cp2 : s.Coprime (r^2) := by
    apply Nat.Coprime.pow_right
    exact cp
  have sq : (∑ i ∈ (r^2).divisors, i) = 1+r+r^2 := by
    rw [Nat.sum_divisors_prime_pow hr]
    simp [Finset.sum_range_succ]
  have sig : (∑ d ∈ (30080639355 * r^2 * s).divisors, d) = num r * (s+1) := by
    rw [(cs.mul_right cp2).symm.sum_divisors_mul, cr2.sum_divisors_mul,
      V1.sigma_base, sq, sigma_prime hs]
    rfl
  have pos : 30080639355 * r^2 * s ≠ 0 := by positivity
  rw [← Nat.insert_self_properDivisors pos, Finset.sum_insert Nat.self_notMem_properDivisors] at sig
  have hab : 30080639355 * r^2 * s < ∑ d ∈ (30080639355 * r^2 * s).properDivisors, d := hw.1
  obtain ⟨E, hE⟩ := Nat.exists_eq_add_of_le hab.le
  have hpos : 0 < E := by omega
  rw [hE] at sig
  have he : E + 2*30080639355*r^2*s = num r * (s+1) := by linarith only [sig]
  have low : E ≠ 30 := by
    intro eq
    have ok := remainder lo limit
    unfold test at ok
    rw [decide_eq_true_eq] at ok
    apply ok
    have big : 30 ≤ num r := by unfold num; linarith only [Nat.zero_le r, Nat.zero_le (r^2)]
    have hh : num r < 2*30080639355*r^2 := by
      by_contra! le
      linarith only [he, eq, big, Nat.mul_le_mul_right s le, show 30 < num r by
        unfold num; linarith only [Nat.zero_le r, Nat.zero_le (r^2)]]
    refine ⟨s, ?_⟩
    have h1 := Nat.sub_add_cancel big
    have h3 := congrArg (fun x : ℕ => x * s) (Nat.sub_add_cancel hh.le)
    dsimp at h3
    linarith only [he, eq, h1, h3]
  unfold num at he
  have hmin : 31 ≤ E := by
    have aux {e x y : ℕ} (p : 0 < e) (n : e ≠ 30) (h : e + 30*x = 30*y) : 31 ≤ e := by omega
    exact aux (x := 2005375957 * r^2*s) (y := 2002452480 * (1+r+r^2)*(s+1))
      hpos low (by linarith only [he])
  have hmax : E ≤ 29989242965 * r^2 := by
    have h := Nat.mul_lt_mul_of_pos_right small rp
    linarith only [h, he, high, lower]
  exact hw.2 (remove_square hr hs lo hE (V1.pieces (by omega) upper hmin hmax))

lemma no_extra {r m : ℕ} (hr : r.Prime) (cop : r.Coprime m)
    (factor : r * m = 30080639355)
    (ineq : 2 * (30080639355 * r) * (r + 1) ≤ 60073574400 * (1 + r + r^2)) :
    ¬ Nat.Deficient (30080639355 * r) := by
  intro hd
  have small := small_sum hd
  have full := V1.sigma_base
  have hsq : (∑ i ∈ (r^2).divisors, i) = 1 + r + r^2 := by
    rw [Nat.sum_divisors_prime_pow hr]
    simp [Finset.sum_range_succ]
  have csq : (r^2).Coprime m := by
    apply Nat.Coprime.pow_left
    exact cop
  have twice : 30080639355 * r = r^2 * m := by rw [← factor]; ring
  rw [twice, csq.sum_divisors_mul, hsq] at small
  rw [← factor, cop.sum_divisors_mul, sigma_prime hr] at full
  have bound := Nat.mul_lt_mul_of_pos_right small (show 0 < r+1 by omega)
  rw [twice, ← full] at ineq
  linarith only [ineq, bound]

end Deficient193

set_option maxHeartbeats 18000000 in
private lemma close_case :
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) [(3, 1, true), (5, 1, true), (13, 1, true), (19, 1, false), (23, 1, false), (31, 1, false), (59, 1, false), (193, 1, false)] xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) 195) ∧ ys.length = 2 →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < 10 ^ 21 → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False := by
  intro xs ys ⟨s0, htail, hlen⟩ _ n hlt hw hproper
  rcases List.forall₂_cons_left_iff.mp s0 with ⟨⟨x0, e0⟩, xs0, h0, s1, rfl⟩
  have hx0 : x0 = 3 := h0.2.1.symm
  have he0 : 1 ≤ e0 := h0.2.2.1
  subst x0
  rcases List.forall₂_cons_left_iff.mp s1 with ⟨⟨x1, e1⟩, xs1, h1, s2, rfl⟩
  have hx1 : x1 = 5 := h1.2.1.symm
  have he1 : 1 ≤ e1 := h1.2.2.1
  subst x1
  rcases List.forall₂_cons_left_iff.mp s2 with ⟨⟨x2, e2⟩, xs2, h2, s3, rfl⟩
  have hx2 : x2 = 13 := h2.2.1.symm
  have he2 : 1 ≤ e2 := h2.2.2.1
  subst x2
  rcases List.forall₂_cons_left_iff.mp s3 with ⟨⟨x3, e3⟩, xs3, h3, s4, rfl⟩
  have hx3 : x3 = 19 := h3.2.1.symm
  have he3 : 1 ≤ e3 := h3.2.2.1
  subst x3
  rcases List.forall₂_cons_left_iff.mp s4 with ⟨⟨x4, e4⟩, xs4, h4, s5, rfl⟩
  have hx4 : x4 = 23 := h4.2.1.symm
  have he4 : 1 ≤ e4 := h4.2.2.1
  subst x4
  rcases List.forall₂_cons_left_iff.mp s5 with ⟨⟨x5, e5⟩, xs5, h5, s6, rfl⟩
  have hx5 : x5 = 31 := h5.2.1.symm
  have he5 : 1 ≤ e5 := h5.2.2.1
  subst x5
  rcases List.forall₂_cons_left_iff.mp s6 with ⟨⟨x6, e6⟩, xs6, h6, s7, rfl⟩
  have hx6 : x6 = 59 := h6.2.1.symm
  have he6 : 1 ≤ e6 := h6.2.2.1
  subst x6
  rcases List.forall₂_cons_left_iff.mp s7 with ⟨⟨x7, e7⟩, xs7, h7, s8, rfl⟩
  have hx7 : x7 = 193 := h7.2.1.symm
  have he7 : 1 ≤ e7 := h7.2.2.1
  subst x7
  rcases List.forall₂_nil_left_iff.mp s8 with rfl
  rcases ys with _ | ⟨⟨p,a⟩, _ | ⟨⟨q,b⟩, _ | _⟩⟩ <;> try simp at hlen
  simp only [List.foldr] at htail
  obtain ⟨lo, _, hp, _, ha, gq, _, hq, _, hb, _⟩ := htail
  have hn : n = 3^e0 * 5^e1 * 13^e2 * 19^e3 * 23^e4 * 31^e5 * 59^e6 * 193^e7 * p^a * q^b := by
    dsimp only [n]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]
    ring
  rw [hn] at hlt hw hproper
  have dp : p ∣ p^a := by simpa using (pow_dvd_pow p ha)
  have posp := hp.pos
  have dq : q ∣ q^b := by simpa using (pow_dvd_pow q hb)
  have posq := hq.pos
  have dvd : 30080639355 * p * q ∣ 3^e0 * 5^e1 * 13^e2 * 19^e3 * 23^e4 * 31^e5 * 59^e6 * 193^e7 * p^a * q^b := by
    rw [show 30080639355 = 3 * 5 * 13 * 19 * 23 * 31 * 59 * 193 by decide]
    exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (pow_dvd_pow 3 he0) (pow_dvd_pow 5 he1)) (pow_dvd_pow 13 he2)) (pow_dvd_pow 19 he3)) (pow_dvd_pow 23 he4)) (pow_dvd_pow 31 he5)) (pow_dvd_pow 59 he6)) (pow_dvd_pow 193 he7)) dp) dq)
  have le := Nat.le_of_dvd (by positivity) dvd
  have hd : Nat.Deficient (30080639355 * p) := by
    apply hproper
    apply Nat.mem_properDivisors.mpr
    refine ⟨dvd_trans (dvd_mul_right _ _) dvd, lt_of_lt_of_le ?_ le⟩
    simpa using Nat.mul_lt_mul_of_pos_left (show 1 < q by omega)
      (show 0 < 30080639355 * p by positivity)
  have strong := Deficient193.V1.cutoff hp lo hd
  have one3 : e3 = 1 := by
    by_contra bad
    have hv : 30080639355 * 19 ∣ 3^e0 * 5^e1 * 13^e2 * 19^e3 * 23^e4 * 31^e5 * 59^e6 * 193^e7 * p^a * q^b := by
      rw [show 30080639355 * 19 = 3 * 5 * 13 * 19^2 * 23 * 31 * 59 * 193 by decide]
      exact dvd_trans (dvd_trans (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (pow_dvd_pow 3 he0) (pow_dvd_pow 5 he1)) (pow_dvd_pow 13 he2)) (pow_dvd_pow 19 (show 2 ≤ e3 by omega))) (pow_dvd_pow 23 he4)) (pow_dvd_pow 31 he5)) (pow_dvd_pow 59 he6)) (pow_dvd_pow 193 he7)) (dvd_mul_right _ _)) (dvd_mul_right _ _)
    have small : 30080639355 * 19 < 30080639355 * p * q := by
      have lb := Nat.mul_le_mul (Nat.mul_le_mul_left 30080639355 strong) (show 685 ≤ q by omega)
      omega
    exact Deficient193.no_extra (r := 19) (m := 1583191545) (by norm_num) (by decide)
      (by decide) (by decide) (hproper _ (Nat.mem_properDivisors.mpr ⟨hv, lt_of_lt_of_le small le⟩))
  have one4 : e4 = 1 := by
    by_contra bad
    have hv : 30080639355 * 23 ∣ 3^e0 * 5^e1 * 13^e2 * 19^e3 * 23^e4 * 31^e5 * 59^e6 * 193^e7 * p^a * q^b := by
      rw [show 30080639355 * 23 = 3 * 5 * 13 * 19 * 23^2 * 31 * 59 * 193 by decide]
      exact dvd_trans (dvd_trans (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (pow_dvd_pow 3 he0) (pow_dvd_pow 5 he1)) (pow_dvd_pow 13 he2)) (pow_dvd_pow 19 he3)) (pow_dvd_pow 23 (show 2 ≤ e4 by omega))) (pow_dvd_pow 31 he5)) (pow_dvd_pow 59 he6)) (pow_dvd_pow 193 he7)) (dvd_mul_right _ _)) (dvd_mul_right _ _)
    have small : 30080639355 * 23 < 30080639355 * p * q := by
      have lb := Nat.mul_le_mul (Nat.mul_le_mul_left 30080639355 strong) (show 685 ≤ q by omega)
      omega
    exact Deficient193.no_extra (r := 23) (m := 1307853885) (by norm_num) (by decide)
      (by decide) (by decide) (hproper _ (Nat.mem_properDivisors.mpr ⟨hv, lt_of_lt_of_le small le⟩))
  have cut5 : 2 ≤ e5 → 2216 ≤ p := by
    intro h
    have hv : 932499820005 * p * q ∣ 3^e0 * 5^e1 * 13^e2 * 19^e3 * 23^e4 * 31^e5 * 59^e6 * 193^e7 * p^a * q^b := by
      rw [show 932499820005 = 3 * 5 * 13 * 19 * 23 * 31^2 * 59 * 193 by decide]
      exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (pow_dvd_pow 3 he0) (pow_dvd_pow 5 he1)) (pow_dvd_pow 13 he2)) (pow_dvd_pow 19 he3)) (pow_dvd_pow 23 he4)) (pow_dvd_pow 31 (show 2 ≤ e5 by omega))) (pow_dvd_pow 59 he6)) (pow_dvd_pow 193 he7)) dp) dq)
    have hv' := Nat.le_of_dvd (by positivity) hv
    apply Deficient193.V31.cutoff hp lo
    apply hproper
    apply Nat.mem_properDivisors.mpr
    refine ⟨dvd_trans (dvd_mul_right _ _) hv, lt_of_lt_of_le ?_ hv'⟩
    simpa using Nat.mul_lt_mul_of_pos_left (show 1 < q by omega)
      (show 0 < 932499820005 * p by positivity)
  have cut6 : 2 ≤ e6 → 850 ≤ p := by
    intro h
    have hv : 1774757721945 * p * q ∣ 3^e0 * 5^e1 * 13^e2 * 19^e3 * 23^e4 * 31^e5 * 59^e6 * 193^e7 * p^a * q^b := by
      rw [show 1774757721945 = 3 * 5 * 13 * 19 * 23 * 31 * 59^2 * 193 by decide]
      exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (pow_dvd_pow 3 he0) (pow_dvd_pow 5 he1)) (pow_dvd_pow 13 he2)) (pow_dvd_pow 19 he3)) (pow_dvd_pow 23 he4)) (pow_dvd_pow 31 he5)) (pow_dvd_pow 59 (show 2 ≤ e6 by omega))) (pow_dvd_pow 193 he7)) dp) dq)
    have hv' := Nat.le_of_dvd (by positivity) hv
    apply Deficient193.V59.cutoff hp lo
    apply hproper
    apply Nat.mem_properDivisors.mpr
    refine ⟨dvd_trans (dvd_mul_right _ _) hv, lt_of_lt_of_le ?_ hv'⟩
    simpa using Nat.mul_lt_mul_of_pos_left (show 1 < q by omega)
      (show 0 < 1774757721945 * p by positivity)
  have one0 : e0 = 1 := (h0.2.2.2 rfl).symm
  have one1 : e1 = 1 := (h1.2.2.2 rfl).symm
  have one2 : e2 = 1 := (h2.2.2.2 rfl).symm
  rw [one0, one1, one2, one3, one4, pow_one, pow_one, pow_one, pow_one,
    pow_one] at hlt hw hproper
  have pq : p < q := by omega
  have bad11131 : ¬ (1 ≤ e5 ∧ 1 ≤ e6 ∧ 1 ≤ e7 ∧ 3 ≤ a ∧ 1 ≤ b) := by
    rintro ⟨u, v, w, y, z⟩
    have low : 685 ≤ p := strong
    have dp' := (Nat.pow_le_pow_left low 3).trans (Nat.pow_le_pow_right posp y)
    have dq' := (Nat.pow_le_pow_left (low.trans pq.le) 1).trans (Nat.pow_le_pow_right posq z)
    have lower := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left (3 * 5 * 13 * 19 * 23) (Nat.pow_le_pow_right (by decide : 0 < 31) u))
      (Nat.pow_le_pow_right (by decide : 0 < 59) v))
      (Nat.pow_le_pow_right (by decide : 0 < 193) w)) dp') dq'
    exact (not_lt_of_ge (show 10^21 ≤ _ from le_trans (by decide) lower)) hlt
  have bad11122 : ¬ (1 ≤ e5 ∧ 1 ≤ e6 ∧ 1 ≤ e7 ∧ 2 ≤ a ∧ 2 ≤ b) := by
    rintro ⟨u, v, w, y, z⟩
    have low : 685 ≤ p := strong
    have dp' := (Nat.pow_le_pow_left low 2).trans (Nat.pow_le_pow_right posp y)
    have dq' := (Nat.pow_le_pow_left (low.trans pq.le) 2).trans (Nat.pow_le_pow_right posq z)
    have lower := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left (3 * 5 * 13 * 19 * 23) (Nat.pow_le_pow_right (by decide : 0 < 31) u))
      (Nat.pow_le_pow_right (by decide : 0 < 59) v))
      (Nat.pow_le_pow_right (by decide : 0 < 193) w)) dp') dq'
    exact (not_lt_of_ge (show 10^21 ≤ _ from le_trans (by decide) lower)) hlt
  have bad11113 : ¬ (1 ≤ e5 ∧ 1 ≤ e6 ∧ 1 ≤ e7 ∧ 1 ≤ a ∧ 3 ≤ b) := by
    rintro ⟨u, v, w, y, z⟩
    have low : 685 ≤ p := strong
    have dp' := (Nat.pow_le_pow_left low 1).trans (Nat.pow_le_pow_right posp y)
    have dq' := (Nat.pow_le_pow_left (low.trans pq.le) 3).trans (Nat.pow_le_pow_right posq z)
    have lower := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left (3 * 5 * 13 * 19 * 23) (Nat.pow_le_pow_right (by decide : 0 < 31) u))
      (Nat.pow_le_pow_right (by decide : 0 < 59) v))
      (Nat.pow_le_pow_right (by decide : 0 < 193) w)) dp') dq'
    exact (not_lt_of_ge (show 10^21 ≤ _ from le_trans (by decide) lower)) hlt
  have bad21121 : ¬ (2 ≤ e5 ∧ 1 ≤ e6 ∧ 1 ≤ e7 ∧ 2 ≤ a ∧ 1 ≤ b) := by
    rintro ⟨u, v, w, y, z⟩
    have low : 2216 ≤ p := cut5 (le_trans (by decide) u)
    have dp' := (Nat.pow_le_pow_left low 2).trans (Nat.pow_le_pow_right posp y)
    have dq' := (Nat.pow_le_pow_left (low.trans pq.le) 1).trans (Nat.pow_le_pow_right posq z)
    have lower := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left (3 * 5 * 13 * 19 * 23) (Nat.pow_le_pow_right (by decide : 0 < 31) u))
      (Nat.pow_le_pow_right (by decide : 0 < 59) v))
      (Nat.pow_le_pow_right (by decide : 0 < 193) w)) dp') dq'
    exact (not_lt_of_ge (show 10^21 ≤ _ from le_trans (by decide) lower)) hlt
  have bad21112 : ¬ (2 ≤ e5 ∧ 1 ≤ e6 ∧ 1 ≤ e7 ∧ 1 ≤ a ∧ 2 ≤ b) := by
    rintro ⟨u, v, w, y, z⟩
    have low : 2216 ≤ p := cut5 (le_trans (by decide) u)
    have dp' := (Nat.pow_le_pow_left low 1).trans (Nat.pow_le_pow_right posp y)
    have dq' := (Nat.pow_le_pow_left (low.trans pq.le) 2).trans (Nat.pow_le_pow_right posq z)
    have lower := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left (3 * 5 * 13 * 19 * 23) (Nat.pow_le_pow_right (by decide : 0 < 31) u))
      (Nat.pow_le_pow_right (by decide : 0 < 59) v))
      (Nat.pow_le_pow_right (by decide : 0 < 193) w)) dp') dq'
    exact (not_lt_of_ge (show 10^21 ≤ _ from le_trans (by decide) lower)) hlt
  have bad12121 : ¬ (1 ≤ e5 ∧ 2 ≤ e6 ∧ 1 ≤ e7 ∧ 2 ≤ a ∧ 1 ≤ b) := by
    rintro ⟨u, v, w, y, z⟩
    have low : 850 ≤ p := cut6 (le_trans (by decide) v)
    have dp' := (Nat.pow_le_pow_left low 2).trans (Nat.pow_le_pow_right posp y)
    have dq' := (Nat.pow_le_pow_left (low.trans pq.le) 1).trans (Nat.pow_le_pow_right posq z)
    have lower := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left (3 * 5 * 13 * 19 * 23) (Nat.pow_le_pow_right (by decide : 0 < 31) u))
      (Nat.pow_le_pow_right (by decide : 0 < 59) v))
      (Nat.pow_le_pow_right (by decide : 0 < 193) w)) dp') dq'
    exact (not_lt_of_ge (show 10^21 ≤ _ from le_trans (by decide) lower)) hlt
  have bad12112 : ¬ (1 ≤ e5 ∧ 2 ≤ e6 ∧ 1 ≤ e7 ∧ 1 ≤ a ∧ 2 ≤ b) := by
    rintro ⟨u, v, w, y, z⟩
    have low : 850 ≤ p := cut6 (le_trans (by decide) v)
    have dp' := (Nat.pow_le_pow_left low 1).trans (Nat.pow_le_pow_right posp y)
    have dq' := (Nat.pow_le_pow_left (low.trans pq.le) 2).trans (Nat.pow_le_pow_right posq z)
    have lower := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left (3 * 5 * 13 * 19 * 23) (Nat.pow_le_pow_right (by decide : 0 < 31) u))
      (Nat.pow_le_pow_right (by decide : 0 < 59) v))
      (Nat.pow_le_pow_right (by decide : 0 < 193) w)) dp') dq'
    exact (not_lt_of_ge (show 10^21 ≤ _ from le_trans (by decide) lower)) hlt
  have bad11221 : ¬ (1 ≤ e5 ∧ 1 ≤ e6 ∧ 2 ≤ e7 ∧ 2 ≤ a ∧ 1 ≤ b) := by
    rintro ⟨u, v, w, y, z⟩
    have low : 685 ≤ p := strong
    have dp' := (Nat.pow_le_pow_left low 2).trans (Nat.pow_le_pow_right posp y)
    have dq' := (Nat.pow_le_pow_left (low.trans pq.le) 1).trans (Nat.pow_le_pow_right posq z)
    have lower := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left (3 * 5 * 13 * 19 * 23) (Nat.pow_le_pow_right (by decide : 0 < 31) u))
      (Nat.pow_le_pow_right (by decide : 0 < 59) v))
      (Nat.pow_le_pow_right (by decide : 0 < 193) w)) dp') dq'
    exact (not_lt_of_ge (show 10^21 ≤ _ from le_trans (by decide) lower)) hlt
  have bad11212 : ¬ (1 ≤ e5 ∧ 1 ≤ e6 ∧ 2 ≤ e7 ∧ 1 ≤ a ∧ 2 ≤ b) := by
    rintro ⟨u, v, w, y, z⟩
    have low : 685 ≤ p := strong
    have dp' := (Nat.pow_le_pow_left low 1).trans (Nat.pow_le_pow_right posp y)
    have dq' := (Nat.pow_le_pow_left (low.trans pq.le) 2).trans (Nat.pow_le_pow_right posq z)
    have lower := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left (3 * 5 * 13 * 19 * 23) (Nat.pow_le_pow_right (by decide : 0 < 31) u))
      (Nat.pow_le_pow_right (by decide : 0 < 59) v))
      (Nat.pow_le_pow_right (by decide : 0 < 193) w)) dp') dq'
    exact (not_lt_of_ge (show 10^21 ≤ _ from le_trans (by decide) lower)) hlt
  have bad11411 : ¬ (1 ≤ e5 ∧ 1 ≤ e6 ∧ 4 ≤ e7 ∧ 1 ≤ a ∧ 1 ≤ b) := by
    rintro ⟨u, v, w, y, z⟩
    have low : 685 ≤ p := strong
    have dp' := (Nat.pow_le_pow_left low 1).trans (Nat.pow_le_pow_right posp y)
    have dq' := (Nat.pow_le_pow_left (low.trans pq.le) 1).trans (Nat.pow_le_pow_right posq z)
    have lower := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left (3 * 5 * 13 * 19 * 23) (Nat.pow_le_pow_right (by decide : 0 < 31) u))
      (Nat.pow_le_pow_right (by decide : 0 < 59) v))
      (Nat.pow_le_pow_right (by decide : 0 < 193) w)) dp') dq'
    exact (not_lt_of_ge (show 10^21 ≤ _ from le_trans (by decide) lower)) hlt
  have bad12311 : ¬ (1 ≤ e5 ∧ 2 ≤ e6 ∧ 3 ≤ e7 ∧ 1 ≤ a ∧ 1 ≤ b) := by
    rintro ⟨u, v, w, y, z⟩
    have low : 850 ≤ p := cut6 (le_trans (by decide) v)
    have dp' := (Nat.pow_le_pow_left low 1).trans (Nat.pow_le_pow_right posp y)
    have dq' := (Nat.pow_le_pow_left (low.trans pq.le) 1).trans (Nat.pow_le_pow_right posq z)
    have lower := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left (3 * 5 * 13 * 19 * 23) (Nat.pow_le_pow_right (by decide : 0 < 31) u))
      (Nat.pow_le_pow_right (by decide : 0 < 59) v))
      (Nat.pow_le_pow_right (by decide : 0 < 193) w)) dp') dq'
    exact (not_lt_of_ge (show 10^21 ≤ _ from le_trans (by decide) lower)) hlt
  have bad13211 : ¬ (1 ≤ e5 ∧ 3 ≤ e6 ∧ 2 ≤ e7 ∧ 1 ≤ a ∧ 1 ≤ b) := by
    rintro ⟨u, v, w, y, z⟩
    have low : 850 ≤ p := cut6 (le_trans (by decide) v)
    have dp' := (Nat.pow_le_pow_left low 1).trans (Nat.pow_le_pow_right posp y)
    have dq' := (Nat.pow_le_pow_left (low.trans pq.le) 1).trans (Nat.pow_le_pow_right posq z)
    have lower := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left (3 * 5 * 13 * 19 * 23) (Nat.pow_le_pow_right (by decide : 0 < 31) u))
      (Nat.pow_le_pow_right (by decide : 0 < 59) v))
      (Nat.pow_le_pow_right (by decide : 0 < 193) w)) dp') dq'
    exact (not_lt_of_ge (show 10^21 ≤ _ from le_trans (by decide) lower)) hlt
  have bad14111 : ¬ (1 ≤ e5 ∧ 4 ≤ e6 ∧ 1 ≤ e7 ∧ 1 ≤ a ∧ 1 ≤ b) := by
    rintro ⟨u, v, w, y, z⟩
    have low : 850 ≤ p := cut6 (le_trans (by decide) v)
    have dp' := (Nat.pow_le_pow_left low 1).trans (Nat.pow_le_pow_right posp y)
    have dq' := (Nat.pow_le_pow_left (low.trans pq.le) 1).trans (Nat.pow_le_pow_right posq z)
    have lower := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left (3 * 5 * 13 * 19 * 23) (Nat.pow_le_pow_right (by decide : 0 < 31) u))
      (Nat.pow_le_pow_right (by decide : 0 < 59) v))
      (Nat.pow_le_pow_right (by decide : 0 < 193) w)) dp') dq'
    exact (not_lt_of_ge (show 10^21 ≤ _ from le_trans (by decide) lower)) hlt
  have bad21311 : ¬ (2 ≤ e5 ∧ 1 ≤ e6 ∧ 3 ≤ e7 ∧ 1 ≤ a ∧ 1 ≤ b) := by
    rintro ⟨u, v, w, y, z⟩
    have low : 2216 ≤ p := cut5 (le_trans (by decide) u)
    have dp' := (Nat.pow_le_pow_left low 1).trans (Nat.pow_le_pow_right posp y)
    have dq' := (Nat.pow_le_pow_left (low.trans pq.le) 1).trans (Nat.pow_le_pow_right posq z)
    have lower := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left (3 * 5 * 13 * 19 * 23) (Nat.pow_le_pow_right (by decide : 0 < 31) u))
      (Nat.pow_le_pow_right (by decide : 0 < 59) v))
      (Nat.pow_le_pow_right (by decide : 0 < 193) w)) dp') dq'
    exact (not_lt_of_ge (show 10^21 ≤ _ from le_trans (by decide) lower)) hlt
  have bad22211 : ¬ (2 ≤ e5 ∧ 2 ≤ e6 ∧ 2 ≤ e7 ∧ 1 ≤ a ∧ 1 ≤ b) := by
    rintro ⟨u, v, w, y, z⟩
    have low : 2216 ≤ p := cut5 (le_trans (by decide) u)
    have dp' := (Nat.pow_le_pow_left low 1).trans (Nat.pow_le_pow_right posp y)
    have dq' := (Nat.pow_le_pow_left (low.trans pq.le) 1).trans (Nat.pow_le_pow_right posq z)
    have lower := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left (3 * 5 * 13 * 19 * 23) (Nat.pow_le_pow_right (by decide : 0 < 31) u))
      (Nat.pow_le_pow_right (by decide : 0 < 59) v))
      (Nat.pow_le_pow_right (by decide : 0 < 193) w)) dp') dq'
    exact (not_lt_of_ge (show 10^21 ≤ _ from le_trans (by decide) lower)) hlt
  have bad23111 : ¬ (2 ≤ e5 ∧ 3 ≤ e6 ∧ 1 ≤ e7 ∧ 1 ≤ a ∧ 1 ≤ b) := by
    rintro ⟨u, v, w, y, z⟩
    have low : 2216 ≤ p := cut5 (le_trans (by decide) u)
    have dp' := (Nat.pow_le_pow_left low 1).trans (Nat.pow_le_pow_right posp y)
    have dq' := (Nat.pow_le_pow_left (low.trans pq.le) 1).trans (Nat.pow_le_pow_right posq z)
    have lower := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left (3 * 5 * 13 * 19 * 23) (Nat.pow_le_pow_right (by decide : 0 < 31) u))
      (Nat.pow_le_pow_right (by decide : 0 < 59) v))
      (Nat.pow_le_pow_right (by decide : 0 < 193) w)) dp') dq'
    exact (not_lt_of_ge (show 10^21 ≤ _ from le_trans (by decide) lower)) hlt
  have bad31211 : ¬ (3 ≤ e5 ∧ 1 ≤ e6 ∧ 2 ≤ e7 ∧ 1 ≤ a ∧ 1 ≤ b) := by
    rintro ⟨u, v, w, y, z⟩
    have low : 2216 ≤ p := cut5 (le_trans (by decide) u)
    have dp' := (Nat.pow_le_pow_left low 1).trans (Nat.pow_le_pow_right posp y)
    have dq' := (Nat.pow_le_pow_left (low.trans pq.le) 1).trans (Nat.pow_le_pow_right posq z)
    have lower := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left (3 * 5 * 13 * 19 * 23) (Nat.pow_le_pow_right (by decide : 0 < 31) u))
      (Nat.pow_le_pow_right (by decide : 0 < 59) v))
      (Nat.pow_le_pow_right (by decide : 0 < 193) w)) dp') dq'
    exact (not_lt_of_ge (show 10^21 ≤ _ from le_trans (by decide) lower)) hlt
  have bad32111 : ¬ (3 ≤ e5 ∧ 2 ≤ e6 ∧ 1 ≤ e7 ∧ 1 ≤ a ∧ 1 ≤ b) := by
    rintro ⟨u, v, w, y, z⟩
    have low : 2216 ≤ p := cut5 (le_trans (by decide) u)
    have dp' := (Nat.pow_le_pow_left low 1).trans (Nat.pow_le_pow_right posp y)
    have dq' := (Nat.pow_le_pow_left (low.trans pq.le) 1).trans (Nat.pow_le_pow_right posq z)
    have lower := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left (3 * 5 * 13 * 19 * 23) (Nat.pow_le_pow_right (by decide : 0 < 31) u))
      (Nat.pow_le_pow_right (by decide : 0 < 59) v))
      (Nat.pow_le_pow_right (by decide : 0 < 193) w)) dp') dq'
    exact (not_lt_of_ge (show 10^21 ≤ _ from le_trans (by decide) lower)) hlt
  have bad41111 : ¬ (4 ≤ e5 ∧ 1 ≤ e6 ∧ 1 ≤ e7 ∧ 1 ≤ a ∧ 1 ≤ b) := by
    rintro ⟨u, v, w, y, z⟩
    have low : 2216 ≤ p := cut5 (le_trans (by decide) u)
    have dp' := (Nat.pow_le_pow_left low 1).trans (Nat.pow_le_pow_right posp y)
    have dq' := (Nat.pow_le_pow_left (low.trans pq.le) 1).trans (Nat.pow_le_pow_right posq z)
    have lower := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left (3 * 5 * 13 * 19 * 23) (Nat.pow_le_pow_right (by decide : 0 < 31) u))
      (Nat.pow_le_pow_right (by decide : 0 < 59) v))
      (Nat.pow_le_pow_right (by decide : 0 < 193) w)) dp') dq'
    exact (not_lt_of_ge (show 10^21 ≤ _ from le_trans (by decide) lower)) hlt
  have high : 685 ≤ q := strong.trans pq.le
  have suffix : (a = 1 ∧ b = 1) ∨
      (e5 = 1 ∧ e6 = 1 ∧ e7 = 1 ∧ ((a = 2 ∧ b = 1) ∨ (a = 1 ∧ b = 2))) := by
    rcases Nat.eq_or_lt_of_le ha with ea | la2
    · rcases Nat.eq_or_lt_of_le hb with eb | lb2
      · exact Or.inl ⟨ea.symm, eb.symm⟩
      rcases Nat.eq_or_lt_of_le lb2 with eb | lb3
      · rcases Nat.eq_or_lt_of_le he5 with ee5 | le52
        · rcases Nat.eq_or_lt_of_le he6 with ee6 | le62
          · rcases Nat.eq_or_lt_of_le he7 with ee7 | le72
            · exact Or.inr ⟨ee5.symm, ee6.symm, ee7.symm, Or.inr ⟨ea.symm, eb.symm⟩⟩
            exact False.elim (bad11212 ⟨he5, he6, le72, ha, lb2⟩)
          exact False.elim (bad12112 ⟨he5, le62, he7, ha, lb2⟩)
        exact False.elim (bad21112 ⟨le52, he6, he7, ha, lb2⟩)
      exact False.elim (bad11113 ⟨he5, he6, he7, ha, lb3⟩)
    rcases Nat.eq_or_lt_of_le la2 with ea | la3
    · rcases Nat.eq_or_lt_of_le hb with eb | lb2
      · rcases Nat.eq_or_lt_of_le he5 with ee5 | le52
        · rcases Nat.eq_or_lt_of_le he6 with ee6 | le62
          · rcases Nat.eq_or_lt_of_le he7 with ee7 | le72
            · exact Or.inr ⟨ee5.symm, ee6.symm, ee7.symm, Or.inl ⟨ea.symm, eb.symm⟩⟩
            exact False.elim (bad11221 ⟨he5, he6, le72, la2, hb⟩)
          exact False.elim (bad12121 ⟨he5, le62, he7, la2, hb⟩)
        exact False.elim (bad21121 ⟨le52, he6, he7, la2, hb⟩)
      exact False.elim (bad11122 ⟨he5, he6, he7, la2, lb2⟩)
    exact False.elim (bad11131 ⟨he5, he6, he7, la3, hb⟩)
  rcases suffix with ⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · rw [pow_one, pow_one] at hlt hw hproper
    have cases : (e5 = 1 ∧ e6 = 1 ∧ e7 = 1) ∨
        (e5 = 1 ∧ e6 = 2 ∧ e7 = 1) ∨
        (e5 = 1 ∧ e6 = 3 ∧ e7 = 1) ∨
        (e5 = 1 ∧ e6 = 1 ∧ e7 = 2) ∨
        (e5 = 1 ∧ e6 = 1 ∧ e7 = 3) ∨
        (e5 = 1 ∧ e6 = 2 ∧ e7 = 2) ∨
        (e5 = 2 ∧ e6 = 1 ∧ e7 = 1) ∨
        (e5 = 2 ∧ e6 = 1 ∧ e7 = 2) ∨
        (e5 = 2 ∧ e6 = 2 ∧ e7 = 1) ∨
        (e5 = 3 ∧ e6 = 1 ∧ e7 = 1) := by
      rcases Nat.eq_or_lt_of_le he5 with ee5 | le52
      · rcases Nat.eq_or_lt_of_le he6 with ee6 | le62
        · rcases Nat.eq_or_lt_of_le he7 with ee7 | le72
          · exact Or.inl ⟨ee5.symm, ee6.symm, ee7.symm⟩
          rcases Nat.eq_or_lt_of_le le72 with ee7 | le73
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨ee5.symm, ee6.symm, ee7.symm⟩)))
          rcases Nat.eq_or_lt_of_le le73 with ee7 | le74
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ee5.symm, ee6.symm, ee7.symm⟩))))
          exact False.elim (bad11411 ⟨he5, he6, le74, ha, hb⟩)
        rcases Nat.eq_or_lt_of_le le62 with ee6 | le63
        · rcases Nat.eq_or_lt_of_le he7 with ee7 | le72
          · exact Or.inr (Or.inl ⟨ee5.symm, ee6.symm, ee7.symm⟩)
          rcases Nat.eq_or_lt_of_le le72 with ee7 | le73
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ee5.symm, ee6.symm, ee7.symm⟩)))))
          exact False.elim (bad12311 ⟨he5, le62, le73, ha, hb⟩)
        rcases Nat.eq_or_lt_of_le le63 with ee6 | le64
        · rcases Nat.eq_or_lt_of_le he7 with ee7 | le72
          · exact Or.inr (Or.inr (Or.inl ⟨ee5.symm, ee6.symm, ee7.symm⟩))
          exact False.elim (bad13211 ⟨he5, le63, le72, ha, hb⟩)
        exact False.elim (bad14111 ⟨he5, le64, he7, ha, hb⟩)
      rcases Nat.eq_or_lt_of_le le52 with ee5 | le53
      · rcases Nat.eq_or_lt_of_le he6 with ee6 | le62
        · rcases Nat.eq_or_lt_of_le he7 with ee7 | le72
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ee5.symm, ee6.symm, ee7.symm⟩))))))
          rcases Nat.eq_or_lt_of_le le72 with ee7 | le73
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ee5.symm, ee6.symm, ee7.symm⟩)))))))
          exact False.elim (bad21311 ⟨le52, he6, le73, ha, hb⟩)
        rcases Nat.eq_or_lt_of_le le62 with ee6 | le63
        · rcases Nat.eq_or_lt_of_le he7 with ee7 | le72
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ee5.symm, ee6.symm, ee7.symm⟩))))))))
          exact False.elim (bad22211 ⟨le52, le62, le72, ha, hb⟩)
        exact False.elim (bad23111 ⟨le52, le63, he7, ha, hb⟩)
      rcases Nat.eq_or_lt_of_le le53 with ee5 | le54
      · rcases Nat.eq_or_lt_of_le he6 with ee6 | le62
        · rcases Nat.eq_or_lt_of_le he7 with ee7 | le72
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨ee5.symm, ee6.symm, ee7.symm⟩)))))))))
          exact False.elim (bad31211 ⟨le53, he6, le72, ha, hb⟩)
        exact False.elim (bad32111 ⟨le53, le62, he7, ha, hb⟩)
      exact False.elim (bad41111 ⟨le54, he6, he7, ha, hb⟩)
    rcases cases with ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩
    · have cut : 685 ≤ p := by
        apply Deficient193.V1.cutoff hp lo
        apply hproper
        exact Nat.mem_properDivisors.mpr ⟨dvd_mul_right (30080639355 * p) q,
          lt_mul_of_one_lt_right (show 0 < 30080639355 * p by positivity) hq.one_lt⟩
      exact Deficient193.V1.two_primes hp hq cut pq hlt hw
    · have cut : 850 ≤ p := by
        apply Deficient193.V59.cutoff hp lo
        apply hproper
        exact Nat.mem_properDivisors.mpr ⟨dvd_mul_right (1774757721945 * p) q,
          lt_mul_of_one_lt_right (show 0 < 1774757721945 * p by positivity) hq.one_lt⟩
      exact Deficient193.V59.two_primes hp hq cut pq hlt hw
    · have cut : 853 ≤ p := by
        apply Deficient193.V3481.cutoff hp lo
        apply hproper
        exact Nat.mem_properDivisors.mpr ⟨dvd_mul_right (104710705594755 * p) q,
          lt_mul_of_one_lt_right (show 0 < 104710705594755 * p by positivity) hq.one_lt⟩
      exact Deficient193.V3481.two_primes hp hq cut pq hlt hw
    · have cut : 698 ≤ p := by
        apply Deficient193.V193.cutoff hp lo
        apply hproper
        exact Nat.mem_properDivisors.mpr ⟨dvd_mul_right (5805563395515 * p) q,
          lt_mul_of_one_lt_right (show 0 < 5805563395515 * p by positivity) hq.one_lt⟩
      exact Deficient193.V193.two_primes hp hq cut pq hlt hw
    · have cut : 698 ≤ p := by
        apply Deficient193.V37249.cutoff hp lo
        apply hproper
        exact Nat.mem_properDivisors.mpr ⟨dvd_mul_right (1120473735334395 * p) q,
          lt_mul_of_one_lt_right (show 0 < 1120473735334395 * p by positivity) hq.one_lt⟩
      exact Deficient193.V37249.two_primes hp hq cut pq hlt hw
    · have cut : 870 ≤ p := by
        apply Deficient193.V11387.cutoff hp lo
        apply hproper
        exact Nat.mem_properDivisors.mpr ⟨dvd_mul_right (342528240335385 * p) q,
          lt_mul_of_one_lt_right (show 0 < 342528240335385 * p by positivity) hq.one_lt⟩
      exact Deficient193.V11387.two_primes hp hq cut pq hlt hw
    · have cut : 2216 ≤ p := by
        apply Deficient193.V31.cutoff hp lo
        apply hproper
        exact Nat.mem_properDivisors.mpr ⟨dvd_mul_right (932499820005 * p) q,
          lt_mul_of_one_lt_right (show 0 < 932499820005 * p by positivity) hq.one_lt⟩
      exact Deficient193.V31.two_primes hp hq cut pq hlt hw
    · have cut : 2355 ≤ p := by
        apply Deficient193.V5983.cutoff hp lo
        apply hproper
        exact Nat.mem_properDivisors.mpr ⟨dvd_mul_right (179972465260965 * p) q,
          lt_mul_of_one_lt_right (show 0 < 179972465260965 * p by positivity) hq.one_lt⟩
      exact Deficient193.V5983.two_primes hp hq cut pq hlt hw
    · have cut : 5921 ≤ p := by
        apply Deficient193.V1829.cutoff hp lo
        apply hproper
        exact Nat.mem_properDivisors.mpr ⟨dvd_mul_right (55017489380295 * p) q,
          lt_mul_of_one_lt_right (show 0 < 55017489380295 * p by positivity) hq.one_lt⟩
      have hq' : 5921 ≤ q := cut.trans pq.le
      have lower := Nat.mul_le_mul (Nat.mul_le_mul_left 55017489380295 cut) hq'
      exact (not_lt_of_ge (show 10^21 ≤ _ from le_trans (by decide) lower)) hlt
    · have cut : 2388 ≤ p := by
        apply Deficient193.V961.cutoff hp lo
        apply hproper
        exact Nat.mem_properDivisors.mpr ⟨dvd_mul_right (28907494420155 * p) q,
          lt_mul_of_one_lt_right (show 0 < 28907494420155 * p by positivity) hq.one_lt⟩
      exact Deficient193.V961.two_primes hp hq cut pq hlt hw
  · rw [pow_one, pow_one, pow_one, pow_one] at hlt hw hproper
    exact Deficient193.square_tail hp hq pq.ne strong high hlt hw hproper
  · rw [pow_one, pow_one, pow_one, pow_one, mul_right_comm _ p (q^2)] at hlt hw hproper
    exact Deficient193.square_tail hq hp (Ne.symm pq.ne) high strong hlt hw hproper

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1.H3 := by
  exact close_case
