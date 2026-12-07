import OMAReductions.R_oeis_a007377_R1_H2_R2
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Basic
import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.Tactic.NormNum
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith


namespace OMA.A007377Density

def ZeroFree (e : ℕ) : Prop := 0 ∉ Nat.digits 10 (2 ^ e)

instance zeroFreeDecidable (e : ℕ) : Decidable (ZeroFree e) := by
  unfold ZeroFree
  infer_instance

def suffix (m e : ℕ) : ℕ := 2 ^ e % 10 ^ (2 * m)

private theorem zero_mem_of_position {n i : ℕ} (size : 10 ^ i ≤ n)
    (zero : n / 10 ^ i % 10 = 0) : 0 ∈ Nat.digits 10 n := by
  have hi := (Nat.lt_digits_length_iff (by decide : 1 < 10) n).mpr size
  rw [← Nat.getD_digits n i (by decide : 2 ≤ 10), List.getD_eq_getElem _ 0 hi] at zero
  exact zero ▸ List.getElem_mem hi

theorem decimal_prefix_digit {n m i : ℕ} (hi : i < m) :
    ((n % 10 ^ (2 * m)) / 10 ^ m) / 10 ^ i % 10 = n / 10 ^ (m + i) % 10 := by
  have hdvd : 10 ^ (m + i) * 10 ∣ 10 ^ (2 * m) := by
    rw [← pow_succ]
    exact Nat.pow_dvd_pow _ (by omega)
  rw [Nat.div_div_eq_div_mul, ← pow_add, ← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self]
  rw [Nat.mod_mod_of_dvd _ hdvd]

theorem suffix_lt (m e : ℕ) : suffix m e < 10 ^ (2 * m) :=
  Nat.mod_lt _ (by positivity)

theorem suffix_dvd (m e : ℕ) (he : 8 * m ≤ e) : 4 ^ m ∣ suffix m e := by
  have hpow : 2 ^ (2 * m) = 4 ^ m := pow_mul (2 : ℕ) 2 m
  rw [← hpow, suffix]
  apply (Nat.dvd_mod_iff (pow_dvd_pow_of_dvd (by decide : 2 ∣ 10) _)).mpr
  exact Nat.pow_dvd_pow _ (by omega)

theorem decimalSize {m e : ℕ} (he : 8 * m ≤ e) : 10 ^ (2 * m) ≤ 2 ^ e := calc
  10 ^ (2 * m) ≤ (2 ^ 4 : ℕ) ^ (2 * m) := Nat.pow_le_pow_left (by decide) _
  _ = 2 ^ (8 * m) := by rw [← pow_mul, show 4 * (2 * m) = 8 * m by omega]
  _ ≤ 2 ^ e := Nat.pow_le_pow_right (by decide) he

/-- A zero in one of the lowest `2 * (e / 8)` positions is a displayed
digit of the power of two. -/
theorem lowDigit_zero_mem {e : ℕ} (i : Fin (2 * (e / 8)))
    (zero : 2 ^ e / 10 ^ i.val % 10 = 0) : 0 ∈ Nat.digits 10 (2 ^ e) :=
  zero_mem_of_position
    ((Nat.pow_le_pow_right (by decide : 0 < 10) i.isLt.le).trans (decimalSize (by omega)))
    zero

/-- In the suffix of length twice `m`, none of the upper `m` positions can
be zero when the entire power of two is zero-free. -/
theorem suffix_prefix_nonzero {m e i : ℕ} (he : 8 * m ≤ e) (hi : i < m)
    (clear : ZeroFree e) : ((suffix m e) / 10 ^ m) / 10 ^ i % 10 ≠ 0 := by
  rw [suffix, decimal_prefix_digit hi]
  intro hz
  apply clear (zero_mem_of_position ?_ hz)
  exact (Nat.pow_le_pow_right (by decide : 0 < 10) (show m + i ≤ 2 * m by omega)).trans
    (decimalSize he)

/-- Equality of decimal suffixes implies equality modulo the odd factor. -/
theorem pow_modEq_of_suffix_eq {m a b : ℕ} (h : suffix m a = suffix m b) :
    2 ^ a ≡ 2 ^ b [MOD 5 ^ (2 * m)] := by
  have hten : 2 ^ a ≡ 2 ^ b [MOD 10 ^ (2 * m)] := h
  exact hten.of_dvd (pow_dvd_pow_of_dvd (by decide : 5 ∣ 10) _)

end OMA.A007377Density

namespace OMA.A007377Density

/-- Prefixes of width m, with every position occupied by a nonzero decimal digit. -/
def prefixes (m : ℕ) : Finset ℕ :=
  (Finset.range (10^m)).filter fun p => ∀ i : Fin m, p / 10^i.val % 10 ≠ 0

theorem mem_prefixes {m p : ℕ} :
    p ∈ prefixes m ↔ p < 10^m ∧ ∀ i < m, p / 10^i % 10 ≠ 0 := by
  simp only [prefixes, Finset.mem_filter, Finset.mem_range, Fin.forall_iff]

/-- At each step, the units digit has nine choices and the remaining prefix
satisfies the same condition with width decreased by one. -/
theorem prefixes_card_le (m : ℕ) : (prefixes m).card ≤ 9^m := by
  induction m with
  | zero => simp [prefixes]
  | succ m ih =>
    let digits := (Finset.range 10).erase 0
    have hdigits : digits.card = 9 := by decide
    let key (p : ℕ) : ℕ × ℕ := (p/10, p%10)
    have hmaps : Set.MapsTo key (↑(prefixes (m+1))) (↑((prefixes m).product digits)) := by
      intro p hp
      obtain ⟨hb, hnonzero⟩ := mem_prefixes.mp hp
      apply Finset.mem_product.mpr
      refine ⟨mem_prefixes.mpr ⟨?_, ?_⟩, Finset.mem_erase.mpr ⟨?_, ?_⟩⟩
      · exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 10)).2 (by simpa only [pow_succ] using hb)
      · intro i hi
        have h := hnonzero (i+1) (by omega)
        simpa only [key, Nat.div_div_eq_div_mul, pow_succ'] using h
      · simpa only [key, pow_zero, Nat.div_one] using hnonzero 0 (by omega)
      · exact Finset.mem_range.mpr (Nat.mod_lt p (by decide : 0 < 10))
    have hinj : Set.InjOn key (↑(prefixes (m+1))) := by
      intro p _ q _ he
      have hq : p/10 = q/10 := congrArg Prod.fst he
      have hr : p%10 = q%10 := congrArg Prod.snd he
      calc
        p = p%10 + 10*(p/10) := (Nat.mod_add_div p 10).symm
        _ = q%10 + 10*(q/10) := by rw [hq, hr]
        _ = q := Nat.mod_add_div q 10
    calc
      _ ≤ ((prefixes m).product digits).card := Finset.card_le_card_of_injOn key hmaps hinj
      _ = (prefixes m).card * 9 := by
        rw [Finset.product_eq_sprod, Finset.card_product, hdigits]
      _ ≤ 9^(m+1) := by rw [pow_succ]; exact Nat.mul_le_mul_right _ ih

/-- Count multiples of D in blocks of width B, indexed by a finite set of prefixes.
Inside a block, two multiples with the same quotient of their offsets by D coincide. -/
theorem card_windowed_multiples_le (N B D : ℕ) (hB : 0 < B) (P : Finset ℕ) :
    ((Finset.range N).filter (fun r => D ∣ r ∧ r/B ∈ P)).card ≤
      P.card * (B/D+1) := by
  let S := (Finset.range N).filter (fun r => D ∣ r ∧ r/B ∈ P)
  let T := P.product (Finset.range (B/D+1))
  let key (r : ℕ) : ℕ × ℕ := (r/B, (r%B)/D)
  have hmaps : Set.MapsTo key (↑S) (↑T) := by
    intro r hr
    have hrP : r/B ∈ P := (Finset.mem_filter.mp (show r ∈ S from hr)).2.2
    apply Finset.mem_product.mpr
    refine ⟨hrP, Finset.mem_range.mpr ?_⟩
    exact Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.mod_lt r hB).le)
  have hinj : Set.InjOn key (↑S) := by
    intro r hr s hs he
    have hrD : D ∣ r := (Finset.mem_filter.mp (show r ∈ S from hr)).2.1
    have hsD : D ∣ s := (Finset.mem_filter.mp (show s ∈ S from hs)).2.1
    have hq : r/B = s/B := congrArg Prod.fst he
    have hslot : (r%B)/D = (s%B)/D := congrArg Prod.snd he
    have hopen : r%B + B*(r/B) ≡ s%B + B*(r/B) [MOD D] := by
      change (r%B + B*(r/B)) % D = (s%B + B*(r/B)) % D
      rw [Nat.mod_add_div, hq, Nat.mod_add_div,
        Nat.mod_eq_zero_of_dvd hrD, Nat.mod_eq_zero_of_dvd hsD]
    have hmod : r%B ≡ s%B [MOD D] := Nat.ModEq.add_right_cancel' _ hopen
    have hrem : r%B = s%B := (Nat.modEq_iff_eq_of_div_eq hslot).mp hmod
    calc
      r = r%B + B*(r/B) := (Nat.mod_add_div r B).symm
      _ = s%B + B*(s/B) := by rw [hq, hrem]
      _ = s := Nat.mod_add_div s B
  have hc : S.card ≤ T.card := Finset.card_le_card_of_injOn key hmaps hinj
  simpa only [S, T, Finset.product_eq_sprod, Finset.card_product, Finset.card_range] using hc

/-- Suffixes of width 2m that are divisible by 4^m and have no zero in their upper m digits. -/
def goodSuffixes (m : ℕ) : Finset ℕ :=
  (Finset.range (10^(2*m))).filter
    (fun r => 4^m ∣ r ∧ r/10^m ∈ prefixes m)

theorem mem_goodSuffixes {m r : ℕ} :
    r ∈ goodSuffixes m ↔ r < 10^(2*m) ∧ 4^m ∣ r ∧ r/10^m < 10^m ∧
      ∀ i < m, (r/10^m) / 10^i % 10 ≠ 0 := by
  simp only [goodSuffixes, Finset.mem_filter, Finset.mem_range, mem_prefixes]

theorem goodSuffixes_card_le (m : ℕ) :
    (goodSuffixes m).card ≤ 9^m * (10^m / 4^m + 1) := by
  refine (card_windowed_multiples_le (10^(2*m)) (10^m) (4^m)
    (Nat.pow_pos_iff.mpr (Or.inl (by decide))) (prefixes m)).trans ?_
  exact Nat.mul_le_mul_right _ (prefixes_card_le m)

end OMA.A007377Density

namespace OMA.A007377Density

private theorem orderOf_two_mod_five : orderOf (2 : ZMod 5) = 4 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact orderOf_eq_prime_pow (p := 2) (n := 1) (by decide) (by decide)

private theorem orderOf_two_mod_pow_five_succ (j : ℕ) :
    orderOf (2 : ZMod (5^(j+1))) = 4*5^j := by
  let f : ZMod (5^(j+1)) →+* ZMod 5 := ZMod.castHom (dvd_pow_self 5 (by omega)) (ZMod 5)
  have hdiv : 4 ∣ orderOf (2 : ZMod (5^(j+1))) := by
    have h := orderOf_map_dvd f.toMonoidHom (2 : ZMod (5^(j+1)))
    change orderOf (f (2 : ZMod (5^(j+1)))) ∣ _ at h
    rwa [show f (2 : ZMod (5^(j+1))) = 2 from map_natCast f 2, orderOf_two_mod_five] at h
  have hfour : orderOf ((2 : ZMod (5^(j+1)))^4) = 5^j := by
    rw [show (2 : ZMod (5^(j+1)))^4 = 1 + (5 : ZMod (5^(j+1)))*(3 : ℤ) by norm_num]
    exact ZMod.orderOf_one_add_mul_prime (p := 5) (by decide) (by decide) 3 (by decide) j
  rw [orderOf_pow_of_dvd (by decide : 4 ≠ 0) hdiv] at hfour
  simpa only [hfour] using (Nat.mul_div_cancel' hdiv).symm

/-- The order of two modulo five to a positive power. -/
theorem orderOf_two_mod_pow_five (d : ℕ) (hd : 0 < d) :
    orderOf (2 : ZMod (5^d)) = 4*5^(d-1) := by
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, d = j+1 := ⟨d-1, by omega⟩
  simpa only [Nat.add_sub_cancel] using orderOf_two_mod_pow_five_succ j

/-- Powers of two agree modulo five to a positive power exactly when their exponents
are congruent modulo the multiplicative order. -/
theorem pow_two_mod_eq_iff (d a b : ℕ) (hd : 0 < d) :
    2^a % 5^d = 2^b % 5^d ↔ a ≡ b [MOD 4*5^(d-1)] := by
  have horder := orderOf_two_mod_pow_five d hd
  have hfin : IsOfFinOrder (2 : ZMod (5^d)) := orderOf_pos_iff.mp (by rw [horder]; positivity)
  rw [← ZMod.natCast_eq_natCast_iff' (2^a) (2^b) (5^d), Nat.cast_pow, Nat.cast_pow]
  change (2 : ZMod (5^d))^a = (2 : ZMod (5^d))^b ↔ _
  rw [hfin.pow_eq_pow_iff_modEq, horder]

/-- Any interval of a full period has distinct residues of the powers of two. -/
theorem pow_two_mod_injOn_Ico (d start : ℕ) (hd : 0 < d) :
    Set.InjOn (fun a : ℕ => 2^a % 5^d) (Set.Ico start (start + 4*5^(d-1))) := by
  have same {a b : ℕ} (h : a ≡ b [MOD 4*5^(d-1)]) (hab : a ≤ b)
      (hla : start ≤ a) (hub : b < start + 4*5^(d-1)) : a = b := by
    have hz := Nat.eq_zero_of_dvd_of_lt h.dvd' (show b-a < 4*5^(d-1) by omega)
    omega
  intro a ha b hb he
  have h := (pow_two_mod_eq_iff d a b hd).mp he
  rcases le_total a b with hab | hba
  · exact same h hab ha.1 hb.2
  · exact (same h.symm hba hb.1 ha.2).symm

end OMA.A007377Density

namespace OMA.A007377Density

open Finset

def Candidate (e : ℕ) : Prop :=
  ∀ m : Fin (e / 8 + 1), suffix m.val e ∈ goodSuffixes m.val

instance candidateDecidable (e : ℕ) : Decidable (Candidate e) := by
  unfold Candidate
  infer_instance

private theorem suffix_prefix_lt (m e : ℕ) : suffix m e / 10 ^ m < 10 ^ m := by
  have hpos : 0 < (10 : ℕ) ^ m := Nat.pow_pos (by decide)
  apply (Nat.div_lt_iff_lt_mul hpos).mpr
  rw [← pow_add, ← two_mul]
  exact suffix_lt m e

theorem zeroFree_candidate {e : ℕ} (clear : ZeroFree e) : Candidate e := by
  intro m
  have he : 8 * m.val ≤ e := by have := m.isLt; omega
  exact mem_goodSuffixes.mpr ⟨suffix_lt _ _, suffix_dvd _ _ he, suffix_prefix_lt _ _,
    fun _ hi => suffix_prefix_nonzero he hi clear⟩

private theorem candidate_goodSuffix {e m : ℕ} (he : 8 * m ≤ e)
    (h : Candidate e) : suffix m e ∈ goodSuffixes m :=
  h ⟨m, by omega⟩

def period (m : ℕ) : ℕ := 4 * 5 ^ (2 * m - 1)

def blockBound (m : ℕ) : ℕ := 9 ^ m * (10 ^ m / 4 ^ m + 1)

def candidateCount (l u : ℕ) : ℕ := ((Finset.Ico l u).filter Candidate).card

/-- In one full modular period, candidate exponents give distinct suffixes,
so their number is bounded by the corresponding count of permissible suffixes. -/
theorem candidate_block_le (m start : ℕ) (hm : 0 < m) (hs : 8 * m ≤ start) :
    candidateCount start (start + period m) ≤ blockBound m := by
  let S := (Finset.Ico start (start + period m)).filter Candidate
  have maps : Set.MapsTo (suffix m) (↑S) (↑(goodSuffixes m)) := by
    intro e he
    obtain ⟨heI, hc⟩ := Finset.mem_filter.mp (show e ∈ S from he)
    exact candidate_goodSuffix (hs.trans (Finset.mem_Ico.mp heI).1) hc
  have injective : Set.InjOn (suffix m) (↑S) := by
    intro a ha b hb heq
    have inj := pow_two_mod_injOn_Ico (2 * m) start (by omega)
    have haI := Finset.mem_Ico.mp (Finset.mem_filter.mp (show a ∈ S from ha)).1
    have hbI := Finset.mem_Ico.mp (Finset.mem_filter.mp (show b ∈ S from hb)).1
    exact inj haI hbI (pow_modEq_of_suffix_eq heq)
  exact (Finset.card_le_card_of_injOn (suffix m) maps injective).trans (goodSuffixes_card_le m)

private theorem count_split_le (a b c : ℕ) (hab : a ≤ b) (hbc : b ≤ c) :
    candidateCount a c ≤ candidateCount a b + candidateCount b c := by
  unfold candidateCount
  have h : (Finset.Ico a c).filter Candidate =
      (Finset.Ico a b).filter Candidate ∪ (Finset.Ico b c).filter Candidate := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_union]
    constructor
    · rintro ⟨⟨ha, hc⟩, ht⟩
      by_cases tb : t < b
      · exact Or.inl ⟨⟨ha, tb⟩, ht⟩
      · exact Or.inr ⟨⟨by omega, hc⟩, ht⟩
    · rintro (⟨⟨ha, hb⟩, ht⟩ | ⟨⟨hb, hc⟩, ht⟩)
      · exact ⟨⟨ha, by omega⟩, ht⟩
      · exact ⟨⟨by omega, hc⟩, ht⟩
  rw [h]
  exact Finset.card_union_le _ _

private theorem count_blocks (m start q : ℕ) (hm : 0 < m) (hs : 8 * m ≤ start) :
    candidateCount start (start + q * period m) ≤ q * blockBound m := by
  induction q with
  | zero => simp [candidateCount]
  | succ q ih =>
    have step := candidate_block_le m (start + q * period m) hm (by omega)
    rw [Nat.succ_mul, Nat.succ_mul, ← Nat.add_assoc]
    exact (count_split_le _ _ _ (by omega) (by omega)).trans (Nat.add_le_add ih step)

theorem candidate_initial_bound (m N : ℕ) (hm : 0 < m) :
    ((Finset.range N).filter Candidate).card ≤
      8 * m + (N / period m + 1) * blockBound m := by
  let T := period m
  let q := N / T + 1
  have hT : 0 < T := by dsimp [T, period]; positivity
  have htop : N ≤ 8 * m + q * T := by
    have hmod := Nat.mod_lt N hT
    have he := Nat.mod_add_div N T
    have hq : q * T = T * (N / T) + T := by dsimp [q]; ring
    rw [hq]
    omega
  have mono : ((Finset.range N).filter Candidate).card ≤ candidateCount 0 (8 * m + q * T) := by
    apply Finset.card_le_card
    intro k hk
    have hk' := Finset.mem_filter.mp hk
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Ico.mpr ⟨Nat.zero_le _, (Finset.mem_range.mp hk'.1).trans_le htop⟩, hk'.2⟩
  have first : candidateCount 0 (8 * m) ≤ 8 * m := by
    have h : Finset.Ico 0 (8 * m) = Finset.range (8 * m) := by ext k; simp
    calc
      candidateCount 0 (8 * m) ≤ (Finset.Ico 0 (8 * m)).card := Finset.card_filter_le _ _
      _ = 8 * m := by rw [h, Finset.card_range]
  exact mono.trans
    ((count_split_le _ _ _ (by omega) (by omega)).trans
      (Nat.add_le_add first (count_blocks m (8 * m) q hm le_rfl)))

end OMA.A007377Density

namespace OMA.A007377Density

open Filter
open scoped Topology

private theorem period_mul_five (m : ℕ) (hm : 0 < m) :
    (period m : ℝ) * 5 = 4 * (5 : ℝ) ^ (2 * m) := by
  have he : (5 : ℝ) ^ (2 * m - 1) * 5 = (5 : ℝ) ^ (2 * m) := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ 2 * m)]
  unfold period
  push_cast
  rw [mul_assoc, he]

private theorem blockBound_ratio_le (m : ℕ) (hm : 0 < m) :
    (blockBound m : ℝ) / (period m : ℝ) ≤ (5 / 2 : ℝ) * (9 / 10 : ℝ) ^ m := by
  have hT : 0 < (period m : ℝ) := by unfold period; positivity
  have hfour : 0 < (4 : ℝ) ^ m := by positivity
  have hsc : (period m : ℝ) * (4 : ℝ) ^ m = (4 / 5 : ℝ) * (100 : ℝ) ^ m := by
    calc
      _ = ((period m : ℝ) * 5) * (4 : ℝ) ^ m / 5 := by ring
      _ = (4 * (5 : ℝ) ^ (2 * m)) * (4 : ℝ) ^ m / 5 := by rw [period_mul_five m hm]
      _ = (4 / 5 : ℝ) * (100 : ℝ) ^ m := by
        rw [pow_mul, show (100 : ℝ) = 5 ^ 2 * 4 by norm_num, mul_pow]
        ring
  have hquo : ((10 ^ m / 4 ^ m : ℕ) : ℝ) * (4 : ℝ) ^ m ≤ (10 : ℝ) ^ m := by
    exact_mod_cast Nat.div_mul_le_self (10 ^ m) (4 ^ m)
  have hpow : (4 : ℝ) ^ m ≤ (10 : ℝ) ^ m := by
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have hB : (blockBound m : ℝ) * (4 : ℝ) ^ m ≤ 2 * (90 : ℝ) ^ m := by
    unfold blockBound
    push_cast
    calc
      _ = (9 : ℝ) ^ m * (((10 ^ m / 4 ^ m : ℕ) : ℝ) * (4 : ℝ) ^ m + (4 : ℝ) ^ m) := by ring
      _ ≤ (9 : ℝ) ^ m * ((10 : ℝ) ^ m + (10 : ℝ) ^ m) :=
        mul_le_mul_of_nonneg_left (add_le_add hquo hpow) (by positivity)
      _ = 2 * (90 : ℝ) ^ m := by rw [show (90 : ℝ) = 9 * 10 by norm_num, mul_pow]; ring
  apply (div_le_iff₀ hT).mpr
  apply (mul_le_mul_iff_left₀ hfour).mp
  calc
    _ ≤ 2 * (90 : ℝ) ^ m := hB
    _ = ((5 / 2 : ℝ) * (9 / 10 : ℝ) ^ m * (period m : ℝ)) * (4 : ℝ) ^ m := by
      rw [mul_assoc, hsc, show (90 : ℝ) = (9 / 10) * 100 by norm_num, mul_pow]
      ring

/-- The exponents whose sufficiently short decimal suffixes avoid zero in
their upper halves have natural density zero. -/
theorem candidate_density_zero :
    Tendsto (fun n : ℕ => (((Finset.range n).filter Candidate).card : ℝ) / n) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro l hl
    exact Eventually.of_forall fun _ => hl.trans_le (by positivity)
  intro ε hε
  have hεhalf : 0 < ε / 2 := by positivity
  have hlim : Tendsto (fun m : ℕ => (5 / 2 : ℝ) * (9 / 10 : ℝ) ^ m) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 9 / 10) (by norm_num : (9 / 10 : ℝ) < 1)).const_mul (5 / 2 : ℝ)
  obtain ⟨k, hk⟩ := eventually_atTop.1 ((tendsto_order.1 hlim).2 (ε / 2) hεhalf)
  let m := k + 1
  have hm : 0 < m := Nat.succ_pos _
  have hsmall : (blockBound m : ℝ) / period m < ε / 2 :=
    (blockBound_ratio_le m hm).trans_lt (hk m (Nat.le_succ k))
  let C : ℝ := 8 * (m : ℝ) + blockBound m
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt (C / (ε / 2))
  refine eventually_atTop.2 ⟨max 1 n₀, fun n hn => ?_⟩
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hT : 0 < (period m : ℝ) := by unfold period; positivity
  have hlarge : C / (ε / 2) < (n : ℝ) :=
    hn₀.trans_le (by exact_mod_cast (show n₀ ≤ n by omega))
  have hconstant : C / n < ε / 2 := by
    have h := (div_lt_iff₀ hεhalf).mp hlarge
    exact (div_lt_iff₀ hnpos).mpr (by simpa only [mul_comm] using h)
  have hdiv : ((n / period m : ℕ) : ℝ) ≤ (n : ℝ) / period m := by
    apply (le_div_iff₀ hT).mpr
    exact_mod_cast Nat.div_mul_le_self n (period m)
  have hcard : (((Finset.range n).filter Candidate).card : ℝ) ≤
      (n : ℝ) * ((blockBound m : ℝ) / period m) + C := by
    calc
      _ ≤ 8 * (m : ℝ) + (((n / period m : ℕ) : ℝ) + 1) * (blockBound m : ℝ) := by
        exact_mod_cast candidate_initial_bound m n hm
      _ ≤ 8 * (m : ℝ) + ((n : ℝ) / period m + 1) * (blockBound m : ℝ) :=
        add_le_add (le_refl _)
          (mul_le_mul_of_nonneg_right (add_le_add hdiv (le_refl 1)) (Nat.cast_nonneg _))
      _ = _ := by dsimp [C]; ring
  calc
    _ ≤ ((n : ℝ) * ((blockBound m : ℝ) / period m) + C) / n :=
      div_le_div_of_nonneg_right hcard hnpos.le
    _ = (blockBound m : ℝ) / period m + C / n := by field_simp [hnpos.ne', hT.ne']
    _ < ε := by linarith

theorem density_zero_of_subset (p : ℕ → Prop) [DecidablePred p] (hp : ∀ e, p e → Candidate e) :
    Tendsto (fun n : ℕ => (((Finset.range n).filter p).card : ℝ) / n) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro l hl
    exact Eventually.of_forall fun _ => hl.trans_le (by positivity)
  intro ε hε
  filter_upwards [(tendsto_order.1 candidate_density_zero).2 ε hε] with n hn
  have hcard : ((Finset.range n).filter p).card ≤ ((Finset.range n).filter Candidate).card :=
    Finset.card_le_card fun e h => by
      obtain ⟨h₁, h₂⟩ := Finset.mem_filter.mp h
      exact Finset.mem_filter.mpr ⟨h₁, hp e h₂⟩
  exact (div_le_div_of_nonneg_right (by exact_mod_cast hcard) (by positivity)).trans_lt hn

/-- The powers of two whose decimal expansions omit zero occupy a
set of exponents of natural density zero. -/
theorem zeroFree_density_zero :
    Tendsto (fun n : ℕ => (((Finset.range n).filter ZeroFree).card : ℝ) / n) atTop (𝓝 0) :=
  density_zero_of_subset ZeroFree (fun _ => zeroFree_candidate)

end OMA.A007377Density
namespace OMA.A007377Density

open Filter
open scoped Topology

/-- Every one of the lowest `2 * (e / 8)` decimal digits is nonzero. -/
def LowerClear (e : ℕ) : Prop :=
  ∀ i : Fin (2 * (e / 8)), 2 ^ e / 10 ^ i.val % 10 ≠ 0

instance lowerClearDecidable (e : ℕ) : Decidable (LowerClear e) := by
  unfold LowerClear
  infer_instance

theorem lowerClear_candidate {e : ℕ} (clear : LowerClear e) : Candidate e := by
  intro m
  have he : 8 * m.val ≤ e := by have := m.isLt; omega
  refine mem_goodSuffixes.mpr ⟨suffix_lt _ _, suffix_dvd _ _ he, suffix_prefix_lt _ _, ?_⟩
  intro i hi
  rw [suffix, decimal_prefix_digit hi]
  exact clear ⟨m.val + i, by have := m.isLt; omega⟩

/-- The lower decimal positions alone eliminate a set of exponents of
natural density one. -/
theorem lowerClear_density_zero :
    Tendsto (fun n : ℕ => (((Finset.range n).filter LowerClear).card : ℝ) / n) atTop (𝓝 0) :=
  density_zero_of_subset LowerClear (fun _ => lowerClear_candidate)

end OMA.A007377Density


theorem OMA.solution : OMA.R_oeis_a007377_R1_H2_R2.H1 := by
  change (∀ k : ℕ, ¬ OMA.A007377Density.LowerClear k → 0 ∈ Nat.digits 10 (2 ^ k)) ∧ _
  refine ⟨?_, OMA.A007377Density.lowerClear_density_zero⟩
  intro k hk
  classical
  unfold OMA.A007377Density.LowerClear at hk
  push_neg at hk
  obtain ⟨i, hi⟩ := hk
  exact OMA.A007377Density.lowDigit_zero_mem i hi
