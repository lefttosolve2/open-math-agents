import OMAReductions.R_oeis_a392775_R1

/-!
Halving an even modulus cancels the common factor of two in the sequence.
If the half is odd, it already distinguishes the original terms, so a least
admissible even modulus must be divisible by four. For the remaining even and
odd composite candidates, the replacement prime can be tested by divisibility
of triangular exponent gaps by the multiplicative order of the base.
-/

namespace OMA.R_oeis_a392775_R1_H1_R1

open OMA.S_oeis_a392775

private theorem triangle_strict : StrictMono (fun i : ℕ => (i + 1).choose 2) := by
  apply strictMono_nat_of_lt_succ
  intro i
  change (i + 1).choose 2 < (i + 1).succ.choose 2
  rw [Nat.choose_succ_succ (i + 1) 1, Nat.choose_one_right]
  change (i + 1).choose 2 < (i + 1) + (i + 1).choose 2
  omega

private theorem admissible_iff (c : ℤ) (n m : ℕ) :
    (∀ j ∈ Finset.Icc 1 n, ∀ k ∈ Finset.Icc 1 n,
      2 * c ^ (j * (j - 1) / 2) ≡ 2 * c ^ (k * (k - 1) / 2) [ZMOD (m : ℤ)] → j = k) ↔
      Function.Injective (fun i : Fin n => ((2 * c ^ ((i.val + 1).choose 2) : ℤ) : ZMod m)) := by
  constructor
  · intro h i j he
    have hi : i.val + 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨by omega, i.isLt⟩
    have hj : j.val + 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨by omega, j.isLt⟩
    have e := (ZMod.intCast_eq_intCast_iff _ _ m).mp he
    have eq := h _ hi _ hj (by simpa only [Nat.choose_two_right] using e)
    exact Fin.ext (Nat.add_right_cancel eq)
  · intro h j hj k hk he
    obtain ⟨hj₁, hj₂⟩ := Finset.mem_Icc.mp hj
    obtain ⟨hk₁, hk₂⟩ := Finset.mem_Icc.mp hk
    let i : Fin n := ⟨j - 1, by omega⟩
    let l : Fin n := ⟨k - 1, by omega⟩
    have ej : i.val + 1 = j := by dsimp [i]; omega
    have ek : l.val + 1 = k := by dsimp [l]; omega
    have e : ((2 * c ^ ((i.val + 1).choose 2) : ℤ) : ZMod m) =
        ((2 * c ^ ((l.val + 1).choose 2) : ℤ) : ZMod m) := by
      rw [ej, ek, Nat.choose_two_right, Nat.choose_two_right]
      exact (ZMod.intCast_eq_intCast_iff _ _ m).mpr he
    exact ej.symm.trans ((congrArg (fun x : Fin n => x.val + 1) (h e)).trans ek)

private theorem exists_admissible (c : ℤ) (n : ℕ) (hc : 1 < c.natAbs) :
    ∃ m : ℕ, 0 < m ∧
      Function.Injective (fun i : Fin n => ((2 * c ^ ((i.val + 1).choose 2) : ℤ) : ZMod m)) := by
  let B := 2 * c.natAbs ^ n.choose 2
  let m := B + B + 1
  refine ⟨m, by omega, ?_⟩
  let x := fun i : Fin n => (2 * c ^ ((i.val + 1).choose 2) : ℤ)
  have bound (i : Fin n) : (x i).natAbs ≤ B := by
    dsimp [x, B]
    rw [Int.natAbs_mul, Int.natAbs_pow]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega)
      (Nat.choose_le_choose 2 i.isLt))
  intro i j e
  change ((x i : ℤ) : ZMod m) = ((x j : ℤ) : ZMod m) at e
  have div := Int.natAbs_dvd_natAbs.mpr (Int.modEq_iff_dvd.mp
    ((ZMod.intCast_eq_intCast_iff _ _ m).mp e))
  have small := (Int.natAbs_sub_le (x j) (x i)).trans (Nat.add_le_add (bound j) (bound i))
  have same : x j = x i := by
    by_contra h
    have hpos : 0 < (x j - x i).natAbs := Nat.pos_of_ne_zero
      (Int.natAbs_ne_zero.mpr (sub_ne_zero.mpr h))
    have hle := Nat.le_of_dvd hpos div
    change m ≤ (x j - x i).natAbs at hle
    omega
  have powers : c ^ ((i.val + 1).choose 2) = c ^ ((j.val + 1).choose 2) := by
    dsimp [x] at same
    linarith
  have strict : StrictMono (fun k : ℕ => c.natAbs ^ k) := fun _ _ h => Nat.pow_lt_pow_right hc h
  have eT := strict.injective (by simpa only [Int.natAbs_pow] using congrArg Int.natAbs powers)
  exact Fin.ext (triangle_strict.injective eT)

private theorem unscaled_card {c : ℤ} {n m : ℕ} (hm : 0 < m)
    (h : Function.Injective (fun i : Fin n => (c : ZMod m) ^ ((i.val + 1).choose 2))) :
    n ≤ m := by
  let _ : NeZero m := ⟨hm.ne'⟩
  simpa only [Fintype.card_fin, ZMod.card] using Fintype.card_le_of_injective _ h

private theorem odd_scaled {c : ℤ} {n m : ℕ} (ho : Odd m)
    (h : Function.Injective (fun i : Fin n => (c : ZMod m) ^ ((i.val + 1).choose 2))) :
    Function.Injective (fun i : Fin n => ((2 * c ^ ((i.val + 1).choose 2) : ℤ) : ZMod m)) := by
  have hm : 0 < m := by obtain ⟨k, hk⟩ := ho; omega
  have gcd : (m : ℤ).gcd 2 = 1 := by
    exact (Int.gcd_natCast_natCast m 2).trans (Nat.coprime_two_right.mpr ho)
  intro i j eq
  have eq' := (ZMod.intCast_eq_intCast_iff _ _ m).mp eq
  have e := Int.ModEq.cancel_left_div_gcd (by exact_mod_cast hm) eq'
  rw [gcd, Nat.cast_one, Int.ediv_one] at e
  apply h
  simpa only [Int.cast_pow] using (ZMod.intCast_eq_intCast_iff _ _ m).mpr e

private theorem prime_scaled {c : ℤ} {n p : ℕ} (hp : p.Prime) (hodd : 2 < p)
    (hc : (c : ZMod p) ≠ 0)
    (hg : ∀ i j : Fin n, i < j → ¬ orderOf (c : ZMod p) ∣
      (j.val + 1).choose 2 - (i.val + 1).choose 2) :
    Function.Injective (fun i : Fin n => ((2 * c ^ ((i.val + 1).choose 2) : ℤ) : ZMod p)) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have htwo : (2 : ZMod p) ≠ 0 := fun e =>
    (not_le_of_gt hodd) (Nat.le_of_dvd (by decide)
      ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa only [Nat.cast_ofNat] using e)))
  have ordered (i j : Fin n) (hij : i < j)
      (eq : ((2 * c ^ ((i.val + 1).choose 2) : ℤ) : ZMod p) =
        ((2 * c ^ ((j.val + 1).choose 2) : ℤ) : ZMod p)) : False := by
    push_cast at eq
    have ep := mul_left_cancel₀ htwo eq
    have ht := (triangle_strict (show i.val < j.val from hij)).le
    have eg : (c : ZMod p) ^ ((j.val + 1).choose 2 - (i.val + 1).choose 2) = 1 := by
      apply mul_left_cancel₀ (pow_ne_zero ((i.val + 1).choose 2) hc)
      rw [← pow_add, Nat.add_sub_of_le ht, mul_one, ep]
    exact hg i j hij (orderOf_dvd_iff_pow_eq_one.mpr eg)
  intro i j eq
  rcases lt_trichotomy i j with h | h | h
  · exact (ordered i j h eq).elim
  · exact h
  · exact (ordered j i h eq.symm).elim

/-- A distinguishing even half-modulus admits a smaller odd prime replacement. -/
def H1 : Prop :=
  ∀ c : ℤ, (c ≡ 3 [ZMOD 8] ∨ c ≡ -3 [ZMOD 8]) →
    ∀ n q : ℕ, 0 < n → c.natAbs ≤ n → n ≤ q → Even q →
      Function.Injective (fun i : Fin n => (c : ZMod q) ^ ((i.val + 1).choose 2)) →
      ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p < 2 * q ∧ (c : ZMod p) ≠ 0 ∧
        ∀ i j : Fin n, i < j → ¬ orderOf (c : ZMod p) ∣
          (j.val + 1).choose 2 - (i.val + 1).choose 2

/-- An odd composite distinguishing modulus admits a smaller odd prime replacement. -/
def H2 : Prop :=
  ∀ c : ℤ, (c ≡ 3 [ZMOD 8] ∨ c ≡ -3 [ZMOD 8]) →
    ∀ n m : ℕ, 0 < n → c.natAbs ≤ n → n ≤ m → Odd m → ¬ m.Prime →
      Function.Injective (fun i : Fin n => (c : ZMod m) ^ ((i.val + 1).choose 2)) →
      ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p < m ∧ (c : ZMod p) ≠ 0 ∧
        ∀ i j : Fin n, i < j → ¬ orderOf (c : ZMod p) ∣
          (j.val + 1).choose 2 - (i.val + 1).choose 2

theorem main : H1 → H2 → OMA.R_oeis_a392775_R1.H1 := by
  intro h₁ h₂ c hc n hn hcn
  have hc' : 1 < c.natAbs := by
    rcases hc with h | h <;> unfold Int.ModEq at h <;> omega
  let candidates : Set ℕ := {m | 0 < m ∧ ∀ j ∈ Finset.Icc 1 n, ∀ k ∈ Finset.Icc 1 n,
    2 * c ^ (j * (j - 1) / 2) ≡ 2 * c ^ (k * (k - 1) / 2) [ZMOD (m : ℤ)] → j = k}
  let m := leastModulus c n
  have specifies (d : ℕ) : d ∈ candidates ↔ 0 < d ∧
      Function.Injective (fun i : Fin n => ((2 * c ^ ((i.val + 1).choose 2) : ℤ) : ZMod d)) :=
    and_congr_right (fun _ => admissible_iff c n d)
  have nonempty : candidates.Nonempty := by
    obtain ⟨d, hd, inj⟩ := exists_admissible c n hc'
    exact ⟨d, (specifies d).mpr ⟨hd, inj⟩⟩
  have minimal (d : ℕ) (hd : 0 < d)
      (inj : Function.Injective (fun i : Fin n => ((2 * c ^ ((i.val + 1).choose 2) : ℤ) : ZMod d))) :
      m ≤ d := Nat.sInf_le ((specifies d).mpr ⟨hd, inj⟩)
  obtain ⟨hm, hinj⟩ := (specifies m).mp (Nat.sInf_mem nonempty)
  have smaller_impossible (p : ℕ) (hp : p.Prime) (hodd : 2 < p) (hlt : p < m)
      (hnz : (c : ZMod p) ≠ 0)
      (hg : ∀ i j : Fin n, i < j → ¬ orderOf (c : ZMod p) ∣
        (j.val + 1).choose 2 - (i.val + 1).choose 2) : False :=
    (not_le_of_gt hlt) (minimal p hp.pos (prime_scaled hp hodd hnz hg))
  change m.Prime
  by_contra hnp
  by_cases he : Even m
  · obtain ⟨q, hq⟩ := even_iff_two_dvd.mp he
    have hqpos : 0 < q := by omega
    have inj : Function.Injective (fun i : Fin n => (c : ZMod q) ^ ((i.val + 1).choose 2)) := by
      intro i j e
      have e' : c ^ ((i.val + 1).choose 2) ≡ c ^ ((j.val + 1).choose 2) [ZMOD (q : ℤ)] :=
        (ZMod.intCast_eq_intCast_iff _ _ q).mp (by simpa only [Int.cast_pow] using e)
      apply hinj
      apply (ZMod.intCast_eq_intCast_iff _ _ m).mpr
      simpa only [hq, Nat.cast_mul, Nat.cast_ofNat] using e'.mul_left' (c := (2 : ℤ))
    by_cases hqe : Even q
    · obtain ⟨p, hp, hp2, hpm, hnz, hg⟩ := h₁ c hc n q hn hcn (unscaled_card hqpos inj) hqe inj
      exact smaller_impossible p hp hp2 (hpm.trans_le hq.ge) hnz hg
    · have hqo : Odd q := Nat.odd_iff.mpr (by rw [Nat.even_iff] at hqe; omega)
      have hle := minimal q hqpos (odd_scaled hqo inj)
      omega
  · have hmo : Odd m := Nat.odd_iff.mpr (by rw [Nat.even_iff] at he; omega)
    have inj : Function.Injective (fun i : Fin n => (c : ZMod m) ^ ((i.val + 1).choose 2)) := by
      intro i j e
      have e' : c ^ ((i.val + 1).choose 2) ≡ c ^ ((j.val + 1).choose 2) [ZMOD (m : ℤ)] :=
        (ZMod.intCast_eq_intCast_iff _ _ m).mp (by simpa only [Int.cast_pow] using e)
      exact hinj ((ZMod.intCast_eq_intCast_iff _ _ m).mpr (e'.mul_left 2))
    obtain ⟨p, hp, hp2, hpm, hnz, hg⟩ := h₂ c hc n m hn hcn (unscaled_card hm inj) hmo hnp inj
    exact smaller_impossible p hp hp2 hpm hnz hg

end OMA.R_oeis_a392775_R1_H1_R1
