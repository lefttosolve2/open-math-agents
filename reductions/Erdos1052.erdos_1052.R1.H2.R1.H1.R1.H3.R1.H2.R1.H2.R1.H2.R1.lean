import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1
import Mathlib

/-!
# Mod-24 quadratic-reciprocity structure and witness-tower decoupling

For `padicValNat 2 n % 8 = 3` and `orderOf (-2 : ZMod r) = p ^ k` with `p, r ≡ 2 (mod 3)`,
we prove unconditionally:
1. `order_dvd_and_mod24`: `IsSquare (-2 : ZMod r)`, forcing `r % 24 = 11 ∨ r % 24 = 17` and
   `2 * orderOf (-2 : ZMod r) ∣ r - 1` as well as `r ∣ 2 ^ orderOf (-2 : ZMod r) + 1`.
2. `exp_mod24`: `padicValNat 2 n % 24 = 11 ∨ padicValNat 2 n % 24 = 19`.
3. `witness_tower`: when `k ≥ 1`, `p ^ k ∣ padicValNat 2 n` yields a `k`-element subset
   `T ⊆ S` of repeated witnesses `q_j` (`j < k`) with `orderOf (-2 : ZMod q_j) = p ^ (j + 1)`,
   and in particular an order-`p` primitive witness at `j = 0`.

This decouples the uniform bound `p ^ k ≤ B` into:
- `H1`: uniform bound on the base prime `p ≡ 5 (mod 6)` via its primitive order-`p` witness;
- `H2`: uniform bound on the exponent `k` for each fixed prime `p ≡ 5 (mod 6)` equipped with
  the full `k`-element witness tower `T ⊆ S`.

-- Credit: @AndreaCicca, using `branch_odd` and `primitiveWitness` from ancestor reductions
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1

open scoped Classical
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (branch_odd)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1 (primitiveWitness)

private lemma order_dvd_and_mod24 {a r : ℕ} (ha : Odd a) (hr : r.Prime) (hr3 : r % 3 = 2)
    (hseed : r ∣ 2 ^ a + 1) :
    let m := orderOf (-2 : ZMod r)
    r ≠ 2 ∧ m ∣ a ∧ Odd m ∧ 2 * m ∣ r - 1 ∧ 2 * m + 1 ≤ r ∧
      r ∣ 2 ^ m + 1 ∧ (r % 24 = 11 ∨ r % 24 = 17) := by
  have hr2 : r ≠ 2 := by
    rintro rfl
    have hpow : 2 ∣ 2 ^ a := dvd_pow_self 2 ha.pos.ne'
    exact (by decide : ¬ (2 : ℕ) ∣ 1) ((Nat.dvd_add_iff_right hpow).mpr hseed)
  have : Fact r.Prime := ⟨hr⟩
  have htwo : (-2 : ZMod r) ≠ 0 := by
    intro hz
    have hz2 : ((2 : ℕ) : ZMod r) = 0 := by
      push_cast
      linear_combination -hz
    have hdiv : r ∣ 2 := (ZMod.natCast_eq_zero_iff 2 r).mp hz2
    exact hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp hdiv)
  have hza : ((2 ^ a + 1 : ℕ) : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hseed
  push_cast at hza
  have hpow : (-2 : ZMod r) ^ a = 1 := by
    rw [ha.neg_pow]
    linear_combination -hza
  set m := orderOf (-2 : ZMod r)
  have hm_dvd : m ∣ a := orderOf_dvd_of_pow_eq_one hpow
  have hm_odd : Odd m := ha.of_dvd_nat hm_dvd
  have h2m : 2 * m ∣ r - 1 := by
    have hcop : Nat.Coprime 2 m := Nat.prime_two.coprime_iff_not_dvd.mpr hm_odd.not_two_dvd_nat
    have hrodd : r % 2 = 1 := hr.mod_two_eq_one_iff_ne_two.mpr hr2
    have h2 : 2 ∣ r - 1 := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
    exact hcop.mul_dvd_of_dvd_of_dvd h2 (ZMod.orderOf_dvd_card_sub_one htwo)
  have hm_le : 2 * m + 1 ≤ r := by
    have hrmin := hr.two_le
    have hle := Nat.le_of_dvd (by omega : 0 < r - 1) h2m
    omega
  have hr_dvd_m : r ∣ 2 ^ m + 1 := by
    have hpow_m : (-2 : ZMod r) ^ m = 1 := pow_orderOf_eq_one (-2 : ZMod r)
    rw [hm_odd.neg_pow] at hpow_m
    apply (ZMod.natCast_eq_zero_iff (2 ^ m + 1) r).mp
    push_cast
    linear_combination -hpow_m
  have hmod24 : r % 24 = 11 ∨ r % 24 = 17 := by
    obtain ⟨t, ht⟩ := hm_odd
    have hsq : IsSquare (-2 : ZMod r) := by
      refine ⟨(-2 : ZMod r) ^ (t + 1), ?_⟩
      calc (-2 : ZMod r) = 1 * (-2 : ZMod r) := (one_mul _).symm
        _ = (-2 : ZMod r) ^ m * (-2 : ZMod r) := by rw [pow_orderOf_eq_one (-2 : ZMod r)]
        _ = (-2 : ZMod r) ^ (2 * t + 1) * (-2 : ZMod r) := by rw [ht]
        _ = (-2 : ZMod r) ^ (t + 1) * (-2 : ZMod r) ^ (t + 1) := by ring
    have hmod8 := (ZMod.exists_sq_eq_neg_two_iff hr2).mp hsq
    have hlt : r % 24 < 24 := Nat.mod_lt r (by decide)
    have h8 : r % 8 = (r % 24) % 8 := (Nat.mod_mod_of_dvd r (by decide : 8 ∣ 24)).symm
    have h3 : r % 3 = (r % 24) % 3 := (Nat.mod_mod_of_dvd r (by decide : 3 ∣ 24)).symm
    omega
  exact ⟨hr2, hm_dvd, hm_odd, h2m, hm_le, hr_dvd_m, hmod24⟩

private lemma exp_mod24 {a : ℕ} (ha8 : a % 8 = 3) (ha3 : a % 3 ≠ 0) :
    a % 24 = 11 ∨ a % 24 = 19 := by
  have hlt : a % 24 < 24 := Nat.mod_lt a (by decide)
  have h8 : a % 8 = (a % 24) % 8 := (Nat.mod_mod_of_dvd a (by decide : 8 ∣ 24)).symm
  have h3 : a % 3 = (a % 24) % 3 := (Nat.mod_mod_of_dvd a (by decide : 3 ∣ 24)).symm
  omega

private lemma prime_five_le_and_mod6 {p a : ℕ} (hp : p.Prime) (hp3 : p % 3 = 2)
    (ha : Odd a) (hdvd : p ∣ a) : 5 ≤ p ∧ p % 6 = 5 := by
  have hp_odd : Odd p := ha.of_dvd_nat hdvd
  have hp2 : p % 2 = 1 := Nat.odd_iff.mp hp_odd
  have hlt : p % 6 < 6 := Nat.mod_lt p (by decide)
  have hm2 : p % 2 = (p % 6) % 2 := (Nat.mod_mod_of_dvd p (by decide : 2 ∣ 6)).symm
  have hm3 : p % 3 = (p % 6) % 3 := (Nat.mod_mod_of_dvd p (by decide : 3 ∣ 6)).symm
  have hp2le := hp.two_le
  omega

private lemma witness_tower {n p k : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n)
    (h3 : n.factorization 3 = 1) (ha : padicValNat 2 n % 2 = 1)
    (hp : p.Prime) (hp3 : p % 3 = 2) (hk : 1 ≤ k) (hpk : p ^ k ∣ padicValNat 2 n) :
    ∃ T : Finset ℕ, T ⊆ S ∧ T.card = k ∧
      (∀ q ∈ T, (q % 24 = 11 ∨ q % 24 = 17) ∧ n.factorization q % 2 = 0 ∧
        q ∣ 2 ^ padicValNat 2 n + 1) ∧
      (∀ j < k, ∃ q ∈ T, orderOf (-2 : ZMod q) = p ^ (j + 1) ∧
        q ∣ 2 ^ (p ^ (j + 1)) + 1 ∧ 2 * p ^ (j + 1) ∣ q - 1) := by
  have hbr := branch_odd hn hS h3 ha
  have simple := hbr.2.1
  have heven := hbr.2.2.1
  have ha_odd : Odd (padicValNat 2 n) := Nat.odd_iff.mpr ha
  have wit : ∀ j : ℕ, j < k →
      ∃ q ∈ S, q % 3 = 2 ∧ q ∣ 2 ^ padicValNat 2 n + 1 ∧ orderOf (-2 : ZMod q) = p ^ (j + 1) := by
    intro j hj
    exact primitiveWitness hn hS simple ha_odd hp hp3 ((Nat.pow_dvd_pow p hj).trans hpk)
  have ord_congr : ∀ {x y : ℕ}, x = y → orderOf (-2 : ZMod x) = orderOf (-2 : ZMod y) := by
    intro x y h
    subst h
    rfl
  let w : ℕ → ℕ := fun j => if hj : j < k then (wit j hj).choose else 0
  have hw_spec : ∀ j : ℕ, ∀ hj : j < k,
      w j ∈ S ∧ w j % 3 = 2 ∧ w j ∣ 2 ^ padicValNat 2 n + 1 ∧
        orderOf (-2 : ZMod (w j)) = p ^ (j + 1) := by
    intro j hj
    have hweq : w j = (wit j hj).choose := dif_pos hj
    have hcs := (wit j hj).choose_spec
    exact ⟨hweq.symm ▸ hcs.1, hweq.symm ▸ hcs.2.1, hweq.symm ▸ hcs.2.2.1,
      (ord_congr hweq).trans hcs.2.2.2⟩
  let T := (Finset.range k).image w
  have hinj : Set.InjOn w (Finset.range k : Set ℕ) := by
    intro j₁ hj₁ j₂ hj₂ heq
    have h₁ := Finset.mem_range.mp hj₁
    have h₂ := Finset.mem_range.mp hj₂
    have hord₁ := (hw_spec j₁ h₁).2.2.2
    have hord₂ := (hw_spec j₂ h₂).2.2.2
    have hpow_eq : p ^ (j₁ + 1) = p ^ (j₂ + 1) := by
      calc p ^ (j₁ + 1) = orderOf (-2 : ZMod (w j₁)) := hord₁.symm
        _ = orderOf (-2 : ZMod (w j₂)) := ord_congr heq
        _ = p ^ (j₂ + 1) := hord₂
    have := Nat.pow_right_injective hp.two_le hpow_eq
    omega
  refine ⟨T, ?_, ?_, ?_, ?_⟩
  · intro q hq
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hq
    exact (hw_spec j (Finset.mem_range.mp hj)).1
  · rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  · intro q hq
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hq
    have hs := hw_spec j (Finset.mem_range.mp hj)
    have hqp := ((hS (w j)).mp hs.1).1
    have hord := order_dvd_and_mod24 ha_odd hqp hs.2.1 hs.2.2.1
    exact ⟨hord.2.2.2.2.2.2, heven (w j) hs.1 hs.2.1, hs.2.2.1⟩
  · intro j hj
    have hs := hw_spec j hj
    have hqp := ((hS (w j)).mp hs.1).1
    have hord := order_dvd_and_mod24 ha_odd hqp hs.2.1 hs.2.2.1
    refine ⟨w j, Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩, hs.2.2.2, ?_, ?_⟩
    · simpa only [hs.2.2.2] using hord.2.2.2.2.2.1
    · simpa only [hs.2.2.2] using hord.2.2.2.1

/-- Uniform upper bound on the base prime `p ≡ 5 (mod 6)` via its primitive order-`p` witness in `S`. -/
def H1 : Prop :=
  ∃ P : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    n.factorization 3 = 1 →
    (padicValNat 2 n % 24 = 11 ∨ padicValNat 2 n % 24 = 19) →
    2 ^ padicValNat 2 n ≡ 8 [MOD 17] →
    ∀ p : ℕ, p.Prime → 5 ≤ p → p % 6 = 5 → p ∣ padicValNat 2 n →
    ∀ r ∈ S, (r % 24 = 11 ∨ r % 24 = 17) → n.factorization r % 2 = 0 →
    r ∣ 2 ^ p + 1 → r ∣ 2 ^ padicValNat 2 n + 1 →
    orderOf (-2 : ZMod r) = p → 2 * p ∣ r - 1 → p ≤ P

/-- For each fixed prime `p ≡ 5 (mod 6)`, uniform upper bound on the exponent `k` with the `k`-element witness tower `T ⊆ S`. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 5 ≤ p → p % 6 = 5 →
    ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
      ∀ S : Finset ℕ, (∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n) → 2 ≤ S.card →
      ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
        ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
      n.factorization 3 = 1 →
      (padicValNat 2 n % 24 = 11 ∨ padicValNat 2 n % 24 = 19) →
      2 ^ padicValNat 2 n ≡ 8 [MOD 17] →
      ∀ k : ℕ, 1 ≤ k → p ^ k ∣ padicValNat 2 n →
      ∀ r ∈ S, (r % 24 = 11 ∨ r % 24 = 17) → n.factorization r % 2 = 0 →
      r ∣ 2 ^ (p ^ k) + 1 → r ∣ 2 ^ padicValNat 2 n + 1 →
      orderOf (-2 : ZMod r) = p ^ k → 2 * p ^ k ∣ r - 1 →
      ∀ T : Finset ℕ, T ⊆ S → T.card = k →
      (∀ q ∈ T, (q % 24 = 11 ∨ q % 24 = 17) ∧ n.factorization q % 2 = 0 ∧
        q ∣ 2 ^ padicValNat 2 n + 1) →
      (∀ j < k, ∃ q ∈ T, orderOf (-2 : ZMod q) = p ^ (j + 1) ∧
        q ∣ 2 ^ (p ^ (j + 1)) + 1 ∧ 2 * p ^ (j + 1) ∣ q - 1) →
      k ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
  rintro ⟨P, hP⟩ h2
  let primesP := (Finset.range (P + 1)).filter (fun p => p.Prime ∧ 5 ≤ p ∧ p % 6 = 5)
  let Kof : ℕ → ℕ := fun p =>
    if hp : p.Prime ∧ 5 ≤ p ∧ p % 6 = 5 then (h2 p hp.1 hp.2.1 hp.2.2).choose else 0
  let Kmax := primesP.sup Kof
  refine ⟨max 1 (P ^ Kmax), ?_⟩
  intro n hn S hS hcard hbad h3 ha_odd ha8 ha17 r hrS hr3 hrseed p k hp hp3 hord
  cases k with
  | zero =>
    rw [pow_zero]
    exact le_max_left 1 (P ^ Kmax)
  | succ m =>
    have hbr := branch_odd hn hS h3 ha_odd
    have ha24 := exp_mod24 ha8 hbr.1
    have hrp := ((hS r).mp hrS).1
    have ha_odd_nat : Odd (padicValNat 2 n) := Nat.odd_iff.mpr ha_odd
    have hord_info := order_dvd_and_mod24 ha_odd_nat hrp hr3 hrseed
    have hpk_dvd : p ^ (m + 1) ∣ padicValNat 2 n := hord ▸ hord_info.2.1
    have hp_dvd : p ∣ padicValNat 2 n := (dvd_pow_self p (Nat.succ_ne_zero m)).trans hpk_dvd
    have hp_5_6 := prime_five_le_and_mod6 hp hp3 ha_odd_nat hp_dvd
    obtain ⟨T, hTS, hTcard, hTprops, hTlevels⟩ :=
      witness_tower hn hS h3 ha_odd hp hp3 (by omega : 1 ≤ m + 1) hpk_dvd
    obtain ⟨r₁, hr₁T, hord₁, hseed₁, h2p_r₁⟩ := hTlevels 0 (by omega)
    rw [zero_add, pow_one] at hord₁ hseed₁ h2p_r₁
    have hr₁S : r₁ ∈ S := hTS hr₁T
    have hr₁props := hTprops r₁ hr₁T
    have hp_le_P : p ≤ P := hP n hn S hS hcard hbad h3 ha24 ha17 p hp hp_5_6.1 hp_5_6.2 hp_dvd
      r₁ hr₁S hr₁props.1 hr₁props.2.1 hseed₁ hr₁props.2.2 hord₁ h2p_r₁
    have hk_le_Kp : m + 1 ≤ (h2 p hp hp_5_6.1 hp_5_6.2).choose := by
      have hr_even : n.factorization r % 2 = 0 := hbr.2.2.1 r hrS hr3
      have hspec := (h2 p hp hp_5_6.1 hp_5_6.2).choose_spec
      refine hspec n hn S hS hcard hbad h3 ha24 ha17 (m + 1) (by omega) hpk_dvd r hrS
        hord_info.2.2.2.2.2.2 hr_even ?_ hrseed hord ?_ T hTS hTcard hTprops hTlevels
      · simpa only [hord] using hord_info.2.2.2.2.2.1
      · simpa only [hord] using hord_info.2.2.2.1
    have hp_mem : p ∈ primesP :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp, hp_5_6.1, hp_5_6.2⟩
    have hKp_le_max : (h2 p hp hp_5_6.1 hp_5_6.2).choose ≤ Kmax := by
      have hle : Kof p ≤ Kmax := Finset.le_sup hp_mem
      simpa only [Kof, dif_pos (And.intro hp hp_5_6)] using hle
    have hPpos : 0 < P := by omega
    have hpow_le : p ^ (m + 1) ≤ P ^ Kmax :=
      (Nat.pow_le_pow_left hp_le_P (m + 1)).trans (Nat.pow_le_pow_right hPpos (hk_le_Kp.trans hKp_le_max))
    exact hpow_le.trans (le_max_right 1 (P ^ Kmax))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1
