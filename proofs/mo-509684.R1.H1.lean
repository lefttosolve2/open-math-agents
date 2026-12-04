import OMAReductions.R_mo_509684_R1
import Mathlib

-- Step mo-509684.R1.H1: hypothesis H1 of reduction mo-509684.R1
-- Credit: @ehsanmok

/-!
Lucas semiprime formula. For primes q < p, `q * p` divides `C(q*p, k)` iff both primes do.
By Lucas, the number of k with a prime r not dividing `C(m, k)` is the product of
(base-r digit + 1) over the digits of m (Fine), giving q + 1 values for p and the digit
product for q; their intersection is exactly {0, q*p}. Inclusion-exclusion finishes.
-/

namespace OMA.P_mo_509684_R1_H1

open Finset

/-- Lucas step, divisibility form. -/
lemma lucas_dvd_iff {r n k : ℕ} (hr : r.Prime) :
    r ∣ n.choose k ↔ r ∣ (n % r).choose (k % r) * (n / r).choose (k / r) := by
  have := Fact.mk hr
  have h : n.choose k % r = ((n % r).choose (k % r) * (n / r).choose (k / r)) % r :=
    Choose.choose_modEq_choose_mod_mul_choose_div_nat
  rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero, h]

/-- For `a < r` prime, `r ∣ a.choose b` iff `a < b`. -/
lemma dvd_choose_small_iff {r a b : ℕ} (hr : r.Prime) (ha : a < r) :
    r ∣ a.choose b ↔ a < b := by
  constructor
  · intro h
    by_contra hle
    push Not at hle
    have he := Nat.choose_mul_factorial_mul_factorial hle
    have hd : r ∣ a.factorial := by
      rw [← he]
      exact Dvd.dvd.mul_right (Dvd.dvd.mul_right h _) _
    rw [hr.dvd_factorial] at hd
    omega
  · intro h
    rw [Nat.choose_eq_zero_of_lt h]
    exact dvd_zero r

lemma nondvd_iff {r m k : ℕ} (hr : r.Prime) :
    ¬ r ∣ m.choose k ↔ k % r ≤ m % r ∧ ¬ r ∣ (m / r).choose (k / r) := by
  rw [lucas_dvd_iff hr, hr.dvd_mul, not_or,
    dvd_choose_small_iff hr (Nat.mod_lt _ hr.pos), not_lt]

/-- Fine's count: the number of `k ≤ m` with `q ∤ m.choose k`. -/
lemma card_nondvd (q : ℕ) (hq : q.Prime) (m : ℕ) :
    ((range (m + 1)).filter (fun k => ¬ q ∣ m.choose k)).card =
      ((Nat.digits q m).map (· + 1)).prod := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [zero_add, range_one, filter_singleton, Nat.choose_zero_right, if_pos hq.not_dvd_one,
      card_singleton, Nat.digits_zero]
    rfl
  · have hq1 := hq.one_lt
    have hqpos := hq.pos
    rw [Nat.digits_def' hq1 hm, List.map_cons, List.prod_cons,
      ← ih (m / q) (Nat.div_lt_self hm hq1), ← Finset.card_range (m % q + 1),
      ← Finset.card_product]
    apply Finset.card_nbij' (fun k => (k % q, k / q)) (fun x => x.1 + q * x.2)
    · intro k hk
      simp only [coe_filter, mem_range, Set.mem_ofPred_eq, coe_product, coe_range,
        Set.mem_prod, Set.mem_Iio] at hk ⊢
      rw [nondvd_iff hq] at hk
      refine ⟨by omega, ?_, hk.2.2⟩
      by_contra hlt
      exact hk.2.2 (by rw [Nat.choose_eq_zero_of_lt (by omega)]; exact dvd_zero q)
    · intro x hx
      obtain ⟨a, j⟩ := x
      simp only [coe_filter, mem_range, Set.mem_ofPred_eq, coe_product, coe_range,
        Set.mem_prod, Set.mem_Iio] at hx ⊢
      have haq : a < q := lt_of_lt_of_le hx.1 (Nat.mod_lt m hqpos)
      have hmod : (a + q * j) % q = a := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt haq]
      have hdiv : (a + q * j) / q = j := by
        rw [Nat.add_mul_div_left _ _ hqpos, Nat.div_eq_of_lt haq, zero_add]
      have hmd := Nat.mod_add_div m q
      have hle : q * j ≤ q * (m / q) := Nat.mul_le_mul_left q (by omega)
      refine ⟨by omega, ?_⟩
      rw [nondvd_iff hq, hmod, hdiv]
      exact ⟨by omega, hx.2.2⟩
    · intro k _
      exact Nat.mod_add_div k q
    · intro x hx
      obtain ⟨a, j⟩ := x
      simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio, coe_filter, mem_range,
        Set.mem_ofPred_eq] at hx
      have haq : a < q := lt_of_lt_of_le hx.1 (Nat.mod_lt m hqpos)
      simp only [Prod.mk.injEq]
      refine ⟨by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt haq], ?_⟩
      rw [Nat.add_mul_div_left _ _ hqpos, Nat.div_eq_of_lt haq, zero_add]

/-- If `r ∣ m` and `r ∤ m.choose k` then `r ∣ k`. -/
lemma dvd_of_nondvd {r m k : ℕ} (hr : r.Prime) (hm : r ∣ m) (h : ¬ r ∣ m.choose k) :
    r ∣ k := by
  rw [nondvd_iff hr, Nat.mod_eq_zero_of_dvd hm] at h
  exact Nat.dvd_of_mod_eq_zero (by omega)

end OMA.P_mo_509684_R1_H1

open Finset OMA.P_mo_509684_R1_H1 in
theorem OMA.solution : OMA.R_mo_509684_R1.H1 := by
  intro q p hq hp hqp
  unfold OMA.S_mo_509684.divisibleCount
  have hcop : Nat.Coprime q p := (Nat.coprime_primes hq hp).mpr hqp.ne
  have hA : ((range (q * p + 1)).filter (fun k => ¬ p ∣ (q * p).choose k)).card = q + 1 := by
    rw [card_nondvd p hp, Nat.digits_def' hp.one_lt (Nat.mul_pos hq.pos hp.pos),
      Nat.mul_mod_left, Nat.mul_div_cancel _ hp.pos, Nat.digits_def' hp.one_lt hq.pos,
      Nat.mod_eq_of_lt hqp, Nat.div_eq_of_lt hqp, Nat.digits_zero]
    simp
  have hB : ((range (q * p + 1)).filter (fun k => ¬ q ∣ (q * p).choose k)).card =
      ((Nat.digits q p).map (· + 1)).prod := by
    rw [card_nondvd q hq, Nat.digits_def' hq.one_lt (Nat.mul_pos hq.pos hp.pos),
      Nat.mul_mod_right, Nat.mul_div_cancel_left _ hq.pos]
    simp
  have hAB : ((range (q * p + 1)).filter (fun k => ¬ p ∣ (q * p).choose k)) ∩
      ((range (q * p + 1)).filter (fun k => ¬ q ∣ (q * p).choose k)) = {0, q * p} := by
    ext k
    simp only [mem_inter, mem_filter, mem_range, mem_insert, mem_singleton]
    constructor
    · rintro ⟨⟨hk, h1⟩, -, h2⟩
      have hpk := dvd_of_nondvd hp (dvd_mul_left p q) h1
      have hqk := dvd_of_nondvd hq (dvd_mul_right q p) h2
      obtain ⟨c, rfl⟩ := hcop.mul_dvd_of_dvd_of_dvd hqk hpk
      have hpos : 0 < q * p := Nat.mul_pos hq.pos hp.pos
      have hc : c ≤ 1 := by
        by_contra hc
        push Not at hc
        have : q * p * 2 ≤ q * p * c := Nat.mul_le_mul_left _ hc
        omega
      interval_cases c <;> simp
    · rintro (rfl | rfl) <;> simp [hp.not_dvd_one, hq.not_dvd_one]
  have hcard2 : (((range (q * p + 1)).filter (fun k => ¬ p ∣ (q * p).choose k)) ∩
      ((range (q * p + 1)).filter (fun k => ¬ q ∣ (q * p).choose k))).card = 2 := by
    rw [hAB, card_pair]
    exact (Nat.mul_pos hq.pos hp.pos).ne
  have hneg : (range (q * p + 1)).filter (fun k => ¬ q * p ∣ (q * p).choose k) =
      ((range (q * p + 1)).filter (fun k => ¬ p ∣ (q * p).choose k)) ∪
      ((range (q * p + 1)).filter (fun k => ¬ q ∣ (q * p).choose k)) := by
    ext k
    simp only [mem_filter, mem_union]
    constructor
    · rintro ⟨hk, h⟩
      by_cases h1 : p ∣ (q * p).choose k
      · by_cases h2 : q ∣ (q * p).choose k
        · exact absurd (hcop.mul_dvd_of_dvd_of_dvd h2 h1) h
        · exact Or.inr ⟨hk, h2⟩
      · exact Or.inl ⟨hk, h1⟩
    · rintro (⟨hk, h⟩ | ⟨hk, h⟩)
      · exact ⟨hk, fun hd => h (dvd_trans (dvd_mul_left p q) hd)⟩
      · exact ⟨hk, fun hd => h (dvd_trans (dvd_mul_right q p) hd)⟩
  have hU := card_union_add_card_inter
    ((range (q * p + 1)).filter (fun k => ¬ p ∣ (q * p).choose k))
    ((range (q * p + 1)).filter (fun k => ¬ q ∣ (q * p).choose k))
  have hsplit := card_filter_add_card_filter_not (s := range (q * p + 1))
    (fun k => q * p ∣ (q * p).choose k)
  rw [hneg, card_range] at hsplit
  rw [hA, hB, hcard2] at hU
  omega
