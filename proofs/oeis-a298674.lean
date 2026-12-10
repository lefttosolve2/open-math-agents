import OMAStatements.S_oeis_a298674

open OMA.S_oeis_a298674

namespace OMA.P_oeis_a298674

open Finset

lemma range_shift (f : ℕ → ℤ) (k : ℕ)
    (hp : ∀ n, f (n + k) = f n) (t : ℕ) :
    (∑ n ∈ range k, f (n + t)) = ∑ n ∈ range k, f n := by
  induction t with
  | zero => simp
  | succ t ih =>
    have h1 := sum_range_succ (fun n => f (n + t)) k
    have h2 := sum_range_succ' (fun n => f (n + t)) k
    rw [h1] at h2
    have hh : f (k + t) = f t := by
      rw [Nat.add_comm, hp]
    rw [hh] at h2
    rw [← ih]
    apply add_right_cancel (b := f t)
    simpa only [Nat.add_assoc, Nat.add_comm 1 t, Nat.succ_eq_add_one, Nat.zero_add] using h2.symm

lemma interval_shift (f : ℕ → ℤ) (k : ℕ)
    (hp : ∀ n, f (n + k) = f n) (t : ℕ) :
    (∑ n ∈ Icc 1 k, f (n + t)) = ∑ n ∈ Icc 1 k, f n := by
  rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range, sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel]
  simpa only [Nat.add_assoc] using
    range_shift (fun n => f (1+n)) k (fun n => by
      simpa only [Nat.add_assoc] using hp (1+n)) t

noncomputable def term (a b h n : ℕ) : ℤ :=
  (if a ∣ n then (a : ℤ) * ArithmeticFunction.moebius a else 0) *
    (if b ∣ n + h then (b : ℤ) * ArithmeticFunction.moebius b else 0)

lemma term_period (a b h k : ℕ) (ha : a ∣ k) (hb : b ∣ k) (n : ℕ) :
    term a b h (n+k) = term a b h n := by
  unfold term
  rw [show n + k + h = n + h + k by omega]
  simp only [← Nat.dvd_add_iff_left ha, ← Nat.dvd_add_iff_left hb]

lemma term_zero (a b h : ℕ) (hg : ¬a.gcd b ∣ h) (n : ℕ) :
    term a b h n = 0 := by
  unfold term
  by_cases ha : a ∣ n
  · by_cases hb : b ∣ n+h
    · exact (hg ((Nat.dvd_add_iff_right ((Nat.gcd_dvd_left a b).trans ha)).mpr
        ((Nat.gcd_dvd_right a b).trans hb))).elim
    · simp [hb]
  · simp [ha]

lemma term_sum (a b h k e : ℕ) (ha : a ∣ k) (hb : b ∣ k) (he : e ≠ 0) :
    (∑ n ∈ Icc 1 k, term a b (h^e) n) = ∑ n ∈ Icc 1 k, term a b h n := by
  by_cases hs : Squarefree a
  · have hsg : Squarefree (a.gcd b) := hs.squarefree_of_dvd (Nat.gcd_dvd_left a b)
    by_cases hg : a.gcd b ∣ h
    · have hg' : a.gcd b ∣ h^e := (hsg.dvd_pow_iff_dvd he).mpr hg
      have hd : a.gcd b ∣ h^e-h := Nat.dvd_sub hg' hg
      let t := Nat.chineseRemainder' hd.zero_modEq_nat
      have htA : (t : ℕ) ≡ 0 [MOD a] := t.property.1
      have htB : (t : ℕ) + h ≡ h^e [MOD b] := by
        simpa only [Nat.sub_add_cancel (Nat.le_self_pow he h)] using t.property.2.add_right h
      have hf (n : ℕ) : term a b (h^e) n = term a b h (n+t) := by
        unfold term
        have hA := (htA.add_left n).dvd_iff (dvd_refl a)
        have hB := (htB.add_left n).dvd_iff (dvd_refl b)
        rw [Nat.add_zero] at hA
        rw [← Nat.add_assoc] at hB
        simp only [hA, hB]
      calc
        _ = ∑ n ∈ Icc 1 k, term a b h (n+t) := sum_congr rfl fun n _ => hf n
        _ = _ := interval_shift _ _ (term_period a b h k ha hb) t
    · have hg' : ¬a.gcd b ∣ h^e := fun hh => hg ((hsg.dvd_pow_iff_dvd he).mp hh)
      simp only [term_zero a b h hg, term_zero a b (h^e) hg', sum_const_zero]
  · have hz : ∀ j n, term a b j n = 0 := by
      intro j n
      simp [term, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hs]
    simp only [hz, sum_const_zero]

end OMA.P_oeis_a298674

open OMA.P_oeis_a298674 Finset

theorem OMA.solution : type_of% @OMA.S_oeis_a298674.main := by
  intro h k e hh hk he
  unfold shiftedRowSum coefficient
  simp_rw [sum_filter, sum_mul, mul_sum]
  change (∑ n ∈ Icc 1 k, ∑ d ∈ k.divisors, ∑ a ∈ d.divisors,
    ∑ b ∈ (k/d).divisors, term a b (h^e) n) =
      ∑ n ∈ Icc 1 k, ∑ d ∈ k.divisors, ∑ a ∈ d.divisors,
        ∑ b ∈ (k/d).divisors, term a b h n
  simp_rw [sum_comm (s := Icc 1 k) (t := k.divisors)]
  apply sum_congr rfl
  intro d hd
  simp_rw [sum_comm (s := Icc 1 k) (t := d.divisors)]
  apply sum_congr rfl
  intro a ha
  simp_rw [sum_comm (s := Icc 1 k) (t := (k/d).divisors)]
  apply sum_congr rfl
  intro b hb
  exact term_sum a b h k e
    ((Nat.mem_divisors.mp ha).1.trans (Nat.mem_divisors.mp hd).1)
    ((Nat.mem_divisors.mp hb).1.trans (Nat.div_dvd_of_dvd (Nat.mem_divisors.mp hd).1)) he.ne'
