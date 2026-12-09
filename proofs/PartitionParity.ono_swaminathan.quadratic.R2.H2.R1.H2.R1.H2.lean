import OMAReductions.R_PartitionParity_ono_swaminathan_quadratic_R2_H2_R1_H2_R1
import Mathlib

/-!
# PartitionParity.ono_swaminathan.quadratic.R2.H2.R1.H2.R1.H2: the divisor-sum series modulo 2 satisfies S ^ 2 + S = J

Here S = Σ σ(n) X^n and J = Σ_{n odd square} X^n over ZMod 2.

* In characteristic 2 the coefficient of X^N in S ^ 2 is σ(N / 2) for even N and 0 for odd N
  (the terms (i, j) and (j, i) cancel).
* σ(n) mod 2 is the parity of the number of odd divisors. So σ(2 n) ≡ σ(n), and for odd n the
  involution d ↦ n / d on the divisors shows σ(n) is odd exactly when n is a square.
* Hence for even N the coefficient of S ^ 2 + S is σ(N / 2) + σ(N) = 0, and for odd N it is
  σ(N) = [N is a square].
-/

namespace ArtinS

theorem zmod2_mul_self : ∀ x : ZMod 2, x * x = x := by decide

theorem coeff_sq (f : PowerSeries (ZMod 2)) (n : ℕ) :
    PowerSeries.coeff n (f * f) = if 2 ∣ n then PowerSeries.coeff (n / 2) f else 0 := by
  rw [PowerSeries.coeff_mul,
    ← Finset.sum_filter_add_sum_filter_not (Finset.HasAntidiagonal.antidiagonal n) (fun p => p.1 = p.2)]
  have hoff : ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal n).filter (fun p => ¬ p.1 = p.2),
      PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 f = 0 := by
    apply Finset.sum_involution (fun p _ => (p.2, p.1))
    · intro p _
      show PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 f +
        PowerSeries.coeff p.2 f * PowerSeries.coeff p.1 f = 0
      rw [mul_comm (PowerSeries.coeff p.2 f)]
      exact CharTwo.add_self_eq_zero _
    · intro p hp _ h
      obtain ⟨-, hne⟩ := Finset.mem_filter.mp hp
      exact hne (congrArg Prod.fst h).symm
    · intro p hp
      obtain ⟨hm, hne⟩ := Finset.mem_filter.mp hp
      refine Finset.mem_filter.mpr ⟨?_, fun e => hne e.symm⟩
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hm ⊢
      simp only
      omega
    · intro p _
      rfl
  rw [hoff, add_zero]
  by_cases h2 : 2 ∣ n
  · rw [if_pos h2]
    have hd : (Finset.HasAntidiagonal.antidiagonal n).filter (fun p => p.1 = p.2) = {(n / 2, n / 2)} := by
      ext p
      simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal, Finset.mem_singleton]
      constructor
      · rintro ⟨h1, h3⟩
        apply Prod.ext <;> simp only <;> omega
      · rintro rfl
        obtain ⟨c, hc⟩ := h2
        exact ⟨by omega, rfl⟩
    rw [hd, Finset.sum_singleton, zmod2_mul_self]
  · rw [if_neg h2]
    have hd : (Finset.HasAntidiagonal.antidiagonal n).filter (fun p => p.1 = p.2) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro p hp
      obtain ⟨h1, h3⟩ := Finset.mem_filter.mp hp
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at h1
      exact h2 ⟨p.1, by omega⟩
    rw [hd, Finset.sum_empty]

theorem zmod2_cast (m : ℕ) : (m : ZMod 2) = if Odd m then 1 else 0 := by
  split_ifs with h
  · exact ZMod.natCast_eq_one_iff_odd.mpr h
  · exact ZMod.natCast_eq_zero_iff_even.mpr (Nat.not_odd_iff_even.mp h)

/-- The sum of the divisors of `n`, modulo 2. -/
def o (n : ℕ) : ZMod 2 := ∑ m ∈ n.divisors, (m : ZMod 2)

theorem o_eq (n : ℕ) : o n = ((n.divisors.filter Odd).card : ZMod 2) := by
  unfold o
  rw [Finset.card_filter, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro m _
  rw [zmod2_cast]
  split_ifs <;> simp

theorem o_two_mul (n : ℕ) (hn : 0 < n) : o (2 * n) = o n := by
  rw [o_eq, o_eq]
  congr 2
  ext m
  simp only [Finset.mem_filter, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨hd, -⟩, ho⟩
    exact ⟨⟨(Nat.Coprime.dvd_of_dvd_mul_left ho.coprime_two_right hd), by omega⟩, ho⟩
  · rintro ⟨⟨hd, -⟩, ho⟩
    exact ⟨⟨Dvd.dvd.mul_left hd 2, by omega⟩, ho⟩

theorem o_odd (n : ℕ) (hn : Odd n) : o n = if IsSquare n then 1 else 0 := by
  have h1 : o n = ∑ m ∈ n.divisors, (1 : ZMod 2) := by
    unfold o
    apply Finset.sum_congr rfl
    intro m hm
    exact ZMod.natCast_eq_one_iff_odd.mpr (hn.of_dvd_nat (Nat.dvd_of_mem_divisors hm))
  rw [h1, ← Finset.sum_filter_add_sum_filter_not n.divisors (fun d => d * d = n)]
  have hz : ∑ d ∈ n.divisors.filter (fun d => ¬ d * d = n), (1 : ZMod 2) = 0 := by
    apply Finset.sum_involution (fun d _ => n / d)
    · intro d _
      exact CharTwo.add_self_eq_zero (1 : ZMod 2)
    · intro d hd _ h
      obtain ⟨hdm, hne⟩ := Finset.mem_filter.mp hd
      apply hne
      have h2 := Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hdm)
      rw [h] at h2
      exact h2
    · intro d hd
      obtain ⟨hdm, hne⟩ := Finset.mem_filter.mp hd
      have hdvd := Nat.dvd_of_mem_divisors hdm
      have hn0 : n ≠ 0 := (Nat.mem_divisors.mp hdm).2
      refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hdvd, hn0⟩, ?_⟩
      intro h
      apply hne
      obtain ⟨e, rfl⟩ := hdvd
      have hd0 : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at hn0)
      have he0 : 0 < e := Nat.pos_of_ne_zero (by rintro rfl; simp at hn0)
      rw [Nat.mul_div_cancel_left _ hd0] at h
      have hed : e = d := Nat.eq_of_mul_eq_mul_right he0 h
      rw [hed]
    · intro d hd
      obtain ⟨hdm, -⟩ := Finset.mem_filter.mp hd
      exact Nat.div_div_self (Nat.dvd_of_mem_divisors hdm) (Nat.mem_divisors.mp hdm).2
  rw [hz, add_zero]
  by_cases hs : IsSquare n
  · rw [if_pos hs]
    obtain ⟨r, hr⟩ := hs
    have hf : n.divisors.filter (fun d => d * d = n) = {r} := by
      ext d
      simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_singleton]
      constructor
      · rintro ⟨-, h⟩
        exact Nat.mul_self_inj.mp (h.trans hr)
      · rintro rfl
        exact ⟨⟨Dvd.intro d hr.symm, hn.pos.ne'⟩, hr.symm⟩
    rw [hf, Finset.sum_singleton]
  · rw [if_neg hs]
    have hf : n.divisors.filter (fun d => d * d = n) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro d hd
      exact hs ⟨d, (Finset.mem_filter.mp hd).2.symm⟩
    rw [hf, Finset.sum_empty]

theorem AS : (PowerSeries.mk fun n : ℕ => ∑ m ∈ n.divisors, (m : ZMod 2)) ^ 2 +
    (PowerSeries.mk fun n : ℕ => ∑ m ∈ n.divisors, (m : ZMod 2)) =
    PowerSeries.mk fun n : ℕ => if Odd n ∧ IsSquare n then (1 : ZMod 2) else 0 := by
  change (PowerSeries.mk o) ^ 2 + PowerSeries.mk o = _
  ext N
  rw [map_add, sq, coeff_sq, PowerSeries.coeff_mk, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  rcases Nat.even_or_odd N with he | ho
  · have h2 : 2 ∣ N := even_iff_two_dvd.mp he
    rw [if_pos h2, if_neg (by
      rintro ⟨h, -⟩
      exact (Nat.not_odd_iff_even.mpr he) h)]
    rcases Nat.eq_zero_or_pos N with rfl | hpos
    · simp [o]
    · obtain ⟨c, rfl⟩ := h2
      rw [Nat.mul_div_cancel_left _ (by norm_num), o_two_mul c (by omega)]
      exact CharTwo.add_self_eq_zero _
  · have h2 : ¬ 2 ∣ N := by
      have := Nat.odd_iff.mp ho
      omega
    rw [if_neg h2, zero_add, o_odd N ho]
    by_cases hs : IsSquare N <;> simp [ho, hs]

end ArtinS


theorem OMA.solution : OMA.R_PartitionParity_ono_swaminathan_quadratic_R2_H2_R1_H2_R1.H2 := ArtinS.AS
