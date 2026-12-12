import OMAReductions.R_oeis_a356751_R2

/-!
# A356751, sieve on the arguments of the quadratic

Source: https://oeis.org/A356751 and the odd case in the R2 reduction.

For a period d smaller than m, primality implies survival modulo d.
The count splits into full periods and a prefix whose length also fixes
the constant term modulo d. This gives a finite one-period test that
rules out entire progressions, uniformly for all m above 377.
For every odd d with d² < 2m the same obstruction follows from
the one-unit deficit per complete period and a bound on the prefix.

Conversely the factorial of m-1 gives an exact sieve on 1 ≤ x < m
because each value lies in [m,m²). At x=m the value is m².
Thus asking for a successful sieve divisor loses no information.
-/

namespace OMA.R_oeis_a356751_R2_H2_R1

open OMA.S_oeis_a356751
open Finset

/-- Surviving progressions with m congruent to 1 modulo three. -/
def H1 : Prop :=
  ∀ m : ℕ, Odd m → 377 < m → m % 3 = 1 →
    (∀ d : ℕ, (Odd d ∧ d^2 < 2*m) ∨ d ∈ ({105, 165} : Finset ℕ) →
      d < 2 * Nat.count (fun j => (j*(j+1)+m).Coprime d) d) →
    ∃ b : ℕ, b ∣ (m-1).factorial ∧
      2 * Nat.count (fun j => (j*(j+1)+m).Coprime b) (m-1) ≤ m

/-- Surviving progressions with m congruent to 2 modulo three. -/
def H2 : Prop :=
  ∀ m : ℕ, Odd m → 377 < m → m % 3 = 2 →
    (∀ d : ℕ, (Odd d ∧ d^2 < 2*m) ∨ d ∈ ({105, 165} : Finset ℕ) →
      d < 2 * Nat.count (fun j => (j*(j+1)+m).Coprime d) d) →
    ∃ b : ℕ, b ∣ (m-1).factorial ∧
      2 * Nat.count (fun j => (j*(j+1)+m).Coprime b) (m-1) ≤ m

private lemma reindex (m : ℕ) (hm : 1 < m) :
    ((Icc 1 m).filter (fun x => (x^2-x+m).Prime)).card =
    Nat.count (fun j => (j*(j+1)+m).Prime) (m-1) := by
  rw [Nat.count_eq_card_filter_range]
  symm
  apply card_bij' (fun j _ => j+1) (fun x _ => x-1)
  · intros
    omega
  · intro x hx
    exact Nat.sub_add_cancel (mem_Icc.mp (mem_filter.mp hx).1).1
  · intro j hj
    simp only [mem_filter, mem_range] at hj
    rw [mem_filter, mem_Icc, show (j+1)^2-(j+1)+m = j*(j+1)+m by
      rw [show (j+1)^2 = j*(j+1)+(j+1) by ring, Nat.add_sub_cancel]]
    exact ⟨by omega, hj.2⟩
  · intro x hx
    simp only [mem_filter, mem_Icc] at hx
    have ne : x ≠ m := by
      rintro rfl
      have b := hx.2
      rw [Nat.sub_add_cancel (Nat.le_self_pow (by decide : 2 ≠ 0) x), pow_two] at b
      exact Nat.not_prime_of_mul_eq (a := x) (b := x) rfl (by omega) (by omega) b
    rw [mem_filter, mem_range]
    refine ⟨by omega, ?_⟩
    rw [Nat.sub_add_cancel hx.1.1, Nat.sub_mul, one_mul, ← pow_two]
    exact hx.2

theorem exact_sieve {m : ℕ} (hm : 1 < m) :
    ¬ T m ↔ ∃ d : ℕ, d ∣ (m-1).factorial ∧
      2 * Nat.count (fun j => (j*(j+1)+m).Coprime d) (m-1) ≤ m := by
  have hp : 0 < m := by omega
  rw [T, and_iff_right hp, reindex m hm, not_lt]
  constructor
  · intro h
    refine ⟨(m-1).factorial, dvd_refl _, le_trans (Nat.mul_le_mul_left 2
      (Nat.count_mono_left ?_)) h⟩
    intro j hj hc
    have hb : 1 < j*(j+1)+m := by omega
    rw [Nat.coprime_factorial_iff (by omega)] at hc
    by_contra hn
    have a := Nat.minFac_sq_le_self (by omega : 0 < j*(j+1)+m) hn
    have b := Nat.pow_le_pow_left (by omega : m ≤ (j*(j+1)+m).minFac) 2
    have e : (j+2)*m ≤ m*m := Nat.mul_le_mul_right m (by omega)
    have f : j*(j+1) ≤ j*m := Nat.mul_le_mul_left j (by omega)
    rw [Nat.add_mul, two_mul] at e
    rw [pow_two] at b
    omega
  · rintro ⟨d,hd,h⟩
    apply le_trans _ h
    apply Nat.mul_le_mul_left
    apply Nat.count_mono_left
    intro j _ hj
    exact (hj.coprime_factorial_of_lt (by omega : m-1 < j*(j+1)+m)).of_dvd_right hd

private lemma period (d q r : ℕ) :
    Nat.count (fun j => (j*(j+1)+(q*d+r+1)).Coprime d) (q*d+r) =
    q * Nat.count (fun j => (j*(j+1)+(r+1)).Coprime d) d +
    Nat.count (fun j => (j*(j+1)+(r+1)).Coprime d) r := by
  let f := fun j : ℕ => (j*(j+1)+(r+1)).Coprime d
  have eq (n : ℕ) : Nat.count (fun j => (j*(j+1)+(q*d+r+1)).Coprime d) n =
      Nat.count f n := by
    have h (j : ℕ) : (j*(j+1)+(q*d+r+1)).Coprime d ↔ f j := by
      rw [show j*(j+1)+(q*d+r+1) = j*(j+1)+(r+1)+q*d by ring,
          Nat.coprime_add_mul_right_left]
    exact le_antisymm (Nat.count_mono_left fun j _ => (h j).mp)
      (Nat.count_mono_left fun j _ => (h j).mpr)
  rw [eq]
  clear eq
  change Nat.count f _ = q * Nat.count f d + Nat.count f r
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul, show q*d+d+r = d+(q*d+r) by omega, Nat.count_add]
    have h (j : ℕ) : f (d+j) ↔ f j := by
      unfold f
      rw [show (d+j)*(d+j+1)+(r+1) = j*(j+1)+(r+1)+(d+2*j+1)*d by ring,
          Nat.coprime_add_mul_right_left]
    have shift : Nat.count (fun j => f (d+j)) (q*d+r) = Nat.count f (q*d+r) :=
      le_antisymm (Nat.count_mono_left fun j _ => (h j).mp)
        (Nat.count_mono_left fun j _ => (h j).mpr)
    rw [shift, ih, Nat.succ_mul]
    omega

private lemma necessary {m d : ℕ} (hd : 0 < d) (hdm : d < m)
    (hm : 377 < m) (ht : T m)
    (test : (Odd d ∧ d^2 < 2*m) ∨ ∀ r < d, let c := Nat.count (fun j => (j*(j+1)+(r+1)).Coprime d)
                     2 * c d ≤ d → 2 * (377 / d * c d + c r) ≤ 377 / d * d + r + 1) :
    d < 2 * Nat.count (fun j => (j*(j+1)+m).Coprime d) d := by
  have t := ht.2
  rw [reindex m (by omega)] at t
  have h : m < 2 * Nat.count (fun j => (j*(j+1)+m).Coprime d) (m-1) := by
    apply lt_of_lt_of_le t
    apply Nat.mul_le_mul_left
    apply Nat.count_mono_left
    intro j _ hj
    exact (hj.coprime_iff_not_dvd.mpr (fun bad =>
      (Nat.not_le_of_lt (show d < j*(j+1)+m by omega)) (Nat.le_of_dvd hd bad)))
  let q := (m-1)/d
  let r := (m-1)%d
  have hr : r < d := Nat.mod_lt _ hd
  have q0 : 377/d ≤ q := Nat.div_le_div_right (by omega)
  have he : m = q*d+r+1 := by
    have := Nat.div_add_mod (m-1) d
    dsimp [q,r]
    rw [Nat.mul_comm] at this
    omega
  rw [he, Nat.add_sub_cancel, period] at h
  have hd' : Nat.count (fun j => (j*(j+1)+m).Coprime d) d =
      Nat.count (fun j => (j*(j+1)+(r+1)).Coprime d) d := by
    have e (j : ℕ) : (j*(j+1)+m).Coprime d ↔ (j*(j+1)+(r+1)).Coprime d := by
      rw [show j*(j+1)+m = j*(j+1)+(r+1)+q*d by omega, Nat.coprime_add_mul_right_left]
    exact le_antisymm (Nat.count_mono_left fun j _ => (e j).mp)
      (Nat.count_mono_left fun j _ => (e j).mpr)
  rw [hd']
  by_contra! hle
  rcases test with ⟨odd,small⟩ | test
  · let f := fun j : ℕ => (j*(j+1)+(r+1)).Coprime d
    change 2 * Nat.count f d ≤ d at hle
    change q*d+r+1 < 2 * (q * Nat.count f d + Nat.count f r) at h
    obtain ⟨i,hi⟩ := odd
    have gap : 2 * Nat.count f d + 1 ≤ d := by omega
    have big : Nat.count f d ≤ q := by
      by_contra! hq
      have u : m ≤ (q+1)*d := by rw [Nat.add_mul, one_mul]; omega
      have v := Nat.mul_le_mul_right d (show 2*(q+1) ≤ d by omega)
      nlinarith only [u,v,small]
    have left := Nat.count_monotone f hr.le
    have right : Nat.count f r ≤ r := Nat.count_le f
    nlinarith only [h,left,right,big,Nat.mul_le_mul_left q gap]
  have h0 := test r hr hle
  have E := Nat.mul_le_mul_left (q - 377/d) hle
  have E1 := congrArg (fun z => z * d) (Nat.sub_add_cancel q0)
  have E2 := congrArg
    (fun z => z * Nat.count (fun j => (j*(j+1)+(r+1)).Coprime d) d)
    (Nat.sub_add_cancel q0)
  apply (not_le_of_gt h)
  linarith only [h0,E,E1,E2]

/-- Every short odd period must leave strictly more than half of its slots. -/
theorem short_period {m d : ℕ} (hm : 377 < m) (ht : T m)
    (odd : Odd d) (small : d^2 < 2*m) :
    d < 2 * Nat.count (fun j => (j*(j+1)+m).Coprime d) d := by
  have pos : 0 < d := by obtain ⟨i,hi⟩ := odd; omega
  have lt : d < m := by
    by_contra! h
    nlinarith [Nat.pow_le_pow_left h 2]
  exact necessary pos lt hm ht (.inl ⟨odd,small⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem survivors105 {m : ℕ} (hm : 377 < m) (ht : T m) :
    105 < 2 * Nat.count (fun j => (j*(j+1)+m).Coprime 105) 105 :=
  necessary (by decide) (by omega) hm ht (.inr (by decide +kernel))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem survivors165 {m : ℕ} (hm : 377 < m) (ht : T m) :
    165 < 2 * Nat.count (fun j => (j*(j+1)+m).Coprime 165) 165 :=
  necessary (by decide) (by omega) hm ht (.inr (by decide +kernel))

theorem main : H1 → H2 → OMA.R_oeis_a356751_R2.H2 := by
  intro h1 h2 m ho hn hm ht
  have good : ∀ d : ℕ, (Odd d ∧ d^2 < 2*m) ∨ d ∈ ({105, 165} : Finset ℕ) →
      d < 2 * Nat.count (fun j => (j*(j+1)+m).Coprime d) d := by
    intro d hd
    rcases hd with ⟨o,s⟩ | hd
    · exact short_period hm ht o s
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl
    · exact survivors105 hm ht
    · exact survivors165 hm ht

  apply (exact_sieve (by omega : 1 < m)).mpr _ ht
  rcases (show m % 3 = 1 ∨ m % 3 = 2 by omega) with h | h
  · exact h1 m ho hm h good
  · exact h2 m ho hm h good

end OMA.R_oeis_a356751_R2_H2_R1
