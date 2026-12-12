import OMAReductions.R_oeis_a293142_R1

/-!
Any counterexample above 7 is a ternary word on {1, 2} with an odd number
of ones and at least one two. A proper-divisor certificate verifies the
twelve-digit search reported in OEIS A293142. The remaining hypotheses
separate long words with a unique 1 from those with more ones.
-/

namespace OMA.R_oeis_a293142_R1_H1_R1

open OMA.S_oeis_a293142

private theorem admissible_digits {p : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (hc : IsCircPrime 3 p) : ∀ d ∈ Nat.digits 3 p, d = 1 ∨ d = 2 := by
  let l := Nat.digits 3 p
  have horig : Nat.ofDigits 3 l = p := Nat.ofDigits_digits 3 p
  have hmod : p % 3 ≠ 0 := by
    intro h
    have e := (Nat.dvd_prime_two_le hp (by decide : 2 ≤ 3)).mp
      (Nat.dvd_iff_mod_eq_zero.mpr h)
    omega
  have hhead : l.head! ≠ 0 := by
    intro h
    apply hmod
    rw [← horig, Nat.ofDigits_mod_eq_head!, h]
  intro d hd
  have hdlt := Nat.digits_lt_base (by decide : 1 < 3) hd
  suffices hne : d ≠ 0 by omega
  rintro rfl
  obtain ⟨i, hi, hz⟩ := List.mem_iff_getElem.mp (show 0 ∈ l from hd)
  have hopt : l[i]? = some 0 := by simpa only [List.getElem?_eq_getElem hi] using congrArg some hz
  have hrot_head : (l.rotate i).head! = 0 := by
    rw [List.head!_eq_head?_getD, List.head?_rotate hi, hopt]
    rfl
  have hi_pos : 0 < i := by
    by_contra! h
    have hi0 : i = 0 := by omega
    apply hhead
    simpa [hi0] using hrot_head
  have hrot : Nat.ofDigits 3 (l.rotate i) = 3 := by
    apply ((Nat.dvd_prime_two_le (hc i hi) (by decide : 2 ≤ 3)).mp ?_).symm
    exact Nat.dvd_iff_mod_eq_zero.mpr (by rw [Nat.ofDigits_mod_eq_head!, hrot_head])
  have prefix_pos (w : List ℕ) (j : ℕ) (hw : w.head! ≠ 0) (hj : 0 < j) :
      0 < Nat.ofDigits 3 (w.take j) := by
    cases j with
    | zero => omega
    | succ j =>
      cases w with
      | nil => exact (hw rfl).elim
      | cons d ds =>
        have hd : d ≠ 0 := hw
        change 0 < d + 3 * Nat.ofDigits 3 (ds.take j)
        omega
  have hprefix := prefix_pos l i hhead hi_pos
  have hpow : 3 ≤ 3 ^ (l.drop i).length := by
    have hlen : 1 ≤ (l.drop i).length := by rw [List.length_drop]; omega
    simpa using (Nat.pow_le_pow_right (by decide : 0 < 3) hlen)
  rw [List.rotate_eq_drop_append_take hi.le, Nat.ofDigits_append] at hrot
  have hprod := Nat.mul_le_mul_right (Nat.ofDigits 3 (l.take i)) hpow
  have htail : Nat.ofDigits 3 (l.drop i) = 0 := by omega
  have hone : Nat.ofDigits 3 (l.take i) = 1 := by omega
  rw [← List.take_append_drop i l, Nat.ofDigits_append] at horig
  simp [hone, htail] at horig
  omega

private theorem ones_parity (l : List ℕ) (hd : ∀ d ∈ l, d = 1 ∨ d = 2) :
    Nat.ofDigits 3 l % 2 = l.count 1 % 2 := by
  induction l with
  | nil => rfl
  | cons d l ih =>
    have htail : ∀ x ∈ l, x = 1 ∨ x = 2 := fun x hx => hd x (List.mem_cons_of_mem d hx)
    specialize ih htail
    rcases hd d (List.mem_cons_self) with rfl | rfl <;>
      simp [Nat.ofDigits_cons] <;> omega

set_option maxRecDepth 6000 in
set_option maxHeartbeats 400000 in
private theorem short_word (l : List ℕ) (hlen : l.length ≤ 12)
    (hd : ∀ d ∈ l, d = 1 ∨ d = 2) (hodd : l.count 1 % 2 = 1) (htwo : 2 ∈ l)
    (hlarge : 7 < Nat.ofDigits 3 l) :
    ∃ i < l.length, ∃ q : ℕ, 2 ≤ q ∧ q < Nat.ofDigits 3 (l.rotate i) ∧
      q ∣ Nat.ofDigits 3 (l.rotate i) := by
  let words : ℕ → List (List ℕ) := Nat.rec [[]]
    (fun _ previous => previous.flatMap (fun w => [1 :: w, 2 :: w]))
  have hmem (w : List ℕ) (hw : ∀ d ∈ w, d = 1 ∨ d = 2) : w ∈ words w.length := by
    induction w with
    | nil => simp [words]
    | cons d w ih =>
      change d :: w ∈ (words w.length).flatMap (fun v => [1 :: v, 2 :: v])
      have hw' : w ∈ words w.length := ih (fun x hx => hw x (List.mem_cons_of_mem d hx))
      exact List.mem_flatMap.mpr ⟨w, hw', by
        rcases hw d List.mem_cons_self with rfl | rfl <;> simp⟩
  let witness (w : List ℕ) : Bool := (List.range w.length).any (fun i =>
    let n := Nat.ofDigits 3 (w.rotate i)
    [11, 5, 19, 23, 29, 7, 31].any (fun q => decide (2 ≤ q ∧ q < n ∧ n % q = 0)))
  let passes (w : List ℕ) : Bool :=
    decide (w.count 1 % 2 ≠ 1 ∨ 2 ∉ w ∨ Nat.ofDigits 3 w ≤ 7) || witness w
  have certificate (k : ℕ) (hk : k ≤ 12) : (words k).all passes = true := by
    interval_cases k <;> decide +kernel
  have h := List.all_eq_true.mp (certificate l.length hlen) l (hmem l hd)
  change (decide (l.count 1 % 2 ≠ 1 ∨ 2 ∉ l ∨ Nat.ofDigits 3 l ≤ 7) || witness l) = true at h
  have hwitness : witness l = true := by simpa [hodd, htwo, hlarge.not_ge] using h
  obtain ⟨i, hi, htest⟩ := List.any_eq_true.mp hwitness
  obtain ⟨q, _, hdiv⟩ := List.any_eq_true.mp htest
  have hq : 2 ≤ q ∧ q < Nat.ofDigits 3 (l.rotate i) ∧
      Nat.ofDigits 3 (l.rotate i) % q = 0 := of_decide_eq_true hdiv
  exact ⟨i, List.mem_range.mp hi, q, hq.1, hq.2.1, Nat.dvd_iff_mod_eq_zero.mpr hq.2.2⟩

private theorem seven_mem : 7 ∈ S 3 := by
  have hd : Nat.digits 3 7 = [1, 2] := by norm_num
  refine ⟨by norm_num, ?_, ?_⟩
  · intro i hi
    rw [hd] at hi ⊢
    simp only [List.length_cons, List.length_nil] at hi
    interval_cases i <;> norm_num [List.rotate, Nat.ofDigits]
  · intro h
    exact (by decide : (2 : ℕ) ≠ 1) (h 2 (by rw [hd]; simp))

/-- Long ternary words with exactly one digit 1 have a composite rotation. -/
def H1 : Prop := ∀ l : List ℕ, 13 ≤ l.length → (∀ d ∈ l, d = 1 ∨ d = 2) →
  l.count 1 = 1 → ∃ i < l.length, ∃ q : ℕ, 2 ≤ q ∧
    q < Nat.ofDigits 3 (l.rotate i) ∧ q ∣ Nat.ofDigits 3 (l.rotate i)

/-- The remaining long words have at least three ones, an odd number of ones, and a two. -/
def H2 : Prop := ∀ l : List ℕ, 13 ≤ l.length → (∀ d ∈ l, d = 1 ∨ d = 2) →
  3 ≤ l.count 1 → l.count 1 % 2 = 1 → 2 ∈ l →
  ∃ i < l.length, ∃ q : ℕ, 2 ≤ q ∧
    q < Nat.ofDigits 3 (l.rotate i) ∧ q ∣ Nat.ofDigits 3 (l.rotate i)

theorem main : H1 → H2 → OMA.R_oeis_a293142_R1.H1 := by
  intro hsingle hmany
  refine ⟨seven_mem, ?_⟩
  intro p hp
  by_contra! hbig
  let l := Nat.digits 3 p
  have hd : ∀ d ∈ l, d = 1 ∨ d = 2 := admissible_digits hp.1 (by omega) hp.2.1
  have htwo : 2 ∈ l := by
    by_contra hn
    apply hp.2.2
    intro d hm
    rcases hd d hm with h | rfl
    · exact h
    · exact (hn hm).elim
  have hpmod : p % 2 = 1 := by
    by_contra h
    have hzero : p % 2 = 0 := by omega
    have he := (Nat.dvd_prime_two_le hp.1 (by decide : 2 ≤ 2)).mp
      (Nat.dvd_iff_mod_eq_zero.mpr hzero)
    omega
  have hodd : l.count 1 % 2 = 1 := by
    rw [← ones_parity l hd, show Nat.ofDigits 3 l = p from Nat.ofDigits_digits 3 p, hpmod]
  have hcomp : ∃ i < l.length, ∃ q : ℕ, 2 ≤ q ∧ q < Nat.ofDigits 3 (l.rotate i) ∧
      q ∣ Nat.ofDigits 3 (l.rotate i) := by
    by_cases hlen : l.length ≤ 12
    · apply short_word l hlen hd hodd htwo
      simpa [l, Nat.ofDigits_digits] using hbig
    · by_cases hcount : l.count 1 = 1
      · exact hsingle l (by omega) hd hcount
      · exact hmany l (by omega) hd (by omega) hodd htwo
  obtain ⟨i, hi, q, hq, hlt, hdiv⟩ := hcomp
  exact Nat.not_prime_of_dvd_of_lt hdiv hq hlt (hp.2.1 i hi)

end OMA.R_oeis_a293142_R1_H1_R1
