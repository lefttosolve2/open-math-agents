import OMAReductions.R_oeis_a074987_R1_H2_R1
import Mathlib

namespace OMA.R_oeis_a074987_R1_H2_R1_H2_R1

def H1 : Prop :=
  forall n : Nat,
    LT.lt 0 n ->
    Dvd.dvd (1806 ^ 2) n ->
    Not (Dvd.dvd 8 n) ->
    Exists (fun p =>
      And (List.Mem p ([337, 379, 433, 449, 487, 577, 673, 757, 769, 883] : List Nat))
        (And (Dvd.dvd p n) (Not (Dvd.dvd (p ^ 2) n)))) ->
    Exists (fun m =>
      And (Ne m n) (And (LE.le m (2 * n)) (Eq (Nat.totient m) (Nat.totient n))))

def H2 : Prop :=
  forall n : Nat,
    LT.lt 0 n ->
    Dvd.dvd (1806 ^ 2) n ->
    Not (Dvd.dvd 8 n) ->
    (forall p, List.Mem p ([5, 13, 17, 19, 29, 37, 73, 97, 109, 113, 127, 163, 173, 193, 197, 257] : List Nat) ->
      Dvd.dvd p n -> Dvd.dvd (p ^ 2) n) ->
    (forall p, List.Mem p ([337, 379, 433, 449, 487, 577, 673, 757, 769, 883] : List Nat) ->
      Dvd.dvd p n -> Dvd.dvd (p ^ 2) n) ->
    Exists (fun m =>
      And (Ne m n) (And (LE.le m (2 * n)) (Eq (Nat.totient m) (Nat.totient n))))

lemma newPrimeTable :
    forall p, List.Mem p ([337, 379, 433, 449, 487, 577, 673, 757, 769, 883] : List Nat) ->
      And (Nat.Prime p) (And (Dvd.dvd (p - 1) (1806 ^ 10)) (LE.le 2 p)) := by
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals norm_num

lemma totient_mul_of_primeFactors_subset (a k : Nat) (ha : Ne a 0) (hk : Ne k 0)
    (h : Finset.Subset (Nat.primeFactors a) (Nat.primeFactors k)) :
    Eq (Nat.totient (a * k)) (a * Nat.totient k) := by
  have e : Eq (Nat.primeFactors (a * k)) (Nat.primeFactors k) := by
    rw [Nat.primeFactors_mul ha hk, Finset.union_eq_right.mpr h]
  have h1 := Nat.totient_mul_prod_primeFactors (a * k)
  have h2 := Nat.totient_mul_prod_primeFactors k
  rw [e] at h1
  let P : Nat := Finset.prod (Nat.primeFactors k) (fun q => q)
  let Q : Nat := Finset.prod (Nat.primeFactors k) (fun q => q - 1)
  change Nat.totient (a * k) * P = a * k * Q at h1
  change Nat.totient k * P = k * Q at h2
  have hP : LT.lt 0 P := by
    dsimp [P]
    apply Finset.prod_pos
    intro q hq
    exact (Nat.prime_of_mem_primeFactors hq).pos
  apply Nat.eq_of_mul_eq_mul_right hP
  calc
    Nat.totient (a * k) * P = a * k * Q := h1
    _ = a * (k * Q) := by ring
    _ = a * (Nat.totient k * P) := by rw [h2.symm]
    _ = (a * Nat.totient k) * P := by ring

lemma switch_of_new_prime (n p : Nat) (hn : LT.lt 0 n)
    (hd : Dvd.dvd (1806 ^ 2) n)
    (hp : List.Mem p ([337, 379, 433, 449, 487, 577, 673, 757, 769, 883] : List Nat))
    (hpn : Dvd.dvd p n) (hp2 : Not (Dvd.dvd (p ^ 2) n)) :
    Exists (fun m =>
      And (Ne m n) (And (LE.le m (2 * n)) (Eq (Nat.totient m) (Nat.totient n)))) := by
  have hd' : Dvd.dvd 1806 n :=
    (Dvd.intro_left _ (by norm_num : Eq (1806 * 1806) (1806 ^ 2))).trans hd
  have htab := newPrimeTable p hp
  have hpp : Nat.Prime p := htab.left
  have hdv : Dvd.dvd (p - 1) (1806 ^ 10) := htab.right.left
  let k : Nat := n / p
  have hn_eq : Eq n (p * k) := by
    dsimp [k]
    exact (Nat.mul_div_cancel' hpn).symm
  have hk0 : Ne k 0 := by
    intro hk
    have hzero : Eq n 0 := by
      rw [hn_eq, hk]
      simp
    omega
  have hpk : Not (Dvd.dvd p k) := by
    intro h
    apply hp2
    rw [hn_eq]
    exact Nat.mul_dvd_mul_left p h
  have ha0 : Ne (p - 1) 0 := by omega
  have hd'' : Dvd.dvd 1806 (p * k) := by
    rw [hn_eq] at hd'
    exact hd'
  have hsub : Finset.Subset (Nat.primeFactors (p - 1)) (Nat.primeFactors k) := by
    intro q hq
    have hqprime := Nat.prime_of_mem_primeFactors hq
    have hqdiv := Nat.dvd_of_mem_primeFactors hq
    have hq1806 : Dvd.dvd q 1806 := hqprime.dvd_of_dvd_pow (hqdiv.trans hdv)
    have hqnk : Dvd.dvd q (p * k) := hq1806.trans hd''
    rcases (Nat.Prime.dvd_mul hqprime).1 hqnk with hqp | hqk
    case inl =>
      have hqdiff : Dvd.dvd q (p - (p - 1)) := Nat.dvd_sub hqp hqdiv
      rw [show Eq (p - (p - 1)) 1 from by omega] at hqdiff
      exact hqprime.one_lt.ne' (Nat.dvd_one.1 hqdiff)
    case inr =>
      exact Nat.mem_primeFactors.mpr (And.intro hqprime (And.intro hqk hk0))
  have htot : Eq (Nat.totient ((p - 1) * k)) (Nat.totient (p * k)) := by
    rw [totient_mul_of_primeFactors_subset (p - 1) k ha0 hk0 hsub,
      Nat.totient_mul ((Nat.Prime.coprime_iff_not_dvd hpp).2 hpk),
      Nat.totient_prime hpp]
  have hlt : LT.lt ((p - 1) * k) (p * k) :=
    Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pos_of_ne_zero hk0)
  have hne : Ne ((p - 1) * k) n := by
    rw [hn_eq]
    exact hlt.ne
  have hle : LE.le ((p - 1) * k) (2 * n) := by
    rw [hn_eq]
    exact Nat.le_trans hlt.le (Nat.le_mul_of_pos_left _ (by norm_num))
  exact Exists.intro ((p - 1) * k) (And.intro hne (And.intro hle htot))

lemma proveH1 : H1 := by
  intro n hn hd h8 hprime
  cases hprime with
  | intro p hrest =>
    cases hrest with
    | intro hp hrest2 =>
      cases hrest2 with
      | intro hpn hp2 =>
        exact switch_of_new_prime n p hn hd hp hpn hp2

theorem main : H1 \u2192 H2 \u2192 OMA.R_oeis_a074987_R1_H2_R1.H2 := by
  intro h1 h2 n hn hd h8 hold
  by_cases hall :
      (forall p, List.Mem p ([337, 379, 433, 449, 487, 577, 673, 757, 769, 883] : List Nat) ->
        Dvd.dvd p n -> Dvd.dvd (p ^ 2) n)
  case pos =>
    exact h2 n hn hd h8 hold hall
  case neg =>
    have hbad : Exists (fun p =>
      And (List.Mem p ([337, 379, 433, 449, 487, 577, 673, 757, 769, 883] : List Nat))
        (And (Dvd.dvd p n) (Not (Dvd.dvd (p ^ 2) n)))) := by
      push_neg at hall
      exact hall
    cases hbad with
    | intro p hrest =>
      cases hrest with
      | intro hp hrest2 =>
        cases hrest2 with
        | intro hpn hp2 =>
          exact h1 n hn hd h8 (Exists.intro p (And.intro hp (And.intro hpn hp2)))

end OMA.R_oeis_a074987_R1_H2_R1_H2_R1
