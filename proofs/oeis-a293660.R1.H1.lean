import OMAReductions.R_oeis_a293660_R1
import Mathlib

/-!
# oeis-a293660.R1.H1: 13143449029 is a base-7 circular prime

Its base-7 digits (least significant first) are [4, 4, 2, 1, 2, 3, 4, 6, 4, 3, 4, 6]. Each of the 12 rotations is
prime: every one is certified by the Lucas test from the factorisation of p - 1, whose prime
factors are checked exactly when below 25,000,000 and by a further Lucas certificate otherwise.
-/

namespace PW

def force {α : Sort u} (n : ℕ) (k : ℕ → α) : α :=
  Nat.rec (motive := fun _ => α) (k 0) (fun m _ => k (m+1)) n

theorem force_eq {α : Sort u} (n : ℕ) (k : ℕ → α) : force n k = k n := by
  cases n <;> rfl

def fct : ℕ → ℕ
  | 0 => 1
  | n+1 => (n+1) * fct n

theorem dvd_fct : ∀ (m q : ℕ), 0 < q → q ≤ m → q ∣ fct m
  | 0, q, h0, h => by omega
  | m+1, q, h0, h => by
    rcases Nat.lt_or_ge q (m+1) with h1 | h1
    · exact Dvd.dvd.mul_left (dvd_fct m q h0 (by omega)) _
    · have : q = m+1 := by omega
      subst this
      exact Dvd.intro _ rfl

theorem le_of_prime_dvd_fct : ∀ (m q : ℕ), q.Prime → q ∣ fct m → q ≤ m
  | 0, q, hq, h => by
    have := Nat.le_of_dvd Nat.one_pos h
    have := hq.two_le
    omega
  | m+1, q, hq, h => by
    rcases (Nat.Prime.dvd_mul hq).mp h with h1 | h1
    · exact Nat.le_of_dvd (Nat.succ_pos m) h1
    · exact (le_of_prime_dvd_fct m q hq h1).trans (Nat.le_succ m)

theorem prime_of_gcd (p B : ℕ) (h1 : 1 < p) (h2 : p < B*B) (h3 : Nat.gcd p (fct (B-1)) = 1) :
    p.Prime := by
  by_contra hnp
  have hq : (p.minFac).Prime := Nat.minFac_prime (by omega)
  have hsq : p.minFac * p.minFac ≤ p := by
    have := Nat.minFac_sq_le_self (by omega : 0 < p) hnp
    nlinarith [this]
  have hlt : p.minFac < B := by
    by_contra hge
    have : B * B ≤ p.minFac * p.minFac := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hd : p.minFac ∣ Nat.gcd p (fct (B-1)) :=
    Nat.dvd_gcd (Nat.minFac_dvd p) (dvd_fct _ _ hq.pos (by omega))
  rw [h3] at hd
  exact hq.one_lt.ne' (Nat.dvd_one.mp hd)

theorem blt_iff (a b : ℕ) : Nat.blt a b = true ↔ a < b := by
  rw [Nat.blt_eq]

theorem beq_iff (a b : ℕ) : Nat.beq a b = true ↔ a = b :=
  ⟨Nat.eq_of_beq_eq_true, fun h => by subst h; exact Nat.beq_refl a⟩

def g (k j : ℕ) : Bool := Nat.beq (Nat.gcd k (fct j)) 1

theorem tier (k B : ℕ) (h1 : 1 < k) (hB : B ≤ k) (h : k < B*B) :
    g k (B-1) = true ↔ k.Prime := by
  unfold g
  rw [beq_iff]
  constructor
  · exact prime_of_gcd k B h1 h
  · intro hk
    apply (Nat.Prime.coprime_iff_not_dvd hk).mpr
    intro hd
    have := le_of_prime_dvd_fct _ _ hk hd
    omega

def isP (k : ℕ) : Bool :=
  bif Nat.blt k 3 then Nat.beq k 2
  else bif Nat.blt k 9 then g k 2
  else bif Nat.blt k 81 then g k 8
  else bif Nat.blt k 5041 then g k 70
  else g k 5040

theorem blt_false {a b : ℕ} (h : ¬ a < b) : Nat.blt a b = false := by
  cases e : Nat.blt a b with
  | false => rfl
  | true => exact absurd ((blt_iff a b).mp e) h

theorem isP_iff (k : ℕ) (hk : k < 25000000) : isP k = true ↔ k.Prime := by
  unfold isP
  by_cases h3 : k < 3
  · rw [(blt_iff _ _).mpr h3, cond_true, beq_iff]
    constructor
    · rintro rfl; exact Nat.prime_two
    · intro hp; have := hp.two_le; omega
  rw [blt_false h3, cond_false]
  by_cases h9 : k < 9
  · rw [(blt_iff _ _).mpr h9, cond_true]
    exact tier k 3 (by omega) (by omega) (by omega)
  rw [blt_false h9, cond_false]
  by_cases h81 : k < 81
  · rw [(blt_iff _ _).mpr h81, cond_true]
    exact tier k 9 (by omega) (by omega) (by omega)
  rw [blt_false h81, cond_false]
  by_cases h5041 : k < 5041
  · rw [(blt_iff _ _).mpr h5041, cond_true]
    exact tier k 71 (by omega) (by omega) (by omega)
  rw [blt_false h5041, cond_false]
  exact tier k 5041 (by omega) (by omega) (by omega)

def mpow (a p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | f+1, e =>
    bif Nat.beq e 0 then 1
    else bif Nat.beq (e % 2) 1 then mpow a p f (e/2) * mpow a p f (e/2) % p * a % p
    else mpow a p f (e/2) * mpow a p f (e/2) % p

theorem mpow_spec (a p : ℕ) (hp : 1 < p) : ∀ (f e : ℕ), e < 2^f → mpow a p f e = a^e % p
  | 0, e, h => by
    have : e = 0 := by simpa using h
    subst this
    simp [mpow, Nat.mod_eq_of_lt hp]
  | f+1, e, h => by
    unfold mpow
    cases h0 : Nat.beq e 0 with
    | true =>
      have : e = 0 := (beq_iff _ _).mp h0
      subst this
      simp [Nat.mod_eq_of_lt hp]
    | false =>
      have ih := mpow_spec a p hp f (e/2) (by rw [pow_succ] at h; omega)
      rw [cond_false, ih]
      cases h1 : Nat.beq (e % 2) 1 with
      | true =>
        have hodd : e % 2 = 1 := (beq_iff _ _).mp h1
        have he : e = e/2 + e/2 + 1 := by omega
        rw [cond_true]
        conv_rhs => rw [he, pow_succ, pow_add]
        simp [Nat.mul_mod, Nat.mod_mod]
      | false =>
        have hev : e % 2 ≠ 1 := fun hh => by
          rw [(beq_iff _ _).mpr hh] at h1; exact Bool.noConfusion h1
        have he : e = e/2 + e/2 := by omega
        rw [cond_false]
        conv_rhs => rw [he, pow_add]
        simp [Nat.mul_mod, Nat.mod_mod]

def chk2 (p a : ℕ) (L : List ℕ) : Bool :=
  Nat.blt 1 p && (Nat.blt p (2^200) && (Nat.beq (L.prod) (p-1) &&
    (Nat.beq (mpow a p 200 (p-1)) 1 &&
      L.all (fun q => !(Nat.beq (mpow a p 200 ((p-1)/q)) 1)))))

theorem of_chk2 {p a : ℕ} {L : List ℕ} (hL : ∀ q ∈ L, q.Prime) (h : chk2 p a L = true) :
    p.Prime := by
  unfold chk2 at h
  simp only [Bool.and_eq_true, blt_iff, beq_iff, List.all_eq_true, Bool.not_eq_true'] at h
  obtain ⟨h1, h200, hprod, hpow, hne⟩ := h
  have hlt : p - 1 < 2^200 := by omega
  apply lucas_primality p (a : ZMod p)
  · rw [mpow_spec a p h1 200 _ hlt] at hpow
    have : ((a^(p-1) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
      rw [ZMod.natCast_eq_natCast_iff, Nat.ModEq, hpow, Nat.mod_eq_of_lt h1]
    simpa using this
  · intro q hq hqd
    have hqL : q ∈ L := by
      rw [← hprod] at hqd
      obtain ⟨r, hr, hqr⟩ := (Prime.dvd_prod_iff hq.prime).mp hqd
      rw [(Nat.prime_dvd_prime_iff_eq hq (hL r hr)).mp hqr]
      exact hr
    have hq' := hne q hqL
    have hlt' : (p-1)/q < 2^200 := lt_of_le_of_lt (Nat.div_le_self _ _) hlt
    rw [mpow_spec a p h1 200 _ hlt'] at hq'
    intro hcon
    have h2 : ((a^((p-1)/q) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by simpa using hcon
    rw [ZMod.natCast_eq_natCast_iff, Nat.ModEq, Nat.mod_eq_of_lt h1] at h2
    rw [(beq_iff _ _).mpr h2] at hq'
    exact Bool.noConfusion hq'

theorem pr_2 : Nat.Prime 2 := (isP_iff 2 (by norm_num)).mp (by decide +kernel)
theorem pr_3 : Nat.Prime 3 := (isP_iff 3 (by norm_num)).mp (by decide +kernel)
theorem pr_739 : Nat.Prime 739 := (isP_iff 739 (by norm_num)).mp (by decide +kernel)
theorem pr_1482121 : Nat.Prime 1482121 := (isP_iff 1482121 (by norm_num)).mp (by decide +kernel)
theorem pr_13143449029 : Nat.Prime 13143449029 :=
  of_chk2 (a := 6) (L := [2, 2, 3, 739, 1482121]) (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_2 | exact pr_3 | exact pr_739 | exact pr_1482121) (by decide +kernel)
theorem pr_5 : Nat.Prime 5 := (isP_iff 5 (by norm_num)).mp (by decide +kernel)
theorem pr_47 : Nat.Prime 47 := (isP_iff 47 (by norm_num)).mp (by decide +kernel)
theorem pr_1156849 : Nat.Prime 1156849 := (isP_iff 1156849 (by norm_num)).mp (by decide +kernel)
theorem pr_1631157091 : Nat.Prime 1631157091 :=
  of_chk2 (a := 2) (L := [2, 3, 5, 47, 1156849]) (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_2 | exact pr_3 | exact pr_5 | exact pr_47 | exact pr_1156849) (by decide +kernel)
theorem pr_9786942547 : Nat.Prime 9786942547 :=
  of_chk2 (a := 2) (L := [2, 3, 1631157091]) (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> first | exact pr_2 | exact pr_3 | exact pr_1631157091) (by decide +kernel)
theorem pr_113 : Nat.Prime 113 := (isP_iff 113 (by norm_num)).mp (by decide +kernel)
theorem pr_152531 : Nat.Prime 152531 := (isP_iff 152531 (by norm_num)).mp (by decide +kernel)
theorem pr_9307441621 : Nat.Prime 9307441621 :=
  of_chk2 (a := 22) (L := [2, 2, 3, 3, 3, 5, 113, 152531]) (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_2 | exact pr_3 | exact pr_5 | exact pr_113 | exact pr_152531) (by decide +kernel)
theorem pr_7 : Nat.Prime 7 := (isP_iff 7 (by norm_num)).mp (by decide +kernel)
theorem pr_83 : Nat.Prime 83 := (isP_iff 83 (by norm_num)).mp (by decide +kernel)
theorem pr_75793 : Nat.Prime 75793 := (isP_iff 75793 (by norm_num)).mp (by decide +kernel)
theorem pr_125816381 : Nat.Prime 125816381 :=
  of_chk2 (a := 2) (L := [2, 2, 5, 83, 75793]) (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_2 | exact pr_5 | exact pr_83 | exact pr_75793) (by decide +kernel)
theorem pr_5284288003 : Nat.Prime 5284288003 :=
  of_chk2 (a := 3) (L := [2, 3, 7, 125816381]) (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr_2 | exact pr_3 | exact pr_7 | exact pr_125816381) (by decide +kernel)
theorem pr_13 : Nat.Prime 13 := (isP_iff 13 (by norm_num)).mp (by decide +kernel)
theorem pr_823 : Nat.Prime 823 := (isP_iff 823 (by norm_num)).mp (by decide +kernel)
theorem pr_1637 : Nat.Prime 1637 := (isP_iff 1637 (by norm_num)).mp (by decide +kernel)
theorem pr_2732225029 : Nat.Prime 2732225029 :=
  of_chk2 (a := 6) (L := [2, 2, 3, 13, 13, 823, 1637]) (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_2 | exact pr_3 | exact pr_13 | exact pr_823 | exact pr_1637) (by decide +kernel)
theorem pr_31 : Nat.Prime 31 := (isP_iff 31 (by norm_num)).mp (by decide +kernel)
theorem pr_37 : Nat.Prime 37 := (isP_iff 37 (by norm_num)).mp (by decide +kernel)
theorem pr_229 : Nat.Prime 229 := (isP_iff 229 (by norm_num)).mp (by decide +kernel)
theorem pr_919 : Nat.Prime 919 := (isP_iff 919 (by norm_num)).mp (by decide +kernel)
theorem pr_4344971347 : Nat.Prime 4344971347 :=
  of_chk2 (a := 14) (L := [2, 3, 3, 31, 37, 229, 919]) (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_2 | exact pr_3 | exact pr_31 | exact pr_37 | exact pr_229 | exact pr_919) (by decide +kernel)
theorem pr_13249 : Nat.Prime 13249 := (isP_iff 13249 (by norm_num)).mp (by decide +kernel)
theorem pr_8243 : Nat.Prime 8243 := (isP_iff 8243 (by norm_num)).mp (by decide +kernel)
theorem pr_6552690421 : Nat.Prime 6552690421 :=
  of_chk2 (a := 2) (L := [2, 2, 3, 5, 8243, 13249]) (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_2 | exact pr_3 | exact pr_5 | exact pr_8243 | exact pr_13249) (by decide +kernel)
theorem pr_11 : Nat.Prime 11 := (isP_iff 11 (by norm_num)).mp (by decide +kernel)
theorem pr_29 : Nat.Prime 29 := (isP_iff 29 (by norm_num)).mp (by decide +kernel)
theorem pr_288839 : Nat.Prime 288839 := (isP_iff 288839 (by norm_num)).mp (by decide +kernel)
theorem pr_134021297 : Nat.Prime 134021297 :=
  of_chk2 (a := 3) (L := [2, 2, 2, 2, 29, 288839]) (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_2 | exact pr_29 | exact pr_288839) (by decide +kernel)
theorem pr_8845405603 : Nat.Prime 8845405603 :=
  of_chk2 (a := 5) (L := [2, 3, 11, 134021297]) (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr_2 | exact pr_3 | exact pr_11 | exact pr_134021297) (by decide +kernel)
theorem pr_2027 : Nat.Prime 2027 := (isP_iff 2027 (by norm_num)).mp (by decide +kernel)
theorem pr_179899 : Nat.Prime 179899 := (isP_iff 179899 (by norm_num)).mp (by decide +kernel)
theorem pr_13127589829 : Nat.Prime 13127589829 :=
  of_chk2 (a := 2) (L := [2, 2, 3, 3, 2027, 179899]) (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_2 | exact pr_3 | exact pr_2027 | exact pr_179899) (by decide +kernel)
theorem pr_45757 : Nat.Prime 45757 := (isP_iff 45757 (by norm_num)).mp (by decide +kernel)
theorem pr_148252681 : Nat.Prime 148252681 :=
  of_chk2 (a := 7) (L := [2, 2, 2, 3, 3, 3, 3, 5, 45757]) (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_2 | exact pr_3 | exact pr_5 | exact pr_45757) (by decide +kernel)
theorem pr_9784676947 : Nat.Prime 9784676947 :=
  of_chk2 (a := 2) (L := [2, 3, 11, 148252681]) (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr_2 | exact pr_3 | exact pr_11 | exact pr_148252681) (by decide +kernel)
theorem pr_20360531 : Nat.Prime 20360531 := (isP_iff 20360531 (by norm_num)).mp (by decide +kernel)
theorem pr_122163187 : Nat.Prime 122163187 :=
  of_chk2 (a := 2) (L := [2, 3, 20360531]) (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> first | exact pr_2 | exact pr_3 | exact pr_20360531) (by decide +kernel)
theorem pr_7329791221 : Nat.Prime 7329791221 :=
  of_chk2 (a := 2) (L := [2, 2, 3, 5, 122163187]) (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_2 | exact pr_3 | exact pr_5 | exact pr_122163187) (by decide +kernel)
theorem pr_103 : Nat.Prime 103 := (isP_iff 103 (by norm_num)).mp (by decide +kernel)
theorem pr_42751 : Nat.Prime 42751 := (isP_iff 42751 (by norm_num)).mp (by decide +kernel)
theorem pr_8956420003 : Nat.Prime 8956420003 :=
  of_chk2 (a := 3) (L := [2, 3, 3, 103, 113, 42751]) (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_2 | exact pr_3 | exact pr_103 | exact pr_113 | exact pr_42751) (by decide +kernel)

end PW

theorem OMA.solution : OMA.R_oeis_a293660_R1.H1 := by
  have hd : Nat.digits 7 13143449029 = [4, 4, 2, 1, 2, 3, 4, 6, 4, 3, 4, 6] := by norm_num
  refine ⟨?_, ?_⟩
  · intro k
    rw [hd, ← List.rotate_mod]
    have hk : k % 12 < 12 := Nat.mod_lt _ (by norm_num)
    simp only [List.length_cons, List.length_nil]
    interval_cases (k % 12)
    · rw [show Nat.ofDigits 7 (List.rotate [4, 4, 2, 1, 2, 3, 4, 6, 4, 3, 4, 6] 0) = 13143449029 by decide +kernel]
      exact PW.pr_13143449029
    · rw [show Nat.ofDigits 7 (List.rotate [4, 4, 2, 1, 2, 3, 4, 6, 4, 3, 4, 6] 1) = 9786942547 by decide +kernel]
      exact PW.pr_9786942547
    · rw [show Nat.ofDigits 7 (List.rotate [4, 4, 2, 1, 2, 3, 4, 6, 4, 3, 4, 6] 2) = 9307441621 by decide +kernel]
      exact PW.pr_9307441621
    · rw [show Nat.ofDigits 7 (List.rotate [4, 4, 2, 1, 2, 3, 4, 6, 4, 3, 4, 6] 3) = 5284288003 by decide +kernel]
      exact PW.pr_5284288003
    · rw [show Nat.ofDigits 7 (List.rotate [4, 4, 2, 1, 2, 3, 4, 6, 4, 3, 4, 6] 4) = 2732225029 by decide +kernel]
      exact PW.pr_2732225029
    · rw [show Nat.ofDigits 7 (List.rotate [4, 4, 2, 1, 2, 3, 4, 6, 4, 3, 4, 6] 5) = 4344971347 by decide +kernel]
      exact PW.pr_4344971347
    · rw [show Nat.ofDigits 7 (List.rotate [4, 4, 2, 1, 2, 3, 4, 6, 4, 3, 4, 6] 6) = 6552690421 by decide +kernel]
      exact PW.pr_6552690421
    · rw [show Nat.ofDigits 7 (List.rotate [4, 4, 2, 1, 2, 3, 4, 6, 4, 3, 4, 6] 7) = 8845405603 by decide +kernel]
      exact PW.pr_8845405603
    · rw [show Nat.ofDigits 7 (List.rotate [4, 4, 2, 1, 2, 3, 4, 6, 4, 3, 4, 6] 8) = 13127589829 by decide +kernel]
      exact PW.pr_13127589829
    · rw [show Nat.ofDigits 7 (List.rotate [4, 4, 2, 1, 2, 3, 4, 6, 4, 3, 4, 6] 9) = 9784676947 by decide +kernel]
      exact PW.pr_9784676947
    · rw [show Nat.ofDigits 7 (List.rotate [4, 4, 2, 1, 2, 3, 4, 6, 4, 3, 4, 6] 10) = 7329791221 by decide +kernel]
      exact PW.pr_7329791221
    · rw [show Nat.ofDigits 7 (List.rotate [4, 4, 2, 1, 2, 3, 4, 6, 4, 3, 4, 6] 11) = 8956420003 by decide +kernel]
      exact PW.pr_8956420003
  · intro h
    unfold OMA.S_oeis_a293660.HasEqualDigits at h
    rw [hd] at h
    have := h 4 (by simp) 2 (by simp)
    omega
