import OMAReductions.R_oeis_a383578_R1
import Mathlib.Data.Nat.ModEq
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

open OMA.S_oeis_a383578

private theorem smooth_single {p : ℕ} (hp : p.Prime)
    (hdiv : p ∣ (p - 1).factorial + 1) :
    smooth p ((p - 1).factorial + 1) = p ^ (((p - 1).factorial + 1).factorization p) := by
  unfold smooth
  apply Finset.prod_eq_single_of_mem p
  · exact Finset.mem_filter.mpr
      ⟨Nat.mem_primeFactors.mpr ⟨hp, hdiv, by omega⟩, le_rfl⟩
  · intro q hq hne
    obtain ⟨hqmem, hqle⟩ := Finset.mem_filter.mp hq
    obtain ⟨hqprime, hqdvd, _⟩ := Nat.mem_primeFactors.mp hqmem
    have hqfact : q ∣ (p - 1).factorial := Nat.dvd_factorial hqprime.pos (by omega)
    have hqone : q ∣ 1 := (Nat.dvd_add_iff_right hqfact).mpr hqdvd
    exact (hqprime.ne_one (Nat.dvd_one.mp hqone)).elim

private def evalNat {α : Type} (x : ℕ) (f : ℕ → α) : α :=
  match x with
  | 0 => f 0
  | n + 1 => f (n + 1)

private theorem evalNat_eq {α : Type} (x : ℕ) (f : ℕ → α) : evalNat x f = f x := by
  cases x <;> rfl

private def modFact (m : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc % m
  | j + 1, acc => evalNat (((j + 1) * acc) % m) (modFact m j)

private theorem modFact_eq (m j acc : ℕ) :
    modFact m j acc = (j.factorial * acc) % m := by
  induction j generalizing acc with
  | zero => simp [modFact]
  | succ j ih =>
    rw [modFact, evalNat_eq, ih, Nat.factorial_succ]
    calc
      _ = (j.factorial * ((j + 1) * acc)) % m :=
        (Nat.mod_modEq ((j + 1) * acc) m).mul_left _
      _ = _ := by congr 1; ring

private def expected (p : ℕ) : ℕ :=
  if p = 5 ∨ p = 13 ∨ p = 563 then 2 else 1

private def residue (p : ℕ) : ℕ := modFact (p ^ 3) (p - 1) 1 + 1

private theorem dvd_residue (p j : ℕ) (hj : j ≤ 3) :
    p ^ j ∣ (p - 1).factorial + 1 ↔ residue p % p ^ j = 0 := by
  unfold residue
  rw [modFact_eq, mul_one]
  rw [← Nat.dvd_iff_mod_eq_zero]
  exact ((Nat.mod_modEq ((p-1).factorial) (p^3)).add_right 1).dvd_iff
    (pow_dvd_pow p hj) |>.symm

private def check (p : ℕ) : Bool :=
  if p.Prime then
    evalNat (residue p) (fun r => decide
      (r % p ^ (expected p) = 0 ∧ r % p ^ (expected p + 1) ≠ 0))
  else true

set_option maxRecDepth 20000 in
private theorem block0 : (List.range' 0 25).all check = true := by
  decide +kernel

set_option maxRecDepth 20000 in
private theorem block1 : (List.range' 25 25).all check = true := by
  decide +kernel

set_option maxRecDepth 20000 in
private theorem block2 : (List.range' 50 25).all check = true := by
  decide +kernel

set_option maxRecDepth 20000 in
private theorem block3 : (List.range' 75 25).all check = true := by
  decide +kernel

set_option maxRecDepth 20000 in
private theorem block4 : (List.range' 100 25).all check = true := by
  decide +kernel

set_option maxRecDepth 20000 in
private theorem block5 : (List.range' 125 25).all check = true := by
  decide +kernel

set_option maxRecDepth 20000 in
private theorem block6 : (List.range' 150 25).all check = true := by
  decide +kernel

set_option maxRecDepth 20000 in
private theorem block7 : (List.range' 175 25).all check = true := by
  decide +kernel

set_option maxRecDepth 20000 in
private theorem block8 : (List.range' 200 25).all check = true := by
  decide +kernel

set_option maxRecDepth 20000 in
private theorem block9 : (List.range' 225 25).all check = true := by
  decide +kernel

set_option maxRecDepth 20000 in
private theorem block10 : (List.range' 250 25).all check = true := by
  decide +kernel

set_option maxRecDepth 20000 in
private theorem block11 : (List.range' 275 25).all check = true := by
  decide +kernel

set_option maxRecDepth 20000 in
private theorem block12 : (List.range' 300 25).all check = true := by
  decide +kernel

set_option maxRecDepth 20000 in
private theorem block13 : (List.range' 325 25).all check = true := by
  decide +kernel

set_option maxRecDepth 20000 in
private theorem block14 : (List.range' 350 25).all check = true := by
  decide +kernel

set_option maxRecDepth 20000 in
private theorem block15 : (List.range' 375 25).all check = true := by
  decide +kernel

set_option maxRecDepth 20000 in
private theorem block16 : (List.range' 400 25).all check = true := by
  decide +kernel

set_option maxRecDepth 20000 in
private theorem block17 : (List.range' 425 25).all check = true := by
  decide +kernel

set_option maxRecDepth 20000 in
private theorem block18 : (List.range' 450 25).all check = true := by
  decide +kernel

set_option maxRecDepth 20000 in
private theorem block19 : (List.range' 475 25).all check = true := by
  decide +kernel

set_option maxRecDepth 20000 in
private theorem block20 : (List.range' 500 25).all check = true := by
  decide +kernel

set_option maxRecDepth 20000 in
private theorem block21 : (List.range' 525 25).all check = true := by
  decide +kernel

set_option maxRecDepth 20000 in
private theorem block22 : (List.range' 550 25).all check = true := by
  decide +kernel

set_option maxRecDepth 20000 in
private theorem block23 : (List.range' 575 25).all check = true := by
  decide +kernel

set_option maxRecDepth 20000 in
private theorem block24 : (List.range' 600 25).all check = true := by
  decide +kernel

set_option maxRecDepth 20000 in
private theorem block25 : (List.range' 625 25).all check = true := by
  decide +kernel

set_option maxRecDepth 20000 in
private theorem block26 : (List.range' 650 25).all check = true := by
  decide +kernel

set_option maxRecDepth 20000 in
private theorem block27 : (List.range' 675 25).all check = true := by
  decide +kernel

set_option maxRecDepth 20000 in
private theorem block28 : (List.range' 700 25).all check = true := by
  decide +kernel

set_option maxRecDepth 20000 in
private theorem block29 : (List.range' 725 25).all check = true := by
  decide +kernel

set_option maxRecDepth 20000 in
private theorem block30 : (List.range' 750 25).all check = true := by
  decide +kernel

set_option maxRecDepth 20000 in
private theorem block31 : (List.range' 775 25).all check = true := by
  decide +kernel

set_option maxRecDepth 20000 in
private theorem block32 : (List.range' 800 25).all check = true := by
  decide +kernel

set_option maxRecDepth 20000 in
private theorem block33 : (List.range' 825 25).all check = true := by
  decide +kernel

set_option maxRecDepth 20000 in
private theorem block34 : (List.range' 850 25).all check = true := by
  decide +kernel

set_option maxRecDepth 20000 in
private theorem block35 : (List.range' 875 25).all check = true := by
  decide +kernel

set_option maxRecDepth 20000 in
private theorem block36 : (List.range' 900 25).all check = true := by
  decide +kernel

set_option maxRecDepth 20000 in
private theorem block37 : (List.range' 925 25).all check = true := by
  decide +kernel

set_option maxRecDepth 20000 in
private theorem block38 : (List.range' 950 25).all check = true := by
  decide +kernel

set_option maxRecDepth 20000 in
private theorem block39 : (List.range' 975 25).all check = true := by
  decide +kernel

set_option maxRecDepth 20000 in
private theorem block40 : (List.range' 1000 25).all check = true := by
  decide +kernel

set_option maxRecDepth 20000 in
private theorem block41 : (List.range' 1025 25).all check = true := by
  decide +kernel

set_option maxRecDepth 20000 in
private theorem block42 : (List.range' 1050 25).all check = true := by
  decide +kernel

set_option maxRecDepth 20000 in
private theorem block43 : (List.range' 1075 25).all check = true := by
  decide +kernel

set_option maxRecDepth 20000 in
private theorem block44 : (List.range' 1100 25).all check = true := by
  decide +kernel

set_option maxRecDepth 20000 in
private theorem block45 : (List.range' 1125 25).all check = true := by
  decide +kernel

set_option maxRecDepth 20000 in
private theorem block46 : (List.range' 1150 25).all check = true := by
  decide +kernel

set_option maxRecDepth 20000 in
private theorem block47 : (List.range' 1175 25).all check = true := by
  decide +kernel

set_option maxRecDepth 20000 in
private theorem block48 : (List.range' 1200 25).all check = true := by
  decide +kernel

private theorem block_checked (i : ℕ) (hi : i < 49) :
    (List.range' (25 * i) 25).all check = true := by
  interval_cases i
  · exact block0
  · exact block1
  · exact block2
  · exact block3
  · exact block4
  · exact block5
  · exact block6
  · exact block7
  · exact block8
  · exact block9
  · exact block10
  · exact block11
  · exact block12
  · exact block13
  · exact block14
  · exact block15
  · exact block16
  · exact block17
  · exact block18
  · exact block19
  · exact block20
  · exact block21
  · exact block22
  · exact block23
  · exact block24
  · exact block25
  · exact block26
  · exact block27
  · exact block28
  · exact block29
  · exact block30
  · exact block31
  · exact block32
  · exact block33
  · exact block34
  · exact block35
  · exact block36
  · exact block37
  · exact block38
  · exact block39
  · exact block40
  · exact block41
  · exact block42
  · exact block43
  · exact block44
  · exact block45
  · exact block46
  · exact block47
  · exact block48

private theorem checked (p : ℕ) (hp : p ≤ 1223) : check p = true := by
  have h := block_checked (p / 25) (by omega)
  apply (List.all_eq_true.mp h) p
  apply List.mem_range'_1.mpr
  omega

private theorem prime_cases {p : ℕ} (hp : p.Prime) (hb : p ≤ 1223) :
    p ^ expected p ∣ (p - 1).factorial + 1 ∧
      ((p - 1).factorial + 1).factorization p = expected p := by
  let e := expected p
  have he : 0 < e ∧ e + 1 ≤ 3 := by unfold e expected; split <;> decide
  have hc := checked p hb
  unfold check at hc
  rw [if_pos hp, evalNat_eq] at hc
  obtain ⟨hlo, hhi⟩ := of_decide_eq_true hc
  have hdiv := (dvd_residue p e (by omega : e ≤ 3)).mpr hlo
  have hnondvd := mt (dvd_residue p (e + 1) he.2).mp hhi
  have hnonzero : (p - 1).factorial + 1 ≠ 0 := by omega
  rw [hp.pow_dvd_iff_le_factorization hnonzero] at hnondvd
  have hle := (hp.pow_dvd_iff_le_factorization hnonzero).mp hdiv
  exact ⟨hdiv, by change ((p - 1).factorial + 1).factorization p = e; omega⟩

private theorem counted {a b k i : ℕ} (h : Nat.count Nat.Prime a = k)
    (hgap : Nat.count (fun t => Nat.Prime (a + t)) b = i) :
    Nat.count Nat.Prime (a + b) = k + i := by
  rw [Nat.count_add Nat.Prime, h, hgap]

private theorem count0 : Nat.count Nat.Prime 0 = 0 := by simp
private theorem count5 : Nat.count Nat.Prime 5 = 2 :=
  counted (b := 5) (i := 2) count0 (by decide +kernel)
private theorem count13 : Nat.count Nat.Prime 13 = 5 :=
  counted (b := 8) (i := 3) count5 (by decide +kernel)
private theorem count40 : Nat.count Nat.Prime 40 = 12 :=
  counted (b := 27) (i := 7) count13 (by decide +kernel)
private theorem count80 : Nat.count Nat.Prime 80 = 22 :=
  counted (b := 40) (i := 10) count40 (by decide +kernel)
private theorem count120 : Nat.count Nat.Prime 120 = 30 :=
  counted (b := 40) (i := 8) count80 (by decide +kernel)
private theorem count160 : Nat.count Nat.Prime 160 = 37 :=
  counted (b := 40) (i := 7) count120 (by decide +kernel)
private theorem count200 : Nat.count Nat.Prime 200 = 46 :=
  counted (b := 40) (i := 9) count160 (by decide +kernel)
private theorem count240 : Nat.count Nat.Prime 240 = 52 :=
  counted (b := 40) (i := 6) count200 (by decide +kernel)
private theorem count280 : Nat.count Nat.Prime 280 = 59 :=
  counted (b := 40) (i := 7) count240 (by decide +kernel)
private theorem count320 : Nat.count Nat.Prime 320 = 66 :=
  counted (b := 40) (i := 7) count280 (by decide +kernel)
private theorem count360 : Nat.count Nat.Prime 360 = 72 :=
  counted (b := 40) (i := 6) count320 (by decide +kernel)
private theorem count400 : Nat.count Nat.Prime 400 = 78 :=
  counted (b := 40) (i := 6) count360 (by decide +kernel)
private theorem count440 : Nat.count Nat.Prime 440 = 85 :=
  counted (b := 40) (i := 7) count400 (by decide +kernel)
private theorem count480 : Nat.count Nat.Prime 480 = 92 :=
  counted (b := 40) (i := 7) count440 (by decide +kernel)
private theorem count520 : Nat.count Nat.Prime 520 = 97 :=
  counted (b := 40) (i := 5) count480 (by decide +kernel)
private theorem count560 : Nat.count Nat.Prime 560 = 102 :=
  counted (b := 40) (i := 5) count520 (by decide +kernel)
private theorem count563 : Nat.count Nat.Prime 563 = 102 :=
  counted (b := 3) (i := 0) count560 (by decide +kernel)
private theorem count600 : Nat.count Nat.Prime 600 = 109 :=
  counted (b := 37) (i := 7) count563 (by decide +kernel)
private theorem count640 : Nat.count Nat.Prime 640 = 115 :=
  counted (b := 40) (i := 6) count600 (by decide +kernel)
private theorem count680 : Nat.count Nat.Prime 680 = 123 :=
  counted (b := 40) (i := 8) count640 (by decide +kernel)
private theorem count720 : Nat.count Nat.Prime 720 = 128 :=
  counted (b := 40) (i := 5) count680 (by decide +kernel)
private theorem count760 : Nat.count Nat.Prime 760 = 134 :=
  counted (b := 40) (i := 6) count720 (by decide +kernel)
private theorem count800 : Nat.count Nat.Prime 800 = 139 :=
  counted (b := 40) (i := 5) count760 (by decide +kernel)
private theorem count840 : Nat.count Nat.Prime 840 = 146 :=
  counted (b := 40) (i := 7) count800 (by decide +kernel)
private theorem count880 : Nat.count Nat.Prime 880 = 151 :=
  counted (b := 40) (i := 5) count840 (by decide +kernel)
private theorem count920 : Nat.count Nat.Prime 920 = 157 :=
  counted (b := 40) (i := 6) count880 (by decide +kernel)
private theorem count960 : Nat.count Nat.Prime 960 = 162 :=
  counted (b := 40) (i := 5) count920 (by decide +kernel)
private theorem count1000 : Nat.count Nat.Prime 1000 = 168 :=
  counted (b := 40) (i := 6) count960 (by decide +kernel)
private theorem count1040 : Nat.count Nat.Prime 1040 = 175 :=
  counted (b := 40) (i := 7) count1000 (by decide +kernel)
private theorem count1080 : Nat.count Nat.Prime 1080 = 180 :=
  counted (b := 40) (i := 5) count1040 (by decide +kernel)
private theorem count1120 : Nat.count Nat.Prime 1120 = 187 :=
  counted (b := 40) (i := 7) count1080 (by decide +kernel)
private theorem count1160 : Nat.count Nat.Prime 1160 = 191 :=
  counted (b := 40) (i := 4) count1120 (by decide +kernel)
private theorem count1200 : Nat.count Nat.Prime 1200 = 196 :=
  counted (b := 40) (i := 5) count1160 (by decide +kernel)
private theorem count1224 : Nat.count Nat.Prime 1224 = 200 :=
  counted (b := 24) (i := 4) count1200 (by decide +kernel)

private theorem at_rank (p n : ℕ) (hp : p.Prime) (hc : Nat.count Nat.Prime p = n - 1) :
    pr n = p := by
  unfold pr
  rw [← hc]
  exact Nat.nth_count hp

private theorem pr3 : pr 3 = 5 := at_rank 5 3 (by decide) count5
private theorem pr6 : pr 6 = 13 := at_rank 13 6 (by decide) count13
set_option maxRecDepth 8192 in
private theorem pr103 : pr 103 = 563 := at_rank 563 103 (by decide) count563

private theorem pr_inj {x y : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) (h : pr x = pr y) : x = y := by
  have h' := Nat.nth_injective Nat.infinite_setOfPred_prime h
  omega

private theorem exceptional_iff {n : ℕ} (hn : 1 ≤ n) :
    (pr n = 5 ∨ pr n = 13 ∨ pr n = 563) ↔ n = 3 ∨ n = 6 ∨ n = 103 := by
  constructor
  · rintro (h | h | h)
    · exact Or.inl (pr_inj hn (by decide) (h.trans pr3.symm))
    · exact Or.inr (Or.inl (pr_inj hn (by decide) (h.trans pr6.symm)))
    · exact Or.inr (Or.inr (pr_inj hn (by decide) (h.trans pr103.symm)))
  · rintro (rfl | rfl | rfl)
    · exact Or.inl pr3
    · exact Or.inr (Or.inl pr6)
    · exact Or.inr (Or.inr pr103)

theorem OMA.solution : OMA.R_oeis_a383578_R1.H1 := by
  intro n hn hb
  have hp : (pr n).Prime := Nat.prime_nth_prime _
  have hcount : n - 1 < Nat.count Nat.Prime 1224 := by rw [count1224]; omega
  have hbound : pr n ≤ 1223 := by
    unfold pr
    exact Nat.le_of_lt_succ (Nat.nth_lt_of_lt_count hcount)
  obtain ⟨hdiv, hfac⟩ := prime_cases hp hbound
  have he : expected (pr n) ≠ 0 := by unfold expected; split <;> decide
  have hpdvd : pr n ∣ (pr n - 1).factorial + 1 :=
    (dvd_pow_self (pr n) he).trans hdiv
  rw [smooth_single hp hpdvd, hfac]
  by_cases hx : n = 3 ∨ n = 6 ∨ n = 103
  · simp [expected, hx, (exceptional_iff hn).mpr hx]
  · simp [expected, hx, mt (exceptional_iff hn).mp hx]
