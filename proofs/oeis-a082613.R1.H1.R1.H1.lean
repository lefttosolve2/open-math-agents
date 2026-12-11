import OMAReductions.R_oeis_a082613_R1_H1_R1

/-!
# Comparison of 2-power and 3-power palindromes when 29 ≤ n ≤ 40

The 2-power witnesses are entries in the OEIS A082613 table by Resta,
with the entries through 39 from Wu. The proof checks their positivity,
palindrome symmetry, and divisibility. For smaller positive multiples of
3^n, a mismatch already appears among the five outside pairs of digits.
The checker uses arithmetic on those digit positions and processes the
multipliers in blocks of 128, including the final partial block.
-/

open OMA.S_oeis_a082613

private theorem digit_getD (p i : ℕ) : (Nat.digits 10 p).getD i 0 = (p / 10^i) % 10 := by
  induction i generalizing p with
  | zero =>
      by_cases h : p = 0
      · simp [h]
      · rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 10) h, List.getD_cons_zero]
        simp
  | succ i ih =>
      by_cases h : p = 0
      · simp [h]
      · rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 10) h, List.getD_cons_succ,
          ih, Nat.div_div_eq_div_mul, pow_succ']

private theorem mirrored {p i : ℕ} (hpos : 0 < p) (hpal : IsDecimalPalindrome p)
    (hi : i ≤ Nat.log 10 p) :
    (p / 10^i) % 10 = (p / 10^(Nat.log 10 p - i)) % 10 := by
  change (Nat.digits 10 p).reverse = Nat.digits 10 p at hpal
  have hlen := Nat.length_digits 10 p (by decide) hpos.ne'
  have hs : i + (Nat.log 10 p - i) + 1 = (Nat.digits 10 p).length := by omega
  have h := List.getElem?_reverse' (l := Nat.digits 10 p) hs
  rw [hpal] at h
  have hd := congrArg (fun a : Option ℕ => a.getD 0) h
  simpa only [← List.getD_eq_getElem?_getD, digit_getD] using hd

/-- A necessary palindrome test using only five pairs of positions and no decimal list allocation. -/
private def mirrorGate (p : ℕ) : Bool :=
  let last := Nat.log 10 p
  (List.range 5).all fun i => if i ≤ last then
    (p / 10^i) % 10 == (p / 10^(last-i)) % 10 else true

private theorem mirrorGate_true {p : ℕ} (hp : 0 < p) (hpal : IsDecimalPalindrome p) :
    mirrorGate p = true := by
  apply List.all_eq_true.mpr
  intro i _
  by_cases hi : i ≤ Nat.log 10 p
  · simp only [if_pos hi, mirrored hp hpal hi, beq_self_eq_true]
  · simp only [if_neg hi]

private theorem noSmallCandidate {n y N P : ℕ}
    (hy : 0 < y ∧ IsDecimalPalindrome y ∧ 2^n ∣ y ∧ y ≤ 3^n*N)
    (asserted : ∀ j < N, 0 < j → mirrorGate (3^n*j) = false)
    (hp : 0 < P) (hpal : IsDecimalPalindrome P) (hdvd : 3^n ∣ P) :
    ∃ z : ℕ, 0 < z ∧ IsDecimalPalindrome z ∧ 2^n ∣ z ∧ z ≤ P := by
  refine ⟨y,hy.1,hy.2.1,hy.2.2.1,?_⟩
  by_contra! hsmall
  obtain ⟨j,rfl⟩ := hdvd
  have hj : 0 < j := by
    by_contra! h
    have he : j = 0 := by omega
    simp [he] at hp
  have hjN : j < N := Nat.lt_of_mul_lt_mul_left (hsmall.trans_le hy.2.2.2)
  exact Bool.false_ne_true ((asserted j hjN hj).symm.trans (mirrorGate_true hp hpal))

private theorem recoverCheck {n N j : ℕ} (hj : j < N) (hj0 : 0 < j)
    (check : ((List.range' (128*(j/128)) 128).all
      (fun z => if z=0 ∨ N≤z then true else !(mirrorGate (3^n*z)))) = true) :
    mirrorGate (3^n*j) = false := by
  have hmem : j ∈ List.range' (128*(j/128)) 128 := by
    apply List.mem_range'_1.mpr
    have hm := Nat.mod_lt j (by decide : 0 < 128)
    have he := Nat.mod_add_div j 128
    omega
  have h := List.all_eq_true.mp check j hmem
  have hskip : ¬ (j = 0 ∨ N ≤ j) := by omega
  simpa [hskip] using h

set_option maxRecDepth 10240 in
set_option maxHeartbeats 0 in
private theorem bound29 (j : ℕ) (hj : j < 927) (hj0 : 0 < j) :
    mirrorGate (3^29*j) = false := by
  let block : Fin 8 := ⟨j/128, by omega⟩
  have hcheck (t : Fin 8) : ((List.range' (128*t.val) 128).all
      (fun z => if z=0 ∨ 927≤z then true else !(mirrorGate (3^29*z)))) = true := by
    fin_cases t <;> decide +kernel
  exact recoverCheck hj hj0 (hcheck block)

set_option maxRecDepth 10240 in
set_option maxHeartbeats 0 in
private theorem bound30 (j : ℕ) (hj : j < 309) (hj0 : 0 < j) :
    mirrorGate (3^30*j) = false := by
  let block : Fin 3 := ⟨j/128, by omega⟩
  have hcheck (t : Fin 3) : ((List.range' (128*t.val) 128).all
      (fun z => if z=0 ∨ 309≤z then true else !(mirrorGate (3^30*z)))) = true := by
    fin_cases t <;> decide +kernel
  exact recoverCheck hj hj0 (hcheck block)

set_option maxRecDepth 10240 in
set_option maxHeartbeats 0 in
private theorem bound31 (j : ℕ) (hj : j < 1361) (hj0 : 0 < j) :
    mirrorGate (3^31*j) = false := by
  let block : Fin 11 := ⟨j/128, by omega⟩
  have hcheck (t : Fin 11) : ((List.range' (128*t.val) 128).all
      (fun z => if z=0 ∨ 1361≤z then true else !(mirrorGate (3^31*z)))) = true := by
    fin_cases t <;> decide +kernel
  exact recoverCheck hj hj0 (hcheck block)

set_option maxRecDepth 10240 in
set_option maxHeartbeats 0 in
private theorem bound32 (j : ℕ) (hj : j < 2629) (hj0 : 0 < j) :
    mirrorGate (3^32*j) = false := by
  let block : Fin 21 := ⟨j/128, by omega⟩
  have hcheck (t : Fin 21) : ((List.range' (128*t.val) 128).all
      (fun z => if z=0 ∨ 2629≤z then true else !(mirrorGate (3^32*z)))) = true := by
    fin_cases t <;> decide +kernel
  exact recoverCheck hj hj0 (hcheck block)

set_option maxRecDepth 10240 in
set_option maxHeartbeats 0 in
private theorem bound33 (j : ℕ) (hj : j < 877) (hj0 : 0 < j) :
    mirrorGate (3^33*j) = false := by
  let block : Fin 7 := ⟨j/128, by omega⟩
  have hcheck (t : Fin 7) : ((List.range' (128*t.val) 128).all
      (fun z => if z=0 ∨ 877≤z then true else !(mirrorGate (3^33*z)))) = true := by
    fin_cases t <;> decide +kernel
  exact recoverCheck hj hj0 (hcheck block)

set_option maxRecDepth 10240 in
set_option maxHeartbeats 0 in
private theorem bound34 (j : ℕ) (hj : j < 4846) (hj0 : 0 < j) :
    mirrorGate (3^34*j) = false := by
  let block : Fin 38 := ⟨j/128, by omega⟩
  have hcheck (t : Fin 38) : ((List.range' (128*t.val) 128).all
      (fun z => if z=0 ∨ 4846≤z then true else !(mirrorGate (3^34*z)))) = true := by
    fin_cases t <;> decide +kernel
  exact recoverCheck hj hj0 (hcheck block)

set_option maxRecDepth 10240 in
set_option maxHeartbeats 0 in
private theorem bound35 (j : ℕ) (hj : j < 4387) (hj0 : 0 < j) :
    mirrorGate (3^35*j) = false := by
  let block : Fin 35 := ⟨j/128, by omega⟩
  have hcheck (t : Fin 35) : ((List.range' (128*t.val) 128).all
      (fun z => if z=0 ∨ 4387≤z then true else !(mirrorGate (3^35*z)))) = true := by
    fin_cases t <;> decide +kernel
  exact recoverCheck hj hj0 (hcheck block)

set_option maxRecDepth 10240 in
set_option maxHeartbeats 0 in
private theorem bound36 (j : ℕ) (hj : j < 1463) (hj0 : 0 < j) :
    mirrorGate (3^36*j) = false := by
  let block : Fin 12 := ⟨j/128, by omega⟩
  have hcheck (t : Fin 12) : ((List.range' (128*t.val) 128).all
      (fun z => if z=0 ∨ 1463≤z then true else !(mirrorGate (3^36*z)))) = true := by
    fin_cases t <;> decide +kernel
  exact recoverCheck hj hj0 (hcheck block)

set_option maxRecDepth 10240 in
set_option maxHeartbeats 0 in
private theorem bound37 (j : ℕ) (hj : j < 1504) (hj0 : 0 < j) :
    mirrorGate (3^37*j) = false := by
  let block : Fin 12 := ⟨j/128, by omega⟩
  have hcheck (t : Fin 12) : ((List.range' (128*t.val) 128).all
      (fun z => if z=0 ∨ 1504≤z then true else !(mirrorGate (3^37*z)))) = true := by
    fin_cases t <;> decide +kernel
  exact recoverCheck hj hj0 (hcheck block)

set_option maxRecDepth 10240 in
set_option maxHeartbeats 0 in
private theorem bound38 (j : ℕ) (hj : j < 638) (hj0 : 0 < j) :
    mirrorGate (3^38*j) = false := by
  let block : Fin 5 := ⟨j/128, by omega⟩
  have hcheck (t : Fin 5) : ((List.range' (128*t.val) 128).all
      (fun z => if z=0 ∨ 638≤z then true else !(mirrorGate (3^38*z)))) = true := by
    fin_cases t <;> decide +kernel
  exact recoverCheck hj hj0 (hcheck block)

set_option maxRecDepth 10240 in
set_option maxHeartbeats 0 in
private theorem bound39 (j : ℕ) (hj : j < 213) (hj0 : 0 < j) :
    mirrorGate (3^39*j) = false := by
  let block : Fin 2 := ⟨j/128, by omega⟩
  have hcheck (t : Fin 2) : ((List.range' (128*t.val) 128).all
      (fun z => if z=0 ∨ 213≤z then true else !(mirrorGate (3^39*z)))) = true := by
    fin_cases t <;> decide +kernel
  exact recoverCheck hj hj0 (hcheck block)

set_option maxRecDepth 10240 in
set_option maxHeartbeats 0 in
private theorem bound40 (j : ℕ) (hj : j < 1790) (hj0 : 0 < j) :
    mirrorGate (3^40*j) = false := by
  let block : Fin 14 := ⟨j/128, by omega⟩
  have hcheck (t : Fin 14) : ((List.range' (128*t.val) 128).all
      (fun z => if z=0 ∨ 1790≤z then true else !(mirrorGate (3^40*z)))) = true := by
    fin_cases t <;> decide +kernel
  exact recoverCheck hj hj0 (hcheck block)

theorem OMA.solution : OMA.R_oeis_a082613_R1_H1_R1.H1 := by
  intro n P hn hlo hp _ hpal hdvd
  interval_cases n
  · exact noSmallCandidate (y := 63556806860865536) (N := 927) (by unfold IsDecimalPalindrome; decide +kernel) bound29 hp hpal hdvd
  · exact noSmallCandidate (y := 63556806860865536) (N := 309) (by unfold IsDecimalPalindrome; decide +kernel) bound30 hp hpal hdvd
  · exact noSmallCandidate (y := 840261068860162048) (N := 1361) (by unfold IsDecimalPalindrome; decide +kernel) bound31 hp hpal hdvd
  · exact noSmallCandidate (y := 4870324782874230784) (N := 2629) (by unfold IsDecimalPalindrome; decide +kernel) bound32 hp hpal hdvd
  · exact noSmallCandidate (y := 4870324782874230784) (N := 877) (by unfold IsDecimalPalindrome; decide +kernel) bound33 hp hpal hdvd
  · exact noSmallCandidate (y := 80811365088056311808) (N := 4846) (by unfold IsDecimalPalindrome; decide +kernel) bound34 hp hpal hdvd
  · exact noSmallCandidate (y := 219473097999790374912) (N := 4387) (by unfold IsDecimalPalindrome; decide +kernel) bound35 hp hpal hdvd
  · exact noSmallCandidate (y := 219473097999790374912) (N := 1463) (by unfold IsDecimalPalindrome; decide +kernel) bound36 hp hpal hdvd
  · exact noSmallCandidate (y := 677150746919647051776) (N := 1504) (by unfold IsDecimalPalindrome; decide +kernel) bound37 hp hpal hdvd
  · exact noSmallCandidate (y := 861170800636008071168) (N := 638) (by unfold IsDecimalPalindrome; decide +kernel) bound38 hp hpal hdvd
  · exact noSmallCandidate (y := 861170800636008071168) (N := 213) (by unfold IsDecimalPalindrome; decide +kernel) bound39 hp hpal hdvd
  · exact noSmallCandidate (y := 21753214173137141235712) (N := 1790) (by unfold IsDecimalPalindrome; decide +kernel) bound40 hp hpal hdvd
