import OMAReductions.R_oeis_a136863_R1_H1_R1_H3_R1

/-!
# Restricted digits at both ends of a square

For a putative root x = 1000*v + 71, its square is 10*image(v) + 1.
Start with v ending in 001 and beginning in 414 or 417. Prune upper blocks
using the interval between consecutive squares of prefixes, and lower blocks
using the two extra stable digits in the polynomial image. A finite check of
the middle digits then excludes all v with at most 32 decimal digits.
For larger v the remaining ten-digit prefixes and suffixes are listed below.

This uses the upstream square_bounds, last_ok, and div_ok lemmas.
Credit: @Rhunvan.
-/

namespace OMA.R_oeis_a136863_R1_H1_R1_H3_R1_H2_R1

open OMA.S_oeis_a136863 (UsesDigits)
open OMA.R_oeis_a136863_R1 (last_ok div_ok)
open OMA.R_oeis_a136863_R1_H1_R1_H3_R1 (square_bounds)

private def image (v : ℕ) := 2*(7+100*v) + 10*(7+100*v)^2

private def alphabet : List ℕ := [0,1,4,7]

private def digitOK (d : ℕ) : Bool := d == 0 || d == 1 || d == 4 || d == 7

private theorem last_mem {x : ℕ} (h : UsesDigits x) : x%10 ∈ alphabet := by
  simpa [alphabet] using last_ok h

private theorem last_test {x : ℕ} (h : UsesDigits x) : digitOK (x%10) = true := by
  rcases last_ok h with e | e | e | e <;> simp [digitOK, e]

private def digitsOK : ℕ → ℕ → Bool
  | 0, _ => true
  | k+1, x => digitOK (x%10) && digitsOK k (x/10)

private theorem digits_test {x : ℕ} (h : UsesDigits x) (k : ℕ) : digitsOK k x = true := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => simp [digitsOK, last_test h, ih (by simpa using div_ok h 1)]

/-- For an upper prefix a, a truncation z of the image lies in [a²,(a+1)²).
Its own upper digits must occur in this short interval of quotients. -/
private def prefixOK (k a : ℕ) : Bool :=
  let unit := 10^(k+2)
  let lo := a^2 / unit
  let hi := ((a+1)^2-1) / unit
  (List.range (hi+1-lo)).any fun i => digitsOK (k+6) (lo+i)

private theorem prefix_test {v : ℕ} (hf : UsesDigits (image v)) (t k : ℕ) :
    prefixOK k (v/10^t) = true := by
  let a := v/10^t
  let z := image v / (100000*(10^t)^2)
  have hz : UsesDigits z := by
    have h := div_ok hf (5+t+t)
    simpa only [pow_add, show (10:ℕ)^5=100000 by decide, Nat.mul_assoc, ← pow_two] using h
  have bounds : a^2 ≤ z ∧ z < (a+1)^2 := square_bounds (by positivity) rfl
  let u := 10^(k+2)
  have lower : a^2/u ≤ z/u := Nat.div_le_div_right bounds.1
  have upper : z/u ≤ ((a+1)^2-1)/u := Nat.div_le_div_right (by omega)
  apply List.any_eq_true.mpr
  refine ⟨z/u-a^2/u, List.mem_range.mpr (by change z/u-a^2/u < ((a+1)^2-1)/u+1-a^2/u; omega), ?_⟩
  change digitsOK (k+6) (a^2/u+(z/u-a^2/u))=true
  rw [Nat.add_sub_of_le lower]
  exact digits_test (div_ok hz (k+2)) _

/-- Upper prefixes, starting with the three digits in the chosen root. -/
private def highs (root : ℕ) : ℕ → List ℕ
  | 0 => [root]
  | k+1 => ((highs root k).flatMap fun a => alphabet.map fun d => 10*a+d).filter (prefixOK (k+1))

private theorem high_mem {v root : ℕ} (hv : UsesDigits v) (hf : UsesDigits (image v))
    (k t : ℕ) (h : v/10^(t+k)=root) : v/10^t ∈ highs root k := by
  induction k generalizing t with
  | zero => simpa [highs] using h
  | succ k ih =>
    let x := v/10^t
    have hx : UsesDigits x := div_ok hv t
    have hp := ih (t+1) (by simpa only [show t+1+k=t+(k+1) by omega] using h)
    have hdiv : v/10^(t+1) = x/10 := by simp [x,pow_succ,Nat.div_div_eq_div_mul]
    rw [hdiv] at hp
    apply List.mem_filter.mpr
    refine ⟨List.mem_flatMap.mpr ⟨x/10,hp,List.mem_map.mpr ⟨x%10,last_mem hx,?_⟩⟩,prefix_test hf t (k+1)⟩
    change 10*(x/10)+x%10=x
    omega

private theorem image_mod {v r m : ℕ} (e : v ≡ r [MOD m]) :
    image v ≡ image r [MOD 100*m] := by
  have poly (n : ℕ) : image n = 100*(1000*n^2+142*n)+504 := by unfold image; ring
  rw [poly,poly]
  exact ((((e.pow 2).mul_left 1000).add (e.mul_left 142)).mul_left' 100).add_right 504

private def suffixOK (k b : ℕ) : Bool := digitOK (image b / 10^(k+5) % 10)

private theorem suffix_test {v : ℕ} (hf : UsesDigits (image v)) (k : ℕ) :
    suffixOK k (v % (10^(3+k)*10)) = true := by
  let m := 10^(3+k)*10
  have mod := image_mod (Nat.mod_modEq v m)
  have mult : 100*m = 10^(k+5)*10 := by dsimp [m]; rw [pow_add,pow_add]; ring
  rw [mult] at mod
  change image (v%m) % (10^(k+5)*10) = image v % (10^(k+5)*10) at mod
  have dig := congrArg (fun n => n / 10^(k+5)) mod
  simp only [Nat.mod_mul_right_div_self] at dig
  change digitOK (image (v%m)/10^(k+5)%10) = true
  rw [dig]
  exact last_test (div_ok hf (k+5))

/-- Lower blocks, starting with the three digits 001. Leading zeros are kept
by recording the width in the exponent, independently of the residue value. -/
private def lows : ℕ → List ℕ
  | 0 => [1]
  | k+1 => ((lows k).flatMap fun b => alphabet.map fun d => b+10^(3+k)*d).filter (suffixOK k)

private theorem low_mem {v : ℕ} (hm : v%1000=1) (hv : UsesDigits v) (hf : UsesDigits (image v))
    (k : ℕ) : v % 10^(3+k) ∈ lows k := by
  induction k with
  | zero => simpa [lows] using hm
  | succ k ih =>
    let m := 10^(3+k)
    rw [show 3+(k+1)=3+k+1 by omega, pow_succ]
    apply List.mem_filter.mpr
    refine ⟨List.mem_flatMap.mpr ⟨v%m,ih,List.mem_map.mpr ⟨v/m%10,last_mem (div_ok hv (3+k)),?_⟩⟩,suffix_test hf k⟩
    have h := Nat.mod_add_div (v%(m*10)) m
    rw [Nat.mod_mod_of_dvd _ (dvd_mul_right m 10),Nat.mod_mul_right_div_self] at h
    exact h

private theorem low_three {q : ℕ} (hq : UsesDigits q) : digitsOK 3 (q%1000)=true := by
  have d0 := last_test hq
  have d1 := last_test (div_ok hq 1)
  have d2 := last_test (div_ok hq 2)
  norm_num at d1 d2
  change digitOK (q%1000%10) && (digitOK (q%1000/10%10) && (digitOK (q%1000/10/10%10) && true)) = true
  rw [show q%1000%10=q%10 by omega,show q%1000/10%10=q/10%10 by omega,
      show q%1000/10/10%10=q/100%10 by omega,d0,d1,d2]
  rfl

/-- Three middle digits depend on the lower block and only the last three
upper digits. Screen each such group before checking the remaining pairs. -/
private def clear (root h l : ℕ) : Bool :=
  let base := 10^(3+l)
  let shift := 100*base
  let tops := highs root h
  ((tops.map (·%1000)).eraseDups).all fun tag =>
    let bs := (lows l).filter fun b => digitsOK 3 (image (tag*base+b) / shift % 1000)
    (tops.filter (fun a => a%1000 == tag)).all fun a => bs.all fun b =>
      !(digitsOK (2*(h+l+8)) (image (a*base+b) / (shift*1000)))

private theorem clear_sound {v root : ℕ} (hm : v%1000=1) (hv : UsesDigits v)
    (hf : UsesDigits (image v)) (h l : ℕ) (hr : v/10^(3+l+h)=root) (ok : clear root h l=true) : False := by
  let B := 10^(3+l)
  let a := v/B
  let b := v%B
  let t := a%1000
  have rep : a*B+b=v := by dsimp [a,b]; rw [Nat.mul_comm,Nat.add_comm]; exact Nat.mod_add_div _ _
  have memA : a ∈ highs root h := high_mem hv hf h (3+l) hr
  have memB : b ∈ lows l := low_mem hm hv hf l
  have tag : t ∈ ((highs root h).map (·%1000)).eraseDups :=
    List.mem_eraseDups.mpr (List.mem_map.mpr ⟨a,memA,rfl⟩)
  have hs : 100*B = 10^(5+l) := by dsimp [B]; rw [pow_add,pow_add]; ring
  have hs3 : 100*B*1000 = 10^(8+l) := by dsimp [B]; rw [pow_add,pow_add]; ring
  have e : t*B+b ≡ v [MOD 1000*B] := rep ▸ ((Nat.mod_modEq a 1000).mul_right' B).add_right b
  have mod := image_mod e
  rw [show 100*(1000*B)=100*B*1000 by ring] at mod
  change image (t*B+b) % (100*B*1000) = image v % (100*B*1000) at mod
  have mid := congrArg (fun x => x/(100*B)) mod
  simp only [Nat.mod_mul_right_div_self] at mid
  have positive : digitsOK 3 (image (t*B+b) / (100*B) % 1000) = true := by
    rw [mid,hs]; exact low_three (div_ok hf (5+l))
  have row := List.all_eq_true.mp ok t tag
  have block := List.all_eq_true.mp row a (List.mem_filter.mpr ⟨memA,by simp [t]⟩)
  have result := List.all_eq_true.mp block b (List.mem_filter.mpr ⟨memB,positive⟩)
  change (!digitsOK (2*(h+l+8)) (image (a*B+b)/(100*B*1000)))=true at result
  rw [rep,hs3,digits_test (div_ok hf (8+l))] at result
  contradiction

private def testLength (j : ℕ) : Bool :=
  let l := (j-3)/2
  let h := j-3-l
  clear 414 h l && clear 417 h l

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
private theorem test_3 : testLength 3 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
private theorem test_4 : testLength 4 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
private theorem test_5 : testLength 5 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
private theorem test_6 : testLength 6 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
private theorem test_7 : testLength 7 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
private theorem test_8 : testLength 8 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
private theorem test_9 : testLength 9 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
private theorem test_10 : testLength 10 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
private theorem test_11 : testLength 11 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
private theorem test_12 : testLength 12 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
private theorem test_13 : testLength 13 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
private theorem test_14 : testLength 14 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
private theorem test_15 : testLength 15 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
private theorem test_16 : testLength 16 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
private theorem test_17 : testLength 17 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
private theorem test_18 : testLength 18 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
private theorem test_19 : testLength 19 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
private theorem test_20 : testLength 20 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
private theorem test_21 : testLength 21 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
private theorem test_22 : testLength 22 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
private theorem test_23 : testLength 23 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
private theorem test_24 : testLength 24 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
private theorem test_25 : testLength 25 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
private theorem test_26 : testLength 26 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
private theorem test_27 : testLength 27 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
private theorem test_28 : testLength 28 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
private theorem test_29 : testLength 29 = true := by decide +kernel

private theorem within_range {j : ℕ} (lo : 3 ≤ j) (hi : j ≤ 29) : testLength j = true := by
  interval_cases j
  · exact test_3
  · exact test_4
  · exact test_5
  · exact test_6
  · exact test_7
  · exact test_8
  · exact test_9
  · exact test_10
  · exact test_11
  · exact test_12
  · exact test_13
  · exact test_14
  · exact test_15
  · exact test_16
  · exact test_17
  · exact test_18
  · exact test_19
  · exact test_20
  · exact test_21
  · exact test_22
  · exact test_23
  · exact test_24
  · exact test_25
  · exact test_26
  · exact test_27
  · exact test_28
  · exact test_29

/-- The check of all middle blocks for a bounded prefix position. -/
theorem finite_exclusion {v j : ℕ} (hm : v%1000=1) (hv : UsesDigits v)
    (hr : v/10^j=414 ∨ v/10^j=417) (hj : j ≤ 29) : ¬ UsesDigits (2*(7+100*v)+10*(7+100*v)^2) := by
  intro hf
  by_cases low : 3 ≤ j
  · let l := (j-3)/2
    let h := j-3-l
    have eq : 3+l+h=j := by dsimp [h,l]; omega
    have both := Bool.and_eq_true_iff.mp (within_range low hj)
    rcases hr with e | e
    · exact clear_sound hm hv hf h l (by rw [eq,e]) both.1
    · exact clear_sound hm hv hf h l (by rw [eq,e]) both.2
  · have small : j ≤ 2 := by omega
    interval_cases j <;> norm_num at hr <;> omega

/-- In the original variable, no root in either selected family below the
stated bound has both its own digits and its square restricted to 0, 1, 4, 7. -/
theorem no_square_below {v j : ℕ} (hm : v%1000=1)
    (lead : v/10^j=414 ∨ v/10^j=417)
    (size : 1000*v+71 < 10^35) (digits : UsesDigits (1000*v+71)) :
    ¬ UsesDigits ((1000*v+71)^2) := by
  intro squared
  have lo : 100*10^j ≤ v := (Nat.le_div_iff_mul_le (by positivity)).mp (by omega)
  have hj : j ≤ 29 := by
    by_contra! bad
    have high := Nat.pow_le_pow_right (by decide : 0 < 10) (show 30 ≤ j by omega)
    norm_num at high size
    omega
  have vdigits := div_ok digits 3
  rw [show (10:ℕ)^3=1000 by decide, show (1000*v+71)/1000=v by omega] at vdigits
  have drop := div_ok squared 1
  have sq : (1000*v+71)^2 = image v*10+1 := by unfold image; ring
  rw [sq,pow_one,show (image v*10+1)/10=image v by omega] at drop
  exact finite_exclusion hm vdigits lead hj drop

/-- Large bases with the surviving ten-digit prefixes extending 414. -/
def H1 : Prop := ∀ v j : ℕ, 29 < j → UsesDigits v →
    v/10^(j-7) ∈ ([4140141440, 4140141444, 4140141471, 4140170010, 4140170014, 4140170017, 4140170407, 4140170411, 4140170770, 4140170771, 4140170774, 4140170777, 4140171140, 4140171141, 4140171144, 4140174044, 4140174047, 4140174114, 4140174400, 4140174401, 4140174404, 4140174410, 4140174440, 4140174441, 4140174477, 4140174771, 4140177701, 4140177707, 4140177710, 4140177747] : List ℕ) →
    v%10000000000 ∈ ([1, 7000000001, 1700000001, 4700000001, 170000001, 4470000001, 7470000001, 4017000001, 7017000001, 447000001, 7447000001, 747000001, 7747000001, 401700001, 7401700001, 4701700001, 7701700001, 1044700001, 1744700001, 74700001, 7074700001, 1774700001, 4774700001, 4040170001, 7040170001, 1740170001, 470170001, 7470170001, 1770170001, 4770170001, 4104470001, 7104470001, 4174470001, 7174470001, 4007470001, 7007470001, 1707470001, 177470001, 7177470001, 1477470001, 4477470001] : List ℕ) →
    ¬ UsesDigits (2*(7+100*v)+10*(7+100*v)^2)

/-- Large bases with the surviving ten-digit prefixes extending 417. -/
def H2 : Prop := ∀ v j : ℕ, 29 < j → UsesDigits v →
    v/10^(j-7) ∈ ([4171414714, 4171414717, 4171471011, 4171471017, 4171471047, 4171471100, 4171471101, 4171471104, 4171471140, 4171471444, 4171471447, 4177010174, 4177014141, 4177014174, 4177014177, 4177017007, 4177017010, 4177017011, 4177017014, 4177017047, 4177017404, 4177017410, 4177017414, 4177017440, 4177017441, 4177017717, 4177044410, 4177044411, 4177044414] : List ℕ) →
    v%10000000000 ∈ ([1, 7000000001, 1700000001, 4700000001, 170000001, 4470000001, 7470000001, 4017000001, 7017000001, 447000001, 7447000001, 747000001, 7747000001, 401700001, 7401700001, 4701700001, 7701700001, 1044700001, 1744700001, 74700001, 7074700001, 1774700001, 4774700001, 4040170001, 7040170001, 1740170001, 470170001, 7470170001, 1770170001, 4770170001, 4104470001, 7104470001, 4174470001, 7174470001, 4007470001, 7007470001, 1707470001, 177470001, 7177470001, 1477470001, 4477470001] : List ℕ) →
    ¬ UsesDigits (2*(7+100*v)+10*(7+100*v)^2)

theorem main : H1 → H2 → OMA.R_oeis_a136863_R1_H1_R1_H3_R1.H2 := by
  intro left right v j hm hv hr hf
  by_cases short : j ≤ 29
  · exact finite_exclusion hm hv hr short hf
  · have eq : j-7+7=j := by omega
    have low := low_mem hm hv hf 7
    have ls : lows 7 = ([1, 7000000001, 1700000001, 4700000001, 170000001, 4470000001, 7470000001, 4017000001, 7017000001, 447000001, 7447000001, 747000001, 7747000001, 401700001, 7401700001, 4701700001, 7701700001, 1044700001, 1744700001, 74700001, 7074700001, 1774700001, 4774700001, 4040170001, 7040170001, 1740170001, 470170001, 7470170001, 1770170001, 4770170001, 4104470001, 7104470001, 4174470001, 7174470001, 4007470001, 7007470001, 1707470001, 177470001, 7177470001, 1477470001, 4477470001] : List ℕ) := by decide +kernel
    rw [ls] at low
    rcases hr with hx | hx
    · have up := high_mem hv hf 7 (j-7) (root := 414) (by rwa [eq])
      have us : highs 414 7 = ([4140141440, 4140141444, 4140141471, 4140170010, 4140170014, 4140170017, 4140170407, 4140170411, 4140170770, 4140170771, 4140170774, 4140170777, 4140171140, 4140171141, 4140171144, 4140174044, 4140174047, 4140174114, 4140174400, 4140174401, 4140174404, 4140174410, 4140174440, 4140174441, 4140174477, 4140174771, 4140177701, 4140177707, 4140177710, 4140177747] : List ℕ) := by decide +kernel
      rw [us] at up
      exact left v j (by omega) hv up low hf
    · have up := high_mem hv hf 7 (j-7) (root := 417) (by rwa [eq])
      have us : highs 417 7 = ([4171414714, 4171414717, 4171471011, 4171471017, 4171471047, 4171471100, 4171471101, 4171471104, 4171471140, 4171471444, 4171471447, 4177010174, 4177014141, 4177014174, 4177014177, 4177017007, 4177017010, 4177017011, 4177017014, 4177017047, 4177017404, 4177017410, 4177017414, 4177017440, 4177017441, 4177017717, 4177044410, 4177044411, 4177044414] : List ℕ) := by decide +kernel
      rw [us] at up
      exact right v j (by omega) hv up low hf

end OMA.R_oeis_a136863_R1_H1_R1_H3_R1_H2_R1
