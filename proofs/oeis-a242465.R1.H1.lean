import OMAReductions.R_oeis_a242465_R1
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Analysis.Real.Sqrt

namespace KnuthReachable
/-- Repeated floors of square roots are equivalent to one power comparison. -/
private def roots (n : ℕ) : ℕ → ℕ
  | 0 => n
  | k+1 => Nat.sqrt (roots n k)

private theorem le_roots_iff (n m k : ℕ) : m ≤ roots n k ↔ m^(2^k) ≤ n := by
  induction k generalizing m with
  | zero => simp [roots]
  | succ k ih =>
    rw [roots, Nat.le_sqrt', ih, ← pow_mul, pow_succ, Nat.mul_comm 2]

private theorem roots_eq {n m k : ℕ} (h : m^(2^k) ≤ n ∧ n < (m+1)^(2^k)) :
    roots n k = m := by
  have hlo := (le_roots_iff n m k).mpr h.1
  have hhi := (le_roots_iff n (m+1) k).not.mpr (Nat.not_le_of_lt h.2)
  omega

open OMA.S_oeis_a242465

private theorem sqrtStep {n : ℕ} (h : Reachable (n : ℝ)) :
    Reachable (n.sqrt : ℝ) := by
  have hr := Reachable.floor (Reachable.sqrt h)
  rwa [Real.floor_real_sqrt_eq_nat_sqrt, Int.cast_natCast] at hr

private theorem iterateSqrt {n : ℕ} (h : Reachable (n : ℝ)) (k : ℕ) :
    Reachable (roots n k : ℝ) := by
  induction k with
  | zero => exact h
  | succ k ih => exact sqrtStep ih

private def Box (n lo hi e : ℕ) : Prop :=
  lo * 2^e ≤ n.factorial ∧ n.factorial ≤ hi * 2^e

private theorem baseBox : Box 0 1 1 0 := by
  unfold Box
  decide

private def checkBox (n len lo hi lo' hi' shift : ℕ) : Bool :=
  let step := (n+1).ascFactorial len
  Nat.ble (lo' * 2^shift) (lo * step) && Nat.ble (hi * step) (hi' * 2^shift)

private theorem advance {n len lo hi lo' hi' e shift : ℕ}
    (previous : Box n lo hi e) (h : checkBox n len lo hi lo' hi' shift = true) :
    Box (n+len) lo' hi' (e+shift) := by
  have compare :
      lo' * 2^shift ≤ lo * (n+1).ascFactorial len ∧
      hi * (n+1).ascFactorial len ≤ hi' * 2^shift := by
    simpa only [checkBox, Bool.and_eq_true, Nat.ble_eq] using h
  unfold Box
  rw [← Nat.factorial_mul_ascFactorial, pow_add]
  constructor
  · calc
      lo' * (2^e * 2^shift) = (lo' * 2^shift) * 2^e := by ac_rfl
      _ ≤ (lo * (n+1).ascFactorial len) * 2^e := Nat.mul_le_mul_right _ compare.1
      _ = (lo * 2^e) * (n+1).ascFactorial len := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_right _ previous.1
  · calc
      _ ≤ (hi * 2^e) * (n+1).ascFactorial len := Nat.mul_le_mul_right _ previous.2
      _ = (hi * (n+1).ascFactorial len) * 2^e := by ac_rfl
      _ ≤ (hi' * 2^shift) * 2^e := Nat.mul_le_mul_right _ compare.2
      _ = _ := by ac_rfl

private def edge (m k lo hi e : ℕ) : Bool :=
  Nat.ble (m^(2^k)) (lo * 2^e) && Nat.blt (hi * 2^e) ((m+1)^(2^k))

private theorem step {n m k lo hi e : ℕ} (hn : Reachable (n : ℝ))
    (range : Box n lo hi e) (checked : edge m k lo hi e = true) :
    Reachable (m : ℝ) := by
  have h : m^(2^k) ≤ lo * 2^e ∧ hi * 2^e < (m+1)^(2^k) := by
    simpa only [edge, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] using checked
  have hr := iterateSqrt (Reachable.factorial hn) k
  rw [roots_eq ⟨h.1.trans range.1, range.2.trans_lt h.2⟩] at hr
  exact hr

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box0 : Box 0 1 1 0 := by
  exact advance (len := 0) (shift := 0) baseBox (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box3 : Box 3 6 6 0 := by
  exact advance (len := 3) (shift := 0) baseBox (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box4 : Box 4 24 24 0 := by
  exact advance (len := 1) (shift := 0) box3 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box5 : Box 5 120 120 0 := by
  exact advance (len := 1) (shift := 0) box4 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box6 : Box 6 720 720 0 := by
  exact advance (len := 1) (shift := 0) box5 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box7 : Box 7 5040 5040 0 := by
  exact advance (len := 1) (shift := 0) box6 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box8 : Box 8 40320 40320 0 := by
  exact advance (len := 1) (shift := 0) box7 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box10 : Box 10 3628800 3628800 0 := by
  exact advance (len := 2) (shift := 0) box8 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box11 : Box 11 39916800 39916800 0 := by
  exact advance (len := 1) (shift := 0) box10 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box12 : Box 12 479001600 479001600 0 := by
  exact advance (len := 1) (shift := 0) box11 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box13 : Box 13 6227020800 6227020800 0 := by
  exact advance (len := 1) (shift := 0) box12 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box14 : Box 14 87178291200 87178291200 0 := by
  exact advance (len := 1) (shift := 0) box13 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box17 : Box 17 355687428096000 355687428096000 0 := by
  exact advance (len := 3) (shift := 0) box14 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box18 : Box 18 6402373705728000 6402373705728000 0 := by
  exact advance (len := 1) (shift := 0) box17 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box19 : Box 19 121645100408832000 121645100408832000 0 := by
  exact advance (len := 1) (shift := 0) box18 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box20 : Box 20 2432902008176640000 2432902008176640000 0 := by
  exact advance (len := 1) (shift := 0) box19 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box21 : Box 21 12772735542927360000 12772735542927360000 2 := by
  exact advance (len := 1) (shift := 2) box20 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box22 : Box 22 17562511371525120000 17562511371525120000 6 := by
  exact advance (len := 1) (shift := 4) box21 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box23 : Box 23 12623055048283680000 12623055048283680000 11 := by
  exact advance (len := 1) (shift := 5) box22 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box24 : Box 24 9467291286212760000 9467291286212760000 16 := by
  exact advance (len := 1) (shift := 5) box23 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box25 : Box 25 14792642634707437500 14792642634707437500 20 := by
  exact advance (len := 1) (shift := 4) box24 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box26 : Box 26 12019022140699792968 12019022140699792969 25 := by
  exact advance (len := 1) (shift := 5) box25 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box27 : Box 27 10141049931215450316 10141049931215450318 30 := by
  exact advance (len := 1) (shift := 5) box26 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box28 : Box 28 17746837379627038053 17746837379627038057 34 := by
  exact advance (len := 1) (shift := 4) box27 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box29 : Box 29 16083071375287003235 16083071375287003240 39 := by
  exact advance (len := 1) (shift := 5) box28 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box30 : Box 30 15077879414331565532 15077879414331565538 44 := by
  exact advance (len := 1) (shift := 5) box29 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box31 : Box 31 14606695682633704109 14606695682633704115 49 := by
  exact advance (len := 1) (shift := 5) box30 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box33 : Box 33 15063154922716007362 15063154922716007369 59 := by
  exact advance (len := 2) (shift := 10) box31 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box34 : Box 34 16004602105385757822 16004602105385757830 64 := by
  exact advance (len := 1) (shift := 5) box33 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box35 : Box 35 17505033552765672617 17505033552765672627 69 := by
  exact advance (len := 1) (shift := 5) box34 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box36 : Box 36 9846581373430690847 9846581373430690853 75 := by
  exact advance (len := 1) (shift := 6) box35 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box37 : Box 37 11385109713029236291 11385109713029236299 80 := by
  exact advance (len := 1) (shift := 5) box36 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box38 : Box 38 13519817784222218095 13519817784222218106 85 := by
  exact advance (len := 1) (shift := 5) box37 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box39 : Box 39 16477277924520828303 16477277924520828317 90 := by
  exact advance (len := 1) (shift := 5) box38 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box41 : Box 41 13194695212995194539 13194695212995194551 101 := by
  exact advance (len := 2) (shift := 11) box39 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box42 : Box 42 17318037467056192832 17318037467056192849 106 := by
  exact advance (len := 1) (shift := 5) box41 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box43 : Box 43 11635556423178379559 11635556423178379571 112 := by
  exact advance (len := 1) (shift := 6) box42 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box44 : Box 44 15998890081870271893 15998890081870271911 117 := by
  exact advance (len := 1) (shift := 5) box43 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box46 : Box 46 16170753158921612704 16170753158921612723 128 := by
  exact advance (len := 2) (shift := 11) box44 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box47 : Box 47 11875396851083059329 11875396851083059344 134 := by
  exact advance (len := 1) (shift := 6) box46 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box49 : Box 49 13638151071165700948 13638151071165700966 145 := by
  exact advance (len := 2) (shift := 11) box47 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box50 : Box 50 10654805524348203865 10654805524348203880 151 := by
  exact advance (len := 1) (shift := 6) box49 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box52 : Box 52 13797140747349334301 13797140747349334322 162 := by
  exact advance (len := 2) (shift := 11) box50 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box54 : Box 54 9640482621805125676 9640482621805125691 174 := by
  exact advance (len := 2) (shift := 12) box52 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box56 : Box 56 14498382067949114786 14498382067949114809 185 := by
  exact advance (len := 2) (shift := 11) box54 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box60 : Box 60 10113599595600652583 10113599595600652600 209 := by
  exact advance (len := 4) (shift := 24) box56 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box61 : Box 61 9639524614556871993 9639524614556872010 215 := by
  exact advance (len := 1) (shift := 6) box60 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box62 : Box 62 9338289470351969743 9338289470351969760 221 := by
  exact advance (len := 1) (shift := 6) box61 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box63 : Box 63 18384757394755440431 18384757394755440465 226 := by
  exact advance (len := 1) (shift := 5) box62 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box67 : Box 67 10079061160992729650 10079061160992729670 251 := by
  exact advance (len := 4) (shift := 25) box63 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box68 : Box 68 10709002483554775253 10709002483554775275 257 := by
  exact advance (len := 1) (shift := 6) box67 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box69 : Box 69 11545643302582492069 11545643302582492094 263 := by
  exact advance (len := 1) (shift := 6) box68 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box70 : Box 70 12628047362199600700 12628047362199600728 269 := by
  exact advance (len := 1) (shift := 6) box69 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box71 : Box 71 14009240042440182026 14009240042440182058 275 := by
  exact advance (len := 1) (shift := 6) box70 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box72 : Box 72 15760395047745204779 15760395047745204816 281 := by
  exact advance (len := 1) (shift := 6) box71 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box75 : Box 75 12179039103687228615 12179039103687228644 300 := by
  exact advance (len := 3) (shift := 19) box72 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box78 : Box 78 10603323885178866624 10603323885178866650 319 := by
  exact advance (len := 3) (shift := 19) box75 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box79 : Box 79 13088477920767663489 13088477920767663522 325 := by
  exact advance (len := 1) (shift := 6) box78 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box80 : Box 80 16360597400959579361 16360597400959579403 331 := by
  exact advance (len := 1) (shift := 6) box79 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box81 : Box 81 10353190542794733814 10353190542794733841 338 := by
  exact advance (len := 1) (shift := 7) box80 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box83 : Box 83 17203079793520741781 17203079793520741827 350 := by
  exact advance (len := 2) (shift := 12) box81 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box85 : Box 85 14993895230192638710 14993895230192638751 363 := by
  exact advance (len := 2) (shift := 13) box83 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box88 : Box 88 9414883157618061455 9414883157618061482 383 := by
  exact advance (len := 3) (shift := 20) box85 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box89 : Box 89 13092571891062616710 13092571891062616749 389 := by
  exact advance (len := 1) (shift := 6) box88 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box94 : Box 94 10039628474115563551 10039628474115563582 422 := by
  exact advance (len := 5) (shift := 33) box89 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box101 : Box 101 12367646337303444882 12367646337303444921 468 := by
  exact advance (len := 7) (shift := 46) box94 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box103 : Box 103 15861144094202879874 15861144094202879925 481 := by
  exact advance (len := 2) (shift := 13) box101 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box104 : Box 104 12887179576539839897 12887179576539839940 488 := by
  exact advance (len := 1) (shift := 7) box103 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box106 : Box 106 17509070884629933844 17509070884629933903 501 := by
  exact advance (len := 2) (shift := 13) box104 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box113 : Box 113 12107917978201318759 12107917978201318801 549 := by
  exact advance (len := 7) (shift := 48) box106 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box114 : Box 114 10783614449335549519 10783614449335549558 556 := by
  exact advance (len := 1) (shift := 7) box113 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box118 : Box 118 14797153113094007964 14797153113094008019 583 := by
  exact advance (len := 4) (shift := 27) box114 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box120 : Box 120 12896932767027736433 12896932767027736482 597 := by
  exact advance (len := 2) (shift := 14) box118 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box122 : Box 122 11620149017752895826 11620149017752895871 611 := by
  exact advance (len := 2) (shift := 14) box120 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box125 : Box 125 10563761759922931619 10563761759922931661 632 := by
  exact advance (len := 3) (shift := 21) box122 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box128 : Box 128 10317463115373947251 10317463115373947293 653 := by
  exact advance (len := 3) (shift := 21) box125 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box130 : Box 130 10560538113087225060 10560538113087225104 667 := by
  exact advance (len := 2) (shift := 14) box128 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box131 : Box 131 10808050725112706897 10808050725112706943 674 := by
  exact advance (len := 1) (shift := 7) box130 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box132 : Box 132 11145802310272478987 11145802310272479035 681 := by
  exact advance (len := 1) (shift := 7) box131 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box134 : Box 134 12124053269877692901 12124053269877692955 695 := by
  exact advance (len := 2) (shift := 14) box132 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box142 : Box 142 11377863164149483173 11377863164149483225 752 := by
  exact advance (len := 8) (shift := 57) box134 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box147 : Box 147 10610053770154573728 10610053770154573778 788 := by
  exact advance (len := 5) (shift := 36) box142 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box148 : Box 148 12267874671741225873 12267874671741225931 795 := by
  exact advance (len := 1) (shift := 7) box147 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box151 : Box 151 9871062478047818216 9871062478047818264 817 := by
  exact advance (len := 3) (shift := 22) box148 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box152 : Box 152 11721886692681784131 11721886692681784189 824 := by
  exact advance (len := 1) (shift := 7) box151 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box156 : Box 156 12439304327660745047 12439304327660745110 853 := by
  exact advance (len := 4) (shift := 29) box152 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box165 : Box 165 12239016287117506756 12239016287117506819 919 := by
  exact advance (len := 9) (shift := 66) box156 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box166 : Box 166 15872474247355516574 15872474247355516656 926 := by
  exact advance (len := 1) (shift := 7) box165 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box169 : Box 169 17943087872210330256 17943087872210330350 948 := by
  exact advance (len := 3) (shift := 22) box166 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box191 : Box 191 16616441662878329335 16616441662878329423 1113 := by
  exact advance (len := 22) (shift := 165) box169 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box198 : Box 198 9885545243577006531 9885545243577006584 1167 := by
  exact advance (len := 7) (shift := 54) box191 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box200 : Box 200 12006979391307521360 12006979391307521425 1182 := by
  exact advance (len := 2) (shift := 15) box198 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box201 : Box 201 9427354912706296067 9427354912706296119 1190 := by
  exact advance (len := 1) (shift := 8) box200 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box203 : Box 203 11797427842725658463 11797427842725658529 1205 := by
  exact advance (len := 2) (shift := 15) box201 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box204 : Box 204 9401075312172009087 9401075312172009141 1213 := by
  exact advance (len := 1) (shift := 8) box203 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box212 : Box 212 14554136885216210074 14554136885216210158 1274 := by
  exact advance (len := 8) (shift := 61) box204 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box214 : Box 214 10122782402067951776 10122782402067951835 1290 := by
  exact advance (len := 2) (shift := 16) box212 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box217 : Box 217 12160794401310890038 12160794401310890110 1313 := by
  exact advance (len := 3) (shift := 23) box214 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box218 : Box 218 10355676482366304797 10355676482366304860 1321 := by
  exact advance (len := 1) (shift := 8) box217 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box225 : Box 225 15272359968135810580 15272359968135810674 1375 := by
  exact advance (len := 7) (shift := 54) box218 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box229 : Box 229 9524691461116508287 9524691461116508346 1407 := by
  exact advance (len := 4) (shift := 32) box225 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box230 : Box 230 17114679969193725828 17114679969193725935 1414 := by
  exact advance (len := 1) (shift := 7) box229 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box231 : Box 231 15443324503452151040 15443324503452151137 1422 := by
  exact advance (len := 1) (shift := 8) box230 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box235 : Box 235 10688298188901956919 10688298188901956987 1454 := by
  exact advance (len := 4) (shift := 32) box231 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box239 : Box 239 15834848146730692180 15834848146730692282 1485 := by
  exact advance (len := 4) (shift := 31) box235 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box247 : Box 247 10605522638903968245 10605522638903968314 1549 := by
  exact advance (len := 8) (shift := 64) box239 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box248 : Box 248 10274100056438219237 10274100056438219305 1557 := by
  exact advance (len := 1) (shift := 8) box247 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box252 : Box 252 9418842779454293809 9418842779454293872 1589 := by
  exact advance (len := 4) (shift := 32) box248 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box253 : Box 253 9308465715632563803 9308465715632563866 1597 := by
  exact advance (len := 1) (shift := 8) box252 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box256 : Box 256 18399332409714390793 18399332409714390918 1620 := by
  exact advance (len := 3) (shift := 23) box253 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box264 : Box 264 10572550368089474415 10572550368089474487 1685 := by
  exact advance (len := 8) (shift := 65) box256 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box277 : Box 277 11068602163165860841 11068602163165860917 1790 := by
  exact advance (len := 13) (shift := 105) box264 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box290 : Box 290 10655199614279432452 10655199614279432526 1896 := by
  exact advance (len := 13) (shift := 106) box277 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box312 : Box 312 12115384856361576364 12115384856361576449 2077 := by
  exact advance (len := 22) (shift := 181) box290 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box315 : Box 315 11178199653407110607 11178199653407110686 2102 := by
  exact advance (len := 3) (shift := 25) box312 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box316 : Box 316 13798090197174402155 13798090197174402254 2110 := by
  exact advance (len := 1) (shift := 8) box315 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box326 : Box 326 16825414837144487731 16825414837144487852 2193 := by
  exact advance (len := 10) (shift := 83) box316 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box328 : Box 328 13768209028417733582 13768209028417733682 2210 := by
  exact advance (len := 2) (shift := 17) box326 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box351 : Box 351 18289496601238026120 18289496601238026254 2403 := by
  exact advance (len := 23) (shift := 193) box328 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box363 : Box 363 15711287141729744950 15711287141729745066 2505 := by
  exact advance (len := 12) (shift := 102) box351 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box365 : Box 365 15925610425187789261 15925610425187789379 2522 := by
  exact advance (len := 2) (shift := 17) box363 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box378 : Box 378 16015451027683945989 16015451027683946109 2633 := by
  exact advance (len := 13) (shift := 111) box365 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box384 : Box 384 10962776060944787769 10962776060944787852 2685 := by
  exact advance (len := 6) (shift := 52) box378 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box392 : Box 392 9636483885954002735 9636483885954002809 2754 := by
  exact advance (len := 8) (shift := 69) box384 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box396 : Box 396 13585630567479629857 13585630567479629963 2788 := by
  exact advance (len := 4) (shift := 34) box392 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box412 : Box 412 10003582035095293499 10003582035095293578 2927 := by
  exact advance (len := 16) (shift := 139) box396 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box422 : Box 422 10399391597217626111 10399391597217626194 3014 := by
  exact advance (len := 10) (shift := 87) box412 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box427 : Box 427 16392709655447941235 16392709655447941367 3057 := by
  exact advance (len := 5) (shift := 43) box422 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box442 : Box 442 11368648212222232008 11368648212222232101 3189 := by
  exact advance (len := 15) (shift := 132) box427 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box445 : Box 445 14827763417370539752 14827763417370539874 3215 := by
  exact advance (len := 3) (shift := 26) box442 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box450 : Box 450 15210205772618043414 15210205772618043540 3259 := by
  exact advance (len := 5) (shift := 44) box445 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box466 : Box 466 10398098172746276880 10398098172746276967 3401 := by
  exact advance (len := 16) (shift := 142) box450 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box469 : Box 469 15882161305097384019 15882161305097384153 3427 := by
  exact advance (len := 3) (shift := 26) box466 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box471 : Box 471 13411842529714233018 13411842529714233132 3445 := by
  exact advance (len := 2) (shift := 18) box469 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box496 : Box 496 13113787990920779100 13113787990920779213 3668 := by
  exact advance (len := 25) (shift := 223) box471 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box512 : Box 512 10348976831285030830 10348976831285030920 3812 := by
  exact advance (len := 16) (shift := 144) box496 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box534 : Box 534 16843162583773393021 16843162583773393168 4010 := by
  exact advance (len := 22) (shift := 198) box512 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box543 : Box 543 13372667171395533356 13372667171395533474 4092 := by
  exact advance (len := 9) (shift := 82) box534 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box577 : Box 577 18039636558977403356 18039636558977403516 4402 := by
  exact advance (len := 34) (shift := 310) box543 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box585 : Box 585 12484722257352973947 12484722257352974059 4476 := by
  exact advance (len := 8) (shift := 74) box577 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box623 : Box 623 13341167051637250687 13341167051637250807 4827 := by
  exact advance (len := 38) (shift := 351) box585 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box633 : Box 633 12954232658271099375 12954232658271099492 4920 := by
  exact advance (len := 10) (shift := 93) box623 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box634 : Box 634 16040983408874759772 16040983408874759918 4929 := by
  exact advance (len := 1) (shift := 9) box633 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box640 : Box 640 14942491470031967062 14942491470031967199 4985 := by
  exact advance (len := 6) (shift := 56) box634 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box666 : Box 666 16587301491020190435 16587301491020190588 5228 := by
  exact advance (len := 26) (shift := 243) box640 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box676 : Box 676 15609054093467037027 15609054093467037172 5322 := by
  exact advance (len := 10) (shift := 94) box666 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box720 : Box 720 12736842784983663585 12736842784983663705 5738 := by
  exact advance (len := 44) (shift := 416) box676 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box750 : Box 750 10163915770063234158 10163915770063234255 6024 := by
  exact advance (len := 30) (shift := 286) box720 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box759 : Box 759 10470830709416538903 10470830709416539004 6110 := by
  exact advance (len := 9) (shift := 86) box750 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box768 : Box 768 12001054738675378357 12001054738675378474 6196 := by
  exact advance (len := 9) (shift := 86) box759 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box776 : Box 776 10071226707695378843 10071226707695378942 6273 := by
  exact advance (len := 8) (shift := 77) box768 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box781 : Box 781 10264227997830601658 10264227997830601760 6321 := by
  exact advance (len := 5) (shift := 48) box776 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box784 : Box 784 18355701627346489105 18355701627346489288 6349 := by
  exact advance (len := 3) (shift := 28) box781 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box796 : Box 796 13154195463960874179 13154195463960874312 6465 := by
  exact advance (len := 12) (shift := 116) box784 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box817 : Box 817 11325637178943913470 11325637178943913585 6668 := by
  exact advance (len := 21) (shift := 203) box796 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box824 : Box 824 9647527361614016600 9647527361614016699 6736 := by
  exact advance (len := 7) (shift := 68) box817 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box848 : Box 848 9621722251904240529 9621722251904240629 6969 := by
  exact advance (len := 24) (shift := 233) box824 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box851 : Box 851 11006243525979626171 11006243525979626287 6998 := by
  exact advance (len := 3) (shift := 29) box848 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box862 : Box 862 12421844832734903111 12421844832734903243 7105 := by
  exact advance (len := 11) (shift := 107) box851 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box884 : Box 884 12030093858351755783 12030093858351755912 7320 := by
  exact advance (len := 22) (shift := 215) box862 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box896 : Box 896 18002277415430566614 18002277415430566808 7437 := by
  exact advance (len := 12) (shift := 117) box884 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box901 : Box 901 9389088627544475849 9389088627544475951 7487 := by
  exact advance (len := 5) (shift := 50) box896 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box942 : Box 942 16219463858957114622 16219463858957114799 7890 := by
  exact advance (len := 41) (shift := 403) box901 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box951 : Box 951 16051002529188819149 16051002529188819325 7979 := by
  exact advance (len := 9) (shift := 89) box942 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box961 : Box 961 16231653186092650722 16231653186092650901 8078 := by
  exact advance (len := 10) (shift := 99) box951 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box1002 : Box 1002 11625263798204983981 11625263798204984110 8486 := by
  exact advance (len := 41) (shift := 408) box961 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box1024 : Box 1024 9262732775581838702 9262732775581838806 8706 := by
  exact advance (len := 22) (shift := 220) box1002 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box1048 : Box 1048 12387140949024400555 12387140949024400695 8946 := by
  exact advance (len := 24) (shift := 240) box1024 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box1100 : Box 1100 9414208670455569884 9414208670455569991 9470 := by
  exact advance (len := 52) (shift := 524) box1048 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box1152 : Box 1152 10447050469537013121 10447050469537013240 9997 := by
  exact advance (len := 52) (shift := 527) box1100 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box1245 : Box 1245 11468951411872659360 11468951411872659492 10948 := by
  exact advance (len := 93) (shift := 951) box1152 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box1280 : Box 1280 17272553167947609161 17272553167947609361 11308 := by
  exact advance (len := 35) (shift := 360) box1245 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box1292 : Box 1292 16693054091563039154 16693054091563039348 11432 := by
  exact advance (len := 12) (shift := 124) box1280 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box1341 : Box 1341 14380498797962991330 14380498797962991498 11940 := by
  exact advance (len := 49) (shift := 508) box1292 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box1399 : Box 1399 9369824307067455537 9369824307067455647 12545 := by
  exact advance (len := 58) (shift := 605) box1341 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box1408 : Box 1408 10027882018845185047 10027882018845185166 12639 := by
  exact advance (len := 9) (shift := 94) box1399 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box1467 : Box 1467 9324363684861777876 9324363684861777988 13258 := by
  exact advance (len := 59) (shift := 619) box1408 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box1475 : Box 1475 10596867108332058924 10596867108332059052 13342 := by
  exact advance (len := 8) (shift := 84) box1467 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box1483 : Box 1483 12576895189319342863 12576895189319343016 13426 := by
  exact advance (len := 8) (shift := 84) box1475 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box1485 : Box 1485 13216117384200386352 13216117384200386514 13447 := by
  exact advance (len := 2) (shift := 21) box1483 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box1521 : Box 1521 12736669789531814749 12736669789531814906 13827 := by
  exact advance (len := 36) (shift := 380) box1485 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box1532 : Box 1532 16135987769566395521 16135987769566395721 13943 := by
  exact advance (len := 11) (shift := 116) box1521 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box1536 : Box 1536 10171215418965569738 10171215418965569865 13986 := by
  exact advance (len := 4) (shift := 43) box1532 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box1573 : Box 1573 12510086112437509547 12510086112437509704 14378 := by
  exact advance (len := 37) (shift := 392) box1536 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box1664 : Box 1664 13627768251436154989 13627768251436155162 15348 := by
  exact advance (len := 91) (shift := 970) box1573 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box1725 : Box 1725 17327266185794242182 17327266185794242403 16002 := by
  exact advance (len := 61) (shift := 654) box1664 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box1726 : Box 1726 14602959685879327151 14602959685879327338 16013 := by
  exact advance (len := 1) (shift := 11) box1725 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box1751 : Box 1751 15659152538824676815 15659152538824677017 16282 := by
  exact advance (len := 25) (shift := 269) box1726 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box1792 : Box 1792 10594869859731962162 10594869859731962299 16725 := by
  exact advance (len := 41) (shift := 443) box1751 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box1861 : Box 1861 16363187289396972367 16363187289396972580 17472 := by
  exact advance (len := 69) (shift := 747) box1792 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box1904 : Box 1904 14124989278255815854 14124989278255816039 17940 := by
  exact advance (len := 43) (shift := 468) box1861 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box1920 : Box 1920 9448041705492322312 9448041705492322436 18115 := by
  exact advance (len := 16) (shift := 175) box1904 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box2048 : Box 2048 10495196837860066347 10495196837860066486 19517 := by
  exact advance (len := 128) (shift := 1402) box1920 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box2110 : Box 2110 13488379109837178528 13488379109837178707 20200 := by
  exact advance (len := 62) (shift := 683) box2048 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box2176 : Box 2176 17024760691307902346 17024760691307902573 20930 := by
  exact advance (len := 66) (shift := 730) box2110 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box2227 : Box 2227 10721650383756595926 10721650383756596070 21497 := by
  exact advance (len := 51) (shift := 567) box2176 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box2254 : Box 2254 15244817977709276924 15244817977709277130 21797 := by
  exact advance (len := 27) (shift := 300) box2227 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box2304 : Box 2304 12587205797567019596 12587205797567019767 22355 := by
  exact advance (len := 50) (shift := 558) box2254 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box2336 : Box 2336 10707576870054054757 10707576870054054903 22713 := by
  exact advance (len := 32) (shift := 358) box2304 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box2396 : Box 2396 15248491081338977838 15248491081338978047 23385 := by
  exact advance (len := 60) (shift := 672) box2336 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box2418 : Box 2418 16720269509770430974 16720269509770431205 23632 := by
  exact advance (len := 22) (shift := 247) box2396 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box2432 : Box 2432 11161266212279986526 11161266212279986681 23790 := by
  exact advance (len := 14) (shift := 158) box2418 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box2560 : Box 2560 16321158979395313478 16321158979395313706 25234 := by
  exact advance (len := 128) (shift := 1444) box2432 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box2576 : Box 2576 9553306557016263641 9553306557016263775 25416 := by
  exact advance (len := 16) (shift := 182) box2560 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box2651 : Box 2651 12601697174281201420 12601697174281201598 26267 := by
  exact advance (len := 75) (shift := 851) box2576 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box2688 : Box 2688 14047176922238033408 14047176922238033608 26688 := by
  exact advance (len := 37) (shift := 421) box2651 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box2719 : Box 2719 9442874952056932897 9442874952056933032 27042 := by
  exact advance (len := 31) (shift := 354) box2688 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box2796 : Box 2796 9848730834825124293 9848730834825124435 27922 := by
  exact advance (len := 77) (shift := 880) box2719 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box2816 : Box 2816 10490443736222296279 10490443736222296431 28151 := by
  exact advance (len := 20) (shift := 229) box2796 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box2865 : Box 2865 11528242039633088133 11528242039633088301 28713 := by
  exact advance (len := 49) (shift := 562) box2816 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box2944 : Box 2944 10303498867906162733 10303498867906162884 29622 := by
  exact advance (len := 79) (shift := 909) box2865 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box2990 : Box 2990 15734776242744587087 15734776242744587319 30152 := by
  exact advance (len := 46) (shift := 530) box2944 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box3072 : Box 3072 10333086498351821739 10333086498351821892 31101 := by
  exact advance (len := 82) (shift := 949) box2990 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box3120 : Box 3120 15964521117327489976 15964521117327490213 31657 := by
  exact advance (len := 48) (shift := 556) box3072 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box3167 : Box 3167 16682745997931140127 16682745997931140376 32203 := by
  exact advance (len := 47) (shift := 546) box3120 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box3200 : Box 3200 16780158712917563079 16780158712917563330 32587 := by
  exact advance (len := 33) (shift := 384) box3167 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box3328 : Box 3328 17821961640645439785 17821961640645440053 34081 := by
  exact advance (len := 128) (shift := 1494) box3200 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box3456 : Box 3456 10165907190207511848 10165907190207512002 35583 := by
  exact advance (len := 128) (shift := 1502) box3328 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box3584 : Box 3584 10380236947139475155 10380236947139475313 37091 := by
  exact advance (len := 128) (shift := 1508) box3456 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box3691 : Box 3691 16745425470464577886 16745425470464578142 38356 := by
  exact advance (len := 107) (shift := 1265) box3584 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box3699 : Box 3699 14703867606018866609 14703867606018866835 38451 := by
  exact advance (len := 8) (shift := 95) box3691 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box3712 : Box 3712 16016948113223411479 16016948113223411727 38605 := by
  exact advance (len := 13) (shift := 154) box3699 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box3767 : Box 3767 13794804540173619958 13794804540173620173 39258 := by
  exact advance (len := 55) (shift := 653) box3712 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box3840 : Box 3840 15949608271244114129 15949608271244114378 40126 := by
  exact advance (len := 73) (shift := 868) box3767 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box3968 : Box 3968 17694243515285652029 17694243515285652307 41653 := by
  exact advance (len := 128) (shift := 1527) box3840 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box4096 : Box 4096 9528071419719713465 9528071419719713616 43187 := by
  exact advance (len := 128) (shift := 1534) box3968 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box4224 : Box 4224 17510827219323565980 17510827219323566258 44725 := by
  exact advance (len := 128) (shift := 1538) box4096 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box4261 : Box 4261 16135405923270607728 16135405923270607985 45171 := by
  exact advance (len := 37) (shift := 446) box4224 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box4342 : Box 4342 13403785523641269678 13403785523641269893 46149 := by
  exact advance (len := 81) (shift := 978) box4261 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box4352 : Box 4352 12161662681938016249 12161662681938016445 46270 := by
  exact advance (len := 10) (shift := 121) box4342 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box4480 : Box 4480 11391165275069357856 11391165275069358040 47820 := by
  exact advance (len := 128) (shift := 1550) box4352 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box4515 : Box 4515 9428931223615568616 9428931223615568769 48245 := by
  exact advance (len := 35) (shift := 425) box4480 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box4608 : Box 4608 12921388285779429581 12921388285779429792 49375 := by
  exact advance (len := 93) (shift := 1130) box4515 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box4736 : Box 4736 16035755197475010894 16035755197475011157 50935 := by
  exact advance (len := 128) (shift := 1560) box4608 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box4864 : Box 4864 9888675764704435686 9888675764704435849 52501 := by
  exact advance (len := 128) (shift := 1566) box4736 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box4992 : Box 4992 11065524972905645422 11065524972905645606 54071 := by
  exact advance (len := 128) (shift := 1570) box4864 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box5040 : Box 5040 11361463756007855812 11361463756007856002 54661 := by
  exact advance (len := 48) (shift := 590) box4992 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box5086 : Box 5086 11943332798082249805 11943332798082250006 55227 := by
  exact advance (len := 46) (shift := 566) box5040 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box5120 : Box 5120 10304955411442697203 10304955411442697378 55646 := by
  exact advance (len := 34) (shift := 419) box5086 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box5178 : Box 5178 11450902948003144924 11450902948003145120 56361 := by
  exact advance (len := 58) (shift := 715) box5120 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box5248 : Box 5248 14714707078640131875 14714707078640132128 57225 := by
  exact advance (len := 70) (shift := 864) box5178 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box5376 : Box 5376 14899050332279877935 14899050332279878193 58809 := by
  exact advance (len := 128) (shift := 1584) box5248 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box5421 : Box 5421 14205751094650017239 14205751094650017486 59367 := by
  exact advance (len := 45) (shift := 558) box5376 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box5504 : Box 5504 9930741231947297410 9930741231947297584 60398 := by
  exact advance (len := 83) (shift := 1031) box5421 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box5632 : Box 5632 16236687082712305940 16236687082712306226 61990 := by
  exact advance (len := 128) (shift := 1592) box5504 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box5760 : Box 5760 15214648677454310851 15214648677454311120 63587 := by
  exact advance (len := 128) (shift := 1597) box5632 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box5888 : Box 5888 15318894289272887485 15318894289272887757 65188 := by
  exact advance (len := 128) (shift := 1601) box5760 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box5940 : Box 5940 11306688198632212986 11306688198632213188 65840 := by
  exact advance (len := 52) (shift := 652) box5888 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box6016 : Box 6016 15578910861096422633 15578910861096422912 66793 := by
  exact advance (len := 76) (shift := 953) box5940 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box6144 : Box 6144 15082632841084543825 15082632841084544096 68402 := by
  exact advance (len := 128) (shift := 1609) box6016 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box6272 : Box 6272 13134253334199566238 13134253334199566475 70015 := by
  exact advance (len := 128) (shift := 1613) box6144 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box6400 : Box 6400 9742838190165575045 9742838190165575222 71632 := by
  exact advance (len := 128) (shift := 1617) box6272 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box6528 : Box 6528 11685753937151190904 11685753937151191117 73252 := by
  exact advance (len := 128) (shift := 1620) box6400 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box6656 : Box 6656 10776763527916939874 10776763527916940072 74876 := by
  exact advance (len := 128) (shift := 1624) box6528 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box6673 : Box 6673 10342128016955910764 10342128016955910955 75092 := by
  exact advance (len := 17) (shift := 216) box6656 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box6784 : Box 6784 14562909085421409449 14562909085421409719 76503 := by
  exact advance (len := 111) (shift := 1411) box6673 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box6912 : Box 6912 13763694123787359353 13763694123787359609 78134 := by
  exact advance (len := 128) (shift := 1631) box6784 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box7040 : Box 7040 17400232113568598758 17400232113568599083 79768 := by
  exact advance (len := 128) (shift := 1634) box6912 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box7168 : Box 7168 14091612536795737395 14091612536795737659 81406 := by
  exact advance (len := 128) (shift := 1638) box7040 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box7296 : Box 7296 14025972137160850977 14025972137160851241 83047 := by
  exact advance (len := 128) (shift := 1641) box7168 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box7424 : Box 7424 16483758370255978986 16483758370255979297 84691 := by
  exact advance (len := 128) (shift := 1644) box7296 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box7552 : Box 7552 11002349926373173537 11002349926373173746 86339 := by
  exact advance (len := 128) (shift := 1648) box7424 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box7680 : Box 7680 16070729959254579670 16070729959254579977 87989 := by
  exact advance (len := 128) (shift := 1650) box7552 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box7808 : Box 7808 12386346912743031741 12386346912743031978 89643 := by
  exact advance (len := 128) (shift := 1654) box7680 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box7936 : Box 7936 9728587785113156556 9728587785113156743 91300 := by
  exact advance (len := 128) (shift := 1657) box7808 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box8064 : Box 8064 15055206611492922459 15055206611492922749 92959 := by
  exact advance (len := 128) (shift := 1659) box7936 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box8075 : Box 8075 12764560179618054339 12764560179618054585 93102 := by
  exact advance (len := 11) (shift := 143) box8064 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box8192 : Box 8192 11106112964683991830 11106112964683992045 94622 := by
  exact advance (len := 117) (shift := 1520) box8075 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box8320 : Box 8320 15133826587061095034 15133826587061095328 96287 := by
  exact advance (len := 128) (shift := 1665) box8192 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box8394 : Box 8394 16618065987605882270 16618065987605882594 97251 := by
  exact advance (len := 74) (shift := 964) box8320 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box8448 : Box 8448 9234722169827008095 9234722169827008276 97956 := by
  exact advance (len := 54) (shift := 705) box8394 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box8576 : Box 8576 9796916015918751947 9796916015918752140 99627 := by
  exact advance (len := 128) (shift := 1671) box8448 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box8704 : Box 8704 17553927336291018263 17553927336291018610 101300 := by
  exact advance (len := 128) (shift := 1673) box8576 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box8832 : Box 8832 12912704846513250424 12912704846513250681 102977 := by
  exact advance (len := 128) (shift := 1677) box8704 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box8960 : Box 8960 15178557077730813634 15178557077730813937 104656 := by
  exact advance (len := 128) (shift := 1679) box8832 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box9088 : Box 9088 13882732044465410378 13882732044465410656 106338 := by
  exact advance (len := 128) (shift := 1682) box8960 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box9216 : Box 9216 9628655508970122241 9628655508970122435 108023 := by
  exact advance (len := 128) (shift := 1685) box9088 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box9237 : Box 9237 14640496819541521482 14640496819541521778 108299 := by
  exact advance (len := 21) (shift := 276) box9216 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box9344 : Box 9344 9877757912705736920 9877757912705737120 109710 := by
  exact advance (len := 107) (shift := 1411) box9237 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box9370 : Box 9370 9806679205654028021 9806679205654028221 110053 := by
  exact advance (len := 26) (shift := 343) box9344 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box9472 : Box 9472 14627726672656207904 14627726672656208203 111399 := by
  exact advance (len := 102) (shift := 1346) box9370 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box9600 : Box 9600 15268648382248998929 15268648382248999242 113091 := by
  exact advance (len := 128) (shift := 1692) box9472 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box9728 : Box 9728 10977757599731547325 10977757599731547551 114786 := by
  exact advance (len := 128) (shift := 1695) box9600 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box9856 : Box 9856 10631475360100416486 10631475360100416706 116483 := by
  exact advance (len := 128) (shift := 1697) box9728 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box9984 : Box 9984 13568792111293590599 13568792111293590881 118182 := by
  exact advance (len := 128) (shift := 1699) box9856 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box10112 : Box 10112 11170460198561844387 11170460198561844620 119884 := by
  exact advance (len := 128) (shift := 1702) box9984 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box10240 : Box 10240 11619620845619316794 11619620845619317037 121588 := by
  exact advance (len := 128) (shift := 1704) box10112 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box10368 : Box 10368 14966084543772452363 14966084543772452677 123294 := by
  exact advance (len := 128) (shift := 1706) box10240 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box10496 : Box 10496 11700685215255078385 11700685215255078631 125003 := by
  exact advance (len := 128) (shift := 1709) box10368 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box10624 : Box 10624 10893363811625649380 10893363811625649610 126714 := by
  exact advance (len := 128) (shift := 1711) box10496 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box10719 : Box 10719 12919743288057033031 12919743288057033305 127985 := by
  exact advance (len := 95) (shift := 1271) box10624 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box10752 : Box 10752 11852030417172237036 11852030417172237289 128427 := by
  exact advance (len := 33) (shift := 442) box10719 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box10880 : Box 10880 14795527016957830360 14795527016957830676 130142 := by
  exact advance (len := 128) (shift := 1715) box10752 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box11008 : Box 11008 10407814945433163859 10407814945433164083 131860 := by
  exact advance (len := 128) (shift := 1718) box10880 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box11136 : Box 11136 16215699261718048151 16215699261718048501 133579 := by
  exact advance (len := 128) (shift := 1719) box11008 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box11264 : Box 11264 13752105348371293823 13752105348371294121 135301 := by
  exact advance (len := 128) (shift := 1722) box11136 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box11296 : Box 11296 11720431468101657885 11720431468101658140 135732 := by
  exact advance (len := 32) (shift := 431) box11264 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box11392 : Box 11392 12486172418901723857 12486172418901724129 137025 := by
  exact advance (len := 96) (shift := 1293) box11296 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box11520 : Box 11520 11940389703366992486 11940389703366992747 138751 := by
  exact advance (len := 128) (shift := 1726) box11392 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box11648 : Box 11648 11835778996827696683 11835778996827696943 140479 := by
  exact advance (len := 128) (shift := 1728) box11520 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box11776 : Box 11776 11972284505910730724 11972284505910730988 142209 := by
  exact advance (len := 128) (shift := 1730) box11648 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box11904 : Box 11904 12170803826938748768 12170803826938749037 143941 := by
  exact advance (len := 128) (shift := 1732) box11776 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box12032 : Box 12032 12249731175214654342 12249731175214654614 145675 := by
  exact advance (len := 128) (shift := 1734) box11904 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box12160 : Box 12160 12029294619721743606 12029294619721743874 147411 := by
  exact advance (len := 128) (shift := 1736) box12032 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box12288 : Box 12288 11361487361524045691 11361487361524045945 149149 := by
  exact advance (len := 128) (shift := 1738) box12160 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box12416 : Box 12416 10176921988132746028 10176921988132746257 150889 := by
  exact advance (len := 128) (shift := 1740) box12288 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box12544 : Box 12544 17054712538657313067 17054712538657313451 152630 := by
  exact advance (len := 128) (shift := 1741) box12416 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box12672 : Box 12672 13188985196526195518 13188985196526195816 154374 := by
  exact advance (len := 128) (shift := 1744) box12544 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box12800 : Box 12800 9290044981026861544 9290044981026861755 156120 := by
  exact advance (len := 128) (shift := 1746) box12672 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box12928 : Box 12928 11767351978524745592 11767351978524745861 157867 := by
  exact advance (len := 128) (shift := 1747) box12800 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box12985 : Box 12985 9572961588948906211 9572961588948906430 158646 := by
  exact advance (len := 57) (shift := 779) box12928 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box13056 : Box 13056 13233063367943819703 13233063367943820007 159616 := by
  exact advance (len := 71) (shift := 970) box12985 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box13184 : Box 13184 13048689734421493931 13048689734421494232 161367 := by
  exact advance (len := 128) (shift := 1751) box13056 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box13312 : Box 13312 11145696178991401281 11145696178991401539 163120 := by
  exact advance (len := 128) (shift := 1753) box13184 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box13440 : Box 13440 16297535875344227508 16297535875344227886 164874 := by
  exact advance (len := 128) (shift := 1754) box13312 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box13568 : Box 13568 10080003096907524911 10080003096907525146 166631 := by
  exact advance (len := 128) (shift := 1757) box13440 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box13696 : Box 13696 10427709288575323998 10427709288575324242 168389 := by
  exact advance (len := 128) (shift := 1758) box13568 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box13824 : Box 13824 17840442121205774722 17840442121205775141 170148 := by
  exact advance (len := 128) (shift := 1759) box13696 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box13952 : Box 13952 12480743201357855350 12480743201357855644 171910 := by
  exact advance (len := 128) (shift := 1762) box13824 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box14080 : Box 14080 14126395248045913758 14126395248045914091 173673 := by
  exact advance (len := 128) (shift := 1763) box13952 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box14208 : Box 14208 12797116819118714419 12797116819118714722 175438 := by
  exact advance (len := 128) (shift := 1765) box14080 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box14336 : Box 14336 18363697124360688325 18363697124360688761 177204 := by
  exact advance (len := 128) (shift := 1766) box14208 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box14464 : Box 14464 10328659381833016519 10328659381833016765 178973 := by
  exact advance (len := 128) (shift := 1769) box14336 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box14592 : Box 14592 18032726541220524526 18032726541220524957 180742 := by
  exact advance (len := 128) (shift := 1769) box14464 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box14720 : Box 14720 12095039412475848727 12095039412475849017 182514 := by
  exact advance (len := 128) (shift := 1772) box14592 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box14848 : Box 14848 12345295685951283609 12345295685951283906 184287 := by
  exact advance (len := 128) (shift := 1773) box14720 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box14976 : Box 14976 9496137813219476670 9496137813219476899 186062 := by
  exact advance (len := 128) (shift := 1775) box14848 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box15104 : Box 15104 10906314932681887309 10906314932681887573 187838 := by
  exact advance (len := 128) (shift := 1776) box14976 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box15232 : Box 15232 9264846136152888798 9264846136152889023 189616 := by
  exact advance (len := 128) (shift := 1778) box15104 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box15360 : Box 15360 11537157975819613637 11537157975819613918 191395 := by
  exact advance (len := 128) (shift := 1779) box15232 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box15488 : Box 15488 10436075334277956100 10436075334277956355 193176 := by
  exact advance (len := 128) (shift := 1781) box15360 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box15616 : Box 15616 13594239916905262172 13594239916905262505 194958 := by
  exact advance (len := 128) (shift := 1782) box15488 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box15744 : Box 15744 12640271539118810177 12640271539118810488 196742 := by
  exact advance (len := 128) (shift := 1784) box15616 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box15872 : Box 15872 16636701947136821740 16636701947136822150 198527 := by
  exact advance (len := 128) (shift := 1785) box15744 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box16000 : Box 16000 15367838768976940757 15367838768976941137 200314 := by
  exact advance (len := 128) (shift := 1787) box15872 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box16128 : Box 16128 9881133324519548634 9881133324519548879 202103 := by
  exact advance (len := 128) (shift := 1789) box16000 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box16256 : Box 16256 17546064514908696840 17546064514908697276 203892 := by
  exact advance (len := 128) (shift := 1789) box16128 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box16384 : Box 16384 10670085044561299009 10670085044561299275 205684 := by
  exact advance (len := 128) (shift := 1792) box16256 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box16512 : Box 16512 17637689225705889752 17637689225705890193 207476 := by
  exact advance (len := 128) (shift := 1792) box16384 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box16640 : Box 16640 9829798814982277662 9829798814982277909 209271 := by
  exact advance (len := 128) (shift := 1795) box16512 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box16768 : Box 16768 14663983689998507897 14663983689998508267 211066 := by
  exact advance (len := 128) (shift := 1795) box16640 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box16896 : Box 16896 14529129397952149635 14529129397952150002 212863 := by
  exact advance (len := 128) (shift := 1797) box16768 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box16972 : Box 16972 11191216208470882389 11191216208470882672 213931 := by
  exact advance (len := 76) (shift := 1068) box16896 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box17024 : Box 17024 9490581693422211490 9490581693422211731 214662 := by
  exact advance (len := 52) (shift := 731) box16972 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box17152 : Box 17152 16229508063566327637 16229508063566328050 216461 := by
  exact advance (len := 128) (shift := 1799) box17024 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box17280 : Box 17280 18034250858406969531 18034250858406969991 218262 := by
  exact advance (len := 128) (shift := 1801) box17152 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box17408 : Box 17408 12929991077675562640 12929991077675562971 220065 := by
  exact advance (len := 128) (shift := 1803) box17280 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box17536 : Box 17536 11879770175063024445 11879770175063024750 221869 := by
  exact advance (len := 128) (shift := 1804) box17408 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box17545 : Box 17545 10977101608938599601 10977101608938599884 221996 := by
  exact advance (len := 9) (shift := 127) box17536 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem box17596 : Box 17596 12148801779103829489 12148801779103829803 222715 := by
  exact advance (len := 51) (shift := 719) box17545 (by decide +kernel)

private theorem reach4 : Reachable ((4 : ℕ) : ℝ) := by simpa using Reachable.four

private theorem reach2 : Reachable ((2 : ℕ) : ℝ) := by
  have h : Nat.sqrt 4 = 2 := by decide +kernel
  simpa only [h] using sqrtStep reach4

private theorem reach1 : Reachable ((1 : ℕ) : ℝ) := by
  have h : Nat.sqrt 2 = 1 := by decide +kernel
  simpa only [h] using sqrtStep reach2

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach24 : Reachable ((24 : ℕ) : ℝ) := by
  exact step (n := 4) (k := 0) reach4 box4 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach5 : Reachable ((5 : ℕ) : ℝ) := by
  exact step (n := 24) (k := 5) reach24 box24 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach3 : Reachable ((3 : ℕ) : ℝ) := by
  exact step (n := 5) (k := 2) reach5 box5 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach6 : Reachable ((6 : ℕ) : ℝ) := by
  exact step (n := 3) (k := 0) reach3 box3 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach26 : Reachable ((26 : ℕ) : ℝ) := by
  exact step (n := 6) (k := 1) reach6 box6 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach46 : Reachable ((46 : ℕ) : ℝ) := by
  exact step (n := 26) (k := 4) reach26 box26 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach7 : Reachable ((7 : ℕ) : ℝ) := by
  exact step (n := 46) (k := 6) reach46 box46 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach8 : Reachable ((8 : ℕ) : ℝ) := by
  exact step (n := 7) (k := 2) reach7 box7 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach200 : Reachable ((200 : ℕ) : ℝ) := by
  exact step (n := 8) (k := 1) reach8 box8 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach29 : Reachable ((29 : ℕ) : ℝ) := by
  exact step (n := 200) (k := 8) reach200 box200 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach9 : Reachable ((9 : ℕ) : ℝ) := by
  exact step (n := 29) (k := 5) reach29 box29 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach10 : Reachable ((10 : ℕ) : ℝ) := by
  exact step (n := 5) (k := 1) reach5 box5 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach70 : Reachable ((70 : ℕ) : ℝ) := by
  exact step (n := 7) (k := 1) reach7 box7 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach36 : Reachable ((36 : ℕ) : ℝ) := by
  exact step (n := 70) (k := 6) reach70 box70 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach19 : Reachable ((19 : ℕ) : ℝ) := by
  exact step (n := 36) (k := 5) reach36 box36 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach11 : Reachable ((11 : ℕ) : ℝ) := by
  exact step (n := 19) (k := 4) reach19 box19 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach14 : Reachable ((14 : ℕ) : ℝ) := by
  exact step (n := 8) (k := 2) reach8 box8 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach23 : Reachable ((23 : ℕ) : ℝ) := by
  exact step (n := 14) (k := 3) reach14 box14 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach25 : Reachable ((25 : ℕ) : ℝ) := by
  exact step (n := 23) (k := 4) reach23 box23 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach37 : Reachable ((37 : ℕ) : ℝ) := by
  exact step (n := 25) (k := 4) reach25 box25 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach496 : Reachable ((496 : ℕ) : ℝ) := by
  exact step (n := 37) (k := 4) reach37 box37 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach12 : Reachable ((12 : ℕ) : ℝ) := by
  exact step (n := 496) (k := 10) reach496 box496 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach120 : Reachable ((120 : ℕ) : ℝ) := by
  exact step (n := 5) (k := 0) reach5 box5 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach35 : Reachable ((35 : ℕ) : ℝ) := by
  exact step (n := 120) (k := 7) reach120 box120 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach316 : Reachable ((316 : ℕ) : ℝ) := by
  exact step (n := 35) (k := 4) reach35 box35 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach18 : Reachable ((18 : ℕ) : ℝ) := by
  exact step (n := 316) (k := 9) reach316 box316 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach94 : Reachable ((94 : ℕ) : ℝ) := by
  exact step (n := 18) (k := 3) reach18 box18 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach13 : Reachable ((13 : ℕ) : ℝ) := by
  exact step (n := 94) (k := 7) reach94 box94 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach63 : Reachable ((63 : ℕ) : ℝ) := by
  exact step (n := 46) (k := 5) reach46 box46 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach534 : Reachable ((534 : ℕ) : ℝ) := by
  exact step (n := 63) (k := 5) reach63 box63 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach15 : Reachable ((15 : ℕ) : ℝ) := by
  exact step (n := 534) (k := 10) reach534 box534 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach16 : Reachable ((16 : ℕ) : ℝ) := by
  exact step (n := 13) (k := 3) reach13 box13 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach30 : Reachable ((30 : ℕ) : ℝ) := by
  exact step (n := 24) (k := 4) reach24 box24 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach106 : Reachable ((106 : ℕ) : ℝ) := by
  exact step (n := 30) (k := 4) reach30 box30 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach21 : Reachable ((21 : ℕ) : ℝ) := by
  exact step (n := 106) (k := 7) reach106 box106 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach17 : Reachable ((17 : ℕ) : ℝ) := by
  exact step (n := 21) (k := 4) reach21 box21 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach22 : Reachable ((22 : ℕ) : ℝ) := by
  exact step (n := 37) (k := 5) reach37 box37 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach20 : Reachable ((20 : ℕ) : ℝ) := by
  exact step (n := 22) (k := 4) reach22 box22 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach198 : Reachable ((198 : ℕ) : ℝ) := by
  exact step (n := 20) (k := 3) reach20 box20 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach27 : Reachable ((27 : ℕ) : ℝ) := by
  exact step (n := 198) (k := 8) reach198 box198 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach56 : Reachable ((56 : ℕ) : ℝ) := by
  exact step (n := 27) (k := 4) reach27 box27 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach218 : Reachable ((218 : ℕ) : ℝ) := by
  exact step (n := 56) (k := 5) reach56 box56 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach42 : Reachable ((42 : ℕ) : ℝ) := by
  exact step (n := 218) (k := 8) reach218 box218 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach39 : Reachable ((39 : ℕ) : ℝ) := by
  exact step (n := 42) (k := 5) reach42 box42 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach28 : Reachable ((28 : ℕ) : ℝ) := by
  exact step (n := 39) (k := 5) reach39 box39 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach43 : Reachable ((43 : ℕ) : ℝ) := by
  exact step (n := 10) (k := 2) reach10 box10 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach44 : Reachable ((44 : ℕ) : ℝ) := by
  exact step (n := 43) (k := 5) reach43 box43 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach50 : Reachable ((50 : ℕ) : ℝ) := by
  exact step (n := 44) (k := 5) reach44 box44 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach103 : Reachable ((103 : ℕ) : ℝ) := by
  exact step (n := 50) (k := 5) reach50 box50 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach365 : Reachable ((365 : ℕ) : ℝ) := by
  exact step (n := 103) (k := 6) reach103 box103 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach33 : Reachable ((33 : ℕ) : ℝ) := by
  exact step (n := 365) (k := 9) reach365 box365 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach203 : Reachable ((203 : ℕ) : ℝ) := by
  exact step (n := 33) (k := 4) reach33 box33 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach31 : Reachable ((31 : ℕ) : ℝ) := by
  exact step (n := 203) (k := 8) reach203 box203 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach427 : Reachable ((427 : ℕ) : ℝ) := by
  exact step (n := 22) (k := 3) reach22 box22 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach68 : Reachable ((68 : ℕ) : ℝ) := by
  exact step (n := 427) (k := 9) reach427 box427 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach32 : Reachable ((32 : ℕ) : ℝ) := by
  exact step (n := 68) (k := 6) reach68 box68 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach69 : Reachable ((69 : ℕ) : ℝ) := by
  exact step (n := 28) (k := 4) reach28 box28 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach34 : Reachable ((34 : ℕ) : ℝ) := by
  exact step (n := 69) (k := 6) reach69 box69 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach85 : Reachable ((85 : ℕ) : ℝ) := by
  exact step (n := 29) (k := 4) reach29 box29 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach101 : Reachable ((101 : ℕ) : ℝ) := by
  exact step (n := 85) (k := 6) reach85 box85 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach315 : Reachable ((315 : ℕ) : ℝ) := by
  exact step (n := 101) (k := 6) reach101 box101 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach351 : Reachable ((351 : ℕ) : ℝ) := by
  exact step (n := 315) (k := 8) reach315 box315 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach796 : Reachable ((796 : ℕ) : ℝ) := by
  exact step (n := 351) (k := 8) reach351 box351 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach83 : Reachable ((83 : ℕ) : ℝ) := by
  exact step (n := 796) (k := 10) reach796 box796 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach88 : Reachable ((88 : ℕ) : ℝ) := by
  exact step (n := 83) (k := 6) reach83 box83 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach125 : Reachable ((125 : ℕ) : ℝ) := by
  exact step (n := 88) (k := 6) reach88 box88 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach1861 : Reachable ((1861 : ℕ) : ℝ) := by
  exact step (n := 125) (k := 6) reach125 box125 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach378 : Reachable ((378 : ℕ) : ℝ) := by
  exact step (n := 1861) (k := 11) reach1861 box1861 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach38 : Reachable ((38 : ℕ) : ℝ) := by
  exact step (n := 378) (k := 9) reach378 box378 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach396 : Reachable ((396 : ℕ) : ℝ) := by
  exact step (n := 36) (k := 4) reach36 box36 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach2254 : Reachable ((2254 : ℕ) : ℝ) := by
  exact step (n := 396) (k := 8) reach396 box396 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach40 : Reachable ((40 : ℕ) : ℝ) := by
  exact step (n := 2254) (k := 12) reach2254 box2254 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach942 : Reachable ((942 : ℕ) : ℝ) := by
  exact step (n := 24) (k := 3) reach24 box24 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach217 : Reachable ((217 : ℕ) : ℝ) := by
  exact step (n := 942) (k := 10) reach942 box942 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach41 : Reachable ((41 : ℕ) : ℝ) := by
  exact step (n := 217) (k := 8) reach217 box217 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach290 : Reachable ((290 : ℕ) : ℝ) := by
  exact step (n := 21) (k := 3) reach21 box21 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach201 : Reachable ((201 : ℕ) : ℝ) := by
  exact step (n := 290) (k := 8) reach290 box290 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach884 : Reachable ((884 : ℕ) : ℝ) := by
  exact step (n := 201) (k := 7) reach201 box201 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach148 : Reachable ((148 : ℕ) : ℝ) := by
  exact step (n := 884) (k := 10) reach884 box884 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach104 : Reachable ((104 : ℕ) : ℝ) := by
  exact step (n := 148) (k := 7) reach148 box148 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach392 : Reachable ((392 : ℕ) : ℝ) := by
  exact step (n := 104) (k := 6) reach104 box104 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach45 : Reachable ((45 : ℕ) : ℝ) := by
  exact step (n := 392) (k := 9) reach392 box392 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach47 : Reachable ((47 : ℕ) : ℝ) := by
  exact step (n := 396) (k := 9) reach396 box396 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach253 : Reachable ((253 : ℕ) : ℝ) := by
  exact step (n := 34) (k := 4) reach34 box34 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach89 : Reachable ((89 : ℕ) : ℝ) := by
  exact step (n := 253) (k := 8) reach253 box253 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach134 : Reachable ((134 : ℕ) : ℝ) := by
  exact step (n := 89) (k := 6) reach89 box89 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach3691 : Reachable ((3691 : ℕ) : ℝ) := by
  exact step (n := 134) (k := 6) reach134 box134 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach666 : Reachable ((666 : ℕ) : ℝ) := by
  exact step (n := 3691) (k := 12) reach3691 box3691 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach1292 : Reachable ((1292 : ℕ) : ℝ) := by
  exact step (n := 666) (k := 9) reach666 box666 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach48 : Reachable ((48 : ℕ) : ℝ) := by
  exact step (n := 1292) (k := 11) reach1292 box1292 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach4342 : Reachable ((4342 : ℕ) : ℝ) := by
  exact step (n := 17) (k := 2) reach17 box17 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach49 : Reachable ((49 : ℕ) : ℝ) := by
  exact step (n := 4342) (k := 13) reach4342 box4342 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach781 : Reachable ((781 : ℕ) : ℝ) := by
  exact step (n := 198) (k := 7) reach198 box198 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach75 : Reachable ((75 : ℕ) : ℝ) := by
  exact step (n := 781) (k := 10) reach781 box781 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach51 : Reachable ((51 : ℕ) : ℝ) := by
  exact step (n := 75) (k := 6) reach75 box75 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach1725 : Reachable ((1725 : ℕ) : ℝ) := by
  exact step (n := 217) (k := 7) reach217 box217 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach229 : Reachable ((229 : ℕ) : ℝ) := by
  exact step (n := 1725) (k := 11) reach1725 box1725 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach2865 : Reachable ((2865 : ℕ) : ℝ) := by
  exact step (n := 229) (k := 7) reach229 box229 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach130 : Reachable ((130 : ℕ) : ℝ) := by
  exact step (n := 2865) (k := 12) reach2865 box2865 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach52 : Reachable ((52 : ℕ) : ℝ) := by
  exact step (n := 130) (k := 7) reach130 box130 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach53 : Reachable ((53 : ℕ) : ℝ) := by
  exact step (n := 229) (k := 8) reach229 box229 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach131 : Reachable ((131 : ℕ) : ℝ) := by
  exact step (n := 31) (k := 4) reach31 box31 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach54 : Reachable ((54 : ℕ) : ℝ) := by
  exact step (n := 131) (k := 7) reach131 box131 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach10719 : Reachable ((10719 : ℕ) : ℝ) := by
  exact step (n := 50) (k := 4) reach50 box50 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach225 : Reachable ((225 : ℕ) : ℝ) := by
  exact step (n := 10719) (k := 14) reach10719 box10719 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach2418 : Reachable ((2418 : ℕ) : ℝ) := by
  exact step (n := 225) (k := 7) reach225 box225 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach55 : Reachable ((55 : ℕ) : ℝ) := by
  exact step (n := 2418) (k := 12) reach2418 box2418 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach623 : Reachable ((623 : ℕ) : ℝ) := by
  exact step (n := 38) (k := 4) reach38 box38 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach750 : Reachable ((750 : ℕ) : ℝ) := by
  exact step (n := 623) (k := 9) reach623 box623 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach61 : Reachable ((61 : ℕ) : ℝ) := by
  exact step (n := 750) (k := 10) reach750 box750 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach412 : Reachable ((412 : ℕ) : ℝ) := by
  exact step (n := 61) (k := 5) reach61 box61 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach57 : Reachable ((57 : ℕ) : ℝ) := by
  exact step (n := 412) (k := 9) reach412 box412 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach1341 : Reachable ((1341 : ℕ) : ℝ) := by
  exact step (n := 70) (k := 5) reach70 box70 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach58 : Reachable ((58 : ℕ) : ℝ) := by
  exact step (n := 1341) (k := 11) reach1341 box1341 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach79 : Reachable ((79 : ℕ) : ℝ) := by
  exact step (n := 11) (k := 2) reach11 box11 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach4515 : Reachable ((4515 : ℕ) : ℝ) := by
  exact step (n := 79) (k := 5) reach79 box79 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach59 : Reachable ((59 : ℕ) : ℝ) := by
  exact step (n := 4515) (k := 13) reach4515 box4515 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach60 : Reachable ((60 : ℕ) : ℝ) := by
  exact step (n := 134) (k := 7) reach134 box134 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach961 : Reachable ((961 : ℕ) : ℝ) := by
  exact step (n := 203) (k := 7) reach203 box203 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach247 : Reachable ((247 : ℕ) : ℝ) := by
  exact step (n := 961) (k := 10) reach961 box961 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach78 : Reachable ((78 : ℕ) : ℝ) := by
  exact step (n := 247) (k := 8) reach247 box247 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach62 : Reachable ((62 : ℕ) : ℝ) := by
  exact step (n := 78) (k := 6) reach78 box78 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach1904 : Reachable ((1904 : ℕ) : ℝ) := by
  exact step (n := 10) (k := 1) reach10 box10 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach442 : Reachable ((442 : ℕ) : ℝ) := by
  exact step (n := 1904) (k := 11) reach1904 box1904 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach6673 : Reachable ((6673 : ℕ) : ℝ) := by
  exact step (n := 442) (k := 8) reach442 box442 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach577 : Reachable ((577 : ℕ) : ℝ) := by
  exact step (n := 6673) (k := 13) reach6673 box6673 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach422 : Reachable ((422 : ℕ) : ℝ) := by
  exact step (n := 577) (k := 9) reach577 box577 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach64 : Reachable ((64 : ℕ) : ℝ) := by
  exact step (n := 422) (k := 9) reach422 box422 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach65 : Reachable ((65 : ℕ) : ℝ) := by
  exact step (n := 17) (k := 3) reach17 box17 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach169 : Reachable ((169 : ℕ) : ℝ) := by
  exact step (n := 54) (k := 5) reach54 box54 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach239 : Reachable ((239 : ℕ) : ℝ) := by
  exact step (n := 169) (k := 7) reach169 box169 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach66 : Reachable ((66 : ℕ) : ℝ) := by
  exact step (n := 239) (k := 8) reach239 box239 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach67 : Reachable ((67 : ℕ) : ℝ) := by
  exact step (n := 79) (k := 6) reach79 box79 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach71 : Reachable ((71 : ℕ) : ℝ) := by
  exact step (n := 47) (k := 5) reach47 box47 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach8394 : Reachable ((8394 : ℕ) : ℝ) := by
  exact step (n := 49) (k := 4) reach49 box49 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach3767 : Reachable ((3767 : ℕ) : ℝ) := by
  exact step (n := 8394) (k := 13) reach8394 box8394 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach776 : Reachable ((776 : ℕ) : ℝ) := by
  exact step (n := 3767) (k := 12) reach3767 box3767 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach72 : Reachable ((72 : ℕ) : ℝ) := by
  exact step (n := 776) (k := 10) reach776 box776 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach1408 : Reachable ((1408 : ℕ) : ℝ) := by
  exact step (n := 25) (k := 3) reach25 box25 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach73 : Reachable ((73 : ℕ) : ℝ) := by
  exact step (n := 1408) (k := 11) reach1408 box1408 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach720 : Reachable ((720 : ℕ) : ℝ) := by
  exact step (n := 6) (k := 0) reach6 box6 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach2576 : Reachable ((2576 : ℕ) : ℝ) := by
  exact step (n := 720) (k := 9) reach720 box720 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach74 : Reachable ((74 : ℕ) : ℝ) := by
  exact step (n := 2576) (k := 12) reach2576 box2576 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach784 : Reachable ((784 : ℕ) : ℝ) := by
  exact step (n := 39) (k := 4) reach39 box39 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach76 : Reachable ((76 : ℕ) : ℝ) := by
  exact step (n := 784) (k := 10) reach784 box784 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach81 : Reachable ((81 : ℕ) : ℝ) := by
  exact step (n := 442) (k := 9) reach442 box442 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach77 : Reachable ((77 : ℕ) : ℝ) := by
  exact step (n := 81) (k := 6) reach81 box81 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach248 : Reachable ((248 : ℕ) : ℝ) := by
  exact step (n := 534) (k := 9) reach534 box534 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach80 : Reachable ((80 : ℕ) : ℝ) := by
  exact step (n := 248) (k := 8) reach248 box248 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach156 : Reachable ((156 : ℕ) : ℝ) := by
  exact step (n := 496) (k := 9) reach496 box496 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach142 : Reachable ((142 : ℕ) : ℝ) := by
  exact step (n := 156) (k := 7) reach156 box156 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach82 : Reachable ((82 : ℕ) : ℝ) := by
  exact step (n := 142) (k := 7) reach142 box142 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach363 : Reachable ((363 : ℕ) : ℝ) := by
  exact step (n := 60) (k := 5) reach60 box60 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach1048 : Reachable ((1048 : ℕ) : ℝ) := by
  exact step (n := 363) (k := 8) reach363 box363 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach445 : Reachable ((445 : ℕ) : ℝ) := by
  exact step (n := 1048) (k := 10) reach1048 box1048 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach84 : Reachable ((84 : ℕ) : ℝ) := by
  exact step (n := 445) (k := 9) reach445 box445 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach901 : Reachable ((901 : ℕ) : ℝ) := by
  exact step (n := 67) (k := 5) reach67 box67 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach165 : Reachable ((165 : ℕ) : ℝ) := by
  exact step (n := 901) (k := 10) reach901 box901 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach204 : Reachable ((204 : ℕ) : ℝ) := by
  exact step (n := 165) (k := 7) reach165 box165 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach1002 : Reachable ((1002 : ℕ) : ℝ) := by
  exact step (n := 204) (k := 7) reach204 box204 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach326 : Reachable ((326 : ℕ) : ℝ) := by
  exact step (n := 1002) (k := 10) reach1002 box1002 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach450 : Reachable ((450 : ℕ) : ℝ) := by
  exact step (n := 326) (k := 8) reach326 box326 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach8075 : Reachable ((8075 : ℕ) : ℝ) := by
  exact step (n := 450) (k := 8) reach450 box450 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach2651 : Reachable ((2651 : ℕ) : ℝ) := by
  exact step (n := 8075) (k := 13) reach8075 box8075 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach86 : Reachable ((86 : ℕ) : ℝ) := by
  exact step (n := 2651) (k := 12) reach2651 box2651 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach1751 : Reachable ((1751 : ℕ) : ℝ) := by
  exact step (n := 72) (k := 5) reach72 box72 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach252 : Reachable ((252 : ℕ) : ℝ) := by
  exact step (n := 1751) (k := 11) reach1751 box1751 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach87 : Reachable ((87 : ℕ) : ℝ) := by
  exact step (n := 252) (k := 8) reach252 box252 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach1573 : Reachable ((1573 : ℕ) : ℝ) := by
  exact step (n := 42) (k := 4) reach42 box42 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach132 : Reachable ((132 : ℕ) : ℝ) := by
  exact step (n := 1573) (k := 11) reach1573 box1573 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach3167 : Reachable ((3167 : ℕ) : ℝ) := by
  exact step (n := 132) (k := 6) reach132 box132 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach235 : Reachable ((235 : ℕ) : ℝ) := by
  exact step (n := 3167) (k := 12) reach3167 box3167 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach3699 : Reachable ((3699 : ℕ) : ℝ) := by
  exact step (n := 235) (k := 7) reach235 box235 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach676 : Reachable ((676 : ℕ) : ℝ) := by
  exact step (n := 3699) (k := 12) reach3699 box3699 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach1467 : Reachable ((1467 : ℕ) : ℝ) := by
  exact step (n := 676) (k := 9) reach676 box676 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach90 : Reachable ((90 : ℕ) : ℝ) := by
  exact step (n := 1467) (k := 11) reach1467 box1467 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach91 : Reachable ((91 : ℕ) : ℝ) := by
  exact step (n := 49) (k := 5) reach49 box49 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach16972 : Reachable ((16972 : ℕ) : ℝ) := by
  exact step (n := 2865) (k := 11) reach2865 box2865 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach92 : Reachable ((92 : ℕ) : ℝ) := by
  exact step (n := 16972) (k := 15) reach16972 box16972 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach5178 : Reachable ((5178 : ℕ) : ℝ) := by
  exact step (n := 80) (k := 5) reach80 box80 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach118 : Reachable ((118 : ℕ) : ℝ) := by
  exact step (n := 5178) (k := 13) reach5178 box5178 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach1100 : Reachable ((1100 : ℕ) : ℝ) := by
  exact step (n := 118) (k := 6) reach118 box118 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach634 : Reachable ((634 : ℕ) : ℝ) := by
  exact step (n := 1100) (k := 10) reach1100 box1100 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach862 : Reachable ((862 : ℕ) : ℝ) := by
  exact step (n := 634) (k := 9) reach634 box634 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach128 : Reachable ((128 : ℕ) : ℝ) := by
  exact step (n := 862) (k := 10) reach862 box862 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach2336 : Reachable ((2336 : ℕ) : ℝ) := by
  exact step (n := 128) (k := 6) reach128 box128 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach2227 : Reachable ((2227 : ℕ) : ℝ) := by
  exact step (n := 2336) (k := 11) reach2336 box2336 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach1475 : Reachable ((1475 : ℕ) : ℝ) := by
  exact step (n := 2227) (k := 11) reach2227 box2227 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach93 : Reachable ((93 : ℕ) : ℝ) := by
  exact step (n := 1475) (k := 11) reach1475 box1475 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach1532 : Reachable ((1532 : ℕ) : ℝ) := by
  exact step (n := 71) (k := 5) reach71 box71 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach114 : Reachable ((114 : ℕ) : ℝ) := by
  exact step (n := 1532) (k := 11) reach1532 box1532 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach817 : Reachable ((817 : ℕ) : ℝ) := by
  exact step (n := 114) (k := 6) reach114 box114 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach95 : Reachable ((95 : ℕ) : ℝ) := by
  exact step (n := 817) (k := 10) reach817 box817 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach1483 : Reachable ((1483 : ℕ) : ℝ) := by
  exact step (n := 378) (k := 8) reach378 box378 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach96 : Reachable ((96 : ℕ) : ℝ) := by
  exact step (n := 1483) (k := 11) reach1483 box1483 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach9237 : Reachable ((9237 : ℕ) : ℝ) := by
  exact step (n := 1483) (k := 10) reach1483 box1483 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach97 : Reachable ((97 : ℕ) : ℝ) := by
  exact step (n := 9237) (k := 14) reach9237 box9237 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach2719 : Reachable ((2719 : ℕ) : ℝ) := by
  exact step (n := 130) (k := 6) reach130 box130 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach98 : Reachable ((98 : ℕ) : ℝ) := by
  exact step (n := 2719) (k := 12) reach2719 box2719 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach2396 : Reachable ((2396 : ℕ) : ℝ) := by
  exact step (n := 1292) (k := 10) reach1292 box1292 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach2796 : Reachable ((2796 : ℕ) : ℝ) := by
  exact step (n := 2396) (k := 11) reach2396 box2396 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach12985 : Reachable ((12985 : ℕ) : ℝ) := by
  exact step (n := 2796) (k := 11) reach2796 box2796 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach824 : Reachable ((824 : ℕ) : ℝ) := by
  exact step (n := 12985) (k := 14) reach12985 box12985 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach99 : Reachable ((99 : ℕ) : ℝ) := by
  exact step (n := 824) (k := 10) reach824 box824 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach147 : Reachable ((147 : ℕ) : ℝ) := by
  exact step (n := 12) (k := 2) reach12 box12 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach100 : Reachable ((100 : ℕ) : ℝ) := by
  exact step (n := 147) (k := 7) reach147 box147 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach5040 : Reachable ((5040 : ℕ) : ℝ) := by
  exact step (n := 7) (k := 0) reach7 box7 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach102 : Reachable ((102 : ℕ) : ℝ) := by
  exact step (n := 5040) (k := 13) reach5040 box5040 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach5421 : Reachable ((5421 : ℕ) : ℝ) := by
  exact step (n := 1408) (k := 10) reach1408 box1408 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach152 : Reachable ((152 : ℕ) : ℝ) := by
  exact step (n := 5421) (k := 13) reach5421 box5421 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach122 : Reachable ((122 : ℕ) : ℝ) := by
  exact step (n := 152) (k := 7) reach152 box152 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach1485 : Reachable ((1485 : ℕ) : ℝ) := by
  exact step (n := 122) (k := 6) reach122 box122 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach9370 : Reachable ((9370 : ℕ) : ℝ) := by
  exact step (n := 1485) (k := 10) reach1485 box1485 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach105 : Reachable ((105 : ℕ) : ℝ) := by
  exact step (n := 9370) (k := 14) reach9370 box9370 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach1245 : Reachable ((1245 : ℕ) : ℝ) := by
  exact step (n := 41) (k := 4) reach41 box41 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach1726 : Reachable ((1726 : ℕ) : ℝ) := by
  exact step (n := 1245) (k := 10) reach1245 box1245 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach230 : Reachable ((230 : ℕ) : ℝ) := by
  exact step (n := 1726) (k := 11) reach1726 box1726 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach2990 : Reachable ((2990 : ℕ) : ℝ) := by
  exact step (n := 230) (k := 7) reach230 box230 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach166 : Reachable ((166 : ℕ) : ℝ) := by
  exact step (n := 2990) (k := 12) reach2990 box2990 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach212 : Reachable ((212 : ℕ) : ℝ) := by
  exact step (n := 166) (k := 7) reach166 box166 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach1399 : Reachable ((1399 : ℕ) : ℝ) := by
  exact step (n := 212) (k := 7) reach212 box212 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach5086 : Reachable ((5086 : ℕ) : ℝ) := by
  exact step (n := 1399) (k := 10) reach1399 box1399 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach107 : Reachable ((107 : ℕ) : ℝ) := by
  exact step (n := 5086) (k := 13) reach5086 box5086 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach191 : Reachable ((191 : ℕ) : ℝ) := by
  exact step (n := 94) (k := 6) reach94 box94 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach585 : Reachable ((585 : ℕ) : ℝ) := by
  exact step (n := 191) (k := 7) reach191 box191 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach466 : Reachable ((466 : ℕ) : ℝ) := by
  exact step (n := 585) (k := 9) reach585 box585 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach108 : Reachable ((108 : ℕ) : ℝ) := by
  exact step (n := 466) (k := 9) reach466 box466 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach17545 : Reachable ((17545 : ℕ) : ℝ) := by
  exact step (n := 52) (k := 4) reach52 box52 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach109 : Reachable ((109 : ℕ) : ℝ) := by
  exact step (n := 17545) (k := 15) reach17545 box17545 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach5940 : Reachable ((5940 : ℕ) : ℝ) := by
  exact step (n := 81) (k := 5) reach81 box81 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach264 : Reachable ((264 : ℕ) : ℝ) := by
  exact step (n := 5940) (k := 13) reach5940 box5940 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach113 : Reachable ((113 : ℕ) : ℝ) := by
  exact step (n := 264) (k := 8) reach264 box264 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach759 : Reachable ((759 : ℕ) : ℝ) := by
  exact step (n := 113) (k := 6) reach113 box113 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach4261 : Reachable ((4261 : ℕ) : ℝ) := by
  exact step (n := 759) (k := 9) reach759 box759 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach2110 : Reachable ((2110 : ℕ) : ℝ) := by
  exact step (n := 4261) (k := 12) reach4261 box4261 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach951 : Reachable ((951 : ℕ) : ℝ) := by
  exact step (n := 2110) (k := 11) reach2110 box2110 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach231 : Reachable ((231 : ℕ) : ℝ) := by
  exact step (n := 951) (k := 10) reach951 box951 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach3120 : Reachable ((3120 : ℕ) : ℝ) := by
  exact step (n := 231) (k := 7) reach231 box231 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach214 : Reachable ((214 : ℕ) : ℝ) := by
  exact step (n := 3120) (k := 12) reach3120 box3120 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach1521 : Reachable ((1521 : ℕ) : ℝ) := by
  exact step (n := 214) (k := 7) reach214 box214 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach110 : Reachable ((110 : ℕ) : ℝ) := by
  exact step (n := 1521) (k := 11) reach1521 box1521 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach17596 : Reachable ((17596 : ℕ) : ℝ) := by
  exact step (n := 1573) (k := 10) reach1573 box1573 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach111 : Reachable ((111 : ℕ) : ℝ) := by
  exact step (n := 17596) (k := 15) reach17596 box17596 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach469 : Reachable ((469 : ℕ) : ℝ) := by
  exact step (n := 62) (k := 5) reach62 box62 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach112 : Reachable ((112 : ℕ) : ℝ) := by
  exact step (n := 469) (k := 9) reach469 box469 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach11296 : Reachable ((11296 : ℕ) : ℝ) := by
  exact step (n := 30) (k := 3) reach30 box30 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach312 : Reachable ((312 : ℕ) : ℝ) := by
  exact step (n := 11296) (k := 14) reach11296 box11296 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach328 : Reachable ((328 : ℕ) : ℝ) := by
  exact step (n := 312) (k := 8) reach312 box312 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach471 : Reachable ((471 : ℕ) : ℝ) := by
  exact step (n := 328) (k := 8) reach328 box328 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach115 : Reachable ((115 : ℕ) : ℝ) := by
  exact step (n := 471) (k := 9) reach471 box471 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach848 : Reachable ((848 : ℕ) : ℝ) := by
  exact step (n := 200) (k := 7) reach200 box200 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach116 : Reachable ((116 : ℕ) : ℝ) := by
  exact step (n := 848) (k := 10) reach848 box848 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach543 : Reachable ((543 : ℕ) : ℝ) := by
  exact step (n := 14) (k := 2) reach14 box14 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach277 : Reachable ((277 : ℕ) : ℝ) := by
  exact step (n := 543) (k := 9) reach543 box543 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach151 : Reachable ((151 : ℕ) : ℝ) := by
  exact step (n := 277) (k := 8) reach277 box277 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach117 : Reachable ((117 : ℕ) : ℝ) := by
  exact step (n := 151) (k := 7) reach151 box151 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach633 : Reachable ((633 : ℕ) : ℝ) := by
  exact step (n := 23) (k := 3) reach23 box23 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach851 : Reachable ((851 : ℕ) : ℝ) := by
  exact step (n := 633) (k := 9) reach633 box633 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem reach119 : Reachable ((119 : ℕ) : ℝ) := by
  exact step (n := 851) (k := 10) reach851 box851 (by decide +kernel)

end KnuthReachable

open KnuthReachable
theorem OMA.solution : OMA.R_oeis_a242465_R1.H1 := by
  intro n hn hupper
  interval_cases n
  · exact reach1
  · exact reach2
  · exact reach3
  · exact reach4
  · exact reach5
  · exact reach6
  · exact reach7
  · exact reach8
  · exact reach9
  · exact reach10
  · exact reach11
  · exact reach12
  · exact reach13
  · exact reach14
  · exact reach15
  · exact reach16
  · exact reach17
  · exact reach18
  · exact reach19
  · exact reach20
  · exact reach21
  · exact reach22
  · exact reach23
  · exact reach24
  · exact reach25
  · exact reach26
  · exact reach27
  · exact reach28
  · exact reach29
  · exact reach30
  · exact reach31
  · exact reach32
  · exact reach33
  · exact reach34
  · exact reach35
  · exact reach36
  · exact reach37
  · exact reach38
  · exact reach39
  · exact reach40
  · exact reach41
  · exact reach42
  · exact reach43
  · exact reach44
  · exact reach45
  · exact reach46
  · exact reach47
  · exact reach48
  · exact reach49
  · exact reach50
  · exact reach51
  · exact reach52
  · exact reach53
  · exact reach54
  · exact reach55
  · exact reach56
  · exact reach57
  · exact reach58
  · exact reach59
  · exact reach60
  · exact reach61
  · exact reach62
  · exact reach63
  · exact reach64
  · exact reach65
  · exact reach66
  · exact reach67
  · exact reach68
  · exact reach69
  · exact reach70
  · exact reach71
  · exact reach72
  · exact reach73
  · exact reach74
  · exact reach75
  · exact reach76
  · exact reach77
  · exact reach78
  · exact reach79
  · exact reach80
  · exact reach81
  · exact reach82
  · exact reach83
  · exact reach84
  · exact reach85
  · exact reach86
  · exact reach87
  · exact reach88
  · exact reach89
  · exact reach90
  · exact reach91
  · exact reach92
  · exact reach93
  · exact reach94
  · exact reach95
  · exact reach96
  · exact reach97
  · exact reach98
  · exact reach99
  · exact reach100
  · exact reach101
  · exact reach102
  · exact reach103
  · exact reach104
  · exact reach105
  · exact reach106
  · exact reach107
  · exact reach108
  · exact reach109
  · exact reach110
  · exact reach111
  · exact reach112
  · exact reach113
  · exact reach114
  · exact reach115
  · exact reach116
  · exact reach117
  · exact reach118
  · exact reach119
