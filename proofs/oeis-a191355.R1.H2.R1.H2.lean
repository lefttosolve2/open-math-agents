import OMAReductions.R_oeis_a191355_R1_H2_R1
import Mathlib

namespace A191355Prefix

open OMA.S_oeis_a191355
open OMA.R_oeis_a191355_R1_H2_R1 (pow_bounds)

private def headDigits (n d r : ℕ) : ℕ := n / 10 ^ (d - r)

private def rev10 (r n : ℕ) : ℕ := Nat.ofDigits 10 (Nat.digitsAppend 10 r n).reverse

private theorem rev10_list (l : List ℕ) (h : ∀ a ∈ l, a < 10) :
    rev10 l.length (Nat.ofDigits 10 l) = Nat.ofDigits 10 l.reverse := by
  have he := (Nat.setInvOn_digitsAppend_ofDigits (b := 10) (by decide) l.length).1
    (show l ∈ {u : List ℕ | u.length = l.length ∧ ∀ a ∈ u, a < 10} from ⟨rfl, h⟩)
  unfold rev10
  rw [he]

private theorem pal_reverse {n d r : ℕ} (hd : (Nat.digits 10 n).length = d)
    (hr : r ≤ d) (h : IsPal n) :
    rev10 r (n % 10 ^ r) = headDigits n d r ∧ rev10 r (headDigits n d r) = n % 10 ^ r := by
  let l := Nat.digits 10 n
  have hlen : (l.take r).length = r := by
    simp [l, hd, Nat.min_eq_left hr]
  have he : (l.take r).reverse = l.drop (d - r) := by
    rw [List.reverse_take, show l.reverse = l from h, show l.length = d from hd]
  have htake : n % 10 ^ r = Nat.ofDigits 10 (l.take r) :=
    Nat.self_mod_pow_eq_ofDigits_take r n (by decide)
  have hdrop : headDigits n d r = Nat.ofDigits 10 (l.take r).reverse := by
    rw [headDigits, Nat.self_div_pow_eq_ofDigits_drop (d-r) n (by decide), he]
  have hdigits : ∀ a ∈ l.take r, a < 10 :=
    fun _ ha => Nat.digits_lt_base (by decide) (List.mem_of_mem_take ha)
  constructor
  · rw [htake, hdrop]
    simpa only [hlen] using rev10_list (l.take r) hdigits
  · rw [hdrop, htake]
    have he' : ∀ a ∈ (l.take r).reverse, a < 10 := by simpa using hdigits
    simpa only [List.reverse_reverse, List.length_reverse, hlen] using
      rev10_list (l.take r).reverse he'

private theorem prefix_next {n d r : ℕ} (hr : r + 1 ≤ d) :
    headDigits n d (r + 1) / 10 = headDigits n d r := by
  have he : d - r = (d - (r + 1)) + 1 := by omega
  simp [headDigits, Nat.div_div_eq_div_mul, he, pow_succ]

private theorem cube_length {k d : ℕ} (hd : (Nat.digits 10 k).length = d)
    (hd3 : 3 ≤ d) (h0 : k ≠ 0) (h : 700 ≤ headDigits k d 3) :
    (Nat.digits 10 (k ^ 3)).length = 3*d := by
  have hm := Nat.div_mul_le_self k (10^(d-3))
  have hkl : 700 * 10^(d-3) ≤ k :=
    (Nat.mul_le_mul_right _ h).trans hm
  have hku := (pow_bounds h0 hd.symm).2
  have hlo := Nat.pow_le_pow_left hkl 3
  have hhi := Nat.pow_lt_pow_left hku (by decide : 3 ≠ 0)
  have he : 3*d-1 = (d-3)*3+8 := by omega
  have hu : d*3 = 3*d := by omega
  have hl : 10^(3*d-1) ≤ k^3 := by
    rw [he, pow_add]
    rw [mul_pow, ← pow_mul] at hlo
    exact (Nat.mul_le_mul_left _ (by decide : 10^8 ≤ 700^3)).trans
      (by simpa [Nat.mul_comm] using hlo)
  rw [← pow_mul, hu] at hhi
  have hl' := (Nat.lt_digits_length_iff (by decide : 1 < 10) (k^3)).2 hl
  have hu' := (Nat.digits_length_le_iff (by decide : 1 < 10) (k^3)).2 hhi
  omega

private theorem prefix_cube_band {k d r : ℕ} (hr : r ≤ d) :
    (headDigits k d r)^3 < (headDigits (k^3) (3*d) r + 1) * 10^(2*r) ∧
    headDigits (k^3) (3*d) r * 10^(2*r) < (headDigits k d r + 1)^3 := by
  let z : ℕ := 10^(d-r)
  let p := headDigits k d r
  let u := headDigits (k^3) (3*d) r
  have hz : 0 < z := by dsimp [z]; positivity
  have he : 10^(3*d-r) = 10^(2*r)*z^3 := by
    have he' : 3*d-r = 2*r+(d-r)*3 := by omega
    rw [he', pow_add]
    congr 1
    exact pow_mul 10 (d-r) 3
  have hp0 : p*z ≤ k := Nat.div_mul_le_self _ _
  have hp1 : k < (p+1)*z := (Nat.div_lt_iff_lt_mul hz).1 (Nat.lt_succ_self _)
  have hu0 := Nat.div_mul_le_self (k^3) (10^(3*d-r))
  have hu1 : k^3 < (u+1)*10^(3*d-r) :=
    (Nat.div_lt_iff_lt_mul (by positivity)).1 (Nat.lt_succ_self _)
  change u*10^(3*d-r) ≤ k^3 at hu0
  rw [he, ← mul_assoc] at hu0 hu1
  have hz3 : 0 < z^3 := by positivity
  constructor
  · apply Nat.lt_of_mul_lt_mul_right
    exact (by simpa only [mul_pow] using (Nat.pow_le_pow_left hp0 3).trans_lt hu1)
  · apply Nat.lt_of_mul_lt_mul_right
    exact hu0.trans_lt (by simpa only [mul_pow] using Nat.pow_lt_pow_left hp1 (by decide : 3 ≠ 0))

private def admissible (r p : ℕ) : Bool :=
  let u := rev10 r ((rev10 r p)^3 % 10^r)
  decide (p^3 < (u+1)*10^(2*r) ∧ u*10^(2*r) < (p+1)^3)

private theorem admissible_sound {k d r : ℕ} (hk : IsPal k) (hc : IsPal (k^3))
    (hd : (Nat.digits 10 k).length = d) (hcube : (Nat.digits 10 (k^3)).length = 3*d)
    (hr : r ≤ d) : admissible r (headDigits k d r) = true := by
  have hp := (pal_reverse hd hr hk).2
  have hq := (pal_reverse hcube (by omega : r ≤ 3*d) hc).1
  unfold admissible
  rw [hp, ← Nat.pow_mod, hq]
  exact decide_eq_true (prefix_cube_band hr)

private def prefixes : ℕ → List ℕ
  | 0 => [725, 727, 729]
  | n+1 => (prefixes n).flatMap fun p =>
      ((List.range 10).map fun a => 10*p+a).filter (admissible (n+4))

private theorem prefix_mem {k d : ℕ} (hk : IsPal k) (hc : IsPal (k^3))
    (hd : (Nat.digits 10 k).length = d) (hcube : (Nat.digits 10 (k^3)).length = 3*d)
    (hstart : headDigits k d 3 ∈ prefixes 0) (n : ℕ) (hn : n+3 ≤ d) :
    headDigits k d (n+3) ∈ prefixes n := by
  induction n with
  | zero => exact hstart
  | succ n ih =>
    have hp := prefix_next (n := k) (r := n+3) (d := d) (by omega)
    have hmem := ih (by omega)
    have he : n+1+3 = n+4 := by omega
    rw [prefixes, List.mem_flatMap, he]
    refine ⟨headDigits k d (n+3), hmem, List.mem_filter.mpr ⟨?_,
      admissible_sound hk hc hd hcube (by omega)⟩⟩
    have hm := Nat.mod_lt (headDigits k d (n+4)) (by decide : 0 < 10)
    apply List.mem_map.mpr
    refine ⟨headDigits k d (n+4)%10, List.mem_range.mpr hm, ?_⟩
    rw [show headDigits k d (n+3) = headDigits k d (n+4)/10 from hp.symm]
    omega

private theorem small_lengths : ∀ j : Fin 10,
    ((prefixes j.val).all fun p => decide (rev10 (j.val+3) p ≠ p ∨
      rev10 (3*(j.val+3)) (p^3) ≠ p^3)) = true := by decide +kernel

private theorem prefix_twelve : prefixes 9 = [729999999997, 729999999999] := by decide +kernel

private theorem ofDigits_nines (t : ℕ) : Nat.ofDigits 10 (List.replicate t 9) + 1 = 10^t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [List.replicate_succ, Nat.ofDigits_cons, pow_succ]
    omega

private theorem packed_value (l h : List ℕ) (t : ℕ) :
    Nat.ofDigits 10 (l ++ List.replicate t 9 ++ h) + 10^l.length =
      Nat.ofDigits 10 l + 10^l.length*10^t*(Nat.ofDigits 10 h+1) := by
  simp only [Nat.ofDigits_append, List.length_append, List.length_replicate, pow_add]
  calc
    _ = Nat.ofDigits 10 l + 10^l.length *
        ((Nat.ofDigits 10 (List.replicate t 9) + 1) + 10^t*Nat.ofDigits 10 h) := by ring
    _ = _ := by rw [ofDigits_nines]; ring

private theorem candidate_rev {a j t p : ℕ} (ha : a < 10) (hj : j < 10)
    (hp : p + (100 - (10*j+a)) = 73*(100*10^t)) :
    rev10 (t+4) p + 73 = (10*a+j+1)*(100*10^t) := by
  let l := [a,j] ++ List.replicate t 9 ++ [2,7]
  have hl : l.length = t+4 := by simp [l]
  have hdigits : ∀ x ∈ l, x < 10 := by
    simp only [l, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_replicate]
    grind
  have hv := packed_value [a,j] [2,7] t
  change Nat.ofDigits 10 l + 100 = a + 10*j + 100*10^t*(72+1) at hv
  have hval : Nat.ofDigits 10 l = p := by omega
  have hr := rev10_list l hdigits
  rw [hl, hval] at hr
  have hrew : l.reverse = [7,2] ++ List.replicate t 9 ++ [j,a] := by
    simp [l, List.reverse_append, List.append_assoc]
  rw [hr, hrew]
  have hv2 := packed_value [7,2] [j,a] t
  change Nat.ofDigits 10 ([7,2] ++ List.replicate t 9 ++ [j,a]) + 100 =
    27 + 100*10^t*(j + 10*a + 1) at hv2
  rw [show (10*a+j+1)*(100*10^t) = 100*10^t*(j+10*a+1) by ring]
  omega

private theorem cube_suffix {x q s : ℕ} (hs : 389017 ≤ 10^(s+6)) (hx : x + 73 = q*10^(s+6)) :
    x^3 % 10^(s+8) = ((15987*q-1)%100)*10^(s+6) + (10^(s+6)-389017) := by
  let B : ℕ := 10^(s+6)
  let b := (15987*q-1)%100
  let m := b*B + (B-389017)
  have hB : 0 < B := by dsimp [B]; positivity
  have hq : 0 < q := by by_contra! h; interval_cases q; simp at hx
  have he : 10^(s+8) = 100*B := by
    change (10:ℕ)^(s+8) = 100*10^(s+6)
    rw [show s+8 = (s+6)+2 by omega, pow_add]
    ring
  have hcast : (B : ℤ) = 100*10^(s+4) := by
    dsimp [B]
    push_cast
    rw [show s+6 = (s+4)+2 by omega, pow_add]
    ring
  have hxz : (x : ℤ) = q*B-73 := by
    have hh : (x : ℤ)+73 = q*B := by exact_mod_cast hx
    linarith
  have hq1 : 1 ≤ 15987*q := by omega
  have hb : (b:ℤ)+100*((15987*q-1 : ℕ)/100 : ℕ) = 15987*q-1 := by
    have h := Nat.mod_add_div (15987*q-1) 100
    change b + 100*((15987*q-1)/100) = 15987*q-1 at h
    have hi : (b:ℤ)+100*((15987*q-1 : ℕ)/100 : ℕ)+1 = 15987*q := by
      exact_mod_cast (show b + 100*((15987*q-1)/100) + 1 = 15987*q by omega)
    linarith
  have hmz : (m:ℤ) = (b:ℤ)*B + ((B:ℤ)-389017) := by
    have hB3 : 389017 ≤ B := hs
    simp [m, Nat.cast_sub hB3]
  have hInt : (x : ℤ)^3 ≡ (m : ℤ) [ZMOD (100 : ℤ)*B] := by
    apply Int.modEq_iff_dvd.mpr
    refine ⟨-(((15987*q-1 : ℕ)/100 : ℕ) : ℤ) + (219*(q:ℤ)^2-(q:ℤ)^3*B)*10^(s+4), ?_⟩
    rw [hmz, hxz]
    have hb' : (b:ℤ) = 15987*q-1-100*((15987*q-1 : ℕ)/100 : ℕ) := by linarith
    rw [hb', hcast]
    ring
  have hNat : x^3 ≡ m [MOD 100*B] := by
    apply Int.natCast_modEq_iff.mp
    push_cast
    exact hInt
  have hm : m < 100*B := by
    have hb' : b ≤ 99 := by
      have := Nat.mod_lt (15987*q-1) (by decide : 0 < 100)
      omega
    dsimp [m]
    have := Nat.mul_le_mul_right B hb'
    omega
  change x^3 % (100*B) = m % (100*B) at hNat
  rw [he, hNat, Nat.mod_eq_of_lt hm]

private theorem suffix_reverse {b s : ℕ} (hb : b < 100) :
    rev10 (s+8) (b*10^(s+6)+(10^(s+6)-389017)) + 100 =
      389017*10^(s+2) + 10*(b%10)+b/10 := by
  let l := [3,8,9,0,1,6] ++ List.replicate s 9 ++ [b%10,b/10]
  have hl : l.length = s+8 := by simp [l]
  have hdigits : ∀ x ∈ l, x < 10 := by
    have hm := Nat.mod_lt b (by decide : 0 < 10)
    have hd : b/10 < 10 := by omega
    simp only [l, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_replicate]
    grind
  have hv := packed_value [3,8,9,0,1,6] [b%10,b/10] s
  change Nat.ofDigits 10 l + 1000000 = 610983 + 1000000*10^s*(b%10+10*(b/10)+1) at hv
  have hpow : (1000000:ℕ)*10^s = 10^(s+6) := by rw [pow_add]; ring
  have he : b%10+10*(b/10) = b := by omega
  rw [hpow, he, mul_add, mul_one] at hv
  have hB : 389017 ≤ (10:ℕ)^(s+6) := by
    rw [← hpow]
    have ht : 0 < (10:ℕ)^s := by positivity
    omega
  have hval : Nat.ofDigits 10 l = b*10^(s+6)+(10^(s+6)-389017) := by
    rw [Nat.mul_comm b]
    omega
  have hr := rev10_list l hdigits
  rw [hl, hval] at hr
  have hrew : l.reverse = [b/10,b%10] ++ List.replicate s 9 ++ [6,1,0,9,8,3] := by
    simp [l, List.reverse_append, List.append_assoc]
  rw [hr, hrew]
  have hv2 := packed_value [b/10,b%10] [6,1,0,9,8,3] s
  change Nat.ofDigits 10 ([b/10,b%10] ++ List.replicate s 9 ++ [6,1,0,9,8,3]) + 100 =
    b/10 + 10*(b%10) + 100*10^s*(389016+1) at hv2
  rw [hv2, pow_add]
  ring

private theorem cube_deficit {B Q p u e delta : ℤ} (hB : 1000000 ≤ B)
    (hBQ : B = 10000*Q) (he : 1 ≤ e ∧ e ≤ 30)
    (hp : p = 73*B-e) (hu : u = 389017*Q-delta)
    (hl : p^3 < (u+1)*(10000*B^2)) (hh : u*(10000*B^2) < (p+1)^3) :
    10000*(delta-1) < 15987*e ∧ 15987*(e-1) ≤ 10000*delta := by
  have hB0 : 0 < B := by omega
  have hB2 : 0 < B^2 := pow_pos hB0 _
  have el : p^3 - (u+1)*(10000*B^2) =
      (10000*(delta-1)-15987*e)*B^2 + e^2*(219*B-e) := by
    rw [hp, hu, hBQ]; ring
  have eu : (p+1)^3 - u*(10000*B^2) =
      (10000*delta - 15987*(e-1))*B^2 + (219*(e-1)^2*B - (e-1)^3) := by
    rw [hp, hu, hBQ]; ring
  have hc : 0 ≤ e^2*(219*B-e) := mul_nonneg (sq_nonneg _) (by omega)
  have hsq : (e-1)^2 ≤ 29^2 := by
    nlinarith only [mul_nonneg (show 0 ≤ e+28 by omega) (show 0 ≤ 30-e by omega)]
  have hsmall : 219*(e-1)^2 < B := by linarith
  have hu' : 219*(e-1)^2*B - (e-1)^3 < B^2 := by
    nlinarith only [mul_lt_mul_of_pos_right hsmall hB0, pow_nonneg (show 0 ≤ e-1 by omega) 3]
  constructor
  · by_contra! h
    have hb := mul_nonneg (show 0 ≤ 10000*(delta-1)-15987*e by omega) hB2.le
    linarith only [el, hl, hb, hc]
  · by_contra! h
    have h' : 10000*delta - 15987*(e-1) ≤ -1 := by omega
    have hb := mul_le_mul_of_nonneg_right h' hB2.le
    linarith only [eu, hh, hb, hu']

private def qcoef (a j : ℕ) : ℕ := 10*a+j+1

private def bcoef (a j : ℕ) : ℕ := (15987*qcoef a j-1)%100

private def correction (a j : ℕ) : ℤ :=
  100 - ((10*(bcoef a j % 10) + bcoef a j /10 : ℕ) : ℤ)

private def offset (a j : ℕ) : ℤ := 100 - ((10*j+a : ℕ) : ℤ)

private theorem classify : ∀ a j : Fin 10,
    (j.val = 7 ∨ j.val = 9) →
    10000*(correction a.val j.val-1) < 15987*offset a.val j.val →
    15987*(offset a.val j.val-1) ≤ 10000*correction a.val j.val →
    j.val = 9 ∧ (a.val = 7 ∨ a.val = 9) := by decide +kernel

private theorem survivor {s p a j : ℕ} (hs : 4 ≤ s) (ha : a < 10)
    (hj : j = 7 ∨ j = 9)
    (hp : p + (100-(10*j+a)) = 73*10^(s+6)) (h : admissible (s+8) p = true) :
    j = 9 ∧ (a = 7 ∨ a = 9) := by
  let B : ℕ := 10^(s+6)
  let Q : ℕ := 10^(s+2)
  let x := rev10 (s+8) p
  let u := rev10 (s+8) (x^3 % 10^(s+8))
  have hJ : j < 10 := by omega
  have hB : 1000000 ≤ B := by
    dsimp [B]
    rw [pow_add]
    have ht : 0 < (10:ℕ)^s := by positivity
    omega
  have hBQ : B = 10000*Q := by
    dsimp [B,Q]
    rw [show s+6 = (s+2)+4 by omega, pow_add]
    ring
  have hB3 : 389017 ≤ B := by omega
  have hx : x+73 = qcoef a j * B := by
    have hp' : p + (100-(10*j+a)) = 73*(100 * 10^(s+4)) := by
      rw [hp, show s+6 = (s+4)+2 by omega, pow_add]; ring
    have hh := candidate_rev (t := s+4) ha hJ hp'
    have hB' : B = 100 * 10^(s+4) := by
      dsimp [B]
      rw [show s+6 = (s+4)+2 by omega, pow_add]
      ring
    simpa only [x, qcoef, hB'] using hh

  have hsuf := cube_suffix (s := s) hB3 hx
  have hb : bcoef a j < 100 := Nat.mod_lt _ (by decide)
  -- Identify the computed headDigits of the cube with its palindromic suffix.
  have heq : (u:ℤ) = 389017*Q - correction a j := by
    have hu' : u+100 = 389017*Q + (10*(bcoef a j%10)+bcoef a j/10) := by
      dsimp [u]; rw [hsuf]
      simpa only [add_assoc, bcoef, Q] using suffix_reverse (s := s) hb
    have huZ : (u:ℤ)+100 = 389017*Q + ((10*(bcoef a j%10)+bcoef a j/10 : ℕ):ℤ) := by
      exact_mod_cast hu'
    dsimp [correction]
    omega
  have hpZ : (p:ℤ) = 73*B - offset a j := by
    have hd : 10*j+a ≤ 100 := by omega
    have hp' : p + (100-(10*j+a)) = 73*B := hp
    have hh : (p:ℤ) + (100-((10*j+a:ℕ):ℤ)) = 73*B := by exact_mod_cast hp'
    dsimp [offset]
    omega
  have he0 : 1 ≤ offset a j ∧ offset a j ≤ 30 := by dsimp [offset]; omega
  have hpow : (10:ℕ)^(2*(s+8)) = 10000*B^2 := by
    dsimp [B]
    rw [← pow_mul, show 2*(s+8) = (s+6)*2+4 by omega, pow_add]; ring
  have hc : p^3 < (u+1)*(10000*B^2) ∧ u*(10000*B^2) < (p+1)^3 := by
    unfold admissible at h
    simpa only [hpow, u, x] using (of_decide_eq_true h)
  have hL : (p:ℤ)^3 < ((u:ℤ)+1)*(10000*(B:ℤ)^2) := by exact_mod_cast hc.1
  have hU : (u:ℤ)*(10000*(B:ℤ)^2) < ((p:ℤ)+1)^3 := by exact_mod_cast hc.2
  have hv := cube_deficit (show (1000000:ℤ) ≤ B by exact_mod_cast hB)
    (show (B:ℤ) = 10000*(Q:ℤ) by exact_mod_cast hBQ) he0 hpZ heq hL hU
  exact classify ⟨a,ha⟩ ⟨j,hJ⟩ hj hv.1 hv.2

private theorem long_prefix {k d : ℕ} (hk : IsPal k) (hc : IsPal (k^3))
    (hd : (Nat.digits 10 k).length = d) (hcube : (Nat.digits 10 (k^3)).length = 3*d)
    (hstart : headDigits k d 3 ∈ prefixes 0) (n : ℕ) (hn : n+12 ≤ d) :
    headDigits k d (n+12)+3 = 73*10^(n+10) ∨ headDigits k d (n+12)+1 = 73*10^(n+10) := by
  induction n with
  | zero =>
    have hp := prefix_mem hk hc hd hcube hstart 9 (by omega)
    rw [prefix_twelve] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    change headDigits k d 12 = 729999999997 ∨ headDigits k d 12 = 729999999999 at hp
    change headDigits k d 12 + 3 = 730000000000 ∨ headDigits k d 12 + 1 = 730000000000
    omega
  | succ n ih =>
    rw [show n+1+12 = n+13 by omega]
    let p := headDigits k d (n+13)
    let a := p%10
    have ha : a < 10 := Nat.mod_lt _ (by decide)
    have hp := prefix_next (n := k) (r := n+12) (d := d) (by omega)
    have he : p = 10*headDigits k d (n+12)+a := by
      change p/10 = headDigits k d (n+12) at hp
      dsimp [a]
      omega
    have hl := ih (by omega)
    let j := if headDigits k d (n+12)+3 = 73*10^(n+10) then 7 else 9
    have hj : j = 7 ∨ j = 9 := by dsimp [j]; split <;> simp
    have hp' : p + (100-(10*j+a)) = 73*10^(n+5+6) := by
      rw [show n+5+6 = (n+10)+1 by omega, pow_succ]
      dsimp [j]
      split <;> omega
    have h := admissible_sound hk hc hd hcube (r := n+5+8) (by omega)
    rw [show n+5+8 = n+13 by omega] at h
    have ht := survivor (s := n+5) (by omega) ha hj hp' h
    rw [ht.1] at hp'
    rw [show n+5+6 = n+1+10 by omega] at hp'
    rcases ht.2 with h7 | h9
    · left; simpa [h7] using hp'
    · right; simpa [h9] using hp'

theorem no_cube {k : ℕ} (h10 : 10 ≤ k) (hk : IsPal k)
    (hprefix : headDigits k (Nat.digits 10 k).length 3 = 725 ∨
      headDigits k (Nat.digits 10 k).length 3 = 727 ∨
      headDigits k (Nat.digits 10 k).length 3 = 729) : ¬ IsPal (k^3) := by
  intro hc
  let d := (Nat.digits 10 k).length
  have hd : (Nat.digits 10 k).length = d := rfl
  change headDigits k d 3 = 725 ∨ headDigits k d 3 = 727 ∨ headDigits k d 3 = 729 at hprefix
  have hk0 : k ≠ 0 := by omega
  have hd3 : 3 ≤ d := by
    by_contra! h
    have hb := (pow_bounds hk0 hd.symm).2
    have hb' : (10 : ℕ)^d ≤ 10^2 := Nat.pow_le_pow_right (by decide) (by omega)
    have hp : headDigits k d 3 = k := by simp [headDigits, show d-3=0 by omega]
    omega
  have hcube := cube_length hd hd3 hk0 (show 700 ≤ headDigits k d 3 by omega)
  have hstart : headDigits k d 3 ∈ prefixes 0 := by simpa [prefixes] using hprefix
  by_cases hsmall : d ≤ 12
  · let j : Fin 10 := ⟨d-3, by omega⟩
    have hj : j.val+3=d := by dsimp [j]; omega
    have hm := prefix_mem hk hc hd hcube hstart j.val (by omega)
    rw [hj, show headDigits k d d = k by simp [headDigits]] at hm
    have hp := List.all_eq_true.mp (small_lengths j) k hm
    rw [hj] at hp
    have hkre := (pal_reverse hd (show d ≤ d from le_rfl) hk).2
    have hcre := (pal_reverse hcube (show 3*d ≤ 3*d from le_rfl) hc).2
    have hb := (pow_bounds hk0 hd.symm).2
    have hb3 := (pow_bounds (pow_ne_zero 3 hk0) hcube.symm).2
    have hk' : rev10 d k = k := by simpa [headDigits, Nat.mod_eq_of_lt hb] using hkre
    have hc' : rev10 (3*d) (k^3) = k^3 := by
      simpa [headDigits, Nat.mod_eq_of_lt hb3] using hcre
    rcases of_decide_eq_true hp with h | h <;> contradiction
  · have hl := long_prefix hk hc hd hcube hstart (d-13) (by omega)
    have he : d-13+12 = d-1 := by omega
    rw [he] at hl
    have hx : headDigits k d (d-1) = k/10 := by
      unfold headDigits
      rw [show d-(d-1)=1 by omega, pow_one]
    rw [hx] at hl
    have hpow : 10^(d-13+10) % 10 = 0 := by
      rw [show d-13+10 = (d-13+9)+1 by omega, pow_succ]
      simp
    have hp := prefix_next (n := k) (r := 2) (d := d) (by omega)
    have hd2 : k / 10^(d-2) = 72 := by
      change headDigits k d 3 / 10 = k / 10^(d-2) at hp
      omega
    have hsym := OMA.R_oeis_a191355_R1_H2_R1.pal_sym hk0 hk (i := 1) (by omega)
    have hlhs := OMA.R_oeis_a191355_R1_H2_R1.digit_get hk0 (i := 1) (by omega)
    have hidx : (Nat.digits 10 k).length - 1 - 1 = d - 2 := by omega
    have hrhs := OMA.R_oeis_a191355_R1_H2_R1.digit_get hk0 (i := d-2) (by omega)
    have hid := OMA.R_oeis_a191355_R1_H2_R1.getElem_eq_of_idx (Nat.digits 10 k)
      hidx (by omega) (by omega)
    have hlast : k/10%10 = 2 := by
      simpa [hlhs, hrhs, hd2] using hsym.trans hid
    omega

end A191355Prefix

theorem OMA.solution : OMA.R_oeis_a191355_R1_H2_R1.H2 := by
  intro k hk _ hpal hp
  exact A191355Prefix.no_cube hk hpal hp
