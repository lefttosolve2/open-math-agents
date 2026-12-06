import OMAReductions.R_mse_4815847_R1_H2_R3
import Mathlib

/-! A modular obstruction to a straight bisection of the Pascal triangle.
The restricted two-wing obstruction was observed by thejaytang (Left to Solve,
board note 777226). The unrestricted right-wing term below retains every
partial row of the smaller triangle. -/
namespace PascalPrimeWindow
noncomputable section
open Finset Polynomial

variable {F : Type*} [CommRing F]

/-- The total mass at scores strictly below `c`. -/
def below (c : ℕ) (P : F[X]) : F := ∑ i ∈ range c, P.coeff i

private theorem below_add (c : ℕ) (P Q : F[X]) : below c (P+Q) = below c P + below c Q := by
  simp [below, Finset.sum_add_distrib]

private theorem below_shift (c m : ℕ) (P : F[X]) : below c (P * X^m) = below (c-m) P := by
  induction c with
  | zero => simp [below]
  | succ c ih =>
    simp only [below, sum_range_succ, coeff_mul_X_pow'] at ih ⊢
    by_cases h : m ≤ c
    · rw [if_pos h, ih, show c+1-m = c-m+1 by omega, sum_range_succ]
    · rw [if_neg h, ih, show c-m=0 by omega, show c+1-m=0 by omega, add_zero]

private theorem below_all {c : ℕ} {P : F[X]} (h : P.natDegree < c) : below c P = P.eval 1 := by
  simpa [below] using (Polynomial.eval_eq_sum_range' h (1:F)).symm

/-- Each letter contributes either `u` or `u+v` to a word's score. -/
def step (u v : ℕ) : F[X] := X^u + X^(u+v)

/-- Rows numbered `0` up to (but excluding) `n`. -/
def rows (u v n : ℕ) : F[X] := ∑ r ∈ range n, step u v ^ r

private theorem rows_add (u v n m : ℕ) : rows (F:=F) u v (n+m) = rows u v n + rows u v m * step u v ^ n := by
  rw [rows, sum_range_add, rows, rows, Finset.sum_mul]
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [pow_add, mul_comm]

private theorem step_fact (u v : ℕ) : step (F:=F) u v = (1+X^v)* X^u := by
  rw [step, add_mul, one_mul, ← pow_add, Nat.add_comm v u]

private theorem below_step_pow_zero (u v c r : ℕ) (h : c ≤ u*r) : below c ((step (F:=F) u v)^r) = 0 := by
  rw [step_fact, mul_pow, ← pow_mul, below_shift, Nat.sub_eq_zero_of_le h]; simp [below]

private theorem below_rows_succ (u v n c : ℕ) : below c (rows (F:=F) u v (n+1)) = below c (rows u v n) + below c ((step u v)^n) := by
  simp only [rows,sum_range_succ,below_add]

private theorem below_rows_stable (u v c b n : ℕ) (hcb : c ≤ u*b) (hbn : b ≤ n) : below c (rows (F:=F) u v n) = below c (rows u v b) := by
  induction n, hbn using Nat.le_induction with
  | base => rfl
  | succ n h ih => rw [below_rows_succ, ih, below_step_pow_zero _ _ _ _ (hcb.trans (Nat.mul_le_mul_left u h)), add_zero]

private theorem below_rows_all (u v c n : ℕ) (h : ∀ r < n, (u+v)*r < c) : below c (rows (F:=F) u v n) = (2:F)^n-1 := by
  induction n with
  | zero => simp [rows, below]
  | succ n ih =>
    rw [below_rows_succ, ih (fun r hr => h r (by omega)), below_all]
    · simp [step, pow_succ]; ring
    · apply lt_of_le_of_lt _ (h n (by omega))
      have hd : (step (F:=F) u v).natDegree ≤ u+v := by
        unfold step
        apply (Polynomial.natDegree_add_le ..).trans
        exact max_le ((Polynomial.natDegree_X_pow_le u).trans (by omega)) (Polynomial.natDegree_X_pow_le _)
      exact (Polynomial.natDegree_pow_le (p:=step (F:=F) u v)).trans (by simpa [Nat.mul_comm] using Nat.mul_le_mul_right n hd)

/-- The mass of all words whose score is strictly below `c`. For positive `u`,
rows beyond `c` contribute no words. -/
def words (u v c : ℕ) : F := below c (rows u v c)

private theorem below_rows_eq_words (u v c n : ℕ) (hu : 0<u) (hc : c≤u*n) : below c (rows (F:=F) u v n) = words u v c := by
  unfold words
  rcases le_total c n with h | h
  · apply below_rows_stable _ _ _ _ _ _ h
    exact (Nat.le_mul_of_pos_left c hu)
  · exact (below_rows_stable u v c n c hc h).symm

/-- Modulo a prime, the terms beyond row `q-1`, for `q` a prime power,
split into two copies of the smaller Pascal triangle. The upper copy may
intersect the line in any number of partially cut rows. -/
theorem unrestricted_wing {p : ℕ} [Fact p.Prime] (e u v n c : ℕ) (hu : 0<u)
    (q : ℕ) (hq : q=p^e) (hqN : q≤n+1)
    (hfull : ∀ r<q, (u+v)*r<c)
    (hleft : ∀ r<n+1-q, (u+v)*r<c-u*q)
    (hright : c-(u+v)*q ≤ u*(n+1-q)) :
    below c (rows (F:=ZMod p) u v (n+1)) = (2:ZMod p)^q-1 + (2:ZMod p)^(n+1-q)-1 + words u v (c-(u+v)*q) := by
  have fr : step (F:=ZMod p) u v ^ q = X^(u*q) + X^((u+v)*q) := by
    rw [step,hq,add_pow_char_pow, ← pow_mul, ← pow_mul]
  nth_rw 1 [show n+1=q+(n+1-q) by omega]
  rw [rows_add, fr, mul_add, below_add, below_add, below_shift, below_shift, below_rows_all u v c q hfull, below_rows_all u v _ _ hleft, below_rows_eq_words u v _ _ hu hright]
  ring

private theorem below_sum {ι : Type*} (c : ℕ) (s : Finset ι) (P : ι → F[X]) : below c (∑ i ∈ s,P i) = ∑ i ∈ s,below c (P i) := by
  simp only [below, Polynomial.finsetSum_coeff]; rw [sum_comm]

private theorem below_monomial (c j : ℕ) (a : F) : below c (C a * X^j) = if j<c then a else 0 := by
  classical
  simp [below]

/-- A direct sum of the ordinary Pascal coefficients on the lower side,
including the two outer edges and the apex. -/
def fullMass (u v n c : ℕ) : ℕ := ∑ r ∈ range n, ∑ j ∈ range (r+1), if u*r+v*j<c then r.choose j else 0

private theorem below_rows_mass (u v n c : ℕ) : below c (rows (F:=F) u v n) = (fullMass u v n c : F) := by
  classical
  simp only [rows,fullMass,below_sum,Nat.cast_sum]
  apply sum_congr rfl; intro r hr
  rw [step,add_comm,add_pow,below_sum]
  apply sum_congr rfl; intro j hj
  have hjr : j≤r := by simpa using hj
  have hscore : (u+v)*j + u*(r-j) = u*r+v*j := by
    calc (u+v)*j + u*(r-j) = u*(j+(r-j))+v*j := by ring
         _ = u*r+v*j := by rw [Nat.add_sub_of_le hjr]
  have hc : (↑(r.choose j) : F[X]) = C (r.choose j : F) := by simp
  rw [← pow_mul,← pow_mul,← pow_add,hscore,mul_comm,hc,below_monomial]
  split <;> simp_all

/-- The original lower-side Pascal mass has a small-corner residue. -/
theorem fullMass_mod_prime {p : ℕ} [Fact p.Prime] (e u v n c : ℕ) (hu : 0<u)
    (q : ℕ) (hq : q=p^e) (hqN : q≤n)
    (hfull : ∀ r<q, (u+v)*r<c) (hleft : ∀ r<n+1-q, (u+v)*r<c-u*q)
    (hright : c-(u+v)*q ≤ u*(n+1-q)) :
    (fullMass u v (n+1) c : ZMod p) = (2:ZMod p)^n + (fullMass u v (c-(u+v)*q) (c-(u+v)*q) : ZMod p) := by
  have two : (2:ZMod p)^q=2 := by
    rw [hq]; simpa only [one_add_one_eq_two, one_pow] using (add_pow_char_pow (1:ZMod p) (1:ZMod p) p e)
  have pow_n : (2:ZMod p)^n=(2:ZMod p)^(n+1-q) := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hqN
    rw [pow_add,two,show q+k+1-q=k+1 by omega,pow_succ,mul_comm]
  have win := unrestricted_wing e u v n c hu q hq (by omega) hfull hleft hright
  rw [words,below_rows_mass,below_rows_mass,two,← pow_n] at win
  exact win.trans (by ring)

/-- Original interior entries only, in rows `0` through `n-1`. -/
def inside (u v n c : ℕ) : ℕ := ∑ r ∈ range n, ∑ j ∈ range (r-1), if u*r+v*(j+1)<c then r.choose (j+1) else 0

private theorem edge_row (u v r c : ℕ) (hl : u*(r+1)<c) :
    (∑ j ∈ range (r+1+1), if u*(r+1)+v*j<c then (r+1).choose j else 0) =
      (∑ j ∈ range r, if u*(r+1)+v*(j+1)<c then (r+1).choose (j+1) else 0) + 1 + (if (u+v)*(r+1)<c then 1 else 0) := by
  rw [sum_range_succ,sum_range_succ']
  simp only [mul_zero,add_zero,if_pos hl,Nat.choose_zero_right,Nat.choose_self,add_mul]

private theorem remove_edges (u v n c D : ℕ) (hlo : u*n<c)
    (hhi : ∀ r≤n, (u+v)*r<c ↔ r≤D) : fullMass u v (n+1) c = inside u v (n+1) c + n+1+min n D := by
  induction n with
  | zero => simp [fullMass,inside,show 0<c by simpa using hlo]
  | succ n ih =>
    have hlo' : u*n<c := lt_of_le_of_lt (Nat.mul_le_mul_left u (by omega)) hlo
    have old := ih hlo' (fun r hr => hhi r (by omega))
    have sf (b : ℕ) : fullMass u v (b+1) c = fullMass u v b c + (∑ j ∈ range (b+1), if u*b+v*j<c then b.choose j else 0) := by unfold fullMass; rw [sum_range_succ]
    have si (b : ℕ) : inside u v (b+1) c = inside u v b c + (∑ j ∈ range (b-1), if u*b+v*(j+1)<c then b.choose (j+1) else 0) := by unfold inside; rw [sum_range_succ]
    rw [sf (n+1),si (n+1)]
    rw [edge_row _ _ _ _ hlo]
    simp only [Nat.add_sub_cancel]
    rw [old]
    by_cases h : n+1≤D
    · rw [if_pos ((hhi _ (by omega)).mpr h)]; omega
    · rw [if_neg (fun e => h ((hhi _ (by omega)).mp e))]; omega

private theorem remove_edges_succ (u v n c D : ℕ) (hlo : u*n<c)
    (hhi : ∀ r≤n+1, (u+v)*r<c ↔ r≤D) (hD : D≤n) :
    fullMass u v (n+1) c = inside u v (n+1) c + n+D+1 := by
  rw [remove_edges u v n c D hlo (fun r hr => hhi r (by omega)), Nat.min_eq_right hD]; omega
/-- Balancing the two masses after removing the outer ones forces a single
congruence on the much smaller corner. -/
theorem balanced_corner {p : ℕ} [Fact p.Prime] (e u v n c D : ℕ) (hu : 0<u)
    (q : ℕ) (hq : q=p^e) (hqN : q≤n) (hD : D≤n)
    (hlo : u*n<c) (hhi : ∀ r≤n+1, (u+v)*r<c ↔ r≤D)
    (hfull : ∀ r<q, (u+v)*r<c) (hleft : ∀ r<n+1-q, (u+v)*r<c-u*q)
    (hright : c-(u+v)*q ≤ u*(n+1-q))
    (hb : inside u v (n+1) c + (n+1) = 2^n) :
    (fullMass u v (c-(u+v)*q) (c-(u+v)*q) : ZMod p) = D := by
  have hA := remove_edges_succ u v n c D hlo hhi hD
  have hB : fullMass u v (n+1) c=2^n+D := by omega
  have hC := fullMass_mod_prime e u v n c hu q hq hqN hfull hleft hright
  rw [hB,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat] at hC
  exact (add_left_cancel hC).symm

private theorem mass_le (u v n c : ℕ) : fullMass u v n c < 2^n := by
  induction n with
  | zero => simp [fullMass]
  | succ n ih =>
    have row : (∑ j ∈ range (n+1), if u*n+v*j<c then n.choose j else 0) ≤ 2^n := by
      rw [← Nat.sum_range_choose n]
      apply sum_le_sum; intro j hj; split <;> omega
    unfold fullMass at ih ⊢
    rw [sum_range_succ,pow_succ]; omega

private theorem mass_stable (u v c b n : ℕ) (hc : c≤u*b) (h : b≤n) : fullMass u v n c = fullMass u v b c := by
  have eq := below_rows_stable (F:=ℤ) u v c b n hc h
  rw [below_rows_mass,below_rows_mass] at eq; exact_mod_cast eq

private theorem mass_at_least (u v c b n : ℕ) (hc : ∀ r<b,(u+v)*r<c) (h : b≤n) : 2^b ≤ fullMass u v n c + 1 := by
  have eq := below_rows_all (F:=ℤ) u v c b hc
  rw [below_rows_mass] at eq
  have hn : fullMass u v b c + 1=2^b := by exact_mod_cast (show (fullMass u v b c:ℤ)+1=2^b by linarith)
  rw [← hn]; apply Nat.add_le_add_right
  unfold fullMass; exact Finset.sum_le_sum_of_subset (fun i hi => mem_range.mpr ((mem_range.mp hi).trans_le h))

/-- When `p` precedes the last entire row by `k`, the corner has at least
`2^(k+1)-1` words. If its maximum word length is below `B` and `2^B ≤ p`,
its residue cannot be `k`. This rules out a balanced cut. -/
theorem prime_gap_obstruction {p : ℕ} [Fact p.Prime] (u v n c k B : ℕ) (hu : 0<u)
    (hpn : p≤n) (hD : p+k≤n) (hlo : u*n<c)
    (hhi : ∀ r≤n+1, (u+v)*r<c ↔ r≤p+k)
    (hleft : ∀ r<n+1-p, (u+v)*r<c-u*p)
    (hright : c-(u+v)*p ≤ u*(n+1-p))
    (hB : c-(u+v)*p≤u*B) (hprime : 2^B≤p) :
    inside u v (n+1) c + (n+1) ≠ 2^n := by
  intro hb
  have hfull (r : ℕ) (hr : r<p) : (u+v)*r<c := (hhi r (by omega)).mpr (by omega)
  have h := balanced_corner (p:=p) 1 u v n c (p+k) hu p (by simp) hpn hD hlo hhi hfull hleft hright hb
  rw [Nat.cast_add,ZMod.natCast_self,zero_add] at h
  let corner := c-(u+v)*p
  have hk : (u+v)*k < corner := by
    have hh := (hhi (p+k) (by omega)).mpr (by omega)
    rw [Nat.mul_add] at hh; dsimp [corner]; omega
  have hkc : k+1≤corner := by
    have hmul : k ≤ (u+v)*k := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have lower := mass_at_least u v corner (k+1) corner (fun r hr =>
    lt_of_le_of_lt (Nat.mul_le_mul_left (u+v) (by omega)) hk) hkc
  have lt_mass : k < fullMass u v corner corner := by
    have : k+1 < 2^(k+1) := Nat.lt_two_pow_self; omega
  have upper : fullMass u v corner corner < p := by
    by_cases hbc : B ≤ corner
    · rw [mass_stable u v corner B corner hB hbc]; exact (mass_le ..).trans_le hprime
    · exact (mass_le ..).trans_le ((Nat.pow_le_pow_right (by omega) (by omega : corner≤B)).trans hprime)
  have congr := (ZMod.natCast_eq_natCast_iff _ _ p).mp h
  have eq : fullMass u v corner corner = k := congr.eq_of_lt_of_lt upper (lt_trans lt_mass upper)
  omega

/-- Uniform prime-gap obstruction. The split at row `n` is between columns
`t` and `t+1`. The last completely included row is `p+k`. There is no planar
bisection whenever `p` lies above both bottom wings and `2^(2k+2) ≤ p`.
All four line parameters may vary with `n`. -/
theorem logarithmic_window {p : ℕ} [Fact p.Prime] (u v n d t k : ℕ)
    (hv : 0<v) (huv : v≤u) (hD : p+k≤n)
    (ht₀ : u*n + v*t ≤ d) (ht₁ : d < u*n+v*(t+1))
    (hD₀ : (u+v)*(p+k)≤d) (hD₁ : d<(u+v)*(p+k+1))
    (htp : t<p) (hnp : n-t<p) (hsmall : 2^(2*(k+1))≤p) :
    inside u v (n+1) (d+1) + (n+1) ≠ 2^n := by
  have hpn : p≤n := by omega
  apply prime_gap_obstruction (p:=p) u v n (d+1) k (2*(k+1)) (by omega) hpn hD (by omega) _ _ _ _ hsmall
  · intro r hr; constructor
    · contrapose!; intro h
      have : (u+v)*(p+k+1) ≤ (u+v)*r := Nat.mul_le_mul_left _ (by omega)
      omega
    · intro h; have := Nat.mul_le_mul_left (u+v) h; omega
  · intro r hr
    have hrn : r+p≤n := by omega
    have hrt : r≤t := by omega
    have h1 := Nat.mul_le_mul_left u hrn
    have h2 := Nat.mul_le_mul_left v hrt
    rw [Nat.mul_add] at h1; rw [Nat.add_mul]; omega
  · have h1 := Nat.mul_le_mul_left v (show t+1≤p by omega)
    have h2 : u*(n+1-p)+u*p = u*(n+1) := by rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
    rw [Nat.add_mul,Nat.mul_succ] at *; omega
  · have hu := Nat.mul_le_mul_right (k+1) huv
    have he : (u+v)*(p+k+1) = (u+v)*p + (u+v)*(k+1) := by ring
    rw [he] at hD₁
    have hm : (u+v)*(k+1) ≤ u*(2*(k+1)) := by rw [Nat.add_mul,show u*(2*(k+1))=u*(k+1)+u*(k+1) by ring]; omega
    omega

open OMA.S_mse_4815847

private theorem sum_entries (n : ℕ) (f : ℕ → ℕ → ℕ) :
    (∑ x ∈ entries n, f x.1 x.2) = ∑ r ∈ range (n+1), ∑ j ∈ range (r-1), f r (j+1) := by
  classical
  unfold entries
  rw [sum_filter,sum_product]
  apply sum_congr rfl
  intro r hr
  have hset : (range (n+1)).filter (fun j => 1≤j ∧ j+1≤r) = Ico 1 r := by
    ext j; simp only [mem_filter,mem_range,mem_Ico] at *; omega
  change (∑ j ∈ range (n+1), if 1≤j ∧ j+1≤r then f r j else 0) = _
  rw [← sum_filter,hset,sum_Ico_eq_sum_range]
  simp only [Nat.add_comm 1]

private theorem total_entries (n : ℕ) : (∑ x ∈ entries n, x.1.choose x.2) + 2*(n+1)=2^(n+1) := by
  have he := remove_edges 0 0 n 1 n (by simp) (by simp)
  have hh := below_rows_all (F:=ℤ) 0 0 1 (n+1) (by simp)
  rw [below_rows_mass] at hh
  have hp : fullMass 0 0 (n+1) 1 + 1=2^(n+1) := by exact_mod_cast (show (fullMass 0 0 (n+1) 1:ℤ)+1=2^(n+1) by linarith)
  rw [sum_entries]
  simp only [inside,zero_mul,add_zero,Nat.zero_lt_one,if_true,min_self] at he
  omega

private theorem balance_to_inside (u v n d : ℕ)
    (bal : (∑ x ∈ (entries n).filter (fun x => d<u*x.1+v*x.2), x.1.choose x.2) =
      ∑ x ∈ (entries n).filter (fun x => u*x.1+v*x.2≤d), x.1.choose x.2) :
    inside u v (n+1) (d+1) + (n+1) = 2^n := by
  classical
  have parts := Finset.sum_filter_add_sum_filter_not (entries n) (fun x => u*x.1+v*x.2≤d) (fun x => x.1.choose x.2)
  simp only [Nat.not_le] at parts
  rw [bal] at parts
  have eq : (∑ x ∈ (entries n).filter (fun x => u*x.1+v*x.2≤d), x.1.choose x.2) = inside u v (n+1) (d+1) := by
    rw [sum_filter,sum_entries n (fun r j => if u*r+v*j≤d then r.choose j else 0)]; simp only [inside,Nat.lt_succ_iff]
  rw [eq] at parts
  have total := total_entries n
  rw [pow_succ] at total; omega

/-- The logarithmic prime window, stated on the two finite sets of Pascal
entries in the official problem. -/
theorem no_equal_entries_in_logarithmic_window {p : ℕ} [Fact p.Prime] (u v n d t k : ℕ)
    (hv : 0<v) (huv : v≤u) (hD : p+k≤n)
    (ht₀ : u*n+v*t≤d) (ht₁ : d<u*n+v*(t+1))
    (hD₀ : (u+v)*(p+k)≤d) (hD₁ : d<(u+v)*(p+k+1))
    (htp : t<p) (hnp : n-t<p) (hsmall : 2^(2*(k+1))≤p) :
    (∑ x ∈ (entries n).filter (fun x => u*x.1+v*x.2≤d), x.1.choose x.2) ≠
    (∑ x ∈ (entries n).filter (fun x => d<u*x.1+v*x.2), x.1.choose x.2) := by
  intro balance
  exact logarithmic_window u v n d t k hv huv hD ht₀ ht₁ hD₀ hD₁ htp hnp hsmall
    (balance_to_inside u v n d balance.symm)

/-- For the line `31r+4j ≤ 211201`, the corner includes only the first
coefficient of its sixth row. Thus the earlier full-row special case does not
apply at the prime 6029. The corner has 64 words and the required residue is 5. -/
theorem example_6401 :
    (∑ x ∈ (entries 6401).filter (fun x => 31*x.1+4*x.2≤211201), x.1.choose x.2) ≠
    (∑ x ∈ (entries 6401).filter (fun x => 211201<31*x.1+4*x.2), x.1.choose x.2) := by
  let : Fact (Nat.Prime 6029) := ⟨by norm_num⟩
  apply no_equal_entries_in_logarithmic_window (p:=6029) 31 4 6401 211201 3192 5 <;> decide +kernel

end
end PascalPrimeWindow

open PascalPrimeWindow OMA.S_mse_4815847 Finset

theorem OMA.solution : OMA.R_mse_4815847_R1_H2_R3.H1 := by
  intro n _ a b z _ _ _ cert bal
  rcases cert with ⟨u,v,d,t,D,p,e,rfl,rfl,rfl,hu,hv,hp,_,hDn,ht₀,ht₁,hD₀,hD₁,htq,hnq,hqD,hqn,bad⟩
  let : Fact p.Prime := ⟨hp⟩
  let q := p^e
  change _ < q at htq hnq
  change q ≤ _ at hqD hqn
  have hdiag (r : ℕ) (_ : r≤n+1) : (u+v)*r<d+1 ↔ r≤D := by
    constructor
    · contrapose!; intro h
      have := Nat.mul_le_mul_left (u+v) (show D+1≤r by omega); omega
    · intro h; have := Nat.mul_le_mul_left (u+v) h; omega
  have hfull (r : ℕ) (hr : r<q) : (u+v)*r<d+1 := (hdiag _ (by omega)).mpr (by omega)
  have hleft (r : ℕ) (hr : r<n+1-q) : (u+v)*r<d+1-u*q := by
    have h1 := Nat.mul_le_mul_left u (show r+q≤n by omega)
    have h2 := Nat.mul_le_mul_left v (show r≤t by omega)
    rw [Nat.mul_add] at h1; rw [Nat.add_mul]; omega
  have hright : d+1-(u+v)*q ≤ u*(n+1-q) := by
    have h1 := Nat.mul_le_mul_left v (show t+1≤q by omega)
    have h2 : u*(n+1-q)+u*q=u*(n+1) := by rw [← Nat.mul_add,Nat.sub_add_cancel (by omega)]
    rw [Nat.add_mul,Nat.mul_succ] at *; omega
  have hb := balance_to_inside u v n d (by
    simpa only [←Nat.cast_mul,←Nat.cast_add,Nat.cast_lt,Nat.cast_le] using bal)
  have h := balanced_corner (p:=p) e u v n (d+1) D hu q rfl hqn hDn (by omega) hdiag hfull hleft hright hb
  exact bad ((ZMod.natCast_eq_natCast_iff _ _ p).mp h)
