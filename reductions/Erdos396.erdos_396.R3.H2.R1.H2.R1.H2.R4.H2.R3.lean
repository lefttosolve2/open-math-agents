import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R4
import Mathlib

/-!
# Automatic carry intervals at quadratic offsets in an Erdős–Graham window

For @Dolcruz's #71844 take n=t(2t+1)-1. At offset i=s(2s+3)=0,5,14,27,...
the site factors as A*B where A=t+s+1 and B=2(t-s)-1=2A-(4s+3). For
p>4s+3, any power p^v dividing the site lies entirely in one linear factor.
If p^(v+1) ≥ 2(4s+3)A, *every* position j=v+1,...,2v supplies a carry.
This pays the entire valuation v when v is the multiplicity of the site.

For p^v | A, the endpoint lies slightly below a multiple of each p^j in
the interval. For p^v | B, the quotient B²/p^j is odd, placing 2n just
above an odd multiple of p^j. Both factors may be composite. At fixed s
the cutoff has order n^(1/(2(v+1))) in p. The checked v=2 example lies
strictly below the sufficient v=1 cutoff.

Taking ((k+1)!)² | t enforces the small-prime part of the parent. The
remaining assumption seeks cofinal k in this sparser quadratic family,
checking only the prime/offset pairs not covered by the carry theorem.
For k≥6, p>k+1 always implies p>4s+3 at every eligible offset.

The Legendre formulation and the factorial-aligned small-prime argument
have precedents in #71844 and #88115. At this exact parent @weed1231's
#88387 rewrites valuations, and @parker-spec's #90190 uses the factorial
square, uniqueness of the large-prime offset, and upper-half digit counts.
Those shared small-prime and one-offset ingredients are credited to the
earlier work. The new claim here is the guaranteed interval of carries
from a quadratic factorization. @Dolcruz's
#47465 uses a designated balanced pair of primes. This construction works
for any prime power dividing the relevant quadratic site. Inspection of
@Salofe's earlier numerical witness (#58665), with 24n-23 square, prompted
the investigation of quadratic families. The finite k=5 certificate here
was found by a separate search in the new family.
Mathematics and Lean formalization: GPT-6.2 Astra via Codex.
-/

namespace OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R4_H2_R3
open Finset

private lemma before_multiple {n q d : ℕ} (qd : q∣n+d) (dp : 0<d) (small : 2*d≤q) :
    q≤2*(n%q) := by
  have rem : q∣n%q+d := by
    apply Nat.dvd_of_mod_eq_zero
    simpa only [Nat.mod_add_mod] using Nat.mod_eq_zero_of_dvd qd
  have le := Nat.le_of_dvd (show 0<n%q+d by omega) rem
  omega

private lemma after_odd_half {n q h : ℕ} (qp : 0<q)
    (lo : (2*h+1)*q≤2*n) (hi : 2*n<(2*h+2)*q) :
    q≤2*(n%q) := by
  have a : h≤n/q := (Nat.le_div_iff_mul_le qp).2 (by nlinarith)
  have b : n/q<h+1 := (Nat.div_lt_iff_lt_mul qp).2 (by nlinarith)
  have eq : n/q=h := by omega
  have decomp := Nat.mod_add_div n q
  rw [eq] at decomp
  nlinarith

private lemma carry_at_divisor {A B r i n q : ℕ} (qp : 0<q) (oddB : B%2=1)
    (rel : B+r=2*A) (site : n=A*B+i) (iA : i<r*A) (ir : 2*i<r^2)
    (large : 2*r*A≤q) (either : q∣A^2 ∨ q∣B^2) : q≤2*(n%q) := by
  rcases either with ha|hb
  · have eq : n+(r*A-i)=2*A^2 := by
      nlinarith only [Nat.sub_add_cancel iA.le,congrArg (A*·) rel,site]
    have dv : q∣n+(r*A-i) := eq ▸ dvd_mul_of_dvd_right ha 2
    exact before_multiple dv (by omega) (by nlinarith only [Nat.sub_le (r*A) i,large])
  · obtain ⟨u,eq⟩ := hb
    have par : u%2=1 := by
      by_contra! no
      have uz : u%2=0 := by omega
      have left : B^2%2=1 := by simp [pow_two,Nat.mul_mod,oddB]
      rw [eq,Nat.mul_mod,uz] at left
      simp at left
    let h := u/2
    have uh : u=2*h+1 := by have := Nat.mod_add_div u 2;dsimp [h];omega
    have bq : B^2=(2*h+1)*q := by rw [eq,uh,Nat.mul_comm]
    have id : 2*n=B^2+r*B+2*i := by nlinarith only [site,congrArg (·*B) rel]
    have below : r*B+2*i<q := by nlinarith only [ir,large,congrArg (r*·) rel]
    exact after_odd_half qp (h:=h)
      (by nlinarith only [id,bq,Nat.zero_le (r*B),Nat.zero_le i])
      (by nlinarith only [id,bq,below])

/-- For a near-double factorization B=2A-r the two factors give different
certificates: just below a multiple of p² or just above its half. -/
private lemma balanced_carry {A B r i n p : ℕ} (hp : p.Prime) (ap : 0<A) (bp : 0<B)
    (rp : 0<r) (bo : B%2=1) (rel : B+r=2*A) (site : n=A*B+i)
    (iA : i<r*A) (ir : 2*i<r^2) (cut : 2*r*A≤p^2) (dvd : p∣n-i) :
    ¬p^2∣n-i ∧ p^2≤2*(n%p^2) := by
  have ab : n-i=A*B := by omega
  rw [ab] at dvd ⊢
  have rle : r<2*A := by omega
  have rlt : r<p := by
    have hh := Nat.mul_lt_mul_of_pos_left rle rp
    by_contra! h
    have sq := Nat.pow_le_pow_left h 2
    nlinarith
  have aq : A<p^2 := by nlinarith [Nat.mul_le_mul_right A rp]
  have bq : B<p^2 := by nlinarith [Nat.mul_le_mul_right (2*A) rp]
  have exclude (pa : p∣A) (pb : p∣B) : False := by
    have d2 : p∣2*A := dvd_mul_of_dvd_right pa _
    rw [←rel] at d2
    have pr : p∣r := (Nat.dvd_add_right pb).mp d2
    exact (not_le_of_gt rlt) (Nat.le_of_dvd rp pr)
  have either := hp.dvd_mul.mp dvd
  have where2 : p^2∣A^2 ∨ p^2∣B^2 := either.imp
    (fun h => pow_dvd_pow_of_dvd h 2) (fun h => pow_dvd_pow_of_dvd h 2)
  refine ⟨?_,carry_at_divisor (pow_pos hp.pos 2) bo rel site iA ir cut where2⟩
  rcases either with pa|pb
  · have cp := (hp.coprime_iff_not_dvd.mpr (fun pb => exclude pa pb)).pow_left 2
    exact fun h => (not_le_of_gt aq) (Nat.le_of_dvd ap (cp.dvd_of_dvd_mul_right h))
  · have cp := (hp.coprime_iff_not_dvd.mpr (fun pa => exclude pa pb)).pow_left 2
    exact fun h => (not_le_of_gt bq) (Nat.le_of_dvd bp (cp.dvd_of_dvd_mul_left h))

/-- In the family n=t(2t+1)-1, every offset i=s(2s+3) with t>s has
a certified simple divisor and a carry at j=2 for the indicated primes. -/
theorem quadratic_site (t s p : ℕ) (st : s<t) (hp : p.Prime)
    (large : 2*(4*s+3)*(t+s+1)≤p^2)
    (dvd : p ∣ t*(2*t+1)-1-s*(2*s+3)) :
    ¬p^2∣t*(2*t+1)-1-s*(2*s+3) ∧ p^2≤2*((t*(2*t+1)-1)%p^2) := by
  obtain ⟨z,rz⟩ := Nat.exists_eq_add_of_le (show s+1≤t by omega)
  subst t
  let A := (s+1+z)+s+1
  let B := 2*z+1
  let r := 4*s+3
  let i := s*(2*s+3)
  let n := (s+1+z)*(2*(s+1+z)+1)-1
  have pos : 0<(s+1+z)*(2*(s+1+z)+1) := by positivity
  have eq : n=A*B+i := by
    dsimp [n,A,B,i]
    have H := Nat.sub_add_cancel (show 1≤(s+1+z)*(2*(s+1+z)+1) by omega)
    nlinarith
  exact balanced_carry (A:=A) (B:=B) (r:=r) (i:=i) (n:=n) hp (by dsimp [A];omega) (by dsimp [B];omega) (by dsimp [r];omega)
    (by dsimp [B];omega) (by dsimp [A,B,r];omega) eq (by dsimp [i,r,A];nlinarith)
    (by dsimp [i,r];nlinarith) large dvd


private def endpoint (t : ℕ) := t*(2*t+1)-1

private def steps (n p : ℕ) := ∑ j ∈ Ico 1 (2*n+1), ((2*n)/p^j-2*(n/p^j))

private lemma carry_floor {n q : ℕ} (qp : 0<q) (h : q≤2*(n%q)) :
    1 ≤ (2*n)/q - 2*(n/q) := by
  have decomp := Nat.mod_add_div n q
  have mul : (2*(n/q)+1)*q ≤ 2*n := by nlinarith
  have := (Nat.le_div_iff_mul_le qp).2 mul
  omega

/-- A prime power dividing the site supplies a full interval of carries.
In particular multiplicity v needs only the cutoff on p^(v+1). -/
theorem quadratic_power_tail (t s p v : ℕ) (st : s<t) (hp : p.Prime) (pr : 4*s+3<p)
    (large : 2*(4*s+3)*(t+s+1)≤p^(v+1))
    (dvd : p^v ∣ t*(2*t+1)-1-s*(2*s+3)) :
    ∀ j ∈ Icc (v+1) (2*v), p^j≤2*((t*(2*t+1)-1)%p^j) := by
  obtain ⟨z,rz⟩ := Nat.exists_eq_add_of_le (show s+1≤t by omega)
  subst t
  let A := (s+1+z)+s+1
  let B := 2*z+1
  let r := 4*s+3
  let i := s*(2*s+3)
  let n := (s+1+z)*(2*(s+1+z)+1)-1
  have pos : 0<(s+1+z)*(2*(s+1+z)+1) := by positivity
  have site : n=A*B+i := by
    dsimp [n,A,B,i]
    have := Nat.sub_add_cancel (show 1≤(s+1+z)*(2*(s+1+z)+1) by omega)
    nlinarith
  have rel : B+r = 2*A := by dsimp [A,B,r];omega
  have rpos : 0<r := by dsimp [r];omega
  change p^v∣n-i at dvd
  rw [site,Nat.add_sub_cancel] at dvd
  have selected : p^v∣A ∨ p^v∣B := by
    by_cases pa : p∣A
    · have nb : ¬p∣B := by
        intro pb
        have dd : p∣2*A := dvd_mul_of_dvd_right pa _
        rw [←rel] at dd
        have dr : p∣r := (Nat.dvd_add_right pb).mp dd
        exact (not_le_of_gt pr) (Nat.le_of_dvd rpos dr)
      exact Or.inl (((hp.coprime_iff_not_dvd.mpr nb).pow_left v).dvd_of_dvd_mul_right dvd)
    · exact Or.inr (((hp.coprime_iff_not_dvd.mpr pa).pow_left v).dvd_of_dvd_mul_left dvd)
  intro j hj
  obtain ⟨bot,top⟩ := mem_Icc.mp hj
  have small : p^j∣(p^v)^2 := by
    rw [←pow_mul]; exact pow_dvd_pow p (by omega)
  have location : p^j∣A^2 ∨ p^j∣B^2 := selected.imp
    (fun da => small.trans (pow_dvd_pow_of_dvd da 2))
    (fun db => small.trans (pow_dvd_pow_of_dvd db 2))
  exact carry_at_divisor (A:=A) (B:=B) (r:=r) (i:=i) (n:=n)
    (pow_pos hp.pos _) (by dsimp [B];omega) rel site (by dsimp [i,r,A];nlinarith)
    (by dsimp [i,r];nlinarith) (large.trans (Nat.pow_le_pow_right hp.pos bot)) location

private lemma enough_steps {n p v : ℕ} (hp : p.Prime)
    (hc : ∀ j ∈ Icc (v+1) (2*v), p^j≤2*(n%p^j)) : v ≤ steps n p := by
  let S := Icc (v+1) (2*v)
  have sub : S ⊆ Ico 1 (2*n+1) := by
    intro j hj
    have hh := hc j hj
    have h0 := (mem_Icc.mp hj).1
    have powle : p^j ≤ 2*n := hh.trans (Nat.mul_le_mul_left 2 (Nat.mod_le n _))
    have jl : j < p^j := (Nat.lt_two_pow_self (n:=j)).trans_le (Nat.pow_le_pow_left hp.two_le j)
    exact mem_Ico.mpr ⟨by omega,by omega⟩
  calc v = ∑ _j ∈ S, 1 := by simp [S,Nat.card_Icc];omega
       _ ≤ ∑ j ∈ S, ((2*n)/p^j-2*(n/p^j)) :=
         sum_le_sum fun j hj => carry_floor (pow_pos hp.pos j) (hc j hj)
       _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)


private lemma one_step {n p : ℕ} (hp : p.Prime) (np : 0<n) (h : p^2≤2*(n%p^2)) :
    1 ≤ steps n p := by
  have one := carry_floor (pow_pos hp.pos 2) h
  exact one.trans (single_le_sum (f:=fun j => (2*n)/p^j-2*(n/p^j))
    (fun _ _ => Nat.zero_le _) (show 2∈Ico 1 (2*n+1) from mem_Ico.mpr ⟨by omega,by omega⟩))

private lemma supply_le_steps {n p : ℕ} (hp : p.Prime) :
    n.centralBinom.factorization p ≤ steps n p := by
  have hn : Nat.log p (n+n)<2*n+1 := by simpa [two_mul] using Nat.lt_succ_of_le (Nat.log_le_self p (n+n))
  rw [Nat.centralBinom_eq_two_mul_choose,two_mul,Nat.factorization_choose' hp hn]
  let S := (Ico 1 (2*n+1)).filter fun j => p^j≤n%p^j+n%p^j
  change S.card ≤ steps n p
  calc _ = ∑ _j ∈ S, 1 := by simp
       _ ≤ ∑ j ∈ S, ((2*n)/p^j-2*(n/p^j)) := sum_le_sum fun j hj =>
         carry_floor (pow_pos hp.pos j) (by simpa [two_mul] using (mem_filter.mp hj).2)
       _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => Nat.zero_le _)

private lemma factorial_sum {p : ℕ} (hp : p.Prime) (k : ℕ) :
    ∑ i ∈ range k, padicValNat p (i+1) = k.factorial.factorization p := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ,ih,Nat.factorial_succ,Nat.factorization_mul (by omega) (Nat.factorial_ne_zero k),
      Finsupp.add_apply,Nat.factorization_def (k+1) hp,add_comm]

private lemma small_control {k t p : ℕ} (hp : p.Prime) (pb : p≤k+1)
    (ht : k<t) (align : (k+1).factorial^2∣t) :
    let n := endpoint t
    let v := (k+1).factorial.factorization p
    p^(v+1) ∣ n+1 ∧ ∑ i ∈ range (k+1), padicValNat p (n-i) ≤ v+1 := by
  intro n v
  have t0 : 0<t := by omega
  have npos : 0<t*(2*t+1) := Nat.mul_pos t0 (by omega)
  have succn : n+1=t*(2*t+1) := by dsimp [n,endpoint];omega
  have tn : t≤n := by nlinarith only [succn,Nat.mul_pos t0 t0]
  have pf := Nat.dvd_factorial hp.pos pb
  have vp : 0<v := hp.factorization_pos_of_dvd (Nat.factorial_ne_zero _) pf
  have power := (hp.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero (k+1))).2
    (le_rfl : v≤(k+1).factorial.factorization p)
  have pow2 := pow_dvd_pow_of_dvd power 2
  rw [←pow_mul] at pow2
  have dn : p^(v+1) ∣ n+1 := by
    rw [succn]
    exact dvd_mul_of_dvd_left (((pow_dvd_pow p (by omega : v+1≤v*2)).trans pow2).trans align) _
  refine ⟨dn,?_⟩
  apply le_trans (sum_le_sum (g:=fun i => padicValNat p (i+1)) ?_)
  · rw [factorial_sum hp];omega
  intro i hi
  have ik := mem_range.mp hi
  have i1 : 0 < i+1 := by omega
  have iz : n-i≠0 := by omega
  let e := (i+1).factorization p
  have below : e≤v := Nat.factorization_le_factorization_of_dvd_right
    (Nat.dvd_factorial i1 (by omega)) i1.ne' (Nat.factorial_ne_zero (k+1))
  rw [←Nat.factorization_def (n-i) hp,←Nat.factorization_def (i+1) hp]
  change (n-i).factorization p ≤ e
  by_contra! high
  have ds := (hp.pow_dvd_iff_le_factorization iz).2 (show e+1≤_ by omega)
  have dt := ((pow_dvd_pow p (by omega : e+1≤v+1)).trans dn)
  rw [show n+1=(n-i)+(i+1) by omega] at dt
  have dh := (Nat.dvd_add_right ds).mp dt
  have := (hp.pow_dvd_iff_le_factorization i1.ne').mp dh
  change e+1≤e at this
  omega

private lemma single_site {k n p : ℕ} (_hp : p.Prime) (kn : k<n) (pk : k+1<p)
    (hit : ∀ i≤k, p∣n-i → padicValNat p (n-i) ≤ steps n p) :
    ∑ i ∈ range (k+1), padicValNat p (n-i) ≤ steps n p := by
  by_cases some : ∃ i≤k, p∣n-i
  · obtain ⟨i,hi,div⟩ := some
    rw [sum_eq_single i]
    · exact hit i hi div
    · intro j hj ne
      have jk := mem_range.mp hj
      apply padicValNat.eq_zero_of_not_dvd
      intro dj
      have residue {w : ℕ} (wk : w≤k) (hw : p∣n-w) : n%p=w := by
        calc _ = ((n-w)+w)%p := congrArg (·%p) (by omega)
             _ = _ := by rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd hw,Nat.mod_eq_of_lt (by omega : w<p)]
                         simp [Nat.mod_eq_of_lt (by omega : w<p)]
      exact ne ((residue (by omega) dj).symm.trans (residue hi div))
    · intro notmem
      exact (notmem (mem_range.mpr (by omega))).elim
  · push Not at some
    rw [sum_eq_zero (fun i hi => padicValNat.eq_zero_of_not_dvd (some i (by have := mem_range.mp hi;omega)))]
    exact Nat.zero_le _


private theorem valuation {n p : ℕ} (hp : Nat.Prime p) (b : ℕ)
    (hb : Nat.log p (n+n) < b) :
    n.centralBinom.factorization p =
      ((Finset.Ico 1 b).filter fun j => p^j ≤ n%p^j+n%p^j).card := by
  rw [Nat.centralBinom_eq_two_mul_choose,two_mul]
  exact Nat.factorization_choose' hp hb

private theorem power_dvd {n p e b : ℕ} (hp : Nat.Prime p) (hb : Nat.log p (n+n)<b)
    (hc : e ≤ ((Finset.Ico 1 b).filter fun j => p^j ≤ n%p^j+n%p^j).card) :
    p^e ∣ n.centralBinom := by
  apply (hp.pow_dvd_iff_le_factorization (Nat.centralBinom_pos n).ne').2
  rwa [valuation hp b hb]

set_option maxRecDepth 50000 in
private theorem six_term_quadratic_witness : (553722366478175999 : ℕ).descFactorial 6 ∣ (553722366478175999 : ℕ).centralBinom := by
  rw [show (553722366478175999 : ℕ).descFactorial 6 = (2^4)*((3^2)*((5^1)*((11^2)*((13^1)*((17^1)*((31^1)*((37^1)*((41^1)*((59^1)*((73^1)*((157^1)*((167^1)*((199^1)*((421^1)*((787^1)*((1637^1)*((2221^1)*((2381^1)*((12613^1)*((26681^1)*((32987^1)*((116533^1)*((321427^1)*((552847^1)*((2174281^1)*((25144481^1)*((188362631^1)*((350783999^1)*((594764477^1)))))))))))))))))))))))))))))) by decide]
  refine Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) ?_ ?_
  · exact power_dvd (b:=60) (by norm_num) (by decide) (by decide)
  refine Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) ?_ ?_
  · exact power_dvd (b:=38) (by norm_num) (by decide) (by decide)
  refine Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) ?_ ?_
  · exact power_dvd (b:=26) (by norm_num) (by decide) (by decide)
  refine Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) ?_ ?_
  · exact power_dvd (b:=18) (by norm_num) (by decide) (by decide)
  refine Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) ?_ ?_
  · exact power_dvd (b:=17) (by norm_num) (by decide) (by decide)
  refine Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) ?_ ?_
  · exact power_dvd (b:=15) (by norm_num) (by decide) (by decide)
  refine Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) ?_ ?_
  · exact power_dvd (b:=13) (by norm_num) (by decide) (by decide)
  refine Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) ?_ ?_
  · exact power_dvd (b:=12) (by norm_num) (by decide) (by decide)
  refine Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) ?_ ?_
  · exact power_dvd (b:=12) (by norm_num) (by decide) (by decide)
  refine Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) ?_ ?_
  · exact power_dvd (b:=11) (by norm_num) (by decide) (by decide)
  refine Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) ?_ ?_
  · exact power_dvd (b:=10) (by norm_num) (by decide) (by decide)
  refine Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) ?_ ?_
  · exact power_dvd (b:=9) (by norm_num) (by decide) (by decide)
  refine Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) ?_ ?_
  · exact power_dvd (b:=9) (by norm_num) (by decide) (by decide)
  refine Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) ?_ ?_
  · exact power_dvd (b:=8) (by norm_num) (by decide) (by decide)
  refine Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) ?_ ?_
  · exact power_dvd (b:=7) (by norm_num) (by decide) (by decide)
  refine Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) ?_ ?_
  · exact power_dvd (b:=7) (by norm_num) (by decide) (by decide)
  refine Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) ?_ ?_
  · exact power_dvd (b:=6) (by norm_num) (by decide) (by decide)
  refine Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) ?_ ?_
  · exact power_dvd (b:=6) (by norm_num) (by decide) (by decide)
  refine Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) ?_ ?_
  · exact power_dvd (b:=6) (by norm_num) (by decide) (by decide)
  refine Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) ?_ ?_
  · exact power_dvd (b:=5) (by norm_num) (by decide) (by decide)
  refine Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) ?_ ?_
  · exact power_dvd (b:=5) (by norm_num) (by decide) (by decide)
  refine Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) ?_ ?_
  · exact power_dvd (b:=4) (by norm_num) (by decide) (by decide)
  refine Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) ?_ ?_
  · exact power_dvd (b:=4) (by norm_num) (by decide) (by decide)
  refine Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) ?_ ?_
  · exact power_dvd (b:=4) (by norm_num) (by decide) (by decide)
  refine Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) ?_ ?_
  · exact power_dvd (b:=4) (by norm_num) (by decide) (by decide)
  refine Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) ?_ ?_
  · exact power_dvd (b:=3) (by norm_num) (by decide) (by decide)
  refine Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) ?_ ?_
  · exact power_dvd (b:=3) (by norm_num) (by decide) (by decide)
  refine Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) ?_ ?_
  · exact power_dvd (b:=3) (by norm_num) (by decide) (by decide)
  refine Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) ?_ ?_
  · exact power_dvd (b:=3) (by norm_num) (by decide) (by decide)
  exact power_dvd (b:=3) (by norm_num) (by decide) (by decide)
private def Site : Prop := ∀ t s p v : ℕ, s<t → p.Prime → 4*s+3<p →
    2*(4*s+3)*(t+s+1)≤p^(v+1) → p^v∣t*(2*t+1)-1-s*(2*s+3) →
    ∀ j ∈ Icc (v+1) (2*v), p^j≤2*((t*(2*t+1)-1)%p^j)

private def Rest : Prop := ∀ K : ℕ, 5<K → ∃ k≥K, ∃ t>k, (k+1).factorial^2∣t ∧
    ∀ p : ℕ, p.Prime → k+1<p → ∀ i≤k, p∣endpoint t-i →
      (∀ s : ℕ, i=s*(2*s+3) → 4*s+3<p →
        p^(padicValNat p (endpoint t-i)+1)<2*(4*s+3)*(t+s+1)) →
      padicValNat p (endpoint t-i) ≤ steps (endpoint t) p

theorem guard_automatic {s k p : ℕ} (hk : 6≤k) (pr : k+1<p) (si : s*(2*s+3)≤k) :
    4*s+3<p := by
  by_cases small : s≤1
  · omega
  · have h := Nat.mul_le_mul_left s (show 2 ≤ s by omega)
    nlinarith

private def Parent : Prop :=
  ∀ K : ℕ, ∃ k : ℕ, K≤k ∧ ∃ B n : ℕ, k<n ∧ ∃ L : ℕ → ℕ,
    (∀ p : ℕ, p.Prime → p≤B →
      p^(L p)∣n+1 ∧ ∑ i ∈ range (k+1), padicValNat p (n-i) ≤ L p) ∧
    (∀ p : ℕ, p.Prime → B<p →
      ∑ i ∈ range (k+1), padicValNat p (n-i) ≤ steps n p)

private lemma desc_dvd {n a b : ℕ} (h : a≤b) : n.descFactorial a ∣ n.descFactorial b := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.add_succ,Nat.descFactorial_succ]
    exact dvd_mul_of_dvd_right (ih (by omega)) _

private theorem construct {k t : ℕ} (site : Site) (ht : k<t) (align : (k+1).factorial^2∣t)
    (res : ∀ p : ℕ, p.Prime → k+1<p → ∀ i≤k, p∣endpoint t-i →
      (∀ s : ℕ, i=s*(2*s+3) → 4*s+3<p →
        p^(padicValNat p (endpoint t-i)+1)<2*(4*s+3)*(t+s+1)) →
      padicValNat p (endpoint t-i) ≤ steps (endpoint t) p) :
    ∃ B n : ℕ, k<n ∧ ∃ L : ℕ → ℕ,
      (∀ p : ℕ, p.Prime → p≤B →
        p^(L p)∣n+1 ∧ ∑ i ∈ range (k+1), padicValNat p (n-i) ≤ L p) ∧
      (∀ p : ℕ, p.Prime → B<p →
        ∑ i ∈ range (k+1), padicValNat p (n-i) ≤ steps n p) := by
  let n := endpoint t
  have tp : 0<t := by omega
  have pos : 0<t*(2*t+1) := Nat.mul_pos tp (by omega)
  have succn : n+1=t*(2*t+1) := by dsimp [n,endpoint];omega
  have tn : t≤n := by nlinarith only [succn,Nat.mul_pos tp tp]
  have kn : k<n := ht.trans_le tn
  refine ⟨k+1,n,kn,fun p => (k+1).factorial.factorization p+1,?_,?_⟩
  · intro p hp pb
    exact small_control hp pb ht align
  intro p hp pk
  apply single_site hp kn pk
  intro i ik div
  let v := padicValNat p (n-i)
  by_cases auto : ∃ s : ℕ, i=s*(2*s+3) ∧ 4*s+3<p ∧ 2*(4*s+3)*(t+s+1)≤p^(v+1)
  · obtain ⟨s,ri,rp,large⟩ := auto
    have si : s ≤ i := by rw [ri]; exact Nat.le_mul_of_pos_right _ (by omega)
    have st : s<t := by omega
    have nz : n-i≠0 := by omega
    have vv : v=(n-i).factorization p := (Nat.factorization_def (n-i) hp).symm
    have dv : p^v∣n-i := (hp.pow_dvd_iff_le_factorization nz).2 vv.le
    rw [ri] at dv
    exact enough_steps hp (site t s p v st hp rp large dv)
  · apply res p hp pk i ik div
    intro s ri rp
    by_contra! large
    exact auto ⟨s,ri,rp,large⟩

private theorem all_windows (site : Site) (res : Rest) : Parent := by
  intro K
  by_cases little : K≤5
  · refine ⟨5,little,construct (t:=526176000) site (by decide) (by decide) ?_⟩
    intro p hp _ i hi _ _
    let n : ℕ := 553722366478175999
    have eq : endpoint 526176000 = n := by decide
    rw [eq]
    have div : n-i ∣ n.descFactorial (i+1) := by rw [Nat.descFactorial_succ]; exact dvd_mul_right _ _
    have block : n-i ∣ n.centralBinom := div.trans ((desc_dvd (by omega : i+1≤6)).trans six_term_quadratic_witness)
    have nz : n-i≠0 := by dsimp [n]; omega
    rw [←Nat.factorization_def _ hp]
    exact (Nat.factorization_le_factorization_of_dvd_right block nz (Nat.centralBinom_pos _).ne').trans (supply_le_steps hp)
  · obtain ⟨k,kk,t,ht,align,large⟩ := res K (by omega)
    exact ⟨k,kk,construct site ht align large⟩

/-- This repeated factor lies strictly outside the single-prime square
cutoff but both of the predicted carry positions occur. -/
theorem square_case_strict_extension :
    (13:ℕ)^2 < 2*3*169 ∧ 2*3*169 ≤ (13:ℕ)^3 ∧ (13:ℕ)^2∣56615 ∧
    ¬(13:ℕ)^3∣56615 ∧ ∀ j ∈ Icc 3 4, (13:ℕ)^j≤2*(56615%13^j) := by
  refine ⟨by decide,by decide,by decide,by decide,?_⟩
  exact quadratic_power_tail 168 0 13 2 (by decide) (by norm_num) (by decide) (by decide) (by decide)



def H1 : Prop :=
  ∀ t s p v : ℕ, s<t → p.Prime → 4*s+3<p → 2*(4*s+3)*(t+s+1)≤p^(v+1) →
    p^v∣t*(2*t+1)-1-s*(2*s+3) →
    ∀ j ∈ Icc (v+1) (2*v), p^j≤2*((t*(2*t+1)-1)%p^j)

def H2 : Prop :=
  ∀ K : ℕ, 5<K → ∃ k≥K, ∃ t>k, (k+1).factorial^2∣t ∧
    ∀ p : ℕ, p.Prime → k+1<p → ∀ i≤k,
      let n := t*(2*t+1)-1
      let v := padicValNat p (n-i)
      p∣n-i → (∀ s : ℕ, i=s*(2*s+3) → 4*s+3<p → p^(v+1)<2*(4*s+3)*(t+s+1)) →
        v ≤ ∑ j ∈ Ico 1 (2*n+1), ((2*n)/p^j-2*(n/p^j))

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R4.H2 := all_windows

theorem automatic_quadratic_offsets : H1 := quadratic_power_tail

theorem checked_quadratic_window :
    (553722366478175999 : ℕ).descFactorial 6 ∣ (553722366478175999 : ℕ).centralBinom :=
  six_term_quadratic_witness

/-- Two different prime divisors at offset 5 of the explicit six-term
window use opposite sides of the quadratic factorization. -/
theorem opposite_factors_example :
    (2174281:ℕ) ∣ 526176002 ∧ (350783999:ℕ) ∣ 1052351997 ∧
    (2174281:ℕ)^2 ≤ 2*(553722366478175999 % (2174281:ℕ)^2) ∧
    (350783999:ℕ)^2 ≤ 2*(553722366478175999 % (350783999:ℕ)^2) := by decide

/- Seven-term certificate in the same quadratic family. The five large-prime
Lucas records and 42 smaller primes below check an independent search result.
The modular arithmetic and certificate checker adapt @kumagi's #67557.
All seven factorizations were reconstructed separately by trial division of
the listed primes and Legendre floor sums at the common endpoint. -/
namespace SevenTermCertificate

private def erdos396_pm (m a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | f + 1, e => if e = 0 then 1 % m else
      ((erdos396_pm m a f (e / 2)) ^ 2 % m) * (if e % 2 = 1 then a else 1) % m

private lemma erdos396_pm_eq (m a : ℕ) : ∀ f e : ℕ, e < 2 ^ f → erdos396_pm m a f e = a ^ e % m := by
  intro f
  induction f with
  | zero =>
    intro e he
    have h0 : e = 0 := by simpa using he
    subst h0
    simp [erdos396_pm]
  | succ f ih =>
    intro e he
    have he2 : e / 2 < 2 ^ f := by
      have : 2 ^ (f + 1) = 2 * 2 ^ f := by ring
      omega
    by_cases h0 : e = 0
    · subst h0
      simp [erdos396_pm]
    · have hstep : erdos396_pm m a (f + 1) e =
          ((erdos396_pm m a f (e / 2)) ^ 2 % m) * (if e % 2 = 1 then a else 1) % m := by
        simp [erdos396_pm, h0]
      rw [hstep, ih _ he2, ← Nat.pow_mod]
      by_cases h1 : e % 2 = 1
      · have hk : e = 2 * (e / 2) + 1 := by omega
        rw [if_pos h1, Nat.mod_mul_mod]
        conv_rhs => rw [hk, pow_succ, pow_mul']
      · have hk : e = 2 * (e / 2) := by omega
        rw [if_neg h1, mul_one, Nat.mod_mod]
        conv_rhs => rw [hk, pow_mul']

private lemma erdos396_lucas (p a : ℕ) (hp1 : 1 < p) (hp2 : p - 1 < 2 ^ 64)
    (ha : erdos396_pm p a 64 (p - 1) = 1)
    (hd : ∀ q : ℕ, q.Prime → q ∣ p - 1 → erdos396_pm p a 64 ((p - 1) / q) ≠ 1) : p.Prime := by
  have h1 : (1 : ℕ) % p = 1 := Nat.mod_eq_of_lt hp1
  refine lucas_primality p (a : ZMod p) ?_ ?_
  · have h : ((a ^ (p - 1) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
      rw [ZMod.natCast_eq_natCast_iff', ← erdos396_pm_eq p a 64 (p - 1) hp2, ha, h1]
    simpa using h
  · intro q hq hqd h
    apply hd q hq hqd
    have h3 : ((a ^ ((p - 1) / q) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by simpa using h
    rw [ZMod.natCast_eq_natCast_iff', h1] at h3
    rw [erdos396_pm_eq p a 64 _ (lt_of_le_of_lt (Nat.div_le_self _ _) hp2), h3]


private def smallPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 37, 41, 43, 47, 59, 61, 73, 181, 271, 277, 331, 359, 1069, 1499, 2707, 7823, 13831, 14897, 47581, 109001, 378439, 496997, 704833, 1026847, 1187587, 1213879, 5023309, 5510177, 6879469, 11053517, 34676561, 42426893, 79936453, 181161611]

set_option maxRecDepth 50000 in
private theorem smallPrimes_prime : ∀ p ∈ smallPrimes, p.Prime := by
  simp only [smallPrimes,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  repeat' apply And.intro
  all_goals norm_num

private def lucasRows : List (ℕ × ℕ × List (ℕ × ℕ)) :=
  [(3899183773,37,[(2,2), (3,1), (11,1), (271,1), (109001,1)]),
   (19663697213,2,[(2,2), (37,4), (43,1), (61,1)]),
   (33983029781,2,[(2,2), (5,1), (7,2), (34676561,1)]),
   (67695915323,2,[(2,1), (7,1), (17,1), (277,1), (1026847,1)]),
   (228078269779,2,[(2,1), (3,1), (19,1), (181,1), (11053517,1)])]

private def factorProduct (factors : List (ℕ × ℕ)) : ℕ :=
  (factors.map fun (p, e) => p^e).prod

private def lucasCheck (known : List ℕ) (p a : ℕ) (factors : List (ℕ × ℕ)) : Bool :=
  decide (1 < p ∧ p - 1 < 2 ^ 64 ∧ p - 1 = factorProduct factors ∧
    erdos396_pm p a 64 (p - 1) = 1) &&
  factors.all (fun (q, _) => decide (q ∈ known ∧ erdos396_pm p a 64 ((p - 1) / q) ≠ 1))

private theorem lucasCheck_prime {known : List ℕ} (hk : ∀ p ∈ known, p.Prime)
    {p a : ℕ} {factors : List (ℕ × ℕ)} (h : lucasCheck known p a factors = true) : p.Prime := by
  obtain ⟨conditions, tests⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hp, size, factor, full⟩ := of_decide_eq_true conditions
  refine erdos396_lucas p a hp size full (fun q hq hdiv => ?_)
  rw [factor] at hdiv
  obtain ⟨_, hm, hd⟩ := (Prime.dvd_prod_iff hq.prime).mp hdiv
  obtain ⟨⟨r, e⟩, hr, rfl⟩ := List.mem_map.mp hm
  obtain ⟨mem, remainder⟩ := of_decide_eq_true (List.all_eq_true.mp tests (r, e) hr)
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hq (hk r mem)).mp (hq.dvd_of_dvd_pow hd)
  exact remainder

private def extendPrimes (known : List ℕ) : List (ℕ × ℕ × List (ℕ × ℕ)) → List ℕ
  | [] => known
  | (p, a, factors) :: rest =>
    extendPrimes (if lucasCheck known p a factors then p :: known else known) rest

private theorem extendPrimes_prime (rows : List (ℕ × ℕ × List (ℕ × ℕ))) (known : List ℕ)
    (hk : ∀ p ∈ known, p.Prime) : ∀ p ∈ extendPrimes known rows, p.Prime := by
  induction rows generalizing known with
  | nil => exact hk
  | cons row rest ih =>
    obtain ⟨p, a, factors⟩ := row
    unfold extendPrimes
    apply ih
    split
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact lucasCheck_prime hk ‹_›
      · exact hk q hq
    · exact hk


private def N : ℕ := 3485171451563227393228799
private def factors : List (ℕ × ℕ) := [(2,4), (3,2), (5,1), (7,1), (13,1), (17,1), (19,1), (41,1), (47,1), (59,1), (73,1), (331,1), (359,1), (1069,1), (1499,1), (2707,1), (7823,1), (13831,1), (14897,1), (47581,1), (378439,1), (496997,1), (704833,1), (1187587,1), (1213879,1), (5023309,1), (5510177,1), (6879469,1), (42426893,1), (79936453,1), (181161611,1), (3899183773,1), (19663697213,1), (33983029781,1), (67695915323,1), (228078269779,1)]
private def rowCheck (pe : ℕ × ℕ) : Bool := decide
  (pe.1 ∈ extendPrimes smallPrimes lucasRows ∧ ¬ pe.1^(pe.2+1) ∣ N.descFactorial 7 ∧
    pe.2 ≤ ((Ico 1 (Nat.log pe.1 (N+N)+1)).filter fun j =>
      pe.1^j≤N%pe.1^j+N%pe.1^j).card)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 2000000 in
private theorem checked : factors.all rowCheck = true := by decide +kernel

private theorem seven_term_witness :
    (3485171451563227393228799 : ℕ).descFactorial 7 ∣ (3485171451563227393228799 : ℕ).centralBinom := by
  change N.descFactorial 7 ∣ N.centralBinom
  have pos : N.descFactorial 7 ≠ 0 := by decide +kernel
  have eq : N.descFactorial 7 = factorProduct factors := by decide +kernel
  rw [←Nat.factorization_prime_le_iff_dvd pos (Nat.centralBinom_pos N).ne']
  intro p hp
  by_cases hd : p∣N.descFactorial 7
  · rw [eq] at hd
    obtain ⟨_,mem,div⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
    obtain ⟨⟨q,e⟩,mq,rfl⟩ := List.mem_map.mp mem
    obtain ⟨good,top,carry⟩ := of_decide_eq_true (List.all_eq_true.mp checked (q,e) mq)
    have qp := extendPrimes_prime lucasRows smallPrimes smallPrimes_prime q good
    obtain rfl := (Nat.prime_dvd_prime_iff_eq hp qp).mp (hp.dvd_of_dvd_pow div)
    have bound : (N.descFactorial 7).factorization p ≤ e := by
      by_contra! high
      exact top ((hp.pow_dvd_iff_le_factorization pos).2 (by omega))
    rw [valuation hp (Nat.log p (N+N)+1) (Nat.lt_succ_self _)]
    exact bound.trans carry
  · rw [Nat.factorization_eq_zero_of_not_dvd hd]
    exact Nat.zero_le _


/-- The aligned parameter t=(7!)²·51968 gives seven simultaneous factors,
all dividing the binomial at their common endpoint. -/
theorem aligned_seven_term_window :
    let t : ℕ := 1320070348800
    let n : ℕ := 3485171451563227393228799
    (7:ℕ).factorial^2 ∣ t ∧ n=t*(2*t+1)-1 ∧ n.descFactorial 7 ∣ n.centralBinom :=
  ⟨by decide,by decide,seven_term_witness⟩

end SevenTermCertificate

/- The middle-digit propagation mechanism is classical Kummer arithmetic
and also occurs in finite-state descriptions such as S M Nazmuz Sakib,
DOI 10.33774/coe-2026-1w9zm. The result below adds arbitrary alignment
and multiplicity on this specific quadratic family. It distinguishes the
pointwise high-digit sufficient test in @parker-spec's #90190, H4; a
locally failing high-digit predicate does not disprove its existence claim. -/
namespace TriangularDigitGap396
open Finset

private lemma odd_multiple_remainder {n q h r : ℕ} (qp : 0<q) (low : r<q)
    (eq : 2*n=(2*h+1)*q+r) :
    n/q=h ∧ 2*(n%q)=q+r := by
  have bot : h≤n/q := (Nat.le_div_iff_mul_le qp).2 (by nlinarith only [eq,Nat.zero_le q,Nat.zero_le r])
  have top : n/q<h+1 := (Nat.div_lt_iff_lt_mul qp).2 (by nlinarith only [eq,low])
  have div : n/q=h := by omega
  have decomp := Nat.mod_add_div n q
  rw [div] at decomp
  exact ⟨div,by nlinarith only [eq,decomp]⟩

private lemma odd_power {p : ℕ} (odd : p%2=1) (k : ℕ) : p^k%2=1 := by
  induction k with
  | zero => simp
  | succ k ih => simp [pow_succ,Nat.mul_mod,odd,ih]

/-- In this two-term expansion a single strictly high digit starts a run of
v carries. The other v-1 digits in the run are exactly the middle digit. -/
theorem one_digit_many_carries {n p v A B : ℕ} (hp : p.Prime) (odd : 2<p) (vp : 0<v)
    (ao : A%2=1) (ab : A<p) (bb : B<p) (bp : 0<B)
    (eq : 2*n=A*p^(2*v)+B*p^v) :
    (∀ j : ℕ, p≤2*((n/p^j)%p) ↔ j=v) ∧
    (∀ j : ℕ, p^j≤2*(n%p^j) ↔ v<j ∧ j≤2*v) := by
  have cp : p.Coprime 2 := hp.coprime_iff_not_dvd.mpr (fun h => (not_le_of_gt odd) (Nat.le_of_dvd (by decide : 0<2) h))
  have po : p%2=1 := by
    by_contra! no
    exact (Nat.prime_two.coprime_iff_not_dvd.mp cp.symm) (Nat.dvd_of_mod_eq_zero (by omega))
  have pv := pow_pos hp.pos v
  have dv : p^v∣n := by
    apply (cp.pow_left v).dvd_of_dvd_mul_left
    rw [eq]
    apply dvd_add
    · exact dvd_mul_of_dvd_right (pow_dvd_pow p (by omega : v≤2*v)) _
    · exact dvd_mul_left _ _
  have residue (j : ℕ) (vj : v<j) (jt : j≤2*v) :
      2*(n%p^j)=p^j+B*p^v := by
    let C:=A*p^(2*v-j)
    have co : C%2=1 := by dsimp [C]; simp [Nat.mul_mod,ao,odd_power po]
    let h:=C/2
    have ch : C=2*h+1 := by
      have := Nat.mod_add_div C 2
      dsimp [h];omega
    have prod : C*p^j=A*p^(2*v) := by
      dsimp [C];rw [Nat.mul_assoc,←pow_add,Nat.sub_add_cancel jt]
    have lower : B*p^v < p^j := calc
      _ < p*p^v := Nat.mul_lt_mul_of_pos_right bb pv
      _ = p^(v+1) := (pow_succ' ..).symm
      _ ≤ _ := Nat.pow_le_pow_right hp.pos (by omega)
    apply (odd_multiple_remainder (h:=h) (pow_pos hp.pos j) lower _).2
    rw [←ch,prod];exact eq
  have lowDigits (j : ℕ) (jv : j<v) : (n/p^j)%p=0 := by
    rw [←Nat.mod_mul_right_div_self,←pow_succ,Nat.mod_eq_zero_of_dvd
      ((pow_dvd_pow p (by omega : j+1≤v)).trans dv),Nat.zero_div]
  have outside : 2*n<p^(2*v+1) := by
    have rb : B*p^v < p^(2*v) := calc
      _ < p*p^v := Nat.mul_lt_mul_of_pos_right bb pv
      _ = p^(v+1) := (pow_succ' ..).symm
      _ ≤ _ := Nat.pow_le_pow_right hp.pos (by omega)
    have m := Nat.mul_le_mul_right (p^(2*v)) (show A+1≤p by omega)
    rw [pow_succ']; nlinarith only [eq,rb,m]
  have above (j : ℕ) (high : 2*v≤j) : 2*((n/p^j)%p)<p := by
    have atTop := residue (2*v) (by omega) le_rfl
    have decomp := Nat.mod_add_div n (p^(2*v))
    have cast : 2*(n/p^(2*v))=A-1 := by
      apply Nat.eq_sub_of_add_eq
      apply Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos (2*v))
      nlinarith only [eq,atTop,decomp]
    have mono := Nat.div_le_div_left (a:=n) (Nat.pow_le_pow_right hp.pos high) (pow_pos hp.pos (2*v))
    have modl := Nat.mod_le (n/p^j) p
    omega
  have middle (j : ℕ) (vj : v<j) (jt : j<2*v) :
      2*((n/p^j)%p)+1=p := by
    have a:=residue j vj jt.le
    have b:=residue (j+1) (by omega) jt
    rw [pow_succ,Nat.mod_mul] at b
    apply Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos j)
    nlinarith only [a,b]
  have start : 2*((n/p^v)%p)=p+B := by
    have a:=residue (v+1) (by omega) (by omega)
    rw [pow_succ,Nat.mod_mul,Nat.mod_eq_zero_of_dvd dv,zero_add] at a
    apply Nat.eq_of_mul_eq_mul_left pv
    nlinarith only [a]
  constructor
  · intro j
    constructor
    · intro high
      by_contra! neq
      rcases lt_or_gt_of_ne neq with lo|hi
      · rw [lowDigits j lo] at high;omega
      · by_cases top : 2*v≤j
        · exact (not_le_of_gt (above j top)) high
        · have := middle j hi (by omega);omega
    · rintro rfl;omega
  · intro j
    constructor
    · intro carry
      by_cases jv : j≤v
      · rw [Nat.mod_eq_zero_of_dvd ((pow_dvd_pow p jv).trans dv)] at carry
        have pos := pow_pos hp.pos j
        omega
      have jt : j≤2*v := by
        by_contra! far
        have pp := Nat.pow_le_pow_right hp.pos (show 2*v+1≤j by omega)
        have le := Nat.mod_le n (p^j)
        omega
      exact ⟨by omega,jt⟩
    · rintro ⟨a,b⟩
      rw [residue j a b];omega


/-- For any alignment, depth and lower bound on p, the quadratic family
contains a site of exact valuation v whose entire local demand is paid by
v carries although just one digit lies in the upper half. This is a local
separation; it makes no demand assertion about the other window sites. -/
theorem arbitrarily_large_aligned_separation (M v P : ℕ) (mp : 0<M) (vp : 0<v) :
    ∃ p>P, p.Prime ∧ ∃ t : ℕ, 0<t ∧ M∣t ∧
      let n:=t*(2*t+1)-1
      n.factorization p=v ∧ n.centralBinom.factorization p=v ∧
        ((range (Nat.log p n+1)).filter fun j => p≤2*((n/p^j)%p)).card=1 := by
  let d:=2*M-1
  have dpos : 0<d := by dsimp [d];omega
  have dsucc : d+1=2*M := by dsimp [d];omega
  have do' : d%2=1 := by dsimp [d];omega
  have modpos : 2*M≠0 := by omega
  obtain ⟨p,hp,big,cong⟩ := Nat.exists_prime_gt_modEq_one (max P (max 2 (max (d^2) (3*d)))) modpos
  have pP : P<p := (le_max_left ..).trans_lt big
  have mid := (le_max_right ..).trans_lt big
  have odd : 2<p := (le_max_left ..).trans_lt mid
  have top := (le_max_right ..).trans_lt mid
  have da : d^2<p := (le_max_left ..).trans_lt top
  have db : 3*d<p := (le_max_right ..).trans_lt top
  have cg : d*p^v+1 ≡ d+1 [MOD 2*M] := by
    have c := ((cong.pow v).mul_left d).add_right 1
    simpa using c
  have aligned : 2*M∣d*p^v+1 := by
    apply Nat.dvd_of_mod_eq_zero
    change (d*p^v+1)%(2*M)=(d+1)%(2*M) at cg
    simpa [dsucc] using cg
  obtain ⟨l,hl⟩ := aligned
  let t:=M*l
  have twice : 2*t=d*p^v+1 := by dsimp [t];rw [hl];ring
  have tp : 0<t := by omega
  let n:=t*(2*t+1)-1
  have nn : n+1=t*(2*t+1) := by
    dsimp [n]
    have := Nat.mul_pos tp (show 0<2*t+1 by omega)
    omega
  have np : 0<n := by nlinarith only [nn,Nat.mul_pos tp tp]
  have pvsq : p^(2*v)=(p^v)^2 := by rw [←pow_mul,Nat.mul_comm v 2]
  have eq : 2*n=d^2*p^(2*v)+(3*d)*p^v := by
    have hcalc : 2*n+2=d^2*(p^v)^2+(3*d)*p^v+2 := calc
      _ = (2*t)^2+2*t := by nlinarith only [nn]
      _ = _ := by rw [twice];ring
    rw [pvsq]
    exact Nat.add_right_cancel hcalc
  have oddA : d^2%2=1 := by simp [pow_two,Nat.mul_mod,do']
  obtain ⟨digits,carries⟩ := one_digit_many_carries hp odd vp oddA da db (by omega) eq
  have fact : 2*n=p^v*(d^2*p^v+3*d) := by rw [eq,pvsq];ring
  have cp : p.Coprime 2 := hp.coprime_iff_not_dvd.mpr (fun h => (not_le_of_gt odd) (Nat.le_of_dvd (by decide : 0<2) h))
  have dn : p^v∣n := (cp.pow_left v).dvd_of_dvd_mul_left (fact ▸ dvd_mul_right _ _)
  have valuation : n.factorization p=v := by
    apply le_antisymm _ ((hp.pow_dvd_iff_le_factorization np.ne').mp dn)
    by_contra! high
    have dnext := (hp.pow_dvd_iff_le_factorization np.ne').2 (show v+1≤_ by omega)
    have twiceD : p^(v+1)∣2*n := dvd_mul_of_dvd_right dnext 2
    rw [fact,pow_succ] at twiceD
    have pd := Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos v) twiceD
    have low : p∣d^2*p^v := dvd_mul_of_dvd_right (dvd_pow_self p vp.ne') _
    have fail := (Nat.dvd_add_right low).mp pd
    exact db.not_ge (Nat.le_of_dvd (by omega) fail)
  refine ⟨p,pP,hp,t,tp,dvd_mul_right _ _,valuation,?_,?_⟩
  · rw [Nat.centralBinom_eq_two_mul_choose,two_mul,Nat.factorization_choose' hp (Nat.lt_succ_self _)]
    have same : ((Ico 1 (Nat.log p (n+n)+1)).filter fun j => p^j≤n%p^j+n%p^j)=
        Icc (v+1) (2*v) := by
      ext j
      constructor
      · intro h
        have c : p^j≤2*(n%p^j) := by simpa [two_mul] using (mem_filter.mp h).2
        exact mem_Icc.mpr ((carries j).mp c)
      · intro h
        have pair := mem_Icc.mp h
        have c := (carries j).mpr pair
        have pp := c.trans (Nat.mul_le_mul_left 2 (Nat.mod_le n (p^j)))
        have jl := Nat.le_log_of_pow_le hp.one_lt (by simpa [two_mul] using pp : p^j≤n+n)
        exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,by simpa [two_mul] using c⟩
    rw [same,Nat.card_Icc];omega
  · have same : ((range (Nat.log p n+1)).filter fun j => p≤2*((n/p^j)%p))={v} := by
      ext j
      rw [mem_filter,mem_range,mem_singleton,digits j]
      have jl := Nat.le_log_of_pow_le hp.one_lt (Nat.le_of_dvd np dn)
      omega
    rw [same,card_singleton]

/-- Exact local comparison with the i=0 test in #90190 H4. Alignment and
the prime range are satisfied; all the other window tests are left open. -/
theorem local_H4_inequality_fails (k v P : ℕ) (hv : 2≤v) :
    ∃ p>P, p.Prime ∧ k+1<p ∧ ∃ t : ℕ,
      let n:=t*(2*t+1)-1
      k<n ∧ (k+1).factorial^2∣n+1 ∧ padicValNat p (n-0)=v ∧
      padicValNat p (n-0)≤n.centralBinom.factorization p ∧
      ¬padicValNat p (n-0)≤((range (Nat.log p n+1)).filter
        (fun r => p≤2*((n/p^r)%p))).card := by
  let M:=(k+1).factorial^2
  obtain ⟨p,big,prime,t,tp,mt,value,paid,one⟩ :=
    arbitrarily_large_aligned_separation M v (max P (k+1))
      (pow_pos (Nat.factorial_pos _) _) (by omega)
  let n:=t*(2*t+1)-1
  change n.factorization p=v at value
  change n.centralBinom.factorization p=v at paid
  change ((range (Nat.log p n+1)).filter (fun r => p≤2*((n/p^r)%p))).card=1 at one
  have nn : n+1=t*(2*t+1) := by dsimp [n];have := Nat.mul_pos tp (by omega : 0<2*t+1);omega
  have np : 0<n := by nlinarith only [nn,Nat.mul_pos tp tp]
  have pn : p∣n := Nat.dvd_of_factorization_pos (by rw [value];omega)
  have pn' := Nat.le_of_dvd np pn
  have pk := (le_max_right P (k+1)).trans_lt big
  refine ⟨p,(le_max_left ..).trans_lt big,prime,pk,t,by omega,?_,?_,?_,?_⟩
  · change M∣n+1
    rw [nn];exact dvd_mul_of_dvd_left mt _
  · change padicValNat p (n-0)=v
    rwa [Nat.sub_zero,←Nat.factorization_def _ prime]
  · change padicValNat p (n-0)≤n.centralBinom.factorization p
    rw [Nat.sub_zero,←Nat.factorization_def _ prime,value,paid]
  · change ¬padicValNat p (n-0)≤_
    rw [Nat.sub_zero,←Nat.factorization_def _ prime,value,one]
    omega


end TriangularDigitGap396

end OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R4_H2_R3
