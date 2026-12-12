import OMAReductions.R_mo_303516_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
# Three factors and two sums
Credit: @Topgrace
Source: https://mathoverflow.net/questions/303516

Set A=x+2t, B=x+t and C=4t−x. Failure forces each prime of
ABC to divide d but not t. For B use n=d((p−1)t−x) whenever
a prime p of B is absent from d. The assumptions ensure p≠3.

If 3 divides t then A and BC are coprime. Meanwhile BC must
have two distinct prime factors, as powers of a single prime
q ≥ 5 cannot sum to 5t, a multiple of q−1.

Otherwise 3 divides d. If only one more prime q is available,
then A,C must both be divisible by 3 or both be powers of q.
The latter contradicts A+C=6t modulo q−1. In the former case
B is a power of q. As B+C=5t, either q=5 or both A and C are
powers of 3, impossible modulo 8. For q=5, reduction modulo 8
makes A and B even powers, forcing C=15. Reduction modulo 3
then yields a contradiction.
-/

namespace SunThreeFactors

private theorem support {m d x t p : ℕ} (eq : m=d*x)
    (scale : d*(2*t)=d.totient*m.totient) (odd : Odd x) (eight : 8 ∣ t) (three : 3 ∣ d ∨ 3 ∣ t)
    (lt : x < 4*t) (ne : d ≠ 0)
    (none : ¬ ∃ n : ℕ, 0 < n ∧ (m+n) ∣ m.totient*n.totient)
    (pr : p.Prime) (factor : p ∣ x+2*t ∨ p ∣ (x+t)*(4*t-x)) :
    p ∣ d ∧ ¬ p ∣ t := by
  have reject (k : ℕ) (big : 2 ≤ k) (dv : p ∣ k*(2*t)-x)
      (phi : k*d.totient ∣ (p*d).totient) : False := by
    have high : x < k*(2*t) :=
      lt_of_lt_of_le (by omega : x < 2*(2*t)) (Nat.mul_le_mul_right _ big)
    have test : m+d*(k*(2*t)-x)=m.totient*(k*d.totient) := by
      calc
        _ = d*(x+(k*(2*t)-x)) := by rw [eq,mul_add]
        _ = k*(d*(2*t)) := by rw [Nat.add_sub_of_le high.le,mul_left_comm]
        _ = _ := by rw [scale]; ring
    have pd : p*d ∣ d*(k*(2*t)-x) := by
      rw [mul_comm d]
      exact Nat.mul_dvd_mul_right dv d
    apply none
    refine ⟨d*(k*(2*t)-x),Nat.mul_pos (Nat.pos_of_ne_zero ne) (by omega),?_⟩
    rw [test]
    exact Nat.mul_dvd_mul_left _ (phi.trans (Nat.totient_dvd_of_dvd pd))
  have split : p ∣ x+2*t ∨ p ∣ x+t ∨ p ∣ 4*t-x := factor.imp_right pr.dvd_mul.mp
  have lo := pr.two_le
  have n2 : p≠2 := by
    rintro rfl
    have ox := odd.not_two_dvd_nat
    omega
  have op := (pr.odd_of_ne_two n2).not_two_dvd_nat
  have double : 2 ∣ p-1 := by omega
  have outside (miss : ¬ p ∣ d) (dc : p ∣ 4*t-x) : False := by
    apply reject 2 le_rfl (by rwa [show 2*(2*t)=4*t by omega])
    rw [Nat.totient_mul_of_prime_of_not_dvd pr miss]
    exact Nat.mul_dvd_mul_right double _
  have free : ¬ p ∣ t := by
    intro pt
    have px : p ∣ x := by
      rcases split with da|db|dc
      · exact (Nat.dvd_add_left (dvd_mul_of_dvd_right pt 2)).mp da
      · exact (Nat.dvd_add_left pt).mp db
      · apply (Nat.dvd_add_left dc).mp
        rw [Nat.add_sub_of_le lt.le]
        exact dvd_mul_of_dvd_right pt _
    by_cases pd : p ∣ d
    · exact reject p lo (Nat.dvd_sub (dvd_mul_right p _) px)
        (by rw [Nat.totient_mul_of_prime_of_dvd pr pd])
    exact outside pd (Nat.dvd_sub (dvd_mul_of_dvd_right pt 4) px)
  refine ⟨?_, free⟩
  by_contra miss
  have phi := Nat.totient_mul_of_prime_of_not_dvd pr miss
  rcases split with da|db|dc
  · apply reject (p-1) (by omega) _ (by rw [phi])
    rw [show (p-1)*(2*t)-x=p*(2*t)-(x+2*t) by rw [Nat.sub_mul,one_mul];omega]
    exact Nat.dvd_sub (dvd_mul_right p _) da
  · have n3 : p≠3 := by rintro rfl;exact three.elim miss free
    have half : (p-1)/2*2=p-1 := by omega
    apply reject ((p-1)/2) (by omega)
    · rw [← mul_assoc,half,show (p-1)*t-x=p*t-(x+t) by rw [Nat.sub_mul,one_mul];omega]
      exact Nat.dvd_sub (dvd_mul_right p _) db
    · rw [phi]
      exact Nat.mul_dvd_mul_right (show (p-1)/2 ∣ p-1 from ⟨2,half.symm⟩) _
  · exact outside miss dc

private theorem twoPrimes {B C p t k : ℕ} (bp : 0 < B) (cp : 0 < C)
    (sum : B+C=k*t) (big : 5 ≤ p) (dv : p-1 ∣ t)
    (only : ∀ q : ℕ, q.Prime → q ∣ B*C → q=p) : False := by
  have power (n : ℕ) (pos : 0 < n) (dn : n ∣ B*C) : n ≡ 1 [MOD p-1] := by
    have e := Nat.eq_prime_pow_of_unique_prime_dvd pos.ne' (p:=p) (by
      intro q hq dq
      exact only q hq (dq.trans dn))
    have base : 1+(p-1) ≡ 1 [MOD p-1] := Nat.add_modEq_left_iff.mpr (dvd_refl _)
    rw [show 1+(p-1)=p by omega] at base
    rw [e]
    simpa using base.pow n.primeFactorsList.length
  have eq := (power B bp (dvd_mul_right _ _)).add (power C cp (dvd_mul_left _ _))
  rw [sum] at eq
  have zero := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right dv k)
  have bd := Nat.le_of_dvd (by decide : 0 < 1+1) (Nat.modEq_zero_iff_dvd.mp (eq.symm.trans zero))
  omega

private theorem modThree (i : ℕ) : 3^i%8=1 ∨ 3^i%8=3 := by
  induction i with
  | zero => decide
  | succ i ih =>
    rw [pow_succ,Nat.mul_mod]
    rcases ih with h|h <;> rw [h] <;> decide

private theorem modFive (i : ℕ) : 5^i%24=1 ∨ 5^i%24=5 := by
  induction i with
  | zero => decide
  | succ i ih =>
    rw [pow_succ,Nat.mul_mod]
    rcases ih with h|h <;> rw [h] <;> decide

private theorem primePower {a p : ℕ} (pos : 0 < a)
    (only : ∀ q : ℕ, q.Prime → q ∣ a → q=p) : ∃ i : ℕ, a=p^i := by
  exact ⟨_,Nat.eq_prime_pow_of_unique_prime_dvd pos.ne' (fun {q} pr => only q pr)⟩

private theorem exceptional {A B C t : ℕ} (ab : A=B+t) (ac : A+C=6*t)
    (bp : 5 < B) (cp : 0 < C) (eight : 8 ∣ t)
    (n3 : ¬ 3 ∣ t) (n5 : ¬ 5 ∣ t)
    (left : ∃ i : ℕ, A=3^i) (right : ∃ j : ℕ, B=5^j)
    (only : ∀ p : ℕ, p.Prime → p ∣ C → p=3 ∨ p=5) : False := by
  obtain ⟨i,e⟩ := left
  obtain ⟨j,f⟩ := right
  have ra : A%8=1 ∨ A%8=3 := e.symm ▸ modThree i
  have rb : B%24=1 ∨ B%24=5 := f.symm ▸ modFive j
  have da : 9 ∣ A := by
    have ge : 2 ≤ i := by
      by_contra! sm
      rcases (show i=0 ∨ i=1 by omega) with rfl|rfl <;> norm_num at e <;> omega
    rw [e]
    exact pow_dvd_pow 3 ge
  have db : 25 ∣ B := by
    have ge : 2 ≤ j := by
      by_contra! sm
      rcases (show j=0 ∨ j=1 by omega) with rfl|rfl <;> norm_num at f <;> omega
    rw [f]
    exact pow_dvd_pow 5 ge
  have dc : 15 ∣ C := by omega
  obtain ⟨v,ev⟩ := dc
  have nv : v≠1 := by omega
  obtain ⟨p,pr,dv⟩ := Nat.exists_prime_and_dvd nv
  have pd : p ∣ C := dv.trans ⟨15,by rw [ev,mul_comm]⟩
  rcases only p pr pd with rfl|rfl <;> omega

private theorem pin {S : Finset ℕ} {a b : ℕ}
    (few : S.card ≤ 2) (sa : a ∈ S) (sb : b ∈ S) (ab : a≠b)
    {p : ℕ} (sp : p ∈ S) : p=a ∨ p=b := by
  by_contra! bad
  exact (not_lt_of_ge few) (Finset.two_lt_card_iff.mpr
    ⟨a,b,p,sa,sb,sp,ab,Ne.symm bad.1,Ne.symm bad.2⟩)

set_option maxHeartbeats 900000 in
private theorem withThree {S : Finset ℕ} {A B C t : ℕ}
    (few : S.card ≤ 2) (s3 : 3 ∈ S)
    (ab : A=B+t) (ac : A+C=6*t) (bc : B+C=5*t)
    (bp : 5 < B) (cp : 0 < C) (eight : 8 ∣ t) (n3 : ¬ 3 ∣ t)
    (sup : ∀ p : ℕ, p.Prime → p ∣ A ∨ p ∣ B*C → p ∈ S)
    (free : ∀ p ∈ S, ¬ p ∣ t)
    (step : ∀ p ∈ S, 5 ≤ p ∨ p=3)
    (div : ∀ p ∈ S, p-1 ∣ t) : False := by
  by_cases a3 : 3 ∣ A
  · have nb : ¬ 3 ∣ B := by omega
    obtain ⟨q,qr,dq⟩ := Nat.exists_prime_and_dvd (show B ≠ 1 by omega)
    have sq := sup q qr (Or.inr (dvd_mul_of_dvd_left dq C))
    have ne : q≠3 := by rintro rfl;exact nb dq
    have cut {p} (hp : p ∈ S) : p=3 ∨ p=q := pin few s3 sq (Ne.symm ne) hp
    have left : ∃ i : ℕ, A=3^i := by
      refine primePower (by omega) ?_
      intro p pr dp
      apply (cut (sup p pr (Or.inl dp))).resolve_right
      intro e
      subst p
      rw [ab] at dp
      exact free q sq ((Nat.dvd_add_right dq).mp dp)
    have right : ∃ j : ℕ, B=q^j := by
      refine primePower (by omega) ?_
      intro p pr dp
      exact (cut (sup p pr (Or.inr (dvd_mul_of_dvd_left dp C)))).resolve_left
        (fun e => nb (e ▸ dp))
    have only (p : ℕ) (pr : p.Prime) (dp : p ∣ C) :=
      cut (sup p pr (Or.inr (dvd_mul_of_dvd_right dp B)))
    by_cases q5 : q=5
    · subst q
      exact exceptional ab ac bp cp eight n3 (free 5 sq) left right only
    have tail : ∃ i : ℕ, C=3^i := by
      refine primePower cp ?_
      intro p pr dp
      apply (only p pr dp).resolve_right
      intro e
      subst p
      have both := dvd_add dq dp
      rw [bc] at both
      have five := (qr.dvd_mul.mp both).resolve_right (free q sq)
      exact q5 ((Nat.prime_dvd_prime_iff_eq qr (by decide : Nat.Prime 5)).mp five)
    obtain ⟨i,e⟩ := left
    obtain ⟨j,f⟩ := tail
    have ra := modThree i
    have rc := modThree j
    omega
  have nc : ¬ 3 ∣ C := by omega
  obtain ⟨a,pr,da⟩ := Nat.exists_prime_and_dvd (show A≠1 by omega)
  have sa := sup a pr (Or.inl da)
  have ne : a≠3 := by rintro rfl;exact a3 da
  apply twoPrimes (B:=A) (by omega) cp ac ((step a sa).resolve_right ne) (div a sa)
  intro p pp dp
  rcases pp.dvd_mul.mp dp with e|e
  · exact (pin few s3 sa (Ne.symm ne) (sup p pp (Or.inl e))).resolve_left
      (fun h => a3 (h ▸ e))
  · exact (pin few s3 sa (Ne.symm ne) (sup p pp (Or.inr (dvd_mul_of_dvd_right e B)))).resolve_left
      (fun h => nc (h ▸ e))

set_option maxHeartbeats 900000 in
theorem close : OMA.R_mo_303516_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro m d x t eq scale odd eight three dt few lt
  by_contra no
  have ne : d ≠ 0 := by
    intro zero
    have em : m=0 := by simpa [zero] using eq
    exact no ⟨1,by decide,by simp [em]⟩
  let A := x+2*t
  let B := x+t
  let C := 4*t-x
  let S := d.primeFactors.filter (fun p => ¬ p ∣ t)
  have sup (p : ℕ) (pr : p.Prime) (hp : p ∣ A ∨ p ∣ B*C) : p ∈ S := by
    have h := support eq scale odd eight three lt ne no pr hp
    exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨pr,h.1,ne⟩,h.2⟩
  have free (p : ℕ) (sp : p ∈ S) : ¬ p ∣ t := (Finset.mem_filter.mp sp).2
  have step (p : ℕ) (sp : p ∈ S) : 5 ≤ p ∨ p=3 := by
    have pr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp sp).1
    have lo := pr.two_le
    have n2 : p≠2 := by rintro rfl;exact free 2 sp (by omega)
    have op := (pr.odd_of_ne_two n2).not_two_dvd_nat
    omega
  have div (p : ℕ) (sp : p ∈ S) : p-1 ∣ t := by
    have mem := (Finset.mem_filter.mp sp).1
    have h := Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_primeFactors mem)
    rw [Nat.totient_prime (Nat.prime_of_mem_primeFactors mem)] at h
    exact h.trans dt
  have ab : A=B+t := by dsimp [A,B];omega
  have ac : A+C=6*t := by dsimp [A,C];omega
  have bc : B+C=5*t := by dsimp [B,C];omega
  have bp : 5 < B := by dsimp [B];omega
  have cp : 0 < C := by dsimp [C];omega
  by_cases n3 : 3 ∣ t
  swap
  · have s3 : 3 ∈ S := Finset.mem_filter.mpr
      ⟨Nat.mem_primeFactors.mpr ⟨by decide,three.resolve_right n3,ne⟩,n3⟩
    exact withThree few s3 ab ac bc bp cp eight n3 sup free step div
  obtain ⟨a,pa,da⟩ := Nat.exists_prime_and_dvd (show A ≠ 1 by omega)
  have sa := sup a pa (Or.inl da)
  have separate : ¬ a ∣ B*C := by
    intro bad
    rcases pa.dvd_mul.mp bad with db|dc
    · rw [ab] at da
      exact free a sa ((Nat.dvd_add_right db).mp da)
    · have z := dvd_add da dc
      rw [ac] at z
      have six : 6 ∣ t := by omega
      exact free a sa ((pa.dvd_mul.mp z).elim (fun f => f.trans six) id)
  obtain ⟨b,pb,db⟩ := Nat.exists_prime_and_dvd (show B ≠ 1 by omega)
  have dbc : b ∣ B*C := dvd_mul_of_dvd_left db C
  have sb := sup b pb (Or.inr dbc)
  have bb : 5 ≤ b := (step b sb).resolve_right (fun e => free b sb (e.symm ▸ n3))
  apply twoPrimes (B:=B) (by omega) cp bc bb (div b sb)
  intro c pc dc
  have sc := sup c pc (Or.inr dc)
  have ne : a ≠ b := by rintro rfl; exact separate dbc
  exact (pin few sa sb ne sc).resolve_left (fun e => separate (e ▸ dc))

end SunThreeFactors

theorem OMA.solution : OMA.R_mo_303516_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := SunThreeFactors.close
