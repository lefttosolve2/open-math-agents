import OMAReductions.R_OeisA234246_conjecture_6_R2

/-!
# An inverse totient sieve for sums of two totients

Fix a summand and strip an odd prime from its complement. The remaining
cofactor and the square index determine the prime uniquely. We bound the
number of permissible residues by the divisor count times the square root
of the discriminant. The proof accommodates prime-power ramification and
repeated prime factors in the complementary summand.
-/
namespace OMA.R_OeisA234246_conjecture_6_R2_H2_R1
open Finset Nat

private def rootSet (q c : ℕ) := (range q).filter (fun x => x*(x+1) ≡ c [MOD q])

private theorem root_code {q c b x : ℕ} (pos : 0 < q) (le : b ≤ x)
    (br : b*(b+1) ≡ c [MOD q]) (xr : x*(x+1) ≡ c [MOD q]) :
    let d := q.gcd (x-b)
    let e := q/d
    (x ≡ b [MOD d]) ∧ (x+b+1 ≡ 0 [MOD e]) ∧ d.gcd e ≤ Nat.sqrt (4*c+1) := by
  intro d e
  have factor : x*(x+1)=b*(b+1)+(x-b)*(x+b+1) := by
    obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le le
    rw [ha,Nat.add_sub_cancel_left];ring
  have z := xr.trans br.symm
  rw [factor] at z
  have prod : (x-b)*(x+b+1) ≡ (x-b)*0 [MOD q] := by
    simpa only [Nat.mul_zero] using
      (Nat.ModEq.add_left_cancel' (b*(b+1)) (show b*(b+1)+(x-b)*(x+b+1) ≡ b*(b+1)+0 [MOD q] by simpa using z))
  have ex : x+b+1 ≡ 0 [MOD e] := prod.cancel_left_div_gcd pos
  have dx : x ≡ b [MOD d] := ((Nat.modEq_iff_dvd' le).mpr (Nat.gcd_dvd_right q (x-b))).symm
  refine ⟨dx,ex,?_⟩
  let g := d.gcd e
  have gd : g∣d := Nat.gcd_dvd_left _ _
  have ge : g∣e := Nat.gcd_dvd_right _ _
  have dq : d∣q := Nat.gcd_dvd_left _ _
  have gx := dx.of_dvd gd
  have geq := ex.of_dvd ge
  have gb : 2*b+1 ≡ 0 [MOD g] := by
    calc
      2*b+1 = b+b+1 := by omega
      _ ≡ x+b+1 [MOD g] := (gx.symm.add_right b).add_right 1
      _ ≡ 0 [MOD g] := geq
  have gg : g^2 ∣ q := calc
    g^2 = g*g := by ring
    _ ∣ d*e := Nat.mul_dvd_mul gd ge
    _ = q := Nat.mul_div_cancel' dq
  have bc : b*(b+1) ≡ c [MOD g^2] := br.of_dvd gg
  have g2 : g^2 ∣ (2*b+1)^2 := pow_dvd_pow_of_dvd (Nat.modEq_zero_iff_dvd.mp gb) 2
  have disc : 4*c+1 ≡ 0 [MOD g^2] := by
    calc
      4*c+1 ≡ 4*(b*(b+1))+1 [MOD g^2] := (bc.symm.mul_left 4).add_right 1
      _ = (2*b+1)^2 := by ring
      _ ≡ 0 [MOD g^2] := Nat.modEq_zero_iff_dvd.mpr g2
  apply Nat.le_sqrt.mpr
  simpa [pow_two] using Nat.le_of_dvd (by omega) (Nat.modEq_zero_iff_dvd.mp disc)

/-- An explicit bound for the number of residues solving a shifted pronic
congruence, including even moduli and ramified discriminants. -/
theorem root_count (q c : ℕ) (pos : 0 < q) :
    (rootSet q c).card ≤ q.divisors.card*Nat.sqrt (4*c+1) := by
  classical
  by_cases non : (rootSet q c).Nonempty
  · let b := (rootSet q c).min' non
    have br := (mem_filter.mp ((rootSet q c).min'_mem non)).2
    let d (x : ℕ) := q.gcd (x-b)
    let ell (x : ℕ) := (d x).lcm (q/d x)
    let code (x : ℕ) := (d x,x/(ell x))
    let host := q.divisors ×ˢ range (Nat.sqrt (4*c+1))
    have mem (x : ℕ) (hx : x∈rootSet q c) : code x∈host := by
      obtain ⟨xq,xr⟩ := mem_filter.mp hx
      have less := mem_range.mp xq
      have dd : d x ∣ q := Nat.gcd_dvd_left _ _
      have rem := root_code pos ((rootSet q c).min'_le _ hx) br xr
      have pr : (d x).gcd (q/d x) * (ell x)=q :=
        (Nat.gcd_mul_lcm _ _).trans (Nat.mul_div_cancel' dd)
      have ep : 0 < ell x := by
        by_contra hn
        have zero : ell x=0 := by omega
        have eqz := pr.symm.trans (show (d x).gcd (q/d x)*ell x=0 by rw [zero,Nat.mul_zero])
        omega
      have small : x/(ell x)<(d x).gcd (q/d x) := (Nat.div_lt_iff_lt_mul ep).mpr (less.trans_eq pr.symm)
      exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨dd,by omega⟩,mem_range.mpr (lt_of_lt_of_le small rem.2.2)⟩
    have inj : Set.InjOn code (rootSet q c) := by
      intro x hx y hy heq
      have deq : d x=d y := congrArg Prod.fst heq
      have leq : ell x=ell y := by simp only [ell,deq]
      have quot : x/(ell x)=y/(ell y) := congrArg Prod.snd heq
      have px := root_code pos ((rootSet q c).min'_le _ hx) br (mem_filter.mp hx).2
      have py := root_code pos ((rootSet q c).min'_le _ hy) br (mem_filter.mp hy).2
      change (x ≡ b [MOD d x]) ∧ (x+b+1 ≡ 0 [MOD q/d x]) ∧ _ at px
      change (y ≡ b [MOD d y]) ∧ (y+b+1 ≡ 0 [MOD q/d y]) ∧ _ at py
      rw [←deq] at py
      have first := px.1.trans py.1.symm
      have sec := (px.2.1.trans py.2.1.symm).add_right_cancel' 1
      have sec' := sec.add_right_cancel' b
      have residues : x%(ell x)=y%(ell x) := Nat.mod_lcm first sec'
      rw [←leq] at quot
      have px' := Nat.mod_add_div x (ell x)
      have py' := Nat.mod_add_div y (ell x)
      rw [residues,quot] at px'
      exact px'.symm.trans py'
    have bound := card_le_card_of_injOn code mem inj
    simpa [host] using bound
  · simp [Finset.not_nonempty_iff_eq_empty.mp non]

private def candidates (X c t : ℕ) := (range (Nat.sqrt X+1)).filter (fun m => m*(m+1) ≡ c [MOD t.totient])

/-- Sifting the square index through a prescribed totient modulus. -/
theorem candidate_count (X c t : ℕ) (tp : 0 < t) :
    (candidates X c t).card ≤ (Nat.sqrt X/t.totient+1) * (t.totient.divisors.card*Nat.sqrt (4*c+1)) := by
  let q := t.totient
  have qp : 0 < q := Nat.totient_pos.mpr tp
  let f (m : ℕ) := (m/q,m%q)
  let S := range (Nat.sqrt X/q+1) ×ˢ rootSet q c
  have bound := card_le_card_of_injOn (s := candidates X c t) (t := S) f (by
    intro m hm
    obtain ⟨sz,root⟩ := mem_filter.mp hm
    have small := mem_range.mp sz
    have red := Nat.mod_modEq m q
    have rc := (red.mul (red.add_right 1)).trans root
    exact mem_product.mpr ⟨mem_range.mpr (by exact Nat.lt_succ_of_le (Nat.div_le_div_right (show m ≤ Nat.sqrt X by omega))),
      mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt m qp),rc⟩⟩) (by
    intro m _ n _ eq
    have qeq : m/q=n/q := congrArg Prod.fst eq
    have req : m%q=n%q := congrArg Prod.snd eq
    have mw := Nat.mod_add_div m q
    rw [qeq,req] at mw
    exact mw.symm.trans (Nat.mod_add_div n q))
  calc
    _ ≤ S.card := bound
    _ = (Nat.sqrt X/q+1)*(rootSet q c).card := by simp [S]
    _ ≤ _ := Nat.mul_le_mul_left _ (root_count q c qp)

/-- Reconstruct the odd prime from the square index and the cofactor. The
ratio is the prime itself when it divides the cofactor, and one less otherwise. -/
private def recover (c t m : ℕ) :=
  let v := (m*(m+1)-c)/t.totient
  v+(1-v%2)

theorem recover_prime {c p t m : ℕ} (pp : p.Prime) (odd : 2 < p) (tp : 0 < t)
    (eq : c+(p*t).totient=m*(m+1)) : recover c t m=p := by
  have oddp := pp.odd_of_ne_two (by omega)
  have modp : p%2=1 := Nat.odd_iff.mp oddp
  have ph := Nat.totient_pos.mpr tp
  unfold recover
  by_cases div : p∣t
  · rw [←eq,Nat.add_sub_cancel_left,Nat.totient_mul_of_prime_of_dvd pp div,Nat.mul_div_cancel _ ph]
    change p+(1-p%2)=p
    omega
  · rw [←eq,Nat.add_sub_cancel_left,Nat.totient_mul_of_prime_of_not_dvd pp div,Nat.mul_div_cancel _ ph]
    change p-1+(1-(p-1)%2)=p
    omega

open scoped Classical in
private noncomputable def oddHits (X k P : ℕ) := (range (X+1)).filter (fun n =>
  ∃ p t m : ℕ, p.Prime ∧ 2 < p ∧ P ≤ p ∧ 0 < t ∧ n=k+p*t ∧ k.totient+(p*t).totient=m*(m+1))

/-- Among n ≤ X with prescribed small summand k, count all hits whose
remaining summand has a prime factor at least P and larger than two.
Repeated prime factors are counted by the same formula. -/
theorem count_large_factor (X k P : ℕ) (pos : 0 < P) :
    (oddHits X k P).card ≤ ∑ t ∈ Icc 1 (X/P),
       (Nat.sqrt X/t.totient+1)*(t.totient.divisors.card*Nat.sqrt (4*k.totient+1)) := by
  classical
  let row (t : ℕ) := (candidates X k.totient t).image (fun m => k+recover k.totient t m*t)
  have sub : oddHits X k P ⊆ (Icc 1 (X/P)).biUnion row := by
    intro n hn
    obtain ⟨sz,p,t,m,pr,po,lb,tp,id,eq⟩ := mem_filter.mp hn
    have s1 := mem_range.mp sz
    have tsize : t ≤ X/P := (Nat.le_div_iff_mul_le pos).mpr (by
      have z := Nat.mul_le_mul_right t lb
      rw [Nat.mul_comm t P];omega)
    refine mem_biUnion.mpr ⟨t,mem_Icc.mpr ⟨tp,tsize⟩,mem_image.mpr ⟨m,?_,?_⟩⟩
    · have lt1 := Nat.totient_le k
      have lt2 := Nat.totient_le (p*t)
      have msize : m*m ≤ X := by nlinarith
      have z : t.totient ∣ (p*t).totient := Nat.totient_dvd_of_dvd (dvd_mul_left t p)
      have hm : m*(m+1) ≡ k.totient [MOD t.totient] := by
        rw [←eq]
        simpa using z.modEq_zero_nat.add_left k.totient
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_sqrt.mpr msize)),hm⟩
    · rw [recover_prime pr po tp eq,id]
  calc
    _ ≤ ((Icc 1 (X/P)).biUnion row).card := card_le_card sub
    _ ≤ ∑ t ∈ Icc 1 (X/P), (row t).card := card_biUnion_le
    _ ≤ _ := sum_le_sum (fun t ht => card_image_le.trans (candidate_count _ _ _ (mem_Icc.mp ht).1))

/-- Explicit certificate for the hardest small summand found in the audited
window of 20,000 consecutive integers starting at one trillion. The proof
certifies existence; minimality in that window was tested separately. -/
theorem trillion_witness :
    (4201704:ℕ).totient+(1000000000162-4201704:ℕ).totient=707103*(707103+1) := by
  have l : (4201704:ℕ)=8*(9*(13*4489)) := by decide
  have r : (1000000000162-4201704:ℕ)=2*(135977*3677077) := by decide
  rw [r,l,Nat.totient_mul (by decide : Nat.Coprime 8 (9*(13*4489))),
    Nat.totient_mul (by decide : Nat.Coprime 9 (13*4489)),Nat.totient_mul (by decide : Nat.Coprime 13 4489),
    Nat.totient_mul (by decide : Nat.Coprime 2 (135977*3677077)),
    Nat.totient_mul (by decide : Nat.Coprime 135977 3677077),
    Nat.totient_prime (by norm_num1 : Nat.Prime 135977),Nat.totient_prime (by norm_num1 : Nat.Prime 3677077)]
  rw [show (4489:ℕ)=67^(1+1) by decide,Nat.totient_prime_pow_succ (by norm_num1 : Nat.Prime 67)]
  decide

private def hit (n : ℕ) : Prop := ∃ k, 0 < k ∧ k < n ∧ ∃ m : ℕ,
  k.totient+(n-k).totient=m*(m+1)

private def powerHit (n : ℕ) : Prop := ∃ a k m : ℕ, 0 < k ∧ n=k+2^a ∧
    k.totient+(2^a).totient=m*(m+1)

private def cert (n k t m : ℕ) : Prop :=
  let c := k.totient
  let p := recover c t m
  let v := (m*(m+1)-c)/t.totient
  0 < k ∧ 0 < t ∧ m∈candidates n c t ∧ c ≤ m*(m+1) ∧
    p.Prime ∧ 2 < p ∧ n=k+p*t ∧ (p∣t ↔ v%2=1)

private theorem factor_or_power (y : ℕ) (pos : 0 < y) :
    (∃ a : ℕ, y=2^a) ∨ ∃ p t, p.Prime ∧ 2 < p ∧ 0 < t ∧ y=p*t := by
  induction y using Nat.strong_induction_on with
  | h y ih =>
    by_cases one : y=1
    · exact Or.inl ⟨0,by simp [one]⟩
    let p := y.minFac
    have pp : p.Prime := Nat.minFac_prime one
    obtain ⟨t,eq⟩ := Nat.minFac_dvd y
    have tp : 0 < t := by
      by_contra hn
      have tz : t=0 := by omega
      simp [tz] at eq
      omega
    by_cases two : p=2
    · have eq2 : y=2*t := two ▸ eq
      rcases ih t (by omega) tp with ⟨a,ha⟩|⟨q,h,qp,large,hp,qt⟩
      · exact Or.inl ⟨a+1,by rw [eq2,ha,pow_succ];ring⟩
      · exact Or.inr ⟨q,2*h,qp,large,by omega,by rw [eq2,qt];ring⟩
    · exact Or.inr ⟨p,t,pp,lt_of_le_of_ne pp.two_le (Ne.symm two),tp,eq⟩

private theorem certify {n k p t m : ℕ} (kp : 0 < k) (tp : 0 < t) (pr : p.Prime) (po : 2 < p)
    (nEq : n=k+p*t) (eq : k.totient+(p*t).totient=m*(m+1)) : cert n k t m := by
  dsimp only [cert]
  rw [recover_prime pr po tp eq]
  have ph := Nat.totient_pos.mpr tp
  refine ⟨kp,tp,?_,by omega,pr,po,nEq,?_⟩
  · have h1 := Nat.totient_le k
    have h2 := Nat.totient_le (p*t)
    have ms : m*m ≤ n := by nlinarith
    have d : t.totient ∣ (p*t).totient := Nat.totient_dvd_of_dvd (dvd_mul_left t p)
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_sqrt.mpr ms)),
      by rw [←eq];simpa using d.modEq_zero_nat.add_left k.totient⟩
  · rw [←eq,Nat.add_sub_cancel_left]
    have parity := Nat.odd_iff.mp (pr.odd_of_ne_two (by omega))
    by_cases dv : p∣t
    · rw [Nat.totient_mul_of_prime_of_dvd pr dv,Nat.mul_div_cancel _ ph];simp [dv,parity]
    · rw [Nat.totient_mul_of_prime_of_not_dvd pr dv,Nat.mul_div_cancel _ ph]
      simp [dv,show (p-1)%2 ≠ 1 by omega]

private theorem hit_of_cert {n k t m : ℕ} (h : cert n k t m) : hit n := by
  rcases h with ⟨kp,tp,idx,le,pr,odd,eq,branch⟩
  let c := k.totient
  let v := (m*(m+1)-c)/t.totient
  let p := recover c t m
  change p.Prime at pr
  change 2 < p at odd
  have size : k < n := by
    have non := Nat.mul_pos pr.pos tp
    change n=k+p*t at eq
    omega
  refine ⟨k,kp,size,m,?_⟩
  have dv : t.totient ∣ m*(m+1)-c := (Nat.modEq_iff_dvd' le).mp (mem_filter.mp idx).2.symm
  have mult : v*t.totient=m*(m+1)-c := Nat.div_mul_cancel dv
  have pt : p=v+(1-v%2) := rfl
  have nk : n-k=p*t := by change n=k+p*t at eq;omega
  rw [nk]
  change c+(p*t).totient=m*(m+1)
  by_cases d : p∣t
  · have vo : v%2=1 := branch.mp d
    have pv : p=v := by omega
    rw [Nat.totient_mul_of_prime_of_dvd pr d,pv,mult]
    dsimp only [c] at *;omega
  · have vo : v%2≠1 := fun z => d (branch.mpr z)
    have pv : p-1=v := by omega
    rw [Nat.totient_mul_of_prime_of_not_dvd pr d,pv,mult]
    dsimp only [c] at *;omega

theorem sieve_iff (n : ℕ) : hit n ↔ powerHit n ∨ ∃ k t m, cert n k t m := by
  constructor
  · rintro ⟨k,kp,kn,m,eq⟩
    rcases factor_or_power (n-k) (by omega) with ⟨a,ea⟩|⟨p,t,pr,po,tp,et⟩
    · exact Or.inl ⟨a,k,m,kp,by omega,by rw [←ea];exact eq⟩
    · exact Or.inr ⟨k,t,m,certify kp tp pr po (by omega) (by rw [←et];exact eq)⟩
  · rintro (⟨a,k,m,kp,eq,pr⟩ | ⟨k,t,m,h⟩)
    · have hp : 0 < 2^a := pow_pos (by decide) _
      exact ⟨k,kp,by omega,m,by rw [eq,Nat.add_sub_cancel_left];exact pr⟩
    · exact hit_of_cert h

/-- After removal of the power-of-two cases, search square indices in the
permitted congruence classes of a cofactor. Each index determines at most
one odd prime, even if it is a repeated factor. -/
def H1 : Prop := ∀ n : ℕ, 100 < n → ¬powerHit n → ∃ k t m, cert n k t m

/-- Soundness of the bounded cofactor search, including its separate
power-of-two branch. -/
def H2 : Prop := ∀ n : ℕ, (powerHit n ∨ ∃ k t m, cert n k t m) → hit n

theorem finite_bridge : H2 := fun n => (sieve_iff n).mpr

theorem sieve_of_original (w : OMA.R_OeisA234246_conjecture_6_R2.H2) : H1 :=
  fun n hn miss => ((sieve_iff n).mp (w n hn)).resolve_left miss

theorem main : H1 → H2 → OMA.R_OeisA234246_conjecture_6_R2.H2 := by
  intro search combine n hn
  apply combine n
  by_cases yes : powerHit n
  · exact Or.inl yes
  · exact Or.inr (search n hn yes)

end OMA.R_OeisA234246_conjecture_6_R2_H2_R1

