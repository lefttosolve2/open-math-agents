import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1_H1_R1_H2_R2_H4_R1
-- Credit: @RGerhardt-Pressmind

/-! The odd source determines the exponents and record of the 991 branch. Its valuations constrain the low primes. Removing the distinguished factors explicitly from both source equations gives the reduced balances and the remaining 257 budget. -/

namespace OMA.Weight257Companion991
open Finset

def q3 : Finset (ℕ×ℕ) :=
  {(0,1),(5,19),(11,1783),(10,991),(16,19*1783),(15,19*991),(21,1783*991),(26,33572107)}

def q4 (V : Finset ℕ) (p : ℕ) : ℕ := ∑r∈V,(r+1).factorization p

def q5 (V : Finset ℕ) : ℕ := 5*q4 V 19+10*q4 V 991+11*q4 V 1783

def q23 (V : Finset ℕ) : ℕ×ℕ :=
  (26-q5 V,33572107/(19^q4 V 19*991^q4 V 991*1783^q4 V 1783))

def q33 (V : Finset ℕ) : ℕ := Nat.log 257 (2^(q4 V 2+q5 V+1))

abbrev z2 (j e : ℕ) (V : Finset ℕ) (w : ℕ×ℕ) : Prop :=
    (257^e+1)*2^(26-w.1)*(∏r∈V,(r+1)) =
      2^((257^j).log2+1)*257^(e-j)*(33572107/w.2)*(∏r∈V,r)

private theorem q42 {w : ℕ×ℕ} (wr : w∈q3) :
    let G := 33572107/w.2
    0<G ∧ G.factorization 2=0 ∧ G.factorization 257=0 ∧
    26-w.1=5*G.factorization 19+10*G.factorization 991+11*G.factorization 1783 ∧
    w.1=26-(5*G.factorization 19+10*G.factorization 991+11*G.factorization 1783) ∧
    w.2=33572107/(19^G.factorization 19*991^G.factorization 991*1783^G.factorization 1783) := by
  revert w
  decide +kernel

private theorem q34 (e : ℕ) : (257^e+1).factorization 2=1 := by
  have mod4 : 257^e %4=1 := by simpa [Nat.ModEq] using (show 257 ≡ 1 [MOD 4] by decide).pow e
  let z := 257^e/4
  have split : 257^e+1=2*(2*z+1) := by dsimp [z]; omega
  rw [split,Nat.factorization_mul (by decide) (by positivity),Finsupp.add_apply,
    Nat.prime_two.factorization_self,Nat.factorization_eq_zero_of_not_dvd (show ¬2∣2*z+1 by omega)]

private theorem q40 {e q : ℕ} (ev : Even e) (hq : q∈({19,991,1783}:Finset ℕ)) :
    (257^e+1).factorization q=0 := by
  have table : ∀t:Fin q,(t.val*t.val+1)%q≠0 := by
    simp only [mem_insert,mem_singleton] at hq
    rcases hq with rfl|rfl|rfl <;> decide +kernel
  apply Nat.factorization_eq_zero_of_not_dvd
  intro bad
  obtain ⟨m,hm⟩ := ev
  rw [hm,pow_add,Nat.dvd_iff_mod_eq_zero] at bad
  have p : 0<q := by simp only [mem_insert,mem_singleton] at hq; omega
  exact table ⟨(257^m)%q,Nat.mod_lt _ p⟩
    (Eq.trans (((Nat.mod_modEq (257^m) q).mul (Nat.mod_modEq _ _)).add_right 1) bad)

private theorem q24 {j e q : ℕ} {V : Finset ℕ} {w : ℕ×ℕ}
    (pr : ∀r∈V,r.Prime ∧ 607≤r ∧ r≠991 ∧ r≠1783)
    (wr : w∈q3) (eq : z2 j e V w) (qp : q.Prime) (offQ : q∉V) :
    (257^e+1).factorization q + (2^(26-w.1)).factorization q + q4 V q =
    (2^((257^j).log2+1)).factorization q + (257^(e-j)).factorization q + (33572107/w.2).factorization q := by
  have nz (r : ℕ) (h : r∈V) := (pr r h).1.ne_zero
  have pl (r : ℕ) (_ : r∈V) : r+1≠0 := by omega
  have off (r : ℕ) (h : r∈V) : r.factorization q=0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro dvd
    have same := (Nat.prime_dvd_prime_iff_eq qp (pr r h).1).mp dvd
    exact offQ (same.symm ▸ h)
  have gn : 33572107/w.2≠0 := (q42 wr).1.ne'
  have v := congrArg (fun n:ℕ => n.factorization q) eq
  change (((257^e+1)*2^(26-w.1))*(∏r∈V,(r+1))).factorization q =
     (((2^((257^j).log2+1)*257^(e-j))*(33572107/w.2))*(∏r∈V,r)).factorization q at v
  rw [Nat.factorization_mul (by positivity) (prod_ne_zero_iff.mpr pl),Finsupp.add_apply,
    Nat.factorization_mul (by positivity) (by positivity),Finsupp.add_apply,Nat.factorization_prod_apply pl,
    Nat.factorization_mul (Nat.mul_ne_zero (by positivity) gn) (prod_ne_zero_iff.mpr nz),Finsupp.add_apply,
    Nat.factorization_mul (by positivity) gn,Finsupp.add_apply,
    Nat.factorization_mul (by positivity) (by positivity),Finsupp.add_apply,
    Nat.factorization_prod_apply nz,sum_eq_zero off,add_zero] at v
  exact v

private theorem q17 {p b : ℕ} (pp : p.Prime) (off : ¬p∣b) (n : ℕ) : (b^n).factorization p=0 :=
  Nat.factorization_eq_zero_of_not_dvd (fun h => off (pp.dvd_of_dvd_pow h))

private theorem q35 (j : ℕ) : Nat.log 257 (2^((257^j).log2+1))=j := by
  rw [Nat.log2_eq_log_two]
  have hp : 0<257^j := by positivity
  have lo := Nat.pow_log_le_self 2 hp.ne'
  have hi := Nat.lt_pow_succ_log_self (by decide : 1<2) (257^j)
  apply Nat.log_eq_of_pow_le_of_lt_pow hi.le
  rw [pow_succ 2,pow_succ 257]
  omega

private theorem q22 {j e q : ℕ} {V : Finset ℕ} {w : ℕ×ℕ} (ev : Even e)
    (pr : ∀r∈V,r.Prime ∧ 607≤r ∧ r≠991 ∧ r≠1783) (wr : w∈q3) (eq : z2 j e V w)
    (qs : q∈({19,991,1783}:Finset ℕ)) : q4 V q=(33572107/w.2).factorization q := by
  have data : q.Prime ∧ ¬q∣2 ∧ ¬q∣257 := by
    simp only [mem_insert,mem_singleton] at qs
    rcases qs with rfl|rfl|rfl <;> decide +kernel
  obtain ⟨qp,off2,off257⟩ := data
  have missing : q∉V := by
    intro m
    obtain ⟨_,floor,h991,h1783⟩ := pr q m
    simp only [mem_insert,mem_singleton] at qs
    omega
  have v := q24 pr wr eq qp missing
  rw [q40 ev qs,q17 qp off2,q17 qp off2,q17 qp off257] at v
  omega

/- Each of the three end primes occurs exactly once among the shifted elements of V
precisely when its factor is absent from the binary record. -/
theorem q7 {j e q : ℕ} {V : Finset ℕ} {w : ℕ×ℕ} (ev : Even e)
    (pr : ∀r∈V,r.Prime ∧ 607≤r ∧ r≠991 ∧ r≠1783) (wr : w∈q3) (eq : z2 j e V w)
    (qs : q∈({19,991,1783}:Finset ℕ)) : q4 V q = (if q∣w.2 then 0 else 1) := by
  have tab : ∀w∈q3,∀q∈({19,991,1783}:Finset ℕ),
      (33572107/w.2).factorization q = (if q∣w.2 then 0 else 1) := by decide +kernel
  exact (q22 ev pr wr eq qs).trans (tab w wr q qs)

/- Reconstruction from V uses only the odd source equation. The first coordinate of w is
the complement of the three charges 5, 10, 11; the two exponents are explicit functions of V. -/
theorem q25 {j e : ℕ} {V : Finset ℕ} {w : ℕ×ℕ} (ev : Even e) (ep : 0<e) (je : j≤e)
    (pr : ∀r∈V,r.Prime ∧ 607≤r ∧ r≠991 ∧ r≠1783) (wr : w∈q3) (eq : z2 j e V w) :
    w=q23 V ∧ (257^j).log2=q4 V 2+q5 V ∧ j=q33 V ∧ e=q33 V+q4 V 257 := by
  have h (q : ℕ) := @q22 j e q V w ev pr wr eq
  have n := q42 wr
  obtain ⟨_,g2,g257,gcost,wu,wv⟩ := n
  have c : q5 V=26-w.1 := by
    rw [q5,h 19 (by decide),h 991 (by decide),h 1783 (by decide),←gcost]
  have wval : w=q23 V := by
    apply Prod.ext
    · simpa only [q23,q5,h 19 (by decide),h 991 (by decide),h 1783 (by decide)] using wu
    · simpa only [q23,h 19 (by decide),h 991 (by decide),h 1783 (by decide)] using wv
  have v2 := q24 pr wr eq Nat.prime_two (fun h => by have := (pr _ h).2.1; omega)
  rw [q34,Nat.factorization_pow_self Nat.prime_two,Nat.factorization_pow_self Nat.prime_two,
    q17 Nat.prime_two (by decide),g2] at v2
  have d : (257^j).log2=q4 V 2+q5 V := by omega
  have ji : j=q33 V := by unfold q33; rw [←d,q35]
  have v257 := q24 pr wr eq (by norm_num : Nat.Prime 257) (fun h => by have := (pr _ h).2.1; omega)
  have seed : (257^e+1).factorization 257=0 := Nat.factorization_eq_zero_of_not_dvd
    (fun bad => (by decide : ¬257∣1) ((Nat.dvd_add_right (dvd_pow_self 257 ep.ne')).mp bad))
  rw [seed,q17 (by norm_num : Nat.Prime 257) (by decide),q17 (by norm_num : Nat.Prime 257) (by decide),
      Nat.factorization_pow_self (by norm_num : Nat.Prime 257),g257] at v257
  exact ⟨wval,d,ji,by omega⟩

end OMA.Weight257Companion991

namespace OMA.Weight257Companion991
open Finset

abbrev q6 (V : Finset ℕ) := ∀r∈V,607≤r ∧ r.Prime ∧ ¬3∣r+1 ∧ ¬5∣r+1 ∧ ¬7∣r+1

private theorem q41 {j e p : ℕ} {V : Finset ℕ} {w : ℕ×ℕ}
    (ok : q6 V) (wr : w∈q3) (eq : z2 j e V w)
    (pp : p.Prime) (off : ¬p∣2*257*33572107)
    (dv : p∣(257^e+1)*2^(26-w.1)*(∏r∈V,(r+1))) : p∈V := by
  have gr : 33572107/w.2∣33572107 := by
    have h : ∀w∈q3,33572107/w.2∣33572107 := by decide +kernel
    exact h w wr
  rw [eq] at dv
  rcases (pp.dvd_mul).mp dv with dv|dp
  · rcases (pp.dvd_mul).mp dv with dv|dg
    · rcases (pp.dvd_mul).mp dv with db|dz
      · exact (off ((pp.dvd_of_dvd_pow db).trans (by decide : 2∣2*257*33572107))).elim
      · exact (off ((pp.dvd_of_dvd_pow dz).trans (by decide : 257∣2*257*33572107))).elim
    · exact (off ((dg.trans gr).trans (by decide : 33572107∣2*257*33572107))).elim
  · obtain ⟨r,mem,dr⟩ := (Prime.dvd_finsetProd_iff pp.prime _).mp dp
    exact (Nat.prime_dvd_prime_iff_eq pp (ok r mem).2.1).mp dr ▸ mem

theorem q30 {j e p c : ℕ} {V : Finset ℕ} {w : ℕ×ℕ}
    (ok : q6 V) (wr : w∈q3) (eq : z2 j e V w)
    (cp : c.Prime) (off : ¬c∣2*257*33572107) (pm : p∈V) (dv : c∣p+1) : c∈V :=
  q41 ok wr eq cp off ((dv.trans (dvd_prod_of_mem (fun x=>x+1) pm)).mul_left _)

end OMA.Weight257Companion991

/- The odd companion has a separate exact budget for every ordinary prime. -/
namespace OMA.Weight257Companion991
open Finset

abbrev q10 (V : Finset ℕ) := ∀r∈V,r.Prime ∧ 607≤r ∧ r≠991 ∧ r≠1783

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1000000 in
private theorem q18 {p b : ℕ} (pp : p.Prime) (off : ¬p∣b) (n : ℕ) : (b^n).factorization p=0 :=
  Nat.factorization_eq_zero_of_not_dvd (fun h => off (pp.dvd_of_dvd_pow h))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1000000 in
theorem q26 {j e q : ℕ} {V : Finset ℕ} {w : ℕ×ℕ}
    (pr : ∀r∈V,r.Prime) (wr : w∈q3) (eq : z2 j e V w)
    (qp : q.Prime) (q2 : ¬q∣2) (qz : ¬q∣257) :
    (257^e+1).factorization q+q4 V q =
      (33572107/w.2).factorization q + (if q∈V then 1 else 0) := by
  have gn : 33572107/w.2≠0 := by
    have tab : ∀w∈q3,33572107/w.2≠0 := by decide +kernel
    exact tab _ wr
  have nz (r : ℕ) (h : r∈V) := (pr r h).ne_zero
  have nz' (r : ℕ) (_ : r∈V) : r+1≠0 := by omega
  have sum : (∑r∈V,r.factorization q)=if q∈V then 1 else 0 := by
    calc _ = ∑r∈V,if r=q then 1 else 0 := by
           apply sum_congr rfl
           intro r hr
           by_cases rq : r=q
           · simp [rq,qp.factorization_self]
           · simp only [if_neg rq]
             exact Nat.factorization_eq_zero_of_not_dvd fun h => rq ((Nat.prime_dvd_prime_iff_eq qp (pr r hr)).mp h).symm
         _ = _ := by simp
  have v := congrArg (fun n:ℕ => n.factorization q) eq
  change (((257^e+1)*2^(26-w.1))*(∏r∈V,(r+1))).factorization q =
     (((2^((257^j).log2+1)*257^(e-j))*(33572107/w.2))*(∏r∈V,r)).factorization q at v
  rw [Nat.factorization_mul (by positivity) (prod_ne_zero_iff.mpr nz'),Finsupp.add_apply,
    Nat.factorization_mul (by positivity) (by positivity),Finsupp.add_apply,Nat.factorization_prod_apply nz',
    Nat.factorization_mul (Nat.mul_ne_zero (by positivity) gn) (prod_ne_zero_iff.mpr nz),Finsupp.add_apply,
    Nat.factorization_mul (by positivity) gn,Finsupp.add_apply,
    Nat.factorization_mul (by positivity) (by positivity),Finsupp.add_apply,
    Nat.factorization_prod_apply nz,sum] at v
  rw [q18 qp q2,q18 qp q2,q18 qp qz] at v
  simpa only [q4,Nat.add_zero,Nat.zero_add] using v

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1000000 in
theorem q29 {e q : ℕ} (ev : Even e) (qp : q.Prime) (res : q%4=3) :
    ¬q∣257^e+1 := by
  let : Fact q.Prime := ⟨qp⟩
  obtain ⟨k,hk⟩ := ev
  intro h
  have z := (ZMod.natCast_eq_zero_iff (257^e+1) q).mpr h
  rw [hk,pow_add] at z
  push_cast at z
  exact (ZMod.mod_four_ne_three_of_sq_eq_neg_one (y:=(257:ZMod q)^k)
    (by rw [pow_two]; exact eq_neg_of_add_eq_zero_left z)) res

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1000000 in
private theorem q12 {V : Finset ℕ} {q : ℕ} (qp : q.Prime) (cost : q4 V q=1) :
    ∃!p, p∈V ∧ q∣p+1 := by
  have some : ∃p∈V,0<(p+1).factorization q := by
    by_contra! none
    have z : q4 V q=0 := sum_eq_zero (fun p hp => by have := none p hp; omega)
    omega
  obtain ⟨p,hp,large⟩ := some
  have part := sum_erase_add V (fun p:ℕ => (p+1).factorization q) hp
  change _ = q4 V q at part
  have empty : (∑r∈V.erase p,(r+1).factorization q)=0 := by omega
  refine ⟨p,⟨hp,Nat.dvd_of_factorization_pos large.ne'⟩,?_⟩
  rintro r ⟨hr,dv⟩
  by_contra neq
  have n := Finset.sum_eq_zero_iff.mp empty r (mem_erase.mpr ⟨neq,hr⟩)
  have := qp.factorization_pos_of_dvd (by omega : r+1≠0) dv
  omega

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1000000 in
theorem q11 {j e q : ℕ} {V : Finset ℕ} {w : ℕ×ℕ}
    (pr : ∀r∈V,r.Prime) (wr : w∈q3) (eq : z2 j e V w) (ev : Even e)
    (mem : q∈V) (off : ¬q∣2*257*33572107) (res : q%4=3) :
    ∃!p, p∈V ∧ q∣p+1 := by
  have qp := pr q mem
  have h := q26 pr wr eq qp
    (fun d => off (d.trans (by decide : 2∣2*257*33572107)))
    (fun d => off (d.trans (by decide : 257∣2*257*33572107)))
  have gdvd : ∀w∈q3,33572107/w.2∣33572107 := by decide +kernel
  have g : ¬q∣33572107/w.2 := fun d => off ((d.trans (gdvd _ wr)).trans (by decide))
  rw [if_pos mem,Nat.factorization_eq_zero_of_not_dvd g,
    Nat.factorization_eq_zero_of_not_dvd (q29 ev qp res)] at h
  exact q12 qp (by omega)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1000000 in
theorem q37 {j e : ℕ} {V : Finset ℕ} {w : ℕ×ℕ} (ev : Even e)
    (pr : q10 V) (wr : w∈q3) (eq : z2 j e V w) (mem : 7927∈V) :
    ¬991∣w.2 ∧ ∀r∈V, 991∣r+1 ↔ r=7927 := by
  have h := q7 ev pr wr eq (q:=991) (by decide)
  have p := single_le_sum (s:=V) (f:=fun n:ℕ => (n+1).factorization 991)
    (fun r _ => Nat.zero_le _) mem
  change (7927+1 : ℕ).factorization 991≤q4 V 991 at p
  rw [show (7927+1 : ℕ).factorization 991=1 by decide +kernel] at p
  have no : ¬991∣w.2 := by intro yes; rw [if_pos yes] at h; omega
  rw [if_neg no] at h
  obtain ⟨s,_,only⟩ := q12 (by decide : Nat.Prime 991) h
  refine ⟨no,?_⟩
  intro r mr
  constructor
  · intro dv
    exact (only r ⟨mr,dv⟩).trans (only _ ⟨mem,by decide⟩).symm
  · rintro rfl
    decide

end OMA.Weight257Companion991

/- When 7927 is present in either residual component, exactly that component contains the uniquely available 991 edge. -/
namespace OMA.Weight257Companion991
open Finset

abbrev q43 (j a : ℕ) (U : Finset ℕ) (w : ℕ×ℕ) : Prop :=
  (2^a+1)*2^w.1*(∏p∈U,(p+1))=2^(a-(257^j:ℕ).log2)*257^j*w.2*(∏p∈U,p)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1000000 in
private theorem q36 {j a : ℕ} {U : Finset ℕ} {w : ℕ×ℕ}
    (pr : ∀r∈U,r.Prime) (off : 991∉U) (wr : w∈q3) (eq : q43 j a U w) :
    q4 U 991 ≤ (if 991∣w.2 then 1 else 0) := by
  have qp : Nat.Prime 991 := by decide +kernel
  have tab : ∀w∈q3,0<w.2 ∧ w.2.factorization 991=if 991∣w.2 then 1 else 0 := by decide +kernel
  have npos (p : ℕ) (m : p∈U) := (pr p m).ne_zero
  have spos (p : ℕ) (_ : p∈U) : p+1≠0 := by omega
  have v := congrArg (fun n:ℕ => n.factorization 991) eq
  have s0 : (∑r∈U,r.factorization 991)=0 := sum_eq_zero (fun r m =>
    Nat.factorization_eq_zero_of_not_dvd fun dv => off (((Nat.prime_dvd_prime_iff_eq qp (pr r m)).mp dv).symm ▸ m))
  have noz {b:ℕ} (hb : ¬991∣b) (n:ℕ) : (b^n).factorization 991=0 :=
    Nat.factorization_eq_zero_of_not_dvd fun dv => hb (qp.dvd_of_dvd_pow dv)
  have ok := tab _ wr
  change (((2^a+1)*2^w.1)*(∏p∈U,(p+1))).factorization 991 =
    (((2^(a-(257^j:ℕ).log2)*257^j)*w.2)*(∏p∈U,p)).factorization 991 at v
  rw [Nat.factorization_mul (by positivity) (prod_ne_zero_iff.mpr spos),Finsupp.add_apply,
    Nat.factorization_mul (by positivity) (by positivity),Finsupp.add_apply,Nat.factorization_prod_apply spos,
    Nat.factorization_mul (Nat.mul_ne_zero (by positivity) ok.1.ne') (prod_ne_zero_iff.mpr npos),Finsupp.add_apply,
    Nat.factorization_mul (by positivity) ok.1.ne',Finsupp.add_apply,
    Nat.factorization_mul (by positivity) (by positivity),Finsupp.add_apply,Nat.factorization_prod_apply npos,s0,
    noz (b:=2) (by decide),noz (b:=2) (by decide),noz (b:=257) (by decide),ok.2] at v
  change (∑r∈U,(r+1).factorization 991)≤_
  omega

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1000000 in
private theorem q38 {S : Finset ℕ} (m : 7927∈S) (cap : q4 S 991≤1) :
    ∀r∈S,991∣r+1 ↔ r=7927 := by
  have rem := sum_erase_add S (fun r:ℕ => (r+1).factorization 991) m
  change _ = q4 S 991 at rem
  rw [show (7927+1:ℕ).factorization 991=1 by decide +kernel] at rem
  have zero : (∑r∈S.erase 7927,(r+1).factorization 991)=0 := by omega
  intro r mr
  constructor
  · intro dv
    by_contra ne
    have na := sum_eq_zero_iff.mp zero r (mem_erase.mpr ⟨ne,mr⟩)
    have := (by decide : Nat.Prime 991).factorization_pos_of_dvd (by omega : r+1≠0) dv
    omega
  · rintro rfl
    decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1000000 in
theorem q27 {j e a : ℕ} {V U : Finset ℕ} {w : ℕ×ℕ} (ev : Even e)
    (pr : q10 V) (pu : ∀r∈U,r.Prime) (off : 991∉U) (wr : w∈q3)
    (eq : z2 j e V w) (bin : q43 j a U w) (has : 7927∈U∪V) :
    (7927∈U ↔ 991∣w.2) ∧ (7927∈V ↔ ¬991∣w.2) ∧
    (∀r∈U∪V,991∣r+1 ↔ r=7927) := by
  have b := q36 pu off wr bin
  have o := q7 ev pr wr eq (q:=991) (by decide)
  have upper {S : Finset ℕ} {p : ℕ} (m : p∈S) (dv : 991∣p+1) : 0<q4 S 991 := by
    have le := single_le_sum (s:=S) (f:=fun n:ℕ => (n+1).factorization 991) (fun _ _ => Nat.zero_le _) m
    have pos := (by decide : Nat.Prime 991).factorization_pos_of_dvd (by omega : p+1≠0) dv
    exact pos.trans_le le
  have bu (m : 7927∈U) : 991∣w.2 := by
    by_contra n
    rw [if_neg n] at b
    have := upper m (by decide)
    omega
  have ov (m : 7927∈V) : ¬991∣w.2 := (q37 ev pr wr eq m).1
  have side := mem_union.mp has
  refine ⟨⟨bu,fun dv => side.resolve_right (fun m => ov m dv)⟩,
    ⟨ov,fun nd => side.resolve_left (fun m => nd (bu m))⟩,?_⟩
  intro r mr
  constructor
  · intro dv
    rcases side with mu|mv
    · have w1 := bu mu
      rw [if_pos w1] at b o
      exact (mem_union.mp mr).elim (fun m => ((q38 mu b) _ m).mp dv)
        (fun m => by have := upper m dv; omega)
    · have w0 := ov mv
      rw [if_neg w0] at b o
      exact (mem_union.mp mr).elim (fun m => by have := upper m dv; omega)
        (fun m => ((q38 mv o.le) _ m).mp dv)
  · rintro rfl
    decide

end OMA.Weight257Companion991

/- Forced incoming edges at 7927 use the exact 19-budget and four successive sparse coefficient windows. -/
namespace OMA.Weight257Companion991
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_mul_le)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 8000000 in
private theorem q39 {F K : List ℕ} {limit : ℕ}
    (one : 1∈K) (closed : ∀t∈K,∀d∈F,d*t<limit → d*t∈K) {k : ℕ}
    (pos : 0<k) (bound : k<limit) (factors : ∀d : ℕ,d.Prime → d∣k → d∈F) : k∈K := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases eq : k=1
    · simpa [eq] using one
    let d := k.minFac
    have dp : d.Prime := Nat.minFac_prime eq
    have dv : d∣k := Nat.minFac_dvd _
    let t := k/d
    have rep : d*t=k := by dsimp [t]; rw [Nat.mul_comm,Nat.div_mul_cancel dv]
    have lower : 0<t := Nat.div_pos (Nat.le_of_dvd pos dv) dp.pos
    have smaller : t<k := Nat.div_lt_self pos dp.one_lt
    have td : t∣k := ⟨d,by rw [Nat.mul_comm,rep]⟩
    have inK := ih t smaller lower (by omega) (fun r pr h => factors r pr (h.trans td))
    have res := closed t inK d (factors d dp dv) (rep ▸ bound)
    rwa [rep] at res

private def fI : List ℕ := [2, 19, 257, 991, 1783]
private def kI : List ℕ := [1, 2, 4, 8, 16, 19, 32, 38, 64, 76, 128, 152, 256, 257, 304, 361, 512, 514, 608, 722, 991, 1024, 1028, 1216, 1444, 1783, 1982, 2048, 2056, 2432, 2888, 3566, 3964, 4096]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 8000000 in
private theorem q48 {t : ℕ} (pos : 0<t) (bound : t<4112) (fac : ∀q : ℕ,q.Prime → q∣t → q∈fI) : t∈kI :=
  q39 (F:=fI) (by decide +kernel) (by decide +kernel) pos bound fac

private def fII : List ℕ := [2, 19, 257, 991, 1783]
private def kII : List ℕ := [1, 2, 4, 8, 16, 19, 32, 38, 64, 76, 128, 152, 256, 257, 304, 361, 512, 514, 608, 722, 991, 1024, 1028, 1216, 1444, 1783, 1982, 2048, 2056, 2432, 2888, 3566, 3964, 4096, 4112, 4864, 4883, 5776, 6859, 7132, 7928, 8192]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 8000000 in
private theorem q46 {t : ℕ} (pos : 0<t) (bound : t<8193) (fac : ∀q : ℕ,q.Prime → q∣t → q∈fII) : t∈kII :=
  q39 (F:=fII) (by decide +kernel) (by decide +kernel) pos bound fac

private def q49 : List ℕ := [2, 19, 257, 991, 1783, 4111, 7927, 8191]
private def q50 : List ℕ := [1, 2, 4, 8, 16, 19, 32, 38, 64, 76, 128, 152, 256, 257, 304, 361, 512, 514, 608, 722, 991, 1024, 1028, 1216, 1444, 1783, 1982, 2048, 2056, 2432, 2888, 3566, 3964, 4096, 4111, 4112, 4864, 4883, 5776, 6859, 7132, 7927, 7928, 8191, 8192, 8222, 8224, 9728, 9766, 11552, 13718, 14264, 15854, 15856, 16382]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 8000000 in
private theorem q44 {t : ℕ} (pos : 0<t) (bound : t<16384) (fac : ∀q : ℕ,q.Prime → q∣t → q∈q49) : t∈q50 :=
  q39 (F:=q49) (by decide +kernel) (by decide +kernel) pos bound fac

private def fIV : List ℕ := [2, 19, 257, 991, 1783, 4111, 7927, 8191, 8221, 16381]
private def kIV : List ℕ := [1, 2, 4, 8, 16, 19, 32, 38, 64, 76, 128, 152, 256, 257, 304, 361, 512, 514, 608, 722, 991, 1024, 1028, 1216, 1444, 1783, 1982, 2048, 2056, 2432, 2888, 3566, 3964, 4096, 4111, 4112, 4864, 4883, 5776, 6859, 7132, 7927, 7928, 8191, 8192, 8221, 8222, 8224, 9728, 9766, 11552, 13718, 14264, 15854, 15856, 16381, 16382]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 8000000 in
private theorem q47 {t : ℕ} (pos : 0<t) (bound : t<16383) (fac : ∀q : ℕ,q.Prime → q∣t → q∈fIV) : t∈kIV :=
  q39 (F:=fIV) (by decide +kernel) (by decide +kernel) pos bound fac

set_option maxRecDepth 64000 in
set_option maxHeartbeats 8000000 in
private theorem q8 {j e r q : ℕ} {V : Finset ℕ} {w : ℕ×ℕ} (ok : q6 V)
    (wr : w∈q3) (eq : z2 j e V w) (m : r∈V) (qp : q.Prime) (dv : q∣r+1) :
    q∈fI ∨ (q∈V ∧ 2*q≤r+1) := by
  by_cases h : q∈fI
  · exact Or.inl h
  have off : ¬q∣2*257*33572107 := by
    intro dv
    rw [show 2*257*33572107=2*257*19*991*1783 by decide] at dv
    rcases qp.dvd_mul.mp dv with v|v
    · rcases qp.dvd_mul.mp v with v|v
      · rcases qp.dvd_mul.mp v with v|v
        · rcases qp.dvd_mul.mp v with v|v
          · exact h (((Nat.prime_dvd_prime_iff_eq qp (by decide : Nat.Prime 2)).mp v) ▸ (by decide))
          · exact h (((Nat.prime_dvd_prime_iff_eq qp (by decide : Nat.Prime 257)).mp v) ▸ (by decide))
        · exact h (((Nat.prime_dvd_prime_iff_eq qp (by decide : Nat.Prime 19)).mp v) ▸ (by decide))
      · exact h (((Nat.prime_dvd_prime_iff_eq qp (by decide : Nat.Prime 991)).mp v) ▸ (by decide))
    · exact h (((Nat.prime_dvd_prime_iff_eq qp (by decide : Nat.Prime 1783)).mp v) ▸ (by decide))
  have rp := ok r m
  exact Or.inr ⟨q30 ok wr eq qp off m dv,two_mul_le qp (fun z => h (z ▸ (by decide)))
    rp.2.1 (by have := rp.1; omega) dv⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 8000000 in
theorem q19 {j e : ℕ} {V : Finset ℕ} {w : ℕ×ℕ}
    (ev : Even e) (pr : q10 V) (wr : w∈q3) (eq : z2 j e V w) (p : ℕ) (hm : p∈V) :
    ¬19^2∣p+1 := by
  have h := q7 ev pr wr eq (q:=19) (by decide)
  have cap : q4 V 19≤1 := h ▸ (by split <;> decide)
  have le := single_le_sum (s:=V) (f:=fun n:ℕ => (n+1).factorization 19) (fun _ _ => Nat.zero_le _) hm
  change (p+1).factorization 19≤q4 V 19 at le
  intro d
  have big := (Nat.Prime.pow_dvd_iff_le_factorization (by decide : Nat.Prime 19) (by omega : p+1≠0)).mp d
  omega

set_option maxRecDepth 64000 in
set_option maxHeartbeats 8000000 in
theorem q13 {j e : ℕ} {V : Finset ℕ} {w : ℕ×ℕ} (ok : q6 V)
    (ev : Even e) (pr : q10 V) (wr : w∈q3) (eq : z2 j e V w) (off : 607∉V) :
    (∀p∈V,4111≤p) ∧ (∀p∈V,p<16383 → p∈([4111,7927,8191,8221,16381]:List ℕ)) := by
  have init : ∀p∈V,4111≤p := by
    intro p mp
    let a := V.min' ⟨p,mp⟩
    have ma : a∈V := min'_mem _ _
    have ap : a≤p := min'_le _ _ mp
    by_contra! small
    have k := q48 (t:=a+1) (by omega) (by omega) (by
      intro q qp dv
      obtain yes|⟨mq,low⟩ := q8 ok wr eq ma qp dv
      · exact yes
      · have low' : a≤q := min'_le _ _ mq
        have qp' := qp.two_le
        omega)
    have tab : ∀t∈kI, t-1<607 ∨ t-1=607 ∨ 19^2∣t ∨ ¬(t-1).Prime := by decide +kernel
    have choices := tab _ k
    simp only [Nat.add_sub_cancel] at choices
    obtain h|h|h|h := choices
    · exact (not_le_of_gt h) (ok _ ma).1
    · exact off (h ▸ ma)
    · exact q19 ev pr wr eq a ma h
    · exact h (ok _ ma).2.1
  have stage : ∀p∈V,p<8192 → p∈([4111,7927,8191]:List ℕ) := by
    intro p mp sp
    have k := q46 (t:=p+1) (by omega) (by omega) (by
      intro q qp dv
      obtain yes|⟨mq,low⟩ := q8 ok wr eq mp qp dv
      · exact yes
      · have := init q mq
        omega)
    have tab : ∀t∈kII, t-1<4111 ∨ t-1∈([4111,7927,8191]:List ℕ) ∨ ¬(t-1).Prime := by decide +kernel
    have choices := tab _ k
    simp only [Nat.add_sub_cancel] at choices
    exact (choices.resolve_left (by have := init _ mp; omega)).resolve_right (by simpa using (ok _ mp).2.1)
  refine ⟨init,?_⟩
  intro p mp sp
  have k := q44 (t:=p+1) (by omega) (by omega) (by
    intro q qp dv
    obtain yes|⟨mq,low⟩ := q8 ok wr eq mp qp dv
    · exact (by decide : ∀q∈fI,q∈q49) _ yes
    · exact (by decide : ∀q∈([4111,7927,8191]:List ℕ),q∈q49) _ (stage _ mq (by omega)))
  have tab : ∀t∈q50, t-1<4111 ∨ 19^2∣t ∨ t-1∈([4111,7927,8191,8221,16381]:List ℕ) ∨ ¬(t-1).Prime := by decide +kernel
  have choices := tab _ k
  simp only [Nat.add_sub_cancel] at choices
  exact ((choices.resolve_left (by have := init _ mp; omega)).resolve_left (q19 ev pr wr eq p mp)).resolve_right
    (by simpa using (ok _ mp).2.1)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 8000000 in
theorem q14 {j e : ℕ} {V : Finset ℕ} {w : ℕ×ℕ} (ok : q6 V)
    (ev : Even e) (pr : q10 V) (wr : w∈q3) (eq : z2 j e V w) (off : 607∉V)
    (mem : 7927∈V) : ∃!r, r∈V ∧ 7927∣r+1 ∧
      ((r=19278463 ∧ ¬19∣w.2) ∨ (r=129860113 ∧ 8191∈V) ∨ 129860113<r) := by
  obtain ⟨r,⟨mr,dv⟩,only⟩ := q11 (fun p m => (pr p m).1) wr eq ev mem (by decide) (by decide)
  refine ⟨r,⟨mr,dv,?_⟩,fun s h => only s ⟨h.1,h.2.1⟩⟩
  by_cases big : 129860113<r
  · exact Or.inr (Or.inr big)
  have data := q13 ok ev pr wr eq off
  obtain ⟨t,ht⟩ := dv
  have cap : t<16383 := by omega
  have pos : 0<t := by omega
  have k := q47 pos cap (by
    intro q qp dt
    have d : q∣r+1 := ht ▸ dt.trans (dvd_mul_left _ _)
    obtain yes|⟨mq,_⟩ := q8 ok wr eq mr qp d
    · exact (by decide : ∀q∈fI,q∈fIV) _ yes
    · have := Nat.le_of_dvd pos dt
      exact (by decide : ∀q∈([4111,7927,8191,8221,16381]:List ℕ),q∈fIV) _ (data.2 _ mq (by omega)))
  have tab : ∀t∈kIV, t=2432 ∨ t=16382 ∨ 19^2∣7927*t ∨ 7927*t-1<607 ∨ ¬(7927*t-1).Prime := by
    let ds : List ℕ := [2, 3, 5, 7, 11, 13, 29, 47, 83, 409, 1367, 2677]
    have checked : ∀t∈kIV, t=2432 ∨ t=16382 ∨ 19^2∣7927*t ∨ 7927*t-1<607 ∨
        ∃d∈ds, 1<d ∧ d<7927*t-1 ∧ d∣7927*t-1 := by decide +kernel
    intro t ht
    rcases checked t ht with h|h|h|h|⟨d,_,h1,h2,hd⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · refine Or.inr (Or.inr (Or.inr (Or.inr ?_)))
      intro pp
      rcases (Nat.dvd_prime pp).mp hd with h|h <;> omega
  have possibilities := tab _ k
  obtain h|h|h|h|h := possibilities
  · have rr : r=19278463 := by omega
    refine Or.inl ⟨rr,?_⟩
    intro used
    have z := q7 ev pr wr eq (q:=19) (by decide)
    rw [if_pos used] at z
    have one := single_le_sum (s:=V) (f:=fun n:ℕ => (n+1).factorization 19) (fun _ _ => Nat.zero_le _) mr
    change (r+1).factorization 19≤q4 V 19 at one
    rw [rr,show (19278463+1:ℕ).factorization 19=1 by decide +kernel] at one
    omega
  · have rr : r=129860113 := by omega
    refine Or.inr (Or.inl ⟨rr,?_⟩)
    exact q30 ok wr eq (by decide +kernel) (by decide) mr (by rw [rr]; decide)
  · exact (q19 ev pr wr eq r mr (ht ▸ h)).elim
  · have := (ok _ mr).1
    omega
  · exact (h ((by omega : 7927*t-1=r) ▸ (ok _ mr).2.1)).elim

end OMA.Weight257Companion991

namespace OMA.Weight257Companion991
open Finset

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem q45 {r : ℕ} (pp : r.Prime) (off : r≠2) : 2∣r+1 := by
  rcases pp.eq_two_or_odd with h|h
  · exact (off h).elim
  · omega

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
theorem q20 {j e : ℕ} {V : Finset ℕ} {w : ℕ×ℕ}
    (ok : q6 V) (ev : Even e) (wr : w∈q3) (eq : z2 j e V w)
    (mem : 19278463∈V) : ∃r∈V, 154227703≤r := by
  obtain ⟨r,⟨mr,t,rt⟩,_⟩ := q11 (fun p m => (ok p m).2.1) wr eq ev mem
    (by decide) (by decide)
  refine ⟨r,mr,?_⟩
  obtain ⟨rp,pp,three,_,_⟩ := ok r mr
  have wt := q45 pp (ne_of_gt ((by decide : 2<607).trans_le rp))
  by_contra! little
  have lim : r+1<19278463*8 := (Nat.succ_le_of_lt little).trans_lt (by decide)
  have tc : t<8 := (Nat.mul_lt_mul_left (by decide : 0<19278463)).mp (rt ▸ lim)
  have tab : ∀ k:Fin 8, 2∣19278463*k.val → k.val=0 ∨ k.val=2 ∨ k.val=4 ∨ k.val=6 := by decide +kernel
  obtain h|h|h|h := tab ⟨t,tc⟩ (rt ▸ wt)
  · change t=0 at h
    simp [h] at rt
  · change t=2 at h
    have num : r=38556925 := Nat.add_right_cancel (rt.trans (h ▸ (by decide)))
    have d : 5∣r := by rw [num]; decide
    rcases (Nat.dvd_prime pp).mp d with w|w
    · exact (by decide : 5≠1) w
    · exact (by decide : 5≠38556925) (w.trans num)
  · change t=4 at h
    have num : r=77113851 := Nat.add_right_cancel (rt.trans (h ▸ (by decide)))
    have d : 3∣r := by rw [num]; decide
    rcases (Nat.dvd_prime pp).mp d with w|w
    · exact (by decide : 3≠1) w
    · exact (by decide : 3≠77113851) (w.trans num)
  · change t=6 at h
    exact three (by rw [rt,h]; decide)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
theorem q15 {j e : ℕ} {V : Finset ℕ} {w : ℕ×ℕ}
    (ok : q6 V) (ev : Even e) (pr : q10 V) (wr : w∈q3) (eq : z2 j e V w)
    (off : 607∉V) (mem : 7927∈V) :
    (129860113∈V ∧ 8191∈V) ∨ ∃r∈V,129860113<r := by
  obtain ⟨r,⟨mr,_,cases⟩,_⟩ := q14 ok ev pr wr eq off mem
  obtain ⟨rfl,_⟩|⟨rfl,other⟩|big := cases
  · obtain ⟨p,mp,cut⟩ := q20 ok ev wr eq mr
    exact Or.inr ⟨p,mp,by omega⟩
  · exact Or.inl ⟨mr,other⟩
  · exact Or.inr ⟨r,mr,big⟩

end OMA.Weight257Companion991


namespace OMA.Weight257Companion991
open Finset

def F : Finset ℕ := {4111,7927,8191}
def q1 (p : ℕ) (S : Finset ℕ) : ℕ := if p∈S then 1 else 0
def q9 (S : Finset ℕ) : ℕ := 4*q1 4111 S+3*q1 7927 S+13*q1 8191 S

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem q31 {S : Finset ℕ} (sub : S⊆F) :
    (∏p∈S,(p+1))=2^(q9 S)*257^(q1 4111 S)*991^(q1 7927 S) ∧
    (∑p∈S,(p+1).factorization 257)=q1 4111 S := by
  have table : ∀S∈F.powerset,
     (∏p∈S,(p+1))=2^(q9 S)*257^(q1 4111 S)*991^(q1 7927 S) ∧
     (∑p∈S,(p+1).factorization 257)=q1 4111 S := by decide +kernel
  exact table S (mem_powerset.mpr sub)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem q28 (S : Finset ℕ) (f : ℕ→ℕ) :
    (∏p∈S,f p)=(∏p∈F∩S,f p)*(∏p∈S\F,f p) := by
  have d : Disjoint (S\F) (S∩F) := disjoint_sdiff_inter _ _
  calc _ = ∏p∈(S\F)∪(S∩F),f p := by rw [sdiff_union_inter]
       _ = _ := by rw [prod_union d,inter_comm S F]; exact Nat.mul_comm _ _

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem q32 (S : Finset ℕ) :
    q4 S 257=q1 4111 (F∩S)+q4 (S\F) 257 := by
  have d : Disjoint (S\F) (S∩F) := disjoint_sdiff_inter _ _
  have eq : (∑p∈S,(p+1).factorization 257) =
    (∑p∈F∩S,(p+1).factorization 257) + (∑p∈S\F,(p+1).factorization 257) := by
    calc _ = ∑p∈(S\F)∪(S∩F),(p+1).factorization 257 := by rw [sdiff_union_inter]
         _ = _ := by rw [sum_union d,inter_comm S F]; exact Nat.add_comm _ _
  simpa only [q4,(q31 (S:=F∩S) inter_subset_left).2] using eq

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem q16 {S : Finset ℕ} {t h i z g : ℕ}
    (src : t*2^h*(∏p∈S,(p+1))=2^i*257^z*g*(∏p∈S,p))
    (enough : q1 4111 (F∩S)≤z)
    (paid : 991^(q1 7927 (F∩S))∣g) :
    t*2^(h+q9 (F∩S))*(∏p∈S\F,(p+1)) =
      2^i*257^(z-q1 4111 (F∩S))*(g/991^(q1 7927 (F∩S)))*(∏p∈F∩S,p)*(∏p∈S\F,p) := by
  let B := F∩S
  have block := (q31 (S:=B) inter_subset_left).1
  have zd : 257^z=257^(q1 4111 B)*257^(z-q1 4111 B) := by
    rw [←pow_add,Nat.add_sub_of_le enough]
  have gd : 991^(q1 7927 B)*(g/991^(q1 7927 B))=g := Nat.mul_div_cancel' paid
  rw [q28 S (fun p => p+1),q28 S (fun p=>p)] at src
  change t*2^h*((∏p∈B,(p+1))*(∏p∈S\F,(p+1)))=2^i*257^z*g*((∏p∈B,p)*(∏p∈S\F,p)) at src
  change t*2^(h+q9 B)*(∏p∈S\F,(p+1)) =
    2^i*257^(z-q1 4111 B)*(g/991^(q1 7927 B))*(∏p∈B,p)*(∏p∈S\F,p)
  apply Nat.eq_of_mul_eq_mul_left (by positivity : 0<257^(q1 4111 B)*991^(q1 7927 B))
  calc
    _ = t*2^h*((∏p∈B,(p+1))*(∏p∈S\F,(p+1))) := by rw [block,pow_add]; ring
    _ = 2^i*257^z*g*((∏p∈B,p)*(∏p∈S\F,p)) := src
    _ = _ := by rw [zd]; nth_rw 1 [←gd]; ring

/- Exact normalized sources and exact dyadic 257 budget. The first two denominators are removed once,
if and only if 7927 lies on their respective side. -/
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
theorem q21 {j e a : ℕ} {U V : Finset ℕ} {w : ℕ×ℕ}
    (ev : Even e) (ep : 0<e) (je : j≤e)
    (pv : q10 V) (pu : ∀r∈U,r.Prime) (off : 991∉U)
    (wr : w∈q3) (jweight : j=1+∑r∈U,(r+1).factorization 257)
    (binary : q43 j a U w) (companion : z2 j e V w) :
    let B := F∩U
    let C := F∩V
    let d := (257^j).log2
    (2^a+1)*2^(w.1+q9 B)*(∏p∈U\F,(p+1)) =
      2^(a-d)*257^(j-q1 4111 B)*(w.2/991^(q1 7927 B))*(∏p∈B,p)*(∏p∈U\F,p) ∧
    (257^e+1)*2^(26-w.1+q9 C)*(∏p∈V\F,(p+1)) =
      2^(d+1)*257^(e-j-q1 4111 C)*((33572107/w.2)/991^(q1 7927 C))*(∏p∈C,p)*(∏p∈V\F,p) ∧
    j=1+q1 4111 B+∑p∈U\F,(p+1).factorization 257 := by
  dsimp only
  have cu := q32 U
  have cv := q32 V
  change j=1+q4 U 257 at jweight
  obtain ⟨_,_,ji,ei⟩ := q25 ev ep je pv wr companion
  have bn : q1 4111 (F∩U)≤j := by omega
  have cn : q1 4111 (F∩V)≤e-j := by omega
  have bf : 991^(q1 7927 (F∩U))∣w.2 := by
    by_cases m : 7927∈U
    · have use := (q27 ev pv pu off wr companion binary (mem_union_left V m)).1.mp m
      simpa [q1,F,m] using use
    · simp [q1,F,m]
  have cf : 991^(q1 7927 (F∩V))∣33572107/w.2 := by
    by_cases m : 7927∈V
    · have free := (q37 ev pv wr companion m).1
      have interval : ∀w∈q3, ¬991∣w.2 → 991∣33572107/w.2 := by decide +kernel
      simpa [q1,F,m] using interval w wr free
    · simp [q1,F,m]
  exact ⟨q16 binary bn bf,q16 companion cn cf,by
    change j=1+q1 4111 (F∩U)+q4 (U\F) 257
    omega⟩

end OMA.Weight257Companion991

open Finset OMA.Weight257Companion991 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1_H1_R1_H2_R2_H4_R1.H1 := by
  intro j e a U V w
  dsimp only
  intro ev ep je n607 n991 n1783 pr wm jweight binary comp
  have nv {p : ℕ} (off : p∉U∪V) : p∉V := fun m => off (mem_union_right _ m)
  have vp : q6 V := fun p hp => pr p (mem_union_right U hp)
  have sp : q10 V := fun p hp =>
    ⟨(vp p hp).2.1,(vp p hp).1,fun eq => nv n991 (eq ▸ hp),fun eq => nv n1783 (eq ▸ hp)⟩
  have up : ∀p∈U,p.Prime := fun p hp => (pr p (mem_union_left V hp)).2.1
  have off : 991∉U := fun hp => n991 (mem_union_left V hp)
  obtain ⟨wu,_,ji,ei⟩ := q25 ev ep je sp wm comp
  refine ⟨ji,ei,wu,q13 vp ev sp wm comp (nv n607),?_,
    q21 ev ep je sp up off wm jweight binary comp⟩
  intro mem
  refine ⟨q14 vp ev sp wm comp (nv n607) mem,?_⟩
  rcases q15 vp ev sp wm comp (nv n607) mem with ⟨mr,_⟩|⟨p,mp,lo⟩
  · exact ⟨129860113,mr,le_rfl⟩
  · exact ⟨p,mp,lo.le⟩
