import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1

/-! An absolute product gap for either a closed small Fermat prime or a reserved
factor of three bounds the normalized 13-present, 19-absent family. The parity
split and endpoint extraction are adapted from @futurum-dev's merged sibling
proof (PR 51110), which cites @aroth01. The comparison of products follows
@nocluetoday's gap argument (PR 50413). -/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H3_R1
open Finset
/-- A fixed small Fermat prime is absent from every shifted prime in P. -/
def H1 : Prop :=
  ∀P : Finset ℕ, ((∀p∈P,p.Prime ∧ 3<p) ∧ ({5,7,11,13,23,137,547} : Finset ℕ)⊆P ∧ 19∉P ∧
  ∃b : ℕ,(∏p∈P,(p+1))∣2^b*3^7*∏p∈P.erase 547,p) →
    (∃s∈({17,257} : Finset ℕ),s∈P ∧ ∀p∈P,¬s∣p+1) → (2188*(∏p∈P,(p+1))<4374*(∏p∈P,p) →
  (2^69+1)*2188*(∏p∈P,(p+1))<2^69*4374*(∏p∈P,p))

/-- Either a factor of three is missing from the shifted product or a
large prescribed residue class consumes at least one such factor. -/
def H2 : Prop :=
  ∀P : Finset ℕ, ((∀p∈P,p.Prime ∧ 3<p) ∧ ({5,7,11,13,23,137,547} : Finset ℕ)⊆P ∧ 19∉P ∧
  ∃b : ℕ,(∏p∈P,(p+1))∣2^b*3^7*∏p∈P.erase 547,p) →
    (¬3^7∣(∏p∈P,(p+1)) ∨ ∃q∈P,q%4194304=1 ∧ 3∣q+1) → (2188*(∏p∈P,(p+1))<4374*(∏p∈P,p) →
  (2^69+1)*2188*(∏p∈P,(p+1))<2^69*4374*(∏p∈P,p))

theorem high_seed_exists {a : ℕ} (ha : a ≠ 0) (ha20 : 2^20 ∣ a) :
    ∃ t q : ℕ, 20 ≤ t ∧ q.Prime ∧ q%3=2 ∧ q ∣ Nat.fermatNumber t ∧ q ∣ 2^a+1 := by
  obtain ⟨t,u,hu,he⟩ := Nat.exists_eq_two_pow_mul_odd ha
  have ht : 20 ≤ t := by
    by_contra! hl
    have htp : 2^(t+1) ∣ 2^20 := pow_dvd_pow 2 hl
    have hdiv := htp.trans ha20
    rw [he, pow_succ] at hdiv
    have hu2 := (Nat.mul_dvd_mul_iff_left (by positivity : 0 < 2^t)).mp hdiv
    exact (Nat.not_even_iff_odd.mpr hu) (even_iff_two_dvd.mpr hu2)
  have hm : Nat.fermatNumber t % 3 = 2 := by
    obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show t ≠ 0 by omega)
    have h4 : (4 : ℕ) ≡ 1 [MOD 3] := by decide
    change (2^(2^(t+1))+1) % 3 = 2
    rw [pow_succ', pow_mul]
    change 4^(2^t)+1 ≡ 2 [MOD 3]
    simpa using (h4.pow (2^t)).add_right 1
  obtain ⟨q,hp,hd,hm⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.exists_prime_mod3 _ hm
  refine ⟨t,q,ht,hp,hm,hd,hd.trans ?_⟩
  simpa [Nat.fermatNumber, he, pow_mul] using hu.nat_add_dvd_pow_add_pow (2^2^t) 1



open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow)
set_option maxHeartbeats 3000000 in
theorem residue_endpoint {a : ℕ} {P : Finset ℕ} (ha : 0 < a) (h20 : 2^20 ∣ a)
    (hP : ∀ p ∈ P,p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+3^7)*∏ p ∈ P,(p+1) = 2^(a+1)*3^7*∏ p ∈ P,p)
    : ∃ q∈P, q%4194304=1 ∧ 3∣q+1 ∧ ∀ p∈P,¬q∣p+1 := by
  obtain ⟨t,q,ht,qp,hm,dv,seed⟩ := high_seed_exists ha.ne' h20
  obtain ⟨cl,mem,unique,free,_⟩ := facts hP (prime_dvd_prime_pow (z:=3) (e:=7) Nat.prime_three) E
  have q2 : q ≠ 2 := by
    rintro rfl
    have hodd := Nat.odd_fermatNumber t
    exact hodd.not_two_dvd_nat dv
  have q3 : q ∉ ({3}:Finset ℕ) := by simpa using (show q≠3 by omega)
  have mq := mem q qp q2 q3 seed
  obtain ⟨j,hj⟩ := Nat.fermat_primeFactors_one_lt t q (by omega) qp dv
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le ht
  have eqj : q=4194304*(j*2^s)+1 := by
    rw [hj,show 20+s+2 = 22+s by omega,pow_add]
    ring
  refine ⟨q,mq,by omega,Nat.dvd_of_mod_eq_zero (by omega),free q qp q2 q3 seed⟩

theorem dvd17 {m : ℕ} (hm : m % 8 = 4) : 17 ∣ 2 ^ m + 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = 4 * k := ⟨m / 4, by omega⟩
  have h := Odd.nat_add_dvd_pow_add_pow 16 1 (n := k) (Nat.odd_iff.mpr (by omega))
  rw [one_pow] at h
  rw [pow_mul]
  exact h

theorem dvd257 {m : ℕ} (hm : m % 16 = 8) : 257 ∣ 2 ^ m + 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = 8 * k := ⟨m / 8, by omega⟩
  have h := Odd.nat_add_dvd_pow_add_pow 256 1 (n := k) (Nat.odd_iff.mpr (by omega))
  rw [one_pow] at h
  rw [pow_mul]
  exact h


theorem five_classes {a : ℕ}
    (hd : ∀ d, 10 ≤ d → d ≤ 257 → d ∉ ({11,13} : Finset ℕ) → a%(2*d) ≠ d)
    (hf : ∀ d ∈ ({512,1024,2048,4096,8192,16384,32768,65536,131072,262144,524288} : Finset ℕ),
      a%(2*d) ≠ d) :
    a%2=1 ∨ a%4=2 ∨ a%8=4 ∨ a%16=8 ∨ 1048576 ∣ a := by
  by_cases e2 : a%2=1
  · exact Or.inl e2
  apply Or.inr
  by_cases e4 : a%4=2
  · exact Or.inl e4
  apply Or.inr
  by_cases e8 : a%8=4
  · exact Or.inl e8
  apply Or.inr
  by_cases e16 : a%16=8
  · exact Or.inl e16
  apply Or.inr
  have d4 : 16 ∣ a := by omega
  have d5 : 32 ∣ a := by
    have e := hd 16 (by decide) (by decide) (by decide)
    clear * - d4 e
    omega
  have d6 : 64 ∣ a := by
    have e := hd 32 (by decide) (by decide) (by decide)
    clear * - d5 e
    omega
  have d7 : 128 ∣ a := by
    have e := hd 64 (by decide) (by decide) (by decide)
    clear * - d6 e
    omega
  have d8 : 256 ∣ a := by
    have e := hd 128 (by decide) (by decide) (by decide)
    clear * - d7 e
    omega
  have d9 : 512 ∣ a := by
    have e := hd 256 (by decide) (by decide) (by decide)
    clear * - d8 e
    omega
  have d10 : 1024 ∣ a := by
    have e := hf 512 (by decide)
    clear * - d9 e
    omega
  have d11 : 2048 ∣ a := by
    have e := hf 1024 (by decide)
    clear * - d10 e
    omega
  have d12 : 4096 ∣ a := by
    have e := hf 2048 (by decide)
    clear * - d11 e
    omega
  have d13 : 8192 ∣ a := by
    have e := hf 4096 (by decide)
    clear * - d12 e
    omega
  have d14 : 16384 ∣ a := by
    have e := hf 8192 (by decide)
    clear * - d13 e
    omega
  have d15 : 32768 ∣ a := by
    have e := hf 16384 (by decide)
    clear * - d14 e
    omega
  have d16 : 65536 ∣ a := by
    have e := hf 32768 (by decide)
    clear * - d15 e
    omega
  have d17 : 131072 ∣ a := by
    have e := hf 65536 (by decide)
    clear * - d16 e
    omega
  have d18 : 262144 ∣ a := by
    have e := hf 131072 (by decide)
    clear * - d17 e
    omega
  have d19 : 524288 ∣ a := by
    have e := hf 262144 (by decide)
    clear * - d18 e
    omega
  have d20 : 1048576 ∣ a := by
    have e := hf 524288 (by decide)
    clear * - d19 e
    omega
  exact d20



theorem ledger {m : ℕ} {P : Finset ℕ} (h547 : 547∈P) (E : (2^m+1)*(1+3^7)*∏p∈P,(p+1)=2^(m+1)*3^7*∏p∈P,p) :
    (∏p∈P,(p+1))∣2^(m+1)*3^7*∏p∈P.erase 547,p := by
  have prod := Finset.mul_prod_erase P (fun p : ℕ => p) h547
  rw [←prod] at E
  refine ⟨4*(2^m+1),?_⟩
  apply Nat.eq_of_mul_eq_mul_left (n:=547) (by decide)
  calc
    _ = 2^(m+1)*3^7*(547*∏p∈P.erase 547,p) := by ring
    _ = (2^m+1)*(1+3^7)*∏p∈P,(p+1) := E.symm
    _ = _ := by ring

theorem near_full {B b x y : ℕ} (hB : B ≤ b) (hb : 0 < b)
    (h : (b+1)*x=b*y) : B*y ≤ (B+1)*x := by
  have e : B*(b+1) ≤ (B+1)*b := by nlinarith only [hB]
  refine Nat.le_of_mul_le_mul_left ?_ hb
  calc
    b*(B*y) = B*((b+1)*x) := by rw [h]; ring
    _ = (B*(b+1))*x := by ring
    _ ≤ ((B+1)*b)*x := Nat.mul_le_mul_right x e
    _ = b*((B+1)*x) := by ring

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.H3 := by
  intro closed reserved
  refine ⟨261,?_⟩
  intro m hm no5 hmod excluded _ Q prop eqQ
  let G : Finset ℕ := {5,7,11,13,23,137,547}
  let P := G ∪ Q
  have dis : Disjoint G Q := disjoint_left.mpr (by
    intro p hg hq
    apply (prop p hq).2.1
    simp only [G,mem_insert,mem_singleton] at hg ⊢
    clear * - hg
    tauto)
  have gp : ∀p∈G,p.Prime ∧ 3<p := by
    intro p h
    simp only [G,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  have pr (p : ℕ) (h : p∈P) : p.Prime ∧ 3<p := by
    rcases mem_union.mp h with hg|hq
    · exact gp p hg
    obtain ⟨prime,exc,_⟩ := prop p hq
    have gt := prime.two_le
    have no2 : p≠2 := by rintro rfl; exact exc (by decide)
    have no3 : p≠3 := by rintro rfl; exact exc (by decide)
    exact ⟨prime,by omega⟩
  have fixed : ({5,7,11,13,23,137,547} : Finset ℕ)⊆P := Finset.subset_union_left
  have h547 : 547∈P := fixed (by decide)
  have no19 : 19∉P := by
    intro h
    rcases mem_union.mp h with hg|hq
    · exact (by decide : 19∉G) hg
    · exact (prop 19 hq).2.1 (by decide)
  have E : (2^m+1)*(1+3^7)*(∏p∈P,(p+1))=2^(m+1)*3^7*(∏p∈P,p) := by
    rw [show P=G∪Q from rfl,prod_union (f:=fun p:ℕ => p+1) dis,prod_union (f:=fun p:ℕ => p) dis]
    have gx : (∏p∈G,(p+1))=14635966464 := by decide
    have gy : (∏p∈G,p)=8626602985 := by decide
    rw [gx,gy]
    nlinarith only [eqQ]
  have adm : ((∀p∈P,p.Prime ∧ 3<p) ∧ ({5,7,11,13,23,137,547} : Finset ℕ)⊆P ∧ 19∉P ∧
  ∃b : ℕ,(∏p∈P,(p+1))∣2^b*3^7*∏p∈P.erase 547,p) := ⟨pr,fixed,no19,m+1,ledger h547 E⟩
  have pp (p : ℕ) (h : p∈P) : p.Prime ∧ p≠2 := ⟨(pr p h).1,by have := (pr p h).2; omega⟩
  obtain ⟨_,mem,_,free,_⟩ := facts pp (prime_dvd_prime_pow (z:=3) (e:=7) Nat.prime_three) E
  have small (s : ℕ) (allowed : s∈({17,257} : Finset ℕ)) (prime : s.Prime)
      (gt : 3<s) (dv : s∣2^m+1) : (2188*(∏p∈P,(p+1))<4374*(∏p∈P,p) →
  (2^69+1)*2188*(∏p∈P,(p+1))<2^69*4374*(∏p∈P,p)) := by
    have not3 : s∉({3} : Finset ℕ) := by simp; omega
    have two : s≠2 := by omega
    exact closed P adm ⟨s,allowed,mem s prime two not3 dv,free s prime two not3 dv⟩
  have gap : (2188*(∏p∈P,(p+1))<4374*(∏p∈P,p) →
  (2^69+1)*2188*(∏p∈P,(p+1))<2^69*4374*(∏p∈P,p)) := by
    rcases five_classes hmod excluded with odd|five|sev|large|high
    · apply reserved P adm (Or.inl ?_)
      intro full
      have extra := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.three_dvd_two_pow_add_one odd
      have d : 3^7*3∣(2^m+1)*(1+3^7)*∏p∈P,(p+1) := by
        have dv := Nat.mul_dvd_mul (dvd_mul_of_dvd_left extra (1+3^7)) full
        simpa only [Nat.mul_comm (3^7) 3] using dv
      rw [E,mul_right_comm,mul_comm (2^(m+1)*_) (3^7)] at d
      have d3 := Nat.dvd_of_mul_dvd_mul_left (by decide : 0<3^7) d
      rcases Nat.prime_three.dvd_mul.mp d3 with h|h
      · exact (by decide : ¬3∣2) (Nat.prime_three.dvd_of_dvd_pow h)
      · obtain ⟨p,hp,dv⟩ := (Nat.prime_three.prime.dvd_finsetProd_iff (fun p : ℕ => p)).mp h
        have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (pr p hp).1).mp dv
        have := (pr p hp).2
        omega
    · exact False.elim (no5 (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.five_dvd_two_pow_add_one five))
    · exact small 17 (by decide) (by norm_num) (by decide) (dvd17 sev)
    · exact small 257 (by decide) (by norm_num) (by decide) (dvd257 large)
    · obtain ⟨q,hq,res,dv,_⟩ := residue_endpoint (by omega : 0 < m) high pp E
      exact reserved P adm (Or.inr ⟨q,hq,res,dv⟩)
  have full : (2^m+1)*(2188*∏p∈P,(p+1))=2^m*(4374*∏p∈P,p) := by
    calc
      _ = (2^m+1)*(1+3^7)*∏p∈P,(p+1) := by ring
      _ = _ := E.trans (by rw [pow_succ 2 m]; ring)
  have pos : 0<2188*(∏p∈P,(p+1)) := Nat.mul_pos (by decide) (Finset.prod_pos fun p _ => Nat.succ_pos p)
  have below : 2188*(∏p∈P,(p+1))<4374*(∏p∈P,p) := by
    by_contra! opposite
    have le := Nat.mul_le_mul_left (2^m) opposite
    nlinarith only [le,full,pos]
  have far := gap below
  have near := near_full (B:=2^69) (Nat.pow_le_pow_right (by decide) (by omega : 69 ≤ m)) (by positivity) full
  exfalso
  exact (not_lt_of_ge near) (by simpa only [Nat.mul_assoc] using far)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H3_R1
