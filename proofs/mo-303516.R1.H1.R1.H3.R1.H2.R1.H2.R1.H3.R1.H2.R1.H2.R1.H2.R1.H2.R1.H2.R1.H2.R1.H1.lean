import OMAReductions.R_mo_303516_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
# Six shifts in a geometric progression
Credit: @Topgrace
Source: https://mathoverflow.net/questions/303516

First divide x,t by their gcd. Write t=16r and consider
A,B,C,D,E,G = x+kr with k=32,16,8,4,2,1 respectively.
A prime p greater than 192/k dividing x+kr gives the witness
n=3((p−1)kr−x). Thus failure forces six smooth numbers.

Their squarefree parts have the same residue modulo 8 up to
the fifth term and modulo 4 at the sixth. Each relation such
as 2C+A=3B gives square tests. At a prime dividing C, for
example, 3ab must be a square modulo that prime, where a,b
are the squarefree parts of A,B. The bounded checks in classify
leave four rows after D. The final two shifts eliminate all of
them. The finite checks are performed by the Lean kernel.
-/

namespace SunTripleShift
open Finset

def Sq (p a b : ℕ) := ∃ i : Fin p, (i.val^2+a)%p=b%p
instance sqDec (p a b : ℕ) : Decidable (Sq p a b) := by unfold Sq; infer_instance

structure Smooth (k n : ℕ) : Prop where
  sf : Squarefree k
  small : ∀ p : ℕ, p.Prime → p ∣ k → p < n ∧ p≠2

abbrev canC (a b p : ℕ) := ¬ p ∣ b ∧ (p=3 ∨ ¬ p ∣ a) ∧ Sq p 0 (3*a*b)
abbrev backC (a b c : ℕ) := ∀ i : Fin 12, i.val.Prime →
  (i.val ∣ a → Sq i.val 0 (6*b*c)) ∧ (i.val ∣ b → Sq i.val (2*a*c) 0)
abbrev canD (a b c p : ℕ) := p≠7 ∧ ¬ p ∣ c ∧ (p=3 ∨ ¬ p ∣ b) ∧
  Sq p 0 (3*b*c) ∧ Sq p 0 (7*a*c)
abbrev backD (a b c d : ℕ) := ∀ i : Fin 24, i.val.Prime →
  (i.val ∣ a → Sq i.val 0 (28*b*d)) ∧ (i.val ∣ b → Sq i.val (12*a*d) 0) ∧
    (i.val ∣ c → Sq i.val (2*b*d) 0)

structure Data (a b c d : ℕ) : Prop where
  A : Smooth a 7
  B : Smooth b 13
  C : Smooth c 25
  D : Smooth d 49
  ab : ∀ p : ℕ, p.Prime → p ∣ b → ¬ p ∣ a
  bc : ∀ p : ℕ, p.Prime → p ∣ c → canC a b p
  cd : ∀ p : ℕ, p.Prime → p ∣ d → canD a b c p
  testC : backC a b c
  testD : backD a b c d
  rb : b%8=a%8
  rc : c%8=a%8
  rd : d%8=a%8

private theorem Smooth.support {k n : ℕ} (h : Smooth k n) (M : ℕ) (big : 0 < M)
    (P : ℕ → Prop) (allowed : ∀ p : ℕ, p.Prime → p ∣ k → P p)
    (check : ∀ i : Fin n, i.val.Prime → i.val≠2 → P i.val → i.val ∣ M) : k ∣ M := by
  have sub : k.primeFactors ⊆ M.primeFactors := by
    intro p hp
    have pr := Nat.prime_of_mem_primeFactors hp
    have dv := Nat.dvd_of_mem_primeFactors hp
    obtain ⟨low,ne⟩ := h.small p pr dv
    exact pr.mem_primeFactors (check ⟨p,low⟩ pr ne (allowed _ pr dv)) big.ne'
  rw [← Nat.prod_primeFactors_of_squarefree h.sf]
  exact (Finset.prod_dvd_prod_of_subset _ _ (fun q => q) sub).trans (Nat.prod_primeFactors_dvd M)

private theorem choose {M k : ℕ} (r : ℕ) (pos : 0 < M) (small : M < r*r)
    (P T : ℕ → Prop) (dv : k ∣ M) (rem : T k)
    (check : ∀ i : Fin r, i.val ∣ M →
      (T i.val → P i.val) ∧ (T (M/i.val) → P (M/i.val))) : P k := by
  by_cases lt : k < r
  · exact (check ⟨k,lt⟩ dv).1 rem
  obtain ⟨j,e⟩ := dv
  have jl : j < r := by
    by_contra! hj
    rw [e] at small
    exact small.not_ge (Nat.mul_le_mul (not_lt.mp lt) hj)
  have dj : j ∣ M := by rw [e];exact dvd_mul_left _ _
  have q : M/j=k := by
    have jp : 0 < j := by
      by_contra! z
      have : M=0 := by rw [e,show j=0 by omega,mul_zero]
      exact False.elim (by omega)
    rw [e,Nat.mul_div_cancel _ jp]
  have final := (check ⟨j,jl⟩ dj).2
  change T (M/j) → P (M/j) at final
  rw [q] at final
  exact final rem

def Rows (a b c d : ℕ) : Prop :=
  a=1 ∧ ((b=1 ∧ ((c=1 ∧ (d=1 ∨ d=5217)) ∨ (c=33 ∧ d=1))) ∨ (b=33 ∧ c=1))

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 16384 in
set_option synthInstance.maxSize 2048 in
theorem classify {a b c d : ℕ} (h : Data a b c d) : Rows a b c d := by
  have da := h.A.support 15 (by decide) (fun _ => True) (fun _ _ _ => trivial) (by decide +kernel)
  have la : a=1 ∨ a=3 ∨ a=5 ∨ a=15 := choose 4 (by decide) (by decide)
    (fun i => i=1 ∨ i=3 ∨ i=5 ∨ i=15) (fun _ => True) da trivial (by decide +kernel)
  rcases la with rfl|rfl|rfl|rfl
  · have db := h.B.support 1155 (by decide) (fun p => ¬ p ∣ 1) h.ab (by decide +kernel)
    have lb : b=1 ∨ b=33 ∨ b=105 ∨ b=385 := choose 34 (by decide) (by decide)
      (fun i => i=1 ∨ i=33 ∨ i=105 ∨ i=385) (fun i => i%8=1%8) db h.rb (by decide +kernel)
    rcases lb with rfl|rfl|rfl|rfl
    · have dc := h.C.support 9867 (by decide) (canC 1 1) h.bc (by decide +kernel)
      have lc : c=1 ∨ c=33 ∨ c=897 ∨ c=3289 := choose 100 (by decide) (by decide)
        (fun i => i=1 ∨ i=33 ∨ i=897 ∨ i=3289) (fun i => i%8=1%8 ∧ backC 1 1 i) dc ⟨h.rc,h.testC⟩ (by decide +kernel)
      rcases lc with rfl|rfl|rfl|rfl
      · have dd := h.D.support 5217 (by decide) (canD 1 1 1) h.cd (by decide +kernel)
        have ld : d=1 ∨ d=5217 := choose 73 (by decide) (by decide)
          (fun i => i=1 ∨ i=5217) (fun i => i%8=1%8 ∧ backD 1 1 1 i) dd ⟨h.rd,h.testD⟩ (by decide +kernel)
        rcases ld with rfl|rfl
        · unfold Rows; simp
        · unfold Rows; simp
      · have dd := h.D.support 7955 (by decide) (canD 1 1 33) h.cd (by decide +kernel)
        have ld : d=1 := choose 90 (by decide) (by decide)
          (fun i => i=1) (fun i => i%8=1%8 ∧ backD 1 1 33 i) dd ⟨h.rd,h.testD⟩ (by decide +kernel)
        subst d
        unfold Rows; simp
      · have dd := h.D.support 373885 (by decide) (canD 1 1 897) h.cd (by decide +kernel)
        have ld : False := choose 612 (by decide) (by decide)
          (fun i => False) (fun i => i%8=1%8 ∧ backD 1 1 897 i) dd ⟨h.rd,h.testD⟩ (by decide +kernel)
        exact False.elim ld
      · have dd := h.D.support 111 (by decide) (canD 1 1 3289) h.cd (by decide +kernel)
        have ld : False := choose 11 (by decide) (by decide)
          (fun i => False) (fun i => i%8=1%8 ∧ backD 1 1 3289 i) dd ⟨h.rd,h.testD⟩ (by decide +kernel)
        exact False.elim ld
    · have dc := h.C.support 665 (by decide) (canC 1 33) h.bc (by decide +kernel)
      have lc : c=1 := choose 26 (by decide) (by decide)
        (fun i => i=1) (fun i => i%8=1%8 ∧ backC 1 33 i) dc ⟨h.rc,h.testC⟩ (by decide +kernel)
      subst c
      unfold Rows; simp
    · have dc := h.C.support 96577 (by decide) (canC 1 105) h.bc (by decide +kernel)
      have lc : c=96577 := choose 311 (by decide) (by decide)
        (fun i => i=96577) (fun i => i%8=1%8 ∧ backC 1 105 i) dc ⟨h.rc,h.testC⟩ (by decide +kernel)
      subst c
      have dd := h.D.support 39237 (by decide) (canD 1 105 96577) h.cd (by decide +kernel)
      have ld : False := choose 199 (by decide) (by decide)
        (fun i => False) (fun i => i%8=1%8 ∧ backD 1 105 96577 i) dd ⟨h.rd,h.testD⟩ (by decide +kernel)
      exact False.elim ld
    · have dc := h.C.support 51 (by decide) (canC 1 385) h.bc (by decide +kernel)
      have lc : False := choose 8 (by decide) (by decide)
        (fun i => False) (fun i => i%8=1%8 ∧ backC 1 385 i) dc ⟨h.rc,h.testC⟩ (by decide +kernel)
      exact False.elim lc
  · have db := h.B.support 385 (by decide) (fun p => ¬ p ∣ 3) h.ab (by decide +kernel)
    have lb : b=11 ∨ b=35 := choose 20 (by decide) (by decide)
      (fun i => i=11 ∨ i=35) (fun i => i%8=3%8) db h.rb (by decide +kernel)
    rcases lb with rfl|rfl
    · have dc := h.C.support 1995 (by decide) (canC 3 11) h.bc (by decide +kernel)
      have lc : c=3 ∨ c=1995 := choose 45 (by decide) (by decide)
        (fun i => i=3 ∨ i=1995) (fun i => i%8=3%8 ∧ backC 3 11 i) dc ⟨h.rc,h.testC⟩ (by decide +kernel)
      rcases lc with rfl|rfl
      · have dd := h.D.support 703 (by decide) (canD 3 11 3) h.cd (by decide +kernel)
        have ld : False := choose 27 (by decide) (by decide)
          (fun i => False) (fun i => i%8=3%8 ∧ backD 3 11 3 i) dd ⟨h.rd,h.testD⟩ (by decide +kernel)
        exact False.elim ld
      · have dd := h.D.support 11063 (by decide) (canD 3 11 1995) h.cd (by decide +kernel)
        have ld : False := choose 106 (by decide) (by decide)
          (fun i => False) (fun i => i%8=3%8 ∧ backD 3 11 1995 i) dd ⟨h.rd,h.testD⟩ (by decide +kernel)
        exact False.elim ld
    · have dc := h.C.support 289731 (by decide) (canC 3 35) h.bc (by decide +kernel)
      have lc : c=51 ∨ c=289731 := choose 539 (by decide) (by decide)
        (fun i => i=51 ∨ i=289731) (fun i => i%8=3%8 ∧ backC 3 35 i) dc ⟨h.rc,h.testC⟩ (by decide +kernel)
      rcases lc with rfl|rfl
      · have dd := h.D.support 8569 (by decide) (canD 3 35 51) h.cd (by decide +kernel)
        have ld : False := choose 93 (by decide) (by decide)
          (fun i => False) (fun i => i%8=3%8 ∧ backD 3 35 51 i) dd ⟨h.rd,h.testD⟩ (by decide +kernel)
        exact False.elim ld
      · have dd := h.D.support 13079 (by decide) (canD 3 35 289731) h.cd (by decide +kernel)
        have ld : False := choose 115 (by decide) (by decide)
          (fun i => False) (fun i => i%8=3%8 ∧ backD 3 35 289731 i) dd ⟨h.rd,h.testD⟩ (by decide +kernel)
        exact False.elim ld
  · have db := h.B.support 231 (by decide) (fun p => ¬ p ∣ 5) h.ab (by decide +kernel)
    have lb : b=21 ∨ b=77 := choose 16 (by decide) (by decide)
      (fun i => i=21 ∨ i=77) (fun i => i%8=5%8) db h.rb (by decide +kernel)
    rcases lb with rfl|rfl
    · have dc := h.C.support 96577 (by decide) (canC 5 21) h.bc (by decide +kernel)
      have lc : c=221 := choose 311 (by decide) (by decide)
        (fun i => i=221) (fun i => i%8=5%8 ∧ backC 5 21 i) dc ⟨h.rc,h.testC⟩ (by decide +kernel)
      subst c
      have dd := h.D.support 93 (by decide) (canD 5 21 221) h.cd (by decide +kernel)
      have ld : False := choose 10 (by decide) (by decide)
        (fun i => False) (fun i => i%8=5%8 ∧ backD 5 21 221 i) dd ⟨h.rd,h.testD⟩ (by decide +kernel)
      exact False.elim ld
    · have dc := h.C.support 51 (by decide) (canC 5 77) h.bc (by decide +kernel)
      have lc : False := choose 8 (by decide) (by decide)
        (fun i => False) (fun i => i%8=5%8 ∧ backC 5 77 i) dc ⟨h.rc,h.testC⟩ (by decide +kernel)
      exact False.elim lc
  · have db := h.B.support 77 (by decide) (fun p => ¬ p ∣ 15) h.ab (by decide +kernel)
    have lb : b=7 := choose 9 (by decide) (by decide)
      (fun i => i=7) (fun i => i%8=15%8) db h.rb (by decide +kernel)
    subst b
    have dc := h.C.support 289731 (by decide) (canC 15 7) h.bc (by decide +kernel)
    have lc : c=663 ∨ c=22287 := choose 539 (by decide) (by decide)
      (fun i => i=663 ∨ i=22287) (fun i => i%8=15%8 ∧ backC 15 7 i) dc ⟨h.rc,h.testC⟩ (by decide +kernel)
    rcases lc with rfl|rfl
    · have dd := h.D.support 31 (by decide) (canD 15 7 663) h.cd (by decide +kernel)
      have ld : False := choose 6 (by decide) (by decide)
        (fun i => False) (fun i => i%8=15%8 ∧ backD 15 7 663 i) dd ⟨h.rd,h.testD⟩ (by decide +kernel)
      exact False.elim ld
    · have dd := h.D.support 899 (by decide) (canD 15 7 22287) h.cd (by decide +kernel)
      have ld : False := choose 30 (by decide) (by decide)
        (fun i => False) (fun i => i%8=15%8 ∧ backD 15 7 22287 i) dd ⟨h.rd,h.testD⟩ (by decide +kernel)
      exact False.elim ld

/-- The congruence a x² + b y² ≡ c y² modulo p forces a(c−b) to be a square. -/
private theorem squareTest {p x y X Y : ℕ} (a b c : ℕ) (hp : p.Prime)
    (cy : y.Coprime p) (u : p ∣ X) (v : p ∣ Y)
    (e : a*x^2+b*y^2+X=c*y^2+Y) : Sq p (a*b) (a*c) := by
  let : NeZero p := ⟨hp.ne_zero⟩
  have xx : (X : ZMod p)=0 := (ZMod.natCast_eq_zero_iff _ _).mpr u
  have yy : (Y : ZMod p)=0 := (ZMod.natCast_eq_zero_iff _ _).mpr v
  have h : (a:ZMod p)*(x:ZMod p)^2+b*(y:ZMod p)^2=c*(y:ZMod p)^2 := by
    simpa [xx,yy] using congrArg (fun n : ℕ => (n:ZMod p)) e
  let z := ((a:ZMod p)*(x:ZMod p))*(y:ZMod p)⁻¹
  have hz : z^2=(a:ZMod p)*c-a*b := by
    have eq : ((a:ZMod p)*x)^2=((a:ZMod p)*c-a*b)*(y:ZMod p)^2 := by linear_combination (a:ZMod p)*h
    unfold z
    rw [mul_pow,eq,mul_assoc,← mul_pow,ZMod.coe_mul_inv_eq_one _ cy,one_pow,mul_one]
  refine ⟨⟨z.val,ZMod.val_lt z⟩,?_⟩
  change (z.val^2+a*b)%p=a*c%p
  apply (ZMod.natCast_eq_natCast_iff' _ _ _).mp
  rw [Nat.cast_add,Nat.cast_pow,ZMod.natCast_zmod_val,hz,Nat.cast_mul,Nat.cast_mul,sub_add_cancel]


def Form (X a : ℕ) := ∃ u : ℕ, X=a*u^2

private theorem via {p X Y a b U V : ℕ} (α β γ : ℕ) (pr : p.Prime)
    (fx : Form X a) (fy : Form Y b) (cy : ¬ p ∣ Y) (u : p ∣ U) (v : p ∣ V)
    (e : α*X+β*Y+U=γ*Y+V) : Sq p (α*β*a*b) (α*γ*a*b) := by
  obtain ⟨x,rfl⟩ := fx
  obtain ⟨y,rfl⟩ := fy
  have cp : y.Coprime p := Nat.Coprime.symm (pr.coprime_iff_not_dvd.mpr
    (fun d => cy (dvd_mul_of_dvd_right (d.trans (dvd_pow_self _ (by decide : 2≠0))) _)))
  rw [← mul_assoc α,← mul_assoc β,← mul_assoc γ] at e
  rw [show α*β*a*b=α*a*(β*b) by ring,show α*γ*a*b=α*a*(γ*b) by ring]
  exact squareTest (x:=x) (α*a) (β*b) (γ*b) pr cp u v e

def Separate (A B : ℕ) := ∀ p : ℕ, p.Prime → p ∣ A → ¬ p ∣ B

structure Shifts (A B C D : ℕ) : Prop where
  ab : Separate A B
  bc : Separate B C
  cd : Separate C D
  n7 : ¬ 7 ∣ A
  abc : 2*C+A=3*B
  abd : 4*D+3*A=7*B
  acd : 6*D+A=7*C
  bcd : 2*D+B=3*C
  rb : B%8=A%8
  rc : C%8=A%8
  rd : D%8=A%8

private theorem Form.lift {X a p : ℕ} (f : Form X a) (d : p ∣ a) : p ∣ X := by
  obtain ⟨u,rfl⟩ := f
  exact dvd_mul_of_dvd_left d _

set_option maxHeartbeats 600000 in
theorem Shifts.cert {A B C D a b c d : ℕ} (h : Shifts A B C D)
    (fa : Form A a) (fb : Form B b) (fc : Form C c) (fd : Form D d)
    (sa : Smooth a 7) (sb : Smooth b 13) (sc : Smooth c 25) (sd : Smooth d 49)
    (ra : a%8=A%8) (rb : b%8=B%8) (rc : c%8=C%8) (rd : d%8=D%8) : Data a b c d := by
  have atC (p : ℕ) (pr : p.Prime) (dv : p ∣ C) :
      ¬ p ∣ B ∧ (p=3 ∨ ¬ p ∣ A) ∧ Sq p 0 (3*a*b) ∧ Sq p (2*b*d) 0 := by
    have nb : ¬ p ∣ B := fun db => h.bc p pr db dv
    refine ⟨nb,?_,?_,?_⟩
    · by_cases e : p=3
      · exact Or.inl e
      right
      intro da
      have mul : p ∣ 3*B := by rw [← h.abc];exact dvd_add (dvd_mul_of_dvd_right dv _) da
      exact e ((Nat.prime_dvd_prime_iff_eq pr (by decide : Nat.Prime 3)).mp ((pr.dvd_mul.mp mul).resolve_right nb))
    · simpa only [mul_zero,zero_mul] using via 1 0 3 pr fa fb nb (dvd_mul_of_dvd_right dv 2)
        (dvd_zero _) (by simpa [add_comm] using h.abc)
    · rw [show 2*b*d=2*1*d*b by ring]
      simpa only [mul_zero,zero_mul] using via 2 1 0 pr fd fb nb (dvd_zero _)
        (dvd_mul_of_dvd_right dv 3) (by simpa using h.bcd)
  have atD (p : ℕ) (pr : p.Prime) (dv : p ∣ D) :
      p≠7 ∧ ¬ p ∣ C ∧ (p=3 ∨ ¬ p ∣ B) ∧ Sq p 0 (3*b*c) ∧ Sq p 0 (7*a*c) := by
    have nc : ¬ p ∣ C := fun dc => h.cd p pr dc dv
    refine ⟨?_,nc,?_,?_,?_⟩
    · rintro rfl
      apply h.n7
      apply (Nat.dvd_add_right (dvd_mul_of_dvd_right dv 6)).mp
      rw [h.acd]
      exact dvd_mul_right _ _
    · by_cases e : p=3
      · exact Or.inl e
      right
      intro db
      have mul : p ∣ 3*C := by rw [← h.bcd];exact dvd_add (dvd_mul_of_dvd_right dv _) db
      exact e ((Nat.prime_dvd_prime_iff_eq pr (by decide : Nat.Prime 3)).mp ((pr.dvd_mul.mp mul).resolve_right nc))
    · simpa only [mul_zero,zero_mul] using via 1 0 3 pr fb fc nc (dvd_mul_of_dvd_right dv 2)
        (dvd_zero _) (by simpa [add_comm] using h.bcd)
    · simpa only [mul_zero,zero_mul] using via 1 0 7 pr fa fc nc (dvd_mul_of_dvd_right dv 6)
        (dvd_zero _) (by simpa [add_comm] using h.acd)
  have atA (p : ℕ) (pr : p.Prime) (dv : p ∣ a) : Sq p 0 (6*b*c) ∧ Sq p 0 (28*b*d) := by
    have da := fa.lift dv
    have nb := h.ab p pr da
    constructor
    · rw [show 6*b*c=2*3*c*b by ring]
      simpa only [mul_zero,zero_mul] using via 2 0 3 pr fc fb nb da (dvd_zero _)
        (by simpa using h.abc)
    · rw [show 28*b*d=4*7*d*b by ring]
      simpa only [mul_zero,zero_mul] using via 4 0 7 pr fd fb nb (dvd_mul_of_dvd_right da 3)
        (dvd_zero _) (by simpa using h.abd)
  have atB (p : ℕ) (pr : p.Prime) (dv : p ∣ b) : Sq p (2*a*c) 0 ∧ Sq p (12*a*d) 0 := by
    have db := fb.lift dv
    have na : ¬ p ∣ A := fun da => h.ab p pr da db
    constructor
    · rw [show 2*a*c=2*1*c*a by ring]
      simpa only [mul_zero,zero_mul] using via 2 1 0 pr fc fa na (dvd_zero _)
        (dvd_mul_of_dvd_right db 3) (by simpa using h.abc)
    · rw [show 12*a*d=4*3*d*a by ring]
      simpa only [mul_zero,zero_mul] using via 4 3 0 pr fd fa na (dvd_zero _)
        (dvd_mul_of_dvd_right db 7) (by simpa using h.abd)
  refine ⟨sa,sb,sc,sd,fun p pr db da => h.ab p pr (fa.lift da) (fb.lift db),
    ?_,?_,?_,?_,rb.trans (h.rb.trans ra.symm),rc.trans (h.rc.trans ra.symm),rd.trans (h.rd.trans ra.symm)⟩
  · intro p pr dc
    obtain ⟨nb,ca,s,_⟩ := atC p pr (fc.lift dc)
    exact ⟨fun e => nb (fb.lift e),ca.imp_right (fun v e => v (fa.lift e)),s⟩
  · intro p pr dd
    obtain ⟨n7,nc,cb,s⟩ := atD p pr (fd.lift dd)
    exact ⟨n7,fun e => nc (fc.lift e),cb.imp_right (fun v e => v (fb.lift e)),s⟩
  · intro i pr
    exact ⟨fun da => (atA _ pr da).1,fun db => (atB _ pr db).1⟩
  · intro i pr
    exact ⟨fun da => (atA _ pr da).2,fun db => (atB _ pr db).2,fun dc => (atC _ pr (fc.lift dc)).2.2.2⟩

structure Pack (A B C D E G a b c d e g : ℕ) : Prop where
  init : Shifts A B C D
  fa : Form A a
  fb : Form B b
  fc : Form C c
  fd : Form D d
  fe : Form E e
  fg : Form G g
  rows : Rows a b c d
  se : Smooth e 97
  sg : Smooth g 193
  re : e%8=a%8
  rg : g%4=a%4
  de : Separate D E
  eg : Separate E G
  a1 : 1 < A
  d1 : 1 < D
  smA : ∀ p : ℕ, p.Prime → p ∣ A → p < 7 ∧ p≠2
  smD : ∀ p : ℕ, p.Prime → p ∣ D → p < 49 ∧ p≠2
  ade : 14*E+A=15*D
  bde : 6*E+B=7*D
  cde : 2*E+C=3*D
  aeg : 30*G+A=31*E
  beg : 14*G+B=15*E
  ceg : 6*G+C=7*E
  deg : 2*G+D=3*E

variable {A B C D E G a b c d e g : ℕ}

abbrev testE (a b c d p : ℕ) :=
  ¬ p ∣ d ∧ Sq p 0 (3*c*d) ∧ Sq p 0 (7*b*d) ∧ Sq p 0 (15*a*d)
abbrev testG (a b c d e p : ℕ) :=
  ¬ p ∣ e ∧ Sq p 0 (3*d*e) ∧ Sq p 0 (7*c*e) ∧ Sq p 0 (15*b*e) ∧ Sq p 0 (31*a*e)

private theorem Pack.atE (h : Pack A B C D E G a b c d e g) (p : ℕ) (pr : p.Prime)
    (dv : p ∣ e) : testE a b c d p := by
  have de := h.fe.lift dv
  have nd : ¬ p ∣ D := fun dd => h.de p pr dd de
  refine ⟨fun dd => nd (h.fd.lift dd),?_,?_,?_⟩
  · simpa only [mul_zero,zero_mul] using via 1 0 3 pr h.fc h.fd nd (dvd_mul_of_dvd_right de 2)
      (dvd_zero _) (by simpa [add_comm] using h.cde)
  · simpa only [mul_zero,zero_mul] using via 1 0 7 pr h.fb h.fd nd (dvd_mul_of_dvd_right de 6)
      (dvd_zero _) (by simpa [add_comm] using h.bde)
  · simpa only [mul_zero,zero_mul] using via 1 0 15 pr h.fa h.fd nd (dvd_mul_of_dvd_right de 14)
      (dvd_zero _) (by simpa [add_comm] using h.ade)

private theorem Pack.atG (h : Pack A B C D E G a b c d e g) (p : ℕ) (pr : p.Prime)
    (dv : p ∣ g) : testG a b c d e p := by
  have dg := h.fg.lift dv
  have ne : ¬ p ∣ E := fun de => h.eg p pr de dg
  refine ⟨fun de => ne (h.fe.lift de),?_,?_,?_,?_⟩
  · simpa only [mul_zero,zero_mul] using via 1 0 3 pr h.fd h.fe ne (dvd_mul_of_dvd_right dg 2)
      (dvd_zero _) (by simpa [add_comm] using h.deg)
  · simpa only [mul_zero,zero_mul] using via 1 0 7 pr h.fc h.fe ne (dvd_mul_of_dvd_right dg 6)
      (dvd_zero _) (by simpa [add_comm] using h.ceg)
  · simpa only [mul_zero,zero_mul] using via 1 0 15 pr h.fb h.fe ne (dvd_mul_of_dvd_right dg 14)
      (dvd_zero _) (by simpa [add_comm] using h.beg)
  · simpa only [mul_zero,zero_mul] using via 1 0 31 pr h.fa h.fe ne (dvd_mul_of_dvd_right dg 30)
      (dvd_zero _) (by simpa [add_comm] using h.aeg)

private theorem nine {X : ℕ} (f : Form X 1) (dv : 3 ∣ X) : 9 ∣ X := by
  obtain ⟨u,k⟩ := f
  rw [one_mul,pow_two] at k
  rw [k] at dv ⊢
  have dd : 3 ∣ u := by rcases (by decide : Nat.Prime 3).dvd_mul.mp dv with x|x <;> exact x
  exact Nat.mul_dvd_mul dd dd

private theorem Pack.first (h : Pack A B C D E G 1 b 1 d e g)
    (cases : b=33 ∨ (b=1 ∧ d=1)) : False := by
  obtain ⟨p,pr,dp⟩ := Nat.exists_prime_and_dvd h.a1.ne'
  have sm := h.smA p pr dp
  have nb := h.init.ab p pr dp
  have opts : p=3 ∨ p=5 :=
    (by decide : ∀ i : Fin 7, i.val.Prime → i.val≠2 → i.val=3 ∨ i.val=5) ⟨p,sm.1⟩ pr sm.2
  rcases opts with rfl|rfl
  · have eq := h.init.abc
    have u := nine h.fa dp
    have v := nine h.fc (by clear * - eq dp;omega)
    exact nb (by clear * - u v eq;omega)
  rcases cases with rfl|⟨rfl,rfl⟩
  · have t := via 2 0 3 pr h.fc h.fb nb dp (dvd_zero _) (by simpa using h.init.abc)
    exact (by decide +kernel : ¬ Sq 5 (2*0*1*33) (2*3*1*33)) t
  · have t := via 4 0 7 pr h.fd h.fb nb (dvd_mul_of_dvd_right dp 3) (dvd_zero _)
      (by simpa using h.init.abd)
    exact (by decide +kernel : ¬ Sq 5 (4*0*1*1) (4*7*1*1)) t

private theorem Pack.reverse (h : Pack A B C D E G a b c d e g)
    {p : ℕ} (pr : p.Prime) (dv : p ∣ D) : Sq p (2*c*e) 0 := by
  have nc : ¬ p ∣ C := fun dc => h.init.cd p pr dc dv
  rw [show 2*c*e=2*1*e*c by ring]
  simpa only [mul_zero,zero_mul] using via 2 1 0 pr h.fe h.fc nc (dvd_zero _)
    (dvd_mul_of_dvd_right dv 3) (by simpa using h.cde)

set_option maxHeartbeats 1100000 in
set_option maxRecDepth 16384 in
private theorem Pack.second (h : Pack A B C D E G 1 1 33 1 e g) : False := by
  have dv := h.se.support 1113 (by decide) (testE 1 1 33 1) h.atE (by decide +kernel)
  have opts : e=1 ∨ e=1113 := choose 34 (by decide) (by decide)
    (fun i => i=1 ∨ i=1113) (fun i => i%8=1%8) dv h.re (by decide +kernel)
  rcases opts with rfl|rfl
  · have dc : 11 ∣ C := h.fc.lift (by decide)
    have t := via 2 0 3 (by decide : Nat.Prime 11) h.fe h.fd (h.init.cd 11 (by decide) dc)
      dc (dvd_zero _) (by simpa using h.cde)
    exact (by decide +kernel : ¬ Sq 11 (2*0*1*1) (2*3*1*1)) t
  obtain ⟨p,pr,dp⟩ := Nat.exists_prime_and_dvd h.d1.ne'
  have sm := h.smD p pr dp
  have nc : ¬ p ∣ C := fun dc => h.init.cd p pr dc dp
  have np : ¬ p ∣ 33 := fun du => nc (h.fc.lift du)
  have n7 : p≠7 := by
    rintro rfl
    apply h.init.n7
    apply (Nat.dvd_add_right (dvd_mul_of_dvd_right dp 6)).mp
    rw [h.init.acd]
    exact dvd_mul_right _ _
  have t := via 1 0 3 pr h.fb h.fc nc (dvd_mul_of_dvd_right dp 2) (dvd_zero _)
    (by simpa [add_comm] using h.init.bcd)
  have u := via 1 0 7 pr h.fa h.fc nc (dvd_mul_of_dvd_right dp 6) (dvd_zero _)
    (by simpa [add_comm] using h.init.acd)
  exact (by decide +kernel : ∀ i : Fin 49, i.val.Prime → i.val≠2 → i.val≠7 → ¬ i.val ∣ 33 →
    Sq i.val 0 (3*1*33) → Sq i.val 0 (7*1*33) → Sq i.val (2*33*1113) 0 → False)
      ⟨p,sm.1⟩ pr sm.2 n7 np t u (h.reverse pr dp)

set_option maxHeartbeats 1700000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16384 in
private theorem Pack.third (h : Pack A B C D E G 1 1 1 5217 e g) : False := by
  have dv := h.se.support 23305 (by decide) (testE 1 1 1 5217) h.atE (by decide +kernel)
  have opts : e=1 ∨ e=23305 := choose 153 (by decide) (by decide)
    (fun i => i=1 ∨ i=23305) (fun i => i%8=1%8) dv h.re (by decide +kernel)
  have dp : 47 ∣ D := h.fd.lift (by decide)
  have pr : Nat.Prime 47 := by decide
  rcases opts with rfl|rfl
  · exact (by decide +kernel : ¬ Sq 47 (2*1*1) 0) (h.reverse pr dp)
  have dg := h.sg.support 29103 (by decide) (testG 1 1 1 5217 23305) h.atG (by decide +kernel)
  have t := via 2 0 3 pr h.fg h.fe (h.de 47 pr dp) dp (dvd_zero _) (by simpa using h.deg)
  have pe : 79 ∣ E := h.fe.lift (by decide)
  have ne : ¬ 79 ∣ D := fun dd => h.de 79 (by decide) dd pe
  have u := via 2 1 0 (by decide : Nat.Prime 79) h.fg h.fd ne (dvd_zero _)
    (dvd_mul_of_dvd_right pe 3) (by simpa using h.deg)
  exact choose 171 (by decide) (by decide) (fun _ => False)
    (fun i => i%4=1%4 ∧ Sq 47 (2*0*i*23305) (2*3*i*23305) ∧ Sq 79 (2*1*i*5217) (2*0*i*5217))
    dg ⟨h.rg,t,u⟩ (by decide +kernel)

theorem Pack.reject (h : Pack A B C D E G a b c d e g) : False := by
  rcases h.rows with ⟨rfl,⟨rfl, ⟨rfl, rfl|rfl⟩ | ⟨rfl,rfl⟩⟩ | ⟨rfl,rfl⟩⟩
  · exact h.first (Or.inr ⟨rfl,rfl⟩)
  · exact h.third
  · exact h.second
  · exact h.first (Or.inl rfl)

def Allowed (n N : ℕ) := ∀ p : ℕ, p.Prime → p ∣ n → p < N ∧ p≠2

private theorem decompose {X n : ℕ} (ok : Allowed X n) :
    ∃ k : ℕ, Form X k ∧ Smooth k n ∧ k%8=X%8 := by
  obtain ⟨k,u,e,sf⟩ := Nat.sq_mul_squarefree X
  have dv : k ∣ X := ⟨u^2,by rw [mul_comm];exact e.symm⟩
  have h2 : ¬ 2 ∣ X := fun d => (ok 2 Nat.prime_two d).2 rfl
  have ho : Odd u := (Nat.odd_iff.mpr (by omega : X%2=1)).of_dvd_nat
    (by rw [← e];exact dvd_mul_of_dvd_left (dvd_pow_self _ (by decide : 2 ≠ 0)) _)
  have sq : u^2%8=1 := by
    have h := Nat.odd_iff.mp ho
    rw [pow_two,Nat.mul_mod]
    have : u%8 = 1 ∨ u%8 = 3 ∨ u%8 = 5 ∨ u%8 = 7 := by omega
    rcases this with v | v | v | v <;> rw [v]
  refine ⟨k,⟨u,e.symm.trans (mul_comm _ _)⟩,⟨sf,fun p pr dp => ok p pr (dp.trans dv)⟩,?_⟩
  rw [← e,Nat.mul_mod,sq,one_mul,Nat.mod_mod]

set_option maxHeartbeats 600000 in
theorem noSix {x r : ℕ} (cop : x.Coprime (16*r)) (full : 4 ∣ r) (big : 1 < x)
    (oA : Allowed (x+32*r) 7) (oB : Allowed (x+16*r) 13) (oC : Allowed (x+8*r) 25)
    (oD : Allowed (x+4*r) 49) (oE : Allowed (x+2*r) 97) (oG : Allowed (x+r) 193) : False := by
  have gap (u : ℕ) (du : u ∣ 16*r) : Separate (x+2*u) (x+u) := by
    intro p pr da db
    have sm : p ∣ u := (Nat.dvd_add_right db).mp (by rwa [show x+u+u=x+2*u by omega])
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,pr,(Nat.dvd_add_left sm).mp db,sm.trans du⟩) cop
  have h : Shifts (x+32*r) (x+16*r) (x+8*r) (x+4*r) := by
    refine ⟨?_,?_,?_,fun dv => (by have := (oA 7 (by decide) dv).1;omega),?_,?_,?_,?_,?_,?_,?_⟩
    · rw [show 32*r=2*(16*r) by omega]
      exact gap _ (dvd_refl _)
    · rw [show 16*r=2*(8*r) by omega]
      exact gap _ ⟨2,by omega⟩
    · rw [show 8*r=2*(4*r) by omega]
      exact gap _ ⟨4,by omega⟩
    all_goals omega
  obtain ⟨a,fa,sa,ra⟩ := decompose oA
  obtain ⟨b,fb,sb,rb⟩ := decompose oB
  obtain ⟨c,fc,sc,rc⟩ := decompose oC
  obtain ⟨d,fd,sd,rd⟩ := decompose oD
  obtain ⟨e,fe,se,re⟩ := decompose oE
  obtain ⟨g,fg,sg,rg⟩ := decompose oG
  have rows := classify (h.cert fa fb fc fd sa sb sc sd ra rb rc rd)
  refine Pack.reject ⟨h,fa,fb,fc,fd,fe,fg,rows,se,sg,?_,?_,?_,?_,?_,?_,oA,oD,?_,?_,?_,?_,?_,?_,?_⟩
  · clear * - re ra full
    omega
  · clear * - rg ra full
    omega
  · rw [show 4*r=2*(2*r) by omega]
    exact gap _ ⟨8,by omega⟩
  · exact gap _ (dvd_mul_left r 16)
  all_goals clear * - big;omega

private theorem primitive (x t : ℕ) (odd : Odd x) (full : 64 ∣ t) (cop : x.Coprime t)
    (lo : 8*t ≤ x) (lt : x < 12*t) : ∃ n : ℕ, 0 < n ∧ (3*x+n) ∣ 3*t*n.totient := by
  by_contra none
  have ok (k u : ℕ) (kp : 0 < k) (eq : k*u=2*t) (even : 2 ∣ u) : Allowed (x+u) (6*k+1) := by
    intro p pr dp
    refine ⟨?_,by rintro rfl;have := odd.not_two_dvd_nat;omega⟩
    by_contra! large
    have huge : 6*k ≤ p-1 := by omega
    have high := Nat.mul_le_mul_right u huge
    rw [mul_assoc,eq] at high
    have small : x < (p-1)*u := by omega
    have dv : p ∣ (p-1)*u-x := by
      rw [Nat.sub_mul,one_mul,Nat.sub_sub,add_comm u x]
      exact Nat.dvd_sub (dvd_mul_right _ _) dp
    have phi := Nat.totient_dvd_of_dvd (Nat.mul_dvd_mul_left 3 dv)
    have cp := (Nat.coprime_primes (by decide : Nat.Prime 3) pr).mpr (by omega)
    rw [Nat.totient_mul cp,Nat.totient_prime pr,show Nat.totient 3=2 by decide] at phi
    apply none
    refine ⟨3*((p-1)*u-x),by omega,?_⟩
    rw [← mul_add,Nat.add_sub_of_le small.le,mul_assoc 3]
    apply Nat.mul_dvd_mul_left
    apply dvd_trans _ (Nat.mul_dvd_mul_left t phi)
    exact ⟨k,by calc
      t*(2*(p-1)) = (p-1)*(2*t) := by ring
      _ = (p-1)*u*k := by rw [← eq];ring⟩
  obtain ⟨r,er⟩ : ∃ r : ℕ, t=16*r := by exact (by omega : 16 ∣ t)
  have big : 1 < x := by omega
  apply noSix (r:=r) (by rwa [← er]) (by omega) big
  · exact ok 1 _ (by decide) (by omega) (by omega)
  · exact ok 2 _ (by decide) (by omega) (by omega)
  · exact ok 4 _ (by decide) (by omega) (by omega)
  · exact ok 8 _ (by decide) (by omega) (by omega)
  · exact ok 16 _ (by decide) (by omega) (by omega)
  · exact ok 32 _ (by decide) (by omega) (by omega)

theorem solve (x t : ℕ) (odd : Odd x) (full : 64 ∣ t)
    (lo : 8*t ≤ x) (lt : x < 12*t) : ∃ n : ℕ, 0 < n ∧ (3*x+n) ∣ 3*t*n.totient := by
  let v := x.gcd t
  have op : 0 < x := by have := odd.not_two_dvd_nat;omega
  have vp : 0 < v := Nat.gcd_pos_of_pos_left _ op
  have ov : Odd v := odd.of_dvd_nat (Nat.gcd_dvd_left _ _)
  have cp : Nat.Coprime 64 v := by
    change Nat.Coprime (2^6) v
    exact ov.coprime_two_left.pow_left _
  have ex : x=v*(x/v) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
  have et : t=v*(t/v) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)).symm
  have high := cp.dvd_of_dvd_mul_left (show 64 ∣ v*(t/v) by rwa [← et])
  have o := odd.of_dvd_nat (show x/v ∣ x from ⟨v,by rw [mul_comm];exact ex⟩)
  have low : 8*(t/v) ≤ x/v := by
    apply Nat.le_of_mul_le_mul_left _ vp
    rwa [← ex,mul_left_comm,← et]
  have up : x/v < 12*(t/v) := by
    have aux : v*(x/v) < v*(12*(t/v)) := by rwa [← ex,mul_left_comm,← et]
    exact lt_of_mul_lt_mul_left aux (Nat.zero_le _)
  obtain ⟨w,hw,dv⟩ := primitive (x/v) (t/v) o high (Nat.coprime_div_gcd_div_gcd vp) low up
  refine ⟨v*w,by positivity,?_⟩
  rw [show 3*x+v*w=v*(3*(x/v)+w) by rw [mul_add,mul_left_comm,← ex],
    show 3*t*(v*w).totient=v*(3*(t/v)*(v*w).totient) by rw [← mul_assoc v,mul_left_comm v,← et]]
  exact Nat.mul_dvd_mul_left _ (dv.trans (Nat.mul_dvd_mul_left _
    (Nat.totient_dvd_of_dvd (dvd_mul_left _ _))))

end SunTripleShift

theorem OMA.solution : OMA.R_mo_303516_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := SunTripleShift.solve
