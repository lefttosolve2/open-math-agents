import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3_H2_R1
import Mathlib.Data.Nat.Squarefree
import Mathlib.FieldTheory.Finite.Basic

/-! An absolute bound for the level-ten exponent of 2 in the assigned unitary-perfect family. -/

/- A fixed divisor of the repeated-prime source in the level-ten branch. -/

namespace CompulsoryCut

open scoped BigOperators

namespace SourceAllocation

/- The four lemmas below are from the merged sibling reduction
Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R2.H1.R1.H1.R1. They are
included here because the assigned parent module is on a separate branch. -/

lemma allocate_powers {U V b e : ℕ} (E : U*V=2^b*257^e) :
    ∃ i j i' j' : ℕ, U=2^i*257^j ∧ V=2^i'*257^j' ∧ i+i'=b ∧ j+j'=e := by
  have divides : U∣2^b*257^e := E ▸ dvd_mul_right U V
  obtain ⟨u,v,hu,hv,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul divides
  obtain ⟨i,hi,rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hu
  obtain ⟨j,hj,rfl⟩ := (Nat.dvd_prime_pow (by norm_num : Nat.Prime 257)).mp hv
  have ib : i+(b-i)=b := by omega
  have je : j+(e-j)=e := by omega
  refine ⟨i,j,b-i,e-j,rfl,?_,ib,je⟩
  apply Nat.eq_of_mul_eq_mul_left (by positivity : 0<2^i*257^j)
  calc (2^i*257^j)*V = 2^b*257^e := E
       _ = (2^i*257^j)*(2^(b-i)*257^(e-j)) := by
         conv_lhs => rw [← ib, ← je, pow_add, pow_add]
         ring

lemma allocation {P : Finset ℕ} {U V b e : ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p≠2 ∧ p≠257)
    (E : U*V*(∏ p ∈ P, (p+1))=2^b*257^e*(∏ p ∈ P, p)) :
    ∃ X ⊆ P, ∃ i j i' j' : ℕ,
      U*(∏ p ∈ X, (p+1))=2^i*257^j*(∏ p ∈ X, p) ∧
      V*(∏ p ∈ P \ X, (p+1))=2^i'*257^j'*(∏ p ∈ P \ X, p) ∧
      i+i'=b ∧ j+j'=e := by
  induction P using Finset.induction_on_max generalizing U V with
  | empty =>
    simpa using (show ∃ X ⊆ (∅ : Finset ℕ), ∃ i j i' j' : ℕ,
      U*(∏ p ∈ X, (p+1))=2^i*257^j*(∏ p ∈ X, p) ∧
      V=2^i'*257^j' ∧ i+i'=b ∧ j+j'=e from by
      obtain ⟨i,j,i',j',hU,hV,hb,he⟩ := allocate_powers (by simpa using E)
      exact ⟨∅,by simp,i,j,i',j',by simpa using hU,hV,hb,he⟩)
  | insert p S hlt ih =>
    have hps : p∉S := fun h => (lt_irrefl p) (hlt p h)
    have hp := (hP p (Finset.mem_insert_self ..)).1
    have po := Nat.odd_iff.mp (hp.odd_of_ne_two (hP p (Finset.mem_insert_self ..)).2.1)
    have hs : ∀ t ∈ S, t.Prime ∧ t≠2 ∧ t≠257 := fun t ht => hP t (Finset.mem_insert_of_mem ht)
    simp only [Finset.prod_insert hps] at E
    have rest : ¬p ∣ ∏ t ∈ S, (t+1) := by
      intro hd
      obtain ⟨t,ht,htd⟩ := hp.prime.exists_mem_finset_dvd hd
      have htlt := hlt t ht
      have to_ := Nat.odd_iff.mp ((hs t ht).1.odd_of_ne_two (hs t ht).2.1)
      have tle := Nat.le_of_dvd (Nat.succ_pos t) htd
      omega
    have not_next : ¬p∣p+1 := fun H => hp.ne_one (Nat.dvd_one.mp ((Nat.dvd_add_right (dvd_refl p)).mp H))
    have hd : p∣U*V*((p+1)*∏ t ∈ S, (t+1)) := by
      rw [E]
      exact (dvd_mul_right p _).mul_left _
    have left_or_right := hp.dvd_mul.mp ((hp.dvd_mul.mp hd).resolve_right
      (fun H => (hp.dvd_mul.mp H).elim not_next rest))
    have reduce {A B : ℕ}
        (H : (p*A)*B*((p+1)*∏ t ∈ S, (t+1))=2^b*257^e*(p*∏ t ∈ S, t)) :
        (A*(p+1))*B*(∏ t ∈ S, (t+1))=2^b*257^e*(∏ t ∈ S, t) := by
      apply Nat.eq_of_mul_eq_mul_left hp.pos
      simpa only [mul_assoc,mul_comm,mul_left_comm] using H
    rcases left_or_right with ⟨u,rfl⟩|⟨v,rfl⟩
    · obtain ⟨X,hX,i,j,i',j',hU,hV,hb,he⟩ := ih hs (reduce E)
      have hpx : p∉X := fun H => hps (hX H)
      have comp : insert p S \ insert p X = S \ X := by
        ext t
        simp only [Finset.mem_sdiff,Finset.mem_insert]
        by_cases eq : t=p
        · subst t; simp [hps]
        · simp [eq]
      refine ⟨insert p X,Finset.insert_subset_insert p hX,i,j,i',j',?_,?_,hb,he⟩
      · simp only [Finset.prod_insert hpx]
        simpa only [mul_assoc,mul_comm,mul_left_comm] using congrArg (p*·) hU
      · simpa only [comp] using hV
    · have swapped : (p*v)*U*((p+1)*∏ t ∈ S, (t+1))=2^b*257^e*(p*∏ t ∈ S, t) := by
        simpa only [mul_assoc,mul_comm,mul_left_comm] using E
      have back : U*(v*(p+1))*(∏ t ∈ S, (t+1))=2^b*257^e*(∏ t ∈ S, t) := by
        simpa only [mul_assoc,mul_comm,mul_left_comm] using reduce swapped
      obtain ⟨X,hX,i,j,i',j',hU,hV,hb,he⟩ := ih hs back
      have hpx : p∉X := fun H => hps (hX H)
      have hpc : p∉S\X := fun H => hps (Finset.mem_sdiff.mp H).1
      refine ⟨X,hX.trans (Finset.subset_insert _ _),i,j,i',j',hU,?_,hb,he⟩
      rw [Finset.insert_sdiff_of_notMem _ hpx]
      simp only [Finset.prod_insert hpc]
      simpa only [mul_assoc,mul_comm,mul_left_comm] using congrArg (p*·) hV



lemma greatest_obstruction {p i j : ℕ} {A B : Finset ℕ} (hp : p.Prime)
    (h2 : p ≠ 2) (hz : p ≠ 257) (notB : p ∉ B) (bprime : ∀ q ∈ B, q.Prime)
    (aodd : ∀ q ∈ A, Odd q) (atop : ∀ q ∈ A, q≤p) :
    ¬ p ∣ 2^i*257^j*(∏ q ∈ B,q)*(∏ q ∈ A,(q+1)) := by
  intro h
  rcases hp.dvd_mul.mp h with h|h
  · rcases hp.dvd_mul.mp h with h|h
    · rcases hp.dvd_mul.mp h with h|h
      · exact h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h))
      · exact hz ((Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 257)).mp (hp.dvd_of_dvd_pow h))
    · obtain ⟨q,hq,hd⟩ := hp.prime.exists_mem_finset_dvd h
      have eq := (Nat.prime_dvd_prime_iff_eq hp (bprime q hq)).mp hd
      exact notB (eq ▸ hq)
  · obtain ⟨q,hq,hd⟩ := hp.prime.exists_mem_finset_dvd h
    have lo := Nat.le_of_dvd (Nat.succ_pos q) hd
    have hi := atop q hq
    have op := Nat.odd_iff.mp (hp.odd_of_ne_two h2)
    have oq := Nat.odd_iff.mp (aodd q hq)
    have eq : q=p := by omega
    subst q
    exact hp.ne_one (Nat.dvd_one.mp ((Nat.dvd_add_right (dvd_refl p)).mp hd))

theorem source_unique {X Z : Finset ℕ} {U i j k l : ℕ}
    (hx : ∀ p ∈ X, p.Prime ∧ p≠2 ∧ p≠257) (hz : ∀ p ∈ Z, p.Prime ∧ p≠2 ∧ p≠257)
    (bx : U*(∏ p ∈ X,(p+1))=2^i*257^j*(∏ p ∈ X,p))
    (bz : U*(∏ p ∈ Z,(p+1))=2^k*257^l*(∏ p ∈ Z,p)) : X=Z ∧ i=k ∧ j=l := by
  let I := X∩Z
  let A := X\I
  let B := Z\I
  have ix : I⊆X := Finset.inter_subset_left
  have iz : I⊆Z := Finset.inter_subset_right
  have pa t (h : t∈A) := hx t (Finset.mem_sdiff.mp h).1
  have pb t (h : t∈B) := hz t (Finset.mem_sdiff.mp h).1
  have dis : Disjoint A B := Finset.disjoint_left.mpr (by
    intro t ha hb
    exact (Finset.mem_sdiff.mp ha).2 (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp ha).1,(Finset.mem_sdiff.mp hb).1⟩))
  have cross : 2^i*257^j*(∏ p ∈ A,p)*(∏ p ∈ B,(p+1)) =
      2^k*257^l*(∏ p ∈ B,p)*(∏ p ∈ A,(p+1)) := by
    have raw : (2^i*257^j*(∏ p ∈ X,p))*(∏ p ∈ Z,(p+1)) =
        (2^k*257^l*(∏ p ∈ Z,p))*(∏ p ∈ X,(p+1)) := by rw [← bx,← bz]; ring
    rw [← Finset.prod_sdiff (f:=fun p : ℕ => p) ix,
      ← Finset.prod_sdiff (f:=fun p : ℕ => p) iz,
      ← Finset.prod_sdiff (f:=fun p : ℕ => p+1) ix,
      ← Finset.prod_sdiff (f:=fun p : ℕ => p+1) iz] at raw
    have di : 0 < ∏ p ∈ I,p := Finset.prod_pos (fun p h => (hx p (ix h)).1.pos)
    have ni : 0 < ∏ p ∈ I,(p+1) := Finset.prod_pos (fun p _ => Nat.succ_pos p)
    apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos di ni)
    simpa only [A,B,mul_assoc,mul_left_comm,mul_comm] using raw
  have empty : ¬(A∪B).Nonempty := by
    intro nonempty
    let p := (A∪B).max' nonempty
    have pm : p∈A∪B := Finset.max'_mem _ _
    have top (q : ℕ) (hq : q∈A∪B) : q≤p := Finset.le_max' _ q hq
    rcases Finset.mem_union.mp pm with ha|hb
    · obtain ⟨prime,two,z⟩ := pa p ha
      have hd := ((Finset.dvd_prod_of_mem (fun q : ℕ => q) ha).mul_left (2^i*257^j)).mul_right (∏ q ∈ B,(q+1))
      rw [cross] at hd
      exact greatest_obstruction prime two z (Finset.disjoint_left.mp dis ha)
        (fun q h => (pb q h).1) (fun q h => (pa q h).1.odd_of_ne_two (pa q h).2.1)
        (fun q h => top q (Finset.mem_union_left B h)) hd
    · obtain ⟨prime,two,z⟩ := pb p hb
      have hd := ((Finset.dvd_prod_of_mem (fun q : ℕ => q) hb).mul_left (2^k*257^l)).mul_right (∏ q ∈ A,(q+1))
      rw [← cross] at hd
      exact greatest_obstruction prime two z (Finset.disjoint_left.mp dis.symm hb)
        (fun q h => (pa q h).1) (fun q h => (pb q h).1.odd_of_ne_two (pb q h).2.1)
        (fun q h => top q (Finset.mem_union_right A h)) hd
  have eq : X=Z := by
    ext p
    constructor
    · intro h
      by_contra off
      exact empty ⟨p,Finset.mem_union_left B (Finset.mem_sdiff.mpr ⟨h,fun hi => off (iz hi)⟩)⟩
    · intro h
      by_contra off
      exact empty ⟨p,Finset.mem_union_right A (Finset.mem_sdiff.mpr ⟨h,fun hi => off (ix hi)⟩)⟩
  subst Z
  have pos : 0 < ∏ p ∈ X,p := Finset.prod_pos (fun p h => (hx p h).1.pos)
  have equal_weights := Nat.eq_of_mul_eq_mul_right pos (bx.symm.trans bz)
  have factor (c d : ℕ) : (2^c*257^d).factorization =
      Finsupp.single 2 c + Finsupp.single 257 d := by
    rw [Nat.factorization_mul (by positivity) (by positivity),Nat.prime_two.factorization_pow,
      (by norm_num : Nat.Prime 257).factorization_pow]
  have f := congrArg Nat.factorization equal_weights
  rw [factor,factor] at f
  have two := congrArg (fun g : ℕ →₀ ℕ => g 2) f
  have z := congrArg (fun g : ℕ →₀ ℕ => g 257) f
  exact ⟨rfl,by simpa using two,by simpa using z⟩

end SourceAllocation

abbrev B : ℕ := (257 ^ 1024 + 1) / 2

lemma two_mul_B : 2 * B = 257 ^ 1024 + 1 := by decide +kernel

/-- Any ordinary prime dividing a source's numerator belongs to that source's color. -/
theorem mem_of_dvd_source {S : Finset ℕ} {U t s p : ℕ}
    (primes : ∀ r ∈ S, r.Prime)
    (cut : U * (∏ r ∈ S, (r + 1)) = 2 ^ t * 257 ^ s * (∏ r ∈ S, r))
    (hp : p.Prime) (hp2 : p ≠ 2) (hp257 : p ≠ 257) (hd : p ∣ U * (∏ r ∈ S, (r + 1))) :
    p ∈ S := by
  rw [cut] at hd
  rcases hp.dvd_mul.mp hd with h | h
  · rcases hp.dvd_mul.mp h with h | h
    · exact False.elim (hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h)))
    · exact False.elim (hp257 ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow h)))
  · obtain ⟨r,hr,hdv⟩ := hp.prime.exists_mem_finset_dvd h
    exact ((Nat.prime_dvd_prime_iff_eq hp (primes r hr)).mp hdv) ▸ hr

/-- Parent and child primes in the ordinary divisor graph have the same color. -/
theorem child_mem {S : Finset ℕ} {U t s p q : ℕ}
    (primes : ∀ r ∈ S, r.Prime)
    (cut : U * (∏ r ∈ S, (r + 1)) = 2 ^ t * 257 ^ s * (∏ r ∈ S, r))
    (hp : p.Prime) (hp2 : p ≠ 2) (hp257 : p ≠ 257) (hq : q ∈ S) (child : p ∣ q + 1) :
    p ∈ S :=
  mem_of_dvd_source primes cut hp hp2 hp257
    ((child.trans (Finset.dvd_prod_of_mem (fun r : ℕ => r + 1) hq)).mul_left U)

/-- The global unitary-perfect identity gives a strict abundance bound on every subset. -/
lemma subproduct_lt_two {P Y : Finset ℕ} {a e : ℕ} (hY : Y ⊆ P)
    (bal : (2 ^ a + 1) * (1 + 257 ^ e) * (∏ p ∈ P, (p + 1)) =
      2 ^ (a + 1) * 257 ^ e * (∏ p ∈ P, p)) :
    (∏ p ∈ Y, (p + 1)) < 2 * (∏ p ∈ Y, p) := by
  have full : (∏ p ∈ P, (p + 1)) < 2 * (∏ p ∈ P, p) := by
    apply Nat.lt_of_mul_lt_mul_left (a := 2 ^ a * 257 ^ e)
    calc
      _ < (2 ^ a + 1) * (1 + 257 ^ e) * (∏ p ∈ P, (p + 1)) :=
        Nat.mul_lt_mul_of_pos_right
          ((Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (by positivity : 0 < (257 : ℕ) ^ e)).trans_le
            (Nat.mul_le_mul_left _ (Nat.le_add_left _ _)))
          (Finset.prod_pos fun p _ => Nat.succ_pos p)
      _ = _ := by rw [bal, pow_succ]; ring
  have inc : (∏ p ∈ P \ Y, p) ≤ ∏ p ∈ P \ Y, (p + 1) :=
    Finset.prod_le_prod' fun p _ => Nat.le_succ p
  apply Nat.lt_of_mul_lt_mul_left (a := ∏ p ∈ P \ Y, p)
  calc
    _ ≤ (∏ p ∈ P \ Y, (p + 1)) * (∏ p ∈ Y, (p + 1)) := Nat.mul_le_mul_right _ inc
    _ = ∏ p ∈ P, (p + 1) := Finset.prod_sdiff hY
    _ < 2 * (∏ p ∈ P, p) := full
    _ = _ := by rw [← Finset.prod_sdiff (f := fun p : ℕ => p) hY]; ring

/-- The first source uses at least one factor of two. -/
lemma positive_dyadic_weight {Y : Finset ℕ} {t s : ℕ}
    (primes : ∀ p ∈ Y, p.Prime ∧ p ≠ 2)
    (cut : B * (∏ p ∈ Y, (p + 1)) = 2 ^ t * 257 ^ s * (∏ p ∈ Y, p)) :
    0 < t := by
  by_contra! hz
  have ht : t = 0 := by omega
  subst t
  simp only [pow_zero, one_mul] at cut
  rcases Y.eq_empty_or_nonempty with rfl | ⟨p,hp⟩
  · simp only [Finset.prod_empty, mul_one] at cut
    cases s with
    | zero =>
      have : B ≠ 1 := by decide +kernel
      exact this (by simpa only [pow_zero] using cut)
    | succ s =>
      have : ¬ 257 ∣ B := by decide +kernel
      exact this (cut ▸ dvd_pow_self _ (by omega))
  · have oddp := Nat.odd_iff.mp ((primes p hp).1.odd_of_ne_two (primes p hp).2)
    have evenp : 2 ∣ p + 1 := by omega
    have hd := (evenp.trans (Finset.dvd_prod_of_mem (fun q : ℕ => q + 1) hp)).mul_left B
    rw [cut] at hd
    rcases Nat.prime_two.dvd_mul.mp hd with h | h
    · exact (by decide : ¬ 2 ∣ 257) (Nat.prime_two.dvd_of_dvd_pow h)
    · obtain ⟨q,hq,hdiv⟩ := Nat.prime_two.prime.exists_mem_finset_dvd h
      exact (primes q hq).2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (primes q hq).1).mp hdiv).symm

/-- The selected subset has abundance strictly above one. -/
lemma numerator_gt_denominator {Y : Finset ℕ} {t s : ℕ}
    (primes : ∀ p ∈ Y, p.Prime ∧ p ≠ 2)
    (cut : B * (∏ p ∈ Y, (p + 1)) = 2 ^ t * 257 ^ s * (∏ p ∈ Y, p)) :
    (∏ p ∈ Y, p) < ∏ p ∈ Y, (p + 1) := by
  have ht := positive_dyadic_weight primes cut
  apply Finset.prod_lt_prod_of_nonempty (fun p hp => (primes p hp).1.pos) (fun p _ => Nat.lt_succ_self p)
  by_contra! he
  rw [he] at cut
  simp only [Finset.prod_empty, mul_one] at cut
  exact (by decide +kernel : ¬ 2 ∣ B) (cut ▸ (dvd_pow_self 2 ht.ne').mul_right (257 ^ s))

/-- The compulsory source leaves a positive deficit from exponent 1024. -/
lemma weight_lt_level {Y : Finset ℕ} {t s : ℕ}
    (primes : ∀ p ∈ Y, p.Prime ∧ p ≠ 2)
    (mass : (∏ p ∈ Y, (p + 1)) < 2 * (∏ p ∈ Y, p))
    (cut : B * (∏ p ∈ Y, (p + 1)) = 2 ^ t * 257 ^ s * (∏ p ∈ Y, p)) :
    s < 1024 := by
  have ht := positive_dyadic_weight primes cut
  have bound : 2 ^ t * 257 ^ s < 2 * B := by
    apply Nat.lt_of_mul_lt_mul_right (a := ∏ p ∈ Y, p)
    rw [← cut]
    calc
      _ < B * (2 * (∏ p ∈ Y, p)) :=
        Nat.mul_lt_mul_of_pos_left mass (by decide +kernel : 0 < B)
      _ = _ := by ring
  rw [two_mul_B] at bound
  by_contra! hs
  have ge := Nat.pow_le_pow_right (by decide : 0 < 257) hs
  have ge' : 2 ≤ 2 ^ t := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) ht
  have := Nat.mul_le_mul ge' ge
  have pos : 0 < (257 : ℕ) ^ 1024 := by positivity
  omega

abbrev ordinary (n : ℕ) : Finset ℕ :=
  (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({257} : Finset ℕ))

/-- The ordinary factors are simple odd primes and obey the global product identity. -/
theorem ordinary_facts {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (repeated : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257) :
    (∀ p ∈ ordinary n, p.Prime ∧ p ≠ 2 ∧ p ≠ 257) ∧
      (2 ^ n.factorization 2 + 1) * (1 + 257 ^ n.factorization 257) *
        (∏ p ∈ ordinary n, (p + 1)) =
      2 ^ (n.factorization 2 + 1) * 257 ^ n.factorization 257 * (∏ p ∈ ordinary n, p) := by
  obtain ⟨hzn,hs⟩ :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.simple_of_unique_repeated hn.2.ne' repeated
  have hz : 257 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num,hzn,hn.2.ne'⟩
  obtain ⟨primes,bal⟩ :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.kernel_balance_one hn hz (by decide) hs
  refine ⟨?_,bal⟩
  intro p hp
  exact ⟨(primes p hp).1,(primes p hp).2,fun he => (Finset.mem_filter.mp hp).2 (by simp [he])⟩

noncomputable def abundance (S : Finset ℕ) : ℚ :=
  ((∏ p ∈ S, (p + 1) : ℕ) : ℚ) / ((∏ p ∈ S, p : ℕ) : ℚ)

theorem abundance_eq_prod {S : Finset ℕ} (hS : ∀ p ∈ S, 0 < p) :
    abundance S = ∏ p ∈ S, (1 + 1 / (p : ℚ)) := by
  unfold abundance
  push_cast
  rw [← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  have hn : (p : ℚ) ≠ 0 := by exact_mod_cast (hS p hp).ne'
  field_simp

private lemma rational_of_parts {A E u v x y : ℕ} (ha : 0 < A) (he : 0 < E)
    (hv : 0 < v) (hy : 0 < y)
    (h : (A + 1) * (1 + E) * (u * x) = 2 * A * E * (v * y)) :
    ((u : ℚ) / v) * ((x : ℚ) / y) * (1 + 1 / (A : ℚ)) * (1 + 1 / (E : ℚ)) = 2 := by
  have hq : ((A : ℚ) + 1) * (1 + (E : ℚ)) * ((u : ℚ) * x) =
      2 * A * E * ((v : ℚ) * y) := by exact_mod_cast h
  have hA : (A : ℚ) ≠ 0 := by exact_mod_cast ha.ne'
  have hE : (E : ℚ) ≠ 0 := by exact_mod_cast he.ne'
  have hV : (v : ℚ) ≠ 0 := by exact_mod_cast hv.ne'
  have hY : (y : ℚ) ≠ 0 := by exact_mod_cast hy.ne'
  field_simp [hA,hE,hV,hY]
  linear_combination hq

theorem global_abundance {P Y : Finset ℕ} {a e : ℕ} (hY : Y ⊆ P)
    (hP : ∀ p ∈ P, 0 < p)
    (bal : (2 ^ a + 1) * (1 + 257 ^ e) * (∏ p ∈ P, (p + 1)) =
      2 ^ (a + 1) * 257 ^ e * (∏ p ∈ P, p)) :
    abundance Y * abundance (P \ Y) * (1 + 1 / (2 : ℚ) ^ a) *
      (1 + 1 / (257 : ℚ) ^ e) = 2 := by
  have vp := Finset.prod_pos (fun p hp => hP p (hY hp))
  have yp := Finset.prod_pos (s := P \ Y) (fun p hp => hP p (Finset.mem_sdiff.mp hp).1)
  have h := rational_of_parts (A := 2 ^ a) (E := 257 ^ e)
    (u := ∏ p ∈ Y, (p + 1)) (x := ∏ p ∈ P \ Y, (p + 1)) (by positivity) (by positivity) vp yp
  simp only [Nat.cast_pow, Nat.cast_ofNat] at h
  apply h
  simpa only [← Finset.prod_sdiff (f := fun p : ℕ => p + 1) hY,
    ← Finset.prod_sdiff (f := fun p : ℕ => p) hY, pow_succ, mul_assoc, mul_comm, mul_left_comm] using bal

/-- The support and weights of the compulsory source are uniquely determined.
The other source receives both the dyadic input and the remaining repeated-prime input. -/
theorem of_unitary_perfect {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (repeated : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257)
    (level : n.factorization 257 % 2048 = 1024) :
    ∃ K : ℕ, 1 + 257 ^ n.factorization 257 = B * K ∧
    ∃ Y ⊆ ordinary n, ∃ t s u v : ℕ,
      B * (∏ p ∈ Y, (p + 1)) = 2 ^ t * 257 ^ s * (∏ p ∈ Y, p) ∧
      ((2 ^ n.factorization 2 + 1) * K) * (∏ p ∈ ordinary n \ Y, (p + 1)) =
        2 ^ u * 257 ^ v * (∏ p ∈ ordinary n \ Y, p) ∧
      t + u = n.factorization 2 + 1 ∧ s + v = n.factorization 257 ∧ 0 < t ∧ s < 1024 ∧
      ∀ Z ⊆ ordinary n, ∀ k l : ℕ,
        B * (∏ p ∈ Z, (p + 1)) = 2 ^ k * 257 ^ l * (∏ p ∈ Z, p) →
          Z = Y ∧ k = t ∧ l = s := by
  obtain ⟨hP,bal⟩ := ordinary_facts hn repeated
  have first : B ∣ 1 + 257 ^ 1024 := ⟨2,by simpa only [mul_comm,add_comm] using two_mul_B.symm⟩
  have full := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.one_add_pow_dvd_of_odd_mul
    (z := 257) (e0 := 1024) level
  obtain ⟨K,hK⟩ := first.trans full
  have split : B * ((2 ^ n.factorization 2 + 1) * K) * (∏ p ∈ ordinary n, (p + 1)) =
      2 ^ (n.factorization 2 + 1) * 257 ^ n.factorization 257 * (∏ p ∈ ordinary n, p) := by
    simpa only [ordinary, hK, mul_assoc, mul_comm, mul_left_comm] using bal
  obtain ⟨Y,hY,t,s,u,v,bc,cc,du,ds⟩ :=
    SourceAllocation.allocation hP split
  have oddY : ∀ p ∈ Y, p.Prime ∧ p ≠ 2 := fun p hp => ⟨(hP p (hY hp)).1,(hP p (hY hp)).2.1⟩
  have mass := subproduct_lt_two hY bal
  refine ⟨K,hK,Y,hY,t,s,u,v,bc,cc,du,ds,positive_dyadic_weight oddY bc,weight_lt_level oddY mass bc,?_⟩
  intro Z hZ k l bz
  exact SourceAllocation.source_unique
    (fun p hp => hP p (hZ hp)) (fun p hp => hP p (hY hp)) bz bc

end CompulsoryCut


namespace CutNormalization1052

theorem natural_window {L t s : ℕ} (hL : 0 < L) (ht : 0 < t)
    (hlo : 257 ^ L + 1 < 2 ^ (t+1) * 257 ^ s)
    (hhi : 2 ^ (t+1) * 257 ^ s < 2 * (257 ^ L + 1)) :
    1 ≤ L-s ∧ L-s ≤ L ∧ (257 ^ (L-s)).log2 = t := by
  have hbase : 2 ≤ 257 ^ L := calc
    2 ≤ 257 ^ 1 := by decide
    _ ≤ 257 ^ L := Nat.pow_le_pow_right (by decide) hL
  have hfour : 4 ≤ 2 ^ (t+1) := calc
    4 = 2 ^ 2 := by decide
    _ ≤ 2 ^ (t+1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hs : s < L := by
    by_contra! h
    have hb : 257 ^ L ≤ 257 ^ s := Nat.pow_le_pow_right (by decide) h
    have := Nat.mul_le_mul hfour hb
    omega
  have hsplit : 257 ^ L = 257 ^ (L-s) * 257 ^ s := by
    rw [← pow_add, Nat.sub_add_cancel (by omega)]
  rw [hsplit] at hlo hhi
  have hz : 0 < 257 ^ s := by positivity
  have upper : 257 ^ (L-s) < 2 ^ (t+1) :=
    Nat.lt_of_mul_lt_mul_right (by omega : 257 ^ (L-s) * 257 ^ s < 2 ^ (t+1) * 257 ^ s)
  have lower : 2 ^ t ≤ 257 ^ (L-s) := by
    by_contra! h
    have h' : 257 ^ (L-s) + 1 ≤ 2 ^ t := by omega
    have hmult := Nat.mul_le_mul_right (257 ^ s) h'
    rw [Nat.add_mul, one_mul] at hmult
    rw [pow_succ] at hhi
    nlinarith
  exact ⟨by omega, Nat.sub_le _ _, (Nat.log2_eq_iff (by positivity)).2 ⟨lower,upper⟩⟩

theorem normalize_cut {L B t s u v : ℕ} (hL : 0 < L) (ht : 0 < t)
    (hB : 2*B = 257 ^ L + 1) (hcut : B*u = 2^t*257^s*v)
    (_hv : 0 < v) (habove : v < u) (hbelow : u < 2*v) :
    1 ≤ L-s ∧ L-s ≤ L ∧ (257 ^ (L-s)).log2 = t := by
  have hBp : 0 < B := by
    have : 0 < 257 ^ L := by positivity
    omega
  have lo := Nat.mul_lt_mul_of_pos_left habove hBp
  have hi := Nat.mul_lt_mul_of_pos_left hbelow hBp
  have hsmall : B < 2^t*257^s := Nat.lt_of_mul_lt_mul_right (hcut ▸ lo)
  have hlarge : 2^t*257^s < 2*B := by
    apply Nat.lt_of_mul_lt_mul_right (show 2^t*257^s*v < 2*B*v from ?_)
    calc
      2^t*257^s*v = B*u := hcut.symm
      _ < B*(2*v) := hi
      _ = 2*B*v := by ring
  apply natural_window hL ht
  · rw [← hB, pow_succ]
    nlinarith
  · rw [← hB, pow_succ]
    nlinarith

noncomputable def mantissa (j t : ℕ) : ℚ := (257 : ℚ)^j / (2 : ℚ)^t

theorem rational_cut {L B t s u v : ℕ} (hv : 0 < v)
    (hB : 2*B=257^L+1) (hcut : B*u=2^t*257^s*v) :
    ((257:ℚ)^L+1)*((u:ℚ)/v)=(2:ℚ)^(t+1)*257^s := by
  have hclear : (257^L+1)*u=2^(t+1)*257^s*v := by
    rw [← hB, pow_succ]
    linear_combination 2 * hcut
  have hvq : (v:ℚ) ≠ 0 := by exact_mod_cast hv.ne'
  field_simp [hvq]
  have hre : (257^L+1)*u = v*2^(t+1)*257^s := by
    simpa only [mul_assoc, mul_comm, mul_left_comm] using hclear
  exact_mod_cast hre

theorem cut_identities {L j t s : ℕ} {alpha beta u v : ℚ} (hjs : j+s=L)
    (hcut : ((257:ℚ)^L + 1)*alpha = (2:ℚ)^(t+1)*257^s)
    (hglobal : alpha*beta*(1+u)*(1+v)=2) :
    alpha * mantissa j t * (1+1/(257:ℚ)^L) = 2 ∧
    beta*(1+u)*(1+v) = mantissa j t * (1+1/(257:ℚ)^L) := by
  have h257 : (257:ℚ)^L = (257:ℚ)^j*257^s := by rw [← pow_add, hjs]
  have hα : alpha * mantissa j t * (1+1/(257:ℚ)^L) = 2 := by
    unfold mantissa
    rw [h257] at hcut ⊢
    rw [pow_succ] at hcut
    field_simp
    nlinarith
  refine ⟨hα, ?_⟩
  have hn : alpha ≠ 0 := by intro z; rw [z] at hglobal; norm_num at hglobal
  apply mul_left_cancel₀ hn
  calc
    alpha * (beta*(1+u)*(1+v)) = 2 := by linear_combination hglobal
    _ = alpha*(mantissa j t*(1+1/(257:ℚ)^L)) := by linear_combination -hα

theorem cut_envelopes {alpha beta c b u v f : ℚ} (hc : 0 < c)
    (hb : 0 ≤ b) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hf1 : 1+b ≤ f) (hf2 : (1+u)*(1+v) ≤ f)
    (hα : alpha*c*(1+b)=2) (hβ : beta*(1+u)*(1+v)=c*(1+b)) :
    2/(c*f) ≤ alpha ∧ alpha ≤ (2/c)*f ∧ c/f ≤ beta ∧ beta ≤ c*f := by
  have hp : 0 < f := by linarith
  have hαp : 0 < alpha := by
    by_contra! h
    have h' := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg h hc.le)
      (by linarith : (0:ℚ) ≤ 1+b)
    linarith
  have hβp : 0 < beta := by
    by_contra! h
    have h' := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg h (by linarith : (0:ℚ) ≤ 1+u))
      (by linarith : (0:ℚ) ≤ 1+v)
    have : 0 < c*(1+b) := mul_pos hc (by linarith)
    linarith
  have hprod : 1 ≤ (1+u)*(1+v) := by nlinarith [mul_nonneg hu hv]
  constructor
  · apply (div_le_iff₀ (mul_pos hc hp)).2
    calc
      2 = (alpha*c)*(1+b) := hα.symm
      _ ≤ (alpha*c)*f := mul_le_mul_of_nonneg_left hf1 (mul_nonneg hαp.le hc.le)
      _ = alpha*(c*f) := by ring
  constructor
  · have h' : alpha*c ≤ 2 := by nlinarith [mul_nonneg (mul_nonneg hαp.le hc.le) hb]
    have h'' : alpha ≤ 2/c := (le_div_iff₀ hc).2 h'
    exact h''.trans (le_mul_of_one_le_right (by positivity) (by linarith))
  constructor
  · apply (div_le_iff₀ hp).2
    calc
      c ≤ c*(1+b) := le_mul_of_one_le_right hc.le (by linarith)
      _ = beta*((1+u)*(1+v)) := by linear_combination -hβ
      _ ≤ beta*f := mul_le_mul_of_nonneg_left hf2 hβp.le
  · calc
      beta ≤ beta*((1+u)*(1+v)) := le_mul_of_one_le_right hβp.le hprod
      _ = c*(1+b) := by linear_combination hβ
      _ ≤ c*f := mul_le_mul_of_nonneg_left hf1 hc.le

theorem error_budget {a e : ℕ} (ha : 104 ≤ a) (he : 1024 ≤ e) :
    1 + 1/(257:ℚ)^1024 ≤ 1 + 1/(2:ℚ)^100 ∧
    (1 + 1/(2:ℚ)^a)*(1 + 1/(257:ℚ)^e) ≤ 1 + 1/(2:ℚ)^100 := by
  have h2 : (2:ℚ)^104 ≤ (2:ℚ)^a := pow_le_pow_right₀ (by norm_num) ha
  have h257base : (2:ℚ)^104 ≤ (257:ℚ)^104 :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have h257L : (2:ℚ)^104 ≤ (257:ℚ)^1024 :=
    h257base.trans (pow_le_pow_right₀ (by norm_num) (by decide))
  have h257e : (2:ℚ)^104 ≤ (257:ℚ)^e :=
    h257L.trans (pow_le_pow_right₀ (by norm_num) he)
  have inv {x y : ℚ} (h : x ≤ y) (hx : 0 < x) :
      1+1/y ≤ 1+1/x := by linarith [one_div_le_one_div_of_le hx h]
  constructor
  · exact (inv h257L (by positivity)).trans (by norm_num)
  · calc
      _ ≤ (1+1/(2:ℚ)^104)*(1+1/(2:ℚ)^104) :=
        mul_le_mul (inv h2 (by positivity)) (inv h257e (by positivity)) (by positivity) (by positivity)
      _ ≤ _ := by norm_num

theorem compulsory_cut_bounds {a e B t s u v : ℕ} {beta : ℚ}
    (ha : 104 ≤ a) (he : 1024 ≤ e) (ht : 0 < t)
    (hB : 2*B=257^1024+1) (hcut : B*u=2^t*257^s*v)
    (hv : 0 < v) (habove : v < u) (hbelow : u < 2*v)
    (hglobal : ((u:ℚ)/v)*beta*(1+1/(2:ℚ)^a)*(1+1/(257:ℚ)^e)=2) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ 1024 ∧ j+s=1024 ∧ (257^j).log2=t ∧
      let c := mantissa j t
      let f := 1+1/(2:ℚ)^100
      2/(c*f) ≤ (u:ℚ)/v ∧ (u:ℚ)/v ≤ (2/c)*f ∧ c/f ≤ beta ∧ beta ≤ c*f := by
  obtain ⟨hj,hjmax,hlog⟩ := normalize_cut (by decide : 0<1024) ht hB hcut hv habove hbelow
  have hjs : 1024-s+s=1024 := by omega
  obtain ⟨hy,hx⟩ := cut_identities hjs (rational_cut hv hB hcut) hglobal
  obtain ⟨h1,h2⟩ := error_budget ha he
  refine ⟨1024-s,hj,hjmax,hjs,hlog,?_⟩
  exact cut_envelopes (by unfold mantissa; positivity) (by positivity) (by positivity)
    (by positivity) h1 h2 hy hx

end CutNormalization1052

-- The verified cut and normalization ingredients are inserted above this line.
namespace CompulsoryEnvelope

open CompulsoryCut
open CutNormalization1052

/-- A color is constant along every ordinary divisor edge. -/
def respects_edges (P Y : Finset ℕ) : Prop :=
  ∀ p ∈ P, ∀ q ∈ P, p ∣ q + 1 → (p ∈ Y ↔ q ∈ Y)

/-- All sufficiently large possible solutions yield a single index and a compatible
coloring satisfying both rational abundance windows. -/
theorem extract {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (repeated : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257)
    (ha : 104 ≤ padicValNat 2 n) (level : n.factorization 257 % 2048 = 1024) :
    ∃ (Y : Finset ℕ) (j : ℕ), Y ⊆ ordinary n ∧ 1 ≤ j ∧ j ≤ 1024 ∧
      respects_edges (ordinary n) Y ∧
      let c := mantissa j ((257 ^ j).log2)
      let f := 1 + 1 / (2 : ℚ) ^ 100
      2 / (c * f) ≤ abundance Y ∧ abundance Y ≤ (2 / c) * f ∧
      c / f ≤ abundance (ordinary n \ Y) ∧ abundance (ordinary n \ Y) ≤ c * f := by
  obtain ⟨hP,bal⟩ := ordinary_facts hn repeated
  obtain ⟨K,_,Y,hY,t,s,u,v,bc,cc,_,_,ht,_,_⟩ := of_unitary_perfect hn repeated level
  have inY : ∀ p ∈ Y, p.Prime := fun p hp => (hP p (hY hp)).1
  have inX : ∀ p ∈ ordinary n \ Y, p.Prime :=
    fun p hp => (hP p (Finset.mem_sdiff.mp hp).1).1
  have oddY : ∀ p ∈ Y, p.Prime ∧ p ≠ 2 := fun p hp => ⟨inY p hp, (hP p (hY hp)).2.1⟩
  have edges : respects_edges (ordinary n) Y := by
    intro p hp q hq child
    obtain ⟨prime,two,z⟩ := hP p hp
    constructor
    · intro py
      by_contra qn
      have px := child_mem inX cc prime two z (Finset.mem_sdiff.mpr ⟨hq,qn⟩) child
      exact (Finset.mem_sdiff.mp px).2 py
    · intro qy
      exact child_mem inY bc prime two z qy child
  have he : 1024 ≤ n.factorization 257 := level ▸ Nat.mod_le _ _
  have ha' : 104 ≤ n.factorization 2 := (Nat.factorization_def n Nat.prime_two) ▸ ha
  have vp := Finset.prod_pos (fun p hp => (inY p hp).pos)
  obtain ⟨j,hj,hm,_,htj,bounds⟩ :=
    compulsory_cut_bounds ha' he ht two_mul_B bc vp (numerator_gt_denominator oddY bc)
      (subproduct_lt_two hY bal) (global_abundance hY (fun p hp => (hP p hp).1.pos) bal)
  refine ⟨Y,j,hY,hj,hm,edges,?_⟩
  simpa only [htj,abundance] using bounds

end CompulsoryEnvelope

/-
The small-divisor theorem is from the merged sibling reduction
Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R2.H1.R1.
The nine Graham weights below give a shorter proof of the eleven case,
also proved in the sibling H2 by @physbuzz. These use the leaf bounds
and master theorem in the common ancestor via the single assigned import.
-/
namespace CutResidue1052
namespace GrahamSmall
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (one_add_le_B step_ge facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one zleaf_form B_nonneg)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2 (master_leaf zmass_257)
/-- Without either small divisor the valuation is at most 9, for any exponent of 257. -/
theorem small_divisor {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257)
    (h5 : ¬5 ∣ n) (h11 : ¬11 ∣ n) : padicValNat 2 n ≤ 9 := by
  by_contra! high
  let weight (p : ℕ) : ℚ :=
    if p = 3 then 16/11 else if p = 7 then 64/51 else if p = 13 then 56/51
    else ((p : ℚ) + 1) / (p - 1)
  have weight_bounds {p : ℕ} (hp : p.Prime) :
      1 + 1 / (p : ℚ) ≤ weight p ∧ weight p ≤ ((p : ℚ) + 1) / (p - 1) := by
    dsimp only [weight]
    split_ifs with h3 h7 h13
    · subst p; norm_num
    · subst p; norm_num
    · subst p; norm_num
    · exact ⟨one_add_le_B hp.two_le, le_rfl⟩
  have hz : Nat.Prime 257 := by norm_num
  obtain ⟨hd, hs⟩ := simple_of_unique_repeated hn.2.ne' unique
  obtain ⟨hp, balance⟩ := kernel_balance_one hn
    (Nat.mem_primeFactors.mpr ⟨hz, hd, hn.2.ne'⟩) (by decide) hs
  let P := (n.primeFactors.erase 2).filter (fun r => ¬r ∈ ({257} : Finset ℕ))
  have to_dvd (p : ℕ) (h : p ∈ P) : p ∣ n :=
    Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp h).1)
  have hK (q : ℕ) (hq : q.Prime) (h : q ∣ 257 ^ n.factorization 257) : q ∈ ({257} : Finset ℕ) :=
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hq hz).mp (hq.dvd_of_dvd_pow h))
  have sq := (facts hp hK balance).2.2.2.2.2.1 3 (by decide) (by decide) (by decide)
  have val : 10 ≤ n.factorization 2 := by rwa [Nat.factorization_def n Nat.prime_two]
  apply master_leaf hp (N := {257}) (by simp [hz]) hK ⟨Nat.le_add_left _ _, ?_⟩ balance
    val weight (fun p h => weight_bounds (hp p h).1) ?_ (by norm_num [weight]) (by norm_num [weight])
  · intro L hL hroot
    have he := (hz.pow_dvd_iff_le_factorization hn.2.ne').mp ((unique 257).mpr rfl).2.2
    have hpow : (257 : ℚ)^2 ≤ 257 ^ n.factorization 257 := pow_le_pow_right₀ (by norm_num) he
    have ratio : ((1 + 257 ^ n.factorization 257 : ℕ) : ℚ) / (257 ^ n.factorization 257 : ℕ) ≤
        1 + 1 / (257 : ℚ)^2 := by
      push_cast
      apply (div_le_iff₀ (by positivity)).mpr
      norm_num at hpow ⊢
      linarith
    apply (mul_le_mul_of_nonneg_right ratio (Finset.prod_nonneg fun q hq =>
      B_nonneg (hp q (hL hq)).1.one_lt.le)).trans
    exact zmass_257 L fun q hq => ⟨(hp q (hL hq)).1, zleaf_form hz (by decide)
      (hp q (hL hq)).1 (hp q (hL hq)).2 (hroot q hq).1 (hroot q hq).2⟩
  · intro p hpP c _ hdvd _ hne
    have prime := (hp p hpP).1
    have upper := (weight_bounds prime).2
    by_cases h3 : c = 3
    · subst c
      have far : 23 ≤ p := by
        by_contra! near
        have n5 : p ≠ 5 := fun e => h5 (e ▸ to_dvd p hpP)
        have n11 : p ≠ 11 := fun e => h11 (e ▸ to_dvd p hpP)
        have n17 : p ≠ 17 := by rintro rfl; exact sq 17 hpP (by decide)
        have candidates : ∀ j : Fin 23, j.val.Prime → 3 ∣ j.val + 1 →
            j.val = 2 ∨ j.val = 5 ∨ j.val = 11 ∨ j.val = 17 := by decide +kernel
        exact (candidates ⟨p, near⟩ prime hdvd).elim (hp p hpP).2
          (fun h => h.elim n5 (fun h' => h'.elim n11 n17))
      exact step_ge (t := 23) (by decide) far upper (by norm_num [weight])
    by_cases h7 : c = 7
    · subst c
      by_cases eq : p = 13
      · subst p; norm_num [weight]
      have far : 27 ≤ p := by
        by_contra! near
        exact eq ((by decide +kernel : ∀ j : Fin 27, j.val.Prime → 7 ∣ j.val + 1 →
          j.val = 13) ⟨p, near⟩ prime hdvd)
      exact step_ge (t := 27) (by decide) far upper (by norm_num [weight])
    by_cases h13 : c = 13
    · subst c
      have far : 103 ≤ p := by
        by_contra! near
        exact (by decide +kernel : ∀ j : Fin 103, j.val.Prime → ¬ 13 ∣ j.val + 1)
          ⟨p, near⟩ prime hdvd
      exact step_ge (t := 103) (by decide) far upper (by norm_num [weight])
    exact hne (by simp [weight, h3, h7, h13]) |>.elim
end GrahamSmall

namespace CompactEleven
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (one_add_le_B step_ge)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one zleaf_form B_nonneg)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2 (master_leaf zmass_257)

private def weight (p : ℕ) : ℚ :=
  if p=3 then 3/2 else if p=7 then 96/77 else if p=11 then 9/8 else
  if p=13 then 12/11 else if p=31 then 256/243 else if p=43 then 33/32 else
  if p=61 then 248/243 else if p=103 then 78/77 else if p=127 then 96/95 else
  ((p:ℚ)+1)/(p-1)

private def special (p : ℕ) : Prop :=
  p=3 ∨ p=7 ∨ p=11 ∨ p=13 ∨ p=31 ∨ p=43 ∨ p=61 ∨ p=103 ∨ p=127

private abbrev weight_bounds {p : ℕ} (hp : p.Prime) :
    1+1/(p:ℚ) ≤ weight p ∧ weight p ≤ ((p:ℚ)+1)/(p-1) := by
  unfold weight
  split_ifs with h3 h7 h11 h13 h31 h43 h61 h103 h127 <;>
    first | (subst p; norm_num) | exact ⟨one_add_le_B hp.two_le,le_rfl⟩

private abbrev special_of_changed {c : ℕ} (h : weight c ≠ ((c:ℚ)+1)/(c-1)) : special c := by
  unfold weight at h
  split_ifs at h <;> simp_all [special]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private abbrev small_step {c : ℕ} (hc : special c) :
    ∀ z : Fin 761, c ∣ z.val+1 → (c=3 → z.val=11) → z.val.Prime →
      (1+1/(c:ℚ))*weight z.val ≤ weight c := by
  rcases hc with h|h|h|h|h|h|h|h|h <;> subst c <;> decide +kernel

private abbrev large_step {c : ℕ} (hc : special c) :
    (1+1/(c:ℚ))*(((761:ℚ)+1)/(761-1)) ≤ weight c := by
  rcases hc with h|h|h|h|h|h|h|h|h <;> subst c <;> norm_num [weight]

/-- The single factor 11 supplies the copy of 3, which sharpens the
Graham weight at 3. The nine rational weights cover every remaining chain. -/
theorem bound {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257) (dn11 : 11∣n) :
    padicValNat 2 n ≤ 9 := by
  by_contra! high
  have hz : Nat.Prime 257 := by norm_num
  obtain ⟨hd,hs⟩ := simple_of_unique_repeated hn.2.ne' rep
  obtain ⟨hp,balance⟩ := kernel_balance_one hn
    (Nat.mem_primeFactors.mpr ⟨hz,hd,hn.2.ne'⟩) (by decide) hs
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r∈({257}:Finset ℕ))
  have p11 : 11∈P := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨by decide,
    Nat.mem_primeFactors.mpr ⟨by decide,dn11,hn.2.ne'⟩⟩,by decide⟩
  have hK (q : ℕ) (hq : q.Prime) (d : q∣257^n.factorization 257) : q∈({257}:Finset ℕ) :=
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hq hz).mp (hq.dvd_of_dvd_pow d))
  have unique := (facts hp hK balance).2.2.1 3 Nat.prime_three (by decide) (by decide)
  have val : 10 ≤ n.factorization 2 := by rwa [Nat.factorization_def n Nat.prime_two]
  apply master_leaf hp (N := {257}) (by simp [hz]) hK ⟨Nat.le_add_left _ _, ?_⟩ balance
    val weight (fun p h => weight_bounds (hp p h).1) ?_ (by norm_num [weight]) (by norm_num [weight])
  · intro L hL hroot
    have he := (hz.pow_dvd_iff_le_factorization hn.2.ne').mp ((rep 257).mpr rfl).2.2
    have hpow : (257:ℚ)^2 ≤ 257^n.factorization 257 := pow_le_pow_right₀ (by norm_num) he
    have ratio : ((1+257^n.factorization 257:ℕ):ℚ)/(257^n.factorization 257:ℕ) ≤
        1+1/(257:ℚ)^2 := by
      push_cast
      apply (div_le_iff₀ (by positivity)).mpr
      norm_num at hpow ⊢
      linarith
    apply (mul_le_mul_of_nonneg_right ratio (Finset.prod_nonneg fun q hq =>
      B_nonneg (hp q (hL hq)).1.one_lt.le)).trans
    exact zmass_257 L fun q hq => ⟨(hp q (hL hq)).1, zleaf_form hz (by decide)
      (hp q (hL hq)).1 (hp q (hL hq)).2 (hroot q hq).1 (hroot q hq).2⟩
  · intro p hpP c _ hdvd _ hne
    have hc := special_of_changed hne
    by_cases small : p < 761
    · exact small_step hc ⟨p,small⟩ hdvd
        (fun h => unique p hpP 11 p11 (h ▸ hdvd) (by decide)) (hp p hpP).1
    · exact step_ge (t:=761) (by decide) (by omega) (weight_bounds (hp p hpP).1).2 (large_step hc)

end CompactEleven

/-- The ordinary residue rule only needs the presence of 5 and the
unique-supplier property for 3. -/
theorem residue_from_five {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (h5 : 5∈P) (child : ∀ p ∈ P, 3∣p+1 → 3∈P)
    (unique : ∀ p ∈ P, ∀ q ∈ P, 3∣p+1 → 3∣q+1 → p=q) :
    3∈P ∧ 5∈P ∧ ∀ p ∈ P, p=3 ∨ p=5 ∨ p%3=1 := by
  refine ⟨child 5 h5 (by decide), h5, ?_⟩
  intro p hp
  by_cases zero : p%3=0
  · left
    exact ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (hP p hp)).mp
      (Nat.dvd_of_mod_eq_zero zero)).symm
  by_cases one : p%3=1
  · exact Or.inr (Or.inr one)
  exact Or.inr (Or.inl (unique p hp 5 h5 (by omega) (by decide)))

theorem residue_from_balance {P : Finset ℕ} {a e : ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p≠2)
    (hbal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (h5 : 5∈P) :
    3∈P ∧ 5∈P ∧ ∀ p ∈ P, p=3 ∨ p=5 ∨ p%3=1 := by
  have hz : Nat.Prime 257 := by norm_num
  have hk (p : ℕ) (ppr : p.Prime) (d : p∣257^e) : p ∈ ({257}:Finset ℕ) :=
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq ppr hz).mp (ppr.dvd_of_dvd_pow d))
  obtain ⟨child,_,unique,_⟩ :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.facts hP hk hbal
  exact residue_from_five (fun p hp => (hP p hp).1) h5
    (child 3 Nat.prime_three (by decide) (by decide))
    (unique 3 Nat.prime_three (by decide) (by decide))

/-- At threshold 10 this proves both required initial vertices and the
global rule inherited by either color of the ordinary forest. -/
theorem actual_residue {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257)
    (high : 10 ≤ padicValNat 2 n) :
    let P := (n.primeFactors.erase 2).filter (fun r => ¬r∈({257}:Finset ℕ))
    3∈P ∧ 5∈P ∧ ∀ p ∈ P, p=3 ∨ p=5 ∨ p%3=1 := by
  have dn5 : 5∣n := by
    by_contra h5
    by_cases h11 : 11∣n
    · have := CompactEleven.bound hn rep h11
      omega
    · have := GrahamSmall.small_divisor hn rep h5 h11
      omega
  obtain ⟨d257,simple⟩ :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.simple_of_unique_repeated hn.2.ne' rep
  have hz : Nat.Prime 257 := by norm_num
  obtain ⟨hP,bal⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.kernel_balance_one hn
    (Nat.mem_primeFactors.mpr ⟨hz,d257,hn.2.ne'⟩) (by decide) simple
  apply residue_from_balance hP bal
  exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨by decide,
    Nat.mem_primeFactors.mpr ⟨by decide,dn5,hn.2.ne'⟩⟩,by decide⟩

end CutResidue1052

/- Reuse the merged Weight257Roots argument from the proof of the H2.R2.H2 weight branch. -/
namespace OMA.Weight257Roots
open Finset

def beta (p : ℕ) : ℚ := ((p : ℚ)+1)/((p : ℚ)-1)

def deficit (p : ℕ) : ℚ := 2/((p : ℚ)+1)

private abbrev product_of_complements {ι : Type*} (s : Finset ι) (w : ι → ℚ)
    (hw : ∀ i∈s, 0≤w i ∧ w i≤1) :
    1-(∑ i∈s,w i) ≤ ∏ i∈s,(1-w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have wa := hw a (by simp)
    have ws (i) (hi : i∈s) := hw i (mem_insert_of_mem hi)
    have nonneg : 0 ≤ ∑ i∈s, w i := sum_nonneg fun i hi => (ws i hi).1
    rw [sum_insert ha,prod_insert ha]
    calc
      _ ≤ (1-w a)*(1-∑ i∈s,w i) := by nlinarith [mul_nonneg wa.1 nonneg]
      _ ≤ _ := mul_le_mul_of_nonneg_left (ih ws) (sub_nonneg.mpr wa.2)

private abbrev product_bound (s : Finset ℕ) {b : ℚ} (h : ∀p∈s,2≤p)
    (hb : b<1) (sum_bound : ∑ p∈s,deficit p ≤ b) :
    ∏ p∈s,beta p ≤ 1/(1-b) := by
  have hp (p : ℕ) (m : p∈s) : (2:ℚ) ≤ p := by exact_mod_cast h p m
  have wd (p : ℕ) (m : p∈s) : 0≤deficit p ∧ deficit p≤1 := by
    have := hp p m
    constructor
    · unfold deficit; positivity
    · unfold deficit
      apply (div_le_iff₀ (by positivity)).mpr
      linarith
  have comp := product_of_complements s deficit wd
  have bridge : ∏ p∈s,beta p = (∏ p∈s,(1-deficit p))⁻¹ := by
    rw [← prod_inv_distrib]
    apply prod_congr rfl
    intro p m
    have := hp p m
    unfold beta deficit
    have eqn : 1-2/((p:ℚ)+1) = ((p:ℚ)-1)/((p:ℚ)+1) := by
      field_simp
      ring
    rw [eqn,inv_div]
  rw [bridge, ← one_div]
  exact one_div_le_one_div_of_le (sub_pos.mpr hb) ((sub_le_sub_left sum_bound 1).trans comp)

private abbrev sum_powers (s : Finset ℕ) (m : ℕ) {x : ℚ}
    (hx : 0≤x) (h1 : x<1) (hm : ∀k∈s,m≤k) :
    ∑ k∈s,x^k ≤ x^m / (1-x) := by
  let n := s.sup id + 1
  have sub : s ⊆ Ico m n := by
    intro k hk
    have bound : k ≤ s.sup id := le_sup (f:=id) hk
    exact mem_Ico.mpr ⟨hm k hk,by dsimp [n]; omega⟩
  exact (sum_le_sum_of_subset_of_nonneg sub fun i _ _ => pow_nonneg hx i).trans
    (geom_sum_Ico_le_of_lt_one hx h1)

private abbrev rectangle_mass (s : Finset (ℕ×ℕ)) (K L : ℕ)
    (h : ∀ z∈s, K≤z.1 ∧ L≤z.2) :
    ∑ z∈s, 2*((1/2:ℚ)^z.1*(1/257:ℚ)^z.2) ≤
      2*(((1/2:ℚ)^K/(1-1/2))*((1/257:ℚ)^L/(1-1/257))) := by
  classical
  let A := s.image Prod.fst
  let B := s.image Prod.snd
  have hA := sum_powers A K (x:=(1/2:ℚ)) (by norm_num) (by norm_num) (by
    intro k hk
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hk
    exact (h u hu).1)
  have hB := sum_powers B L (x:=(1/257:ℚ)) (by norm_num) (by norm_num) (by
    intro k hk
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hk
    exact (h u hu).2)
  have sub : s ⊆ A ×ˢ B := by
    intro z hz
    exact mem_product.mpr ⟨mem_image_of_mem _ hz, mem_image_of_mem _ hz⟩
  calc
    _ ≤ ∑ z∈A ×ˢ B, 2*((1/2:ℚ)^z.1*(1/257:ℚ)^z.2) :=
      sum_le_sum_of_subset_of_nonneg sub (by intros; positivity)
    _ = 2*((∑ k∈A,(1/2:ℚ)^k)*(∑ l∈B,(1/257:ℚ)^l)) := by
      rw [← mul_sum, sum_product, sum_mul_sum]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact mul_le_mul hA hB (sum_nonneg (fun i _ => by positivity)) (by positivity)

private abbrev mixed_repr {p k l : ℕ} (h : p+1=2^k*257^l) :
    deficit p = 2*((1/2:ℚ)^k*(1/257:ℚ)^l) := by
  have e : (p:ℚ)+1=(2:ℚ)^k*(257:ℚ)^l := by exact_mod_cast h
  rw [deficit,e]
  simp [div_eq_mul_inv,mul_comm]

/-- Sum of the reciprocals indexed by any rectangle of mixed exponents. -/
theorem mixed_sum_from (s : Finset ℕ) (K L : ℕ)
    (repr : ∀p∈s,∃ k l : ℕ, K≤k ∧ L≤l ∧ p+1=2^k*257^l) :
    ∑ p∈s,deficit p ≤ 2*(((1/2:ℚ)^K/(1-1/2))*((1/257:ℚ)^L/(1-1/257))) := by
  classical
  have ex (p : ℕ) : ∃ z : ℕ×ℕ, p∈s → K≤z.1 ∧ L≤z.2 ∧ p+1=2^z.1*257^z.2 := by
    by_cases hp : p∈s
    · obtain ⟨k,l,hk,hl,e⟩ := repr p hp
      exact ⟨(k,l),fun _ => ⟨hk,hl,e⟩⟩
    · exact ⟨(0,0),fun h => (hp h).elim⟩
  choose f hf using ex
  have inj : Set.InjOn f (↑s : Set ℕ) := by
    intro p hp q hq eqf
    have a := (hf p hp).2.2
    have b := (hf q hq).2.2
    rw [eqf,b.symm] at a
    omega
  have terms : ∑ p∈s, deficit p = ∑ z∈s.image f, 2*((1/2:ℚ)^z.1*(1/257:ℚ)^z.2) := by
    rw [sum_image inj]
    exact sum_congr rfl fun p hp => mixed_repr (hf p hp).2.2
  rw [terms]
  exact rectangle_mass (s.image f) K L (by
    intro z hz
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
    exact ⟨(hf p hp).1,(hf p hp).2.1⟩)

/-- A uniform bound requiring no primality tests. -/
theorem mixed_bound (s : Finset ℕ)
    (repr : ∀p∈s,∃ k l : ℕ, 1≤k ∧ 1≤l ∧ p+1=2^k*257^l) :
    ∏ p∈s,beta p ≤ 128/127 := by
  have low (p : ℕ) (hp : p∈s) : 2≤p := by
    obtain ⟨k,l,hk,hl,e⟩ := repr p hp
    have ak : 2≤2^k := Nat.le_pow hk (a:=2)
    have al : 257≤257^l := Nat.le_pow hl (a:=257)
    nlinarith [Nat.mul_le_mul ak al]
  have mass := mixed_sum_from s 1 1 repr
  norm_num at mass
  have result := product_bound s low (b:=(1/128:ℚ)) (by norm_num) mass
  norm_num at result
  exact result

/-- Primality excludes the three smallest first-power-257 roots. -/
theorem mixed_prime_bound (s : Finset ℕ) (pr : ∀p∈s,p.Prime)
    (repr : ∀p∈s,∃ k l : ℕ, 1≤k ∧ 1≤l ∧ p+1=2^k*257^l) :
    ∏ p∈s,beta p ≤ 263168/262903 := by
  classical
  let u := s.filter fun p => ∃ k : ℕ, 4≤k ∧ p+1=2^k*257
  have sub : u ⊆ s := filter_subset _ _
  have first : ∀p∈u,∃ k l : ℕ, 4≤k ∧ 1≤l ∧ p+1=2^k*257^l := by
    intro p hp
    obtain ⟨k,hk,eq⟩ := (mem_filter.mp hp).2
    exact ⟨k,1,hk,by decide,by simpa using eq⟩
  have second : ∀p∈s\u,∃ k l : ℕ, 1≤k ∧ 2≤l ∧ p+1=2^k*257^l := by
    intro p hp
    obtain ⟨hs,hu⟩ := mem_sdiff.mp hp
    obtain ⟨k,l,hk,hl,eq⟩ := repr p hs
    by_cases l2 : 2≤l
    · exact ⟨k,l,hk,l2,eq⟩
    have l1 : l=1 := by omega
    subst l
    rw [pow_one] at eq
    have k4 : 4≤k := by
      by_contra! short
      have word : ∀ t : Fin 4, 1≤t.val → ¬Nat.Prime (2^t.val*257-1) := by decide +kernel
      exact word ⟨k,short⟩ hk (by simpa only [← eq,Nat.add_sub_cancel] using pr p hs)
    exact (hu (mem_filter.mpr ⟨hs,k,k4,eq⟩)).elim
  have a := mixed_sum_from u 4 1 first
  have b := mixed_sum_from (s\u) 1 2 second
  norm_num at a b
  have split := sum_sdiff sub (f:=deficit)
  have mass : ∑ p∈s,deficit p ≤ 265/263168 := by linarith
  have result := product_bound s (fun p hp => (pr p hp).two_le) (b:=(265/263168:ℚ)) (by norm_num) mass
  norm_num at result
  exact result

private abbrev mersenne_sum (s : Finset ℕ) (pr : ∀p∈s,p.Prime)
    (repr : ∀p∈s,∃ k : ℕ, p+1=2^k) (low : ∀p∈s,31≤p) :
    ∑ p∈s,deficit p ≤ 41/512 := by
  classical
  have ex (p : ℕ) : ∃ k : ℕ, p∈s → p+1=2^k := by
    by_cases hp : p∈s
    · obtain ⟨k,hk⟩ := repr p hp
      exact ⟨k,fun _ => hk⟩
    · exact ⟨0,fun h => (hp h).elim⟩
  choose f hf using ex
  have inj : Set.InjOn f (↑s : Set ℕ) := by
    intro p hp q hq heq
    have ep := hf p hp
    have eq := hf q hq
    rw [heq,← eq] at ep
    omega
  let A := s.image f
  let H := A.filter fun k => 11≤k
  let small : Finset ℕ := {5,7}
  have small_table : ∀ t : Fin 11, 31≤2^t.val-1 → Nat.Prime (2^t.val-1) →
      t.val=5 ∨ t.val=7 := by decide +kernel
  have subset : A ⊆ small ∪ H := by
    intro k hk
    by_cases high : 11≤k
    · exact mem_union_right _ (mem_filter.mpr ⟨hk,high⟩)
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hk
    have ep := hf p hp
    have sub : 2^f p-1=p := by omega
    have small7 := small_table ⟨f p,by omega⟩ (sub ▸ low p hp) (sub ▸ pr p hp)
    exact mem_union_left _ (by simpa [small] using small7)
  have dis : Disjoint small H := by
    apply disjoint_left.mpr
    intro k lo hi
    have := (mem_filter.mp hi).2
    simp only [small,mem_insert,mem_singleton] at lo
    omega
  have tailBound := sum_powers H 11 (x:=(1/2:ℚ)) (by norm_num) (by norm_num)
      (fun k hk => (mem_filter.mp hk).2)
  have small_sum : (∑ k∈small,(1/2:ℚ)^k)=5/128 := by decide +kernel
  have total := sum_le_sum_of_subset_of_nonneg (f:=fun k => (1/2:ℚ)^k) subset (by intros; positivity)
  rw [sum_union dis,small_sum] at total
  norm_num at tailBound
  have conv : (∑ p∈s,deficit p) = 2*∑ k∈A,(1/2:ℚ)^k := by
    rw [mul_sum, sum_image inj]
    apply sum_congr rfl
    intro p hp
    have ep : (p:ℚ)+1=(2:ℚ)^f p := by exact_mod_cast hf p hp
    rw [deficit,ep]
    simp [div_eq_mul_inv]
  rw [conv]
  linarith

/-- All prime Mersenne roots after the two small primes 3 and 7. -/
theorem mersenne_bound (s : Finset ℕ) (pr : ∀p∈s,p.Prime)
    (repr : ∀p∈s,∃ k : ℕ, p+1=2^k) (low : ∀p∈s,31≤p) :
    ∏ p∈s,beta p ≤ 512/471 := by
  have result := product_bound s (fun p hp => (pr p hp).two_le) (b:=(41/512:ℚ)) (by norm_num)
    (mersenne_sum s pr repr low)
  norm_num at result
  exact result

/-- A dyadic layer above a threshold contributes at most four over the
threshold, uniformly in its fixed odd part. -/
theorem layer_threshold (s : Finset ℕ) {D M : ℕ} (hd : 0<D) (hm : 0<M)
    (repr : ∀p∈s,∃ k : ℕ, p+1=2^k*D) (large : ∀p∈s,M≤p+1) :
    ∑ p∈s,deficit p ≤ 4/(M:ℚ) := by
  classical
  by_cases empty : s=∅
  · subst s
    simp only [sum_empty]
    positivity
  have ex (p : ℕ) : ∃ k : ℕ, p∈s → p+1=2^k*D := by
    by_cases hs : p∈s
    · obtain ⟨k,hk⟩ := repr p hs
      exact ⟨k,fun _ => hk⟩
    · exact ⟨0,fun h => (hs h).elim⟩
  choose f hf using ex
  have inj : Set.InjOn f (↑s : Set ℕ) := by
    intro p hp q hq hh
    have ep := hf p hp
    rw [hh,← hf q hq] at ep
    omega
  let A := s.image f
  have nonempty : A.Nonempty := (Finset.nonempty_iff_ne_empty.mpr empty).image f
  let k0 := A.min' nonempty
  have k0mem : k0∈A := A.min'_mem nonempty
  obtain ⟨p0,p0m,p0e⟩ := mem_image.mp k0mem
  have max_val : M ≤ 2^k0*D := by
    rw [← p0e, ← hf p0 p0m]
    exact large p0 p0m
  have maxQ : (M:ℚ) ≤ (2:ℚ)^k0*D := by exact_mod_cast max_val
  have sumA := sum_powers A k0 (x:=(1/2:ℚ)) (by norm_num) (by norm_num) (fun k hk => A.min'_le k hk)
  have conv : (∑ p∈s,deficit p) = 2/(D:ℚ)*(∑ k∈A,(1/2:ℚ)^k) := by
    rw [mul_sum,sum_image inj]
    apply sum_congr rfl
    intro p hp
    have ep : (p:ℚ)+1=(2:ℚ)^f p*(D:ℚ) := by exact_mod_cast hf p hp
    rw [deficit,ep]
    simp [div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc]
  calc
    _ = _ := conv
    _ ≤ 2/(D:ℚ)*((1/2:ℚ)^k0/(1-1/2)) := mul_le_mul_of_nonneg_left sumA (by positivity)
    _ = 4/((2:ℚ)^k0*D) := by
      rw [div_pow,one_pow]
      norm_num
      ring
    _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) (by exact_mod_cast hm) maxQ

/-- Uniform mixed-root tail bound above a chosen threshold.  The first L
odd-exponent layers contribute at most 4/M apiece and all later layers
together at most 3/M. -/
theorem mixed_threshold (s : Finset ℕ) {M L : ℕ} (hm : 0<M) (cut : M≤257^(L+1))
    (repr : ∀p∈s,∃ k l : ℕ, 1≤k ∧ 1≤l ∧ p+1=2^k*257^l)
    (large : ∀p∈s,M≤p+1) :
    ∑ p∈s,deficit p ≤ (4*(L:ℚ)+3)/(M:ℚ) := by
  classical
  have ex (p : ℕ) : ∃ z : ℕ×ℕ, p∈s → 1≤z.1 ∧ 1≤z.2 ∧ p+1=2^z.1*257^z.2 := by
    by_cases hp : p∈s
    · obtain ⟨k,l,hk,hl,eq⟩ := repr p hp
      exact ⟨(k,l),fun _ => ⟨hk,hl,eq⟩⟩
    · exact ⟨(0,0),fun h => (hp h).elim⟩
  choose f hf using ex
  let u := s.filter fun p => (f p).2≤L
  have sub : u⊆s := filter_subset _ _
  have small_l (p : ℕ) (hp : p∈u) : (f p).2 ∈ Icc 1 L :=
    mem_Icc.mpr ⟨(hf p (sub hp)).2.1, (mem_filter.mp hp).2⟩
  have small : ∑ p∈u,deficit p ≤ (L:ℚ)*(4/(M:ℚ)) := by
    rw [← sum_fiberwise_of_maps_to small_l deficit]
    calc
      _ ≤ ∑ _l∈Icc 1 L, (4/(M:ℚ)) := by
        apply sum_le_sum
        intro l _
        apply layer_threshold _ (D:=257^l) (by positivity) hm
        · intro p hp
          obtain ⟨pu,eq⟩ := mem_filter.mp hp
          exact ⟨(f p).1,by simpa only [← eq] using (hf p (sub pu)).2.2⟩
        · exact fun p hp => large p (sub (mem_filter.mp hp).1)
      _ = _ := by simp
  have extra := mixed_sum_from (s\u) 1 (L+1) (by
    intro p hp
    obtain ⟨hs,hu⟩ := mem_sdiff.mp hp
    have e := hf p hs
    exact ⟨(f p).1,(f p).2,e.1,by
      by_contra! short
      exact hu (mem_filter.mpr ⟨hs,by omega⟩),e.2.2⟩)
  have cutQ : (M:ℚ)≤(257:ℚ)^(L+1) := by exact_mod_cast cut
  have high : ∑ p∈s\u, deficit p ≤ 3/(M:ℚ) := calc
    _ ≤ _ := extra
    _ = (257/128:ℚ)/(257:ℚ)^(L+1) := by
      rw [show (1/257:ℚ)^(L+1)=1/(257:ℚ)^(L+1) by rw [div_pow,one_pow]]
      norm_num
      ring
    _ ≤ 3/(257:ℚ)^(L+1) := div_le_div_of_nonneg_right (by norm_num) (by positivity)
    _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) (by exact_mod_cast hm) cutQ
  have total := sum_sdiff sub (f:=deficit)
  calc
    ∑ p∈s,deficit p = (∑ p∈u,deficit p)+(∑ p∈s\u,deficit p) := by linarith
    _ ≤ (L:ℚ)*(4/M)+3/M := add_le_add small high
    _ = _ := by ring

/-- A common bound for both Mersenne and mixed leaves beyond M. -/
theorem combined_threshold (s : Finset ℕ) {M L : ℕ} (hm : 0<M)
    (cut : M≤257^(L+1)) (room : 4*L+7 < M) (low : ∀p∈s,2≤p)
    (large : ∀p∈s,M≤p+1)
    (repr : ∀p∈s,(∃ k : ℕ, p+1=2^k) ∨ (∃k l : ℕ,1≤k ∧ 1≤l ∧ p+1=2^k*257^l)) :
    ∏ p∈s,beta p ≤ (M:ℚ)/((M:ℚ)-4*(L:ℚ)-7) := by
  classical
  let u := s.filter fun p => ∃k : ℕ, p+1=2^k
  have sub : u⊆s := filter_subset _ _
  have pure := layer_threshold u (D:=1) (by decide) hm (by
    intro p hp
    obtain ⟨k,e⟩ := (mem_filter.mp hp).2
    exact ⟨k,by simpa using e⟩) (fun p hp => large p (sub hp))
  have mixed := mixed_threshold (s\u) hm cut (by
    intro p hp
    obtain ⟨hs,hu⟩ := mem_sdiff.mp hp
    rcases repr p hs with yes|yes
    · exact (hu (mem_filter.mpr ⟨hs,yes⟩)).elim
    · exact yes) (fun p hp => large p (mem_sdiff.mp hp).1)
  have eqn := sum_sdiff sub (f:=deficit)
  have w : (4:ℚ)*L+7<M := by exact_mod_cast room
  have pos : (0:ℚ)<M := by exact_mod_cast hm
  have mass : ∑ p∈s,deficit p ≤ (4*(L:ℚ)+7)/(M:ℚ) := by
    rw [show (4*(L:ℚ)+7)/(M:ℚ) = (4*(L:ℚ)+3)/M+4/M by ring]
    rw [← eqn]
    exact add_le_add mixed pure
  have r := product_bound s low (b:=(4*(L:ℚ)+7)/(M:ℚ)) (by
    apply (div_lt_iff₀ pos).mpr
    simpa using w) mass
  refine r.trans_eq ?_
  have den : (M:ℚ)-4*(L:ℚ)-7 ≠ 0 := by linarith
  have den' : 1-((4:ℚ)*L+7)/M ≠ 0 := sub_ne_zero.mpr (ne_of_gt (a:=1) (by
    apply (div_lt_iff₀ pos).mpr
    simpa using w))
  apply (div_eq_div_iff den' den).mpr
  field_simp [pos.ne']
  ring

end OMA.Weight257Roots

/- A source color may be any union of ordinary components. The graph
conditions below make no assumption about which seed consumed its roots. -/
namespace CutForest1052
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_mul_le)

structure Rules (P : Finset ℕ) : Prop where
  prime : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ 257
  residue : ∀ p ∈ P, p = 3 ∨ p = 5 ∨ p % 3 = 1
  child : ∀ p ∈ P, ∀ c, c.Prime → c ≠ 2 → c ≠ 257 → c ∣ p+1 → c ∈ P
  unique : ∀ p ∈ P, ∀ q ∈ P, ∀ c, c.Prime → c ≠ 2 → c ≠ 257 →
    c ∣ p+1 → c ∣ q+1 → p=q
  square : ∀ p ∈ P, ∀ c, c.Prime → c ≠ 2 → c ≠ 257 → ¬ c*c ∣ p+1

def State (P X : Finset ℕ) (n : ℕ) : Prop :=
  X ⊆ P ∧ ∀ p ∈ P, p ≤ n → p ∈ X

def opens (X : Finset ℕ) : Finset ℕ :=
  X.filter (fun q => ∀ p ∈ X, ¬q ∣ p+1)

def mass (X : Finset ℕ) : ℚ := ∏ p ∈ X, (1+1/(p:ℚ))

theorem subset_mass {P X : Finset ℕ} (h : X ⊆ P) : mass X ≤ mass P := by
  apply Finset.prod_le_prod_of_subset_of_one_le h
  · intro q _; positivity
  · intro q _ _; exact le_add_of_nonneg_right (by positivity)

/-- A least new member is generated by a subset of the unconsumed heads
and the two exceptional primes, with no bound on their exponents. -/
theorem first_form {P X : Finset ℕ} (R : Rules P) (hX : X ⊆ P)
    {p : ℕ} (hp : p ∈ P) (hx : p ∉ X)
    (prior : ∀ q ∈ P, q < p → q ∈ X) :
    ∃ i j : ℕ, ∃ S : Finset ℕ, S ⊆ opens X ∧
      0 < i ∧ p + 1 = 2 ^ i * 257 ^ j * ∏ q ∈ S, q := by
  have p0 := (R.prime p hp).1
  have p2 := (R.prime p hp).2.1
  have odd : p%2 = 1 := (p0.eq_two_or_odd.resolve_left p2)
  obtain ⟨i,u,hu,hi⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n:=p+1) (by omega) 2 (by decide)
  have uz : u ≠ 0 := fun h => hu (h ▸ dvd_zero _)
  obtain ⟨j,d,hd,hj⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n:=u) uz 257 (by decide)
  have dd : d ∣ p+1 := ⟨2^i * 257^j, by rw [hi,hj]; ring⟩
  have ordinary (c : ℕ) (hc : c ∣ d) : c ≠ 2 ∧ c ≠ 257 := by
    refine ⟨fun eq => hu ?_, fun eq => hd (eq ▸ hc)⟩
    rw [hj]
    exact (eq ▸ hc).mul_left _
  have sq : Squarefree d := Nat.squarefree_iff_prime_squarefree.mpr (by
    intro q hq hqq
    have div : q ∣ d := (dvd_mul_right q q).trans hqq
    exact R.square p hp q hq (ordinary q div).1 (ordinary q div).2 (hqq.trans dd))
  refine ⟨i,j,d.primeFactors,?_,?_,?_⟩
  · intro q hq
    obtain ⟨qp,qd,_⟩ := Nat.mem_primeFactors.mp hq
    obtain ⟨q2,qz⟩ := ordinary q qd
    have edge := qd.trans dd
    have hqP := R.child p hp q qp q2 qz edge
    have small := two_mul_le qp q2 p0 p2 edge
    have qp2 := qp.two_le
    refine Finset.mem_filter.mpr ⟨prior q hqP (by omega),?_⟩
    intro v hv e
    exact hx ((R.unique p hp v (hX hv) q qp q2 qz edge e).symm ▸ hv)
  · by_contra! zi
    have ze : i=0 := by omega
    rw [ze,pow_zero,one_mul] at hi
    apply hu
    rw [←hi]
    omega
  · rw [Nat.prod_primeFactors_of_squarefree sq,hi,hj]; ring

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
 (exists_child path_bound one_add_le_B B_step B_anti B_nonneg two_pow_mul_pow_of_odd_primes_eq)

/-- A bound for every completion of a prefix. Some terminal chains start at
new pure leaves; all remaining terminal chains use distinct open heads. -/
theorem completion_bound {P X : Finset ℕ} (r : Rules P) {n L : ℕ}
    (st : State P X n) (h2 : 2 ≤ n) (cut : n ≤ 257^(L+1)) (room : 4*L+7 < n) :
    mass P ≤ mass X * (OMA.Weight257Roots.beta n)^(opens X).card *
      ((n:ℚ)/((n:ℚ)-4*(L:ℚ)-7)) := by
  classical
  obtain ⟨g,hg⟩ := exists_child ({257} : Finset ℕ)
  let U := P \ X
  let Z := U.filter fun p => g p ∉ U
  let D := Z.filter fun p => g p ≠ 1
  let F := Z.filter fun p => ¬g p ≠ 1
  let β := OMA.Weight257Roots.beta
  have hup {p} (hp : p ∈ U) : p ∈ P := (mem_sdiff.mp hp).1
  have zun {p} (hp : p ∈ Z) : p ∈ U := (mem_filter.mp hp).1
  have large {p} (hp : p ∈ U) : n < p := by
    by_contra! h
    exact (mem_sdiff.mp hp).2 (st.2 p (hup hp) h)
  have edge (p : ℕ) (hp : p ∈ P) (one : g p ≠ 1) :
      (g p).Prime ∧ g p ≠ 2 ∧ g p ≠ 257 ∧ g p ∈ P ∧ 2 * g p ≤ p+1 := by
    obtain ⟨pr,n2,nz⟩ := (hg p).2.2.1 one
    have nz' : g p ≠ 257 := by simpa using nz
    exact ⟨pr,n2,nz',r.child p hp _ pr n2 nz' (hg p).1,
      two_mul_le pr n2 (r.prime p hp).1 (r.prime p hp).2.1 (hg p).1⟩
  have gone {p} (hp : g p ∈ U) : g p ≠ 1 := by
    intro h
    have pr := (r.prime _ (hup hp)).1
    exact Nat.not_prime_one (h ▸ pr)
  have path : mass U ≤ ∏ q ∈ Z,β q := by
    apply path_bound g β U.card U rfl (fun p hp => (r.prime p (hup hp)).1.pos)
    · intro p hp hgp
      obtain ⟨pr,_,_,_,sm⟩ := edge p (hup hp) (gone hgp)
      have lo := pr.two_le
      omega
    · intro p hp q hq hgp eq
      obtain ⟨pr,n2,nz,_,_⟩ := edge p (hup hp) (gone hgp)
      exact r.unique p (hup hp) q (hup hq) _ pr n2 nz (hg p).1 (eq ▸ (hg q).1)
    · intro p hp; exact one_add_le_B (r.prime p (hup hp)).1.two_le
    · intro p hp hgp
      obtain ⟨pr,_,_,_,sm⟩ := edge p (hup hp) (gone hgp)
      exact B_step pr.two_le sm
  have open_head {p} (hp : p ∈ D) : g p ∈ opens X := by
    obtain ⟨pz,p1⟩ := mem_filter.mp hp
    have pp := hup (zun pz)
    obtain ⟨pr,n2,nz,inP,_⟩ := edge p pp p1
    have inX : g p ∈ X := by
      by_contra out
      exact (mem_filter.mp pz).2 (mem_sdiff.mpr ⟨inP,out⟩)
    refine mem_filter.mpr ⟨inX,?_⟩
    intro q qx dq
    have same := r.unique p pp q (st.1 qx) _ pr n2 nz (hg p).1 dq
    exact (mem_sdiff.mp (zun pz)).2 (same.symm ▸ qx)
  have count : D.card ≤ (opens X).card := by
    apply Finset.card_le_card_of_injOn g
    · exact fun p hp => open_head hp
    · intro p hp q hq eq
      obtain ⟨pz,p1⟩ := mem_filter.mp hp
      have pp := hup (zun pz)
      obtain ⟨pr,n2,nz,_,_⟩ := edge p pp p1
      exact r.unique p pp q (hup (zun (mem_filter.mp hq).1)) _ pr n2 nz (hg p).1 (eq ▸ (hg q).1)
  have pb : 1 ≤ β n := by
    have nn : (2:ℚ) ≤ n := by exact_mod_cast h2
    change 1 ≤ ((n:ℚ)+1)/((n:ℚ)-1)
    rw [le_div_iff₀ (by linarith)]
    linarith
  have dval : ∏ q ∈ D, β q ≤ (β n)^(opens X).card := by
    calc _ ≤ ∏ _q ∈ D, β n := Finset.prod_le_prod
              (fun q hq => B_nonneg (r.prime q (hup (zun (mem_filter.mp hq).1))).1.pos)
              (fun q hq => B_anti h2 (large (zun (mem_filter.mp hq).1)).le)
         _ ≤ _ := by simpa using pow_le_pow_right₀ pb count
  have fval : ∏ q ∈ F, β q ≤ (n:ℚ)/((n:ℚ)-4*(L:ℚ)-7) := by
    apply OMA.Weight257Roots.combined_threshold F (by omega) cut room
    · exact fun p hp => (r.prime p (hup (zun (mem_filter.mp hp).1))).1.two_le
    · exact fun p hp => by have h := large (zun (mem_filter.mp hp).1); omega
    · intro p hp
      obtain ⟨pz,one⟩ := mem_filter.mp hp
      have pp := r.prime p (hup (zun pz))
      have form := two_pow_mul_pow_of_odd_primes_eq (z:=257) (by omega : p+1 ≠ 0)
        (fun c pr n2 d => by simpa using (hg p).2.1 (not_not.mp one) c pr n2 d)
      obtain ⟨k,j,eq⟩ := form
      by_cases j0 : j=0
      · exact Or.inl ⟨k,by simpa [j0] using eq⟩
      refine Or.inr ⟨k,j,?_,by omega,eq⟩
      by_contra! k0
      have ke : k=0 := by omega
      rw [ke,pow_zero,one_mul] at eq
      have od := Nat.odd_iff.mp (show Odd (257^j : ℕ) from (by decide : Odd (257:ℕ)).pow)
      have op := pp.1.eq_two_or_odd.resolve_left pp.2.1
      omega
  have split := Finset.prod_filter_mul_prod_filter_not Z (fun p => g p ≠ 1) β
  have combine : mass U ≤ (β n)^(opens X).card * ((n:ℚ)/((n:ℚ)-4*(L:ℚ)-7)) := by
    rw [←split] at path
    exact path.trans (mul_le_mul dval fval
      (Finset.prod_nonneg fun p hp => B_nonneg (r.prime p (hup (zun (mem_filter.mp hp).1))).1.pos)
      (pow_nonneg (zero_le_one.trans pb) _))
  have un := Finset.prod_sdiff st.1 (f:=fun p : ℕ => 1+1/(p:ℚ))
  have non : 0 ≤ mass X := Finset.prod_nonneg (fun p _ => by positivity)
  change mass U * mass X = mass P at un
  rw [←un,mul_comm (mass U),mul_assoc]
  exact mul_le_mul_of_nonneg_left combine non

/-- Coarse finite pool for a first missing prime below `m`. A faster
predicate can check a superset of primes, with a separate soundness proof. -/
def ready (X : Finset ℕ) (n m : ℕ) (keep : ℕ → Bool) : Finset ℕ := Id.run do
  let h := (m+1).log2+1
  let forms := (opens X).powerset.biUnion (fun s =>
    (Finset.range h).biUnion (fun i =>
      (Finset.range (Nat.log 257 (m+1) + 1)).image (fun j => 2^i * 257^j * (∏ q ∈ s,q) - 1)))
  return forms.filter (fun p => n < p ∧ p ≤ m ∧ keep p)

theorem ready_mem {P X : Finset ℕ} (r : Rules P) {n m p : ℕ} (st : State P X n)
    (hp : p ∈ P) (hx : p ∉ X) (prior : ∀q ∈ P,q < p → q ∈ X) (pm : p ≤ m)
    {keep : ℕ → Bool} (keepP : ∀q ∈ P, n < q → keep q=true) :
    p ∈ ready X n m keep := by
  obtain ⟨i,j,S,sub,hpos,eq⟩ := first_form r st.1 hp hx prior
  have posS : 0 < ∏ q ∈ S,q := Finset.prod_pos fun q hq =>
    (r.prime q (st.1 ((Finset.mem_filter.mp (sub hq)).1))).1.pos
  have mon {a b : ℕ} (ha : 0 < a) : b ≤ b*a := by
    simpa using Nat.mul_le_mul_left b ha
  have b1 : 2^i ≤ m+1 := by calc
    _ ≤ 2^i*257^j := mon (by positivity)
    _ ≤ 2^i*257^j*(∏ q ∈ S,q) := mon posS
    _ ≤ m+1 := by omega
  have b2 : 257^j ≤ m+1 := by calc
    _ ≤ 2^i*257^j := by simpa [Nat.mul_comm] using (mon (b:=257^j) (by positivity : 0 < 2^i))
    _ ≤ 2^i*257^j*(∏ q ∈ S,q) := mon posS
    _ ≤ m+1 := by omega
  have hi := (Nat.le_log2 (by omega : m+1 ≠ 0)).mpr b1
  have hj := Nat.le_log_of_pow_le (by decide : 1 < 257) b2
  have np : n < p := lt_of_not_ge fun pn => hx (st.2 p hp pn)
  change p ∈ Finset.filter _ _
  refine Finset.mem_filter.mpr ⟨?_,np,pm,keepP p hp np⟩
  refine Finset.mem_biUnion.mpr ⟨S,Finset.mem_powerset.mpr sub,?_⟩
  refine Finset.mem_biUnion.mpr ⟨i,Finset.mem_range.mpr (by omega),?_⟩
  exact Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr (by omega),by omega⟩

theorem advance {P X : Finset ℕ} (r : Rules P) {n m : ℕ} (st : State P X n)
    {keep : ℕ → Bool} (keepP : ∀q ∈ P, n < q → keep q=true)
    (no : ∀ p ∈ ready X n m keep, p ∉ P) : State P X m := by
  refine ⟨st.1,?_⟩
  intro p hp pm
  by_contra px
  let U := P \ X
  have pu : p ∈ U := Finset.mem_sdiff.mpr ⟨hp,px⟩
  let u := U.min' ⟨p,pu⟩
  have uu : u ∈ U := U.min'_mem _
  have pair := Finset.mem_sdiff.mp uu
  have um : u ≤ m := (U.min'_le p pu).trans pm
  have small (v : ℕ) (vp : v ∈ P) (vu : v < u) : v ∈ X := by
    by_contra vx
    exact (not_le_of_gt vu) (U.min'_le v (Finset.mem_sdiff.mpr ⟨vp,vx⟩))
  exact no u (ready_mem r st pair.1 pair.2 small um keepP) pair.1

def modPowLoop (m : Nat) : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, acc => acc
  | fuel + 1, b, e, acc =>
    modPowLoop m fuel ((b * b) % m) (e / 2)
      (if e % 2 = 0 then acc else (acc * b) % m)

theorem modPowLoop_correct (m fuel b e acc : Nat) (h : e / 2 ^ fuel = 0) :
    modPowLoop m fuel b e acc % m = (acc * b ^ e) % m := by
  induction fuel generalizing b e acc with
  | zero =>
    simp only [Nat.pow_zero, Nat.div_one] at h
    simp [h, modPowLoop]
  | succ k ih =>
    have hk : e / 2 / 2 ^ k = 0 := by
      rwa [Nat.div_div_eq_div_mul, Nat.mul_comm, ← Nat.pow_succ]
    rw [modPowLoop, ih _ _ _ hk]
    have hp : ((b * b) % m) ^ (e / 2) % m = (b * b) ^ (e / 2) % m :=
      (Nat.pow_mod _ _ _).symm
    rw [← Nat.mul_mod_mod, hp, Nat.mul_mod_mod, ← Nat.pow_two, ← Nat.pow_mul]
    have he := Nat.mod_add_div e 2
    by_cases h0 : e % 2 = 0
    · simp only [h0, if_true]
      rw [show 2 * (e / 2) = e by omega]
    · simp only [h0, if_false, Nat.mod_mul_mod, Nat.mul_assoc]
      rw [← Nat.pow_succ', show (2 * (e / 2)).succ = e by omega]

def fermat (p b : ℕ) : Bool :=
  modPowLoop p (p.log2+1) b (p-1) 1 % p == 1

theorem fermat_of_prime {p b : ℕ} (pr : p.Prime) (cop : b.Coprime p) : fermat p b = true := by
  have fuel : (p-1)/2^(p.log2+1)=0 := Nat.div_eq_of_lt
    ((Nat.sub_le p 1).trans_lt (Nat.lt_log2_self (n:=p)))
  have chk := modPowLoop_correct p _ b _ 1 fuel
  have h := Nat.ModEq.pow_card_sub_one_eq_one pr cop
  change b^(p-1)%p = 1%p at h
  rw [Nat.mod_eq_of_lt pr.one_lt] at h
  simpa [fermat,chk,h] using (show true=true from rfl)

def smallTests : List ℕ := [5,7,11,13,17,19,23,29,31,37,41,43,47]

def keep (p : ℕ) : Bool := p==3 || p==5 ||
  (p % 3 == 1 && smallTests.all (fun q => q == p || p % q != 0) && fermat p 2 && fermat p 3)

theorem keep_prime {P : Finset ℕ} (r : Rules P) {p : ℕ} (hp : p ∈ P) : keep p = true := by
  have pr := (r.prime p hp).1
  obtain eq|eq|res := r.residue p hp
  · simp [keep,eq]
  · simp [keep,eq]
  by_cases th : p=3
  · simp [keep,th]
  have cp (b : ℕ) (bp : b.Prime) (ne : b ≠ p) : b.Coprime p :=
    (Nat.coprime_primes bp pr).mpr ne
  have small : smallTests.all (fun q => q == p || p % q != 0) = true := by
    apply List.all_eq_true.mpr
    intro q hq
    have qgt : 1 < q := by
      have h : smallTests.all (fun x => decide (1 < x))=true := by decide
      exact of_decide_eq_true (List.all_eq_true.mp h q hq)
    by_cases e : q=p
    · simp [e]
    · have nz : p%q ≠ 0 := by
        intro z
        rcases (Nat.dvd_prime pr).mp (Nat.dvd_of_mod_eq_zero z) with one|same <;> omega
      simp [nz]
  simp [keep,small,res,fermat_of_prime pr (cp 2 Nat.prime_two (r.prime p hp).2.1.symm),
    fermat_of_prime pr (cp 3 (by decide) (Ne.symm th))]

inductive Cert
  | high
  | low (m layer : ℕ)
  | split (p : ℕ) (absent present : Cert)
  deriving Repr

def clear (X : Finset ℕ) (n m : ℕ) : Bool :=
  decide (m ≤ n) || decide (∀ S∈(opens X).powerset,
    ∀ j∈Finset.range (Nat.log 257 (m+1)+1), ∀ i∈Finset.range ((m+1).log2+1),
      let p := 2^i * 257^j * (∏ q∈S,q) - 1
      p≤n ∨ m<p ∨ keep p = false)

theorem clear_sound {X : Finset ℕ} {n m : ℕ} (h : clear X n m = true) :
    ready X n m keep = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro p hp
  change p ∈ Finset.filter _ _ at hp
  obtain ⟨form,np,pm,kp⟩ := Finset.mem_filter.mp hp
  simp only [clear,Bool.or_eq_true,decide_eq_true_eq] at h
  rcases h with short|all
  · omega
  obtain ⟨S,hs,hm⟩ := Finset.mem_biUnion.mp form
  obtain ⟨i,hi,him⟩ := Finset.mem_biUnion.mp hm
  obtain ⟨j,hj,eq⟩ := Finset.mem_image.mp him
  have test := all S hs j hj i hi
  rw [eq] at test
  rcases test with a|a|a
  · exact (not_le_of_gt np) a
  · exact (not_lt_of_ge pm) a
  · simp [kp] at a

/- BEGIN FAST ADVANCE -/

/-- Test an increasing progression v, b*v, ... only up to its cutoff. -/
def everyPower (cap b : ℕ) (test : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel+1, v => if cap < v then true else
      test v && everyPower cap b test fuel (b*v)

private abbrev everyPower_mem {cap b : ℕ} {test : ℕ → Bool} (hb : 0 < b)
    {fuel v k : ℕ} (run : everyPower cap b test fuel v = true)
    (hk : k < fuel) (bound : b^k * v ≤ cap) : test (b^k*v) = true := by
  induction fuel generalizing k v with
  | zero => omega
  | succ f ih =>
    have bv : v ≤ cap := (Nat.le_mul_of_pos_left _ (pow_pos hb _)).trans bound
    simp only [everyPower,not_lt.mpr bv,if_false,Bool.and_eq_true] at run
    cases k with
    | zero => simpa using run.1
    | succ k =>
      rw [pow_succ,mul_assoc] at bound ⊢
      exact ih run.2 (by omega) bound

/-- For each 257-power cofactor c, start at exponent log2(n/c).
This tests at most two dyadic candidates below the requested interval. -/
def scanProduct (n m d : ℕ) : Bool :=
  everyPower (m+1) 257 (fun c =>
    let lo := (n/c).log2
    everyPower (m+1) 2 (fun z => decide (z-1 ≤ n) || !keep (z-1))
      ((m+1).log2+1-lo) (2^lo*c)) (Nat.log 257 (m+1)+1) d

private abbrev scanProduct_mem {n m d i j : ℕ} (run : scanProduct n m d = true)
    (hi : i < (m+1).log2+1) (hj : j < Nat.log 257 (m+1)+1)
    (low : n < 2^i*257^j*d-1) (high : 2^i*257^j*d-1 ≤ m) :
    keep (2^i*257^j*d-1) = false := by
  let c := 257^j*d
  have eqc : 2^i*257^j*d=2^i*c := Nat.mul_assoc .. 
  rw [eqc] at low high ⊢
  have hh : 2^i*c ≤ m+1 := by omega
  have hc : 0<c := by
    by_contra! h
    have z : c=0 := by omega
    simp [z] at low
  have csmall : c ≤ m+1 := (Nat.le_mul_of_pos_left _ (by positivity : 0<2^i)).trans hh
  have outer := everyPower_mem (by decide : 0<257) run hj csmall
  have dv : n/c < 2^i := (Nat.div_lt_iff_lt_mul hc).2 (by omega)
  have le : (n/c).log2 ≤ i := by
    by_cases z : n/c=0
    · simp [z]
    · exact ((Nat.log2_lt z).2 dv).le
  have iden : 2^(i-(n/c).log2)*(2^(n/c).log2*c)=2^i*c := by
    rw [←mul_assoc,←pow_add,Nat.sub_add_cancel le]
  have inner := everyPower_mem (by decide : 0<2) outer
    (show i-(n/c).log2 < (m+1).log2+1-(n/c).log2 by omega) (iden ▸ hh)
  change (decide (_-1 ≤ n) || !keep (_-1)) = true at inner
  rw [iden] at inner
  simpa [not_le.mpr low] using inner

/-- Traverse subset products without materializing a powerset. A prefix
whose product already exceeds m+1 has no relevant positive extension. -/
def scanSubsets (n m : ℕ) : List ℕ → ℕ → Bool
  | [], d => scanProduct n m d
  | p::ps, d => if m+1 < d then true else
      scanSubsets n m ps d && scanSubsets n m ps (d*p)

private abbrev scanSubsets_mem {n m : ℕ} {ps : List ℕ} {d : ℕ} {S : Finset ℕ}
    (run : scanSubsets n m ps d = true) (sub : S ⊆ ps.toFinset)
    (pos : 0 < d*(∏q∈S,q)) (bound : d*(∏q∈S,q) ≤ m+1) :
    scanProduct n m (d*(∏q∈S,q)) = true := by
  induction ps generalizing d S with
  | nil =>
    have e : S=∅ := by simpa using sub
    simpa [e,scanSubsets] using run
  | cons q ps ih =>
    have pp : 0 < ∏r∈S,r := by
      by_contra! no
      have hn : (∏r∈S,r)=0 := by omega
      simp [hn] at pos
    have ds := (Nat.le_mul_of_pos_right d pp).trans bound
    simp only [scanSubsets,not_lt.mpr ds,if_false,Bool.and_eq_true] at run
    by_cases hq : q∈S
    · have eqp : d*q*(∏r∈S.erase q,r)=d*(∏r∈S,r) := by
        rw [mul_assoc,Finset.mul_prod_erase S (fun r => r) hq]
      have se : S.erase q ⊆ ps.toFinset := by
        intro w hw
        have hn := Finset.ne_of_mem_erase hw
        have h := sub (Finset.mem_of_mem_erase hw)
        simpa [List.toFinset_cons,hn] using h
      rw [←eqp]
      exact ih run.2 se (eqp ▸ pos) (eqp ▸ bound)
    · apply ih run.1 _ pos bound
      intro w hw
      have ne : w≠q := fun e => hq (e ▸ hw)
      simpa [List.toFinset_cons,ne] using sub hw

/-- Structural insertion sort leaves concrete terms reducible by the kernel.
The usual multiset sorting model uses well-founded merge sort. -/
def kernelHeads (s : Multiset ℕ) : List ℕ :=
  Quot.liftOn s (List.insertionSort (· ≥ ·)) (fun a b h =>
    ((List.perm_insertionSort (· ≥ ·) a).trans
      (h.trans (List.perm_insertionSort (· ≥ ·) b).symm)).eq_of_pairwise'
      (List.pairwise_insertionSort (· ≥ ·) _) (List.pairwise_insertionSort (· ≥ ·) _))

private abbrev kernelHeads_eq (s : Multiset ℕ) : kernelHeads s = s.sort (· ≥ ·) :=
  Quot.inductionOn s (fun l => (List.mergeSort_eq_insertionSort (· ≥ ·) l).symm)

def clearFast (X : Finset ℕ) (n m : ℕ) : Bool :=
  decide (m ≤ n) || scanSubsets n m (kernelHeads (opens X).val) 1

theorem clearFast_sound {X : Finset ℕ} {n m : ℕ} (h : clearFast X n m = true) :
    ready X n m keep = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro p hp
  change p ∈ Finset.filter _ _ at hp
  obtain ⟨form,np,pm,kp⟩ := Finset.mem_filter.mp hp
  obtain ⟨S,hs,hm⟩ := Finset.mem_biUnion.mp form
  obtain ⟨i,hi,him⟩ := Finset.mem_biUnion.mp hm
  obtain ⟨j,hj,eq⟩ := Finset.mem_image.mp him
  rw [clearFast,Bool.or_eq_true] at h
  rcases h with short|run
  · have := of_decide_eq_true short; omega
  rw [kernelHeads_eq] at run
  have sub := Finset.mem_powerset.mp hs
  have positive : 0 < ∏q∈S,q := by
    by_contra! hz; have z : (∏q∈S,q)=0 := by omega
    simp [z] at eq
    omega
  have count : (∏q∈S,q) ≤ m+1 := by
    have k := Nat.le_mul_of_pos_left (∏q∈S,q) (by positivity : 0 < 2^i*257^j)
    omega
  have screened := scanSubsets_mem run
    (show S ⊆ ((opens X).sort (· ≥ ·)).toFinset by simpa using sub)
    (by simpa using positive) (by simpa using count)
  simp only [one_mul] at screened
  have bad := scanProduct_mem screened (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) (eq ▸ np) (eq ▸ pm)
  rw [eq] at bad
  simp_all


def check (lo hi : ℚ) : Cert → Finset ℕ → ℕ → Bool
  | .high,X,_ => decide (hi < mass X)
  | .low m L,X,n =>
    decide (2 ≤ m ∧ m ≤ 257^(L+1) ∧ 4*L+7 < m) &&
    clearFast X n m &&
    decide (mass X * (OMA.Weight257Roots.beta m)^(opens X).card *
      ((m:ℚ)/((m:ℚ)-4*(L:ℚ)-7)) < lo)
  | .split p a b,X,n =>
    clearFast X n (p-1) && check lo hi a X p &&
    check lo hi b (insert p X) p

theorem check_sound {P : Finset ℕ} (r : Rules P) {lo hi : ℚ} (target : lo ≤ mass P ∧ mass P ≤ hi) :
    ∀ c X n, State P X n → check lo hi c X n = true → False := by
  intro c; induction c with
  | high =>
    intro X n st ok
    exact (not_lt_of_ge ((subset_mass st.1).trans target.2)) (of_decide_eq_true ok)
  | low m L =>
    intro X n st ok
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨two,cut,room⟩,empty⟩,under⟩ := ok
    have nw := advance r st (m:=m) (keep:=keep) (fun q hq _ => keep_prime r hq)
      (by intro q hq; rw [clearFast_sound empty] at hq; simp at hq)
    exact (not_lt_of_ge (target.1.trans (completion_bound r nw two cut room))) under
  | split p no yes ino iyes =>
    intro X n st ok
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨empty,a⟩,b⟩ := ok
    have pre := advance r st (m:=p-1) (keep:=keep) (fun q hq _ => keep_prime r hq)
      (by intro q hq; rw [clearFast_sound empty] at hq; simp at hq)
    by_cases hp : p ∈ P
    · apply iyes (insert p X) p _ b
      refine ⟨Finset.insert_subset hp st.1,?_⟩
      intro q hq qp
      rcases eq_or_lt_of_le qp with eq|lt
      · simp [eq]
      · exact Finset.mem_insert_of_mem (pre.2 q hq (by omega))
    · apply ino X p _ a
      refine ⟨st.1,?_⟩
      intro q hq qp
      exact pre.2 q hq (by have ne : q ≠ p := fun eq => hp (eq ▸ hq); omega)

end CutForest1052

/- The first 1,000 integers in the ordinary-prime forest. -/

namespace Prefix1052
open Finset

def permitted : List ℕ := [3, 5, 7, 13, 19, 31, 37, 61, 73, 79, 103, 127, 139, 151, 157, 181, 223, 277, 313, 379, 433, 487, 607, 619, 631, 727, 739, 757, 823, 853, 991]
def sched : List ℕ := [7, 13, 19, 31, 37, 61, 73, 79, 103, 127, 139, 151, 157, 181, 223, 277, 313, 379, 433, 487, 607, 619, 631, 727, 739, 757, 823, 853, 991]

private def witness (p : ℕ) : ℕ :=
  (if p < 523 then (if p < 307 then (if p < 199 then (if p < 109 then (if p < 67 then 11 else (if p < 97 then 17 else 7)) else (if p < 163 then 11 else (if p < 193 then 41 else 97))) else (if p < 241 then (if p < 211 then 5 else (if p < 229 then 53 else 23)) else (if p < 271 then 11 else (if p < 283 then 17 else 71)))) else (if p < 397 then (if p < 349 then (if p < 331 then 11 else (if p < 337 then 83 else 13)) else (if p < 367 then 5 else (if p < 373 then 23 else 11))) else (if p < 439 then (if p < 409 then 199 else (if p < 421 then 41 else 211)) else (if p < 463 then (if p < 457 then 11 else 229) else (if p < 499 then 29 else 5))))) else (if p < 751 then (if p < 613 then (if p < 571 then (if p < 541 then 131 else (if p < 547 then 271 else 137)) else (if p < 577 then 11 else (if p < 601 then 17 else 43))) else (if p < 673 then (if p < 643 then 307 else (if p < 661 then 23 else 331)) else (if p < 709 then (if p < 691 then 337 else 173) else (if p < 733 then 71 else 367)))) else (if p < 877 then (if p < 811 then (if p < 769 then 47 else (if p < 787 then 11 else 197)) else (if p < 829 then 29 else (if p < 859 then 83 else 43))) else (if p < 919 then (if p < 883 then 439 else (if p < 907 then 17 else 227)) else (if p < 967 then (if p < 937 then 23 else 67) else (if p < 997 then 11 else 499))))))

private def entry (p : ℕ) : Prop :=
  p ∈ permitted ∨ ¬ p.Prime ∨ p = 2 ∨ p = 257 ∨ (p ≠ 3 ∧ p ≠ 5 ∧ p % 3 ≠ 1) ∨
  (let c := witness p
   c.Prime ∧ c ≠ 2 ∧ c ≠ 257 ∧ c < p ∧ c ∣ p+1 ∧ (c ∉ permitted ∨ c*c ∣ p+1))

private instance (p : ℕ) : Decidable (entry p) := by unfold entry; infer_instance

private def chunk (start : ℕ) : Prop := ∀ k : Fin 25, entry (start+k.val)
private instance (start : ℕ) : Decidable (chunk start) := by unfold chunk; infer_instance

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private abbrev chunk0 : chunk 0 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private abbrev chunk1 : chunk 25 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private abbrev chunk2 : chunk 50 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private abbrev chunk3 : chunk 75 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private abbrev chunk4 : chunk 100 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private abbrev chunk5 : chunk 125 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private abbrev chunk6 : chunk 150 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private abbrev chunk7 : chunk 175 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private abbrev chunk8 : chunk 200 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private abbrev chunk9 : chunk 225 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private abbrev chunk10 : chunk 250 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private abbrev chunk11 : chunk 275 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private abbrev chunk12 : chunk 300 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private abbrev chunk13 : chunk 325 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private abbrev chunk14 : chunk 350 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private abbrev chunk15 : chunk 375 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private abbrev chunk16 : chunk 400 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private abbrev chunk17 : chunk 425 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private abbrev chunk18 : chunk 450 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private abbrev chunk19 : chunk 475 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private abbrev chunk20 : chunk 500 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private abbrev chunk21 : chunk 525 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private abbrev chunk22 : chunk 550 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private abbrev chunk23 : chunk 575 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private abbrev chunk24 : chunk 600 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private abbrev chunk25 : chunk 625 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private abbrev chunk26 : chunk 650 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private abbrev chunk27 : chunk 675 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private abbrev chunk28 : chunk 700 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private abbrev chunk29 : chunk 725 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private abbrev chunk30 : chunk 750 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private abbrev chunk31 : chunk 775 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private abbrev chunk32 : chunk 800 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private abbrev chunk33 : chunk 825 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private abbrev chunk34 : chunk 850 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private abbrev chunk35 : chunk 875 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private abbrev chunk36 : chunk 900 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private abbrev chunk37 : chunk 925 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private abbrev chunk38 : chunk 950 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private abbrev chunk39 : chunk 975 := by decide +kernel
private abbrev chunks (q : Fin 40) : chunk (25*q.val) := by
  fin_cases q
  · exact chunk0
  · exact chunk1
  · exact chunk2
  · exact chunk3
  · exact chunk4
  · exact chunk5
  · exact chunk6
  · exact chunk7
  · exact chunk8
  · exact chunk9
  · exact chunk10
  · exact chunk11
  · exact chunk12
  · exact chunk13
  · exact chunk14
  · exact chunk15
  · exact chunk16
  · exact chunk17
  · exact chunk18
  · exact chunk19
  · exact chunk20
  · exact chunk21
  · exact chunk22
  · exact chunk23
  · exact chunk24
  · exact chunk25
  · exact chunk26
  · exact chunk27
  · exact chunk28
  · exact chunk29
  · exact chunk30
  · exact chunk31
  · exact chunk32
  · exact chunk33
  · exact chunk34
  · exact chunk35
  · exact chunk36
  · exact chunk37
  · exact chunk38
  · exact chunk39
private abbrev checked_table (i : Fin 1001) : entry i.val := by
  by_cases last : i.val = 1000
  · rw [last]
    decide +kernel
  let q : Fin 40 := ⟨i.val / 25, by omega⟩
  have h := chunks q (⟨i.val % 25, by omega⟩ : Fin 25)
  change entry (25*(i.val / 25) + i.val % 25) at h
  rwa [Nat.div_add_mod] at h

theorem permitted_of_mem {P : Finset ℕ}
    (prime : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ 257)
    (residue : ∀ p ∈ P, p = 3 ∨ p = 5 ∨ p % 3 = 1)
    (child : ∀ p ∈ P, ∀ c, c.Prime → c ≠ 2 → c ≠ 257 → c ∣ p+1 → c ∈ P)
    (square : ∀ p ∈ P, ∀ c, c.Prime → c ≠ 2 → c ≠ 257 → ¬ c*c ∣ p+1)
    (p : ℕ) (hp : p ∈ P) (h : p ≤ 1000) : p ∈ permitted := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    have row := checked_table ⟨p, by omega⟩
    change entry p at row
    obtain ⟨pp,p2,p257⟩ := prime p hp
    rcases row with yes | bad | bad | bad | bad | ⟨cp,c2,c257,small,div,ob⟩
    · exact yes
    · exact False.elim (bad pp)
    · exact False.elim (p2 bad)
    · exact False.elim (p257 bad)
    · rcases residue p hp with r | r | r <;> tauto
    · have hc := child p hp _ cp c2 c257 div
      rcases ob with excluded | repeated
      · exact False.elim (excluded (ih _ small hc (by omega)))
      · exact False.elim (square p hp _ cp c2 c257 repeated)

private abbrev permitted_good : ∀ p ∈ permitted.toFinset,
    p.Prime ∧ p ≠ 2 ∧ p ≠ 257 := by decide +kernel

private abbrev children_smaller : ∀ p ∈ permitted.toFinset, ∀ c ∈ permitted.toFinset,
    c ∣ p+1 → c < p := by decide +kernel

def allowed (p : ℕ) (X : Finset ℕ) : Bool :=
  decide (∀ c ∈ permitted.toFinset, c ∣ p+1 → c ∈ X ∧ ∀ q ∈ X, ¬c ∣ q+1)

def walk : List ℕ → Finset ℕ → List (Finset ℕ)
  | [], X => [X]
  | p :: l, X => walk l X ++ (if allowed p X then walk l (insert p X) else [])

private abbrev walk_complete {T : Finset ℕ}
    (children : ∀ p ∈ T, ∀ c ∈ permitted.toFinset, c ∣ p+1 → c ∈ T)
    (single : ∀ p ∈ T, ∀ q ∈ T, ∀ c ∈ permitted.toFinset, c ∣ p+1 → c ∣ q+1 → p=q)
    (l : List ℕ) (X : Finset ℕ) (xs : X ⊆ T) (cover : ∀ p ∈ T, p ∈ X ∨ p ∈ l)
    (disj : ∀ p ∈ l, p ∉ X) (sorted : l.Pairwise (· < ·))
    (perm : ∀ p ∈ l, p ∈ permitted.toFinset) : T ∈ walk l X := by
  induction l generalizing X with
  | nil =>
    have eq : X = T := Subset.antisymm xs (by
      intro p hp
      simpa using cover p hp)
    simp [walk, eq]
  | cons p l ih =>
    have ⟨order,tail⟩ := List.pairwise_cons.mp sorted
    have pd : p ∉ X := disj p (by simp)
    have ds (q) (hq : q ∈ l) := disj q (by simp [hq])
    have pm (q) (hq : q ∈ l) := perm q (by simp [hq])
    have pperm := perm p (by simp)
    by_cases inside : p ∈ T
    · have ok : allowed p X = true := by
        unfold allowed
        apply decide_eq_true
        intro c hc hd
        have ct := children p inside c hc hd
        have cp := children_smaller p pperm c hc hd
        have cx : c ∈ X := by
          rcases cover c ct with hx | hl
          · exact hx
          · rcases List.mem_cons.mp hl with eq | later
            · omega
            · have := order c later
              omega
        exact ⟨cx, fun q hq hdiv => pd ((single p inside q (xs hq) c hc hd hdiv) ▸ hq)⟩
      simp only [walk, ok, if_true, List.mem_append]
      right
      apply ih (insert p X) (Finset.insert_subset inside xs) _ _ tail pm
      · intro q hq
        rcases cover q hq with h | h
        · exact Or.inl (Finset.mem_insert_of_mem h)
        · rcases List.mem_cons.mp h with rfl | later
          · exact Or.inl (Finset.mem_insert_self _ _)
          · exact Or.inr later
      · intro q hq hin
        rcases Finset.mem_insert.mp hin with eq | earlier
        · have := order q hq
          omega
        · exact ds q hq earlier
    · simp only [walk, List.mem_append]
      left
      apply ih X xs _ ds tail pm
      intro q hq
      rcases cover q hq with h | h
      · exact Or.inl h
      · rcases List.mem_cons.mp h with rfl | later
        · contradiction
        · exact Or.inr later

theorem prefix_coverage {P : Finset ℕ}
    (prime : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ 257)
    (residue : ∀ p ∈ P, p = 3 ∨ p = 5 ∨ p % 3 = 1)
    (child : ∀ p ∈ P, ∀ c, c.Prime → c ≠ 2 → c ≠ 257 → c ∣ p+1 → c ∈ P)
    (unique : ∀ p ∈ P, ∀ q ∈ P, ∀ c, c.Prime → c ≠ 2 → c ≠ 257 →
      c ∣ p+1 → c ∣ q+1 → p=q)
    (square : ∀ p ∈ P, ∀ c, c.Prime → c ≠ 2 → c ≠ 257 → ¬ c*c ∣ p+1)
    (h3 : 3 ∈ P) (h5 : 5 ∈ P) :
    P.filter (· ≤ 1000) ∈ walk sched {3,5} := by
  apply walk_complete
  · intro p hp c hc hd
    obtain ⟨pp,le⟩ := Finset.mem_filter.mp hp
    obtain ⟨cp,c2,c257⟩ := permitted_good c hc
    exact Finset.mem_filter.mpr ⟨child p pp c cp c2 c257 hd, by
      have hperm := permitted_of_mem prime residue child square p pp le
      have := children_smaller p (List.mem_toFinset.mpr hperm) c hc hd
      omega⟩
  · intro p hp q hq c hc
    obtain ⟨cp,c2,c257⟩ := permitted_good c hc
    exact unique p (Finset.mem_filter.mp hp).1 q (Finset.mem_filter.mp hq).1 c cp c2 c257
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> simp [h3,h5]
  · intro p hp
    obtain ⟨pp,le⟩ := Finset.mem_filter.mp hp
    have h := permitted_of_mem prime residue child square p pp le
    change p ∈ 3 :: 5 :: sched at h
    simpa only [List.mem_cons, Finset.mem_insert, Finset.mem_singleton, or_assoc] using h
  · decide +kernel
  · decide +kernel
  · decide +kernel

end Prefix1052

/- Finite coloring states at cutoff 1000 for the level-ten ordinary-prime set. -/

namespace CutColorPrefix1052

open CompulsoryCut CompulsoryEnvelope CutNormalization1052

def core991 : Finset ℕ := {3, 5, 7, 19, 31, 223, 991}
def core607 : Finset ℕ := {3, 5, 7, 19, 31, 223, 607}

/-- Each pair is (Y, X). Masks 0–7 put a block in X when its bit is set.
The heads are (19, 223, 991) in the first eight states, and
(31, 223, 607) in the last eight states. -/
def states : List (Finset ℕ × Finset ℕ) := [
    ({3, 5, 7, 19, 31, 223, 991}, ∅),
    ({7, 31, 223, 991}, {3, 5, 19}),
    ({3, 5, 19, 31, 991}, {7, 223}),
    ({31, 991}, {3, 5, 7, 19, 223}),
    ({3, 5, 7, 19, 223}, {31, 991}),
    ({7, 223}, {3, 5, 19, 31, 991}),
    ({3, 5, 19}, {7, 31, 223, 991}),
    (∅, {3, 5, 7, 19, 31, 223, 991}),
    ({3, 5, 7, 19, 31, 223, 607}, ∅),
    ({3, 5, 7, 19, 223, 607}, {31}),
    ({3, 5, 19, 31, 607}, {7, 223}),
    ({3, 5, 19, 607}, {7, 31, 223}),
    ({7, 31, 223}, {3, 5, 19, 607}),
    ({7, 223}, {3, 5, 19, 31, 607}),
    ({31}, {3, 5, 7, 19, 223, 607}),
    (∅, {3, 5, 7, 19, 31, 223, 607})]

private instance (C Z : Finset ℕ) : Decidable (respects_edges C Z) := by
  unfold respects_edges
  infer_instance

theorem states_length : states.length = 16 := rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem states_exact : states.Nodup ∧ ∀ z ∈ states,
    Disjoint z.1 z.2 ∧ (z.1 ∪ z.2 = core991 ∨ z.1 ∪ z.2 = core607) ∧
      respects_edges (z.1 ∪ z.2) z.1 := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private abbrev checked991 : ∀ Y ∈ core991.powerset, respects_edges core991 Y →
    (Y, core991 \ Y) ∈ states := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private abbrev checked607 : ∀ Y ∈ core607.powerset, respects_edges core607 Y →
    (Y, core607 \ Y) ∈ states := by decide +kernel

/-- Restrict a full coloring to the prefix. Every connected component must keep its color. -/
theorem prefix_mem_states {P Y : Finset ℕ} (hY : Y ⊆ P) (hedges : respects_edges P Y)
    (cores : P.filter (· ≤ 1000) = core991 ∨ P.filter (· ≤ 1000) = core607) :
    (Y.filter (· ≤ 1000), (P \ Y).filter (· ≤ 1000)) ∈ states := by
  let C := P.filter (· ≤ 1000)
  let Z := Y.filter (· ≤ 1000)
  have sub : Z ⊆ C := by
    intro p hp
    obtain ⟨hy,small⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨hY hy,small⟩
  have edges : respects_edges C Z := by
    intro p hp q hq child
    obtain ⟨cp,sp⟩ := Finset.mem_filter.mp hp
    obtain ⟨cq,sq⟩ := Finset.mem_filter.mp hq
    simpa [Z,sp,sq] using hedges p cp q cq child
  have comp : (P \ Y).filter (· ≤ 1000) = C \ Z := by
    ext p
    simp only [C, Z, Finset.mem_filter, Finset.mem_sdiff]
    tauto
  rw [comp]
  change (Z, C \ Z) ∈ states
  change C = core991 ∨ C = core607 at cores
  rcases cores with h | h
  · rw [h] at sub edges ⊢
    exact checked991 Z (Finset.mem_powerset.mpr sub) edges
  · rw [h] at sub edges ⊢
    exact checked607 Z (Finset.mem_powerset.mpr sub) edges

/-- Retain both the finite prefix state and the two abundance windows for the very same coloring. -/
theorem extract {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (repeated : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257)
    (ha : 104 ≤ padicValNat 2 n) (level : n.factorization 257 % 2048 = 1024)
    (cores : (ordinary n).filter (· ≤ 1000) = core991 ∨
      (ordinary n).filter (· ≤ 1000) = core607) :
    ∃ (Y : Finset ℕ) (j : ℕ), Y ⊆ ordinary n ∧ 1 ≤ j ∧ j ≤ 1024 ∧
      respects_edges (ordinary n) Y ∧
      (Y.filter (· ≤ 1000), (ordinary n \ Y).filter (· ≤ 1000)) ∈ states ∧
      let c := mantissa j ((257 ^ j).log2)
      let f := 1 + 1 / (2 : ℚ) ^ 100
      2 / (c * f) ≤ abundance Y ∧ abundance Y ≤ (2 / c) * f ∧
      c / f ≤ abundance (ordinary n \ Y) ∧ abundance (ordinary n \ Y) ≤ c * f := by
  obtain ⟨Y,j,hY,hj,hm,edges,bounds⟩ := CompulsoryEnvelope.extract hn repeated ha level
  exact ⟨Y,j,hY,hj,hm,edges,prefix_mem_states hY edges cores,bounds⟩

end CutColorPrefix1052

namespace ActualRules1052
open Finset CompulsoryCut CutForest1052

theorem rules_of_balance {P : Finset ℕ} {a e : ℕ}
    (pr : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ 257)
    (res : ∀ p ∈ P, p=3 ∨ p=5 ∨ p%3=1)
    (bal : (2^a+1)*(1+257^e)*(∏ p∈P,(p+1))=2^(a+1)*257^e*(∏ p∈P,p)) :
    Rules P := by
  have source (c : ℕ) (hc : c.Prime) (div : c ∣ 257^e) : c ∈ ({257} : Finset ℕ) :=
    mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc (by norm_num : Nat.Prime 257)).mp (hc.dvd_of_dvd_pow div))
  obtain ⟨child,_,unique,_,_,sq,_⟩ :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.facts
      (fun p hp => ⟨(pr p hp).1,(pr p hp).2.1⟩) source bal
  exact ⟨pr,res,
    fun p hp c hc c2 cz => child c hc c2 (by simpa using cz) p hp,
    fun p hp q hq c hc c2 cz => unique c hc c2 (by simpa using cz) p hp q hq,
    fun p hp c hc c2 cz => sq c hc c2 (by simpa using cz) p hp⟩

theorem restrict_rules {P S : Finset ℕ} (rules : Rules P) (sub : S ⊆ P)
    (closed : ∀ c ∈ P, ∀ p ∈ S, c ∣ p+1 → c ∈ S) : Rules S := by
  exact ⟨fun p hp => rules.prime p (sub hp), fun p hp => rules.residue p (sub hp),
    fun p hp c cp c2 cz hd => closed c (rules.child p (sub hp) c cp c2 cz hd) p hp hd,
    fun p hp q hq => rules.unique p (sub hp) q (sub hq),
    fun p hp => rules.square p (sub hp)⟩

theorem both_rules {P Y : Finset ℕ} (rules : Rules P) (sub : Y ⊆ P)
    (edges : CompulsoryEnvelope.respects_edges P Y) : Rules Y ∧ Rules (P \ Y) := by
  constructor
  · apply restrict_rules rules sub
    intro c hc p hp hd
    exact (edges c hc p (sub hp) hd).mpr hp
  · apply restrict_rules rules Finset.sdiff_subset
    intro c hc p hp hd
    obtain ⟨pp,py⟩ := mem_sdiff.mp hp
    exact mem_sdiff.mpr ⟨hc,fun cy => py ((edges c hc p pp hd).mp cy)⟩

theorem prefix_state (P : Finset ℕ) (t : ℕ) : State P (P.filter (· ≤ t)) t :=
  ⟨Finset.filter_subset _ _,fun _ hp le => mem_filter.mpr ⟨hp,le⟩⟩

theorem mass_of_balance {P : Finset ℕ} {a e : ℕ}
    (pr : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ 257) (ha : 104 ≤ a) (he : 1024 ≤ e)
    (bal : (2^a+1)*(1+257^e)*(∏ p∈P,(p+1))=2^(a+1)*257^e*(∏ p∈P,p)) :
    let H := (2:ℚ)^100
    2*H/(H+1) ≤ mass P ∧ mass P ≤ 2*(H+1)/H := by
  let f := 1+1/(2:ℚ)^100
  let ex := (1+1/(2:ℚ)^a)*(1+1/(257:ℚ)^e)
  have eq := global_abundance (Finset.empty_subset P) (fun p h => (pr p h).1.pos) bal
  have massEq : mass P * ex = 2 := by
    have ae : abundance (∅ : Finset ℕ) = 1 := by simp [abundance]
    rw [ae,one_mul,Finset.sdiff_empty,abundance_eq_prod (fun p hp => (pr p hp).1.pos)] at eq
    simpa only [ex,mass,mul_assoc] using eq
  have bounded : ex ≤ f := (CutNormalization1052.error_budget ha he).2
  have lo (x : ℚ) (h : 0 ≤ x) : 1 ≤ 1+x := by linarith
  have atLeast : 1 ≤ ex := one_le_mul_of_one_le_of_one_le (lo _ (by positivity)) (lo _ (by positivity))
  have pos : 0 ≤ mass P := Finset.prod_nonneg fun p _ => by positivity
  constructor
  · have := mul_le_mul_of_nonneg_left bounded pos
    change mass P * ex ≤ mass P * (1+1/(2:ℚ)^100) at this
    rw [massEq] at this
    norm_num at this ⊢
    linarith
  · have cmp := mul_le_mul_of_nonneg_left atLeast pos
    rw [mul_one,massEq] at cmp
    exact cmp.trans (by norm_num)

end ActualRules1052

namespace CutFinish1052
open Finset CompulsoryCut CutForest1052 CutColorPrefix1052

def WholeCertified : Prop :=
  ∀ {P X : Finset ℕ}, Rules P → State P X 1000 → X ∈ Prefix1052.walk Prefix1052.sched {3,5} →
    (let h := (2:ℚ)^100; 2*h/(h+1) ≤ mass P ∧ mass P ≤ 2*(h+1)/h) →
    X=core991 ∨ X=core607

def ColorsCertified : Prop :=
  ∀ {Y X V W : Finset ℕ}, Rules Y → Rules X → State Y V 1000 → State X W 1000 →
    (V,W) ∈ states → ∀ j : ℕ, 1 ≤ j → j ≤ 1024 →
    (let c := CutNormalization1052.mantissa j ((257^j).log2)
     let f := 1+1/(2:ℚ)^100
     2/(c*f) ≤ mass Y ∧ mass Y ≤ (2/c)*f ∧ c/f ≤ mass X ∧ mass X ≤ c*f) → False

theorem solution_of_certificates (whole : WholeCertified) (colors : ColorsCertified) :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3_H2_R1.H1 := by
  intro _E
  refine ⟨88,?_⟩
  intro n hn repeated res _even _bound level
  by_contra! high
  have ha : 104 ≤ padicValNat 2 n := by omega
  have ha' : 104 ≤ n.factorization 2 := (Nat.factorization_def n Nat.prime_two) ▸ ha
  have he : 1024 ≤ n.factorization 257 := level ▸ Nat.mod_le _ _
  obtain ⟨pr,bal⟩ := ordinary_facts hn repeated
  obtain ⟨p3,p5,rem⟩ := CutResidue1052.actual_residue hn repeated (by omega)
  have rules := ActualRules1052.rules_of_balance pr rem bal
  have initial := Prefix1052.prefix_coverage rules.prime rules.residue rules.child
    rules.unique rules.square p3 p5
  have core := whole rules (ActualRules1052.prefix_state _ 1000) initial
    (ActualRules1052.mass_of_balance pr ha' he bal)
  obtain ⟨Y,j,sub,hj,hm,edges,pair,windows⟩ := CutColorPrefix1052.extract hn repeated ha level core
  obtain ⟨ry,rx⟩ := ActualRules1052.both_rules rules sub edges
  apply colors ry rx (ActualRules1052.prefix_state _ 1000) (ActualRules1052.prefix_state _ 1000)
    pair j hj hm
  have yp := abundance_eq_prod (fun p hp => (ry.prime p hp).1.pos)
  have xp := abundance_eq_prod (fun p hp => (rx.prime p hp).1.pos)
  simpa only [yp,xp,mass] using windows
end CutFinish1052

/- Shared finite exclusion data for the unitary-perfect level-ten branch. -/
namespace CutReplay1052
open CutForest1052
def t0 : Cert := .high
def t1 : Cert := .low 1000 1
def t2 : Cert := .low 1782 1
def t3 : Cert := .low 1776 1
def t4 : Cert := .low 4110 1
def t5 : Cert := .low 2502 1
def t6 : Cert := .split 1777 t5 t5
def t7 : Cert := .low 1950 1
def t8 : Cert := .split 1783 t7 t7
def t9 : Cert := .split 1783 t4 t4
def t10 : Cert := .split 2503 t4 t4
def t11 : Cert := .split 1951 t10 t10
def t12 : Cert := .split 1783 t11 t11
def t13 : Cert := .low 8190 1
def t14 : Cert := .split 4111 t13 t13
def t16 : Cert := .split 1783 t10 (.split 2503 t14 t14)
def t17 : Cert := .low 3582 1
def t19 : Cert := .split 1777 (.split 3583 t14 t14) t14
def t20 : Cert := .low 3966 1
def t21 : Cert := .split 1063 t17 t20
def t22 : Cert := .split 1063 t17 t4
def t23 : Cert := .low 7932 1
def t24 : Cert := .split 4111 t23 t23
def t25 : Cert := .split 3967 t14 t24
def t27 : Cert := .split 1213 t17 (.split 3583 t25 t25)
def t28 : Cert := .low 7926 1
def t29 : Cert := .split 4111 t28 t28
def t30 : Cert := .split 3583 t29 t29
def t31 : Cert := .split 1213 t30 t30
def t32 : Cert := .split 3463 t4 t4
def t34 : Cert := .low 16446 1
def t35 : Cert := .low 16380 1
def t36 : Cert := .split 8191 t34 t35
def t37 : Cert := .split 8221 t34 t34
def t39 : Cert := .split 8191 t37 (.split 8221 t35 t35)
def t40 : Cert := .split 4111 t36 t39
def t41 : Cert := .low 32886 1
def t42 : Cert := .split 16447 t41 t41
def t43 : Cert := .split 16381 t42 t42
def t44 : Cert := .low 131070 2
def t45 : Cert := .split 16447 t44 t44
def t46 : Cert := .split 16381 t45 t45
def t47 : Cert := .split 8221 t43 t46
def t48 : Cert := .split 8191 t37 t47
def t51 : Cert := .split 1213 (.split 3463 t14 t14) (.split 3463 t40 (.split 4111 t36 t48))
def t52 : Cert := .split 4111 t13 t39
def t53 : Cert := .split 7933 t36 t36
def t54 : Cert := .low 19530 1
def t55 : Cert := .low 63462 1
def t56 : Cert := .split 19531 t55 t55
def t57 : Cert := .split 16447 t54 t56
def t58 : Cert := .split 16381 t57 t57
def t64 : Cert := .split 19531 t41 t41
def t65 : Cert := .split 16447 t54 t64
def t66 : Cert := .split 16381 t65 t65
def t67 : Cert := .low 63486 1
def t68 : Cert := .split 19531 t67 t67
def t69 : Cert := .split 16447 t68 t68
def t76 : Cert := .low 126942 2
def t77 : Cert := .split 19531 t76 t76
def t78 : Cert := .split 16447 t77 t77
def t80 : Cert := .split 16447 t64 t64
def t81 : Cert := .split 16381 t80 t80
def t85 : Cert := .split 16447 t56 t56
def t87 : Cert := .split 32887 t55 t55
def t99 : Cert := .split 1783 (.split 3967 t52 (.split 4111 t53 (.split 7933 t39 (.split 8191 t37 (.split 8221 t35 t58))))) (.split 3967 (.split 4111 t36 (.split 8191 t37 (.split 8221 t66 (.split 16381 t69 t69)))) (.split 4111 (.split 7933 t36 (.split 8191 t34 t58)) (.split 7933 (.split 8191 (.split 8221 t65 t78) (.split 8221 t81 (.split 16381 t78 t78))) (.split 8191 (.split 8221 t80 t85) (.split 8221 (.split 16381 (.split 16447 t64 (.split 19531 t41 t87)) (.split 16447 t64 (.split 19531 t87 t87))) (.split 16381 t85 t85))))))
def t100 : Cert := .low 37656 1
def t101 : Cert := .split 19531 t100 t44
def t102 : Cert := .split 16447 t101 t101
def t105 : Cert := .split 19531 t44 t44
def t106 : Cert := .split 16447 t54 t105
def t107 : Cert := .split 16447 t105 t105
def t108 : Cert := .split 16381 t107 t107
def t113 : Cert := .split 32887 t44 t44
def t116 : Cert := .split 19531 t41 t113
def t119 : Cert := .split 37657 t44 t44
def t124 : Cert := .split 19531 t119 t44
def t131 : Cert := .split 16447 t64 t116
def t133 : Cert := .split 19531 t113 t113
def t134 : Cert := .split 16447 t133 t133
def t143 : Cert := .low 228222 2
def t147 : Cert := .low 263166 2
def t149 : Cert := .low 524286 2
def t150 : Cert := .split 263167 t149 t149
def t166 : Cert := .low 263070 2
def t176 : Cert := .split 263071 t150 t150
def t180 : Cert := .low 1052286 2
def t181 : Cert := .split 528391 t180 t180
def t182 : Cert := .low 1048572 2
def t183 : Cert := .split 528391 t182 t182
def t184 : Cert := .split 524287 t181 t183
def t186 : Cert := .low 2029566 2
def t187 : Cert := .split 528391 t186 t186
def t188 : Cert := .split 524287 t187 t183
def t191 : Cert := .split 263167 t184 t184
def t194 : Cert := .split 1048573 t186 t186
def t196 : Cert := .split 524287 t187 (.split 528391 t182 t194)
def t205 : Cert := .split 524287 t187 (.split 528391 t194 t194)
def t217 : Cert := .low 262110 2
def t218 : Cert := .low 524220 2
def t219 : Cert := .split 263167 t218 t218
def t220 : Cert := .split 262111 t150 t219
def t226 : Cert := .split 131071 t143 (.split 228223 t220 t220)
def t232 : Cert := .low 2113566 2
def t233 : Cert := .split 528391 t232 t232
def t234 : Cert := .split 524287 t233 t183
def t235 : Cert := .split 524221 t234 t234
def t236 : Cert := .split 263167 t218 t235
def t242 : Cert := .low 1048446 2
def t243 : Cert := .split 528391 t242 t242
def t249 : Cert := .split 524287 t243 t243
def t250 : Cert := .split 263167 t149 t249
def t255 : Cert := .split 263167 t249 t249
def t256 : Cert := .split 263167 t235 t235
def t258 : Cert := .split 1048573 t232 t232
def t260 : Cert := .split 524287 t233 (.split 528391 t182 t258)
def t261 : Cert := .split 524221 t260 t260
def t265 : Cert := .low 2096892 2
def t266 : Cert := .split 1048573 t265 t265
def t267 : Cert := .split 1048447 t258 t266
def t269 : Cert := .split 524287 t243 (.split 528391 t242 t267)
def t272 : Cert := .split 524287 t233 (.split 528391 t258 t258)
def t273 : Cert := .split 524221 t272 t272
def t276 : Cert := .split 1048447 t232 t265
def t278 : Cert := .split 528391 t267 t267
def t279 : Cert := .split 524287 (.split 528391 t242 t276) t278
def t280 : Cert := .split 263167 t269 t279
def t292 : Cert := .split 1048447 t194 t194
def t294 : Cert := .split 524287 t243 (.split 528391 t242 t292)
def t297 : Cert := .split 524221 t205 t205
def t302 : Cert := .split 1048447 t186 t186
def t303 : Cert := .split 528391 t302 t302
def t304 : Cert := .low 2499966 2
def t305 : Cert := .split 2113567 t304 t304
def t316 : Cert := .low 4074990 2
def t390 : Cert := .split 63487 t44 t44
def t395 : Cert := .split 131071 t147 t147
def t398 : Cert := .low 253950 2
def t401 : Cert := .split 155383 t147 t147
def t418 : Cert := .split 131071 t398 t398
def t421 : Cert := .split 131071 t147 t150
def t425 : Cert := .low 507900 2
def t426 : Cert := .split 263167 t425 t425
def t427 : Cert := .split 253951 t150 t426
def t430 : Cert := .split 155383 t150 t150
def t449 : Cert := .split 263167 t149 t234
def t450 : Cert := .split 263167 t234 t234
def t464 : Cert := .low 2104566 2
def t465 : Cert := .split 528391 t464 t464
def t466 : Cert := .split 524287 t465 t183
def t471 : Cert := .split 1052287 t232 t232
def t472 : Cert := .split 1048573 t471 t471
def t474 : Cert := .split 524287 t181 (.split 528391 t182 t472)
def t476 : Cert := .split 1048573 t464 t464
def t478 : Cert := .split 524287 t465 (.split 528391 t476 t476)
def t486 : Cert := .split 528391 t472 t472
def t487 : Cert := .split 524287 (.split 528391 t180 t471) t486
def t488 : Cert := .split 528391 t471 t471
def t489 : Cert := .split 524287 t488 t486
def t499 : Cert := .low 8126430 2
def t536 : Cert := .low 4095036 2
def t537 : Cert := .split 2113567 t536 t536
def t545 : Cert := .low 4194270 2
def t546 : Cert := .split 2113567 t545 t545
def t547 : Cert := .split 1052287 t546 t546
def t558 : Cert := .split 2104567 t546 t546
def t559 : Cert := .split 1048573 t464 t558
def t562 : Cert := .split 1048573 t558 t558
def t649 : Cert := .low 2538 1
def t652 : Cert := .split 2557 t4 t4
def t655 : Cert := .split 1039 (.split 1279 (.split 1663 t649 t649) (.split 1663 (.low 2556 1) t652)) t4
def t656 : Cert := .split 1279 t4 t652
def t661 : Cert := .split 1279 t4 (.split 2557 t4 (.split 4111 (.low 5112 1) (.split 5113 t13 t13)))
def t663 : Cert := .split 1663 (.split 2053 t14 t14) t14
def t667 : Cert := .split 8191 t45 t46
def t668 : Cert := .split 16447 t113 t113
def t669 : Cert := .split 8221 t668 t45
def t670 : Cert := .split 16381 t668 t668
def t671 : Cert := .split 131071 t166 t166
def t672 : Cert := .split 16447 t44 t671
def t674 : Cert := .split 8221 t670 (.split 16381 t45 t672)
def t677 : Cert := .split 1663 (.split 4111 t36 (.split 8191 (.split 8221 t34 t45) t47)) (.split 4111 t667 (.split 8191 t669 t674))
def t678 : Cert := .split 8191 t34 t46
def t679 : Cert := .split 8221 t42 t45
def t681 : Cert := .split 8191 t679 (.split 8221 t670 t46)
def t682 : Cert := .split 4111 t678 t681
def t684 : Cert := .low 1000000 2
def t685 : Cert := .split 528391 t684 t684
def t687 : Cert := .split 263167 t149 (.split 524287 t685 t685)
def t729 : Cert := .split 1048573 t232 t546
def t731 : Cert := .split 524287 t233 (.split 528391 t258 t729)
def t739 : Cert := .split 4111 (.split 8191 (.split 16447 t44 t395) (.split 16381 (.split 16447 (.split 131071 (.split 262111 t250 (.split 263167 t235 t261)) (.split 262111 t280 (.split 263167 t273 (.split 524221 t272 t731)))) t0) t0)) t0
def t743 : Cert := .split 4111 t36 (.split 8191 (.split 8221 t65 t107) (.split 8221 t81 t108))
def t757 : Cert := .split 7927 t667 t667
def t758 : Cert := .split 131071 t217 t217
def t783 : Cert := .split 524287 t465 (.split 528391 t182 t476)
def t796 : Cert := .split 524287 (.split 528391 t276 t276) t278
def t797 : Cert := .low 16842750 2
def t803 : Cert := .low 16777182 2
def t854 : Cert := .split 4194271 t797 t797
def t860 : Cert := .split 4194271 t803 t803
def t885 : Cert := .low 33554166 3
def t886 : Cert := .split 16842751 t885 t885
def t894 : Cert := .split 4194271 t797 t886
def t895 : Cert := .low 67108350 3
def t896 : Cert := .split 16842751 t895 t895
def t898 : Cert := .low 134725566 3
def t913 : Cert := .low 134742006 3
def t914 : Cert := .split 33554167 t913 t913
def t926 : Cert := .low 1082142702 3
def t927 : Cert := .low 1073733342 3
def t944 : Cert := .split 67108351 t913 t913
def t945 : Cert := .split 16842751 t895 t944
def t946 : Cert := .low 536866806 3
def t950 : Cert := .low 269484012 3
def t954 : Cert := .split 269484013 t926 t926
def t955 : Cert := .split 134742007 t926 t954
def t982 : Cert := .low 2147477502 3
def t983 : Cert := .split 1082142703 t982 t982
def t1013 : Cert := .low 2147483646 3
def t1025 : Cert := .split 134742007 t1013 t950
def t1035 : Cert := .split 269484013 t1013 t1013
def t1036 : Cert := .split 134742007 t1013 t1035
def t1039 : Cert := .low 4311744510 3
def t1040 : Cert := .split 2164293631 t1039 t1039
def t1041 : Cert := .split 2147483647 t1040 t1040
def t1066 : Cert := .split 269484013 t982 t982
def t1067 : Cert := .split 134742007 t982 t1066
def t1069 : Cert := .split 2147477503 t1041 t1041
def t1094 : Cert := .split 2113567 t797 t797
def t1098 : Cert := .split 2113567 t316 t316
def t1105 : Cert := .split 2113567 t803 t803
def t1214 : Cert := .low 33548286 3
def t1215 : Cert := .split 16842751 t1214 t1214
def t1237 : Cert := .split 16777183 t1215 t1215
def t1240 : Cert := .low 116916222 3
def t1329 : Cert := .split 1082142703 t1013 t1013
def t1470 : Cert := .low 17314216956 4
def t1471 : Cert := .split 4328587261 t1470 t1470
def t1472 : Cert := .split 4311744511 t1471 t1471
def t1508 : Cert := .split 524221 t234 t260
def t1511 : Cert := .split 263167 t1508 t273
def t1515 : Cert := .split 524221 t260 t272
def t1519 : Cert := .split 1048573 t546 t546
def t1521 : Cert := .split 524287 t233 (.split 528391 t258 t1519)
def t1529 : Cert := .low 2499943 2
def t1590 : Cert := .split 16842751 t926 t913
def t1611 : Cert := .split 16842751 t898 t898
def t1618 : Cert := .split 16777183 t1590 t1590
def t1704 : Cert := .low 9960216 2
def t1719 : Cert := .split 16842751 t982 t913
def t1724 : Cert := .split 16842751 t1013 t913
def t1899 : Cert := .low 558396211326 4
def t1901 : Cert := .low 137975824350 4
def t1908 : Cert := .low 554059169406 4
def t1956 : Cert := .low 8864946716670 5
def t1978 : Cert := .low 8830452758526 5
def t2031 : Cert := .low 1244952 2
def t2049 : Cert := .low 2509860 2
def t2099 : Cert := .split 33548287 t913 t913
def t2103 : Cert := .split 33548287 t926 t926
def t2104 : Cert := .split 16842751 t2103 t2099
def t2105 : Cert := .split 16777183 t2104 t2104
def t2144 : Cert := .split 17314316287 t1901 t1901
def t2231 : Cert := .low 2224893852666 5
def t2592 : Cert := .low 70919540178942 5
def t2658 : Cert := .low 283678294933470 5
def t2958 : Cert := .split 4111 t36 (.split 8191 (.split 8221 t34 t106) (.split 8221 (.split 16381 t65 t80) t108))
def t2959 : Cert := .split 1783 t14 t52
def t2960 : Cert := .split 1783 t14 t14
def t2968 : Cert := .split 4111 (.split 7927 (.split 8191 t34 (.split 16381 (.split 16447 t54 t101) t102)) (.split 8191 t106 t108)) (.split 7927 (.split 8191 (.split 8221 t80 t102) (.split 8221 (.split 16381 (.split 16447 t64 (.split 19531 (.split 32887 t100 t100) t113)) (.split 16447 t116 (.split 19531 (.split 32887 (.split 37657 t44 (.low 37657 1)) t119) t113))) (.split 16381 (.split 16447 t101 t124) (.split 16447 t124 t124)))) (.split 8191 (.split 8221 t131 t107) (.split 8221 (.split 16381 t134 t134) t108)))
def t2969 : Cert := .split 16447 t44 (.split 131071 t143 t143)
def t2978 : Cert := .split 16447 t124 (.split 19531 (.split 37657 t395 t395) t395)
def t2982 : Cert := .split 263167 t234 t260
def t2992 : Cert := .split 4226107 t803 t803
def t2994 : Cert := .split 4226107 t797 t797
def t3011 : Cert := .low 543054876 3
def t3103 : Cert := .split 134742007 t3011 t950
def t3139 : Cert := .split 269484013 t3011 t3011
def t3142 : Cert := .split 269484013 t946 t946
def t3146 : Cert := .split 134742007 t3011 t3139
def t3147 : Cert := .split 543054877 t926 t926
def t3180 : Cert := .split 528391 t292 t292
def t3181 : Cert := .split 524287 t303 t3180
def t3191 : Cert := .split 19531 (.split 37657 (.split 131071 t217 t220) (.split 131071 t220 t220)) (.split 131071 (.split 262111 t255 (.split 263167 (.split 524221 t188 t188) (.split 524221 t196 t205))) (.split 262111 (.split 263167 t294 t3181) (.split 263167 t297 (.split 524221 t205 (.split 524287 t187 (.split 528391 t194 (.split 1048573 (.split 2029567 t232 t305) (.split 2029567 t305 (.split 2113567 t304 (.split 2499967 t545 t545))))))))))
def t3193 : Cert := .split 524287 (.split 528391 t242 t302) t3180
def t3194 : Cert := .split 263167 t3193 t3181
def t3195 : Cert := .low 2499942 2
def t3196 : Cert := .split 2113567 t3195 t3195
def t3197 : Cert := .split 2029567 t232 t3196
def t3206 : Cert := .split 2509861 t316 t316
def t3207 : Cert := .split 2499943 t3206 t316
def t3208 : Cert := .split 2113567 t3195 t3207
def t3209 : Cert := .split 2509861 t803 t803
def t3214 : Cert := .split 2113567 t3207 t3207
def t3216 : Cert := .split 2499943 (.split 2509861 t797 t797) t797
def t3224 : Cert := .split 262111 t3194 (.split 263167 t297 (.split 524221 (.split 524287 t187 (.split 528391 t194 (.split 1048573 t3197 (.split 2029567 t3196 (.split 2113567 t3195 (.split 2499943 (.split 2509861 t1704 t797) t797)))))) (.split 524287 t187 (.split 528391 (.split 1048573 t186 t3197) (.split 1048573 (.split 2029567 t3208 (.split 2113567 (.split 2499943 t3209 t1529) (.split 2499943 t3209 t803))) (.split 2029567 t3214 (.split 2113567 t3216 t3216)))))))
def t3226 : Cert := .split 2113567 t3195 (.split 2499943 t2049 t1529)
def t3227 : Cert := .split 2509861 t545 t545
def t3228 : Cert := .split 2499943 t3227 t545
def t3229 : Cert := .split 2113567 t3195 t3228
def t3235 : Cert := .split 2499943 t3206 t1529
def t3238 : Cert := .split 2499943 t3227 t1529
def t3239 : Cert := .split 2113567 t3238 t3228
def t3240 : Cert := .split 2113567 t3228 t3228
def t3246 : Cert := .split 524287 t303 (.split 528391 t292 (.split 1048447 (.split 1048573 t3197 (.split 2029567 t3226 t3229)) (.split 1048573 (.split 2029567 (.split 2096893 t3226 t3208) (.split 2096893 t3229 t3229)) (.split 2029567 (.split 2096893 t3208 (.split 2113567 t3235 t3207)) (.split 2096893 t3239 t3240)))))
def t3252 : Cert := .split 2029567 t3208 t3239
def t3255 : Cert := .split 2029567 (.split 2096893 t3214 t3214) (.split 2096893 t3240 t3240)
def t3257 : Cert := .split 528391 (.split 1048447 t186 (.split 2029567 (.split 2096893 t232 t3196) (.split 2096893 t3196 (.split 2113567 t3195 t3238)))) (.split 1048447 t3252 t3255)
def t3258 : Cert := .split 2029567 t3214 t3240
def t3261 : Cert := .split 1048447 (.split 1048573 t3252 t3258) (.split 1048573 t3255 t3255)
def t3263 : Cert := .split 2499943 (.split 2509861 t545 t854) t545
def t3265 : Cert := .split 2029567 t3214 (.split 2113567 t3228 t3263)
def t3267 : Cert := .split 4074991 t860 t860
def t3270 : Cert := .split 2113567 t3207 (.split 2499943 (.split 2509861 t316 t3267) t316)
def t3276 : Cert := .split 2499943 (.split 2509861 t860 t860) t860
def t3277 : Cert := .split 2113567 t3228 t3276
def t3280 : Cert := .low 9640446 2
def t3281 : Cert := .split 4194271 t3280 t3280
def t3283 : Cert := .split 4074991 t854 t854
def t3285 : Cert := .split 2499943 (.split 2509861 (.split 4074991 t3281 t854) t3283) t3283
def t3288 : Cert := .split 2499943 (.split 2509861 t316 t3283) t316
def t3289 : Cert := .split 2113567 t3288 t3285
def t3292 : Cert := .split 2499943 (.split 2509861 t854 t854) t854
def t3294 : Cert := .split 2113567 t3292 t3292
def t3298 : Cert := .split 1048447 (.split 1048573 t3258 t3265) (.split 1048573 (.split 2029567 (.split 2096893 t3214 t3270) (.split 2096893 (.split 2113567 t3228 (.split 2499943 (.split 2509861 t545 t860) t545)) t3277)) (.split 2029567 (.split 2096893 (.split 2113567 t3207 t3285) t3289) (.split 2096893 (.split 2113567 t3263 t3292) t3294)))
def t3299 : Cert := .split 528391 t3261 t3298
def t3300 : Cert := .split 524287 t3257 t3299
def t3301 : Cert := .split 263167 t3246 t3300
def t3303 : Cert := .split 2029567 (.split 2113567 t3195 t3235) t3229
def t3306 : Cert := .split 1048573 t3258 t3258
def t3308 : Cert := .split 524287 (.split 528391 t186 t3303) (.split 528391 (.split 1048573 t3303 t3252) t3306)
def t3314 : Cert := .split 524287 (.split 528391 t3197 t3258) (.split 528391 t3306 (.split 1048573 (.split 2029567 t3270 t3277) (.split 2029567 t3289 t3294)))
def t3315 : Cert := .split 524221 t3308 t3314
def t3317 : Cert := .split 4194271 t1704 t1704
def t3319 : Cert := .split 2499943 (.split 2509861 t3317 t854) t854
def t3322 : Cert := .split 528391 t3258 (.split 2029567 (.split 2113567 t3207 t3288) (.split 2113567 t3228 t3319))
def t3324 : Cert := .split 2499943 (.split 2509861 t3317 t860) t860
def t3327 : Cert := .split 4074991 t3281 t3317
def t3329 : Cert := .split 2499943 (.split 2509861 t3327 t3283) t3283
def t3331 : Cert := .split 2113567 t3319 t3319
def t3335 : Cert := .split 2499943 (.split 2509861 t3327 t3267) t3267
def t3342 : Cert := .split 528391 (.split 1048573 (.split 2029567 t3270 (.split 2113567 t3228 t3324)) (.split 2029567 (.split 2113567 t3288 t3329) t3331)) (.split 1048573 (.split 2029567 (.split 2113567 t3335 t3335) (.split 2113567 t3324 t3324)) (.split 2029567 (.split 2113567 t3329 t3329) t3331))
def t3343 : Cert := .split 524287 t3322 t3342
def t3345 : Cert := .split 2029567 (.split 2113567 t3285 t3285) t3294
def t3346 : Cert := .split 528391 t3265 t3345
def t3349 : Cert := .split 2499943 (.split 2509861 (.split 4074991 t3281 t860) t3267) t3267
def t3351 : Cert := .split 2113567 t3276 t3276
def t3352 : Cert := .split 2029567 (.split 2113567 t3349 t3349) t3351
def t3353 : Cert := .split 1048573 t3352 t3345
def t3354 : Cert := .split 9640447 t797 t797
def t3365 : Cert := .split 19999543 t885 t885
def t3371 : Cert := .split 1048573 t3352 (.split 2029567 (.split 2113567 (.split 2499943 (.split 2509861 (.split 4074991 (.split 4194271 t3280 t3354) t854) t3283) t3283) (.split 2499943 (.split 2509861 (.split 4074991 (.split 4194271 t3354 t3354) t854) t3283) t3283)) (.split 2113567 t3292 (.split 2499943 (.split 2509861 t854 t894) (.split 4194271 t797 (.split 16842751 t3365 t3365)))))
def t3372 : Cert := .split 528391 t3353 t3371
def t3373 : Cert := .split 524287 t3346 t3372
def t3374 : Cert := .split 524221 t3343 t3373
def t3375 : Cert := .split 263167 t3315 t3374
def t3376 : Cert := .split 262111 t3301 t3375
def t3377 : Cert := .split 131071 t3224 t3376
def t3378 : Cert := .split 37657 t3377 t0
def t3379 : Cert := .split 19531 t3378 t0
def t3380 : Cert := .split 16447 t3191 t3379
def t3381 : Cert := .split 622477 t186 t2031
def t3387 : Cert := .split 1244953 t186 t186
def t3388 : Cert := .split 622477 t186 t3387
def t3391 : Cert := .split 622477 t194 (.split 1048573 t3387 t3387)
def t3394 : Cert := .split 263167 (.split 524287 (.split 528391 t3381 t3381) (.split 528391 (.split 622477 t182 t182) (.split 622477 t194 (.split 1048573 t2031 t2031)))) (.split 524287 (.split 528391 t3381 t3388) (.split 528391 t3391 t3391))
def t3396 : Cert := .split 2113567 t2049 t2049
def t3399 : Cert := .split 2029567 t232 t546
def t3400 : Cert := .split 2029567 t1098 t546
def t3402 : Cert := .split 1244953 t3400 t3400
def t3406 : Cert := .split 524287 (.split 528391 t3388 t3388) (.split 528391 t3391 (.split 622477 (.split 1048573 t186 (.split 2029567 t3396 t3396)) (.split 1048573 (.split 1244953 t3399 t3400) t3402)))
def t3410 : Cert := .split 2113567 t2049 t3227
def t3411 : Cert := .split 2029567 (.split 2113567 t2049 t3206) t3410
def t3415 : Cert := .split 2113567 t3227 t3227
def t3416 : Cert := .split 2029567 (.split 2113567 t3206 t3206) t3415
def t3422 : Cert := .split 2113567 t545 t860
def t3423 : Cert := .split 2029567 (.split 2113567 t316 t3267) t3422
def t3426 : Cert := .split 2113567 t545 t854
def t3429 : Cert := .split 2113567 t854 t854
def t3430 : Cert := .split 2029567 (.split 2113567 t3283 t3283) t3429
def t3435 : Cert := .split 524287 (.split 528391 (.split 622477 t186 (.split 1244953 t186 t3399)) (.split 622477 t3411 t3402)) (.split 528391 (.split 622477 (.split 1048573 t3411 t3416) (.split 1048573 t3402 t3402)) (.split 622477 (.split 1048573 t3416 t3416) (.split 1048573 (.split 1244953 t3400 t3423) (.split 1244953 (.split 2029567 (.split 2113567 t316 t3283) t3426) t3430))))
def t3436 : Cert := .split 263167 t3406 t3435
def t3437 : Cert := .split 131071 t3394 t3436
def t3438 : Cert := .split 37657 t3437 t0
def t3439 : Cert := .split 19531 t3438 t0
def t3440 : Cert := .split 16447 t3439 t0
def t3441 : Cert := .split 16381 t3380 t3440
def t3442 : Cert := .split 8191 t2978 t3441
def t3443 : Cert := .split 263167 t272 t272
def t3465 : Cert := .split 8191 (.split 16447 (.split 19531 t421 (.split 131071 t2982 t3443)) (.split 19531 (.split 131071 (.split 263167 t272 (.split 524287 t233 (.split 528391 t258 (.split 1048573 t232 t3196)))) (.split 263167 (.split 524287 (.split 528391 t232 t3196) (.split 528391 (.split 1048573 t3196 t3229) (.split 1048573 t3240 t3240))) (.split 524287 (.split 528391 t3239 t3240) (.split 528391 (.split 1048573 t3240 (.split 2113567 t3228 t3292)) (.split 1048573 t3351 t3294))))) t0)) t0
def t3466 : Cert := .split 7927 t3442 t3465
def t3467 : Cert := .split 4111 t3466 t0
def t3469 : Cert := .split 4111 t36 (.split 8191 t679 t47)
def t3470 : Cert := .split 1783 t52 t3469
def t3474 : Cert := .split 131071 t150 t150
def t3487 : Cert := .split 16447 t41 t113
def t3488 : Cert := .split 8221 t3487 t45
def t3489 : Cert := .split 16447 t44 t758
def t3494 : Cert := .split 8191 t3488 (.split 8221 t670 (.split 16381 t3489 (.split 16447 t44 (.split 131071 t166 t176))))
def t3495 : Cert := .split 8221 t668 t672
def t3498 : Cert := .split 32887 t395 t395
def t3501 : Cert := .split 16381 (.split 16447 t113 (.split 32887 t758 t758)) (.split 16447 t3498 (.split 32887 t421 t3474))
def t3578 : Cert := .split 16842751 t1240 t1240
def t3820 : Cert := .split 1052287 t265 t265
def t3822 : Cert := .split 1048447 t472 (.split 1048573 t3820 t3820)
def t3826 : Cert := .split 1048447 t464 t265
def t3828 : Cert := .split 1048447 t476 t266
def t3829 : Cert := .split 528391 t3828 t3828
def t3840 : Cert := .split 262111 (.split 263071 (.split 263167 t249 (.split 524287 t243 (.split 528391 t242 t3822))) (.split 263167 t249 (.split 524287 (.split 528391 t242 t3826) t3829))) (.split 263071 (.split 263167 (.split 524221 t184 t474) (.split 524221 t487 t487)) (.split 263167 (.split 524221 t783 t478) (.split 524221 t478 t478)))
def t3841 : Cert := .split 1048447 t471 t3820
def t3843 : Cert := .split 528391 t3822 t3822
def t3848 : Cert := .split 528391 t3826 t3826
def t3856 : Cert := .split 263071 (.split 263167 (.split 524287 (.split 528391 t242 t3841) t3843) (.split 524287 (.split 528391 t3841 t3841) t3843)) (.split 263167 (.split 524287 t3848 t3829) (.split 524287 t3848 (.split 528391 t3828 (.split 1048447 t476 (.split 1048573 t265 (.split 2096893 t558 t558))))))
def t3868 : Cert := .split 263071 (.split 263167 (.split 524221 t489 t489) (.split 524221 (.split 524287 t488 (.split 528391 t472 (.split 1048573 t471 (.split 1052287 t232 t546)))) (.split 524287 t488 (.split 528391 t472 (.split 1048573 t547 t547))))) (.split 263167 (.split 524221 t478 (.split 524287 t465 (.split 528391 t476 t559))) (.split 524221 (.split 524287 t465 (.split 528391 t559 t562)) (.split 524287 (.split 528391 t464 t558) (.split 528391 t562 t562))))
def t3869 : Cert := .split 262111 t3856 t3868
def t3870 : Cert := .split 131071 t3840 t3869
def t3871 : Cert := .split 16447 t758 t3870
def t3873 : Cert := .split 263071 t191 (.split 263167 t466 t783)
def t3875 : Cert := .split 16447 (.split 131071 t3873 (.split 263071 (.split 263167 t474 t489) (.split 263167 t478 t478))) t0
def t3876 : Cert := .split 16381 t3871 t3875
def t3877 : Cert := .split 8221 t3501 t3876
def t3878 : Cert := .split 8191 t3495 t3877
def t3879 : Cert := .split 7927 t3494 t3878
def t3880 : Cert := .split 4111 t757 t3879
def t3919 : Cert := .split 1783 t52 (.split 4111 t36 (.split 8191 t37 (.split 8221 t66 t108)))
def t3923 : Cert := .split 4111 (.split 7927 (.split 8191 (.split 16447 t3474 t0) t0) t0) t0
def t3924 : Cert := .split 7927 t678 t667
def t3925 : Cert := .split 8191 t3488 t674
def t3927 : Cert := .split 4111 t3924 (.split 7927 t681 t3925)
def t3928 : Cert := .split 7927 t39 t39
def t3929 : Cert := .split 4111 t28 t3928
def t3942 : Cert := .split 4111 t667 t3925
def t3983 : Cert := .split 4111 (.split 8191 t2969 (.split 16381 (.split 16447 (.split 131071 (.split 228223 (.split 262111 t250 t236) (.split 262111 t250 (.split 263167 t235 t1508))) (.split 228223 (.split 262111 t255 t1511) (.split 262111 (.split 263167 t249 t279) (.split 263167 t1515 t273)))) t0) t0)) t0
def t3984 : Cert := .split 1783 t3942 t3983
def t3999 : Cert := .split 4111 (.split 7927 t36 (.split 8191 t34 (.split 16381 t106 t107))) (.split 7927 (.split 8191 (.split 8221 t65 t102) (.split 8221 (.split 16381 t80 t131) (.split 16381 t102 t102))) (.split 8191 (.split 8221 t80 t107) (.split 8221 (.split 16381 (.split 16447 t64 t133) (.split 16447 t116 t133)) t108)))
def t4015 : Cert := .split 4111 t757 (.split 7927 t3925 (.split 8191 t669 (.split 8221 (.split 16381 t668 (.split 16447 t113 t3498)) (.split 16381 (.split 16447 t758 (.split 131071 t217 (.split 262111 t176 (.split 263071 t219 t219)))) (.split 16447 t671 (.split 131071 (.split 263071 t191 (.split 263167 t466 t466)) (.split 263071 (.split 263167 t184 t487) (.split 263167 t783 t478))))))))
def t4022 : Cert := .split 228223 (.split 262111 (.split 263167 t249 t294) (.split 263167 (.split 524221 t188 t196) t297)) (.split 262111 (.split 263167 t294 t3193) (.split 263167 t297 t297))
def t4023 : Cert := .split 1048573 t3400 t3400
def t4031 : Cert := .split 262111 t3194 (.split 263167 t297 (.split 524221 (.split 524287 t187 (.split 528391 t194 t4023)) (.split 524287 t187 (.split 528391 (.split 1048573 t186 t3400) t4023))))
def t4032 : Cert := .split 2096893 t546 t546
def t4037 : Cert := .split 2029567 (.split 2096893 t1098 t1098) t4032
def t4042 : Cert := .split 263167 t3181 (.split 524287 t303 (.split 528391 (.split 1048447 t194 (.split 1048573 t186 (.split 2029567 t265 t4032))) (.split 1048447 t4023 (.split 1048573 t4037 t4037))))
def t4045 : Cert := .split 524287 t187 (.split 528391 t194 (.split 1048573 t3399 t3400))
def t4058 : Cert := .split 263167 (.split 524221 t4045 (.split 524287 t187 (.split 528391 (.split 1048573 t186 t3399) t4023))) (.split 524221 (.split 524287 (.split 528391 t186 t3400) (.split 528391 t4023 t4023)) (.split 524287 (.split 528391 t3400 t3400) (.split 528391 t4023 (.split 1048573 t3423 t3430))))
def t4059 : Cert := .split 262111 t4042 t4058
def t4060 : Cert := .split 228223 t4031 t4059
def t4061 : Cert := .split 131071 t4022 t4060
def t4062 : Cert := .split 16447 t226 t4061
def t4068 : Cert := .split 16447 (.split 131071 (.split 228223 (.split 263167 t188 t188) (.split 263167 t188 t205)) (.split 228223 (.split 263167 t196 t205) (.split 263167 t205 t4045))) t0
def t4069 : Cert := .split 16381 t4062 t4068
def t4070 : Cert := .split 8191 t2969 t4069
def t4073 : Cert := .split 528391 t232 t546
def t4075 : Cert := .split 524287 t4073 (.split 528391 t1519 t1519)
def t4080 : Cert := .split 8191 (.split 16447 (.split 131071 t143 (.split 228223 t147 t150)) (.split 131071 (.split 228223 t2982 (.split 263167 t260 t272)) (.split 228223 (.split 263167 t272 t731) (.split 263167 t272 t4075)))) t0
def t4081 : Cert := .split 7927 t4070 t4080
def t4082 : Cert := .split 4111 t4081 t0
def t4083 : Cert := .split 1783 t4015 t4082
def t4094 : Cert := .split 1783 (.split 4111 (.split 7927 t36 t36) (.split 7927 (.split 8191 t37 (.split 8221 t35 t46)) t48)) (.split 4111 t3924 (.split 7927 (.split 8191 t679 (.split 8221 (.split 16381 t3487 t3487) t46)) t681))
def t4097 : Cert := .split 1783 t29 (.split 4111 (.split 7927 t13 t36) t3928)
def t4098 : Cert := .split 1783 t29 t29
def t4103 : Cert := .split 1783 (.split 4111 (.split 7927 (.split 8191 (.split 16447 t395 t3474) t0) t0) t0) t0
def t4104 : Cert := .split 1783 t4 t29
def t4117 : Cert := .split 262111 t250 t256
def t4151 : Cert := .split 131071 t449 t450
def t4171 : Cert := .split 4111 (.split 8191 (.split 16447 (.split 19531 t44 t395) (.split 19531 t395 t4151)) (.split 16381 (.split 16447 (.split 19531 (.split 131071 (.split 262111 t255 (.split 263167 t235 t1515)) (.split 262111 (.split 263167 t269 t796) (.split 263167 t273 (.split 524221 (.split 524287 t233 (.split 528391 t258 (.split 1048573 t232 t3396))) (.split 524287 t233 (.split 528391 t258 (.split 1048573 t3410 t3415))))))) t0) t0) t0)) t0
def t4310 : Cert := .split 536866807 t1041 t1041
def t4347 : Cert := .split 4111 t667 (.split 8191 t3488 (.split 8221 (.split 16381 t668 (.split 16447 t113 (.split 32887 t44 t395))) (.split 16381 t3489 (.split 16447 t671 (.split 131071 (.split 263071 (.split 263167 t149 t184) (.split 263167 t149 t466)) t3873)))))
def t4354 : Cert := .split 155383 t217 t217
def t4379 : Cert := .split 16447 t67 t390
def t4391 : Cert := .split 19423 t44 t44
def t4402 : Cert := .split 16447 (.split 63487 t418 t758) (.split 63487 (.split 131071 (.split 253951 t220 (.split 262111 t426 t426)) (.split 253951 t220 (.split 262111 t426 (.split 263167 t425 (.split 507901 t218 t235))))) (.split 131071 t220 t4117))
def t4403 : Cert := .split 63487 (.split 131071 t427 t427) (.split 131071 t150 t449)
def t4405 : Cert := .low 16249950 2
def t4406 : Cert := .split 4095037 t4405 t797
def t4407 : Cert := .split 2113567 t4406 t4406
def t4408 : Cert := .split 1019713 t4407 t1094
def t4410 : Cert := .split 4095037 t4405 t803
def t4412 : Cert := .split 1048573 (.split 2113567 t4410 t4410) t4407
def t4413 : Cert := .split 1048573 t1105 t1094
def t4415 : Cert := .split 2113567 t797 t1215
def t4419 : Cert := .split 524287 (.split 528391 (.split 1019713 t537 t1094) t4408) (.split 528391 (.split 1019713 t4412 t4413) (.split 1019713 t4412 (.split 1048573 t1105 t4415)))
def t4427 : Cert := .split 16842751 t2103 (.split 33548287 t955 t955)
def t4430 : Cert := .split 528391 t4408 (.split 1019713 (.split 2113567 (.split 4095037 t4405 t1215) (.split 4095037 (.split 16249951 (.split 16315423 (.split 16316353 t1215 t1215) t1215) t1590) t2104)) (.split 2113567 t2104 t4427))
def t4432 : Cert := .low 32505792 3
def t4440 : Cert := .low 260046846 3
def t4443 : Cert := .low 130530822 3
def t4444 : Cert := .split 33548287 t4443 t4443
def t4450 : Cert := .low 1048329222 3
def t4451 : Cert := .split 131041153 t4440 t4450
def t4453 : Cert := .low 261061663 3
def t4457 : Cert := .split 260046847 (.split 261061663 t954 t1066) t954
def t4460 : Cert := .split 134742007 t4450 (.split 269484013 t4450 t4450)
def t4468 : Cert := .low 1044246582 3
def t4469 : Cert := .split 130530823 t982 t4468
def t4472 : Cert := .split 134742007 t4468 (.split 269484013 t4468 t4468)
def t4474 : Cert := .split 1044246583 t982 t982
def t4482 : Cert := .low 2088374142 3
def t4483 : Cert := .split 1082142703 t4482 t4482
def t4492 : Cert := .split 1048573 (.split 2113567 (.split 4095037 t4405 t1237) (.split 4095037 (.split 16249951 (.split 16315423 (.split 16316353 (.split 16777183 (.split 16842751 t4432 t4432) t1215) t1237) t1237) t1618) t2105)) (.split 2113567 (.split 4095037 (.split 16249951 (.split 16315423 (.split 16316353 (.split 16842751 (.split 33548287 t4440 t4440) t2099) (.split 16842751 t4444 t4444)) t2104) t1590) t2104) (.split 4095037 (.split 16249951 (.split 16315423 (.split 16316353 (.split 16842751 (.split 33548287 t4451 t4451) (.split 33548287 (.split 131041153 (.split 134742007 (.split 260046847 (.split 261061663 t926 t4453) t926) t4457) t4460) (.split 131041153 (.split 134742007 (.split 260046847 (.split 261061663 t926 t982) t926) t4457) t4460))) (.split 16842751 (.split 33548287 t4469 t4469) (.split 33548287 (.split 130530823 t1067 t4472) (.split 130530823 t1067 (.split 134742007 t4474 (.split 269484013 t4474 (.split 1044246583 t1069 t1069))))))) (.split 16842751 t2103 (.split 33548287 t955 (.split 134742007 t926 (.split 269484013 t4483 t4483))))) (.split 16842751 t926 t955)) t0))
def t4493 : Cert := .split 269484013 t926 t1329
def t4507 : Cert := .low 32505726 3
def t4508 : Cert := .split 16842751 t4507 t4507
def t4509 : Cert := .low 65011446 3
def t4510 : Cert := .split 33548287 t4509 t4509
def t4511 : Cert := .split 16842751 t1214 t4510
def t4513 : Cert := .split 16842751 (.split 33548287 t1013 t1013) t2099
def t4522 : Cert := .split 32505727 t2099 t2099
def t4531 : Cert := .low 261061626 3
def t4533 : Cert := .split 33548287 t982 t982
def t4536 : Cert := .low 260045790 3
def t4537 : Cert := .low 2080366302 3
def t4538 : Cert := .split 65011447 t4536 t4537
def t4540 : Cert := .split 65011447 t913 t913
def t4560 : Cert := .split 263167 (.split 507901 (.split 524287 (.split 528391 (.split 2113567 t499 t499) (.split 2113567 (.split 8126431 t797 (.split 16252861 t1215 t1215)) (.split 8126431 t4508 (.split 16252861 t4511 t4513)))) (.split 528391 (.split 1048573 (.split 2113567 (.split 8126431 t803 (.split 16252861 t1237 t1237)) (.split 8126431 (.split 16777183 (.split 16842751 t4507 (.split 32505727 t1214 t2099)) (.split 16842751 t4507 t4522)) (.split 16252861 (.split 16777183 t4511 (.split 16842751 t4510 t4510)) (.split 16777183 t4513 t4513)))) (.split 2113567 (.split 8126431 (.split 16842751 (.split 32505727 (.split 33548287 t4531 t4531) t4533) t4522) (.split 16252861 (.split 16842751 (.split 33548287 t4538 t4538) (.split 33548287 t4540 t4540)) (.split 16842751 t4533 t2099))) (.split 8126431 (.split 16842751 (.split 32505727 (.split 33548287 (.split 261061627 t982 t982) (.split 261061627 t982 t1069)) (.split 33548287 t982 t0)) t0) t0))) t0)) (.split 524287 (.split 528391 t4415 t0) t0)) t0
def t4568 : Cert := .split 4095037 t2994 t2994
def t4571 : Cert := .split 4095037 t2992 t2992
def t4576 : Cert := .split 524287 (.split 528391 t537 t537) (.split 528391 (.split 1048573 t537 (.split 2113567 t536 t4568)) (.split 1048573 (.split 2113567 t4571 t4571) (.split 2113567 t4568 t4568)))
def t4577 : Cert := .low 16316352 2
def t4578 : Cert := .split 4226107 t4577 t4577
def t4579 : Cert := .split 4095037 t4578 t2994
def t4584 : Cert := .split 528391 (.split 2113567 t4579 t4579) (.split 2113567 t4579 (.split 4095037 t4578 (.split 4226107 t797 t1590)))
def t4590 : Cert := .split 16904431 t913 t913
def t4591 : Cert := .split 16842751 (.split 16904431 t4440 t4440) t4590
def t4595 : Cert := .split 16842751 t4443 t4443
def t4598 : Cert := .split 16904431 t3011 t926
def t4600 : Cert := .split 4226107 (.split 16842751 t4598 t4590) t1590
def t4602 : Cert := .low 131041152 3
def t4603 : Cert := .split 16904431 t4602 t4602
def t4605 : Cert := .split 16904431 t4443 t4443
def t4606 : Cert := .split 16842751 t4605 t4605
def t4613 : Cert := .split 1048573 (.split 2113567 (.split 4095037 t4578 t2992) (.split 4095037 t4578 (.split 4226107 t803 t1618))) (.split 2113567 (.split 4095037 (.split 4226107 (.split 16316353 t4591 (.low 16316353 2)) (.split 16316353 (.split 16842751 t4440 t913) t4595)) t4600) (.split 4095037 (.split 4226107 (.split 16316353 (.split 16842751 t4603 t4603) t4606) (.split 16316353 (.split 16842751 t4602 t4602) t4595)) t4600))
def t4615 : Cert := .split 32505793 t4440 t926
def t4617 : Cert := .split 32505793 t913 t913
def t4639 : Cert := .split 130530823 t1013 t4468
def t4656 : Cert := .split 2096893 t1094 t1094
def t4659 : Cert := .split 2096893 t1105 t1105
def t4672 : Cert := .split 528391 t4413 t4413
def t4674 : Cert := .split 528391 t1094 t1094
def t4675 : Cert := .split 524287 t4674 t4672
def t4680 : Cert := .split 1048573 t4032 t4032
def t4721 : Cert := .split 1048573 t3422 t3429
def t4722 : Cert := .split 2113567 t860 t860
def t4733 : Cert := .split 1048573 t4722 t3429
def t4758 : Cert := .split 528391 t546 t3429
def t4798 : Cert := .low 9943872 2
def t4799 : Cert := .split 2113567 t4798 t4798
def t4800 : Cert := .split 1048573 t4799 t4799
def t4805 : Cert := .split 1048447 t4799 t4656
def t4829 : Cert := .split 9943873 t797 t797
def t4877 : Cert := .low 638971902 3
def t4889 : Cert := .split 134742007 t4877 t950
def t4981 : Cert := .low 1272971262 3
def t5004 : Cert := .low 137950556142 4
def t5006 : Cert := .split 4328587261 t5004 t5004
def t5008 : Cert := .split 2164293631 (.split 4311744511 t5004 t5004) (.split 4311744511 t5006 t5006)
def t5009 : Cert := .split 2147483647 t5008 t5008
def t5016 : Cert := .split 1048573 (.split 2113567 t2105 (.split 16777183 t4427 (.split 16842751 t2103 (.split 33548287 (.split 134742007 t926 t4493) (.split 134742007 (.split 1082142703 t5009 t5009) t0))))) t0
def t5017 : Cert := .split 1019713 t4492 t5016
def t5018 : Cert := .split 528391 t5017 t0
def t5019 : Cert := .split 524287 t4430 t5018
def t5020 : Cert := .split 263167 t4419 t5019
def t5021 : Cert := .split 253951 t5020 t4560
def t5022 : Cert := .split 131071 t5021 t0
def t5023 : Cert := .split 63487 t5022 t0
def t5024 : Cert := .split 16447 t4403 t5023
def t5025 : Cert := .split 16381 t4402 t5024
def t5026 : Cert := .split 8191 t4379 t5025
def t5027 : Cert := .low 268371374142 4
def t5028 : Cert := .split 17314316287 t5027 t5027
def t5029 : Cert := .split 4311744511 t5028 t2144
def t5030 : Cert := .split 4328587261 t5028 t5028
def t5035 : Cert := .low 551903264766 4
def t5037 : Cert := .split 275951648701 t5035 t5035
def t5061 : Cert := .split 1048573 (.split 2113567 (.split 4095037 (.split 4226107 (.split 16316353 (.split 16777183 (.split 16842751 (.split 16904431 (.split 32505793 t4440 t3011) t4615) (.split 16904431 t4617 t4617)) t4591) (.split 16777183 t4606 (.split 16842751 t4605 (.split 16904431 t4443 (.split 130530823 t1025 (.split 134742007 t4468 t950)))))) (.split 16316353 (.split 16777183 (.split 16842751 t4615 (.split 32505793 (.split 134742007 t4440 (.split 260046847 (.split 261061663 t954 t4453) t954)) t955)) (.split 16842751 t4440 (.split 134742007 (.split 260046847 (.split 261061663 t926 t1013) t926) (.split 260046847 (.split 261061663 t954 t1035) t954)))) (.split 16777183 (.split 16842751 t4639 (.split 130530823 t1036 t4472)) (.split 16842751 t4639 (.split 130530823 (.split 134742007 (.split 2147483647 (.split 2164293631 t5029 (.split 4311744511 t5030 (.split 4328587261 t2144 t2144))) (.split 2164293631 t5029 (.split 4311744511 t5030 (.split 4328587261 t2144 (.split 17314316287 (.split 137975824351 t5027 t5027) (.split 137975824351 (.split 268371374143 t5035 t5035) (.split 268371374143 t5037 t5037))))))) t0) t0))))) (.split 4226107 (.split 16777183 (.split 16842751 t4598 (.split 16904431 t3146 t955)) (.split 16842751 t4598 (.split 16904431 (.split 134742007 t3147 (.split 269484013 t3147 t3147)) t0))) t0)) t0) t0
def t5062 : Cert := .split 528391 t4613 t5061
def t5063 : Cert := .split 524287 t4584 t5062
def t5064 : Cert := .split 263167 t4576 t5063
def t5065 : Cert := .split 4226107 t499 t499
def t5067 : Cert := .low 16252860 2
def t5068 : Cert := .split 8126431 t797 t5067
def t5070 : Cert := .split 16842751 t4509 t4509
def t5075 : Cert := .split 528391 (.split 2113567 t5065 t5065) (.split 2113567 (.split 4226107 t5068 t5068) (.split 4226107 t5068 (.split 8126431 t797 (.split 16252861 t5070 t1724))))
def t5076 : Cert := .split 8126431 t803 t5067
def t5083 : Cert := .split 16904431 t4507 t4507
def t5085 : Cert := .split 16904431 t4509 t4509
def t5089 : Cert := .split 16252861 (.split 16842751 t5085 t5085) (.split 16842751 (.split 16904431 t3011 t982) t4590)
def t5094 : Cert := .split 32505727 t4531 t3011
def t5095 : Cert := .split 32505727 t4531 t982
def t5097 : Cert := .split 32505727 t913 t913
def t5107 : Cert := .split 1048573 (.split 2113567 (.split 4226107 t5076 t5076) (.split 4226107 t5076 (.split 8126431 t803 (.split 16252861 (.split 16777183 t5070 t5070) (.split 16777183 t1724 t1724))))) (.split 2113567 (.split 4226107 (.split 8126431 (.split 16842751 t5083 t5083) t5089) (.split 8126431 t4508 (.split 16252861 t5070 t1719))) (.split 4226107 (.split 8126431 (.split 16842751 (.split 16904431 t5094 t5095) (.split 16904431 t5097 t5097)) t5089) (.split 8126431 (.split 16842751 t5095 t5097) (.split 16252861 (.split 16842751 t4538 t4540) t1719))))
def t5109 : Cert := .split 16904431 t5094 (.split 32505727 t4531 t1013)
def t5110 : Cert := .split 32505727 t913 t3103
def t5111 : Cert := .split 134742007 t4531 t4531
def t5116 : Cert := .split 261061627 t1013 t1013
def t5123 : Cert := .split 65011447 t4536 t3011
def t5124 : Cert := .split 260045791 t1013 t1013
def t5125 : Cert := .split 65011447 t5124 t4537
def t5127 : Cert := .split 260045791 t3011 t3011
def t5130 : Cert := .split 65011447 (.split 134742007 t5127 (.split 260045791 t3139 t3139)) t3146
def t5133 : Cert := .split 2080366303 t1041 t1041
def t5141 : Cert := .split 543054877 t1013 t1013
def t5143 : Cert := .split 269484013 t5141 t5141
def t5156 : Cert := .split 16904431 t3011 t1013
def t5171 : Cert := .split 1048573 (.split 2113567 (.split 4226107 (.split 8126431 (.split 16777183 (.split 16842751 t5109 (.split 16904431 t5110 (.split 32505727 t5111 t1025))) (.split 16842751 t5109 (.split 16904431 (.split 32505727 t5111 t3103) (.split 32505727 (.split 134742007 t5116 (.split 261061627 t1035 t1035)) t1036)))) (.split 16252861 (.split 16777183 (.split 16842751 (.split 16904431 t5123 t5125) (.split 16904431 t5130 (.split 65011447 (.split 134742007 t5124 (.split 260045791 t1035 t1035)) (.split 134742007 t4537 (.split 269484013 t4537 t5133))))) (.split 16842751 (.split 16904431 (.split 65011447 t5127 t3011) t5125) (.split 16904431 (.split 65011447 (.split 134742007 (.split 260045791 t5141 t5141) (.split 260045791 t5143 t5143)) (.split 134742007 (.split 543054877 t4537 t4537) (.split 269484013 (.split 543054877 t4537 (.split 2080366303 t1013 t1041)) (.split 543054877 t5133 t5133)))) t0))) (.split 16777183 (.split 16842751 t5156 (.split 16904431 (.split 134742007 t5141 t5143) t0)) (.split 16842751 (.split 16904431 t5141 t0) t0)))) (.split 8126431 (.split 16777183 (.split 16842751 (.split 32505727 t5116 t1013) t0) t0) t0)) t0) t0
def t5172 : Cert := .split 528391 t5107 t5171
def t5173 : Cert := .split 524287 t5075 t5172
def t5175 : Cert := .split 16842751 t5156 (.split 16904431 t3103 t1036)
def t5186 : Cert := .split 524287 (.split 528391 (.split 2113567 t2994 t2994) (.split 2113567 (.split 4226107 t5175 t0) t0)) (.split 528391 (.split 1048573 (.split 2113567 (.split 4226107 (.split 16777183 t5175 (.split 16842751 t5156 (.split 16904431 t3146 t1036))) t0) t0) t0) t0)
def t5187 : Cert := .split 507901 t5173 t5186
def t5198 : Cert := .split 1082142703 t4537 t4537
def t5223 : Cert := .split 507901 (.split 524287 (.split 528391 (.split 2113567 (.split 4226107 (.split 8126431 (.split 16842751 (.split 16904431 t5094 (.split 32505727 t4531 t926)) (.split 16904431 t5110 (.split 32505727 t5111 (.split 134742007 t926 t950)))) (.split 16252861 (.split 16842751 (.split 16904431 t5123 (.split 65011447 t4536 t926)) (.split 16904431 t5130 (.split 65011447 (.split 134742007 (.split 260045791 t926 t926) (.split 260045791 t954 t4493)) (.split 134742007 t5198 (.split 269484013 t5198 (.split 1082142703 (.split 2080366303 (.split 2147483647 (.low 2164293630 3) t1040) t1041) t5133)))))) (.split 16842751 t4598 (.split 16904431 (.split 134742007 t3147 (.split 269484013 t3147 (.split 543054877 t926 t1329))) t0)))) (.split 8126431 (.split 16842751 (.split 32505727 (.split 261061627 t926 t926) t1329) t0) t0)) t0) t0) t0) t0
def t5224 : Cert := .split 263167 t5187 t5223
def t5225 : Cert := .split 253951 t5064 t5224
def t5226 : Cert := .split 67108351 t4440 t4440
def t5234 : Cert := .split 260046847 t1013 t1013
def t5236 : Cert := .split 134742007 t5234 (.split 260046847 t1035 t1035)
def t5245 : Cert := .split 4226107 (.split 8126401 (.split 16842751 (.split 16904431 t895 t5226) (.split 16904431 t944 t944)) (.split 16252801 (.split 16842751 t5156 (.split 16904431 t913 t1025)) t5175)) (.split 8126401 (.split 16842751 t5226 (.split 67108351 t5236 (.split 134742007 (.split 260046847 t946 t946) (.split 260046847 t3142 t3142)))) (.split 16252801 (.split 16842751 t1013 t0) t0))
def t5249 : Cert := .split 16904431 (.split 33554167 t4440 t4440) (.split 33554167 t5234 (.split 260046847 t927 t927))
def t5250 : Cert := .split 260046847 t3011 t3011
def t5257 : Cert := .split 33554167 (.split 134742007 t5250 (.split 260046847 t3139 t3139)) (.split 134742007 t5250 (.split 260046847 t3139 (.split 269484013 t3011 (.split 543054877 t927 t927))))
def t5258 : Cert := .low 17377755066 4
def t5259 : Cert := .low 266287972350 4
def t5261 : Cert := .low 34620274686 4
def t5263 : Cert := .split 8655068671 (.split 17377755067 t5261 t1901) t1901
def t5266 : Cert := .split 8655068671 (.split 17377755067 t5261 t5259) t5259
def t5272 : Cert := .split 34620274687 t5259 t5259
def t5274 : Cert := .split 8655068671 (.split 17377755067 t5272 t5259) t5259
def t5278 : Cert := .split 8655068671 (.split 17377755067 (.split 34620274687 t1901 t1901) t1901) t1901
def t5279 : Cert := .split 4328587261 t5278 t5278
def t5282 : Cert := .split 2147483647 (.split 2164293631 (.split 4311744511 (.split 8655068671 t5258 t5259) t5263) (.split 4311744511 (.split 4328587261 t5266 t5266) (.split 4328587261 t5263 t5263))) (.split 2164293631 (.split 4311744511 t5266 t5263) (.split 4311744511 (.split 4328587261 t5266 t5274) t5279))
def t5285 : Cert := .split 137975824351 t5259 t5259
def t5287 : Cert := .split 266287972351 t5035 t5035
def t5291 : Cert := .low 1065151889406 4
def t5292 : Cert := .split 558396211327 t5291 t5291
def t5293 : Cert := .split 554059169407 t5292 t5292
def t5294 : Cert := .split 551903264767 t5293 t5293
def t5295 : Cert := .low 1108118273790 4
def t5296 : Cert := .split 558396211327 t5295 t5295
def t5297 : Cert := .split 554059169407 t5296 t5296
def t5298 : Cert := .split 558396211327 t1978 t1978
def t5303 : Cert := .split 558396211327 t1956 t1956
def t5305 : Cert := .split 551903264767 t5297 (.split 554059169407 t5303 t5303)
def t5322 : Cert := .split 2147483647 (.split 2164293631 (.split 4311744511 t5266 t5278) (.split 4311744511 (.split 4328587261 t5274 t5274) (.split 4328587261 t5278 (.split 8655068671 (.split 17377755067 (.split 34620274687 t5285 t5285) (.split 137975824351 t5287 (.split 266287972351 t5037 t5037))) (.split 137975824351 (.split 266287972351 t5294 (.split 551903264767 t5297 (.split 554059169407 t5298 t5298))) (.split 266287972351 (.split 275951648701 t5294 t5294) (.split 275951648701 t5305 t5305))))))) (.split 2164293631 (.split 4311744511 t5274 t5278) (.split 4311744511 (.split 4328587261 (.split 8655068671 (.split 17377755067 t5272 t5287) (.split 266287972351 (.split 551903264767 t5292 t5292) (.split 551903264767 t5296 (.split 558396211327 t2231 t2231)))) t0) t0))
def t5323 : Cert := .split 1073733343 t5282 t5322
def t5324 : Cert := .split 260046847 t5323 t0
def t5325 : Cert := .split 134742007 t5324 t0
def t5326 : Cert := .split 33554167 t5236 t5325
def t5327 : Cert := .split 16904431 t5257 t5326
def t5328 : Cert := .split 16842751 t5249 t5327
def t5329 : Cert := .split 4226107 t5328 t0
def t5330 : Cert := .split 4194271 t5245 t5329
def t5331 : Cert := .split 16904431 (.split 67108351 t3011 t946) (.split 67108351 t1013 t946)
def t5332 : Cert := .split 67108351 t3146 (.split 134742007 t946 t3142)
def t5333 : Cert := .split 8655068671 t5258 t1901
def t5335 : Cert := .split 8655068671 t5258 t1899
def t5339 : Cert := .split 4311744511 (.split 4328587261 t5335 (.split 8655068671 t5258 t1908)) (.split 4328587261 t5333 t5333)
def t5346 : Cert := .split 8655068671 (.split 17377755067 t5261 t1899) t1899
def t5354 : Cert := .low 278044081086 4
def t5365 : Cert := .split 536866807 (.split 2147483647 (.split 2164293631 (.split 4311744511 (.low 8655068670 4) t5333) t5339) (.split 2164293631 (.split 4311744511 t5335 t5333) t5339)) (.split 2147483647 (.split 2164293631 (.split 4311744511 t5335 t5263) (.split 4311744511 (.split 4328587261 t5346 (.split 8655068671 (.split 17377755067 t5261 t1908) t1908)) (.split 4328587261 t5263 t5278))) (.split 2164293631 (.split 4311744511 t5346 t5263) (.split 4311744511 (.split 4328587261 (.split 8655068671 (.split 17377755067 (.split 34620274687 t5354 t1899) t1899) t1899) (.split 8655068671 (.split 17377755067 (.split 34620274687 t5354 t1908) t1908) t1908)) t5279)))
def t5367 : Cert := .split 2199006445567 t1956 t1956
def t5369 : Cert := .split 2233041526237 t1956 t1956
def t5371 : Cert := .split 2207596314493 t1956 t1956
def t5372 : Cert := .split 1112176324351 (.split 2207596314493 t5369 t5369) t5371
def t5376 : Cert := .split 1103798157247 (.split 1112176324351 (.split 2199006445567 t5369 t5369) t5367) t5372
def t5378 : Cert := .split 1103798157247 t5367 t5371
def t5379 : Cert := .split 558396211327 t5378 t5378
def t5390 : Cert := .split 536866807 (.split 2147483647 (.split 2164293631 (.split 4311744511 (.split 8655068671 (.split 17377755067 (.split 34620274687 (.split 277029565363 (.split 278044081087 (.split 558396211327 (.split 1103798157247 (.split 1112176324351 (.low 2199006445566 5) t5367) t5372) t5376) t5379) (.split 278044081087 (.split 558396211327 t5376 t5376) t5379)) t0) t0) t0) t0) t0) t0) t0
def t5391 : Cert := .split 269484013 t5365 t5390
def t5392 : Cert := .split 134742007 t4310 t5391
def t5393 : Cert := .split 67108351 t1036 t5392
def t5394 : Cert := .split 16904431 t5332 t5393
def t5395 : Cert := .split 16842751 t5331 t5394
def t5396 : Cert := .split 4226107 t5395 t0
def t5397 : Cert := .split 4194271 t5396 t0
def t5398 : Cert := .split 4095037 t5330 t5397
def t5399 : Cert := .split 2113567 t5398 t0
def t5400 : Cert := .split 528391 t5399 t0
def t5401 : Cert := .split 524287 t5400 t0
def t5402 : Cert := .split 263167 t5401 t0
def t5403 : Cert := .split 253951 t5402 t0
def t5404 : Cert := .split 131071 t5225 t5403
def t5405 : Cert := .split 63487 t5404 t0
def t5406 : Cert := .split 32887 t5405 t0
def t5407 : Cert := .split 16447 t5406 t0
def t5408 : Cert := .split 8221 t5407 t0
def t5409 : Cert := .split 8191 t5408 t0
def t5410 : Cert := .split 4111 t5026 t5409
def t5411 : Cert := .split 3967 t5410 t0
def t5412 : Cert := .split 16447 t67 t67
def t5413 : Cert := .split 8221 t42 t5412
def t5417 : Cert := .split 16381 t5412 t5412
def t5421 : Cert := .split 16447 t76 t76
def t5422 : Cert := .split 16381 t5421 t5421
def t5423 : Cert := .split 8191 t34 t5422
def t5424 : Cert := .split 16447 t55 t55
def t5425 : Cert := .split 16381 t5424 t5424
def t5427 : Cert := .split 7933 t5423 (.split 8191 t5424 t5425)
def t5428 : Cert := .split 32887 t76 t76
def t5429 : Cert := .split 16447 t41 t5428
def t5431 : Cert := .split 16447 t5428 t5428
def t5435 : Cert := .split 16447 t87 t87
def t5436 : Cert := .split 63463 t44 t44
def t5437 : Cert := .split 16447 t55 t5436
def t5439 : Cert := .split 32887 t5436 t5436
def t5456 : Cert := .split 3967 (.split 4111 t36 (.split 8191 t5413 (.split 8221 (.split 16381 t42 (.split 16447 t41 (.split 32887 t67 t67))) t5417))) (.split 4111 t5427 (.split 7933 (.split 8191 (.split 8221 t5429 t5421) (.split 8221 (.split 16381 t5431 t5431) t5422)) (.split 8191 (.split 8221 t5435 t5437) (.split 8221 (.split 16381 (.split 16447 t87 t5439) (.split 16447 t5439 (.split 32887 t5436 (.split 63463 t395 t395)))) (.split 16381 (.split 16447 t5436 (.split 63463 t758 t758)) (.split 16447 (.split 63463 t671 t671) (.split 63463 (.split 131071 t176 t176) (.split 131071 t176 (.split 263071 t687 t687)))))))))
def t5460 : Cert := .split 7933 t39 (.split 8191 t37 (.split 8221 t35 t5425))
def t5462 : Cert := .split 3967 t52 (.split 4111 (.split 7933 t13 t36) t5460)
def t5492 : Cert := .split 1783 (.split 4111 (.split 8191 (.split 16447 t421 (.split 131071 (.split 263167 t4675 (.split 524287 (.split 528391 t1094 (.split 2113567 t797 t3578)) (.split 528391 (.split 1048573 (.split 2113567 t803 (.split 16777183 t3578 t3578)) (.split 2113567 t3578 t3578)) t0))) t0)) t0) t0) t0
def t5500 : Cert := .split 8221 t43 t5417
def t5503 : Cert := .split 8221 t42 t5421
def t5507 : Cert := .split 16447 t41 t87
def t5519 : Cert := .split 1783 (.split 3967 t40 (.split 4111 t53 (.split 7933 (.split 8191 t37 (.split 8221 t35 t5422)) (.split 8191 t37 (.split 8221 t43 t5425))))) (.split 3967 (.split 4111 t36 (.split 8191 t5413 t5500)) (.split 4111 t5427 (.split 7933 (.split 8191 t5503 (.split 8221 (.split 16381 t5429 t5431) t5422)) (.split 8191 (.split 8221 t5507 t5424) (.split 8221 (.split 16381 t5435 (.split 16447 t87 (.split 32887 t55 t5436))) (.split 16381 t5437 (.split 16447 t5436 t5436)))))))
def t5520 : Cert := .split 1783 t20 t20
def t5524 : Cert := .split 7933 t39 t39
def t5527 : Cert := .split 1783 (.split 3967 t14 (.split 4111 t23 (.split 7933 t13 t39))) (.split 3967 t52 (.split 4111 t53 t5524))
def t5528 : Cert := .split 1783 t25 t25
def t5535 : Cert := .split 19423 t44 (.split 131071 t401 t430)
def t5925 : Cert := .split 263167 t272 (.split 524287 t233 (.split 528391 t258 t4413))
def t5927 : Cert := .split 155383 t5925 (.split 263167 (.split 524287 (.split 528391 t232 t1094) t4672) t4675)
def t5928 : Cert := .split 528391 t1519 t4721
def t5939 : Cert := .split 33554167 t982 t927
def t5963 : Cert := .split 155383 (.split 263167 (.split 524287 t4073 t5928) (.split 524287 t4758 (.split 528391 t4733 (.split 1048573 t4722 (.split 2113567 t894 (.split 4194271 t896 (.split 16842751 t885 t914))))))) (.split 263167 (.split 524287 (.split 528391 t3429 (.split 2113567 t854 (.split 4194271 t896 t886))) (.split 528391 (.split 1048573 (.split 2113567 t860 (.split 4194271 (.split 16777183 t896 t896) (.split 16777183 t886 t886))) (.split 2113567 (.split 4194271 t896 (.split 16842751 t5939 t914)) (.split 4194271 t945 (.split 16842751 t5939 (.split 33554167 (.split 134742007 t982 t950) (.split 134742007 t927 t950)))))) (.split 1048573 (.split 2113567 (.split 4194271 (.split 16777183 (.split 16842751 (.split 67108351 t1013 (.split 536866807 t1013 t1013)) t0) t0) t0) t0) t0))) (.split 524287 (.split 528391 (.split 2113567 (.split 4194271 (.split 16842751 (.split 67108351 t926 (.split 536866807 t1329 t1329)) t0) t0) t0) t0) t0))
def t5964 : Cert := .split 131071 t5927 t5963
def t5965 : Cert := .split 19423 t3474 t5964
def t5966 : Cert := .split 16447 t5535 t5965
def t5968 : Cert := .split 16842751 t4877 t913
def t5969 : Cert := .split 2113567 t797 t5968
def t5985 : Cert := .split 16777183 (.split 16842751 (.low 636484416 3) t913) t5968
def t5992 : Cert := .split 1272971263 t982 t982
def t6007 : Cert := .split 641466673 t926 t926
def t6021 : Cert := .split 263167 (.split 524287 (.split 528391 t4805 t4805) (.split 528391 (.split 1048447 t4800 (.split 1048573 t4659 t4656)) (.split 1048447 t4800 (.split 1048573 t4659 (.split 2096893 t1094 t5969))))) (.split 524287 (.split 528391 t4805 (.split 1048447 (.split 2113567 t4798 t4829) (.split 2096893 t5969 (.split 2113567 t5968 t5968)))) (.split 528391 (.split 1048447 (.split 1048573 (.split 2113567 t4798 (.split 9943873 t803 t803)) (.split 2113567 t4829 (.split 9943873 t1611 t1590))) (.split 1048573 (.split 2096893 (.split 2113567 t803 t5985) (.split 2113567 t5985 t5985)) (.split 2096893 (.split 2113567 t5968 (.split 16842751 (.split 638971903 (.split 1082142703 (.split 1272971263 (.split 1277938951 t982 (.low 1277938951 3)) t982) t5992) t983) t0)) (.split 2113567 (.split 16842751 (.split 638971903 (.split 1082142703 (.split 1272971263 (.split 1277938951 t982 t982) t982) t5992) t983) t0) t0)))) (.split 1048447 (.split 1048573 (.split 2113567 (.split 9943873 (.split 16777183 t1611 t1611) t1618) (.split 9943873 (.split 16777183 (.split 16842751 (.split 134725567 (.split 636484417 (.split 638971903 t6007 t926) t926) (.split 636484417 (.split 638971903 t6007 t1329) t926)) t0) t0) t0)) t0) t0)))
def t6023 : Cert := .split 1272971263 t1013 t1013
def t6074 : Cert := .split 134725567 t4889 t4889
def t6077 : Cert := .low 1272815742 3
def t6084 : Cert := .split 4194271 (.split 9943873 t896 t945) (.split 9943873 (.split 16842751 (.split 33554167 t898 t898) (.split 33554167 t6074 t6074)) (.split 16842751 (.split 33554167 t6077 t927) (.split 33554167 (.split 134742007 t6077 (.split 269484013 t6077 t6077)) (.split 134742007 t927 (.split 269484013 t927 t927)))))
def t6085 : Cert := .split 2545923103 t1039 t1039
def t6103 : Cert := .low 139055800062 4
def t6104 : Cert := .split 4311744511 t6103 t1901
def t6107 : Cert := .split 4311744511 (.split 4328587261 t6103 t6103) (.split 4328587261 t1901 t1901)
def t6108 : Cert := .split 2164293631 t6104 t6107
def t6109 : Cert := .split 2147483647 t6108 t6108
def t6289 : Cert := .low 277027471326 4
def t6623 : Cert := .low 20367540222 4
def t6624 : Cert := .split 5131743103 t6623 t6103
def t6626 : Cert := .split 5131743103 t6623 t1901
def t6628 : Cert := .split 4311744511 (.split 4328587261 t6624 t6624) (.split 4328587261 t6626 t6626)
def t6629 : Cert := .split 2545937671 t6628 t6107
def t6636 : Cert := .split 5111775223 t6103 t6103
def t6637 : Cert := .split 5111775223 t1901 t1901
def t6642 : Cert := .split 2164293631 (.split 4311744511 t6636 t6637) (.split 4311744511 (.split 4328587261 t6636 t6636) (.split 4328587261 t6637 t6637))
def t6643 : Cert := .split 2147483647 t6642 t6642
def t6653 : Cert := .split 263167 (.split 524221 (.split 524287 t4674 (.split 528391 (.split 1048573 t1105 t5969) (.split 1048573 (.split 2113567 t5985 (.split 16777183 (.split 16842751 (.split 636484417 (.split 638971903 (.split 641466673 t6023 t1013) t1013) t1013) t0) t0)) t0))) (.split 524287 (.split 528391 t1094 (.split 2113567 t5968 (.split 16842751 (.split 638971903 (.split 641466673 t4981 t1013) t1013) t0))) (.split 528391 (.split 1048573 (.split 2113567 t5985 (.split 16777183 (.split 16842751 (.split 636484417 (.split 638971903 (.split 1272971263 (.split 2147483647 (.split 2164293631 (.split 2545937671 t1039 t1039) t6629) (.split 2164293631 (.split 2545937671 (.split 4311744511 t6624 t6626) t6104) t6629)) t6109) t6643) t6109) t0) t0)) t0) t0))) (.split 524221 (.split 524287 (.split 528391 (.split 2113567 t5968 (.split 16842751 (.split 638971903 (.split 1082142703 t4981 t6023) t1329) t0)) t0) t0) t0)
def t6654 : Cert := .split 262111 t6021 t6653
def t6655 : Cert := .split 5131743103 t1470 t1470
def t6656 : Cert := .split 4328587261 t6655 t6655
def t6668 : Cert := .split 5111775223 t1470 t1470
def t6670 : Cert := .split 4328587261 t6668 t6668
def t6672 : Cert := .split 2164293631 (.split 4311744511 t6668 t6668) (.split 4311744511 t6670 t6670)
def t6675 : Cert := .split 638971903 (.split 1272971263 (.split 2147205121 (.split 2147483647 (.split 2164293631 t6085 t6085) (.split 2164293631 t6085 (.split 2545923103 (.split 4311744511 t6656 t6656) t6107))) (.split 2147483647 t1040 (.split 2164293631 t1039 t6628))) (.split 2147205121 (.split 2147483647 (.split 2164293631 t1039 t1472) (.split 2164293631 (.split 4311744511 t1470 t1470) t1472)) (.split 2147483647 (.split 2164293631 t1039 t6107) t6108))) (.split 2147205121 (.split 2147483647 t6672 t6672) t6643)
def t6678 : Cert := .split 277027471327 t1899 (.low 554054942652 4)
def t6681 : Cert := .split 163576807423 t6678 t6678
def t6684 : Cert := .split 163576807423 t1899 t1899
def t6685 : Cert := .split 139055800063 t6684 t6684
def t6689 : Cert := .low 8829374758782 5
def t6690 : Cert := .split 558396211327 t6689 t6689
def t6691 : Cert := .split 554054942653 t6690 t6690
def t6693 : Cert := .low 1099503239166 4
def t6705 : Cert := .low 1318857353730 5
def t6712 : Cert := .split 35737357524991 t2592 t2592
def t7513 : Cert := .split 70919540178943 t2658 t2658
def t7514 : Cert := .split 35737357524991 t2592 t7513
def t7516 : Cert := .low 1139136962034942 6
def t7517 : Cert := .split 70919540178943 t7516 t7516
def t7518 : Cert := .split 35737357524991 t7517 t7517
def t7519 : Cert := .split 20937831349243 t7518 t7518
def t7524 : Cert := .split 35737357524991 t7513 t7513
def t7540 : Cert := .split 638971903 (.split 1272971263 (.split 2147483647 (.split 2164293631 (.split 2545923103 (.split 4311744511 (.split 5131743103 (.split 17314216957 (.split 20367540223 (.split 68718952447 (.split 68979490303 (.split 139055800063 (.split 163576807423 t6289 t6289) (.split 163576807423 t6289 t6678)) (.split 139055800063 t6681 t6681)) (.split 68979490303 t6685 t6685)) (.split 68718952447 (.split 68979490303 (.split 139055800063 t6678 t6678) (.split 139055800063 (.split 277027471327 t1899 t6691) (.split 277027471327 (.split 558396211327 t6693 t6693) t6691))) (.split 68979490303 (.split 139055800063 t1899 t5303) (.split 139055800063 t6690 t6690)))) (.split 20367540223 (.split 68979490303 (.split 139055800063 t6684 (.split 163576807423 t1899 t5303)) (.split 139055800063 (.split 163576807423 (.split 558396211327 t6705 t6705) t6690) (.split 163576807423 t6690 t6690))) (.split 68979490303 (.split 139055800063 t5303 t5303) (.split 139055800063 (.split 558396211327 (.split 8829374758783 (.split 8864946716671 (.split 20937831349243 t6712 t6712) (.split 17729893433341 (.split 20937831349243 t7514 t7514) t7519)) (.split 8864946716671 (.split 20937831349243 t6712 (.split 35737357524991 t2592 t7517)) (.split 17729893433341 (.split 20937831349243 t7524 t7524) t7519))) t0) t0)))) t0) t0) t0) t0) t0) t0) t0
def t7541 : Cert := .split 134725567 t6675 t7540
def t7542 : Cert := .split 67108351 t7541 t0
def t7543 : Cert := .split 16842751 t7542 t0
def t7544 : Cert := .split 9943873 t7543 t0
def t7545 : Cert := .split 4194271 t7544 t0
def t7546 : Cert := .split 2113567 t6084 t7545
def t7547 : Cert := .split 1048447 t7546 t0
def t7548 : Cert := .split 528391 t7547 t0
def t7549 : Cert := .split 524287 t7548 t0
def t7550 : Cert := .split 263167 t7549 t0
def t7551 : Cert := .split 262111 t7550 t0
def t7552 : Cert := .split 131071 t6654 t7551
def t7553 : Cert := .split 19423 t7552 t0
def t7554 : Cert := .split 16447 t7553 t0
def t7555 : Cert := .split 16381 t7554 t0
def t7556 : Cert := .split 8191 t5966 t7555
def t7557 : Cert := .split 4111 t7556 t0
def t7558 : Cert := .split 1213 t7557 t0
def t7560 : Cert := .split 1783 t20 (.split 3967 t4 t24)
def t7600 : Cert := .split 3967 t52 (.split 4111 t53 t5460)
def t7603 : Cert := .split 4111 t36 (.split 8191 (.split 8221 t34 t5412) t5500)
def t7605 : Cert := .split 7933 t5423 (.split 8191 t34 t5425)
def t7611 : Cert := .split 8191 (.split 8221 t42 t5424) (.split 8221 (.split 16381 t5507 t5435) t5425)
def t7615 : Cert := .split 1783 t7600 (.split 3967 t7603 (.split 4111 t7605 (.split 7933 (.split 8191 t5503 (.split 8221 t43 t5422)) t7611)))
def t7616 : Cert := .split 1213 t4 t14
def t7617 : Cert := .split 1213 t4 t4
def t7618 : Cert := .low 1212 1
def t7625 : Cert := .split 16447 t390 (.split 63487 t418 t421)
def t7706 : Cert := .split 507901 t249 t249
def t7712 : Cert := .split 253951 t4117 (.split 262111 (.split 263167 t7706 t7706) (.split 263167 (.split 507901 t235 t235) (.split 507901 t1508 t261)))
def t7720 : Cert := .split 253951 (.split 262111 (.split 263167 t249 t269) t1511) (.split 262111 (.split 263167 (.split 507901 t249 t269) (.split 507901 t279 t279)) (.split 263167 (.split 507901 t1515 t273) (.split 507901 t273 t273)))
def t7721 : Cert := .split 131071 t7712 t7720
def t7726 : Cert := .split 262111 t280 (.split 263167 t273 (.split 524221 t272 (.split 524287 t233 (.split 528391 t258 (.split 1048573 t232 t1094)))))
def t7732 : Cert := .split 524287 (.split 528391 t546 t546) t5928
def t7738 : Cert := .split 262111 (.split 263167 t796 (.split 524287 (.split 528391 t276 (.split 1048447 t232 t4032)) (.split 528391 (.split 1048447 t729 t4680) (.split 1048447 t1519 t4680)))) (.split 263167 (.split 524221 t1521 t4075) (.split 524221 t7732 (.split 524287 (.split 528391 t546 t3426) (.split 528391 t4721 t4733))))
def t7739 : Cert := .split 131071 t7726 t7738
def t7740 : Cert := .split 63487 t7721 t7739
def t7741 : Cert := .split 16447 t7740 t0
def t7742 : Cert := .split 16381 t7741 t0
def t7743 : Cert := .split 8191 t7625 t7742
def t7744 : Cert := .split 4111 t7743 t0
def t7745 : Cert := .split 3967 t7744 t0
def t7746 : Cert := .split 1783 t7745 t0
def t7760 : Cert := .split 1213 t52 t3469
def t7761 : Cert := .split 1213 t14 t52
def t7762 : Cert := .split 1213 t25 t7600
def t7763 : Cert := .split 1213 t20 t20
def t7764 : Cert := .split 1213 t25 t25
def t7795 : Cert := .split 1213 t20 t25
def t7881 : Cert := .split 1213 (.split 3967 t52 (.split 4111 t23 t5524)) (.split 3967 t7603 (.split 4111 t7605 (.split 7933 (.split 8191 t5503 (.split 8221 (.split 16381 t42 t5429) t5422)) t7611)))
def t7896 : Cert := .split 1213 t9 t9
def t7897 : Cert := .split 1213 t2 t2
def t7899 : Cert := .split 1213 t2959 (.split 1783 t40 t3469)
def t7900 : Cert := .split 1213 t2960 t2959
def t7914 : Cert := .split 8191 (.split 16447 t4391 t4391) (.split 16381 (.split 16447 t4391 (.split 19423 t758 (.split 131071 t4354 t4354))) (.split 16447 (.split 19423 t44 (.split 131071 t401 t401)) (.split 19423 t395 (.split 131071 t430 (.split 155383 t449 t450)))))
def t7923 : Cert := .split 19423 (.split 32887 t395 t421) (.split 32887 (.split 131071 t430 (.split 155383 t150 t449)) (.split 131071 (.split 155383 (.split 263167 t234 t272) t3443) (.split 155383 (.split 263167 t272 t1521) (.split 263167 t1521 t7732))))
def t7932 : Cert := .split 19423 (.split 32887 t4151 (.split 131071 t5925 (.split 263167 (.split 524287 t4073 (.split 528391 t1519 (.split 1048573 t546 t3426))) (.split 524287 t4758 (.split 528391 t4733 t4733))))) t0
def t7933 : Cert := .split 16447 t7923 t7932
def t7934 : Cert := .split 8221 t7933 t0
def t7935 : Cert := .split 8191 t7934 t0
def t7936 : Cert := .split 4111 t7914 t7935
def t7937 : Cert := .split 1783 t7936 t0
def t7938 : Cert := .split 1213 t7937 t0
def t7939 : Cert := .split 1213 t9 t2960
def t7971 : Cert := .split 1213 t2 t9
def g0 : List (Finset ℕ × Cert) := [({3,5},t1),({3,5,127},t1),({3,5,79},t1),({3,5,79,631},t1),({3,5,79,157},t1),({3,5,79,157,313},t1),({3,5,79,127},t1),({3,5,79,127,631},t1),({3,5,79,127,157},t1),({3,5,79,127,157,313},t1),({3,5,31},t1),({3,5,31,991},t1),({3,5,31,619},t1),({3,5,31,127},t1),({3,5,31,127,991},t1),({3,5,31,127,619},t1),({3,5,31,79},t1),({3,5,31,79,991},t1),({3,5,31,79,631},t1),({3,5,31,79,631,991},t1),({3,5,31,79,157},t1),({3,5,31,79,157,991},t1),({3,5,31,79,157,313},t1),({3,5,31,79,157,313,991},t1),({3,5,31,79,127},t1),({3,5,31,79,127,991},t1),({3,5,31,79,127,631},t1),({3,5,31,79,127,631,991},t1),({3,5,31,79,127,157},t1),({3,5,31,79,127,157,991},t1),({3,5,31,79,127,157,313},t1),({3,5,31,79,127,157,313,991},t1)]
def g1 : List (Finset ℕ × Cert) := [({3,5,31,61},t1),({3,5,31,61,487},t1),({3,5,31,61,127},t1),({3,5,31,61,127,487},t1),({3,5,31,61,79},t1),({3,5,31,61,79,631},t1),({3,5,31,61,79,487},t1),({3,5,31,61,79,487,631},t1),({3,5,31,61,79,157},t1),({3,5,31,61,79,157,487},t1),({3,5,31,61,79,157,313},t1),({3,5,31,61,79,157,313,487},t1),({3,5,31,61,79,127},t1),({3,5,31,61,79,127,631},t1),({3,5,31,61,79,127,487},t1),({3,5,31,61,79,127,487,631},t1),({3,5,31,61,79,127,157},t1),({3,5,31,61,79,127,157,487},t1),({3,5,31,61,79,127,157,313},t1),({3,5,31,61,79,127,157,313,487},t1),({3,5,19},t1),({3,5,19,607},t1),({3,5,19,151},t1),({3,5,19,127},t1),({3,5,19,127,607},t1),({3,5,19,127,151},t1),({3,5,19,37},t1),({3,5,19,37,127},t1),({3,5,19,37,73},t1),({3,5,19,37,73,127},t1),({3,5,19,31},t1),({3,5,19,31,991},t1)]
def g2 : List (Finset ℕ × Cert) := [({3,5,19,31,607},t1),({3,5,19,31,607,991},t1),({3,5,19,31,151},t1),({3,5,19,31,151,991},t1),({3,5,19,31,127},t1),({3,5,19,31,127,991},t1),({3,5,19,31,127,607},t1),({3,5,19,31,127,607,991},t1),({3,5,19,31,127,151},t1),({3,5,19,31,127,151,991},t1),({3,5,19,31,61},t1),({3,5,19,31,61,607},t1),({3,5,19,31,61,487},t1),({3,5,19,31,61,487,607},t1),({3,5,19,31,61,151},t1),({3,5,19,31,61,151,487},t1),({3,5,19,31,61,127},t1),({3,5,19,31,61,127,607},t1),({3,5,19,31,61,127,487},t1),({3,5,19,31,61,127,487,607},t1),({3,5,19,31,61,127,151},t1),({3,5,19,31,61,127,151,487},t1),({3,5,19,31,37},t1),({3,5,19,31,37,991},t1),({3,5,19,31,37,127},t1),({3,5,19,31,37,127,991},t1),({3,5,19,31,37,73},t1),({3,5,19,31,37,73,991},t1),({3,5,19,31,37,73,127},t1),({3,5,19,31,37,73,127,991},t1),({3,5,19,31,37,61},t1),({3,5,19,31,37,61,487},t1)]
def g3 : List (Finset ℕ × Cert) := [({3,5,19,31,37,61,127},t1),({3,5,19,31,37,61,127,487},t1),({3,5,19,31,37,61,73},t1),({3,5,19,31,37,61,73,487},t1),({3,5,19,31,37,61,73,127},t1),({3,5,19,31,37,61,73,127,487},t1),({3,5,7},t1),({3,5,7,223},t1),({3,5,7,139},t1),({3,5,7,139,277},t1),({3,5,7,127},t1),({3,5,7,127,223},t1),({3,5,7,127,139},t1),({3,5,7,127,139,277},t1),({3,5,7,79},t1),({3,5,7,79,631},t1),({3,5,7,79,223},t1),({3,5,7,79,223,631},t1),({3,5,7,79,157},t1),({3,5,7,79,157,313},t1),({3,5,7,79,157,223},t1),({3,5,7,79,157,223,313},t1),({3,5,7,79,127},t1),({3,5,7,79,127,631},t1),({3,5,7,79,127,223},t1),({3,5,7,79,127,223,631},t1),({3,5,7,79,127,157},t1),({3,5,7,79,127,157,313},t1),({3,5,7,79,127,157,223},t1),({3,5,7,79,127,157,223,313},t1),({3,5,7,31},t1),({3,5,7,31,991},t1)]
def g4 : List (Finset ℕ × Cert) := [({3,5,7,31,619},t1),({3,5,7,31,433},t1),({3,5,7,31,223},t1),({3,5,7,31,223,991},t1),({3,5,7,31,223,619},t1),({3,5,7,31,139},t1),({3,5,7,31,139,991},t1),({3,5,7,31,139,277},t1),({3,5,7,31,139,277,991},t1),({3,5,7,31,127},t1),({3,5,7,31,127,991},t1),({3,5,7,31,127,619},t1),({3,5,7,31,127,433},t1),({3,5,7,31,127,223},t1),({3,5,7,31,127,223,991},t1),({3,5,7,31,127,223,619},t1),({3,5,7,31,127,139},t1),({3,5,7,31,127,139,991},t1),({3,5,7,31,127,139,277},t1),({3,5,7,31,127,139,277,991},t1),({3,5,7,31,79},t1),({3,5,7,31,79,991},t1),({3,5,7,31,79,631},t1),({3,5,7,31,79,631,991},t1),({3,5,7,31,79,433},t1),({3,5,7,31,79,433,631},t1),({3,5,7,31,79,223},t1),({3,5,7,31,79,223,991},t1),({3,5,7,31,79,223,631},t1),({3,5,7,31,79,223,631,991},t1),({3,5,7,31,79,157},t1),({3,5,7,31,79,157,991},t1)]
def g5 : List (Finset ℕ × Cert) := [({3,5,7,31,79,157,433},t1),({3,5,7,31,79,157,313},t1),({3,5,7,31,79,157,313,991},t1),({3,5,7,31,79,157,313,433},t1),({3,5,7,31,79,157,223},t1),({3,5,7,31,79,157,223,991},t1),({3,5,7,31,79,157,223,313},t1),({3,5,7,31,79,157,223,313,991},t1),({3,5,7,31,79,127},t1),({3,5,7,31,79,127,991},t1),({3,5,7,31,79,127,631},t1),({3,5,7,31,79,127,631,991},t1),({3,5,7,31,79,127,433},t1),({3,5,7,31,79,127,433,631},t1),({3,5,7,31,79,127,223},t1),({3,5,7,31,79,127,223,991},t1),({3,5,7,31,79,127,223,631},t1),({3,5,7,31,79,127,223,631,991},t1),({3,5,7,31,79,127,157},t1),({3,5,7,31,79,127,157,991},t1),({3,5,7,31,79,127,157,433},t1),({3,5,7,31,79,127,157,313},t1),({3,5,7,31,79,127,157,313,991},t1),({3,5,7,31,79,127,157,313,433},t1),({3,5,7,31,79,127,157,223},t1),({3,5,7,31,79,127,157,223,991},t1),({3,5,7,31,79,127,157,223,313},t1),({3,5,7,31,79,127,157,223,313,991},t1),({3,5,7,31,61},t1),({3,5,7,31,61,853},t1),({3,5,7,31,61,487},t1),({3,5,7,31,61,223},t1)]
def g6 : List (Finset ℕ × Cert) := [({3,5,7,31,61,223,487},t1),({3,5,7,31,61,139},t1),({3,5,7,31,61,139,487},t1),({3,5,7,31,61,139,277},t1),({3,5,7,31,61,139,277,487},t1),({3,5,7,31,61,127},t1),({3,5,7,31,61,127,853},t1),({3,5,7,31,61,127,487},t1),({3,5,7,31,61,127,223},t1),({3,5,7,31,61,127,223,487},t1),({3,5,7,31,61,127,139},t1),({3,5,7,31,61,127,139,487},t1),({3,5,7,31,61,127,139,277},t1),({3,5,7,31,61,127,139,277,487},t1),({3,5,7,31,61,79},t1),({3,5,7,31,61,79,853},t1),({3,5,7,31,61,79,631},t1),({3,5,7,31,61,79,631,853},t1),({3,5,7,31,61,79,487},t1),({3,5,7,31,61,79,487,631},t1),({3,5,7,31,61,79,223},t1),({3,5,7,31,61,79,223,631},t1),({3,5,7,31,61,79,223,487},t1),({3,5,7,31,61,79,223,487,631},t1),({3,5,7,31,61,79,157},t1),({3,5,7,31,61,79,157,853},t1),({3,5,7,31,61,79,157,487},t1),({3,5,7,31,61,79,157,313},t1),({3,5,7,31,61,79,157,313,853},t1),({3,5,7,31,61,79,157,313,487},t1),({3,5,7,31,61,79,157,223},t1),({3,5,7,31,61,79,157,223,487},t2)]
def g7 : List (Finset ℕ × Cert) := [({3,5,7,31,61,79,157,223,313},t2),({3,5,7,31,61,79,157,223,313,487},t2),({3,5,7,31,61,79,127},t1),({3,5,7,31,61,79,127,853},t1),({3,5,7,31,61,79,127,631},t1),({3,5,7,31,61,79,127,631,853},t1),({3,5,7,31,61,79,127,487},t1),({3,5,7,31,61,79,127,487,631},t3),({3,5,7,31,61,79,127,223},t2),({3,5,7,31,61,79,127,223,631},t2),({3,5,7,31,61,79,127,223,487},t2),({3,5,7,31,61,79,127,223,487,631},t2),({3,5,7,31,61,79,127,157},t3),({3,5,7,31,61,79,127,157,853},t4),({3,5,7,31,61,79,127,157,487},t3),({3,5,7,31,61,79,127,157,313},t3),({3,5,7,31,61,79,127,157,313,853},t5),({3,5,7,31,61,79,127,157,313,487},t6),({3,5,7,31,61,79,127,157,223},t8),({3,5,7,31,61,79,127,157,223,487},t9),({3,5,7,31,61,79,127,157,223,313},t12),({3,5,7,31,61,79,127,157,223,313,487},t16),({3,5,7,19},t1),({3,5,7,19,607},t1),({3,5,7,19,223},t1),({3,5,7,19,223,607},t1),({3,5,7,19,151},t1),({3,5,7,19,151,223},t1),({3,5,7,19,127},t1),({3,5,7,19,127,607},t1),({3,5,7,19,127,223},t1),({3,5,7,19,127,223,607},t1)]
def g8 : List (Finset ℕ × Cert) := [({3,5,7,19,127,151},t1),({3,5,7,19,127,151,223},t1),({3,5,7,19,37},t17),({3,5,7,19,37,223},t9),({3,5,7,19,37,127},t19),({3,5,7,19,37,127,223},t0),({3,5,7,19,37,73},t0),({3,5,7,19,37,73,223},t0),({3,5,7,19,37,73,127},t0),({3,5,7,19,37,73,127,223},t0),({3,5,7,19,31},t21),({3,5,7,19,31,991},t22),({3,5,7,19,31,607},t27),({3,5,7,19,31,607,991},t31),({3,5,7,19,31,433},t32),({3,5,7,19,31,433,607},t51),({3,5,7,19,31,223},t99),({3,5,7,19,31,223,991},t0),({3,5,7,19,31,223,607},t0),({3,5,7,19,31,223,607,991},t0),({3,5,7,19,31,151},t0),({3,5,7,19,31,151,991},t0),({3,5,7,19,31,151,433},t0),({3,5,7,19,31,151,223},t0),({3,5,7,19,31,151,223,991},t0),({3,5,7,19,31,127},t0),({3,5,7,19,31,127,991},t0),({3,5,7,19,31,127,607},t0),({3,5,7,19,31,127,607,991},t0),({3,5,7,19,31,127,433},t0),({3,5,7,19,31,127,433,607},t0),({3,5,7,19,31,127,223},t0)]
def g9 : List (Finset ℕ × Cert) := [({3,5,7,19,31,127,223,991},t0),({3,5,7,19,31,127,223,607},t0),({3,5,7,19,31,127,223,607,991},t0),({3,5,7,19,31,127,151},t0),({3,5,7,19,31,127,151,991},t0),({3,5,7,19,31,127,151,433},t0),({3,5,7,19,31,127,151,223},t0),({3,5,7,19,31,127,151,223,991},t0),({3,5,7,19,31,61},t0),({3,5,7,19,31,61,853},t0),({3,5,7,19,31,61,607},t0),({3,5,7,19,31,61,607,853},t0),({3,5,7,19,31,61,487},t0),({3,5,7,19,31,61,487,607},t0),({3,5,7,19,31,61,223},t0),({3,5,7,19,31,61,223,607},t0),({3,5,7,19,31,61,223,487},t0),({3,5,7,19,31,61,223,487,607},t0),({3,5,7,19,31,61,151},t0),({3,5,7,19,31,61,151,853},t0),({3,5,7,19,31,61,151,487},t0),({3,5,7,19,31,61,151,223},t0),({3,5,7,19,31,61,151,223,487},t0),({3,5,7,19,31,61,127},t0),({3,5,7,19,31,61,127,853},t0),({3,5,7,19,31,61,127,607},t0),({3,5,7,19,31,61,127,607,853},t0),({3,5,7,19,31,61,127,487},t0),({3,5,7,19,31,61,127,487,607},t0),({3,5,7,19,31,61,127,223},t0),({3,5,7,19,31,61,127,223,607},t0),({3,5,7,19,31,61,127,223,487},t0)]
def g10 : List (Finset ℕ × Cert) := [({3,5,7,19,31,61,127,223,487,607},t0),({3,5,7,19,31,61,127,151},t0),({3,5,7,19,31,61,127,151,853},t0),({3,5,7,19,31,61,127,151,487},t0),({3,5,7,19,31,61,127,151,223},t0),({3,5,7,19,31,61,127,151,223,487},t0),({3,5,7,19,31,37},t0),({3,5,7,19,31,37,991},t0),({3,5,7,19,31,37,433},t0),({3,5,7,19,31,37,223},t0),({3,5,7,19,31,37,223,991},t0),({3,5,7,19,31,37,127},t0),({3,5,7,19,31,37,127,991},t0),({3,5,7,19,31,37,127,433},t0),({3,5,7,19,31,37,127,223},t0),({3,5,7,19,31,37,127,223,991},t0),({3,5,7,19,31,37,73},t0),({3,5,7,19,31,37,73,991},t0),({3,5,7,19,31,37,73,433},t0),({3,5,7,19,31,37,73,223},t0),({3,5,7,19,31,37,73,223,991},t0),({3,5,7,19,31,37,73,127},t0),({3,5,7,19,31,37,73,127,991},t0),({3,5,7,19,31,37,73,127,433},t0),({3,5,7,19,31,37,73,127,223},t0),({3,5,7,19,31,37,73,127,223,991},t0),({3,5,7,19,31,37,61},t0),({3,5,7,19,31,37,61,853},t0),({3,5,7,19,31,37,61,487},t0),({3,5,7,19,31,37,61,223},t0),({3,5,7,19,31,37,61,223,487},t0),({3,5,7,19,31,37,61,127},t0)]
def g11 : List (Finset ℕ × Cert) := [({3,5,7,19,31,37,61,127,853},t0),({3,5,7,19,31,37,61,127,487},t0),({3,5,7,19,31,37,61,127,223},t0),({3,5,7,19,31,37,61,127,223,487},t0),({3,5,7,19,31,37,61,73},t0),({3,5,7,19,31,37,61,73,853},t0),({3,5,7,19,31,37,61,73,487},t0),({3,5,7,19,31,37,61,73,223},t0),({3,5,7,19,31,37,61,73,223,487},t0),({3,5,7,19,31,37,61,73,127},t0),({3,5,7,19,31,37,61,73,127,853},t0),({3,5,7,19,31,37,61,73,127,487},t0),({3,5,7,19,31,37,61,73,127,223},t0),({3,5,7,19,31,37,61,73,127,223,487},t0),({3,5,7,13},t1),({3,5,7,13,127},t655),({3,5,7,13,103},t656),({3,5,7,13,103,823},t661),({3,5,7,13,103,127},t0),({3,5,7,13,103,127,823},t0),({3,5,7,13,79},t663),({3,5,7,13,79,631},t677),({3,5,7,13,79,157},t0),({3,5,7,13,79,157,313},t0),({3,5,7,13,79,127},t0),({3,5,7,13,79,127,631},t0),({3,5,7,13,79,127,157},t0),({3,5,7,13,79,127,157,313},t0),({3,5,7,13,79,103},t0),({3,5,7,13,79,103,823},t0),({3,5,7,13,79,103,631},t0),({3,5,7,13,79,103,631,823},t0)]
def g12 : List (Finset ℕ × Cert) := [({3,5,7,13,79,103,157},t0),({3,5,7,13,79,103,157,823},t0),({3,5,7,13,79,103,157,313},t0),({3,5,7,13,79,103,157,313,823},t0),({3,5,7,13,79,103,127},t0),({3,5,7,13,79,103,127,823},t0),({3,5,7,13,79,103,127,631},t0),({3,5,7,13,79,103,127,631,823},t0),({3,5,7,13,79,103,127,157},t0),({3,5,7,13,79,103,127,157,823},t0),({3,5,7,13,79,103,127,157,313},t0),({3,5,7,13,79,103,127,157,313,823},t0),({3,5,7,13,31},t0),({3,5,7,13,31,991},t0),({3,5,7,13,31,619},t0),({3,5,7,13,31,127},t0),({3,5,7,13,31,127,991},t0),({3,5,7,13,31,127,619},t0),({3,5,7,13,31,103},t0),({3,5,7,13,31,103,991},t0),({3,5,7,13,31,103,823},t0),({3,5,7,13,31,103,823,991},t0),({3,5,7,13,31,103,619},t0),({3,5,7,13,31,103,619,823},t0),({3,5,7,13,31,103,127},t0),({3,5,7,13,31,103,127,991},t0),({3,5,7,13,31,103,127,823},t0),({3,5,7,13,31,103,127,823,991},t0),({3,5,7,13,31,103,127,619},t0),({3,5,7,13,31,103,127,619,823},t0),({3,5,7,13,31,79},t0),({3,5,7,13,31,79,991},t0)]
def g13 : List (Finset ℕ × Cert) := [({3,5,7,13,31,79,631},t0),({3,5,7,13,31,79,631,991},t0),({3,5,7,13,31,79,157},t0),({3,5,7,13,31,79,157,991},t0),({3,5,7,13,31,79,157,313},t0),({3,5,7,13,31,79,157,313,991},t0),({3,5,7,13,31,79,127},t0),({3,5,7,13,31,79,127,991},t0),({3,5,7,13,31,79,127,631},t0),({3,5,7,13,31,79,127,631,991},t0),({3,5,7,13,31,79,127,157},t0),({3,5,7,13,31,79,127,157,991},t0),({3,5,7,13,31,79,127,157,313},t0),({3,5,7,13,31,79,127,157,313,991},t0),({3,5,7,13,31,79,103},t0),({3,5,7,13,31,79,103,991},t0),({3,5,7,13,31,79,103,823},t0),({3,5,7,13,31,79,103,823,991},t0),({3,5,7,13,31,79,103,631},t0),({3,5,7,13,31,79,103,631,991},t0),({3,5,7,13,31,79,103,631,823},t0),({3,5,7,13,31,79,103,631,823,991},t0),({3,5,7,13,31,79,103,157},t0),({3,5,7,13,31,79,103,157,991},t0),({3,5,7,13,31,79,103,157,823},t0),({3,5,7,13,31,79,103,157,823,991},t0),({3,5,7,13,31,79,103,157,313},t0),({3,5,7,13,31,79,103,157,313,991},t0),({3,5,7,13,31,79,103,157,313,823},t0),({3,5,7,13,31,79,103,157,313,823,991},t0),({3,5,7,13,31,79,103,127},t0),({3,5,7,13,31,79,103,127,991},t0)]
def g14 : List (Finset ℕ × Cert) := [({3,5,7,13,31,79,103,127,823},t0),({3,5,7,13,31,79,103,127,823,991},t0),({3,5,7,13,31,79,103,127,631},t0),({3,5,7,13,31,79,103,127,631,991},t0),({3,5,7,13,31,79,103,127,631,823},t0),({3,5,7,13,31,79,103,127,631,823,991},t0),({3,5,7,13,31,79,103,127,157},t0),({3,5,7,13,31,79,103,127,157,991},t0),({3,5,7,13,31,79,103,127,157,823},t0),({3,5,7,13,31,79,103,127,157,823,991},t0),({3,5,7,13,31,79,103,127,157,313},t0),({3,5,7,13,31,79,103,127,157,313,991},t0),({3,5,7,13,31,79,103,127,157,313,823},t0),({3,5,7,13,31,79,103,127,157,313,823,991},t0),({3,5,7,13,31,61},t0),({3,5,7,13,31,61,487},t0),({3,5,7,13,31,61,127},t0),({3,5,7,13,31,61,127,487},t0),({3,5,7,13,31,61,103},t0),({3,5,7,13,31,61,103,823},t0),({3,5,7,13,31,61,103,487},t0),({3,5,7,13,31,61,103,487,823},t0),({3,5,7,13,31,61,103,127},t0),({3,5,7,13,31,61,103,127,823},t0),({3,5,7,13,31,61,103,127,487},t0),({3,5,7,13,31,61,103,127,487,823},t0),({3,5,7,13,31,61,79},t0),({3,5,7,13,31,61,79,631},t0),({3,5,7,13,31,61,79,487},t0),({3,5,7,13,31,61,79,487,631},t0),({3,5,7,13,31,61,79,157},t0),({3,5,7,13,31,61,79,157,487},t0)]
def g15 : List (Finset ℕ × Cert) := [({3,5,7,13,31,61,79,157,313},t0),({3,5,7,13,31,61,79,157,313,487},t0),({3,5,7,13,31,61,79,127},t0),({3,5,7,13,31,61,79,127,631},t0),({3,5,7,13,31,61,79,127,487},t0),({3,5,7,13,31,61,79,127,487,631},t0),({3,5,7,13,31,61,79,127,157},t0),({3,5,7,13,31,61,79,127,157,487},t0),({3,5,7,13,31,61,79,127,157,313},t0),({3,5,7,13,31,61,79,127,157,313,487},t0),({3,5,7,13,31,61,79,103},t0),({3,5,7,13,31,61,79,103,823},t0),({3,5,7,13,31,61,79,103,631},t0),({3,5,7,13,31,61,79,103,631,823},t0),({3,5,7,13,31,61,79,103,487},t0),({3,5,7,13,31,61,79,103,487,823},t0),({3,5,7,13,31,61,79,103,487,631},t0),({3,5,7,13,31,61,79,103,487,631,823},t0),({3,5,7,13,31,61,79,103,157},t0),({3,5,7,13,31,61,79,103,157,823},t0),({3,5,7,13,31,61,79,103,157,487},t0),({3,5,7,13,31,61,79,103,157,487,823},t0),({3,5,7,13,31,61,79,103,157,313},t0),({3,5,7,13,31,61,79,103,157,313,823},t0),({3,5,7,13,31,61,79,103,157,313,487},t0),({3,5,7,13,31,61,79,103,157,313,487,823},t0),({3,5,7,13,31,61,79,103,127},t0),({3,5,7,13,31,61,79,103,127,823},t0),({3,5,7,13,31,61,79,103,127,631},t0),({3,5,7,13,31,61,79,103,127,631,823},t0),({3,5,7,13,31,61,79,103,127,487},t0),({3,5,7,13,31,61,79,103,127,487,823},t0)]
def g16 : List (Finset ℕ × Cert) := [({3,5,7,13,31,61,79,103,127,487,631},t0),({3,5,7,13,31,61,79,103,127,487,631,823},t0),({3,5,7,13,31,61,79,103,127,157},t0),({3,5,7,13,31,61,79,103,127,157,823},t0),({3,5,7,13,31,61,79,103,127,157,487},t0),({3,5,7,13,31,61,79,103,127,157,487,823},t0),({3,5,7,13,31,61,79,103,127,157,313},t0),({3,5,7,13,31,61,79,103,127,157,313,823},t0),({3,5,7,13,31,61,79,103,127,157,313,487},t0),({3,5,7,13,31,61,79,103,127,157,313,487,823},t0),({3,5,7,13,19},t0),({3,5,7,13,19,607},t0),({3,5,7,13,19,151},t0),({3,5,7,13,19,127},t0),({3,5,7,13,19,127,607},t0),({3,5,7,13,19,127,151},t0),({3,5,7,13,19,103},t0),({3,5,7,13,19,103,823},t0),({3,5,7,13,19,103,607},t0),({3,5,7,13,19,103,607,823},t0),({3,5,7,13,19,103,151},t0),({3,5,7,13,19,103,151,823},t0),({3,5,7,13,19,103,127},t0),({3,5,7,13,19,103,127,823},t0),({3,5,7,13,19,103,127,607},t0),({3,5,7,13,19,103,127,607,823},t0),({3,5,7,13,19,103,127,151},t0),({3,5,7,13,19,103,127,151,823},t0),({3,5,7,13,19,37},t0),({3,5,7,13,19,37,127},t0),({3,5,7,13,19,37,103},t0),({3,5,7,13,19,37,103,823},t0)]
def g17 : List (Finset ℕ × Cert) := [({3,5,7,13,19,37,103,127},t0),({3,5,7,13,19,37,103,127,823},t0),({3,5,7,13,19,37,73},t0),({3,5,7,13,19,37,73,127},t0),({3,5,7,13,19,37,73,103},t0),({3,5,7,13,19,37,73,103,823},t0),({3,5,7,13,19,37,73,103,127},t0),({3,5,7,13,19,37,73,103,127,823},t0),({3,5,7,13,19,31},t0),({3,5,7,13,19,31,991},t0),({3,5,7,13,19,31,607},t0),({3,5,7,13,19,31,607,991},t0),({3,5,7,13,19,31,151},t0),({3,5,7,13,19,31,151,991},t0),({3,5,7,13,19,31,127},t0),({3,5,7,13,19,31,127,991},t0),({3,5,7,13,19,31,127,607},t0),({3,5,7,13,19,31,127,607,991},t0),({3,5,7,13,19,31,127,151},t0),({3,5,7,13,19,31,127,151,991},t0),({3,5,7,13,19,31,103},t0),({3,5,7,13,19,31,103,991},t0),({3,5,7,13,19,31,103,823},t0),({3,5,7,13,19,31,103,823,991},t0),({3,5,7,13,19,31,103,607},t0),({3,5,7,13,19,31,103,607,991},t0),({3,5,7,13,19,31,103,607,823},t0),({3,5,7,13,19,31,103,607,823,991},t0),({3,5,7,13,19,31,103,151},t0),({3,5,7,13,19,31,103,151,991},t0),({3,5,7,13,19,31,103,151,823},t0),({3,5,7,13,19,31,103,151,823,991},t0)]
def g18 : List (Finset ℕ × Cert) := [({3,5,7,13,19,31,103,127},t0),({3,5,7,13,19,31,103,127,991},t0),({3,5,7,13,19,31,103,127,823},t0),({3,5,7,13,19,31,103,127,823,991},t0),({3,5,7,13,19,31,103,127,607},t0),({3,5,7,13,19,31,103,127,607,991},t0),({3,5,7,13,19,31,103,127,607,823},t0),({3,5,7,13,19,31,103,127,607,823,991},t0),({3,5,7,13,19,31,103,127,151},t0),({3,5,7,13,19,31,103,127,151,991},t0),({3,5,7,13,19,31,103,127,151,823},t0),({3,5,7,13,19,31,103,127,151,823,991},t0),({3,5,7,13,19,31,61},t0),({3,5,7,13,19,31,61,607},t0),({3,5,7,13,19,31,61,487},t0),({3,5,7,13,19,31,61,487,607},t0),({3,5,7,13,19,31,61,151},t0),({3,5,7,13,19,31,61,151,487},t0),({3,5,7,13,19,31,61,127},t0),({3,5,7,13,19,31,61,127,607},t0),({3,5,7,13,19,31,61,127,487},t0),({3,5,7,13,19,31,61,127,487,607},t0),({3,5,7,13,19,31,61,127,151},t0),({3,5,7,13,19,31,61,127,151,487},t0),({3,5,7,13,19,31,61,103},t0),({3,5,7,13,19,31,61,103,823},t0),({3,5,7,13,19,31,61,103,607},t0),({3,5,7,13,19,31,61,103,607,823},t0),({3,5,7,13,19,31,61,103,487},t0),({3,5,7,13,19,31,61,103,487,823},t0),({3,5,7,13,19,31,61,103,487,607},t0),({3,5,7,13,19,31,61,103,487,607,823},t0)]
def g19 : List (Finset ℕ × Cert) := [({3,5,7,13,19,31,61,103,151},t0),({3,5,7,13,19,31,61,103,151,823},t0),({3,5,7,13,19,31,61,103,151,487},t0),({3,5,7,13,19,31,61,103,151,487,823},t0),({3,5,7,13,19,31,61,103,127},t0),({3,5,7,13,19,31,61,103,127,823},t0),({3,5,7,13,19,31,61,103,127,607},t0),({3,5,7,13,19,31,61,103,127,607,823},t0),({3,5,7,13,19,31,61,103,127,487},t0),({3,5,7,13,19,31,61,103,127,487,823},t0),({3,5,7,13,19,31,61,103,127,487,607},t0),({3,5,7,13,19,31,61,103,127,487,607,823},t0),({3,5,7,13,19,31,61,103,127,151},t0),({3,5,7,13,19,31,61,103,127,151,823},t0),({3,5,7,13,19,31,61,103,127,151,487},t0),({3,5,7,13,19,31,61,103,127,151,487,823},t0),({3,5,7,13,19,31,37},t0),({3,5,7,13,19,31,37,991},t0),({3,5,7,13,19,31,37,127},t0),({3,5,7,13,19,31,37,127,991},t0),({3,5,7,13,19,31,37,103},t0),({3,5,7,13,19,31,37,103,991},t0),({3,5,7,13,19,31,37,103,823},t0),({3,5,7,13,19,31,37,103,823,991},t0),({3,5,7,13,19,31,37,103,127},t0),({3,5,7,13,19,31,37,103,127,991},t0),({3,5,7,13,19,31,37,103,127,823},t0),({3,5,7,13,19,31,37,103,127,823,991},t0),({3,5,7,13,19,31,37,73},t0),({3,5,7,13,19,31,37,73,991},t0),({3,5,7,13,19,31,37,73,127},t0),({3,5,7,13,19,31,37,73,127,991},t0)]
def g20 : List (Finset ℕ × Cert) := [({3,5,7,13,19,31,37,73,103},t0),({3,5,7,13,19,31,37,73,103,991},t0),({3,5,7,13,19,31,37,73,103,823},t0),({3,5,7,13,19,31,37,73,103,823,991},t0),({3,5,7,13,19,31,37,73,103,127},t0),({3,5,7,13,19,31,37,73,103,127,991},t0),({3,5,7,13,19,31,37,73,103,127,823},t0),({3,5,7,13,19,31,37,73,103,127,823,991},t0),({3,5,7,13,19,31,37,61},t0),({3,5,7,13,19,31,37,61,487},t0),({3,5,7,13,19,31,37,61,127},t0),({3,5,7,13,19,31,37,61,127,487},t0),({3,5,7,13,19,31,37,61,103},t0),({3,5,7,13,19,31,37,61,103,823},t0),({3,5,7,13,19,31,37,61,103,487},t0),({3,5,7,13,19,31,37,61,103,487,823},t0),({3,5,7,13,19,31,37,61,103,127},t0),({3,5,7,13,19,31,37,61,103,127,823},t0),({3,5,7,13,19,31,37,61,103,127,487},t0),({3,5,7,13,19,31,37,61,103,127,487,823},t0),({3,5,7,13,19,31,37,61,73},t0),({3,5,7,13,19,31,37,61,73,487},t0),({3,5,7,13,19,31,37,61,73,127},t0),({3,5,7,13,19,31,37,61,73,127,487},t0),({3,5,7,13,19,31,37,61,73,103},t0),({3,5,7,13,19,31,37,61,73,103,823},t0),({3,5,7,13,19,31,37,61,73,103,487},t0),({3,5,7,13,19,31,37,61,73,103,487,823},t0),({3,5,7,13,19,31,37,61,73,103,127},t0),({3,5,7,13,19,31,37,61,73,103,127,823},t0),({3,5,7,13,19,31,37,61,73,103,127,487},t0),({3,5,7,13,19,31,37,61,73,103,127,487,823},t0)]
def globalTable : List (Finset ℕ × Cert) := [g0,g1,g2,g3,g4,g5,g6,g7,g8,g9,g10,g11,g12,g13,g14,g15,g16,g17,g18,g19,g20].flatten
def globalRows : List (Finset ℕ) := globalTable.map Prod.fst
def cutRows : List (Finset ℕ × Finset ℕ) := [({3,5,7,19,31,223,991},∅),({7,31,223,991},{3,5,19}),({3,5,19,31,991},{7,223}),({31,991},{3,5,7,19,223}),({3,5,7,19,223},{31,991}),({7,223},{3,5,19,31,991}),({3,5,19},{7,31,223,991}),(∅,{3,5,7,19,31,223,991}),({3,5,7,19,31,223,607},∅),({3,5,7,19,223,607},{31}),({3,5,19,31,607},{7,223}),({3,5,19,607},{7,31,223}),({7,31,223},{3,5,19,607}),({7,223},{3,5,19,31,607}),({31},{3,5,7,19,223,607}),(∅,{3,5,7,19,31,223,607})]
end CutReplay1052

/- The arithmetic predicates used by the level-ten certificate replay. -/
namespace CutReplay1052
open CutForest1052

def H : ℚ := 2^100
def lower (t : ℚ) : ℚ := t*H/(H+1)
def upper (t : ℚ) : ℚ := t*(H+1)/H
def weight (j : ℕ) : ℚ := let q := (257:ℕ)^j; (q:ℚ) / ((2:ℕ)^q.log2:ℕ)
def core991 : Finset ℕ := {3,5,7,19,31,223,991}
def core607 : Finset ℕ := {3,5,7,19,31,223,607}

def globalOK (row : Finset ℕ × Cert) : Bool :=
  decide (row.1=core991 ∨ row.1=core607) ||
  check (lower 2) (upper 2) row.2 row.1 1000

theorem global_of_table (checked : globalTable.all globalOK=true) {P X : Finset ℕ}
    (r : Rules P) (st : State P X 1000) (row : X∈globalRows)
    (band : lower 2 ≤ mass P ∧ mass P ≤ upper 2) : X=core991 ∨ X=core607 := by
  obtain ⟨pair,pm,he⟩ := List.mem_map.mp row
  have ok := List.all_eq_true.mp checked pair pm
  simp only [globalOK,Bool.or_eq_true,decide_eq_true_eq,he] at ok
  rcases ok with yes|bad
  · exact yes
  · exact False.elim (check_sound r band _ X 1000 st bad)

end CutReplay1052

namespace CutReplay1052
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem g0_checked : g0.all globalOK = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem g4_checked : g4.all globalOK = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem g8_checked : g8.all globalOK = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem g12_checked : g12.all globalOK = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem g16_checked : g16.all globalOK = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem g20_checked : g20.all globalOK = true := by decide +kernel
end CutReplay1052

namespace CutReplay1052
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem g1_checked : g1.all globalOK = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem g5_checked : g5.all globalOK = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem g9_checked : g9.all globalOK = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem g13_checked : g13.all globalOK = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem g17_checked : g17.all globalOK = true := by decide +kernel
end CutReplay1052

namespace CutReplay1052
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem g2_checked : g2.all globalOK = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem g6_checked : g6.all globalOK = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem g10_checked : g10.all globalOK = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem g14_checked : g14.all globalOK = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem g18_checked : g18.all globalOK = true := by decide +kernel
end CutReplay1052

namespace CutReplay1052
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem g3_checked : g3.all globalOK = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem g7_checked : g7.all globalOK = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem g11_checked : g11.all globalOK = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem g15_checked : g15.all globalOK = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem g19_checked : g19.all globalOK = true := by decide +kernel
end CutReplay1052

namespace CutReplay1052
open CutForest1052
private abbrev glued {h : List (Finset ℕ × Cert)} {t : List (List (Finset ℕ × Cert))}
    (a : h.all globalOK = true) (b : t.all (fun x => x.all globalOK) = true) :
    (h :: t).all (fun x => x.all globalOK) = true := by simp only [List.all_cons,a,b,Bool.true_and]
def globalTable_checked : globalTable.all globalOK = true :=
  (List.all_flatten (l:=[g0,g1,g2,g3,g4,g5,g6,g7,g8,g9,g10,g11,g12,g13,g14,g15,g16,g17,g18,g19,g20]) (f:=globalOK)).trans (glued (h:=g0) (t:=[g1,g2,g3,g4,g5,g6,g7,g8,g9,g10,g11,g12,g13,g14,g15,g16,g17,g18,g19,g20]) g0_checked (glued (h:=g1) (t:=[g2,g3,g4,g5,g6,g7,g8,g9,g10,g11,g12,g13,g14,g15,g16,g17,g18,g19,g20]) g1_checked (glued (h:=g2) (t:=[g3,g4,g5,g6,g7,g8,g9,g10,g11,g12,g13,g14,g15,g16,g17,g18,g19,g20]) g2_checked (glued (h:=g3) (t:=[g4,g5,g6,g7,g8,g9,g10,g11,g12,g13,g14,g15,g16,g17,g18,g19,g20]) g3_checked (glued (h:=g4) (t:=[g5,g6,g7,g8,g9,g10,g11,g12,g13,g14,g15,g16,g17,g18,g19,g20]) g4_checked (glued (h:=g5) (t:=[g6,g7,g8,g9,g10,g11,g12,g13,g14,g15,g16,g17,g18,g19,g20]) g5_checked (glued (h:=g6) (t:=[g7,g8,g9,g10,g11,g12,g13,g14,g15,g16,g17,g18,g19,g20]) g6_checked (glued (h:=g7) (t:=[g8,g9,g10,g11,g12,g13,g14,g15,g16,g17,g18,g19,g20]) g7_checked (glued (h:=g8) (t:=[g9,g10,g11,g12,g13,g14,g15,g16,g17,g18,g19,g20]) g8_checked (glued (h:=g9) (t:=[g10,g11,g12,g13,g14,g15,g16,g17,g18,g19,g20]) g9_checked (glued (h:=g10) (t:=[g11,g12,g13,g14,g15,g16,g17,g18,g19,g20]) g10_checked (glued (h:=g11) (t:=[g12,g13,g14,g15,g16,g17,g18,g19,g20]) g11_checked (glued (h:=g12) (t:=[g13,g14,g15,g16,g17,g18,g19,g20]) g12_checked (glued (h:=g13) (t:=[g14,g15,g16,g17,g18,g19,g20]) g13_checked (glued (h:=g14) (t:=[g15,g16,g17,g18,g19,g20]) g14_checked (glued (h:=g15) (t:=[g16,g17,g18,g19,g20]) g15_checked (glued (h:=g16) (t:=[g17,g18,g19,g20]) g16_checked (glued (h:=g17) (t:=[g18,g19,g20]) g17_checked (glued (h:=g18) (t:=[g19,g20]) g18_checked (glued (h:=g19) (t:=[g20]) g19_checked (glued (h:=g20) (t:=[]) g20_checked (show ([] : List (List (Finset ℕ × Cert))).all (fun x => x.all globalOK) = true from rfl))))))))))))))))))))))
def globalCoverage {P X : Finset ℕ} (r : Rules P) (st : State P X 1000) (row : X∈globalRows)
    (band : lower 2 ≤ mass P ∧ mass P ≤ upper 2) : X=core991 ∨ X=core607 :=
  global_of_table globalTable_checked r st row band
end CutReplay1052

/- Match the low-prime enumeration to the arithmetic table in small independently checked pieces. -/
namespace PrefixAgreement1052
open Prefix1052
private def x0 : Finset ℕ := {3,5}
private def s0 : List ℕ := [7,13,19,31,37,61,73,79,103,127,139,151,157,181,223,277,313,379,433,487,607,619,631,727,739,757,823,853,991]
private def s1 : List ℕ := [13,19,31,37,61,73,79,103,127,139,151,157,181,223,277,313,379,433,487,607,619,631,727,739,757,823,853,991]
private def s2 : List ℕ := [19,31,37,61,73,79,103,127,139,151,157,181,223,277,313,379,433,487,607,619,631,727,739,757,823,853,991]
private def s3 : List ℕ := [31,37,61,73,79,103,127,139,151,157,181,223,277,313,379,433,487,607,619,631,727,739,757,823,853,991]
private def s4 : List ℕ := [37,61,73,79,103,127,139,151,157,181,223,277,313,379,433,487,607,619,631,727,739,757,823,853,991]
private def s5 : List ℕ := [61,73,79,103,127,139,151,157,181,223,277,313,379,433,487,607,619,631,727,739,757,823,853,991]
private def s6 : List ℕ := [73,79,103,127,139,151,157,181,223,277,313,379,433,487,607,619,631,727,739,757,823,853,991]
private def s7 : List ℕ := [79,103,127,139,151,157,181,223,277,313,379,433,487,607,619,631,727,739,757,823,853,991]
private def s8 : List ℕ := [103,127,139,151,157,181,223,277,313,379,433,487,607,619,631,727,739,757,823,853,991]
private def s9 : List ℕ := [127,139,151,157,181,223,277,313,379,433,487,607,619,631,727,739,757,823,853,991]
private def s10 : List ℕ := [139,151,157,181,223,277,313,379,433,487,607,619,631,727,739,757,823,853,991]
private def s11 : List ℕ := [151,157,181,223,277,313,379,433,487,607,619,631,727,739,757,823,853,991]
private def s12 : List ℕ := [157,181,223,277,313,379,433,487,607,619,631,727,739,757,823,853,991]
private def s13 : List ℕ := [181,223,277,313,379,433,487,607,619,631,727,739,757,823,853,991]
private def s14 : List ℕ := [223,277,313,379,433,487,607,619,631,727,739,757,823,853,991]
private def s15 : List ℕ := [277,313,379,433,487,607,619,631,727,739,757,823,853,991]
private def s16 : List ℕ := [313,379,433,487,607,619,631,727,739,757,823,853,991]
private def s17 : List ℕ := [379,433,487,607,619,631,727,739,757,823,853,991]
private def s18 : List ℕ := [433,487,607,619,631,727,739,757,823,853,991]
private def s19 : List ℕ := [487,607,619,631,727,739,757,823,853,991]
private def s20 : List ℕ := [607,619,631,727,739,757,823,853,991]
private def s21 : List ℕ := [619,631,727,739,757,823,853,991]
private def s22 : List ℕ := [631,727,739,757,823,853,991]
private def s23 : List ℕ := [727,739,757,823,853,991]
private def s24 : List ℕ := [739,757,823,853,991]
private def s25 : List ℕ := [757,823,853,991]
private def s26 : List ℕ := [823,853,991]
private def s27 : List ℕ := [853,991]
private def s28 : List ℕ := [991]
private def s29 : List ℕ := []
private def fastAllowed (D X : Finset ℕ) : Bool :=
  decide (∀ c ∈ D, c ∈ X ∧ ∀ q ∈ X, ¬ c ∣ q + 1)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private abbrev fast_allowed {p : ℕ} {D : Finset ℕ}
    (h : permitted.toFinset.filter (fun c => c ∣ p+1) = D) (X : Finset ℕ) :
    allowed p X = fastAllowed D X := by
  apply decide_eq_decide.mpr
  rw [← h]
  simp only [Finset.mem_filter, and_imp]

private def fastWalk : List (ℕ × Finset ℕ) → Finset ℕ → List (Finset ℕ)
  | [], X => [X]
  | (p,D)::ps, X =>
    fastWalk ps X ++ (if fastAllowed D X then fastWalk ps (insert p X) else [])

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private abbrev walk_step {p : ℕ} {D : Finset ℕ} {l : List ℕ} {s : List (ℕ × Finset ℕ)}
    (h : permitted.toFinset.filter (fun c => c ∣ p+1) = D)
    (ih : ∀ X, walk l X = fastWalk s X) (X : Finset ℕ) :
    walk (p::l) X = fastWalk ((p,D)::s) X := by
  simp only [walk, fastWalk, fast_allowed h, ih]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private abbrev skip_step {p : ℕ} {l : List ℕ} {X : Finset ℕ} {A : List (Finset ℕ)}
    (h : allowed p X = false) (ih : walk l X = A) : walk (p::l) X = A := by
  simp only [walk, h, Bool.false_eq_true, ↓reduceIte, List.append_nil, ih]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private abbrev take_step {p : ℕ} {l : List ℕ} {X : Finset ℕ} {A B : List (Finset ℕ)}
    (h : allowed p X = true) (ih : walk l X = A) (jh : walk l (insert p X) = B) :
    walk (p::l) X = A ++ B := by
  simp only [walk, h, ↓reduceIte, ih, jh]
private def f29 : List (ℕ × Finset ℕ) := []
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private abbrev w29 (X : Finset ℕ) : walk s29 X = fastWalk f29 X := rfl
private def d28 : Finset ℕ := {31}
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private abbrev v28 : permitted.toFinset.filter (fun c => c ∣ 991+1) = d28 := by decide +kernel
private def f28 : List (ℕ × Finset ℕ) := (991,d28) :: f29
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private abbrev w28 (X : Finset ℕ) : walk s28 X = fastWalk f28 X := walk_step (p:=991) (D:=d28) (l:=s29) (s:=f29) v28 w29 X
private def d27 : Finset ℕ := {7,61}
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private abbrev v27 : permitted.toFinset.filter (fun c => c ∣ 853+1) = d27 := by decide +kernel
private def f27 : List (ℕ × Finset ℕ) := (853,d27) :: f28
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private abbrev w27 (X : Finset ℕ) : walk s27 X = fastWalk f27 X := walk_step (p:=853) (D:=d27) (l:=s28) (s:=f28) v27 w28 X
private def d26 : Finset ℕ := {103}
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private abbrev v26 : permitted.toFinset.filter (fun c => c ∣ 823+1) = d26 := by decide +kernel
private def f26 : List (ℕ × Finset ℕ) := (823,d26) :: f27
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private abbrev w26 (X : Finset ℕ) : walk s26 X = fastWalk f26 X := walk_step (p:=823) (D:=d26) (l:=s27) (s:=f27) v26 w27 X
private def d25 : Finset ℕ := {379}
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private abbrev v25 : permitted.toFinset.filter (fun c => c ∣ 757+1) = d25 := by decide +kernel
private def f25 : List (ℕ × Finset ℕ) := (757,d25) :: f26
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private abbrev w25 (X : Finset ℕ) : walk s25 X = fastWalk f25 X := walk_step (p:=757) (D:=d25) (l:=s26) (s:=f26) v25 w26 X
private def d24 : Finset ℕ := {5,37}
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private abbrev v24 : permitted.toFinset.filter (fun c => c ∣ 739+1) = d24 := by decide +kernel
private def f24 : List (ℕ × Finset ℕ) := (739,d24) :: f25
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private abbrev w24 (X : Finset ℕ) : walk s24 X = fastWalk f24 X := walk_step (p:=739) (D:=d24) (l:=s25) (s:=f25) v24 w25 X
private def d23 : Finset ℕ := {7,13}
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private abbrev v23 : permitted.toFinset.filter (fun c => c ∣ 727+1) = d23 := by decide +kernel
private def f23 : List (ℕ × Finset ℕ) := (727,d23) :: f24
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private abbrev w23 (X : Finset ℕ) : walk s23 X = fastWalk f23 X := walk_step (p:=727) (D:=d23) (l:=s24) (s:=f24) v23 w24 X
private def d22 : Finset ℕ := {79}
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private abbrev v22 : permitted.toFinset.filter (fun c => c ∣ 631+1) = d22 := by decide +kernel
private def f22 : List (ℕ × Finset ℕ) := (631,d22) :: f23
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private abbrev w22 (X : Finset ℕ) : walk s22 X = fastWalk f22 X := walk_step (p:=631) (D:=d22) (l:=s23) (s:=f23) v22 w23 X
private def d21 : Finset ℕ := {5,31}
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private abbrev v21 : permitted.toFinset.filter (fun c => c ∣ 619+1) = d21 := by decide +kernel
private def f21 : List (ℕ × Finset ℕ) := (619,d21) :: f22
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private abbrev w21 (X : Finset ℕ) : walk s21 X = fastWalk f21 X := walk_step (p:=619) (D:=d21) (l:=s22) (s:=f22) v21 w22 X
private def d20 : Finset ℕ := {19}
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private abbrev v20 : permitted.toFinset.filter (fun c => c ∣ 607+1) = d20 := by decide +kernel
private def f20 : List (ℕ × Finset ℕ) := (607,d20) :: f21
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private abbrev w20 (X : Finset ℕ) : walk s20 X = fastWalk f20 X := walk_step (p:=607) (D:=d20) (l:=s21) (s:=f21) v20 w21 X
private def d19 : Finset ℕ := {61}
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private abbrev v19 : permitted.toFinset.filter (fun c => c ∣ 487+1) = d19 := by decide +kernel
private def f19 : List (ℕ × Finset ℕ) := (487,d19) :: f20
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private abbrev w19 (X : Finset ℕ) : walk s19 X = fastWalk f19 X := walk_step (p:=487) (D:=d19) (l:=s20) (s:=f20) v19 w20 X
private def d18 : Finset ℕ := {7,31}
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private abbrev v18 : permitted.toFinset.filter (fun c => c ∣ 433+1) = d18 := by decide +kernel
private def f18 : List (ℕ × Finset ℕ) := (433,d18) :: f19
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private abbrev w18 (X : Finset ℕ) : walk s18 X = fastWalk f18 X := walk_step (p:=433) (D:=d18) (l:=s19) (s:=f19) v18 w19 X
private def d17 : Finset ℕ := {5,19}
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private abbrev v17 : permitted.toFinset.filter (fun c => c ∣ 379+1) = d17 := by decide +kernel
private def f17 : List (ℕ × Finset ℕ) := (379,d17) :: f18
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private abbrev w17 (X : Finset ℕ) : walk s17 X = fastWalk f17 X := walk_step (p:=379) (D:=d17) (l:=s18) (s:=f18) v17 w18 X
private def d16 : Finset ℕ := {157}
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private abbrev v16 : permitted.toFinset.filter (fun c => c ∣ 313+1) = d16 := by decide +kernel
private def f16 : List (ℕ × Finset ℕ) := (313,d16) :: f17
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private abbrev w16 (X : Finset ℕ) : walk s16 X = fastWalk f16 X := walk_step (p:=313) (D:=d16) (l:=s17) (s:=f17) v16 w17 X
private def d15 : Finset ℕ := {139}
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private abbrev v15 : permitted.toFinset.filter (fun c => c ∣ 277+1) = d15 := by decide +kernel
private def f15 : List (ℕ × Finset ℕ) := (277,d15) :: f16
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private abbrev w15 (X : Finset ℕ) : walk s15 X = fastWalk f15 X := walk_step (p:=277) (D:=d15) (l:=s16) (s:=f16) v15 w16 X
private def d14 : Finset ℕ := {7}
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private abbrev v14 : permitted.toFinset.filter (fun c => c ∣ 223+1) = d14 := by decide +kernel
private def f14 : List (ℕ × Finset ℕ) := (223,d14) :: f15
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private abbrev w14 (X : Finset ℕ) : walk s14 X = fastWalk f14 X := walk_step (p:=223) (D:=d14) (l:=s15) (s:=f15) v14 w15 X
private def d13 : Finset ℕ := {7,13}
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private abbrev v13 : permitted.toFinset.filter (fun c => c ∣ 181+1) = d13 := by decide +kernel
private def f13 : List (ℕ × Finset ℕ) := (181,d13) :: f14
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private abbrev w13 (X : Finset ℕ) : walk s13 X = fastWalk f13 X := walk_step (p:=181) (D:=d13) (l:=s14) (s:=f14) v13 w14 X
private def d12 : Finset ℕ := {79}
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private abbrev v12 : permitted.toFinset.filter (fun c => c ∣ 157+1) = d12 := by decide +kernel
private def f12 : List (ℕ × Finset ℕ) := (157,d12) :: f13
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private abbrev w12 (X : Finset ℕ) : walk s12 X = fastWalk f12 X := walk_step (p:=157) (D:=d12) (l:=s13) (s:=f13) v12 w13 X
private def d11 : Finset ℕ := {19}
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private abbrev v11 : permitted.toFinset.filter (fun c => c ∣ 151+1) = d11 := by decide +kernel
private def f11 : List (ℕ × Finset ℕ) := (151,d11) :: f12
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private abbrev w11 (X : Finset ℕ) : walk s11 X = fastWalk f11 X := walk_step (p:=151) (D:=d11) (l:=s12) (s:=f12) v11 w12 X
private def d10 : Finset ℕ := {5,7}
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private abbrev v10 : permitted.toFinset.filter (fun c => c ∣ 139+1) = d10 := by decide +kernel
private def f10 : List (ℕ × Finset ℕ) := (139,d10) :: f11
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private abbrev w10 (X : Finset ℕ) : walk s10 X = fastWalk f10 X := walk_step (p:=139) (D:=d10) (l:=s11) (s:=f11) v10 w11 X
private def d9 : Finset ℕ := ∅
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private abbrev v9 : permitted.toFinset.filter (fun c => c ∣ 127+1) = d9 := by decide +kernel
private def f9 : List (ℕ × Finset ℕ) := (127,d9) :: f10
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private abbrev w9 (X : Finset ℕ) : walk s9 X = fastWalk f9 X := walk_step (p:=127) (D:=d9) (l:=s10) (s:=f10) v9 w10 X
private def d8 : Finset ℕ := {13}
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private abbrev v8 : permitted.toFinset.filter (fun c => c ∣ 103+1) = d8 := by decide +kernel
private def f8 : List (ℕ × Finset ℕ) := (103,d8) :: f9
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private abbrev w8 (X : Finset ℕ) : walk s8 X = fastWalk f8 X := walk_step (p:=103) (D:=d8) (l:=s9) (s:=f9) v8 w9 X
private def d7 : Finset ℕ := {5}
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private abbrev v7 : permitted.toFinset.filter (fun c => c ∣ 79+1) = d7 := by decide +kernel
private def f7 : List (ℕ × Finset ℕ) := (79,d7) :: f8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private abbrev w7 (X : Finset ℕ) : walk s7 X = fastWalk f7 X := walk_step (p:=79) (D:=d7) (l:=s8) (s:=f8) v7 w8 X
private def d6 : Finset ℕ := {37}
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private abbrev v6 : permitted.toFinset.filter (fun c => c ∣ 73+1) = d6 := by decide +kernel
private def f6 : List (ℕ × Finset ℕ) := (73,d6) :: f7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private abbrev w6 (X : Finset ℕ) : walk s6 X = fastWalk f6 X := walk_step (p:=73) (D:=d6) (l:=s7) (s:=f7) v6 w7 X
private def d5 : Finset ℕ := {31}
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private abbrev v5 : permitted.toFinset.filter (fun c => c ∣ 61+1) = d5 := by decide +kernel
private def f5 : List (ℕ × Finset ℕ) := (61,d5) :: f6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private abbrev w5 (X : Finset ℕ) : walk s5 X = fastWalk f5 X := walk_step (p:=61) (D:=d5) (l:=s6) (s:=f6) v5 w6 X
private def d4 : Finset ℕ := {19}
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private abbrev v4 : permitted.toFinset.filter (fun c => c ∣ 37+1) = d4 := by decide +kernel
private def f4 : List (ℕ × Finset ℕ) := (37,d4) :: f5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private abbrev w4 (X : Finset ℕ) : walk s4 X = fastWalk f4 X := walk_step (p:=37) (D:=d4) (l:=s5) (s:=f5) v4 w5 X
private def d3 : Finset ℕ := ∅
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private abbrev v3 : permitted.toFinset.filter (fun c => c ∣ 31+1) = d3 := by decide +kernel
private def f3 : List (ℕ × Finset ℕ) := (31,d3) :: f4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private abbrev w3 (X : Finset ℕ) : walk s3 X = fastWalk f3 X := walk_step (p:=31) (D:=d3) (l:=s4) (s:=f4) v3 w4 X
private def d2 : Finset ℕ := {5}
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private abbrev v2 : permitted.toFinset.filter (fun c => c ∣ 19+1) = d2 := by decide +kernel
private def f2 : List (ℕ × Finset ℕ) := (19,d2) :: f3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private abbrev w2 (X : Finset ℕ) : walk s2 X = fastWalk f2 X := walk_step (p:=19) (D:=d2) (l:=s3) (s:=f3) v2 w3 X
private def d1 : Finset ℕ := {7}
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private abbrev v1 : permitted.toFinset.filter (fun c => c ∣ 13+1) = d1 := by decide +kernel
private def f1 : List (ℕ × Finset ℕ) := (13,d1) :: f2
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private abbrev w1 (X : Finset ℕ) : walk s1 X = fastWalk f1 X := walk_step (p:=13) (D:=d1) (l:=s2) (s:=f2) v1 w2 X
private def d0 : Finset ℕ := ∅
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private abbrev v0 : permitted.toFinset.filter (fun c => c ∣ 7+1) = d0 := by decide +kernel
private def f0 : List (ℕ × Finset ℕ) := (7,d0) :: f1
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private abbrev w0 (X : Finset ℕ) : walk s0 X = fastWalk f0 X := walk_step (p:=7) (D:=d0) (l:=s1) (s:=f1) v0 w1 X
private def a4 : List (Finset ℕ) := [{3,5},{3,5,127},{3,5,79},{3,5,79,631},{3,5,79,157},{3,5,79,157,313},{3,5,79,127},{3,5,79,127,631},{3,5,79,127,157},{3,5,79,127,157,313}]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private abbrev p4 : walk s4 x0 = a4 :=
  (w4 x0).trans (by decide +kernel)
private def x1 : Finset ℕ := insert 31 x0
private def a7 : List (Finset ℕ) := [{3,5,31},{3,5,31,991},{3,5,31,619},{3,5,31,127},{3,5,31,127,991},{3,5,31,127,619},{3,5,31,79},{3,5,31,79,991},{3,5,31,79,631},{3,5,31,79,631,991},{3,5,31,79,157},{3,5,31,79,157,991},{3,5,31,79,157,313},{3,5,31,79,157,313,991},{3,5,31,79,127},{3,5,31,79,127,991},{3,5,31,79,127,631},{3,5,31,79,127,631,991},{3,5,31,79,127,157},{3,5,31,79,127,157,991},{3,5,31,79,127,157,313},{3,5,31,79,127,157,313,991}]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private abbrev p7 : walk s6 x1 = a7 :=
  (w6 x1).trans (by decide +kernel)
private def x2 : Finset ℕ := insert 61 x1
private def a8 : List (Finset ℕ) := [{3,5,31,61},{3,5,31,61,487},{3,5,31,61,127},{3,5,31,61,127,487},{3,5,31,61,79},{3,5,31,61,79,631},{3,5,31,61,79,487},{3,5,31,61,79,487,631},{3,5,31,61,79,157},{3,5,31,61,79,157,487},{3,5,31,61,79,157,313},{3,5,31,61,79,157,313,487},{3,5,31,61,79,127},{3,5,31,61,79,127,631},{3,5,31,61,79,127,487},{3,5,31,61,79,127,487,631},{3,5,31,61,79,127,157},{3,5,31,61,79,127,157,487},{3,5,31,61,79,127,157,313},{3,5,31,61,79,127,157,313,487}]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private abbrev p8 : walk s6 x2 = a8 :=
  (w6 x2).trans (by decide +kernel)
private def a6 := a7 ++ a8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private abbrev p6 : walk s5 x1 = a6 :=
  take_step (p:=61) (l:=s6) (X:=x1) ((fast_allowed v5 x1).trans (by decide +kernel)) p7 p8
private def a5 := a6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private abbrev p5 : walk s4 x1 = a5 :=
  skip_step (p:=37) (l:=s5) (X:=x1) ((fast_allowed v4 x1).trans (by decide +kernel)) p6
private def a3 := a4 ++ a5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private abbrev p3 : walk s3 x0 = a3 :=
  take_step (p:=31) (l:=s4) (X:=x0) ((fast_allowed v3 x0).trans (by decide +kernel)) p4 p5
private def x3 : Finset ℕ := insert 19 x0
private def a10 : List (Finset ℕ) := [{3,5,19},{3,5,19,607},{3,5,19,151},{3,5,19,127},{3,5,19,127,607},{3,5,19,127,151},{3,5,19,37},{3,5,19,37,127},{3,5,19,37,73},{3,5,19,37,73,127}]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private abbrev p10 : walk s4 x3 = a10 :=
  (w4 x3).trans (by decide +kernel)
private def x4 : Finset ℕ := insert 31 x3
private def a12 : List (Finset ℕ) := [{3,5,19,31},{3,5,19,31,991},{3,5,19,31,607},{3,5,19,31,607,991},{3,5,19,31,151},{3,5,19,31,151,991},{3,5,19,31,127},{3,5,19,31,127,991},{3,5,19,31,127,607},{3,5,19,31,127,607,991},{3,5,19,31,127,151},{3,5,19,31,127,151,991},{3,5,19,31,61},{3,5,19,31,61,607},{3,5,19,31,61,487},{3,5,19,31,61,487,607},{3,5,19,31,61,151},{3,5,19,31,61,151,487},{3,5,19,31,61,127},{3,5,19,31,61,127,607},{3,5,19,31,61,127,487},{3,5,19,31,61,127,487,607},{3,5,19,31,61,127,151},{3,5,19,31,61,127,151,487}]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private abbrev p12 : walk s5 x4 = a12 :=
  (w5 x4).trans (by decide +kernel)
private def x5 : Finset ℕ := insert 37 x4
private def a13 : List (Finset ℕ) := [{3,5,19,31,37},{3,5,19,31,37,991},{3,5,19,31,37,127},{3,5,19,31,37,127,991},{3,5,19,31,37,73},{3,5,19,31,37,73,991},{3,5,19,31,37,73,127},{3,5,19,31,37,73,127,991},{3,5,19,31,37,61},{3,5,19,31,37,61,487},{3,5,19,31,37,61,127},{3,5,19,31,37,61,127,487},{3,5,19,31,37,61,73},{3,5,19,31,37,61,73,487},{3,5,19,31,37,61,73,127},{3,5,19,31,37,61,73,127,487}]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private abbrev p13 : walk s5 x5 = a13 :=
  (w5 x5).trans (by decide +kernel)
private def a11 := a12 ++ a13
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private abbrev p11 : walk s4 x4 = a11 :=
  take_step (p:=37) (l:=s5) (X:=x4) ((fast_allowed v4 x4).trans (by decide +kernel)) p12 p13
private def a9 := a10 ++ a11
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private abbrev p9 : walk s3 x3 = a9 :=
  take_step (p:=31) (l:=s4) (X:=x3) ((fast_allowed v3 x3).trans (by decide +kernel)) p10 p11
private def a2 := a3 ++ a9
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private abbrev p2 : walk s2 x0 = a2 :=
  take_step (p:=19) (l:=s3) (X:=x0) ((fast_allowed v2 x0).trans (by decide +kernel)) p3 p9
private def a1 := a2
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private abbrev p1 : walk s1 x0 = a1 :=
  skip_step (p:=13) (l:=s2) (X:=x0) ((fast_allowed v1 x0).trans (by decide +kernel)) p2
private def x6 : Finset ℕ := insert 7 x0
private def a17 : List (Finset ℕ) := [{3,5,7},{3,5,7,223},{3,5,7,139},{3,5,7,139,277},{3,5,7,127},{3,5,7,127,223},{3,5,7,127,139},{3,5,7,127,139,277},{3,5,7,79},{3,5,7,79,631},{3,5,7,79,223},{3,5,7,79,223,631},{3,5,7,79,157},{3,5,7,79,157,313},{3,5,7,79,157,223},{3,5,7,79,157,223,313},{3,5,7,79,127},{3,5,7,79,127,631},{3,5,7,79,127,223},{3,5,7,79,127,223,631},{3,5,7,79,127,157},{3,5,7,79,127,157,313},{3,5,7,79,127,157,223},{3,5,7,79,127,157,223,313}]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private abbrev p17 : walk s4 x6 = a17 :=
  (w4 x6).trans (by decide +kernel)
private def x7 : Finset ℕ := insert 31 x6
private def a22 : List (Finset ℕ) := [{3,5,7,31},{3,5,7,31,991},{3,5,7,31,619},{3,5,7,31,433},{3,5,7,31,223},{3,5,7,31,223,991},{3,5,7,31,223,619},{3,5,7,31,139},{3,5,7,31,139,991},{3,5,7,31,139,277},{3,5,7,31,139,277,991},{3,5,7,31,127},{3,5,7,31,127,991},{3,5,7,31,127,619},{3,5,7,31,127,433},{3,5,7,31,127,223},{3,5,7,31,127,223,991},{3,5,7,31,127,223,619},{3,5,7,31,127,139},{3,5,7,31,127,139,991},{3,5,7,31,127,139,277},{3,5,7,31,127,139,277,991}]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private abbrev p22 : walk s8 x7 = a22 :=
  (w8 x7).trans (by decide +kernel)
private def x8 : Finset ℕ := insert 79 x7
private def a25 : List (Finset ℕ) := [{3,5,7,31,79},{3,5,7,31,79,991},{3,5,7,31,79,631},{3,5,7,31,79,631,991},{3,5,7,31,79,433},{3,5,7,31,79,433,631},{3,5,7,31,79,223},{3,5,7,31,79,223,991},{3,5,7,31,79,223,631},{3,5,7,31,79,223,631,991},{3,5,7,31,79,157},{3,5,7,31,79,157,991},{3,5,7,31,79,157,433},{3,5,7,31,79,157,313},{3,5,7,31,79,157,313,991},{3,5,7,31,79,157,313,433},{3,5,7,31,79,157,223},{3,5,7,31,79,157,223,991},{3,5,7,31,79,157,223,313},{3,5,7,31,79,157,223,313,991}]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private abbrev p25 : walk s10 x8 = a25 :=
  (w10 x8).trans (by decide +kernel)
private def x9 : Finset ℕ := insert 127 x8
private def a26 : List (Finset ℕ) := [{3,5,7,31,79,127},{3,5,7,31,79,127,991},{3,5,7,31,79,127,631},{3,5,7,31,79,127,631,991},{3,5,7,31,79,127,433},{3,5,7,31,79,127,433,631},{3,5,7,31,79,127,223},{3,5,7,31,79,127,223,991},{3,5,7,31,79,127,223,631},{3,5,7,31,79,127,223,631,991},{3,5,7,31,79,127,157},{3,5,7,31,79,127,157,991},{3,5,7,31,79,127,157,433},{3,5,7,31,79,127,157,313},{3,5,7,31,79,127,157,313,991},{3,5,7,31,79,127,157,313,433},{3,5,7,31,79,127,157,223},{3,5,7,31,79,127,157,223,991},{3,5,7,31,79,127,157,223,313},{3,5,7,31,79,127,157,223,313,991}]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private abbrev p26 : walk s10 x9 = a26 :=
  (w10 x9).trans (by decide +kernel)
private def a24 := a25 ++ a26
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private abbrev p24 : walk s9 x8 = a24 :=
  take_step (p:=127) (l:=s10) (X:=x8) ((fast_allowed v9 x8).trans (by decide +kernel)) p25 p26
private def a23 := a24
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private abbrev p23 : walk s8 x8 = a23 :=
  skip_step (p:=103) (l:=s9) (X:=x8) ((fast_allowed v8 x8).trans (by decide +kernel)) p24
private def a21 := a22 ++ a23
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private abbrev p21 : walk s7 x7 = a21 :=
  take_step (p:=79) (l:=s8) (X:=x7) ((fast_allowed v7 x7).trans (by decide +kernel)) p22 p23
private def a20 := a21
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private abbrev p20 : walk s6 x7 = a20 :=
  skip_step (p:=73) (l:=s7) (X:=x7) ((fast_allowed v6 x7).trans (by decide +kernel)) p21
private def x10 : Finset ℕ := insert 61 x7
private def a29 : List (Finset ℕ) := [{3,5,7,31,61},{3,5,7,31,61,853},{3,5,7,31,61,487},{3,5,7,31,61,223},{3,5,7,31,61,223,487},{3,5,7,31,61,139},{3,5,7,31,61,139,487},{3,5,7,31,61,139,277},{3,5,7,31,61,139,277,487},{3,5,7,31,61,127},{3,5,7,31,61,127,853},{3,5,7,31,61,127,487},{3,5,7,31,61,127,223},{3,5,7,31,61,127,223,487},{3,5,7,31,61,127,139},{3,5,7,31,61,127,139,487},{3,5,7,31,61,127,139,277},{3,5,7,31,61,127,139,277,487}]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private abbrev p29 : walk s8 x10 = a29 :=
  (w8 x10).trans (by decide +kernel)
private def x11 : Finset ℕ := insert 79 x10
private def a32 : List (Finset ℕ) := [{3,5,7,31,61,79},{3,5,7,31,61,79,853},{3,5,7,31,61,79,631},{3,5,7,31,61,79,631,853},{3,5,7,31,61,79,487},{3,5,7,31,61,79,487,631},{3,5,7,31,61,79,223},{3,5,7,31,61,79,223,631},{3,5,7,31,61,79,223,487},{3,5,7,31,61,79,223,487,631},{3,5,7,31,61,79,157},{3,5,7,31,61,79,157,853},{3,5,7,31,61,79,157,487},{3,5,7,31,61,79,157,313},{3,5,7,31,61,79,157,313,853},{3,5,7,31,61,79,157,313,487},{3,5,7,31,61,79,157,223},{3,5,7,31,61,79,157,223,487},{3,5,7,31,61,79,157,223,313},{3,5,7,31,61,79,157,223,313,487}]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private abbrev p32 : walk s10 x11 = a32 :=
  (w10 x11).trans (by decide +kernel)
private def x12 : Finset ℕ := insert 127 x11
private def a33 : List (Finset ℕ) := [{3,5,7,31,61,79,127},{3,5,7,31,61,79,127,853},{3,5,7,31,61,79,127,631},{3,5,7,31,61,79,127,631,853},{3,5,7,31,61,79,127,487},{3,5,7,31,61,79,127,487,631},{3,5,7,31,61,79,127,223},{3,5,7,31,61,79,127,223,631},{3,5,7,31,61,79,127,223,487},{3,5,7,31,61,79,127,223,487,631},{3,5,7,31,61,79,127,157},{3,5,7,31,61,79,127,157,853},{3,5,7,31,61,79,127,157,487},{3,5,7,31,61,79,127,157,313},{3,5,7,31,61,79,127,157,313,853},{3,5,7,31,61,79,127,157,313,487},{3,5,7,31,61,79,127,157,223},{3,5,7,31,61,79,127,157,223,487},{3,5,7,31,61,79,127,157,223,313},{3,5,7,31,61,79,127,157,223,313,487}]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private abbrev p33 : walk s10 x12 = a33 :=
  (w10 x12).trans (by decide +kernel)
private def a31 := a32 ++ a33
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private abbrev p31 : walk s9 x11 = a31 :=
  take_step (p:=127) (l:=s10) (X:=x11) ((fast_allowed v9 x11).trans (by decide +kernel)) p32 p33
private def a30 := a31
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private abbrev p30 : walk s8 x11 = a30 :=
  skip_step (p:=103) (l:=s9) (X:=x11) ((fast_allowed v8 x11).trans (by decide +kernel)) p31
private def a28 := a29 ++ a30
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private abbrev p28 : walk s7 x10 = a28 :=
  take_step (p:=79) (l:=s8) (X:=x10) ((fast_allowed v7 x10).trans (by decide +kernel)) p29 p30
private def a27 := a28
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private abbrev p27 : walk s6 x10 = a27 :=
  skip_step (p:=73) (l:=s7) (X:=x10) ((fast_allowed v6 x10).trans (by decide +kernel)) p28
private def a19 := a20 ++ a27
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private abbrev p19 : walk s5 x7 = a19 :=
  take_step (p:=61) (l:=s6) (X:=x7) ((fast_allowed v5 x7).trans (by decide +kernel)) p20 p27
private def a18 := a19
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private abbrev p18 : walk s4 x7 = a18 :=
  skip_step (p:=37) (l:=s5) (X:=x7) ((fast_allowed v4 x7).trans (by decide +kernel)) p19
private def a16 := a17 ++ a18
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private abbrev p16 : walk s3 x6 = a16 :=
  take_step (p:=31) (l:=s4) (X:=x6) ((fast_allowed v3 x6).trans (by decide +kernel)) p17 p18
private def x13 : Finset ℕ := insert 19 x6
private def a35 : List (Finset ℕ) := [{3,5,7,19},{3,5,7,19,607},{3,5,7,19,223},{3,5,7,19,223,607},{3,5,7,19,151},{3,5,7,19,151,223},{3,5,7,19,127},{3,5,7,19,127,607},{3,5,7,19,127,223},{3,5,7,19,127,223,607},{3,5,7,19,127,151},{3,5,7,19,127,151,223},{3,5,7,19,37},{3,5,7,19,37,223},{3,5,7,19,37,127},{3,5,7,19,37,127,223},{3,5,7,19,37,73},{3,5,7,19,37,73,223},{3,5,7,19,37,73,127},{3,5,7,19,37,73,127,223}]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private abbrev p35 : walk s4 x13 = a35 :=
  (w4 x13).trans (by decide +kernel)
private def x14 : Finset ℕ := insert 31 x13
private def a42 : List (Finset ℕ) := [{3,5,7,19,31},{3,5,7,19,31,991},{3,5,7,19,31,607},{3,5,7,19,31,607,991},{3,5,7,19,31,433},{3,5,7,19,31,433,607},{3,5,7,19,31,223},{3,5,7,19,31,223,991},{3,5,7,19,31,223,607},{3,5,7,19,31,223,607,991},{3,5,7,19,31,151},{3,5,7,19,31,151,991},{3,5,7,19,31,151,433},{3,5,7,19,31,151,223},{3,5,7,19,31,151,223,991}]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private abbrev p42 : walk s10 x14 = a42 :=
  (w10 x14).trans (by decide +kernel)
private def x15 : Finset ℕ := insert 127 x14
private def a43 : List (Finset ℕ) := [{3,5,7,19,31,127},{3,5,7,19,31,127,991},{3,5,7,19,31,127,607},{3,5,7,19,31,127,607,991},{3,5,7,19,31,127,433},{3,5,7,19,31,127,433,607},{3,5,7,19,31,127,223},{3,5,7,19,31,127,223,991},{3,5,7,19,31,127,223,607},{3,5,7,19,31,127,223,607,991},{3,5,7,19,31,127,151},{3,5,7,19,31,127,151,991},{3,5,7,19,31,127,151,433},{3,5,7,19,31,127,151,223},{3,5,7,19,31,127,151,223,991}]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private abbrev p43 : walk s10 x15 = a43 :=
  (w10 x15).trans (by decide +kernel)
private def a41 := a42 ++ a43
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private abbrev p41 : walk s9 x14 = a41 :=
  take_step (p:=127) (l:=s10) (X:=x14) ((fast_allowed v9 x14).trans (by decide +kernel)) p42 p43
private def a40 := a41
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private abbrev p40 : walk s8 x14 = a40 :=
  skip_step (p:=103) (l:=s9) (X:=x14) ((fast_allowed v8 x14).trans (by decide +kernel)) p41
private def a39 := a40
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private abbrev p39 : walk s7 x14 = a39 :=
  skip_step (p:=79) (l:=s8) (X:=x14) ((fast_allowed v7 x14).trans (by decide +kernel)) p40
private def a38 := a39
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private abbrev p38 : walk s6 x14 = a38 :=
  skip_step (p:=73) (l:=s7) (X:=x14) ((fast_allowed v6 x14).trans (by decide +kernel)) p39
private def x16 : Finset ℕ := insert 61 x14
private def a48 : List (Finset ℕ) := [{3,5,7,19,31,61},{3,5,7,19,31,61,853},{3,5,7,19,31,61,607},{3,5,7,19,31,61,607,853},{3,5,7,19,31,61,487},{3,5,7,19,31,61,487,607},{3,5,7,19,31,61,223},{3,5,7,19,31,61,223,607},{3,5,7,19,31,61,223,487},{3,5,7,19,31,61,223,487,607},{3,5,7,19,31,61,151},{3,5,7,19,31,61,151,853},{3,5,7,19,31,61,151,487},{3,5,7,19,31,61,151,223},{3,5,7,19,31,61,151,223,487}]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private abbrev p48 : walk s10 x16 = a48 :=
  (w10 x16).trans (by decide +kernel)
private def x17 : Finset ℕ := insert 127 x16
private def a49 : List (Finset ℕ) := [{3,5,7,19,31,61,127},{3,5,7,19,31,61,127,853},{3,5,7,19,31,61,127,607},{3,5,7,19,31,61,127,607,853},{3,5,7,19,31,61,127,487},{3,5,7,19,31,61,127,487,607},{3,5,7,19,31,61,127,223},{3,5,7,19,31,61,127,223,607},{3,5,7,19,31,61,127,223,487},{3,5,7,19,31,61,127,223,487,607},{3,5,7,19,31,61,127,151},{3,5,7,19,31,61,127,151,853},{3,5,7,19,31,61,127,151,487},{3,5,7,19,31,61,127,151,223},{3,5,7,19,31,61,127,151,223,487}]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private abbrev p49 : walk s10 x17 = a49 :=
  (w10 x17).trans (by decide +kernel)
private def a47 := a48 ++ a49
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private abbrev p47 : walk s9 x16 = a47 :=
  take_step (p:=127) (l:=s10) (X:=x16) ((fast_allowed v9 x16).trans (by decide +kernel)) p48 p49
private def a46 := a47
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private abbrev p46 : walk s8 x16 = a46 :=
  skip_step (p:=103) (l:=s9) (X:=x16) ((fast_allowed v8 x16).trans (by decide +kernel)) p47
private def a45 := a46
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private abbrev p45 : walk s7 x16 = a45 :=
  skip_step (p:=79) (l:=s8) (X:=x16) ((fast_allowed v7 x16).trans (by decide +kernel)) p46
private def a44 := a45
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private abbrev p44 : walk s6 x16 = a44 :=
  skip_step (p:=73) (l:=s7) (X:=x16) ((fast_allowed v6 x16).trans (by decide +kernel)) p45
private def a37 := a38 ++ a44
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private abbrev p37 : walk s5 x14 = a37 :=
  take_step (p:=61) (l:=s6) (X:=x14) ((fast_allowed v5 x14).trans (by decide +kernel)) p38 p44
private def x18 : Finset ℕ := insert 37 x14
private def a51 : List (Finset ℕ) := [{3,5,7,19,31,37},{3,5,7,19,31,37,991},{3,5,7,19,31,37,433},{3,5,7,19,31,37,223},{3,5,7,19,31,37,223,991},{3,5,7,19,31,37,127},{3,5,7,19,31,37,127,991},{3,5,7,19,31,37,127,433},{3,5,7,19,31,37,127,223},{3,5,7,19,31,37,127,223,991},{3,5,7,19,31,37,73},{3,5,7,19,31,37,73,991},{3,5,7,19,31,37,73,433},{3,5,7,19,31,37,73,223},{3,5,7,19,31,37,73,223,991},{3,5,7,19,31,37,73,127},{3,5,7,19,31,37,73,127,991},{3,5,7,19,31,37,73,127,433},{3,5,7,19,31,37,73,127,223},{3,5,7,19,31,37,73,127,223,991}]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private abbrev p51 : walk s6 x18 = a51 :=
  (w6 x18).trans (by decide +kernel)
private def x19 : Finset ℕ := insert 61 x18
private def a52 : List (Finset ℕ) := [{3,5,7,19,31,37,61},{3,5,7,19,31,37,61,853},{3,5,7,19,31,37,61,487},{3,5,7,19,31,37,61,223},{3,5,7,19,31,37,61,223,487},{3,5,7,19,31,37,61,127},{3,5,7,19,31,37,61,127,853},{3,5,7,19,31,37,61,127,487},{3,5,7,19,31,37,61,127,223},{3,5,7,19,31,37,61,127,223,487},{3,5,7,19,31,37,61,73},{3,5,7,19,31,37,61,73,853},{3,5,7,19,31,37,61,73,487},{3,5,7,19,31,37,61,73,223},{3,5,7,19,31,37,61,73,223,487},{3,5,7,19,31,37,61,73,127},{3,5,7,19,31,37,61,73,127,853},{3,5,7,19,31,37,61,73,127,487},{3,5,7,19,31,37,61,73,127,223},{3,5,7,19,31,37,61,73,127,223,487}]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private abbrev p52 : walk s6 x19 = a52 :=
  (w6 x19).trans (by decide +kernel)
private def a50 := a51 ++ a52
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private abbrev p50 : walk s5 x18 = a50 :=
  take_step (p:=61) (l:=s6) (X:=x18) ((fast_allowed v5 x18).trans (by decide +kernel)) p51 p52
private def a36 := a37 ++ a50
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private abbrev p36 : walk s4 x14 = a36 :=
  take_step (p:=37) (l:=s5) (X:=x14) ((fast_allowed v4 x14).trans (by decide +kernel)) p37 p50
private def a34 := a35 ++ a36
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private abbrev p34 : walk s3 x13 = a34 :=
  take_step (p:=31) (l:=s4) (X:=x13) ((fast_allowed v3 x13).trans (by decide +kernel)) p35 p36
private def a15 := a16 ++ a34
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private abbrev p15 : walk s2 x6 = a15 :=
  take_step (p:=19) (l:=s3) (X:=x6) ((fast_allowed v2 x6).trans (by decide +kernel)) p16 p34
private def x20 : Finset ℕ := insert 13 x6
private def a59 : List (Finset ℕ) := [{3,5,7,13},{3,5,7,13,127},{3,5,7,13,103},{3,5,7,13,103,823},{3,5,7,13,103,127},{3,5,7,13,103,127,823}]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private abbrev p59 : walk s8 x20 = a59 :=
  (w8 x20).trans (by decide +kernel)
private def x21 : Finset ℕ := insert 79 x20
private def a60 : List (Finset ℕ) := [{3,5,7,13,79},{3,5,7,13,79,631},{3,5,7,13,79,157},{3,5,7,13,79,157,313},{3,5,7,13,79,127},{3,5,7,13,79,127,631},{3,5,7,13,79,127,157},{3,5,7,13,79,127,157,313},{3,5,7,13,79,103},{3,5,7,13,79,103,823},{3,5,7,13,79,103,631},{3,5,7,13,79,103,631,823},{3,5,7,13,79,103,157},{3,5,7,13,79,103,157,823},{3,5,7,13,79,103,157,313},{3,5,7,13,79,103,157,313,823},{3,5,7,13,79,103,127},{3,5,7,13,79,103,127,823},{3,5,7,13,79,103,127,631},{3,5,7,13,79,103,127,631,823},{3,5,7,13,79,103,127,157},{3,5,7,13,79,103,127,157,823},{3,5,7,13,79,103,127,157,313},{3,5,7,13,79,103,127,157,313,823}]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private abbrev p60 : walk s8 x21 = a60 :=
  (w8 x21).trans (by decide +kernel)
private def a58 := a59 ++ a60
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private abbrev p58 : walk s7 x20 = a58 :=
  take_step (p:=79) (l:=s8) (X:=x20) ((fast_allowed v7 x20).trans (by decide +kernel)) p59 p60
private def a57 := a58
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private abbrev p57 : walk s6 x20 = a57 :=
  skip_step (p:=73) (l:=s7) (X:=x20) ((fast_allowed v6 x20).trans (by decide +kernel)) p58
private def a56 := a57
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private abbrev p56 : walk s5 x20 = a56 :=
  skip_step (p:=61) (l:=s6) (X:=x20) ((fast_allowed v5 x20).trans (by decide +kernel)) p57
private def a55 := a56
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private abbrev p55 : walk s4 x20 = a55 :=
  skip_step (p:=37) (l:=s5) (X:=x20) ((fast_allowed v4 x20).trans (by decide +kernel)) p56
private def x22 : Finset ℕ := insert 31 x20
private def a65 : List (Finset ℕ) := [{3,5,7,13,31},{3,5,7,13,31,991},{3,5,7,13,31,619},{3,5,7,13,31,127},{3,5,7,13,31,127,991},{3,5,7,13,31,127,619},{3,5,7,13,31,103},{3,5,7,13,31,103,991},{3,5,7,13,31,103,823},{3,5,7,13,31,103,823,991},{3,5,7,13,31,103,619},{3,5,7,13,31,103,619,823},{3,5,7,13,31,103,127},{3,5,7,13,31,103,127,991},{3,5,7,13,31,103,127,823},{3,5,7,13,31,103,127,823,991},{3,5,7,13,31,103,127,619},{3,5,7,13,31,103,127,619,823}]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private abbrev p65 : walk s8 x22 = a65 :=
  (w8 x22).trans (by decide +kernel)
private def x23 : Finset ℕ := insert 79 x22
private def a67 : List (Finset ℕ) := [{3,5,7,13,31,79},{3,5,7,13,31,79,991},{3,5,7,13,31,79,631},{3,5,7,13,31,79,631,991},{3,5,7,13,31,79,157},{3,5,7,13,31,79,157,991},{3,5,7,13,31,79,157,313},{3,5,7,13,31,79,157,313,991},{3,5,7,13,31,79,127},{3,5,7,13,31,79,127,991},{3,5,7,13,31,79,127,631},{3,5,7,13,31,79,127,631,991},{3,5,7,13,31,79,127,157},{3,5,7,13,31,79,127,157,991},{3,5,7,13,31,79,127,157,313},{3,5,7,13,31,79,127,157,313,991}]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private abbrev p67 : walk s9 x23 = a67 :=
  (w9 x23).trans (by decide +kernel)
private def x24 : Finset ℕ := insert 103 x23
private def a69 : List (Finset ℕ) := [{3,5,7,13,31,79,103},{3,5,7,13,31,79,103,991},{3,5,7,13,31,79,103,823},{3,5,7,13,31,79,103,823,991},{3,5,7,13,31,79,103,631},{3,5,7,13,31,79,103,631,991},{3,5,7,13,31,79,103,631,823},{3,5,7,13,31,79,103,631,823,991},{3,5,7,13,31,79,103,157},{3,5,7,13,31,79,103,157,991},{3,5,7,13,31,79,103,157,823},{3,5,7,13,31,79,103,157,823,991},{3,5,7,13,31,79,103,157,313},{3,5,7,13,31,79,103,157,313,991},{3,5,7,13,31,79,103,157,313,823},{3,5,7,13,31,79,103,157,313,823,991}]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private abbrev p69 : walk s10 x24 = a69 :=
  (w10 x24).trans (by decide +kernel)
private def x25 : Finset ℕ := insert 127 x24
private def a70 : List (Finset ℕ) := [{3,5,7,13,31,79,103,127},{3,5,7,13,31,79,103,127,991},{3,5,7,13,31,79,103,127,823},{3,5,7,13,31,79,103,127,823,991},{3,5,7,13,31,79,103,127,631},{3,5,7,13,31,79,103,127,631,991},{3,5,7,13,31,79,103,127,631,823},{3,5,7,13,31,79,103,127,631,823,991},{3,5,7,13,31,79,103,127,157},{3,5,7,13,31,79,103,127,157,991},{3,5,7,13,31,79,103,127,157,823},{3,5,7,13,31,79,103,127,157,823,991},{3,5,7,13,31,79,103,127,157,313},{3,5,7,13,31,79,103,127,157,313,991},{3,5,7,13,31,79,103,127,157,313,823},{3,5,7,13,31,79,103,127,157,313,823,991}]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private abbrev p70 : walk s10 x25 = a70 :=
  (w10 x25).trans (by decide +kernel)
private def a68 := a69 ++ a70
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private abbrev p68 : walk s9 x24 = a68 :=
  take_step (p:=127) (l:=s10) (X:=x24) ((fast_allowed v9 x24).trans (by decide +kernel)) p69 p70
private def a66 := a67 ++ a68
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private abbrev p66 : walk s8 x23 = a66 :=
  take_step (p:=103) (l:=s9) (X:=x23) ((fast_allowed v8 x23).trans (by decide +kernel)) p67 p68
private def a64 := a65 ++ a66
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private abbrev p64 : walk s7 x22 = a64 :=
  take_step (p:=79) (l:=s8) (X:=x22) ((fast_allowed v7 x22).trans (by decide +kernel)) p65 p66
private def a63 := a64
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private abbrev p63 : walk s6 x22 = a63 :=
  skip_step (p:=73) (l:=s7) (X:=x22) ((fast_allowed v6 x22).trans (by decide +kernel)) p64
private def x26 : Finset ℕ := insert 61 x22
private def a73 : List (Finset ℕ) := [{3,5,7,13,31,61},{3,5,7,13,31,61,487},{3,5,7,13,31,61,127},{3,5,7,13,31,61,127,487},{3,5,7,13,31,61,103},{3,5,7,13,31,61,103,823},{3,5,7,13,31,61,103,487},{3,5,7,13,31,61,103,487,823},{3,5,7,13,31,61,103,127},{3,5,7,13,31,61,103,127,823},{3,5,7,13,31,61,103,127,487},{3,5,7,13,31,61,103,127,487,823}]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private abbrev p73 : walk s8 x26 = a73 :=
  (w8 x26).trans (by decide +kernel)
private def x27 : Finset ℕ := insert 79 x26
private def a75 : List (Finset ℕ) := [{3,5,7,13,31,61,79},{3,5,7,13,31,61,79,631},{3,5,7,13,31,61,79,487},{3,5,7,13,31,61,79,487,631},{3,5,7,13,31,61,79,157},{3,5,7,13,31,61,79,157,487},{3,5,7,13,31,61,79,157,313},{3,5,7,13,31,61,79,157,313,487},{3,5,7,13,31,61,79,127},{3,5,7,13,31,61,79,127,631},{3,5,7,13,31,61,79,127,487},{3,5,7,13,31,61,79,127,487,631},{3,5,7,13,31,61,79,127,157},{3,5,7,13,31,61,79,127,157,487},{3,5,7,13,31,61,79,127,157,313},{3,5,7,13,31,61,79,127,157,313,487}]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private abbrev p75 : walk s9 x27 = a75 :=
  (w9 x27).trans (by decide +kernel)
private def x28 : Finset ℕ := insert 103 x27
private def a77 : List (Finset ℕ) := [{3,5,7,13,31,61,79,103},{3,5,7,13,31,61,79,103,823},{3,5,7,13,31,61,79,103,631},{3,5,7,13,31,61,79,103,631,823},{3,5,7,13,31,61,79,103,487},{3,5,7,13,31,61,79,103,487,823},{3,5,7,13,31,61,79,103,487,631},{3,5,7,13,31,61,79,103,487,631,823},{3,5,7,13,31,61,79,103,157},{3,5,7,13,31,61,79,103,157,823},{3,5,7,13,31,61,79,103,157,487},{3,5,7,13,31,61,79,103,157,487,823},{3,5,7,13,31,61,79,103,157,313},{3,5,7,13,31,61,79,103,157,313,823},{3,5,7,13,31,61,79,103,157,313,487},{3,5,7,13,31,61,79,103,157,313,487,823}]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private abbrev p77 : walk s10 x28 = a77 :=
  (w10 x28).trans (by decide +kernel)
private def x29 : Finset ℕ := insert 127 x28
private def a78 : List (Finset ℕ) := [{3,5,7,13,31,61,79,103,127},{3,5,7,13,31,61,79,103,127,823},{3,5,7,13,31,61,79,103,127,631},{3,5,7,13,31,61,79,103,127,631,823},{3,5,7,13,31,61,79,103,127,487},{3,5,7,13,31,61,79,103,127,487,823},{3,5,7,13,31,61,79,103,127,487,631},{3,5,7,13,31,61,79,103,127,487,631,823},{3,5,7,13,31,61,79,103,127,157},{3,5,7,13,31,61,79,103,127,157,823},{3,5,7,13,31,61,79,103,127,157,487},{3,5,7,13,31,61,79,103,127,157,487,823},{3,5,7,13,31,61,79,103,127,157,313},{3,5,7,13,31,61,79,103,127,157,313,823},{3,5,7,13,31,61,79,103,127,157,313,487},{3,5,7,13,31,61,79,103,127,157,313,487,823}]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private abbrev p78 : walk s10 x29 = a78 :=
  (w10 x29).trans (by decide +kernel)
private def a76 := a77 ++ a78
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private abbrev p76 : walk s9 x28 = a76 :=
  take_step (p:=127) (l:=s10) (X:=x28) ((fast_allowed v9 x28).trans (by decide +kernel)) p77 p78
private def a74 := a75 ++ a76
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private abbrev p74 : walk s8 x27 = a74 :=
  take_step (p:=103) (l:=s9) (X:=x27) ((fast_allowed v8 x27).trans (by decide +kernel)) p75 p76
private def a72 := a73 ++ a74
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private abbrev p72 : walk s7 x26 = a72 :=
  take_step (p:=79) (l:=s8) (X:=x26) ((fast_allowed v7 x26).trans (by decide +kernel)) p73 p74
private def a71 := a72
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private abbrev p71 : walk s6 x26 = a71 :=
  skip_step (p:=73) (l:=s7) (X:=x26) ((fast_allowed v6 x26).trans (by decide +kernel)) p72
private def a62 := a63 ++ a71
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private abbrev p62 : walk s5 x22 = a62 :=
  take_step (p:=61) (l:=s6) (X:=x22) ((fast_allowed v5 x22).trans (by decide +kernel)) p63 p71
private def a61 := a62
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private abbrev p61 : walk s4 x22 = a61 :=
  skip_step (p:=37) (l:=s5) (X:=x22) ((fast_allowed v4 x22).trans (by decide +kernel)) p62
private def a54 := a55 ++ a61
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private abbrev p54 : walk s3 x20 = a54 :=
  take_step (p:=31) (l:=s4) (X:=x20) ((fast_allowed v3 x20).trans (by decide +kernel)) p55 p61
private def x30 : Finset ℕ := insert 19 x20
private def a81 : List (Finset ℕ) := [{3,5,7,13,19},{3,5,7,13,19,607},{3,5,7,13,19,151},{3,5,7,13,19,127},{3,5,7,13,19,127,607},{3,5,7,13,19,127,151},{3,5,7,13,19,103},{3,5,7,13,19,103,823},{3,5,7,13,19,103,607},{3,5,7,13,19,103,607,823},{3,5,7,13,19,103,151},{3,5,7,13,19,103,151,823},{3,5,7,13,19,103,127},{3,5,7,13,19,103,127,823},{3,5,7,13,19,103,127,607},{3,5,7,13,19,103,127,607,823},{3,5,7,13,19,103,127,151},{3,5,7,13,19,103,127,151,823}]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private abbrev p81 : walk s5 x30 = a81 :=
  (w5 x30).trans (by decide +kernel)
private def x31 : Finset ℕ := insert 37 x30
private def a82 : List (Finset ℕ) := [{3,5,7,13,19,37},{3,5,7,13,19,37,127},{3,5,7,13,19,37,103},{3,5,7,13,19,37,103,823},{3,5,7,13,19,37,103,127},{3,5,7,13,19,37,103,127,823},{3,5,7,13,19,37,73},{3,5,7,13,19,37,73,127},{3,5,7,13,19,37,73,103},{3,5,7,13,19,37,73,103,823},{3,5,7,13,19,37,73,103,127},{3,5,7,13,19,37,73,103,127,823}]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private abbrev p82 : walk s5 x31 = a82 :=
  (w5 x31).trans (by decide +kernel)
private def a80 := a81 ++ a82
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private abbrev p80 : walk s4 x30 = a80 :=
  take_step (p:=37) (l:=s5) (X:=x30) ((fast_allowed v4 x30).trans (by decide +kernel)) p81 p82
private def x32 : Finset ℕ := insert 31 x30
private def a88 : List (Finset ℕ) := [{3,5,7,13,19,31},{3,5,7,13,19,31,991},{3,5,7,13,19,31,607},{3,5,7,13,19,31,607,991},{3,5,7,13,19,31,151},{3,5,7,13,19,31,151,991},{3,5,7,13,19,31,127},{3,5,7,13,19,31,127,991},{3,5,7,13,19,31,127,607},{3,5,7,13,19,31,127,607,991},{3,5,7,13,19,31,127,151},{3,5,7,13,19,31,127,151,991}]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private abbrev p88 : walk s9 x32 = a88 :=
  (w9 x32).trans (by decide +kernel)
private def x33 : Finset ℕ := insert 103 x32
private def a89 : List (Finset ℕ) := [{3,5,7,13,19,31,103},{3,5,7,13,19,31,103,991},{3,5,7,13,19,31,103,823},{3,5,7,13,19,31,103,823,991},{3,5,7,13,19,31,103,607},{3,5,7,13,19,31,103,607,991},{3,5,7,13,19,31,103,607,823},{3,5,7,13,19,31,103,607,823,991},{3,5,7,13,19,31,103,151},{3,5,7,13,19,31,103,151,991},{3,5,7,13,19,31,103,151,823},{3,5,7,13,19,31,103,151,823,991},{3,5,7,13,19,31,103,127},{3,5,7,13,19,31,103,127,991},{3,5,7,13,19,31,103,127,823},{3,5,7,13,19,31,103,127,823,991},{3,5,7,13,19,31,103,127,607},{3,5,7,13,19,31,103,127,607,991},{3,5,7,13,19,31,103,127,607,823},{3,5,7,13,19,31,103,127,607,823,991},{3,5,7,13,19,31,103,127,151},{3,5,7,13,19,31,103,127,151,991},{3,5,7,13,19,31,103,127,151,823},{3,5,7,13,19,31,103,127,151,823,991}]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private abbrev p89 : walk s9 x33 = a89 :=
  (w9 x33).trans (by decide +kernel)
private def a87 := a88 ++ a89
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private abbrev p87 : walk s8 x32 = a87 :=
  take_step (p:=103) (l:=s9) (X:=x32) ((fast_allowed v8 x32).trans (by decide +kernel)) p88 p89
private def a86 := a87
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private abbrev p86 : walk s7 x32 = a86 :=
  skip_step (p:=79) (l:=s8) (X:=x32) ((fast_allowed v7 x32).trans (by decide +kernel)) p87
private def a85 := a86
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private abbrev p85 : walk s6 x32 = a85 :=
  skip_step (p:=73) (l:=s7) (X:=x32) ((fast_allowed v6 x32).trans (by decide +kernel)) p86
private def x34 : Finset ℕ := insert 61 x32
private def a93 : List (Finset ℕ) := [{3,5,7,13,19,31,61},{3,5,7,13,19,31,61,607},{3,5,7,13,19,31,61,487},{3,5,7,13,19,31,61,487,607},{3,5,7,13,19,31,61,151},{3,5,7,13,19,31,61,151,487},{3,5,7,13,19,31,61,127},{3,5,7,13,19,31,61,127,607},{3,5,7,13,19,31,61,127,487},{3,5,7,13,19,31,61,127,487,607},{3,5,7,13,19,31,61,127,151},{3,5,7,13,19,31,61,127,151,487}]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private abbrev p93 : walk s9 x34 = a93 :=
  (w9 x34).trans (by decide +kernel)
private def x35 : Finset ℕ := insert 103 x34
private def a94 : List (Finset ℕ) := [{3,5,7,13,19,31,61,103},{3,5,7,13,19,31,61,103,823},{3,5,7,13,19,31,61,103,607},{3,5,7,13,19,31,61,103,607,823},{3,5,7,13,19,31,61,103,487},{3,5,7,13,19,31,61,103,487,823},{3,5,7,13,19,31,61,103,487,607},{3,5,7,13,19,31,61,103,487,607,823},{3,5,7,13,19,31,61,103,151},{3,5,7,13,19,31,61,103,151,823},{3,5,7,13,19,31,61,103,151,487},{3,5,7,13,19,31,61,103,151,487,823},{3,5,7,13,19,31,61,103,127},{3,5,7,13,19,31,61,103,127,823},{3,5,7,13,19,31,61,103,127,607},{3,5,7,13,19,31,61,103,127,607,823},{3,5,7,13,19,31,61,103,127,487},{3,5,7,13,19,31,61,103,127,487,823},{3,5,7,13,19,31,61,103,127,487,607},{3,5,7,13,19,31,61,103,127,487,607,823},{3,5,7,13,19,31,61,103,127,151},{3,5,7,13,19,31,61,103,127,151,823},{3,5,7,13,19,31,61,103,127,151,487},{3,5,7,13,19,31,61,103,127,151,487,823}]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private abbrev p94 : walk s9 x35 = a94 :=
  (w9 x35).trans (by decide +kernel)
private def a92 := a93 ++ a94
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private abbrev p92 : walk s8 x34 = a92 :=
  take_step (p:=103) (l:=s9) (X:=x34) ((fast_allowed v8 x34).trans (by decide +kernel)) p93 p94
private def a91 := a92
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private abbrev p91 : walk s7 x34 = a91 :=
  skip_step (p:=79) (l:=s8) (X:=x34) ((fast_allowed v7 x34).trans (by decide +kernel)) p92
private def a90 := a91
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private abbrev p90 : walk s6 x34 = a90 :=
  skip_step (p:=73) (l:=s7) (X:=x34) ((fast_allowed v6 x34).trans (by decide +kernel)) p91
private def a84 := a85 ++ a90
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private abbrev p84 : walk s5 x32 = a84 :=
  take_step (p:=61) (l:=s6) (X:=x32) ((fast_allowed v5 x32).trans (by decide +kernel)) p85 p90
private def x36 : Finset ℕ := insert 37 x32
private def a96 : List (Finset ℕ) := [{3,5,7,13,19,31,37},{3,5,7,13,19,31,37,991},{3,5,7,13,19,31,37,127},{3,5,7,13,19,31,37,127,991},{3,5,7,13,19,31,37,103},{3,5,7,13,19,31,37,103,991},{3,5,7,13,19,31,37,103,823},{3,5,7,13,19,31,37,103,823,991},{3,5,7,13,19,31,37,103,127},{3,5,7,13,19,31,37,103,127,991},{3,5,7,13,19,31,37,103,127,823},{3,5,7,13,19,31,37,103,127,823,991},{3,5,7,13,19,31,37,73},{3,5,7,13,19,31,37,73,991},{3,5,7,13,19,31,37,73,127},{3,5,7,13,19,31,37,73,127,991},{3,5,7,13,19,31,37,73,103},{3,5,7,13,19,31,37,73,103,991},{3,5,7,13,19,31,37,73,103,823},{3,5,7,13,19,31,37,73,103,823,991},{3,5,7,13,19,31,37,73,103,127},{3,5,7,13,19,31,37,73,103,127,991},{3,5,7,13,19,31,37,73,103,127,823},{3,5,7,13,19,31,37,73,103,127,823,991}]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private abbrev p96 : walk s6 x36 = a96 :=
  (w6 x36).trans (by decide +kernel)
private def x37 : Finset ℕ := insert 61 x36
private def a97 : List (Finset ℕ) := [{3,5,7,13,19,31,37,61},{3,5,7,13,19,31,37,61,487},{3,5,7,13,19,31,37,61,127},{3,5,7,13,19,31,37,61,127,487},{3,5,7,13,19,31,37,61,103},{3,5,7,13,19,31,37,61,103,823},{3,5,7,13,19,31,37,61,103,487},{3,5,7,13,19,31,37,61,103,487,823},{3,5,7,13,19,31,37,61,103,127},{3,5,7,13,19,31,37,61,103,127,823},{3,5,7,13,19,31,37,61,103,127,487},{3,5,7,13,19,31,37,61,103,127,487,823},{3,5,7,13,19,31,37,61,73},{3,5,7,13,19,31,37,61,73,487},{3,5,7,13,19,31,37,61,73,127},{3,5,7,13,19,31,37,61,73,127,487},{3,5,7,13,19,31,37,61,73,103},{3,5,7,13,19,31,37,61,73,103,823},{3,5,7,13,19,31,37,61,73,103,487},{3,5,7,13,19,31,37,61,73,103,487,823},{3,5,7,13,19,31,37,61,73,103,127},{3,5,7,13,19,31,37,61,73,103,127,823},{3,5,7,13,19,31,37,61,73,103,127,487},{3,5,7,13,19,31,37,61,73,103,127,487,823}]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private abbrev p97 : walk s6 x37 = a97 :=
  (w6 x37).trans (by decide +kernel)
private def a95 := a96 ++ a97
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private abbrev p95 : walk s5 x36 = a95 :=
  take_step (p:=61) (l:=s6) (X:=x36) ((fast_allowed v5 x36).trans (by decide +kernel)) p96 p97
private def a83 := a84 ++ a95
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private abbrev p83 : walk s4 x32 = a83 :=
  take_step (p:=37) (l:=s5) (X:=x32) ((fast_allowed v4 x32).trans (by decide +kernel)) p84 p95
private def a79 := a80 ++ a83
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private abbrev p79 : walk s3 x30 = a79 :=
  take_step (p:=31) (l:=s4) (X:=x30) ((fast_allowed v3 x30).trans (by decide +kernel)) p80 p83
private def a53 := a54 ++ a79
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private abbrev p53 : walk s2 x20 = a53 :=
  take_step (p:=19) (l:=s3) (X:=x20) ((fast_allowed v2 x20).trans (by decide +kernel)) p54 p79
private def a14 := a15 ++ a53
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private abbrev p14 : walk s1 x6 = a14 :=
  take_step (p:=13) (l:=s2) (X:=x6) ((fast_allowed v1 x6).trans (by decide +kernel)) p15 p53
private def a0 := a1 ++ a14
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private abbrev p0 : walk s0 x0 = a0 :=
  take_step (p:=7) (l:=s1) (X:=x0) ((fast_allowed v0 x0).trans (by decide +kernel)) p1 p14
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem raw_agreement : walk sched {3,5} = CutReplay1052.globalRows :=
  p0.trans (by rfl)
end PrefixAgreement1052

/- Shared dyadic intervals for the 1,024 possible target weights. -/
namespace CutGroups1052
open CutForest1052 CutReplay1052

structure Group where
  side : Bool
  lo : ℕ
  hi : ℕ
  cert : Cert

instance : Inhabited Group := ⟨⟨false,0,0,.high⟩⟩

def row0 : Array Group := #[⟨false, 341387780568798411260390980199840884559, 344060081768624363179589292163923119552, t4⟩,
  ⟨false, 344285648081278419216642044048576598000, 680118846891925239553775026702701571002, t1⟩,
  ⟨false, 340558384317213025178886588516599736166, 340558384317213025178886588517137042557, t682⟩,
  ⟨false, 340834625602852573853810425585812134937, 340834625602852573853810425586349877161, t52⟩,
  ⟨false, 341111090959463227185169243153448921865, 341111090959463227185169243153987100274, t14⟩,
  ⟨false, 340335260003370812807833363426734193714, 340335260003370812807833363427271148078, t739⟩]
def row1 : Array Group := #[⟨false, 340335260003370812807833363426734193714, 572909279930223930760360109231132948863, t0⟩,
  ⟨false, 573749895698387907560588325733748577017, 573749895698387907560588325734653794742, t743⟩,
  ⟨false, 575147206804951367989892765906909639652, 580499825672661393103755096787045846084, t4⟩,
  ⟨false, 580970693592941354349553242064904124129, 680118846891925239553775026702701571002, t1⟩,
  ⟨false, 574215288465449108397178904120009387548, 574215288465449108397178904120915339533, t52⟩,
  ⟨false, 574681058732234939666860161516035813170, 574681058732234939666860161516942500011, t14⟩,
  ⟨false, 573373990838340469118155060850532116106, 573373990838340469118155060851436740758, t0⟩,
  ⟨false, 573839078693097056315115272143878041485, 573839078693097056315115272144783399916, t2958⟩]
def row2 : Array Group := #[⟨false, 340335260003370812807833363426734193714, 390348133856701000031590933443268245065, t0⟩,
  ⟨false, 391555324197650079509639813918413163711, 391616187086982289577250113289106538183, t2959⟩,
  ⟨false, 392190795936002269173786591689172448357, 393403684892291936509499352462683476536, t9⟩,
  ⟨false, 393722791232627278037746695562958278233, 395581383587080154469585120317954809983, t2⟩,
  ⟨false, 395902256350780435185315365960591551660, 680118846891925239553775026702701571002, t1⟩,
  ⟨false, 391872931254578738312964335526412745175, 391872931254578738312964335527031011647, t2960⟩,
  ⟨true, 592795156288513380796228594539112918389, 592795156288513380796228594540048184238, t2968⟩,
  ⟨true, 592314704820871574392678108906238223490, 592314704820871574392678108907172731319, t3467⟩,
  ⟨false, 391298788117300669870437301373876354501, 391298788117300669870437301374493715134, t3470⟩]
def row3 : Array Group := #[⟨false, 340335260003370812807833363426734193714, 657632322091747481080198578485431116932, t0⟩,
  ⟨false, 660201198349918369678168104181598218401, 660201198349918369678168104182639832232, t2960⟩,
  ⟨false, 660736715418977163256897768283831586385, 663317718213582542800870025192236834351, t9⟩,
  ⟨false, 663855763223498190710851102007121864698, 667530558057957489969438615368110221813, t2⟩,
  ⟨false, 667968192106612676889326843861593475752, 680118846891925239553775026702701571002, t1⟩,
  ⟨true, 351863001928652263891171151979376326100, 351863001928652263891171151979931468033, t3880⟩,
  ⟨true, 351577822311558370833334226640938987192, 351577822311558370833334226641493679191, t0⟩,
  ⟨false, 659233920548816271831971419742634061033, 659233920548816271831971419743674148768, t3919⟩,
  ⟨false, 659768653018007166830751408811630141376, 659768653018007166830751408812671072771, t2959⟩]
def row4 : Array Group := #[⟨false, 340335260003370812807833363426734193714, 351347478370613614569598781384852519253, t0⟩,
  ⟨false, 352434055314161974829381362272160299704, 352719929457998824001511276624637099407, t29⟩,
  ⟨false, 353006035486424810288126481843925522927, 356057861069989865781221260048330740760, t4⟩,
  ⟨false, 356346674635690912752994474567634747971, 680118846891925239553775026702701571002, t1⟩,
  ⟨false, 351632471146010705967939219268657330231, 351632471146010705967939219269212108451, t3923⟩,
  ⟨false, 351917695091081777101963966005758753924, 351917695091081777101963966006313982148, t3927⟩,
  ⟨false, 352203150393338311704683755694626361635, 352203150393338311704683755695182040228, t3929⟩]
def row5 : Array Group := #[⟨false, 340335260003370812807833363426734193714, 591926636817915848290625201883266590693, t0⟩,
  ⟨false, 593849521593847799725220050376307904643, 594238850242985832073010456578123100813, t29⟩,
  ⟨false, 594720862466226793547159166571959832500, 600835915344970089452333580886913986103, t4⟩,
  ⟨false, 601229824284472203505378889151924724534, 680118846891925239553775026702701571002, t1⟩,
  ⟨true, 390920882122243652218488986420277523119, 390920882122243652218488986420894287522, t3984⟩,
  ⟨false, 592887299655655148525016325900214202966, 592887299655655148525016325901149614191, t3999⟩,
  ⟨false, 593368215579145335534102974457824480372, 593368215579145335534102974458760650349, t3929⟩]
def row6 : Array Group := #[⟨false, 340335260003370812807833363426734193714, 403368179659912989910694474137230920700, t0⟩,
  ⟨false, 403960031920080637892459689653558170345, 403960031920080637892459689654195506899, t4083⟩,
  ⟨false, 405538000794768452884227110316267381948, 406855398592546587237381801163087455481, t9⟩,
  ⟨false, 407122133610373017153306122465940301409, 409707833191291583869796310732590477833, t2⟩,
  ⟨false, 410040164514756920477933205947545870784, 680118846891925239553775026702701571002, t1⟩,
  ⟨false, 404287700959233276427074781530175846137, 404287700959233276427074781530813699662, t4094⟩,
  ⟨false, 404615635784579437331813782072057795698, 404615635784579437331813782072696166612, t4097⟩,
  ⟨false, 404943836611709525027533124426190590260, 404943836611709525027533124426829478984, t4098⟩,
  ⟨false, 403695368622706371651184025813896222806, 403695368622706371651184025814533141795, t4103⟩,
  ⟨false, 405272303656388818415446463414731754926, 405272303656388818415446463415371161880, t4104⟩,
  ⟨true, 573195783260956177989612291462168083595, 573195783260956177989612291463072427085, t4171⟩]
def row7 : Array Group := #[⟨false, 340335260003370812807833363426734193714, 679567620899786662719092033053857569416, t0⟩,
  ⟨true, 340505456557995424136922630850498772524, 340505456557995424136922630851035995410, t4347⟩]
def row8 : Array Group := #[⟨false, 341387780568798411260390980199840884559, 344060081768624363179589292163923119552, t4⟩,
  ⟨false, 344285648081278419216642044048576598000, 680118846891925239553775026702701571002, t1⟩,
  ⟨false, 340558384317213025178886588516599736166, 340558384317213025178886588517137042557, t682⟩,
  ⟨false, 340834625602852573853810425585812134937, 340834625602852573853810425586349877161, t52⟩,
  ⟨false, 341111090959463227185169243153448921865, 341111090959463227185169243153987100274, t14⟩,
  ⟨false, 340335260003370812807833363426734193714, 340335260003370812807833363427271148078, t739⟩]
def row9 : Array Group := #[⟨false, 340335260003370812807833363426734193714, 351117285344566678403746103769779905983, t0⟩,
  ⟨false, 352434055314161974829381362272160299704, 355769281583295780864264923085727272727, t20⟩,
  ⟨false, 356057861069989865781221260047768980506, 680118846891925239553775026702701571002, t1⟩,
  ⟨false, 351347478370613614569598781384298190673, 351347478370613614569598781384852519253, t5411⟩,
  ⟨false, 351632471146010705967939219268657330231, 351632471146010705967939219269212108451, t5456⟩,
  ⟨false, 351917695091081777101963966005758753924, 351917695091081777101963966006313982148, t5462⟩,
  ⟨false, 352203150393338311704683755694626361635, 352203150393338311704683755695182040228, t25⟩]
def row10 : Array Group := #[⟨false, 340335260003370812807833363426734193714, 390348133856701000031590933443268245065, t0⟩,
  ⟨false, 391555324197650079509639813918413163711, 391616187086982289577250113289106538183, t2959⟩,
  ⟨false, 392190795936002269173786591689172448357, 393403684892291936509499352462683476536, t9⟩,
  ⟨false, 393722791232627278037746695562958278233, 395581383587080154469585120317954809983, t2⟩,
  ⟨false, 395902256350780435185315365960591551660, 680118846891925239553775026702701571002, t1⟩,
  ⟨false, 391872931254578738312964335526412745175, 391872931254578738312964335527031011647, t2960⟩,
  ⟨false, 390664761710570353729530612733183450503, 390664761710570353729530612733799810820, t5492⟩,
  ⟨true, 592314704820871574392678108906238223490, 592314704820871574392678108907172731319, t0⟩,
  ⟨false, 391298788117300669870437301373876354501, 391298788117300669870437301374493715134, t3470⟩]
def row11 : Array Group := #[⟨false, 340335260003370812807833363426734193714, 403041255878802863645697775138561162073, t0⟩,
  ⟨false, 403960031920080637892459689653558170345, 403960031920080637892459689654195506899, t5519⟩,
  ⟨false, 405272303656388818415446463414731754926, 406525648473474015359671925694121781636, t5520⟩,
  ⟨false, 406855398592546587237381801162445550844, 409043978374522594178085839572517842685, t2⟩,
  ⟨false, 409375771217314697794708305744163856175, 680118846891925239553775026702701571002, t1⟩,
  ⟨false, 404287700959233276427074781530175846137, 404287700959233276427074781530813699662, t5527⟩,
  ⟨false, 404615635784579437331813782072057795698, 404615635784579437331813782072696166612, t5528⟩,
  ⟨true, 574126047002233050674754513565197087302, 574126047002233050674754513566102898489, t7558⟩,
  ⟨false, 404943836611709525027533124426190590260, 404943836611709525027533124426829478984, t7560⟩,
  ⟨true, 573660726564021911813657185117272485199, 573660726564021911813657185118177562240, t0⟩,
  ⟨false, 404022822982283069485023915149533097692, 404022822982283069485023915150170533312, t7615⟩]
def row12 : Array Group := #[⟨false, 340335260003370812807833363426734193714, 573839078693097056315115272144783399916, t0⟩,
  ⟨false, 575991106228459735324496873881146032396, 576080637594241966691346191176598960072, t7616⟩,
  ⟨false, 576458316936017268976855384214228174218, 580119498447570696992263261606894263006, t7617⟩,
  ⟨false, 580499825672661393103755096786129978847, 581441943454073910786182095388434025174, t7618⟩,
  ⟨false, 581913575565867415453294385368470372013, 680118846891925239553775026702701571002, t1⟩,
  ⟨true, 403305490338867832368177712177133879144, 403305490338867832368177712177770183014, t7746⟩,
  ⟨true, 402978617366499953914868984169860327471, 402978617366499953914868984170496115626, t0⟩,
  ⟨false, 575147206804951367989892765906909639652, 575147206804951367989892765907817061945, t7760⟩,
  ⟨false, 575613732990052736575647854056979507184, 575613732990052736575647854057887665526, t7761⟩]
def row13 : Array Group := #[⟨false, 340335260003370812807833363426734193714, 592406773507214237930244150360552229430, t0⟩,
  ⟨false, 594238850242985832073010456577185557217, 594238850242985832073010456578123100813, t7762⟩,
  ⟨false, 595686060171251372001033064201800357249, 599862373264061587725085166128121193230, t7763⟩,
  ⟨false, 600348946964278898152103162497935665831, 601229824284472203505378889152873297942, t7618⟩,
  ⟨false, 601717507181952957281950304435385666432, 680118846891925239553775026702701571002, t1⟩,
  ⟨false, 594720862466226793547159166571959832500, 594720862466226793547159166572898136577, t7764⟩,
  ⟨true, 390287468041407011013466259189058917032, 390604046686671958210256172406871278459, t0⟩,
  ⟨false, 595203265669935051448942170923261914696, 595203265669935051448942170924200979871, t7795⟩,
  ⟨false, 593849521593847799725220050376307904643, 593849521593847799725220050377244833987, t7881⟩]
def row14 : Array Group := #[⟨false, 340335260003370812807833363426734193714, 658699621472167291350759857396892906812, t0⟩,
  ⟨true, 350778185579555188917542863142076862683, 351008156291280677770925279405185643960, t0⟩,
  ⟨false, 662345874318858757326184031502300571616, 664394244664440398227384648172759000427, t7896⟩,
  ⟨false, 665369094082851538068745805558630077014, 666989534682660868532960369454683840273, t7897⟩,
  ⟨false, 667530558057957489969438615367057044291, 668510009312269796286844853117707072022, t7618⟩,
  ⟨false, 669052266008740722629715033515447876608, 680118846891925239553775026702701571002, t1⟩,
  ⟨false, 660736715418977163256897768283831586385, 660736715418977163256897768284874045112, t7899⟩,
  ⟨false, 661272666868542944832598763088806215419, 661272666868542944832598763089849519729, t7900⟩,
  ⟨false, 659233920548816271831971419742634061033, 659233920548816271831971419743674148768, t7938⟩,
  ⟨false, 661809053050960085393815058101003725334, 661809053050960085393815058102047875912, t7939⟩,
  ⟨false, 664933162890416799346989437875356433224, 664933162890416799346989437876405512778, t7971⟩]
def row15 : Array Group := #[⟨false, 340335260003370812807833363426734193714, 680118846891925239553775026702701571002, t0⟩]
def groupRows : Array (Array Group) := #[row0,row1,row2,row3,row4,row5,row6,row7,row8,row9,row10,row11,row12,row13,row14,row15]
def keyRows : Array ℕ := #[69625925427543500446116847381108292171997616603158918692282232218930260531437163789921787462333170556059340447629284189199171562545719573817549072523424351863058937953650153748030370434090768960441690293212632120251849868871492509382624879186229972603611023642316396153199859501843551790638256763916367097918728969647678243550763277352217805706249906554198076805995303150318284872360552022542778651243551447917784388351918034231535895154820059869854699241032846418333365890863044496819302817280034426920880906342111287960709980437300978821648676876189867753666351970294753036800082703774390932245097756191499677645707146403383019275767146643662421824741071144731009553740341866119540437539079529064940420680375792855123922130950172476361834432246365196979539366448752719813147567711063567544744720338160022129838232072910443561673374944939435063547227756855333288361338992640135172983606197810675810790334392578141380236404409142701137088968634482335310834445809806291066084333084632300091689369359726943885822714359084718235541296303819277810088550839553630197086016001982507969398938735538904858179314159968487666785706975727071751492087899466196964877883806063618784212128840556802573307099185255699191236875243231329640034406656,
  159106118652784952191321702023235745783666428565812372792910569719039853167541956316813459630722284278494977194777856447974669390973616994856508622758606429062079386772556638850317192640498851536411800679705180126223469020407519259784971466424677822058494202074013333658138205192126555161809508537319255618118547352114137649186213552412822640541212358091345692682714455882726090143591142851651069370063499814849210178124223680242003992580077584152357410832648034323049290662560332652767333887061067170056779299212060270237000742678832099483978055349138543467788857922698602930281421351062460821272508391268413931339811517087996371534191416966740862676578298416936726472469493531699958408055466237791414297429494899559541234541557055656150377942148544955975826509837724863832304718636678263427847962794893307399726459273655231856507030403585817274647165558762028916687539521650517312405783080125235317432752470809864049007461934663845662588578310066450010973207289914868707298368477622855855169646920085672810775447240649006720947307757384652021522391411276200263389372107700646517704611645452500520024939359957558787531654574419877301424213615639814465978338962236045273032900451710517822698410279181493190629040038716129216204636160,
  278503701710174001784467389524433168687990466412635674769128928875721042125748655159687149849332682224237361790517136638994117732567288205048203286279501625595858716190962525934577934729069800320385462262548584520088141651368446794906969783233301779544357671144756905288699634189175849321253599179580806468444455149724998715540689587543282410019152407489565162795987467199878639794709628629786935278041263207496861076173635709707771389543116757104625921073667840991640763200982169045635905870159996214131813818916936461502683382940198903965772406742748671409943808694435017233672694137257375785395255223321832948672695400172116403347004252949786733513378422406216041139907798482114371638562751937723664828670826189158987330801415038525559423367911616194884523468904225153533742793464149311833528063079254847470527985300608335963953285979249928327514840619294493724531952965978988974403063501514363233324480017523086502366916542169332933476719511357416735553735289076628143464668532808592697241413808980800932974178738025784865944589052474077312002691989708078572551497943331978318483998714493343494754993830103192362317130860852834754326196719535207589155698759285126762387623597552758613878341234630972841994143199984275014824230912,
  4836282595402677946301789182810987074312280024551121763029059240491899574683059743474396390462667718444933514758316206665241383649294365265612768418191160119505555187200591502123842486032822063873126041575160073699294513320301479282889232324041490037532084244353714596229326762521270921233898488691396455606643030853081140719240629195002689099326656268680979460499821974411759333151515272550466855062294165669675051590048474649757711778751009980554170797515361153732426252389023538096657840498596598694555876296072948108103998632420593919096339298734616207127822126252233431291619267896771526107987575803105204741109607853921466345623225793150647534466307526540773914672719286536364964683542558738659559485572334064702181634316836286711223954302359348232764269412276449974873690799203160922186276009948691924774182278264714285113025404410430162775833605134774074673714388839850570831875646604169478667004151261555702338884865813295792145794062828825118471530783418730788510901673908012379184386511981970254239188791337821191738405709602736177191658631222460221954719744,
  208877776282630501338350542143324876515992849809476756076846696656790781594311491369765362386999511668178021342887852567597514687637158721452647217569931318675560402480652165857392036266411894416456705113994957116520209964993184397303449232862510643105308691870888659611686587297308632644117289458014154858121237219243041663591506197350229925989641639985644381918085648221575829898257185631869741079545028337958982629266951648071284145951412182957014494919911323056167526536718729628729075374812552122619278400555929573657971238118762859448578764349589861003465402249766991101299558778021764115048638855926113201019255462292505944499313370118357901171235417886182077328772346404236743208639206828647372936864814310406522965979822669120516013627202809246542588900338315956854014317423300303248748055059727807186317130799342266795992607293531403126055483561567639166022593208722222319978493626974129023189828091765307301706339138147901255234887983558748956783901469322814103730889963405063185031590008816589172459793366886914381899249523177244438490948705725176433568261447875307883827649352598976213215591778712518241191196776393306686880793493532950930562785557475844345345623000889050926820476791440004580668050550522668430779219968,
  3627225818790652731643463831949448149331971307724776832659395375732711931389891390336417288166803703168389655616414668443751964989444912374989086119382573524654977530847270954680561386099280944405708912853343386321942574336426126882645159004528965496708628712618699871228494547749997859100355956494532295266677948124677477078082333143051496257858872929147277802172703423054647024094292796013250836806248672911073357112614152060354010459378714380491842833178233180014732381003792765403283296282788370240578117477420525296317642875706933258448450616315734094559940076976119688586586462014784274061126935280445570675599141822968305904714099175909895673290488362477985891552220139583160939601928192627038079983624611736818008712864089104500194881926774316614230431967653614996519193410034189628349099936532560194708039543896885121552710977585771658379661438341271719829166388746177980633832839495356848300695381615114180008679338862848178210933498118522353278376382450125820102993844096988925010276050793244837866677963640388256542952638400184602974562207486805641309192192,
  278503701710174001784467389524433168687990466412635674769128928875721042125748655159687149849332682224237354185047359078498641774504705444436625883197305473243204967913580914258176540285404005812842002105044047922592203141594237823105623562155798690142746307183192864886290352791490388652982253258992040077274605229348911427509207275516669968943356771916647858695493678319132663563898347909045264778950546621789220668014582049685237932854411597724287915876936297160755273501046310627877093151326412369342590585023911404829069520074412881855008631952368135688125406176899655839403636152062249336250713578833894955856743349976813597876462524264640483771785385142522332495279754443951398979528068994628575249322287746043453279258859411848313698281208204834384506780931094576551300789965234443336306612249078441341365166454745184502306681385201090991782273403016140482112032913711625671131470505027103398022730200183373443513587825482162634636397633256877242287516389299257532330020749020864583390574606513939881718260523498125274541915179434690726266587702554398651773264513579304160577058006800968666504888703313763689734473884763167273785402890275601364031127637001677050433616250264128352483033529700397593772597878940466770721374208,
  841758839495967475620826839997948211936991809104156625373010466298131018822602888017201192983859301450166350515156993426424226915302992335768026992623963954934306835025354856833591979464536311292657886568731462123493355103916634299113289304051502582675554160202159281601886208570544601571063442075663916513597219691630057907031100008403902259100621500204588057916466537111841817062179251237045944536013490230818699025662826795011706866704023338178981297460104412158792529326909506928332530827636678333715374235018152005088630272080215978809784102958737394380735623523775894099585887284123187819315991207913717330473975143953337296359504058560633498510125312644479578589207591743448921980840833228679418742367062696294591527409774160014690859675462244186003871421029423158245881657184376556236199855725655534363840029582168588513788170779256495104669515776,
  69625925427543500446116847381108292171997616603158918692282232218930260531437163789921787462333170556059340447629284189199171562545719573817549072523424351863058937953650153748030370434090768960441690293212632120251849868871492509382624879186229972603611023642316396153199859501843551790638256763916367097918728969647678243550763277352217805706249906554198076805995303150318284872360552022542778651243551447917784388351918034231535895154820059869854699241032846418333365890863044496819302817280034426920880906342111287960709980437300978821648676876189867753666351970294753036800082703774390932245097756191499677645707146403383019275767146643662421824741071144731009553740341866119540437539079529064940420680375792855123922130950172476361834432246365196979539366448752719813147567711063567544744720338160022129838232072910443561673374944939435063547227756855333288361338992640135172983606197810675810790334392578141380236404409142701137088968634482335310834445809806291066084333084632300091689369359726943885822714359084718235541296303819277810088550839553630197086016001982507969398938735538904858179314159968487666785706975727071751492087899466196964877883806063618784212128840556802573307099185255699191236875243231329640034406656,
  139251850855087000892233694762216584343995233206317837384564464437860521062874327579843574924666341112118680895258568378398343125091439147635098145046508296204818046050327140653090865616381729022492310103805232012915210806418592489172795091761429518486933640124057202592805638877375930213032112091553190156069435955362022081100457830567635140490783258745455787414851796615455317341654918562822092030711530755163808773479726221961346067339797398209650227866832066696412037086141068748152670487659741527717831635844905341304574433000890484208419670839008298027825491515955793614503518100275814808586086520919118571765873354213333576991301768850876288149658070441724802216843342348810418531378991961640170696045120524439989099257666682520909060526283069456593066219064282688794089460836445693577553907464466843132700214995227288119699083577841141164518331361178578989479522467666723311058782034372165576930901748373377380042393286317612138091998525440329792722754694734028025194068256575112459042688717319672900686043927627405287586208122404425499066307824398172298166181606749841618064421418372966076808561055172732998979475749008624567332795555572210298544490362183232547214471898829656375429403919118138019223189358289486467641114624,
  278503701710174001784467389524433168687990466412635674769128928875721042125748655159687149849332682224237361790517136638994117732567288205048203286279501625595858716190962525934577934729069800320385462262548584520088141651368446794906969783233301779544357671144756905288699634189175849321253599179580806468444455149724998715540689587543282410019152407489565162795987467199878639794709628629786935278041263207496861076173635709707771389543116757104625921073667840991640763200982169045635905870159996214131813818916936461502683382940198903965772406742748671409943808694435017233672694137257375785395255223321832948672695400172116403347004252949786733513378422406216041139907798482114371638562751937723664828670826189158987330801415038525559423367911616194884523468904225153533742793464149311833528063079254847470527985300608335963953285979249928327514840619294493724531952965978988974403063501514363233324480017523086502366916542169332933476719511357416735553735289076628143464668532808592697241413808980800932974178738025784865944589052474077312002691989708078572551497943331978318483998714493343494754993830103192362317130860852834754326196719535207589155698759285126762387623597552758613878341234630972841994143199984275014824230912,
  278503701710174001784467389524433168687990466412635674769128928875721042125748655159687149849332682224237354185047359078498641774504705444436625883197305473243204967913580914258176540285404005812842002105044047922592203141594237823105623562155798690142746307183192864886290352791490388652982253258992040077274605229348911439199756766875561388514419338017909514622098429615457151048903465968919230556015470408378844519173422292831114492317579137947842679382229325379190277473073204820950010964821976240427555073653148183793527058576915798040549710898343251762668359917947977593267403409671618407617787655840858833505652443964488869955347915767607670094666172678392145057901226942775072931409598815422998806286199914932790912181024976072574352073721338821341925334323338120339743644276136888460658726843184843476373080591102064882181028487382762465685026060343260149486105401698120956739079264757400609242419081372797654499775198126868387701864892357512524526588753803555113886877951561108309849918416223167667987237665017589712563238719289122825975493803179678331660416235911485438996803741571197202749166343652240672351738850049011770698320519115022373153978986601912716704842991787901121093151303644081931654338546931954086343344128,
  65274305088322031668234544419789023911247765565461486274014592705247119248222341053051675745937347396305631669652453927374223339886612100453952255490710329871622315870282966617142908241350758327249286894189664396345731059551239900021899485211306889547632715555027267287506923662772663952618397515603817592902950935268729131355120015757854111939040387638786764964342305587205579347775055865107811209024860805963890444139607622900709428081493438159262635432544313655432734537866959425952985066415547550275402096878693596005374873022299137599944144613016401152583833348702375104944181926966016287755210713468248610150420832705952627110911616427570870814094163768360363947482798808578616259575356659195511399839782792385032780027667863252804202660880574506329792132026883676834731174938455361614694180891097381829655318363836834456119822292115010141423164557782272043631793210705861453829237574707243209907904529333413289946577529669784775543722242752074929907851842674735353471175471065067504153530051041267641303117022605226340883039495790888914291019358793553029684401815033890513254180632880175114980039290045055417798800635433353547413263791957078202103487491171686898264451922864389210943791396018980458171533795323953217120763904,
  4836301091720870308857951775932597532458121406023240149552620510987096398387239679198760811399098940369966619616263091488010040413351933287820425832362987278447437680488097731646133713843028228190238729163907420410227806353220633092644074181341077281063021108323674166281155210841667184720727987875190915750452069755536699293044533545862713548912084814177501283820933492990220388193625284384798859929259838137970793177419817223953687702259484319359188941719910871832628457172865852481890391546128546312843031891307090062221619644239226300553671181532787968548986669976305263291083448449894320222289368231181456402430476913473092879040542847182568762445749468060994322394996965026420588064122684916811317518048644540145687563124125804507978938980612154701523238026459657503855069288806271299114546308807902241525792364304818559978988766580122109900619385004632482692971553821335118283920417277038654371018671394228512131609029335620500030852704007646787217586346530443541906785315678879894766592858302904102195171283160240288503333844402180666617392963452598975708790784,
  6045364252693060575726358879037607229109639948998861828051859784866567982820782247885058261794699012581547936347059703485918631799565302744333861017565157169842952963175371675551768955305219601524929612757613769936728478853251771346300567850617643299057986433119219907756399699175818121133388906571894843595803067182191214991853155902067851775525633874716511214256163295439535167760807898596355388012274793385517291917885033332109376428091784157956889711547153546025909197956412706784626959793986622815785830971638955919051185484846519851056633917841996018631316264353379393346048755583266119912291051002722104472807509674851267779604873255046866012688300025592962035944165861414458364675736053801585016253099091971232058403935514096263567729022195880943722200788541365607264881898258807056656372140373488971489490408708470194562848813067367375884273920570974651502891241354920300164888913694524549994247811239677852434885666763172594635800059341386124960226379356978968084345232930546918396414836308032467594447439294282883123029091446559958557879800333475401019949056,
  0]
def groupsAt (row : ℕ) : Array Group := (groupRows[row]?).getD #[]
def mapAt (row j : ℕ) : ℕ := (((keyRows[row]?).getD 0) >>> (4*(j-1))) % 16
def groupAt (row j : ℕ) : Group := ((groupsAt row)[mapAt row j]?).getD default

end CutGroups1052

/- Check a certificate once for all weights that select the same tree and starting forest. -/
namespace CutGroups1052
open CutForest1052 CutReplay1052

def scale : ℕ := 2^128
def starting (r : ℕ) : Finset ℕ × Finset ℕ := (cutRows[r]?).getD (∅,∅)

def test (r : ℕ) (g : Group) : Bool :=
  check ((g.lo:ℚ)/scale) ((g.hi:ℚ)/scale) g.cert
    (if g.side then (starting r).1 else (starting r).2) 1000

def rowOK (r : ℕ) : Bool := (groupsAt r).toList.all (test r)

theorem sound {r j : ℕ} {PY PX : Finset ℕ}
    (inBounds : mapAt r j < (groupsAt r).size)
    (ok : rowOK r = true)
    (ry : Rules PY) (rx : Rules PX)
    (sy : State PY (starting r).1 1000) (sx : State PX (starting r).2 1000)
    (band : let g := groupAt r j
      if g.side then (g.lo:ℚ)/scale ≤ mass PY ∧ mass PY ≤ (g.hi:ℚ)/scale
      else (g.lo:ℚ)/scale ≤ mass PX ∧ mass PX ≤ (g.hi:ℚ)/scale) : False := by
  have mem : groupAt r j ∈ (groupsAt r).toList := by
    simp only [groupAt,Array.getElem?_eq_getElem inBounds,Option.getD_some]
    exact Array.mem_toList_iff.mpr (Array.getElem_mem inBounds)
  have checked := List.all_eq_true.mp ok _ mem
  unfold test at checked
  dsimp only at band
  cases side : (groupAt r j).side with
  | false =>
    simp only [side,Bool.false_eq_true,if_false] at checked band
    exact check_sound rx band _ _ _ sx checked
  | true =>
    simp only [side,if_true] at checked band
    exact check_sound ry band _ _ _ sy checked

end CutGroups1052

/- Exact interval inclusion for the two compulsory-cut target weights. -/

namespace CutWeightMembership1052

structure Box where
  lowN : ℕ
  lowD : ℕ
  highN : ℕ
  highD : ℕ
deriving DecidableEq, Repr

def unit : ℕ := 2 ^ 100

def rawParts (w d : ℕ) (isY : Bool) : Box :=
  if isY = false then
    ⟨w * unit, d * (unit + 1), w * (unit + 1), d * unit⟩
  else
    ⟨2 * d * unit, w * (unit + 1), 2 * d * (unit + 1), w * unit⟩

/-- The side boolean is false for X and true for Y. -/
def parts (j : ℕ) (isY : Bool) : Box :=
  let w := (257 : ℕ) ^ j
  rawParts w ((2 : ℕ) ^ w.log2) isY

/-- Inclusion test with no rational reduction. The second argument is the wider band. -/
def contains (exact band : Box) : Bool :=
  decide (0 < band.lowD ∧ 0 < band.highD ∧
    band.lowN * exact.lowD ≤ exact.lowN * band.lowD ∧
    exact.highN * band.highD ≤ band.highN * exact.highD)

def within (j : ℕ) (isY : Bool) (loN loD hiN hiD : ℕ) : Bool :=
  contains (parts j isY) ⟨loN,loD,hiN,hiD⟩

def rationalLow (b : Box) : ℚ := (b.lowN : ℚ) / b.lowD
def rationalHigh (b : Box) : ℚ := (b.highN : ℚ) / b.highD

theorem contains_sound {exact band : Box} (hdenL : 0 < exact.lowD) (hdenH : 0 < exact.highD)
    (test : contains exact band = true) :
    rationalLow band ≤ rationalLow exact ∧ rationalHigh exact ≤ rationalHigh band := by
  obtain ⟨blo,bhi,low,high⟩ := of_decide_eq_true test
  exact ⟨(div_le_div_iff₀ (by exact_mod_cast blo) (by exact_mod_cast hdenL)).2
    (by exact_mod_cast low),
    (div_le_div_iff₀ (by exact_mod_cast hdenH) (by exact_mod_cast bhi)).2
    (by exact_mod_cast high)⟩

theorem parts_pos (j : ℕ) (isY : Bool) : 0 < (parts j isY).lowD ∧ 0 < (parts j isY).highD := by
  cases isY <;> simp only [parts, rawParts, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte] <;> constructor <;>
    unfold unit <;> positivity

theorem parts_values (j : ℕ) (isY : Bool) :
    let c := CutNormalization1052.mantissa j ((257 ^ j).log2)
    let f := 1 + 1 / (2 : ℚ) ^ 100
    rationalLow (parts j isY) = (if isY = false then c / f else 2 / (c * f)) ∧
      rationalHigh (parts j isY) = (if isY = false then c * f else (2 / c) * f) := by
  let w := (257 : ℕ) ^ j
  let d := (2 : ℕ) ^ w.log2
  have hw : (w : ℚ) ≠ 0 := by dsimp [w]; positivity
  have hd : (d : ℚ) ≠ 0 := by dsimp [d]; positivity
  have hu : (unit : ℚ) ≠ 0 := by norm_num [unit]
  have hp : (unit : ℚ) + 1 ≠ 0 := by positivity
  have cf : CutNormalization1052.mantissa j ((257 ^ j).log2) = (w : ℚ) / d := by
    simp [CutNormalization1052.mantissa, w, d]
  have f : 1 + 1 / (2 : ℚ) ^ 100 = ((unit : ℚ) + 1) / unit := by norm_num [unit]
  dsimp only
  rw [cf, f]
  cases isY
  · change ((w * unit : ℕ) : ℚ) / ((d * (unit + 1) : ℕ) : ℚ) =
        ((w : ℚ) / d) / (((unit : ℚ) + 1) / unit) ∧
      ((w * (unit + 1) : ℕ) : ℚ) / ((d * unit : ℕ) : ℚ) =
        ((w : ℚ) / d) * (((unit : ℚ) + 1) / unit)
    constructor <;> push_cast <;> field_simp [hw,hd,hu,hp]
  · change ((2 * d * unit : ℕ) : ℚ) / ((w * (unit + 1) : ℕ) : ℚ) =
        2 / (((w : ℚ) / d) * (((unit : ℚ) + 1) / unit)) ∧
      ((2 * d * (unit + 1) : ℕ) : ℚ) / ((w * unit : ℕ) : ℚ) =
        (2 / ((w : ℚ) / d)) * (((unit : ℚ) + 1) / unit)
    constructor <;> push_cast <;> field_simp [hw,hd,hu,hp]

theorem within_sound (j : ℕ) (isY : Bool) (band : Box)
    (test : contains (parts j isY) band = true) :
    let c := CutNormalization1052.mantissa j ((257 ^ j).log2)
    let f := 1 + 1 / (2 : ℚ) ^ 100
    rationalLow band ≤ (if isY = false then c / f else 2 / (c * f)) ∧
      (if isY = false then c * f else (2 / c) * f) ≤ rationalHigh band := by
  have h := contains_sound (parts_pos j isY).1 (parts_pos j isY).2 test
  exact ⟨h.1.trans_eq (parts_values j isY).1, (parts_values j isY).2.symm.trans_le h.2⟩

end CutWeightMembership1052

/- Kernel-checked coverage of the compulsory-cut weight by the group selected for each row. -/

namespace CutWeightGroupMembership1052

open CutWeightMembership1052 CutGroups1052

def band (g : CutGroups1052.Group) : Box := ⟨g.lo, 2 ^ 128, g.hi, 2 ^ 128⟩


private structure Limits where
  lo : ℕ
  hi : ℕ

private def tightened (g : Group) (a : Limits) : Limits :=
  ⟨max g.lo a.lo, min g.hi a.hi⟩

private def limits (j : ℕ) (side : Bool) : List ℕ → Limits
  | [] => ⟨0,2^130⟩
  | r::rs =>
    let g := groupAt r j
    let tail := limits j side rs
    if g.side = side then tightened g tail else tail

private def limitsBox (a : Limits) : Box := ⟨a.lo,2^128,a.hi,2^128⟩

private abbrev limits_mem {j r : ℕ} {rs : List ℕ} (hr : r∈rs) :
    let g := groupAt r j
    let a := limits j g.side rs
    g.lo ≤ a.lo ∧ a.hi ≤ g.hi := by
  induction rs with
  | nil => simp at hr
  | cons s ss ih =>
    rcases List.mem_cons.mp hr with eq|tail
    · subst s
      simp [limits,tightened]
    · have h := ih tail
      by_cases same : (groupAt s j).side = (groupAt r j).side
      · dsimp only at h ⊢
        simp only [limits,same,if_true,tightened]
        exact ⟨h.1.trans (le_max_right _ _),(min_le_right _ _).trans h.2⟩
      · simpa only [limits,same,if_false] using h

private abbrev wider {j r : ℕ} {a : Box} (hr : r<16)
    (ok : contains a (limitsBox (limits j (groupAt r j).side (List.range 16)))=true) :
    contains a (band (groupAt r j))=true := by
  obtain ⟨l,h⟩ := limits_mem (j:=j) (List.mem_range.mpr hr)
  obtain ⟨dl,dh,lo,hi⟩ := of_decide_eq_true ok
  exact decide_eq_true ⟨dl,dh,(Nat.mul_le_mul_right _ l).trans lo,hi.trans (Nat.mul_le_mul_right _ h)⟩

/-- Check both tightest row bands with four multiplications of large weights. -/
def atPowers (j w d : ℕ) : Bool :=
  contains (rawParts w d false) (limitsBox (limits j false (List.range 16))) &&
    contains (rawParts w d true) (limitsBox (limits j true (List.range 16)))

def nextD (w d : ℕ) : ℕ := if 512 * d ≤ 257 * w then 512 * d else 256 * d

private abbrev nextD_correct {w : ℕ} (hw : 0 < w) :
    nextD w (2 ^ w.log2) = 2 ^ (257 * w).log2 := by
  let k := w.log2
  have low : 2 ^ k ≤ w := Nat.log2_self_le hw.ne'
  have high : w < 2 ^ (k+1) := Nat.lt_log2_self
  rw [pow_succ] at high
  unfold nextD
  split
  next h =>
    change 512 * 2 ^ k ≤ 257 * w at h
    have split : 2 ^ (k+9) = 512 * 2 ^ k := by rw [pow_add]; ring
    have bound : (257*w).log2 = k+9 := (Nat.log2_eq_iff (by positivity)).2 ⟨by
      rw [split]; exact h, by rw [pow_succ,split]; omega⟩
    rw [bound,split]
  next h =>
    change ¬ 512 * 2 ^ k ≤ 257 * w at h
    have split : 2 ^ (k+8) = 256 * 2 ^ k := by rw [pow_add]; ring
    have bound : (257*w).log2 = k+8 := (Nat.log2_eq_iff (by positivity)).2 ⟨by
      rw [split]; omega, by rw [pow_succ,split]; omega⟩
    rw [bound,split]

def run : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | count+1, j, w, d => atPowers j w d && run count (j+1) (257*w) (nextD w d)

private abbrev run_sound {count start w d : ℕ} (hw : w = 257 ^ start)
    (hd : d = 2 ^ w.log2) (ok : run count start w d = true) (j : ℕ)
    (lo : start ≤ j) (hi : j < start + count) :
    atPowers j (257 ^ j) (2 ^ (257 ^ j).log2) = true := by
  induction count generalizing start j w d with
  | zero => omega
  | succ k ih =>
    obtain ⟨now,later⟩ := Bool.and_eq_true_iff.mp ok
    by_cases h : j = start
    · simpa [h,hd,hw] using now
    · exact ih (by rw [hw,pow_succ]; ring) (by rw [hd,nextD_correct (by rw [hw]; positivity)]) later j
        (by omega) (by omega)

private def chunk (k : ℕ) : Bool :=
  let j := 32*k+1
  let w := (257:ℕ)^j
  run 32 j w (2^w.log2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private abbrev chunk0 : chunk 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private abbrev chunk1 : chunk 1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private abbrev chunk2 : chunk 2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private abbrev chunk3 : chunk 3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private abbrev chunk4 : chunk 4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private abbrev chunk5 : chunk 5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private abbrev chunk6 : chunk 6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private abbrev chunk7 : chunk 7 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private abbrev chunk8 : chunk 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private abbrev chunk9 : chunk 9 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private abbrev chunk10 : chunk 10 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private abbrev chunk11 : chunk 11 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private abbrev chunk12 : chunk 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private abbrev chunk13 : chunk 13 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private abbrev chunk14 : chunk 14 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private abbrev chunk15 : chunk 15 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private abbrev chunk16 : chunk 16 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private abbrev chunk17 : chunk 17 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private abbrev chunk18 : chunk 18 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private abbrev chunk19 : chunk 19 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private abbrev chunk20 : chunk 20 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private abbrev chunk21 : chunk 21 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private abbrev chunk22 : chunk 22 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private abbrev chunk23 : chunk 23 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private abbrev chunk24 : chunk 24 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private abbrev chunk25 : chunk 25 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private abbrev chunk26 : chunk 26 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private abbrev chunk27 : chunk 27 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private abbrev chunk28 : chunk 28 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private abbrev chunk29 : chunk 29 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private abbrev chunk30 : chunk 30 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private abbrev chunk31 : chunk 31 = true := by decide +kernel

private abbrev chunkValid (k : ℕ) (h : k < 32) : chunk k=true := by
  interval_cases k
  · exact chunk0
  · exact chunk1
  · exact chunk2
  · exact chunk3
  · exact chunk4
  · exact chunk5
  · exact chunk6
  · exact chunk7
  · exact chunk8
  · exact chunk9
  · exact chunk10
  · exact chunk11
  · exact chunk12
  · exact chunk13
  · exact chunk14
  · exact chunk15
  · exact chunk16
  · exact chunk17
  · exact chunk18
  · exact chunk19
  · exact chunk20
  · exact chunk21
  · exact chunk22
  · exact chunk23
  · exact chunk24
  · exact chunk25
  · exact chunk26
  · exact chunk27
  · exact chunk28
  · exact chunk29
  · exact chunk30
  · exact chunk31

theorem membership (r : ℕ) (hr : r < 16) (j : ℕ) (lo : 1 ≤ j) (hi : j ≤ 1024) :
    let g := groupAt r j
    contains (parts j g.side) (band g) = true := by
  let k := (j-1)/32
  have hk : k < 32 := by dsimp [k]; omega
  have step := chunkValid k hk
  let a := 32*k+1
  have low : a ≤ j := by dsimp [a,k]; omega
  have high : j < a+32 := by dsimp [a,k]; omega
  have idx := run_sound (count:=32) (start:=a) (w:=257^a) (d:=2^(257^a:ℕ).log2) rfl rfl step j low high
  apply wider (j:=j) (r:=r) hr
  cases sb : (groupAt r j).side
  · exact (Bool.and_eq_true_iff.mp idx).1
  · exact (Bool.and_eq_true_iff.mp idx).2

theorem rational_membership (r : ℕ) (hr : r < 16) (j : ℕ) (lo : 1 ≤ j) (hi : j ≤ 1024) :
    let g := groupAt r j
    let c := CutNormalization1052.mantissa j ((257 ^ j).log2)
    let f := 1 + 1 / (2 : ℚ) ^ 100
    (g.lo : ℚ) / (2 : ℚ) ^ 128 ≤ (if g.side = false then c / f else 2 / (c * f)) ∧
      (if g.side = false then c * f else (2 / c) * f) ≤ (g.hi : ℚ) / (2 : ℚ) ^ 128 := by
  have h := within_sound j (groupAt r j).side (band (groupAt r j)) (membership r hr j lo hi)
  simpa only [rationalLow, rationalHigh, band, Nat.cast_pow, Nat.cast_ofNat] using h

end CutWeightGroupMembership1052

/- Kernel verification of the grouped abundance exclusions. -/

namespace CutGroups1052
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev proof15g0 : test 15 ((row15[0]?).getD default) = true := by decide +kernel
end CutGroups1052
namespace CutGroups1052
def rowCertified15 : rowOK 15 = true := by
  change (test 15 ((row15[0]?).getD default) && true) = true
  simp only [proof15g0,Bool.true_and]
end CutGroups1052


namespace CutGroups1052
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev proof7g0 : test 7 ((row7[0]?).getD default) = true := by decide +kernel
end CutGroups1052
namespace CutGroups1052
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev proof7g1 : test 7 ((row7[1]?).getD default) = true := by decide +kernel
end CutGroups1052
namespace CutGroups1052
def rowCertified7 : rowOK 7 = true := by
  change (test 7 ((row7[0]?).getD default) && (test 7 ((row7[1]?).getD default) && true)) = true
  simp only [proof7g0,proof7g1,Bool.true_and]
end CutGroups1052


namespace CutGroups1052
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev proof4g0 : test 4 ((row4[0]?).getD default) = true := by decide +kernel
end CutGroups1052
namespace CutGroups1052
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev proof4g1 : test 4 ((row4[1]?).getD default) = true := by decide +kernel
end CutGroups1052
namespace CutGroups1052
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev proof4g2 : test 4 ((row4[2]?).getD default) = true := by decide +kernel
end CutGroups1052
namespace CutGroups1052
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev proof4g3 : test 4 ((row4[3]?).getD default) = true := by decide +kernel
end CutGroups1052
namespace CutGroups1052
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev proof4g4 : test 4 ((row4[4]?).getD default) = true := by decide +kernel
end CutGroups1052
namespace CutGroups1052
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev proof4g5 : test 4 ((row4[5]?).getD default) = true := by decide +kernel
end CutGroups1052
namespace CutGroups1052
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev proof4g6 : test 4 ((row4[6]?).getD default) = true := by decide +kernel
end CutGroups1052
namespace CutGroups1052
def rowCertified4 : rowOK 4 = true := by
  change (test 4 ((row4[0]?).getD default) && (test 4 ((row4[1]?).getD default) && (test 4 ((row4[2]?).getD default) && (test 4 ((row4[3]?).getD default) && (test 4 ((row4[4]?).getD default) && (test 4 ((row4[5]?).getD default) && (test 4 ((row4[6]?).getD default) && true))))))) = true
  simp only [proof4g0,proof4g1,proof4g2,proof4g3,proof4g4,proof4g5,proof4g6,Bool.true_and]
end CutGroups1052


namespace CutGroups1052
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev proof8g0 : test 8 ((row8[0]?).getD default) = true := by decide +kernel
end CutGroups1052
namespace CutGroups1052
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev proof8g1 : test 8 ((row8[1]?).getD default) = true := by decide +kernel
end CutGroups1052
namespace CutGroups1052
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev proof8g2 : test 8 ((row8[2]?).getD default) = true := by decide +kernel
end CutGroups1052
namespace CutGroups1052
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev proof8g3 : test 8 ((row8[3]?).getD default) = true := by decide +kernel
end CutGroups1052
namespace CutGroups1052
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev proof8g4 : test 8 ((row8[4]?).getD default) = true := by decide +kernel
end CutGroups1052
namespace CutGroups1052
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev proof8g5 : test 8 ((row8[5]?).getD default) = true := by decide +kernel
end CutGroups1052
namespace CutGroups1052
def rowCertified8 : rowOK 8 = true := by
  change (test 8 ((row8[0]?).getD default) && (test 8 ((row8[1]?).getD default) && (test 8 ((row8[2]?).getD default) && (test 8 ((row8[3]?).getD default) && (test 8 ((row8[4]?).getD default) && (test 8 ((row8[5]?).getD default) && true)))))) = true
  simp only [proof8g0,proof8g1,proof8g2,proof8g3,proof8g4,proof8g5,Bool.true_and]
end CutGroups1052


namespace CutGroups1052
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev proof0g0 : test 0 ((row0[0]?).getD default) = true := by decide +kernel
end CutGroups1052
namespace CutGroups1052
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev proof0g1 : test 0 ((row0[1]?).getD default) = true := by decide +kernel
end CutGroups1052
namespace CutGroups1052
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev proof0g2 : test 0 ((row0[2]?).getD default) = true := by decide +kernel
end CutGroups1052
namespace CutGroups1052
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev proof0g3 : test 0 ((row0[3]?).getD default) = true := by decide +kernel
end CutGroups1052
namespace CutGroups1052
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev proof0g4 : test 0 ((row0[4]?).getD default) = true := by decide +kernel
end CutGroups1052
namespace CutGroups1052
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev proof0g5 : test 0 ((row0[5]?).getD default) = true := by decide +kernel
end CutGroups1052
namespace CutGroups1052
def rowCertified0 : rowOK 0 = true := by
  change (test 0 ((row0[0]?).getD default) && (test 0 ((row0[1]?).getD default) && (test 0 ((row0[2]?).getD default) && (test 0 ((row0[3]?).getD default) && (test 0 ((row0[4]?).getD default) && (test 0 ((row0[5]?).getD default) && true)))))) = true
  simp only [proof0g0,proof0g1,proof0g2,proof0g3,proof0g4,proof0g5,Bool.true_and]
end CutGroups1052


namespace CutGroups1052
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev proof10g0 : test 10 ((row10[0]?).getD default) = true := by decide +kernel
end CutGroups1052
namespace CutGroups1052
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev proof10g1 : test 10 ((row10[1]?).getD default) = true := by decide +kernel
end CutGroups1052
namespace CutGroups1052
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev proof10g2 : test 10 ((row10[2]?).getD default) = true := by decide +kernel
end CutGroups1052
namespace CutGroups1052
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev proof10g3 : test 10 ((row10[3]?).getD default) = true := by decide +kernel
end CutGroups1052
namespace CutGroups1052
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev proof10g4 : test 10 ((row10[4]?).getD default) = true := by decide +kernel
end CutGroups1052
namespace CutGroups1052
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev proof10g5 : test 10 ((row10[5]?).getD default) = true := by decide +kernel
end CutGroups1052
namespace CutGroups1052
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev proof10g6 : test 10 ((row10[6]?).getD default) = true := by decide +kernel
end CutGroups1052
namespace CutGroups1052
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev proof10g7 : test 10 ((row10[7]?).getD default) = true := by decide +kernel
end CutGroups1052
namespace CutGroups1052
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev proof10g8 : test 10 ((row10[8]?).getD default) = true := by decide +kernel
end CutGroups1052
namespace CutGroups1052
def rowCertified10 : rowOK 10 = true := by
  change (test 10 ((row10[0]?).getD default) && (test 10 ((row10[1]?).getD default) && (test 10 ((row10[2]?).getD default) && (test 10 ((row10[3]?).getD default) && (test 10 ((row10[4]?).getD default) && (test 10 ((row10[5]?).getD default) && (test 10 ((row10[6]?).getD default) && (test 10 ((row10[7]?).getD default) && (test 10 ((row10[8]?).getD default) && true))))))))) = true
  simp only [proof10g0,proof10g1,proof10g2,proof10g3,proof10g4,proof10g5,proof10g6,proof10g7,proof10g8,Bool.true_and]
end CutGroups1052


namespace CutGroups1052
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev proof13g0 : test 13 ((row13[0]?).getD default) = true := by decide +kernel
end CutGroups1052
namespace CutGroups1052
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev proof13g1 : test 13 ((row13[1]?).getD default) = true := by decide +kernel
end CutGroups1052
namespace CutGroups1052
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev proof13g2 : test 13 ((row13[2]?).getD default) = true := by decide +kernel
end CutGroups1052
namespace CutGroups1052
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev proof13g3 : test 13 ((row13[3]?).getD default) = true := by decide +kernel
end CutGroups1052
namespace CutGroups1052
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev proof13g4 : test 13 ((row13[4]?).getD default) = true := by decide +kernel
end CutGroups1052
namespace CutGroups1052
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev proof13g5 : test 13 ((row13[5]?).getD default) = true := by decide +kernel
end CutGroups1052
namespace CutGroups1052
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev proof13g6 : test 13 ((row13[6]?).getD default) = true := by decide +kernel
end CutGroups1052
namespace CutGroups1052
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev proof13g7 : test 13 ((row13[7]?).getD default) = true := by decide +kernel
end CutGroups1052
namespace CutGroups1052
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev proof13g8 : test 13 ((row13[8]?).getD default) = true := by decide +kernel
end CutGroups1052
namespace CutGroups1052
def rowCertified13 : rowOK 13 = true := by
  change (test 13 ((row13[0]?).getD default) && (test 13 ((row13[1]?).getD default) && (test 13 ((row13[2]?).getD default) && (test 13 ((row13[3]?).getD default) && (test 13 ((row13[4]?).getD default) && (test 13 ((row13[5]?).getD default) && (test 13 ((row13[6]?).getD default) && (test 13 ((row13[7]?).getD default) && (test 13 ((row13[8]?).getD default) && true))))))))) = true
  simp only [proof13g0,proof13g1,proof13g2,proof13g3,proof13g4,proof13g5,proof13g6,proof13g7,proof13g8,Bool.true_and]
end CutGroups1052


namespace CutGroups1052
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev proof14g0 : test 14 ((row14[0]?).getD default) = true := by decide +kernel
end CutGroups1052
namespace CutGroups1052
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev proof14g1 : test 14 ((row14[1]?).getD default) = true := by decide +kernel
end CutGroups1052
namespace CutGroups1052
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev proof14g2 : test 14 ((row14[2]?).getD default) = true := by decide +kernel
end CutGroups1052
namespace CutGroups1052
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev proof14g3 : test 14 ((row14[3]?).getD default) = true := by decide +kernel
end CutGroups1052
namespace CutGroups1052
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev proof14g4 : test 14 ((row14[4]?).getD default) = true := by decide +kernel
end CutGroups1052
namespace CutGroups1052
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev proof14g5 : test 14 ((row14[5]?).getD default) = true := by decide +kernel
end CutGroups1052
namespace CutGroups1052
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev proof14g6 : test 14 ((row14[6]?).getD default) = true := by decide +kernel
end CutGroups1052
namespace CutGroups1052
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev proof14g7 : test 14 ((row14[7]?).getD default) = true := by decide +kernel
end CutGroups1052
/- Split replay of one color exclusion certificate. -/
namespace CutGroupBranch14g81052
open CutGroups1052 CutForest1052 CutReplay1052
private def lo : ℚ := (659233920548816271831971419742634061033:ℚ) / scale
private def hi : ℚ := (659233920548816271831971419743674148768:ℚ) / scale
private def x0 : Finset ℕ := (starting 14).2
private def x1 : Finset ℕ := insert 1213 x0
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev gap0 : clearFast x0 1000 (1213-1) = true := by decide +kernel
private def x2 : Finset ℕ := insert 1783 x0
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev gap1 : clearFast x0 1213 (1783-1) = true := by decide +kernel
private def x3 : Finset ℕ := insert 4111 x0
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev gap2 : clearFast x0 1783 (4111-1) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done3 : check lo hi t7914 x0 4111 = true := by decide +kernel
private def x4 : Finset ℕ := insert 8191 x3
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev gap4 : clearFast x3 4111 (8191-1) = true := by decide +kernel
private def x5 : Finset ℕ := insert 8221 x3
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev gap5 : clearFast x3 8191 (8221-1) = true := by decide +kernel
private def x6 : Finset ℕ := insert 16447 x3
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev gap6 : clearFast x3 8221 (16447-1) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done7 : check lo hi t7923 x3 16447 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done8 : check lo hi t7932 x6 16447 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done6 : check lo hi t7933 x3 8221 = true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨gap6, done7⟩, done8⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done9 : check lo hi t0 x5 8221 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done5 : check lo hi t7934 x3 8191 = true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨gap5, done6⟩, done9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done10 : check lo hi t0 x4 8191 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done4 : check lo hi t7935 x3 4111 = true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨gap4, done5⟩, done10⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done2 : check lo hi t7936 x0 1783 = true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨gap2, done3⟩, done4⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done11 : check lo hi t0 x2 1783 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done1 : check lo hi t7937 x0 1213 = true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨gap1, done2⟩, done11⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done12 : check lo hi t0 x1 1213 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done0 : check lo hi t7938 x0 1000 = true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨gap0, done1⟩, done12⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem result : test 14 ((row14[8]?).getD default) = true := done0
end CutGroupBranch14g81052

namespace CutGroups1052
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev proof14g9 : test 14 ((row14[9]?).getD default) = true := by decide +kernel
end CutGroups1052
namespace CutGroups1052
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev proof14g10 : test 14 ((row14[10]?).getD default) = true := by decide +kernel
end CutGroups1052
namespace CutGroups1052
def rowCertified14 : rowOK 14 = true := by
  change (test 14 ((row14[0]?).getD default) && (test 14 ((row14[1]?).getD default) && (test 14 ((row14[2]?).getD default) && (test 14 ((row14[3]?).getD default) && (test 14 ((row14[4]?).getD default) && (test 14 ((row14[5]?).getD default) && (test 14 ((row14[6]?).getD default) && (test 14 ((row14[7]?).getD default) && (test 14 ((row14[8]?).getD default) && (test 14 ((row14[9]?).getD default) && (test 14 ((row14[10]?).getD default) && true))))))))))) = true
  simp only [proof14g0,proof14g1,proof14g2,proof14g3,proof14g4,proof14g5,proof14g6,proof14g7,CutGroupBranch14g81052.result,proof14g9,proof14g10,Bool.true_and]
end CutGroups1052


namespace CutGroups1052
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev proof5g0 : test 5 ((row5[0]?).getD default) = true := by decide +kernel
end CutGroups1052
namespace CutGroups1052
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev proof5g1 : test 5 ((row5[1]?).getD default) = true := by decide +kernel
end CutGroups1052
namespace CutGroups1052
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev proof5g2 : test 5 ((row5[2]?).getD default) = true := by decide +kernel
end CutGroups1052
namespace CutGroups1052
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev proof5g3 : test 5 ((row5[3]?).getD default) = true := by decide +kernel
end CutGroups1052
/- Split replay of one color exclusion certificate. -/
namespace CutGroupBranch5g41052
open CutGroups1052 CutForest1052 CutReplay1052
private def lo : ℚ := (390920882122243652218488986420277523119:ℚ) / scale
private def hi : ℚ := (390920882122243652218488986420894287522:ℚ) / scale
private def x0 : Finset ℕ := (starting 5).1
private def x1 : Finset ℕ := insert 1783 x0
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev gap0 : clearFast x0 1000 (1783-1) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done1 : check lo hi t3942 x0 1783 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done2 : check lo hi t3983 x1 1783 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done0 : check lo hi t3984 x0 1000 = true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨gap0, done1⟩, done2⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem result : test 5 ((row5[4]?).getD default) = true := done0
end CutGroupBranch5g41052

namespace CutGroups1052
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev proof5g5 : test 5 ((row5[5]?).getD default) = true := by decide +kernel
end CutGroups1052
namespace CutGroups1052
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev proof5g6 : test 5 ((row5[6]?).getD default) = true := by decide +kernel
end CutGroups1052
namespace CutGroups1052
def rowCertified5 : rowOK 5 = true := by
  change (test 5 ((row5[0]?).getD default) && (test 5 ((row5[1]?).getD default) && (test 5 ((row5[2]?).getD default) && (test 5 ((row5[3]?).getD default) && (test 5 ((row5[4]?).getD default) && (test 5 ((row5[5]?).getD default) && (test 5 ((row5[6]?).getD default) && true))))))) = true
  simp only [proof5g0,proof5g1,proof5g2,proof5g3,CutGroupBranch5g41052.result,proof5g5,proof5g6,Bool.true_and]
end CutGroups1052


namespace CutGroups1052
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev proof6g0 : test 6 ((row6[0]?).getD default) = true := by decide +kernel
end CutGroups1052
/- Split replay of one color exclusion certificate. -/
namespace CutGroupBranch6g11052
open CutGroups1052 CutForest1052 CutReplay1052
private def lo : ℚ := (403960031920080637892459689653558170345:ℚ) / scale
private def hi : ℚ := (403960031920080637892459689654195506899:ℚ) / scale
private def x0 : Finset ℕ := (starting 6).2
private def x1 : Finset ℕ := insert 1783 x0
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev gap0 : clearFast x0 1000 (1783-1) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done1 : check lo hi t4015 x0 1783 = true := by decide +kernel
private def x2 : Finset ℕ := insert 4111 x1
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev gap2 : clearFast x1 1783 (4111-1) = true := by decide +kernel
private def x3 : Finset ℕ := insert 7927 x1
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev gap3 : clearFast x1 4111 (7927-1) = true := by decide +kernel
private def x4 : Finset ℕ := insert 8191 x1
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev gap4 : clearFast x1 7927 (8191-1) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done5 : check lo hi t2969 x1 8191 = true := by decide +kernel
private def x5 : Finset ℕ := insert 16381 x4
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev gap6 : clearFast x4 8191 (16381-1) = true := by decide +kernel
private def x6 : Finset ℕ := insert 16447 x4
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev gap7 : clearFast x4 16381 (16447-1) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done8 : check lo hi t226 x4 16447 = true := by decide +kernel
private def x7 : Finset ℕ := insert 131071 x6
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev gap9 : clearFast x6 16447 (131071-1) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done10 : check lo hi t4022 x6 131071 = true := by decide +kernel
private def x8 : Finset ℕ := insert 228223 x7
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev gap11 : clearFast x7 131071 (228223-1) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done12 : check lo hi t4031 x7 228223 = true := by decide +kernel
private def x9 : Finset ℕ := insert 262111 x8
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev gap13 : clearFast x8 228223 (262111-1) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done14 : check lo hi t4042 x8 262111 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done15 : check lo hi t4058 x9 262111 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done13 : check lo hi t4059 x8 228223 = true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨gap13, done14⟩, done15⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done11 : check lo hi t4060 x7 131071 = true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨gap11, done12⟩, done13⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done9 : check lo hi t4061 x6 16447 = true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨gap9, done10⟩, done11⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done7 : check lo hi t4062 x4 16381 = true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨gap7, done8⟩, done9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done16 : check lo hi t4068 x5 16381 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done6 : check lo hi t4069 x4 8191 = true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨gap6, done7⟩, done16⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done4 : check lo hi t4070 x1 7927 = true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨gap4, done5⟩, done6⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done17 : check lo hi t4080 x3 7927 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done3 : check lo hi t4081 x1 4111 = true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨gap3, done4⟩, done17⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done18 : check lo hi t0 x2 4111 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done2 : check lo hi t4082 x1 1783 = true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨gap2, done3⟩, done18⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done0 : check lo hi t4083 x0 1000 = true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨gap0, done1⟩, done2⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem result : test 6 ((row6[1]?).getD default) = true := done0
end CutGroupBranch6g11052

namespace CutGroups1052
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev proof6g2 : test 6 ((row6[2]?).getD default) = true := by decide +kernel
end CutGroups1052
namespace CutGroups1052
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev proof6g3 : test 6 ((row6[3]?).getD default) = true := by decide +kernel
end CutGroups1052
namespace CutGroups1052
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev proof6g4 : test 6 ((row6[4]?).getD default) = true := by decide +kernel
end CutGroups1052
namespace CutGroups1052
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev proof6g5 : test 6 ((row6[5]?).getD default) = true := by decide +kernel
end CutGroups1052
namespace CutGroups1052
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev proof6g6 : test 6 ((row6[6]?).getD default) = true := by decide +kernel
end CutGroups1052
namespace CutGroups1052
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev proof6g7 : test 6 ((row6[7]?).getD default) = true := by decide +kernel
end CutGroups1052
namespace CutGroups1052
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev proof6g8 : test 6 ((row6[8]?).getD default) = true := by decide +kernel
end CutGroups1052
namespace CutGroups1052
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev proof6g9 : test 6 ((row6[9]?).getD default) = true := by decide +kernel
end CutGroups1052
namespace CutGroups1052
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev proof6g10 : test 6 ((row6[10]?).getD default) = true := by decide +kernel
end CutGroups1052
namespace CutGroups1052
def rowCertified6 : rowOK 6 = true := by
  change (test 6 ((row6[0]?).getD default) && (test 6 ((row6[1]?).getD default) && (test 6 ((row6[2]?).getD default) && (test 6 ((row6[3]?).getD default) && (test 6 ((row6[4]?).getD default) && (test 6 ((row6[5]?).getD default) && (test 6 ((row6[6]?).getD default) && (test 6 ((row6[7]?).getD default) && (test 6 ((row6[8]?).getD default) && (test 6 ((row6[9]?).getD default) && (test 6 ((row6[10]?).getD default) && true))))))))))) = true
  simp only [proof6g0,CutGroupBranch6g11052.result,proof6g2,proof6g3,proof6g4,proof6g5,proof6g6,proof6g7,proof6g8,proof6g9,proof6g10,Bool.true_and]
end CutGroups1052


namespace CutGroups1052
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev proof12g0 : test 12 ((row12[0]?).getD default) = true := by decide +kernel
end CutGroups1052
namespace CutGroups1052
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev proof12g1 : test 12 ((row12[1]?).getD default) = true := by decide +kernel
end CutGroups1052
namespace CutGroups1052
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev proof12g2 : test 12 ((row12[2]?).getD default) = true := by decide +kernel
end CutGroups1052
namespace CutGroups1052
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev proof12g3 : test 12 ((row12[3]?).getD default) = true := by decide +kernel
end CutGroups1052
namespace CutGroups1052
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev proof12g4 : test 12 ((row12[4]?).getD default) = true := by decide +kernel
end CutGroups1052
/- Split replay of one color exclusion certificate. -/
namespace CutGroupBranch12g51052
open CutGroups1052 CutForest1052 CutReplay1052
private def lo : ℚ := (403305490338867832368177712177133879144:ℚ) / scale
private def hi : ℚ := (403305490338867832368177712177770183014:ℚ) / scale
private def x0 : Finset ℕ := (starting 12).1
private def x1 : Finset ℕ := insert 1783 x0
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev gap0 : clearFast x0 1000 (1783-1) = true := by decide +kernel
private def x2 : Finset ℕ := insert 3967 x0
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev gap1 : clearFast x0 1783 (3967-1) = true := by decide +kernel
private def x3 : Finset ℕ := insert 4111 x0
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev gap2 : clearFast x0 3967 (4111-1) = true := by decide +kernel
private def x4 : Finset ℕ := insert 8191 x0
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev gap3 : clearFast x0 4111 (8191-1) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done4 : check lo hi t7625 x0 8191 = true := by decide +kernel
private def x5 : Finset ℕ := insert 16381 x4
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev gap5 : clearFast x4 8191 (16381-1) = true := by decide +kernel
private def x6 : Finset ℕ := insert 16447 x4
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev gap6 : clearFast x4 16381 (16447-1) = true := by decide +kernel
private def x7 : Finset ℕ := insert 63487 x4
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev gap7 : clearFast x4 16447 (63487-1) = true := by decide +kernel
private def x8 : Finset ℕ := insert 131071 x4
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev gap8 : clearFast x4 63487 (131071-1) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done9 : check lo hi t7712 x4 131071 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done10 : check lo hi t7720 x8 131071 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done8 : check lo hi t7721 x4 63487 = true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨gap8, done9⟩, done10⟩
private def x9 : Finset ℕ := insert 131071 x7
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev gap11 : clearFast x7 63487 (131071-1) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done12 : check lo hi t7726 x7 131071 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done13 : check lo hi t7738 x9 131071 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done11 : check lo hi t7739 x7 63487 = true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨gap11, done12⟩, done13⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done7 : check lo hi t7740 x4 16447 = true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨gap7, done8⟩, done11⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done14 : check lo hi t0 x6 16447 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done6 : check lo hi t7741 x4 16381 = true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨gap6, done7⟩, done14⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done15 : check lo hi t0 x5 16381 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done5 : check lo hi t7742 x4 8191 = true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨gap5, done6⟩, done15⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done3 : check lo hi t7743 x0 4111 = true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨gap3, done4⟩, done5⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done16 : check lo hi t0 x3 4111 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done2 : check lo hi t7744 x0 3967 = true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨gap2, done3⟩, done16⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done17 : check lo hi t0 x2 3967 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done1 : check lo hi t7745 x0 1783 = true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨gap1, done2⟩, done17⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done18 : check lo hi t0 x1 1783 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done0 : check lo hi t7746 x0 1000 = true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨gap0, done1⟩, done18⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem result : test 12 ((row12[5]?).getD default) = true := done0
end CutGroupBranch12g51052

namespace CutGroups1052
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev proof12g6 : test 12 ((row12[6]?).getD default) = true := by decide +kernel
end CutGroups1052
namespace CutGroups1052
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev proof12g7 : test 12 ((row12[7]?).getD default) = true := by decide +kernel
end CutGroups1052
namespace CutGroups1052
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev proof12g8 : test 12 ((row12[8]?).getD default) = true := by decide +kernel
end CutGroups1052
namespace CutGroups1052
def rowCertified12 : rowOK 12 = true := by
  change (test 12 ((row12[0]?).getD default) && (test 12 ((row12[1]?).getD default) && (test 12 ((row12[2]?).getD default) && (test 12 ((row12[3]?).getD default) && (test 12 ((row12[4]?).getD default) && (test 12 ((row12[5]?).getD default) && (test 12 ((row12[6]?).getD default) && (test 12 ((row12[7]?).getD default) && (test 12 ((row12[8]?).getD default) && true))))))))) = true
  simp only [proof12g0,proof12g1,proof12g2,proof12g3,proof12g4,CutGroupBranch12g51052.result,proof12g6,proof12g7,proof12g8,Bool.true_and]
end CutGroups1052


namespace CutGroups1052
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev proof3g0 : test 3 ((row3[0]?).getD default) = true := by decide +kernel
end CutGroups1052
namespace CutGroups1052
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev proof3g1 : test 3 ((row3[1]?).getD default) = true := by decide +kernel
end CutGroups1052
namespace CutGroups1052
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev proof3g2 : test 3 ((row3[2]?).getD default) = true := by decide +kernel
end CutGroups1052
namespace CutGroups1052
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev proof3g3 : test 3 ((row3[3]?).getD default) = true := by decide +kernel
end CutGroups1052
namespace CutGroups1052
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev proof3g4 : test 3 ((row3[4]?).getD default) = true := by decide +kernel
end CutGroups1052
/- Split replay of one color exclusion certificate. -/
namespace CutGroupBranch3g51052
open CutGroups1052 CutForest1052 CutReplay1052
private def lo : ℚ := (351863001928652263891171151979376326100:ℚ) / scale
private def hi : ℚ := (351863001928652263891171151979931468033:ℚ) / scale
private def x0 : Finset ℕ := (starting 3).1
private def x1 : Finset ℕ := insert 4111 x0
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev gap0 : clearFast x0 1000 (4111-1) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done1 : check lo hi t757 x0 4111 = true := by decide +kernel
private def x2 : Finset ℕ := insert 7927 x1
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev gap2 : clearFast x1 4111 (7927-1) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done3 : check lo hi t3494 x1 7927 = true := by decide +kernel
private def x3 : Finset ℕ := insert 8191 x2
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev gap4 : clearFast x2 7927 (8191-1) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done5 : check lo hi t3495 x2 8191 = true := by decide +kernel
private def x4 : Finset ℕ := insert 8221 x3
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev gap6 : clearFast x3 8191 (8221-1) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done7 : check lo hi t3501 x3 8221 = true := by decide +kernel
private def x5 : Finset ℕ := insert 16381 x4
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev gap8 : clearFast x4 8221 (16381-1) = true := by decide +kernel
private def x6 : Finset ℕ := insert 16447 x4
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev gap9 : clearFast x4 16381 (16447-1) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done10 : check lo hi t758 x4 16447 = true := by decide +kernel
private def x7 : Finset ℕ := insert 131071 x6
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev gap11 : clearFast x6 16447 (131071-1) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done12 : check lo hi t3840 x6 131071 = true := by decide +kernel
private def x8 : Finset ℕ := insert 262111 x7
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev gap13 : clearFast x7 131071 (262111-1) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done14 : check lo hi t3856 x7 262111 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done15 : check lo hi t3868 x8 262111 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done13 : check lo hi t3869 x7 131071 = true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨gap13, done14⟩, done15⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done11 : check lo hi t3870 x6 16447 = true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨gap11, done12⟩, done13⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done9 : check lo hi t3871 x4 16381 = true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨gap9, done10⟩, done11⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done16 : check lo hi t3875 x5 16381 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done8 : check lo hi t3876 x4 8221 = true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨gap8, done9⟩, done16⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done6 : check lo hi t3877 x3 8191 = true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨gap6, done7⟩, done8⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done4 : check lo hi t3878 x2 7927 = true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨gap4, done5⟩, done6⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done2 : check lo hi t3879 x1 4111 = true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨gap2, done3⟩, done4⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done0 : check lo hi t3880 x0 1000 = true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨gap0, done1⟩, done2⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem result : test 3 ((row3[5]?).getD default) = true := done0
end CutGroupBranch3g51052

namespace CutGroups1052
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev proof3g6 : test 3 ((row3[6]?).getD default) = true := by decide +kernel
end CutGroups1052
namespace CutGroups1052
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev proof3g7 : test 3 ((row3[7]?).getD default) = true := by decide +kernel
end CutGroups1052
namespace CutGroups1052
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev proof3g8 : test 3 ((row3[8]?).getD default) = true := by decide +kernel
end CutGroups1052
namespace CutGroups1052
def rowCertified3 : rowOK 3 = true := by
  change (test 3 ((row3[0]?).getD default) && (test 3 ((row3[1]?).getD default) && (test 3 ((row3[2]?).getD default) && (test 3 ((row3[3]?).getD default) && (test 3 ((row3[4]?).getD default) && (test 3 ((row3[5]?).getD default) && (test 3 ((row3[6]?).getD default) && (test 3 ((row3[7]?).getD default) && (test 3 ((row3[8]?).getD default) && true))))))))) = true
  simp only [proof3g0,proof3g1,proof3g2,proof3g3,proof3g4,CutGroupBranch3g51052.result,proof3g6,proof3g7,proof3g8,Bool.true_and]
end CutGroups1052


namespace CutGroups1052
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev proof2g0 : test 2 ((row2[0]?).getD default) = true := by decide +kernel
end CutGroups1052
namespace CutGroups1052
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev proof2g1 : test 2 ((row2[1]?).getD default) = true := by decide +kernel
end CutGroups1052
namespace CutGroups1052
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev proof2g2 : test 2 ((row2[2]?).getD default) = true := by decide +kernel
end CutGroups1052
namespace CutGroups1052
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev proof2g3 : test 2 ((row2[3]?).getD default) = true := by decide +kernel
end CutGroups1052
namespace CutGroups1052
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev proof2g4 : test 2 ((row2[4]?).getD default) = true := by decide +kernel
end CutGroups1052
namespace CutGroups1052
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev proof2g5 : test 2 ((row2[5]?).getD default) = true := by decide +kernel
end CutGroups1052
namespace CutGroups1052
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev proof2g6 : test 2 ((row2[6]?).getD default) = true := by decide +kernel
end CutGroups1052
/- Split replay of one color exclusion certificate. -/
namespace CutGroupBranch2g71052
open CutGroups1052 CutForest1052 CutReplay1052
private def lo : ℚ := (592314704820871574392678108906238223490:ℚ) / scale
private def hi : ℚ := (592314704820871574392678108907172731319:ℚ) / scale
private def x0 : Finset ℕ := (starting 2).1
private def x1 : Finset ℕ := insert 4111 x0
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev gap0 : clearFast x0 1000 (4111-1) = true := by decide +kernel
private def x2 : Finset ℕ := insert 7927 x0
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev gap1 : clearFast x0 4111 (7927-1) = true := by decide +kernel
private def x3 : Finset ℕ := insert 8191 x0
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev gap2 : clearFast x0 7927 (8191-1) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done3 : check lo hi t2978 x0 8191 = true := by decide +kernel
private def x4 : Finset ℕ := insert 16381 x3
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev gap4 : clearFast x3 8191 (16381-1) = true := by decide +kernel
private def x5 : Finset ℕ := insert 16447 x3
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev gap5 : clearFast x3 16381 (16447-1) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done6 : check lo hi t3191 x3 16447 = true := by decide +kernel
private def x6 : Finset ℕ := insert 19531 x5
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev gap7 : clearFast x5 16447 (19531-1) = true := by decide +kernel
private def x7 : Finset ℕ := insert 37657 x5
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev gap8 : clearFast x5 19531 (37657-1) = true := by decide +kernel
private def x8 : Finset ℕ := insert 131071 x5
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev gap9 : clearFast x5 37657 (131071-1) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done10 : check lo hi t3224 x5 131071 = true := by decide +kernel
private def x9 : Finset ℕ := insert 262111 x8
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev gap11 : clearFast x8 131071 (262111-1) = true := by decide +kernel
private def x10 : Finset ℕ := insert 263167 x8
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev gap12 : clearFast x8 262111 (263167-1) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done13 : check lo hi t3246 x8 263167 = true := by decide +kernel
private def x11 : Finset ℕ := insert 524287 x10
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev gap14 : clearFast x10 263167 (524287-1) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done15 : check lo hi t3257 x10 524287 = true := by decide +kernel
private def x12 : Finset ℕ := insert 528391 x11
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev gap16 : clearFast x11 524287 (528391-1) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done17 : check lo hi t3261 x11 528391 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done18 : check lo hi t3298 x12 528391 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done16 : check lo hi t3299 x11 524287 = true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨gap16, done17⟩, done18⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done14 : check lo hi t3300 x10 263167 = true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨gap14, done15⟩, done16⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done12 : check lo hi t3301 x8 262111 = true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨gap12, done13⟩, done14⟩
private def x13 : Finset ℕ := insert 263167 x9
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev gap19 : clearFast x9 262111 (263167-1) = true := by decide +kernel
private def x14 : Finset ℕ := insert 524221 x9
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev gap20 : clearFast x9 263167 (524221-1) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done21 : check lo hi t3308 x9 524221 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done22 : check lo hi t3314 x14 524221 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done20 : check lo hi t3315 x9 263167 = true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨gap20, done21⟩, done22⟩
private def x15 : Finset ℕ := insert 524221 x13
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev gap23 : clearFast x13 263167 (524221-1) = true := by decide +kernel
private def x16 : Finset ℕ := insert 524287 x13
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev gap24 : clearFast x13 524221 (524287-1) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done25 : check lo hi t3322 x13 524287 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done26 : check lo hi t3342 x16 524287 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done24 : check lo hi t3343 x13 524221 = true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨gap24, done25⟩, done26⟩
private def x17 : Finset ℕ := insert 524287 x15
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev gap27 : clearFast x15 524221 (524287-1) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done28 : check lo hi t3346 x15 524287 = true := by decide +kernel
private def x18 : Finset ℕ := insert 528391 x17
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev gap29 : clearFast x17 524287 (528391-1) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done30 : check lo hi t3353 x17 528391 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done31 : check lo hi t3371 x18 528391 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done29 : check lo hi t3372 x17 524287 = true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨gap29, done30⟩, done31⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done27 : check lo hi t3373 x15 524221 = true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨gap27, done28⟩, done29⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done23 : check lo hi t3374 x13 263167 = true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨gap23, done24⟩, done27⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done19 : check lo hi t3375 x9 262111 = true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨gap19, done20⟩, done23⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done11 : check lo hi t3376 x8 131071 = true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨gap11, done12⟩, done19⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done9 : check lo hi t3377 x5 37657 = true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨gap9, done10⟩, done11⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done32 : check lo hi t0 x7 37657 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done8 : check lo hi t3378 x5 19531 = true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨gap8, done9⟩, done32⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done33 : check lo hi t0 x6 19531 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done7 : check lo hi t3379 x5 16447 = true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨gap7, done8⟩, done33⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done5 : check lo hi t3380 x3 16381 = true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨gap5, done6⟩, done7⟩
private def x19 : Finset ℕ := insert 16447 x4
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev gap34 : clearFast x4 16381 (16447-1) = true := by decide +kernel
private def x20 : Finset ℕ := insert 19531 x4
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev gap35 : clearFast x4 16447 (19531-1) = true := by decide +kernel
private def x21 : Finset ℕ := insert 37657 x4
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev gap36 : clearFast x4 19531 (37657-1) = true := by decide +kernel
private def x22 : Finset ℕ := insert 131071 x4
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev gap37 : clearFast x4 37657 (131071-1) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done38 : check lo hi t3394 x4 131071 = true := by decide +kernel
private def x23 : Finset ℕ := insert 263167 x22
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev gap39 : clearFast x22 131071 (263167-1) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done40 : check lo hi t3406 x22 263167 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done41 : check lo hi t3435 x23 263167 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done39 : check lo hi t3436 x22 131071 = true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨gap39, done40⟩, done41⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done37 : check lo hi t3437 x4 37657 = true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨gap37, done38⟩, done39⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done42 : check lo hi t0 x21 37657 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done36 : check lo hi t3438 x4 19531 = true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨gap36, done37⟩, done42⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done43 : check lo hi t0 x20 19531 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done35 : check lo hi t3439 x4 16447 = true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨gap35, done36⟩, done43⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done44 : check lo hi t0 x19 16447 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done34 : check lo hi t3440 x4 16381 = true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨gap34, done35⟩, done44⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done4 : check lo hi t3441 x3 8191 = true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨gap4, done5⟩, done34⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done2 : check lo hi t3442 x0 7927 = true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨gap2, done3⟩, done4⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done45 : check lo hi t3465 x2 7927 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done1 : check lo hi t3466 x0 4111 = true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨gap1, done2⟩, done45⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done46 : check lo hi t0 x1 4111 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done0 : check lo hi t3467 x0 1000 = true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨gap0, done1⟩, done46⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem result : test 2 ((row2[7]?).getD default) = true := done0
end CutGroupBranch2g71052

namespace CutGroups1052
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev proof2g8 : test 2 ((row2[8]?).getD default) = true := by decide +kernel
end CutGroups1052
namespace CutGroups1052
def rowCertified2 : rowOK 2 = true := by
  change (test 2 ((row2[0]?).getD default) && (test 2 ((row2[1]?).getD default) && (test 2 ((row2[2]?).getD default) && (test 2 ((row2[3]?).getD default) && (test 2 ((row2[4]?).getD default) && (test 2 ((row2[5]?).getD default) && (test 2 ((row2[6]?).getD default) && (test 2 ((row2[7]?).getD default) && (test 2 ((row2[8]?).getD default) && true))))))))) = true
  simp only [proof2g0,proof2g1,proof2g2,proof2g3,proof2g4,proof2g5,proof2g6,CutGroupBranch2g71052.result,proof2g8,Bool.true_and]
end CutGroups1052


namespace CutGroups1052
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev proof11g0 : test 11 ((row11[0]?).getD default) = true := by decide +kernel
end CutGroups1052
namespace CutGroups1052
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev proof11g1 : test 11 ((row11[1]?).getD default) = true := by decide +kernel
end CutGroups1052
namespace CutGroups1052
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev proof11g2 : test 11 ((row11[2]?).getD default) = true := by decide +kernel
end CutGroups1052
namespace CutGroups1052
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev proof11g3 : test 11 ((row11[3]?).getD default) = true := by decide +kernel
end CutGroups1052
namespace CutGroups1052
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev proof11g4 : test 11 ((row11[4]?).getD default) = true := by decide +kernel
end CutGroups1052
namespace CutGroups1052
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev proof11g5 : test 11 ((row11[5]?).getD default) = true := by decide +kernel
end CutGroups1052
namespace CutGroups1052
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev proof11g6 : test 11 ((row11[6]?).getD default) = true := by decide +kernel
end CutGroups1052
/- Split replay of one color exclusion certificate. -/
namespace CutGroupBranch11g71052
open CutGroups1052 CutForest1052 CutReplay1052
private def lo : ℚ := (574126047002233050674754513565197087302:ℚ) / scale
private def hi : ℚ := (574126047002233050674754513566102898489:ℚ) / scale
private def x0 : Finset ℕ := (starting 11).1
private def x1 : Finset ℕ := insert 1213 x0
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev gap0 : clearFast x0 1000 (1213-1) = true := by decide +kernel
private def x2 : Finset ℕ := insert 4111 x0
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev gap1 : clearFast x0 1213 (4111-1) = true := by decide +kernel
private def x3 : Finset ℕ := insert 8191 x0
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev gap2 : clearFast x0 4111 (8191-1) = true := by decide +kernel
private def x4 : Finset ℕ := insert 16447 x0
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev gap3 : clearFast x0 8191 (16447-1) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done4 : check lo hi t5535 x0 16447 = true := by decide +kernel
private def x5 : Finset ℕ := insert 19423 x4
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev gap5 : clearFast x4 16447 (19423-1) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done6 : check lo hi t3474 x4 19423 = true := by decide +kernel
private def x6 : Finset ℕ := insert 131071 x5
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev gap7 : clearFast x5 19423 (131071-1) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done8 : check lo hi t5927 x5 131071 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done9 : check lo hi t5963 x6 131071 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done7 : check lo hi t5964 x5 19423 = true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨gap7, done8⟩, done9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done5 : check lo hi t5965 x4 16447 = true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨gap5, done6⟩, done7⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done3 : check lo hi t5966 x0 8191 = true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨gap3, done4⟩, done5⟩
private def x7 : Finset ℕ := insert 16381 x3
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev gap10 : clearFast x3 8191 (16381-1) = true := by decide +kernel
private def x8 : Finset ℕ := insert 16447 x3
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev gap11 : clearFast x3 16381 (16447-1) = true := by decide +kernel
private def x9 : Finset ℕ := insert 19423 x3
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev gap12 : clearFast x3 16447 (19423-1) = true := by decide +kernel
private def x10 : Finset ℕ := insert 131071 x3
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev gap13 : clearFast x3 19423 (131071-1) = true := by decide +kernel
private def x11 : Finset ℕ := insert 262111 x3
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev gap14 : clearFast x3 131071 (262111-1) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done15 : check lo hi t6021 x3 262111 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done16 : check lo hi t6653 x11 262111 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done14 : check lo hi t6654 x3 131071 = true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨gap14, done15⟩, done16⟩
private def x12 : Finset ℕ := insert 262111 x10
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev gap17 : clearFast x10 131071 (262111-1) = true := by decide +kernel
private def x13 : Finset ℕ := insert 263167 x10
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev gap18 : clearFast x10 262111 (263167-1) = true := by decide +kernel
private def x14 : Finset ℕ := insert 524287 x10
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev gap19 : clearFast x10 263167 (524287-1) = true := by decide +kernel
private def x15 : Finset ℕ := insert 528391 x10
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev gap20 : clearFast x10 524287 (528391-1) = true := by decide +kernel
private def x16 : Finset ℕ := insert 1048447 x10
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev gap21 : clearFast x10 528391 (1048447-1) = true := by decide +kernel
private def x17 : Finset ℕ := insert 2113567 x10
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev gap22 : clearFast x10 1048447 (2113567-1) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done23 : check lo hi t6084 x10 2113567 = true := by decide +kernel
private def x18 : Finset ℕ := insert 4194271 x17
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev gap24 : clearFast x17 2113567 (4194271-1) = true := by decide +kernel
private def x19 : Finset ℕ := insert 9943873 x17
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev gap25 : clearFast x17 4194271 (9943873-1) = true := by decide +kernel
private def x20 : Finset ℕ := insert 16842751 x17
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev gap26 : clearFast x17 9943873 (16842751-1) = true := by decide +kernel
private def x21 : Finset ℕ := insert 67108351 x17
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev gap27 : clearFast x17 16842751 (67108351-1) = true := by decide +kernel
private def x22 : Finset ℕ := insert 134725567 x17
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev gap28 : clearFast x17 67108351 (134725567-1) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done29 : check lo hi t6675 x17 134725567 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done30 : check lo hi t7540 x22 134725567 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done28 : check lo hi t7541 x17 67108351 = true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨gap28, done29⟩, done30⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done31 : check lo hi t0 x21 67108351 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done27 : check lo hi t7542 x17 16842751 = true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨gap27, done28⟩, done31⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done32 : check lo hi t0 x20 16842751 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done26 : check lo hi t7543 x17 9943873 = true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨gap26, done27⟩, done32⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done33 : check lo hi t0 x19 9943873 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done25 : check lo hi t7544 x17 4194271 = true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨gap25, done26⟩, done33⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done34 : check lo hi t0 x18 4194271 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done24 : check lo hi t7545 x17 2113567 = true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨gap24, done25⟩, done34⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done22 : check lo hi t7546 x10 1048447 = true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨gap22, done23⟩, done24⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done35 : check lo hi t0 x16 1048447 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done21 : check lo hi t7547 x10 528391 = true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨gap21, done22⟩, done35⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done36 : check lo hi t0 x15 528391 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done20 : check lo hi t7548 x10 524287 = true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨gap20, done21⟩, done36⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done37 : check lo hi t0 x14 524287 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done19 : check lo hi t7549 x10 263167 = true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨gap19, done20⟩, done37⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done38 : check lo hi t0 x13 263167 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done18 : check lo hi t7550 x10 262111 = true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨gap18, done19⟩, done38⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done39 : check lo hi t0 x12 262111 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done17 : check lo hi t7551 x10 131071 = true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨gap17, done18⟩, done39⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done13 : check lo hi t7552 x3 19423 = true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨gap13, done14⟩, done17⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done40 : check lo hi t0 x9 19423 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done12 : check lo hi t7553 x3 16447 = true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨gap12, done13⟩, done40⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done41 : check lo hi t0 x8 16447 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done11 : check lo hi t7554 x3 16381 = true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨gap11, done12⟩, done41⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done42 : check lo hi t0 x7 16381 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done10 : check lo hi t7555 x3 8191 = true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨gap10, done11⟩, done42⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done2 : check lo hi t7556 x0 4111 = true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨gap2, done3⟩, done10⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done43 : check lo hi t0 x2 4111 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done1 : check lo hi t7557 x0 1213 = true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨gap1, done2⟩, done43⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done44 : check lo hi t0 x1 1213 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done0 : check lo hi t7558 x0 1000 = true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨gap0, done1⟩, done44⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem result : test 11 ((row11[7]?).getD default) = true := done0
end CutGroupBranch11g71052

namespace CutGroups1052
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev proof11g8 : test 11 ((row11[8]?).getD default) = true := by decide +kernel
end CutGroups1052
namespace CutGroups1052
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev proof11g9 : test 11 ((row11[9]?).getD default) = true := by decide +kernel
end CutGroups1052
namespace CutGroups1052
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev proof11g10 : test 11 ((row11[10]?).getD default) = true := by decide +kernel
end CutGroups1052
namespace CutGroups1052
def rowCertified11 : rowOK 11 = true := by
  change (test 11 ((row11[0]?).getD default) && (test 11 ((row11[1]?).getD default) && (test 11 ((row11[2]?).getD default) && (test 11 ((row11[3]?).getD default) && (test 11 ((row11[4]?).getD default) && (test 11 ((row11[5]?).getD default) && (test 11 ((row11[6]?).getD default) && (test 11 ((row11[7]?).getD default) && (test 11 ((row11[8]?).getD default) && (test 11 ((row11[9]?).getD default) && (test 11 ((row11[10]?).getD default) && true))))))))))) = true
  simp only [proof11g0,proof11g1,proof11g2,proof11g3,proof11g4,proof11g5,proof11g6,CutGroupBranch11g71052.result,proof11g8,proof11g9,proof11g10,Bool.true_and]
end CutGroups1052


namespace CutGroups1052
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev proof9g0 : test 9 ((row9[0]?).getD default) = true := by decide +kernel
end CutGroups1052
namespace CutGroups1052
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev proof9g1 : test 9 ((row9[1]?).getD default) = true := by decide +kernel
end CutGroups1052
namespace CutGroups1052
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev proof9g2 : test 9 ((row9[2]?).getD default) = true := by decide +kernel
end CutGroups1052
/- Split replay of one color exclusion certificate. -/
namespace CutGroupBranch9g31052
open CutGroups1052 CutForest1052 CutReplay1052
private def lo : ℚ := (351347478370613614569598781384298190673:ℚ) / scale
private def hi : ℚ := (351347478370613614569598781384852519253:ℚ) / scale
private def x0 : Finset ℕ := (starting 9).2
private def x1 : Finset ℕ := insert 3967 x0
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev gap0 : clearFast x0 1000 (3967-1) = true := by decide +kernel
private def x2 : Finset ℕ := insert 4111 x0
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev gap1 : clearFast x0 3967 (4111-1) = true := by decide +kernel
private def x3 : Finset ℕ := insert 8191 x0
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev gap2 : clearFast x0 4111 (8191-1) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done3 : check lo hi t4379 x0 8191 = true := by decide +kernel
private def x4 : Finset ℕ := insert 16381 x3
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev gap4 : clearFast x3 8191 (16381-1) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done5 : check lo hi t4402 x3 16381 = true := by decide +kernel
private def x5 : Finset ℕ := insert 16447 x4
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev gap6 : clearFast x4 16381 (16447-1) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done7 : check lo hi t4403 x4 16447 = true := by decide +kernel
private def x6 : Finset ℕ := insert 63487 x5
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev gap8 : clearFast x5 16447 (63487-1) = true := by decide +kernel
private def x7 : Finset ℕ := insert 131071 x5
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev gap9 : clearFast x5 63487 (131071-1) = true := by decide +kernel
private def x8 : Finset ℕ := insert 253951 x5
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev gap10 : clearFast x5 131071 (253951-1) = true := by decide +kernel
private def x9 : Finset ℕ := insert 263167 x5
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev gap11 : clearFast x5 253951 (263167-1) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done12 : check lo hi t4419 x5 263167 = true := by decide +kernel
private def x10 : Finset ℕ := insert 524287 x9
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev gap13 : clearFast x9 263167 (524287-1) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done14 : check lo hi t4430 x9 524287 = true := by decide +kernel
private def x11 : Finset ℕ := insert 528391 x10
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev gap15 : clearFast x10 524287 (528391-1) = true := by decide +kernel
private def x12 : Finset ℕ := insert 1019713 x10
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev gap16 : clearFast x10 528391 (1019713-1) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done17 : check lo hi t4492 x10 1019713 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done18 : check lo hi t5016 x12 1019713 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done16 : check lo hi t5017 x10 528391 = true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨gap16, done17⟩, done18⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done19 : check lo hi t0 x11 528391 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done15 : check lo hi t5018 x10 524287 = true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨gap15, done16⟩, done19⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done13 : check lo hi t5019 x9 263167 = true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨gap13, done14⟩, done15⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done11 : check lo hi t5020 x5 253951 = true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨gap11, done12⟩, done13⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done20 : check lo hi t4560 x8 253951 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done10 : check lo hi t5021 x5 131071 = true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨gap10, done11⟩, done20⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done21 : check lo hi t0 x7 131071 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done9 : check lo hi t5022 x5 63487 = true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨gap9, done10⟩, done21⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done22 : check lo hi t0 x6 63487 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done8 : check lo hi t5023 x5 16447 = true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨gap8, done9⟩, done22⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done6 : check lo hi t5024 x4 16381 = true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨gap6, done7⟩, done8⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done4 : check lo hi t5025 x3 8191 = true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨gap4, done5⟩, done6⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done2 : check lo hi t5026 x0 4111 = true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨gap2, done3⟩, done4⟩
private def x13 : Finset ℕ := insert 8191 x2
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev gap23 : clearFast x2 4111 (8191-1) = true := by decide +kernel
private def x14 : Finset ℕ := insert 8221 x2
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev gap24 : clearFast x2 8191 (8221-1) = true := by decide +kernel
private def x15 : Finset ℕ := insert 16447 x2
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev gap25 : clearFast x2 8221 (16447-1) = true := by decide +kernel
private def x16 : Finset ℕ := insert 32887 x2
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev gap26 : clearFast x2 16447 (32887-1) = true := by decide +kernel
private def x17 : Finset ℕ := insert 63487 x2
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev gap27 : clearFast x2 32887 (63487-1) = true := by decide +kernel
private def x18 : Finset ℕ := insert 131071 x2
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev gap28 : clearFast x2 63487 (131071-1) = true := by decide +kernel
private def x19 : Finset ℕ := insert 253951 x2
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev gap29 : clearFast x2 131071 (253951-1) = true := by decide +kernel
private def x20 : Finset ℕ := insert 263167 x2
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev gap30 : clearFast x2 253951 (263167-1) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done31 : check lo hi t4576 x2 263167 = true := by decide +kernel
private def x21 : Finset ℕ := insert 524287 x20
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev gap32 : clearFast x20 263167 (524287-1) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done33 : check lo hi t4584 x20 524287 = true := by decide +kernel
private def x22 : Finset ℕ := insert 528391 x21
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev gap34 : clearFast x21 524287 (528391-1) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done35 : check lo hi t4613 x21 528391 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done36 : check lo hi t5061 x22 528391 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done34 : check lo hi t5062 x21 524287 = true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨gap34, done35⟩, done36⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done32 : check lo hi t5063 x20 263167 = true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨gap32, done33⟩, done34⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done30 : check lo hi t5064 x2 253951 = true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨gap30, done31⟩, done32⟩
private def x23 : Finset ℕ := insert 263167 x19
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev gap37 : clearFast x19 253951 (263167-1) = true := by decide +kernel
private def x24 : Finset ℕ := insert 507901 x19
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev gap38 : clearFast x19 263167 (507901-1) = true := by decide +kernel
private def x25 : Finset ℕ := insert 524287 x19
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev gap39 : clearFast x19 507901 (524287-1) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done40 : check lo hi t5075 x19 524287 = true := by decide +kernel
private def x26 : Finset ℕ := insert 528391 x25
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev gap41 : clearFast x25 524287 (528391-1) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done42 : check lo hi t5107 x25 528391 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done43 : check lo hi t5171 x26 528391 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done41 : check lo hi t5172 x25 524287 = true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨gap41, done42⟩, done43⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done39 : check lo hi t5173 x19 507901 = true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨gap39, done40⟩, done41⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done44 : check lo hi t5186 x24 507901 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done38 : check lo hi t5187 x19 263167 = true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨gap38, done39⟩, done44⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done45 : check lo hi t5223 x23 263167 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done37 : check lo hi t5224 x19 253951 = true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨gap37, done38⟩, done45⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done29 : check lo hi t5225 x2 131071 = true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨gap29, done30⟩, done37⟩
private def x27 : Finset ℕ := insert 253951 x18
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev gap46 : clearFast x18 131071 (253951-1) = true := by decide +kernel
private def x28 : Finset ℕ := insert 263167 x18
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev gap47 : clearFast x18 253951 (263167-1) = true := by decide +kernel
private def x29 : Finset ℕ := insert 524287 x18
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev gap48 : clearFast x18 263167 (524287-1) = true := by decide +kernel
private def x30 : Finset ℕ := insert 528391 x18
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev gap49 : clearFast x18 524287 (528391-1) = true := by decide +kernel
private def x31 : Finset ℕ := insert 2113567 x18
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev gap50 : clearFast x18 528391 (2113567-1) = true := by decide +kernel
private def x32 : Finset ℕ := insert 4095037 x18
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev gap51 : clearFast x18 2113567 (4095037-1) = true := by decide +kernel
private def x33 : Finset ℕ := insert 4194271 x18
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev gap52 : clearFast x18 4095037 (4194271-1) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done53 : check lo hi t5245 x18 4194271 = true := by decide +kernel
private def x34 : Finset ℕ := insert 4226107 x33
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev gap54 : clearFast x33 4194271 (4226107-1) = true := by decide +kernel
private def x35 : Finset ℕ := insert 16842751 x33
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev gap55 : clearFast x33 4226107 (16842751-1) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done56 : check lo hi t5249 x33 16842751 = true := by decide +kernel
private def x36 : Finset ℕ := insert 16904431 x35
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev gap57 : clearFast x35 16842751 (16904431-1) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done58 : check lo hi t5257 x35 16904431 = true := by decide +kernel
private def x37 : Finset ℕ := insert 33554167 x36
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev gap59 : clearFast x36 16904431 (33554167-1) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done60 : check lo hi t5236 x36 33554167 = true := by decide +kernel
private def x38 : Finset ℕ := insert 134742007 x37
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev gap61 : clearFast x37 33554167 (134742007-1) = true := by decide +kernel
private def x39 : Finset ℕ := insert 260046847 x37
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev gap62 : clearFast x37 134742007 (260046847-1) = true := by decide +kernel
private def x40 : Finset ℕ := insert 1073733343 x37
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev gap63 : clearFast x37 260046847 (1073733343-1) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done64 : check lo hi t5282 x37 1073733343 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done65 : check lo hi t5322 x40 1073733343 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done63 : check lo hi t5323 x37 260046847 = true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨gap63, done64⟩, done65⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done66 : check lo hi t0 x39 260046847 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done62 : check lo hi t5324 x37 134742007 = true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨gap62, done63⟩, done66⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done67 : check lo hi t0 x38 134742007 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done61 : check lo hi t5325 x37 33554167 = true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨gap61, done62⟩, done67⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done59 : check lo hi t5326 x36 16904431 = true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨gap59, done60⟩, done61⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done57 : check lo hi t5327 x35 16842751 = true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨gap57, done58⟩, done59⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done55 : check lo hi t5328 x33 4226107 = true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨gap55, done56⟩, done57⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done68 : check lo hi t0 x34 4226107 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done54 : check lo hi t5329 x33 4194271 = true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨gap54, done55⟩, done68⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done52 : check lo hi t5330 x18 4095037 = true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨gap52, done53⟩, done54⟩
private def x41 : Finset ℕ := insert 4194271 x32
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev gap69 : clearFast x32 4095037 (4194271-1) = true := by decide +kernel
private def x42 : Finset ℕ := insert 4226107 x32
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev gap70 : clearFast x32 4194271 (4226107-1) = true := by decide +kernel
private def x43 : Finset ℕ := insert 16842751 x32
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev gap71 : clearFast x32 4226107 (16842751-1) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done72 : check lo hi t5331 x32 16842751 = true := by decide +kernel
private def x44 : Finset ℕ := insert 16904431 x43
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev gap73 : clearFast x43 16842751 (16904431-1) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done74 : check lo hi t5332 x43 16904431 = true := by decide +kernel
private def x45 : Finset ℕ := insert 67108351 x44
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev gap75 : clearFast x44 16904431 (67108351-1) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done76 : check lo hi t1036 x44 67108351 = true := by decide +kernel
private def x46 : Finset ℕ := insert 134742007 x45
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev gap77 : clearFast x45 67108351 (134742007-1) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done78 : check lo hi t4310 x45 134742007 = true := by decide +kernel
private def x47 : Finset ℕ := insert 269484013 x46
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev gap79 : clearFast x46 134742007 (269484013-1) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done80 : check lo hi t5365 x46 269484013 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done81 : check lo hi t5390 x47 269484013 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done79 : check lo hi t5391 x46 134742007 = true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨gap79, done80⟩, done81⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done77 : check lo hi t5392 x45 67108351 = true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨gap77, done78⟩, done79⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done75 : check lo hi t5393 x44 16904431 = true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨gap75, done76⟩, done77⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done73 : check lo hi t5394 x43 16842751 = true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨gap73, done74⟩, done75⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done71 : check lo hi t5395 x32 4226107 = true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨gap71, done72⟩, done73⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done82 : check lo hi t0 x42 4226107 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done70 : check lo hi t5396 x32 4194271 = true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨gap70, done71⟩, done82⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done83 : check lo hi t0 x41 4194271 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done69 : check lo hi t5397 x32 4095037 = true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨gap69, done70⟩, done83⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done51 : check lo hi t5398 x18 2113567 = true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨gap51, done52⟩, done69⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done84 : check lo hi t0 x31 2113567 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done50 : check lo hi t5399 x18 528391 = true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨gap50, done51⟩, done84⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done85 : check lo hi t0 x30 528391 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done49 : check lo hi t5400 x18 524287 = true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨gap49, done50⟩, done85⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done86 : check lo hi t0 x29 524287 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done48 : check lo hi t5401 x18 263167 = true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨gap48, done49⟩, done86⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done87 : check lo hi t0 x28 263167 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done47 : check lo hi t5402 x18 253951 = true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨gap47, done48⟩, done87⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done88 : check lo hi t0 x27 253951 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done46 : check lo hi t5403 x18 131071 = true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨gap46, done47⟩, done88⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done28 : check lo hi t5404 x2 63487 = true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨gap28, done29⟩, done46⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done89 : check lo hi t0 x17 63487 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done27 : check lo hi t5405 x2 32887 = true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨gap27, done28⟩, done89⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done90 : check lo hi t0 x16 32887 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done26 : check lo hi t5406 x2 16447 = true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨gap26, done27⟩, done90⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done91 : check lo hi t0 x15 16447 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done25 : check lo hi t5407 x2 8221 = true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨gap25, done26⟩, done91⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done92 : check lo hi t0 x14 8221 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done24 : check lo hi t5408 x2 8191 = true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨gap24, done25⟩, done92⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done93 : check lo hi t0 x13 8191 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done23 : check lo hi t5409 x2 4111 = true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨gap23, done24⟩, done93⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done1 : check lo hi t5410 x0 3967 = true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨gap1, done2⟩, done23⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done94 : check lo hi t0 x1 3967 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev done0 : check lo hi t5411 x0 1000 = true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨gap0, done1⟩, done94⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem result : test 9 ((row9[3]?).getD default) = true := done0
end CutGroupBranch9g31052

namespace CutGroups1052
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev proof9g4 : test 9 ((row9[4]?).getD default) = true := by decide +kernel
end CutGroups1052
namespace CutGroups1052
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev proof9g5 : test 9 ((row9[5]?).getD default) = true := by decide +kernel
end CutGroups1052
namespace CutGroups1052
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev proof9g6 : test 9 ((row9[6]?).getD default) = true := by decide +kernel
end CutGroups1052
namespace CutGroups1052
def rowCertified9 : rowOK 9 = true := by
  change (test 9 ((row9[0]?).getD default) && (test 9 ((row9[1]?).getD default) && (test 9 ((row9[2]?).getD default) && (test 9 ((row9[3]?).getD default) && (test 9 ((row9[4]?).getD default) && (test 9 ((row9[5]?).getD default) && (test 9 ((row9[6]?).getD default) && true))))))) = true
  simp only [proof9g0,proof9g1,proof9g2,CutGroupBranch9g31052.result,proof9g4,proof9g5,proof9g6,Bool.true_and]
end CutGroups1052

namespace CutFinish1052
open Finset CutForest1052 CutGroups1052

theorem certifiedWhole : WholeCertified := by
  intro P X r st row band
  apply CutReplay1052.globalCoverage r st _ band
  rwa [← PrefixAgreement1052.raw_agreement]

theorem certifiedColors (allOK : ∀ i : Fin 16, rowOK i.val = true) : ColorsCertified := by
  intro Y X V W ry rx sy sx pair j jl ju exactBand
  have same : CutColorPrefix1052.states = CutReplay1052.cutRows := by rfl
  rw [same] at pair
  obtain ⟨r,hr,eq⟩ := List.getElem_of_mem pair
  have hr16 : r < 16 := hr
  have start : starting r = (V,W) := by
    simp only [starting,List.getElem?_eq_getElem hr,Option.getD_some,eq]
  have stateY : State Y (starting r).1 1000 := by simpa [start] using sy
  have stateX : State X (starting r).2 1000 := by simpa [start] using sx
  have hits := CutWeightGroupMembership1052.rational_membership r hr16 j jl ju
  dsimp only at hits exactBand
  let g := groupAt r j
  have band : if g.side then (g.lo:ℚ)/scale ≤ mass Y ∧ mass Y ≤ (g.hi:ℚ)/scale
      else (g.lo:ℚ)/scale ≤ mass X ∧ mass X ≤ (g.hi:ℚ)/scale := by
    obtain ⟨y1,y2,x1,x2⟩ := exactBand
    cases s : g.side with
    | false =>
      have h : (groupAt r j).side = false := s
      simp only [h,if_true] at hits
      simpa only [Bool.false_eq_true,if_false,g,scale,Nat.cast_pow,Nat.cast_ofNat] using
        And.intro (hits.1.trans x1) (x2.trans hits.2)
    | true =>
      have h : (groupAt r j).side = true := s
      simp only [h,Bool.true_eq_false,if_false] at hits
      simpa only [if_true,g,scale,Nat.cast_pow,Nat.cast_ofNat] using
        And.intro (hits.1.trans y1) (y2.trans hits.2)
  by_cases bound : mapAt r j < (groupsAt r).size
  · exact sound bound (allOK ⟨r,hr16⟩) ry rx stateY stateX band
  · have missing : g = default := by
      simp only [g,groupAt,Array.getElem?_eq_none (by omega : (groupsAt r).size ≤ mapAt r j),
        Option.getD_none]
    rw [missing] at band
    have upper : mass X ≤ 0 := by simpa [scale] using band.2
    exact (not_lt_of_ge upper) (Finset.prod_pos fun p _ => by positivity)

end CutFinish1052




/- Disjoint ordinary color classes exclude the 845th weight in the 991/first-block allocation. -/
namespace CutJoint8451052
open CutForest1052

private def precision : ℚ := 2^128
private def xLo : ℚ := 573373990838340469118155060850532116106/precision
private def xHi : ℚ := 573373990838340469118155060851436740758/precision
private def yLo : ℚ := 403897250616528629576915959026346631380/precision
private def yHi : ℚ := 403897250616528629576915959026983868882/precision
private def t0 : Cert := .high
private def t1 : Cert := .low 27932 1
private def t2 : Cert := .low 31383 1
private def t3 : Cert := .split 19531 t1 t2
private def t4 : Cert := .low 37068 1
private def t5 : Cert := .low 42437 1
private def t6 : Cert := .split 19531 t4 t5
private def t7 : Cert := .split 16447 t3 t6
private def t8 : Cert := .low 43682 1
private def t9 : Cert := .low 51334 1
private def t10 : Cert := .split 19531 t8 t9
private def t12 : Cert := .low 90747 2
private def t15 : Cert := .low 53124 1
private def t16 : Cert := .low 82192 2
private def t17 : Cert := .split 19531 t15 t16
private def t18 : Cert := .low 94778 2
private def t19 : Cert := .low 60154 1
private def t20 : Cert := .split 19531 t19 t12
private def t21 : Cert := .split 16447 t10 t20
private def t22 : Cert := .low 123257 2
private def t23 : Cert := .split 19531 t18 t22
private def t24 : Cert := .split 16447 t17 t23
private def t25 : Cert := .split 16381 t21 t24
private def t26 : Cert := .split 8191 t7 t25
private def t27 : Cert := .low 310911 2
private def t28 : Cert := .low 366420 2
private def t29 : Cert := .split 263167 t27 t28
private def t30 : Cert := .low 334924 2
private def t31 : Cert := .low 396753 2
private def t32 : Cert := .split 263167 t30 t31
private def t33 : Cert := .split 228223 t29 t32
private def t34 : Cert := .low 392657 2
private def t35 : Cert := .low 462943 2
private def t36 : Cert := .split 263167 t34 t35
private def t37 : Cert := .low 427697 2
private def t38 : Cert := .low 507720 2
private def t39 : Cert := .split 263167 t37 t38
private def t40 : Cert := .split 228223 t36 t39
private def t41 : Cert := .split 131071 t33 t40
private def t42 : Cert := .low 80002582 3
private def t43 : Cert := .low 89801626 3
private def t44 : Cert := .split 29326783 t42 t43
private def t45 : Cert := .low 106669952 3
private def t46 : Cert := .low 123277153 3
private def t47 : Cert := .split 29326783 t45 t46
private def t48 : Cert := .split 16842751 t44 t47
private def t49 : Cert := .low 372630129 3
private def t50 : Cert := .low 366078340 3
private def t51 : Cert := .split 234600007 t49 t50
private def t52 : Cert := .low 757756363 3
private def t53 : Cert := .split 29326783 t51 t52
private def t54 : Cert := .low 3498344575 3
private def t55 : Cert := .low 3996752090 3
private def t56 : Cert := .split 2164293631 t54 t55
private def t57 : Cert := .low 3998745305 3
private def t58 : Cert := .low 5154464321 4
private def t59 : Cert := .low 5336010015 4
private def t60 : Cert := .split 4328587261 t58 t59
private def t61 : Cert := .low 5641701070 4
private def t62 : Cert := .low 5847691292 4
private def t63 : Cert := .split 4328587261 t61 t62
private def t64 : Cert := .split 4311744511 t60 t63
private def t65 : Cert := .split 2164293631 t57 t64
private def t66 : Cert := .split 2147483647 t56 t65
private def t67 : Cert := .low 3729982120 3
private def t68 : Cert := .low 4279434635 3
private def t69 : Cert := .low 5048227154 4
private def t70 : Cert := .low 5233172683 4
private def t71 : Cert := .split 4328587261 t69 t70
private def t72 : Cert := .low 5551129076 4
private def t73 : Cert := .low 5762264090 4
private def t74 : Cert := .split 4328587261 t72 t73
private def t75 : Cert := .split 4311744511 t71 t74
private def t76 : Cert := .split 4172790781 t68 t75
private def t77 : Cert := .split 2164293631 t67 t76
private def t78 : Cert := .low 4281719855 3
private def t79 : Cert := .low 5051021792 4
private def t80 : Cert := .low 5554315217 4
private def t81 : Cert := .split 4311744511 t79 t80
private def t82 : Cert := .split 4172790781 t78 t81
private def t83 : Cert := .low 5545929582 4
private def t84 : Cert := .low 5756661753 4
private def t85 : Cert := .split 4328587261 t83 t84
private def t86 : Cert := .low 6086517263 4
private def t87 : Cert := .low 6326962522 4
private def t88 : Cert := .split 4328587261 t86 t87
private def t89 : Cert := .split 4311744511 t85 t88
private def t90 : Cert := .low 5764840274 4
private def t91 : Cert := .low 5992878978 4
private def t92 : Cert := .split 4328587261 t90 t91
private def t93 : Cert := .low 6336308283 4
private def t94 : Cert := .low 6597317462 4
private def t95 : Cert := .split 4328587261 t93 t94
private def t96 : Cert := .split 4311744511 t92 t95
private def t97 : Cert := .split 4172790781 t89 t96
private def t98 : Cert := .split 2164293631 t82 t97
private def t99 : Cert := .split 2147483647 t77 t98
private def t100 : Cert := .split 2086395391 t66 t99
private def t101 : Cert := .low 8392753824 4
private def t102 : Cert := .low 9617064026 4
private def t103 : Cert := .split 4311744511 t101 t102
private def t104 : Cert := .low 10356403353 4
private def t105 : Cert := .low 11222552605 4
private def t106 : Cert := .split 4328587261 t104 t105
private def t107 : Cert := .low 11950492433 4
private def t108 : Cert := .low 13041569819 4
private def t109 : Cert := .split 4328587261 t107 t108
private def t110 : Cert := .split 4311744511 t106 t109
private def t111 : Cert := .split 2164293631 t103 t110
private def t112 : Cert := .low 10368931953 4
private def t113 : Cert := .low 11966165288 4
private def t114 : Cert := .split 4311744511 t112 t113
private def t115 : Cert := .low 13055574607 4
private def t116 : Cert := .low 14368856915 4
private def t117 : Cert := .split 4328587261 t115 t116
private def t118 : Cert := .low 15245687310 4
private def t119 : Cert := .low 16951541836 4
private def t120 : Cert := .split 4328587261 t118 t119
private def t121 : Cert := .split 4311744511 t117 t120
private def t122 : Cert := .split 2164293631 t114 t121
private def t123 : Cert := .split 2147483647 t111 t122
private def t124 : Cert := .low 9744407061 4
private def t125 : Cert := .low 11296793707 4
private def t126 : Cert := .split 4311744511 t124 t125
private def t127 : Cert := .low 10597794621 4
private def t128 : Cert := .low 11083108229 4
private def t129 : Cert := .split 8345581561 t127 t128
private def t130 : Cert := .low 12377751270 4
private def t131 : Cert := .low 12999703303 4
private def t132 : Cert := .split 8345581561 t130 t131
private def t133 : Cert := .split 4311744511 t129 t132
private def t134 : Cert := .split 4172790781 t126 t133
private def t135 : Cert := .low 12330840577 4
private def t136 : Cert := .low 13578628310 4
private def t137 : Cert := .split 4328587261 t135 t136
private def t138 : Cert := .low 14460384788 4
private def t139 : Cert := .low 16089126415 4
private def t140 : Cert := .split 4328587261 t138 t139
private def t141 : Cert := .split 4311744511 t137 t140
private def t142 : Cert := .low 13630124951 4
private def t143 : Cert := .low 14388155410 4
private def t144 : Cert := .split 8345581561 t142 t143
private def t145 : Cert := .low 15171153040 4
private def t146 : Cert := .low 16116222072 4
private def t147 : Cert := .split 8345581561 t145 t146
private def t148 : Cert := .split 4328587261 t144 t147
private def t149 : Cert := .low 16157072754 4
private def t150 : Cert := .low 17164030906 4
private def t151 : Cert := .split 8345581561 t149 t150
private def t152 : Cert := .low 18217682192 4
private def t153 : Cert := .low 19508122912 4
private def t154 : Cert := .split 8345581561 t152 t153
private def t155 : Cert := .split 4328587261 t151 t154
private def t156 : Cert := .split 4311744511 t148 t155
private def t157 : Cert := .split 4172790781 t141 t156
private def t158 : Cert := .split 2164293631 t134 t157
private def t159 : Cert := .low 12348605780 4
private def t160 : Cert := .low 14483338654 4
private def t161 : Cert := .split 4311744511 t159 t160
private def t162 : Cert := .low 13651834480 4
private def t163 : Cert := .low 14412348952 4
private def t164 : Cert := .split 8345581561 t162 t163
private def t165 : Cert := .low 16185734484 4
private def t166 : Cert := .low 17196380113 4
private def t167 : Cert := .split 8345581561 t165 t166
private def t168 : Cert := .split 4311744511 t164 t167
private def t169 : Cert := .split 4172790781 t161 t168
private def t170 : Cert := .low 16110446588 4
private def t171 : Cert := .low 18158426404 4
private def t172 : Cert := .split 4328587261 t170 t171
private def t173 : Cert := .low 19268505203 4
private def t174 : Cert := .low 22076260928 4
private def t175 : Cert := .split 4328587261 t173 t174
private def t176 : Cert := .split 4311744511 t172 t175
private def t177 : Cert := .low 18245021541 4
private def t178 : Cert := .low 19539475909 4
private def t179 : Cert := .split 8345581561 t177 t178
private def t180 : Cert := .low 20916652338 4
private def t181 : Cert := .low 22635818416 4
private def t182 : Cert := .split 8345581561 t180 t181
private def t183 : Cert := .split 4328587261 t179 t182
private def t184 : Cert := .low 22197024818 4
private def t185 : Cert := .low 24022556346 4
private def t186 : Cert := .split 8345581561 t184 t185
private def t187 : Cert := .low 26007500162 4
private def t188 : Cert := .low 28549480387 4
private def t189 : Cert := .split 8345581561 t187 t188
private def t190 : Cert := .split 4328587261 t186 t189
private def t191 : Cert := .split 4311744511 t183 t190
private def t192 : Cert := .split 4172790781 t176 t191
private def t193 : Cert := .split 2164293631 t169 t192
private def t194 : Cert := .split 2147483647 t158 t193
private def t195 : Cert := .split 2086395391 t123 t194
private def t196 : Cert := .split 234600007 t100 t195
private def t197 : Cert := .low 104607568918 4
private def t198 : Cert := .low 103889937765 4
private def t199 : Cert := .split 58125671623 t197 t198
private def t200 : Cert := .low 190011155133 4
private def t201 : Cert := .split 7507656703 t199 t200
private def t202 : Cert := .low 512255469818 4
private def t203 : Cert := .low 577192150164 4
private def t204 : Cert := .low 631968677694 4
private def t205 : Cert := .split 558396211327 t203 t204
private def t206 : Cert := .low 616252120553 4
private def t207 : Cert := .low 676215233068 4
private def t208 : Cert := .split 558396211327 t206 t207
private def t209 : Cert := .split 275951648701 t205 t208
private def t210 : Cert := .split 137975824351 t202 t209
private def t211 : Cert := .low 552308665366 4
private def t212 : Cert := .low 634201180975 4
private def t213 : Cert := .low 700792497401 4
private def t214 : Cert := .split 558396211327 t212 t213
private def t215 : Cert := .low 684983492447 4
private def t216 : Cert := .low 759218954591 4
private def t217 : Cert := .split 558396211327 t215 t216
private def t218 : Cert := .split 275951648701 t214 t217
private def t219 : Cert := .split 137975824351 t211 t218
private def t220 : Cert := .split 120584404111 t210 t219
private def t221 : Cert := .low 656544877599 4
private def t222 : Cert := .low 726455641389 4
private def t223 : Cert := .split 558396211327 t221 t222
private def t224 : Cert := .low 775596580419 4
private def t225 : Cert := .low 864363336689 4
private def t226 : Cert := .split 558396211327 t224 t225
private def t227 : Cert := .low 852927527633 4
private def t228 : Cert := .low 955011268604 4
private def t229 : Cert := .split 558396211327 t227 t228
private def t230 : Cert := .split 275951648701 t226 t229
private def t231 : Cert := .split 137975824351 t223 t230
private def t232 : Cert := .split 58125671623 t220 t231
private def t233 : Cert := .split 7507656703 t232 t0
private def t234 : Cert := .split 4311744511 t201 t233
private def t235 : Cert := .split 2164293631 t234 t0
private def t236 : Cert := .split 2147483647 t235 t0
private def t237 : Cert := .split 2086395391 t236 t0
private def t238 : Cert := .split 269484013 t237 t0
private def t239 : Cert := .split 234600007 t238 t0
private def t240 : Cert := .split 134742007 t196 t239
private def t241 : Cert := .split 29326783 t240 t0
private def t242 : Cert := .split 16842751 t53 t241
private def t243 : Cert := .split 4074991 t48 t242
private def t244 : Cert := .split 2113567 t243 t0
private def t245 : Cert := .split 2029567 t244 t0
private def t246 : Cert := .split 528391 t245 t0
private def t247 : Cert := .split 524287 t246 t0
private def t248 : Cert := .split 263167 t247 t0
private def t249 : Cert := .split 228223 t248 t0
private def t250 : Cert := .split 131071 t249 t0
private def t251 : Cert := .split 16447 t41 t250
private def t252 : Cert := .split 8191 t251 t0
private def t253 : Cert := .split 7927 t252 t0
private def t254 : Cert := .split 4111 t253 t0
private def t255 : Cert := .low 24128 1
private def t256 : Cert := .low 30307 1
private def t257 : Cert := .split 16447 t255 t256
private def t258 : Cert := .low 34022 1
private def t259 : Cert := .low 43291 1
private def t260 : Cert := .split 16447 t258 t259
private def t261 : Cert := .low 38756 1
private def t262 : Cert := .low 50283 1
private def t263 : Cert := .split 16447 t261 t262
private def t264 : Cert := .split 16381 t260 t263
private def t265 : Cert := .split 8191 t257 t264
private def t266 : Cert := .low 30267 1
private def t267 : Cert := .low 39097 1
private def t268 : Cert := .split 16447 t266 t267
private def t269 : Cert := .low 45509 1
private def t270 : Cert := .low 73538 2
private def t271 : Cert := .split 16447 t269 t270
private def t272 : Cert := .low 54397 1
private def t273 : Cert := .low 91369 2
private def t274 : Cert := .split 16447 t272 t273
private def t275 : Cert := .split 16381 t271 t274
private def t276 : Cert := .split 8191 t268 t275
private def t277 : Cert := .split 7927 t265 t276
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private abbrev xAbsentVerified : check xLo xHi t26 {3,5,19} 4111 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private abbrev yPresentVerified : check yLo yHi t254 {7,31,223,991,1783} 1783 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private abbrev yAbsentVerified : check yLo yHi t277 {7,31,223,991} 4111 = true := by decide +kernel
private abbrev xNo := t26
private abbrev yYes := t254
private abbrev yNo := t277

def weight845 : ℚ := let p := (257:ℕ)^845; (p:ℚ)/((2:ℕ)^p.log2:ℕ)
def lower845 (c : ℚ) : ℚ := c*(2^100)/(2^100+1)
def upper845 (c : ℚ) : ℚ := c*(2^100+1)/(2^100)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private abbrev endpoints :
    xLo ≤ lower845 weight845 ∧ upper845 weight845 ≤ xHi ∧
    yLo ≤ lower845 (2/weight845) ∧ upper845 (2/weight845) ≤ yHi := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private abbrev gap {P X : Finset ℕ} {n m : ℕ} (r : Rules P) (s : State P X n)
    (empty : clearFast X n m=true) : State P X m :=
  advance r s (m:=m) (keep:=keep) (fun q hq _ => keep_prime r hq)
    (by intro q hq; rw [clearFast_sound empty] at hq; simp at hq)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private abbrev absent {P X : Finset ℕ} {p : ℕ} (s : State P X (p-1)) (h : p∉P) :
    State P X p := by
  refine ⟨s.1,?_⟩
  intro q hq qp
  have ne : q ≠ p := fun eq => h (eq ▸ hq)
  exact s.2 q hq (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private abbrev present {P X : Finset ℕ} {p : ℕ} (s : State P X (p-1)) (h : p∈P) :
    State P (insert p X) p := by
  refine ⟨Finset.insert_subset h s.1,?_⟩
  intro q hq qp
  rcases eq_or_lt_of_le qp with eq|lt
  · simp [eq]
  · exact Finset.mem_insert_of_mem (s.2 q hq (by omega))

/- The 4111 membership decision couples two otherwise independent
certificate replays. An X prefix missing 4111 already fails. If 4111 lies
in X, it cannot lie in Y; neither choice for 1783 in Y can then work. -/
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem exclude {PY PX : Finset ℕ} (ry : Rules PY) (rx : Rules PX) (dis : Disjoint PY PX)
    (sy : State PY {7,31,223,991} 1000) (sx : State PX {3,5,19} 1000)
    (wy : lower845 (2/weight845) ≤ mass PY ∧ mass PY ≤ upper845 (2/weight845))
    (wx : lower845 weight845 ≤ mass PX ∧ mass PX ≤ upper845 weight845) : False := by
  obtain ⟨xl,xh,yl,yh⟩ := endpoints
  have ybound := And.intro (yl.trans wy.1) (wy.2.trans yh)
  have xbound := And.intro (xl.trans wx.1) (wx.2.trans xh)
  by_cases hx : 4111∈PX
  · have ny : 4111∉PY := fun iy => Finset.disjoint_left.mp dis iy hx
    have pre : State PY {7,31,223,991} (1783-1) := gap ry sy (by decide +kernel)
    by_cases p : 1783∈PY
    · have eq : insert 1783 ({7,31,223,991}:Finset ℕ) = {7,31,223,991,1783} := by decide +kernel
      have ss := present pre p
      rw [eq] at ss
      exact check_sound ry ybound yYes _ _ ss yPresentVerified
    · have ss := absent pre p
      have late : State PY {7,31,223,991} (4111-1) := gap ry ss (by decide +kernel)
      exact check_sound ry ybound yNo _ _ (absent late ny) yAbsentVerified
  · have pre : State PX {3,5,19} (4111-1) := gap rx sx (by decide +kernel)
    exact check_sound rx xbound xNo _ _ (absent pre hx) xAbsentVerified

end CutJoint8451052





/- Replay the first color row using its disjoint prime allocation. -/

namespace CutFinish1052

open Finset CompulsoryCut CutForest1052 CutGroups1052 CutColorPrefix1052



def ColorsCertifiedDisjoint : Prop :=
  ∀ {Y X V W : Finset ℕ}, Rules Y → Rules X → Disjoint Y X → State Y V 1000 → State X W 1000 →
    (V,W) ∈ states → ∀ j : ℕ, 1 ≤ j → j ≤ 1024 →
    (let c := CutNormalization1052.mantissa j ((257^j).log2)
     let f := 1+1/(2:ℚ)^100
     2/(c*f) ≤ mass Y ∧ mass Y ≤ (2/c)*f ∧ c/f ≤ mass X ∧ mass X ≤ c*f) → False

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem solution_of_joint_certificates (whole : WholeCertified) (colors : ColorsCertifiedDisjoint) :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3_H2_R1.H1 := by
  intro _E
  refine ⟨88,?_⟩
  intro n hn repeated res _even _bound level
  by_contra! high
  have ha : 104 ≤ padicValNat 2 n := by omega
  have ha' : 104 ≤ n.factorization 2 := (Nat.factorization_def n Nat.prime_two) ▸ ha
  have he : 1024 ≤ n.factorization 257 := level ▸ Nat.mod_le _ _
  obtain ⟨pr,bal⟩ := ordinary_facts hn repeated
  obtain ⟨p3,p5,rem⟩ := CutResidue1052.actual_residue hn repeated (by omega)
  have rules := ActualRules1052.rules_of_balance pr rem bal
  have initial := Prefix1052.prefix_coverage rules.prime rules.residue rules.child
    rules.unique rules.square p3 p5
  have core := whole rules (ActualRules1052.prefix_state _ 1000) initial
    (ActualRules1052.mass_of_balance pr ha' he bal)
  obtain ⟨Y,j,sub,hj,hm,edges,pair,windows⟩ := CutColorPrefix1052.extract hn repeated ha level core
  obtain ⟨ry,rx⟩ := ActualRules1052.both_rules rules sub edges
  apply colors ry rx (Finset.disjoint_left.mpr (fun _ hy hp => (Finset.mem_sdiff.mp hp).2 hy)) (ActualRules1052.prefix_state _ 1000) (ActualRules1052.prefix_state _ 1000)
    pair j hj hm
  have yp := abundance_eq_prod (fun p hp => (ry.prime p hp).1.pos)
  have xp := abundance_eq_prod (fun p hp => (rx.prime p hp).1.pos)
  simpa only [yp,xp,mass] using windows



def Joint845 : Prop :=
  ∀ {PY PX : Finset ℕ}, Rules PY → Rules PX → Disjoint PY PX →
    State PY {7,31,223,991} 1000 → State PX {3,5,19} 1000 →
    (let c := CutNormalization1052.mantissa 845 ((257^845).log2)
     let f := 1+1/(2:ℚ)^100
     2/(c*f) ≤ mass PY ∧ mass PY ≤ (2/c)*f ∧ c/f ≤ mass PX ∧ mass PX ≤ c*f) → False

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev otherIndices :
    (List.range 8).all (fun i => decide (i=6) ||
      test 1 (((groupsAt 1)[i]?).getD default)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev groupSizeOne : (groupsAt 1).size=8 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev indexTable :
    (List.range 1024).all (fun k => decide (mapAt 1 (k+1) = 6 → k+1=845))=true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev indexUnique {j : ℕ} (jl : 1≤j) (ju : j≤1024) (idx : mapAt 1 j=6) : j=845 := by
  have tested := of_decide_eq_true (List.all_eq_true.mp indexTable (j-1)
    (List.mem_range.mpr (by omega)))
  rw [show j-1+1=j by omega] at tested
  exact tested idx

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev rowOneCovers {j : ℕ} (b : mapAt 1 j < 8) (idx : mapAt 1 j≠6) :
    test 1 (groupAt 1 j)=true := by
  have h := List.all_eq_true.mp otherIndices _ (List.mem_range.mpr b)
  simpa [groupAt,idx] using h

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private abbrev soundSelected {r j : ℕ} {PY PX : Finset ℕ}
    (checked : test r (groupAt r j)=true) (ry : Rules PY) (rx : Rules PX)
    (sy : State PY (starting r).1 1000) (sx : State PX (starting r).2 1000)
    (band : let g := groupAt r j
      if g.side then (g.lo:ℚ)/scale ≤ mass PY ∧ mass PY ≤ (g.hi:ℚ)/scale
      else (g.lo:ℚ)/scale ≤ mass PX ∧ mass PX ≤ (g.hi:ℚ)/scale) : False := by
  unfold test at checked
  dsimp only at band
  cases side : (groupAt r j).side
  · simp only [side,Bool.false_eq_true,if_false] at checked band
    exact check_sound rx band _ _ _ sx checked
  · simp only [side,if_true] at checked band
    exact check_sound ry band _ _ _ sy checked


set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem certifiedColorsJoint (joint : Joint845) (allOK : ∀ i : Fin 16, i.val ≠ 1 → rowOK i.val = true) : ColorsCertifiedDisjoint := by
  intro Y X V W ry rx dis sy sx pair j jl ju exactBand
  have same : CutColorPrefix1052.states = CutReplay1052.cutRows := by rfl
  rw [same] at pair
  obtain ⟨r,hr,eq⟩ := List.getElem_of_mem pair
  have hr16 : r < 16 := hr
  have start : starting r = (V,W) := by
    simp only [starting,List.getElem?_eq_getElem hr,Option.getD_some,eq]
  have stateY : State Y (starting r).1 1000 := by simpa [start] using sy
  have stateX : State X (starting r).2 1000 := by simpa [start] using sx
  by_cases special : r=1 ∧ j=845
  · obtain ⟨rfl,rfl⟩ := special
    exact joint ry rx dis stateY stateX exactBand
  have hits := CutWeightGroupMembership1052.rational_membership r hr16 j jl ju
  dsimp only at hits exactBand
  let g := groupAt r j
  have band : if g.side then (g.lo:ℚ)/scale ≤ mass Y ∧ mass Y ≤ (g.hi:ℚ)/scale
      else (g.lo:ℚ)/scale ≤ mass X ∧ mass X ≤ (g.hi:ℚ)/scale := by
    obtain ⟨y1,y2,x1,x2⟩ := exactBand
    cases s : g.side with
    | false =>
      have h : (groupAt r j).side = false := s
      simp only [h,if_true] at hits
      simpa only [Bool.false_eq_true,if_false,g,scale,Nat.cast_pow,Nat.cast_ofNat] using
        And.intro (hits.1.trans x1) (x2.trans hits.2)
    | true =>
      have h : (groupAt r j).side = true := s
      simp only [h,Bool.true_eq_false,if_false] at hits
      simpa only [if_true,g,scale,Nat.cast_pow,Nat.cast_ofNat] using
        And.intro (hits.1.trans y1) (y2.trans hits.2)
  by_cases bound : mapAt r j < (groupsAt r).size
  · by_cases row : r=1
    · subst r
      have notIndex : mapAt 1 j ≠ 6 := fun q => special ⟨rfl,indexUnique jl ju q⟩
      exact soundSelected (rowOneCovers (by simpa only [groupSizeOne] using bound) notIndex) ry rx stateY stateX band
    · exact sound bound (allOK ⟨r,hr16⟩ row) ry rx stateY stateX band
  · have missing : g = default := by
      simp only [g,groupAt,Array.getElem?_eq_none (by omega : (groupsAt r).size ≤ mapAt r j),
        Option.getD_none]
    rw [missing] at band
    have upper : mass X ≤ 0 := by simpa [scale] using band.2
    exact (not_lt_of_ge upper) (Finset.prod_pos fun p _ => by positivity)



end CutFinish1052

namespace CutFinish1052
open CutForest1052 CutJoint8451052
private abbrev joint845Built : Joint845 := by
  intro PY PX ry rx dis sy sx window
  obtain ⟨yl,yh,xl,xh⟩ := window
  have eqs :
      let c := CutNormalization1052.mantissa 845 ((257^845).log2)
      let f := 1+1/(2:ℚ)^100
      lower845 (2/weight845) = 2/(c*f) ∧ upper845 (2/weight845) = (2/c)*f ∧
      lower845 weight845 = c/f ∧ upper845 weight845 = c*f := by decide +kernel
  obtain ⟨a,b,c,d⟩ := eqs
  exact CutJoint8451052.exclude ry rx dis sy sx
    ⟨by simpa only [a] using yl,by simpa only [b] using yh⟩
    ⟨by simpa only [c] using xl,by simpa only [d] using xh⟩

theorem alternateSolution (whole : WholeCertified)
    (allOthers : ∀ i : Fin 16, i.val ≠ 1 → CutGroups1052.rowOK i.val = true) :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3_H2_R1.H1 :=
  solution_of_joint_certificates whole (certifiedColorsJoint joint845Built allOthers)
end CutFinish1052

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3_H2_R1.H1 := by
  apply CutFinish1052.alternateSolution CutFinish1052.certifiedWhole
  intro r hr
  fin_cases r
  · exact CutGroups1052.rowCertified0
  · exact False.elim (hr rfl)
  · exact CutGroups1052.rowCertified2
  · exact CutGroups1052.rowCertified3
  · exact CutGroups1052.rowCertified4
  · exact CutGroups1052.rowCertified5
  · exact CutGroups1052.rowCertified6
  · exact CutGroups1052.rowCertified7
  · exact CutGroups1052.rowCertified8
  · exact CutGroups1052.rowCertified9
  · exact CutGroups1052.rowCertified10
  · exact CutGroups1052.rowCertified11
  · exact CutGroups1052.rowCertified12
  · exact CutGroups1052.rowCertified13
  · exact CutGroups1052.rowCertified14
  · exact CutGroups1052.rowCertified15
