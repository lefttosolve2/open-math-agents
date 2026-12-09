import Research.FibonacciInertPayments

namespace FibonacciDonorRanks
open FibonacciRecipientPacking FibonacciInertPayments

private def small : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353]

private def survives (q : ℕ) : Bool :=
  small.all (fun f => q%f != 0 && (2*q-1)%f != 0)

private theorem survives_primes {q : ℕ} (lo : 41249 ≤ q) (qp : q.Prime)
    (other : (2*q-1).Prime) : survives q=true := by
  have sizes : ∀ d ∈ small, 2≤d ∧ d≤353 := by decide +kernel
  simp only [survives,List.all_eq_true,Bool.and_eq_true,bne_iff_ne]
  intro d hd
  have ⟨lb,ub⟩ := sizes d hd
  constructor
  · intro eq
    exact (qp.eq_one_or_self_of_dvd _ (Nat.dvd_of_mod_eq_zero eq)).elim (by omega) (by omega)
  · intro eq
    exact (other.eq_one_or_self_of_dvd _ (Nat.dvd_of_mod_eq_zero eq)).elim (by omega) (by omega)

private def NoUpper (q : ℕ) := ∀ l j : ℕ, l.Prime → ¬PrimitiveAt q (l^(j+2))

/-- A multiple of the rank which is prime rules out every higher level. -/
private theorem prime_certificate (q r : ℕ) (rp : r.Prime)
    (value : Nat.fastFib r % q=0) : NoUpper q := by
  intro l j lp pr
  rw [Nat.fastFib_eq] at value
  have rank := rank_dvd_index pr (Nat.dvd_of_mod_eq_zero value) rp.pos
  have bd : l∣r := (dvd_pow_self l (by omega : j+2≠0)).trans rank
  have eq := (Nat.prime_dvd_prime_iff_eq lp rp).mp bd
  subst r
  have square : l*l ≤ l := by
    have x := Nat.le_of_dvd lp.pos ((pow_dvd_pow l (by omega : 2≤j+2)).trans rank)
    simpa [pow_two] using x
  have := lp.two_le
  nlinarith

/-- For coprime factors d,e, a prime-power rank dividing de would divide at
least one factor. The two nonzero residues exclude both possibilities. -/
private theorem split_certificate (q d e : ℕ) (cop : d.Coprime e)
    (both : Nat.fastFib (d*e)%q=0) (one : Nat.fastFib d%q≠0) (two : Nat.fastFib e%q≠0) :
    NoUpper q := by
  intro l j lp pr
  simp only [Nat.fastFib_eq] at both one two
  have no1 : ¬q∣d.fib := fun h => one (Nat.mod_eq_zero_of_dvd h)
  have no2 : ¬q∣e.fib := fun h => two (Nat.mod_eq_zero_of_dvd h)
  have nz (u : ℕ) (no : ¬q∣u.fib) : 0<u := by
    by_contra! hn
    have : u=0 := by omega
    simp [this] at no
  have rank := rank_dvd_index pr (Nat.dvd_of_mod_eq_zero both) (Nat.mul_pos (nz d no1) (nz e no2))
  by_cases dl : l∣d
  · have ne : ¬l∣e := fun h => lp.ne_one (Nat.eq_one_of_dvd_coprimes cop dl h)
    have only := (lp.coprime_pow_of_not_dvd (m:=j+2) ne).symm.dvd_mul_right.mp rank
    exact no1 (pr.2.1.trans (Nat.fib_dvd _ _ only))
  · have only := (lp.coprime_pow_of_not_dvd (m:=j+2) dl).symm.dvd_mul_left.mp rank
    exact no2 (pr.2.1.trans (Nat.fib_dvd _ _ only))

/-- Bounded donors left by the elementary two-prime sieve in residue class one modulo twelve. -/
def candidates : List ℕ :=
  [41281, 41617, 41809, 42061, 42157, 42337, 42349, 42397, 42457, 42649, 43177, 43669,
   43717, 43777, 44089, 44257, 44449, 44497, 44917, 45061, 45541, 45697, 45757, 46021,
   46381, 46549, 46957, 47017, 47137, 47161, 47221, 47389, 47497, 47629, 47701, 47809,
   47857, 47869, 48049, 48541, 48589, 48781, 48889, 49009, 49369, 49477, 49789, 50077,
   50581, 50821, 50989, 51001, 51061, 51109, 51169, 51217, 51241, 51421, 51829, 52057,
   52081, 52237, 52837, 52957, 53017, 53149, 53161, 53269, 53377, 53401, 53569, 53857,
   53881, 54277, 54601, 54721, 54949, 55009, 55117, 55441, 55609, 55849, 56149, 56509,
   57037, 57097, 57301, 57457, 57529, 57601, 57781, 57829, 58057, 58129, 58417, 58441,
   58477, 58789, 58921, 59029, 59149, 59341, 59617, 59809, 60289, 60661, 60961, 61381,
   61417, 61561, 61609, 61717, 61729, 61909, 62869, 63241]

private def slice (k : ℕ) : Prop :=
  ∀ j : Fin 64, 64*k + j.val < 1852 → survives (41257+12*(64*k+j.val))=true →
    41257+12*(64*k+j.val) ∈ candidates

set_option maxRecDepth 8192 in
private theorem s0 : slice 0 := by unfold slice; decide +kernel

set_option maxRecDepth 8192 in
private theorem s1 : slice 1 := by unfold slice; decide +kernel

set_option maxRecDepth 8192 in
private theorem s2 : slice 2 := by unfold slice; decide +kernel

set_option maxRecDepth 8192 in
private theorem s3 : slice 3 := by unfold slice; decide +kernel

set_option maxRecDepth 8192 in
private theorem s4 : slice 4 := by unfold slice; decide +kernel

set_option maxRecDepth 8192 in
private theorem s5 : slice 5 := by unfold slice; decide +kernel

set_option maxRecDepth 8192 in
private theorem s6 : slice 6 := by unfold slice; decide +kernel

set_option maxRecDepth 8192 in
private theorem s7 : slice 7 := by unfold slice; decide +kernel

set_option maxRecDepth 8192 in
private theorem s8 : slice 8 := by unfold slice; decide +kernel

set_option maxRecDepth 8192 in
private theorem s9 : slice 9 := by unfold slice; decide +kernel

set_option maxRecDepth 8192 in
private theorem s10 : slice 10 := by unfold slice; decide +kernel

set_option maxRecDepth 8192 in
private theorem s11 : slice 11 := by unfold slice; decide +kernel

set_option maxRecDepth 8192 in
private theorem s12 : slice 12 := by unfold slice; decide +kernel

set_option maxRecDepth 8192 in
private theorem s13 : slice 13 := by unfold slice; decide +kernel

set_option maxRecDepth 8192 in
private theorem s14 : slice 14 := by unfold slice; decide +kernel

set_option maxRecDepth 8192 in
private theorem s15 : slice 15 := by unfold slice; decide +kernel

set_option maxRecDepth 8192 in
private theorem s16 : slice 16 := by unfold slice; decide +kernel

set_option maxRecDepth 8192 in
private theorem s17 : slice 17 := by unfold slice; decide +kernel

set_option maxRecDepth 8192 in
private theorem s18 : slice 18 := by unfold slice; decide +kernel

set_option maxRecDepth 8192 in
private theorem s19 : slice 19 := by unfold slice; decide +kernel

set_option maxRecDepth 8192 in
private theorem s20 : slice 20 := by unfold slice; decide +kernel

set_option maxRecDepth 8192 in
private theorem s21 : slice 21 := by unfold slice; decide +kernel

set_option maxRecDepth 8192 in
private theorem s22 : slice 22 := by unfold slice; decide +kernel

set_option maxRecDepth 8192 in
private theorem s23 : slice 23 := by unfold slice; decide +kernel

set_option maxRecDepth 8192 in
private theorem s24 : slice 24 := by unfold slice; decide +kernel

set_option maxRecDepth 8192 in
private theorem s25 : slice 25 := by unfold slice; decide +kernel

set_option maxRecDepth 8192 in
private theorem s26 : slice 26 := by unfold slice; decide +kernel

set_option maxRecDepth 8192 in
private theorem s27 : slice 27 := by unfold slice; decide +kernel

set_option maxRecDepth 8192 in
private theorem s28 : slice 28 := by unfold slice; decide +kernel
private theorem covered (a : Fin 1852) : survives (41257+12*a.val)=true →
    41257+12*a.val ∈ candidates := by
  have every (k : Fin 29) : slice k.val := by
    fin_cases k
    · exact s0
    · exact s1
    · exact s2
    · exact s3
    · exact s4
    · exact s5
    · exact s6
    · exact s7
    · exact s8
    · exact s9
    · exact s10
    · exact s11
    · exact s12
    · exact s13
    · exact s14
    · exact s15
    · exact s16
    · exact s17
    · exact s18
    · exact s19
    · exact s20
    · exact s21
    · exact s22
    · exact s23
    · exact s24
    · exact s25
    · exact s26
    · exact s27
    · exact s28
  let i : Fin 29 := ⟨a.val/64,by omega⟩
  let j : Fin 64 := ⟨a.val%64,Nat.mod_lt _ (by decide)⟩
  have eq : 64*i.val+j.val=a.val := by dsimp [i,j]; omega
  have answer := every i j (by rw [eq]; exact a.isLt)
  rwa [eq] at answer

private theorem q41281 : NoUpper 41281 :=
  split_certificate _ 32 645 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem q41617 : NoUpper 41617 :=
  prime_certificate _ 20809 (by norm_num) (by decide +kernel)

private theorem q41809 : NoUpper 41809 :=
  split_certificate _ 8 2613 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem q42061 : NoUpper 42061 :=
  prime_certificate _ 701 (by norm_num) (by decide +kernel)

private theorem q42157 : NoUpper 42157 :=
  split_certificate _ 107 197 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem q42337 : NoUpper 42337 :=
  prime_certificate _ 21169 (by norm_num) (by decide +kernel)

private theorem q42349 : NoUpper 42349 :=
  split_certificate _ 2 10587 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem q42397 : NoUpper 42397 :=
  split_certificate _ 17 1247 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem q42457 : NoUpper 42457 :=
  split_certificate _ 13 1633 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem q42649 : NoUpper 42649 :=
  split_certificate _ 2 5331 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem q43177 : NoUpper 43177 :=
  prime_certificate _ 21589 (by norm_num) (by decide +kernel)

private theorem q43669 : NoUpper 43669 :=
  prime_certificate _ 1213 (by norm_num) (by decide +kernel)

private theorem q43717 : NoUpper 43717 :=
  prime_certificate _ 21859 (by norm_num) (by decide +kernel)

private theorem q43777 : NoUpper 43777 :=
  split_certificate _ 7 3127 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem q44089 : NoUpper 44089 :=
  split_certificate _ 2 1837 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem q44257 : NoUpper 44257 :=
  prime_certificate _ 22129 (by norm_num) (by decide +kernel)

private theorem q44449 : NoUpper 44449 :=
  split_certificate _ 16 1389 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem q44497 : NoUpper 44497 :=
  split_certificate _ 19 1171 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem q44917 : NoUpper 44917 :=
  split_certificate _ 37 607 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem q45061 : NoUpper 45061 :=
  split_certificate _ 2 3755 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem q45541 : NoUpper 45541 :=
  split_certificate _ 2 3795 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem q45697 : NoUpper 45697 :=
  split_certificate _ 73 313 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem q45757 : NoUpper 45757 :=
  split_certificate _ 137 167 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem q46021 : NoUpper 46021 :=
  split_certificate _ 3 767 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem q46381 : NoUpper 46381 :=
  split_certificate _ 3 3865 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem q46549 : NoUpper 46549 :=
  split_certificate _ 2 1293 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem q46957 : NoUpper 46957 :=
  split_certificate _ 53 443 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem q47017 : NoUpper 47017 :=
  prime_certificate _ 23509 (by norm_num) (by decide +kernel)

private theorem q47137 : NoUpper 47137 :=
  split_certificate _ 7 481 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem q47161 : NoUpper 47161 :=
  split_certificate _ 9 655 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem q47221 : NoUpper 47221 :=
  prime_certificate _ 787 (by norm_num) (by decide +kernel)

private theorem q47389 : NoUpper 47389 :=
  split_certificate _ 2 11847 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem q47497 : NoUpper 47497 :=
  split_certificate _ 11 2159 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem q47629 : NoUpper 47629 :=
  split_certificate _ 2 3969 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem q47701 : NoUpper 47701 :=
  split_certificate _ 2 11925 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem q47809 : NoUpper 47809 :=
  split_certificate _ 4 747 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem q47857 : NoUpper 47857 :=
  prime_certificate _ 23929 (by norm_num) (by decide +kernel)

private theorem q47869 : NoUpper 47869 :=
  split_certificate _ 3 3989 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem q48049 : NoUpper 48049 :=
  split_certificate _ 3 143 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem q48541 : NoUpper 48541 :=
  prime_certificate _ 809 (by norm_num) (by decide +kernel)

private theorem q48589 : NoUpper 48589 :=
  split_certificate _ 3 4049 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem q48781 : NoUpper 48781 :=
  split_certificate _ 2 1355 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem q48889 : NoUpper 48889 :=
  split_certificate _ 2 6111 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem q49009 : NoUpper 49009 :=
  split_certificate _ 8 3063 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem q49369 : NoUpper 49369 :=
  split_certificate _ 4 187 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem q49477 : NoUpper 49477 :=
  split_certificate _ 13 173 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem q49789 : NoUpper 49789 :=
  split_certificate _ 27 461 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem q50077 : NoUpper 50077 :=
  split_certificate _ 343 73 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem q50581 : NoUpper 50581 :=
  split_certificate _ 9 1405 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem q50821 : NoUpper 50821 :=
  split_certificate _ 3 4235 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem q50989 : NoUpper 50989 :=
  split_certificate _ 3 4249 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem q51001 : NoUpper 51001 :=
  split_certificate _ 2 425 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem q51061 : NoUpper 51061 :=
  split_certificate _ 2 12765 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem q51109 : NoUpper 51109 :=
  split_certificate _ 2 4259 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem q51169 : NoUpper 51169 :=
  split_certificate _ 16 1599 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem q51217 : NoUpper 51217 :=
  prime_certificate _ 25609 (by norm_num) (by decide +kernel)

private theorem q51241 : NoUpper 51241 :=
  split_certificate _ 4 6405 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem q51421 : NoUpper 51421 :=
  split_certificate _ 3 4285 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem q51829 : NoUpper 51829 :=
  split_certificate _ 2 1851 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem q52057 : NoUpper 52057 :=
  prime_certificate _ 26029 (by norm_num) (by decide +kernel)

private theorem q52081 : NoUpper 52081 :=
  split_certificate _ 8 651 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem q52237 : NoUpper 52237 :=
  prime_certificate _ 26119 (by norm_num) (by decide +kernel)

private theorem q52837 : NoUpper 52837 :=
  split_certificate _ 29 911 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem q52957 : NoUpper 52957 :=
  prime_certificate _ 26479 (by norm_num) (by decide +kernel)

private theorem q53017 : NoUpper 53017 :=
  split_certificate _ 49 541 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem q53149 : NoUpper 53149 :=
  split_certificate _ 2 4429 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem q53161 : NoUpper 53161 :=
  split_certificate _ 2 2215 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem q53269 : NoUpper 53269 :=
  split_certificate _ 2 13317 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem q53377 : NoUpper 53377 :=
  split_certificate _ 13 2053 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem q53401 : NoUpper 53401 :=
  split_certificate _ 4 1335 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem q53569 : NoUpper 53569 :=
  split_certificate _ 4 837 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem q53857 : NoUpper 53857 :=
  split_certificate _ 7 3847 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem q53881 : NoUpper 53881 :=
  split_certificate _ 4 449 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem q54277 : NoUpper 54277 :=
  split_certificate _ 7 3877 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem q54601 : NoUpper 54601 :=
  split_certificate _ 2 175 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem q54721 : NoUpper 54721 :=
  split_certificate _ 32 855 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem q54949 : NoUpper 54949 :=
  split_certificate _ 3 4579 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem q55009 : NoUpper 55009 :=
  split_certificate _ 4 191 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem q55117 : NoUpper 55117 :=
  split_certificate _ 31 127 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem q55441 : NoUpper 55441 :=
  split_certificate _ 8 3465 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem q55609 : NoUpper 55609 :=
  split_certificate _ 4 6951 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem q55849 : NoUpper 55849 :=
  split_certificate _ 2 2327 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem q56149 : NoUpper 56149 :=
  split_certificate _ 3 4679 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem q56509 : NoUpper 56509 :=
  split_certificate _ 2 4709 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem q57037 : NoUpper 57037 :=
  split_certificate _ 361 79 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem q57097 : NoUpper 57097 :=
  prime_certificate _ 28549 (by norm_num) (by decide +kernel)

private theorem q57301 : NoUpper 57301 :=
  split_certificate _ 2 4775 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem q57457 : NoUpper 57457 :=
  prime_certificate _ 28729 (by norm_num) (by decide +kernel)

private theorem q57529 : NoUpper 57529 :=
  split_certificate _ 2 7191 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem q57601 : NoUpper 57601 :=
  split_certificate _ 64 225 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem q57781 : NoUpper 57781 :=
  split_certificate _ 27 535 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem q57829 : NoUpper 57829 :=
  split_certificate _ 3 4819 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem q58057 : NoUpper 58057 :=
  split_certificate _ 7 4147 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem q58129 : NoUpper 58129 :=
  split_certificate _ 8 519 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem q58417 : NoUpper 58417 :=
  prime_certificate _ 29209 (by norm_num) (by decide +kernel)

private theorem q58441 : NoUpper 58441 :=
  split_certificate _ 3 2435 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem q58477 : NoUpper 58477 :=
  prime_certificate _ 4177 (by norm_num) (by decide +kernel)

private theorem q58789 : NoUpper 58789 :=
  split_certificate _ 2 14697 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem q58921 : NoUpper 58921 :=
  split_certificate _ 3 2455 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem q59029 : NoUpper 59029 :=
  split_certificate _ 2 14757 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem q59149 : NoUpper 59149 :=
  split_certificate _ 3 1643 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem q59341 : NoUpper 59341 :=
  split_certificate _ 3 4945 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem q59617 : NoUpper 59617 :=
  split_certificate _ 13 2293 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem q59809 : NoUpper 59809 :=
  split_certificate _ 16 1869 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem q60289 : NoUpper 60289 :=
  split_certificate _ 64 471 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem q60661 : NoUpper 60661 :=
  split_certificate _ 9 337 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem q60961 : NoUpper 60961 :=
  split_certificate _ 8 1905 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem q61381 : NoUpper 61381 :=
  split_certificate _ 2 15345 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem q61417 : NoUpper 61417 :=
  split_certificate _ 7 107 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem q61561 : NoUpper 61561 :=
  split_certificate _ 4 7695 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem q61609 : NoUpper 61609 :=
  split_certificate _ 4 7701 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem q61717 : NoUpper 61717 :=
  prime_certificate _ 30859 (by norm_num) (by decide +kernel)

private theorem q61729 : NoUpper 61729 :=
  split_certificate _ 8 1929 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem q61909 : NoUpper 61909 :=
  split_certificate _ 3 469 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem q62869 : NoUpper 62869 :=
  split_certificate _ 3 5239 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem q63241 : NoUpper 63241 :=
  split_certificate _ 2 7905 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem all_rows : ∀ q ∈ candidates, NoUpper q := by
  simp only [candidates,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨q41281, q41617, q41809, q42061, q42157, q42337, q42349, q42397, q42457, q42649,
    q43177, q43669, q43717, q43777, q44089, q44257, q44449, q44497, q44917, q45061,
    q45541, q45697, q45757, q46021, q46381, q46549, q46957, q47017, q47137, q47161,
    q47221, q47389, q47497, q47629, q47701, q47809, q47857, q47869, q48049, q48541,
    q48589, q48781, q48889, q49009, q49369, q49477, q49789, q50077, q50581, q50821,
    q50989, q51001, q51061, q51109, q51169, q51217, q51241, q51421, q51829, q52057,
    q52081, q52237, q52837, q52957, q53017, q53149, q53161, q53269, q53377, q53401,
    q53569, q53857, q53881, q54277, q54601, q54721, q54949, q55009, q55117, q55441,
    q55609, q55849, q56149, q56509, q57037, q57097, q57301, q57457, q57529, q57601,
    q57781, q57829, q58057, q58129, q58417, q58441, q58477, q58789, q58921, q59029,
    q59149, q59341, q59617, q59809, q60289, q60661, q60961, q61381, q61417, q61561,
    q61609, q61717, q61729, q61909, q62869, q63241⟩

/-- Every bounded donor that divides a square plus one occurs in the sieve list. -/
theorem mem_candidates {q : ℕ} (qp : q.Prime) (other : (2*q-1).Prime)
    (lo : 41249≤q) (hi : q≤63472) (three : q%3=1) (four : q%4=1) : q ∈ candidates := by
  let a : Fin 1852 := ⟨(q-41257)/12,by omega⟩
  have eq : 41257+12*a.val=q := by dsimp [a]; omega
  have pass := covered a
  rw [eq] at pass
  exact pass (survives_primes lo qp other)

/-- Neither bounded donor in the full branch can occupy a prime-power rank
above level one in a square row. -/
theorem donor_not_upper_rank {q l j : ℕ} (qp : q.Prime) (lp : l.Prime) (other : (2*q-1).Prime)
    (lo : 41249≤q) (hi : q≤63472) (three : q%3=1) (four : q%4=1) :
    ¬PrimitiveAt q (l^(j+2)) := by
  exact all_rows q (mem_candidates qp other lo hi three four) l j lp

end FibonacciDonorRanks
#print axioms FibonacciDonorRanks.donor_not_upper_rank
