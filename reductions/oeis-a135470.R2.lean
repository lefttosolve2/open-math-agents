import OMAStatements.S_oeis_a135470
import Mathlib

namespace GuySquarefree
open OMA.S_oeis_a135470 ArithmeticFunction

private theorem weights {m : ℕ} (sf : Squarefree m) (odd : Odd m) :
    sigma 1 m = 2^m.primeFactors.card * ∏ p ∈ m.primeFactors, (p/2+1) ∧
    m.divisors.card = 2^m.primeFactors.card := by
  have one (p : ℕ) (hp : p ∈ m.primeFactors) : m.factorization p = 1 :=
    Nat.factorization_eq_one_of_squarefree sf (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)
  have oddp (p : ℕ) (hp : p ∈ m.primeFactors) : Odd p :=
    odd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
  constructor
  · rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul sf.ne_zero]
    calc
      _ = ∏ p ∈ m.primeFactors, 2*(p/2+1) := by
        apply Finset.prod_congr rfl
        intro p hp
        rw [one p hp]
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_mul, pow_zero, zero_add, one_mul, pow_one]
        obtain ⟨k,hk⟩ := oddp p hp
        omega
      _ = _ := by rw [Finset.prod_mul_distrib]; simp
  · rw [Nat.card_divisors sf.ne_zero]
    calc
      _ = ∏ _p ∈ m.primeFactors, 2 := Finset.prod_congr rfl (fun p hp => by simp [one p hp])
      _ = _ := by simp

private theorem cutoff {m c : ℕ} (sf : Squarefree m) (odd : Odd m)
    (coeff : c=2 ∨ c=3)
    (div : m ∣ c*(∏ p ∈ m.primeFactors, (p/2+1))-1) :
    m ≤ 49 ∨ c=2 ∧ m.Prime := by
  let s := m.primeFactors
  let u := ∏ p ∈ s, (p/2+1)
  have prod : ∏ p ∈ s, p = m := Nat.prod_primeFactors_of_squarefree sf
  have prop (p : ℕ) (h : p ∈ s) : p.Prime ∧ Odd p ∧ 3≤p := by
    have hp := Nat.prime_of_mem_primeFactors h
    have ho : Odd p := odd.of_dvd_nat (Nat.dvd_of_mem_primeFactors h)
    exact ⟨hp,ho,by have := hp.two_le; obtain ⟨w,hw⟩ := ho; omega⟩
  have up : 0 < u := Finset.prod_pos fun p _ => Nat.succ_pos (p/2)
  have mp : 0 < m := Nat.pos_of_ne_zero sf.ne_zero
  change m ∣ c*u-1 at div
  have cpos : 2 ≤ c := by omega
  have maxc : c ≤ 3 := by omega
  have cp : 2*1 ≤ c*u := Nat.mul_le_mul cpos up
  have lower := Nat.le_of_dvd (show 0 < c*u-1 by omega) div
  have bnd : 3^s.card*u ≤ 2^s.card*m := by
    calc
      _ = ∏ p ∈ s, 3*(p/2+1) := by rw [Finset.prod_mul_distrib]; simp [u]
      _ ≤ ∏ p ∈ s, 2*p := by
        apply Finset.prod_le_prod' 
        intro p hp
        obtain ⟨_,⟨w,hw⟩,hl⟩ := prop p hp
        omega
      _ = _ := by rw [Finset.prod_mul_distrib, prod]; simp
  have count : s.card ≤ 2 := by
    by_contra! large
    obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le large
    rw [hj,pow_add,pow_add] at bnd
    have cmp := Nat.pow_le_pow_left (by decide : 2≤3) j
    
    have low : m ≤ 3*u := le_trans lower (le_trans (Nat.sub_le _ _) (Nat.mul_le_mul_right u maxc))
    have scaled := Nat.mul_le_mul_left (8*(2^j)) low
    have extra := Nat.mul_le_mul_right (27*u) cmp
    norm_num at bnd
    nlinarith [mul_pos (Nat.two_pow_pos j) up]
  by_cases empty : s.card=0
  · have hs := Finset.card_eq_zero.mp empty
    rw [hs] at prod
    simp at prod
    omega
  by_cases single : s.card=1
  · obtain ⟨p,hp⟩ := Finset.card_eq_one.mp single
    have pp := prop p (by simp [hp])
    have hu : u=p/2+1 := by simp [u,hp]
    rw [hp] at prod
    simp at prod
    rcases coeff with h|h
    · exact Or.inr ⟨h,by simpa [← prod] using pp.1⟩
    · rw [h,hu,←prod] at div
      have dv := dvd_mul_of_dvd_right div 2
      have eq : 2*(3*(p/2+1)-1)=3*p+1 := by obtain ⟨_,⟨w,hw⟩,_⟩ := pp; omega
      rw [eq] at dv
      have : p ∣ 1 := (Nat.dvd_add_iff_right (dvd_mul_left p 3)).mpr dv
      exact False.elim (pp.1.not_dvd_one this)
  have two : s.card = 2 := by omega
  obtain ⟨p,q,pq,pair⟩ := Finset.card_eq_two.mp two
  have pinfo := prop p (by simp [pair])
  have qinfo := prop q (by simp [pair])
  have hm : m=p*q := by simpa [pair,pq] using prod.symm
  have hu : u=(p/2+1)*(q/2+1) := by simp [u,pair,pq]
  have hb := bnd
  rw [two] at hb
  norm_num at hb
  have hc : c=3 := by
    rcases coeff with h|h
    · rw [h] at lower; omega
    · exact h
  have noThree (r : ℕ) (hr : r∈s) : r≠3 := by
    rintro rfl
    have dd := dvd_trans (Nat.dvd_of_mem_primeFactors hr) div
    rw [hc] at dd
    omega
  have hp5 : 5≤p := by have := noThree p (by simp [pair]); obtain ⟨_,⟨w,hw⟩,hl⟩ := pinfo; omega
  have hq5 : 5≤q := by have := noThree q (by simp [pair]); obtain ⟨_,⟨w,hw⟩,hl⟩ := qinfo; omega
  have pform : 2*(p/2+1)=p+1 := by obtain ⟨_,⟨_,hh⟩,_⟩ := pinfo; omega
  have qform : 2*(q/2+1)=q+1 := by obtain ⟨_,⟨_,hh⟩,_⟩ := qinfo; omega
  have four : 4*u = (p+1)*(q+1) := by rw [hu,← pform,← qform]; ring
  rw [hc,hm] at lower
  obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le hp5
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hq5
  have upper : p*q+1 ≤ 3*u := by omega
  rw [hi,hj] at upper four
  have hp7 : p≤7 := by rw [hi]; nlinarith only [upper,four,Nat.zero_le (i*j),Nat.zero_le j]
  have hq7 : q≤7 := by rw [hj]; nlinarith only [upper,four,Nat.zero_le (i*j),Nat.zero_le i]
  exact Or.inl (hm ▸ Nat.mul_le_mul hp7 hq7)



theorem squarefree_term {n : ℕ} (sf : Squarefree n) (h : IsTerm n) : n = 70 := by
  obtain ⟨hn,notprime,dv⟩ := h
  have small : n < 99 := by
    rcases Nat.even_or_odd n with even | odd
    · obtain ⟨m,hm⟩ := even
      have nn : n = 2*m := by omega
      clear hm
      subst n
      have cop := Nat.coprime_of_squarefree_mul sf
      have om := cop.odd_of_left
      have sm : Squarefree m := sf.squarefree_of_dvd (dvd_mul_left m 2)
      obtain ⟨sig,card⟩ := weights sm om
      rw [isMultiplicative_sigma.map_mul_of_coprime cop, cop.card_divisors_mul,
          sig,card] at dv
      have sig2 : sigma 1 2 = 3 := by decide
      have tau2 : (2 : ℕ).divisors.card = 2 := by decide
      rw [sig2,tau2] at dv
      let u := ∏ p ∈ m.primeFactors, (p/2+1)
      let t := 2 ^ m.primeFactors.card
      change 2*m ∣ 2*(3*(t*u))-2*t at dv
      have rearr : 2*(3*(t*u))-2*t = 2*(t*(3*u-1)) := by
        rw [Nat.mul_sub_one, Nat.mul_sub]
        ring_nf
      rw [rearr, Nat.mul_dvd_mul_iff_left (by decide : 0<2)] at dv
      have red := (om.coprime_two_right.pow_right m.primeFactors.card).dvd_of_dvd_mul_left dv
      rcases cutoff (c:=3) sm om (Or.inr rfl) red with le|contra <;> omega
    · obtain ⟨sig,card⟩ := weights sf odd
      rw [sig,card] at dv
      let u := ∏ p ∈ n.primeFactors, (p/2+1)
      let t := 2^n.primeFactors.card
      change n ∣ 2*(t*u)-t at dv
      have rearr : 2*(t*u)-t = t*(2*u-1) := by rw [Nat.mul_sub_one]; ring_nf
      rw [rearr] at dv
      have red := (odd.coprime_two_right.pow_right n.primeFactors.card).dvd_of_dvd_mul_left dv
      rcases cutoff (c:=2) sf odd (Or.inl rfl) red with le|contra
      · omega
      · exact False.elim (notprime contra.2)
  have finite : ∀ x : Fin 99, Squarefree x.val → IsTerm x.val → x.val=70 := by
    unfold IsTerm
    decide +kernel
  exact finite ⟨n,small⟩ sf ⟨hn,notprime,dv⟩

end GuySquarefree

namespace OMA.R_oeis_a135470_R2
open OMA.S_oeis_a135470

/-- Exclude odd terms that have a repeated prime factor. -/
def H1 : Prop := ∀ n : ℕ, ¬ Squarefree n → IsTerm n → Even n

/-- Infinitely many terms with a repeated prime factor. -/
def H2 : Prop := {n : ℕ | IsTerm n ∧ ¬ Squarefree n}.Infinite

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a135470.main := by
  intro parity many
  refine ⟨?_,many.mono fun n hn => hn.1⟩
  intro n hn
  by_cases sf : Squarefree n
  · have := GuySquarefree.squarefree_term sf hn
    subst n
    decide
  · exact parity n sf hn

end OMA.R_oeis_a135470_R2
