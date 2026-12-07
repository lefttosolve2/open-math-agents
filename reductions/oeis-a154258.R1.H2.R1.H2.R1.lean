import OMAReductions.R_oeis_a154258_R1_H2_R1
import Mathlib

/-!
Eliminating every small proper divisor can leave at most one composite candidate.
For m² ≤ n < (m+1)², this candidate is m² and m must be prime. H1 is a
divisibility sieve. H2 supplies a distinct surviving residual on precisely the
prime-square translates where that single obstruction could occur.
-/

namespace OMA.R_oeis_a154258_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 450 < n → ∃ m r s t : ℕ,
    m^2 ≤ n ∧ n < (m+1)^2 ∧ 3 ≤ r ∧ Odd r ∧ 1 < s ∧ 1 < t ∧
    (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ r + Nat.fib s + Nat.fib t^2 = n ∧
    ∀ d : ℕ, 1 < d → d < r → d ∣ r → m ≤ d

def H2 : Prop :=
  ∀ n m i j : ℕ, 450 < n → m.Prime → n < (m+1)^2 → 1 < i → 1 < j →
    (Odd (Nat.fib i) ∨ Odd (Nat.fib j)) → m^2 + Nat.fib i + Nat.fib j^2 = n →
    ∃ r s t : ℕ, r ≠ m^2 ∧ 3 ≤ r ∧ Odd r ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ r + Nat.fib s + Nat.fib t^2 = n ∧
      ∀ d : ℕ, 1 < d → d < r → d ∣ r → m ≤ d

theorem row_gap {n r s t : ℕ} (hs : 1<s) (ht : 1<t)
    (eqn : r+Nat.fib s+Nat.fib t^2=n) : r+2≤n := by
  have a:=Nat.fib_pos.mpr (show 0<s by omega)
  have b:=Nat.fib_pos.mpr (show 0<t by omega)
  have c:=Nat.mul_le_mul (show 1≤Nat.fib t by omega) (show 1≤Nat.fib t by omega)
  rw [pow_two] at eqn
  omega

private theorem sifted_prime_or_square {m n r : ℕ} (cap : n<(m+1)^2)
    (gap : r+2≤n) (size : 3≤r) (odd : Odd r)
    (sieve : ∀ d : ℕ, 1<d → d<r → d∣r → m≤d) :
    r.Prime ∨ (r=m^2 ∧ m.Prime) := by
  by_cases prime : r.Prime
  · exact Or.inl prime
  let q:=r.minFac
  have qp : q.Prime := Nat.minFac_prime (by omega)
  have dvd : q∣r := Nat.minFac_dvd r
  have qle : q≤r := Nat.le_of_dvd (by omega) dvd
  have ne : q≠r := by intro eq;exact prime (eq ▸ qp)
  have mq:=sieve q qp.one_lt (by omega) dvd
  have sq : q^2≤r := Nat.minFac_sq_le_self (by omega) prime
  have qm : q=m := by
    by_contra notEq
    have low : m+1≤q := by omega
    have high:=Nat.mul_le_mul low low
    rw [←pow_two,←pow_two] at high
    omega
  obtain ⟨b,eq⟩:=dvd
  have qb : q≤b := by
    have b0 : b≠0 := by intro e;rw [e,Nat.mul_zero] at eq;omega
    have b1 : b≠1 := by intro e;rw [e,Nat.mul_one] at eq;omega
    exact Nat.minFac_le_of_dvd (by omega : 2≤b) ⟨q,by rw [eq,Nat.mul_comm]⟩
  have meq : r=m*b := by simpa only [qm] using eq
  have high : ¬m+2≤b := by
    intro big
    have lower:=Nat.mul_le_mul_left m big
    have sp : (m+1)^2=m*(m+2)+1 := by ring
    omega
  have parity : r%2=1 := by obtain ⟨z,hz⟩:=odd;omega
  have ev : (m*(m+1))%2=0 := by
    rw [Nat.mul_mod,Nat.add_mod]
    rcases Nat.mod_two_eq_zero_or_one m with h|h <;> rw [h]
  have b1 : b≠m+1 := by
    intro e
    rw [qm,e] at eq
    rw [eq,ev] at parity
    omega
  have bm : b=m := by omega
  exact Or.inr ⟨by simpa only [qm,bm,pow_two] using eq, qm ▸ qp⟩

private theorem prime_sieve {p : ℕ} (pp : p.Prime) (m d : ℕ)
    (hd : 1<d) (lt : d<p) (dvd : d∣p) : m≤d := by
  rcases pp.eq_one_or_self_of_dvd d dvd with eq|eq <;> omega

private theorem odd_prime_size {p : ℕ} (pp : p.Prime) (hp : Odd p) : 3≤p := by
  have h:=pp.two_le
  obtain ⟨k,e⟩:=hp
  omega

theorem main : H1 → H2 → OMA.R_oeis_a154258_R1_H2_R1.H2 := by
  intro one two n large _
  obtain ⟨m,r,s,t,_,cap,big,odd,hs,ht,par,eq,keep⟩:=one n large
  rcases sifted_prime_or_square cap (row_gap hs ht eq) big odd keep with prime|⟨sq,mp⟩
  · exact ⟨r,s,t,prime,odd,hs,ht,par,eq⟩
  · obtain ⟨v,i,j,ne,sz,od,hi,hj,ok,sum,survive⟩:=
      two n m s t large mp cap hs ht par (by rwa [←sq])
    rcases sifted_prime_or_square cap (row_gap hi hj sum) sz od survive with vp|⟨bad,_⟩
    · exact ⟨v,i,j,vp,od,hi,hj,ok,sum⟩
    · exact False.elim (ne bad)

/-- Both component conditions are necessary for the registered target, as well
as jointly sufficient. -/
theorem exact_conditions : OMA.R_oeis_a154258_R1_H2_R1.H2 ↔ H1 ∧ H2 := by
  refine ⟨?_,fun h=>main h.1 h.2⟩
  intro target
  constructor
  · intro n large
    obtain ⟨p,s,t,pp,odd,hs,ht,par,eq⟩:=target n large (by omega)
    exact ⟨Nat.sqrt n,p,s,t,by simpa only [pow_two] using Nat.sqrt_le n,
      by simpa only [pow_two,Nat.succ_eq_add_one] using Nat.lt_succ_sqrt n,
      odd_prime_size pp odd,odd,hs,ht,par,eq,prime_sieve pp _⟩
  · intro n m i j large mp _ _ _ _ _
    obtain ⟨p,s,t,pp,odd,hs,ht,par,eq⟩:=target n large (by omega)
    have ne : p≠m^2 := by
      intro sq
      have dv : m∣p := ⟨m,by rw [sq,pow_two]⟩
      have mone:=mp.one_lt
      have mlt : m < m ^ 2 := by rw [pow_two];exact (Nat.lt_mul_iff_one_lt_right (by omega)).2 mone
      rcases pp.eq_one_or_self_of_dvd m dv with h|h <;> omega
    exact ⟨p,s,t,ne,odd_prime_size pp odd,odd,hs,ht,par,eq,prime_sieve pp _⟩

end OMA.R_oeis_a154258_R1_H2_R1_H2_R1
