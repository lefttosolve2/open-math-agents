import OMAReductions.R_mo_303516_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1

/-!
# Prime divisors of two complementary quantities
Credit: @Topgrace
Source: https://mathoverflow.net/questions/303516

Try n = d(ky−x), so m+n = kφ(d)φ(m). If p divides ky−x
then φ(pd) divides φ(n). A new prime p of 2y−x works with
k=2. A new prime p of x+y works with k=p−1. Finally a prime
of either quantity dividing both d and y works with k=p.

Consequently a counterexample forces all prime factors of
the two quantities into the prescribed multiplicative set.
Their sum 3y contradicts its additive condition.
-/

namespace SunCongruence

private theorem multiply {r : ℕ} {S : Finset ℕ} (one : 1%r ∈ S)
    (closed : ∀ a ∈ S, ∀ b ∈ S, (a*b)%r ∈ S ∧ ¬ r ∣ a+b)
    (n : ℕ) (pos : 0 < n) (all : ∀ p : ℕ, p.Prime → p ∣ n → p%r ∈ S) : n%r ∈ S := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases isone : n=1
    · rwa [isone]
    obtain ⟨p,pr,dv⟩ := Nat.exists_prime_and_dvd isone
    have mem := all p pr dv
    obtain ⟨k,e⟩ := dv
    have hi := Nat.mul_le_mul_right k pr.two_le
    have small : k < n := by omega
    have pk : 0 < k := Nat.pos_of_mul_pos_left (e ▸ pos : 0 < p*k)
    have kd : k ∣ n := ⟨p,by rw [e,mul_comm]⟩
    have step := ih k small pk (fun q qr d => all q qr (d.trans kd))
    rw [e,Nat.mul_mod]
    exact (closed _ mem _ step).1

private theorem tryPrime {m d x y p k : ℕ} (eq : m=d*x)
    (scale : d*y=d.totient*m.totient) (lt : x < k*y)
    (factor : p ∣ k*y-x) (phi : k*d.totient ∣ (p*d).totient) :
    ∃ n : ℕ, 0 < n ∧ (m+n) ∣ m.totient*n.totient := by
  by_cases zero : d=0
  · subst d
    have em : m=0 := by simpa using eq
    exact ⟨1,by decide,by simp [em]⟩
  refine ⟨d*(k*y-x),Nat.mul_pos (Nat.pos_of_ne_zero zero) (by omega),?_⟩
  have dv : p*d ∣ d*(k*y-x) := by
    rw [mul_comm d]
    exact Nat.mul_dvd_mul_right factor d
  have e : m+d*(k*y-x)=m.totient*(k*d.totient) := by
    calc
      _ = d*(x+(k*y-x)) := by rw [eq, mul_add]
      _ = k*(d*y) := by rw [Nat.add_sub_of_le lt.le,mul_left_comm]
      _ = _ := by rw [scale]; ring
  rw [e]
  exact Nat.mul_dvd_mul_left _ (phi.trans (Nat.totient_dvd_of_dvd dv))

private theorem forced {m d x y p : ℕ} (eq : m=d*x)
    (scale : d*y=d.totient*m.totient) (lt : x < 2*y)
    (odd : Odd x) (even : 2 ∣ y)
    (no : ¬ ∃ n : ℕ, 0 < n ∧ (m+n) ∣ m.totient*n.totient)
    (pr : p.Prime) (test : p ∣ x+y ∨ p ∣ 2*y-x) : p ∣ d ∧ ¬ p ∣ y := by
  have ne : p≠2 := by
    rintro rfl
    have ox := odd.not_two_dvd_nat
    omega
  have lo := pr.two_le
  have gt : 2 < p := by omega
  have pd : p ∣ d := by
    by_contra miss
    apply no
    have phi := Nat.totient_mul_of_prime_of_not_dvd pr miss
    rcases test with left|right
    · have big : x < (p-1)*y := lt.trans_le (Nat.mul_le_mul_right y (by omega))
      apply tryPrime (p:=p) eq scale big _ (by rw [phi])
      rw [show (p-1)*y-x=p*y-(x+y) by rw [Nat.sub_mul,one_mul]; omega]
      exact Nat.dvd_sub (dvd_mul_right p y) left
    · apply tryPrime eq scale lt right
      rw [phi]
      have op := (pr.odd_of_ne_two ne).not_two_dvd_nat
      exact Nat.mul_dvd_mul_right (by omega : 2 ∣ p-1) _
  refine ⟨pd,?_⟩
  intro py
  have dx : p ∣ x := by
    rcases test with left|right
    · exact (Nat.dvd_add_left py).mp left
    · apply (Nat.dvd_add_left right).mp
      rw [Nat.add_sub_of_le lt.le]
      exact dvd_mul_of_dvd_right py _
  have big : x < p*y := lt.trans_le (Nat.mul_le_mul_right y lo)
  apply no
  exact tryPrime eq scale big (Nat.dvd_sub (dvd_mul_right p y) dx)
    (by rw [Nat.totient_mul_of_prime_of_dvd pr pd])

theorem close : OMA.R_mo_303516_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro m d x y r S eq scale odd even dv one closed small lt
  by_contra no
  have allow (p : ℕ) (pr : p.Prime) (test : p ∣ x+y ∨ p ∣ 2*y-x) : p%r ∈ S := by
    have h := forced eq scale lt odd even no pr test
    exact small p pr h.1 h.2
  have a := multiply one closed (x+y) (by omega) (fun p pr hp => allow p pr (Or.inl hp))
  have b := multiply one closed (2*y-x) (by omega) (fun p pr hp => allow p pr (Or.inr hp))
  apply (closed _ a _ b).2
  rw [Nat.dvd_iff_mod_eq_zero,← Nat.add_mod,show x+y+(2*y-x)=3*y by omega]
  exact Nat.mod_eq_zero_of_dvd dv

end SunCongruence

theorem OMA.solution : OMA.R_mo_303516_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := SunCongruence.close
