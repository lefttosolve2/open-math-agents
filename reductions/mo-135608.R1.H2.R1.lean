import OMAReductions.R_mo_135608_R1

/-!
# Euler's 8n+3 question along quadratic sequences
Credit: @Topgrace
Source: https://mathoverflow.net/questions/135608

For dy < x < (d+1)y consider N(s) = T(ys-d-1) + xs, where T(j) = j(j+1)/2.
Infinitely often its least admissible prime is exactly 4xs+1. Varying the
slope x/y makes the normalized least primes dense in the positive reals.

Every remaining index N > 200 arises with d=1 and s=1 unless N = T(t)+1,
which has the immediate prime 5. It suffices to descend one step along
these sequences. Only rows whose first two candidates fail need descent.
-/

namespace OMA.R_mo_135608_R1_H2_R1

/-- Each sequence has arbitrarily late terms with this exact minimum. -/
def H1 : Prop := ∀ x y d M : ℕ, d*y < x → x < (d+1)*y →
    ∃ s j n : ℕ, M < s ∧ j+d+1 = y*s ∧ n = j*(j+1)/2 + x*s ∧
    (4*(x*s)+1).Prime ∧ 8*n+3 = (2*(j+1)-1)^2+2*(4*(x*s)+1) ∧
    ∀ k p : ℕ, 0 < k → p.Prime → 8*n+3 = (2*k-1)^2 + 2*p → 4*(x*s)+1 ≤ p

/-- Descent from N(s+1) to N(s) when the closest two candidates fail. -/
def H2 : Prop := ∀ x y s : ℕ, 20 ≤ y → y < x → x < 2*y →
    200 < (y-2)*(y-1)/2+x → 0 < s →
    ¬ (4*((x-y)*s)+5).Prime → ¬ (4*(x*s)+1).Prime →
    (∃ k p : ℕ, 0 < k ∧ p.Prime ∧
      8*((y*(s+1)-2)*(y*(s+1)-1)/2 + x*(s+1))+3 = (2*k-1)^2+2*p) →
    ∃ k p : ℕ, 0 < k ∧ p.Prime ∧ 8*((y*s-2)*(y*s-1)/2 + x*s)+3 = (2*k-1)^2+2*p

theorem twice_tri (j : ℕ) : 2*(j*(j+1)/2) = j*(j+1) := by
  have : j*(j+1)%2 = 0 := by
    rw [Nat.mul_mod]
    rcases (show j%2 = 0 ∨ (j+1)%2 = 0 by omega) with h | h <;> simp [h]
  omega

private theorem lift_prime (j r : ℕ) (hp : (4*r+1).Prime) :
    ∃ k p : ℕ, 0 < k ∧ p.Prime ∧ 8*(j*(j+1)/2+r)+3 = (2*k-1)^2+2*p := by
  refine ⟨j+1,4*r+1,by omega,hp,?_⟩
  have := twice_tri j
  rw [show 2*(j+1)-1 = 2*j+1 by omega, show (2*j+1)^2 = 4*(j*(j+1))+1 by ring]
  omega

private theorem descend (h₁ : H1) (h₂ : H2) (x y : ℕ)
    (hy : 20 ≤ y) (hlo : y < x) (hhi : x < 2*y) (hstart : 200 < (y-2)*(y-1)/2+x) :
    ∃ k p : ℕ, 0 < k ∧ p.Prime ∧ 8*((y-2)*(y-1)/2 + x)+3 = (2*k-1)^2+2*p := by
  let R (s : ℕ) := ∃ k p : ℕ, 0 < k ∧ p.Prime ∧
    8*((y*s-2)*(y*s-1)/2+x*s)+3 = (2*k-1)^2+2*p
  have step (s : ℕ) (hs : 0 < s) (next : R (s+1)) : R s := by
    have hys := Nat.le_mul_of_pos_right y hs
    by_cases h : (4*(x*s)+1).Prime
    · simpa only [show y*s-2+1 = y*s-1 by omega] using lift_prime (y*s-2) (x*s) h
    by_cases h' : (4*((x-y)*s)+5).Prime
    · have e : (y*s-1)*(y*s-1+1)/2 + ((x-y)*s+1) = (y*s-2)*(y*s-1)/2 + x*s := by
        have a := twice_tri (y*s-1)
        have b := twice_tri (y*s-2)
        have e1 : (y*s-1)*(y*s-1+1) = (y*s-2)*(y*s-1)+2*(y*s-1) := by
          rw [show y*s-1 = y*s-2+1 by omega]; ring
        have e2 : (x-y)*s + y*s = x*s := by rw [← add_mul, Nat.sub_add_cancel hlo.le]
        rw [show y*s-2+1 = y*s-1 by omega] at b
        omega
      have t := lift_prime (y*s-1) ((x-y)*s+1) (by rwa [show 4*((x-y)*s+1)+1 = 4*((x-y)*s)+5 by omega])
      rw [e] at t
      exact t
    exact h₂ x y s hy hlo hhi hstart hs h' h next
  obtain ⟨s,j,n,hs,hj,hn,hp,e,_⟩ := h₁ x y 1 0 (by omega) hhi
  have hr : R s := by
    have eq : (y*s-2)*(y*s-1)/2+x*s = n := by
      rw [show y*s-2 = j by omega, show y*s-1 = j+1 by omega, hn]
    exact ⟨j+1,_,by omega,hp,by rwa [eq]⟩
  have down : ∀ s : ℕ, 0 < s → R s → R 1 := by
    intro u
    induction u with
    | zero => omega
    | succ u ih =>
      intro hu h
      rcases Nat.eq_zero_or_pos u with hz | hpos
      · simpa only [hz] using h
      exact ih hpos (step u hpos h)
  simpa only [R, mul_one] using down s hs hr

theorem main : H1 → H2 → OMA.R_mo_135608_R1.H2 := by
  intro h₁ h₂ n hn
  have ex : ∃ t : ℕ, n ≤ (t+1)*(t+2)/2 :=
    ⟨n, by have := Nat.mul_le_mul_left (n+1) (show 2 ≤ n+2 by omega); omega⟩
  let t := Nat.find ex
  have htop : n ≤ (t+1)*(t+2)/2 := Nat.find_spec ex
  have hbot : t*(t+1)/2 < n := by
    by_cases ht : t = 0
    · simp [ht]; omega
    have h := Nat.find_min ex (show t-1 < t by omega)
    rwa [show t-1+1 = t by omega, show t-1+2 = t+1 by omega, not_le] at h
  have ht : 19 ≤ t := by
    by_contra! h
    have := Nat.mul_le_mul (show t+1 ≤ 19 by omega) (show t+2 ≤ 20 by omega)
    omega
  let r := n-t*(t+1)/2
  have er : n = t*(t+1)/2+r := by unfold r; omega
  have hr : r ≤ t+1 := by
    rw [show (t+1)*(t+2) = t*(t+1)+2*(t+1) by ring] at htop
    omega
  by_cases he : r = 1
  · rw [er,he]
    exact lift_prime t 1 (by decide)
  have eq : (t+1-2)*(t+1-1)/2+(t+r) = n := by
    rw [show t+1-1=t by omega]
    have e : (t+1-2)*t+2*t = t*(t+1) := by
      obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le (show 1 ≤ t by omega)
      rw [hz, show 1+z+1-2 = z by omega]; ring
    omega
  have h := descend h₁ h₂ (t+r) (t+1) (by omega) (by omega) (by omega) (by rwa [eq])
  rwa [eq] at h

end OMA.R_mo_135608_R1_H2_R1
