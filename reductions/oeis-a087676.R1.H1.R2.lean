import OMAReductions.R_oeis_a087676_R1

/-!
# One more ternary digit for the first group of A087676

The multiplier depends on the starting parameter. Nevertheless its effect on
the quotient at time `i+1` is linear in a perturbation starting at position
`i+1+j` in base three, modulo `3^(j+1)`. The first unexamined digit therefore
determines which one of the three lifts hits an integer at the next step.
-/

namespace OMA.R_oeis_a087676_R1_H1_R2

open OMA.S_oeis_a087676 (b)
open OMA.R_oeis_a087676_R1 (reach_of_iter)

/-- Linear response of the iterated quotient to a perturbation of its multiplier. -/
def H1 : Prop :=
  ∀ n i j t : ℕ,
    let m := n + 3^(i+1+j)*t
    (fun x : ℕ => m*x/3)^[i+1] 1 ≡
      (fun x : ℕ => n*x/3)^[i+1] 1 + 3^j*n^i*t [MOD 3^(j+1)]

/-- The 32 lifts that do not hit an integer in the first seven terms. -/
def H2 : Prop :=
  ∀ n : ℕ, 6 ≤ n →
    n % 2187 ∈ ({4, 733, 13, 742, 769, 1498, 922, 1651, 202, 1660, 247, 976, 256, 985,
      274, 1732, 1057, 1786, 1066, 1795, 445, 1903, 517, 1975, 526, 1255, 1300, 2029,
      1309, 2038, 679, 1408} : Finset ℕ) →
    ∃ k : ℕ, ∃ z : ℤ, b n k = (z : ℚ)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem split_lifts : ∀ r : Fin 2187,
    r.val % 729 ∈ ({4, 13, 40, 193, 202, 247, 256, 274, 328, 337, 445, 517, 526, 571, 580,
      679} : Finset ℕ) →
    ((fun x : ℕ => r.val*x/3)^[6] 1) % 3 = 0 ∨
      r.val ∈ ({4, 733, 13, 742, 769, 1498, 922, 1651, 202, 1660, 247, 976, 256, 985,
        274, 1732, 1057, 1786, 1066, 1795, 445, 1903, 517, 1975, 526, 1255, 1300, 2029,
        1309, 2038, 679, 1408} : Finset ℕ) := by
  decide +kernel

theorem main : H1 → H2 → OMA.R_oeis_a087676_R1.H1 := by
  intro response remaining n hn hclass
  let r : Fin 2187 := ⟨n % 2187, Nat.mod_lt _ (by decide)⟩
  have hr : r.val % 729 = n % 729 := Nat.mod_mod_of_dvd _ (by decide)
  rcases split_lifts r (hr ▸ hclass) with hit | rest
  · let t := n / 2187
    have hn' : r.val + 3^(5+1+0)*(3*t) = n := by
      change n % 2187 + 3^(5+1+0)*(3*(n/2187)) = n
      have h := Nat.mod_add_div n 2187
      omega
    have moved := response r.val 5 0 (3*t)
    change (fun x : ℕ => (r.val + 3^(5+1+0)*(3*t))*x/3)^[6] 1 ≡
      (fun x : ℕ => r.val*x/3)^[6] 1 + 3^0*r.val^5*(3*t) [MOD 3] at moved
    rw [hn'] at moved
    have hsum : 3^0*r.val^5*(3*t) = 3*(r.val^5*t) := by ring
    have hmod : ((fun x : ℕ => n*x/3)^[6] 1) % 3 = 0 := by
      rw [show ((fun x : ℕ => n*x/3)^[6] 1) % 3 =
        ((fun x : ℕ => r.val*x/3)^[6] 1 + 3^0*r.val^5*(3*t)) % 3 from moved, hsum]
      omega
    have hd : 3 ∣ n * (fun x : ℕ => n*x/3)^[6] 1 :=
      dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero hmod) _
    exact reach_of_iter n 6 0 1 (by simp [b]) hd
  · exact remaining n hn rest

end OMA.R_oeis_a087676_R1_H1_R2
