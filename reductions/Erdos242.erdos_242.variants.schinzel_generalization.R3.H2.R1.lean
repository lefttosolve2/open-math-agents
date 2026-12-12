import OMAReductions.R_Erdos242_erdos_242_variants_schinzel_generalization_R3

/-!
H1 is elementary. For p = 3 mod 4 take x = (p+1)/4 and split 1/(px)
into 1/(px+1) and 1/(px(px+1)). For p = 5 mod 8 take x = (p+3)/4,
which is even, and split 3/(px) using denominators px/2 and px.

H2 asks for a pair of complementary divisors of (px)² in one residue
class modulo r = 4x-p. The bound r ≤ p ensures the first denominator
is smallest. The strict ordering of the divisors excludes the central pair.
-/

namespace OMA.R_Erdos242_erdos_242_variants_schinzel_generalization_R3_H2_R1

def H1 : Prop :=
  ∀ p : ℕ, Nat.Prime p → 2 < p → p % 8 ≠ 1 →
    ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧
      (4 / p : ℚ) = 1 / x + 1 / y + 1 / z

def H2 : Prop :=
  ∀ p : ℕ, Nat.Prime p → p % 8 = 1 →
    ∃ x r d e : ℕ, 4*x = p+r ∧ 0 < r ∧ r ≤ p ∧ 0 < d ∧ d < e ∧
      d*e = (p*x)^2 ∧ r ∣ p*x+d ∧ r ∣ p*x+e

theorem main : H1 → H2 → OMA.R_Erdos242_erdos_242_variants_schinzel_generalization_R3.H2 := by
  intro h1 h2
  filter_upwards [Filter.eventually_ge_atTop 4] with n hn
  by_cases heven : 2 ∣ n
  · obtain ⟨m, rfl⟩ := heven
    have hm : 2 ≤ m := by omega
    refine ⟨m, m+1, m*(m+1), by omega, by omega, by nlinarith, ?_⟩
    have hm' : (0 : ℚ) < m := by exact_mod_cast (show 0 < m by omega)
    push_cast
    field_simp
    <;> ring
  let p := n.minFac
  have hp : Nat.Prime p := Nat.minFac_prime (by omega)
  have hd : p ∣ n := Nat.minFac_dvd n
  have hp2 : 2 < p := lt_of_le_of_ne hp.two_le (by
    intro h
    exact heven (h.symm ▸ hd))
  have sol : ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧
      (4 / p : ℚ) = 1 / x + 1 / y + 1 / z := by
    by_cases h : p % 8 = 1
    · obtain ⟨x,r,d,e,hx,hr,hrp,hd0,hde,hm,⟨y,hy⟩,⟨z,hz⟩⟩ := h2 p hp h
      have hx0 : 1 ≤ x := by omega
      have hxy : x < y := by
        apply lt_of_mul_lt_mul_left _ (Nat.zero_le r)
        exact lt_of_le_of_lt (Nat.mul_le_mul_right x hrp) (by omega)
      have hyz : y < z := by
        apply lt_of_mul_lt_mul_left _ (Nat.zero_le r)
        omega
      have eq : r*y*z = p*x*(y+z) := by
        apply Nat.eq_of_mul_eq_mul_left hr
        calc
          r * (r*y*z) = (r*y)*(r*z) := by ring
          _ = (p*x+d)*(p*x+e) := by rw [hy,hz]
          _ = p*x*((p*x+d)+(p*x+e)) := by
            rw [add_mul, mul_add d, hm]
            ring
          _ = r*(p*x*(y+z)) := by rw [hy,hz]; ring
      have cross : 4*x*y*z = p*(y*z+x*z+x*y) := by
        rw [hx]
        nlinarith only [eq]
      refine ⟨x,y,z,hx0,hxy,hyz,?_⟩
      have hc : (4:ℚ)*x*y*z = p*(y*z+x*z+x*y : ℚ) := by exact_mod_cast cross
      have hp' : 0 < p := by omega
      have hx' : 0 < x := by omega
      have hy' : 0 < y := by omega
      have hz' : 0 < z := by omega
      field_simp
      <;> linarith only [hc]
    · exact h1 p hp hp2 h
  obtain ⟨x,y,z,hx,hxy,hyz,hs⟩ := sol
  obtain ⟨k,hk⟩ := hd
  have hk0 : 0 < k := Nat.pos_of_ne_zero (by intro h; simp [h] at hk; omega)
  refine ⟨x*k,y*k,z*k,Nat.mul_pos hx hk0,Nat.mul_lt_mul_of_pos_right hxy hk0,
    Nat.mul_lt_mul_of_pos_right hyz hk0,?_⟩
  rw [hk]
  push_cast
  simpa only [div_mul_eq_div_div, add_div] using congrArg (fun t : ℚ => t / k) hs

end OMA.R_Erdos242_erdos_242_variants_schinzel_generalization_R3_H2_R1
