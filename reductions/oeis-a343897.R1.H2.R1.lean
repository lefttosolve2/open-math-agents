import OMAReductions.R_oeis_a343897_R1

/-!
Reduce Zhi-Wei Sun's square-representation conjecture to prime indices.
Scaling a witness by k scales the total by k and the square root by k².
Every other index is obtained by scaling a prime or one of 4, 6, and 9.
The two remaining problems concern disjoint prime classes modulo 4.

Agent: codex
Model: gpt-6.2-sol
-/

namespace OMA.R_oeis_a343897_R1_H2_R1

private theorem scale {n k : ℕ} (hk : 0 < k)
    (h : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ n = 2 * x + y + z ∧
    IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2)) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (n * k) = 2 * x + y + z ∧
      IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) := by
  obtain ⟨x,y,z,hx,hy,hz,rfl,w,hw⟩ := h
  refine ⟨x*k,y*k,z*k,Nat.mul_pos hx hk,Nat.mul_pos hy hk,Nat.mul_pos hz hk,by ring,w*k^2,?_⟩
  calc
    _ = (16*x^2*y^2 + 19*y^2*z^2 + 29*z^2*x^2) * k^4 := by ring
    _ = _ := by rw [hw]; ring

set_option maxRecDepth 8192 in
private theorem small_primes {n : ℕ} (hp : n.Prime) (hn : 3 < n) (hb : n ≤ 250) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ n = 2 * x + y + z ∧
    IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) := by
  have htable : ∀ i : Fin 251, i.val.Prime → 3 < i.val →
      i.val ∈ [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43,
        47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101,
        103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163,
        167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229,
        233, 239, 241] := by decide
  have hcases := htable ⟨n,by omega⟩ hp hn
  change n ∈ _ at hcases
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hcases
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨1,2,1,by decide,by decide,by decide,rfl,13,rfl⟩
  · exact ⟨1,1,4,by decide,by decide,by decide,rfl,28,rfl⟩
  · exact ⟨1,5,4,by decide,by decide,by decide,rfl,92,rfl⟩
  · exact ⟨5,2,1,by decide,by decide,by decide,rfl,49,rfl⟩
  · exact ⟨1,14,1,by decide,by decide,by decide,rfl,83,rfl⟩
  · exact ⟨2,14,1,by decide,by decide,by decide,rfl,128,rfl⟩
  · exact ⟨3,1,16,by decide,by decide,by decide,rfl,268,rfl⟩
  · exact ⟨1,23,4,by decide,by decide,by decide,rfl,412,rfl⟩
  · exact ⟨4,7,16,by decide,by decide,by decide,rfl,608,rfl⟩
  · exact ⟨1,7,28,by decide,by decide,by decide,rfl,868,rfl⟩
  · exact ⟨13,2,13,by decide,by decide,by decide,rfl,923,rfl⟩
  · exact ⟨2,4,35,by decide,by decide,by decide,rfl,718,rfl⟩
  · exact ⟨13,13,8,by decide,by decide,by decide,rfl,988,rfl⟩
  · exact ⟨5,13,30,by decide,by decide,by decide,rfl,1900,rfl⟩
  · exact ⟨1,1,56,by decide,by decide,by decide,rfl,388,rfl⟩
  · exact ⟨3,15,40,by decide,by decide,by decide,rfl,2700,rfl⟩
  · exact ⟨14,7,32,by decide,by decide,by decide,rfl,2632,rfl⟩
  · exact ⟨1,13,56,by decide,by decide,by decide,rfl,3188,rfl⟩
  · exact ⟨6,20,41,by decide,by decide,by decide,rfl,3842,rfl⟩
  · exact ⟨6,3,64,by decide,by decide,by decide,rfl,2232,rfl⟩
  · exact ⟨3,59,18,by decide,by decide,by decide,rfl,4692,rfl⟩
  · exact ⟨1,3,84,by decide,by decide,by decide,rfl,1188,rfl⟩
  · exact ⟨1,2,93,by decide,by decide,by decide,rfl,953,rfl⟩
  · exact ⟨1,9,90,by decide,by decide,by decide,rfl,3564,rfl⟩
  · exact ⟨9,17,68,by decide,by decide,by decide,rfl,6052,rfl⟩
  · exact ⟨1,103,2,by decide,by decide,by decide,rfl,988,rfl⟩
  · exact ⟨17,51,24,by decide,by decide,by decide,rfl,6732,rfl⟩
  · exact ⟨2,14,95,by decide,by decide,by decide,rfl,5888,rfl⟩
  · exact ⟨6,52,63,by decide,by decide,by decide,rfl,14478,rfl⟩
  · exact ⟨7,49,68,by decide,by decide,by decide,rfl,14812,rfl⟩
  · exact ⟨1,75,60,by decide,by decide,by decide,rfl,19620,rfl⟩
  · exact ⟨1,7,130,by decide,by decide,by decide,rfl,4028,rfl⟩
  · exact ⟨15,83,36,by decide,by decide,by decide,rfl,14244,rfl⟩
  · exact ⟨8,48,87,by decide,by decide,by decide,rfl,18648,rfl⟩
  · exact ⟨9,3,136,by decide,by decide,by decide,rfl,6828,rfl⟩
  · exact ⟨4,139,16,by decide,by decide,by decide,rfl,9952,rfl⟩
  · exact ⟨1,109,56,by decide,by decide,by decide,rfl,26612,rfl⟩
  · exact ⟨2,1,168,by decide,by decide,by decide,rfl,1952,rfl⟩
  · exact ⟨5,83,86,by decide,by decide,by decide,rfl,31244,rfl⟩
  · exact ⟨24,104,29,by decide,by decide,by decide,rfl,16928,rfl⟩
  · exact ⟨9,105,68,by decide,by decide,by decide,rfl,31524,rfl⟩
  · exact ⟨6,173,8,by decide,by decide,by decide,rfl,7328,rfl⟩
  · exact ⟨9,59,120,by decide,by decide,by decide,rfl,31476,rfl⟩
  · exact ⟨3,139,54,by decide,by decide,by decide,rfl,32772,rfl⟩
  · exact ⟨6,100,99,by decide,by decide,by decide,rfl,43338,rfl⟩
  · exact ⟨9,49,156,by decide,by decide,by decide,rfl,34212,rfl⟩
  · exact ⟨9,57,152,by decide,by decide,by decide,rfl,38532,rfl⟩
  · exact ⟨7,175,40,by decide,by decide,by decide,rfl,30940,rfl⟩
  · exact ⟨12,1,208,by decide,by decide,by decide,rfl,13472,rfl⟩
  · exact ⟨3,181,52,by decide,by decide,by decide,rfl,41092,rfl⟩
  · exact ⟨5,11,220,by decide,by decide,by decide,rfl,12100,rfl⟩

private theorem all_of_primes
    (hprime : ∀ n : ℕ, n.Prime → 3 < n → ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ n = 2 * x + y + z ∧
    IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2))
    (n : ℕ) (hn : 3 < n) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ n = 2 * x + y + z ∧
    IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hp : n.Prime
    · exact hprime n hp hn
    obtain ⟨a,b,ha,hb,rfl⟩ := (Nat.not_prime_iff_exists_mul_eq (by omega)).mp hp
    have ha₂ : 2 ≤ a := by
      by_contra! h
      interval_cases a <;> simp_all
    have hb₂ : 2 ≤ b := by
      by_contra! h
      interval_cases b <;> simp_all
    by_cases hag : 3 < a
    · exact scale (by omega) (ih a ha hag)
    by_cases hbg : 3 < b
    · rw [Nat.mul_comm]
      exact scale (by omega) (ih b hb hbg)
    have ha_cases : a = 2 ∨ a = 3 := by omega
    have hb_cases : b = 2 ∨ b = 3 := by omega
    rcases ha_cases with rfl | rfl <;> rcases hb_cases with rfl | rfl
    · exact ⟨1,1,1,by decide,by decide,by decide,rfl,8,rfl⟩
    · exact ⟨1,2,2,by decide,by decide,by decide,rfl,22,rfl⟩
    · exact ⟨1,2,2,by decide,by decide,by decide,rfl,22,rfl⟩
    · exact ⟨2,4,1,by decide,by decide,by decide,rfl,38,rfl⟩

/-- Prime indices above 250 congruent to 1 modulo 4. -/
def H1 : Prop := ∀ n : ℕ, n.Prime → 250 < n → n % 4 = 1 →
  ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ n = 2 * x + y + z ∧
    IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2)

/-- Prime indices above 250 congruent to 3 modulo 4. -/
def H2 : Prop := ∀ n : ℕ, n.Prime → 250 < n → n % 4 = 3 →
  ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ n = 2 * x + y + z ∧
    IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2)

theorem main : H1 → H2 → OMA.R_oeis_a343897_R1.H2 := by
  intro h1 h2 n _ hn
  apply all_of_primes (n := n) ?_ hn
  intro p hp hgt
  by_cases hsmall : p ≤ 250
  · exact small_primes hp hgt hsmall
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  have hcases : p % 4 = 1 ∨ p % 4 = 3 := by omega
  rcases hcases with hc | hc
  · exact h1 p hp (by omega) hc
  · exact h2 p hp (by omega) hc

end OMA.R_oeis_a343897_R1_H2_R1
