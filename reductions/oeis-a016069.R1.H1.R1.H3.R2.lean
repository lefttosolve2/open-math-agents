import OMAReductions.R_oeis_a016069_R1_H1_R1

/- Classify all small roots, then retain only the two possible endings in the large ranges. -/
namespace OMA.R_oeis_a016069_R1_H1_R1_H3_R2

open OMA.S_oeis_a016069 (P)

/-- Classify roots within the range of the prefix and suffix certificates. -/
def H1 : Prop := ∀ k : ℕ, k ≤ 10^15 → k%10 ≠ 0 → k%2 = 0 → P k →
  k ∈ ([4,6,8,12,22,26,38,88,212,264,3114] : List ℕ)

/-- Exclude large even roots of two-digit squares ending in four. -/
def H2 : Prop := ∀ k : ℕ, 10^15 < k → k ≤ 10^27 → k%10 ≠ 0 → k%2 = 0 →
  k^2%10 = 4 → ¬ P k

/-- Exclude large even roots of two-digit squares ending in six. -/
def H3 : Prop := ∀ k : ℕ, 10^15 < k → k ≤ 10^27 → k%10 ≠ 0 → k%2 = 0 →
  k^2%10 = 6 → ¬ P k

theorem main : H1 → H2 → H3 → OMA.R_oeis_a016069_R1_H1_R1.H3 := by
  intro front four six k bound unit even digits
  by_cases small : k ≤ 10^15
  · exact front k small unit even digits
  have ends : k^2%10 = 4 ∨ k^2%10 = 6 := by
    have evenLast : k % 10 % 2 = 0 := by rwa [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 10)]
    have opts : k%10 = 2 ∨ k%10 = 4 ∨ k%10 = 6 ∨ k%10 = 8 := by omega
    have sq : k^2 % 10 = (k%10)^2 % 10 := ((Nat.mod_modEq k 10).pow 2).symm
    rcases opts with e|e|e|e <;> simp [sq,e]
  rcases ends with last | last
  · exact False.elim (four k (Nat.lt_of_not_ge small) bound unit even last digits)
  · exact False.elim (six k (Nat.lt_of_not_ge small) bound unit even last digits)

end OMA.R_oeis_a016069_R1_H1_R1_H3_R2
