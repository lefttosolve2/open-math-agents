import OMAReductions.R_OeisA287616_conjecture_R1_H2_R1
import Mathlib

/-!
# Leaving the two unit coordinates at 3 in the odd descent for A287616

Credit: @czm111111
Parent: https://lefttosolve.com/p/OeisA287616.conjecture.R1.H2.R1.H2

For the form of Cao, Guo, Qiu, Feng and Gao (arXiv:2606.26035) we first
change the primitive representation, with no bound on the length of the
sequence of moves. The first step puts exactly one of the outer coordinates
in the zero class modulo 3. The remaining tasks start on these two strata
and ask for a primitive representation with the desired signs modulo 6
and 10. Such a representation beats the original rank regardless of the
cost of the intermediate moves.
-/

namespace OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R2

/-- Escape from the unit classes. The norm 23 itself is exceptional. -/
def H1 : Prop :=
  ∀ n u v w : ℕ, 0 < n →
    15*u^2 + 5*v^2 + 3*w^2 = 120*n + 23 → u.gcd (v.gcd w) = 1 →
    u%2 = 1 → v%2 = 1 → w%2 = 1 →
    ∃ a b c : ℕ, 15*a^2 + 5*b^2 + 3*c^2 = 120*n + 23 ∧
      a.gcd (b.gcd c) = 1 ∧ a%2 = 1 ∧ b%2 = 1 ∧ c%2 = 1 ∧
      ((3 ∣ a ∧ ¬ 3 ∣ c) ∨ (¬ 3 ∣ a ∧ 3 ∣ c))

/-- Start at a triple with only the first coordinate divisible by 3. -/
def H2 : Prop :=
  ∀ n a b c : ℕ, 0 < n →
    15*a^2 + 5*b^2 + 3*c^2 = 120*n + 23 → a.gcd (b.gcd c) = 1 →
    a%2 = 1 → b%2 = 1 → c%2 = 1 → 3 ∣ a → ¬ 3 ∣ c →
    ∃ x y z : ℕ, 15*x^2 + 5*y^2 + 3*z^2 = 120*n + 23 ∧
      x.gcd (y.gcd z) = 1 ∧ x%2 = 1 ∧ y%6 = 1 ∧ z%10 = 1

/-- Start at a triple with only the third coordinate divisible by 3. -/
def H3 : Prop :=
  ∀ n a b c : ℕ, 0 < n →
    15*a^2 + 5*b^2 + 3*c^2 = 120*n + 23 → a.gcd (b.gcd c) = 1 →
    a%2 = 1 → b%2 = 1 → c%2 = 1 → ¬ 3 ∣ a → 3 ∣ c →
    ∃ x y z : ℕ, 15*x^2 + 5*y^2 + 3*z^2 = 120*n + 23 ∧
      x.gcd (y.gcd z) = 1 ∧ x%2 = 1 ∧ y%6 = 1 ∧ z%10 = 1

theorem main : H1 → H2 → H3 → OMA.R_OeisA287616_conjecture_R1_H2_R1.H2 := by
  intro escape first last
  intro n u v w hq hp ho _ hbad
  obtain ⟨hu,hv,hw⟩ := ho
  have good : ∃ x y z : ℕ, 15*x^2 + 5*y^2 + 3*z^2 = 120*n + 23 ∧
      x.gcd (y.gcd z) = 1 ∧ x%2 = 1 ∧ y%6 = 1 ∧ z%10 = 1 := by
    by_cases hn : n = 0
    · subst n
      exact ⟨1,1,1,by decide⟩
    have h := Nat.pos_of_ne_zero hn
    obtain ⟨a,b,c,hf,hg,ha,hb,hc,hs⟩ := escape n u v w h hq hp hu hv hw
    rcases hs with ⟨i,j⟩ | ⟨i,j⟩
    · exact first n a b c h hf hg ha hb hc i j
    · exact last n a b c h hf hg ha hb hc i j
  obtain ⟨x,y,z,hf,hg,hx,hy,hz⟩ := good
  refine ⟨x,y,z,hf,hg,?_⟩
  have hyo : y%2 = 1 := by omega
  have hzo : z%2 = 1 := by omega
  have small : x+y+z < 3 * (120*n+23) + 1 := by
    have ax := Nat.le_self_pow (by decide : 2 ≠ 0) x
    have ay := Nat.le_self_pow (by decide : 2 ≠ 0) y
    have az := Nat.le_self_pow (by decide : 2 ≠ 0) z
    omega
  have pos : 0 < (5 * ((if v%6 = 1 then 0 else 1) +
      (if w%10 = 1 then 0 else 1)) : ℕ) := by split_ifs <;> omega
  simp only [hu,hv,hw,hx,hy,hz,hyo,hzo,true_and,ite_true,add_zero,
    ite_self,mul_zero,zero_mul,zero_add]
  have aux (k : ℕ) (hk : 0 < k) :
      x+y+z < k * (3 * (120*n+23)+1) + u+v+w := by
    have hle := Nat.mul_le_mul_right (3 * (120*n+23)+1) (show 1 ≤ k from hk)
    rw [one_mul] at hle
    omega
  apply aux
  omega

end OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R2
