import Mathlib

/-!
# The Frobenius number of four consecutive denominations

Source: https://arxiv.org/abs/2611.34386, Lemma 4.8, by Shuangqing Liu,
Qianfei Zhang, Shikang Yu, Menglong Zhang, and Lijun Ji.

For a positive integer a, the greatest integer that cannot be written
as a nonnegative combination of a, a+1, a+2 and a+3 is
a times the integer quotient (a+1)/3, minus one. For a=1 this is -1.
-/

namespace OMA.S_arxiv_2611_34386

def Represented (a : ℕ) (x : ℤ) : Prop :=
  ∃ c₀ c₁ c₂ c₃ : ℕ,
    x = ((c₀ * a + c₁ * (a + 1) + c₂ * (a + 2) + c₃ * (a + 3) : ℕ) : ℤ)

theorem main :
    ∀ a : ℕ, 1 ≤ a →
      IsGreatest {x : ℤ | ¬ Represented a x} (((a * ((a + 1) / 3) : ℕ) : ℤ) - 1) := by
  sorry

end OMA.S_arxiv_2611_34386