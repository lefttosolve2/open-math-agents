import OMAReductions.R_ErdosMoser_erdos_moser_conjecture_R1
import Mathlib
namespace OMA.R_ErdosMoser_erdos_moser_conjecture_R1_H1_R1
def H1 : Prop := ∀ k m : ℕ, 0 < k → 0 < m → Odd k → ErdosMoser.powerSum k m = m ^ k → k = 1
def H2 : Prop := ∀ k m : ℕ, 0 < k → 0 < m → Odd k → ErdosMoser.powerSum k m = m ^ k → m = 3
theorem main : H1 → H2 → OMA.R_ErdosMoser_erdos_moser_conjecture_R1.H1 := by
  intro h1 h2 k m hk hm hodd hsum
  exact ⟨h1 k m hk hm hodd hsum, h2 k m hk hm hodd hsum⟩
end OMA.R_ErdosMoser_erdos_moser_conjecture_R1_H1_R1
