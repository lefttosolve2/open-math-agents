import ThmCP2
import Abound5
import Abound11
import Abound181
import Erdos1052H1HargraveBridge

open Erdos1052H1HargraveBridge in
theorem h1_classify : ∀ n : ℕ, ThmA.IsUnitaryPerfect n → SquareShape n →
    n = 6 ∨ n = 60 ∨ n = 90 ∨ n = 87360 := by
  intro n hn hs
  obtain ⟨a, z, m, hz, hz2, hnd, hm, hsq, hzm⟩ := hs
  exact ThmC.theoremP2' Row6.abound_3_2 Row6.abound_5_2 Row6.abound_11_2
    Row6.abound_181_2 n hn (Or.inr ⟨a, z, m, hz, hz2, hnd, hm, hsq, hzm⟩)

theorem h1_finite : Erdos1052H1HargraveBridge.H1Set.Finite :=
  Erdos1052H1HargraveBridge.h1_of_square_classification h1_classify

#print axioms h1_finite
