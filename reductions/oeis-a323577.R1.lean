import OMAStatements.S_oeis_a323577

/-!
The Euler product converges to a positive constant. The power 2048 = 2¹¹
then identifies the arithmetic progression for the remaining density claim.
-/

namespace OMA.R_oeis_a323577_R1

open OMA.S_oeis_a323577 Filter
open scoped Topology
open Classical

def H1 : Prop :=
  (∃ C : ℝ, 0 < C ∧
    HasProd (fun q : Nat.Primes => 1 - 1 / (((q : ℕ) : ℝ) * (((q : ℕ) : ℝ) - 1))) C) ∧
  (∀ p : ℕ, IsTerm p ↔ p.Prime ∧ orderOf (2 : ZMod p) = p-1 ∧ p%11=1)

def H2 : Prop :=
  ∀ C : ℝ,
    HasProd (fun q : Nat.Primes => 1 - 1 / (((q : ℕ) : ℝ) * (((q : ℕ) : ℝ) - 1))) C →
    Tendsto (fun N : ℕ => (Nat.count
      (fun p : ℕ => p.Prime ∧ orderOf (2 : ZMod p) = p-1 ∧ p%11=1) (N+1) : ℝ) /
        (Nat.primeCounting N : ℝ)) atTop (nhds (10/109*C))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a323577.main := by
  rintro ⟨⟨C,_,prod⟩,classify⟩ density
  refine ⟨C,prod,?_⟩
  have hcount (n : ℕ) : Nat.count IsTerm n =
      Nat.count (fun p : ℕ => p.Prime ∧ orderOf (2 : ZMod p) = p-1 ∧ p%11=1) n := by
    simp only [Nat.count_eq_card_filter_range]
    congr 1
    ext p
    simp only [Finset.mem_filter,classify]
  simpa only [hcount] using density C prod

end OMA.R_oeis_a323577_R1
