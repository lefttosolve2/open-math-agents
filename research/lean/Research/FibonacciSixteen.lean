import Research.FibonacciPairReservations

namespace FibonacciPairReservations

open FibonacciResidueRecipients

private theorem fib_twenty_four (n : ℕ) : (n+24).fib%16 = n.fib%16 := by
  induction n using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more n a b =>
    rw [show (n+2)+24=(n+24)+2 by omega,Nat.fib_add_two (n:=n+24),Nat.fib_add_two (n:=n),
      Nat.add_mod, a, show n+24+1=n+1+24 by omega,b,←Nat.add_mod]

theorem fibonacci_mod_sixteen (n : ℕ) : n.fib%16=(n%24).fib%16 := by
  have rem (k r : ℕ) : (24*k+r).fib%16=r.fib%16 := by
    induction k with
    | zero => simp
    | succ k ih => rw [show 24*(k+1)+r=24*k+r+24 by omega,fib_twenty_four,ih]
  conv_lhs => rw [show n=24*(n/24)+n%24 by omega]
  exact rem ..

/-- On both negative odd index classes, the value avoids one modulo sixteen. -/
theorem negative_index_not_one_sixteen {i : ℕ} (res : i%8=3 ∨ i%8=5) : i.fib%16≠1 := by
  have table : ∀ a : Fin 24, (a.val%8=3 ∨ a.val%8=5) → a.val.fib%16≠1 := by decide +kernel
  rw [fibonacci_mod_sixteen]
  apply table ⟨i%24,Nat.mod_lt _ (by decide)⟩
  simpa only [Nat.mod_mod_of_dvd i (by decide : 8∣24)] using res

/-- At any index, a Fibonacci number congruent to one modulo sixteen is one
modulo three. -/
theorem fibonacci_one_sixteen {i : ℕ} (one : i.fib%16=1) : i.fib%3=1 := by
  have table : ∀ a : Fin 24, a.val.fib%16=1 → (a.val%8).fib%3=1 := by decide +kernel
  rw [fibonacci_mod_sixteen] at one
  rw [fibonacci_mod_three]
  simpa only [Nat.mod_mod_of_dvd i (by decide : 8∣24)] using
    table ⟨i%24,Nat.mod_lt _ (by decide)⟩ one

/-- At an index coprime to six, the Fibonacci number is minus one modulo
three exactly when its residue modulo sixteen is five or nine. -/
theorem fibonacci_unit_index_classes {i : ℕ} (unit : i%6=1 ∨ i%6=5) :
    i.fib%3=2 ↔ i.fib%16=5 ∨ i.fib%16=9 := by
  have table : ∀ a : Fin 24, (a.val%6=1 ∨ a.val%6=5) →
      ((a.val%8).fib%3=2 ↔ a.val.fib%16=5 ∨ a.val.fib%16=9) := by decide +kernel
  rw [fibonacci_mod_three,fibonacci_mod_sixteen]
  have r : (i%24)%6=1 ∨ (i%24)%6=5 := by
    simpa only [Nat.mod_mod_of_dvd i (by decide : 6∣24)] using unit
  simpa only [Nat.mod_mod_of_dvd i (by decide : 8∣24)] using
    table ⟨i%24,Nat.mod_lt _ (by decide)⟩ r

/-- The criterion applies to both members of each reciprocal pair. -/
theorem pairPool_two_mod_three_iff {I : Finset ℕ} (branch : ∀ i∈I,i%90=89)
    {b : ℕ} (mem : b∈pairPool I) : b%3=2 ↔ b%16=5 ∨ b%16=9 := by
  rcases Finset.mem_union.mp mem with m|m
  · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp m
    exact fibonacci_unit_index_classes (by have := branch i hi; omega)
  · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp m
    exact fibonacci_unit_index_classes (by have := branch i hi; omega)

/-- A prime divisor with these residues is exterior to every collection of
paired Fibonacci bases, irrespective of its indices. -/
theorem two_mod_three_one_sixteen_outside {I : Finset ℕ} {b : ℕ}
    (two : b%3=2) (one : b%16=1) : b∉pairPool I := by
  intro mem
  rcases Finset.mem_union.mp mem with m|m
  · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp m
    have e := fibonacci_one_sixteen one
    omega
  · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp m
    have e := fibonacci_one_sixteen one
    omega

end FibonacciPairReservations

#print axioms FibonacciPairReservations.fibonacci_mod_sixteen
#print axioms FibonacciPairReservations.negative_index_not_one_sixteen
#print axioms FibonacciPairReservations.fibonacci_one_sixteen
#print axioms FibonacciPairReservations.fibonacci_unit_index_classes
#print axioms FibonacciPairReservations.pairPool_two_mod_three_iff
#print axioms FibonacciPairReservations.two_mod_three_one_sixteen_outside
