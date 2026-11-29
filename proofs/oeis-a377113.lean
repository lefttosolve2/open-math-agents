import OMAStatements.S_oeis_a377113

open OMA.S_oeis_a377113 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a377113.main) := fun h => by
  obtain ⟨φ, hφ⟩ := ((h 2 Nat.prime_two).2 [2] (by simp [displayed])).1
  have h0 := Nat.nth_count (p := fun n => 2 ∣ a n) (n := 2) (by decide)
  have h1 := Nat.nth_count (p := fun n => 2 ∣ a n) (n := 3) (by decide)
  rw [show Nat.count (fun n => 2 ∣ a n) 2 = 0 by decide] at h0
  rw [show Nat.count (fun n => 2 ∣ a n) 3 = 1 by decide] at h1
  have := hφ 0
  simp [gap, h0, h1, Nat.mod_one] at this
