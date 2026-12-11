import OMAReductions.R_oeis_a064796_R1

-- Adapted from the merged root proof proofs/oeis-a064796.lean, keeping only the part this step needs.

open OMA.S_oeis_a064796 (f)

theorem C (n : ℕ) : f n = ((n + 1) / 2) * (n + 2 - (n + 1) / 2) := by
  let k := n / 2
  by_cases hp : n % 2 = 1
  · have h : (n + 1) * (n + 3) = (k + 1) * (k + 2) * 4 := by rw [show n = 2 * k + 1 by omega]; ring
    rw [f, if_pos hp, h, show (n + 1) / 2 = k + 1 by omega, show n + 2 - (k + 1) = k + 2 by omega]; omega
  · have h : n * (n + 4) = k * (k + 2) * 4 := by rw [show n = 2 * k by omega]; ring
    rw [f, if_neg hp, h, show (n + 1) / 2 = k by omega, show n + 2 - k = k + 2 by omega]; omega

theorem R {n : ℕ} (i : Fin n) : (finRotate n i).1 = if i.1 + 1 < n then i.1 + 1 else 0 := by
  have := i.neZero
  rw [finRotate_apply, Fin.val_add, Fin.val_one', Nat.add_mod_mod]
  split
  · exact Nat.mod_eq_of_lt ‹_›
  · rw [show i.1 + 1 = n by omega, Nat.mod_self]

def Z {n : ℕ} (i : Fin n) : Fin n := ⟨if i.1 % 2 = 0 then i.1 / 2 else n - 1 - i.1 / 2, by split <;> omega⟩

theorem ZI (n : ℕ) : Function.Injective (@Z n) := by
  intro i j h
  have := congrArg Fin.val h
  simp only [Z] at this
  ext; split at this <;> split at this <;> omega

theorem ZV {n : ℕ} (i : Fin n) : (Z i).1 + 1 = if i.1 % 2 = 0 then i.1 / 2 + 1 else n - i.1 / 2 := by
  simp only [Z]; split <;> omega

theorem P (n u v : ℕ) (hu : u ≤ (n + 1) / 2) (hv : u + v ≤ n + 2) : u * v ≤ f n := by
  rw [C]
  have : (n + 1) / 2 * 2 ≤ n + 1 := by omega
  generalize (n + 1) / 2 = m at *
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hu
  calc u * v ≤ u * (n + 2 - (u + d) + d) := Nat.mul_le_mul_left _ (by omega)
    _ ≤ _ := by
      have : u ≤ n + 2 - (u + d) := by omega
      generalize n + 2 - (u + d) = w at *; nlinarith

theorem OMA.solution : OMA.R_oeis_a064796_R1.H2 := fun n _ _ hb => by
  obtain ⟨i, hi⟩ := hb (Equiv.ofBijective Z ⟨ZI n, Finite.surjective_of_injective (ZI n)⟩)
  refine hi.trans ?_
  show ((Z i).1 + 1) * ((Z (finRotate n i)).1 + 1) ≤ f n
  have := R i
  rw [ZV, ZV]
  split at this <;> split <;> split <;> first
    | exact P n _ _ (by omega) (by omega)
    | (rw [Nat.mul_comm]; exact P n _ _ (by omega) (by omega))
