import OMAReductions.R_oeis_a263321_R1

/-!
The half-value sieve was described by @i-kacba in desk note #690856 and
@AlAntonov in #2443892. We show that it preserves the entire collision
relation, so it works for injectivity on any set of even-valued inputs.
-/

namespace A263321Half

theorem double_mod_iff (x y m : ℕ) :
    2 * x ≡ 2 * y [MOD m] ↔ x ≡ y [MOD (if Even m then m / 2 else m)] := by
  by_cases hm : Even m
  · rw [if_pos hm]
    obtain ⟨d, rfl⟩ := hm.two_dvd
    rw [Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    exact Nat.ModEq.mul_left_cancel_iff' (by decide : 2 ≠ 0)
  · rw [if_neg hm]
    have hc : Nat.Coprime m 2 := Nat.coprime_two_right.mpr (Nat.not_even_iff_odd.mp hm)
    exact ⟨Nat.ModEq.cancel_left_of_coprime hc, Nat.ModEq.mul_left 2⟩

theorem halve_injOn {α : Type*} (S : Set α) (f : α → ℕ)
    (he : ∀ i ∈ S, Even (f i)) (m : ℕ) :
    Set.InjOn (fun i => f i % m) S ↔
      Set.InjOn (fun i => (f i / 2) % (if Even m then m / 2 else m)) S := by
  have collision (i : α) (hi : i ∈ S) (j : α) (hj : j ∈ S) :
      f i ≡ f j [MOD m] ↔
        f i / 2 ≡ f j / 2 [MOD (if Even m then m / 2 else m)] := by
    have h := double_mod_iff (f i / 2) (f j / 2) m
    rw [Nat.mul_div_cancel' (he i hi).two_dvd, Nat.mul_div_cancel' (he j hj).two_dvd] at h
    exact h
  constructor
  · intro h i hi j hj hij
    exact h hi hj ((collision i hi j hj).mpr hij)
  · intro h i hi j hj hij
    exact h hi hj ((collision i hi j hj).mp hij)

end A263321Half

theorem OMA.solution : OMA.R_oeis_a263321_R1.H1 := by
  intro n m _
  refine A263321Half.halve_injOn (Finset.Icc 1 n : Set ℕ)
    (fun k : ℕ => Nat.totient k * Nat.primeCounting (k ^ 2)) ?_ m
  intro k hk
  have hkpos : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  by_cases h : 2 < k
  · exact (Nat.totient_even h).mul_right _
  · interval_cases k <;> decide
