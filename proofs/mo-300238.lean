import OMAStatements.S_mo_300238

open OMA.S_mo_300238

namespace OMA.X_mo_300238

abbrev R := ZMod 15

theorem finitePowers (a : R) (n : ℕ) : ∃ k : Fin 5, a ^ n = a ^ (k : ℕ) := by
  have hp := (by decide +kernel : ∀ a : R, a ^ 5 = a) a
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < 5
    · exact ⟨⟨n, hn⟩, rfl⟩
    have he : a ^ n = a ^ (n - 4) := by
      calc
        _ = a ^ ((n - 5) + 5) := by congr 1; omega
        _ = a ^ (n - 5) * a := by rw [pow_add, hp]
        _ = _ := by rw [← pow_succ]; congr 1; omega
    obtain ⟨k, hk⟩ := ih (n - 4) (by omega)
    exact ⟨k, he.trans hk⟩

theorem inversePower (a r : R) (h : IsIntegerPower a r) : ∃ k : ℕ, r = a ^ k := by
  rcases h with ⟨k, hk⟩ | ⟨b, hab, _, k, hk⟩
  · exact ⟨k, hk⟩
  · have hb := (by decide +kernel : ∀ a b : R, a * b = 1 → b = a ^ 3) _ _ hab
    exact ⟨3 * k, by rw [hk, hb, pow_mul]⟩

theorem fourthPowerFactors : ∀ a b : R, (a * b) ^ 4 = 1 → a ^ 4 = 1 ∧ b ^ 4 = 1 := by
  decide +kernel

theorem oneOfPowers : ∀ a : R, a ^ 4 ≠ 1 →
    ∀ k : Fin 5, (a ^ (k : ℕ)) ^ 4 = 1 → a ^ (k : ℕ) = 1 := by decide +kernel

theorem missedUnit : ∀ a : R, ∃ x : R, x ^ 4 = 1 ∧ ∀ k : Fin 5, x ≠ a ^ (k : ℕ) := by
  decide +kernel

theorem collapse (a : R) (ha : a ^ 4 ≠ 1) (k : ℕ) (hk : (a ^ k) ^ 4 = 1) : a ^ k = 1 := by
  obtain ⟨j, hj⟩ := finitePowers a k
  rw [hj] at hk ⊢
  exact oneOfPowers a ha j hk

theorem noScalarGenerators (s t : R) (h : ∀ x : R, HasRepresentation s t x) : False := by
  have hp (x : R) : ∃ k l : ℕ, x = s ^ k * t ^ l := by
    obtain ⟨s₁, t₁, s₂, t₂, s₃, hs₁, ht₁, hs₂, ht₂, hs₃, hx⟩ := h x
    obtain ⟨k₁, rfl⟩ := inversePower s s₁ hs₁
    obtain ⟨l₁, rfl⟩ := inversePower t t₁ ht₁
    obtain ⟨k₂, rfl⟩ := inversePower s s₂ hs₂
    obtain ⟨l₂, rfl⟩ := inversePower t t₂ ht₂
    obtain ⟨k₃, rfl⟩ := inversePower s s₃ hs₃
    refine ⟨k₁ + k₂ + k₃, l₁ + l₂, hx.trans ?_⟩
    simp only [pow_add]
    ac_rfl
  by_cases hs : s ^ 4 = 1
  · by_cases ht : t ^ 4 = 1
    · obtain ⟨k, l, hz⟩ := hp 0
      have hk : (s ^ k) ^ 4 = 1 := by rw [← pow_mul, Nat.mul_comm, pow_mul, hs, one_pow]
      have hl : (t ^ l) ^ 4 = 1 := by rw [← pow_mul, Nat.mul_comm, pow_mul, ht, one_pow]
      have he : (0 : R) ^ 4 = 1 := by rw [hz, mul_pow, hk, hl, one_mul]
      exact (by decide : (0 : R) ^ 4 ≠ 1) he
    · obtain ⟨x, hx, hxmiss⟩ := missedUnit s
      obtain ⟨k, l, hkl⟩ := hp x
      rw [hkl] at hx
      have hl := collapse t ht l (fourthPowerFactors _ _ hx).2
      obtain ⟨i, hi⟩ := finitePowers s k
      exact hxmiss i (by rw [hkl, hl, mul_one, hi])
  · obtain ⟨x, hx, hxmiss⟩ := missedUnit t
    obtain ⟨k, l, hkl⟩ := hp x
    rw [hkl] at hx
    have hk := collapse s hs k (fourthPowerFactors _ _ hx).1
    obtain ⟨i, hi⟩ := finitePowers t l
    exact hxmiss i (by rw [hkl, hk, one_mul, hi])

theorem mapPower {M N : Type} [Monoid M] [Monoid N] (f : M →* N)
    {a p : M} (h : IsIntegerPower a p) : IsIntegerPower (f a) (f p) := by
  rcases h with ⟨k, rfl⟩ | ⟨b, hab, hba, k, rfl⟩
  · exact Or.inl ⟨k, map_pow f _ _⟩
  · exact Or.inr ⟨f b, by rw [← map_mul, hab, map_one],
      by rw [← map_mul, hba, map_one], k, map_pow f _ _⟩

end OMA.X_mo_300238

open OMA.X_mo_300238

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_300238.main) := by
  intro h
  obtain ⟨S, T, hST⟩ := h 3 5 1 (by decide) (by decide) (by decide)
  let f : Matrix (Fin 1) (Fin 1) R →* R := {
    toFun := fun A => A 0 0
    map_one' := by simp
    map_mul' := by simp [Matrix.mul_apply] }
  apply noScalarGenerators (f S) (f T)
  intro x
  let A : Matrix (Fin 1) (Fin 1) R := fun _ _ => x
  obtain ⟨s₁, t₁, s₂, t₂, s₃, hs₁, ht₁, hs₂, ht₂, hs₃, hA⟩ := hST A
  refine ⟨f s₁, f t₁, f s₂, f t₂, f s₃, mapPower f hs₁, mapPower f ht₁,
    mapPower f hs₂, mapPower f ht₂, mapPower f hs₃, ?_⟩
  have he := congrArg f hA
  simp only [map_mul] at he
  exact he
