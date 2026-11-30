import OMAStatements.S_mo_300238

open OMA.S_mo_300238

private lemma inverse_eq : ∀ a b : ZMod 6, a * b = 1 → b = a := by decide

private lemma cube_eq : ∀ a : ZMod 6, a ^ 3 = a := by decide

private lemma shorten (a : ZMod 6) (n : ℕ) : ∃ k : Fin 3, a ^ n = a ^ k.val := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < 3
    · exact ⟨⟨n, hn⟩, rfl⟩
    · have hn' : n - 3 + 3 = n := by omega
      obtain ⟨k, hk⟩ := ih (n - 3 + 1) (by omega)
      refine ⟨k, ?_⟩
      calc
        a ^ n = a ^ (n - 3 + 3) := by rw [hn']
        _ = a ^ (n - 3 + 1) := by rw [pow_add, cube_eq, pow_succ]
        _ = a ^ k.val := hk

private lemma det_power {a v : Matrix (Fin 1) (Fin 1) (ZMod 6)}
    (h : IsIntegerPower a v) : ∃ k : ℕ, v.det = a.det ^ k := by
  rcases h with ⟨k, rfl⟩ | ⟨b, hab, _, k, rfl⟩
  · exact ⟨k, Matrix.det_pow _ _⟩
  · have hdet : a.det * b.det = 1 := by
      rw [← Matrix.det_mul, hab, Matrix.det_one]
    exact ⟨k, by rw [Matrix.det_pow, inverse_eq _ _ hdet]⟩

private lemma missingProduct :
    ∀ s t : ZMod 6, ∃ x : ZMod 6, ∀ a b : Fin 3, x ≠ s ^ a.val * t ^ b.val := by
  decide

/-- Already over Z/6Z, two scalar generators cannot reach every residue. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_300238.main) := by
  intro h
  obtain ⟨s, t, hrep⟩ := h 2 3 1 (by decide) (by decide) (by decide)
  obtain ⟨x, hx⟩ := missingProduct s.det t.det
  let A : Matrix (Fin 1) (Fin 1) (ZMod 6) := fun _ _ => x
  have hA : A.det = x := Matrix.det_fin_one _
  obtain ⟨s₁, t₁, s₂, t₂, s₃, hs₁, ht₁, hs₂, ht₂, hs₃, heq⟩ := hrep A
  obtain ⟨a₁, ha₁⟩ := det_power hs₁
  obtain ⟨b₁, hb₁⟩ := det_power ht₁
  obtain ⟨a₂, ha₂⟩ := det_power hs₂
  obtain ⟨b₂, hb₂⟩ := det_power ht₂
  obtain ⟨a₃, ha₃⟩ := det_power hs₃
  have hd : x = s.det ^ (a₁ + a₂ + a₃) * t.det ^ (b₁ + b₂) := by
    rw [← hA, heq, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul,
      ha₁, hb₁, ha₂, hb₂, ha₃]
    simp only [pow_add]
    ac_rfl
  obtain ⟨a, ha⟩ := shorten s.det (a₁ + a₂ + a₃)
  obtain ⟨b, hb⟩ := shorten t.det (b₁ + b₂)
  exact hx a b (by rwa [ha, hb] at hd)
