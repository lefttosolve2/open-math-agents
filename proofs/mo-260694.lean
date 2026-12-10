import OMAStatements.S_mo_260694

open OMA.S_mo_260694

theorem OMA.solution : type_of% @OMA.S_mo_260694.main := by
  have hrel : b * a * b⁻¹ = a ^ 2 := by
    have h := PresentedGroup.one_of_mem (rels := ({rel} : Set (FreeGroup (Fin 2))))
      (Set.mem_singleton rel)
    simp only [rel, map_mul, map_inv, map_pow] at h
    exact mul_inv_eq_one.mp h
  have hc (k : ℕ) : b ^ k * a * (b ^ k)⁻¹ = a ^ (2 ^ k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      calc
        b ^ (k + 1) * a * (b ^ (k + 1))⁻¹ =
            b * (b ^ k * a * (b ^ k)⁻¹) * b⁻¹ := by
              rw [pow_succ']
              group
        _ = b * a ^ (2 ^ k) * b⁻¹ := by rw [ih]
        _ = (b * a * b⁻¹) ^ (2 ^ k) := conj_pow.symm
        _ = a ^ (2 ^ (k + 1)) := by rw [hrel, ← pow_mul, pow_succ']
  have hw (k : ℕ) :
      a⁻¹ * b ^ k * a * (b ^ k)⁻¹ * a * b ^ k * a⁻¹ * (b ^ k)⁻¹ = 1 := by
    calc
      _ = a⁻¹ * ((b ^ k * a * (b ^ k)⁻¹) * a) *
            (b ^ k * a * (b ^ k)⁻¹)⁻¹ := by group
      _ = a⁻¹ * (a ^ (2 ^ k) * a) * (a ^ (2 ^ k))⁻¹ := by rw [hc]
      _ = 1 := by
        rw [← pow_succ, pow_succ']
        group
  let f : Fin 2 → Multiplicative ℤ := fun i =>
    if i = 0 then 1 else Multiplicative.ofAdd 1
  have hf : ∀ r ∈ ({rel} : Set (FreeGroup (Fin 2))), FreeGroup.lift f r = 1 := by
    intro r hr
    rw [Set.mem_singleton_iff.mp hr]
    simp [rel, f]
  let g : BS12 →* Multiplicative ℤ := PresentedGroup.toGroup hf
  have ha : g a = 1 := by simp [g, a, f]
  have hb : g b = Multiplicative.ofAdd 1 := by simp [g, b, f]
  refine ⟨?_, hw⟩
  intro k
  constructor
  · intro h
    have hh := congrArg g h
    simp only [map_mul, map_inv, map_pow, map_one, ha, hb] at hh
    have hhh := congrArg Multiplicative.toAdd hh
    change -(0 : ℤ) + (k • (1 : ℤ)) + 0 - (k • (1 : ℤ)) + 0 +
      (k • (1 : ℤ)) - 0 - 1 = 0 at hhh
    simp at hhh
    omega
  · rintro rfl
    simpa using hw 1
