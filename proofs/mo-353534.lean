import OMAStatements.S_mo_353534

open Matrix

private abbrev S := Matrix.SpecialLinearGroup (Fin 2) ℂ

private def z : S := ⟨-1, by rw [Matrix.det_neg]; norm_num⟩

private theorem z_sq : z * z = 1 := by
  apply Subtype.ext
  change (-(1 : Matrix (Fin 2) (Fin 2) ℂ)) * (-1) = 1
  simp

private theorem z_ne : z ≠ 1 := by
  intro h
  have hh := congrArg (fun a : S => a.val 0 0) h
  norm_num [z, Matrix.one_apply] at hh

private theorem z_comm (a : S) : a * z = z * a := by
  apply Subtype.ext
  change a.val * (-(1 : Matrix (Fin 2) (Fin 2) ℂ)) = -1 * a.val
  simp

private theorem center_scalar (n : ℕ) (a : GeneralLinearGroup (Fin n) ℂ)
    (ha : a ∈ Subgroup.center _) : ∃ c : ℂ, (a : Matrix (Fin n) (Fin n) ℂ) = c • 1 := by
  rw [Matrix.GeneralLinearGroup.center_eq_range_scalar] at ha
  obtain ⟨u, rfl⟩ := ha
  refine ⟨(u : ℂ), ?_⟩
  rw [Matrix.GeneralLinearGroup.coe_scalar, Matrix.smul_one_eq_diagonal]
  ext i j
  simp [Matrix.scalar_apply, Matrix.diagonal_apply]

theorem OMA.solution : type_of% @OMA.S_mo_353534.main := by
  intro n ⟨ρ, hinj, hc⟩
  let a : S × S := (z, 1)
  let b : S × S := (1, z)
  have hca : a ∈ Subgroup.center (S × S) := Subgroup.mem_center_iff.2 fun x => by ext <;> simp [a, z_comm]
  have hcb : b ∈ Subgroup.center (S × S) := Subgroup.mem_center_iff.2 fun x => by ext <;> simp [b, z_comm]
  have ha : a * a = 1 := by simp [a, Prod.mk_mul_mk, z_sq]
  have hb : b * b = 1 := by simp [b, Prod.mk_mul_mk, z_sq]
  have hn₁ : a ≠ 1 := fun h => z_ne (congrArg Prod.fst h)
  have hn₂ : b ≠ 1 := fun h => z_ne (congrArg Prod.snd h)
  have hn₃ : a ≠ b := fun h => z_ne (congrArg Prod.fst h)
  by_cases hn : n = 0
  · subst n
    exact hn₁ (hinj (Units.ext (by ext i; exact i.elim0)))
  have i : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
  have aux (x : S × S) (hx : x ∈ Subgroup.center (S × S)) (hx₂ : x * x = 1)
      (hx₁ : x ≠ 1) : ((ρ x : GeneralLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) = -(1 : Matrix (Fin n) (Fin n) ℂ) := by
    obtain ⟨c, h⟩ := center_scalar n (ρ x) (hc x hx)
    have hh := congrArg Units.val (by rw [← map_mul, hx₂, map_one] : ρ x * ρ x = 1)
    simp only [Units.val_mul, Units.val_one] at hh
    rw [h, smul_mul_smul_comm, mul_one] at hh
    have hh' := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M i i) hh
    have hsq : c ^ 2 = 1 := by simpa [Matrix.one_apply, pow_two] using hh'
    rcases sq_eq_one_iff.mp hsq with he | he
    · exfalso
      apply hx₁
      apply hinj
      rw [map_one]
      apply Units.ext
      simpa [he] using h
    · simpa [he] using h
  exact hn₃ (hinj (Units.ext ((aux a hca ha hn₁).trans (aux b hcb hb hn₂).symm)))
