import OMAStatements.S_mo_257424

theorem OMA.solution : type_of% @OMA.S_mo_257424.main := by
  intro R _ _ _ a b c f g hexact
  have hfin : IsFiniteLength R R := isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance, inferInstance⟩
  have hlen_R_ne_top : Module.length R R ≠ ⊤ := Module.length_ne_top_iff.mpr hfin
  have hlen_R_pos : 0 < Module.length R R := by
    rw [pos_iff_ne_zero]
    intro h0
    have hsub := Module.length_eq_zero_iff.mp h0
    exact not_subsingleton R hsub
  have hlen_fin : ∀ n : ℕ, Module.length R (Fin n → R) = n * Module.length R R := by
    intro n
    induction n with
    | zero =>
      simp [Module.length_eq_zero_iff.mpr inferInstance]
    | succ n ih =>
      -- Fin (n + 1) → R ≃ₗ[R] R × (Fin n → R)
      let e : (Fin (n + 1) → R) ≃ₗ[R] R × (Fin n → R) :=
        { toFun := fun v => (v 0, fun i => v i.succ)
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          invFun := fun p => Fin.cons p.1 p.2
          left_inv := fun v => by ext i; refine Fin.cases rfl (fun _ => rfl) i
          right_inv := fun ⟨r, v⟩ => by ext <;> rfl }
      rw [e.length_eq, Module.length_prod, ih]
      push_cast
      ring
  -- Use exactness: range f = ker g, so length (Fin b → R) = length (ker g) + length (range g)
  have hker_eq : LinearMap.ker g = LinearMap.range f := hexact.linearMap_ker_eq
  have hsplit : Module.length R (Fin b → R) =
      Module.length R (LinearMap.ker g) + Module.length R (LinearMap.range g) := by
    have h1 := Module.length_eq_add_of_exact (LinearMap.ker g).subtype g.rangeRestrict
      (Submodule.injective_subtype _) g.surjective_rangeRestrict
      (by
        rw [LinearMap.exact_iff]
        ext x
        simp [LinearMap.mem_ker, LinearMap.mem_range])
    exact h1
  have hle_a : Module.length R (LinearMap.range f) ≤ Module.length R (Fin a → R) := by
    have h1 := Module.length_eq_add_of_exact (LinearMap.ker f).subtype f.rangeRestrict
      (Submodule.injective_subtype _) f.surjective_rangeRestrict
      (by
        rw [LinearMap.exact_iff]
        ext x
        simp [LinearMap.mem_ker, LinearMap.mem_range])
    rw [h1]
    exact le_add_self
  have hle_c : Module.length R (LinearMap.range g) ≤ Module.length R (Fin c → R) :=
    Module.length_le_of_injective (LinearMap.range g).subtype (Submodule.injective_subtype _)
  have htot : Module.length R (Fin b → R) ≤
      Module.length R (Fin a → R) + Module.length R (Fin c → R) := by
    rw [hsplit, hker_eq]
    exact add_le_add hle_a hle_c
  rw [hlen_fin b, hlen_fin a, hlen_fin c, ← add_mul] at htot
  -- Lift from ℕ∞ to ℕ using ENat.coe_toNat
  have hlift : ((b : ℕ) : ℕ∞) * ((Module.length R R).toNat : ℕ∞) ≤
      (((a + c : ℕ) : ℕ∞)) * ((Module.length R R).toNat : ℕ∞) := by
    simpa [ENat.coe_toNat hlen_R_ne_top] using htot
  have hnat : b * (Module.length R R).toNat ≤ (a + c) * (Module.length R R).toNat := by
    exact_mod_cast hlift
  have hpos_nat : 0 < (Module.length R R).toNat := by
    by_contra h0
    have h0' : (Module.length R R).toNat = 0 := by omega
    have : Module.length R R = 0 := by
      rw [← ENat.coe_toNat hlen_R_ne_top, h0']; rfl
    exact hlen_R_pos.ne' this
  exact Nat.le_of_mul_le_mul_right hnat hpos_nat
