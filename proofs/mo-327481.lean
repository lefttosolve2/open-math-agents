import OMAStatements.S_mo_327481

open OMA.S_mo_327481
open scoped NumberField

private theorem cartan_lt_of_split (R : Type*) [CommRing R] [IsDomain R] [CharZero R]
    (e : Residue R 2 ≃+* ZMod 2 × ZMod 2) (d : ℕ) (hd : d ≠ 0) :
    cartan R (d * 2) < Subgroup.centralizer (cartan R (d * 2) : Set _) := by
  let A := Residue R (d * 2)
  let B := Residue R 2
  let qa : R →+* A := Ideal.Quotient.mk _
  let qb : R →+* B := Ideal.Quotient.mk _
  have hqa : ∀ x : R, qa x = 0 ↔ (d : R) * 2 ∣ x := by
    intro x
    rw [show qa = Ideal.Quotient.mk (Ideal.span {((d * 2 : ℕ) : R)}) from rfl,
      Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, Nat.cast_mul, Nat.cast_ofNat]
  have hqb : ∀ x : R, qb x = 0 ↔ (2 : R) ∣ x := by
    intro x
    rw [show qb = Ideal.Quotient.mk (Ideal.span {((2 : ℕ) : R)}) from rfl,
      Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, Nat.cast_ofNat]
  let red : A →+* B := Ideal.Quotient.lift _ qb (by
    intro x hx
    exact (hqb x).2 (dvd_trans ⟨(d : R), mul_comm _ _⟩
      ((hqa x).1 (Ideal.Quotient.eq_zero_iff_mem.2 hx))))
  have hred (x : R) : red (qa x) = qb x := rfl
  let f := LinearMap.toSpanSingleton R A (qa (d : R))
  have hf (x : R) : f x = qa ((d : R) * x) := by
    change x • qa (d : R) = _
    rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq]
    change qa x * qa (d : R) = _
    rw [← map_mul]
    exact congrArg qa (mul_comm _ _)
  have hf2 : f 2 = 0 := by rw [hf]; exact (hqa _).2 dvd_rfl
  let inj : B →+ A := (Submodule.liftQSpanSingleton (2 : R) f hf2).toAddMonoidHom
  have hinj (x : R) : inj (qb x) = qa ((d : R) * x) := by
    change f x = _
    exact hf x
  have hinj₀ (z : B) (hz : inj z = 0) : z = 0 := by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [hinj, hqa] at hz
    obtain ⟨c, hc⟩ := hz
    apply (hqb x).2
    refine ⟨c, mul_left_cancel₀ (Nat.cast_ne_zero.mpr hd) ?_⟩
    simpa only [mul_assoc] using hc
  have red_inj (z : B) : red (inj z) = d • z := by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [hinj, hred, map_mul, map_natCast, nsmul_eq_mul]
  have mul_inj (a : A) (z : B) : a * inj z = inj (red a * z) := by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [hinj, hred, ← qb.map_mul, hinj, ← qa.map_mul]
    exact congrArg qa (by ring)
  let δ₀ : ZMod 2 × ZMod 2 →+ ZMod 2 × ZMod 2 :=
    { toFun := fun p => (p.1 + p.2, p.1 + p.2)
      map_zero' := by simp
      map_add' := fun x y => by
        simp only [Prod.fst_add, Prod.snd_add]
        have h : (x.1 + y.1) + (x.2 + y.2) = (x.1 + x.2) + (y.1 + y.2) := by ac_rfl
        exact Prod.ext h h }
  let δ : B →+ B := e.symm.toAddMonoidHom.comp (δ₀.comp e.toAddMonoidHom)
  have δ_sq (z : B) : δ (δ z) = 0 := by
    apply e.injective
    change e (e.symm (δ₀ (e (e.symm (δ₀ (e z)))))) = e 0
    simp only [RingEquiv.apply_symm_apply, map_zero]
    have h₂ : ∀ a : ZMod 2, a + a = 0 := by decide
    exact Prod.ext (h₂ _) (h₂ _)
  have δ_one : δ 1 = 0 := by
    apply e.injective
    change e (e.symm (δ₀ (e 1))) = e 0
    rw [RingEquiv.apply_symm_apply, map_one, map_zero]
    decide
  have δ_witness : δ (e.symm (1, 0)) = 1 := by
    apply e.injective
    change e (e.symm (δ₀ (e (e.symm (1, 0))))) = e 1
    rw [RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply, map_one]
    decide
  have red_unit (u : Aˣ) : red (u : A) = 1 := by
    apply e.injective
    have hu : IsUnit (e (red (u : A))) := (Units.isUnit u).map (e.toRingHom.comp red)
    rw [map_one]
    have hfst : IsUnit (e (red (u : A))).1 :=
      hu.map (RingHom.fst (ZMod 2) (ZMod 2))
    have hsnd : IsUnit (e (red (u : A))).2 :=
      hu.map (RingHom.snd (ZMod 2) (ZMod 2))
    have h : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
    exact Prod.ext (h _ hfst.ne_zero) (h _ hsnd.ne_zero)
  let N : A →+ A := inj.comp (δ.comp red.toAddMonoidHom)
  have N_apply (x : A) : N x = inj (δ (red x)) := rfl
  have N_sq (x : A) : N (N x) = 0 := by
    rw [N_apply, N_apply, red_inj, map_nsmul, δ_sq, nsmul_zero, map_zero]
  have N_one : N 1 = 0 := by rw [N_apply, map_one, δ_one, map_zero]
  have N_comm (u : Aˣ) (x : A) : N ((u : A) * x) = (u : A) * N x := by
    rw [N_apply, N_apply, mul_inj, map_mul, red_unit, one_mul, one_mul]
  let L := N.toZModLinearMap (d * 2)
  let p := LinearMap.id + L
  let q := LinearMap.id - L
  let T : A ≃ₗ[ZMod (d * 2)] A :=
    { p with
      invFun := q
      left_inv := fun x => show x + N x - N (x + N x) = x by
        rw [map_add, N_sq, add_zero, add_sub_cancel_right]
      right_inv := fun x => show x - N x + N (x - N x) = x by
        rw [map_sub, N_sq, sub_zero, sub_add_cancel] }
  apply lt_of_le_of_ne
  · intro g hg
    obtain ⟨u, rfl⟩ := hg
    apply Subgroup.mem_centralizer_iff.mpr
    rintro _ ⟨v, rfl⟩
    rw [← map_mul, ← map_mul, mul_comm u v]
  · intro heq
    have hT : T ∈ Subgroup.centralizer (cartan R (d * 2) : Set _) := by
      apply Subgroup.mem_centralizer_iff.mpr
      rintro _ ⟨u, rfl⟩
      apply LinearEquiv.ext
      intro x
      change (u : A) * (x + N x) = (u : A) * x + N ((u : A) * x)
      rw [mul_add, N_comm]
    rw [← heq] at hT
    obtain ⟨u, hu⟩ := hT
    have hu₁ := LinearEquiv.congr_fun hu (1 : A)
    change (u : A) * 1 = 1 + N 1 at hu₁
    rw [N_one, mul_one, add_zero] at hu₁
    have hB : (1 : B) ≠ 0 := by
      intro h
      have h' := congrArg e h
      rw [map_one, map_zero] at h'
      exact one_ne_zero h'
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (I := Ideal.span {(2 : R)}) (e.symm (1, 0))
    change qb r = e.symm (1, 0) at hr
    have hux := LinearEquiv.congr_fun hu (qa r)
    change (u : A) * qa r = qa r + N (qa r) at hux
    rw [hu₁, one_mul, N_apply, hred, hr, δ_witness] at hux
    apply hB (hinj₀ 1 _)
    exact add_left_cancel (by simpa only [add_zero] using hux.symm :
      qa r + inj 1 = qa r + 0)

theorem OMA.solution : type_of% @OMA.S_mo_327481.main := by
  intro K _ _ _ _ ⟨e⟩ k hk
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = j + 1 := ⟨k - 1, by omega⟩
  rw [pow_succ]
  exact cartan_lt_of_split (𝓞 K) e (2 ^ j) (pow_ne_zero _ (by decide))
