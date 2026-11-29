import OMAStatements.S_mo_417741

open Polynomial

private def glFinOneEquivUnits (K : Type*) [CommRing K] : GL (Fin 1) K ≃* Kˣ where
  toFun g :=
    { val := g.1 0 0
      inv := g.2 0 0
      val_inv := by
        have h := congr_fun (congr_fun g.3 0) 0
        simpa [Matrix.mul_apply] using h
      inv_val := by
        have h := congr_fun (congr_fun g.4 0) 0
        simpa [Matrix.mul_apply] using h }
  invFun u :=
    { val := Matrix.of fun _ _ => u.val
      inv := Matrix.of fun _ _ => u.inv
      val_inv := by
        ext i j
        fin_cases i; fin_cases j
        simp [Matrix.mul_apply]
      inv_val := by
        ext i j
        fin_cases i; fin_cases j
        simp [Matrix.mul_apply] }
  left_inv g := by
    ext i j
    fin_cases i; fin_cases j
    rfl
  right_inv u := by
    ext
    rfl
  map_mul' g₁ g₂ := by
    ext
    simp [Matrix.mul_apply]

private lemma card_hom_galoisField_two :
    Nat.card (Multiplicative (ZMod 2) →* GL (Fin 1) (GaloisField 2 1)) = 1 := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : Fintype (GaloisField 2 1) := Fintype.ofFinite (GaloisField 2 1)
  have hcard : Fintype.card (GaloisField 2 1) = 2 := by
    simpa using GaloisField.card 2 1 (by norm_num)
  have hsub_units : Subsingleton (GaloisField 2 1)ˣ := by
    refine ⟨fun u v => ?_⟩
    have hcard_u : Fintype.card (GaloisField 2 1)ˣ = 1 := by
      have := Fintype.card_units (GaloisField 2 1)
      omega
    exact Fintype.card_le_one_iff.mp hcard_u.le u v
  have hsub_gl : Subsingleton (GL (Fin 1) (GaloisField 2 1)) :=
    ⟨fun a b => (glFinOneEquivUnits (GaloisField 2 1)).injective (hsub_units.elim _ _)⟩
  have : Subsingleton (Multiplicative (ZMod 2) →* GL (Fin 1) (GaloisField 2 1)) :=
    ⟨fun f g => MonoidHom.ext fun x => hsub_gl.elim _ _⟩
  exact Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, ⟨1⟩⟩

private lemma mult_zmod2_cases (x : Multiplicative (ZMod 2)) :
    x = 1 ∨ x = Multiplicative.ofAdd (1 : ZMod 2) := by
  have h : Multiplicative.toAdd x = 0 ∨ Multiplicative.toAdd x = 1 := by
    generalize Multiplicative.toAdd x = a
    fin_cases a
    · left; rfl
    · right; rfl
  rcases h with h0 | h1
  · left
    exact Multiplicative.toAdd.injective (by simpa using h0)
  · right
    exact Multiplicative.toAdd.injective (by simpa using h1)

private lemma card_hom_galoisField_three (k : ℕ) :
    Nat.card (Multiplicative (ZMod 2) →* GL (Fin 1) (GaloisField 3 k)) = 2 := by
  classical
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let K := GaloisField 3 k
  have hchar : CharP K 3 := inferInstance
  have hne : (1 : Kˣ) ≠ (-1 : Kˣ) := by
    intro h
    have h1 : (1 : K) = -1 := congr_arg Units.val h
    have h2 : (2 : K) = 0 := by
      calc (2 : K) = 1 + 1 := by norm_num
      _ = 1 + (-1) := by nth_rw 2 [h1]
      _ = 0 := add_neg_cancel 1
    have h3 : (3 : ℕ) ∣ 2 := (CharP.cast_eq_zero_iff K 3 2).mp (by simpa using h2)
    omega
  let e1 : (Multiplicative (ZMod 2) →* GL (Fin 1) K) ≃ (Multiplicative (ZMod 2) →* Kˣ) :=
    { toFun := fun f => (glFinOneEquivUnits K).toMonoidHom.comp f
      invFun := fun f => (glFinOneEquivUnits K).symm.toMonoidHom.comp f
      left_inv := fun f => by ext x; simp
      right_inv := fun f => by ext x; simp }
  let fpos : Multiplicative (ZMod 2) →* Kˣ := 1
  let fneg : Multiplicative (ZMod 2) →* Kˣ :=
    { toFun := fun x => if Multiplicative.toAdd x = 0 then 1 else -1
      map_one' := by simp
      map_mul' := fun x y => by
        rcases mult_zmod2_cases x with rfl | rfl <;> rcases mult_zmod2_cases y with rfl | rfl
        · simp
        · simp
        · simp
        · have h11 : Multiplicative.toAdd
              (Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd (1 : ZMod 2)) = 0 := by
            decide
          simp [h11] }
  let e2 : (Multiplicative (ZMod 2) →* Kˣ) ≃ Bool :=
    { toFun := fun f => decide (f (Multiplicative.ofAdd (1 : ZMod 2)) = 1)
      invFun := fun b => if b then fpos else fneg
      left_inv := fun f => by
        have hsq : (f (Multiplicative.ofAdd (1 : ZMod 2)) : K) ^ 2 = 1 := by
          have h2 : (Multiplicative.ofAdd (1 : ZMod 2)) ^ 2 = 1 := by
            change Multiplicative.ofAdd ((1 : ZMod 2) + 1) = Multiplicative.ofAdd 0
            decide
          have := congr_arg (fun z => (f z : K)) h2
          simpa [map_pow, Units.val_pow_eq_pow_val] using this
        have hcases : (f (Multiplicative.ofAdd (1 : ZMod 2)) : K) = 1 ∨
            (f (Multiplicative.ofAdd (1 : ZMod 2)) : K) = -1 := sq_eq_one_iff.mp hsq
        rcases hcases with h1 | h1
        · have hf1 : f (Multiplicative.ofAdd (1 : ZMod 2)) = 1 := Units.ext h1
          have hdec : decide (f (Multiplicative.ofAdd (1 : ZMod 2)) = 1) = true := by
            simp [hf1]
          dsimp only
          rw [hdec, if_pos rfl]
          apply MonoidHom.ext
          intro x
          rcases mult_zmod2_cases x with rfl | rfl
          · simp [fpos]
          · simp [fpos, hf1]
        · have hf1 : f (Multiplicative.ofAdd (1 : ZMod 2)) = -1 := Units.ext h1
          have hne' : f (Multiplicative.ofAdd (1 : ZMod 2)) ≠ 1 := by
            rw [hf1]; exact hne.symm
          have hdec : decide (f (Multiplicative.ofAdd (1 : ZMod 2)) = 1) = false := by
            simp [hne']
          dsimp only
          rw [hdec]
          change fneg = f
          apply MonoidHom.ext
          intro x
          rcases mult_zmod2_cases x with rfl | rfl
          · simp [fneg]
          · simp [fneg, hf1]
      right_inv := fun b => by
        cases b
        · simp [fneg, hne.symm]
        · simp [fpos] }
  rw [Nat.card_congr (e1.trans e2)]
  simp

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_417741.main) := by
  intro hmain
  obtain ⟨P, hP⟩ := hmain (Multiplicative (ZMod 2)) 1 (by norm_num)
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h2 : P.eval ((2 : ℚ) ^ 1) = 1 := by
    have := (hP 2 1 (by norm_num)).symm
    rw [card_hom_galoisField_two] at this
    simpa using this
  have h3 : ∀ k : ℕ, 0 < k → P.eval ((3 : ℚ) ^ k) = 2 := by
    intro k hk
    have := (hP 3 k hk).symm
    rw [card_hom_galoisField_three k] at this
    simpa using this
  let Q : Polynomial ℚ := P - Polynomial.C 2
  have hQ0 : Q = 0 := by
    by_contra hne
    let S : Finset ℚ := (Finset.range (Q.natDegree + 1)).image (fun k : ℕ => (3 : ℚ) ^ (k + 1))
    have hinj : Function.Injective (fun k : ℕ => (3 : ℚ) ^ (k + 1)) := by
      intro a b hab
      have hlt : StrictMono (fun n : ℕ => (3 : ℚ) ^ n) :=
        pow_right_strictMono₀ (by norm_num : (1 : ℚ) < 3)
      have := hlt.injective hab
      omega
    have hScard : S.card = Q.natDegree + 1 := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
    have hSsub : S ⊆ Q.roots.toFinset := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def]
      simp [Q, h3 (k + 1) (Nat.succ_pos k)]
    have hle : S.card ≤ Q.natDegree :=
      (Finset.card_le_card hSsub).trans
        ((Multiset.toFinset_card_le Q.roots).trans (Polynomial.card_roots' Q))
    omega
  have hP2 : P = Polynomial.C 2 := sub_eq_zero.mp hQ0
  rw [hP2] at h2
  norm_num at h2
