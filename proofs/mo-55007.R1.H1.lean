import OMAReductions.R_mo_55007_R1

open OMA.S_mo_55007 Finset
open scoped BigOperators

private noncomputable def zmodChar (M : ℕ) (z : ZMod M) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (M : ℂ)) ^ z.val

private lemma zmodChar_pow_M {M : ℕ} (hM : 0 < M) :
    Complex.exp (2 * Real.pi * Complex.I / (M : ℂ)) ^ M = 1 := by
  have hM0 : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  rw [← Complex.exp_nat_mul]
  have h : (M : ℂ) * (2 * Real.pi * Complex.I / (M : ℂ)) = 2 * Real.pi * Complex.I := by
    field_simp [hM0]
  rw [h]
  exact Complex.exp_two_pi_mul_I

private lemma zmodChar_zero (M : ℕ) : zmodChar M 0 = 1 := by
  simp [zmodChar]

private lemma zmodChar_add {M : ℕ} (hM : 0 < M) (x y : ZMod M) :
    zmodChar M (x + y) = zmodChar M x * zmodChar M y := by
  have : NeZero M := ⟨hM.ne'⟩
  dsimp only [zmodChar]
  rw [ZMod.val_add, ← pow_add]
  set ω := Complex.exp (2 * Real.pi * Complex.I / (M : ℂ))
  have hω : ω ^ M = 1 := zmodChar_pow_M hM
  have hdiv := Nat.div_add_mod (x.val + y.val) M
  calc ω ^ ((x.val + y.val) % M)
      = (ω ^ M) ^ ((x.val + y.val) / M) * ω ^ ((x.val + y.val) % M) := by
          rw [hω, one_pow, one_mul]
    _ = ω ^ (M * ((x.val + y.val) / M) + (x.val + y.val) % M) := by
          rw [← pow_mul, ← pow_add]
    _ = ω ^ (x.val + y.val) := by rw [hdiv]

private lemma zmodChar_ne_one {M : ℕ} (hM : 0 < M) {x : ZMod M} (hx : x ≠ 0) :
    zmodChar M x ≠ 1 := by
  have : NeZero M := ⟨hM.ne'⟩
  dsimp only [zmodChar]
  rw [← Complex.exp_nat_mul]
  intro h1
  rw [Complex.exp_eq_one_iff] at h1
  obtain ⟨n, hn⟩ := h1
  have hM0 : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have hEqC : (x.val : ℂ) = (n : ℂ) * (M : ℂ) := by
    have h1 := congrArg (fun z : ℂ => z * (M : ℂ)) hn
    field_simp [hM0] at h1
    linear_combination h1
  have hEqR : (x.val : ℝ) = (n : ℝ) * (M : ℝ) := by exact_mod_cast hEqC
  have hxpos : 0 < x.val := Nat.pos_of_ne_zero (fun h => hx ((ZMod.val_eq_zero x).mp h))
  have hxlt : x.val < M := ZMod.val_lt x
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have hn_pos : (0 : ℝ) < n := by nlinarith [show (0 : ℝ) < x.val by exact_mod_cast hxpos]
  have hn_lt : (n : ℝ) < 1 := by nlinarith [show (x.val : ℝ) < M by exact_mod_cast hxlt]
  have hn1 : (1 : ℤ) ≤ n := by
    have : (0 : ℤ) < n := by exact_mod_cast hn_pos
    omega
  have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  linarith

private lemma sum_zmodChar {M : ℕ} [NeZero M] (hM : 0 < M) (d : ZMod M) :
    ∑ t : ZMod M, zmodChar M (d * t) = if d = 0 then (M : ℂ) else 0 := by
  by_cases hd : d = 0
  · subst hd
    simp [zmodChar_zero]
  · simp only [hd, ↓reduceIte]
    have hc : zmodChar M d ≠ 1 := zmodChar_ne_one hM hd
    have hshift : zmodChar M d * (∑ t : ZMod M, zmodChar M (d * t)) =
        ∑ t : ZMod M, zmodChar M (d * t) := by
      rw [Finset.mul_sum]
      have h1 : ∑ t : ZMod M, zmodChar M d * zmodChar M (d * t) =
          ∑ t : ZMod M, zmodChar M (d * (t + 1)) := by
        apply Finset.sum_congr rfl
        intro t _
        rw [mul_add, mul_one, zmodChar_add hM, mul_comm]
      rw [h1]
      exact Equiv.sum_comp (Equiv.addRight (1 : ZMod M)) (fun t => zmodChar M (d * t))
    have hsub : (zmodChar M d - 1) * (∑ t : ZMod M, zmodChar M (d * t)) = 0 := by
      linear_combination hshift
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hc)

private noncomputable def evalChar {M k : ℕ} (hM : 0 < M) (ζ : Fin k → ZMod M) :
    R M k →ₐ[ℂ] ℂ :=
  AddMonoidAlgebra.lift ℂ ℂ (Fin k → ZMod M)
    { toFun := fun a => ∏ i : Fin k, zmodChar M (Multiplicative.toAdd a i * ζ i)
      map_one' := by simp [zmodChar_zero]
      map_mul' := fun a b => by
        simp only [toAdd_mul, Pi.add_apply, add_mul, zmodChar_add hM, Finset.prod_mul_distrib] }

private lemma evalChar_apply {M k : ℕ} [NeZero M] (hM : 0 < M) (ζ : Fin k → ZMod M) (w : R M k) :
    evalChar hM ζ w =
      ∑ a : Fin k → ZMod M, w.coeff a * ∏ i : Fin k, zmodChar M (a i * ζ i) := by
  have hw : w = ∑ a : Fin k → ZMod M, w.coeff a • AddMonoidAlgebra.single a (1 : ℂ) := by
    apply AddMonoidAlgebra.ext
    ext b
    rw [AddMonoidAlgebra.coeff_sum]
    simp
  conv_lhs => rw [hw]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [map_smul, smul_eq_mul]
  congr 1
  simp [evalChar]

theorem OMA.solution : OMA.R_mo_55007_R1.H1 := by
  intro M k hM u v huv
  have : NeZero M := ⟨hM.ne'⟩
  set w : R M k := u - v
  have hw0 : ∀ ζ : Fin k → ZMod M, evalChar hM ζ w = 0 := by
    intro ζ
    simp [w, map_sub, huv (evalChar hM ζ)]
  suffices hzero : ∀ b : Fin k → ZMod M, w.coeff b = 0 by
    apply AddMonoidAlgebra.ext
    ext b
    have hsub := hzero b
    simp only [w, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply] at hsub
    exact sub_eq_zero.mp hsub
  intro b
  have hsum0 : ∑ ζ : Fin k → ZMod M,
      evalChar hM ζ w * (∏ i : Fin k, zmodChar M ((-b i) * ζ i)) = 0 := by
    simp [hw0]
  have hsum_eval : ∑ ζ : Fin k → ZMod M,
      evalChar hM ζ w * (∏ i : Fin k, zmodChar M ((-b i) * ζ i)) =
      w.coeff b * (M : ℂ) ^ k := by
    calc ∑ ζ : Fin k → ZMod M,
          evalChar hM ζ w * (∏ i : Fin k, zmodChar M ((-b i) * ζ i))
        = ∑ ζ : Fin k → ZMod M, ∑ a : Fin k → ZMod M,
            w.coeff a * ∏ i : Fin k, zmodChar M ((a i - b i) * ζ i) := by
          apply Finset.sum_congr rfl
          intro ζ _
          rw [evalChar_apply hM ζ w, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro a _
          rw [mul_assoc, ← Finset.prod_mul_distrib]
          congr 1
          apply Finset.prod_congr rfl
          intro i _
          rw [← zmodChar_add hM, ← add_mul, sub_eq_add_neg]
      _ = ∑ a : Fin k → ZMod M, w.coeff a *
            ∑ ζ : Fin k → ZMod M, ∏ i : Fin k, zmodChar M ((a i - b i) * ζ i) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro a _
          rw [← Finset.mul_sum]
      _ = ∑ a : Fin k → ZMod M, w.coeff a *
            ∏ i : Fin k, ∑ t : ZMod M, zmodChar M ((a i - b i) * t) := by
          apply Finset.sum_congr rfl
          intro a _
          congr 1
          exact (Fintype.prod_sum (fun (i : Fin k) (t : ZMod M) => zmodChar M ((a i - b i) * t))).symm
      _ = w.coeff b * (M : ℂ) ^ k := by
          rw [Finset.sum_eq_single b]
          · simp [zmodChar_zero]
          · intro a _ hab
            have hex : ∃ i : Fin k, a i - b i ≠ 0 := by
              by_contra h
              push Not at h
              apply hab
              funext i
              exact sub_eq_zero.mp (h i)
            obtain ⟨i, hi⟩ := hex
            have hprod0 : ∏ j : Fin k, ∑ t : ZMod M, zmodChar M ((a j - b j) * t) = 0 := by
              apply Finset.prod_eq_zero (Finset.mem_univ i)
              rw [sum_zmodChar hM]
              simp [hi]
            rw [hprod0, mul_zero]
          · intro hb; exact absurd (Finset.mem_univ b) hb
  rw [hsum_eval] at hsum0
  have hMk : (M : ℂ) ^ k ≠ 0 := pow_ne_zero k (by exact_mod_cast hM.ne')
  exact (mul_eq_zero.mp hsum0).resolve_right hMk
