import OMAStatements.S_mo_417176
import Mathlib

/-!
(1) Direct matrix identities; the maximality of the diagonal part uses the commutator with
diag(i at i, -i at j). (2) In coordinates A = (a₁, a₂, a₃) the commutator is twice the cross
product c, so |c|² = c · (r a + s b) = 0; hence a × b = 0 and (a·b) A - |a|² B = 0, which with
independence forces a = 0 and then A = 0. (3) Kronecker product identities, entrywise.
-/

open OMA.S_mo_417176 in
theorem OMA.solution : type_of% @OMA.S_mo_417176.main := by
  have hSu : ∀ (ι : Type) [Fintype ι], IsRealLieSubalgebraSu (IsSu (ι := ι)) := by
    intro ι _
    refine ⟨fun _ h => h, ⟨by simp, by simp⟩, ?_, ?_, ?_⟩
    · rintro A B ⟨h1, h2⟩ ⟨h3, h4⟩
      exact ⟨by rw [Matrix.conjTranspose_add, h1, h3, neg_add],
        by rw [Matrix.trace_add, h2, h4, add_zero]⟩
    · rintro r A ⟨h1, h2⟩
      refine ⟨?_, by rw [Matrix.trace_smul, h2, smul_zero]⟩
      rw [Matrix.conjTranspose_smul, h1, Complex.star_def, Complex.conj_ofReal, smul_neg]
    · rintro A B ⟨h1, h2⟩ ⟨h3, h4⟩
      refine ⟨?_, ?_⟩
      · rw [matComm, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
          h1, h3, neg_mul_neg, neg_mul_neg, neg_sub]
      · rw [matComm, Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]
  refine ⟨fun ι _ _ => ?_, ?_, fun ι κ _ _ _ _ _ _ => ?_⟩
  · have hdiag : ∀ (A : Matrix ι ι ℂ), (∀ i j, i ≠ j → A i j = 0) →
        A = Matrix.diagonal (fun i => A i i) := by
      intro A hA
      ext i j
      by_cases h : i = j
      · subst h
        rw [Matrix.diagonal_apply_eq]
      · rw [Matrix.diagonal_apply_ne _ h, hA i j h]
    have hcommC : ∀ A B : Matrix ι ι ℂ, IsCartanSu A → IsCartanSu B → matComm A B = 0 := by
      intro A B hA hB
      rw [matComm, hdiag A hA.2, hdiag B hB.2, Matrix.diagonal_mul_diagonal,
        Matrix.diagonal_mul_diagonal, sub_eq_zero]
      congr 1
      funext i
      exact mul_comm _ _
    have hcd : ∀ f : ι → ℝ, ∑ k, f k = 0 →
        IsCartanSu (Matrix.diagonal (fun k => (f k : ℂ) * Complex.I)) := by
      intro f hf
      refine ⟨⟨?_, ?_⟩, fun a b hab => Matrix.diagonal_apply_ne _ hab⟩
      · ext a b
        rw [Matrix.conjTranspose_apply, Matrix.neg_apply]
        by_cases hab : a = b
        · subst hab
          simp
        · rw [Matrix.diagonal_apply_ne _ (Ne.symm hab), Matrix.diagonal_apply_ne _ hab, star_zero,
            neg_zero]
      · rw [Matrix.trace_diagonal, ← Finset.sum_mul, ← Complex.ofReal_sum, hf, Complex.ofReal_zero,
          zero_mul]
    have hso_su : ∀ A : Matrix ι ι ℂ, IsSo A → IsSu A := by
      rintro A ⟨h1, h2⟩
      refine ⟨?_, ?_⟩
      · ext a b
        rw [Matrix.conjTranspose_apply, Matrix.neg_apply, Complex.star_def,
          Complex.conj_eq_iff_im.2 (h2 b a)]
        exact congrFun (congrFun h1 a) b
      · rw [Matrix.trace]
        refine Finset.sum_eq_zero fun a _ => ?_
        have h : A a a = -A a a := congrFun (congrFun h1 a) a
        show A a a = 0
        linear_combination h / 2
    have hC := hSu ι
    refine ⟨hSu ι, ⟨fun _ h => h.1, ⟨hC.2.1, fun _ _ _ => rfl⟩, ?_, ?_, ?_⟩, hcommC, ?_, ?_⟩
    · rintro A B ⟨hA, hA'⟩ ⟨hB, hB'⟩
      exact ⟨hC.2.2.1 A B hA hB, fun i j hij => by rw [Matrix.add_apply, hA' i j hij, hB' i j hij,
        add_zero]⟩
    · rintro r A ⟨hA, hA'⟩
      exact ⟨hC.2.2.2.1 r A hA, fun i j hij => by rw [Matrix.smul_apply, hA' i j hij, smul_zero]⟩
    · intro A B hA hB
      rw [hcommC A B hA hB]
      exact ⟨hC.2.1, fun _ _ _ => rfl⟩
    · intro B hB hcom
      refine ⟨hB, fun i j hij => ?_⟩
      have hCd := hcd (fun k => (if k = i then 1 else 0) - (if k = j then 1 else 0))
        (by simp [Finset.sum_sub_distrib])
      have h := congrFun (congrFun (hcom _ hCd) i) j
      rw [matComm, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
        Matrix.zero_apply] at h
      rw [if_pos (rfl : i = i), if_neg hij, if_neg (Ne.symm hij), if_pos (rfl : j = j)] at h
      push_cast at h
      have h2 : (2 * Complex.I) * B i j = 0 := by linear_combination h
      exact (mul_eq_zero.1 h2).resolve_left (mul_ne_zero two_ne_zero Complex.I_ne_zero)
    · refine ⟨hso_su, ⟨by simp, fun _ _ => by simp⟩, ?_, ?_, ?_⟩
      · rintro A B ⟨h1, h2⟩ ⟨h3, h4⟩
        exact ⟨by rw [Matrix.transpose_add, h1, h3, neg_add],
          fun a b => by rw [Matrix.add_apply, Complex.add_im, h2, h4, add_zero]⟩
      · rintro r A ⟨h1, h2⟩
        exact ⟨by rw [Matrix.transpose_smul, h1, smul_neg], fun a b => by
          rw [Matrix.smul_apply, smul_eq_mul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            h2, mul_zero, zero_mul, add_zero]⟩
      · rintro A B ⟨h1, h2⟩ ⟨h3, h4⟩
        refine ⟨?_, fun a b => ?_⟩
        · rw [matComm, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, h1, h3,
            neg_mul_neg, neg_mul_neg, neg_sub]
        · simp [matComm, Matrix.mul_apply, Complex.mul_im, Complex.im_sum, h2, h4]
  · have hrep : ∀ A : Matrix (Fin 2) (Fin 2) ℂ, IsSu A →
        A = !![(⟨0, (A 0 0).im⟩ : ℂ), ⟨(A 0 1).re, (A 0 1).im⟩;
          ⟨-(A 0 1).re, (A 0 1).im⟩, ⟨0, -(A 0 0).im⟩] := by
      rintro A ⟨h1, h2⟩
      have e00 := congrFun (congrFun h1 0) 0
      have e11 := congrFun (congrFun h1 1) 1
      have e10 := congrFun (congrFun h1 1) 0
      rw [Matrix.trace_fin_two] at h2
      have r00 := congrArg Complex.re e00
      have r11 := congrArg Complex.re e11
      have r10 := congrArg Complex.re e10
      have i10 := congrArg Complex.im e10
      have i2 := congrArg Complex.im h2
      simp at r00 r11 r10 i10 i2
      ext i j
      fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp <;> linarith
    intro A B hA hB hind r s heq
    rw [hrep A hA, hrep B hB] at heq hind
    generalize (A 0 0).im = a1 at heq hind
    generalize (A 0 1).re = a2 at heq hind
    generalize (A 0 1).im = a3 at heq hind
    generalize (B 0 0).im = b1 at heq hind
    generalize (B 0 1).re = b2 at heq hind
    generalize (B 0 1).im = b3 at heq hind
    have E1 : 2 * (a2 * b3 - a3 * b2) = r * a1 + s * b1 := by
      have h := congrArg Complex.im (congrFun (congrFun heq 0) 0)
      simp [matComm] at h
      linarith
    have E2 : 2 * (a3 * b1 - a1 * b3) = r * a2 + s * b2 := by
      have h := congrArg Complex.re (congrFun (congrFun heq 0) 1)
      simp [matComm] at h
      linarith
    have E3 : 2 * (a1 * b2 - a2 * b1) = r * a3 + s * b3 := by
      have h := congrArg Complex.im (congrFun (congrFun heq 0) 1)
      simp [matComm] at h
      linarith
    have hx : (a2 * b3 - a3 * b2) ^ 2 + (a3 * b1 - a1 * b3) ^ 2 + (a1 * b2 - a2 * b1) ^ 2 = 0 := by
      linear_combination ((a2 * b3 - a3 * b2) / 2) * E1 + ((a3 * b1 - a1 * b3) / 2) * E2 +
        ((a1 * b2 - a2 * b1) / 2) * E3
    have x1 : a2 * b3 - a3 * b2 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by
      linarith [sq_nonneg (a2 * b3 - a3 * b2), sq_nonneg (a3 * b1 - a1 * b3),
        sq_nonneg (a1 * b2 - a2 * b1)])
    have x2 : a3 * b1 - a1 * b3 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by
      linarith [sq_nonneg (a2 * b3 - a3 * b2), sq_nonneg (a3 * b1 - a1 * b3),
        sq_nonneg (a1 * b2 - a2 * b1)])
    have x3 : a1 * b2 - a2 * b1 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by
      linarith [sq_nonneg (a2 * b3 - a3 * b2), sq_nonneg (a3 * b1 - a1 * b3),
        sq_nonneg (a1 * b2 - a2 * b1)])
    have p11 := mul_eq_zero_of_right a1 x1
    have p12 := mul_eq_zero_of_right a1 x2
    have p13 := mul_eq_zero_of_right a1 x3
    have p21 := mul_eq_zero_of_right a2 x1
    have p22 := mul_eq_zero_of_right a2 x2
    have p23 := mul_eq_zero_of_right a2 x3
    have p31 := mul_eq_zero_of_right a3 x1
    have p32 := mul_eq_zero_of_right a3 x2
    have p33 := mul_eq_zero_of_right a3 x3
    have hz := hind (a1 * b1 + a2 * b2 + a3 * b3) (-(a1 * a1 + a2 * a2 + a3 * a3)) (by
      ext i j
      fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp <;> linarith)
    have hN : a1 * a1 + a2 * a2 + a3 * a3 = 0 := by linarith [hz.2]
    have ha1 : a1 = 0 := mul_self_eq_zero.1 (by
      linarith [mul_self_nonneg a1, mul_self_nonneg a2, mul_self_nonneg a3])
    have ha2 : a2 = 0 := mul_self_eq_zero.1 (by
      linarith [mul_self_nonneg a1, mul_self_nonneg a2, mul_self_nonneg a3])
    have ha3 : a3 = 0 := mul_self_eq_zero.1 (by
      linarith [mul_self_nonneg a1, mul_self_nonneg a2, mul_self_nonneg a3])
    subst ha1 ha2 ha3
    have h10 := hind 1 0 (by
      ext i j
      fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp)
    exact one_ne_zero h10.1
  · obtain ⟨i0⟩ := ‹Nonempty ι›
    obtain ⟨k0⟩ := ‹Nonempty κ›
    have hsuL : ∀ A : Matrix ι ι ℂ, IsSu A → IsSu (kronLeft (κ := κ) A) := by
      rintro A ⟨h1, h2⟩
      refine ⟨?_, ?_⟩
      · rw [kronLeft, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, h1]
        ext p q
        simp only [Matrix.kroneckerMap_apply, Matrix.neg_apply, neg_mul]
      · rw [kronLeft, Matrix.trace_kronecker, h2, zero_mul]
    have hsuR : ∀ B : Matrix κ κ ℂ, IsSu B → IsSu (kronRight (ι := ι) B) := by
      rintro B ⟨h1, h2⟩
      refine ⟨?_, ?_⟩
      · rw [kronRight, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, h1]
        ext p q
        simp only [Matrix.kroneckerMap_apply, Matrix.neg_apply, mul_neg]
      · rw [kronRight, Matrix.trace_kronecker, h2, mul_zero]
    have hLsub : ∀ X Y : Matrix ι ι ℂ,
        kronLeft (κ := κ) (X - Y) = kronLeft X - kronLeft Y := by
      intro X Y
      ext p q
      simp only [kronLeft, Matrix.kroneckerMap_apply, Matrix.sub_apply, sub_mul]
    have hRsub : ∀ X Y : Matrix κ κ ℂ,
        kronRight (ι := ι) (X - Y) = kronRight X - kronRight Y := by
      intro X Y
      ext p q
      simp only [kronRight, Matrix.kroneckerMap_apply, Matrix.sub_apply, mul_sub]
    have hLmul : ∀ X Y : Matrix ι ι ℂ, kronLeft (κ := κ) (X * Y) = kronLeft X * kronLeft Y := by
      intro X Y
      have h := Matrix.mul_kronecker_mul X Y (1 : Matrix κ κ ℂ) (1 : Matrix κ κ ℂ)
      rw [mul_one] at h
      exact h
    have hRmul : ∀ X Y : Matrix κ κ ℂ, kronRight (ι := ι) (X * Y) = kronRight X * kronRight Y := by
      intro X Y
      have h := Matrix.mul_kronecker_mul (1 : Matrix ι ι ℂ) (1 : Matrix ι ι ℂ) X Y
      rw [mul_one] at h
      exact h
    have hLc : ∀ A₁ A₂ : Matrix ι ι ℂ,
        kronLeft (κ := κ) (matComm A₁ A₂) = matComm (kronLeft A₁) (kronLeft A₂) := by
      intro A₁ A₂
      rw [matComm, matComm, hLsub, hLmul, hLmul]
    have hRc : ∀ B₁ B₂ : Matrix κ κ ℂ,
        kronRight (ι := ι) (matComm B₁ B₂) = matComm (kronRight B₁) (kronRight B₂) := by
      intro B₁ B₂
      rw [matComm, matComm, hRsub, hRmul, hRmul]
    have hLR : ∀ (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ),
        matComm (kronLeft A) (kronRight B) = 0 := by
      intro A B
      rw [matComm, kronLeft, kronRight, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
      simp only [mul_one, one_mul, sub_self]
    refine ⟨hsuL, hsuR, hLc, hRc, ?_, ?_, hLR, ?_, ?_⟩
    · intro X Y h
      ext i j
      simpa only [kronLeft, Matrix.kroneckerMap_apply, Matrix.one_apply_eq, mul_one] using
        congrFun (congrFun h (i, k0)) (j, k0)
    · intro X Y h
      ext k l
      simpa only [kronRight, Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul] using
        congrFun (congrFun h (i0, k)) (i0, l)
    · intro A B hA _ h
      have he : ∀ i j k l, A i j * (1 : Matrix κ κ ℂ) k l = (1 : Matrix ι ι ℂ) i j * B k l :=
        fun i j k l => congrFun (congrFun h (i, k)) (j, l)
      have hc : ∀ i, A i i = B k0 k0 := fun i => by simpa using he i i k0 k0
      have hB' : ∀ k, B k k = A i0 i0 := fun k => by simpa using (he i0 i0 k k).symm
      have htr : (Fintype.card ι : ℂ) * B k0 k0 = 0 := by
        rw [← hA.2]
        simp [Matrix.trace, hc]
      have hc0 : B k0 k0 = 0 :=
        (mul_eq_zero.1 htr).resolve_left (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
      refine ⟨?_, ?_⟩
      · ext i j
        by_cases hij : i = j
        · subst hij
          rw [Matrix.zero_apply, hc, hc0]
        · simpa [hij] using he i j k0 k0
      · ext k l
        by_cases hkl : k = l
        · subst hkl
          rw [Matrix.zero_apply, hB', hc, hc0]
        · simpa [hkl] using (he i0 i0 k l).symm
    · have hL0 : kronLeft (κ := κ) (0 : Matrix ι ι ℂ) = 0 := Matrix.zero_kronecker _
      have hR0 : kronRight (ι := ι) (0 : Matrix κ κ ℂ) = 0 := Matrix.kronecker_zero _
      have hLadd : ∀ X Y : Matrix ι ι ℂ, kronLeft (κ := κ) (X + Y) = kronLeft X + kronLeft Y :=
        fun X Y => Matrix.add_kronecker X Y _
      have hRadd : ∀ X Y : Matrix κ κ ℂ, kronRight (ι := ι) (X + Y) = kronRight X + kronRight Y :=
        fun X Y => Matrix.kronecker_add _ X Y
      have hLs : ∀ (c : ℂ) (X : Matrix ι ι ℂ), kronLeft (κ := κ) (c • X) = c • kronLeft X :=
        fun c X => Matrix.smul_kronecker c X _
      have hRs : ∀ (c : ℂ) (X : Matrix κ κ ℂ), kronRight (ι := ι) (c • X) = c • kronRight X :=
        fun c X => Matrix.kronecker_smul c _ X
      have hS := hSu (ι × κ)
      have hSι := hSu ι
      have hSκ := hSu κ
      refine ⟨?_, ⟨0, 0, hSι.2.1, hSκ.2.1, by rw [hL0, hR0, add_zero]⟩, ?_, ?_, ?_⟩
      · rintro M ⟨A, B, hA, hB, rfl⟩
        exact hS.2.2.1 _ _ (hsuL A hA) (hsuR B hB)
      · rintro M M' ⟨A, B, hA, hB, rfl⟩ ⟨A', B', hA', hB', rfl⟩
        refine ⟨A + A', B + B', hSι.2.2.1 _ _ hA hA', hSκ.2.2.1 _ _ hB hB', ?_⟩
        rw [hLadd, hRadd]
        abel
      · rintro r M ⟨A, B, hA, hB, rfl⟩
        refine ⟨(r : ℂ) • A, (r : ℂ) • B, hSι.2.2.2.1 _ _ hA, hSκ.2.2.2.1 _ _ hB, ?_⟩
        rw [hLs, hRs, smul_add]
      · rintro M M' ⟨A, B, hA, hB, rfl⟩ ⟨A', B', hA', hB', rfl⟩
        refine ⟨matComm A A', matComm B B', hSι.2.2.2.2 _ _ hA hA',
          hSκ.2.2.2.2 _ _ hB hB', ?_⟩
        have c1 : kronLeft A * kronRight B' = kronRight B' * kronLeft A :=
          sub_eq_zero.1 (hLR A B')
        have c2 : kronRight B * kronLeft A' = kronLeft A' * kronRight B :=
          (sub_eq_zero.1 (hLR A' B)).symm
        rw [hLc, hRc]
        simp only [matComm, add_mul, mul_add]
        rw [c1, c2]
        abel
