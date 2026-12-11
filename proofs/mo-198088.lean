import OMAStatements.S_mo_198088

open OMA.S_mo_198088
open scoped BigOperators

lemma invert_aeval_aux (m : ℕ) (f : Poly m →ₐ[ℚ] Poly m)
    (g : ℕ → Poly m) (i : ℕ) :
    f (invert g i) = invert (fun n => f (g n)) i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    rw [invert, invert]
    simp only [map_mul, map_sub, map_sum, f.commutes]
    apply congrArg (fun z => algebraMap ℚ (Poly m) ((↑(i + 1) : ℚ)⁻¹) * z)
    apply congrArg (fun z => f (g i) - z)
    apply Finset.sum_congr rfl
    intro j _
    by_cases hdiv : (j.val + 1) ∣ (i + 1)
    · simp [hdiv, ih j.val (Finset.mem_range.mp j.property)]
    · simp [hdiv]

theorem OMA.solution : type_of% @OMA.S_mo_198088.main := by
  constructor
  · intro m i
    let S : Poly m := ∑ j ∈ Finset.range i,
      if (j + 1) ∣ (i + 1) then
        (↑(j + 1) : Poly m) * w m j ^ ((i + 1) / (j + 1))
      else 0
    let G : Poly m := ∑ k : Fin m, MvPolynomial.X k ^ (i + 1)
    have hrec : w m i =
        algebraMap ℚ (Poly m) ((↑(i + 1) : ℚ)⁻¹) * (G - S) := by
      rw [w, invert]
      simp only [S, G, w]
      rw [Finset.sum_attach (s := Finset.range i)
        (f := fun j : ℕ =>
          if (j + 1) ∣ (i + 1) then
            (↑(j + 1) : Poly m) *
              invert (fun i => ∑ k : Fin m, MvPolynomial.X k ^ (i + 1)) j ^
                ((i + 1) / (j + 1))
          else 0)]
    rw [Finset.sum_filter, Finset.sum_range_succ]
    simp only [Nat.div_self (Nat.succ_pos i), pow_one, dvd_refl, if_true]
    change S + (↑(i + 1) : Poly m) * w m i = G
    have hn : (↑(i + 1) : ℚ) ≠ 0 := by
      exact_mod_cast Nat.succ_ne_zero i
    have hcoef :
        (↑(i + 1) : Poly m) *
          algebraMap ℚ (Poly m) ((↑(i + 1) : ℚ)⁻¹) = 1 := by
      calc
        _ = algebraMap ℚ (Poly m)
            ((↑(i + 1) : ℚ) * (↑(i + 1) : ℚ)⁻¹) := by
          rw [map_mul, map_natCast]
        _ = 1 := by rw [mul_inv_cancel₀ hn, map_one]
    have hw : (↑(i + 1) : Poly m) * w m i = G - S := by
      rw [hrec]
      calc
        _ = ((↑(i + 1) : Poly m) *
            algebraMap ℚ (Poly m) ((↑(i + 1) : ℚ)⁻¹)) * (G - S) := by
          ring
        _ = G - S := by rw [hcoef, one_mul]
    rw [hw]
    ring
  · intro m n r
    let S : Poly m →ₐ[ℚ] Poly m :=
      MvPolynomial.aeval (fun k : Fin m => w m k.val)
    let T : Poly m →ₐ[ℚ] Poly m :=
      MvPolynomial.aeval (fun k : Fin m => image m k.val)
    let U : Poly m →ₐ[ℚ] Poly m :=
      MvPolynomial.aeval (fun k : Fin m => w m k.val ^ (k.val + 1))
    have hSi (i : ℕ) : S (image m i) = U (w m i) := by
      change S (invert (fun r => ∑ k : Fin m,
          MvPolynomial.X k ^ ((k.val + 1) * (r + 1))) i) =
        U (invert (fun r => ∑ k : Fin m, MvPolynomial.X k ^ (r + 1)) i)
      have hghost :
          (fun r => S (∑ k : Fin m,
            MvPolynomial.X k ^ ((k.val + 1) * (r + 1)))) =
          (fun r => U (∑ k : Fin m, MvPolynomial.X k ^ (r + 1))) := by
        funext r
        simp [S, U, pow_mul]
      rw [invert_aeval_aux m S, invert_aeval_aux m U, hghost]
    have hcomm : S.comp T = U.comp S := by
      apply MvPolynomial.algHom_ext
      intro k
      change S (T (MvPolynomial.X k)) = U (S (MvPolynomial.X k))
      rw [show T (MvPolynomial.X k) = image m k.val by simp [T],
        show S (MvPolynomial.X k) = w m k.val by simp [S]]
      exact hSi k.val
    have hST (x : Poly m) : S (T x) = U (S x) := by
      change (S.comp T) x = (U.comp S) x
      rw [hcomm]
    change S (formula m n r) =
      (U : Poly m → Poly m) ^[r + 1] (w m n ^ (n + 1))
    induction r with
    | zero =>
      simp only [formula, Nat.zero_add, Function.iterate_one, map_pow, hSi]
    | succ r ih =>
      rw [formula, hST, ih]
      simp only [Function.iterate_succ_apply']
