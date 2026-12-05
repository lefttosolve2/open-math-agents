import OMAStatements.S_arxiv_1803_09804

namespace OMA.S_arxiv_1803_09804

private noncomputable def aug {n : ℕ} :
    FreeAlgebra K (Fin n) →ₐ[K] K :=
  FreeAlgebra.lift K fun _ => 0

private theorem aug_twist {n : ℕ} (meet : Fin n → Fin n → Bool) (t : Letter n) :
    (aug (n := n)).comp (twist meet t) = aug := by
  apply FreeAlgebra.hom_ext
  funext i
  change aug (twist meet t (FreeAlgebra.ι K i)) = aug (FreeAlgebra.ι K i)
  cases hm : meet t.1 i
  · simp [twist, hm]
  · cases ht : t.2 <;> simp [twist, hm, ht, aug, bracket]

private theorem aug_act {n : ℕ} (meet : Fin n → Fin n → Bool)
    (w : List (Letter n)) (x : FreeAlgebra K (Fin n)) : aug (act meet w x) = aug x := by
  induction w with
  | nil => rfl
  | cons t w ih =>
    change aug (twist meet t (act meet w x)) = aug x
    exact (DFunLike.congr_fun (aug_twist meet t) (act meet w x)).trans ih

private noncomputable def presentedAug {n : ℕ} (meet : Fin n → Fin n → Bool)
    (words : List (List (Letter n))) : Presented meet words →ₐ[K] K :=
  (ringConGen (Relations meet words)).liftₐ aug <| by
    apply RingCon.ringConGen_le.mpr
    intro x y h
    change aug x = aug y
    cases h with
    | relator w _ i => exact aug_act meet w _
    | inverse j i => exact aug_act meet [(j, false), (j, true)] _
    | disjoint i j _ => simp [aug]

private theorem A_ne : A ≠ 0 := RatFunc.X_ne_zero

private theorem A_sq_ne (c : ℚ) (hc : c ≠ 0) : A ^ 2 ≠ RatFunc.C c := by
  intro h
  have e : (Polynomial.X : Polynomial ℚ) ^ 2 = Polynomial.C c := by
    apply RatFunc.algebraMap_injective ℚ
    simpa [RatFunc.algebraMap_X, RatFunc.algebraMap_C, A] using h
  have h0 := congrArg (Polynomial.eval (0 : ℚ)) e
  exact hc (by simpa using h0.symm)

private theorem sign_value {S : Type} [Ring S] [Algebra K S]
    (φ : S →ₐ[K] K) {x y : S}
    (hxy : bracket (bracket y x) y = (A ^ 2 - (A⁻¹) ^ 2) ^ 2 • x)
    (hyx : bracket (bracket x y) x = (A ^ 2 - (A⁻¹) ^ 2) ^ 2 • y) :
    ∃ s : ℚ, φ x = (A + A⁻¹) * RatFunc.C s := by
  have aux (u v : S) (h : bracket (bracket v u) v = (A ^ 2 - (A⁻¹) ^ 2) ^ 2 • u) :
      φ u * ((φ v) ^ 2 - (A + A⁻¹) ^ 2) = 0 := by
    have hh := congrArg φ h
    simp only [bracket, map_sub, map_smul, map_mul, smul_eq_mul] at hh
    have hz : A - A⁻¹ ≠ 0 := by
      intro hz
      apply A_sq_ne 1 one_ne_zero
      rw [map_one]
      calc
        A ^ 2 = A * A⁻¹ := by
          rw [pow_two]
          exact congrArg (A * ·) (sub_eq_zero.mp hz)
        _ = 1 := mul_inv_cancel₀ A_ne
    have hh' : (A - A⁻¹) ^ 2 * (φ u * ((φ v) ^ 2 - (A + A⁻¹) ^ 2)) = 0 := by
      linear_combination hh
    exact (mul_eq_zero.mp hh').resolve_left (pow_ne_zero _ hz)
  by_cases hx : φ x = 0
  · exact ⟨0, by simp [hx]⟩
  have hy2 := sub_eq_zero.mp ((mul_eq_zero.mp (aux x y hxy)).resolve_left hx)
  have hy : φ y ≠ 0 := by
    intro hy
    have hz : A + A⁻¹ = 0 := by
      simpa [hy] using hy2.symm
    apply A_sq_ne (-1) (by norm_num)
    rw [map_neg, map_one]
    calc
      A ^ 2 = A * (-A⁻¹) := by
        rw [pow_two]
        exact congrArg (A * ·) (eq_neg_of_add_eq_zero_left hz)
      _ = -1 := by rw [mul_neg, mul_inv_cancel₀ A_ne]
  have hx2 := sub_eq_zero.mp ((mul_eq_zero.mp (aux y x hyx)).resolve_left hy)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hx2 with h | h
  · exact ⟨1, by simpa using h⟩
  · exact ⟨-1, by simpa using h⟩

private theorem no_identity (u v w : ℚ) :
    2 * loopValue ≠ (A + A⁻¹) ^ 2 *
      (RatFunc.C u - A ^ 2 * RatFunc.C v - (A⁻¹) ^ 2 * RatFunc.C w) := by
  intro h
  let m := algebraMap (Polynomial ℚ) K
  let X : Polynomial ℚ := Polynomial.X
  have hpoly :
      -2 * (X ^ 4 + 1) * X ^ 2 =
        (X ^ 4 + 2 * X ^ 2 + 1) * (Polynomial.C u * X ^ 2 - X ^ 4 * Polynomial.C v - Polynomial.C w) := by
    apply RatFunc.algebraMap_injective ℚ
    change m _ = m _
    simp only [X, m, map_mul, map_sub, map_add, map_neg, map_pow, map_one, map_ofNat,
      RatFunc.algebraMap_X, RatFunc.algebraMap_C]
    rw [show (RatFunc.X : K) = A from rfl]
    unfold loopValue at h
    field_simp [A_ne] at h
    linear_combination h
  have hev := congrArg (fun q : Polynomial ℚ => Polynomial.aeval Complex.I q) hpoly
  simp only [X, map_mul, map_sub, map_add, map_neg, map_pow, map_one, map_ofNat,
    Polynomial.aeval_X, Polynomial.aeval_C, show Complex.I ^ 4 = 1 by
      rw [show 4 = 2 * 2 by decide, pow_mul, Complex.I_sq]; norm_num, Complex.I_sq] at hev
  norm_num at hev

private theorem no_skein_char {S : Type} [Ring S] [Algebra K S]
    (laws : SkeinLaws S) (φ : S →ₐ[K] K) : False := by
  classical
  have hv j i := sign_value φ (laws.intersects j i).1 (laws.intersects j i).2
  choose s hs using hv
  have handles (j : Fin 3) :
      φ (laws.boundary j.succ) + φ (laws.boundary j.castSucc) =
        (A + A⁻¹) ^ 2 * (RatFunc.C (s j 0 * s j 1) -
          A ^ 2 * RatFunc.C (s j 2 * s j 3) -
          (A⁻¹) ^ 2 * RatFunc.C (s j 4 * s j 5)) := by
    have h := congrArg φ (laws.handle j)
    simp only [map_add, map_mul, map_smul, smul_eq_mul, hs] at h ⊢
    linear_combination -h
  have h0 := handles 0
  have h1 := handles 1
  have h2 := handles 2
  have t0 : φ (laws.boundary 0) = loopValue := by simp [laws.left]
  have t3 : φ (laws.boundary 3) = loopValue := by simp [laws.right]
  have h := no_identity
    (s 0 0 * s 0 1 - s 1 0 * s 1 1 + s 2 0 * s 2 1)
    (s 0 2 * s 0 3 - s 1 2 * s 1 3 + s 2 2 * s 2 3)
    (s 0 4 * s 0 5 - s 1 4 * s 1 5 + s 2 4 * s 2 5)
  apply h
  simp only [map_add, map_sub]
  change φ (laws.boundary 1) + φ (laws.boundary 0) = _ at h0
  change φ (laws.boundary 2) + φ (laws.boundary 1) = _ at h1
  change φ (laws.boundary 3) + φ (laws.boundary 2) = _ at h2
  rw [t0] at h0
  rw [t3] at h2
  linear_combination h0 - h1 + h2

end OMA.S_arxiv_1803_09804

open OMA.S_arxiv_1803_09804 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1803_09804.main) := by
  rintro ⟨w⟩
  let := w.ring
  let := w.alg
  exact no_skein_char w.laws ((presentedAug w.meet w.words).comp w.iso.symm.toAlgHom)
