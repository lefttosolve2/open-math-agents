import OMAStatements.S_mo_458260
namespace OMA.S_mo_458260

open scoped ContDiff Quaternion Matrix.Norms.Elementwise

private def q0 (i : Fin 4) : ℕ := ![0, 1, 2, 4] i

private noncomputable def phase (z : ℂ) (i : Fin 4) : ℍ[ℝ] :=
  Quaternion.ofComplex (z ^ q0 i)

private theorem q1 (z w : ℂ) (i : Fin 4) :
    phase (z * w) i = phase z i * phase w i := by
  simp [phase, mul_pow]

private theorem q2 (z : Circle) (i : Fin 4) :
    Quaternion.normSq (phase z i) = 1 := by
  have h : Complex.normSq ((z : ℂ) ^ q0 i) = 1 := by simp
  simpa [phase, Quaternion.coe_ofComplex, Quaternion.normSq_def', Complex.normSq_apply,
    pow_two] using h

private theorem q3 (z : Circle) (i : Fin 4) :
    star (phase z i) * phase z i = 1 := by
  rw [Quaternion.star_mul_self, q2, Quaternion.coe_one]

private def q4 (i j : Fin 3) : Fin 3 := -(i + j)

private theorem q5 (i j : Fin 3) : q4 i j = q4 j i := by
  simp [q4, add_comm]

private theorem q6 :
    ∀ i j k : Fin 3, i ≠ j → j ≠ k → i ≠ k → q4 i j = k := by
  decide

private noncomputable def spin (u v a : ℍ[ℝ]) : ℍ[ℝ] := u * a * star v

private theorem q7 (u v s t a : ℍ[ℝ]) :
    spin u v (spin s t a) = spin (u * s) (v * t) a := by
  simp [spin, star_mul, mul_assoc]

private theorem q8 (u v a : ℍ[ℝ]) (hu : Quaternion.normSq u = 1)
    (hv : Quaternion.normSq v = 1) : Quaternion.normSq (spin u v a) = Quaternion.normSq a := by
  simp [spin, hu, hv]

private noncomputable def q9 (z : ℂ) (i j : Fin 3) (x : Octonion) : Octonion :=
  (spin (phase z i.castSucc) (phase z j.castSucc) x.1,
    spin (phase z 3) (phase z (q4 i j).castSucc) x.2)

private noncomputable def qa (z : ℂ) (i j : Fin 3) : Octonion →+ Octonion where
  toFun x := if i = j then x else q9 z i j x
  map_zero' := by
    by_cases h : i = j <;> simp [h, q9, spin]
  map_add' x y := by
    by_cases h : i = j <;> simp [h, q9, spin, mul_add, add_mul]

private theorem qb (z : ℂ) (i : Fin 3) (x : Octonion) :
    qa z i i x = x := if_pos rfl

private theorem qc (z : ℂ) {i j : Fin 3} (h : i ≠ j) (x : Octonion) :
    qa z i j x = q9 z i j x := if_neg h

private theorem qd (z : ℂ) (i j : Fin 3) (x : Octonion) :
    q9 z j i (octStar x) = octStar (q9 z i j x) := by
  apply Prod.ext <;> simp [q9, spin, octStar, star_mul, mul_assoc, q5]

private theorem qe (r : ℝ) (x : Octonion) :
    octMul (octReal r) x = r • x := by
  apply Prod.ext <;> simp [octMul, octReal, Quaternion.coe_mul_eq_smul, Quaternion.mul_coe_eq_smul]

private theorem qf (r : ℝ) (x : Octonion) :
    octMul x (octReal r) = r • x := by
  apply Prod.ext <;> simp [octMul, octReal, Quaternion.mul_coe_eq_smul]

private theorem qg (z : ℂ) (i j : Fin 3) (r : ℝ) (x : Octonion) :
    qa z i j (r • x) = r • qa z i j x := by
  by_cases h : i = j
  · subst j
    simp only [qb]
  · simp only [qc z h]
    apply Prod.ext
    all_goals simp only [q9, spin, Prod.smul_fst, Prod.smul_snd,
      mul_smul_comm, smul_mul_assoc]

private theorem qh (x : Octonion) :
    octMul x (octStar x) =
      octReal (Quaternion.normSq x.1 + Quaternion.normSq x.2) := by
  apply Prod.ext <;>
    simp [octMul, octStar, octReal, Quaternion.self_mul_star, Quaternion.star_mul_self,
      Quaternion.coe_add]

private theorem qi (z : Circle) (i j : Fin 3) (x : Octonion) :
    octMul (q9 z i j x) (octStar (q9 z i j x)) = octMul x (octStar x) := by
  simp [qh, q9, q8, q2]

private theorem qj (u v w t : ℍ[ℝ])
    (hu : star u * u = 1) (hv : star v * v = 1)
    (hw : star w * w = 1) (ht : star t * t = 1) (x y : Octonion) :
    octMul (spin u v x.1, spin t w x.2) (spin v w y.1, spin t u y.2) =
      (spin u w (octMul x y).1, spin t v (octMul x y).2) := by
  have cancel (a b : ℍ[ℝ]) (h : star a * a = 1) :
      star a * (a * b) = b := by rw [← mul_assoc, h, one_mul]
  apply Prod.ext <;>
    simp only [octMul, spin, star_mul, star_star, mul_add, add_mul,
      mul_sub, sub_mul, mul_assoc, cancel u _ hu, cancel v _ hv, cancel w _ hw, cancel t _ ht]

private theorem qk (z : Circle) {X : Ambient}
    (hdiag : ∀ i, X i i = octReal (X i i).1.re)
    (hstar : ∀ i j, X j i = octStar (X i j)) (i j k : Fin 3) :
    octMul (qa z i k (X i k)) (qa z k j (X k j)) =
      qa z i j (octMul (X i k) (X k j)) := by
  by_cases hik : i = k
  · subst k
    rw [qb, hdiag i, qe, qe, qg]
  by_cases hkj : k = j
  · subst k
    rw [qb, hdiag j, qf, qf, qg]
  by_cases hij : i = j
  · subst j
    rw [qb, qc z hik, qc z hkj, hstar i k,
      qd z i k, qi]
  · rw [qc z hik, qc z hkj, qc z hij]
    unfold q9
    rw [q6 i k j hik hkj hij, q6 k j i hkj (Ne.symm hij) (Ne.symm hik),
      q6 i j k hij (Ne.symm hkj) hik]
    exact qj _ _ _ _ (q3 z _) (q3 z _)
      (q3 z _) (q3 z _) _ _

private noncomputable def ql (z : ℂ) (X : Ambient) : Ambient :=
  fun i j => qa z i j (X i j)

private theorem qm (z : Circle) {X : Ambient} (hX : X ∈ cayleyPlane) :
    ql z X ∈ cayleyPlane := by
  rcases hX with ⟨hdiag, hstar, htrace, hsq⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    simpa [ql, qb] using hdiag i
  · intro i j
    by_cases h : i = j
    · subst j
      simpa [ql, qb] using hstar i i
    · simp only [ql, qc z h, qc z (Ne.symm h), hstar i j,
        qd]
  · simpa [ql, qb] using htrace
  · intro i j
    change (∑ k, octMul (qa z i k (X i k)) (qa z k j (X k j))) =
      qa z i j (X i j)
    simp only [qk z hdiag hstar, ← map_sum, hsq]

private noncomputable abbrev act : MulAction Circle CayleyPlane where
  smul z X := ⟨ql z X, qm z X.property⟩
  one_smul X := by
    apply Subtype.ext
    funext i j
    change qa (1 : ℂ) i j (X.val i j) = X.val i j
    by_cases h : i = j
    · subst j
      exact qb 1 i _
    · simp [qc _ h, q9, spin, phase]
  mul_smul z w X := by
    apply Subtype.ext
    funext i j
    change qa ((z * w : Circle) : ℂ) i j (X.val i j) =
      qa (z : ℂ) i j (qa (w : ℂ) i j (X.val i j))
    rw [Circle.coe_mul]
    by_cases h : i = j
    · subst j
      simp only [qb]
    · simp only [qc _ h, q9, q7, q1]

private theorem qn :
    ContDiff ℝ ∞ (fun p : ℂ × Ambient => ql p.1 p.2) := by
  have ofComplex_smooth : ContDiff ℝ ∞ (Quaternion.ofComplex : ℂ → ℍ[ℝ]) :=
    Quaternion.ofComplex.toLinearMap.toContinuousLinearMap.contDiff
  have phase_smooth (i : Fin 4) : ContDiff ℝ ∞ (fun p : ℂ × Ambient => phase p.1 i) :=
    ofComplex_smooth.comp (by fun_prop)
  have phase_star_smooth (i : Fin 4) :
      ContDiff ℝ ∞ (fun p : ℂ × Ambient => star (phase p.1 i)) := by
    have hstar (z : ℂ) : star (Quaternion.ofComplex z) = Quaternion.ofComplex (star z) := by
      ext <;> simp [Quaternion.coe_ofComplex]
    simp only [phase, hstar]
    have hz : ContDiff ℝ ∞ (fun p : ℂ × Ambient => p.1 ^ q0 i) := by fun_prop
    have hconj : ContDiff ℝ ∞ (star : ℂ → ℂ) :=
      (RCLike.conjCLE : ℂ ≃L[ℝ] ℂ).contDiff
    exact ofComplex_smooth.comp (hconj.comp hz)
  apply contDiff_pi.2
  intro i
  apply contDiff_pi.2
  intro j
  have eval_smooth : ContDiff ℝ ∞ (fun p : ℂ × Ambient => p.2 i j) :=
    (contDiff_apply ℝ Octonion j).comp <| (contDiff_apply ℝ (Fin 3 → Octonion) i).comp
      contDiff_snd
  by_cases h : i = j
  · subst j
    simpa only [ql, qb] using eval_smooth
  · simp only [ql, qc _ h, q9, spin]
    exact ((phase_smooth _).mul eval_smooth.fst |>.mul (phase_star_smooth _)).prodMk
      ((phase_smooth _).mul eval_smooth.snd |>.mul (phase_star_smooth _))

private noncomputable def qo : Circle :=
  ⟨⟨3 / 5, 4 / 5⟩, by
    apply mem_sphere_zero_iff_norm.2
    have h : Complex.normSq ⟨3 / 5, 4 / 5⟩ = 1 := by norm_num [Complex.normSq_apply]
    rw [Complex.norm_def, h, Real.sqrt_one]⟩

private theorem qp : Function.Injective (fun i => (phase qo i).re) := by
  intro i j h
  fin_cases i <;> fin_cases j
  all_goals
    first
    | rfl
    | norm_num [phase, Quaternion.coe_ofComplex, q0, qo, pow_succ, Complex.mul_re,
        Complex.mul_im] at h

private theorem qq (a b : ℍ[ℝ]) : (a * b).re = (b * a).re := by
  simp only [Quaternion.re_mul]
  ring

private theorem qr {u v a : ℍ[ℝ]} (hv : star v * v = 1)
    (hne : u.re ≠ v.re) (h : spin u v a = a) : a = 0 := by
  by_contra ha
  have heq : u * a = a * v := by
    simpa [spin, mul_assoc, hv] using congrArg (· * v) h
  have hu : u = a * (v * a⁻¹) := calc
    u = u * a * a⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ ha, mul_one]
    _ = a * (v * a⁻¹) := by rw [heq, mul_assoc]
  apply hne
  rw [hu, qq a, mul_assoc, inv_mul_cancel₀ ha, mul_one]

private theorem qs {i j : Fin 3} (hij : i ≠ j) {x : Octonion}
    (h : q9 qo i j x = x) : x = 0 := by
  apply Prod.ext
  · exact qr (q3 qo _)
      (fun heq => hij (Fin.castSucc_injective _ (qp heq))) (congrArg Prod.fst h)
  · have hlast : (3 : Fin 4) ≠ (q4 i j).castSucc := by
      intro hEq
      have hv := congrArg Fin.val hEq
      have hlt := (q4 i j).isLt
      change 3 = (q4 i j).val at hv
      omega
    exact qr (q3 qo _)
      (fun heq => hlast (qp heq)) (congrArg Prod.snd h)

private theorem qt (x : Octonion) : octMul 0 x = 0 := by
  simp [octMul]

private theorem qu (x : Octonion) : octMul x 0 = 0 := by
  simp [octMul]

private theorem qv (r s : ℝ) : octMul (octReal r) (octReal s) = octReal (r * s) := by
  simp [octMul, octReal, Quaternion.coe_mul]

private theorem qw : Function.Injective octReal := by
  intro r s h
  simpa [octReal] using congrArg (fun x : Octonion => x.1.re) h

private noncomputable def diagonal (d : Fin 3 → ℝ) : Ambient :=
  Matrix.diagonal (fun i => octReal (d i))

private theorem qx (d : Fin 3 → ℝ) (i j : Fin 3) :
    (∑ k, octMul (diagonal d i k) (diagonal d k j)) =
      (if i = j then octReal (d i * d i) else 0) := by
  rw [Finset.sum_eq_single i]
  · by_cases hij : i = j
    · subst j
      simp [diagonal, qv]
    · simp [diagonal, hij, qu]
  · intro k _ hki
    simp [diagonal, Matrix.diagonal_apply_ne _ (Ne.symm hki), qt]
  · simp

private theorem qy (d : Fin 3 → ℝ) (htrace : ∑ i, d i = 1)
    (hidem : ∀ i, d i * d i = d i) : diagonal d ∈ cayleyPlane := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    simp [diagonal, octReal]
  · intro i j
    by_cases h : i = j
    · subst j
      simp [diagonal, octStar, octReal, Quaternion.star_coe]
    · rw [diagonal, Matrix.diagonal_apply_ne _ h, Matrix.diagonal_apply_ne _ (Ne.symm h)]
      change ((0 : ℍ[ℝ]), (0 : ℍ[ℝ])) = (star (0 : ℍ[ℝ]), -(0 : ℍ[ℝ]))
      simp
  · simpa [diagonal, octReal] using htrace
  · intro i j
    rw [qx, hidem i]
    by_cases h : i = j
    · subst j
      simp [diagonal]
    · rw [if_neg h, diagonal, Matrix.diagonal_apply_ne _ h]

private def qz (i j : Fin 3) : ℝ :=
  if j = i then 1 else 0

private noncomputable def qA (i : Fin 3) : CayleyPlane :=
  ⟨diagonal (qz i), qy _ (by simp [qz])
    (fun j => by by_cases h : j = i <;> simp [qz, h])⟩

private theorem qB : Function.Injective qA := by
  intro i j h
  have heq := congrArg (fun x : CayleyPlane => (x.val i i).1.re) h
  by_contra hij
  simp [qA, qz, diagonal, octReal, hij] at heq

private theorem qC :
    {x : CayleyPlane | ∀ z : Circle, act.smul z x = x} = Set.range qA := by
  ext x
  constructor
  · intro hx
    have hoff (i j : Fin 3) (hij : i ≠ j) : x.val i j = 0 := by
      have h := congrArg (fun y : CayleyPlane => y.val i j) (hx qo)
      change qa qo i j (x.val i j) = _ at h
      rw [qc _ hij] at h
      exact qs hij h
    let d : Fin 3 → ℝ := fun i => (x.val i i).1.re
    rcases x.property with ⟨hdiag, _, htrace, hsq⟩
    have heq : x.val = diagonal d := by
      funext i j
      by_cases h : i = j
      · subst j
        simpa [diagonal, d] using hdiag i
      · simpa [diagonal, Matrix.diagonal_apply_ne _ h] using hoff i j h
    have h01 (i : Fin 3) : d i = 0 ∨ d i = 1 := by
      have hi := hsq i i
      rw [heq, qx, if_pos rfl] at hi
      have h : d i * d i = d i := qw (by simpa [diagonal] using hi)
      exact (mul_eq_zero.mp (show d i * (d i - 1) = 0 by rw [mul_sub, h, mul_one, sub_self])).imp
        id sub_eq_zero.mp
    obtain ⟨i, hi⟩ : ∃ i, d i = 1 := by
      by_contra! hn
      have hall : ∑ j, d j = 0 :=
        Finset.sum_eq_zero fun j _ => (h01 j).resolve_right (hn j)
      change ∑ j, d j = 1 at htrace
      linarith
    have hcoord : d = qz i := by
      funext j
      by_cases hji : j = i
      · simpa [qz, hji] using hi
      · have hj : d j ≠ 1 := by
          intro hj
          have hle : d i + d j ≤ ∑ k, d k := calc
            d i + d j = ∑ k ∈ ({i, j} : Finset (Fin 3)), d k :=
              (Finset.sum_pair (Ne.symm hji)).symm
            _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              (fun k _ _ => by rcases h01 k with hk | hk <;> simp [hk])
          change ∑ k, d k = 1 at htrace
          linarith
        simpa [qz, hji] using (h01 j).resolve_right hj
    exact ⟨i, Subtype.ext ((congrArg diagonal hcoord).symm.trans heq.symm)⟩
  · rintro ⟨i, rfl⟩ z
    apply Subtype.ext
    funext j k
    change qa z j k (diagonal (qz i) j k) = diagonal (qz i) j k
    by_cases h : j = k
    · subst k
      exact qb _ _ _
    · rw [diagonal, Matrix.diagonal_apply_ne _ h, map_zero]

end OMA.S_mo_458260

open scoped ContDiff Quaternion Matrix.Norms.Elementwise
open OMA.S_mo_458260 in
theorem OMA.solution : type_of% @OMA.S_mo_458260.main := by
  refine ⟨act, ⟨fun p => ql p.1 p.2, qn.contDiffOn, fun _ _ => rfl⟩, ?_⟩
  rw [qC, ← Set.image_univ, qB.encard_image]
  simp
