import OMAStatements.S_mo_507083

namespace OMA.X_mo_507083

open MvPolynomial Matrix

private abbrev P := MvPolynomial (Fin 3) ℝ
private noncomputable abbrev x : P := X 0
private noncomputable abbrev y : P := X 1
private noncomputable abbrev t : P := X 2
private noncomputable abbrev L : Fin 4 → P := ![3 * x, 3 * y, 2 * (x + y), 2 * (x - y)]
private noncomputable def F : P := (∏ j, (L j + t)) + ∏ j, (L j - t)

private abbrev u : Fin 4 → ℝ := ![0, 1, 1, 1]
private abbrev v : Fin 4 → ℝ := ![1, 0, -1, 1]

private lemma eval_flat (a b : ℝ) :
    eval ![a,b,0] F = 2 * ∏ j, eval ![a,b,0] (L j) := by
  simp [F, map_prod, two_mul]

private lemma eval_vertical (s : ℝ) :
    eval ![0, (1 : ℝ), s] F = 2*s^4 - 8*s^2 := by
  simp [F, Fin.prod_univ_succ]
  ring

private lemma no_factorization :
    ¬ ∃ (c : ℝ) (a b d : Fin 4 → ℝ),
      F = C c * ∏ i, (C (a i) * x + C (b i) * y + C (d i) * t) := by
  classical
  rintro ⟨c,a,b,d,he⟩
  have eqn (r s w : ℝ) :
      eval ![r,s,w] F = c * ∏ i, (a i * r + b i * s + d i * w) := by
    conv_lhs => rw [he]
    simp [map_prod]
  have hd : c * ∏ i, d i = 2 := by
    have hz := eqn 0 0 1
    norm_num [F, map_prod, Fin.prod_univ_succ, cons_val_two, vecHead, vecTail] at hz ⊢
    exact hz.symm
  have hcne : c ≠ 0 := by
    intro h
    simp [h] at hd
  have hdne (i : Fin 4) : d i ≠ 0 := by
    intro h
    have hzero : ∏ j, d j = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) h
    simp [hzero] at hd
  have hnonzero (i : Fin 4) : ¬ (a i = 0 ∧ b i = 0) := by
    rintro ⟨ha,hb⟩
    have hzero : ∏ j, (a j * 2 + b j * 1 + d j * 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [ha,hb])
    have hh := eqn 2 1 0
    rw [eval_flat, hzero, mul_zero] at hh
    norm_num [Fin.prod_univ_succ] at hh
  have vanish (i : Fin 4) : ∃ j, a j * u i + b j * v i = 0 := by
    have hLi : eval ![u i,v i,0] (L i) = 0 := by
      fin_cases i <;> norm_num
    have hprod : ∏ j, eval ![u i,v i,0] (L j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) hLi
    have hh := eqn (u i) (v i) 0
    rw [eval_flat, hprod] at hh
    simp only [mul_zero, add_zero] at hh
    by_contra! h
    exact mul_ne_zero hcne (Finset.prod_ne_zero_iff.mpr (fun j _ => h j)) hh.symm
  choose g hg using vanish
  have only_one {i j k : Fin 4} (hi : a k * u i + b k * v i = 0)
      (hj : a k * u j + b k * v j = 0) : i = j := by
    by_contra hij
    apply hnonzero k
    fin_cases i <;> fin_cases j <;> norm_num at hi hj hij <;> constructor <;> linarith
  have ginj : Function.Injective g := by
    intro i j h
    apply only_one (hg i)
    rw [h]
    exact hg j
  have gsurj := Finite.injective_iff_surjective.mp ginj
  have bzero : b (g 0) = 0 := by simpa using hg 0
  have bne {i : Fin 4} (hi : i ≠ g 0) : b i ≠ 0 := by
    intro hz
    obtain ⟨j,rfl⟩ := gsurj i
    have he : a (g j) * u 0 + b (g j) * v 0 = 0 := by simp [hz]
    exact hi (congrArg g (only_one (hg j) he))
  let rest (w : ℝ) := ∏ j ∈ Finset.univ.erase (g 0), (b j + d j * w)
  have rest_deriv : ∃ A, HasDerivAt rest A 0 := by
    unfold rest
    have hd (j : Fin 4) : HasDerivAt (fun w : ℝ => b j + d j * w) (d j) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).const_mul (d j)).const_add (b j))
    exact ⟨_, HasDerivAt.fun_finsetProd (fun j _ => hd j)⟩
  obtain ⟨A,hA⟩ := rest_deriv
  have hnon : rest 0 ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    simpa using bne (Finset.mem_erase.mp hj).1
  have hg0 : HasDerivAt (fun w : ℝ => d (g 0) * w) (d (g 0)) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul (d (g 0))
  have hright : HasDerivAt (fun w : ℝ => c * ((d (g 0) * w) * rest w))
      (c * (d (g 0) * rest 0)) 0 := by
    simpa using (hg0.mul hA).const_mul c
  have hleft : HasDerivAt (fun w : ℝ => 2*w^4 - 8*w^2) 0 0 := by
    have h := (((hasDerivAt_id (0 : ℝ)).pow 4).const_mul 2).sub
      (((hasDerivAt_id (0 : ℝ)).pow 2).const_mul 8)
    change HasDerivAt (fun w : ℝ => 2*w^4 - 8*w^2)
      (2 * ((4 : ℝ) * (0 : ℝ) ^ 3 * 1) - 8 * ((2 : ℝ) * (0 : ℝ) ^ 1 * 1)) 0 at h
    norm_num at h
    exact h
  have fun_eq : (fun w : ℝ => 2*w^4 - 8*w^2) =
      (fun w : ℝ => c * ((d (g 0) * w) * rest w)) := by
    funext w
    have hh := eqn 0 1 w
    rw [eval_vertical] at hh
    simp only [mul_zero, zero_add, mul_one] at hh
    rw [hh, ← Finset.mul_prod_erase _ _ (Finset.mem_univ (g 0)), bzero, zero_add]
  rw [fun_eq] at hleft
  exact mul_ne_zero hcne (mul_ne_zero (hdne _) hnon) (hright.unique hleft)

end OMA.X_mo_507083

open MvPolynomial OMA.X_mo_507083 in
theorem OMA.solution : type_of% @OMA.S_mo_507083.main := by
  dsimp only
  refine ⟨F, eval_flat, ?_, no_factorization⟩
  intro z i
  have at_root (s : Fin 4 → P) (h : eval z (s i) = 0) : eval z (∏ j, s j) = 0 := by
    rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) h
  constructor
  · intro h
    rw [F, map_add, at_root (fun j => L j + t) h, zero_add, map_prod]
  · intro h
    rw [F, map_add, at_root (fun j => L j - t) h, add_zero, map_prod]
