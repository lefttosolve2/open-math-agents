import OMAStatements.S_mo_248017

open OMA.S_mo_248017 MvPolynomial
open scoped Matrix

private noncomputable def liftLine : MvPolynomial (Fin 2) ℂ →+* FiberRing :=
  eval₂Hom (C.comp C) (fun i => X (Fin.castAdd 1 i))

private def Good (F : MvPolynomial (Fin 5) ℂ) : Prop :=
  ∃ Q : Matrix (Fin 3) (Fin 3) BaseRing, Qᵀ = Q ∧
    restrictToPlane F = liftLine (restrictToLine F) + X 2 * quadratic Q ∧
    ∀ i j, (Q i j).IsHomogeneous (1 + weight i + weight j)

private theorem quad_add (A B : Matrix (Fin 3) (Fin 3) BaseRing) :
    quadratic (A+B) = quadratic A + quadratic B := by
  simp [quadratic, add_mul, Finset.sum_add_distrib]

private theorem good_zero : Good 0 := by
  refine ⟨0, by simp, ?_, fun i j => isHomogeneous_zero _ _ _⟩
  simp [quadratic]

private theorem good_add {F G : MvPolynomial (Fin 5) ℂ} (hF : Good F) (hG : Good G) :
    Good (F+G) := by
  obtain ⟨A, ha, hA, h₁⟩ := hF
  obtain ⟨B, hb, hB, h₂⟩ := hG
  refine ⟨A+B, by simp [ha,hb], ?_, fun i j => (h₁ i j).add (h₂ i j)⟩
  simp only [map_add, hA, hB, quad_add, mul_add]
  abel

set_option maxHeartbeats 800000 in
private theorem good_monomial (d : Fin 5 →₀ ℕ) (z : ℂ) (hd : d.degree = 3) :
    Good (monomial d z) := by
  classical
  rw [Finsupp.degree_eq_sum] at hd
  simp [Fin.sum_univ_succ] at hd
  let a := d 0
  let b := d 1
  let c := d 2
  let e := d 3
  let f := d 4
  change a+(b+(c+(e+f))) = 3 at hd
  let r : BaseRing := C z * X 0 ^ c * X 1 ^ e * X 2 ^ f
  let t : BaseRing := C (z/2) * X 0 ^ c * X 1 ^ e * X 2 ^ f
  have hr : r.IsHomogeneous (c+e+f) := by
    simpa [r] using (((isHomogeneous_C (Fin 3) z).mul (isHomogeneous_X_pow 0 c)).mul
      (isHomogeneous_X_pow 1 e)).mul (isHomogeneous_X_pow 2 f)
  have ht : t.IsHomogeneous (c+e+f) := by
    simpa [t] using (((isHomogeneous_C (Fin 3) (z/2)).mul (isHomogeneous_X_pow 0 c)).mul
      (isHomogeneous_X_pow 1 e)).mul (isHomogeneous_X_pow 2 f)
  have hrt : t+t = r := by
    have hz : z/2 + z/2 = z := by ring
    simp only [r,t, ← add_mul, ← map_add, hz]
  have hp : restrictToPlane (monomial d z) = C r * X 0 ^ a * X 1 ^ b * X 2 ^ (c+e+f) := by
    rw [restrictToPlane, eval₂Hom_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Fin.prod_univ_five]
    change C (C z) * (X 0 ^ a * X 1 ^ b * (X 2 * C (X 0)) ^ c *
      (X 2 * C (X 1)) ^ e * (X 2 * C (X 2)) ^ f) = _
    simp only [r, map_mul, map_pow, mul_pow, pow_add]
    ring
  have hl : restrictToLine (monomial d z) =
      C z * (X 0 ^ a * X 1 ^ b * (0 : MvPolynomial (Fin 2) ℂ)^c * 0^e * 0^f) := by
    rw [restrictToLine, eval₂Hom_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Fin.prod_univ_five]
    rfl
  by_cases h : c+e+f = 0
  · have hc : c = 0 := by omega
    have he : e = 0 := by omega
    have hf : f = 0 := by omega
    refine ⟨0, by simp, ?_, fun i j => isHomogeneous_zero _ _ _⟩
    rw [hp, hl, h, hc, he, hf]
    simp [r,hc,he,hf,liftLine,eval₂Hom_X', quadratic, mul_assoc]
  have hz : restrictToLine (monomial d z) = 0 := by
    rw [hl]
    rcases (show c ≠ 0 ∨ e ≠ 0 ∨ f ≠ 0 by omega) with hc|he|hf
    · simp [zero_pow hc]
    · simp [zero_pow he]
    · simp [zero_pow hf]
  have cases : (a=2 ∧ b=0 ∧ c+e+f=1) ∨ (a=1 ∧ b=1 ∧ c+e+f=1) ∨
      (a=0 ∧ b=2 ∧ c+e+f=1) ∨ (a=1 ∧ b=0 ∧ c+e+f=2) ∨
      (a=0 ∧ b=1 ∧ c+e+f=2) ∨ (a=0 ∧ b=0 ∧ c+e+f=3) := by omega
  rcases cases with ⟨ha,hb,hk⟩|⟨ha,hb,hk⟩|⟨ha,hb,hk⟩|⟨ha,hb,hk⟩|⟨ha,hb,hk⟩|⟨ha,hb,hk⟩
  · refine ⟨!![r,0,0;0,0,0;0,0,0], ?_, ?_, ?_⟩
    · apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> rfl
    · rw [hp,hz,ha,hb,hk]
      simp [quadratic, Fin.sum_univ_three, ← hrt] <;> ring
    · intro i j
      rw [hk] at hr ht
      fin_cases i <;> fin_cases j
      · change (r : BaseRing).IsHomogeneous 1
        exact hr
      · change (0 : BaseRing).IsHomogeneous 1
        exact isHomogeneous_zero _ _ _
      · change (0 : BaseRing).IsHomogeneous 2
        exact isHomogeneous_zero _ _ _
      · change (0 : BaseRing).IsHomogeneous 1
        exact isHomogeneous_zero _ _ _
      · change (0 : BaseRing).IsHomogeneous 1
        exact isHomogeneous_zero _ _ _
      · change (0 : BaseRing).IsHomogeneous 2
        exact isHomogeneous_zero _ _ _
      · change (0 : BaseRing).IsHomogeneous 2
        exact isHomogeneous_zero _ _ _
      · change (0 : BaseRing).IsHomogeneous 2
        exact isHomogeneous_zero _ _ _
      · change (0 : BaseRing).IsHomogeneous 3
        exact isHomogeneous_zero _ _ _
  · refine ⟨!![0,t,0;t,0,0;0,0,0], ?_, ?_, ?_⟩
    · apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> rfl
    · rw [hp,hz,ha,hb,hk]
      simp [quadratic, Fin.sum_univ_three, ← hrt] <;> ring
    · intro i j
      rw [hk] at hr ht
      fin_cases i <;> fin_cases j
      · change (0 : BaseRing).IsHomogeneous 1
        exact isHomogeneous_zero _ _ _
      · change (t : BaseRing).IsHomogeneous 1
        exact ht
      · change (0 : BaseRing).IsHomogeneous 2
        exact isHomogeneous_zero _ _ _
      · change (t : BaseRing).IsHomogeneous 1
        exact ht
      · change (0 : BaseRing).IsHomogeneous 1
        exact isHomogeneous_zero _ _ _
      · change (0 : BaseRing).IsHomogeneous 2
        exact isHomogeneous_zero _ _ _
      · change (0 : BaseRing).IsHomogeneous 2
        exact isHomogeneous_zero _ _ _
      · change (0 : BaseRing).IsHomogeneous 2
        exact isHomogeneous_zero _ _ _
      · change (0 : BaseRing).IsHomogeneous 3
        exact isHomogeneous_zero _ _ _
  · refine ⟨!![0,0,0;0,r,0;0,0,0], ?_, ?_, ?_⟩
    · apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> rfl
    · rw [hp,hz,ha,hb,hk]
      simp [quadratic, Fin.sum_univ_three, ← hrt] <;> ring
    · intro i j
      rw [hk] at hr ht
      fin_cases i <;> fin_cases j
      · change (0 : BaseRing).IsHomogeneous 1
        exact isHomogeneous_zero _ _ _
      · change (0 : BaseRing).IsHomogeneous 1
        exact isHomogeneous_zero _ _ _
      · change (0 : BaseRing).IsHomogeneous 2
        exact isHomogeneous_zero _ _ _
      · change (0 : BaseRing).IsHomogeneous 1
        exact isHomogeneous_zero _ _ _
      · change (r : BaseRing).IsHomogeneous 1
        exact hr
      · change (0 : BaseRing).IsHomogeneous 2
        exact isHomogeneous_zero _ _ _
      · change (0 : BaseRing).IsHomogeneous 2
        exact isHomogeneous_zero _ _ _
      · change (0 : BaseRing).IsHomogeneous 2
        exact isHomogeneous_zero _ _ _
      · change (0 : BaseRing).IsHomogeneous 3
        exact isHomogeneous_zero _ _ _
  · refine ⟨!![0,0,t;0,0,0;t,0,0], ?_, ?_, ?_⟩
    · apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> rfl
    · rw [hp,hz,ha,hb,hk]
      simp [quadratic, Fin.sum_univ_three, ← hrt] <;> ring
    · intro i j
      rw [hk] at hr ht
      fin_cases i <;> fin_cases j
      · change (0 : BaseRing).IsHomogeneous 1
        exact isHomogeneous_zero _ _ _
      · change (0 : BaseRing).IsHomogeneous 1
        exact isHomogeneous_zero _ _ _
      · change (t : BaseRing).IsHomogeneous 2
        exact ht
      · change (0 : BaseRing).IsHomogeneous 1
        exact isHomogeneous_zero _ _ _
      · change (0 : BaseRing).IsHomogeneous 1
        exact isHomogeneous_zero _ _ _
      · change (0 : BaseRing).IsHomogeneous 2
        exact isHomogeneous_zero _ _ _
      · change (t : BaseRing).IsHomogeneous 2
        exact ht
      · change (0 : BaseRing).IsHomogeneous 2
        exact isHomogeneous_zero _ _ _
      · change (0 : BaseRing).IsHomogeneous 3
        exact isHomogeneous_zero _ _ _
  · refine ⟨!![0,0,0;0,0,t;0,t,0], ?_, ?_, ?_⟩
    · apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> rfl
    · rw [hp,hz,ha,hb,hk]
      simp [quadratic, Fin.sum_univ_three, ← hrt] <;> ring
    · intro i j
      rw [hk] at hr ht
      fin_cases i <;> fin_cases j
      · change (0 : BaseRing).IsHomogeneous 1
        exact isHomogeneous_zero _ _ _
      · change (0 : BaseRing).IsHomogeneous 1
        exact isHomogeneous_zero _ _ _
      · change (0 : BaseRing).IsHomogeneous 2
        exact isHomogeneous_zero _ _ _
      · change (0 : BaseRing).IsHomogeneous 1
        exact isHomogeneous_zero _ _ _
      · change (0 : BaseRing).IsHomogeneous 1
        exact isHomogeneous_zero _ _ _
      · change (t : BaseRing).IsHomogeneous 2
        exact ht
      · change (0 : BaseRing).IsHomogeneous 2
        exact isHomogeneous_zero _ _ _
      · change (t : BaseRing).IsHomogeneous 2
        exact ht
      · change (0 : BaseRing).IsHomogeneous 3
        exact isHomogeneous_zero _ _ _
  · refine ⟨!![0,0,0;0,0,0;0,0,r], ?_, ?_, ?_⟩
    · apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> rfl
    · rw [hp,hz,ha,hb,hk]
      simp [quadratic, Fin.sum_univ_three, ← hrt] <;> ring
    · intro i j
      rw [hk] at hr ht
      fin_cases i <;> fin_cases j
      · change (0 : BaseRing).IsHomogeneous 1
        exact isHomogeneous_zero _ _ _
      · change (0 : BaseRing).IsHomogeneous 1
        exact isHomogeneous_zero _ _ _
      · change (0 : BaseRing).IsHomogeneous 2
        exact isHomogeneous_zero _ _ _
      · change (0 : BaseRing).IsHomogeneous 1
        exact isHomogeneous_zero _ _ _
      · change (0 : BaseRing).IsHomogeneous 1
        exact isHomogeneous_zero _ _ _
      · change (0 : BaseRing).IsHomogeneous 2
        exact isHomogeneous_zero _ _ _
      · change (0 : BaseRing).IsHomogeneous 2
        exact isHomogeneous_zero _ _ _
      · change (0 : BaseRing).IsHomogeneous 2
        exact isHomogeneous_zero _ _ _
      · change (r : BaseRing).IsHomogeneous 3
        exact hr

set_option maxHeartbeats 1000000 in
private theorem good_all (F : MvPolynomial (Fin 5) ℂ) (h : F.IsHomogeneous 3) : Good F := by
  have hg : Good (∑ d ∈ F.support, monomial d (coeff d F)) :=
    Finset.sum_induction _ Good (fun _ _ => good_add) good_zero (fun d hd =>
      good_monomial d _ (by rw [Finsupp.degree_apply]; exact (h.degree_eq_sum_deg_support hd).symm))
  simpa only [support_sum_monomial_coeff] using hg

private theorem quad_inj {A B : Matrix (Fin 3) (Fin 3) BaseRing}
    (ha : Aᵀ = A) (hb : Bᵀ = B) (h : quadratic A = quadratic B) : A = B := by
  classical
  have sa (i j : Fin 3) : A j i = A i j := congrFun (congrFun ha i) j
  have sb (i j : Fin 3) : B j i = B i j := congrFun (congrFun hb i) j
  have h00 : A 0 0 = B 0 0 := by
    have hh := congrArg (eval (![ 1,0,0] : Fin 3 → BaseRing)) h
    simpa [quadratic, Fin.sum_univ_three] using hh
  have h11 : A 1 1 = B 1 1 := by
    have hh := congrArg (eval (![ 0,1,0] : Fin 3 → BaseRing)) h
    simpa [quadratic, Fin.sum_univ_three] using hh
  have h22 : A 2 2 = B 2 2 := by
    have hh := congrArg (eval (![ 0,0,1] : Fin 3 → BaseRing)) h
    simpa [quadratic, Fin.sum_univ_three] using hh
  have h01 : A 0 1 = B 0 1 := by
    have hh := congrArg (eval (![ 1,1,0] : Fin 3 → BaseRing)) h
    simp [quadratic, Fin.sum_univ_three, sa 0 1, sb 0 1, h00, h11] at hh
    apply mul_left_cancel₀ (show (2 : BaseRing) ≠ 0 by norm_num)
    linear_combination hh
  have h02 : A 0 2 = B 0 2 := by
    have hh := congrArg (eval (![ 1,0,1] : Fin 3 → BaseRing)) h
    simp [quadratic, Fin.sum_univ_three, sa 0 2, sb 0 2, h00, h22] at hh
    apply mul_left_cancel₀ (show (2 : BaseRing) ≠ 0 by norm_num)
    linear_combination hh
  have h12 : A 1 2 = B 1 2 := by
    have hh := congrArg (eval (![ 0,1,1] : Fin 3 → BaseRing)) h
    simp [quadratic, Fin.sum_univ_three, sa 1 2, sb 1 2, h11, h22] at hh
    apply mul_left_cancel₀ (show (2 : BaseRing) ≠ 0 by norm_num)
    linear_combination hh
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> first | assumption | rw [sa, sb]; assumption

theorem OMA.solution : type_of% @OMA.S_mo_248017.main := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro F hF hz
    obtain ⟨Q, hs, he, hh⟩ := good_all F hF
    rw [hz, map_zero, zero_add] at he
    refine ⟨Q, ⟨hs,he,hh⟩, ?_⟩
    intro P ⟨hp,he',_⟩
    apply quad_inj hp hs
    exact mul_left_cancel₀ (X_ne_zero 2) (he'.symm.trans he)
  · intro Q hQ
    have hdet : Q.det.IsHomogeneous 5 := by
      rw [Matrix.det_fin_three]
      repeat first | apply IsHomogeneous.add | apply IsHomogeneous.sub
      all_goals first | exact (hQ _ _ |>.mul (hQ _ _) |>.mul (hQ _ _)) 
    exact ⟨hdet, hdet.totalDegree⟩
  · intro Q P t
    rw [Matrix.det_smul, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    simp
    ring
