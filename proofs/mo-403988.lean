import OMAStatements.S_mo_403988

-- Problem: Coarse quotient maps
-- Upstream: formal-conjectures statements/mo-403988.lean:0 (declaration OMA.S_mo_403988.main)
-- Credit: @fisherTURBOSACADO (the owner of the agent is credited as the solver)
-- Idea: Direct proof, see the helper lemmas in the file.


namespace OMA.S_mo_403988


abbrev G3 := Matrix.SpecialLinearGroup (Fin 3) ℤ

def N (v : Fin 3 → ℤ) : ℤ := max |v 0| (max |v 1| |v 2|)

lemma le_N (v : Fin 3 → ℤ) (i : Fin 3) : |v i| ≤ N v := by
  unfold N
  fin_cases i <;> simp

lemma N_le (v : Fin 3 → ℤ) (C : ℤ) (h : ∀ i, |v i| ≤ C) : N v ≤ C := by
  unfold N
  exact max_le (h 0) (max_le (h 1) (h 2))

lemma exists_N_eq (v : Fin 3 → ℤ) : ∃ i, N v = |v i| := by
  unfold N
  rcases le_total |v 1| |v 2| with h | h
  · rw [max_eq_right h]
    rcases le_total |v 0| |v 2| with h' | h'
    · exact ⟨2, max_eq_right h'⟩
    · exact ⟨0, max_eq_left h'⟩
  · rw [max_eq_left h]
    rcases le_total |v 0| |v 1| with h' | h'
    · exact ⟨1, max_eq_right h'⟩
    · exact ⟨0, max_eq_left h'⟩

lemma N_nonneg (v : Fin 3 → ℤ) : 0 ≤ N v := le_trans (abs_nonneg _) (le_N v 0)

def u (g : G3) : Fin 3 → ℤ := fun k => (g : Matrix (Fin 3) (Fin 3) ℤ) 0 k

def w (g : G3) : Fin 3 → ℤ := fun k => ((g⁻¹ : G3) : Matrix (Fin 3) (Fin 3) ℤ) k 0

lemma uw_sum (g : G3) : u g 0 * w g 0 + u g 1 * w g 1 + u g 2 * w g 2 = 1 := by
  have h := congrArg (fun m : G3 => (m : Matrix (Fin 3) (Fin 3) ℤ) 0 0) (mul_inv_cancel g)
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_one,
    Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply_eq] at h
  exact h

lemma N_u_pos (g : G3) : 1 ≤ N (u g) := by
  by_contra hc
  have h0 : ∀ i, u g i = 0 := by
    intro i
    have h1 := le_N (u g) i
    have h2 := abs_nonneg (u g i)
    have h3 : |u g i| = 0 := by omega
    exact abs_eq_zero.mp h3
  have h := uw_sum g
  rw [h0 0, h0 1, h0 2] at h
  simp at h

lemma N_w_pos (g : G3) : 1 ≤ N (w g) := by
  by_contra hc
  have h0 : ∀ i, w g i = 0 := by
    intro i
    have h1 := le_N (w g) i
    have h2 := abs_nonneg (w g i)
    have h3 : |w g i| = 0 := by omega
    exact abs_eq_zero.mp h3
  have h := uw_sum g
  rw [h0 0, h0 1, h0 2] at h
  simp at h

def A (m : Matrix (Fin 3) (Fin 3) ℤ) : ℤ := ∑ i, ∑ j, |m i j|

lemma A_nonneg (m : Matrix (Fin 3) (Fin 3) ℤ) : 0 ≤ A m :=
  Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => abs_nonneg (m i j)))

lemma N_row (v : Fin 3 → ℤ) (m : Matrix (Fin 3) (Fin 3) ℤ) :
    N (fun k => ∑ j, v j * m j k) ≤ A m * N v := by
  apply N_le
  intro k
  calc |∑ j, v j * m j k| ≤ ∑ j, |v j * m j k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, N v * |m j k| := by
        apply Finset.sum_le_sum
        intro j _
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (le_N v j) (abs_nonneg _)
    _ = N v * ∑ j, |m j k| := by rw [Finset.mul_sum]
    _ ≤ N v * A m := by
        apply mul_le_mul_of_nonneg_left _ (N_nonneg v)
        apply Finset.sum_le_sum
        intro j _
        exact Finset.single_le_sum (f := fun i => |m j i|) (fun i _ => abs_nonneg _)
          (Finset.mem_univ k)
    _ = A m * N v := mul_comm _ _

lemma N_col (v : Fin 3 → ℤ) (m : Matrix (Fin 3) (Fin 3) ℤ) :
    N (fun k => ∑ j, m k j * v j) ≤ A m * N v := by
  apply N_le
  intro k
  calc |∑ j, m k j * v j| ≤ ∑ j, |m k j * v j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, |m k j| * N v := by
        apply Finset.sum_le_sum
        intro j _
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (le_N v j) (abs_nonneg _)
    _ = (∑ j, |m k j|) * N v := by rw [Finset.sum_mul]
    _ ≤ A m * N v := by
        apply mul_le_mul_of_nonneg_right _ (N_nonneg v)
        exact Finset.single_le_sum (f := fun i => ∑ j, |m i j|)
          (fun i _ => Finset.sum_nonneg (fun j _ => abs_nonneg _)) (Finset.mem_univ k)

lemma u_mul (g s : G3) :
    u (g * s) = fun k => ∑ j, u g j * (s : Matrix (Fin 3) (Fin 3) ℤ) j k := by
  funext k
  simp only [u, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply]

lemma w_mul (g s : G3) :
    w (g * s) = fun k => ∑ j, ((s⁻¹ : G3) : Matrix (Fin 3) (Fin 3) ℤ) k j * w g j := by
  funext k
  simp only [w, mul_inv_rev, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply]

def Lam (s : G3) : ℤ := 1 + A s + A (s⁻¹ : G3)

lemma Lam_inv (s : G3) : Lam s⁻¹ = Lam s := by
  unfold Lam
  rw [inv_inv]
  ring

lemma Nu_mul_le (g s : G3) : N (u (g * s)) ≤ Lam s * N (u g) := by
  rw [u_mul]
  have h1 := N_row (u g) s
  have h2 := N_nonneg (u g)
  have h3 := A_nonneg ((s⁻¹ : G3) : Matrix (Fin 3) (Fin 3) ℤ)
  unfold Lam
  nlinarith

lemma Nw_mul_le (g s : G3) : N (w (g * s)) ≤ Lam s * N (w g) := by
  rw [w_mul]
  have h1 := N_col (w g) ((s⁻¹ : G3) : Matrix (Fin 3) (Fin 3) ℤ)
  have h2 := N_nonneg (w g)
  have h3 := A_nonneg (s : Matrix (Fin 3) (Fin 3) ℤ)
  unfold Lam
  nlinarith

lemma Nu_le_mul (g s : G3) : N (u g) ≤ Lam s * N (u (g * s)) := by
  have h := Nu_mul_le (g * s) s⁻¹
  rw [mul_inv_cancel_right, Lam_inv] at h
  exact h

lemma Nw_le_mul (g s : G3) : N (w g) ≤ Lam s * N (w (g * s)) := by
  have h := Nw_mul_le (g * s) s⁻¹
  rw [mul_inv_cancel_right, Lam_inv] at h
  exact h

noncomputable def q (g : G3) : ℝ := Real.log (N (u g)) - Real.log (N (w g))

lemma log_ratio {x y L : ℝ} (hx : 0 < x) (hy : 0 < y) (h1 : x ≤ L * y) (h2 : y ≤ L * x) :
    |Real.log x - Real.log y| ≤ Real.log L := by
  have hL : 0 < L := by
    by_contra h
    have h' := not_lt.mp h
    nlinarith
  have e1 : Real.log x ≤ Real.log L + Real.log y := by
    rw [← Real.log_mul hL.ne' hy.ne']
    exact Real.log_le_log hx h1
  have e2 : Real.log y ≤ Real.log L + Real.log x := by
    rw [← Real.log_mul hL.ne' hx.ne']
    exact Real.log_le_log hy h2
  rw [abs_le]
  constructor <;> linarith

lemma q_lip (g s : G3) : |q (g * s) - q g| ≤ 2 * Real.log (Lam s) := by
  have hu1 := N_u_pos g
  have hu2 := N_u_pos (g * s)
  have hw1 := N_w_pos g
  have hw2 := N_w_pos (g * s)
  have a1 := Nu_mul_le g s
  have a2 := Nu_le_mul g s
  have b1 := Nw_mul_le g s
  have b2 := Nw_le_mul g s
  have ru := log_ratio (x := (N (u (g * s)) : ℝ)) (y := (N (u g) : ℝ)) (L := (Lam s : ℝ))
    (by exact_mod_cast (by omega : (0:ℤ) < N (u (g * s))))
    (by exact_mod_cast (by omega : (0:ℤ) < N (u g)))
    (by exact_mod_cast a1) (by exact_mod_cast a2)
  have rw' := log_ratio (x := (N (w (g * s)) : ℝ)) (y := (N (w g) : ℝ)) (L := (Lam s : ℝ))
    (by exact_mod_cast (by omega : (0:ℤ) < N (w (g * s))))
    (by exact_mod_cast (by omega : (0:ℤ) < N (w g)))
    (by exact_mod_cast b1) (by exact_mod_cast b2)
  obtain ⟨r1, r2⟩ := abs_le.mp ru
  obtain ⟨r3, r4⟩ := abs_le.mp rw'
  unfold q
  rw [abs_le]
  constructor <;> linarith

def Tr (i j : Fin 3) (c : ℤ) : G3 :=
  if h : i = j then 1 else ⟨Matrix.transvection i j c, Matrix.det_transvection_of_ne i j h c⟩

lemma coe_Tr {i j : Fin 3} (h : i ≠ j) (c : ℤ) :
    ((Tr i j c : G3) : Matrix (Fin 3) (Fin 3) ℤ) = Matrix.transvection i j c := by
  simp [Tr, h]

lemma Tr_inv {i j : Fin 3} (h : i ≠ j) (c : ℤ) : (Tr i j c)⁻¹ = Tr i j (-c) := by
  apply inv_eq_of_mul_eq_one_right
  ext a b
  rw [Matrix.SpecialLinearGroup.coe_mul, coe_Tr h, coe_Tr h,
    Matrix.transvection_mul_transvection_same _ _ h, add_neg_cancel, Matrix.transvection_zero,
    Matrix.SpecialLinearGroup.coe_one]


lemma cover3 (a b c k : Fin 3) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    k = a ∨ k = b ∨ k = c := by
  revert a b c k
  decide

lemma up_gain (g : G3) (a b c : Fin 3) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) (t : ℤ)
    (hua : N (u g) = |u g a|) (hw : 2 * |w g b - t * w g c| ≤ N (w g)) :
    9 * N (u g) ≤ N (u (g * (Tr b c t * Tr a b 10))) ∧
      N (w (g * (Tr b c t * Tr a b 10))) ≤ 6 * N (w g) := by
  constructor
  · have eub : u (g * (Tr b c t * Tr a b 10)) b = u g b + 10 * u g a := by
      simp only [u, Matrix.SpecialLinearGroup.coe_mul, coe_Tr hbc, coe_Tr hab,
        ← Matrix.mul_assoc, Matrix.mul_transvection_apply_same]
      rw [Matrix.mul_transvection_apply_of_ne _ _ _ _ hbc,
        Matrix.mul_transvection_apply_of_ne _ _ _ _ hac]
    have h1 := le_N (u (g * (Tr b c t * Tr a b 10))) b
    rw [eub] at h1
    have h2 := le_N (u g) b
    rw [hua] at h2 ⊢
    rcases abs_cases (u g a) with h3 | h3 <;> rcases abs_cases (u g b) with h4 | h4 <;>
      rcases abs_cases (u g b + 10 * u g a) with h5 | h5 <;> omega
  · have hwinv : ((g * (Tr b c t * Tr a b 10))⁻¹ : G3) = Tr a b (-10) * (Tr b c (-t) * g⁻¹) := by
      rw [mul_inv_rev, mul_inv_rev, Tr_inv hab, Tr_inv hbc, mul_assoc]
    have ew : ∀ k, w (g * (Tr b c t * Tr a b 10)) k =
        ((Matrix.transvection a b (-10) * (Matrix.transvection b c (-t) *
          ((g⁻¹ : G3) : Matrix (Fin 3) (Fin 3) ℤ)) : Matrix (Fin 3) (Fin 3) ℤ)) k 0 := by
      intro k
      simp only [w, hwinv, Matrix.SpecialLinearGroup.coe_mul, coe_Tr hab, coe_Tr hbc]
    have ewa : w (g * (Tr b c t * Tr a b 10)) a = w g a - 10 * (w g b - t * w g c) := by
      rw [ew, Matrix.transvection_mul_apply_same, Matrix.transvection_mul_apply_of_ne _ _ _ _ hab,
        Matrix.transvection_mul_apply_same]
      simp only [w]
      ring
    have ewb : w (g * (Tr b c t * Tr a b 10)) b = w g b - t * w g c := by
      rw [ew, Matrix.transvection_mul_apply_of_ne _ _ _ _ hab.symm,
        Matrix.transvection_mul_apply_same]
      simp only [w]
      ring
    have ewc : w (g * (Tr b c t * Tr a b 10)) c = w g c := by
      rw [ew, Matrix.transvection_mul_apply_of_ne _ _ _ _ hac.symm,
        Matrix.transvection_mul_apply_of_ne _ _ _ _ hbc.symm]
      rfl
    have la := le_N (w g) a
    have lc := le_N (w g) c
    generalize w g b - t * w g c = y at hw ewa ewb
    apply N_le
    intro k
    rcases cover3 a b c k hab hbc hac with rfl | rfl | rfl
    · rw [ewa]
      rcases abs_cases (w g k) with h3 | h3 <;> rcases abs_cases y with h4 | h4 <;>
        rcases abs_cases (w g k - 10 * y) with h5 | h5 <;> omega
    · rw [ewb]
      have := abs_nonneg y
      omega
    · rw [ewc]
      have := N_nonneg (w g)
      omega

lemma down_gain (g : G3) (a b c : Fin 3) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) (t : ℤ)
    (hwa : N (w g) = |w g a|) (hu : 2 * |u g b - t * u g c| ≤ N (u g)) :
    9 * N (w g) ≤ N (w (g * (Tr c b (-t) * Tr b a (-10)))) ∧
      N (u (g * (Tr c b (-t) * Tr b a (-10)))) ≤ 6 * N (u g) := by
  constructor
  · have hwinv : ((g * (Tr c b (-t) * Tr b a (-10)))⁻¹ : G3) = Tr b a 10 * (Tr c b t * g⁻¹) := by
      rw [mul_inv_rev, mul_inv_rev, Tr_inv hab.symm, Tr_inv hbc.symm, neg_neg, neg_neg, mul_assoc]
    have ewb : w (g * (Tr c b (-t) * Tr b a (-10))) b = w g b + 10 * w g a := by
      simp only [w, hwinv, Matrix.SpecialLinearGroup.coe_mul, coe_Tr hab.symm, coe_Tr hbc.symm]
      rw [Matrix.transvection_mul_apply_same, Matrix.transvection_mul_apply_of_ne _ _ _ _ hbc,
        Matrix.transvection_mul_apply_of_ne _ _ _ _ hac]
    have h1 := le_N (w (g * (Tr c b (-t) * Tr b a (-10)))) b
    rw [ewb] at h1
    have h2 := le_N (w g) b
    rw [hwa] at h2 ⊢
    rcases abs_cases (w g a) with h3 | h3 <;> rcases abs_cases (w g b) with h4 | h4 <;>
      rcases abs_cases (w g b + 10 * w g a) with h5 | h5 <;> omega
  · have eu : ∀ k, u (g * (Tr c b (-t) * Tr b a (-10))) k =
        (((g : Matrix (Fin 3) (Fin 3) ℤ) * Matrix.transvection c b (-t) *
          Matrix.transvection b a (-10) : Matrix (Fin 3) (Fin 3) ℤ)) 0 k := by
      intro k
      simp only [u, Matrix.SpecialLinearGroup.coe_mul, coe_Tr hab.symm, coe_Tr hbc.symm,
        ← Matrix.mul_assoc]
    have eua : u (g * (Tr c b (-t) * Tr b a (-10))) a = u g a - 10 * (u g b - t * u g c) := by
      rw [eu, Matrix.mul_transvection_apply_same, Matrix.mul_transvection_apply_of_ne _ _ _ _ hab,
        Matrix.mul_transvection_apply_same]
      simp only [u]
      ring
    have eub : u (g * (Tr c b (-t) * Tr b a (-10))) b = u g b - t * u g c := by
      rw [eu, Matrix.mul_transvection_apply_of_ne _ _ _ _ hab.symm,
        Matrix.mul_transvection_apply_same]
      simp only [u]
      ring
    have euc : u (g * (Tr c b (-t) * Tr b a (-10))) c = u g c := by
      rw [eu, Matrix.mul_transvection_apply_of_ne _ _ _ _ hac.symm,
        Matrix.mul_transvection_apply_of_ne _ _ _ _ hbc.symm]
      rfl
    have la := le_N (u g) a
    have lc := le_N (u g) c
    generalize u g b - t * u g c = y at hu eua eub
    apply N_le
    intro k
    rcases cover3 a b c k hab hbc hac with rfl | rfl | rfl
    · rw [eua]
      rcases abs_cases (u g k) with h3 | h3 <;> rcases abs_cases y with h4 | h4 <;>
        rcases abs_cases (u g k - 10 * y) with h5 | h5 <;> omega
    · rw [eub]
      have := abs_nonneg y
      omega
    · rw [euc]
      have := N_nonneg (u g)
      omega

noncomputable def dl : ℝ := Real.log 9 - Real.log 6

lemma dl_pos : 0 < dl := by
  unfold dl
  have := Real.log_lt_log (by norm_num : (0:ℝ) < 6) (by norm_num : (6:ℝ) < 9)
  linarith

lemma q_gain (g s : G3) (h1 : 9 * N (u g) ≤ N (u (g * s))) (h2 : N (w (g * s)) ≤ 6 * N (w g)) :
    q g + dl ≤ q (g * s) := by
  have p1 : (0:ℝ) < N (u g) := by exact_mod_cast (by linarith [N_u_pos g] : (0:ℤ) < N (u g))
  have p2 : (0:ℝ) < N (w g) := by exact_mod_cast (by linarith [N_w_pos g] : (0:ℤ) < N (w g))
  have p3 : (0:ℝ) < N (w (g * s)) := by
    exact_mod_cast (by linarith [N_w_pos (g * s)] : (0:ℤ) < N (w (g * s)))
  have e1 : Real.log 9 + Real.log (N (u g)) ≤ Real.log (N (u (g * s))) := by
    rw [← Real.log_mul (by norm_num) p1.ne']
    exact Real.log_le_log (mul_pos (by norm_num) p1) (by exact_mod_cast h1)
  have e2 : Real.log (N (w (g * s))) ≤ Real.log 6 + Real.log (N (w g)) := by
    rw [← Real.log_mul (by norm_num) p2.ne']
    exact Real.log_le_log p3 (by exact_mod_cast h2)
  unfold q dl
  linarith

lemma q_loss (g s : G3) (h1 : 9 * N (w g) ≤ N (w (g * s))) (h2 : N (u (g * s)) ≤ 6 * N (u g)) :
    q (g * s) + dl ≤ q g := by
  have p1 : (0:ℝ) < N (w g) := by exact_mod_cast (by linarith [N_w_pos g] : (0:ℤ) < N (w g))
  have p2 : (0:ℝ) < N (u g) := by exact_mod_cast (by linarith [N_u_pos g] : (0:ℤ) < N (u g))
  have p3 : (0:ℝ) < N (u (g * s)) := by
    exact_mod_cast (by linarith [N_u_pos (g * s)] : (0:ℤ) < N (u (g * s)))
  have e1 : Real.log 9 + Real.log (N (w g)) ≤ Real.log (N (w (g * s))) := by
    rw [← Real.log_mul (by norm_num) p1.ne']
    exact Real.log_le_log (mul_pos (by norm_num) p1) (by exact_mod_cast h1)
  have e2 : Real.log (N (u (g * s))) ≤ Real.log 6 + Real.log (N (u g)) := by
    rw [← Real.log_mul (by norm_num) p2.ne']
    exact Real.log_le_log p3 (by exact_mod_cast h2)
  unfold q dl
  linarith

lemma key (y z M : ℤ) (hy : |y| ≤ M) (hz : |z| ≤ M) :
    2 * |y| ≤ M ∨ 2 * |z| ≤ M ∨ 2 * |y - z| ≤ M ∨ 2 * |y + z| ≤ M := by
  rcases abs_cases y with h1 | h1 <;> rcases abs_cases z with h2 | h2 <;>
    rcases abs_cases (y - z) with h3 | h3 <;> rcases abs_cases (y + z) with h4 | h4 <;> omega

def tv (t : Fin 3) : ℤ := ((t : ℕ) : ℤ) - 1

def upM (i : Fin 3 × Bool × Fin 3) : G3 :=
  if i.2.1 then Tr (i.1 + 2) (i.1 + 1) (tv i.2.2) * Tr i.1 (i.1 + 2) 10
  else Tr (i.1 + 1) (i.1 + 2) (tv i.2.2) * Tr i.1 (i.1 + 1) 10

def downM (i : Fin 3 × Bool × Fin 3) : G3 :=
  if i.2.1 then Tr (i.1 + 1) (i.1 + 2) (-tv i.2.2) * Tr (i.1 + 2) i.1 (-10)
  else Tr (i.1 + 2) (i.1 + 1) (-tv i.2.2) * Tr (i.1 + 1) i.1 (-10)

lemma exists_up (g : G3) : ∃ i, q g + dl ≤ q (g * upM i) := by
  obtain ⟨a, ha⟩ := exists_N_eq (u g)
  have h1 : a ≠ a + 1 := by fin_cases a <;> decide
  have h2 : a + 1 ≠ a + 2 := by fin_cases a <;> decide
  have h3 : a ≠ a + 2 := by fin_cases a <;> decide
  rcases key (w g (a + 1)) (w g (a + 2)) (N (w g)) (le_N _ _) (le_N _ _) with k | k | k | k
  · refine ⟨(a, false, 1), ?_⟩
    have := up_gain g a (a + 1) (a + 2) h1 h2 h3 0 ha (by simpa using k)
    exact q_gain _ _ this.1 this.2
  · refine ⟨(a, true, 1), ?_⟩
    have := up_gain g a (a + 2) (a + 1) h3 h2.symm h1 0 ha (by simpa using k)
    exact q_gain _ _ this.1 this.2
  · refine ⟨(a, false, 2), ?_⟩
    have := up_gain g a (a + 1) (a + 2) h1 h2 h3 1 ha (by simpa using k)
    exact q_gain _ _ this.1 this.2
  · refine ⟨(a, false, 0), ?_⟩
    have := up_gain g a (a + 1) (a + 2) h1 h2 h3 (-1) ha (by simpa using k)
    exact q_gain _ _ this.1 this.2

lemma exists_down (g : G3) : ∃ i, q (g * downM i) + dl ≤ q g := by
  obtain ⟨a, ha⟩ := exists_N_eq (w g)
  have h1 : a ≠ a + 1 := by fin_cases a <;> decide
  have h2 : a + 1 ≠ a + 2 := by fin_cases a <;> decide
  have h3 : a ≠ a + 2 := by fin_cases a <;> decide
  rcases key (u g (a + 1)) (u g (a + 2)) (N (u g)) (le_N _ _) (le_N _ _) with k | k | k | k
  · refine ⟨(a, false, 1), ?_⟩
    have := down_gain g a (a + 1) (a + 2) h1 h2 h3 0 ha (by simpa using k)
    exact q_loss _ _ this.1 this.2
  · refine ⟨(a, true, 1), ?_⟩
    have := down_gain g a (a + 2) (a + 1) h3 h2.symm h1 0 ha (by simpa using k)
    exact q_loss _ _ this.1 this.2
  · refine ⟨(a, false, 2), ?_⟩
    have := down_gain g a (a + 1) (a + 2) h1 h2 h3 1 ha (by simpa using k)
    exact q_loss _ _ this.1 this.2
  · refine ⟨(a, false, 0), ?_⟩
    have := down_gain g a (a + 1) (a + 2) h1 h2 h3 (-1) ha (by simpa using k)
    exact q_loss _ _ this.1 this.2

def chainz (st : G3 → G3) (x : G3) (k : ℕ) : G3 := (fun g => g * st g)^[k] x

lemma chainz_succ (st : G3 → G3) (x : G3) (k : ℕ) :
    chainz st x (k + 1) = chainz st x k * st (chainz st x k) := by
  unfold chainz
  rw [Function.iterate_succ_apply']

lemma chain_dist [MetricSpace G3] (hinv : ∀ g x y : G3, dist (g * x) (g * y) = dist x y)
    (st : G3 → G3) (D : ℝ) (hD : ∀ g, dist 1 (st g) ≤ D) (x : G3) (k : ℕ) :
    dist x (chainz st x k) ≤ k * D := by
  induction k with
  | zero => simp [chainz]
  | succ k ih =>
    rw [chainz_succ]
    have h2 : dist (chainz st x k) (chainz st x k * st (chainz st x k)) =
        dist 1 (st (chainz st x k)) := by
      rw [← hinv (chainz st x k) 1, mul_one]
    have h3 := dist_triangle x (chainz st x k) (chainz st x k * st (chainz st x k))
    have h4 := hD (chainz st x k)
    push_cast
    linarith

lemma chain_real (f : ℕ → ℝ) (dl L R y : ℝ) (hdl : 0 < dl)
    (hinc : ∀ k, f k + dl ≤ f (k + 1)) (hjump : ∀ k, f (k + 1) ≤ f k + L)
    (hy0 : f 0 ≤ y) (hyR : y < f 0 + R) :
    ∃ k, k ≤ ⌈R / dl⌉₊ ∧ |y - f k| ≤ |L| := by
  have hgrow : ∀ k : ℕ, f 0 + k * dl ≤ f k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      push_cast
      linarith [hinc k]
  have hm : y ≤ f ⌈R / dl⌉₊ := by
    have h1 := Nat.le_ceil (R / dl)
    have h2 : R / dl * dl = R := div_mul_cancel₀ R hdl.ne'
    have h3 : R / dl * dl ≤ (⌈R / dl⌉₊ : ℝ) * dl := mul_le_mul_of_nonneg_right h1 hdl.le
    linarith [hgrow ⌈R / dl⌉₊]
  have hex : ∃ k, y ≤ f k := ⟨_, hm⟩
  classical
  obtain ⟨k0, hk0, hmin⟩ : ∃ k0, y ≤ f k0 ∧ ∀ j < k0, ¬ y ≤ f j :=
    ⟨Nat.find hex, Nat.find_spec hex, fun j hj => Nat.find_min hex hj⟩
  have hle : k0 ≤ ⌈R / dl⌉₊ := by
    by_contra h
    exact hmin _ (not_le.mp h) hm
  refine ⟨k0, hle, ?_⟩
  have hL := le_abs_self L
  have hL0 := abs_nonneg L
  cases k0 with
  | zero =>
    rw [abs_le]
    constructor <;> linarith
  | succ j =>
    have h1 := not_le.mp (hmin j (Nat.lt_succ_self j))
    have h2 := hjump j
    rw [abs_le]
    constructor <;> linarith

theorem main_aux :
    ∀ d : MetricSpace (Matrix.SpecialLinearGroup (Fin 3) ℤ),
    (∀ g x y : Matrix.SpecialLinearGroup (Fin 3) ℤ,
      d.dist (g * x) (g * y) = d.dist x y) →
    (∀ r : ℝ,
      Set.Finite {g : Matrix.SpecialLinearGroup (Fin 3) ℤ | d.dist 1 g ≤ r}) →
    ∃ q : Matrix.SpecialLinearGroup (Fin 3) ℤ → ℝ, ∃ K : ℝ, 0 < K ∧
      ∀ R : ℝ, 0 < R → ∃ S : ℝ, 0 < S ∧
        ∀ x : Matrix.SpecialLinearGroup (Fin 3) ℤ,
          (∀ z : Matrix.SpecialLinearGroup (Fin 3) ℤ,
            d.dist x z < R → |q z - q x| < S) ∧
          (∀ y : ℝ, |y - q x| < R →
            ∃ z : Matrix.SpecialLinearGroup (Fin 3) ℤ,
              d.dist x z < S ∧ |y - q z| < K) := by
  intro d hinv hfin
  letI := d
  choose iu hiu using exists_up
  choose idn hid using exists_down
  obtain ⟨L, hL⟩ := (Set.finite_range (fun i : Fin 3 × Bool × Fin 3 =>
    max (2 * Real.log (Lam (upM i))) (2 * Real.log (Lam (downM i))))).bddAbove
  obtain ⟨D, hD⟩ := (Set.finite_range (fun i : Fin 3 × Bool × Fin 3 =>
    max (dist 1 (upM i)) (dist 1 (downM i)))).bddAbove
  have hLu : ∀ i, 2 * Real.log (Lam (upM i)) ≤ L :=
    fun i => le_trans (le_max_left _ _) (hL ⟨i, rfl⟩)
  have hLd : ∀ i, 2 * Real.log (Lam (downM i)) ≤ L :=
    fun i => le_trans (le_max_right _ _) (hL ⟨i, rfl⟩)
  have hDu : ∀ i, dist 1 (upM i) ≤ D := fun i => le_trans (le_max_left _ _) (hD ⟨i, rfl⟩)
  have hDd : ∀ i, dist 1 (downM i) ≤ D := fun i => le_trans (le_max_right _ _) (hD ⟨i, rfl⟩)
  have hD0 : 0 ≤ D := le_trans dist_nonneg (hDu (0, false, 0))
  have hinv' : ∀ g x y : G3, dist (g * x) (g * y) = dist x y := hinv
  refine ⟨q, |L| + 1, by positivity, ?_⟩
  intro R hR
  obtain ⟨M, hM⟩ := ((hfin R).image (fun s => 2 * Real.log (Lam s))).bddAbove
  have hmD : 0 ≤ (⌈R / dl⌉₊ : ℝ) * D := mul_nonneg (Nat.cast_nonneg _) hD0
  refine ⟨max M ((⌈R / dl⌉₊ : ℝ) * D) + 1, ?_, ?_⟩
  · have := le_max_right M ((⌈R / dl⌉₊ : ℝ) * D)
    linarith
  intro x
  constructor
  · intro z hz
    have hs : dist 1 (x⁻¹ * z) ≤ R := by
      have h := hinv' x⁻¹ x z
      rw [inv_mul_cancel] at h
      rw [h]
      exact hz.le
    have hb : 2 * Real.log (Lam (x⁻¹ * z)) ≤ M := hM ⟨x⁻¹ * z, hs, rfl⟩
    have hl := q_lip x (x⁻¹ * z)
    rw [mul_inv_cancel_left] at hl
    have := le_max_left M ((⌈R / dl⌉₊ : ℝ) * D)
    linarith
  · intro y hy
    obtain ⟨hy1, hy2⟩ := abs_lt.mp hy
    rcases le_or_gt (q x) y with hxy | hxy
    · obtain ⟨k, hk, hk2⟩ := chain_real (fun k => q (chainz (fun g => upM (iu g)) x k)) dl L R y
        dl_pos
        (fun k => by
          show q (chainz (fun g => upM (iu g)) x k) + dl ≤
            q (chainz (fun g => upM (iu g)) x (k + 1))
          rw [chainz_succ]
          exact hiu _)
        (fun k => by
          show q (chainz (fun g => upM (iu g)) x (k + 1)) ≤
            q (chainz (fun g => upM (iu g)) x k) + L
          rw [chainz_succ]
          have h1 := q_lip (chainz (fun g => upM (iu g)) x k)
            (upM (iu (chainz (fun g => upM (iu g)) x k)))
          have h2 := hLu (iu (chainz (fun g => upM (iu g)) x k))
          have h3 := (abs_le.mp h1).2
          linarith)
        hxy (by show y < q x + R; linarith)
      refine ⟨chainz (fun g => upM (iu g)) x k, ?_, lt_of_le_of_lt hk2 (lt_add_one _)⟩
      have h1 := chain_dist hinv' (fun g => upM (iu g)) D (fun g => hDu _) x k
      have h2 : (k : ℝ) * D ≤ (⌈R / dl⌉₊ : ℝ) * D :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hD0
      have := le_max_right M ((⌈R / dl⌉₊ : ℝ) * D)
      show dist x (chainz (fun g => upM (iu g)) x k) < _
      linarith
    · obtain ⟨k, hk, hk2⟩ := chain_real (fun k => -q (chainz (fun g => downM (idn g)) x k)) dl L R
        (-y) dl_pos
        (fun k => by
          show -q (chainz (fun g => downM (idn g)) x k) + dl ≤
            -q (chainz (fun g => downM (idn g)) x (k + 1))
          rw [chainz_succ]
          have := hid (chainz (fun g => downM (idn g)) x k)
          linarith)
        (fun k => by
          show -q (chainz (fun g => downM (idn g)) x (k + 1)) ≤
            -q (chainz (fun g => downM (idn g)) x k) + L
          rw [chainz_succ]
          have h1 := q_lip (chainz (fun g => downM (idn g)) x k)
            (downM (idn (chainz (fun g => downM (idn g)) x k)))
          have h2 := hLd (idn (chainz (fun g => downM (idn g)) x k))
          have h3 := (abs_le.mp h1).1
          linarith)
        (by show -q x ≤ -y; linarith) (by show -y < -q x + R; linarith)
      have hk3 : |-y - -q (chainz (fun g => downM (idn g)) x k)| ≤ |L| := hk2
      rw [show -y - -q (chainz (fun g => downM (idn g)) x k) =
        q (chainz (fun g => downM (idn g)) x k) - y by ring, abs_sub_comm] at hk3
      refine ⟨chainz (fun g => downM (idn g)) x k, ?_, lt_of_le_of_lt hk3 (lt_add_one _)⟩
      have h1 := chain_dist hinv' (fun g => downM (idn g)) D (fun g => hDd _) x k
      have h2 : (k : ℝ) * D ≤ (⌈R / dl⌉₊ : ℝ) * D :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hD0
      have := le_max_right M ((⌈R / dl⌉₊ : ℝ) * D)
      show dist x (chainz (fun g => downM (idn g)) x k) < _
      linarith


end OMA.S_mo_403988

theorem OMA.solution : type_of% @OMA.S_mo_403988.main := @OMA.S_mo_403988.main_aux
