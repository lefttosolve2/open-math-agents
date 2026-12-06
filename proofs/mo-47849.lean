import OMAStatements.S_mo_47849

/-!
Disproof: for the tilted quadratic f(x,y) = -(4(x-3)^2 - 2(x-3)(y-5/2) + (y-5/2)^2) on [0,5]^2 the
ascent walk runs through a 10-step cycle containing (3,1) and (3,4), which is no 1 x 1 cell cycle.
Joint work of MELBKIMT and Claude.
-/

namespace OMA.P_mo_47849

open OMA.S_mo_47849

noncomputable def F (q : ℝ × ℝ) : ℝ :=
  -(4 * (q.1 - 3) ^ 2 - 2 * (q.1 - 3) * (q.2 - 5 / 2) + (q.2 - 5 / 2) ^ 2)

def cyc : ℕ → (ℤ × ℤ) × (ℤ × ℤ)
  | 0 => ((3, 2), (3, 3))
  | 1 => ((3, 3), (3, 4))
  | 2 => ((3, 4), (4, 4))
  | 3 => ((4, 4), (4, 3))
  | 4 => ((4, 3), (3, 3))
  | 5 => ((3, 3), (3, 2))
  | 6 => ((3, 2), (3, 1))
  | 7 => ((3, 1), (2, 1))
  | 8 => ((2, 1), (2, 2))
  | _ => ((2, 2), (3, 2))

def W (k : ℕ) : (ℤ × ℤ) × (ℤ × ℤ) := cyc (k % 10)

lemma Q_pos (u v : ℝ) (h : u ≠ 0 ∨ v ≠ 0) : 0 < 4 * u ^ 2 - 2 * u * v + v ^ 2 := by
  rcases h with h | h
  · have := sq_pos_of_ne_zero h
    nlinarith [sq_nonneg (u - v)]
  · by_cases hu : u = 0
    · subst hu
      have := sq_pos_of_ne_zero h
      nlinarith
    · have := sq_pos_of_ne_zero hu
      nlinarith [sq_nonneg (u - v)]

lemma F_toR (x y : ℤ) : F (toR (x, y)) =
    -(4 * ((x : ℝ) - 3) ^ 2 - 2 * ((x : ℝ) - 3) * ((y : ℝ) - 5 / 2) + ((y : ℝ) - 5 / 2) ^ 2) :=
  rfl

lemma F_cont : Continuous F := by
  unfold F; fun_prop

lemma F_diff : Differentiable ℝ F := by
  unfold F; fun_prop

lemma F_max : ∀ q : ℝ × ℝ, q ≠ ((3 : ℝ), (5 / 2 : ℝ)) → F q < F ((3 : ℝ), (5 / 2 : ℝ)) := by
  intro q hq
  have h : q.1 - 3 ≠ 0 ∨ q.2 - 5 / 2 ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hq
    ext
    · simp only; linarith [hcon.1]
    · simp only; linarith [hcon.2]
  have := Q_pos _ _ h
  simp only [F]
  norm_num
  linarith

lemma line_deriv (q : ℝ × ℝ) :
    HasDerivAt (fun t : ℝ => F (q + t • (q - ((3 : ℝ), (5 / 2 : ℝ)))))
      (-2 * (4 * (q.1 - 3) ^ 2 - 2 * (q.1 - 3) * (q.2 - 5 / 2) + (q.2 - 5 / 2) ^ 2)) 0 := by
  set Q := 4 * (q.1 - 3) ^ 2 - 2 * (q.1 - 3) * (q.2 - 5 / 2) + (q.2 - 5 / 2) ^ 2 with hQ
  have hfun : (fun t : ℝ => F (q + t • (q - ((3 : ℝ), (5 / 2 : ℝ))))) =
      fun t : ℝ => -((1 + t) ^ 2 * Q) := by
    funext t
    simp only [F, hQ, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub,
      Prod.snd_sub, smul_eq_mul]
    ring
  rw [hfun]
  have h1 : HasDerivAt (fun t : ℝ => 1 + t) 1 0 := (hasDerivAt_id 0).const_add 1
  have h2 := ((h1.fun_pow 2).mul_const Q).fun_neg
  exact h2.congr_deriv (by norm_num)

lemma F_grad : ∀ q : ℝ × ℝ, q ≠ ((3 : ℝ), (5 / 2 : ℝ)) → fderiv ℝ F q ≠ 0 := by
  intro q hq h0
  have h : q.1 - 3 ≠ 0 ∨ q.2 - 5 / 2 ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hq
    ext
    · simp only; linarith [hcon.1]
    · simp only; linarith [hcon.2]
  have hQ := Q_pos _ _ h
  have hl : HasDerivAt (fun t : ℝ => q + t • (q - ((3 : ℝ), (5 / 2 : ℝ))))
      ((1 : ℝ) • (q - ((3 : ℝ), (5 / 2 : ℝ)))) 0 :=
    ((hasDerivAt_id (0 : ℝ)).smul_const (q - ((3 : ℝ), (5 / 2 : ℝ)))).const_add q
  have hF : HasFDerivAt F (fderiv ℝ F q) (q + (0 : ℝ) • (q - ((3 : ℝ), (5 / 2 : ℝ)))) := by
    simpa using (F_diff q).hasFDerivAt
  have hc := hF.comp_hasDerivAt (0 : ℝ) hl
  have hu := hc.unique (line_deriv q)
  rw [h0] at hu
  simp at hu
  linarith

lemma F_conv : ∀ c : ℝ, StrictConvex ℝ {q : ℝ × ℝ | c ≤ F q} := by
  intro c x hx y hy hxy a b ha hb hab
  have hopen : IsOpen {q : ℝ × ℝ | c < F q} := isOpen_lt continuous_const F_cont
  apply interior_maximal (fun q (hq : c < F q) => le_of_lt hq) hopen
  show c < F (a • x + b • y)
  have hx' : c ≤ F x := hx
  have hy' : c ≤ F y := hy
  have hxy' : x.1 - y.1 ≠ 0 ∨ x.2 - y.2 ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hxy
    ext
    · linarith [hcon.1]
    · linarith [hcon.2]
  have hQ := Q_pos _ _ hxy'
  have key : F (a • x + b • y) = a * F x + b * F y +
      a * b * (4 * (x.1 - y.1) ^ 2 - 2 * (x.1 - y.1) * (x.2 - y.2) + (x.2 - y.2) ^ 2) := by
    have hb' : b = 1 - a := by linarith
    subst hb'
    simp only [F, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  rw [key]
  have h1 : a * c ≤ a * F x := mul_le_mul_of_nonneg_left hx' ha.le
  have h2 : b * c ≤ b * F y := mul_le_mul_of_nonneg_left hy' hb.le
  have h3 : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
  have h4 := mul_pos (mul_pos ha hb) hQ
  linarith

lemma W_step : ∀ k, IsStep 5 F (W k) (W (k + 1)) := by
  intro k
  have hk : k % 10 < 10 := Nat.mod_lt _ (by norm_num)
  have h1 : (k + 1) % 10 = (k % 10 + 1) % 10 := by omega
  unfold W
  rw [h1]
  generalize k % 10 = r at hk ⊢
  interval_cases r <;>
  · simp only [cyc, IsStep, dirs, inBox, List.mem_cons, List.mem_singleton,
      List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Prod.mk_add_mk, Prod.mk_sub_mk,
      ne_eq, Prod.mk.injEq]
    norm_num [F_toR, cwRank]

end OMA.P_mo_47849

open OMA.S_mo_47849 OMA.P_mo_47849 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_47849.main) := by
  intro h
  have hm : (0 : ℝ) < ((3 : ℝ), (5 / 2 : ℝ)).1 ∧ ((3 : ℝ), (5 / 2 : ℝ)).1 < ((5 : ℕ) : ℝ) ∧
      (0 : ℝ) < ((3 : ℝ), (5 / 2 : ℝ)).2 ∧ ((3 : ℝ), (5 / 2 : ℝ)).2 < ((5 : ℕ) : ℝ) := by
    norm_num
  have hW0 : (W 0).2 - (W 0).1 ∈ dirs := by decide
  have hper : W (0 + 10) = W 0 := rfl
  obtain ⟨i, j, hset, -⟩ := h 5 F ((3 : ℝ), (5 / 2 : ℝ)) hm F_max F_diff F_grad F_conv W hW0
    W_step 0 10 (by norm_num) hper
  have h1 : ((3 : ℤ), (1 : ℤ)) ∈ {x | ∃ k, 0 ≤ k ∧ x = (W k).2} := ⟨6, by norm_num, rfl⟩
  have h2 : ((3 : ℤ), (4 : ℤ)) ∈ {x | ∃ k, 0 ≤ k ∧ x = (W k).2} := ⟨1, by norm_num, rfl⟩
  rw [hset] at h1 h2
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at h1 h2
  omega
