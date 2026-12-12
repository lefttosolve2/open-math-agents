import OMAStatements.S_mo_401060

namespace OMA.S_mo_401060

noncomputable def weight : ℕ → ℕ → ℝ
  | 0, _ => 1
  | d + 1, n => weight d n * Real.sqrt ((n : ℝ) + d + 1)

def Diagonals (T : Coeff) : Prop := ∀ d : ℕ,
  (∃ p : Polynomial ℂ, ∀ n : ℕ, T n (n + d) = (weight d n : ℂ) * p.eval (n : ℂ)) ∧
  (∃ p : Polynomial ℂ, ∀ n : ℕ, T (n + d) n = (weight d n : ℂ) * p.eval (n : ℂ))

section
private theorem diag_sqrt_sq (x : ℝ) (hx : 0 ≤ x) :
    (Real.sqrt x : ℂ) * (Real.sqrt x : ℂ) = (x : ℂ) := by
  exact_mod_cast (show Real.sqrt x * Real.sqrt x = x by
    rw [← pow_two, Real.sq_sqrt hx])

private theorem diag_weight_step (d n : ℕ) :
    weight (d + 1) n = Real.sqrt ((n : ℝ) + 1) * weight d (n + 1) := by
  induction d with
  | zero => simp [weight]
  | succ d ih =>
      change weight (d + 1) n * Real.sqrt ((n : ℝ) + (d + 1 : ℕ) + 1) =
        Real.sqrt ((n : ℝ) + 1) *
          (weight d (n + 1) * Real.sqrt (((n + 1 : ℕ) : ℝ) + d + 1))
      rw [ih]
      push_cast
      rw [show (n : ℝ) + (d + 1) + 1 = (n + 1) + d + 1 by ring, mul_assoc]

private theorem diag_raise {T : Coeff} (h : Diagonals T) :
    Diagonals (raiseOp T) := by
  have hlow (d : ℕ) :
      ∃ p : Polynomial ℂ, ∀ n : ℕ,
        raiseOp T (n + d) n = (weight d n : ℂ) * p.eval (n : ℂ) := by
    obtain ⟨p, hp⟩ := (h (d + 1)).2
    refine ⟨Polynomial.X * p.comp (Polynomial.X - 1), ?_⟩
    intro n
    cases n with
    | zero => simp [raiseOp]
    | succ n =>
      simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_comp,
        Polynomial.eval_sub, Polynomial.eval_one]
      push_cast
      have hn : (n : ℂ) + 1 - 1 = n := by ring
      rw [hn]
      change (Real.sqrt ((n : ℝ) + 1) : ℂ) * T (n + 1 + d) n =
        (weight d (n + 1) : ℂ) * (((n : ℂ) + 1) * p.eval (n : ℂ))
      rw [show n + 1 + d = n + (d + 1) by omega, hp, diag_weight_step]
      push_cast
      calc
        _ = (weight d (n + 1) : ℂ) *
            ((Real.sqrt ((n : ℝ) + 1) : ℂ) * (Real.sqrt ((n : ℝ) + 1) : ℂ)) *
              p.eval (n : ℂ) := by ring
        _ = _ := by
          rw [diag_sqrt_sq _ (by positivity : 0 ≤ (n : ℝ) + 1)]
          push_cast
          ring
  intro d
  refine ⟨?_, hlow d⟩
  cases d with
  | zero => simpa using hlow 0
  | succ d =>
    obtain ⟨p, hp⟩ := (h d).1
    refine ⟨p, fun n => ?_⟩
    change (Real.sqrt (((n + d : ℕ) : ℝ) + 1) : ℂ) * T n (n + d) =
      (weight d n * Real.sqrt ((n : ℝ) + d + 1) : ℝ) * p.eval (n : ℂ)
    rw [hp]
    push_cast
    ring

private theorem diag_lower {T : Coeff} (h : Diagonals T) :
    Diagonals (lowerOp T) := by
  have hupp (d : ℕ) :
      ∃ p : Polynomial ℂ, ∀ n : ℕ,
        lowerOp T n (n + d) = (weight d n : ℂ) * p.eval (n : ℂ) := by
    obtain ⟨p, hp⟩ := (h (d + 1)).1
    refine ⟨(Polynomial.X + Polynomial.C ((d : ℂ) + 1)) * p, fun n => ?_⟩
    change (Real.sqrt (((n + d : ℕ) : ℝ) + 1) : ℂ) * T n (n + d + 1) =
      (weight d n : ℂ) * (((Polynomial.X + Polynomial.C ((d : ℂ) + 1)) * p).eval n)
    rw [show n + d + 1 = n + (d + 1) by omega, hp]
    simp only [weight, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_add,
      Polynomial.eval_C, Nat.cast_add]
    push_cast
    calc
      _ = (weight d n : ℂ) *
          ((Real.sqrt ((n : ℝ) + d + 1) : ℂ) * (Real.sqrt ((n : ℝ) + d + 1) : ℂ)) *
            p.eval (n : ℂ) := by ring
      _ = _ := by
        rw [diag_sqrt_sq _ (by positivity : 0 ≤ (n : ℝ) + d + 1)]
        push_cast
        ring
  intro d
  refine ⟨hupp d, ?_⟩
  cases d with
  | zero => simpa using hupp 0
  | succ d =>
    obtain ⟨p, hp⟩ := (h d).2
    refine ⟨p.comp (Polynomial.X + 1), fun n => ?_⟩
    change (Real.sqrt ((n : ℝ) + 1) : ℂ) * T (n + (d + 1)) (n + 1) =
      (weight (d + 1) n : ℂ) * (p.comp (Polynomial.X + 1)).eval (n : ℂ)
    rw [show n + (d + 1) = (n + 1) + d by omega, hp, diag_weight_step]
    simp
    ring

theorem generated_diagonals {T : Coeff} (h : Generated T) : Diagonals T := by
  induction h with
  | one =>
    intro d
    cases d with
    | zero =>
      exact ⟨⟨1, by simp [unitMatrix, weight]⟩, ⟨1, by simp [unitMatrix, weight]⟩⟩
    | succ d =>
      refine ⟨⟨0, fun n => ?_⟩, ⟨0, fun n => ?_⟩⟩
      · simp [unitMatrix]
      · simp [unitMatrix]
  | raise _ ih => exact diag_raise ih
  | lower _ ih => exact diag_lower ih
  | add _ _ ht hs =>
    intro d
    obtain ⟨⟨pt, hpt⟩, ⟨qt, hqt⟩⟩ := ht d
    obtain ⟨⟨ps, hps⟩, ⟨qs, hqs⟩⟩ := hs d
    refine ⟨⟨pt + ps, fun n => ?_⟩, ⟨qt + qs, fun n => ?_⟩⟩
    · simp only [Pi.add_apply, hpt, hps, Polynomial.eval_add, mul_add]
    · simp only [Pi.add_apply, hqt, hqs, Polynomial.eval_add, mul_add]
  | scale c _ ht =>
    intro d
    obtain ⟨⟨p, hp⟩, ⟨q, hq⟩⟩ := ht d
    refine ⟨⟨Polynomial.C c * p, fun n => ?_⟩, ⟨Polynomial.C c * q, fun n => ?_⟩⟩
    · simp only [Pi.smul_apply, smul_eq_mul, hp, Polynomial.eval_mul, Polynomial.eval_C,
        mul_left_comm]
    · simp only [Pi.smul_apply, smul_eq_mul, hq, Polynomial.eval_mul, Polynomial.eval_C,
        mul_left_comm]

end

section
open Filter

private theorem fock_one_le_weight (d n : ℕ) : 1 ≤ weight d n := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have hs : 1 ≤ Real.sqrt ((n : ℝ) + d + 1) := by
      calc
        1 = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ _ := Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) d])
    exact one_le_mul_of_one_le_of_one_le ih hs

private theorem fock_sqrt_le_weight (d n : ℕ) :
    Real.sqrt ((n : ℝ) + 1) ≤ weight (d + 1) n := by
  have h : Real.sqrt ((n : ℝ) + 1) ≤ Real.sqrt ((n : ℝ) + d + 1) :=
    Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) d])
  exact h.trans (le_mul_of_one_le_left (Real.sqrt_nonneg _) (fock_one_le_weight d n))

private theorem fock_bounded_polynomial (p : Polynomial ℂ) {M : ℝ}
    (h : ∀ n : ℕ, ‖p.eval (n : ℂ)‖ ≤ M) : p = Polynomial.C (p.coeff 0) := by
  apply Polynomial.eq_C_of_degree_le_zero
  by_contra! hd
  have ht : Tendsto (fun n : ℕ => ‖(n : ℂ)‖) atTop atTop := by
    simpa only [Complex.norm_natCast] using
      (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
  obtain ⟨n, hn⟩ := ((p.tendsto_norm_atTop hd ht).eventually_gt_atTop M).exists
  exact (not_lt_of_ge (h n)) hn

private theorem fock_weighted_constant {d : ℕ} {M : ℝ} (p : Polynomial ℂ)
    (h : ∀ n : ℕ, ‖(weight d n : ℂ) * p.eval (n : ℂ)‖ ≤ M) :
    ∃ c : ℂ, p = Polynomial.C c ∧ (0 < d → c = 0) := by
  have hw (n : ℕ) : 0 ≤ weight d n := (zero_le_one.trans (fock_one_le_weight d n))
  have hprod (n : ℕ) : weight d n * ‖p.eval (n : ℂ)‖ ≤ M := by
    simpa only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw n)] using h n
  have hp := fock_bounded_polynomial p fun n =>
    (le_mul_of_one_le_left (norm_nonneg _) (fock_one_le_weight d n)).trans (hprod n)
  refine ⟨p.coeff 0, hp, ?_⟩
  intro hd
  by_contra hn
  have hpos : 0 < ‖p.coeff 0‖ := norm_pos_iff.mpr hn
  obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  have hcast : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (fun (n : ℕ) => show (n : ℝ) ≤ (n : ℝ) + 1 by linarith)
      tendsto_natCast_atTop_atTop
  have ht : Tendsto (fun n : ℕ => Real.sqrt ((n : ℝ) + 1)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp hcast
  obtain ⟨n, hn⟩ := ((ht.const_mul_atTop hpos).eventually_gt_atTop M).exists
  have hh := hprod n
  rw [congrArg (Polynomial.eval (n : ℂ)) hp, Polynomial.eval_C] at hh
  have hh' : Real.sqrt ((n : ℝ) + 1) * ‖p.coeff 0‖ ≤ M :=
    (mul_le_mul_of_nonneg_right (fock_sqrt_le_weight d' n) hpos.le).trans hh
  exact (not_lt_of_ge hh') (by simpa only [mul_comm] using hn)

theorem scalar_of_bounded {T : Coeff} (h : Diagonals T)
    (hb : ∃ M : ℝ, ∀ n j : ℕ, ‖T n j‖ ≤ M) : ∃ c : ℂ, T = c • unitMatrix := by
  obtain ⟨M,hM⟩ := hb
  obtain ⟨p,hp⟩ := (h 0).1
  obtain ⟨c,hc,_⟩ := fock_weighted_constant p (fun n => hp n ▸ hM n (n+0))
  refine ⟨c, ?_⟩
  funext n j
  rcases lt_trichotomy n j with hnj | rfl | hjn
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hnj.le
    have hd : 0 < d := by omega
    obtain ⟨q,hq⟩ := (h d).1
    obtain ⟨e,he,he0⟩ := fock_weighted_constant q (fun k => hq k ▸ hM k (k+d))
    rw [hq n, he, he0 hd]
    simp [unitMatrix, hd.ne']
  · simpa [hc, weight, unitMatrix] using hp n
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hjn.le
    have hd : 0 < d := by omega
    obtain ⟨q,hq⟩ := (h d).2
    obtain ⟨e,he,he0⟩ := fock_weighted_constant q (fun k => hq k ▸ hM (k+d) k)
    rw [hq j, he, he0 hd]
    simp [unitMatrix, hd.ne']

end

private theorem bounded_entries (B : Fock →L[ℂ] Fock) :
    ∃ M : ℝ, ∀ n j : ℕ, ‖entries B n j‖ ≤ M := by
  refine ⟨‖B‖, fun n j => ?_⟩
  unfold entries
  refine (lp.norm_apply_le_norm (by norm_num) _ _).trans ?_
  refine (B.le_opNorm _).trans ?_
  rw [lp.norm_single (by norm_num), norm_one, mul_one]

private theorem vacuum_not_scalar : ¬ ∃ c : ℂ, entries vacuumProjection = c • unitMatrix := by
  rintro ⟨c,h⟩
  have h0 := congrFun (congrFun h 0) 0
  have h1 := congrFun (congrFun h 1) 1
  change lp.single (E := fun _ : ℕ => ℂ) 2 0
    (lp.single (E := fun _ : ℕ => ℂ) 2 0 1 0) 0 = c * 1 at h0
  change lp.single (E := fun _ : ℕ => ℂ) 2 0
    (lp.single (E := fun _ : ℕ => ℂ) 2 1 1 0) 1 = c * 1 at h1
  rw [lp.single_apply_self, lp.single_apply_self] at h0
  rw [lp.single_apply_ne _ _ _ (by decide)] at h1
  exact one_ne_zero (h0.trans h1.symm)

private theorem telescope {E ι : Type*} (U : E ≃ E) (Ω : E) (A : ι → E → E)
    (w : List ι) (h : U Ω = Ω) :
    w.foldr (fun i => heisenberg U (A i)) Ω = U.symm (w.foldr A Ω) := by
  induction w with
  | nil => exact (U.symm_apply_eq.mpr h.symm).symm
  | cons i w ih =>
    rw [List.foldr_cons, List.foldr_cons, ih]
    simp only [heisenberg, Equiv.apply_symm_apply]

private theorem opposite :
    evolve (-(Real.pi / 2)) (create (evolve (Real.pi / 2) vacuum)) ≠
      evolve (Real.pi / 2) (create vacuum) := by
  intro h
  have h1 := congrFun h 1
  simp [evolve, create, raiseOp, vacuum, unitMatrix, neg_mul,
    Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I] at h1
  have hi := congrArg Complex.im h1
  norm_num at hi

end OMA.S_mo_401060

open OMA.S_mo_401060

theorem OMA.solution : type_of% @OMA.S_mo_401060.main := by
  refine ⟨fun _ h hb => scalar_of_bounded (generated_diagonals h) hb, ?_, ?_, opposite⟩
  · intro h
    exact vacuum_not_scalar (scalar_of_bounded (generated_diagonals h) (bounded_entries _))
  · intro E ι U Ω A w h
    exact ⟨telescope U Ω A w h, telescope U.symm Ω A w (U.symm_apply_eq.mpr h.symm)⟩
