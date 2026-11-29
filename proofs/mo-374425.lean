import OMAStatements.S_mo_374425
import Mathlib

namespace OMA.P374425

open OMA.S_mo_374425 Complex ComplexConjugate

/-- Finite support. -/
def FS (u : ℤ × ℤ → ℂ) : Prop := (Function.support u).Finite

/-- The weight `|m| + 1`. -/
noncomputable def r (m : ℤ × ℤ) : ℝ := Real.sqrt ((m.1 : ℝ) ^ 2 + (m.2 : ℝ) ^ 2) + 1

theorem r_pos (m : ℤ × ℤ) : 0 < r m := by unfold r; positivity

theorem r_ne (m : ℤ × ℤ) : (r m : ℂ) ≠ 0 := by
  exact_mod_cast (r_pos m).ne'

theorem summable_left {u : ℤ × ℤ → ℂ} (hu : FS u) (f : ℤ × ℤ → ℂ)
    (h : ∀ m, u m = 0 → f m = 0) : Summable f := by
  apply summable_of_finite_support
  apply Set.Finite.subset hu
  intro m hm
  simp only [Function.mem_support, ne_eq] at *
  exact fun h0 => hm (h m h0)

theorem lap_eq (u : ℤ × ℤ → ℂ) (m : ℤ × ℤ) :
    lap u m = u (m + (1, 0)) - u (m + (-1, 0)) + I * (u (m + (0, 1)) - u (m + (0, -1))) := by
  obtain ⟨a, b⟩ := m
  simp [lap, sub_eq_add_neg]

theorem lapAdj_eq (u : ℤ × ℤ → ℂ) (m : ℤ × ℤ) :
    lapAdj u m = u (m + (-1, 0)) - u (m + (1, 0)) + I * (u (m + (0, 1)) - u (m + (0, -1))) := by
  obtain ⟨a, b⟩ := m
  simp [lapAdj, sub_eq_add_neg]

theorem reg_eq (u : ℤ × ℤ → ℂ) (m : ℤ × ℤ) : reg u m = u m / (r m : ℂ) := rfl

theorem FS_shift {u : ℤ × ℤ → ℂ} (hu : FS u) (e : ℤ × ℤ) : FS (fun m => u (m + e)) := by
  have h : Function.support (fun m => u (m + e)) = (fun m => m + e) ⁻¹' Function.support u :=
    rfl
  unfold FS
  rw [h]
  exact Set.Finite.preimage (add_left_injective e).injOn hu

theorem FS_four {u f : ℤ × ℤ → ℂ} (hu : FS u)
    (h : ∀ m, u (m + (1, 0)) = 0 → u (m + (-1, 0)) = 0 → u (m + (0, 1)) = 0 →
      u (m + (0, -1)) = 0 → f m = 0) : FS f := by
  apply Set.Finite.subset (Set.Finite.union (FS_shift hu (1, 0)) (Set.Finite.union
    (FS_shift hu (-1, 0)) (Set.Finite.union (FS_shift hu (0, 1)) (FS_shift hu (0, -1)))))
  intro m hm
  simp only [Function.mem_support, Set.mem_union, ne_eq] at *
  by_contra hc
  push_neg at hc
  exact hm (h m hc.1 hc.2.1 hc.2.2.1 hc.2.2.2)

theorem FS_lap {u : ℤ × ℤ → ℂ} (hu : FS u) : FS (lap u) :=
  FS_four hu (fun m h1 h2 h3 h4 => by rw [lap_eq, h1, h2, h3, h4]; simp)

theorem FS_lapAdj {u : ℤ × ℤ → ℂ} (hu : FS u) : FS (lapAdj u) :=
  FS_four hu (fun m h1 h2 h3 h4 => by rw [lapAdj_eq, h1, h2, h3, h4]; simp)

theorem FS_reg {u : ℤ × ℤ → ℂ} (hu : FS u) : FS (reg u) := by
  apply Set.Finite.subset hu
  intro m hm
  simp only [Function.mem_support, ne_eq] at *
  intro h0
  apply hm
  rw [reg_eq, h0, zero_div]

theorem FS_op {u : ℤ × ℤ → ℂ} (hu : FS u) : FS (op u) :=
  FS_reg (FS_lapAdj (FS_reg (FS_lap hu)))

theorem FS_delta0 : FS delta0 := by
  apply Set.Finite.subset (Set.finite_singleton (0 : ℤ × ℤ))
  intro m hm
  simp only [Function.mem_support, ne_eq, delta0] at hm
  by_contra hc
  exact hm (if_neg hc)

theorem tsum_shift (f g : ℤ × ℤ → ℂ) (e e' : ℤ × ℤ) (h : e + e' = 0) :
    ∑' m, f (m + e) * conj (g m) = ∑' m, f m * conj (g (m + e')) := by
  rw [← (Equiv.addRight e).tsum_eq (fun m => f m * conj (g (m + e')))]
  congr 1
  ext m
  simp only [Equiv.coe_addRight]
  rw [add_assoc, h, add_zero]

/-- `Δ^*` is the adjoint of `Δ` on finitely supported functions. -/
theorem adjoint {f g : ℤ × ℤ → ℂ} (hf : FS f) (hg : FS g) :
    ∑' m, lapAdj f m * conj (g m) = ∑' m, f m * conj (lap g m) := by
  have hs : ∀ e, HasSum (fun m => f (m + e) * conj (g m)) (∑' m, f (m + e) * conj (g m)) :=
    fun e => (summable_left hg _ (by intro m h; simp [h])).hasSum
  have ht : ∀ e, HasSum (fun m => f m * conj (g (m + e))) (∑' m, f m * conj (g (m + e))) :=
    fun e => (summable_left hf _ (by intro m h; simp [h])).hasSum
  have h1 := ((hs (-1, 0)).sub (hs (1, 0))).add (((hs (0, 1)).sub (hs (0, -1))).mul_left I)
  have h2 := ((ht (1, 0)).sub (ht (-1, 0))).sub (((ht (0, 1)).sub (ht (0, -1))).mul_left I)
  have e1 : (fun m => lapAdj f m * conj (g m)) = fun m =>
      f (m + (-1, 0)) * conj (g m) - f (m + (1, 0)) * conj (g m) +
        I * (f (m + (0, 1)) * conj (g m) - f (m + (0, -1)) * conj (g m)) := by
    ext m; rw [lapAdj_eq]; ring
  have e2 : (fun m => f m * conj (lap g m)) = fun m =>
      f m * conj (g (m + (1, 0))) - f m * conj (g (m + (-1, 0))) -
        I * (f m * conj (g (m + (0, 1))) - f m * conj (g (m + (0, -1)))) := by
    ext m; rw [lap_eq]; simp only [map_add, map_sub, map_mul, conj_I]; ring
  rw [e1, e2, h1.tsum_eq, h2.tsum_eq,
    tsum_shift f g (-1, 0) (1, 0) (by simp), tsum_shift f g (1, 0) (-1, 0) (by simp),
    tsum_shift f g (0, 1) (0, -1) (by simp), tsum_shift f g (0, -1) (0, 1) (by simp)]
  ring

/-- The weighted pairing. -/
noncomputable def Q (u v : ℤ × ℤ → ℂ) : ℂ := ∑' m, u m * conj (v m) * (r m : ℂ)

theorem op_eq (u : ℤ × ℤ → ℂ) (m : ℤ × ℤ) : op u m = lapAdj (reg (lap u)) m / (r m : ℂ) := rfl

theorem Q_op_left {u v : ℤ × ℤ → ℂ} (hu : FS u) (hv : FS v) :
    Q (op u) v = ∑' m, lap u m / (r m : ℂ) * conj (lap v m) := by
  have e1 : (fun m => op u m * conj (v m) * (r m : ℂ)) =
      fun m => lapAdj (reg (lap u)) m * conj (v m) := by
    ext m
    rw [op_eq]
    have := r_ne m
    field_simp
  unfold Q
  rw [e1, adjoint (FS_reg (FS_lap hu)) hv]
  rfl

theorem Q_op_right {u v : ℤ × ℤ → ℂ} (hu : FS u) (hv : FS v) :
    Q u (op v) = ∑' m, lap u m / (r m : ℂ) * conj (lap v m) := by
  have e1 : (fun m => u m * conj (op v m) * (r m : ℂ)) =
      fun m => conj (lapAdj (reg (lap v)) m * conj (u m)) := by
    ext m
    rw [op_eq]
    have := r_ne m
    simp only [map_div₀, map_mul, conj_ofReal, conj_conj]
    field_simp
  unfold Q
  rw [e1, ← conj_tsum, adjoint (FS_reg (FS_lap hv)) hu, conj_tsum]
  congr 1
  ext m
  rw [reg_eq]
  simp only [map_div₀, map_mul, conj_ofReal, conj_conj]
  ring

theorem Q_symm {u v : ℤ × ℤ → ℂ} (hu : FS u) (hv : FS v) : Q (op u) v = Q u (op v) := by
  rw [Q_op_left hu hv, Q_op_right hu hv]

theorem Q_delta0 (u : ℤ × ℤ → ℂ) : Q u delta0 = u 0 := by
  unfold Q
  rw [tsum_eq_single 0]
  · simp [delta0, r]
  · intro m hm
    simp [delta0, hm]

theorem Q_self (u : ℤ × ℤ → ℂ) : 0 ≤ (Q u u).re := by
  have e1 : (fun m => u m * conj (u m) * (r m : ℂ)) =
      fun m => ((normSq (u m) * r m : ℝ) : ℂ) := by
    ext m
    rw [mul_conj]
    push_cast
    rfl
  unfold Q
  rw [e1, ← ofReal_tsum, ofReal_re]
  exact tsum_nonneg (fun m => mul_nonneg (normSq_nonneg _) (r_pos m).le)

theorem Q_op_self {u : ℤ × ℤ → ℂ} (hu : FS u) : 0 ≤ (Q (op u) u).re := by
  have e1 : (fun m => lap u m / (r m : ℂ) * conj (lap u m)) =
      fun m => ((normSq (lap u m) / r m : ℝ) : ℂ) := by
    ext m
    rw [div_mul_eq_mul_div, mul_conj]
    push_cast
    rfl
  rw [Q_op_left hu hu, e1, ← ofReal_tsum, ofReal_re]
  exact tsum_nonneg (fun m => div_nonneg (normSq_nonneg _) (r_pos m).le)

theorem Q_comb {a b u v : ℤ × ℤ → ℂ} (ha : FS a) (hb : FS b) (t : ℝ) :
    Q (fun m => a m - t * b m) (fun m => u m - t * v m) =
      Q a u - t * Q a v - t * Q b u + (t : ℂ) ^ 2 * Q b v := by
  have hs : ∀ {x : ℤ × ℤ → ℂ} (_ : FS x) (y : ℤ × ℤ → ℂ),
      HasSum (fun m => x m * conj (y m) * (r m : ℂ)) (Q x y) :=
    fun hx y => (summable_left hx _ (by intro m h; simp [h])).hasSum
  have h := (((hs ha u).sub ((hs ha v).mul_left (t : ℂ))).sub
    ((hs hb u).mul_left (t : ℂ))).add ((hs hb v).mul_left ((t : ℂ) ^ 2))
  rw [← h.tsum_eq]
  unfold Q
  congr 1
  ext m
  simp only [map_sub, map_mul, conj_ofReal]
  ring

theorem op_comb (a b : ℤ × ℤ → ℂ) (t : ℝ) :
    op (fun m => a m - t * b m) = fun m => op a m - t * op b m := by
  ext m
  simp only [op, reg, lapAdj, lap]
  ring

/-- The iterates. -/
noncomputable def v (n : ℕ) : ℤ × ℤ → ℂ := op^[n] delta0

theorem v_succ (n : ℕ) : v (n + 1) = op (v n) := Function.iterate_succ_apply' _ _ _

theorem FS_v (n : ℕ) : FS (v n) := by
  induction n with
  | zero => exact FS_delta0
  | succ n ih => rw [v_succ]; exact FS_op ih

theorem Q_v (k : ℕ) : ∀ j, Q (v j) (v k) = v (j + k) 0 := by
  induction k with
  | zero => intro j; exact Q_delta0 _
  | succ k ih =>
    intro j
    rw [v_succ, ← Q_symm (FS_v j) (FS_v k), ← v_succ, ih]
    rw [show j + 1 + k = j + (k + 1) by omega]

theorem v_one : v 1 0 = 2 := by
  have h : v 1 = op delta0 := rfl
  rw [h]
  simp only [op, reg, lapAdj, lap, delta0]
  norm_num [Prod.ext_iff]
  ring_nf
  simp
  norm_num

theorem even_step (t : ℝ) (k : ℕ) :
    0 ≤ (v (2 * k + 2) 0).re - 2 * t * (v (2 * k + 1) 0).re + t ^ 2 * (v (2 * k) 0).re := by
  have h := Q_self (fun m => v (k + 1) m - t * v k m)
  rw [Q_comb (FS_v _) (FS_v _), Q_v, Q_v, Q_v, Q_v] at h
  rw [show k + 1 + (k + 1) = 2 * k + 2 by omega, show k + 1 + k = 2 * k + 1 by omega,
    show k + (k + 1) = 2 * k + 1 by omega, show k + k = 2 * k by omega] at h
  have e : (t : ℂ) ^ 2 = ((t ^ 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [e] at h
  simp only [sub_re, add_re, re_ofReal_mul] at h
  linarith

theorem odd_step (t : ℝ) (k : ℕ) :
    0 ≤ (v (2 * k + 3) 0).re - 2 * t * (v (2 * k + 2) 0).re + t ^ 2 * (v (2 * k + 1) 0).re := by
  have hx : FS (fun m => v (k + 1) m - t * v k m) := by
    apply Set.Finite.subset (Set.Finite.union (FS_v (k + 1)) (FS_v k))
    intro m hm
    simp only [Function.mem_support, Set.mem_union, ne_eq] at *
    by_contra hc
    push_neg at hc
    exact hm (by rw [hc.1, hc.2]; simp)
  have h := Q_op_self hx
  rw [op_comb, ← v_succ, ← v_succ, Q_comb (FS_v _) (FS_v _), Q_v, Q_v, Q_v, Q_v] at h
  rw [show k + 1 + 1 + (k + 1) = 2 * k + 3 by omega, show k + 1 + 1 + k = 2 * k + 2 by omega,
    show k + 1 + (k + 1) = 2 * k + 2 by omega, show k + 1 + k = 2 * k + 1 by omega] at h
  have e : (t : ℂ) ^ 2 = ((t ^ 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [e] at h
  simp only [sub_re, add_re, re_ofReal_mul] at h
  linarith

theorem step (n : ℕ) :
    0 ≤ (v (n + 2) 0).re - 4 * (v (n + 1) 0).re + 4 * (v n 0).re := by
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · have := even_step 2 k
    linarith
  · have := odd_step 2 k
    rw [show 2 * k + 1 + 2 = 2 * k + 3 by omega, show 2 * k + 1 + 1 = 2 * k + 2 by omega]
    linarith

theorem growth (n : ℕ) : 2 ^ n ≤ (v n 0).re ∧ 2 * (v n 0).re ≤ (v (n + 1) 0).re := by
  induction n with
  | zero =>
    have h0 : v 0 0 = 1 := by simp [v, delta0]
    rw [zero_add, v_one, h0]
    norm_num
  | succ n ih =>
    have := step n
    refine ⟨?_, ?_⟩
    · rw [pow_succ]; linarith [ih.1, ih.2]
    · rw [show n + 1 + 1 = n + 2 by omega]; linarith [ih.2]

theorem memlp (n : ℕ) : Memℓp (v n) 2 := by
  apply memℓp_gen
  apply summable_of_finite_support
  apply Set.Finite.subset (FS_v n)
  intro m hm
  simp only [Function.mem_support, ne_eq] at *
  intro h0
  apply hm
  rw [h0]
  simp

end OMA.P374425

theorem OMA.solution : type_of% @OMA.S_mo_374425.main := by
  refine ⟨2, by norm_num, fun n => ⟨OMA.P374425.memlp n, ?_⟩⟩
  have h1 := lp.norm_apply_le_norm (p := 2) (by norm_num)
    (⟨OMA.S_mo_374425.op^[n] OMA.S_mo_374425.delta0, OMA.P374425.memlp n⟩ :
      lp (fun _ : ℤ × ℤ => ℂ) 2) 0
  have h2 : (OMA.P374425.v n 0).re ≤ ‖OMA.P374425.v n 0‖ := Complex.re_le_norm _
  have h3 := (OMA.P374425.growth n).1
  exact le_trans (le_trans h3 h2) h1
