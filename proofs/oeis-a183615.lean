import OMAStatements.S_oeis_a183615

namespace Q

open OMA.S_oeis_a183615 PowerSeries

private abbrev Row := Fin 3 → Fin 5

private def nondeg (r : Row) : Prop := r 0 ≠ r 1 ∧ r 1 ≠ r 2

private instance (r : Row) : Decidable (nondeg r) := by
  unfold nondeg
  infer_instance

private instance (r s : Row) : Decidable (Compatible r s) := by
  unfold Compatible
  infer_instance

/-- A compatible pair consists of two non-degenerate rows. -/
private theorem cn0 : ∀ r s : Row, Compatible r s → nondeg s := by
  unfold nondeg
  decide +kernel

/-- A degenerate row has no compatible successor. -/
private theorem dd0 : ∀ r s : Row, ¬ nondeg r → ¬ Compatible r s := by
  unfold nondeg
  decide +kernel

/-- The lumped transfer matrix: from a row `aba` there are 6 successors of each kind, from a row
`abc` there are 2 of kind `aba` and 6 of kind `abc`. -/
private theorem br0 : ∀ r : Row, nondeg r →
    (Finset.univ.filter (fun s => Compatible r s ∧ s 0 = s 2)).card = (if r 0 = r 2 then 6 else 2) ∧
    (Finset.univ.filter (fun s => Compatible r s ∧ ¬ s 0 = s 2)).card = 6 := by
  unfold nondeg
  decide +kernel

private theorem hg0 :
    (∑ r : Row, if nondeg r ∧ r 0 = r 2 then 1 else 0) = 20 ∧
    (∑ r : Row, if nondeg r ∧ ¬ r 0 = r 2 then 1 else 0) = 60 := by
  unfold nondeg
  decide +kernel

private def toRows {n : ℕ} (l : List Row) (h : l.length = n) : Fin n → Row :=
  fun i => l.get (i.cast h.symm)

private theorem recover {n : ℕ} (l : List Row) (h : l.length = n) :
    List.ofFn (toRows l h) = l := by
  subst n
  exact List.ofFn_get l

private def arraysEquiv (n : ℕ) :
    {l : List Row // l.length = n ∧ IsSolution l} ≃ {x : Fin n → Row // IsSolution (List.ofFn x)} where
  toFun l := ⟨toRows l.val l.prop.1, by rw [recover]; exact l.prop.2⟩
  invFun x := ⟨List.ofFn x.val, List.length_ofFn, x.prop⟩
  left_inv l := Subtype.ext (recover l.val l.prop.1)
  right_inv x := Subtype.ext (List.ofFn_injective (recover (List.ofFn x.val) List.length_ofFn))

private theorem sum_rows {n : ℕ} (f : (Fin (n+1) → Row) → ℕ) :
    (∑ x, f x) = ∑ r : Row, ∑ x : Fin n → Row, f (Fin.cons r x) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Row)).sum_comp f, Fintype.sum_prod_type]
  rfl

private noncomputable def tails (n : ℕ) (r : Row) : ℕ := by
  classical
  exact ∑ x : Fin n → Row, if IsSolution (r :: List.ofFn x) then 1 else 0

private theorem solution_cons (r s : Row) (l : List Row) :
    IsSolution (r :: s :: l) ↔ Compatible r s ∧ IsSolution (s :: l) := List.isChain_cons_cons

/-- Numbers of continuations of length `n` of a row `aba` and of a row `abc`. -/
private def uv : ℕ → ℕ × ℕ
  | 0 => (1, 1)
  | n + 1 => (6 * (uv n).1 + 6 * (uv n).2, 2 * (uv n).1 + 6 * (uv n).2)

private theorem uv_succ (n : ℕ) :
    uv (n + 1) = (6 * (uv n).1 + 6 * (uv n).2, 2 * (uv n).1 + 6 * (uv n).2) := rfl

private def w (n : ℕ) (r : Row) : ℕ :=
  if nondeg r then (if r 0 = r 2 then (uv n).1 else (uv n).2) else (if n = 0 then 1 else 0)

private theorem te0 (n : ℕ) (r : Row) : tails n r = w n r := by
  classical
  induction n generalizing r with
  | zero =>
    simp only [tails, w, uv]
    simp [IsSolution]
  | succ n ih =>
    unfold tails
    rw [sum_rows]
    simp only [List.ofFn_cons, solution_cons, ite_and,
      Finset.sum_ite_irrel, Finset.sum_const_zero]
    change (∑ s : Row, if Compatible r s then tails n s else 0) = _
    simp only [ih]
    by_cases hr : nondeg r
    · have step : ∀ s : Row, (if Compatible r s then w n s else 0) =
          (if Compatible r s ∧ s 0 = s 2 then 1 else 0) * (uv n).1 +
          (if Compatible r s ∧ ¬ s 0 = s 2 then 1 else 0) * (uv n).2 := by
        intro s
        by_cases hc : Compatible r s
        · have hs := cn0 r s hc
          by_cases h02 : s 0 = s 2 <;> simp [hc, h02, w, hs]
        · simp [hc]
      rw [Finset.sum_congr rfl (fun s _ => step s), Finset.sum_add_distrib, ← Finset.sum_mul,
        ← Finset.sum_mul, ← Finset.card_filter, ← Finset.card_filter,
        (br0 r hr).1, (br0 r hr).2]
      by_cases h02 : r 0 = r 2 <;> simp [w, hr, h02, uv_succ]
    · have : ∀ s : Row, (if Compatible r s then w n s else 0) = 0 := by
        intro s
        simp [dd0 r s hr]
      rw [Finset.sum_congr rfl (fun s _ => this s)]
      simp [w, hr]

theorem cc0 (m : ℕ) : a (m + 1) = 2 * (uv m).1 + 4 * (uv m).2 := by
  classical
  have hcount : Nat.card {l : List Row // l.length = m + 1 + 1 ∧ IsSolution l} =
      120 * (2 * (uv m).1 + 4 * (uv m).2) := by
    rw [Nat.card_congr (arraysEquiv (m+1+1)), Nat.card_eq_fintype_card, Fintype.card_subtype,
      Finset.card_filter, sum_rows]
    simp only [List.ofFn_cons]
    change (∑ r : Row, tails (m+1) r) = _
    simp only [te0]
    calc
      _ = ∑ r : Row, ((if nondeg r ∧ r 0 = r 2 then 1 else 0) * (uv (m+1)).1 +
            (if nondeg r ∧ ¬ r 0 = r 2 then 1 else 0) * (uv (m+1)).2) := by
        apply Finset.sum_congr rfl
        intro r _
        by_cases hr : nondeg r
        · by_cases h02 : r 0 = r 2 <;> simp [w, hr, h02]
        · simp [w, hr]
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
          hg0.1, hg0.2, uv_succ]
        ring
  rw [a, hcount, Nat.mul_div_cancel_left _ (by norm_num)]

theorem rec_int (k : ℕ) : (a (k + 3) : ℤ) = 12 * a (k + 2) - 24 * a (k + 1) := by
  rw [show k + 3 = (k + 2) + 1 from rfl, show k + 2 = (k + 1) + 1 from rfl,
    cc0, cc0, cc0, uv_succ (k + 1), uv_succ k]
  push_cast
  ring

theorem a_one : a 1 = 6 := by rw [cc0]; rfl
theorem a_two : a 2 = 56 := by rw [cc0]; rfl

/-! ## The continued fraction -/

/-- One level of the continued fraction, simplified: for `g` invertible and `c ≠ 0`,
`1 + c/(1 - 2x/(2x + c/g)) = 1 + c + 2 x g`. -/
theorem level (c : ℚ) (hc : c ≠ 0) (g : ℚ⟦X⟧) (hg : constantCoeff g ≠ 0) :
    1 + C c * (1 - 2 * X * (2 * X + C c * g⁻¹)⁻¹)⁻¹ = 1 + C c + 2 * X * g := by
  have hgi : g * g⁻¹ = 1 := PowerSeries.mul_inv_cancel g hg
  have hD : constantCoeff (2 * X * g + C c) ≠ 0 := by simpa using hc
  have hDi : (2 * X * g + C c) * (2 * X * g + C c)⁻¹ = 1 := PowerSeries.mul_inv_cancel _ hD
  have h1 : 2 * X + C c * g⁻¹ = (2 * X * g + C c) * g⁻¹ := by
    linear_combination (-(2 * X)) * hgi
  have hDg : constantCoeff ((2 * X * g + C c) * g⁻¹) ≠ 0 := by
    rw [map_mul, PowerSeries.constantCoeff_inv]
    exact mul_ne_zero hD (inv_ne_zero hg)
  have h2 : ((2 * X * g + C c) * g⁻¹)⁻¹ = g * (2 * X * g + C c)⁻¹ := by
    symm
    rw [PowerSeries.eq_inv_iff_mul_eq_one hDg]
    linear_combination ((2 * X * g + C c) * (2 * X * g + C c)⁻¹) * hgi + hDi
  have h3 : 1 - 2 * X * (g * (2 * X * g + C c)⁻¹) = C c * (2 * X * g + C c)⁻¹ := by
    linear_combination (-1 : ℚ⟦X⟧) * hDi
  have hcc : C c⁻¹ * C c = (1 : ℚ⟦X⟧) := by rw [← map_mul, inv_mul_cancel₀ hc, map_one]
  have hE : constantCoeff (C c * (2 * X * g + C c)⁻¹) ≠ 0 := by
    rw [map_mul, PowerSeries.constantCoeff_inv]
    exact mul_ne_zero (by simpa using hc) (inv_ne_zero hD)
  have h4 : (C c * (2 * X * g + C c)⁻¹)⁻¹ = (2 * X * g + C c) * C c⁻¹ := by
    symm
    rw [PowerSeries.eq_inv_iff_mul_eq_one hE]
    linear_combination ((2 * X * g + C c) * (2 * X * g + C c)⁻¹) * hcc + hDi
  rw [h1, h2, h3, h4]
  linear_combination (2 * X * g + C c) * hcc

/-- The tails, `G(k) = 1/(1-2x) + 2^k/(1-4x)`. -/
noncomputable def Gs (k : ℕ) : ℚ⟦X⟧ := mk fun m => (2 : ℚ) ^ m + 2 ^ k * 4 ^ m

theorem Gs_rec (k : ℕ) : Gs k = 1 + C ((2 : ℚ) ^ k) + 2 * X * Gs (k + 1) := by
  rw [show (2 : ℚ⟦X⟧) * X * Gs (k + 1) = C 2 * (Gs (k + 1) * X) by rw [map_ofNat]; ring]
  ext m
  rcases m with _ | m
  · simp [Gs]
  · simp only [Gs, map_add, coeff_mk, coeff_C_mul, coeff_succ_mul_X, coeff_one, coeff_C]
    simp
    ring

theorem Gs_const (k : ℕ) : constantCoeff (Gs k) ≠ 0 := by
  simp [Gs]
  positivity

theorem tail_rec (R : ℕ → ℚ⟦X⟧) (hR : TailFamily R) (k : ℕ) :
    R k = 1 + C ((2 : ℚ) ^ k) + 2 * X * R (k + 1) := by
  rw [(hR k).2]
  exact level _ (by positivity) _ (hR (k + 1)).1

theorem tu0 (R S : ℕ → ℚ⟦X⟧)
    (hR : ∀ k, R k = 1 + C ((2 : ℚ) ^ k) + 2 * X * R (k + 1))
    (hS : ∀ k, S k = 1 + C ((2 : ℚ) ^ k) + 2 * X * S (k + 1)) : R = S := by
  have key : ∀ m k, coeff m (R k) = coeff m (S k) := by
    intro m
    induction m with
    | zero => intro k; rw [hR k, hS k]; simp
    | succ m ih =>
      intro k
      rw [hR k, hS k]
      simp only [show ∀ T : ℚ⟦X⟧, (2 : ℚ⟦X⟧) * X * T = C 2 * (T * X) from
        fun T => by rw [map_ofNat]; ring]
      simp only [map_add, coeff_C_mul, coeff_succ_mul_X, ih (k + 1)]
  funext k
  ext m
  exact key m k

theorem geom (r : ℚ) : mk (fun m => r ^ m) * (1 - C r * X) = 1 := by
  rw [show mk (fun m => r ^ m) * (1 - C r * X) =
      mk (fun m => r ^ m) - C r * (mk (fun m => r ^ m) * X) by ring]
  ext m
  rcases m with _ | m
  · simp
  · simp only [map_sub, coeff_mk, coeff_C_mul, coeff_succ_mul_X, coeff_one]
    simp [pow_succ]
    ring

theorem gf_rat :
    mk (fun n => (a (n + 1) : ℚ)) * (1 - 12 * X + 24 * X ^ 2) = 6 - 16 * X := by
  let A : ℚ⟦X⟧ := mk fun n => (a (n + 1) : ℚ)
  change A * _ = _
  rw [show A * (1 - 12 * X + 24 * X ^ 2) = A - C 12 * (A * X ^ 1) + C 24 * (A * X ^ 2) by
        simp only [map_ofNat]; ring,
      show (6 - 16 * X : ℚ⟦X⟧) = C 6 * X ^ 0 - C 16 * X ^ 1 by simp only [map_ofNat]; ring]
  ext n
  simp only [map_sub, map_add, coeff_C_mul, coeff_mul_X_pow', A, coeff_mk]
  by_cases h : n ≤ 1
  · interval_cases n <;> norm_num [a_one, a_two]
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    simp (disch := omega) only [if_pos]
    have hr : (a (k + 3) : ℚ) = 12 * a (k + 2) - 24 * a (k + 1) := by exact_mod_cast rec_int k
    rw [show k + 2 + 1 = k + 3 from rfl, show k + 2 - 1 + 1 = k + 2 by omega,
      show k + 2 - 2 + 1 = k + 1 by omega, coeff_C, coeff_C, if_neg (by omega), if_neg (by omega)]
    linarith

end Q

open OMA.S_oeis_a183615 PowerSeries Q in
theorem OMA.solution :
    type_of% @OMA.S_oeis_a183615.main := by
  have hTail : TailFamily Gs := by
    intro k
    refine ⟨Gs_const k, ?_⟩
    rw [level _ (by positivity) _ (Gs_const (k + 1))]
    exact Gs_rec k
  refine ⟨?_, Gs, hTail, ?_, ?_⟩
  · intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
    simpa using rec_int k
  · intro R hR
    exact tu0 R Gs (tail_rec R hR) Gs_rec
  · set F : ℚ⟦X⟧ := mk fun n => (a (n + 1) : ℚ)
    have hG0 : Gs 0 = mk (fun m => (2 : ℚ) ^ m) + mk (fun m => (4 : ℚ) ^ m) := by
      ext m; simp [Gs]
    have hP := geom 2
    have hQ := geom 4
    simp only [map_ofNat] at hP hQ
    have hF := gf_rat
    have hPQ : ((1 - 2 * X) * (1 - 4 * X) : ℚ⟦X⟧) ≠ 0 := by
      intro h
      have := congrArg constantCoeff h
      simp at this
    apply mul_right_cancel₀ hPQ
    rw [hG0]
    linear_combination (-(F * X * (1 - 4 * X)) - (1 - 4 * X)) * hP +
      (-(F * X * (1 - 2 * X)) - (1 - 2 * X)) * hQ + X * hF
