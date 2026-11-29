import OMAStatements.S_mo_515594

/-!
# Proof of mo-515594: Hadamard powers of the Pascal matrix

We prove all four parts of `OMA.S_mo_515594.main`:

1. Strict 2x2 and 3x3 Pascal minor positivity at exponent 1, using falling factorials
   and telescoping discrete differences.
2. Positivity of all separated 3x3 minors for all exponents `r ≥ 1`, by normalizing rows
   and columns and proving that `t ↦ t / (1 - exp (-t))` is strictly increasing and
   has strictly increasing derivative on `(0, ∞)`.
3. Negativity of `minor ![3,4,5] ![0,1,2] r` for small positive `r` via the quadratic
   limit at `r → 0+` and elementary logarithm bounds, followed by the intermediate value
   theorem to obtain a root in `(r, 1)`.
4. Eventual positivity of every separated `k x k` minor as `r → ∞`, showing that the
   identity permutation strictly maximizes the diagonal product via adjacent inversions.
-/

open OMA.S_mo_515594 Filter Topology

namespace OMA.Proof_mo_515594

/-! ### Helper Lemma A: Falling factorials and 2x2 Pascal minors -/

private lemma descFactorial_split (n b₁ b₂ : ℕ) (hb : b₁ ≤ b₂) :
    n.descFactorial b₂ = n.descFactorial b₁ * ∏ i ∈ Finset.Ico b₁ b₂, (n - i) := by
  rw [Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_prod_range]
  exact (Finset.prod_range_mul_prod_Ico (fun i => n - i) hb).symm

private lemma descFactorial_pos_of_le {n k : ℕ} (h : k ≤ n) : 0 < n.descFactorial k := by
  rw [Nat.descFactorial_eq_prod_range]
  apply Finset.prod_pos
  intro i hi
  rw [Finset.mem_range] at hi
  omega

private lemma descFactorial_minor2_lt {a₁ a₂ b₁ b₂ : ℕ}
    (ha : a₁ < a₂) (hb : b₁ < b₂) (hba : b₂ ≤ a₁) :
    a₁.descFactorial b₂ * a₂.descFactorial b₁ <
      a₁.descFactorial b₁ * a₂.descFactorial b₂ := by
  rw [descFactorial_split a₁ b₁ b₂ hb.le, descFactorial_split a₂ b₁ b₂ hb.le]
  have h1 : a₁.descFactorial b₁ * (∏ i ∈ Finset.Ico b₁ b₂, (a₁ - i)) * a₂.descFactorial b₁ =
      (a₁.descFactorial b₁ * a₂.descFactorial b₁) * ∏ i ∈ Finset.Ico b₁ b₂, (a₁ - i) := by ring
  have h2 : a₁.descFactorial b₁ * (a₂.descFactorial b₁ * ∏ i ∈ Finset.Ico b₁ b₂, (a₂ - i)) =
      (a₁.descFactorial b₁ * a₂.descFactorial b₁) * ∏ i ∈ Finset.Ico b₁ b₂, (a₂ - i) := by ring
  rw [h1, h2]
  apply Nat.mul_lt_mul_of_pos_left
  · apply Finset.prod_lt_prod_of_nonempty
    · intro i hi
      rw [Finset.mem_Ico] at hi
      omega
    · intro i hi
      rw [Finset.mem_Ico] at hi
      omega
    · exact Finset.nonempty_Ico.mpr hb
  · exact Nat.mul_pos (descFactorial_pos_of_le (by omega)) (descFactorial_pos_of_le (by omega))

private lemma pascal_minor2_pos {a₁ a₂ b₁ b₂ : ℕ}
    (ha : a₁ < a₂) (hb : b₁ < b₂) (hba : b₂ ≤ a₁) :
    (a₁.choose b₂ : ℝ) * (a₂.choose b₁ : ℝ) <
      (a₁.choose b₁ : ℝ) * (a₂.choose b₂ : ℝ) := by
  have hnat : a₁.choose b₂ * a₂.choose b₁ < a₁.choose b₁ * a₂.choose b₂ := by
    have hdesc := descFactorial_minor2_lt ha hb hba
    rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose,
      Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose] at hdesc
    have hmul : b₁.factorial * b₂.factorial * (a₁.choose b₂ * a₂.choose b₁) <
        b₁.factorial * b₂.factorial * (a₁.choose b₁ * a₂.choose b₂) := by
      linarith
    exact Nat.lt_of_mul_lt_mul_left hmul
  exact_mod_cast hnat

/-! ### Helper Lemma B: Strict 3x3 Pascal minor positivity at r = 1 -/

private lemma descFactorial_add_eq (n k m : ℕ) :
    n.descFactorial (k + m) = n.descFactorial k * (n - k).descFactorial m := by
  rw [descFactorial_split n k (k + m) (Nat.le_add_right k m)]
  congr 1
  rw [Nat.descFactorial_eq_prod_range]
  have hIco : Finset.Ico k (k + m) = (Finset.range m).map (addLeftEmbedding k) := by
    ext x
    simp only [Finset.mem_Ico, Finset.mem_map, Finset.mem_range, addLeftEmbedding_apply]
    constructor
    · intro ⟨h1, h2⟩
      exact ⟨x - k, by omega, by omega⟩
    · rintro ⟨i, hi, rfl⟩
      omega
  rw [hIco, Finset.prod_map]
  apply Finset.prod_congr rfl
  intro i _
  simp only [addLeftEmbedding_apply]
  omega

private lemma descFactorial_diff {k d : ℕ} (hd : 1 ≤ d) (hk : d ≤ k) :
    ((k + 1).descFactorial d : ℝ) - (k.descFactorial d : ℝ) =
      (d : ℝ) * (k.descFactorial (d - 1) : ℝ) := by
  obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  have h1 : (k + 1).descFactorial (d' + 1) = (k + 1) * k.descFactorial d' :=
    Nat.succ_descFactorial_succ k d'
  have h2 : k.descFactorial (d' + 1) = (k - d') * k.descFactorial d' := by
    rw [Nat.descFactorial_succ]
  have hsub : ((k + 1 : ℕ) : ℝ) - ((k - d' : ℕ) : ℝ) = ((d' + 1 : ℕ) : ℝ) := by
    have hk' : d' ≤ k := by omega
    rw [Nat.cast_sub hk']
    push_cast
    ring
  change ((k + 1).descFactorial (d' + 1) : ℝ) - (k.descFactorial (d' + 1) : ℝ) =
    ((d' + 1 : ℕ) : ℝ) * (k.descFactorial d' : ℝ)
  rw [h1, h2]
  push_cast
  calc
    ((k : ℝ) + 1) * (k.descFactorial d' : ℝ) - ((k - d' : ℕ) : ℝ) * (k.descFactorial d' : ℝ)
        = (((k + 1 : ℕ) : ℝ) - ((k - d' : ℕ) : ℝ)) * (k.descFactorial d' : ℝ) := by
          push_cast; ring
    _ = ((d' + 1 : ℕ) : ℝ) * (k.descFactorial d' : ℝ) := by rw [hsub]
    _ = ((d' : ℝ) + 1) * (k.descFactorial d' : ℝ) := by push_cast; ring

private lemma sum_Ico_sub_eq (f : ℕ → ℝ) {m n : ℕ} (h : m ≤ n) :
    ∑ k ∈ Finset.Ico m n, (f (k + 1) - f k) = f n - f m := by
  induction n with
  | zero =>
    have hm : m = 0 := by omega
    subst hm
    simp
  | succ n ih =>
    rcases eq_or_lt_of_le h with rfl | hlt
    · simp
    · have hmn : m ≤ n := by omega
      rw [Finset.sum_Ico_succ_top hmn, ih hmn]
      ring

private lemma minor_three_one_pos (a b : Fin 3 → ℕ)
    (ha : StrictMono a) (hb : StrictMono b) (hba : ∀ i j, b j < a i) :
    0 < minor a b 1 := by
  unfold minor
  have hmat : (Matrix.of (fun i j : Fin 3 => ((a i).choose (b j) : ℝ) ^ (1 : ℝ))) =
      Matrix.of (fun i j : Fin 3 => ((a i).choose (b j) : ℝ)) := by
    ext i j
    simp
  rw [hmat, Matrix.det_fin_three]
  simp only [Matrix.of_apply]
  set F : ℝ := ((b 0).factorial : ℝ) * ((b 1).factorial : ℝ) * ((b 2).factorial : ℝ)
  have hF : 0 < F := by
    dsimp [F]
    positivity
  set x : Fin 3 → ℕ := fun i => a i - b 0
  set d₁ : ℕ := b 1 - b 0
  set d₂ : ℕ := b 2 - b 0
  have hb01 : b 0 < b 1 := hb (by decide : (0 : Fin 3) < 1)
  have hb12 : b 1 < b 2 := hb (by decide : (1 : Fin 3) < 2)
  have ha01 : a 0 < a 1 := ha (by decide : (0 : Fin 3) < 1)
  have ha12 : a 1 < a 2 := ha (by decide : (1 : Fin 3) < 2)
  have hba02 : b 2 < a 0 := hba 0 2
  have hx01 : x 0 < x 1 := by dsimp [x]; omega
  have hx12 : x 1 < x 2 := by dsimp [x]; omega
  have hd1 : 1 ≤ d₁ := by dsimp [d₁]; omega
  have hd12 : d₁ < d₂ := by dsimp [d₁, d₂]; omega
  have hd2x0 : d₂ < x 0 := by dsimp [d₂, x]; omega
  set c : Fin 3 → ℝ := fun i => ((a i).descFactorial (b 0) : ℝ)
  have hc : ∀ i, 0 < c i := fun i => by
    dsimp [c]
    exact_mod_cast descFactorial_pos_of_le (le_of_lt (hba i 0))
  set f : ℕ → ℝ := fun n => (n.descFactorial d₁ : ℝ)
  set g : ℕ → ℝ := fun n => (n.descFactorial d₂ : ℝ)
  have hdesc0 : ∀ i : Fin 3, ((b 0).factorial : ℝ) * ((a i).choose (b 0) : ℝ) = c i := by
    intro i
    dsimp [c]
    exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose (a i) (b 0)).symm
  have hdesc1 : ∀ i : Fin 3, ((b 1).factorial : ℝ) * ((a i).choose (b 1) : ℝ) = c i * f (x i) := by
    intro i
    dsimp [c, f, x]
    have h : b 1 = b 0 + d₁ := by dsimp [d₁]; omega
    have h' : (b 1).factorial * (a i).choose (b 1) =
        (a i).descFactorial (b 0) * (a i - b 0).descFactorial d₁ := by
      rw [← Nat.descFactorial_eq_factorial_mul_choose, h, descFactorial_add_eq]
    exact_mod_cast h'
  have hdesc2 : ∀ i : Fin 3, ((b 2).factorial : ℝ) * ((a i).choose (b 2) : ℝ) = c i * g (x i) := by
    intro i
    dsimp [c, g, x]
    have h : b 2 = b 0 + d₂ := by dsimp [d₂]; omega
    have h' : (b 2).factorial * (a i).choose (b 2) =
        (a i).descFactorial (b 0) * (a i - b 0).descFactorial d₂ := by
      rw [← Nat.descFactorial_eq_factorial_mul_choose, h, descFactorial_add_eq]
    exact_mod_cast h'
  set D : ℝ :=
    ((a 0).choose (b 0) : ℝ) * ((a 1).choose (b 1) : ℝ) * ((a 2).choose (b 2) : ℝ) -
    ((a 0).choose (b 0) : ℝ) * ((a 1).choose (b 2) : ℝ) * ((a 2).choose (b 1) : ℝ) -
    ((a 0).choose (b 1) : ℝ) * ((a 1).choose (b 0) : ℝ) * ((a 2).choose (b 2) : ℝ) +
    ((a 0).choose (b 1) : ℝ) * ((a 1).choose (b 2) : ℝ) * ((a 2).choose (b 0) : ℝ) +
    ((a 0).choose (b 2) : ℝ) * ((a 1).choose (b 0) : ℝ) * ((a 2).choose (b 1) : ℝ) -
    ((a 0).choose (b 2) : ℝ) * ((a 1).choose (b 1) : ℝ) * ((a 2).choose (b 0) : ℝ)
  change 0 < D
  suffices hFD : 0 < F * D by exact pos_of_mul_pos_right hFD hF.le
  have hfactor : F * D = c 0 * c 1 * c 2 *
      ((f (x 1) - f (x 0)) * (g (x 2) - g (x 1)) -
       (g (x 1) - g (x 0)) * (f (x 2) - f (x 1))) := by
    have h00 := hdesc0 0
    have h10 := hdesc0 1
    have h20 := hdesc0 2
    have h01 := hdesc1 0
    have h11 := hdesc1 1
    have h21 := hdesc1 2
    have h02 := hdesc2 0
    have h12 := hdesc2 1
    have h22 := hdesc2 2
    dsimp only [F, D]
    calc
      ((b 0).factorial : ℝ) * ((b 1).factorial : ℝ) * ((b 2).factorial : ℝ) *
        (((a 0).choose (b 0) : ℝ) * ((a 1).choose (b 1) : ℝ) * ((a 2).choose (b 2) : ℝ) -
         ((a 0).choose (b 0) : ℝ) * ((a 1).choose (b 2) : ℝ) * ((a 2).choose (b 1) : ℝ) -
         ((a 0).choose (b 1) : ℝ) * ((a 1).choose (b 0) : ℝ) * ((a 2).choose (b 2) : ℝ) +
         ((a 0).choose (b 1) : ℝ) * ((a 1).choose (b 2) : ℝ) * ((a 2).choose (b 0) : ℝ) +
         ((a 0).choose (b 2) : ℝ) * ((a 1).choose (b 0) : ℝ) * ((a 2).choose (b 1) : ℝ) -
         ((a 0).choose (b 2) : ℝ) * ((a 1).choose (b 1) : ℝ) * ((a 2).choose (b 0) : ℝ))
        = (((b 0).factorial : ℝ) * ((a 0).choose (b 0) : ℝ)) *
          (((b 1).factorial : ℝ) * ((a 1).choose (b 1) : ℝ)) *
          (((b 2).factorial : ℝ) * ((a 2).choose (b 2) : ℝ)) -
          (((b 0).factorial : ℝ) * ((a 0).choose (b 0) : ℝ)) *
          (((b 2).factorial : ℝ) * ((a 1).choose (b 2) : ℝ)) *
          (((b 1).factorial : ℝ) * ((a 2).choose (b 1) : ℝ)) -
          (((b 1).factorial : ℝ) * ((a 0).choose (b 1) : ℝ)) *
          (((b 0).factorial : ℝ) * ((a 1).choose (b 0) : ℝ)) *
          (((b 2).factorial : ℝ) * ((a 2).choose (b 2) : ℝ)) +
          (((b 1).factorial : ℝ) * ((a 0).choose (b 1) : ℝ)) *
          (((b 2).factorial : ℝ) * ((a 1).choose (b 2) : ℝ)) *
          (((b 0).factorial : ℝ) * ((a 2).choose (b 0) : ℝ)) +
          (((b 2).factorial : ℝ) * ((a 0).choose (b 2) : ℝ)) *
          (((b 0).factorial : ℝ) * ((a 1).choose (b 0) : ℝ)) *
          (((b 1).factorial : ℝ) * ((a 2).choose (b 1) : ℝ)) -
          (((b 2).factorial : ℝ) * ((a 0).choose (b 2) : ℝ)) *
          (((b 1).factorial : ℝ) * ((a 1).choose (b 1) : ℝ)) *
          (((b 0).factorial : ℝ) * ((a 2).choose (b 0) : ℝ)) := by ring
      _ = c 0 * (c 1 * f (x 1)) * (c 2 * g (x 2)) -
          c 0 * (c 1 * g (x 1)) * (c 2 * f (x 2)) -
          (c 0 * f (x 0)) * c 1 * (c 2 * g (x 2)) +
          (c 0 * f (x 0)) * (c 1 * g (x 1)) * c 2 +
          (c 0 * g (x 0)) * c 1 * (c 2 * f (x 2)) -
          (c 0 * g (x 0)) * (c 1 * f (x 1)) * c 2 := by
            rw [h00, h10, h20, h01, h11, h21, h02, h12, h22]
      _ = c 0 * c 1 * c 2 *
          ((f (x 1) - f (x 0)) * (g (x 2) - g (x 1)) -
           (g (x 1) - g (x 0)) * (f (x 2) - f (x 1))) := by ring
  rw [hfactor]
  apply mul_pos (mul_pos (mul_pos (hc 0) (hc 1)) (hc 2))
  rw [← sum_Ico_sub_eq f hx01.le, ← sum_Ico_sub_eq g hx12.le,
    ← sum_Ico_sub_eq g hx01.le, ← sum_Ico_sub_eq f hx12.le]
  rw [Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_pos
  · intro i hi
    rw [Finset.mem_Ico] at hi
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_pos
    · intro j hj
      rw [Finset.mem_Ico] at hj
      have hfi : f (i + 1) - f i = (d₁ : ℝ) * (i.descFactorial (d₁ - 1) : ℝ) :=
        descFactorial_diff hd1 (by omega)
      have hfj : f (j + 1) - f j = (d₁ : ℝ) * (j.descFactorial (d₁ - 1) : ℝ) :=
        descFactorial_diff hd1 (by omega)
      have hgi : g (i + 1) - g i = (d₂ : ℝ) * (i.descFactorial (d₂ - 1) : ℝ) :=
        descFactorial_diff (by omega) (by omega)
      have hgj : g (j + 1) - g j = (d₂ : ℝ) * (j.descFactorial (d₂ - 1) : ℝ) :=
        descFactorial_diff (by omega) (by omega)
      rw [hfi, hfj, hgi, hgj]
      have hlt : (i.descFactorial (d₂ - 1) : ℝ) * (j.descFactorial (d₁ - 1) : ℝ) <
          (i.descFactorial (d₁ - 1) : ℝ) * (j.descFactorial (d₂ - 1) : ℝ) := by
        exact_mod_cast descFactorial_minor2_lt (by omega : i < j) (by omega : d₁ - 1 < d₂ - 1)
          (by omega : d₂ - 1 ≤ i)
      have hd1_pos : (0 : ℝ) < (d₁ : ℝ) := by exact_mod_cast (by omega : 0 < d₁)
      have hd2_pos : (0 : ℝ) < (d₂ : ℝ) := by exact_mod_cast (by omega : 0 < d₂)
      have hdpos : (0 : ℝ) < (d₁ : ℝ) * (d₂ : ℝ) := mul_pos hd1_pos hd2_pos
      nlinarith
    · exact Finset.nonempty_Ico.mpr hx12
  · exact Finset.nonempty_Ico.mpr hx01

/-! ### Part 3: Positivity of all separated 3x3 minors for r ≥ 1 -/

private noncomputable def psi (t : ℝ) : ℝ := t / (1 - Real.exp (-t))

private noncomputable def psiDeriv (t : ℝ) : ℝ :=
  (1 - (1 + t) * Real.exp (-t)) / (1 - Real.exp (-t)) ^ 2

private lemma one_sub_exp_neg_pos {t : ℝ} (ht : 0 < t) : 0 < 1 - Real.exp (-t) := by
  have : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  linarith

private lemma hasDerivAt_exp_neg (t : ℝ) :
    HasDerivAt (fun s => Real.exp (-s)) (-Real.exp (-t)) t := by
  have h1 : HasDerivAt (fun s => -s) (-1) t := (hasDerivAt_id t).neg
  exact h1.exp.congr_deriv (by ring)

private lemma hasDerivAt_psi {t : ℝ} (ht : 0 < t) : HasDerivAt psi (psiDeriv t) t := by
  have hne : 1 - Real.exp (-t) ≠ 0 := ne_of_gt (one_sub_exp_neg_pos ht)
  have h1 : HasDerivAt (fun s => 1 - Real.exp (-s)) (Real.exp (-t)) t :=
    ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_exp_neg t)).congr_deriv (by ring)
  exact ((hasDerivAt_id t).div h1 hne).congr_deriv (by dsimp [psiDeriv]; ring)

private lemma psiDeriv_pos {t : ℝ} (ht : 0 < t) : 0 < psiDeriv t := by
  dsimp [psiDeriv]
  apply div_pos _ (sq_pos_of_pos (one_sub_exp_neg_pos ht))
  have hexp : 1 + t < Real.exp t := by
    have := Real.add_one_lt_exp (ne_of_gt ht)
    linarith
  have hmul : (1 + t) * Real.exp (-t) < Real.exp t * Real.exp (-t) :=
    mul_lt_mul_of_pos_right hexp (Real.exp_pos (-t))
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
  linarith

private lemma aux_poly_exp_pos {t : ℝ} (ht : 0 < t) :
    0 < (t - 2) * Real.exp t + (t + 2) := by
  let q₁ : ℝ → ℝ := fun s => (s - 1) * Real.exp s + 1
  let q : ℝ → ℝ := fun s => (s - 2) * Real.exp s + (s + 2)
  have hq1_deriv : ∀ s, HasDerivAt q₁ (s * Real.exp s) s := by
    intro s
    have h := (((hasDerivAt_id' s).sub_const 1).mul (Real.hasDerivAt_exp s)).add_const 1
    exact h.congr_deriv (by ring)
  have hq_deriv : ∀ s, HasDerivAt q (q₁ s) s := by
    intro s
    have h := (((hasDerivAt_id' s).sub_const 2).mul (Real.hasDerivAt_exp s)).add
      ((hasDerivAt_id' s).add_const 2)
    exact h.congr_deriv (by dsimp [q₁]; ring)
  have hq1_strict : StrictMonoOn q₁ (Set.Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 0)
    · exact fun s _ => (hq1_deriv s).continuousAt.continuousWithinAt
    · intro s hs
      rw [interior_Ici] at hs
      rw [(hq1_deriv s).deriv]
      exact mul_pos hs (Real.exp_pos s)
  have hq1_pos : ∀ s > 0, 0 < q₁ s := by
    intro s hs
    have h0 : q₁ 0 = 0 := by dsimp [q₁]; simp
    rw [← h0]
    exact hq1_strict (Set.mem_Ici.mpr le_rfl) (le_of_lt hs) hs
  have hq_strict : StrictMonoOn q (Set.Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 0)
    · exact fun s _ => (hq_deriv s).continuousAt.continuousWithinAt
    · intro s hs
      rw [interior_Ici] at hs
      rw [(hq_deriv s).deriv]
      exact hq1_pos s hs
  have h0 : q 0 = 0 := by dsimp [q]; simp
  rw [← h0]
  exact hq_strict (Set.mem_Ici.mpr le_rfl) (le_of_lt ht) ht

private lemma strictMonoOn_psi : StrictMonoOn psi (Set.Ioi 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi 0)
  · exact fun s hs => (hasDerivAt_psi hs).continuousAt.continuousWithinAt
  · intro s hs
    rw [interior_Ioi] at hs
    rw [(hasDerivAt_psi hs).deriv]
    exact psiDeriv_pos hs

private lemma strictMonoOn_psiDeriv : StrictMonoOn psiDeriv (Set.Ioi 0) := by
  have hderiv : ∀ t > 0, HasDerivAt psiDeriv
      (Real.exp (-2 * t) * ((t - 2) * Real.exp t + (t + 2)) / (1 - Real.exp (-t)) ^ 3) t := by
    intro t ht
    have hpos : 0 < 1 - Real.exp (-t) := one_sub_exp_neg_pos ht
    have hne : (1 - Real.exp (-t)) ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos hpos)
    have hexp_neg := hasDerivAt_exp_neg t
    have hnum : HasDerivAt (fun s => 1 - (1 + s) * Real.exp (-s)) (t * Real.exp (-t)) t := by
      have h1 : HasDerivAt (fun s => (1 + s) * Real.exp (-s))
          (1 * Real.exp (-t) + (1 + t) * (-Real.exp (-t))) t :=
        ((hasDerivAt_id t).const_add 1).mul hexp_neg
      exact ((hasDerivAt_const t (1 : ℝ)).sub h1).congr_deriv (by ring)
    have hden : HasDerivAt (fun s => (1 - Real.exp (-s)) ^ 2)
        (2 * (1 - Real.exp (-t)) * Real.exp (-t)) t := by
      have h1 : HasDerivAt (fun s => 1 - Real.exp (-s)) (Real.exp (-t)) t :=
        ((hasDerivAt_const t (1 : ℝ)).sub hexp_neg).congr_deriv (by ring)
      exact (h1.pow 2).congr_deriv (by ring)
    exact (hnum.div hden hne).congr_deriv <| by
      have hexp2 : Real.exp (-2 * t) = Real.exp (-t) * Real.exp (-t) := by
        rw [← Real.exp_add]
        ring_nf
      have hexp1 : Real.exp (-t) * Real.exp t = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      rw [hexp2]
      have hne1 : 1 - Real.exp (-t) ≠ 0 := ne_of_gt hpos
      field_simp [hne1]
      calc
        t * (1 - Real.exp (-t)) - (1 - Real.exp (-t) * (1 + t)) * 2
          = (t - 2) * 1 + (t + 2) * Real.exp (-t) := by ring
        _ = (t - 2) * (Real.exp (-t) * Real.exp t) + (t + 2) * Real.exp (-t) := by rw [hexp1]
        _ = Real.exp (-t) * ((t - 2) * Real.exp t + (t + 2)) := by ring
  apply strictMonoOn_of_deriv_pos (convex_Ioi 0)
  · exact fun s hs => (hderiv s hs).continuousAt.continuousWithinAt
  · intro s hs
    rw [interior_Ioi] at hs
    rw [(hderiv s hs).deriv]
    exact div_pos (mul_pos (Real.exp_pos _) (aux_poly_exp_pos hs))
      (pow_pos (one_sub_exp_neg_pos hs) 3)

private lemma psi_quad_ineq {a b c d : ℝ}
    (ha : 0 < a) (hab : a < b) (hac : a < c) (hsum : b + c < a + d) :
    psi b + psi c < psi a + psi d := by
  set δ := b - a
  have hδ : 0 < δ := by linarith
  set u := c + δ
  have hud : u < d := by dsimp [u, δ]; linarith
  have hu : 0 < u := by linarith
  have hd : 0 < d := by linarith
  have hpsi_ud : psi u < psi d := strictMonoOn_psi hu hd hud
  let g : ℝ → ℝ := fun s => psi (s + δ) - psi s
  have hg_deriv : ∀ s > 0, HasDerivAt g (psiDeriv (s + δ) - psiDeriv s) s := by
    intro s hs
    have h1 : HasDerivAt (fun t => psi (t + δ)) (psiDeriv (s + δ)) s := by
      have hcomp := ((hasDerivAt_psi (by linarith : 0 < s + δ)).comp s
        ((hasDerivAt_id' s).add_const δ)).congr_deriv (by ring)
      exact hcomp
    exact h1.sub (hasDerivAt_psi hs)
  have hg_strict : StrictMonoOn g (Set.Ioi 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioi 0)
    · exact fun s hs => (hg_deriv s hs).continuousAt.continuousWithinAt
    · intro s hs
      rw [interior_Ioi] at hs
      have hs0 : 0 < s := hs
      rw [(hg_deriv s hs0).deriv]
      have hlt := strictMonoOn_psiDeriv hs0 (by linarith : 0 < s + δ) (by linarith : s < s + δ)
      linarith
  have hgac : g a < g c := hg_strict ha (by linarith : 0 < c) hac
  have hga : g a = psi b - psi a := by dsimp [g, δ]; ring_nf
  have hgc : g c = psi u - psi c := by dsimp [g, u]
  rw [hga, hgc] at hgac
  linarith

private lemma hasDerivAt_log_rpow_sub_one {a r : ℝ} (ha : 1 < a) (hr : 0 < r) :
    HasDerivAt (fun t => Real.log (a ^ t - 1)) ((1 / r) * psi (r * Real.log a)) r := by
  have ha0 : 0 < a := by linarith
  have hloga : 0 < Real.log a := Real.log_pos ha
  have har : 1 < a ^ r := Real.one_lt_rpow ha hr
  have hne : a ^ r - 1 ≠ 0 := by linarith
  have hpow : HasDerivAt (fun t => a ^ t) (a ^ r * Real.log a) r :=
    ((hasDerivAt_id' r).const_rpow ha0).congr_deriv (by ring)
  have hsub : HasDerivAt (fun t => a ^ t - 1) (a ^ r * Real.log a) r := hpow.sub_const 1
  have hlog := hsub.log hne
  exact hlog.congr_deriv <| by
    dsimp [psi]
    have hexp : a ^ r = Real.exp (r * Real.log a) := by
      rw [Real.rpow_def_of_pos ha0, mul_comm]
    have hsub_ne : Real.exp (r * Real.log a) - 1 ≠ 0 := by
      rw [← hexp]
      exact hne
    have hpos : 0 < 1 - Real.exp (-(r * Real.log a)) :=
      one_sub_exp_neg_pos (mul_pos hr hloga)
    have hne2 : 1 - Real.exp (-(r * Real.log a)) ≠ 0 := ne_of_gt hpos
    have hrne : r ≠ 0 := ne_of_gt hr
    have hexp_mul : Real.exp (r * Real.log a) * Real.exp (-(r * Real.log a)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [hexp]
    field_simp [hsub_ne, hne2, hrne]
    nlinarith [hexp_mul]

private lemma rpow_quad_pos_of_ge_one {x y z w r : ℝ}
    (hx : 1 < x) (hxy : x < y) (hxz : x < z) (hyz : y * z < x * w)
    (h1 : (y - 1) * (z - 1) < (x - 1) * (w - 1)) (hr : 1 ≤ r) :
    (y ^ r - 1) * (z ^ r - 1) < (x ^ r - 1) * (w ^ r - 1) := by
  have hy : 1 < y := lt_trans hx hxy
  have hz : 1 < z := lt_trans hx hxz
  have hw : 1 < w := by
    have : x * 1 < x * w := lt_trans (by nlinarith) hyz
    exact lt_of_mul_lt_mul_left this (by linarith)
  let H : ℝ → ℝ := fun t =>
    Real.log (x ^ t - 1) + Real.log (w ^ t - 1) -
    Real.log (y ^ t - 1) - Real.log (z ^ t - 1)
  have hH_deriv : ∀ t > 0, HasDerivAt H
      ((1 / t) * (psi (t * Real.log x) + psi (t * Real.log w) -
                  psi (t * Real.log y) - psi (t * Real.log z))) t := by
    intro t ht
    have hx' := hasDerivAt_log_rpow_sub_one hx ht
    have hw' := hasDerivAt_log_rpow_sub_one hw ht
    have hy' := hasDerivAt_log_rpow_sub_one hy ht
    have hz' := hasDerivAt_log_rpow_sub_one hz ht
    exact (((hx'.add hw').sub hy').sub hz').congr_deriv (by ring)
  have hH_strict : StrictMonoOn H (Set.Ioi 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioi 0)
    · exact fun t ht => (hH_deriv t ht).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ioi] at ht
      have ht0 : 0 < t := ht
      rw [(hH_deriv t ht0).deriv]
      apply mul_pos (one_div_pos.mpr ht0)
      have hlogx : 0 < Real.log x := Real.log_pos hx
      have hlogxy : Real.log x < Real.log y := Real.log_lt_log (by linarith) hxy
      have hlogxz : Real.log x < Real.log z := Real.log_lt_log (by linarith) hxz
      have hlogsum : Real.log y + Real.log z < Real.log x + Real.log w := by
        rw [← Real.log_mul (by linarith) (by linarith),
          ← Real.log_mul (by linarith) (by linarith)]
        exact Real.log_lt_log (by positivity) hyz
      have hq := psi_quad_ineq (d := t * Real.log w) (mul_pos ht0 hlogx)
        (mul_lt_mul_of_pos_left hlogxy ht0)
        (mul_lt_mul_of_pos_left hlogxz ht0)
        (by nlinarith)
      linarith
  have hH1 : 0 < H 1 := by
    dsimp [H]
    simp only [Real.rpow_one]
    have hx1 : 0 < x - 1 := by linarith
    have hw1 : 0 < w - 1 := by linarith
    have hy1 : 0 < y - 1 := by linarith
    have hz1 : 0 < z - 1 := by linarith
    have hlog : Real.log ((y - 1) * (z - 1)) < Real.log ((x - 1) * (w - 1)) :=
      Real.log_lt_log (mul_pos hy1 hz1) h1
    rw [Real.log_mul hy1.ne' hz1.ne', Real.log_mul hx1.ne' hw1.ne'] at hlog
    linarith
  have hHr : 0 < H r := by
    rcases eq_or_lt_of_le hr with rfl | hlt
    · exact hH1
    · exact lt_trans hH1 (hH_strict (by norm_num : (1 : ℝ) ∈ Set.Ioi 0)
        (show (0 : ℝ) < r by linarith) hlt)
  dsimp [H] at hHr
  have hr0 : 0 < r := by linarith
  have hxr : 0 < x ^ r - 1 := sub_pos.mpr (Real.one_lt_rpow hx hr0)
  have hwr : 0 < w ^ r - 1 := sub_pos.mpr (Real.one_lt_rpow hw hr0)
  have hyr : 0 < y ^ r - 1 := sub_pos.mpr (Real.one_lt_rpow hy hr0)
  have hzr : 0 < z ^ r - 1 := sub_pos.mpr (Real.one_lt_rpow hz hr0)
  have hlog : Real.log ((y ^ r - 1) * (z ^ r - 1)) < Real.log ((x ^ r - 1) * (w ^ r - 1)) := by
    rw [Real.log_mul hyr.ne' hzr.ne', Real.log_mul hxr.ne' hwr.ne']
    linarith
  exact (Real.log_lt_log_iff (mul_pos hyr hzr) (mul_pos hxr hwr)).mp hlog

private lemma part3 (a b : Fin 3 → ℕ)
    (ha : StrictMono a) (hb : StrictMono b) (hba : ∀ i j, b j < a i)
    (r : ℝ) (hr : 1 ≤ r) : 0 < minor a b r := by
  set M : Fin 3 → Fin 3 → ℝ := fun i j => ((a i).choose (b j) : ℝ)
  have hMpos : ∀ i j, 0 < M i j := fun i j => by
    dsimp [M]
    exact_mod_cast Nat.choose_pos (le_of_lt (hba i j))
  set x : ℝ := (M 1 1 * M 0 0) / (M 1 0 * M 0 1)
  set y : ℝ := (M 1 2 * M 0 0) / (M 1 0 * M 0 2)
  set z : ℝ := (M 2 1 * M 0 0) / (M 2 0 * M 0 1)
  set w : ℝ := (M 2 2 * M 0 0) / (M 2 0 * M 0 2)
  have ha01 : a 0 < a 1 := ha (by decide : (0 : Fin 3) < 1)
  have ha12 : a 1 < a 2 := ha (by decide : (1 : Fin 3) < 2)
  have hb01 : b 0 < b 1 := hb (by decide : (0 : Fin 3) < 1)
  have hb12 : b 1 < b 2 := hb (by decide : (1 : Fin 3) < 2)
  have h00 : 0 < M 0 0 := hMpos 0 0
  have h01 : 0 < M 0 1 := hMpos 0 1
  have h02 : 0 < M 0 2 := hMpos 0 2
  have h10 : 0 < M 1 0 := hMpos 1 0
  have h11 : 0 < M 1 1 := hMpos 1 1
  have h12 : 0 < M 1 2 := hMpos 1 2
  have h20 : 0 < M 2 0 := hMpos 2 0
  have h21 : 0 < M 2 1 := hMpos 2 1
  have h22 : 0 < M 2 2 := hMpos 2 2
  have hx : 1 < x := by
    dsimp [x]
    rw [one_lt_div (mul_pos h10 h01)]
    have := pascal_minor2_pos ha01 hb01 (le_of_lt (hba 0 1))
    dsimp [M]
    linarith
  have hxy : x < y := by
    dsimp [x, y]
    rw [div_lt_div_iff₀ (mul_pos h10 h01) (mul_pos h10 h02)]
    have hlt := pascal_minor2_pos ha01 hb12 (le_of_lt (hba 0 2))
    dsimp [M]
    nlinarith [mul_pos h00 h10]
  have hxz : x < z := by
    dsimp [x, z]
    rw [div_lt_div_iff₀ (mul_pos h10 h01) (mul_pos h20 h01)]
    have hlt := pascal_minor2_pos ha12 hb01 (le_of_lt (hba 1 1))
    dsimp [M]
    nlinarith [mul_pos h00 h01]
  have hyz : y * z < x * w := by
    dsimp [x, y, z, w]
    have h1 : (M 1 2 * M 0 0) / (M 1 0 * M 0 2) * ((M 2 1 * M 0 0) / (M 2 0 * M 0 1)) =
        (M 0 0 ^ 2 / (M 1 0 * M 2 0 * M 0 1 * M 0 2)) * (M 1 2 * M 2 1) := by ring
    have h2 : (M 1 1 * M 0 0) / (M 1 0 * M 0 1) * ((M 2 2 * M 0 0) / (M 2 0 * M 0 2)) =
        (M 0 0 ^ 2 / (M 1 0 * M 2 0 * M 0 1 * M 0 2)) * (M 1 1 * M 2 2) := by ring
    rw [h1, h2]
    apply mul_lt_mul_of_pos_left
    · exact pascal_minor2_pos ha12 hb12 (le_of_lt (hba 1 2))
    · positivity
  have hminor_eq : ∀ t : ℝ, minor a b t =
      (M 1 0 * M 2 0 * M 0 1 * M 0 2 / M 0 0) ^ t *
      ((x ^ t - 1) * (w ^ t - 1) - (y ^ t - 1) * (z ^ t - 1)) := by
    intro t
    unfold minor
    rw [Matrix.det_fin_three]
    simp only [Matrix.of_apply]
    change M 0 0 ^ t * M 1 1 ^ t * M 2 2 ^ t -
      M 0 0 ^ t * M 1 2 ^ t * M 2 1 ^ t -
      M 0 1 ^ t * M 1 0 ^ t * M 2 2 ^ t +
      M 0 1 ^ t * M 1 2 ^ t * M 2 0 ^ t +
      M 0 2 ^ t * M 1 0 ^ t * M 2 1 ^ t -
      M 0 2 ^ t * M 1 1 ^ t * M 2 0 ^ t = _
    have hC : (M 1 0 * M 2 0 * M 0 1 * M 0 2 / M 0 0) ^ t =
        M 1 0 ^ t * M 2 0 ^ t * M 0 1 ^ t * M 0 2 ^ t / M 0 0 ^ t := by
      rw [Real.div_rpow (by positivity) h00.le,
        Real.mul_rpow (by positivity) h02.le,
        Real.mul_rpow (by positivity) h01.le,
        Real.mul_rpow h10.le h20.le]
    have hxt : x ^ t = M 1 1 ^ t * M 0 0 ^ t / (M 1 0 ^ t * M 0 1 ^ t) := by
      dsimp [x]
      rw [Real.div_rpow (by positivity) (by positivity),
        Real.mul_rpow h11.le h00.le, Real.mul_rpow h10.le h01.le]
    have hyt : y ^ t = M 1 2 ^ t * M 0 0 ^ t / (M 1 0 ^ t * M 0 2 ^ t) := by
      dsimp [y]
      rw [Real.div_rpow (by positivity) (by positivity),
        Real.mul_rpow h12.le h00.le, Real.mul_rpow h10.le h02.le]
    have hzt : z ^ t = M 2 1 ^ t * M 0 0 ^ t / (M 2 0 ^ t * M 0 1 ^ t) := by
      dsimp [z]
      rw [Real.div_rpow (by positivity) (by positivity),
        Real.mul_rpow h21.le h00.le, Real.mul_rpow h20.le h01.le]
    have hwt : w ^ t = M 2 2 ^ t * M 0 0 ^ t / (M 2 0 ^ t * M 0 2 ^ t) := by
      dsimp [w]
      rw [Real.div_rpow (by positivity) (by positivity),
        Real.mul_rpow h22.le h00.le, Real.mul_rpow h20.le h02.le]
    rw [hC, hxt, hyt, hzt, hwt]
    have h00t : M 0 0 ^ t ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos h00 t)
    have h01t : M 0 1 ^ t ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos h01 t)
    have h02t : M 0 2 ^ t ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos h02 t)
    have h10t : M 1 0 ^ t ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos h10 t)
    have h20t : M 2 0 ^ t ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos h20 t)
    field_simp [h00t, h01t, h02t, h10t, h20t]
    ring
  have h1pos : 0 < minor a b 1 := minor_three_one_pos a b ha hb hba
  rw [hminor_eq 1, Real.rpow_one, Real.rpow_one, Real.rpow_one, Real.rpow_one, Real.rpow_one] at h1pos
  have h1quad : (y - 1) * (z - 1) < (x - 1) * (w - 1) := by
    have hC1 : 0 < M 1 0 * M 2 0 * M 0 1 * M 0 2 / M 0 0 := by positivity
    linarith [pos_of_mul_pos_right h1pos hC1.le]
  rw [hminor_eq r]
  apply mul_pos (Real.rpow_pos_of_pos (by positivity) r)
  linarith [rpow_quad_pos_of_ge_one hx hxy hxz hyz h1quad hr]

/-! ### Part 2: Counterexample minor ![3,4,5] ![0,1,2] -/

private lemma log_ratio_bounds {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    2 * t + 2 / 3 * t ^ 3 ≤ Real.log ((1 + t) / (1 - t)) ∧
    Real.log ((1 + t) / (1 - t)) ≤ 2 * t + 2 / 3 * t ^ 3 + 8 / 15 * t ^ 5 := by
  have hderiv_log : ∀ s ∈ Set.Icc (0 : ℝ) (1 / 2),
      HasDerivAt (fun u => Real.log ((1 + u) / (1 - u))) (2 / (1 - s ^ 2)) s := by
    intro s hs
    have h1 : 0 < 1 + s := by linarith [hs.1]
    have h2 : 0 < 1 - s := by linarith [hs.2]
    have hsub : 1 - s ^ 2 ≠ 0 := by nlinarith [hs.1, hs.2]
    have hq : HasDerivAt (fun u => (1 + u) / (1 - u)) (2 / (1 - s) ^ 2) s := by
      have ha : HasDerivAt (fun u => 1 + u) 1 s := (hasDerivAt_id s).const_add 1
      have hb : HasDerivAt (fun u => 1 - u) (-1) s :=
        ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).congr_deriv (by ring)
      exact (ha.div hb h2.ne').congr_deriv (by ring)
    exact (hq.log (div_pos h1 h2).ne').congr_deriv <| by
      field_simp [h1.ne', h2.ne', hsub]
      ring
  constructor
  · let f : ℝ → ℝ := fun u => Real.log ((1 + u) / (1 - u)) - (2 * u + 2 / 3 * u ^ 3)
    have hf_deriv : ∀ s ∈ Set.Icc (0 : ℝ) (1 / 2),
        HasDerivAt f (2 * s ^ 4 / (1 - s ^ 2)) s := by
      intro s hs
      have hsub : 1 - s ^ 2 ≠ 0 := by nlinarith [hs.1, hs.2]
      have hp : HasDerivAt (fun u => 2 * u + 2 / 3 * u ^ 3) (2 + 2 * s ^ 2) s := by
        have h1 : HasDerivAt (fun u => 2 * u) 2 s :=
          ((hasDerivAt_id' s).const_mul 2).congr_deriv (by ring)
        have h2 : HasDerivAt (fun u => 2 / 3 * u ^ 3) (2 * s ^ 2) s :=
          (((hasDerivAt_id' s).pow 3).const_mul (2 / 3 : ℝ)).congr_deriv (by ring)
        exact h1.add h2
      exact ((hderiv_log s hs).sub hp).congr_deriv <| by
        field_simp [hsub]
        ring
    have hf_mono : MonotoneOn f (Set.Icc 0 (1 / 2)) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
      · exact fun s hs => (hf_deriv s hs).continuousAt.continuousWithinAt
      · exact fun s hs => (hf_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt
      · intro s hs
        have hs' := interior_subset hs
        rw [(hf_deriv s hs').deriv]
        have hden : 0 < 1 - s ^ 2 := by nlinarith [hs'.1, hs'.2]
        exact div_nonneg (by positivity) hden.le
    have h0 : f 0 = 0 := by dsimp [f]; simp
    have hle := hf_mono ⟨le_rfl, by norm_num⟩ ⟨ht0, ht1⟩ ht0
    rw [h0] at hle
    dsimp [f] at hle
    linarith
  · let g : ℝ → ℝ := fun u => (2 * u + 2 / 3 * u ^ 3 + 8 / 15 * u ^ 5) -
        Real.log ((1 + u) / (1 - u))
    have hg_deriv : ∀ s ∈ Set.Icc (0 : ℝ) (1 / 2),
        HasDerivAt g (2 / 3 * s ^ 4 * (1 - 4 * s ^ 2) / (1 - s ^ 2)) s := by
      intro s hs
      have hsub : 1 - s ^ 2 ≠ 0 := by nlinarith [hs.1, hs.2]
      have hp : HasDerivAt (fun u => 2 * u + 2 / 3 * u ^ 3 + 8 / 15 * u ^ 5)
          (2 + 2 * s ^ 2 + 8 / 3 * s ^ 4) s := by
        have h1 : HasDerivAt (fun u => 2 * u) 2 s :=
          ((hasDerivAt_id' s).const_mul 2).congr_deriv (by ring)
        have h2 : HasDerivAt (fun u => 2 / 3 * u ^ 3) (2 * s ^ 2) s :=
          (((hasDerivAt_id' s).pow 3).const_mul (2 / 3 : ℝ)).congr_deriv (by ring)
        have h3 : HasDerivAt (fun u => 8 / 15 * u ^ 5) (8 / 3 * s ^ 4) s :=
          (((hasDerivAt_id' s).pow 5).const_mul (8 / 15 : ℝ)).congr_deriv (by ring)
        exact (h1.add h2).add h3
      exact (hp.sub (hderiv_log s hs)).congr_deriv <| by
        field_simp [hsub]
        ring
    have hg_mono : MonotoneOn g (Set.Icc 0 (1 / 2)) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
      · exact fun s hs => (hg_deriv s hs).continuousAt.continuousWithinAt
      · exact fun s hs => (hg_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt
      · intro s hs
        have hs' := interior_subset hs
        rw [(hg_deriv s hs').deriv]
        have hden : 0 < 1 - s ^ 2 := by nlinarith [hs'.1, hs'.2]
        have hnum : 0 ≤ 1 - 4 * s ^ 2 := by nlinarith [hs'.1, hs'.2]
        exact div_nonneg (mul_nonneg (by positivity) hnum) hden.le
    have h0 : g 0 = 0 := by dsimp [g]; simp
    have hle := hg_mono ⟨le_rfl, by norm_num⟩ ⟨ht0, ht1⟩ ht0
    rw [h0] at hle
    dsimp [g] at hle
    linarith

private lemma log_ineq_counterexample :
    Real.log (4 / 3) * Real.log (10 / 3) < Real.log 2 * Real.log (5 / 3) := by
  have h43 : Real.log (4 / 3) ≤ 2 * (1 / 7 : ℝ) + 2 / 3 * (1 / 7 : ℝ) ^ 3 +
      8 / 15 * (1 / 7 : ℝ) ^ 5 := by
    have h := (log_ratio_bounds (t := (1 / 7 : ℝ)) (by norm_num) (by norm_num)).2
    have heq : (1 + (1 / 7 : ℝ)) / (1 - (1 / 7 : ℝ)) = 4 / 3 := by norm_num
    rw [heq] at h
    exact h
  have h53_lo : 2 * (1 / 4 : ℝ) + 2 / 3 * (1 / 4 : ℝ) ^ 3 ≤ Real.log (5 / 3) := by
    have h := (log_ratio_bounds (t := (1 / 4 : ℝ)) (by norm_num) (by norm_num)).1
    have heq : (1 + (1 / 4 : ℝ)) / (1 - (1 / 4 : ℝ)) = 5 / 3 := by norm_num
    rw [heq] at h
    exact h
  have h53_hi : Real.log (5 / 3) ≤ 2 * (1 / 4 : ℝ) + 2 / 3 * (1 / 4 : ℝ) ^ 3 +
      8 / 15 * (1 / 4 : ℝ) ^ 5 := by
    have h := (log_ratio_bounds (t := (1 / 4 : ℝ)) (by norm_num) (by norm_num)).2
    have heq : (1 + (1 / 4 : ℝ)) / (1 - (1 / 4 : ℝ)) = 5 / 3 := by norm_num
    rw [heq] at h
    exact h
  have h2_lo : 2 * (1 / 3 : ℝ) + 2 / 3 * (1 / 3 : ℝ) ^ 3 ≤ Real.log 2 := by
    have h := (log_ratio_bounds (t := (1 / 3 : ℝ)) (by norm_num) (by norm_num)).1
    have heq : (1 + (1 / 3 : ℝ)) / (1 - (1 / 3 : ℝ)) = 2 := by norm_num
    rw [heq] at h
    exact h
  have h2_hi : Real.log 2 ≤ 2 * (1 / 3 : ℝ) + 2 / 3 * (1 / 3 : ℝ) ^ 3 +
      8 / 15 * (1 / 3 : ℝ) ^ 5 := by
    have h := (log_ratio_bounds (t := (1 / 3 : ℝ)) (by norm_num) (by norm_num)).2
    have heq : (1 + (1 / 3 : ℝ)) / (1 - (1 / 3 : ℝ)) = 2 := by norm_num
    rw [heq] at h
    exact h
  have h103 : Real.log (10 / 3) = Real.log 2 + Real.log (5 / 3) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have h43_pos : 0 < Real.log (4 / 3) := Real.log_pos (by norm_num)
  rw [h103]
  nlinarith

private lemma minor_345_formula (r : ℝ) :
    minor ![3, 4, 5] ![0, 1, 2] r =
      ((4 : ℝ) ^ r - (3 : ℝ) ^ r) * ((10 : ℝ) ^ r - (3 : ℝ) ^ r) -
      ((6 : ℝ) ^ r - (3 : ℝ) ^ r) * ((5 : ℝ) ^ r - (3 : ℝ) ^ r) := by
  unfold minor
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply]
  have h00 : (((![3, 4, 5] : Fin 3 → ℕ) 0).choose ((![0, 1, 2] : Fin 3 → ℕ) 0) : ℝ) = 1 := by
    exact_mod_cast (by decide : Nat.choose 3 0 = 1)
  have h01 : (((![3, 4, 5] : Fin 3 → ℕ) 0).choose ((![0, 1, 2] : Fin 3 → ℕ) 1) : ℝ) = 3 := by
    exact_mod_cast (by decide : Nat.choose 3 1 = 3)
  have h02 : (((![3, 4, 5] : Fin 3 → ℕ) 0).choose ((![0, 1, 2] : Fin 3 → ℕ) 2) : ℝ) = 3 := by
    exact_mod_cast (by decide : Nat.choose 3 2 = 3)
  have h10 : (((![3, 4, 5] : Fin 3 → ℕ) 1).choose ((![0, 1, 2] : Fin 3 → ℕ) 0) : ℝ) = 1 := by
    exact_mod_cast (by decide : Nat.choose 4 0 = 1)
  have h11 : (((![3, 4, 5] : Fin 3 → ℕ) 1).choose ((![0, 1, 2] : Fin 3 → ℕ) 1) : ℝ) = 4 := by
    exact_mod_cast (by decide : Nat.choose 4 1 = 4)
  have h12 : (((![3, 4, 5] : Fin 3 → ℕ) 1).choose ((![0, 1, 2] : Fin 3 → ℕ) 2) : ℝ) = 6 := by
    exact_mod_cast (by decide : Nat.choose 4 2 = 6)
  have h20 : (((![3, 4, 5] : Fin 3 → ℕ) 2).choose ((![0, 1, 2] : Fin 3 → ℕ) 0) : ℝ) = 1 := by
    exact_mod_cast (by decide : Nat.choose 5 0 = 1)
  have h21 : (((![3, 4, 5] : Fin 3 → ℕ) 2).choose ((![0, 1, 2] : Fin 3 → ℕ) 1) : ℝ) = 5 := by
    exact_mod_cast (by decide : Nat.choose 5 1 = 5)
  have h22 : (((![3, 4, 5] : Fin 3 → ℕ) 2).choose ((![0, 1, 2] : Fin 3 → ℕ) 2) : ℝ) = 10 := by
    exact_mod_cast (by decide : Nat.choose 5 2 = 10)
  rw [h00, h01, h02, h10, h11, h12, h20, h21, h22, Real.one_rpow]
  ring

private lemma tendsto_rpow_sub_one_div (c : ℝ) (hc : 0 < c) :
    Tendsto (fun r : ℝ => (c ^ r - 1) / r) (𝓝[>] 0) (𝓝 (Real.log c)) := by
  have hd : HasDerivAt (fun r : ℝ => c ^ r) (Real.log c) 0 := by
    have h := (hasDerivAt_id (0 : ℝ)).const_rpow hc
    simpa [Real.rpow_zero] using h
  have hslope := hd.tendsto_slope_zero_right
  simpa [Real.rpow_zero, smul_eq_mul, div_eq_inv_mul] using hslope

private lemma part2 :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ minor ![3, 4, 5] ![0, 1, 2] r < 0 ∧
      ∃ s ∈ Set.Ioo r 1, minor ![3, 4, 5] ![0, 1, 2] s = 0 := by
  set L : ℝ := Real.log (4 / 3) * Real.log (10 / 3) - Real.log 2 * Real.log (5 / 3)
  have hL : L < 0 := sub_neg.mpr log_ineq_counterexample
  let q : ℝ → ℝ := fun r =>
    (((4 / 3 : ℝ) ^ r - 1) / r) * (((10 / 3 : ℝ) ^ r - 1) / r) -
    (((2 : ℝ) ^ r - 1) / r) * (((5 / 3 : ℝ) ^ r - 1) / r)
  have hq_tendsto : Tendsto q (𝓝[>] 0) (𝓝 L) := by
    have h1 := tendsto_rpow_sub_one_div (4 / 3) (by norm_num)
    have h2 := tendsto_rpow_sub_one_div (10 / 3) (by norm_num)
    have h3 := tendsto_rpow_sub_one_div 2 (by norm_num)
    have h4 := tendsto_rpow_sub_one_div (5 / 3) (by norm_num)
    exact (h1.mul h2).sub (h3.mul h4)
  have hneg_ev : ∀ᶠ r in 𝓝[>] (0 : ℝ), q r < 0 :=
    hq_tendsto.eventually (Iio_mem_nhds hL)
  have hlt1_ev : ∀ᶠ r in 𝓝[>] (0 : ℝ), r < 1 :=
    eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds (by norm_num))
  have hpos_ev : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
  obtain ⟨r, hr0, hr1, hqr⟩ := (hpos_ev.and (hlt1_ev.and hneg_ev)).exists
  have hminor_r : minor ![3, 4, 5] ![0, 1, 2] r < 0 := by
    rw [minor_345_formula]
    have h3r : 0 < (3 : ℝ) ^ r := Real.rpow_pos_of_pos (by norm_num) r
    have heq : ((4 : ℝ) ^ r - (3 : ℝ) ^ r) * ((10 : ℝ) ^ r - (3 : ℝ) ^ r) -
        ((6 : ℝ) ^ r - (3 : ℝ) ^ r) * ((5 : ℝ) ^ r - (3 : ℝ) ^ r) =
        ((3 : ℝ) ^ r) ^ 2 * r ^ 2 * q r := by
      dsimp [q]
      have h43 : (4 / 3 : ℝ) ^ r = (4 : ℝ) ^ r / (3 : ℝ) ^ r :=
        Real.div_rpow (by norm_num : (0 : ℝ) ≤ 4) (by norm_num : (0 : ℝ) ≤ 3) r
      have h103 : (10 / 3 : ℝ) ^ r = (10 : ℝ) ^ r / (3 : ℝ) ^ r :=
        Real.div_rpow (by norm_num : (0 : ℝ) ≤ 10) (by norm_num : (0 : ℝ) ≤ 3) r
      have h2 : (2 : ℝ) ^ r = (6 : ℝ) ^ r / (3 : ℝ) ^ r := by
        have : (2 : ℝ) = 6 / 3 := by norm_num
        rw [this, Real.div_rpow (by norm_num : (0 : ℝ) ≤ 6) (by norm_num : (0 : ℝ) ≤ 3) r]
      have h53 : (5 / 3 : ℝ) ^ r = (5 : ℝ) ^ r / (3 : ℝ) ^ r :=
        Real.div_rpow (by norm_num : (0 : ℝ) ≤ 5) (by norm_num : (0 : ℝ) ≤ 3) r
      rw [h43, h103, h2, h53]
      field_simp [h3r.ne', hr0.ne']
    rw [heq]
    exact mul_neg_of_pos_of_neg (mul_pos (sq_pos_of_pos h3r) (sq_pos_of_pos hr0)) hqr
  have hminor_1 : minor ![3, 4, 5] ![0, 1, 2] 1 = 1 := by
    rw [minor_345_formula]
    norm_num
  have hcont : Continuous (minor ![3, 4, 5] ![0, 1, 2]) := by
    have hfn : minor ![3, 4, 5] ![0, 1, 2] = fun t =>
        ((4 : ℝ) ^ t - (3 : ℝ) ^ t) * ((10 : ℝ) ^ t - (3 : ℝ) ^ t) -
        ((6 : ℝ) ^ t - (3 : ℝ) ^ t) * ((5 : ℝ) ^ t - (3 : ℝ) ^ t) :=
      funext minor_345_formula
    rw [hfn]
    have hc3 : Continuous (fun t : ℝ => (3 : ℝ) ^ t) := Real.continuous_const_rpow (by norm_num)
    have hc4 : Continuous (fun t : ℝ => (4 : ℝ) ^ t) := Real.continuous_const_rpow (by norm_num)
    have hc5 : Continuous (fun t : ℝ => (5 : ℝ) ^ t) := Real.continuous_const_rpow (by norm_num)
    have hc6 : Continuous (fun t : ℝ => (6 : ℝ) ^ t) := Real.continuous_const_rpow (by norm_num)
    have hc10 : Continuous (fun t : ℝ => (10 : ℝ) ^ t) := Real.continuous_const_rpow (by norm_num)
    exact ((hc4.sub hc3).mul (hc10.sub hc3)).sub ((hc6.sub hc3).mul (hc5.sub hc3))
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (minor ![3, 4, 5] ![0, 1, 2] r) (minor ![3, 4, 5] ![0, 1, 2] 1) := by
    rw [hminor_1]
    exact ⟨hminor_r, by norm_num⟩
  obtain ⟨s, hs, hms⟩ := intermediate_value_Ioo hr1.le hcont.continuousOn h0_mem
  exact ⟨r, hr0, hr1, hminor_r, s, hs, hms⟩

/-! ### Part 4: Eventual positivity for all separated k x k minors -/

private lemma strictMono_perm_eq_one {k : ℕ} (σ : Equiv.Perm (Fin k)) (h : StrictMono σ) :
    σ = 1 := by
  have hle : ∀ i : Fin k, i ≤ σ i := by
    intro i
    obtain ⟨n, hn⟩ := i
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      have hn' : n < k := Nat.lt_of_succ_lt hn
      have h1 : (⟨n, hn'⟩ : Fin k) ≤ σ ⟨n, hn'⟩ := ih hn'
      have h2 : σ ⟨n, hn'⟩ < σ ⟨n + 1, hn⟩ := h (Nat.lt_succ_self n)
      exact Nat.succ_le_of_lt (lt_of_le_of_lt h1 h2)
  have hge : ∀ i : Fin k, σ i ≤ i := by
    intro i
    have hinv : StrictMono σ.symm := by
      intro x y hxy
      by_contra hle'
      push Not at hle'
      rcases eq_or_lt_of_le hle' with heq | hlt
      · exact hxy.ne (σ.symm.injective heq.symm)
      · have := h hlt
        simp at this
        exact lt_asymm hxy this
    have h1 : ∀ j : Fin k, j ≤ σ.symm j := by
      intro j
      obtain ⟨n, hn⟩ := j
      induction n with
      | zero => exact Nat.zero_le _
      | succ n ih =>
        have hn' : n < k := Nat.lt_of_succ_lt hn
        have h1' : (⟨n, hn'⟩ : Fin k) ≤ σ.symm ⟨n, hn'⟩ := ih hn'
        have h2' : σ.symm ⟨n, hn'⟩ < σ.symm ⟨n + 1, hn⟩ := hinv (Nat.lt_succ_self n)
        exact Nat.succ_le_of_lt (lt_of_le_of_lt h1' h2')
    have := h1 (σ i)
    simpa using this
  ext i
  exact le_antisymm (hge i) (hle i)

private lemma exists_adjacent_inversion {k : ℕ} (σ : Equiv.Perm (Fin k)) (hσ : σ ≠ 1) :
    ∃ (i : Fin k) (hi : i.val + 1 < k), σ ⟨i.val + 1, hi⟩ < σ i := by
  by_contra h
  push Not at h
  apply hσ
  apply strictMono_perm_eq_one
  intro x y hxy
  have hstep : ∀ d : ℕ, ∀ (a : ℕ) (ha : a + d < k),
      σ ⟨a, by omega⟩ ≤ σ ⟨a + d, ha⟩ := by
    intro d
    induction d with
    | zero => intro a ha; exact le_rfl
    | succ d ih =>
      intro a ha
      have h1 := ih a (by omega)
      have h2 := h ⟨a + d, by omega⟩ ha
      exact le_trans h1 h2
  have hle : σ x ≤ σ y := by
    have := hstep (y.val - x.val) x.val (by omega)
    convert this using 2
    ext; simp; omega
  exact lt_of_le_of_ne hle (fun heq => hxy.ne (σ.injective heq))

private def invSet {k : ℕ} (σ : Equiv.Perm (Fin k)) : Finset (Fin k × Fin k) :=
  (Finset.univ ×ˢ Finset.univ).filter (fun p => p.1 < p.2 ∧ σ p.2 < σ p.1)

private lemma invSet_card_lt_of_adjacent_swap {k : ℕ} (σ : Equiv.Perm (Fin k))
    (i : Fin k) (hi : i.val + 1 < k) (hinv : σ ⟨i.val + 1, hi⟩ < σ i) :
    (invSet (σ * Equiv.swap i ⟨i.val + 1, hi⟩)).card < (invSet σ).card := by
  set j : Fin k := ⟨i.val + 1, hi⟩
  set s := Equiv.swap i j
  set τ := σ * s
  have hij : i < j := Nat.lt_succ_self i.val
  have hij_mem : (i, j) ∈ invSet σ := by
    simp [invSet, hij, hinv]
  suffices hle : (invSet τ).card ≤ ((invSet σ).erase (i, j)).card by
    have hlt := Finset.card_erase_lt_of_mem hij_mem
    omega
  apply Finset.card_le_card_of_injOn (fun p => (s p.1, s p.2))
  · intro p hp
    simp only [Finset.mem_coe, invSet, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
      true_and, Finset.mem_erase] at hp ⊢
    obtain ⟨hp12, hτ⟩ := hp
    have hp_ne_ij : p ≠ (i, j) := by
      intro h
      rw [h] at hτ
      have h1 : τ j = σ i := by simp [τ, s]
      have h2 : τ i = σ j := by simp [τ, s]
      rw [h1, h2] at hτ
      exact lt_asymm hinv hτ
    have hp_ne_ji : p ≠ (j, i) := by
      intro h
      rw [h] at hp12
      exact lt_asymm hij hp12
    have hsp_ne : (s p.1, s p.2) ≠ (i, j) := by
      intro h
      have h1 : s p.1 = i := congrArg Prod.fst h
      have h2 : s p.2 = j := congrArg Prod.snd h
      have h1' : p.1 = j := by
        have := congrArg s h1
        simpa [s] using this
      have h2' : p.2 = i := by
        have := congrArg s h2
        simpa [s] using this
      exact hp_ne_ji (Prod.ext h1' h2')
    have hs12 : s p.1 < s p.2 := by
      by_cases h1i : p.1 = i
      · have h2ne : p.2 ≠ j := fun h2j => hp_ne_ij (Prod.ext h1i h2j)
        have h2gt : j < p.2 := by
          have : i.val < p.2.val := h1i ▸ hp12
          have : p.2.val ≠ i.val + 1 := fun hv => h2ne (Fin.ext hv)
          exact Nat.lt_of_le_of_ne (Nat.succ_le_of_lt ‹i.val < p.2.val›) (Ne.symm this)
        have h2ne_i : p.2 ≠ i := by
          intro h2i
          rw [h1i, h2i] at hp12
          exact lt_irrefl i hp12
        rw [h1i, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h2ne_i h2ne]
        exact h2gt
      · by_cases h1j : p.1 = j
        · have h2gt : j < p.2 := h1j ▸ hp12
          have h2ne_i : p.2 ≠ i := ne_of_gt (lt_trans hij h2gt)
          have h2ne_j : p.2 ≠ j := ne_of_gt h2gt
          rw [h1j, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h2ne_i h2ne_j]
          exact lt_trans hij h2gt
        · rw [Equiv.swap_apply_of_ne_of_ne h1i h1j]
          by_cases h2i : p.2 = i
          · rw [h2i, Equiv.swap_apply_left]
            exact lt_trans (h2i ▸ hp12) hij
          · by_cases h2j : p.2 = j
            · have h1lt : p.1 < i := by
                rw [h2j] at hp12
                have hne : p.1.val ≠ i.val := fun hv => h1i (Fin.ext hv)
                exact Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hp12) hne
              rw [h2j, Equiv.swap_apply_right]
              exact h1lt
            · rw [Equiv.swap_apply_of_ne_of_ne h2i h2j]
              exact hp12
    exact ⟨hsp_ne, hs12, hτ⟩
  · intro p₁ _ p₂ _ heq
    have h1 : s p₁.1 = s p₂.1 := congrArg Prod.fst heq
    have h2 : s p₁.2 = s p₂.2 := congrArg Prod.snd heq
    exact Prod.ext (s.injective h1) (s.injective h2)

private lemma perm_prod_lt_one {k : ℕ} (a b : Fin k → ℕ)
    (ha : StrictMono a) (hb : StrictMono b) (hba : ∀ i j, b j < a i) :
    ∀ σ : Equiv.Perm (Fin k), σ ≠ 1 →
      ∏ i : Fin k, ((a i).choose (b (σ i)) : ℝ) <
      ∏ i : Fin k, ((a i).choose (b i) : ℝ) := by
  have hstrong : ∀ n : ℕ, ∀ σ : Equiv.Perm (Fin k), (invSet σ).card = n → σ ≠ 1 →
      ∏ i : Fin k, ((a i).choose (b (σ i)) : ℝ) <
      ∏ i : Fin k, ((a i).choose (b i) : ℝ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro σ hcard hσ
      obtain ⟨i, hi, hinv⟩ := exists_adjacent_inversion σ hσ
      set j : Fin k := ⟨i.val + 1, hi⟩
      set τ := σ * Equiv.swap i j
      have hij : i ≠ j := ne_of_lt (Nat.lt_succ_self i.val)
      have hstep : ∏ m : Fin k, ((a m).choose (b (σ m)) : ℝ) <
          ∏ m : Fin k, ((a m).choose (b (τ m)) : ℝ) := by
        have hsplit : ∀ π : Equiv.Perm (Fin k),
            ∏ m : Fin k, ((a m).choose (b (π m)) : ℝ) =
            ((a i).choose (b (π i)) : ℝ) * ((a j).choose (b (π j)) : ℝ) *
            ∏ m ∈ (Finset.univ.erase i).erase j, ((a m).choose (b (π m)) : ℝ) := by
          intro π
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
          have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
          rw [← Finset.mul_prod_erase (Finset.univ.erase i) _ hj_mem]
          ring
        rw [hsplit σ, hsplit τ]
        have hrest : ∏ m ∈ (Finset.univ.erase i).erase j, ((a m).choose (b (σ m)) : ℝ) =
            ∏ m ∈ (Finset.univ.erase i).erase j, ((a m).choose (b (τ m)) : ℝ) := by
          apply Finset.prod_congr rfl
          intro m hm
          simp only [Finset.mem_erase] at hm
          have hτm : τ m = σ m := by
            simp [τ, Equiv.swap_apply_of_ne_of_ne hm.2.1 hm.1]
          rw [hτm]
        rw [hrest]
        have hrest_pos : 0 < ∏ m ∈ (Finset.univ.erase i).erase j,
            ((a m).choose (b (τ m)) : ℝ) := by
          apply Finset.prod_pos
          intro m _
          exact_mod_cast Nat.choose_pos (le_of_lt (hba m (τ m)))
        apply mul_lt_mul_of_pos_right _ hrest_pos
        have hτi : τ i = σ j := by simp [τ]
        have hτj : τ j = σ i := by simp [τ]
        rw [hτi, hτj]
        exact pascal_minor2_pos (ha (Nat.lt_succ_self i.val)) (hb hinv) (le_of_lt (hba i (σ i)))
      by_cases hτ1 : τ = 1
      · simpa [hτ1] using hstep
      · have hlt_card : (invSet τ).card < n := by
          rw [← hcard]
          exact invSet_card_lt_of_adjacent_swap σ i hi hinv
        exact lt_trans hstep (ih (invSet τ).card hlt_card τ rfl hτ1)
  intro σ hσ
  exact hstrong (invSet σ).card σ rfl hσ

private lemma part4 (k : ℕ) (a b : Fin k → ℕ)
    (ha : StrictMono a) (hb : StrictMono b) (hba : ∀ i j, b j < a i) :
    ∀ᶠ r : ℝ in atTop, 0 < minor a b r := by
  set P : Equiv.Perm (Fin k) → ℝ := fun σ => ∏ i : Fin k, ((a i).choose (b (σ i)) : ℝ)
  have hPpos : ∀ σ, 0 < P σ := fun σ => by
    dsimp [P]
    apply Finset.prod_pos
    intro i _
    exact_mod_cast Nat.choose_pos (le_of_lt (hba i (σ i)))
  have hminor_div : ∀ r : ℝ, minor a b r / (P 1) ^ r =
      1 + ∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin k)),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * (P σ / P 1) ^ r := by
    intro r
    unfold minor
    rw [Matrix.det_apply]
    have hP1r : 0 < (P 1) ^ r := Real.rpow_pos_of_pos (hPpos 1) r
    have hterm : ∀ σ : Equiv.Perm (Fin k),
        Equiv.Perm.sign σ • ∏ i : Fin k, ((a (σ i)).choose (b i) : ℝ) ^ r =
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * (P σ⁻¹) ^ r := by
      intro σ
      rw [Units.smul_def, zsmul_eq_mul]
      congr 1
      rw [Real.finsetProd_rpow _ _ (fun i _ => Nat.cast_nonneg _)]
      congr 1
      dsimp [P]
      rw [← Equiv.prod_comp σ (fun i => ((a i).choose (b (σ.symm i)) : ℝ))]
      apply Finset.prod_congr rfl
      intro i _
      simp
    have hdet : ∑ σ : Equiv.Perm (Fin k),
        Equiv.Perm.sign σ • ∏ i : Fin k, (Matrix.of (fun i j => ((a i).choose (b j) : ℝ) ^ r)) (σ i) i =
        ∑ σ : Equiv.Perm (Fin k), ((Equiv.Perm.sign σ : ℤ) : ℝ) * (P σ) ^ r := by
      simp_rw [Matrix.of_apply, hterm]
      rw [← Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin k)))
        (fun σ => ((Equiv.Perm.sign σ : ℤ) : ℝ) * (P σ) ^ r)]
      apply Finset.sum_congr rfl
      intro σ _
      simp
    rw [hdet]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (1 : Equiv.Perm (Fin k)))]
    simp only [map_one, Units.val_one, Int.cast_one, one_mul]
    rw [add_div, div_self hP1r.ne', Finset.sum_div]
    congr 1
    apply Finset.sum_congr rfl
    intro σ _
    rw [mul_div_assoc, ← Real.div_rpow (hPpos σ).le (hPpos 1).le]
  have htendsto : Tendsto (fun r : ℝ => minor a b r / (P 1) ^ r) atTop (𝓝 1) := by
    simp_rw [hminor_div]
    have hsum : Tendsto (fun r : ℝ =>
        ∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin k)),
          ((Equiv.Perm.sign σ : ℤ) : ℝ) * (P σ / P 1) ^ r) atTop (𝓝 0) := by
      have h0 : (0 : ℝ) = ∑ _σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin k)), (0 : ℝ) := by simp
      rw [h0]
      apply tendsto_finsetSum
      intro σ hσ
      have hσ1 : σ ≠ 1 := (Finset.mem_erase.mp hσ).1
      have hratio_pos : 0 < P σ / P 1 := div_pos (hPpos σ) (hPpos 1)
      have hratio_lt : P σ / P 1 < 1 :=
        (div_lt_one (hPpos 1)).mpr (perm_prod_lt_one a b ha hb hba σ hσ1)
      have hrpow : Tendsto (fun r : ℝ => (P σ / P 1) ^ r) atTop (𝓝 0) := by
        have hlog_neg : Real.log (P σ / P 1) < 0 := Real.log_neg hratio_pos hratio_lt
        have heq : (fun r : ℝ => (P σ / P 1) ^ r) =
            (fun r : ℝ => Real.exp (Real.log (P σ / P 1) * r)) := by
          ext r
          exact Real.rpow_def_of_pos hratio_pos r
        rw [heq]
        exact Real.tendsto_exp_atBot.comp
          (Tendsto.const_mul_atTop_of_neg hlog_neg tendsto_id)
      simpa using hrpow.const_mul ((Equiv.Perm.sign σ : ℤ) : ℝ)
    simpa using hsum.const_add 1
  filter_upwards [htendsto.eventually (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))] with r hr
  have hP1r : 0 < (P 1) ^ r := Real.rpow_pos_of_pos (hPpos 1) r
  exact (div_pos_iff_of_pos_right hP1r).mp hr

end OMA.Proof_mo_515594

theorem OMA.solution : type_of% @OMA.S_mo_515594.main := by
  refine ⟨?_, OMA.Proof_mo_515594.part2, OMA.Proof_mo_515594.part3, OMA.Proof_mo_515594.part4⟩
  intro h
  obtain ⟨r, hr0, _, hneg, _⟩ := OMA.Proof_mo_515594.part2
  have ha : StrictMono (![3, 4, 5] : Fin 3 → ℕ) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  have hb : StrictMono (![0, 1, 2] : Fin 3 → ℕ) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  have hba : ∀ i j : Fin 3, (![0, 1, 2] : Fin 3 → ℕ) j < (![3, 4, 5] : Fin 3 → ℕ) i := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp
  linarith [h 3 ![3, 4, 5] ![0, 1, 2] ha hb hba r hr0]
